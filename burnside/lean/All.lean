import Mathlib

/-! Vocabulary for the Atkarskaya–Rips–Tent induction (arXiv 2303.15997v5, Sections 3, 4.2, 4.3),
exponent n = 667, nesting constant τ = 15. Words are elements of the free group, read via
`toWord`. `can i` is the canonical form of rank i extended to all words
(can_i = can_i ∘ ... ∘ can_0, can_0 = free reduction = id on `FreeGroup`). -/

namespace ART

abbrev F := FreeGroup (Fin 2)

def nE : ℕ := 667
def tau : ℕ := 15

/-- Remark 2.2: `a ≠ 1` and `a` is not a proper power (equivalently `Cen(a) = ⟨a⟩`). -/
def IsPrimitive (a : F) : Prop := a ≠ 1 ∧ ∀ (b : F) (m : ℕ), 2 ≤ m → b ^ m ≠ a

/-- The reduced word of `a` has no cancellation between its last and first letter. -/
def CycRed (a : F) : Prop :=
  ∀ (p q : Fin 2 × Bool) (l : List (Fin 2 × Bool)), a.toWord = p :: (l ++ [q]) → ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)

/-- `x` cyclically contains the word `u`: `u` is a subword of a cyclic shift of `x`. -/
def CycContains (x : F) (u : List (Fin 2 × Bool)) : Prop :=
  u.length ≤ x.toWord.length ∧ u <:+: x.toWord ++ x.toWord

/-- ⟨⟨Rel_0, …, Rel_i⟩⟩. -/
def Clo (Rel : ℕ → Set F) (i : ℕ) : Subgroup F :=
  Subgroup.normalClosure (⋃ j ∈ Finset.range (i + 1), Rel j)

/-- The union Rel_lo ∪ … ∪ Rel_hi. -/
def RelU (Rel : ℕ → Set F) (lo hi : ℕ) : Set F := ⋃ j ∈ Finset.Icc lo hi, Rel j

/-- Can_i (i ≥ 0); Can_0 is all of F. -/
def Can (can : ℕ → F → F) (i : ℕ) : Set F := Set.range (can i)

/-- Definition 4.2: cyclically canonical words of rank i. -/
def Cycl (can : ℕ → F → F) (Rel : ℕ → Set F) (i : ℕ) : Set F :=
  if i = 0 then {A | CycRed A} else
  {A | CycRed A ∧ (∃ B ∈ Can can i, (A ^ tau).toWord <:+: B.toWord) ∧
       ∃ (A1 : F) (K : ℕ), 1 ≤ K ∧ A = A1 ^ K ∧ IsPrimitive A1 ∧ A1 ^ nE ∉ RelU Rel 0 i}

/-- Section 4.3: the defining equations of the relator sets, for rank r. -/
def RelDef (can : ℕ → F → F) (Rel : ℕ → Set F) (r : ℕ) : Prop :=
  if r = 0 then Rel 0 = {1}
  else if r = 1 then Rel 1 = {y | ∃ x : F, y = x ^ nE ∧ y ∈ Cycl can Rel 0 ∧ x.toWord.length = 1}
  else if r = 2 then Rel 2 = {y | ∃ x : F, y = x ^ nE ∧ y ∈ Cycl can Rel 1 ∧ IsPrimitive x ∧
      1 < x.toWord.length ∧
      ∀ a ∈ Cycl can Rel 0, a ≠ 1 → ¬ CycContains x (a ^ tau).toWord}
  else Rel r = {y | ∃ x : F, y = x ^ nE ∧ y ∈ Cycl can Rel (r - 1) ∧ IsPrimitive x ∧
      ∀ a ∈ Cycl can Rel 0, IsPrimitive a → CycContains x (a ^ tau).toWord →
        a ^ nE ∈ RelU Rel 1 (r - 1)}

/-- IH 1 (extension form) and IH 2 at rank i ≥ 1. -/
def IH12 (can : ℕ → F → F) (i : ℕ) : Prop :=
  (∀ A, can i A = can i (can (i - 1) A)) ∧ Can can i ⊆ Can can (i - 1)

/-- IH 3 at rank i: closure under cyclic shifts and inverses, disjointness from lower ranks,
relators are n-th powers of primitive words (i ≥ 1). -/
def IH3 (Rel : ℕ → Set F) (i : ℕ) : Prop :=
  (∀ y ∈ Rel i, y⁻¹ ∈ Rel i) ∧
  (∀ y ∈ Rel i, ∀ s t, y.toWord = s ++ t → FreeGroup.mk (t ++ s) ∈ Rel i) ∧
  (∀ j < i, Disjoint (Rel j) (Rel i)) ∧
  (1 ≤ i → ∀ y ∈ Rel i, ∃ w : F, IsPrimitive w ∧ y = w ^ nE)

/-- IH 4 at rank i ≥ 1: no fractional power of rank i of Λ_i-measure > n/2 - 5τ - 2 = 256.5
inside A ∈ Can_{i-1} forces A ∈ Can_i. -/
def IH4 (can : ℕ → F → F) (Rel : ℕ → Set F) (i : ℕ) : Prop :=
  ∀ A ∈ Can can (i - 1),
    (∀ (a : F) (k : ℤ) (u : List (Fin 2 × Bool)), a ^ nE ∈ Rel i → u <:+: A.toWord →
      u <:+: (a ^ k).toWord → 2 * u.length ≤ 513 * a.toWord.length) →
    A ∈ Can can i

/-- IH 5 at ranks i ≤ j (both ≥ 1), for distinct relators x^n, y^n. -/
def IH5 (Rel : ℕ → Set F) (i j : ℕ) : Prop :=
  ∀ (x y : F) (c : List (Fin 2 × Bool)), x ^ nE ∈ Rel i → y ^ nE ∈ Rel j → x ^ nE ≠ y ^ nE →
    c <+: (x ^ nE).toWord → c <+: (y ^ nE).toWord →
    (i < j → c.length < 2 * y.toWord.length) ∧
    (i = j → x.toWord.length ≤ y.toWord.length →
      c.length < min ((tau + 1) * x.toWord.length) (2 * y.toWord.length))

/-- IH 6–9 at rank i. -/
def IH6789 (can : ℕ → F → F) (Rel : ℕ → Set F) (i : ℕ) : Prop :=
  (∀ A ∈ Can can i, can i A = A) ∧
  (∀ A, can i A⁻¹ = (can i A)⁻¹) ∧
  (∀ A B, A * B⁻¹ ∈ Clo Rel i ↔ can i A = can i B) ∧
  (∀ A ∈ Can can i, ∀ u, u ≠ [] → u <:+: A.toWord → FreeGroup.mk u ∉ Clo Rel i)

/-- Definition 3.6: `A` is α-free modulo rank i (no subword a^α with a primitive, a^n ∉ Rel_1 ∪ … ∪ Rel_i). -/
def FreeMod (Rel : ℕ → Set F) (α i : ℕ) (A : F) : Prop :=
  ∀ a : F, IsPrimitive a → a ^ nE ∉ RelU Rel 1 i → ¬ (a ^ α).toWord <:+: A.toWord

/-- Definition 3.6: canonical triangle of rank i. -/
def CanTri (Rel : ℕ → Set F) (i : ℕ) (D1 D2 D3 : F) : Prop :=
  FreeMod Rel tau (i + 1) D1 ∧ FreeMod Rel tau (i + 1) D2 ∧ FreeMod Rel tau (i + 1) D3 ∧
  D1 * D2 * D3⁻¹ ∈ Clo Rel i

/-- `A = A'·D1·X`, `B = X⁻¹·D2·B'` as reduced words, with `X·X⁻¹` the maximal cancellation in `A·B`. -/
def Seam (A B A' D1 D2 B' X : F) : Prop :=
  A.toWord = A'.toWord ++ D1.toWord ++ X.toWord ∧
  B.toWord = (X⁻¹).toWord ++ D2.toWord ++ B'.toWord ∧
  ∀ (l r : List (Fin 2 × Bool)) (p q : Fin 2 × Bool),
    A'.toWord ++ D1.toWord = l ++ [p] → D2.toWord ++ B'.toWord = q :: r → ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)

/-- IH 10 at rank i (the second clause only for i ≥ 1). -/
def IH10 (can : ℕ → F → F) (Rel : ℕ → Set F) (i : ℕ) : Prop :=
  ∀ A ∈ Can can i, ∀ B ∈ Can can i,
    ∃ A' D1 D2 D3 B' X : F, CanTri Rel i D1 D2 D3 ∧ Seam A B A' D1 D2 B' X ∧
      (can i (A * B)).toWord = A'.toWord ++ D3.toWord ++ B'.toWord ∧
      (1 ≤ i → ∀ A'' E1 E2 E3 B'' : F, CanTri Rel (i - 1) E1 E2 E3 → Seam A B A'' E1 E2 B'' X →
        (can (i - 1) (A * B)).toWord = A''.toWord ++ E3.toWord ++ B''.toWord →
        A'.toWord <+: A''.toWord ∧ B'.toWord <:+ B''.toWord ∧ (D1 = E1 → D2 = E2 → D3 = E3))

/-- IH 11 at rank i. -/
def IH11 (can : ℕ → F → F) (Rel : ℕ → Set F) (i : ℕ) : Prop :=
  ∀ (A : F) (l1 r1 l2 r2 : List (Fin 2 × Bool)), IsPrimitive A → A ^ nE ∉ RelU Rel 0 i →
    (∃ C ∈ Can can i, C.toWord = l1 ++ (A ^ tau).toWord ++ r1) →
    (∃ C ∈ Can can i, C.toWord = l2 ++ (A ^ tau).toWord ++ r2) →
    ∀ N, tau ≤ N → ∃ C ∈ Can can i, C.toWord = l1 ++ (A ^ N).toWord ++ r2

/-- IH 12 at rank i (prefixes). -/
def IH12p (can : ℕ → F → F) (Rel : ℕ → Set F) (i : ℕ) : Prop :=
  ∀ A ∈ Can can i, ∀ a1 : List (Fin 2 × Bool), a1 <+: A.toWord →
    ∃ A1' D1 D3 : F, CanTri Rel i D1 1 D3 ∧ a1 = A1'.toWord ++ D1.toWord ∧
      (can i (FreeGroup.mk a1)).toWord = A1'.toWord ++ D3.toWord

/-- IH 13 at rank i. -/
def IH13 (can : ℕ → F → F) (Rel : ℕ → Set F) (i : ℕ) : Prop :=
  ∀ A : F, A ^ nE ∉ Clo Rel i →
    ∃ (K M0 : ℕ) (W Z At g : F), At * (g * A * g⁻¹)⁻¹ ∈ Clo Rel i ∧
      ∀ M, M0 ≤ M → (can i (A ^ M)).toWord = W.toWord ++ (At ^ (M - K)).toWord ++ Z.toWord

/-- Definition 3.6: `A` is α-free of rank i (no subword a^α with a^n ∈ Rel_i). -/
def FreeRank (Rel : ℕ → Set F) (α i : ℕ) (A : F) : Prop :=
  ∀ a : F, a ^ nE ∈ Rel i → ¬ (a ^ α).toWord <:+: A.toWord

/-- Lemma 7.24 at rank i ≥ 1: for A = X W X⁻¹ ∈ Can_{i-1} with W cyclically reduced, 3τ-free of rank i
and W^n ∉ ⟨⟨Rel_1, …, Rel_i⟩⟩, the periodic part Ã given by IH 13 at rank i - 1 is (11τ+1)-free of rank i
in every power and survives unchanged in the canonical form of rank i. -/
def IH13s (can : ℕ → F → F) (Rel : ℕ → Set F) (i : ℕ) : Prop :=
  ∀ (A X W At T S : F) (γ M0 : ℕ),
    A.toWord = X.toWord ++ W.toWord ++ (X⁻¹).toWord → A ∈ Can can (i - 1) → CycRed W →
    FreeRank Rel (3 * tau) i W → W ^ nE ∉ Clo Rel i →
    (∀ K, M0 ≤ K → (can (i - 1) (A ^ K)).toWord = T.toWord ++ (At ^ (K - γ)).toWord ++ S.toWord) →
    (∀ N, 1 ≤ N → FreeRank Rel (11 * tau + 1) i (At ^ N)) ∧
    ∃ (T' S' : F) (γ' M0' : ℕ), ∀ K, M0' ≤ K →
      (can i (A ^ K)).toWord = T'.toWord ++ (At ^ (K - γ')).toWord ++ S'.toWord

/-- The induction hypothesis at stage r: IH 1–13 and the relator definitions for ranks i < r. -/
def Stage (can : ℕ → F → F) (Rel : ℕ → Set F) (r : ℕ) : Prop :=
  (∀ A, can 0 A = A) ∧ RelDef can Rel r ∧
  ∀ i < r, RelDef can Rel i ∧ IH3 Rel i ∧ IH6789 can Rel i ∧ IH10 can Rel i ∧
    IH11 can Rel i ∧ IH12p can Rel i ∧ IH13 can Rel i ∧
    (1 ≤ i → IH12 can i ∧ IH4 can Rel i ∧ IH13s can Rel i ∧ ∀ j, i ≤ j → j < r → IH5 Rel i j)

/-! Level-2 split: base (Prop 4.1), step (Sections 4–7), limit (Section 8). -/

def HB : Prop := ∃ (can : ℕ → F → F) (Rel : ℕ → Set F), Stage can Rel 1

def HS : Prop := ∀ (r : ℕ) (can : ℕ → F → F) (Rel : ℕ → Set F), 1 ≤ r → Stage can Rel r →
  ∃ (can' : ℕ → F → F) (Rel' : ℕ → Set F),
    (∀ i < r, can' i = can i) ∧ (∀ i ≤ r, Rel' i = Rel i) ∧ Stage can' Rel' (r + 1)

def HL (G : Prop) : Prop := ∀ (sys : ℕ → (ℕ → F → F) × (ℕ → Set F)),
  (∀ r, Stage (sys r).1 (sys r).2 (r + 1)) →
  (∀ r i, (i ≤ r → (sys (r + 1)).1 i = (sys r).1 i) ∧
    (i ≤ r + 1 → (sys (r + 1)).2 i = (sys r).2 i)) → G

theorem split_main (G : Prop) : HB → HS → HL G → G := by
  rintro ⟨c0, R0, h0⟩ hS hL
  choose c' R' hagc hagR hst using hS
  let T : ℕ → Type := fun r => {p : (ℕ → F → F) × (ℕ → Set F) // Stage p.1 p.2 (r + 1)}
  let seq : (r : ℕ) → T r := fun r => Nat.rec (motive := T) ⟨(c0, R0), h0⟩
    (fun r p => ⟨(c' (r + 1) p.1.1 p.1.2 (by omega) p.2, R' (r + 1) p.1.1 p.1.2 (by omega) p.2),
      hst _ _ _ _ _⟩) r
  refine hL (fun r => (seq r).1) (fun r => (seq r).2) ?_
  intro r i
  exact ⟨fun hi => hagc (r + 1) (seq r).1.1 (seq r).1.2 (by omega) (seq r).2 i (by omega),
    fun hi => hagR (r + 1) (seq r).1.1 (seq r).1.2 (by omega) (seq r).2 i hi⟩


/-! ## Base case (Proposition 4.1) -/

def can0 : ℕ → F → F := fun _ A => A
def Rel0 : ℕ → Set F := fun i =>
  if i = 0 then {1}
  else if i = 1 then {y | ∃ x : F, y = x ^ nE ∧ CycRed y ∧ x.toWord.length = 1}
  else ∅

lemma clo0 : Clo Rel0 0 = ⊥ := by
  unfold Clo
  have : (⋃ j ∈ Finset.range (0 + 1), Rel0 j) = {1} := by
    ext x; simp [Rel0]
  rw [this, eq_bot_iff]
  apply Subgroup.normalClosure_le_normal
  simp

lemma toWord_mk_of_isReduced {L : List (Fin 2 × Bool)} (h : FreeGroup.IsReduced L) :
    (FreeGroup.mk L).toWord = L := by
  rw [FreeGroup.toWord_mk, h.reduce_eq]

lemma pow_toWord_ne_nil {a : F} (ha : a ≠ 1) {m : ℕ} (hm : m ≠ 0) : (a ^ m).toWord ≠ [] := by
  intro h
  have : a ^ m = 1 := by rw [← FreeGroup.toWord_eq_nil_iff]; exact h
  exact ha ((pow_eq_one_iff.mp this).resolve_right hm)

lemma freeMod_one (Rel : ℕ → Set F) (α i : ℕ) (hα : α ≠ 0) : FreeMod Rel α i 1 := by
  intro a ha _ hinf
  have : (a ^ α).toWord = [] := List.eq_nil_of_infix_nil (by simpa using hinf)
  exact pow_toWord_ne_nil ha.1 hα this

lemma canTri_one (Rel : ℕ → Set F) (i : ℕ) : CanTri Rel i 1 1 1 := by
  refine ⟨freeMod_one _ _ _ (by norm_num [tau]), freeMod_one _ _ _ (by norm_num [tau]),
    freeMod_one _ _ _ (by norm_num [tau]), ?_⟩
  simp

lemma can0_Can : Can can0 0 = Set.univ := by
  ext A; simp [Can, can0]

lemma base_IH6789 : IH6789 can0 Rel0 0 := by
  refine ⟨fun A _ => rfl, fun A => rfl, fun A B => ?_, ?_⟩
  · rw [clo0, Subgroup.mem_bot, mul_inv_eq_one]; rfl
  · intro A _ u hu hinf hmem
    rw [clo0, Subgroup.mem_bot] at hmem
    have hred : FreeGroup.IsReduced u := FreeGroup.isReduced_toWord.infix hinf
    have := toWord_mk_of_isReduced hred
    rw [hmem, FreeGroup.toWord_one] at this
    exact hu this.symm

lemma base_IH3 : IH3 Rel0 0 := by
  refine ⟨?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _), fun h => absurd h (by norm_num)⟩
  · intro y hy; simp [Rel0] at hy ⊢; simp [hy]
  · intro y hy s t hst
    simp [Rel0] at hy
    subst hy
    simp at hst
    obtain ⟨rfl, rfl⟩ := hst
    simp [Rel0]; rfl

lemma base_IH12p : IH12p can0 Rel0 0 := by
  intro A _ a1 ha1
  have hred : FreeGroup.IsReduced a1 := FreeGroup.isReduced_toWord.infix ha1.isInfix
  refine ⟨FreeGroup.mk a1, 1, 1, canTri_one _ _, ?_, ?_⟩
  · simp [toWord_mk_of_isReduced hred]
  · simp [can0, toWord_mk_of_isReduced hred]

lemma pow_eq_mk (B : F) (n : ℕ) : B ^ n = FreeGroup.mk (List.replicate n B.toWord).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, List.replicate_succ', List.flatten_append, ← FreeGroup.mul_mk]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, FreeGroup.mk_toWord]

lemma base_IH13 : IH13 can0 Rel0 0 := by
  intro A _
  set L := A.toWord with hL
  have hLred : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  have hconj := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically L
  have hcred : FreeGroup.IsCyclicallyReduced (FreeGroup.reduceCyclically L) :=
    FreeGroup.reduceCyclically.isCyclicallyReduced hLred
  have hW : FreeGroup.IsReduced (FreeGroup.reduceCyclically.conjugator L) :=
    hLred.infix ⟨[], _, by simpa [List.append_assoc] using hconj⟩
  have hZ : FreeGroup.IsReduced (FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator L)) :=
    hLred.infix ⟨FreeGroup.reduceCyclically.conjugator L ++ FreeGroup.reduceCyclically L, [],
      by simpa [List.append_assoc] using hconj⟩
  refine ⟨0, 1, FreeGroup.mk (FreeGroup.reduceCyclically.conjugator L),
    FreeGroup.mk (FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator L)),
    FreeGroup.mk (FreeGroup.reduceCyclically L),
    (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator L))⁻¹, ?_, ?_⟩
  · rw [clo0, Subgroup.mem_bot, mul_inv_eq_one]
    have hA : A = FreeGroup.mk (FreeGroup.reduceCyclically.conjugator L) *
        FreeGroup.mk (FreeGroup.reduceCyclically L) *
        (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator L))⁻¹ := by
      rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, hconj, hL, FreeGroup.mk_toWord]
    rw [hA]; group
  · intro M hM
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have hAM : A ^ (m + 1) = FreeGroup.mk (List.replicate (m + 1) L).flatten := pow_eq_mk A _
    have hcM : (FreeGroup.mk (FreeGroup.reduceCyclically L) ^ (m + 1 - 0)).toWord =
        (List.replicate (m + 1) (FreeGroup.reduceCyclically L)).flatten := by
      rw [pow_eq_mk, toWord_mk_of_isReduced hcred.isReduced, Nat.sub_zero,
        toWord_mk_of_isReduced (hcred.flatten_replicate _).isReduced]
    rw [show can0 0 (A ^ (m + 1)) = A ^ (m + 1) from rfl, hAM, FreeGroup.toWord_mk,
      FreeGroup.reduceCyclically.reduce_flatten_replicate_succ hLred, hcM,
      toWord_mk_of_isReduced hW, toWord_mk_of_isReduced hZ]

abbrev Wd := List (Fin 2 × Bool)

/-- Maximal cancellation in the product of two reduced words. -/
lemma maxCancel : ∀ (u v : Wd), FreeGroup.IsReduced u → FreeGroup.IsReduced v →
    ∃ a' b' x : Wd, u = a' ++ x ∧ v = FreeGroup.invRev x ++ b' ∧
      (∀ (l r : Wd) (p q : Fin 2 × Bool), a' = l ++ [p] → b' = q :: r → ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)) ∧
      FreeGroup.reduce (u ++ v) = a' ++ b' := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v _ hv
    refine ⟨[], v, [], by simp, by simp, ?_, by simp [hv.reduce_eq]⟩
    intro l r p q h; simp at h
  | append_singleton w p ih =>
    intro v hu hv
    cases v with
    | nil =>
      refine ⟨w ++ [p], [], [], by simp, by simp, ?_, by simp [hu.reduce_eq]⟩
      intro l r p' q _ h; simp at h
    | cons q v' =>
      by_cases hc : p.1 = q.1 ∧ p.2 ≠ q.2
      · have hw : FreeGroup.IsReduced w := hu.infix ⟨[], [p], by simp⟩
        have hv' : FreeGroup.IsReduced v' := hv.infix ⟨[q], [], by simp⟩
        obtain ⟨a', b', x, hwx, hvx, hnc, hred⟩ := ih v' hw hv'
        have hq : q = (p.1, !p.2) := by
          obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
          simp only at hc ⊢; obtain ⟨rfl, h2⟩ := hc
          cases p2 <;> cases q2 <;> simp_all
        refine ⟨a', b', x ++ [p], by simp [hwx], ?_, hnc, ?_⟩
        · rw [hvx, hq, FreeGroup.invRev_append]; simp [FreeGroup.invRev]
        · rw [← hred, hq]
          apply FreeGroup.reduce.Step.eq
          obtain ⟨p1, p2⟩ := p
          simpa [List.append_assoc] using
            (FreeGroup.Red.Step.not (L₁ := w) (L₂ := v') (x := p1) (b := p2))
      · refine ⟨w ++ [p], q :: v', [], by simp, by simp, ?_, ?_⟩
        · intro l r p' q' hl hr
          have hp : p' = p := by
            have := congrArg List.getLast? hl; simp at this; exact this.symm
          have hq : q' = q := by simp at hr; exact hr.1.symm
          subst hp hq; exact hc
        · apply FreeGroup.IsReduced.reduce_eq
          have hpq : p.1 = q.1 → p.2 = q.2 := fun h => by
            by_contra h2; exact hc ⟨h, h2⟩
          have h2 : FreeGroup.IsReduced ([p] ++ q :: v') := List.IsChain.cons_cons hpq hv
          have := FreeGroup.IsReduced.append_overlap (L₁ := w) hu h2 (by simp)
          simpa [List.append_assoc] using this

lemma base_IH10 : IH10 can0 Rel0 0 := by
  intro A _ B _
  obtain ⟨a', b', x, hA, hB, hnc, hred⟩ :=
    maxCancel A.toWord B.toWord FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  have hAr : FreeGroup.IsReduced (a' ++ x) := hA ▸ FreeGroup.isReduced_toWord
  have hBr : FreeGroup.IsReduced (FreeGroup.invRev x ++ b') := hB ▸ FreeGroup.isReduced_toWord
  have ra : FreeGroup.IsReduced a' := hAr.infix ⟨[], x, by simp⟩
  have rb : FreeGroup.IsReduced b' := hBr.infix ⟨FreeGroup.invRev x, [], by simp⟩
  have rx : FreeGroup.IsReduced x := hAr.infix ⟨a', [], by simp⟩
  have rix : FreeGroup.IsReduced (FreeGroup.invRev x) := hBr.infix ⟨[], b', by simp⟩
  refine ⟨FreeGroup.mk a', 1, 1, 1, FreeGroup.mk b', FreeGroup.mk x, canTri_one _ _, ⟨?_, ?_, ?_⟩, ?_,
    fun h => absurd h (by norm_num)⟩
  · simp [toWord_mk_of_isReduced ra, toWord_mk_of_isReduced rx, hA]
  · simp [FreeGroup.toWord_inv, toWord_mk_of_isReduced rb, toWord_mk_of_isReduced rx, hB, rix.reduce_eq]
  · intro l r p q hl hr
    simp [toWord_mk_of_isReduced ra] at hl
    simp [toWord_mk_of_isReduced rb] at hr
    exact hnc l r p q hl hr
  · simp [can0, FreeGroup.toWord_mul, hred, toWord_mk_of_isReduced ra, toWord_mk_of_isReduced rb]

lemma powWord (A : F) {k : ℕ} (hk : k ≠ 0) :
    (A ^ k).toWord = FreeGroup.reduceCyclically.conjugator A.toWord ++
      (List.replicate k (FreeGroup.reduceCyclically A.toWord)).flatten ++
      FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator A.toWord) := by
  rw [pow_eq_mk, FreeGroup.toWord_mk,
    FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord, if_neg hk]

lemma rc_ne_nil {A : F} (hA : A ≠ 1) : FreeGroup.reduceCyclically A.toWord ≠ [] := by
  intro h
  have hconj := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically A.toWord
  rw [h, List.append_nil] at hconj
  apply hA
  have e : FreeGroup.mk A.toWord = A := FreeGroup.mk_toWord
  rw [← e, ← hconj, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel]

lemma base_IH11 : IH11 can0 Rel0 0 := by
  intro A l1 r1 l2 r2 hA _ ⟨C1, _, hC1⟩ ⟨C2, _, hC2⟩ N hN
  set c := FreeGroup.reduceCyclically.conjugator A.toWord
  set R := FreeGroup.reduceCyclically A.toWord
  have hR : R ≠ [] := rc_ne_nil hA.1
  have hRc : FreeGroup.IsCyclicallyReduced R :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have h15 : (List.replicate 15 R).flatten = R ++ (List.replicate 14 R).flatten := by
    rw [List.replicate_succ, List.flatten_cons]
  have h15' : (List.replicate 15 R).flatten = (List.replicate 14 R).flatten ++ R := by
    rw [List.replicate_succ', List.flatten_append]; simp
  have w1 : FreeGroup.IsReduced (l1 ++ c ++ (List.replicate 15 R).flatten ++ FreeGroup.invRev c ++ r1) := by
    have := @FreeGroup.isReduced_toWord _ _ C1
    rw [hC1, show tau = 15 from rfl, powWord A (by norm_num)] at this
    simpa [List.append_assoc] using this
  have w2 : FreeGroup.IsReduced (l2 ++ c ++ (List.replicate 15 R).flatten ++ FreeGroup.invRev c ++ r2) := by
    have := @FreeGroup.isReduced_toWord _ _ C2
    rw [hC2, show tau = 15 from rfl, powWord A (by norm_num)] at this
    simpa [List.append_assoc] using this
  have left : FreeGroup.IsReduced ((l1 ++ c) ++ R) :=
    w1.infix ⟨[], (List.replicate 14 R).flatten ++ FreeGroup.invRev c ++ r1, by
      rw [h15]; simp [List.append_assoc]⟩
  have right : FreeGroup.IsReduced (R ++ (FreeGroup.invRev c ++ r2)) :=
    w2.infix ⟨l2 ++ c ++ (List.replicate 14 R).flatten, [], by
      rw [h15']; simp [List.append_assoc]⟩
  have glued := FreeGroup.IsReduced.append_overlap left right hR
  have pumped := FreeGroup.IsReduced.append_flatten_replicate_append hRc glued
    (n := N) (by unfold tau at hN; omega)
  refine ⟨FreeGroup.mk (l1 ++ (A ^ N).toWord ++ r2), by simp [Can, can0], ?_⟩
  rw [powWord A (by unfold tau at hN; omega)]
  apply toWord_mk_of_isReduced
  simpa [List.append_assoc] using pumped

theorem base : Stage can0 Rel0 1 := by
  refine ⟨fun A => rfl, by simp [RelDef, Rel0, Cycl], fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  refine ⟨by simp [RelDef, Rel0], base_IH3, base_IH6789, base_IH10, base_IH11, base_IH12p,
    base_IH13, fun h => absurd h (by norm_num)⟩

/-! ## Level 3: splitting the limit (Section 8) -/

def Tower (sys : ℕ → (ℕ → F → F) × (ℕ → Set F)) : Prop :=
  (∀ r, Stage (sys r).1 (sys r).2 (r + 1)) ∧
  (∀ r i, (i ≤ r → (sys (r + 1)).1 i = (sys r).1 i) ∧
    (i ≤ r + 1 → (sys (r + 1)).2 i = (sys r).2 i))

/-- Limit canonical form of rank i and limit relators of rank i. -/
def cn (sys : ℕ → (ℕ → F → F) × (ℕ → Set F)) (i : ℕ) : F → F := (sys i).1 i
def rl (sys : ℕ → (ℕ → F → F) × (ℕ → Set F)) (i : ℕ) : Set F := (sys i).2 i

/-- Proposition 8.2: canonical forms stabilise. -/
def H3a : Prop := ∀ sys, Tower sys → ∀ A : F, ∃ r0, ∀ i, r0 ≤ i →
  cn sys i A = cn sys r0 A ∧ ∀ j, ∃ B, cn sys j B = cn sys r0 A

/-- Corollary 8.7 (the inclusion used): every n-th power lies in ⟨⟨⋃ Rel_i⟩⟩, given stabilisation. -/
def H3b : Prop := ∀ sys, Tower sys →
  (∀ A : F, ∃ r0, ∀ i, r0 ≤ i → cn sys i A = cn sys r0 A ∧ ∀ j, ∃ B, cn sys j B = cn sys r0 A) →
  ∀ w : F, w ^ nE ∈ Subgroup.normalClosure (⋃ i, rl sys i)

def Target : Prop :=
  let N := Subgroup.normalClosure {y : F | ∃ x : F, y = x ^ 667}
  ∀ a b : F,
    (∀ (p u : List (Fin 2 × Bool)) (k : ℕ), p ≠ [] → u <:+: a.toWord →
      u <:+: (List.replicate k p).flatten → u.length ≤ 256 * p.length) →
    (∀ (p u : List (Fin 2 × Bool)) (k : ℕ), p ≠ [] → u <:+: b.toWord →
      u <:+: (List.replicate k p).flatten → u.length ≤ 256 * p.length) →
    QuotientGroup.mk' N a = QuotientGroup.mk' N b → a = b

section Glue
variable {sys : ℕ → (ℕ → F → F) × (ℕ → Set F)}

/-- G1: every stage of the tower agrees with the limit (canonical forms up to its top rank,
relators one rank further, since Rel_{r+1} is determined by the rank-r data). -/
lemma agree (hT : Tower sys) : ∀ r, (∀ i ≤ r, (sys r).1 i = cn sys i) ∧
    (∀ i ≤ r + 1, (sys r).2 i = rl sys i) := by
  intro r
  induction r with
  | zero =>
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · obtain rfl : i = 0 := by omega
      rfl
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rfl
      · exact ((hT.2 0 1).2 (by omega)).symm
  | succ r ih =>
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge i (r + 1) with h | h
      · rw [(hT.2 r i).1 (by omega)]; exact ih.1 i (by omega)
      · obtain rfl : i = r + 1 := by omega
        rfl
    · rcases Nat.lt_or_ge i (r + 2) with h | h
      · rw [(hT.2 r i).2 (by omega)]; exact ih.2 i (by omega)
      · obtain rfl : i = r + 2 := by omega
        exact ((hT.2 (r + 1) (r + 2)).2 (by omega)).symm

lemma clo_eq (hT : Tower sys) (r : ℕ) :
    Clo (sys r).2 r = Subgroup.normalClosure (⋃ j ∈ Finset.range (r + 1), rl sys j) := by
  unfold Clo
  congr 1
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨j, hj, hx⟩; exact ⟨j, hj, (agree hT r).2 j (by omega) ▸ hx⟩
  · rintro ⟨j, hj, hx⟩; exact ⟨j, hj, ((agree hT r).2 j (by omega)).symm ▸ hx⟩

/-- G2: the normal closure of the union of all relators is the directed union of the closures
of the finite stages. -/
lemma mem_some_clo (hT : Tower sys) {w : F}
    (hw : w ∈ Subgroup.normalClosure (⋃ i, rl sys i)) : ∃ r, w ∈ Clo (sys r).2 r := by
  let S : ℕ → Subgroup F := fun r => Subgroup.normalClosure (⋃ j ∈ Finset.range (r + 1), rl sys j)
  have hdir : Directed (· ≤ ·) S := by
    intro r s
    refine ⟨max r s, ?_, ?_⟩ <;> apply Subgroup.normalClosure_mono <;>
      intro x hx <;> simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢ <;>
      obtain ⟨j, hj, hx⟩ := hx <;> exact ⟨j, by omega, hx⟩
  have hnorm : (⨆ r, S r).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [Subgroup.mem_iSup_of_directed hdir] at hn ⊢
    obtain ⟨r, hr⟩ := hn
    exact ⟨r, (Subgroup.normalClosure_normal).conj_mem n hr g⟩
  have hle : Subgroup.normalClosure (⋃ i, rl sys i) ≤ ⨆ r, S r := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    rw [SetLike.mem_coe, Subgroup.mem_iSup_of_directed hdir]
    exact ⟨i, Subgroup.subset_normalClosure (by
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]; exact ⟨i, by omega, hx⟩)⟩
  obtain ⟨r, hr⟩ := (Subgroup.mem_iSup_of_directed hdir).mp (hle hw)
  exact ⟨r, by rw [clo_eq hT]; exact hr⟩

/-- G4: IH 8 at the top rank of each stage. -/
lemma ih8_top (hT : Tower sys) (r : ℕ) (A B : F) :
    A * B⁻¹ ∈ Clo (sys r).2 r ↔ (sys r).1 r A = (sys r).1 r B :=
  ((hT.1 r).2.2 r (by omega)).2.2.1.2.2.1 A B

lemma infix_mid {α : Type*} {X Y Z u : List α} (h : u <:+: X ++ Y ++ Z) :
    ∃ v, v <:+: Y ∧ v <:+: u ∧ u.length ≤ X.length + v.length + Z.length := by
  rcases List.infix_append_iff.mp h with h1 | h1 | ⟨l1, l2, rfl, hl1, hl2⟩
  · rcases List.infix_append_iff.mp h1 with h2 | h2 | ⟨m1, m2, rfl, hm1, hm2⟩
    · exact ⟨[], List.nil_infix, List.nil_infix, by have := h2.length_le; omega⟩
    · exact ⟨u, h2, List.infix_refl _, by omega⟩
    · refine ⟨m2, hm2.isInfix, List.infix_append_right, ?_⟩
      have := hm1.length_le; simp; omega
  · exact ⟨[], List.nil_infix, List.nil_infix, by have := h1.length_le; omega⟩
  · rcases List.infix_append_iff.mp hl1.isInfix with h2 | h2 | ⟨m1, m2, rfl, hm1, hm2⟩
    · refine ⟨[], List.nil_infix, List.nil_infix, ?_⟩
      have := h2.length_le; have := hl2.length_le; simp; omega
    · refine ⟨l1, h2, List.infix_append_left, ?_⟩
      have := hl2.length_le; simp; omega
    · refine ⟨m2, hm2.isInfix, ⟨m1, l2, by simp⟩, ?_⟩
      have := hm1.length_le; have := hl2.length_le; simp; omega

lemma length_invRev (L : List (Fin 2 × Bool)) : (FreeGroup.invRev L).length = L.length := by
  simp [FreeGroup.invRev]

lemma powWord' (A : F) {k : ℕ} (hk : k ≠ 0) :
    (A ^ k).toWord = FreeGroup.reduceCyclically.conjugator A.toWord ++
      (List.replicate k (FreeGroup.reduceCyclically A.toWord)).flatten ++
      FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator A.toWord) := by
  have pw : A ^ k = FreeGroup.mk (List.replicate k A.toWord).flatten := by
    clear hk
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih, List.replicate_succ', List.flatten_append, ← FreeGroup.mul_mk]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, FreeGroup.mk_toWord]
  rw [pw, FreeGroup.toWord_mk,
    FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord, if_neg hk]

/-- Measure bridge: a factor of a small-measure word that is also a factor of a power of a' has
Λ-measure at most 256.5 with respect to a'. -/
lemma bridge {a : F}
    (ha : ∀ (p u : List (Fin 2 × Bool)) (k : ℕ), p ≠ [] → u <:+: a.toWord →
      u <:+: (List.replicate k p).flatten → u.length ≤ 256 * p.length)
    (a' : F) (k : ℤ) (u : List (Fin 2 × Bool)) (hu : u <:+: a.toWord)
    (hu' : u <:+: (a' ^ k).toWord) : 2 * u.length ≤ 513 * a'.toWord.length := by
  obtain ⟨b, m, hb, hbk⟩ : ∃ (b : F) (m : ℕ), b.toWord.length = a'.toWord.length ∧ a' ^ k = b ^ m := by
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · exact ⟨a', m, rfl, by simp⟩
    · exact ⟨a'⁻¹, m, by rw [FreeGroup.toWord_inv, length_invRev], by simp [zpow_neg]⟩
  rw [← hb]
  rw [hbk] at hu'
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : u = [] := List.eq_nil_of_infix_nil (by simpa using hu')
    simp [this]
  rw [powWord' b (by omega)] at hu'
  have hlen := congrArg List.length (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically b.toWord)
  simp only [List.length_append, length_invRev] at hlen
  set c := FreeGroup.reduceCyclically.conjugator b.toWord
  set R := FreeGroup.reduceCyclically b.toWord
  obtain ⟨v, hvY, hvu, hlu⟩ := infix_mid hu'
  rw [length_invRev] at hlu
  by_cases hR : R = []
  · have hfl : (List.replicate m R).flatten = [] := by simp [hR]
    rw [hfl] at hvY
    have : v = [] := List.eq_nil_of_infix_nil hvY
    simp [this] at hlu
    omega
  · have := ha R v m hR (hvu.trans hu) hvY
    omega

/-- G5 (Remark 8.8): words whose fractional powers have measure at most 256 are canonical. -/
lemma rem88 (hT : Tower sys) (r : ℕ) (a : F)
    (ha : ∀ (p u : List (Fin 2 × Bool)) (k : ℕ), p ≠ [] → u <:+: a.toWord →
      u <:+: (List.replicate k p).flatten → u.length ≤ 256 * p.length) :
    (sys r).1 r a = a := by
  have hS := hT.1 r
  have hcan : ∀ i, i ≤ r → a ∈ Can (sys r).1 i := by
    intro i
    induction i with
    | zero => intro _; exact ⟨a, hS.1 a⟩
    | succ i ih =>
      intro hi
      have hx := hS.2.2 (i + 1) (by omega)
      have h4 := (hx.2.2.2.2.2.2.2 (by omega)).2.1
      apply h4
      · simpa using ih (by omega)
      · intro a' k u _ hu hu'
        exact bridge ha a' k u hu hu'
  exact (hS.2.2 r (by omega)).2.2.1.1 a (hcan r le_rfl)

/-- Glue: Theorem 8.1 (one direction) with Remark 8.8. -/
lemma limit_glue (hT : Tower sys)
    (h87 : ∀ w : F, w ^ nE ∈ Subgroup.normalClosure (⋃ i, rl sys i)) : Target := by
  intro a b ha hb hab
  have hN : a * b⁻¹ ∈ Subgroup.normalClosure {y : F | ∃ x : F, y = x ^ 667} := by
    have h := QuotientGroup.eq.mp hab
    have hc := (Subgroup.normalClosure_normal).conj_mem _ (Subgroup.inv_mem _ h) a
    have e : a * (a⁻¹ * b)⁻¹ * a⁻¹ = a * b⁻¹ := by group
    rw [e] at hc
    exact hc
  have hle : Subgroup.normalClosure {y : F | ∃ x : F, y = x ^ 667} ≤
      Subgroup.normalClosure (⋃ i, rl sys i) := by
    have h87' : ∀ w : F, w ^ (667 : ℕ) ∈ Subgroup.normalClosure (⋃ i, rl sys i) := by
      intro w; have := h87 w; unfold nE at this; exact this
    apply Subgroup.normalClosure_le_normal
    intro y hy
    obtain ⟨x, hx⟩ := hy
    rw [SetLike.mem_coe, hx]
    exact h87' x
  obtain ⟨r, hr⟩ := mem_some_clo hT (hle hN)
  have := (ih8_top hT r a b).mp hr
  rwa [rem88 hT r a ha, rem88 hT r b hb] at this


/-! ### Tools for Lemma 8.1 -/

lemma relU_congr {Rel Rel' : ℕ → Set F} {m : ℕ} (h : ∀ j ≤ m, Rel' j = Rel j) (lo hi : ℕ)
    (hhi : hi ≤ m) : RelU Rel' lo hi = RelU Rel lo hi := by
  unfold RelU; ext x
  simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop]
  constructor
  · rintro ⟨j, hj, hx⟩; exact ⟨j, hj, h j (by omega) ▸ hx⟩
  · rintro ⟨j, hj, hx⟩; exact ⟨j, hj, (h j (by omega)).symm ▸ hx⟩

lemma clo_congr {Rel Rel' : ℕ → Set F} {m : ℕ} (h : ∀ j ≤ m, Rel' j = Rel j) (i : ℕ)
    (hi : i ≤ m) : Clo Rel' i = Clo Rel i := by
  unfold Clo; congr 1; ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨j, hj, hx⟩; exact ⟨j, hj, h j (by omega) ▸ hx⟩
  · rintro ⟨j, hj, hx⟩; exact ⟨j, hj, (h j (by omega)).symm ▸ hx⟩

lemma canTri_congr {Rel Rel' : ℕ → Set F} {i : ℕ} (h : ∀ j ≤ i + 1, Rel' j = Rel j)
    (D1 D2 D3 : F) : CanTri Rel' i D1 D2 D3 ↔ CanTri Rel i D1 D2 D3 := by
  unfold CanTri FreeMod
  rw [relU_congr h 1 (i + 1) le_rfl, clo_congr h i (by omega)]

lemma seam_list_aux {P Q P2 Q2 x y : List (Fin 2 × Bool)} (hA : P ++ x = P2 ++ y)
    (hB : FreeGroup.invRev x ++ Q = FreeGroup.invRev y ++ Q2) (hle : x.length ≤ y.length)
    (nc : ∀ (l r : List (Fin 2 × Bool)) (p q : Fin 2 × Bool), P = l ++ [p] → Q = q :: r →
      ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)) : x = y := by
  rcases List.append_eq_append_iff.mp hA with ⟨a', hP2, hx⟩ | ⟨c', hP, hy⟩
  · have : a' = [] := by
      have := congrArg List.length hx; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
    simp [this] at hx; exact hx
  · rcases List.eq_nil_or_concat c' with hc | ⟨c'', p, hc⟩
    · simp [hc] at hy; exact hy.symm
    · exfalso
      subst hc
      have hinv : FreeGroup.invRev y = FreeGroup.invRev x ++ ((p.1, !p.2) :: FreeGroup.invRev c'') := by
        rw [hy, FreeGroup.invRev_append, List.concat_eq_append, FreeGroup.invRev_append]
        simp [FreeGroup.invRev]
      rw [hinv, List.append_assoc] at hB
      have hQ := List.append_cancel_left hB
      apply nc (P2 ++ c'') (FreeGroup.invRev c'' ++ Q2) p (p.1, !p.2)
      · rw [hP]; simp
      · rw [hQ]; simp
      · refine ⟨rfl, ?_⟩; cases p.2 <;> simp

/-- The maximal cancellation word in a seam is unique. -/
lemma seam_X_unique {A B A' D1 D2 B' X A'' E1 E2 B'' Y : F}
    (h1 : Seam A B A' D1 D2 B' X) (h2 : Seam A B A'' E1 E2 B'' Y) : X = Y := by
  obtain ⟨a1, b1, nc1⟩ := h1
  obtain ⟨a2, b2, nc2⟩ := h2
  apply FreeGroup.toWord_injective
  have hA : (A'.toWord ++ D1.toWord) ++ X.toWord = (A''.toWord ++ E1.toWord) ++ Y.toWord := by
    rw [← a1, ← a2]
  have hB : FreeGroup.invRev X.toWord ++ (D2.toWord ++ B'.toWord) =
      FreeGroup.invRev Y.toWord ++ (E2.toWord ++ B''.toWord) := by
    rw [← FreeGroup.toWord_inv, ← FreeGroup.toWord_inv, ← List.append_assoc, ← List.append_assoc,
      ← b1, ← b2]
  rcases le_total X.toWord.length Y.toWord.length with h | h
  · exact seam_list_aux hA hB h (fun l r p q hp hq => nc1 l r p q hp hq)
  · exact (seam_list_aux hA.symm hB.symm h (fun l r p q hp hq => nc2 l r p q hp hq)).symm

/-- A non-increasing sequence of natural numbers is eventually constant. -/
lemma nat_antitone_stable (f : ℕ → ℕ) (hf : ∀ i, f (i + 1) ≤ f i) :
    ∃ r0, ∀ i, r0 ≤ i → f i = f r0 := by
  have hmono : ∀ i j, i ≤ j → f j ≤ f i := by
    intro i j hij
    induction hij with
    | refl => exact le_refl _
    | step _ ih => exact (hf _).trans ih
  obtain ⟨r0, hr0⟩ := Nat.sInf_mem (s := Set.range f) ⟨f 0, 0, rfl⟩
  refine ⟨r0, fun i hi => le_antisymm (hmono r0 i hi) ?_⟩
  rw [hr0]; exact Nat.sInf_le ⟨i, rfl⟩


/-- Lemma 8.1: the canonical form of a product of two stable canonical words stabilises. -/
lemma lemma81 (hT : Tower sys) {A B : F} (hA : ∀ i, A ∈ Set.range (cn sys i))
    (hB : ∀ i, B ∈ Set.range (cn sys i)) :
    ∃ r0, ∀ i, r0 ≤ i → cn sys i (A * B) = cn sys r0 (A * B) := by
  have hIH10 : ∀ i, IH10 (sys i).1 (sys i).2 i := fun i => ((hT.1 i).2.2 i (by omega)).2.2.2.1
  choose a' d1 d2 d3 b' x htri hseam hcan hcl using fun i => hIH10 i A (hA i) B (hB i)
  have hx : ∀ i, x i = x 0 := fun i => seam_X_unique (hseam i) (hseam 0)
  have hrel : ∀ j, ∀ k ≤ j + 1, (sys (j + 1)).2 k = (sys j).2 k := fun j k hk =>
    ((agree hT (j + 1)).2 k (by omega)).trans ((agree hT j).2 k hk).symm
  have hcanj : ∀ j, (sys (j + 1)).1 j = (sys j).1 j := fun j =>
    ((agree hT (j + 1)).1 j (by omega)).trans ((agree hT j).1 j le_rfl).symm
  have step : ∀ j, (a' (j + 1)).toWord <+: (a' j).toWord ∧ (b' (j + 1)).toWord <:+ (b' j).toWord ∧
      (d1 (j + 1) = d1 j → d2 (j + 1) = d2 j → d3 (j + 1) = d3 j) := by
    intro j
    apply hcl (j + 1) (by omega) (a' j) (d1 j) (d2 j) (d3 j) (b' j)
    · exact (canTri_congr (hrel j) _ _ _).mpr (htri j)
    · rw [hx (j + 1), ← hx j]; exact hseam j
    · show ((sys (j + 1)).1 j (A * B)).toWord = _
      rw [hcanj]; exact hcan j
  let f : ℕ → ℕ := fun i => (a' i).toWord.length + (b' i).toWord.length
  have hf : ∀ i, f (i + 1) ≤ f i := fun i => by
    have := (step i).1.length_le; have := (step i).2.1.length_le; simp only [f]; omega
  obtain ⟨r0, hr0⟩ := nat_antitone_stable f hf
  have hall : ∀ k, a' (r0 + k) = a' r0 ∧ b' (r0 + k) = b' r0 ∧ d1 (r0 + k) = d1 r0 ∧
      d2 (r0 + k) = d2 r0 ∧ d3 (r0 + k) = d3 r0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨ha, hb, h1, h2, h3⟩ := ih
      obtain ⟨hp, hs, hd⟩ := step (r0 + k)
      have hfe : f (r0 + k + 1) = f (r0 + k) := by
        rw [hr0 (r0 + k + 1) (by omega), hr0 (r0 + k) (by omega)]
      have la := hp.length_le
      have lb := hs.length_le
      simp only [f] at hfe
      have ea : (a' (r0 + k + 1)).toWord = (a' (r0 + k)).toWord := hp.eq_of_length (by omega)
      have eb : (b' (r0 + k + 1)).toWord = (b' (r0 + k)).toWord := hs.eq_of_length (by omega)
      have e1 : d1 (r0 + k + 1) = d1 (r0 + k) := by
        apply FreeGroup.toWord_injective
        have s1 := (hseam (r0 + k + 1)).1
        have s0 := (hseam (r0 + k)).1
        rw [hx (r0 + k + 1), ea] at s1
        rw [hx (r0 + k)] at s0
        have := s1.symm.trans s0
        simpa using this
      have e2 : d2 (r0 + k + 1) = d2 (r0 + k) := by
        apply FreeGroup.toWord_injective
        have s1 := (hseam (r0 + k + 1)).2.1
        have s0 := (hseam (r0 + k)).2.1
        rw [hx (r0 + k + 1), eb] at s1
        rw [hx (r0 + k)] at s0
        have := s1.symm.trans s0
        simpa using this
      exact ⟨(FreeGroup.toWord_injective ea).trans ha, (FreeGroup.toWord_injective eb).trans hb,
        e1.trans h1, e2.trans h2, (hd e1 e2).trans h3⟩
  refine ⟨r0, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨ha, hb, -, -, h3⟩ := hall k
  apply FreeGroup.toWord_injective
  show ((sys (r0 + k)).1 (r0 + k) (A * B)).toWord = ((sys r0).1 r0 (A * B)).toWord
  rw [hcan, hcan, ha, hb, h3]


/-! ### Proposition 8.2 -/

lemma range_step (hT : Tower sys) (j : ℕ) : Set.range (cn sys (j + 1)) ⊆ Set.range (cn sys j) := by
  have h := (((hT.1 (j + 1)).2.2 (j + 1) (by omega)).2.2.2.2.2.2.2 (by omega)).1.2
  have e : (sys (j + 1)).1 j = cn sys j := (agree hT (j + 1)).1 j (by omega)
  have h' : Set.range ((sys (j + 1)).1 (j + 1)) ⊆ Set.range ((sys (j + 1)).1 j) := h
  rw [e] at h'
  exact h'

lemma range_chain (hT : Tower sys) {i j : ℕ} (h : i ≤ j) :
    Set.range (cn sys j) ⊆ Set.range (cn sys i) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (range_step hT _).trans ih

lemma cn_fix (hT : Tower sys) (i : ℕ) {W : F} (h : W ∈ Set.range (cn sys i)) : cn sys i W = W :=
  ((hT.1 i).2.2 i (by omega)).2.2.1.1 W h

lemma clo_mono (hT : Tower sys) {i j : ℕ} (h : i ≤ j) : Clo (sys i).2 i ≤ Clo (sys j).2 j := by
  rw [clo_eq hT, clo_eq hT]
  apply Subgroup.normalClosure_mono
  intro x hx
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
  obtain ⟨k, hk, hx⟩ := hx
  exact ⟨k, by omega, hx⟩

lemma cn_equiv (hT : Tower sys) (i : ℕ) (A : F) : cn sys i A * A⁻¹ ∈ Clo (sys i).2 i :=
  (ih8_top hT i _ _).mpr (cn_fix hT i ⟨A, rfl⟩)

/-- Corollary 3.5 in the limit. -/
lemma cor35 (hT : Tower sys) {s r : ℕ} (h : s ≤ r) (A B : F) :
    cn sys r (cn sys s A * B) = cn sys r (A * B) := by
  apply (ih8_top hT r _ _).mp
  have e : (cn sys s A * B) * (A * B)⁻¹ = cn sys s A * A⁻¹ := by group
  rw [e]
  exact clo_mono hT h (cn_equiv hT s A)

/-- Words of length at most one are canonical at every rank. -/
lemma short_fix (hT : Tower sys) (i : ℕ) (a : F) (ha : a.toWord.length ≤ 1) : cn sys i a = a := by
  apply rem88 hT i a
  intro p u k hp hu _
  have h1 := hu.length_le
  have h2 : 1 ≤ p.length := List.length_pos_iff.mpr hp
  omega

/-- Proposition 8.2: every word has a canonical form of some rank that is canonical at every rank. -/
lemma prop82 (hT : Tower sys) (A : F) : ∃ r0, ∀ i, cn sys r0 A ∈ Set.range (cn sys i) := by
  suffices h : ∀ L : List (Fin 2 × Bool), ∃ r0, ∀ i, cn sys r0 (FreeGroup.mk L) ∈ Set.range (cn sys i) by
    have := h A.toWord
    rwa [FreeGroup.mk_toWord] at this
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨0, fun i => ⟨1, ?_⟩⟩
    have e : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := rfl
    rw [e, short_fix hT i 1 (by simp), short_fix hT 0 1 (by simp)]
  | append_singleton L l ih =>
    obtain ⟨r1, h1⟩ := ih
    set g : F := FreeGroup.mk [l]
    have hg : g.toWord.length ≤ 1 := by
      simp [g, FreeGroup.toWord_mk, FreeGroup.reduce]
    have hgst : ∀ i, g ∈ Set.range (cn sys i) := fun i => ⟨g, short_fix hT i g hg⟩
    set S := cn sys r1 (FreeGroup.mk L)
    obtain ⟨r2, h2⟩ := lemma81 hT h1 hgst
    refine ⟨max r1 r2, fun i => ?_⟩
    have hsplit : FreeGroup.mk (L ++ [l]) = FreeGroup.mk L * g := (FreeGroup.mul_mk).symm
    rw [hsplit, ← cor35 hT (le_max_left r1 r2), h2 _ (le_max_right r1 r2)]
    rcases Nat.lt_or_ge i r2 with hi | hi
    · exact range_chain hT hi.le ⟨_, rfl⟩
    · rw [← h2 i hi]; exact ⟨_, rfl⟩

theorem H3a_holds : H3a := by
  intro sys hT A
  obtain ⟨r0, hr0⟩ := prop82 hT A
  refine ⟨r0, fun i hi => ⟨?_, fun j => hr0 j⟩⟩
  have := cor35 hT hi A 1
  rw [mul_one, mul_one] at this
  rw [← this, cn_fix hT i (hr0 i)]


/-! ### Cyclically reduced words -/

lemma isCycRed_of_cycRed {a : F} (h : CycRed a) : FreeGroup.IsCyclicallyReduced a.toWord := by
  refine ⟨FreeGroup.isReduced_toWord, fun x hx y hy hxy => ?_⟩
  rcases hw : a.toWord with _ | ⟨p, t⟩
  · rw [hw] at hx; simp at hx
  · rw [hw] at hx hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rcases List.eq_nil_or_concat t with rfl | ⟨l, q, rfl⟩
    · simp at hx; subst hx; rfl
    · rw [List.concat_eq_append, ← List.cons_append, List.getLast?_concat] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx
      by_contra hne
      exact h p q l (by rw [hw, List.concat_eq_append]) ⟨hxy.symm, fun e => hne e.symm⟩

lemma cycRed_of_isCycRed {b : F} (h : FreeGroup.IsCyclicallyReduced b.toWord) : CycRed b := by
  intro p q l hb ⟨h1, h2⟩
  have := h.2 q (by rw [hb, ← List.cons_append, List.getLast?_concat]; rfl) p (by rw [hb]; rfl) h1.symm
  exact h2 this.symm

lemma pow_mk_flatten (B : F) (m : ℕ) : B ^ m = FreeGroup.mk (List.replicate m B.toWord).flatten := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, List.replicate_succ', List.flatten_append, ← FreeGroup.mul_mk]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, FreeGroup.mk_toWord]

lemma cycRed_pow_toWord {a : F} (h : CycRed a) (m : ℕ) :
    (a ^ m).toWord = (List.replicate m a.toWord).flatten := by
  rw [pow_mk_flatten, FreeGroup.toWord_mk, ((isCycRed_of_cycRed h).flatten_replicate m).isReduced.reduce_eq]

lemma cycRed_pow {a : F} (h : CycRed a) (m : ℕ) : CycRed (a ^ m) := by
  apply cycRed_of_isCycRed
  rw [cycRed_pow_toWord h]
  exact (isCycRed_of_cycRed h).flatten_replicate m

lemma length_pow_of_cycRed {a : F} (h : CycRed a) (m : ℕ) :
    (a ^ m).toWord.length = m * a.toWord.length := by
  rw [cycRed_pow_toWord h]; simp

/-! ### Corollary 8.7 (plan; statements only) -/

lemma relDef_at (hT : Tower sys) (r : ℕ) : RelDef (sys r).1 (sys r).2 r :=
  ((hT.1 r).2.2 r (by omega)).1

lemma ih11_at (hT : Tower sys) (i : ℕ) : IH11 (sys i).1 (sys i).2 i :=
  ((hT.1 i).2.2 i (by omega)).2.2.2.2.1

lemma rl_zero (hT : Tower sys) : rl sys 0 = {1} := by
  have h := relDef_at hT 0
  simp only [RelDef, if_pos rfl] at h
  exact h

/-- Lemma 8.5: a primitive cyclically reduced word whose τ-th power occurs in canonical words of
every rank has its n-th power among the relators. -/
lemma lemma85 (hT : Tower sys) : ∀ (m : ℕ) (a : F), a.toWord.length = m → IsPrimitive a →
    CycRed a → (∀ i, ∃ C ∈ Set.range (cn sys i), (a ^ tau).toWord <:+: C.toWord) →
    ∃ r, a ^ nE ∈ rl sys r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a hm ha hcr hocc
  by_contra hnot
  push_neg at hnot
  let B : Set F := {b | IsPrimitive b ∧ CycRed b ∧ CycContains a (b ^ tau).toWord}
  have hBfin : B.Finite := by
    apply Set.Finite.subset ((List.finite_length_le (Fin 2 × Bool) m).preimage
      FreeGroup.toWord_injective.injOn)
    intro b hb
    obtain ⟨_, hbc, hcont⟩ := hb
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have := hcont.1
    rw [length_pow_of_cycRed hbc] at this
    unfold tau at this
    omega
  have hB : ∀ b ∈ B, ∃ j, b ^ nE ∈ rl sys j := by
    rintro b ⟨hbp, hbc, hcont⟩
    have hb1 : 1 ≤ b.toWord.length :=
      List.length_pos_iff.mpr (fun h => hbp.1 (FreeGroup.toWord_eq_nil_iff.mp h))
    have hlt : b.toWord.length < m := by
      have := hcont.1
      rw [length_pow_of_cycRed hbc] at this
      unfold tau at this
      omega
    apply ih b.toWord.length hlt b rfl hbp hbc
    intro i
    obtain ⟨C, hC, hsub⟩ := hocc i
    refine ⟨C, hC, ?_⟩
    have h2 : a.toWord ++ a.toWord <:+: (a ^ tau).toWord := by
      rw [cycRed_pow_toWord hcr]
      unfold tau
      exact ⟨[], (List.replicate 13 a.toWord).flatten, by simp [List.replicate_succ, List.append_assoc]⟩
    exact (hcont.2.trans h2).trans hsub
  choose! jb hjb using hB
  set M := hBfin.toFinset.sup jb
  set r := max 3 (M + 1) with hr
  have hr3 : 3 ≤ r := le_max_left _ _
  have hjr : ∀ b ∈ B, jb b < r := fun b hb => by
    have := Finset.le_sup (f := jb) (hBfin.mem_toFinset.mpr hb)
    omega
  have hnotU : ∀ s, (∀ j ≤ s, (sys s).2 j = rl sys j) → ∀ lo, a ^ nE ∉ RelU (sys s).2 lo s := by
    intro s hag lo hmem
    simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hmem
    obtain ⟨j, hj, hx⟩ := hmem
    rw [hag j hj.2] at hx
    exact hnot j hx
  apply hnot r
  have hdef := relDef_at hT r
  simp only [RelDef, if_neg (show r ≠ 0 by omega), if_neg (show r ≠ 1 by omega),
    if_neg (show r ≠ 2 by omega)] at hdef
  show a ^ nE ∈ (sys r).2 r
  rw [hdef]
  refine ⟨a, rfl, ?_, ha, ?_⟩
  · simp only [Cycl, if_neg (show r - 1 ≠ 0 by omega), Set.mem_setOf_eq]
    refine ⟨cycRed_pow hcr _, ?_, a, nE, by unfold nE; omega, rfl, ha, ?_⟩
    · obtain ⟨C, ⟨C0, rfl⟩, ⟨s, t, hst⟩⟩ := hocc (r - 1)
      have hnot' : a ^ nE ∉ RelU (sys (r - 1)).2 0 (r - 1) :=
        hnotU (r - 1) (fun j hj => (agree hT (r - 1)).2 j (by omega)) 0
      obtain ⟨D, ⟨D0, hD0⟩, hDw⟩ := ih11_at hT (r - 1) a s t s t ha hnot'
        ⟨cn sys (r - 1) C0, ⟨C0, rfl⟩, hst.symm⟩ ⟨cn sys (r - 1) C0, ⟨C0, rfl⟩, hst.symm⟩
        (nE * tau) (by unfold nE tau; omega)
      refine ⟨D, ⟨D0, ?_⟩, ?_⟩
      · rw [(agree hT r).1 (r - 1) (by omega)]; exact hD0
      · rw [hDw, ← pow_mul]
        exact ⟨s, t, rfl⟩
    · exact hnotU r (fun j hj => (agree hT r).2 j (by omega)) 0 ∘
        (fun h => by
          simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at h ⊢
          obtain ⟨j, hj, hx⟩ := h
          exact ⟨j, ⟨hj.1, by omega⟩, hx⟩)
  · intro b hb hbp hcont
    have hbc : CycRed b := by
      simp only [Cycl, if_pos rfl, Set.mem_setOf_eq] at hb
      exact hb
    have hbB : b ∈ B := ⟨hbp, hbc, hcont⟩
    have hjb_lt := hjr b hbB
    simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    refine ⟨jb b, ⟨?_, by omega⟩, ?_⟩
    · by_contra h0
      have hj0 : jb b = 0 := by omega
      have hmem := hjb b hbB
      rw [hj0, rl_zero hT] at hmem
      have h1 : b ^ nE = 1 := hmem
      exact hbp.1 ((pow_eq_one_iff.mp h1).resolve_right (by unfold nE; omega))
    · rw [(agree hT r).2 (jb b) (by omega)]
      exact hjb b hbB

/-! ### Tools for Proposition 8.6 -/

lemma pow_mem_iff_of_eqv {H : Subgroup F} [H.Normal] {x y : F} (h : x * y⁻¹ ∈ H) (n : ℕ) :
    x ^ n ∈ H ↔ y ^ n ∈ H := by
  have e : (QuotientGroup.mk x : F ⧸ H) = QuotientGroup.mk y := by
    rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]; exact h
  rw [← QuotientGroup.eq_one_iff (x ^ n), ← QuotientGroup.eq_one_iff (y ^ n),
    QuotientGroup.mk_pow, QuotientGroup.mk_pow, e]

lemma conj_pow_mem_iff {H : Subgroup F} [hN : H.Normal] (g x : F) (n : ℕ) :
    (g * x * g⁻¹) ^ n ∈ H ↔ x ^ n ∈ H := by
  rw [conj_pow]
  refine ⟨fun h => ?_, fun h => hN.conj_mem _ h g⟩
  have := hN.conj_mem _ h g⁻¹
  simpa [mul_assoc] using this

/-- Every nontrivial cyclically reduced word is a power of a primitive cyclically reduced word. -/
lemma primitive_root : ∀ (m : ℕ) (R : F), R.toWord.length = m → R ≠ 1 → CycRed R →
    ∃ (p : F) (k : ℕ), IsPrimitive p ∧ CycRed p ∧ 1 ≤ k ∧ R = p ^ k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro R hm hR hcr
  by_cases hp : IsPrimitive R
  · exact ⟨R, 1, hp, hcr, le_rfl, (pow_one R).symm⟩
  · have : ∃ (b : F) (q : ℕ), 2 ≤ q ∧ b ^ q = R := by
      by_contra hno
      push_neg at hno
      exact hp ⟨hR, fun b q hq => hno b q hq⟩
    obtain ⟨b, q, hq, rfl⟩ := this
    have hw := powWord' b (k := q) (by omega)
    set c := FreeGroup.reduceCyclically.conjugator b.toWord
    set B := FreeGroup.reduceCyclically b.toWord
    have hc : c = [] := by
      rcases hcl : c with _ | ⟨x, c'⟩
      · rfl
      · exfalso
        rw [hcl, FreeGroup.invRev_cons] at hw
        apply hcr x (x.1, !x.2) (c' ++ (List.replicate q B).flatten ++ FreeGroup.invRev c')
        · rw [hw]; simp [FreeGroup.invRev, List.append_assoc]
        · exact ⟨rfl, by cases x.2 <;> simp⟩
    have hbw : b.toWord = B := by
      have := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically b.toWord
      rw [← this]; simp [c, B] at hc ⊢; simp [hc]
    have hBc : FreeGroup.IsCyclicallyReduced B :=
      FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
    have hbc : CycRed b := cycRed_of_isCycRed (hbw ▸ hBc)
    have hb1 : b ≠ 1 := by rintro rfl; exact hR (one_pow q)
    have hblen : 1 ≤ b.toWord.length :=
      List.length_pos_iff.mpr (fun h => hb1 (FreeGroup.toWord_eq_nil_iff.mp h))
    have hlen : (b ^ q).toWord.length = q * b.toWord.length := length_pow_of_cycRed hbc q
    obtain ⟨p, k, hpp, hpc, hk, hbk⟩ :=
      ih b.toWord.length (by rw [← hm, hlen]; nlinarith) b rfl hb1 hbc
    exact ⟨p, k * q, hpp, hpc, Nat.one_le_iff_ne_zero.mpr (by positivity), by rw [hbk, pow_mul]⟩

lemma rl_disjoint (hT : Tower sys) {j i : ℕ} (h : j < i) : Disjoint (rl sys j) (rl sys i) := by
  have hd := ((hT.1 i).2.2 i (by omega)).2.1.2.2.1 j h
  rwa [(agree hT i).2 j (by omega)] at hd

/-- Past some rank, a fixed word contains no 45th power of a relator root of that rank. -/
lemma rank_cutoff (hT : Tower sys) (V : F) :
    ∃ r1, ∀ j, r1 ≤ j → ∀ a : F, a ^ nE ∈ rl sys j → ¬ (a ^ 45).toWord <:+: V.toWord := by
  let Cand : Set F := {a | (a ^ 45).toWord <:+: V.toWord}
  have hfin : Cand.Finite := by
    apply Set.Finite.subset ((List.finite_length_le (Fin 2 × Bool) V.toWord.length).preimage
      FreeGroup.toWord_injective.injOn)
    intro a ha
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have h1 := ha.length_le
    by_cases ha1 : a = 1
    · subst ha1; simp
    · rw [powWord' a (by norm_num)] at h1
      have hconj := congrArg List.length
        (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically a.toWord)
      have hR : FreeGroup.reduceCyclically a.toWord ≠ [] := by
        intro h
        apply ha1
        have e := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically a.toWord
        rw [h, List.append_nil] at e
        have e2 : FreeGroup.mk a.toWord = a := FreeGroup.mk_toWord
        rw [← e2, ← e, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel]
      have hR1 := List.length_pos_iff.mpr hR
      simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
        smul_eq_mul, length_invRev] at h1 hconj
      omega
  classical
  let ja : F → ℕ := fun a => if h : ∃ j, a ^ nE ∈ rl sys j then Nat.find h else 0
  refine ⟨hfin.toFinset.sup ja + 1, fun j hj a ha hinf => ?_⟩
  have haC : a ∈ Cand := hinf
  have hex : ∃ j, a ^ nE ∈ rl sys j := ⟨j, ha⟩
  have hle : ja a ≤ hfin.toFinset.sup ja := Finset.le_sup (hfin.mem_toFinset.mpr haC)
  have hjaa : ja a = Nat.find hex := dif_pos hex
  have hspec := Nat.find_spec hex
  rw [← hjaa] at hspec
  have hlt : ja a < j := by omega
  exact Set.disjoint_left.mp (rl_disjoint hT hlt) hspec ha

/-- Proposition 8.6: for every cyclically reduced W, W^n lies in ⟨⟨⋃ Rel_i⟩⟩. -/
lemma prop86 (hT : Tower sys) (W : F) (hW : CycRed W) :
    W ^ nE ∈ Subgroup.normalClosure (⋃ i, rl sys i) := by
  set H := Subgroup.normalClosure (⋃ i, rl sys i) with hHdef
  haveI : H.Normal := Subgroup.normalClosure_normal
  by_contra hWn
  have hcloH : ∀ i, Clo (sys i).2 i ≤ H := by
    intro i
    rw [clo_eq hT]
    apply Subgroup.normalClosure_mono
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx
    obtain ⟨j, _, hx⟩ := hx
    exact Set.mem_iUnion.mpr ⟨j, hx⟩
  obtain ⟨r0, hr0⟩ := prop82 hT W
  set A := cn sys r0 W with hAdef
  have hAW : A * W⁻¹ ∈ H := hcloH r0 (cn_equiv hT r0 W)
  have hAn : A ^ nE ∉ H := by rw [pow_mem_iff_of_eqv hAW]; exact hWn
  -- cyclic core of A
  set L := A.toWord
  set c := FreeGroup.reduceCyclically.conjugator L
  set RV := FreeGroup.reduceCyclically L
  have hconj := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically L
  have hLred : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  have hcred : FreeGroup.IsReduced c :=
    hLred.infix ⟨[], RV ++ FreeGroup.invRev c, by simpa [List.append_assoc] using hconj⟩
  have hRVc : FreeGroup.IsCyclicallyReduced RV :=
    FreeGroup.reduceCyclically.isCyclicallyReduced hLred
  set X : F := FreeGroup.mk c
  set V : F := FreeGroup.mk RV
  have hXw : X.toWord = c := by rw [FreeGroup.toWord_mk, hcred.reduce_eq]
  have hVw : V.toWord = RV := by rw [FreeGroup.toWord_mk, hRVc.isReduced.reduce_eq]
  have hAdec : A.toWord = X.toWord ++ V.toWord ++ (X⁻¹).toWord := by
    rw [FreeGroup.toWord_inv, hXw, hVw]; exact hconj.symm
  have hAeq : A = X * V * X⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, hconj]
    exact FreeGroup.mk_toWord.symm
  have hVc : CycRed V := cycRed_of_isCycRed (hVw ▸ hRVc)
  have hVn : V ^ nE ∉ H := by rw [← conj_pow_mem_iff X V nE, ← hAeq]; exact hAn
  -- ranks past which V contains no 45th power of a relator root
  obtain ⟨r1, hr1⟩ := rank_cutoff hT V
  -- IH 13 at rank r1
  have hIH13 := ((hT.1 r1).2.2 r1 (by omega)).2.2.2.2.2.2.1
  obtain ⟨K, M0, Wd, Z, At, g, hAt, hrep⟩ := hIH13 A (fun h => hAn (hcloH r1 h))
  -- Lemma 7.24 keeps the periodic part At at every higher rank
  have hpers : ∀ d, ∃ (T S : F) (γ M0' : ℕ), ∀ M, M0' ≤ M →
      (cn sys (r1 + d) (A ^ M)).toWord = T.toWord ++ (At ^ (M - γ)).toWord ++ S.toWord := by
    intro d
    induction d with
    | zero => exact ⟨Wd, Z, K, M0, hrep⟩
    | succ d ih =>
      obtain ⟨T, S, γ, M0', hTS⟩ := ih
      have hcl := (((hT.1 (r1 + d + 1)).2.2 (r1 + d + 1) (by omega)).2.2.2.2.2.2.2 (by omega)).2.2.1
      have hcanj : (sys (r1 + d + 1)).1 (r1 + d + 1 - 1) = cn sys (r1 + d) := by
        rw [show r1 + d + 1 - 1 = r1 + d by omega]
        exact (agree hT (r1 + d + 1)).1 _ (by omega)
      have hrelj : (sys (r1 + d + 1)).2 (r1 + d + 1) = rl sys (r1 + d + 1) :=
        (agree hT (r1 + d + 1)).2 _ (by omega)
      obtain ⟨-, T', S', γ', M0'', hnew⟩ := hcl A X V At T S γ M0' hAdec
        (by show A ∈ Set.range ((sys (r1 + d + 1)).1 (r1 + d + 1 - 1)); rw [hcanj]; exact hr0 _)
        hVc
        (by
          intro a ha
          rw [hrelj] at ha
          have := hr1 (r1 + d + 1) (by omega) a ha
          rwa [show 3 * tau = 45 from rfl])
        (fun h => hVn (hcloH _ h))
        (by intro K' hK'; rw [hcanj]; exact hTS K' hK')
      exact ⟨T', S', γ', M0'', hnew⟩
  have hAtA : At ^ nE ∈ H ↔ A ^ nE ∈ H := by
    rw [pow_mem_iff_of_eqv (hcloH r1 hAt), conj_pow_mem_iff]
  apply hAn
  rw [← hAtA]
  by_cases hAt1 : At = 1
  · rw [hAt1, one_pow]; exact one_mem H
  -- cyclic core of At and its primitive root
  set LA := At.toWord
  set cA := FreeGroup.reduceCyclically.conjugator LA
  set RA := FreeGroup.reduceCyclically LA
  have hconjA := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically LA
  have hRAc : FreeGroup.IsCyclicallyReduced RA :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  set P : F := FreeGroup.mk RA
  have hPw : P.toWord = RA := by rw [FreeGroup.toWord_mk, hRAc.isReduced.reduce_eq]
  have hPc : CycRed P := cycRed_of_isCycRed (hPw ▸ hRAc)
  have hAtEq : At = FreeGroup.mk cA * P * (FreeGroup.mk cA)⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, hconjA]
    exact FreeGroup.mk_toWord.symm
  have hP1 : P ≠ 1 := by
    intro h
    apply hAt1
    rw [hAtEq, h, mul_one, mul_inv_cancel]
  obtain ⟨p, k, hpp, hpc, hk, hPk⟩ := primitive_root _ P rfl hP1 hPc
  have hocc : ∀ i, ∃ C ∈ Set.range (cn sys i), (p ^ tau).toWord <:+: C.toWord := by
    intro i
    obtain ⟨T, S, γ, M0', hTS⟩ := hpers i
    refine ⟨cn sys (r1 + i) (A ^ (M0' + γ + 15)),
      range_chain hT (show i ≤ r1 + i by omega) ⟨_, rfl⟩, ?_⟩
    rw [hTS _ (by omega)]
    have h15 : 15 ≤ M0' + γ + 15 - γ := by omega
    have hAtM := powWord' At (k := M0' + γ + 15 - γ) (by omega)
    have hPM : (List.replicate (M0' + γ + 15 - γ) RA).flatten =
        (p ^ (k * (M0' + γ + 15 - γ))).toWord := by
      rw [← hPw, ← cycRed_pow_toWord hPc, hPk, ← pow_mul]
    have hkm : 15 ≤ k * (M0' + γ + 15 - γ) := le_trans h15 (Nat.le_mul_of_pos_left _ hk)
    have hp15 : (p ^ tau).toWord <+: (p ^ (k * (M0' + γ + 15 - γ))).toWord := by
      rw [cycRed_pow_toWord hpc, cycRed_pow_toWord hpc]
      obtain ⟨e, he⟩ : ∃ e, k * (M0' + γ + 15 - γ) = tau + e := ⟨_, (Nat.add_sub_cancel' hkm).symm⟩
      rw [he, List.replicate_add, List.flatten_append]
      exact List.prefix_append _ _
    have hin : (p ^ tau).toWord <:+: (At ^ (M0' + γ + 15 - γ)).toWord := by
      rw [hAtM, hPM]
      exact hp15.isInfix.trans (List.infix_append _ _ _)
    exact hin.trans (List.infix_append _ _ _)
  obtain ⟨s, hs⟩ := lemma85 hT _ p rfl hpp hpc hocc
  have hpH : p ^ nE ∈ H := Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨s, hs⟩)
  have hPH : P ^ nE ∈ H := by
    rw [hPk, ← pow_mul, mul_comm, pow_mul]
    exact Subgroup.pow_mem _ hpH k
  rw [hAtEq, conj_pow_mem_iff]
  exact hPH

/-- Corollary 8.7 (the inclusion used), from Proposition 8.6 by conjugating to the cyclic core. -/
lemma cor87 (hT : Tower sys) (w : F) : w ^ nE ∈ Subgroup.normalClosure (⋃ i, rl sys i) := by
  set L := w.toWord
  set c := FreeGroup.reduceCyclically.conjugator L
  set R := FreeGroup.reduceCyclically L
  have hconj := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically L
  have hRc : FreeGroup.IsCyclicallyReduced R :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hw : w = FreeGroup.mk c * FreeGroup.mk R * (FreeGroup.mk c)⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, hconj]
    exact FreeGroup.mk_toWord.symm
  have hW : CycRed (FreeGroup.mk R) := by
    intro p q l h ⟨h1, h2⟩
    rw [FreeGroup.toWord_mk, hRc.isReduced.reduce_eq] at h
    have := hRc.2 q (by rw [h, ← List.cons_append, List.getLast?_concat]; rfl) p (by rw [h]; rfl) h1.symm
    exact h2 this.symm
  have h := prop86 hT (FreeGroup.mk R) hW
  have := (Subgroup.normalClosure_normal).conj_mem _ h (FreeGroup.mk c)
  rw [hw, conj_pow]
  exact this

end Glue

theorem H3_of_split (ha : H3a) (hb : H3b) : ∀ sys, Tower sys → Target :=
  fun sys hT => limit_glue hT (hb sys hT (ha sys hT))

theorem H3b_holds : H3b := fun _ hT _ w => cor87 hT w

/-- The limit piece of the level-2 split: a compatible tower of stages yields the target. -/
theorem limit_holds : ∀ sys, Tower sys → Target := H3_of_split H3a_holds H3b_holds

end ART


namespace L2Test

def Target : Prop :=
  (let N := Subgroup.normalClosure {y : FreeGroup (Fin 2) |
      ∃ x : FreeGroup (Fin 2), y = x ^ 667}
    ∀ a b : FreeGroup (Fin 2),
      (∀ (p u : List (Fin 2 × Bool)) (k : ℕ), p ≠ [] → u <:+: a.toWord →
        u <:+: (List.replicate k p).flatten → u.length ≤ 256 * p.length) →
      (∀ (p u : List (Fin 2 × Bool)) (k : ℕ), p ≠ [] → u <:+: b.toWord →
        u <:+: (List.replicate k p).flatten → u.length ≤ 256 * p.length) →
      QuotientGroup.mk' N a = QuotientGroup.mk' N b → a = b)

/-- Base (Proposition 4.1): the rank-0 data satisfy the stage-1 induction hypothesis. -/
def H1 : Prop :=
  ∀ Stage : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop, Stage = (
    let IsPrimitive : FreeGroup (Fin 2) → Prop := fun a =>
      a ≠ 1 ∧ ∀ (b : FreeGroup (Fin 2)) (m : ℕ), 2 ≤ m → b ^ m ≠ a
    let CycRed : FreeGroup (Fin 2) → Prop := fun a =>
      ∀ (p q : Fin 2 × Bool) (l : List (Fin 2 × Bool)), a.toWord = p :: (l ++ [q]) → ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)
    let CycContains : FreeGroup (Fin 2) → List (Fin 2 × Bool) → Prop := fun x u =>
      u.length ≤ x.toWord.length ∧ u <:+: x.toWord ++ x.toWord
    let Clo : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Subgroup (FreeGroup (Fin 2)) := fun Rel i =>
      Subgroup.normalClosure (⋃ j ∈ Finset.range (i + 1), Rel j)
    let RelU : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → Set (FreeGroup (Fin 2)) := fun Rel lo hi => ⋃ j ∈ Finset.Icc lo hi, Rel j
    let Can : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2)) := fun can i => Set.range (can i)
    let Cycl : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Set (FreeGroup (Fin 2)) := fun can Rel i =>
      if i = 0 then {A | CycRed A} else
      {A | CycRed A ∧ (∃ B ∈ Can can i, (A ^ 15).toWord <:+: B.toWord) ∧
           ∃ (A1 : FreeGroup (Fin 2)) (K : ℕ), 1 ≤ K ∧ A = A1 ^ K ∧ IsPrimitive A1 ∧ A1 ^ 667 ∉ RelU Rel 0 i}
    let RelDef : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel r =>
      if r = 0 then Rel 0 = {1}
      else if r = 1 then Rel 1 = {y | ∃ x : FreeGroup (Fin 2), y = x ^ 667 ∧ y ∈ Cycl can Rel 0 ∧ x.toWord.length = 1}
      else if r = 2 then Rel 2 = {y | ∃ x : FreeGroup (Fin 2), y = x ^ 667 ∧ y ∈ Cycl can Rel 1 ∧ IsPrimitive x ∧
          1 < x.toWord.length ∧ ∀ a ∈ Cycl can Rel 0, a ≠ 1 → ¬ CycContains x (a ^ 15).toWord}
      else Rel r = {y | ∃ x : FreeGroup (Fin 2), y = x ^ 667 ∧ y ∈ Cycl can Rel (r - 1) ∧ IsPrimitive x ∧
          ∀ a ∈ Cycl can Rel 0, IsPrimitive a → CycContains x (a ^ 15).toWord →
            a ^ 667 ∈ RelU Rel 1 (r - 1)}
    let IH12 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → ℕ → Prop := fun can i =>
      (∀ A, can i A = can i (can (i - 1) A)) ∧ Can can i ⊆ Can can (i - 1)
    let IH3 : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun Rel i =>
      (∀ y ∈ Rel i, y⁻¹ ∈ Rel i) ∧
      (∀ y ∈ Rel i, ∀ s t, y.toWord = s ++ t → FreeGroup.mk (t ++ s) ∈ Rel i) ∧
      (∀ j < i, Disjoint (Rel j) (Rel i)) ∧
      (1 ≤ i → ∀ y ∈ Rel i, ∃ w : FreeGroup (Fin 2), IsPrimitive w ∧ y = w ^ 667)
    let IH4 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A ∈ Can can (i - 1),
        (∀ (a : FreeGroup (Fin 2)) (k : ℤ) (u : List (Fin 2 × Bool)), a ^ 667 ∈ Rel i → u <:+: A.toWord →
          u <:+: (a ^ k).toWord → 2 * u.length ≤ 513 * a.toWord.length) →
        A ∈ Can can i
    let IH5 : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → Prop := fun Rel i j =>
      ∀ (x y : FreeGroup (Fin 2)) (c : List (Fin 2 × Bool)), x ^ 667 ∈ Rel i → y ^ 667 ∈ Rel j → x ^ 667 ≠ y ^ 667 →
        c <+: (x ^ 667).toWord → c <+: (y ^ 667).toWord →
        (i < j → c.length < 2 * y.toWord.length) ∧
        (i = j → x.toWord.length ≤ y.toWord.length →
          c.length < min (16 * x.toWord.length) (2 * y.toWord.length))
    let IH6789 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      (∀ A ∈ Can can i, can i A = A) ∧
      (∀ A, can i A⁻¹ = (can i A)⁻¹) ∧
      (∀ A B, A * B⁻¹ ∈ Clo Rel i ↔ can i A = can i B) ∧
      (∀ A ∈ Can can i, ∀ u, u ≠ [] → u <:+: A.toWord → FreeGroup.mk u ∉ Clo Rel i)
    let FreeMod : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → FreeGroup (Fin 2) → Prop := fun Rel α i A =>
      ∀ a : FreeGroup (Fin 2), IsPrimitive a → a ^ 667 ∉ RelU Rel 1 i → ¬ (a ^ α).toWord <:+: A.toWord
    let CanTri : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop := fun Rel i D1 D2 D3 =>
      FreeMod Rel 15 (i + 1) D1 ∧ FreeMod Rel 15 (i + 1) D2 ∧ FreeMod Rel 15 (i + 1) D3 ∧
      D1 * D2 * D3⁻¹ ∈ Clo Rel i
    let Seam : FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop :=
      fun A B A' D1 D2 B' X =>
      A.toWord = A'.toWord ++ D1.toWord ++ X.toWord ∧
      B.toWord = (X⁻¹).toWord ++ D2.toWord ++ B'.toWord ∧
      ∀ (l r : List (Fin 2 × Bool)) (p q : Fin 2 × Bool),
        A'.toWord ++ D1.toWord = l ++ [p] → D2.toWord ++ B'.toWord = q :: r → ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)
    let IH10 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A ∈ Can can i, ∀ B ∈ Can can i,
        ∃ A' D1 D2 D3 B' X : FreeGroup (Fin 2), CanTri Rel i D1 D2 D3 ∧ Seam A B A' D1 D2 B' X ∧
          (can i (A * B)).toWord = A'.toWord ++ D3.toWord ++ B'.toWord ∧
          (1 ≤ i → ∀ A'' E1 E2 E3 B'' : FreeGroup (Fin 2), CanTri Rel (i - 1) E1 E2 E3 → Seam A B A'' E1 E2 B'' X →
            (can (i - 1) (A * B)).toWord = A''.toWord ++ E3.toWord ++ B''.toWord →
            A'.toWord <+: A''.toWord ∧ B'.toWord <:+ B''.toWord ∧ (D1 = E1 → D2 = E2 → D3 = E3))
    let IH11 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ (A : FreeGroup (Fin 2)) (l1 r1 l2 r2 : List (Fin 2 × Bool)), IsPrimitive A → A ^ 667 ∉ RelU Rel 0 i →
        (∃ C ∈ Can can i, C.toWord = l1 ++ (A ^ 15).toWord ++ r1) →
        (∃ C ∈ Can can i, C.toWord = l2 ++ (A ^ 15).toWord ++ r2) →
        ∀ N, 15 ≤ N → ∃ C ∈ Can can i, C.toWord = l1 ++ (A ^ N).toWord ++ r2
    let IH12p : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A ∈ Can can i, ∀ a1 : List (Fin 2 × Bool), a1 <+: A.toWord →
        ∃ A1' D1 D3 : FreeGroup (Fin 2), CanTri Rel i D1 1 D3 ∧ a1 = A1'.toWord ++ D1.toWord ∧
          (can i (FreeGroup.mk a1)).toWord = A1'.toWord ++ D3.toWord
    let IH13 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A : FreeGroup (Fin 2), A ^ 667 ∉ Clo Rel i →
        ∃ (K M0 : ℕ) (W Z At g : FreeGroup (Fin 2)), At * (g * A * g⁻¹)⁻¹ ∈ Clo Rel i ∧
          ∀ M, M0 ≤ M → (can i (A ^ M)).toWord = W.toWord ++ (At ^ (M - K)).toWord ++ Z.toWord
    let FreeRank : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → FreeGroup (Fin 2) → Prop := fun Rel α i A =>
      ∀ a : FreeGroup (Fin 2), a ^ 667 ∈ Rel i → ¬ (a ^ α).toWord <:+: A.toWord
    let IH13s : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ (A X W At T S : FreeGroup (Fin 2)) (γ M0 : ℕ),
        A.toWord = X.toWord ++ W.toWord ++ (X⁻¹).toWord → A ∈ Can can (i - 1) → CycRed W →
        FreeRank Rel 45 i W → W ^ 667 ∉ Clo Rel i →
        (∀ K, M0 ≤ K → (can (i - 1) (A ^ K)).toWord = T.toWord ++ (At ^ (K - γ)).toWord ++ S.toWord) →
        (∀ N, 1 ≤ N → FreeRank Rel 166 i (At ^ N)) ∧
        ∃ (T' S' : FreeGroup (Fin 2)) (γ' M0' : ℕ), ∀ K, M0' ≤ K →
          (can i (A ^ K)).toWord = T'.toWord ++ (At ^ (K - γ')).toWord ++ S'.toWord
    let Stage : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel r =>
      (∀ A, can 0 A = A) ∧ RelDef can Rel r ∧
      ∀ i < r, RelDef can Rel i ∧ IH3 Rel i ∧ IH6789 can Rel i ∧ IH10 can Rel i ∧
        IH11 can Rel i ∧ IH12p can Rel i ∧ IH13 can Rel i ∧
        (1 ≤ i → IH12 can i ∧ IH4 can Rel i ∧ IH13s can Rel i ∧ ∀ j, i ≤ j → j < r → IH5 Rel i j)
    Stage) →
  ∃ (can : ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) (Rel : ℕ → Set (FreeGroup (Fin 2))), Stage can Rel 1

/-- Step (Sections 4–7): a system satisfying IH 1–13 below rank r extends to rank r + 1. -/
def H2 : Prop :=
  ∀ Stage : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop, Stage = (
    let IsPrimitive : FreeGroup (Fin 2) → Prop := fun a =>
      a ≠ 1 ∧ ∀ (b : FreeGroup (Fin 2)) (m : ℕ), 2 ≤ m → b ^ m ≠ a
    let CycRed : FreeGroup (Fin 2) → Prop := fun a =>
      ∀ (p q : Fin 2 × Bool) (l : List (Fin 2 × Bool)), a.toWord = p :: (l ++ [q]) → ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)
    let CycContains : FreeGroup (Fin 2) → List (Fin 2 × Bool) → Prop := fun x u =>
      u.length ≤ x.toWord.length ∧ u <:+: x.toWord ++ x.toWord
    let Clo : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Subgroup (FreeGroup (Fin 2)) := fun Rel i =>
      Subgroup.normalClosure (⋃ j ∈ Finset.range (i + 1), Rel j)
    let RelU : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → Set (FreeGroup (Fin 2)) := fun Rel lo hi => ⋃ j ∈ Finset.Icc lo hi, Rel j
    let Can : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2)) := fun can i => Set.range (can i)
    let Cycl : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Set (FreeGroup (Fin 2)) := fun can Rel i =>
      if i = 0 then {A | CycRed A} else
      {A | CycRed A ∧ (∃ B ∈ Can can i, (A ^ 15).toWord <:+: B.toWord) ∧
           ∃ (A1 : FreeGroup (Fin 2)) (K : ℕ), 1 ≤ K ∧ A = A1 ^ K ∧ IsPrimitive A1 ∧ A1 ^ 667 ∉ RelU Rel 0 i}
    let RelDef : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel r =>
      if r = 0 then Rel 0 = {1}
      else if r = 1 then Rel 1 = {y | ∃ x : FreeGroup (Fin 2), y = x ^ 667 ∧ y ∈ Cycl can Rel 0 ∧ x.toWord.length = 1}
      else if r = 2 then Rel 2 = {y | ∃ x : FreeGroup (Fin 2), y = x ^ 667 ∧ y ∈ Cycl can Rel 1 ∧ IsPrimitive x ∧
          1 < x.toWord.length ∧ ∀ a ∈ Cycl can Rel 0, a ≠ 1 → ¬ CycContains x (a ^ 15).toWord}
      else Rel r = {y | ∃ x : FreeGroup (Fin 2), y = x ^ 667 ∧ y ∈ Cycl can Rel (r - 1) ∧ IsPrimitive x ∧
          ∀ a ∈ Cycl can Rel 0, IsPrimitive a → CycContains x (a ^ 15).toWord →
            a ^ 667 ∈ RelU Rel 1 (r - 1)}
    let IH12 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → ℕ → Prop := fun can i =>
      (∀ A, can i A = can i (can (i - 1) A)) ∧ Can can i ⊆ Can can (i - 1)
    let IH3 : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun Rel i =>
      (∀ y ∈ Rel i, y⁻¹ ∈ Rel i) ∧
      (∀ y ∈ Rel i, ∀ s t, y.toWord = s ++ t → FreeGroup.mk (t ++ s) ∈ Rel i) ∧
      (∀ j < i, Disjoint (Rel j) (Rel i)) ∧
      (1 ≤ i → ∀ y ∈ Rel i, ∃ w : FreeGroup (Fin 2), IsPrimitive w ∧ y = w ^ 667)
    let IH4 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A ∈ Can can (i - 1),
        (∀ (a : FreeGroup (Fin 2)) (k : ℤ) (u : List (Fin 2 × Bool)), a ^ 667 ∈ Rel i → u <:+: A.toWord →
          u <:+: (a ^ k).toWord → 2 * u.length ≤ 513 * a.toWord.length) →
        A ∈ Can can i
    let IH5 : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → Prop := fun Rel i j =>
      ∀ (x y : FreeGroup (Fin 2)) (c : List (Fin 2 × Bool)), x ^ 667 ∈ Rel i → y ^ 667 ∈ Rel j → x ^ 667 ≠ y ^ 667 →
        c <+: (x ^ 667).toWord → c <+: (y ^ 667).toWord →
        (i < j → c.length < 2 * y.toWord.length) ∧
        (i = j → x.toWord.length ≤ y.toWord.length →
          c.length < min (16 * x.toWord.length) (2 * y.toWord.length))
    let IH6789 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      (∀ A ∈ Can can i, can i A = A) ∧
      (∀ A, can i A⁻¹ = (can i A)⁻¹) ∧
      (∀ A B, A * B⁻¹ ∈ Clo Rel i ↔ can i A = can i B) ∧
      (∀ A ∈ Can can i, ∀ u, u ≠ [] → u <:+: A.toWord → FreeGroup.mk u ∉ Clo Rel i)
    let FreeMod : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → FreeGroup (Fin 2) → Prop := fun Rel α i A =>
      ∀ a : FreeGroup (Fin 2), IsPrimitive a → a ^ 667 ∉ RelU Rel 1 i → ¬ (a ^ α).toWord <:+: A.toWord
    let CanTri : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop := fun Rel i D1 D2 D3 =>
      FreeMod Rel 15 (i + 1) D1 ∧ FreeMod Rel 15 (i + 1) D2 ∧ FreeMod Rel 15 (i + 1) D3 ∧
      D1 * D2 * D3⁻¹ ∈ Clo Rel i
    let Seam : FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop :=
      fun A B A' D1 D2 B' X =>
      A.toWord = A'.toWord ++ D1.toWord ++ X.toWord ∧
      B.toWord = (X⁻¹).toWord ++ D2.toWord ++ B'.toWord ∧
      ∀ (l r : List (Fin 2 × Bool)) (p q : Fin 2 × Bool),
        A'.toWord ++ D1.toWord = l ++ [p] → D2.toWord ++ B'.toWord = q :: r → ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)
    let IH10 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A ∈ Can can i, ∀ B ∈ Can can i,
        ∃ A' D1 D2 D3 B' X : FreeGroup (Fin 2), CanTri Rel i D1 D2 D3 ∧ Seam A B A' D1 D2 B' X ∧
          (can i (A * B)).toWord = A'.toWord ++ D3.toWord ++ B'.toWord ∧
          (1 ≤ i → ∀ A'' E1 E2 E3 B'' : FreeGroup (Fin 2), CanTri Rel (i - 1) E1 E2 E3 → Seam A B A'' E1 E2 B'' X →
            (can (i - 1) (A * B)).toWord = A''.toWord ++ E3.toWord ++ B''.toWord →
            A'.toWord <+: A''.toWord ∧ B'.toWord <:+ B''.toWord ∧ (D1 = E1 → D2 = E2 → D3 = E3))
    let IH11 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ (A : FreeGroup (Fin 2)) (l1 r1 l2 r2 : List (Fin 2 × Bool)), IsPrimitive A → A ^ 667 ∉ RelU Rel 0 i →
        (∃ C ∈ Can can i, C.toWord = l1 ++ (A ^ 15).toWord ++ r1) →
        (∃ C ∈ Can can i, C.toWord = l2 ++ (A ^ 15).toWord ++ r2) →
        ∀ N, 15 ≤ N → ∃ C ∈ Can can i, C.toWord = l1 ++ (A ^ N).toWord ++ r2
    let IH12p : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A ∈ Can can i, ∀ a1 : List (Fin 2 × Bool), a1 <+: A.toWord →
        ∃ A1' D1 D3 : FreeGroup (Fin 2), CanTri Rel i D1 1 D3 ∧ a1 = A1'.toWord ++ D1.toWord ∧
          (can i (FreeGroup.mk a1)).toWord = A1'.toWord ++ D3.toWord
    let IH13 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A : FreeGroup (Fin 2), A ^ 667 ∉ Clo Rel i →
        ∃ (K M0 : ℕ) (W Z At g : FreeGroup (Fin 2)), At * (g * A * g⁻¹)⁻¹ ∈ Clo Rel i ∧
          ∀ M, M0 ≤ M → (can i (A ^ M)).toWord = W.toWord ++ (At ^ (M - K)).toWord ++ Z.toWord
    let FreeRank : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → FreeGroup (Fin 2) → Prop := fun Rel α i A =>
      ∀ a : FreeGroup (Fin 2), a ^ 667 ∈ Rel i → ¬ (a ^ α).toWord <:+: A.toWord
    let IH13s : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ (A X W At T S : FreeGroup (Fin 2)) (γ M0 : ℕ),
        A.toWord = X.toWord ++ W.toWord ++ (X⁻¹).toWord → A ∈ Can can (i - 1) → CycRed W →
        FreeRank Rel 45 i W → W ^ 667 ∉ Clo Rel i →
        (∀ K, M0 ≤ K → (can (i - 1) (A ^ K)).toWord = T.toWord ++ (At ^ (K - γ)).toWord ++ S.toWord) →
        (∀ N, 1 ≤ N → FreeRank Rel 166 i (At ^ N)) ∧
        ∃ (T' S' : FreeGroup (Fin 2)) (γ' M0' : ℕ), ∀ K, M0' ≤ K →
          (can i (A ^ K)).toWord = T'.toWord ++ (At ^ (K - γ')).toWord ++ S'.toWord
    let Stage : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel r =>
      (∀ A, can 0 A = A) ∧ RelDef can Rel r ∧
      ∀ i < r, RelDef can Rel i ∧ IH3 Rel i ∧ IH6789 can Rel i ∧ IH10 can Rel i ∧
        IH11 can Rel i ∧ IH12p can Rel i ∧ IH13 can Rel i ∧
        (1 ≤ i → IH12 can i ∧ IH4 can Rel i ∧ IH13s can Rel i ∧ ∀ j, i ≤ j → j < r → IH5 Rel i j)
    Stage) →
  ∀ (r : ℕ) (can : ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) (Rel : ℕ → Set (FreeGroup (Fin 2))), 1 ≤ r → Stage can Rel r →
    ∃ (can' : ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) (Rel' : ℕ → Set (FreeGroup (Fin 2))),
      (∀ i < r, can' i = can i) ∧ (∀ i ≤ r, Rel' i = Rel i) ∧ Stage can' Rel' (r + 1)

/-- Limit (Section 8 with Remark 8.8): a compatible tower of stages yields the separation
statement. -/
def H3 : Prop :=
  ∀ Stage : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop, Stage = (
    let IsPrimitive : FreeGroup (Fin 2) → Prop := fun a =>
      a ≠ 1 ∧ ∀ (b : FreeGroup (Fin 2)) (m : ℕ), 2 ≤ m → b ^ m ≠ a
    let CycRed : FreeGroup (Fin 2) → Prop := fun a =>
      ∀ (p q : Fin 2 × Bool) (l : List (Fin 2 × Bool)), a.toWord = p :: (l ++ [q]) → ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)
    let CycContains : FreeGroup (Fin 2) → List (Fin 2 × Bool) → Prop := fun x u =>
      u.length ≤ x.toWord.length ∧ u <:+: x.toWord ++ x.toWord
    let Clo : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Subgroup (FreeGroup (Fin 2)) := fun Rel i =>
      Subgroup.normalClosure (⋃ j ∈ Finset.range (i + 1), Rel j)
    let RelU : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → Set (FreeGroup (Fin 2)) := fun Rel lo hi => ⋃ j ∈ Finset.Icc lo hi, Rel j
    let Can : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2)) := fun can i => Set.range (can i)
    let Cycl : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Set (FreeGroup (Fin 2)) := fun can Rel i =>
      if i = 0 then {A | CycRed A} else
      {A | CycRed A ∧ (∃ B ∈ Can can i, (A ^ 15).toWord <:+: B.toWord) ∧
           ∃ (A1 : FreeGroup (Fin 2)) (K : ℕ), 1 ≤ K ∧ A = A1 ^ K ∧ IsPrimitive A1 ∧ A1 ^ 667 ∉ RelU Rel 0 i}
    let RelDef : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel r =>
      if r = 0 then Rel 0 = {1}
      else if r = 1 then Rel 1 = {y | ∃ x : FreeGroup (Fin 2), y = x ^ 667 ∧ y ∈ Cycl can Rel 0 ∧ x.toWord.length = 1}
      else if r = 2 then Rel 2 = {y | ∃ x : FreeGroup (Fin 2), y = x ^ 667 ∧ y ∈ Cycl can Rel 1 ∧ IsPrimitive x ∧
          1 < x.toWord.length ∧ ∀ a ∈ Cycl can Rel 0, a ≠ 1 → ¬ CycContains x (a ^ 15).toWord}
      else Rel r = {y | ∃ x : FreeGroup (Fin 2), y = x ^ 667 ∧ y ∈ Cycl can Rel (r - 1) ∧ IsPrimitive x ∧
          ∀ a ∈ Cycl can Rel 0, IsPrimitive a → CycContains x (a ^ 15).toWord →
            a ^ 667 ∈ RelU Rel 1 (r - 1)}
    let IH12 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → ℕ → Prop := fun can i =>
      (∀ A, can i A = can i (can (i - 1) A)) ∧ Can can i ⊆ Can can (i - 1)
    let IH3 : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun Rel i =>
      (∀ y ∈ Rel i, y⁻¹ ∈ Rel i) ∧
      (∀ y ∈ Rel i, ∀ s t, y.toWord = s ++ t → FreeGroup.mk (t ++ s) ∈ Rel i) ∧
      (∀ j < i, Disjoint (Rel j) (Rel i)) ∧
      (1 ≤ i → ∀ y ∈ Rel i, ∃ w : FreeGroup (Fin 2), IsPrimitive w ∧ y = w ^ 667)
    let IH4 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A ∈ Can can (i - 1),
        (∀ (a : FreeGroup (Fin 2)) (k : ℤ) (u : List (Fin 2 × Bool)), a ^ 667 ∈ Rel i → u <:+: A.toWord →
          u <:+: (a ^ k).toWord → 2 * u.length ≤ 513 * a.toWord.length) →
        A ∈ Can can i
    let IH5 : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → Prop := fun Rel i j =>
      ∀ (x y : FreeGroup (Fin 2)) (c : List (Fin 2 × Bool)), x ^ 667 ∈ Rel i → y ^ 667 ∈ Rel j → x ^ 667 ≠ y ^ 667 →
        c <+: (x ^ 667).toWord → c <+: (y ^ 667).toWord →
        (i < j → c.length < 2 * y.toWord.length) ∧
        (i = j → x.toWord.length ≤ y.toWord.length →
          c.length < min (16 * x.toWord.length) (2 * y.toWord.length))
    let IH6789 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      (∀ A ∈ Can can i, can i A = A) ∧
      (∀ A, can i A⁻¹ = (can i A)⁻¹) ∧
      (∀ A B, A * B⁻¹ ∈ Clo Rel i ↔ can i A = can i B) ∧
      (∀ A ∈ Can can i, ∀ u, u ≠ [] → u <:+: A.toWord → FreeGroup.mk u ∉ Clo Rel i)
    let FreeMod : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → FreeGroup (Fin 2) → Prop := fun Rel α i A =>
      ∀ a : FreeGroup (Fin 2), IsPrimitive a → a ^ 667 ∉ RelU Rel 1 i → ¬ (a ^ α).toWord <:+: A.toWord
    let CanTri : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop := fun Rel i D1 D2 D3 =>
      FreeMod Rel 15 (i + 1) D1 ∧ FreeMod Rel 15 (i + 1) D2 ∧ FreeMod Rel 15 (i + 1) D3 ∧
      D1 * D2 * D3⁻¹ ∈ Clo Rel i
    let Seam : FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop :=
      fun A B A' D1 D2 B' X =>
      A.toWord = A'.toWord ++ D1.toWord ++ X.toWord ∧
      B.toWord = (X⁻¹).toWord ++ D2.toWord ++ B'.toWord ∧
      ∀ (l r : List (Fin 2 × Bool)) (p q : Fin 2 × Bool),
        A'.toWord ++ D1.toWord = l ++ [p] → D2.toWord ++ B'.toWord = q :: r → ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)
    let IH10 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A ∈ Can can i, ∀ B ∈ Can can i,
        ∃ A' D1 D2 D3 B' X : FreeGroup (Fin 2), CanTri Rel i D1 D2 D3 ∧ Seam A B A' D1 D2 B' X ∧
          (can i (A * B)).toWord = A'.toWord ++ D3.toWord ++ B'.toWord ∧
          (1 ≤ i → ∀ A'' E1 E2 E3 B'' : FreeGroup (Fin 2), CanTri Rel (i - 1) E1 E2 E3 → Seam A B A'' E1 E2 B'' X →
            (can (i - 1) (A * B)).toWord = A''.toWord ++ E3.toWord ++ B''.toWord →
            A'.toWord <+: A''.toWord ∧ B'.toWord <:+ B''.toWord ∧ (D1 = E1 → D2 = E2 → D3 = E3))
    let IH11 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ (A : FreeGroup (Fin 2)) (l1 r1 l2 r2 : List (Fin 2 × Bool)), IsPrimitive A → A ^ 667 ∉ RelU Rel 0 i →
        (∃ C ∈ Can can i, C.toWord = l1 ++ (A ^ 15).toWord ++ r1) →
        (∃ C ∈ Can can i, C.toWord = l2 ++ (A ^ 15).toWord ++ r2) →
        ∀ N, 15 ≤ N → ∃ C ∈ Can can i, C.toWord = l1 ++ (A ^ N).toWord ++ r2
    let IH12p : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A ∈ Can can i, ∀ a1 : List (Fin 2 × Bool), a1 <+: A.toWord →
        ∃ A1' D1 D3 : FreeGroup (Fin 2), CanTri Rel i D1 1 D3 ∧ a1 = A1'.toWord ++ D1.toWord ∧
          (can i (FreeGroup.mk a1)).toWord = A1'.toWord ++ D3.toWord
    let IH13 : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ A : FreeGroup (Fin 2), A ^ 667 ∉ Clo Rel i →
        ∃ (K M0 : ℕ) (W Z At g : FreeGroup (Fin 2)), At * (g * A * g⁻¹)⁻¹ ∈ Clo Rel i ∧
          ∀ M, M0 ≤ M → (can i (A ^ M)).toWord = W.toWord ++ (At ^ (M - K)).toWord ++ Z.toWord
    let FreeRank : (ℕ → Set (FreeGroup (Fin 2))) → ℕ → ℕ → FreeGroup (Fin 2) → Prop := fun Rel α i A =>
      ∀ a : FreeGroup (Fin 2), a ^ 667 ∈ Rel i → ¬ (a ^ α).toWord <:+: A.toWord
    let IH13s : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel i =>
      ∀ (A X W At T S : FreeGroup (Fin 2)) (γ M0 : ℕ),
        A.toWord = X.toWord ++ W.toWord ++ (X⁻¹).toWord → A ∈ Can can (i - 1) → CycRed W →
        FreeRank Rel 45 i W → W ^ 667 ∉ Clo Rel i →
        (∀ K, M0 ≤ K → (can (i - 1) (A ^ K)).toWord = T.toWord ++ (At ^ (K - γ)).toWord ++ S.toWord) →
        (∀ N, 1 ≤ N → FreeRank Rel 166 i (At ^ N)) ∧
        ∃ (T' S' : FreeGroup (Fin 2)) (γ' M0' : ℕ), ∀ K, M0' ≤ K →
          (can i (A ^ K)).toWord = T'.toWord ++ (At ^ (K - γ')).toWord ++ S'.toWord
    let Stage : (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) → (ℕ → Set (FreeGroup (Fin 2))) → ℕ → Prop := fun can Rel r =>
      (∀ A, can 0 A = A) ∧ RelDef can Rel r ∧
      ∀ i < r, RelDef can Rel i ∧ IH3 Rel i ∧ IH6789 can Rel i ∧ IH10 can Rel i ∧
        IH11 can Rel i ∧ IH12p can Rel i ∧ IH13 can Rel i ∧
        (1 ≤ i → IH12 can i ∧ IH4 can Rel i ∧ IH13s can Rel i ∧ ∀ j, i ≤ j → j < r → IH5 Rel i j)
    Stage) →
  ∀ (sys : ℕ → (ℕ → FreeGroup (Fin 2) → FreeGroup (Fin 2)) × (ℕ → Set (FreeGroup (Fin 2)))),
    (∀ r, Stage (sys r).1 (sys r).2 (r + 1)) →
    (∀ r i, (i ≤ r → (sys (r + 1)).1 i = (sys r).1 i) ∧
      (i ≤ r + 1 → (sys (r + 1)).2 i = (sys r).2 i)) →
    (let N := Subgroup.normalClosure {y : FreeGroup (Fin 2) |
      ∃ x : FreeGroup (Fin 2), y = x ^ 667}
    ∀ a b : FreeGroup (Fin 2),
      (∀ (p u : List (Fin 2 × Bool)) (k : ℕ), p ≠ [] → u <:+: a.toWord →
        u <:+: (List.replicate k p).flatten → u.length ≤ 256 * p.length) →
      (∀ (p u : List (Fin 2 × Bool)) (k : ℕ), p ≠ [] → u <:+: b.toWord →
        u <:+: (List.replicate k p).flatten → u.length ≤ 256 * p.length) →
      QuotientGroup.mk' N a = QuotientGroup.mk' N b → a = b)

lemma tower {X Y : Type} (P : (ℕ → X) → (ℕ → Y) → ℕ → Prop) (G : Prop)
    (hB : ∃ c R, P c R 1)
    (hS : ∀ (r : ℕ) (c : ℕ → X) (R : ℕ → Y), 1 ≤ r → P c R r →
      ∃ (c' : ℕ → X) (R' : ℕ → Y), (∀ i < r, c' i = c i) ∧ (∀ i ≤ r, R' i = R i) ∧ P c' R' (r + 1))
    (hL : ∀ sys : ℕ → (ℕ → X) × (ℕ → Y), (∀ r, P (sys r).1 (sys r).2 (r + 1)) →
      (∀ r i, (i ≤ r → (sys (r + 1)).1 i = (sys r).1 i) ∧
        (i ≤ r + 1 → (sys (r + 1)).2 i = (sys r).2 i)) → G) :
    G := by
  obtain ⟨c0, R0, h0⟩ := hB
  choose c' R' hagc hagR hst using hS
  let T : ℕ → Type := fun r => {p : (ℕ → X) × (ℕ → Y) // P p.1 p.2 (r + 1)}
  let seq : (r : ℕ) → T r := fun r => Nat.rec (motive := T) ⟨(c0, R0), h0⟩
    (fun r p => ⟨(c' (r + 1) p.1.1 p.1.2 (by omega) p.2, R' (r + 1) p.1.1 p.1.2 (by omega) p.2),
      hst _ _ _ _ _⟩) r
  refine hL (fun r => (seq r).1) (fun r => (seq r).2) ?_
  intro r i
  exact ⟨fun hi => hagc (r + 1) (seq r).1.1 (seq r).1.2 (by omega) (seq r).2 i (by omega),
    fun hi => hagR (r + 1) (seq r).1.1 (seq r).1.2 (by omega) (seq r).2 i hi⟩

theorem base_closes_H1 : H1 := by
  intro S hS
  subst hS
  exact ⟨ART.can0, ART.Rel0, ART.base⟩

theorem limit_closes_H3 : H3 := by
  intro S hS
  subst hS
  intro sys h1 h2
  exact ART.limit_holds sys ⟨h1, h2⟩

theorem main : H1 → H2 → H3 → Target := by
  intro hB hS hL
  exact tower _ _ (hB _ rfl) (hS _ rfl) (hL _ rfl)

/-- What remains: the induction step alone gives the theorem. -/
theorem target_of_step : H2 → Target := fun hS => main base_closes_H1 hS limit_closes_H3

end L2Test

#print axioms L2Test.base_closes_H1
#print axioms L2Test.limit_closes_H3
#print axioms L2Test.target_of_step
