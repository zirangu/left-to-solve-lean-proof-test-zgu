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
  ∀ (A X W At T S : F) (γ : ℕ),
    A.toWord = X.toWord ++ W.toWord ++ (X⁻¹).toWord → A ∈ Can can (i - 1) → CycRed W →
    FreeRank Rel (3 * tau) i W → W ^ nE ∉ Clo Rel i →
    (∀ K, γ ≤ K → (can (i - 1) (A ^ K)).toWord = T.toWord ++ (At ^ (K - γ)).toWord ++ S.toWord) →
    (∀ N, 1 ≤ N → FreeRank Rel (11 * tau + 1) i (At ^ N)) ∧
    ∃ (T' S' : F) (γ' : ℕ), ∀ K, γ' ≤ K →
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
      ∀ (A X W At T S : FreeGroup (Fin 2)) (γ : ℕ),
        A.toWord = X.toWord ++ W.toWord ++ (X⁻¹).toWord → A ∈ Can can (i - 1) → CycRed W →
        FreeRank Rel 45 i W → W ^ 667 ∉ Clo Rel i →
        (∀ K, γ ≤ K → (can (i - 1) (A ^ K)).toWord = T.toWord ++ (At ^ (K - γ)).toWord ++ S.toWord) →
        (∀ N, 1 ≤ N → FreeRank Rel 166 i (At ^ N)) ∧
        ∃ (T' S' : FreeGroup (Fin 2)) (γ' : ℕ), ∀ K, γ' ≤ K →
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
      ∀ (A X W At T S : FreeGroup (Fin 2)) (γ : ℕ),
        A.toWord = X.toWord ++ W.toWord ++ (X⁻¹).toWord → A ∈ Can can (i - 1) → CycRed W →
        FreeRank Rel 45 i W → W ^ 667 ∉ Clo Rel i →
        (∀ K, γ ≤ K → (can (i - 1) (A ^ K)).toWord = T.toWord ++ (At ^ (K - γ)).toWord ++ S.toWord) →
        (∀ N, 1 ≤ N → FreeRank Rel 166 i (At ^ N)) ∧
        ∃ (T' S' : FreeGroup (Fin 2)) (γ' : ℕ), ∀ K, γ' ≤ K →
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
      ∀ (A X W At T S : FreeGroup (Fin 2)) (γ : ℕ),
        A.toWord = X.toWord ++ W.toWord ++ (X⁻¹).toWord → A ∈ Can can (i - 1) → CycRed W →
        FreeRank Rel 45 i W → W ^ 667 ∉ Clo Rel i →
        (∀ K, γ ≤ K → (can (i - 1) (A ^ K)).toWord = T.toWord ++ (At ^ (K - γ)).toWord ++ S.toWord) →
        (∀ N, 1 ≤ N → FreeRank Rel 166 i (At ^ N)) ∧
        ∃ (T' S' : FreeGroup (Fin 2)) (γ' : ℕ), ∀ K, γ' ≤ K →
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

theorem main : H1 → H2 → H3 → Target := by
  intro hB hS hL
  exact tower _ _ (hB _ rfl) (hS _ rfl) (hL _ rfl)

end L2Test

#print axioms L2Test.base_closes_H1
#print axioms L2Test.main
