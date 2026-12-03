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

/-- Definition 3.6: canonical triangle of rank i. The paper prints τ-free modulo rank i + 1; its uses
(Cor 3.10, Lemma 4.25, Section 7) require τ-free modulo rank i, which is used here. -/
def CanTri (Rel : ℕ → Set F) (i : ℕ) (D1 D2 D3 : F) : Prop :=
  FreeMod Rel tau i D1 ∧ FreeMod Rel tau i D2 ∧ FreeMod Rel tau i D3 ∧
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
  rw [relU_congr h 1 i (by omega), clo_congr h i (by omega)]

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


/-! ## Induction step, S1: consequences of the invariant (Section 4.2–4.3) -/

lemma hasPeriod_flatten_replicate {α : Type*} (L : List α) (n : ℕ) :
    (List.replicate n L).flatten.HasPeriod L.length := by
  unfold List.HasPeriod
  cases n with
  | zero => simp
  | succ k =>
    have htake : List.take L.length (List.replicate (k + 1) L).flatten = L := by
      rw [List.replicate_succ, List.flatten_cons, List.take_left]
    rw [htake, List.replicate_succ, List.flatten_cons, List.prefix_append_right_inj]
    have e : L ++ (List.replicate k L).flatten = (List.replicate k L).flatten ++ L := by
      rw [← List.flatten_cons, ← List.replicate_succ, List.replicate_succ', List.flatten_append]
      simp
    rw [e]
    exact List.prefix_append _ _

lemma getElem?_flatten_replicate {α : Type*} (L : List α) (m i : ℕ) (hL : L ≠ []) :
    (List.replicate m L).flatten[i]? = if i < m * L.length then L[i % L.length]? else none := by
  induction m generalizing i with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    rcases Nat.lt_or_ge i L.length with h | h
    · rw [List.getElem?_append_left h, if_pos (by rw [Nat.succ_mul]; omega), Nat.mod_eq_of_lt h]
    · rw [List.getElem?_append_right h, ih, Nat.mod_eq_sub_mod h]
      have hiff : (i - L.length < k * L.length) ↔ (i < (k + 1) * L.length) := by
        rw [Nat.succ_mul]; omega
      by_cases hi : i < (k + 1) * L.length
      · rw [if_pos (hiff.mpr hi), if_pos hi]
      · rw [if_neg (fun h' => hi (hiff.mp h')), if_neg hi]

/-- A word with period g, g dividing its length, is a power of its prefix of length g. -/
lemma eq_flatten_of_hasPeriod {α : Type*} {w : List α} {g : ℕ} (h : w.HasPeriod g) (hg : 0 < g)
    (hdvd : g ∣ w.length) : w = (List.replicate (w.length / g) (w.take g)).flatten := by
  by_cases hw0 : w = []
  · subst hw0; simp
  have hw : w ≠ [] := hw0
  have hgw : g ≤ w.length := Nat.le_of_dvd (List.length_pos_iff.mpr hw) hdvd
  have htk : (w.take g).length = g := by simp [hgw]
  have htkne : w.take g ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [htk] at this; simp at this; omega
  apply List.ext_getElem?
  intro i
  rw [getElem?_flatten_replicate _ _ _ htkne, htk, Nat.div_mul_cancel hdvd]
  by_cases hi : i < w.length
  · rw [if_pos hi, List.getElem?_take_of_lt (Nat.mod_lt _ hg)]
    exact (List.hasPeriod_iff_forall_getElem?_mod.mp h i hi)
  · rw [if_neg hi, List.getElem?_eq_none (by omega)]

lemma cycRed_ne_one_len {x : F} (hx1 : x ≠ 1) : 0 < x.toWord.length :=
  List.length_pos_iff.mpr (fun h => hx1 (FreeGroup.toWord_eq_nil_iff.mp h))

/-- Lemma 4.9 (Fine–Wilf in the free group): powers of two non-commuting cyclically reduced words
share no prefix of length |x| + |y| - gcd(|x|, |y|). -/
lemma fine_wilf_free {x y : F} (hx : CycRed x) (hy : CycRed y) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    {n : ℕ} {c : List (Fin 2 × Bool)} (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord)
    (hlen : x.toWord.length + y.toWord.length - Nat.gcd x.toWord.length y.toWord.length ≤ c.length) :
    x * y = y * x := by
  set p := x.toWord.length
  set q := y.toWord.length
  have hp : 0 < p := cycRed_ne_one_len hx1
  have hq : 0 < q := cycRed_ne_one_len hy1
  set g := Nat.gcd p q
  have hgp : g ∣ p := Nat.gcd_dvd_left p q
  have hgq : g ∣ q := Nat.gcd_dvd_right p q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have hgle : g ≤ q := Nat.le_of_dvd hq hgq
  have hgle' : g ≤ p := Nat.le_of_dvd hp hgp
  rw [cycRed_pow_toWord hx] at hcx
  rw [cycRed_pow_toWord hy] at hcy
  have per_p : c.HasPeriod p := (hasPeriod_flatten_replicate x.toWord n).infix hcx.isInfix
  have per_q : c.HasPeriod q := (hasPeriod_flatten_replicate y.toWord n).infix hcy.isInfix
  have per_g : c.HasPeriod g := per_p.gcd per_q hlen
  have hcp : p ≤ c.length := by omega
  have hcq : q ≤ c.length := by omega
  -- x's word is the prefix of c of length p (and similarly for y)
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hcx
    rw [hcx] at hcp
    simp at hcp; omega
  have hxw : x.toWord = c.take p := by
    rw [List.prefix_iff_eq_take.mp hcx, List.take_take, Nat.min_eq_left hcp]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [List.replicate_succ, List.flatten_cons, List.take_left]
  have hyw : y.toWord = c.take q := by
    rw [List.prefix_iff_eq_take.mp hcy, List.take_take, Nat.min_eq_left hcq]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [List.replicate_succ, List.flatten_cons, List.take_left]
  set u := c.take g
  have hux : x.toWord = (List.replicate (p / g) u).flatten := by
    have hper : (c.take p).HasPeriod g := per_g.infix (List.take_prefix _ _).isInfix
    have hl : (c.take p).length = p := by simp [hcp]
    rw [hxw, eq_flatten_of_hasPeriod hper hg (by rw [hl]; exact hgp), hl, List.take_take,
      Nat.min_eq_left hgle']
  have huy : y.toWord = (List.replicate (q / g) u).flatten := by
    have hper : (c.take q).HasPeriod g := per_g.infix (List.take_prefix _ _).isInfix
    have hl : (c.take q).length = q := by simp [hcq]
    rw [hyw, eq_flatten_of_hasPeriod hper hg (by rw [hl]; exact hgq), hl, List.take_take,
      Nat.min_eq_left hgle]
  have hu_pref : u <+: c.take p := by
    have e : u = (c.take p).take g := by
      simp only [u, List.take_take, Nat.min_eq_left hgle']
    rw [e]; exact List.take_prefix _ _
  have hured : FreeGroup.IsReduced u :=
    (@FreeGroup.isReduced_toWord _ _ x).infix (by rw [hxw]; exact hu_pref.isInfix)
  have huw : (FreeGroup.mk u).toWord = u := by rw [FreeGroup.toWord_mk, hured.reduce_eq]
  have hxu : x = FreeGroup.mk u ^ (p / g) := by
    rw [pow_mk_flatten, huw, ← hux, FreeGroup.mk_toWord]
  have hyu : y = FreeGroup.mk u ^ (q / g) := by
    rw [pow_mk_flatten, huw, ← huy, FreeGroup.mk_toWord]
  rw [hxu, hyu, ← pow_add, ← pow_add, add_comm]


/-- Fine–Wilf for primitive words: long common prefixes of powers force equality. -/
lemma fine_wilf_prim {x y : F} (hx : CycRed x) (hy : CycRed y) (hxp : IsPrimitive x)
    (hyp : IsPrimitive y) {n : ℕ} {c : List (Fin 2 × Bool)} (hcx : c <+: (x ^ n).toWord)
    (hcy : c <+: (y ^ n).toWord)
    (hlen : x.toWord.length + y.toWord.length - Nat.gcd x.toWord.length y.toWord.length ≤ c.length) :
    x = y := by
  -- rerun the decomposition of fine_wilf_free, keeping the common block
  set p := x.toWord.length
  set q := y.toWord.length
  have hp : 0 < p := cycRed_ne_one_len hxp.1
  have hq : 0 < q := cycRed_ne_one_len hyp.1
  set g := Nat.gcd p q
  have hgp : g ∣ p := Nat.gcd_dvd_left p q
  have hgq : g ∣ q := Nat.gcd_dvd_right p q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have hgle : g ≤ q := Nat.le_of_dvd hq hgq
  have hgle' : g ≤ p := Nat.le_of_dvd hp hgp
  rw [cycRed_pow_toWord hx] at hcx
  rw [cycRed_pow_toWord hy] at hcy
  have per_p : c.HasPeriod p := (hasPeriod_flatten_replicate x.toWord n).infix hcx.isInfix
  have per_q : c.HasPeriod q := (hasPeriod_flatten_replicate y.toWord n).infix hcy.isInfix
  have per_g : c.HasPeriod g := per_p.gcd per_q hlen
  have hcp : p ≤ c.length := by omega
  have hcq : q ≤ c.length := by omega
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hcx
    rw [hcx] at hcp
    simp at hcp; omega
  have hxw : x.toWord = c.take p := by
    rw [List.prefix_iff_eq_take.mp hcx, List.take_take, Nat.min_eq_left hcp]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [List.replicate_succ, List.flatten_cons, List.take_left]
  have hyw : y.toWord = c.take q := by
    rw [List.prefix_iff_eq_take.mp hcy, List.take_take, Nat.min_eq_left hcq]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [List.replicate_succ, List.flatten_cons, List.take_left]
  set u := c.take g
  have hux : x.toWord = (List.replicate (p / g) u).flatten := by
    have hper : (c.take p).HasPeriod g := per_g.infix (List.take_prefix _ _).isInfix
    have hl : (c.take p).length = p := by simp [hcp]
    rw [hxw, eq_flatten_of_hasPeriod hper hg (by rw [hl]; exact hgp), hl, List.take_take,
      Nat.min_eq_left hgle']
  have huy : y.toWord = (List.replicate (q / g) u).flatten := by
    have hper : (c.take q).HasPeriod g := per_g.infix (List.take_prefix _ _).isInfix
    have hl : (c.take q).length = q := by simp [hcq]
    rw [hyw, eq_flatten_of_hasPeriod hper hg (by rw [hl]; exact hgq), hl, List.take_take,
      Nat.min_eq_left hgle]
  have hu_pref : u <+: c.take p := by
    have e : u = (c.take p).take g := by
      simp only [u, List.take_take, Nat.min_eq_left hgle']
    rw [e]; exact List.take_prefix _ _
  have hured : FreeGroup.IsReduced u :=
    (@FreeGroup.isReduced_toWord _ _ x).infix (by rw [hxw]; exact hu_pref.isInfix)
  have huw : (FreeGroup.mk u).toWord = u := by rw [FreeGroup.toWord_mk, hured.reduce_eq]
  have hxu : x = FreeGroup.mk u ^ (p / g) := by
    rw [pow_mk_flatten, huw, ← hux, FreeGroup.mk_toWord]
  have hyu : y = FreeGroup.mk u ^ (q / g) := by
    rw [pow_mk_flatten, huw, ← huy, FreeGroup.mk_toWord]
  -- primitivity forces both exponents to be 1
  have e1 : p / g = 1 := by
    by_contra h
    have h2 : 2 ≤ p / g := by
      have : 0 < p / g := Nat.div_pos hgle' hg
      omega
    exact hxp.2 (FreeGroup.mk u) (p / g) h2 hxu.symm
  have e2 : q / g = 1 := by
    by_contra h
    have h2 : 2 ≤ q / g := by
      have : 0 < q / g := Nat.div_pos hgle hg
      omega
    exact hyp.2 (FreeGroup.mk u) (q / g) h2 hyu.symm
  rw [hxu, hyu, e1, e2]

/-- If x^m is cyclically reduced (m ≥ 1), so is x. -/
lemma cycRed_of_pow {x : F} {m : ℕ} (hm : m ≠ 0) (h : CycRed (x ^ m)) : CycRed x := by
  have hw := powWord' x (k := m) hm
  set c := FreeGroup.reduceCyclically.conjugator x.toWord
  set B := FreeGroup.reduceCyclically x.toWord
  have hc : c = [] := by
    rcases hcl : c with _ | ⟨z, c'⟩
    · rfl
    · exfalso
      rw [hcl, FreeGroup.invRev_cons] at hw
      apply h z (z.1, !z.2) (c' ++ (List.replicate m B).flatten ++ FreeGroup.invRev c')
      · rw [hw]; simp [FreeGroup.invRev, List.append_assoc]
      · exact ⟨rfl, by cases z.2 <;> simp⟩
  have hxw : x.toWord = B := by
    have := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord
    rw [← this]; simp [c, B] at hc ⊢; simp [hc]
  have hBc : FreeGroup.IsCyclicallyReduced B :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  exact cycRed_of_isCycRed (hxw ▸ hBc)

/-- Unique roots for cyclically reduced powers. -/
lemma root_unique {x y : F} {m : ℕ} (hm : m ≠ 0) (hxy : x ^ m = y ^ m) (h : CycRed (x ^ m)) :
    x = y := by
  have hx := cycRed_of_pow hm h
  have hy := cycRed_of_pow hm (hxy ▸ h)
  have hw := congrArg FreeGroup.toWord hxy
  rw [cycRed_pow_toWord hx, cycRed_pow_toWord hy] at hw
  have hl := congrArg List.length hw
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul] at hl
  have hlen : x.toWord.length = y.toWord.length := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) hl
  apply FreeGroup.toWord_injective
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := congrArg (List.take x.toWord.length) hw
  rwa [List.replicate_succ, List.flatten_cons, List.take_left, List.replicate_succ,
    List.flatten_cons, hlen, List.take_left] at this


/-! ### Relators of rank i ≤ r: shape and roots (Section 4.3) -/

/-- If x is primitive and cyclically reduced and x^n = A^K with A primitive, then A = x, K = n. -/
lemma prim_pow_eq {x A : F} (hx : IsPrimitive x) (hxc : CycRed x) (hA : IsPrimitive A)
    {n K : ℕ} (hn : 2 ≤ n) (hK : 1 ≤ K) (h : x ^ n = A ^ K) : A = x ∧ K = n := by
  have hxn : CycRed (x ^ n) := cycRed_pow hxc n
  have hAc : CycRed A := cycRed_of_pow (by omega) (h ▸ hxn)
  have hlen : n * x.toWord.length = K * A.toWord.length := by
    rw [← length_pow_of_cycRed hxc, ← length_pow_of_cycRed hAc, h]
  have hx1 := cycRed_ne_one_len hx.1
  have hA1 := cycRed_ne_one_len hA.1
  have hK2 : 2 ≤ K := by
    by_contra hk
    have hK1 : K = 1 := by omega
    rw [hK1, pow_one] at h
    exact hA.2 x n hn h
  have hxA : x = A := by
    apply fine_wilf_prim hxc hAc hx hA (n := n * K) (c := (x ^ n).toWord)
    · rw [cycRed_pow_toWord hxc, cycRed_pow_toWord hxc]
      obtain ⟨e, he⟩ : ∃ e, n * K = n + e :=
        ⟨n * K - n, (Nat.add_sub_cancel' (Nat.le_mul_of_pos_right n hK)).symm⟩
      rw [he, List.replicate_add, List.flatten_append]
      exact List.prefix_append _ _
    · have e2 : A ^ (n * K) = x ^ (n * n) := by
        rw [mul_comm n K, pow_mul, ← h, ← pow_mul]
      rw [e2, cycRed_pow_toWord hxc, cycRed_pow_toWord hxc]
      obtain ⟨e, he⟩ : ∃ e, n * n = n + e :=
        ⟨n * n - n, (Nat.add_sub_cancel' (Nat.le_mul_of_pos_right n (by omega))).symm⟩
      rw [he, List.replicate_add, List.flatten_append]
      exact List.prefix_append _ _
    · rw [length_pow_of_cycRed hxc]
      have h1 : 2 * x.toWord.length ≤ n * x.toWord.length := Nat.mul_le_mul_right _ hn
      have h2 : 2 * A.toWord.length ≤ K * A.toWord.length := Nat.mul_le_mul_right _ hK2
      omega
  subst hxA
  refine ⟨rfl, ?_⟩
  have := hlen
  exact (Nat.eq_of_mul_eq_mul_right hx1 this).symm

/-- A word of length one is primitive. -/
lemma single_letter_prim {x : F} (h : x.toWord.length = 1) : IsPrimitive x := by
  have hx1 : x ≠ 1 := by rintro rfl; simp at h
  refine ⟨hx1, fun b m hm hbm => ?_⟩
  have hxc : CycRed x := by
    intro p q l hw
    have := congrArg List.length hw
    simp at this; omega
  have hbc : CycRed b := cycRed_of_pow (by omega) (hbm ▸ hxc)
  have hb1 : b ≠ 1 := by rintro rfl; rw [one_pow] at hbm; exact hx1 hbm.symm
  have := length_pow_of_cycRed hbc m
  rw [hbm, h] at this
  have := cycRed_ne_one_len hb1
  nlinarith

/-! ### Inverses of words -/

lemma invRev_infix {u w : List (Fin 2 × Bool)} (h : u <:+: w) :
    FreeGroup.invRev u <:+: FreeGroup.invRev w := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨FreeGroup.invRev t, FreeGroup.invRev s, by
    simp [FreeGroup.invRev_append, List.append_assoc]⟩

lemma cycRed_inv {A : F} (h : CycRed A) : CycRed A⁻¹ := by
  intro p q l hw ⟨h1, h2⟩
  rw [FreeGroup.toWord_inv] at hw
  have hA : A.toWord = (q.1, !q.2) :: (FreeGroup.invRev l ++ [(p.1, !p.2)]) := by
    rw [← FreeGroup.invRev_invRev (L₁ := A.toWord), hw]
    simp [FreeGroup.invRev, List.append_assoc]
  apply h _ _ _ hA
  refine ⟨h1.symm, ?_⟩
  cases hp : p.2 <;> cases hq : q.2 <;> simp_all

lemma pow_inv_toWord (A : F) (k : ℕ) : ((A⁻¹) ^ k).toWord = FreeGroup.invRev ((A ^ k).toWord) := by
  rw [inv_pow, FreeGroup.toWord_inv]

lemma prim_inv {A : F} (h : IsPrimitive A) : IsPrimitive A⁻¹ := by
  refine ⟨inv_ne_one.mpr h.1, fun b m hm hb => ?_⟩
  apply h.2 b⁻¹ m hm
  rw [inv_pow, hb, inv_inv]

lemma cycContains_inv {x : F} {u : List (Fin 2 × Bool)} (h : CycContains x u) :
    CycContains x⁻¹ (FreeGroup.invRev u) := by
  refine ⟨by rw [FreeGroup.toWord_inv, FreeGroup.invRev_length, FreeGroup.invRev_length]; exact h.1, ?_⟩
  have := invRev_infix h.2
  rw [FreeGroup.invRev_append] at this
  rw [FreeGroup.toWord_inv]
  exact this

/-! ### Rotations of words -/

lemma rot_pow (A B : List (Fin 2 × Bool)) (n : ℕ) :
    B ++ (List.replicate n (A ++ B)).flatten ++ A = (List.replicate (n + 1) (B ++ A)).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ (n := n + 1), List.flatten_cons, ← ih]
    simp [List.append_assoc]

/-- A factor of X³ of length at most |X| is a factor of X². -/
lemma short_factor {X u : List (Fin 2 × Bool)} (hu : u <:+: X ++ X ++ X) (hl : u.length ≤ X.length) :
    u <:+: X ++ X := by
  obtain ⟨p, q, h⟩ := hu
  rcases Nat.lt_or_ge p.length X.length with hp | hp
  · have hpre : p ++ u <+: X ++ X := by
      have h1 : p ++ u <+: X ++ X ++ X := ⟨q, by rw [← h]⟩
      have h2 : X ++ X <+: X ++ X ++ X := List.prefix_append _ _
      exact List.prefix_of_prefix_length_le h1 h2 (by simp; omega)
    exact (List.infix_append_right (l₁ := p)).trans hpre.isInfix
  · obtain ⟨p1, hp1⟩ : X <+: p := by
      have h1 : p <+: X ++ X ++ X := ⟨u ++ q, by rw [← h]; simp [List.append_assoc]⟩
      have h2 : X <+: X ++ X ++ X := by simpa [List.append_assoc] using List.prefix_append X (X ++ X)
      exact List.prefix_of_prefix_length_le h2 h1 hp
    refine ⟨p1, q, ?_⟩
    rw [← hp1] at h
    have : X ++ (p1 ++ u ++ q) = X ++ (X ++ X) := by simpa [List.append_assoc] using h
    simpa [List.append_assoc] using List.append_cancel_left this

lemma cycContains_rot {A B u : List (Fin 2 × Bool)} {x x' : F} (hx : x.toWord = A ++ B)
    (hx' : x'.toWord = B ++ A) (h : CycContains x' u) : CycContains x u := by
  refine ⟨by have := h.1; rw [hx'] at this; rw [hx]; simp at this ⊢; omega, ?_⟩
  rw [hx]
  apply short_factor _ (by have := h.1; rw [hx'] at this; simp at this ⊢; omega)
  have h2 := h.2
  rw [hx'] at h2
  exact h2.trans ⟨A, B, by simp [List.append_assoc]⟩

section Stage
variable {can : ℕ → F → F} {Rel : ℕ → Set F} {r : ℕ}

lemma stage_relDef (hS : Stage can Rel r) {i : ℕ} (hi : i ≤ r) : RelDef can Rel i := by
  rcases Nat.lt_or_ge i r with h | h
  · exact (hS.2.2 i h).1
  · obtain rfl : i = r := by omega
    exact hS.2.1

lemma cycl_cycRed {i : ℕ} {A : F} (h : A ∈ Cycl can Rel i) : CycRed A := by
  unfold Cycl at h
  split_ifs at h
  · exact h
  · exact h.1

/-- Relators of rank 1 ≤ i ≤ r are n-th powers of primitive cyclically reduced words whose n-th
power is cyclically canonical of rank i - 1. -/
lemma rel_root (hS : Stage can Rel r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) {x : F}
    (hx : x ^ nE ∈ Rel i) :
    IsPrimitive x ∧ CycRed x ∧ x ^ nE ∈ Cycl can Rel (i - 1) := by
  have hdef := stage_relDef hS hi
  have hn : nE ≠ 0 := by unfold nE; omega
  -- extract the defining root x' of the relator
  obtain ⟨x', hx', hcyc, hprim⟩ : ∃ x' : F, x ^ nE = x' ^ nE ∧ x ^ nE ∈ Cycl can Rel (i - 1) ∧
      IsPrimitive x' := by
    unfold RelDef at hdef
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | h3
    · simp only [if_neg (show (1 : ℕ) ≠ 0 by omega), if_pos rfl] at hdef
      rw [hdef] at hx
      obtain ⟨x', e, hc, hl⟩ := hx
      exact ⟨x', e, hc, single_letter_prim hl⟩
    · simp only [if_neg (show (2 : ℕ) ≠ 0 by omega), if_neg (show (2 : ℕ) ≠ 1 by omega),
        if_pos rfl] at hdef
      rw [hdef] at hx
      obtain ⟨x', e, hc, hp, -⟩ := hx
      exact ⟨x', e, hc, hp⟩
    · simp only [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
        if_neg (show i ≠ 2 by omega)] at hdef
      rw [hdef] at hx
      obtain ⟨x', e, hc, hp, -⟩ := hx
      exact ⟨x', e, hc, hp⟩
  have hxe : x = x' := root_unique hn hx' (cycl_cycRed hcyc)
  subst hxe
  exact ⟨hprim, cycRed_of_pow hn (cycl_cycRed hcyc), hcyc⟩

lemma rel_ne_one {x : F} (hx : IsPrimitive x) : x ^ nE ≠ 1 := fun h =>
  hx.1 ((pow_eq_one_iff.mp h).resolve_right (by unfold nE; omega))

/-- Lemma 4.3(4) for relators: a relator of rank i is not a relator of any lower rank. -/
lemma rel_not_lower (hS : Stage can Rel r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) {x : F}
    (hx : x ^ nE ∈ Rel i) : x ^ nE ∉ RelU Rel 0 (i - 1) := by
  obtain ⟨hxp, hxc, hcyc⟩ := rel_root hS h1 hi hx
  intro hmem
  by_cases hi1 : i - 1 = 0
  · -- the only lower rank is 0, where Rel 0 = {1}
    have h0 : Rel 0 = {1} := by
      have := stage_relDef hS (i := 0) (by omega)
      simpa [RelDef] using this
    simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hmem
    obtain ⟨j, hj, hjm⟩ := hmem
    obtain rfl : j = 0 := by omega
    rw [h0] at hjm
    exact rel_ne_one hxp hjm
  · unfold Cycl at hcyc
    rw [if_neg hi1] at hcyc
    obtain ⟨-, -, A1, K, hK, hA, hA1p, hA1n⟩ := hcyc
    obtain ⟨rfl, -⟩ := prim_pow_eq hxp hxc hA1p (by unfold nE; omega) hK hA
    exact hA1n hmem

/-- The condition in the definition of Rel_i on the root of a relator. -/
lemma rel_cond (hS : Stage can Rel r) {i : ℕ} (h3 : 3 ≤ i) (hi : i ≤ r) {y : F}
    (hy : y ^ nE ∈ Rel i) :
    ∀ a ∈ Cycl can Rel 0, IsPrimitive a → CycContains y (a ^ tau).toWord →
      a ^ nE ∈ RelU Rel 1 (i - 1) := by
  have hdef := stage_relDef hS hi
  unfold RelDef at hdef
  simp only [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
    if_neg (show i ≠ 2 by omega)] at hdef
  have hy' := hy
  rw [hdef] at hy'
  obtain ⟨y', e, hc, -, hcond⟩ := hy'
  have : y = y' := root_unique (by unfold nE; omega) e (cycl_cycRed hc)
  subst this
  exact hcond

lemma rel_cond2 (hS : Stage can Rel r) (h2 : 2 ≤ r) {y : F} (hy : y ^ nE ∈ Rel 2) :
    ∀ a ∈ Cycl can Rel 0, a ≠ 1 → ¬ CycContains y (a ^ tau).toWord := by
  have hdef := stage_relDef hS h2
  unfold RelDef at hdef
  simp only [if_neg (show (2 : ℕ) ≠ 0 by omega), if_neg (show (2 : ℕ) ≠ 1 by omega),
    if_pos rfl] at hdef
  have hy' := hy
  rw [hdef] at hy'
  obtain ⟨y', e, hc, -, -, hcond⟩ := hy'
  have : y = y' := root_unique (by unfold nE; omega) e (cycl_cycRed hc)
  subst this
  exact hcond

lemma rel_one_len (hS : Stage can Rel r) (h1 : 1 ≤ r) {y : F} (hy : y ^ nE ∈ Rel 1) :
    y.toWord.length = 1 := by
  have hdef := stage_relDef hS h1
  unfold RelDef at hdef
  simp only [if_neg (show (1 : ℕ) ≠ 0 by omega), if_pos rfl] at hdef
  have hy' := hy
  rw [hdef] at hy'
  obtain ⟨y', e, hc, hl⟩ := hy'
  have : y = y' := root_unique (by unfold nE; omega) e (cycl_cycRed hc)
  subst this
  exact hl

/-- Corollary 4.6: for relators x^n, y^n of the same rank, x^τ is not cyclically contained in y. -/
lemma cor46 (hS : Stage can Rel r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) {x y : F}
    (hx : x ^ nE ∈ Rel i) (hy : y ^ nE ∈ Rel i) : ¬ CycContains y (x ^ tau).toWord := by
  obtain ⟨hxp, hxc, -⟩ := rel_root hS h1 hi hx
  have hx0 : x ∈ Cycl can Rel 0 := by simp [Cycl, hxc]
  rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | h3
  · intro hc
    have := hc.1
    rw [length_pow_of_cycRed hxc, rel_one_len hS hi hy] at this
    have := cycRed_ne_one_len hxp.1
    unfold tau at *
    omega
  · exact rel_cond2 hS hi hy x hx0 hxp.1
  · intro hc
    have hlow := rel_cond hS h3 hi hy x hx0 hxp hc
    apply rel_not_lower hS h1 hi hx
    simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hlow ⊢
    obtain ⟨j, hj, hjm⟩ := hlow
    exact ⟨j, ⟨by omega, hj.2⟩, hjm⟩

/-- Lemma 4.10 (IH 5 within one rank): distinct relators of the same rank share short prefixes. -/
lemma ih5_same (hS : Stage can Rel r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) : IH5 Rel i i := by
  intro x y c hx hy hne hcx hcy
  refine ⟨fun h => absurd h (lt_irrefl i), fun _ hle => ?_⟩
  obtain ⟨hxp, hxc, -⟩ := rel_root hS h1 hi hx
  obtain ⟨hyp, hyc, -⟩ := rel_root hS h1 hi hy
  have hxy : x ≠ y := fun e => hne (by rw [e])
  have hlt : c.length < x.toWord.length + y.toWord.length -
      Nat.gcd x.toWord.length y.toWord.length := by
    by_contra h
    exact hxy (fine_wilf_prim hxc hyc hxp hyp hcx hcy (by omega))
  have hg : 0 < Nat.gcd x.toWord.length y.toWord.length :=
    Nat.gcd_pos_of_pos_left _ (cycRed_ne_one_len hxp.1)
  refine lt_min ?_ (by omega)
  by_contra h16
  push_neg at h16
  -- c starts with x^τ, and |y| > τ|x|, so y starts with x^τ
  set w := (x ^ tau).toWord
  have hwlen : w.length = tau * x.toWord.length := length_pow_of_cycRed hxc tau
  have hwx : w <+: (x ^ nE).toWord := by
    rw [cycRed_pow_toWord hxc, show w = (List.replicate tau x.toWord).flatten from
      cycRed_pow_toWord hxc tau]
    obtain ⟨e, he⟩ : ∃ e, nE = tau + e := ⟨nE - tau, by unfold nE tau; omega⟩
    rw [he, List.replicate_add, List.flatten_append]
    exact List.prefix_append _ _
  have hwc : w <+: c := List.prefix_of_prefix_length_le hwx hcx (by simp only [tau] at hwlen h16; omega)
  have hyw : y.toWord <+: (y ^ nE).toWord := by
    rw [cycRed_pow_toWord hyc]
    obtain ⟨e, he⟩ : ∃ e, nE = 1 + e := ⟨nE - 1, by unfold nE; omega⟩
    rw [he, List.replicate_add, List.flatten_append]
    simpa using List.prefix_append y.toWord _
  have hwy : w <+: y.toWord :=
    List.prefix_of_prefix_length_le (hwc.trans hcy) hyw (by simp only [tau] at hwlen h16; omega)
  apply cor46 hS h1 hi hx hy
  exact ⟨hwy.length_le, hwy.isInfix.trans (List.infix_append_left)⟩

lemma pow_tau_word {a : F} (ha : CycRed a) : a.toWord ++ a.toWord <:+: (a ^ tau).toWord := by
  rw [cycRed_pow_toWord ha]
  unfold tau
  exact ⟨[], (List.replicate 13 a.toWord).flatten, by simp [List.replicate_succ, List.append_assoc]⟩

/-- Canonical words of a higher rank are canonical of every lower rank (IH 2, iterated). -/
lemma can_chain (hS : Stage can Rel r) {k j : ℕ} (hkj : k ≤ j) (hj : j < r) :
    Can can j ⊆ Can can k := by
  induction hkj with
  | refl => exact le_rfl
  | @step m hm ih =>
    have h12 := (((hS.2.2 (m + 1) hj).2.2.2.2.2.2.2) (by omega)).1.2
    exact h12.trans (ih (by omega))

/-- A primitive element of Cycl_k (k ≥ 1) is its own root, so its n-th power avoids the lower relators. -/
lemma cycl_prim_not_rel {k : ℕ} (hk : k ≠ 0) {x : F} (hx : IsPrimitive x) (hxk : x ∈ Cycl can Rel k) :
    x ^ nE ∉ RelU Rel 0 k ∧ ∃ B ∈ Can can k, (x ^ tau).toWord <:+: B.toWord := by
  unfold Cycl at hxk
  rw [if_neg hk] at hxk
  obtain ⟨-, hocc, A1, K, hK, hA, hA1p, hA1n⟩ := hxk
  have hK1 : K = 1 := by
    by_contra h
    exact hx.2 A1 K (by omega) hA.symm
  subst hK1
  rw [pow_one] at hA
  subst hA
  exact ⟨hA1n, hocc⟩

/-- Lemma 4.3(3) for n-th powers (via IH 11): xⁿ of a primitive x ∈ Cycl_k is in Cycl_k. -/
lemma pump_cycl (hS : Stage can Rel r) {k : ℕ} (hk : k ≠ 0) (hkr : k < r) {x : F}
    (hx : IsPrimitive x) (hxc : CycRed x) (hxk : x ∈ Cycl can Rel k) : x ^ nE ∈ Cycl can Rel k := by
  obtain ⟨hnot, B, hB, s, t, hst⟩ := cycl_prim_not_rel hk hx hxk
  have h11 := (hS.2.2 k hkr).2.2.2.2.1
  obtain ⟨C, hC, hCw⟩ := h11 x s t s t hx hnot ⟨B, hB, hst.symm⟩ ⟨B, hB, hst.symm⟩ (nE * tau)
    (by unfold nE tau; omega)
  unfold Cycl
  rw [if_neg hk]
  refine ⟨cycRed_pow hxc _, ⟨C, hC, ?_⟩, x, nE, by unfold nE; omega, rfl, hx, hnot⟩
  rw [hCw, ← pow_mul]
  exact ⟨s, t, rfl⟩

lemma relU_mono {lo hi lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') {y : F}
    (h : y ∈ RelU Rel lo hi) : y ∈ RelU Rel lo' hi' := by
  simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at h ⊢
  obtain ⟨j, hj, hm⟩ := h
  exact ⟨j, ⟨by omega, by omega⟩, hm⟩

lemma rel_mem_relU {j lo hi : ℕ} (h1 : lo ≤ j) (h2 : j ≤ hi) {y : F} (h : y ∈ Rel j) :
    y ∈ RelU Rel lo hi := by
  simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
  exact ⟨j, ⟨h1, h2⟩, h⟩

/-- Lemma 4.7 (the form used): a primitive x ∈ Cycl_{i-1} whose n-th power is not a relator of
rank ≤ i cyclically contains a^τ for some nontrivial cyclically reduced a, with aⁿ ∈ Rel_i if i ≥ 3. -/
lemma lemma47 (hS : Stage can Rel r) {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ r) :
    ∀ (m : ℕ) (x : F), x.toWord.length = m → IsPrimitive x → x ∈ Cycl can Rel (i - 1) →
      x ^ nE ∉ RelU Rel 1 i →
      ∃ a : F, a ∈ Cycl can Rel 0 ∧ a ≠ 1 ∧ CycContains x (a ^ tau).toWord ∧
        (3 ≤ i → a ^ nE ∈ Rel i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hm hx hxk hxn
  have hxc : CycRed x := cycl_cycRed hxk
  obtain ⟨hnot, B, hB, hocc⟩ := cycl_prim_not_rel (by omega) hx hxk
  have hxnk : x ^ nE ∈ Cycl can Rel (i - 1) := pump_cycl hS (by omega) (by omega) hx hxc hxk
  have hdef := stage_relDef hS hi
  unfold RelDef at hdef
  rcases (show i = 2 ∨ 3 ≤ i by omega) with rfl | h3
  · simp only [if_neg (show (2 : ℕ) ≠ 0 by omega), if_neg (show (2 : ℕ) ≠ 1 by omega),
      if_pos rfl] at hdef
    have hx1 : 1 < x.toWord.length := by
      by_contra hle
      have hl : x.toWord.length = 1 := by have := cycRed_ne_one_len hx.1; omega
      have h1def := stage_relDef hS (i := 1) (by omega)
      unfold RelDef at h1def
      simp only [if_neg (show (1 : ℕ) ≠ 0 by omega), if_pos rfl] at h1def
      apply hxn
      apply rel_mem_relU (j := 1) (by omega) (by omega)
      rw [h1def]
      exact ⟨x, rfl, by simp [Cycl, cycRed_pow hxc], hl⟩
    by_contra hno
    push_neg at hno
    apply hxn
    apply rel_mem_relU (j := 2) (by omega) le_rfl
    rw [hdef]
    refine ⟨x, rfl, hxnk, hx, hx1, fun a ha ha1 hc => ?_⟩
    exact absurd (hno a ha ha1 hc) (by omega)
  · simp only [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
      if_neg (show i ≠ 2 by omega)] at hdef
    -- x^n is not in Rel_i, so the defining condition fails for some a
    have : ¬ ∀ a ∈ Cycl can Rel 0, IsPrimitive a → CycContains x (a ^ tau).toWord →
        a ^ nE ∈ RelU Rel 1 (i - 1) := by
      intro hall
      apply hxn
      apply rel_mem_relU (j := i) (by omega) le_rfl
      rw [hdef]
      exact ⟨x, rfl, hxnk, hx, hall⟩
    push_neg at this
    obtain ⟨a, ha0, hap, hac, han⟩ := this
    by_cases hai : a ^ nE ∈ Rel i
    · exact ⟨a, ha0, hap.1, hac, fun _ => hai⟩
    · have hacr : CycRed a := cycl_cycRed ha0
      have hanU : a ^ nE ∉ RelU Rel 1 i := by
        intro hmem
        simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hmem
        obtain ⟨j, hj, hjm⟩ := hmem
        rcases Nat.lt_or_ge j i with hlt | hge
        · exact han (rel_mem_relU (by omega) (by omega) hjm)
        · obtain rfl : j = i := by omega
          exact hai hjm
      have haocc : (a ^ tau).toWord <:+: B.toWord :=
        (hac.2.trans (pow_tau_word hxc)).trans hocc
      have hak : a ∈ Cycl can Rel (i - 1) := by
        unfold Cycl
        rw [if_neg (by omega)]
        refine ⟨hacr, ⟨B, hB, haocc⟩, a, 1, le_rfl, (pow_one a).symm, hap, ?_⟩
        intro hmem
        simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hmem
        obtain ⟨j, hj, hjm⟩ := hmem
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · have h0 : Rel 0 = {1} := by
            have := stage_relDef hS (i := 0) (by omega)
            simpa [RelDef] using this
          rw [h0] at hjm
          exact rel_ne_one hap hjm
        · exact han (rel_mem_relU (by omega) (by omega) hjm)
      have hlt : a.toWord.length < m := by
        have := hac.1
        rw [length_pow_of_cycRed hacr] at this
        have := cycRed_ne_one_len hap.1
        unfold tau at *
        omega
      obtain ⟨b, hb0, hb1, hbc, hbi⟩ := ih _ hlt a rfl hap hak hanU
      refine ⟨b, hb0, hb1, ⟨?_, ?_⟩, hbi⟩
      · have := hbc.1
        have := hac.1
        rw [length_pow_of_cycRed hacr] at this
        unfold tau at *
        omega
      · exact (hbc.2.trans (pow_tau_word hacr)).trans hac.2

/-- Corollary 4.11 (as used for IH 5 across ranks): relators x^n ∈ Rel_i and y^n ∈ Rel_j with
i < j share prefixes shorter than 2|y|. -/
lemma cor411 (hS : Stage can Rel r) {i j : ℕ} (h1 : 1 ≤ i) (hij : i < j) (hj : j ≤ r) {x y : F}
    (hx : x ^ nE ∈ Rel i) (hy : y ^ nE ∈ Rel j) {c : List (Fin 2 × Bool)}
    (hcx : c <+: (x ^ nE).toWord) (hcy : c <+: (y ^ nE).toWord) :
    c.length < 2 * y.toWord.length := by
  obtain ⟨hxp, hxc, -⟩ := rel_root hS h1 (by omega) hx
  obtain ⟨hyp, hyc, hycyc⟩ := rel_root hS (by omega) hj hy
  have hynot := rel_not_lower hS (by omega) hj hy
  have hxne : x ≠ y := by
    rintro rfl
    exact hynot (rel_mem_relU (by omega) (by omega) hx)
  have hy1 := cycRed_ne_one_len hyp.1
  have hx1 := cycRed_ne_one_len hxp.1
  -- y^n's prefix of length 2|y| is y y
  have hyy : y.toWord ++ y.toWord <+: (y ^ nE).toWord := by
    rw [cycRed_pow_toWord hyc]
    obtain ⟨e, he⟩ : ∃ e, nE = 2 + e := ⟨nE - 2, by unfold nE; omega⟩
    rw [he, List.replicate_add, List.flatten_append]
    simpa using List.prefix_append (y.toWord ++ y.toWord) _
  by_contra hge
  push_neg at hge
  -- by Fine–Wilf, |y| < |x|
  have hyx : y.toWord.length < x.toWord.length := by
    by_contra hle
    push_neg at hle
    exact hxne (fine_wilf_prim hxc hyc hxp hyp hcx hcy (by omega))
  -- y y is a prefix of c, hence of x^n, hence of x x
  have hyyc : y.toWord ++ y.toWord <+: c :=
    List.prefix_of_prefix_length_le hyy hcy (by simp; omega)
  have hxx : x.toWord ++ x.toWord <+: (x ^ nE).toWord := by
    rw [cycRed_pow_toWord hxc]
    obtain ⟨e, he⟩ : ∃ e, nE = 2 + e := ⟨nE - 2, by unfold nE; omega⟩
    rw [he, List.replicate_add, List.flatten_append]
    simpa using List.prefix_append (x.toWord ++ x.toWord) _
  have hyyxx : y.toWord ++ y.toWord <:+: x.toWord ++ x.toWord :=
    (List.prefix_of_prefix_length_le (hyyc.trans hcx) hxx (by simp; omega)).isInfix
  rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | h2i
  · -- x is a single letter, but |y| < |x| = 1 is impossible
    have := rel_one_len hS (by omega) hx
    omega
  · -- y ∈ Cycl_{i-1}, so by Lemma 4.7 y cyclically contains a^τ
    have hycl : y ∈ Cycl can Rel (i - 1) := by
      unfold Cycl at hycyc ⊢
      rw [if_neg (by omega)] at hycyc
      rw [if_neg (by omega)]
      obtain ⟨-, ⟨B, hB, hocc⟩, -⟩ := hycyc
      refine ⟨hyc, ⟨B, can_chain hS (by omega) (by omega) hB, ?_⟩, y, 1, le_rfl,
        (pow_one y).symm, hyp, ?_⟩
      · have hpre : (y ^ tau).toWord <+: ((y ^ nE) ^ tau).toWord := by
          rw [← pow_mul, cycRed_pow_toWord hyc, cycRed_pow_toWord hyc]
          obtain ⟨e, he⟩ : ∃ e, nE * tau = tau + e := ⟨nE * tau - tau, by unfold nE tau; omega⟩
          rw [he, List.replicate_add, List.flatten_append]
          exact List.prefix_append _ _
        exact hpre.isInfix.trans hocc
      · exact fun hmem => hynot (relU_mono (le_refl 0) (by omega) hmem)
    have hynU : y ^ nE ∉ RelU Rel 1 i := fun hmem => hynot (relU_mono (by omega) (by omega) hmem)
    obtain ⟨a, ha0, ha1, hac, hai⟩ := lemma47 hS h2i (by omega) _ y rfl hyp hycl hynU
    have hxa : CycContains x (a ^ tau).toWord :=
      ⟨by have := hac.1; omega, hac.2.trans hyyxx⟩
    rcases (show i = 2 ∨ 3 ≤ i by omega) with rfl | h3
    · exact rel_cond2 hS (by omega) hx a ha0 ha1 hxa
    · exact cor46 hS (by omega) (by omega) (hai h3) hx hxa

/-- IH 5 for all pairs of ranks 1 ≤ i ≤ j ≤ r, in particular for the new rank r. -/
lemma ih5_upto (hS : Stage can Rel r) {i j : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    IH5 Rel i j := by
  rcases Nat.lt_or_ge i j with hlt | hge
  · intro x y c hx hy _ hcx hcy
    exact ⟨fun _ => cor411 hS h1 hlt hj hx hy hcx hcy, fun h => absurd h (by omega)⟩
  · obtain rfl : i = j := by omega
    exact ih5_same hS h1 hj

/-- IH 7 and IH 3 below rank r give: Cycl_k (k < r) is closed under inverses (Lemma 4.3(2)). -/
lemma cycl_inv (hS : Stage can Rel r) {k : ℕ} (hk : k < r) {A : F} (hA : A ∈ Cycl can Rel k) :
    A⁻¹ ∈ Cycl can Rel k := by
  unfold Cycl at hA ⊢
  by_cases hk0 : k = 0
  · rw [if_pos hk0] at hA ⊢
    exact cycRed_inv hA
  rw [if_neg hk0] at hA ⊢
  obtain ⟨hcr, ⟨B, ⟨B0, hB0⟩, hocc⟩, A1, K, hK, hAe, hA1p, hA1n⟩ := hA
  have h7 := (hS.2.2 k hk).2.2.1.2.1
  refine ⟨cycRed_inv hcr, ⟨B⁻¹, ⟨B0⁻¹, by rw [h7, hB0]⟩, ?_⟩, A1⁻¹, K, hK, by rw [hAe, inv_pow], prim_inv hA1p, ?_⟩
  · rw [pow_inv_toWord, FreeGroup.toWord_inv]
    exact invRev_infix hocc
  · intro hmem
    apply hA1n
    simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hmem ⊢
    obtain ⟨j, hj, hjm⟩ := hmem
    refine ⟨j, hj, ?_⟩
    have h3 := (hS.2.2 j (by omega)).2.1.1
    have := h3 _ hjm
    rwa [inv_pow, inv_inv] at this

/-- Membership of a relator of rank 1 ≤ i ≤ r in Rel_i is closed under inverting the root. -/
lemma rel_inv (hS : Stage can Rel r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) {x : F}
    (hx : x ^ nE ∈ Rel i) : (x⁻¹) ^ nE ∈ Rel i := by
  obtain ⟨hxp, hxc, hcyc⟩ := rel_root hS h1 hi hx
  have hcyci : (x⁻¹) ^ nE ∈ Cycl can Rel (i - 1) := by
    rw [inv_pow]; exact cycl_inv hS (by omega) hcyc
  have hdef := stage_relDef hS hi
  unfold RelDef at hdef
  rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | h3
  · simp only [if_neg (show (1 : ℕ) ≠ 0 by omega), if_pos rfl] at hdef
    rw [hdef]
    refine ⟨x⁻¹, rfl, hcyci, ?_⟩
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    exact rel_one_len hS hi hx
  · simp only [if_neg (show (2 : ℕ) ≠ 0 by omega), if_neg (show (2 : ℕ) ≠ 1 by omega),
      if_pos rfl] at hdef
    have hx' := hx
    rw [hdef] at hx' ⊢
    obtain ⟨x', e, -, -, hl, hcond⟩ := hx'
    have : x = x' := root_unique (by unfold nE; omega) e (cycl_cycRed hcyc)
    subst this
    refine ⟨x⁻¹, rfl, hcyci, prim_inv hxp, by rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]; exact hl,
      fun a ha ha1 hc => ?_⟩
    apply hcond a⁻¹ (by simpa [Cycl] using cycRed_inv (cycl_cycRed ha)) (inv_ne_one.mpr ha1)
    have := cycContains_inv hc
    rwa [inv_inv, ← pow_inv_toWord] at this
  · simp only [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
      if_neg (show i ≠ 2 by omega)] at hdef
    have hcond := rel_cond hS h3 hi hx
    rw [hdef]
    refine ⟨x⁻¹, rfl, hcyci, prim_inv hxp, fun a ha hap hc => ?_⟩
    have hc' := cycContains_inv hc
    rw [inv_inv, ← pow_inv_toWord] at hc'
    have hmem := hcond a⁻¹ (by simpa [Cycl] using cycRed_inv (cycl_cycRed ha)) (prim_inv hap) hc'
    simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hmem ⊢
    obtain ⟨j, hj, hjm⟩ := hmem
    refine ⟨j, hj, ?_⟩
    have h3' := (hS.2.2 j (by omega)).2.1.1
    have := h3' _ hjm
    rwa [inv_pow, inv_inv] at this

lemma mk_flatten_pow {L : List (Fin 2 × Bool)} (h : FreeGroup.IsReduced L) (n : ℕ) :
    FreeGroup.mk (List.replicate n L).flatten = FreeGroup.mk L ^ n := by
  rw [pow_mk_flatten, FreeGroup.toWord_mk, h.reduce_eq]

/-- Rotating the root of a relator gives a relator of the same rank. -/
lemma rel_rot (hS : Stage can Rel r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) {x : F}
    (hx : x ^ nE ∈ Rel i) {A B : List (Fin 2 × Bool)} (hAB : x.toWord = A ++ B) :
    FreeGroup.mk (B ++ A) ^ nE ∈ Rel i := by
  obtain ⟨hxp, hxc, hcyc⟩ := rel_root hS h1 hi hx
  have hn : nE ≠ 0 := by unfold nE; omega
  have hX3 : FreeGroup.IsReduced (List.replicate 3 x.toWord).flatten :=
    ((isCycRed_of_cycRed hxc).flatten_replicate 3).isReduced
  have hBABA : FreeGroup.IsReduced (B ++ A ++ (B ++ A)) :=
    hX3.infix ⟨A, B, by rw [hAB]; simp [List.replicate_succ, List.append_assoc]⟩
  have hBAred : FreeGroup.IsReduced (B ++ A) := hBABA.infix (List.infix_append_left)
  set y : F := FreeGroup.mk (B ++ A) with hydef
  have hyw : y.toWord = B ++ A := by rw [FreeGroup.toWord_mk, hBAred.reduce_eq]
  have hyc : CycRed y := by
    intro p q l h ⟨e1, e2⟩
    rw [hyw] at h
    rw [h] at hBABA
    have hpq : FreeGroup.IsReduced [q, p] :=
      hBABA.infix ⟨p :: l, l ++ [q], by simp [List.append_assoc]⟩
    rw [FreeGroup.isReduced_cons_cons] at hpq
    exact e2 (hpq.1 e1.symm).symm
  have hxeq : x = FreeGroup.mk A * FreeGroup.mk B := by
    rw [FreeGroup.mul_mk, ← hAB, FreeGroup.mk_toWord]
  have hconj : y = (FreeGroup.mk A)⁻¹ * x * FreeGroup.mk A := by
    rw [hxeq, hydef, ← FreeGroup.mul_mk]; group
  have hyp : IsPrimitive y := by
    refine ⟨fun h => hxp.1 ?_, fun b m hm hb => ?_⟩
    · have hx' : x = FreeGroup.mk A * y * (FreeGroup.mk A)⁻¹ := by rw [hconj]; group
      rw [hx', h]; group
    · apply hxp.2 (FreeGroup.mk A * b * (FreeGroup.mk A)⁻¹) m hm
      rw [conj_pow, hb, hconj]; group
  have hlen : y.toWord.length = x.toWord.length := by rw [hyw, hAB]; simp; omega
  have hxnot := rel_not_lower hS h1 hi hx
  have hcycl : y ^ nE ∈ Cycl can Rel (i - 1) := by
    unfold Cycl
    by_cases hi1 : i - 1 = 0
    · rw [if_pos hi1]; exact cycRed_pow hyc _
    rw [if_neg hi1]
    have hcyc' := hcyc
    unfold Cycl at hcyc'
    rw [if_neg hi1] at hcyc'
    obtain ⟨-, ⟨B0, hB0, hocc⟩, -⟩ := hcyc'
    have hxtau : (x ^ tau).toWord <:+: B0.toWord := by
      have hp : (x ^ tau).toWord <+: ((x ^ nE) ^ tau).toWord := by
        rw [← pow_mul, cycRed_pow_toWord hxc, cycRed_pow_toWord hxc]
        obtain ⟨e, he⟩ : ∃ e, nE * tau = tau + e := ⟨nE * tau - tau, by unfold nE tau; omega⟩
        rw [he, List.replicate_add, List.flatten_append]
        exact List.prefix_append _ _
      exact hp.isInfix.trans hocc
    obtain ⟨s0, t0, hst⟩ := hxtau
    have h11 := (hS.2.2 (i - 1) (by omega)).2.2.2.2.1
    obtain ⟨C, hC, hCw⟩ := h11 x s0 t0 s0 t0 hxp hxnot ⟨B0, hB0, hst.symm⟩ ⟨B0, hB0, hst.symm⟩
      (nE * tau + 1) (by unfold nE tau; omega)
    refine ⟨cycRed_pow hyc _, ⟨C, hC, ?_⟩, y, nE, by unfold nE; omega, rfl, hyp, ?_⟩
    · rw [hCw, ← pow_mul, cycRed_pow_toWord hyc, cycRed_pow_toWord hxc, hyw, hAB, ← rot_pow B A]
      exact ⟨s0 ++ A, B ++ t0, by simp [List.append_assoc]⟩
    · intro hmem
      apply hxnot
      simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hmem ⊢
      obtain ⟨j, hj, hjm⟩ := hmem
      refine ⟨j, hj, ?_⟩
      have h3c := (hS.2.2 j (by omega)).2.1.2.1
      obtain ⟨k, hk⟩ : ∃ k, nE = k + 1 := ⟨nE - 1, by omega⟩
      have hw : (y ^ nE).toWord = B ++ (A ++ (List.replicate k (B ++ A)).flatten) := by
        rw [cycRed_pow_toWord hyc, hyw, hk, List.replicate_succ, List.flatten_cons]
        simp [List.append_assoc]
      have hm := h3c _ hjm B (A ++ (List.replicate k (B ++ A)).flatten) hw
      have hre : A ++ (List.replicate k (B ++ A)).flatten ++ B = (x ^ nE).toWord := by
        rw [cycRed_pow_toWord hxc, hAB, hk, rot_pow B A k]
      rwa [hre, FreeGroup.mk_toWord] at hm
  have hdef := stage_relDef hS hi
  unfold RelDef at hdef
  rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | h3
  · simp only [if_neg (show (1 : ℕ) ≠ 0 by omega), if_pos rfl] at hdef
    rw [hdef]
    exact ⟨y, rfl, hcycl, by rw [hlen]; exact rel_one_len hS hi hx⟩
  · simp only [if_neg (show (2 : ℕ) ≠ 0 by omega), if_neg (show (2 : ℕ) ≠ 1 by omega),
      if_pos rfl] at hdef
    have hx2 := hx
    rw [hdef] at hx2 ⊢
    obtain ⟨x0, e, -, -, hl, hcond⟩ := hx2
    have hx0 : x = x0 := root_unique hn e (cycl_cycRed hcyc)
    subst hx0
    exact ⟨y, rfl, hcycl, hyp, by rw [hlen]; exact hl,
      fun a ha ha1 hc => hcond a ha ha1 (cycContains_rot hAB hyw hc)⟩
  · simp only [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
      if_neg (show i ≠ 2 by omega)] at hdef
    have hcond := rel_cond hS h3 hi hx
    rw [hdef]
    exact ⟨y, rfl, hcycl, hyp, fun a ha hap hc => hcond a ha hap (cycContains_rot hAB hyw hc)⟩

/-- Relators of rank 1 ≤ i ≤ r are closed under cyclic shifts. -/
lemma rel_shift (hS : Stage can Rel r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) {x : F}
    (hx : x ^ nE ∈ Rel i) : ∀ (m : ℕ) (s t : List (Fin 2 × Bool)), s.length = m →
      (x ^ nE).toWord = s ++ t → FreeGroup.mk (t ++ s) ∈ Rel i := by
  obtain ⟨hxp, hxc, -⟩ := rel_root hS h1 hi hx
  have hX1 := cycRed_ne_one_len hxp.1
  obtain ⟨k, hk⟩ : ∃ k, nE = k + 1 := ⟨nE - 1, by unfold nE; omega⟩
  set R := (List.replicate k x.toWord).flatten with hR
  have hxw : (x ^ nE).toWord = x.toWord ++ R := by
    rw [cycRed_pow_toWord hxc, hk, List.replicate_succ, List.flatten_cons]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro s t hm hst
  rcases Nat.lt_or_ge s.length x.toWord.length with hlt | hge
  · obtain ⟨B, hB⟩ : s <+: x.toWord := by
      have h1' : s <+: (x ^ nE).toWord := ⟨t, hst.symm⟩
      have h2' : x.toWord <+: (x ^ nE).toWord := ⟨_, hxw.symm⟩
      exact List.prefix_of_prefix_length_le h1' h2' hlt.le
    have ht : t = B ++ R := by
      rw [hxw, ← hB, List.append_assoc] at hst
      exact (List.append_cancel_left hst).symm
    have hts : t ++ s = (List.replicate nE (B ++ s)).flatten := by
      rw [ht, hk, ← rot_pow s B k, hR, ← hB]
    have hBs : FreeGroup.IsReduced (B ++ s) :=
      (((isCycRed_of_cycRed hxc).flatten_replicate 2).isReduced).infix
        ⟨s, B, by rw [← hB]; simp [List.replicate_succ, List.append_assoc]⟩
    rw [hts, mk_flatten_pow hBs]
    exact rel_rot hS h1 hi hx hB.symm
  · obtain ⟨s1, hs1⟩ : x.toWord <+: s := by
      have h1' : s <+: (x ^ nE).toWord := ⟨t, hst.symm⟩
      have h2' : x.toWord <+: (x ^ nE).toWord := ⟨_, hxw.symm⟩
      exact List.prefix_of_prefix_length_le h2' h1' hge
    have hrest : s1 ++ t = R := by
      rw [hxw, ← hs1, List.append_assoc] at hst
      exact (List.append_cancel_left hst).symm
    have hnew : (x ^ nE).toWord = s1 ++ (t ++ x.toWord) := by
      have e : (x ^ nE).toWord = R ++ x.toWord := by
        rw [cycRed_pow_toWord hxc, hk, List.replicate_succ', List.flatten_append, hR]
        simp
      rw [e, ← hrest, List.append_assoc]
    have hres := ih s1.length (by rw [← hm, ← hs1]; simp; omega) s1 (t ++ x.toWord) rfl hnew
    rwa [List.append_assoc, hs1] at hres

lemma rel_mem_pow (hS : Stage can Rel r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) {y : F}
    (hy : y ∈ Rel i) : ∃ x : F, y = x ^ nE := by
  have hdef := stage_relDef hS hi
  unfold RelDef at hdef
  rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | h3
  · simp only [if_neg (show (1 : ℕ) ≠ 0 by omega), if_pos rfl] at hdef
    rw [hdef] at hy; obtain ⟨x, e, -⟩ := hy; exact ⟨x, e⟩
  · simp only [if_neg (show (2 : ℕ) ≠ 0 by omega), if_neg (show (2 : ℕ) ≠ 1 by omega),
      if_pos rfl] at hdef
    rw [hdef] at hy; obtain ⟨x, e, -⟩ := hy; exact ⟨x, e⟩
  · simp only [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
      if_neg (show i ≠ 2 by omega)] at hdef
    rw [hdef] at hy; obtain ⟨x, e, -⟩ := hy; exact ⟨x, e⟩

/-- Lemma 4.5: IH 3 holds for the relators of the new rank r. -/
lemma ih3_new (hS : Stage can Rel r) (hr : 1 ≤ r) : IH3 Rel r := by
  refine ⟨?_, ?_, ?_, fun _ y hy => ?_⟩
  · intro y hy
    obtain ⟨x, hxy⟩ := rel_mem_pow hS hr le_rfl hy
    rw [hxy] at hy ⊢
    rw [← inv_pow]
    exact rel_inv hS hr le_rfl hy
  · intro y hy s t hst
    obtain ⟨x, hxy⟩ := rel_mem_pow hS hr le_rfl hy
    rw [hxy] at hy hst
    exact rel_shift hS hr le_rfl hy _ s t rfl hst
  · intro j hj
    rw [Set.disjoint_left]
    intro y hyj hyr
    obtain ⟨x, hxy⟩ := rel_mem_pow hS hr le_rfl hyr
    rw [hxy] at hyj hyr
    exact rel_not_lower hS hr le_rfl hyr (rel_mem_relU (by omega) (by omega) hyj)
  · obtain ⟨x, hxy⟩ := rel_mem_pow hS hr le_rfl hy
    rw [hxy] at hy
    exact ⟨x, (rel_root hS hr le_rfl hy).1, hxy⟩


/-! ### Section 3 toolkit at ranks below r -/

/-- IH 6 on the range: canonical words are fixed. -/
lemma stage_fix (hS : Stage can Rel r) {i : ℕ} (hi : i < r) (A : F) : can i (can i A) = can i A :=
  (hS.2.2 i hi).2.2.1.1 _ ⟨A, rfl⟩

/-- A word is equivalent to its canonical form modulo the relators of rank ≤ i (Remark 3.4). -/
lemma stage_equiv (hS : Stage can Rel r) {i : ℕ} (hi : i < r) (A : F) :
    can i A * A⁻¹ ∈ Clo Rel i :=
  ((hS.2.2 i hi).2.2.1.2.2.1 _ _).mpr (stage_fix hS hi A)

/-- Corollary 3.5: canonical forms of products may be taken factorwise. -/
lemma cor35_left (hS : Stage can Rel r) {i : ℕ} (hi : i < r) (A B : F) :
    can i (can i A * B) = can i (A * B) := by
  apply ((hS.2.2 i hi).2.2.1.2.2.1 _ _).mp
  have e : (can i A * B) * (A * B)⁻¹ = can i A * A⁻¹ := by group
  rw [e]; exact stage_equiv hS hi A

lemma cor35_right (hS : Stage can Rel r) {i : ℕ} (hi : i < r) (A B : F) :
    can i (A * can i B) = can i (A * B) := by
  apply ((hS.2.2 i hi).2.2.1.2.2.1 _ _).mp
  have hN : (Clo Rel i).Normal := Subgroup.normalClosure_normal
  have e : (A * can i B) * (A * B)⁻¹ = A * (can i B * B⁻¹) * A⁻¹ := by group
  rw [e]; exact hN.conj_mem _ (stage_equiv hS hi B) A

lemma cor35_both (hS : Stage can Rel r) {i : ℕ} (hi : i < r) (A B : F) :
    can i (can i A * can i B) = can i (A * B) := by
  rw [cor35_left hS hi, cor35_right hS hi]

/-- Corollary 3.7, one instance: the canonical form of a prefix L a^N (N ≥ 2τ) of a canonical word
replaces the last τ periods by a word X ≡ a^τ. -/
lemma cor37_inst (hS : Stage can Rel r) {i : ℕ} (hi : i < r) {a : F} (hap : IsPrimitive a)
    (hac : CycRed a) (han : a ^ nE ∉ RelU Rel 0 i) {L M : List (Fin 2 × Bool)} {N : ℕ}
    (hN : 2 * tau ≤ N) (hC : ∃ C ∈ Can can i, C.toWord = L ++ (a ^ N).toWord ++ M) :
    ∃ X : F, X * (a ^ tau)⁻¹ ∈ Clo Rel i ∧
      (can i (FreeGroup.mk (L ++ (a ^ N).toWord))).toWord = L ++ (a ^ (N - tau)).toWord ++ X.toWord := by
  obtain ⟨C, hCcan, hCw⟩ := hC
  have hW : (a ^ N).toWord = (a ^ (N - tau)).toWord ++ (a ^ tau).toWord := by
    rw [cycRed_pow_toWord hac, cycRed_pow_toWord hac, cycRed_pow_toWord hac, ← List.flatten_append,
      ← List.replicate_add, Nat.sub_add_cancel (by unfold tau at *; omega)]
  have h12 := (hS.2.2 i hi).2.2.2.2.2.1
  obtain ⟨P', D1, D3, htri, hsplit, hcanP⟩ :=
    h12 C hCcan (L ++ (a ^ N).toWord) ⟨M, by rw [hCw]⟩
  -- D1 cannot contain a full a^τ, so it lies inside the last τ periods
  have hsufW : (a ^ tau).toWord <:+ L ++ (a ^ N).toWord := by
    rw [hW]; exact ⟨L ++ (a ^ (N - tau)).toWord, by simp [List.append_assoc]⟩
  have hsufD : D1.toWord <:+ L ++ (a ^ N).toWord := ⟨P'.toWord, hsplit.symm⟩
  have hD1short : D1.toWord.length ≤ (a ^ tau).toWord.length := by
    by_contra hlong
    push_neg at hlong
    have hin : (a ^ tau).toWord <:+ D1.toWord := List.suffix_of_suffix_length_le hsufW hsufD hlong.le
    apply htri.1 a hap (fun hm => han (relU_mono (by omega) le_rfl hm))
    exact hin.isInfix
  obtain ⟨u, hu⟩ : D1.toWord <:+ (a ^ tau).toWord :=
    List.suffix_of_suffix_length_le hsufD hsufW hD1short
  have hP' : P'.toWord = L ++ (a ^ (N - tau)).toWord ++ u := by
    have e : P'.toWord ++ D1.toWord = (L ++ (a ^ (N - tau)).toWord ++ u) ++ D1.toWord := by
      rw [← hsplit, hW, ← hu]; simp [List.append_assoc]
    exact List.append_cancel_right e
  have hred : FreeGroup.IsReduced (u ++ D3.toWord) :=
    (@FreeGroup.isReduced_toWord _ _ (can i (FreeGroup.mk (L ++ (a ^ N).toWord)))).infix
      ⟨L ++ (a ^ (N - tau)).toWord, [], by rw [hcanP, hP']; simp [List.append_assoc]⟩
  refine ⟨FreeGroup.mk (u ++ D3.toWord), ?_, ?_⟩
  · have hN' : (Clo Rel i).Normal := Subgroup.normalClosure_normal
    have hD : D3 * D1⁻¹ ∈ Clo Rel i := by
      have h := htri.2.2.2
      rw [mul_one] at h
      have := Subgroup.inv_mem _ h
      simpa using this
    have hX : FreeGroup.mk (u ++ D3.toWord) = FreeGroup.mk u * D3 := by
      rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
    have hA : a ^ tau = FreeGroup.mk u * D1 := by
      rw [show D1 = FreeGroup.mk D1.toWord from FreeGroup.mk_toWord.symm, FreeGroup.mul_mk, hu,
        FreeGroup.mk_toWord]
    rw [hX, hA]
    have e : FreeGroup.mk u * D3 * (FreeGroup.mk u * D1)⁻¹ =
        FreeGroup.mk u * (D3 * D1⁻¹) * (FreeGroup.mk u)⁻¹ := by group
    rw [e]
    exact hN'.conj_mem _ hD _
  · rw [hcanP, hP', FreeGroup.toWord_mk, hred.reduce_eq]
    simp [List.append_assoc]

/-- Corollary 3.7 (first claim, with uniformity): the word X depends only on a and i. -/
lemma cor37 (hS : Stage can Rel r) {i : ℕ} (hi : i < r) {a : F} (hap : IsPrimitive a)
    (hac : CycRed a) (han : a ^ nE ∉ RelU Rel 0 i) {L0 M0 : List (Fin 2 × Bool)} {N0 : ℕ}
    (hN0 : 2 * tau ≤ N0) (hC0 : ∃ C ∈ Can can i, C.toWord = L0 ++ (a ^ N0).toWord ++ M0) :
    ∃ X : F, X * (a ^ tau)⁻¹ ∈ Clo Rel i ∧
      ∀ (L M : List (Fin 2 × Bool)) (N : ℕ), 2 * tau ≤ N →
        (∃ C ∈ Can can i, C.toWord = L ++ (a ^ N).toWord ++ M) →
        (can i (FreeGroup.mk (L ++ (a ^ N).toWord))).toWord =
          L ++ (a ^ (N - tau)).toWord ++ X.toWord := by
  obtain ⟨X, hXeq, hX0⟩ := cor37_inst hS hi hap hac han hN0 hC0
  refine ⟨X, hXeq, fun L M N hN hC => ?_⟩
  obtain ⟨C, hCcan, hCw⟩ := hC
  have hsplitN : ∀ K, tau ≤ K → (a ^ K).toWord = (a ^ tau).toWord ++ (a ^ (K - tau)).toWord := by
    intro K hK
    rw [cycRed_pow_toWord hac, cycRed_pow_toWord hac, cycRed_pow_toWord hac, ← List.flatten_append,
      ← List.replicate_add, Nat.add_sub_cancel' hK]
  -- the canonical word of the first instance: (L0 a^(N0 - 2τ)) a^τ X
  have hC0' : ∃ C ∈ Can can i,
      C.toWord = L0 ++ (a ^ (N0 - tau - tau)).toWord ++ (a ^ tau).toWord ++ X.toWord := by
    refine ⟨can i (FreeGroup.mk (L0 ++ (a ^ N0).toWord)), ⟨_, rfl⟩, ?_⟩
    rw [hX0]
    have e : (a ^ (N0 - tau)).toWord = (a ^ (N0 - tau - tau)).toWord ++ (a ^ tau).toWord := by
      rw [cycRed_pow_toWord hac, cycRed_pow_toWord hac, cycRed_pow_toWord hac, ← List.flatten_append,
        ← List.replicate_add, Nat.sub_add_cancel (by unfold tau at *; omega)]
    rw [e]; simp [List.append_assoc]
  have h11 := (hS.2.2 i hi).2.2.2.2.1
  obtain ⟨D, hDcan, hDw⟩ := h11 a L ((a ^ (N - tau)).toWord ++ M)
    (L0 ++ (a ^ (N0 - tau - tau)).toWord) X.toWord hap han
    ⟨C, hCcan, by rw [hCw, hsplitN N (by unfold tau at *; omega)]; simp [List.append_assoc]⟩
    (by obtain ⟨C', hC', hC'w⟩ := hC0'; exact ⟨C', hC', by rw [hC'w]⟩)
    (N - tau) (by unfold tau at *; omega)
  have h68 := (hS.2.2 i hi).2.2.1
  -- D ≡ L a^N, so both have canonical form D
  have hDeq : D * (FreeGroup.mk (L ++ (a ^ N).toWord))⁻¹ ∈ Clo Rel i := by
    have hN' : (Clo Rel i).Normal := Subgroup.normalClosure_normal
    have hDm : D = FreeGroup.mk L * a ^ (N - tau) * X := by
      rw [← FreeGroup.mk_toWord (x := D), hDw, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
        FreeGroup.mk_toWord, FreeGroup.mk_toWord]
    have hLm : FreeGroup.mk (L ++ (a ^ N).toWord) = FreeGroup.mk L * a ^ (N - tau) * a ^ tau := by
      rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc, ← pow_add,
        Nat.sub_add_cancel (by unfold tau at *; omega)]
    rw [hDm, hLm]
    have e : FreeGroup.mk L * a ^ (N - tau) * X * (FreeGroup.mk L * a ^ (N - tau) * a ^ tau)⁻¹ =
        (FreeGroup.mk L * a ^ (N - tau)) * (X * (a ^ tau)⁻¹) * (FreeGroup.mk L * a ^ (N - tau))⁻¹ := by
      group
    rw [e]
    exact hN'.conj_mem _ hXeq _
  have hcan := (h68.2.2.1 _ _).mp hDeq
  rw [← hcan, h68.1 D hDcan, hDw]

lemma relU_inv_not (hS : Stage can Rel r) {i : ℕ} (hi : i < r) {a : F}
    (han : a ^ nE ∉ RelU Rel 0 i) : (a⁻¹) ^ nE ∉ RelU Rel 0 i := by
  intro hmem
  apply han
  simp only [RelU, Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hmem ⊢
  obtain ⟨j, hj, hjm⟩ := hmem
  refine ⟨j, hj, ?_⟩
  have h3 := (hS.2.2 j (by omega)).2.1.1
  have := h3 _ hjm
  rwa [inv_pow, inv_inv] at this

lemma can_inv_mem (hS : Stage can Rel r) {i : ℕ} (hi : i < r) {C : F} (hC : C ∈ Can can i) :
    C⁻¹ ∈ Can can i := by
  obtain ⟨C0, rfl⟩ := hC
  exact ⟨C0⁻¹, (hS.2.2 i hi).2.2.1.2.1 C0⟩

/-- Corollary 3.7 (second claim, with uniformity): for suffixes a^N R (N ≥ 2τ) of canonical
words, can_i(a^N R) = Y a^(N-τ) R with Y ≡ a^τ depending only on a and i. -/
lemma cor37_right (hS : Stage can Rel r) {i : ℕ} (hi : i < r) {a : F} (hap : IsPrimitive a)
    (hac : CycRed a) (han : a ^ nE ∉ RelU Rel 0 i) {L0 M0 : List (Fin 2 × Bool)} {N0 : ℕ}
    (hN0 : 2 * tau ≤ N0) (hC0 : ∃ C ∈ Can can i, C.toWord = L0 ++ (a ^ N0).toWord ++ M0) :
    ∃ Y : F, Y * (a ^ tau)⁻¹ ∈ Clo Rel i ∧
      ∀ (L M : List (Fin 2 × Bool)) (N : ℕ), 2 * tau ≤ N →
        (∃ C ∈ Can can i, C.toWord = L ++ (a ^ N).toWord ++ M) →
        (can i (FreeGroup.mk ((a ^ N).toWord ++ M))).toWord =
          Y.toWord ++ (a ^ (N - tau)).toWord ++ M := by
  -- inverted instances of the left version for a⁻¹
  have hinst : ∀ (L M : List (Fin 2 × Bool)) (N : ℕ),
      (∃ C ∈ Can can i, C.toWord = L ++ (a ^ N).toWord ++ M) →
      ∃ C ∈ Can can i, C.toWord = FreeGroup.invRev M ++ ((a⁻¹) ^ N).toWord ++ FreeGroup.invRev L := by
    rintro L M N ⟨C, hC, hCw⟩
    refine ⟨C⁻¹, can_inv_mem hS hi hC, ?_⟩
    rw [FreeGroup.toWord_inv, hCw, pow_inv_toWord]
    simp [FreeGroup.invRev_append, List.append_assoc]
  obtain ⟨X, hXeq, hX⟩ := cor37 hS hi (prim_inv hap) (cycRed_inv hac) (relU_inv_not hS hi han)
    hN0 (hinst L0 M0 N0 hC0)
  have hN' : (Clo Rel i).Normal := Subgroup.normalClosure_normal
  refine ⟨X⁻¹, ?_, fun L M N hN hC => ?_⟩
  · -- X ≡ a^{-τ} gives X⁻¹ ≡ a^τ
    have h1 : X * a ^ tau ∈ Clo Rel i := by
      have := hXeq
      rwa [inv_pow, inv_inv] at this
    have h2 : a ^ tau * X ∈ Clo Rel i := by
      have := hN'.conj_mem _ h1 (a ^ tau)
      simpa [mul_assoc] using this
    have := Subgroup.inv_mem _ h2
    simpa [mul_inv_rev] using this
  · have h7 := (hS.2.2 i hi).2.2.1.2.1
    have hXi := hX (FreeGroup.invRev M) (FreeGroup.invRev L) N hN (hinst L M N hC)
    have hmk : FreeGroup.mk ((a ^ N).toWord ++ M) =
        (FreeGroup.mk (FreeGroup.invRev M ++ ((a⁻¹) ^ N).toWord))⁻¹ := by
      rw [FreeGroup.inv_mk, FreeGroup.invRev_append, FreeGroup.invRev_invRev, pow_inv_toWord,
        FreeGroup.invRev_invRev]
    rw [hmk, h7, FreeGroup.toWord_inv, hXi]
    rw [FreeGroup.toWord_inv, pow_inv_toWord]
    simp [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc]

/-- Corollary 3.8: inserting M ≡ a^α inside a power a^(N1+N2) (N1 + N2 ≥ τ) of a canonical word
L a^(N1+N2) R gives canonical form L a^(N1+N2+α) R. Here M is an arbitrary element (Can_{-1}),
α ∈ ℤ, and K = N1 + N2 + α is assumed to be at least τ. -/
lemma cor38 (hS : Stage can Rel r) {i : ℕ} (hi : i < r) {a : F} (hap : IsPrimitive a)
    (hac : CycRed a) (han : a ^ nE ∉ RelU Rel 0 i) {L R : List (Fin 2 × Bool)} {N1 N2 K : ℕ}
    (hN : tau ≤ N1 + N2) (hC : ∃ C ∈ Can can i, C.toWord = L ++ (a ^ (N1 + N2)).toWord ++ R)
    {M : F} {α : ℤ} (hM : M * (a ^ α)⁻¹ ∈ Clo Rel i) (hK : (K : ℤ) = N1 + N2 + α)
    (hKt : tau ≤ K) :
    (can i (FreeGroup.mk L * a ^ N1 * M * a ^ N2 * FreeGroup.mk R)).toWord =
      L ++ (a ^ K).toWord ++ R := by
  obtain ⟨C, hCcan, hCw⟩ := hC
  have hW : ∀ P Q : ℕ, (a ^ (P + Q)).toWord = (a ^ P).toWord ++ (a ^ Q).toWord := by
    intro P Q
    rw [cycRed_pow_toWord hac, cycRed_pow_toWord hac, cycRed_pow_toWord hac, ← List.flatten_append,
      ← List.replicate_add]
  have e1 : (a ^ (N1 + N2)).toWord = (a ^ tau).toWord ++ (a ^ (N1 + N2 - tau)).toWord := by
    rw [← hW, Nat.add_sub_cancel' hN]
  have e2 : (a ^ (N1 + N2)).toWord = (a ^ (N1 + N2 - tau)).toWord ++ (a ^ tau).toWord := by
    rw [← hW, Nat.sub_add_cancel hN]
  have h11 := (hS.2.2 i hi).2.2.2.2.1
  obtain ⟨D, hDcan, hDw⟩ := h11 a L ((a ^ (N1 + N2 - tau)).toWord ++ R)
    (L ++ (a ^ (N1 + N2 - tau)).toWord) R hap han
    ⟨C, hCcan, by rw [hCw, e1]; simp [List.append_assoc]⟩
    ⟨C, hCcan, by rw [hCw, e2]; simp [List.append_assoc]⟩ K hKt
  have h68 := (hS.2.2 i hi).2.2.1
  have hN' : (Clo Rel i).Normal := Subgroup.normalClosure_normal
  have hDeq : D * (FreeGroup.mk L * a ^ N1 * M * a ^ N2 * FreeGroup.mk R)⁻¹ ∈ Clo Rel i := by
    have hDm : D = FreeGroup.mk L * a ^ (K : ℤ) * FreeGroup.mk R := by
      rw [← FreeGroup.mk_toWord (x := D), hDw, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
        FreeGroup.mk_toWord, zpow_natCast]
    have hpow : a ^ (K : ℤ) = a ^ (N1 : ℤ) * a ^ α * a ^ (N2 : ℤ) := by
      rw [← zpow_add, ← zpow_add, hK]; congr 1; ring
    have hM' : a ^ α * M⁻¹ ∈ Clo Rel i := by
      have := Subgroup.inv_mem _ hM
      simpa [mul_inv_rev] using this
    rw [hDm, hpow, ← zpow_natCast a N1, ← zpow_natCast a N2]
    have e : FreeGroup.mk L * (a ^ (N1 : ℤ) * a ^ α * a ^ (N2 : ℤ)) * FreeGroup.mk R *
        (FreeGroup.mk L * a ^ (N1 : ℤ) * M * a ^ (N2 : ℤ) * FreeGroup.mk R)⁻¹ =
        (FreeGroup.mk L * a ^ (N1 : ℤ)) * (a ^ α * M⁻¹) * (FreeGroup.mk L * a ^ (N1 : ℤ))⁻¹ := by
      group
    rw [e]
    exact hN'.conj_mem _ hM' _
  have hcan := (h68.2.2.1 _ _).mp hDeq
  rw [← hcan, h68.1 D hDcan, hDw]

/-- Corollary 3.9 (in the generality its proof gives): if can_i(A·B1) = P a^τ R where
B1 = Q a^τ R, and B2 = Q a^τ R1 is canonical, then can_i(A·B2) = P a^τ R1. (The paper's
instance has P = A'D3M, Q = X⁻¹D2M for a canonical triangle (D1, D2, D3).) -/
lemma cor39 (hS : Stage can Rel r) {i : ℕ} (hi : i < r) {a : F} (hap : IsPrimitive a)
    (han : a ^ nE ∉ RelU Rel 0 i) {A B1 B2 : F} {P Q R R1 : List (Fin 2 × Bool)}
    (hB1w : B1.toWord = Q ++ (a ^ tau).toWord ++ R) (hB2 : B2 ∈ Can can i)
    (hB2w : B2.toWord = Q ++ (a ^ tau).toWord ++ R1)
    (hAB1 : (can i (A * B1)).toWord = P ++ (a ^ tau).toWord ++ R) :
    (can i (A * B2)).toWord = P ++ (a ^ tau).toWord ++ R1 := by
  have h11 := (hS.2.2 i hi).2.2.2.2.1
  obtain ⟨D, hDcan, hDw⟩ := h11 a P R Q R1 hap han ⟨can i (A * B1), ⟨_, rfl⟩, hAB1⟩
    ⟨B2, hB2, hB2w⟩ tau le_rfl
  have h68 := (hS.2.2 i hi).2.2.1
  have hmk : ∀ (X : F) (l1 l2 : List (Fin 2 × Bool)), X.toWord = l1 ++ (a ^ tau).toWord ++ l2 →
      X = FreeGroup.mk l1 * a ^ tau * FreeGroup.mk l2 := by
    intro X l1 l2 h
    rw [← FreeGroup.mk_toWord (x := X), h, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
      FreeGroup.mk_toWord]
  have hc : (A * B1) * (can i (A * B1))⁻¹ ∈ Clo Rel i :=
    (h68.2.2.1 _ _).mpr (h68.1 _ ⟨_, rfl⟩).symm
  have hc' : can i (A * B1) * (A * B1)⁻¹ ∈ Clo Rel i := by
    have := Subgroup.inv_mem _ hc
    simpa [mul_inv_rev] using this
  have key : D * (A * B2)⁻¹ = can i (A * B1) * (A * B1)⁻¹ := by
    rw [hmk D _ _ hDw, hmk B2 _ _ hB2w, hmk _ _ _ hAB1, hmk B1 _ _ hB1w]
    group
  have hcan := (h68.2.2.1 D (A * B2)).mp (by rw [key]; exact hc')
  rw [← hcan, h68.1 D hDcan, hDw]

/-- Corollary 3.10: if L a^τ M b^τ W R and L1 a^τ M b^τ W R1 are canonical, then
can_i(L1 a^τ M b^τ W) is can_i(L a^τ M b^τ W) with L replaced by L1. -/
lemma cor310 (hS : Stage can Rel r) {i : ℕ} (hi : i < r) {a b : F} (hap : IsPrimitive a)
    (han : a ^ nE ∉ RelU Rel 0 i) (hbp : IsPrimitive b) (hbn : b ^ nE ∉ RelU Rel 0 i)
    {L L1 M W R R1 : List (Fin 2 × Bool)}
    (hA : ∃ C ∈ Can can i, C.toWord = L ++ (a ^ tau).toWord ++ M ++ (b ^ tau).toWord ++ W ++ R)
    (hA1 : ∃ C ∈ Can can i,
      C.toWord = L1 ++ (a ^ tau).toWord ++ M ++ (b ^ tau).toWord ++ W ++ R1) :
    ∃ Z : List (Fin 2 × Bool),
      (can i (FreeGroup.mk (L ++ (a ^ tau).toWord ++ M ++ (b ^ tau).toWord ++ W))).toWord = L ++ Z ∧
      (can i (FreeGroup.mk (L1 ++ (a ^ tau).toWord ++ M ++ (b ^ tau).toWord ++ W))).toWord =
        L1 ++ Z := by
  obtain ⟨C, hCcan, hCw⟩ := hA
  have h12 := (hS.2.2 i hi).2.2.2.2.2.1
  obtain ⟨P', D1, D3, htri, hsplit, hcanP⟩ :=
    h12 C hCcan (L ++ (a ^ tau).toWord ++ M ++ (b ^ tau).toWord ++ W) ⟨R, by rw [hCw]⟩
  have hsufW : (b ^ tau).toWord ++ W <:+ L ++ (a ^ tau).toWord ++ M ++ (b ^ tau).toWord ++ W :=
    ⟨L ++ (a ^ tau).toWord ++ M, by simp [List.append_assoc]⟩
  have hsufD : D1.toWord <:+ L ++ (a ^ tau).toWord ++ M ++ (b ^ tau).toWord ++ W :=
    ⟨P'.toWord, hsplit.symm⟩
  have hD1short : D1.toWord.length ≤ ((b ^ tau).toWord ++ W).length := by
    by_contra hlong
    push_neg at hlong
    have hin : (b ^ tau).toWord ++ W <:+ D1.toWord :=
      List.suffix_of_suffix_length_le hsufW hsufD hlong.le
    apply htri.1 b hbp (fun hm => hbn (relU_mono (by omega) le_rfl hm))
    exact (List.prefix_append _ _).isInfix.trans hin.isInfix
  obtain ⟨u, hu⟩ : D1.toWord <:+ (b ^ tau).toWord ++ W :=
    List.suffix_of_suffix_length_le hsufD hsufW hD1short
  have hP' : P'.toWord = L ++ (a ^ tau).toWord ++ M ++ u := by
    have e : P'.toWord ++ D1.toWord = (L ++ (a ^ tau).toWord ++ M ++ u) ++ D1.toWord := by
      rw [← hsplit, List.append_assoc (L ++ (a ^ tau).toWord ++ M) u, hu]
      simp [List.append_assoc]
    exact List.append_cancel_right e
  refine ⟨(a ^ tau).toWord ++ M ++ u ++ D3.toWord, ?_, ?_⟩
  · rw [hcanP, hP']; simp [List.append_assoc]
  · obtain ⟨C1, hC1can, hC1w⟩ := hA1
    have h11 := (hS.2.2 i hi).2.2.2.2.1
    obtain ⟨D, hDcan, hDw⟩ := h11 a L1 (M ++ (b ^ tau).toWord ++ W ++ R1) L (M ++ u ++ D3.toWord)
      hap han ⟨C1, hC1can, by rw [hC1w]; simp [List.append_assoc]⟩
      ⟨_, ⟨_, rfl⟩, by rw [hcanP, hP']; simp [List.append_assoc]⟩ tau le_rfl
    have h68 := (hS.2.2 i hi).2.2.1
    have hN' : (Clo Rel i).Normal := Subgroup.normalClosure_normal
    have hD : D3 * D1⁻¹ ∈ Clo Rel i := by
      have h := htri.2.2.2
      rw [mul_one] at h
      have := Subgroup.inv_mem _ h
      simpa using this
    have hDm : D = FreeGroup.mk L1 * a ^ tau * FreeGroup.mk M * FreeGroup.mk u * D3 := by
      rw [← FreeGroup.mk_toWord (x := D), hDw]
      simp only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc]
    have hT : FreeGroup.mk (L1 ++ (a ^ tau).toWord ++ M ++ (b ^ tau).toWord ++ W) =
        FreeGroup.mk L1 * a ^ tau * FreeGroup.mk M * FreeGroup.mk u * D1 := by
      rw [show L1 ++ (a ^ tau).toWord ++ M ++ (b ^ tau).toWord ++ W =
          L1 ++ (a ^ tau).toWord ++ M ++ (u ++ D1.toWord) by rw [hu]; simp [List.append_assoc]]
      simp only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc]
    have hmem : D * (FreeGroup.mk (L1 ++ (a ^ tau).toWord ++ M ++ (b ^ tau).toWord ++ W))⁻¹ ∈
        Clo Rel i := by
      rw [hDm, hT]
      have e : FreeGroup.mk L1 * a ^ tau * FreeGroup.mk M * FreeGroup.mk u * D3 *
          (FreeGroup.mk L1 * a ^ tau * FreeGroup.mk M * FreeGroup.mk u * D1)⁻¹ =
          (FreeGroup.mk L1 * a ^ tau * FreeGroup.mk M * FreeGroup.mk u) * (D3 * D1⁻¹) *
            (FreeGroup.mk L1 * a ^ tau * FreeGroup.mk M * FreeGroup.mk u)⁻¹ := by group
      rw [e]
      exact hN'.conj_mem _ hD _
    have hcan := (h68.2.2.1 _ _).mp hmem
    rw [← hcan, h68.1 D hDcan, hDw]
    simp [List.append_assoc]

/-- Section 4.4: fractional powers of rank j (prefixes of R^N, R ∈ Rel_j, given by a root x). -/
def FracPow (Rel : ℕ → Set F) (j : ℕ) (u : List (Fin 2 × Bool)) : Prop :=
  ∃ (x : F) (N : ℕ), x ^ nE ∈ Rel j ∧ u <+: (x ^ N).toWord

lemma take_eq_of_prefix {l1 l2 : List (Fin 2 × Bool)} (h : l1 <+: l2) {n : ℕ}
    (hn : n ≤ l1.length) : l1.take n = l2.take n := by
  obtain ⟨t, rfl⟩ := h
  rw [List.take_append_of_le_length hn]

lemma pow_take_eq {a : F} (hac : CycRed a) {K L n : ℕ} (hK : n ≤ K * a.toWord.length)
    (hL : n ≤ L * a.toWord.length) : (a ^ K).toWord.take n = (a ^ L).toWord.take n := by
  have hpre : ∀ P Q : ℕ, P ≤ Q → (a ^ P).toWord <+: (a ^ Q).toWord := by
    intro P Q hPQ
    refine ⟨(a ^ (Q - P)).toWord, ?_⟩
    rw [cycRed_pow_toWord hac, cycRed_pow_toWord hac, cycRed_pow_toWord hac, ← List.flatten_append,
      ← List.replicate_add, Nat.add_sub_cancel' hPQ]
  rcases le_total K L with h | h
  · exact take_eq_of_prefix (hpre K L h) (by rw [length_pow_of_cycRed hac]; exact hK)
  · exact (take_eq_of_prefix (hpre L K h) (by rw [length_pow_of_cycRed hac]; exact hL)).symm

/-- Remark 4.13: a word that is a prefix of a power of two rank-j relators and has at least τ+1
periods of the shorter root determines the relator: x^n = y^n. -/
lemma rem413 (hS : Stage can Rel r) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ r) {x y : F}
    (hx : x ^ nE ∈ Rel j) (hy : y ^ nE ∈ Rel j) {u : List (Fin 2 × Bool)} {K L : ℕ}
    (hux : u <+: (x ^ K).toWord) (huy : u <+: (y ^ L).toWord)
    (hlen : (tau + 1) * min x.toWord.length y.toWord.length ≤ u.length) : x ^ nE = y ^ nE := by
  obtain ⟨-, hxc, -⟩ := rel_root hS h1 hj hx
  obtain ⟨-, hyc, -⟩ := rel_root hS h1 hj hy
  set m := (tau + 1) * min x.toWord.length y.toWord.length with hm
  have hmn : ∀ z : F, CycRed z → min x.toWord.length y.toWord.length ≤ z.toWord.length →
      ∀ M, u <+: (z ^ M).toWord → u.take m <+: (z ^ nE).toWord := by
    intro z hzc hz M hu
    have hlu := hu.length_le
    rw [length_pow_of_cycRed hzc] at hlu
    have hmz : m ≤ nE * z.toWord.length := by
      rw [hm]; have := Nat.mul_le_mul_left (tau + 1) hz
      have h16 : (tau + 1) * z.toWord.length ≤ nE * z.toWord.length :=
        Nat.mul_le_mul_right _ (by unfold nE tau; omega)
      omega
    have e := pow_take_eq (K := M) (L := nE) hzc (by omega) hmz
    rw [take_eq_of_prefix hu hlen, e]
    exact List.take_prefix _ _
  have hcx := hmn x hxc (min_le_left _ _) K hux
  have hcy := hmn y hyc (min_le_right _ _) L huy
  have hcl : (u.take m).length = m := by rw [List.length_take]; omega
  by_contra hne
  rcases le_total x.toWord.length y.toWord.length with h | h
  · have := ((ih5_same hS h1 hj) x y _ hx hy hne hcx hcy).2 rfl h
    rw [hcl, hm, min_eq_left h] at this
    omega
  · have := ((ih5_same hS h1 hj) y x _ hy hx (Ne.symm hne) hcy hcx).2 rfl h
    rw [hcl, hm, min_eq_right h] at this
    omega

/-- Remark 4.13 for a single long fractional power: if u has ≥ τ+1 periods of x, any rank-j relator
y^n whose power has prefix u equals x^n. -/
lemma rem413_unique (hS : Stage can Rel r) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ r) {x y : F}
    (hx : x ^ nE ∈ Rel j) (hy : y ^ nE ∈ Rel j) {u : List (Fin 2 × Bool)} {K L : ℕ}
    (hux : u <+: (x ^ K).toWord) (huy : u <+: (y ^ L).toWord)
    (hlen : (tau + 1) * x.toWord.length ≤ u.length) : x ^ nE = y ^ nE :=
  rem413 hS h1 hj hx hy hux huy (le_trans (Nat.mul_le_mul_left _ (min_le_left _ _)) hlen)

/-- A factor of X^K is a prefix of a power of the cyclic shift (drop r X)(take r X). -/
lemma infix_pow_rot (X w : List (Fin 2 × Bool)) (K : ℕ) (hX : X ≠ [])
    (hw : w <:+: (List.replicate K X).flatten) :
    ∃ r, r ≤ X.length ∧ ∃ M, w <+: (List.replicate M (X.drop r ++ X.take r)).flatten := by
  obtain ⟨pre, q, h⟩ := hw
  set n := X.length with hn
  have hn0 : 0 < n := List.length_pos_iff.mpr hX
  set p := pre.length with hp
  have hd : w <+: (List.replicate K X).flatten.drop p := ⟨q, by rw [← h]; simp [p, List.append_assoc]⟩
  refine ⟨p % n, (Nat.mod_lt _ hn0).le, K - p / n, hd.trans ?_⟩
  rcases Nat.lt_or_ge (p / n) K with hlt | hge
  · obtain ⟨M', hM'⟩ : ∃ M', K = p / n + (M' + 1) := ⟨K - p / n - 1, by omega⟩
    have hK : (List.replicate K X).flatten =
        (List.replicate (p / n) X).flatten ++ (X ++ (List.replicate M' X).flatten) := by
      rw [hM', List.replicate_add, List.flatten_append, List.replicate_succ, List.flatten_cons]
    have hL1 : ((List.replicate (p / n) X).flatten).length = p / n * n := by simp [n]
    have hdm := Nat.div_add_mod' p n
    rw [hK, List.drop_append, List.drop_eq_nil_of_le (by rw [hL1]; omega),
      List.nil_append, hL1, show p - p / n * n = p % n by omega,
      List.drop_append_of_le_length (Nat.mod_lt _ hn0).le, show K - p / n = M' + 1 by omega,
      ← rot_pow (X.take (p % n)) (X.drop (p % n)) M', List.take_append_drop]
    exact List.prefix_append _ _
  · rw [List.drop_eq_nil_of_le]
    · exact List.nil_prefix
    · have : K * n ≤ p := by
        have := Nat.div_add_mod' p n
        have := Nat.mul_le_mul_right n hge
        omega
      simpa [n] using this

/-- Cut a prefix of a power of a cyclically reduced word down to a prefix of its n-th power. -/
lemma prefix_take_pow {z : F} (hzc : CycRed z) {u : List (Fin 2 × Bool)} {M m : ℕ}
    (hu : u <+: (z ^ M).toWord) (hm : m ≤ u.length) (hmz : m ≤ nE * z.toWord.length) :
    u.take m <+: (z ^ nE).toWord := by
  have hlu := hu.length_le
  rw [length_pow_of_cycRed hzc] at hlu
  have e := pow_take_eq (K := M) (L := nE) hzc (by omega) hmz
  rw [take_eq_of_prefix hu hm, e]
  exact List.take_prefix _ _

/-- IH 5 within rank j for arbitrary powers: a common prefix of powers of two distinct rank-j
relators x^n ≠ y^n with |x| ≤ |y| is shorter than min((τ+1)|x|, 2|y|). -/
lemma overlap_pow (hS : Stage can Rel r) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ r) {x y : F}
    (hx : x ^ nE ∈ Rel j) (hy : y ^ nE ∈ Rel j) (hne : x ^ nE ≠ y ^ nE)
    (hle : x.toWord.length ≤ y.toWord.length) {c : List (Fin 2 × Bool)} {K L : ℕ}
    (hcx : c <+: (x ^ K).toWord) (hcy : c <+: (y ^ L).toWord) :
    c.length < min ((tau + 1) * x.toWord.length) (2 * y.toWord.length) := by
  obtain ⟨-, hxc, -⟩ := rel_root hS h1 hj hx
  obtain ⟨-, hyc, -⟩ := rel_root hS h1 hj hy
  by_contra hcon
  push_neg at hcon
  set m := min ((tau + 1) * x.toWord.length) (2 * y.toWord.length) with hm
  have hmx : m ≤ nE * x.toWord.length := by
    have : m ≤ (tau + 1) * x.toWord.length := min_le_left _ _
    have : (tau + 1) * x.toWord.length ≤ nE * x.toWord.length :=
      Nat.mul_le_mul_right _ (by unfold nE tau; omega)
    omega
  have hmy : m ≤ nE * y.toWord.length := by
    have : m ≤ 2 * y.toWord.length := min_le_right _ _
    have : 2 * y.toWord.length ≤ nE * y.toWord.length :=
      Nat.mul_le_mul_right _ (by unfold nE; omega)
    omega
  have := ((ih5_same hS h1 hj) x y _ hx hy hne (prefix_take_pow hxc hcx hcon hmx)
    (prefix_take_pow hyc hcy hcon hmy)).2 rfl hle
  rw [List.length_take, min_eq_left hcon] at this
  exact lt_irrefl _ this

/-- Corollary 4.19 (abstract form): let c be a factor of a power of a rank-j relator root x and a
prefix of a power of a rank-j relator root y, with |x| ≤ |y|. If no cyclic shift of x^n equals y^n
(this is what maximality of u1 and u2 ⊄ u1 give in the paper), then |c| < min((τ+1)|x|, 2|y|). -/
lemma cor419 (hS : Stage can Rel r) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ r) {x y : F}
    (hx : x ^ nE ∈ Rel j) (hy : y ^ nE ∈ Rel j)
    (hshift : ∀ s t, x.toWord = s ++ t → FreeGroup.mk (t ++ s) ^ nE ≠ y ^ nE)
    (hle : x.toWord.length ≤ y.toWord.length) {c : List (Fin 2 × Bool)} {K L : ℕ}
    (hcx : c <:+: (x ^ K).toWord) (hcy : c <+: (y ^ L).toWord) :
    c.length < min ((tau + 1) * x.toWord.length) (2 * y.toWord.length) := by
  obtain ⟨hxp, hxc, -⟩ := rel_root hS h1 hj hx
  have hX : x.toWord ≠ [] := fun h => hxp.1 (FreeGroup.toWord_eq_nil_iff.mp h)
  rw [cycRed_pow_toWord hxc] at hcx
  obtain ⟨k, hk, M, hM⟩ := infix_pow_rot _ _ _ hX hcx
  set s := x.toWord.take k
  set t := x.toWord.drop k
  have hst : x.toWord = s ++ t := (List.take_append_drop _ _).symm
  set x' := FreeGroup.mk (t ++ s) with hx'
  have hx'r : x' ^ nE ∈ Rel j := rel_rot hS h1 hj hx hst
  have hX2 : FreeGroup.IsReduced (List.replicate 2 x.toWord).flatten :=
    ((isCycRed_of_cycRed hxc).flatten_replicate 2).isReduced
  have hred : FreeGroup.IsReduced (t ++ s) :=
    hX2.infix ⟨s, t, by rw [hst]; simp [List.replicate_succ, List.append_assoc]⟩
  have hx'w : x'.toWord = t ++ s := by rw [hx', FreeGroup.toWord_mk, hred.reduce_eq]
  obtain ⟨-, hx'c, -⟩ := rel_root hS h1 hj hx'r
  have hlen' : x'.toWord.length = x.toWord.length := by
    rw [hx'w, hst]; simp [Nat.add_comm]
  have hcx' : c <+: (x' ^ M).toWord := by
    rw [cycRed_pow_toWord hx'c, hx'w]; exact hM
  have := overlap_pow hS h1 hj hx'r hy (hshift s t hst) (by omega) hcx' hcy
  rwa [hlen'] at this

/-- Remark 4.22(i): for a = a1 a2 and its cyclic shift a2 a1, (a1 a2)^m a1 = a1 (a2 a1)^m (m ∈ ℤ);
multiplication by a power of a can be moved across a fractional power using the cyclic shift. -/
lemma rem422 (a1 a2 : F) (m : ℤ) : (a1 * a2) ^ m * a1 = a1 * (a2 * a1) ^ m := by
  have h : SemiconjBy a1 (a2 * a1) (a1 * a2) := by
    unfold SemiconjBy; simp [mul_assoc]
  exact (h.zpow_right m).symm

/-- Corollary 3.7, both claims with one word X (the form used in Lemma 4.24):
can_i(L a^N) = L a^(N-τ) X and can_i(a^(-N) R) = X⁻¹ a^(-(N-τ)) R. -/
lemma cor37_pair (hS : Stage can Rel r) {i : ℕ} (hi : i < r) {a : F} (hap : IsPrimitive a)
    (hac : CycRed a) (han : a ^ nE ∉ RelU Rel 0 i) {L0 M0 : List (Fin 2 × Bool)} {N0 : ℕ}
    (hN0 : 2 * tau ≤ N0) (hC0 : ∃ C ∈ Can can i, C.toWord = L0 ++ (a ^ N0).toWord ++ M0) :
    ∃ X : F, X * (a ^ tau)⁻¹ ∈ Clo Rel i ∧
      (∀ (L M : List (Fin 2 × Bool)) (N : ℕ), 2 * tau ≤ N →
        (∃ C ∈ Can can i, C.toWord = L ++ (a ^ N).toWord ++ M) →
        (can i (FreeGroup.mk (L ++ (a ^ N).toWord))).toWord =
          L ++ (a ^ (N - tau)).toWord ++ X.toWord) ∧
      (∀ (L M : List (Fin 2 × Bool)) (N : ℕ), 2 * tau ≤ N →
        (∃ C ∈ Can can i, C.toWord = L ++ ((a⁻¹) ^ N).toWord ++ M) →
        (can i (FreeGroup.mk (((a⁻¹) ^ N).toWord ++ M))).toWord =
          (X⁻¹).toWord ++ ((a⁻¹) ^ (N - tau)).toWord ++ M) := by
  obtain ⟨X, hXeq, hX⟩ := cor37 hS hi hap hac han hN0 hC0
  refine ⟨X, hXeq, hX, fun L M N hN hC => ?_⟩
  have hinst : ∃ C ∈ Can can i,
      C.toWord = FreeGroup.invRev M ++ (a ^ N).toWord ++ FreeGroup.invRev L := by
    obtain ⟨C, hC, hCw⟩ := hC
    refine ⟨C⁻¹, can_inv_mem hS hi hC, ?_⟩
    rw [FreeGroup.toWord_inv, hCw, pow_inv_toWord]
    simp [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc]
  have h7 := (hS.2.2 i hi).2.2.1.2.1
  have hXi := hX (FreeGroup.invRev M) (FreeGroup.invRev L) N hN hinst
  have hmk : FreeGroup.mk (((a⁻¹) ^ N).toWord ++ M) =
      (FreeGroup.mk (FreeGroup.invRev M ++ (a ^ N).toWord))⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.invRev_append, FreeGroup.invRev_invRev, pow_inv_toWord]
  rw [hmk, h7, FreeGroup.toWord_inv, hXi]
  rw [FreeGroup.toWord_inv, pow_inv_toWord]
  simp [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc]

/-- Lemma 4.24 (integral-period form, a2 = a3 = 1): let a^n ∈ Rel_{i+1}, L a^M a prefix and
a^(-K) R a suffix of words of Can_i, with M - τ ≥ K ≥ 2τ and a^K maximal (no cancellation between a
and R). Then there is a canonical triangle (D1, D2, D3) of rank i with
can_i(L a^M · a^(-K) R) = L~ D3 R', L~ D1 = L a^(M-K), R = D2 R'. -/
lemma lemma424 (hS : Stage can Rel r) {i : ℕ} (hi : i + 1 ≤ r) {a : F} (ha : a ^ nE ∈ Rel (i + 1))
    {L R S1 S2 : List (Fin 2 × Bool)} {M K : ℕ} (hK : 2 * tau ≤ K) (hMK : K + tau ≤ M)
    (hP : ∃ C ∈ Can can i, C.toWord = L ++ (a ^ M).toWord ++ S1)
    (hQ : ∃ C ∈ Can can i, C.toWord = S2 ++ ((a⁻¹) ^ K).toWord ++ R)
    (hmax : ∀ l p q rest, a.toWord = l ++ [p] → R = q :: rest → ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)) :
    ∃ Lt D1 D2 D3 R' : F, CanTri Rel i D1 D2 D3 ∧
      Lt.toWord ++ D1.toWord = L ++ (a ^ (M - K)).toWord ∧ R = D2.toWord ++ R'.toWord ∧
      (can i (FreeGroup.mk (L ++ (a ^ M).toWord) * FreeGroup.mk (((a⁻¹) ^ K).toWord ++ R))).toWord =
        Lt.toWord ++ D3.toWord ++ R'.toWord := by
  have hi' : i < r := by omega
  obtain ⟨hap, hac, -⟩ := rel_root hS (by omega) hi ha
  have han : a ^ nE ∉ RelU Rel 0 i := by
    have := rel_not_lower hS (by omega) hi ha; simpa using this
  have hsplit : ∀ P Q : ℕ, (a ^ (P + Q)).toWord = (a ^ P).toWord ++ (a ^ Q).toWord := by
    intro P Q
    rw [cycRed_pow_toWord hac, cycRed_pow_toWord hac, cycRed_pow_toWord hac, ← List.flatten_append,
      ← List.replicate_add]
  obtain ⟨X, -, hleft, hright⟩ := cor37_pair hS hi' hap hac han (by omega) hP
  have hA := hleft L S1 M (by omega) (by obtain ⟨C, hC, hCw⟩ := hP; exact ⟨C, hC, hCw⟩)
  have hB := hright S2 R K hK hQ
  set A := can i (FreeGroup.mk (L ++ (a ^ M).toWord)) with hAdef
  set B := can i (FreeGroup.mk (((a⁻¹) ^ K).toWord ++ R)) with hBdef
  have hAw : A.toWord = (L ++ (a ^ (M - K)).toWord) ++ ((a ^ (K - tau)).toWord ++ X.toWord) := by
    rw [hA, show M - tau = (M - K) + (K - tau) by omega, hsplit]
    simp [List.append_assoc]
  set W := FreeGroup.mk ((a ^ (K - tau)).toWord ++ X.toWord) with hWdef
  have hWw : W.toWord = (a ^ (K - tau)).toWord ++ X.toWord := by
    rw [hWdef, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq]
    exact (@FreeGroup.isReduced_toWord _ _ A).infix ⟨L ++ (a ^ (M - K)).toWord, [], by rw [hAw]; simp⟩
  have hWinv : (W⁻¹).toWord = (X⁻¹).toWord ++ ((a⁻¹) ^ (K - tau)).toWord := by
    simp only [FreeGroup.toWord_inv, hWw, FreeGroup.invRev_append, pow_inv_toWord]
  have hBw : B.toWord = (W⁻¹).toWord ++ R := by rw [hB, hWinv]
  have hLw : (FreeGroup.mk (L ++ (a ^ (M - K)).toWord)).toWord = L ++ (a ^ (M - K)).toWord := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq]
    exact (@FreeGroup.isReduced_toWord _ _ A).infix ⟨[], (a ^ (K - tau)).toWord ++ X.toWord, by
      rw [hAw]; simp⟩
  have hRw : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq]
    exact (@FreeGroup.isReduced_toWord _ _ B).infix ⟨(W⁻¹).toWord, [], by rw [hBw]; simp⟩
  have hmine : Seam A B (FreeGroup.mk (L ++ (a ^ (M - K)).toWord)) 1 1 (FreeGroup.mk R) W := by
    refine ⟨by rw [hAw, hLw, hWw]; simp, by rw [hBw, hRw]; simp, ?_⟩
    intro l rr p q hp hq
    simp only [FreeGroup.toWord_one, List.append_nil, List.nil_append, hLw, hRw] at hp hq
    obtain ⟨a', p', hap'⟩ : ∃ a' p', a.toWord = a' ++ [p'] := by
      rcases List.eq_nil_or_concat a.toWord with h | ⟨a', p', h⟩
      · exact absurd (FreeGroup.toWord_eq_nil_iff.mp h) hap.1
      · exact ⟨a', p', by rw [h, List.concat_eq_append]⟩
    have hlast : L ++ (a ^ (M - K)).toWord = (L ++ (a ^ (M - K - 1)).toWord ++ a') ++ [p'] := by
      rw [show M - K = (M - K - 1) + 1 by unfold tau at *; omega, hsplit, pow_one, hap',
        show M - K - 1 + 1 - 1 = M - K - 1 by omega]
      simp [List.append_assoc]
    rw [hlast] at hp
    have hpp := (List.append_inj' hp rfl).2
    simp only [List.cons.injEq, and_true] at hpp
    rw [← hpp]
    exact hmax a' p' q rr hap' hq
  obtain ⟨A'', D1, D2, D3, B'', X', htri, hseam, hcan, -⟩ :=
    (hS.2.2 i hi').2.2.2.1 A ⟨_, rfl⟩ B ⟨_, rfl⟩
  have hXW := seam_X_unique hseam hmine
  rw [hXW] at hseam
  refine ⟨A'', D1, D2, D3, B'', htri, ?_, ?_, ?_⟩
  · have e : (A''.toWord ++ D1.toWord) ++ W.toWord = (L ++ (a ^ (M - K)).toWord) ++ W.toWord := by
      rw [← hseam.1, hAw, hWw]
    exact List.append_cancel_right e
  · have e : (W⁻¹).toWord ++ R = (W⁻¹).toWord ++ (D2.toWord ++ B''.toWord) := by
      rw [← hBw, hseam.2.1, List.append_assoc]
    exact List.append_cancel_left e
  · rw [← cor35_both hS hi', hcan]

/-- A τ-free (modulo rank i) suffix D of L a^N (N ≥ τ, a^n ∉ Rel_0 ∪ … ∪ Rel_i) lies inside the last
τ periods: L a^N = L w0 D with w0 a prefix of a^N of length > (N - τ)|a|. -/
lemma free_suffix_pow {i : ℕ} {a : F} (hap : IsPrimitive a) (hac : CycRed a)
    (han : a ^ nE ∉ RelU Rel 0 i) {N : ℕ} (hN : tau ≤ N) {D Lt : F} (hfree : FreeMod Rel tau i D)
    {L : List (Fin 2 × Bool)} (h : Lt.toWord ++ D.toWord = L ++ (a ^ N).toWord) :
    ∃ w0 : List (Fin 2 × Bool), Lt.toWord = L ++ w0 ∧ w0 <+: (a ^ N).toWord ∧
      (N - tau) * a.toWord.length < w0.length := by
  have hW : (a ^ N).toWord = (a ^ (N - tau)).toWord ++ (a ^ tau).toWord := by
    rw [cycRed_pow_toWord hac, cycRed_pow_toWord hac, cycRed_pow_toWord hac, ← List.flatten_append,
      ← List.replicate_add, Nat.sub_add_cancel hN]
  have hsufW : (a ^ tau).toWord <:+ L ++ (a ^ N).toWord :=
    ⟨L ++ (a ^ (N - tau)).toWord, by rw [hW]; simp [List.append_assoc]⟩
  have hsufD : D.toWord <:+ L ++ (a ^ N).toWord := ⟨Lt.toWord, h⟩
  have hDlt : D.toWord.length < (a ^ tau).toWord.length := by
    by_contra hle
    push_neg at hle
    apply hfree a hap (fun hm => han (relU_mono (by omega) le_rfl hm))
    exact (List.suffix_of_suffix_length_le hsufW hsufD hle).isInfix
  rw [length_pow_of_cycRed hac] at hDlt
  have hDN : D.toWord.length ≤ (a ^ N).toWord.length := by
    rw [length_pow_of_cycRed hac]
    exact le_trans hDlt.le (Nat.mul_le_mul_right _ hN)
  obtain ⟨w0, hw0⟩ := List.suffix_of_suffix_length_le hsufD (List.suffix_append _ _) hDN
  refine ⟨w0, ?_, ⟨D.toWord, hw0⟩, ?_⟩
  · have e : Lt.toWord ++ D.toWord = (L ++ w0) ++ D.toWord := by
      rw [h, ← hw0, List.append_assoc]
    exact List.append_cancel_right e
  · have hl := congrArg List.length hw0
    rw [List.length_append, length_pow_of_cycRed hac] at hl
    rw [Nat.sub_mul]
    have : tau * a.toWord.length ≤ N * a.toWord.length := Nat.mul_le_mul_right _ hN
    omega

/-- Lemma 4.24 with its "furthermore" clause (integral-period form): additionally L~ = L w0 for a
prefix w0 of a^(M-K) with |w0| > (M - K - τ)|a|. -/
lemma lemma424_full (hS : Stage can Rel r) {i : ℕ} (hi : i + 1 ≤ r) {a : F}
    (ha : a ^ nE ∈ Rel (i + 1))
    {L R S1 S2 : List (Fin 2 × Bool)} {M K : ℕ} (hK : 2 * tau ≤ K) (hMK : K + tau ≤ M)
    (hP : ∃ C ∈ Can can i, C.toWord = L ++ (a ^ M).toWord ++ S1)
    (hQ : ∃ C ∈ Can can i, C.toWord = S2 ++ ((a⁻¹) ^ K).toWord ++ R)
    (hmax : ∀ l p q rest, a.toWord = l ++ [p] → R = q :: rest → ¬ (p.1 = q.1 ∧ p.2 ≠ q.2)) :
    ∃ (D1 D2 D3 R' : F) (w0 : List (Fin 2 × Bool)), CanTri Rel i D1 D2 D3 ∧
      w0 ++ D1.toWord = (a ^ (M - K)).toWord ∧
      (M - K - tau) * a.toWord.length < w0.length ∧ R = D2.toWord ++ R'.toWord ∧
      (can i (FreeGroup.mk (L ++ (a ^ M).toWord) * FreeGroup.mk (((a⁻¹) ^ K).toWord ++ R))).toWord =
        L ++ w0 ++ D3.toWord ++ R'.toWord := by
  obtain ⟨hap, hac, -⟩ := rel_root hS (by omega) hi ha
  have han : a ^ nE ∉ RelU Rel 0 i := by
    have := rel_not_lower hS (by omega) hi ha; simpa using this
  obtain ⟨Lt, D1, D2, D3, R', htri, hsplit, hR, hcan⟩ := lemma424 hS hi ha hK hMK hP hQ hmax
  obtain ⟨w0, hLt, -, hlen⟩ := free_suffix_pow hap hac han (by omega) htri.1 hsplit
  refine ⟨D1, D2, D3, R', w0, htri, ?_, hlen, hR, ?_⟩
  · rw [hLt, List.append_assoc] at hsplit
    exact List.append_cancel_left hsplit
  · rw [hcan, hLt]

/-- Lemma 4.25(ii), first claim (Type 1): if L a^k a1 R ∈ Can_i with a^n ∈ Rel_{i+1} and k ≥ n + τ,
then the turn of u = a^k a1 gives the canonical word L a^(k-n) a1 R, i.e.
can_i(L · a^(-n) · a^k a1 R) = L a^(k-n) a1 R. -/
lemma lemma425_type1 (hS : Stage can Rel r) {i : ℕ} (hi : i + 1 ≤ r) {a : F}
    (ha : a ^ nE ∈ Rel (i + 1)) {L a1 R : List (Fin 2 × Bool)} {k : ℕ} (hk : nE + tau ≤ k)
    (hA : ∃ C ∈ Can can i, C.toWord = L ++ (a ^ k).toWord ++ a1 ++ R) :
    (can i (FreeGroup.mk L * (a ^ nE)⁻¹ * FreeGroup.mk ((a ^ k).toWord ++ a1 ++ R))).toWord =
      L ++ (a ^ (k - nE)).toWord ++ a1 ++ R := by
  have hi' : i < r := by omega
  obtain ⟨hap, hac, -⟩ := rel_root hS (by omega) hi ha
  have han : a ^ nE ∉ RelU Rel 0 i := by
    have := rel_not_lower hS (by omega) hi ha; simpa using this
  have hsplit : ∀ P Q : ℕ, (a ^ (P + Q)).toWord = (a ^ P).toWord ++ (a ^ Q).toWord := by
    intro P Q
    rw [cycRed_pow_toWord hac, cycRed_pow_toWord hac, cycRed_pow_toWord hac, ← List.flatten_append,
      ← List.replicate_add]
  obtain ⟨C, hCcan, hCw⟩ := hA
  have h11 := (hS.2.2 i hi').2.2.2.2.1
  obtain ⟨D, hDcan, hDw⟩ := h11 a L ((a ^ (k - tau)).toWord ++ a1 ++ R)
    (L ++ (a ^ (k - tau)).toWord) (a1 ++ R) hap han
    ⟨C, hCcan, by
      rw [hCw, show k = tau + (k - tau) by unfold nE tau at *; omega, hsplit,
        show tau + (k - tau) - tau = k - tau by omega]
      simp [List.append_assoc]⟩
    ⟨C, hCcan, by
      rw [hCw, show k = (k - tau) + tau by unfold nE tau at *; omega, hsplit,
        show k - tau + tau - tau = k - tau by omega]
      simp [List.append_assoc]⟩
    (k - nE) (by omega)
  have h6 := (hS.2.2 i hi').2.2.1.1
  have hprod : FreeGroup.mk L * (a ^ nE)⁻¹ * FreeGroup.mk ((a ^ k).toWord ++ a1 ++ R) = D := by
    rw [← FreeGroup.mk_toWord (x := D), hDw]
    simp only [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
    obtain ⟨d, hd⟩ : ∃ d, k = nE + d := ⟨k - nE, by omega⟩
    rw [hd, pow_add, show nE + d - nE = d by omega]
    group
  rw [hprod, h6 D hDcan, hDw]
  simp [List.append_assoc]

/-- Corollary 3.7, all three claims with uniform X, Y ≡ a^τ:
can_i(L a^N) = L a^(N-τ) X, can_i(a^N R) = Y a^(N-τ) R (N ≥ 2τ), and for a factor a^N (N ≥ 3τ)
of a canonical word, can_i(a^N) = Y a^(N-2τ) X. -/
lemma cor37_all (hS : Stage can Rel r) {i : ℕ} (hi : i < r) {a : F} (hap : IsPrimitive a)
    (hac : CycRed a) (han : a ^ nE ∉ RelU Rel 0 i) {L0 M0 : List (Fin 2 × Bool)} {N0 : ℕ}
    (hN0 : 2 * tau ≤ N0) (hC0 : ∃ C ∈ Can can i, C.toWord = L0 ++ (a ^ N0).toWord ++ M0) :
    ∃ X Y : F, X * (a ^ tau)⁻¹ ∈ Clo Rel i ∧ Y * (a ^ tau)⁻¹ ∈ Clo Rel i ∧
      (∀ (L M : List (Fin 2 × Bool)) (N : ℕ), 2 * tau ≤ N →
        (∃ C ∈ Can can i, C.toWord = L ++ (a ^ N).toWord ++ M) →
        (can i (FreeGroup.mk (L ++ (a ^ N).toWord))).toWord =
          L ++ (a ^ (N - tau)).toWord ++ X.toWord) ∧
      (∀ (L M : List (Fin 2 × Bool)) (N : ℕ), 2 * tau ≤ N →
        (∃ C ∈ Can can i, C.toWord = L ++ (a ^ N).toWord ++ M) →
        (can i (FreeGroup.mk ((a ^ N).toWord ++ M))).toWord =
          Y.toWord ++ (a ^ (N - tau)).toWord ++ M) ∧
      (∀ (L M : List (Fin 2 × Bool)) (N : ℕ), 3 * tau ≤ N →
        (∃ C ∈ Can can i, C.toWord = L ++ (a ^ N).toWord ++ M) →
        (can i (a ^ N)).toWord = Y.toWord ++ (a ^ (N - 2 * tau)).toWord ++ X.toWord) := by
  obtain ⟨X, hXeq, hX⟩ := cor37 hS hi hap hac han hN0 hC0
  obtain ⟨Y, hYeq, hY⟩ := cor37_right hS hi hap hac han hN0 hC0
  refine ⟨X, Y, hXeq, hYeq, hX, hY, fun L M N hN hC => ?_⟩
  have hY' := hY L M N (by omega) hC
  have hX' := hX Y.toWord M (N - tau) (by omega) ⟨_, ⟨_, rfl⟩, hY'⟩
  have h68 := (hS.2.2 i hi).2.2.1
  have hmem : a ^ N * (FreeGroup.mk (Y.toWord ++ (a ^ (N - tau)).toWord))⁻¹ ∈ Clo Rel i := by
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
    have hpow : a ^ N = a ^ tau * a ^ (N - tau) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow]
    have e : a ^ tau * a ^ (N - tau) * (Y * a ^ (N - tau))⁻¹ = (Y * (a ^ tau)⁻¹)⁻¹ := by group
    rw [e]
    exact Subgroup.inv_mem _ hYeq
  rw [(h68.2.2.1 _ _).mp hmem, hX', show N - tau - tau = N - 2 * tau by omega]

end Stage

end ART

#print axioms ART.cor37_all
