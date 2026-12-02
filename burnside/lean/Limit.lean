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


/-! ### Corollary 8.7 (plan; statements only) -/

/-- Lemma 8.5: a primitive word whose τ-th power occurs in canonical words of every rank has its
n-th power among the relators. -/
lemma lemma85 (hT : Tower sys) (a : F) (ha : IsPrimitive a) (hcr : CycRed a)
    (hocc : ∀ i, ∃ C ∈ Set.range (cn sys i), (a ^ tau).toWord <:+: C.toWord) :
    ∃ r, a ^ nE ∈ rl sys r := by
  sorry

/-- Proposition 8.6: for every cyclically reduced W, W^n lies in ⟨⟨⋃ Rel_i⟩⟩. -/
lemma prop86 (hT : Tower sys) (W : F) (hW : CycRed W) :
    W ^ nE ∈ Subgroup.normalClosure (⋃ i, rl sys i) := by
  sorry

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
    sorry
  have h := prop86 hT (FreeGroup.mk R) hW
  have := (Subgroup.normalClosure_normal).conj_mem _ h (FreeGroup.mk c)
  rw [hw, conj_pow]
  exact this

end Glue

theorem H3_of_split (ha : H3a) (hb : H3b) : ∀ sys, Tower sys → Target :=
  fun sys hT => limit_glue hT (hb sys hT (ha sys hT))

end ART

#print axioms ART.limit_glue
#print axioms ART.H3_of_split
