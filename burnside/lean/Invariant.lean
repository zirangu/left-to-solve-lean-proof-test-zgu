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

end ART
