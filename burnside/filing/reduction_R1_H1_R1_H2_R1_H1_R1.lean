import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1

/-!
Splits H1 of reduction ...R1.H1.R1.H2.R1 (Atkarskaya–Rips–Tent, arXiv 2303.15997v5,
Theorem 8.1 with Remark 8.8, n = 667, τ = 15) along the paper's induction on the rank:
H1 the base (Proposition 4.1), H2 the induction step (Sections 4–7), H3 the passage to the
limit (Section 8). Each hypothesis restates, as the predicate `Stage`, the induction
hypotheses IH 1–13 of Section 3 for ranks below r together with the relator definitions
of Section 4.3 and the inter-rank Lemma 7.24 used in Section 8. Modelling choices: words are free-group elements read via `toWord`;
`can i` is the canonical form of rank i extended to all words; IH 5 is stated for
distinct relators; canonical triangles of rank i are τ-free modulo rank i (the paper prints i + 1,
but its proofs use rank i); the Λ-measure bound n/2 - 5τ - 2 = 256.5 is written 2|u| ≤ 513|a|.
-/

namespace OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1_H1_R1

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
      FreeMod Rel 15 i D1 ∧ FreeMod Rel 15 i D2 ∧ FreeMod Rel 15 i D3 ∧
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
      FreeMod Rel 15 i D1 ∧ FreeMod Rel 15 i D2 ∧ FreeMod Rel 15 i D3 ∧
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
      FreeMod Rel 15 i D1 ∧ FreeMod Rel 15 i D2 ∧ FreeMod Rel 15 i D3 ∧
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

theorem main : H1 → H2 → H3 → OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1.H1 := by
  intro hB hS hL
  exact tower _ _ (hB _ rfl) (hS _ rfl) (hL _ rfl)

end OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1_H1_R1
