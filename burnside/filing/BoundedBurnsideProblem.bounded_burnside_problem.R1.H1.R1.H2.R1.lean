import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1

/-!
H1 is Theorem 8.1 with Remark 8.8 of Atkarskaya–Rips–Tent, The Burnside problem for odd
exponents (arXiv 2303.15997v5), for n = 667: for odd n ≥ 557 and nesting constant τ = 15, a
reduced word all of whose fractional powers u (u a factor of p^k) satisfy |u| ≤ (n/2 - 5τ - 2)|p|
is its own canonical form, and distinct canonical forms are distinct in B(m, n). For n = 667 the
bound is 256.5; H1 uses 256 and measures against every nonempty word p, so its premise is at
least as strong as the paper's.
H2 is the elementary fact that a product of positive generators is already freely reduced.
The glue proved here: a factor of p^k of length at least 3|p| contains a nonempty cube, so a
cube-free reduced word satisfies the premise of H1.
-/

namespace OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1

/-- Reduced words whose fractional powers all have measure at most 256 stay distinct in
B(2, 667). -/
def H1 : Prop :=
  let N := Subgroup.normalClosure {y : FreeGroup (Fin 2) |
    ∃ x : FreeGroup (Fin 2), y = x ^ 667}
  ∀ a b : FreeGroup (Fin 2),
    (∀ (p u : List (Fin 2 × Bool)) (k : ℕ), p ≠ [] → u <:+: a.toWord →
      u <:+: (List.replicate k p).flatten → u.length ≤ 256 * p.length) →
    (∀ (p u : List (Fin 2 × Bool)) (k : ℕ), p ≠ [] → u <:+: b.toWord →
      u <:+: (List.replicate k p).flatten → u.length ≤ 256 * p.length) →
    QuotientGroup.mk' N a = QuotientGroup.mk' N b → a = b

/-- A product of positive generators is freely reduced. -/
def H2 : Prop := ∀ a : List (Fin 2),
  ((a.map FreeGroup.of).prod).toWord = a.map (fun x => (x, true))

lemma getElem_flatten_replicate {α : Type*} (a : List α) (k j : ℕ)
    (h : j < ((List.replicate k a).flatten).length) :
    ((List.replicate k a).flatten)[j] = a[j % a.length]'(by
      have ha : a ≠ [] := by
        rintro rfl; simp at h
      exact Nat.mod_lt _ (List.length_pos_iff.mpr ha)) := by
  induction k generalizing j with
  | zero => simp at h
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons] at h ⊢
    rw [List.getElem_append]
    split_ifs with hj
    · simp [Nat.mod_eq_of_lt hj]
    · have hj' : a.length ≤ j := Nat.le_of_not_lt hj
      rw [ih]
      congr 1
      rw [← Nat.sub_add_cancel hj', Nat.add_mod_right, Nat.sub_add_cancel hj']

/-- A factor of `p^k` of length at least `3 |p|` contains a nonempty cube. -/
lemma cube_of_long_power {α : Type*} (a u : List α) (k : ℕ) (ha : a ≠ [])
    (hu : u <:+: (List.replicate k a).flatten) (hlen : 3 * a.length ≤ u.length) :
    ∃ x : List α, x ≠ [] ∧ x ++ x ++ x <:+: u := by
  obtain ⟨s, t, hst⟩ := hu
  have hpos : 0 < a.length := List.length_pos_iff.mpr ha
  set p := a.length with hp
  have hu_get : ∀ i (hi : i < u.length),
      u[i] = a[(s.length + i) % p]'(Nat.mod_lt _ hpos) := by
    intro i hi
    have hF : s.length + i < ((List.replicate k a).flatten).length := by
      rw [← hst]; simp; omega
    have e : (s ++ u ++ t)[s.length + i]'(by simp; omega) = u[i] := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp
    rw [← e, List.getElem_of_eq hst, getElem_flatten_replicate]
  refine ⟨u.take p, ?_, ?_⟩
  · exact List.ne_nil_of_length_pos (by simp; omega)
  · have key : u.take p ++ u.take p ++ u.take p = u.take (3 * p) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.length_append, List.length_take] at h1
        have hp' : min p u.length = p := by omega
        rw [hp'] at h1
        rw [List.getElem_take, hu_get i (by omega)]
        rcases (show i < p ∨ (p ≤ i ∧ i < 2 * p) ∨ 2 * p ≤ i by omega) with hi | ⟨hi1, hi2⟩ | hi
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_take, hu_get i (by omega)]
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_take, hu_get _ (by simp; omega)]
          congr 1; simp; rw [Nat.min_eq_left (by omega)]
          rw [show s.length + i = s.length + (i - p) + p by omega, Nat.add_mod_right]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_take, hu_get _ (by simp; omega)]
          congr 1; simp; rw [Nat.min_eq_left (by omega)]
          rw [show s.length + i = s.length + (i - 2 * p) + p + p by omega, Nat.add_mod_right,
            Nat.add_mod_right, two_mul]
    rw [key]
    exact (List.take_prefix _ _).isInfix

/-- A cube-free word has every fractional power of measure below 3, hence at most 256. -/
lemma measure_of_cube_free {α : Type*} {w : List α}
    (hw : ∀ (l u r : List α), u ≠ [] → w ≠ l ++ u ++ u ++ u ++ r) :
    ∀ (p u : List α) (k : ℕ), p ≠ [] → u <:+: w →
      u <:+: (List.replicate k p).flatten → u.length ≤ 256 * p.length := by
  intro p u k hp huw hup
  by_contra hlt
  obtain ⟨x, hx, hxu⟩ := cube_of_long_power p u k hp hup (by omega)
  obtain ⟨l, r, hlr⟩ := hxu.trans huw
  exact hw l x r hx (by rw [← hlr]; simp [List.append_assoc])

lemma pos_inj : Function.Injective (fun x : Fin 2 => (x, true)) :=
  fun _ _ h => (Prod.mk.inj h).1

lemma cube_free_map {a : List (Fin 2)}
    (ha : ∀ (l u r : List (Fin 2)), u ≠ [] → a ≠ l ++ u ++ u ++ u ++ r) :
    ∀ (l u r : List (Fin 2 × Bool)), u ≠ [] →
      a.map (fun x => (x, true)) ≠ l ++ u ++ u ++ u ++ r := by
  intro l u r hu h
  obtain ⟨p1, r', rfl, h1, rfl⟩ := List.map_eq_append_iff.mp h
  obtain ⟨p2, u3, rfl, h2, rfl⟩ := List.map_eq_append_iff.mp h1
  obtain ⟨p3, u2, rfl, h3, h23⟩ := List.map_eq_append_iff.mp h2
  obtain ⟨l', u1, rfl, rfl, h12⟩ := List.map_eq_append_iff.mp h3
  have e12 : u1 = u2 := (List.map_injective_iff.mpr pos_inj) (h12.trans h23.symm)
  have e13 : u1 = u3 := (List.map_injective_iff.mpr pos_inj) h12
  subst e12 e13
  exact ha l' u1 r' (by rintro rfl; exact hu (by simpa using h12.symm)) rfl

theorem main : H1 → H2 → OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1.H2 := by
  intro h1 h2 a b ha hb hab
  have e := h1 _ _ (by rw [h2]; exact measure_of_cube_free (cube_free_map ha))
    (by rw [h2]; exact measure_of_cube_free (cube_free_map hb)) hab
  have := congrArg FreeGroup.toWord e
  rw [h2, h2] at this
  exact (List.map_injective_iff.mpr pos_inj) this

end OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1
