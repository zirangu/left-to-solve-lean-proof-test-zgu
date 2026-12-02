import Mathlib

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

/-- A factor of `a^k` of length at least `3 |a|` contains a nonempty cube. -/
lemma cube_of_long_power {α : Type*} (a u : List α) (k : ℕ) (ha : a ≠ [])
    (hu : u <:+: (List.replicate k a).flatten) (hlen : 3 * a.length ≤ u.length) :
    ∃ x : List α, x ≠ [] ∧ x ++ x ++ x <:+: u := by
  obtain ⟨s, t, hst⟩ := hu
  have hpos : 0 < a.length := List.length_pos_iff.mpr ha
  set p := a.length with hp
  -- every letter of u is the corresponding letter of a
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
