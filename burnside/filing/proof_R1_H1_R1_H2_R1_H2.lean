import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1

/-! Step H2 of reduction ...R1.H1.R1.H2.R1: a product of positive generators of the free group is
already freely reduced, so its `toWord` is the word itself. -/

lemma prod_map_of_eq_mk (a : List (Fin 2)) :
    (a.map FreeGroup.of).prod = FreeGroup.mk (a.map fun x => (x, true)) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons]
    rfl

lemma isReduced_pos (a : List (Fin 2)) : FreeGroup.IsReduced (a.map fun x => (x, true)) := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_map]
  induction a with
  | nil => exact List.IsChain.nil
  | cons x a ih =>
    cases a with
    | nil => exact List.IsChain.singleton _
    | cons y b => exact List.IsChain.cons_cons (fun _ => rfl) ih

theorem OMA.solution : OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1_H2_R1.H2 := by
  intro a
  rw [prod_map_of_eq_mk, FreeGroup.toWord_mk, (isReduced_pos a).reduce_eq]
