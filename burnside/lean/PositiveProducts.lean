import Mathlib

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

theorem H2 : ∀ a : List (Fin 2),
    ((a.map FreeGroup.of).prod).toWord = a.map (fun x => (x, true)) := by
  intro a
  rw [prod_map_of_eq_mk, FreeGroup.toWord_mk, (isReduced_pos a).reduce_eq]
