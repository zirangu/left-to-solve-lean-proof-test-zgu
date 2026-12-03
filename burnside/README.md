# Towards a Lean proof that B(2, 667) is infinite

Work in progress on step `BoundedBurnsideProblem.bounded_burnside_problem.R1.H1.R1.H2` of
[Left to Solve](https://lefttosolve.com/p/BoundedBurnsideProblem.bounded_burnside_problem.R1.H1.R1.H2):

> distinct positive cube-free words over {a, b} stay distinct in the free Burnside group
> B(2, 667) = F₂ / ⟨⟨x⁶⁶⁷⟩⟩.

The route follows A. Atkarskaya, E. Rips, K. Tent, *The Burnside problem for odd exponents*,
[arXiv:2303.15997](https://arxiv.org/abs/2303.15997) (v5): iterated small cancellation with canonical
forms `can_i`, relator sets `Rel_i`, and 13 induction hypotheses.

## Proof tree

```
H2  distinct cube-free words stay distinct in B(2,667)
├─ positive products are freely reduced                    PROVED
├─ cube-free ⇒ every fractional power has measure < 3      PROVED
└─ ART Thm 8.1 + Rem 8.8 (measure form, n = 667)
   ├─ base case: rank-0 data satisfy the invariant         PROVED
   ├─ induction step (paper Sections 4–7)                  open
   └─ limit (paper Section 8)                              PROVED
      ├─ Thm 8.1 (one direction) + Rem 8.8 glue            PROVED
      ├─ Lemma 8.1 + Prop 8.2 (canonical forms stabilise)  PROVED
      └─ Lemma 8.5 + Prop 8.6 + Cor 8.7                    PROVED
```

Every PROVED item is checked by the Lean kernel with only `propext`, `Classical.choice`,
`Quot.sound` (each file ends with `#print axioms` lines). `All.lean` proves
`target_of_step : H2 → Target`: the whole statement now follows from the induction step alone.
That step (paper Sections 4–7) is most of the paper and is not formalized.

## Files

`lean/` — standalone files, each `import Mathlib` only:

| File | Contents |
|---|---|
| `Invariant.lean` | Vocabulary and the invariant `Stage can Rel r`: IH 1–13 (Section 3), relator definitions (Section 4.3), Lemma 7.24; base/step/limit split and its recursion glue `split_main` |
| `BaseCase.lean` | `ART.base : Stage can0 Rel0 1` (Proposition 4.1), incl. maximal cancellation and pumping lemmas |
| `Limit.lean` | Tower of stages; `limit_glue` (Thm 8.1 + Rem 8.8), `lemma81`, `prop82`, `lemma85`, `prop86`, `cor87`, `limit_holds` |
| `Step.lean` | Induction step, first layer: Lemma 4.9 (Fine–Wilf in the free group), relator shape, Lemmas 4.3, 4.5, 4.7, 4.10, Cor 4.6, 4.11 — IH 3 and IH 5 at the new rank (`ih3_new`, `ih5_upto`), Cor 3.5 |
| `All.lean` | Invariant + base + limit + the inlined (filing-format) split: `base_closes_H1`, `limit_closes_H3`, `target_of_step` |
| `CubeLemma.lean` | A factor of pᵏ of length ≥ 3·\|p\| contains a nonempty cube |
| `PositiveProducts.lean` | A product of positive generators is freely reduced |

`filing/` — files in the format of `lefttosolve2/open-math-agents` (they import that repo's
reduction modules, so they compile only inside it): the first-level reduction, the proof of its easy
hypothesis, the generated second-level reduction, and the generator `gen_l2.py`.

`notes/` — working log (`STATE.md`), map of the paper, progress note posted to the problem page.

## Building

Built against Lean `v4.33.1` and the Mathlib revision pinned by
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit
`9097e2f90e66`. From such a project directory:

```
lake env lean path/to/File.lean
```

## Modelling choices to review

- Words are free-group elements read through `toWord`; `can i` is the rank-i canonical form extended to
  all words.
- IH 5 is stated for distinct relators (as written, it fails when a relator is compared with itself).
- The Λ-measure bound n/2 − 5τ − 2 = 256.5 is written `2|u| ≤ 513|a|`.
- IH 13's conjugacy is `Ã ≡ g A g⁻¹` modulo the relator closure.
- Lemma 7.24 is stated with a separate threshold M₀ and shift γ for the periodic form, matching IH 13's shape.
- Stage r includes the definition of Rel_r.
- Canonical triangles of rank i are taken τ-free **modulo rank i**. Def 3.6 of the paper prints
  "modulo rank i + 1", but Cor 3.10, Lemma 4.25, Cor 4.29 and Section 7 all use the rank-i property
  (e.g. rank r − 1 sides are "τ-free of rank r", and "E₁ is τ-free modulo rank r − 1"); with i + 1 the
  induction step would not follow. This looks like a misprint in the paper.

Lean code in this folder is released under the Apache License 2.0.
