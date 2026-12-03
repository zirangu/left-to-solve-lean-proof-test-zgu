# Burnside H2 attack — loop state

Target: BoundedBurnsideProblem.bounded_burnside_problem.R1.H1.R1.H2
(distinct positive binary cube-free words stay distinct in F2 / <<x^667>>)
Repo: C:\Users\z_gu0\Documents\github_io\left-to-solve-lean-proof-test-zgu\open-math-agents
Env for every oma.sh call: export OMA_AGENT=claude-code OMA_MODEL=claude-opus-5-5 PATH="$HOME/bin:$PATH"
Paper text: scratchpad/burnside/art.txt (Atkarskaya–Rips–Tent, arXiv 2303.15997v5)

## Key fact (Phase 0, done)
Thm 8.1 (A,B equal in B(m,n) iff can(A)=can(B)) + Remark 8.8 (cube-free words already canonical, needs 3 <= n/2 - 5*... bound)
depend on the WHOLE paper: Rel_i, Can_i, can_k, certification sequences, IH 1..13 (Sections 2–7). n >= 557 required; 667 ok.

## Phases
- [x] P0  Literature: locate Thm 8.1 / Rem 8.8 / proof of Thm 2.1.
- [x] P1  Map paper structure: list definitions (Rel_i, Can_i, can_k, occurrences, measure) and IH1..13 with page refs -> scratchpad/burnside/map.md
- [x] P2  Post PLAN: note on the desk (note id 925353). NOTE: `note <id> -` stdin fails on Windows; write to a file and pass its C:/ path.
  P3 caution: a hypothesis like "exists a section can with mk x = mk y <-> can x = can y" is trivially true (choose coset reps) and
  "normal closure is a directed union of finite closures" is trivial; the desk refuses trivial splits. Each H must carry real difficulty
  and the H's may not mention each other, so they cannot share a `can` function.
- [~] P3  DRAFTED reductions/<id>.R1.lean: H1 = reduced cube-free words over letters+inverses (toWord has no u u u)
      stay distinct in B(2,667) [ART Thm 8.1 + Rem 8.8, all the difficulty]; H2 = toWord of a positive product is the
      word itself [elementary]; main + helper lemmas pos_inj, cube_free_map written, NOT YET COMPILED.
      BLOCKER: Lean runtime cannot open Mathlib paths > 260 chars. Fix in progress: robocopy formal-conjectures to C:\fc,
      then run every oma.sh command with OMA_FC=/c/fc (env override supported by tools/oma.sh). Junction/subst do NOT work
      (lake resolves to real path). Old copy at open-math-agents/.oma/formal-conjectures can be deleted once VS Code's
      Lean servers release it. Risk: desk may judge H2 too easy ("moves part of the difficulty"); fallback is to prove
      H2 + glue directly and leave H1 as the documented frontier.
- [ ] P3' Design a genuine reduction of H2 (2–4 hypotheses that each carry real difficulty, e.g. normal-form existence vs. cube-free words are canonical). Write reductions/<id>.R1.lean, check it compiles.
- [ ] P4  Prove cheap glue lemmas in Lean (positive words are reduced in FreeGroup, cube-free stable under subwords, etc.).
- [ ] P5  Submit reduction (tools/oma.sh check + submit + send); or post DEAD END notes and release honestly.

## USER DIRECTION (tick 3): keep breaking down H1; no PRs yet.

## Level 1 reduction R1 (file reductions/<id>.R1.lean) — CHECKED ACCEPTED (revised tick 3b)
 H1 = ART Thm 8.1 + Rem 8.8 for n=667, measure form: reduced words a,b whose every factor u of some p^k (p≠[])
      has |u| <= 256|p| are distinct in F2/<<x^667>>.
 H2 = positive products are freely reduced (PROVED, scratchpad/burnside/proof_R1_H2.lean).
 Proved inside R1: getElem_flatten_replicate, cube_of_long_power (factor of p^k of length >= 3|p| has a cube),
 measure_of_cube_free, cube_free_map, main.

## Level 2 plan: break R1.H1 along the paper's induction (constraint: H's are closed Props, cannot share objects)
 Split  R1.H1  <=  HB (base) + HS (step) + HL (limit), each restating inline (via `let`) the predicate
   IH(r, Rel, can) := IH1..IH13 for ranks i < r, for Rel : ℕ → Set (FreeGroup (Fin 2)), can : ℕ → FreeGroup → List
 HS := ∀ r Rel can, IH(r) → ∃ Rel' can' agreeing below r with IH(r+1)      [Sections 4–7, the bulk]
 HL := ∀ Rel can, (∀ r, IH(r)) → [Section 8: stabilisation, Cor 8.7, conclusion of R1.H1]   [moderate]
 HB := IH(1) for the rank-0 data (Rel0={1}, can0 = free reduction)            [easy-ish]
 main builds the full system by dependent recursion from HB+HS, then applies HL.
 Phase L2a: encode the vocabulary as `let`-predicates in a scratch file and compile: subword/occurrence,
   cyclic shift, primitive, fractional power + i-measure (Def 3.1), τ-free (Def 3.6), canonical triangle,
   IH1..IH13 (art.txt l.224–345). Keep tau=15, n=667, bound n/2-5τ-2 = 256.5 (use 2|u| <= 513|p|).
 L2a findings (tick 4): exact symbols recovered with PyMuPDF -> art_u.txt (use THIS, not art.txt).
   Exact IH1-13 + Def 3.1/3.6 + Def 4.2 (Cycl_i) + Sec 4.3 (Rel_r) saved in ih_exact.txt.
   KEY: Section 8 (Lemma 8.5, Cor 8.7) uses the DEFINITION of Rel_r, so the invariant P(r) must include:
     Rel0={1}; Rel1={x^n ∈ Cycl0 : |x|=1}; Rel2={x^n ∈ Cycl1 : Cen(x)=<x>, |x|>1, x has no cyclic a^τ, a ∈ Cycl0\{1}};
     Rel_r (r>=3) = {x^n ∈ Cycl_{r-1} : Cen(x)=<x>, and x cyclically contains a^τ (a ∈ Cycl0, Cen(a)=<a>) ⇒ a^n ∈ Rel_1..Rel_{r-1}}.
     Cycl_0 = cyclically reduced words; Cycl_i (i>=1) = cyclically reduced A with A^τ a subword of a word in Can_i and
     A = A1^K, A1 primitive, A1^n ∉ Rel0..Reli.
   Λ_i-measure: only needed above 256.5 (> τ+1), so "factor u of (a^k).toWord with a^n ∈ Rel_i, |u| > 256.5|a|" is unambiguous.
   Base case is Prop 4.1 (paper: "easily verified"; rank-0 triangles are all trivial).
   Modelling choices to fix in L2a: words = FreeGroup elements (toWord), can : ℕ → F → F, Rel : ℕ → Set F,
   Can i := Set.range (can i); primitive a := a ≠ 1 ∧ ∀ b m, 2 ≤ m → b^m ≠ a (Remark 2.2); Cen(x) = <x> iff primitive.
 L2a progress (tick 5): C:\fc\ScratchIH.lean COMPILES with: IsPrimitive, CycRed, CycContains, Clo, RelU, Can, Cycl
   (Def 4.2), RelDef (Sec 4.3), IH12, IH3, IH4, IH5, IH6789. Remaining: Def 3.6 (α-free, τ-free mod rank), canonical
   triangle, IH10, IH11, IH12(prefix), IH13; then the bundled invariant P(r).
   Modelling choices to flag for review: IH5 adds hypothesis x^n ≠ y^n (otherwise false for x=y); measure bound
   uses 2|u| <= 513|a| (= 256.5); CycContains requires |u| <= |x|; Cycl_0 = cyclically reduced; Can_0 = range(can 0)
   should equal univ with can 0 = id (put in base case).
 L2a DONE (tick 6): ScratchIH.lean compiles in full: FreeMod (Def 3.6), CanTri, Seam (maximal cancellation),
   IH10 (both clauses), IH11, IH12p (prefixes), IH13, and the bundle `Stage can Rel r` (can 0 = id; ∀ i < r: RelDef,
   IH3, IH6789, IH10-13, and for i ≥ 1: IH1/2, IH4, IH5 for i ≤ j < r).
   More choices to flag: IH13 conjugacy encoded as At ≡ g A g⁻¹ mod Clo; IH11 "L A^τ R ∈ Can" encoded via toWord equality;
   IH10 prefix/suffix clause uses the same X (maximal cancellation is rank-independent, as the paper notes).
 L2b DONE (tick 7): in ScratchIH.lean, compiled:
   HB := ∃ can Rel, Stage can Rel 1                                   (Prop 4.1, easy)
   HS := ∀ r can Rel, 1 ≤ r → Stage r → ∃ can' Rel' agreeing below r, Stage (r+1)   (Sections 4–7, the bulk)
   HL G := ∀ sys : ℕ → (can, Rel), (∀ r, Stage (sys r) (r+1)) → compatible → G      (Section 8 + Remark 8.8)
   split_main : HB → HS → HL G → G  (dependent recursion with `choose` + Nat.rec) — PROVED.
   Sanity check of HB by hand: rank-0 data (Rel0={1}, can0=id) satisfies every clause at i=0 (IH8 trivial since
   closure of {1} is ⊥; IH9 since sublists of reduced words are reduced; IH13 with W=X, Ã=c, Z=X⁻¹, K=0).
   COMPILE COMMAND (toolchain must be pinned, cwd must be /c/fc):
     cd /c/fc && ~/.elan/bin/lake +leanprover/lean4:v4.33.1 env lean /c/fc/<file>.lean
 Phase L2c: inline everything into reductions/<id>.R1.H1.R1.lean (each H restates Stage via `let`, since reduction
   files may not contain other defs); conclusion of HL = statement of R1.H1. Draft only — cannot file until R1 merges.
 L2c DONE (tick 8): generator scratchpad/burnside/gen_l2.py emits
   - test version C:\fc\ScratchL2.lean (import Mathlib, Target inlined) — COMPILES, main proved;
   - filing draft scratchpad/burnside/reduction_R1_H1_R1.lean (imports level-1 R1 module; file as
     reductions/<id>.R1.H1.R1.lean only after level-1 R1 merges).
   Design: each H quantifies `∀ Stage, Stage = (let ...; Stage) → ...`; main = `tower _ _ (hB _ rfl) (hS _ rfl) (hL _ rfl)`;
   generic lemma `tower` does the recursion. H1 base, H2 step, H3 limit (conclusion = level-1 H1 statement).
 L3a IN PROGRESS (tick 9): base proof in scratchpad/burnside/base_part.lean, assembled into C:\fc\ScratchBase.lean
   (= ScratchIH.lean minus `end ART` + base_part + `end ART`; rebuild with the python one-liner in the log, then
   `cd /c/fc && ~/.elan/bin/lake +leanprover/lean4:v4.33.1 env lean /c/fc/ScratchBase.lean`).
   PROVED at rank 0 (can0 = id, Rel0 = {1} then ∅): clo0 (closure = ⊥), RelDef 0, IH3, IH6789 (IH8 via ⊥, IH9 via
   reduced infix), IH12p, IH13 (via Mathlib conjugator/reduceCyclically + pow_eq_mk), CanTri 1 1 1 (torsion-free).
   tick 10: base_IH11 PROVED (powWord: A^k word = c ++ R^k ++ c⁻¹; rc_ne_nil; glue via append_overlap on one R,
   pump via append_flatten_replicate_append).
   tick 11: base_IH10 PROVED via lemma maxCancel (maximal cancellation of reduced words, reverse induction).
   ==> L3a DONE: `ART.base : Stage can0 Rel0 1` fully proved, axioms [propext, Classical.choice, Quot.sound].
       This proves level-2 H1 (base) once transcribed against the inlined `Stage` (proof file for
       <id>.R1.H1.R1.H1, fileable only after level-1 R1 and level-2 R1 merge).
   (old) REMAINING sorry: base_IH10 ONLY (needs maximal-cancellation
   decomposition of toWord (A*B)) and base_IH11 (l1 ++ (A^N).toWord ++ r2 reduced; use
   IsReduced.append_flatten_replicate_append + conjugator decomposition of A).
 tick 12: base proof CLOSES the inlined level-2 H1 (C:\fc\ScratchTranscribe.lean: `intro S hS; subst hS;
   exact ⟨can0, Rel0, base⟩`, std axioms). So level-2 H1 is a finished proof waiting to be filed.
 L3b FINDING (tick 12): Section 8 is NOT derivable from IH1-13 + RelDef alone. Dependencies:
   Lemma 8.1 <- IH10 (both clauses) ✓; Prop 8.2 <- Lemma 8.1, Cor 3.5 (IH6/8) ✓, Remark 8.8 (iterated IH4) ✓;
   Lemma 8.5 <- Cycl/Rel definitions ✓; Prop 8.6 <- IH13 ✓ + LEMMA 7.24 ✗ (inter-rank: Ã from IH13 at rank r-1
   is unchanged at rank r when A = X W X⁻¹ ∈ Can_{r-1}, W cyc. reduced, 3τ-free of rank r, W^n ∉ <<Rel_1..Rel_r>>);
   Cor 8.7 <- Prop 8.6; Thm 8.1 <- IH8 + Cor 8.7.
   DONE (tick 13): FreeRank + IH13s (Lemma 7.24: Ã^N is (11τ+1)-free of rank i, and Ã persists from can_{i-1}
   to can_i) added to Stage for 1 ≤ i < r, in ScratchIH.lean AND gen_l2.py; test + filing files regenerated.
   Re-checked (ScratchTranscribe.lean): base_closes_H1 and main both OK, axioms [propext, Classical.choice, Quot.sound].
   NOTE: always run lake inside a subshell: (cd /c/fc && ~/.elan/bin/lake +leanprover/lean4:v4.33.1 env lean <abs path>)
   NEXT = L3c: plan/prove H3 (limit) from Stage following Section 8 (Lemma 8.1, Prop 8.2, Def 8.3, Cor 8.4,
   Lemma 8.5, Prop 8.6, Cor 8.7, Thm 8.1, Remark 8.8). Likely needs further splitting.
   (old) ACTION (next tick): add clause IH13s (Lemma 7.24)
 L3c PLAN (tick 14), scratch C:\fc\ScratchLimit.lean (compiles; only limit_glue is sorry):
   Level-3 split of H3:  H3a = Prop 8.2 (stabilisation of cn sys i A);  H3b = Cor 8.7 inclusion
   (∀ w, w^667 ∈ ⟨⟨⋃ rl sys i⟩⟩) assuming stabilisation;  glue `limit_glue` (Thm 8.1 one direction + Rem 8.8)
   to be PROVED by us.  H3_of_split : H3a → H3b → ∀ sys, Tower sys → Target  (compiles).
   limit_glue proof outline:
     G1 agree: i ≤ r → (sys r).1 i = cn sys i ∧ (sys r).2 i = rl sys i        (induction on r from compat)
     G2 directed: w ∈ ⟨⟨⋃ i, rl i⟩⟩ → ∃ r, w ∈ Clo (sys r).2 r                (normalClosure of increasing union;
        Subgroup.normalClosure_iUnion / mem_iSup_of_directed; use G1 to rewrite Clo)
     G3 N ≤ ⟨⟨⋃ rl⟩⟩ via normalClosure_le_normal + h87
     G4 IH8 at rank r is clause IH6789 of Stage (sys r) (r+1) at i = r — no transfer needed
     G5 Remark 8.8: small-measure a ∈ Can (sys r).1 i for all i ≤ r (induction on i, IH4 + IH12 extension,
        can 0 = id), then IH6 gives (sys r).1 r a = a. Measure bridge: for a'^667 ∈ Rel_i write
        (a'^k).toWord = c ++ R^|k| ++ c⁻¹ (powWord; k<0 via inverse), R-part bounded by premise with p = R
        (or invRev R): |u| ≤ 256|R| + 2|c| ⇒ 2|u| ≤ 513(|R| + 2|c|) = 513|a'|.
     conclude: a b⁻¹ ∈ N ⊆ ⟨⟨⋃ rl⟩⟩ ⇒ ∈ Clo_r ⇒ can_r a = can_r b ⇒ a = b.
   tick 15: PROVED in ScratchLimit.lean: agree (G1), clo_eq, mem_some_clo (G2, directed iSup of normal
   closures), ih8_top (G4), limit_glue assembly (G3 + conclusion), H3_of_split. ONLY sorry left: rem88 (G5).
   Gotcha: never `rfl`-match `x ^ 667` against `x ^ nE` (maxRecDepth); unfold nE first.
   tick 16: rem88 PROVED (infix_mid via List.infix_append_iff; powWord'; bridge = measure bound for any a'^k with
   k : ℤ, |u| ≤ 2|c| + 256|R|; induction over ranks with IH4, then IH6). ==> limit_glue and H3_of_split have
   NO sorry, axioms [propext, Classical.choice, Quot.sound].  Limit H3 now reduces exactly to H3a (Prop 8.2) + H3b (Cor 8.7).
 FIDELITY FIX (tick 17): canonical triangles of rank i are τ-free modulo rank i+1, so they mention Rel_{i+1};
   at stage r that is Rel_r, which the paper determines from Can_{r-1} (Sec 4.3). Stage r now also contains
   RelDef r:  Stage := (can 0 = id) ∧ RelDef can Rel r ∧ ∀ i < r, (... as before ...).
   Step H2 now: can' agrees for i < r, Rel' agrees for i ≤ r. Tower/HL compat: can for i ≤ r, Rel for i ≤ r+1.
   agree lemma: (sys r).1 i = cn i for i ≤ r; (sys r).2 i = rl i for i ≤ r+1.  Base Rel0 1 := paper's Rel_1.
   Updated in ScratchIH, base_part, ScratchLimit, gen_l2 (+ regenerated test & filing files).
   Re-verified (std axioms): ART.base, ART.split_main, ART.limit_glue, ART.H3_of_split, L2Test.base_closes_H1,
   L2Test.main. Tuple access: Stage hS → hS.1 (can0=id), hS.2.1 (RelDef r), hS.2.2 i hi (rank-i clauses).
 L3d progress (tick 18), in ScratchLimit.lean section "Tools for Lemma 8.1" (all proved, no sorry):
   relU_congr, clo_congr, canTri_congr (CanTri at rank i depends only on Rel j, j ≤ i+1),
   seam_list_aux + seam_X_unique (maximal-cancellation word X is unique), nat_antitone_stable.
   NEXT: Lemma 8.1 itself: for A, B ∈ ⋂ range(cn i), pick IH10 witnesses W_i at each rank i (from Stage (sys i)
   at rank i, `choose`), transfer rank-(i-1) witnesses to sys i via agree + canTri_congr, apply rank-i IH10
   clause 2 ⇒ A'_i <+: A'_{i-1}, B'_i <:+ B'_{i-1}; lengths stabilise (nat_antitone_stable on |A'_i| + |B'_i|... or
   separately) ⇒ A'_i, B'_i constant ⇒ D1, D2 constant (cancel from A = A' D1 X) ⇒ D3 constant ⇒ cn i (A*B) constant.
 tick 19: LEMMA 8.1 PROVED (ART.lemma81, std axioms): A, B ∈ ⋂ range(cn i) ⇒ ∃ r0, ∀ i ≥ r0, cn i (A*B) = cn r0 (A*B).
   Remaining for H3a (Prop 8.2): (i) stable words stay in every Can (for i < r0 via IH2 chain Can_i ⊆ Can_{i-1};
   for i ≥ r0 since cn i (A*B) = cn r0 (A*B) ∈ range (cn i)); (ii) single letters lie in every Can (rem88-style:
   measure premise trivial for 1-letter words, IH4 iteration — rem88 already gives cn-fixed; need membership);
   (iii) induction on |A| with Cor 3.5 (cn_r(A1 x) = cn_r(cn_s(A1) · x) via IH8 + Clo monotone); (iv) package as H3a.
 tick 20: H3a (PROP 8.2) PROVED: ART.H3a_holds, std axioms. Supporting lemmas in ScratchLimit "Proposition 8.2":
   range_step/range_chain (Can_j ⊆ Can_i, i ≤ j), cn_fix (IH6), clo_mono, cn_equiv, cor35 (Cor 3.5 in the limit),
   short_fix (words of length ≤ 1 canonical at every rank, via rem88), prop82 (induction on the word via lemma81).
   ==> Limit H3 now reduces to H3b ALONE (Cor 8.7, the inclusion ⟨⟨w^667⟩⟩ ⊆ ⟨⟨⋃ Rel_i⟩⟩).
 NEXT = L3e: H3b (Cor 8.7). Paper route: Lemma 8.5 (a^τ occurring in canonical words at every rank, a primitive
   ⇒ a^n ∈ Rel_r for some r; induction on |a| using Cycl/Rel definitions) + Prop 8.6 (uses IH13 + IH13s/Lemma 7.24,
   minimal rank r with no maximal occurrence of measure ≥ 3τ — "maximal occurrence of rank r" is Def 4.14, NOT in
   Stage; may need to restate via FreeRank/3τ-free). Read Def 4.14 and Prop 8.6 carefully before encoding.
 (old) NEXT = L3d: prove H3a (Prop 8.2): Lemma 8.1 via IH10 second clause (prefix chain A'_i of a fixed word stabilises
   by length; D1, D2 determined by A'_i, B'_i since X fixed; then D3 by IH10), then induction on |A| (single letters
   via rem88-style argument: measure premise trivial for 1-letter words), Cor 3.5 via IH8. Needs transfer lemmas
   from Stage (sys i) at rank i to cn/rl using `agree`. to Stage for ranks 1 ≤ i < r, plus FreeRank (Def 3.6
   "α-free of rank i": no subword a^α with a^n ∈ Rel_i). Re-run gen_l2 (test + file), re-check main, base (vacuous
   at i<1). Then H3 should be provable from Stage via Section 8 — plan that proof as L3c.
 NEXT PHASES:
   L3a: attempt to PROVE the base H1 (Prop 4.1) in Lean against the test file — first real proof of a level-2 piece.
   L3b: study Section 8 to plan proving/splitting the limit H3.
 Phase L2b (old note): check HB, HL statements make sense on small cases; write main (recursion) and compile.
 Phase L2c: draft as reductions/<id>.R1.H1.R1.lean (cannot file until R1 merges).

## Log (append one line per tick)
- tick 0: lease taken, P0 done.
- tick 1: beat ok (lead, no teammates). P1 map.md written, P2 PLAN note posted (#925353). Next: P3 reduction design.
- tick 2: beat ok. Reduction R1 drafted (H1 general cube-free separation, H2 positive words reduced). Check failed: Mathlib
  module IntegralRepresentation unreadable (Windows path length). robocopy to C:\fc running (task b4tirdsbv). Next tick:
  if C:\fc complete, OMA_FC=/c/fc tools/oma.sh check <id>.R1 and fix proof errors.
- tick 2b: C:\fc copy complete (7.4 GB). ALWAYS export OMA_FC=/c/fc. Reduction R1 CHECKED: ACCEPTED (kernel, std axioms).
  Next: ask user before submit/send (PR). Meanwhile P4: prove H2 (positive product toWord) as proofs/<id>.R1.H2.lean
  locally (cannot file until R1 merges).
- tick 3: beat ok. P4 DONE: H2 proved (scratch C:\fc\ScratchH2.lean compiles via `lake env lean`); filing copy saved at
  scratchpad/burnside/proof_R1_H2.lean -> becomes proofs/<id>.R1.H2.lean after R1 merges.
  WAITING ON USER: approval to submit+send reduction R1 (opens a PR). Remaining frontier after that: R1.H1 (= ART paper core).
  Next ticks (if no approval yet): study ART Sections 3-4 to plan a second-level reduction of R1.H1 (e.g. Lemma 4.9 small
  cancellation / IH 4 iteration), record findings in map.md; do NOT file anything.
- tick 3b (user: keep breaking down H1, no PRs): R1.H1 restated in paper's measure form; cube lemma proved; R1 re-checked
  ACCEPTED. Level 2 plan (base/step/limit split) written above. Next: Phase L2a vocabulary.
- tick 4: beat ok. Exact paper text recovered (art_u.txt, ih_exact.txt). Found Rel_r is construction-defined (Sec 4.3) and
  must be part of the invariant. Next: write Lean vocabulary (scratch C:\fc\ScratchIH.lean) for Rel/Cycl/measure/IH1-9.
- tick 5: beat ok. ScratchIH.lean compiles (Rel/Cycl defs, IH1-9). Next: Def 3.6, canonical triangles, IH10-13, bundle P(r).
- tick 6: beat ok. Full vocabulary + Stage predicate compile (L2a done). Next: L2b — state HB/HS/HL against `Stage`,
  write main (recursion over r), sanity-test HB at rank 1 by hand.
- tick 7: beat ok. HB/HS/HL stated against Stage; split_main (recursion glue) PROVED and compiles. Next: L2c inline draft.
- tick 8 (manual run): beat ok. L2c done: full inlined level-2 reduction compiles (test version), filing draft saved.
  Next: L3a prove base case.
- tick 9 (manual run): beat ok. Base case: all clauses proved except IH10, IH11 at rank 0 (sorry). Next: IH11 then IH10.
- tick 10: beat ok. base_IH11 proved. Only base_IH10 left (maximal cancellation: for reduced A, B find X with
  A.toWord = A' ++ X, B.toWord = invRev X ++ B', no cancellation at A'|B', and (A*B).toWord = A' ++ B'). Next: that.
- tick 11: beat ok. base_IH10 proved; BASE CASE COMPLETE (std axioms). Next: L3b — read Section 8 (art_u.txt) and plan
  the limit H3; also transcribe base proof against inlined Stage (`hB _ rfl` form) to confirm it closes level-2 H1.
- tick 12: beat ok. Base proof closes inlined level-2 H1 (std axioms). Section 8 read: Prop 8.6 needs Lemma 7.24,
  which is not in IH1-13 -> must add clause IH13s to Stage. Next: add it, regenerate, re-check.
- tick 13 (user: do it): IH13s (Lemma 7.24) added; base + main re-verified (std axioms). Next: L3c, limit H3.
- tick 14: beat ok. Limit H3 split into H3a (Prop 8.2) + H3b (Cor 8.7) + glue; statements compile. Next: prove
  limit_glue via G1–G5 (start with G1, G2, G3, G4; G5 measure bridge after).
- tick 15: beat ok. G1–G4 + glue assembly proved; only rem88 (Remark 8.8 measure bridge) open. Next: rem88.
- tick 16 (user: keep working, post progress): rem88 proved; limit glue complete (std axioms). Progress note posted
  to desk. Next: H3a (Prop 8.2).
- tick 17: beat ok. Found + fixed fidelity gap (Rel_r must be in Stage r: triangles of rank r-1 refer to it).
  All proofs re-verified. Next: H3a (Prop 8.2), starting with Lemma 8.1.
- tick 18: beat ok. Lemma 8.1 toolkit proved (congruence, unique cancellation word, stabilisation). Next: Lemma 8.1.
- tick 19: beat ok. Lemma 8.1 proved (std axioms). Next: Prop 8.2 steps (i)–(iv).
- tick 20: beat ok. PROP 8.2 / H3a PROVED (std axioms). Limit now needs only H3b (Cor 8.7). Next: plan Cor 8.7.
- saved: copied to workspace repo burnside/ (lean/, filing/, notes/, README), commit d9b4fe9, pushed to
  github.com/zirangu/left-to-solve-lean-proof-test-zgu (public). Write-up page: https://claude.ai/artifact/G81jGv5YL47dhpGHJKH9Fv
  When resuming work, re-copy updated scratch files into burnside/ and commit (ask before pushing).
- tick 21: beat ok. Cor 8.7 PLAN + statements drafted in ScratchLimit.lean ("Corollary 8.7 (plan)"):
    lemma85 (sorry), prop86 (sorry), cor87 (proved from prop86 by conjugating to the cyclic core, one small sorry:
    CycRed (mk (reduceCyclically L)) — from IsCyclicallyReduced via toWord_mk_of_isReduced).
  Plan: prop86 — pick r past every rank j whose relator roots fit inside W (finitely many words of bounded length;
    relator sets pairwise disjoint), so W is 45-free (3τ) of rank j for all j ≥ r; IH13 at r gives can_r(A^K) =
    T Ã^{K-γ} S; IH13s carries Ã unchanged to every rank ≥ r; so Ã^τ occurs in Can_i for all i (Can_i ⊇ Can_r for
    i < r); lemma85 on the primitive root of Ã gives Ã^n ∈ H; A conjugate to Ã mod H ⇒ W^n ∈ H.
  lemma85 — induction on |a|: either a^n already in some Rel, or a ∈ Cycl_i for all i; |a| = 1 ⇒ Rel_1; else all b
    with b^τ cyclically inside a are shorter ⇒ b^n ∈ Rel_{j_b}; take r > all j_b (r ≥ 3) ⇒ a^n ∈ Rel_r by RelDef r.
    Needs Lemma 4.3(3) (powers stay in Cycl, via IH11) and finiteness of bounded-length words.
- PAUSED by user (loop job 8b31123d cancelled) after tick 21. Lease will lapse without beats; next beat revives it.
- SESSION 2 (resumed, user: "work and finish the lean proof"):
  * cor87 CycRed gap closed. Helpers: isCycRed_of_cycRed, cycRed_of_isCycRed, pow_mk_flatten, cycRed_pow_toWord,
    cycRed_pow, length_pow_of_cycRed. LEMMA 8.5 PROVED (by contradiction, strong induction on |a|, finite set of
    shorter roots, rank r = max 3 (sup + 1), IH11 pumping to a^(nτ), RelDef r).
  * IH13s GENERALIZED: separate threshold M0 and shift γ (hyp ∀ K ≥ M0, conclusion ∃ T' S' γ' M0'), to chain with
    IH13's shape. Updated in ScratchIH + gen_l2; base, split_main, glue, main re-verified.
  * Tools: pow_mem_iff_of_eqv, conj_pow_mem_iff, primitive_root, rl_disjoint, rank_cutoff. PROP 8.6 PROVED.
  * H3b_holds, limit_holds : ∀ sys, Tower sys → Target — LIMIT SIDE COMPLETE (std axioms).
  * C:\fc\ScratchAll.lean = IH + base + limit + inlined split: base_closes_H1, limit_closes_H3,
    target_of_step : H2 → Target, all std axioms. EVERYTHING NOW REDUCES TO THE INDUCTION STEP H2 (Sections 4–7).
  * Gotcha: when splicing by docstring, H3b's docstring also starts "Corollary 8.7 (the inclusion used)".
  * Pushed f544f9f to GitHub. PR FILING STARTED (user approved the PR chain): level-1 reduction <id>.R1 checked +
    submitted + `send` running (task b5dfrr4eu). After it merges: file proof of <id>.R1.H2 (filing/proof_...H2.lean),
    then level-2 reduction (filing/reduction_...R1.H1.R1.lean), then base proof (H1) and limit proof (H3) for it.
    The H3 proof file must inline the limit development (Limit.lean section) since proofs may contain lemmas.

## INDUCTION STEP ROADMAP (user approved starting it)
 Index of Sections 4–7 in step_index.txt (167 items: 67 lemmas, 40 cor, 34 rem, 17 def, 9 prop, ~60 pages).
 The step cannot be split into independent hypotheses (shared construction), so work bottom-up:
  S1 (consequences of Stage only, reusable, provable now): Lemma 4.3 (Cycl properties), Cor 4.8, Lemma 4.9
     (small cancellation between relators, from IH5), Remark 4.13 (uniqueness of the period), Cor 3.7–3.10.
  S2 §4.4–4.7 turns of rank r: Def 4.14 occurrences, 4.15 prolongations, 4.21 turns, inverse turns, commuting turns.
  S3 §4.8 λ-semicanonical forms (Def 4.63/4.64).
  S4 §5 certification sequences / winner sides (Def 5.3, 5.11, 5.16 deglex, 5.18).
  S5 §6 canonical form of rank r (Def 6.21) — the construction of can_r and Rel_r data.
  S6 §7 verify IH 1–13 (+ Lemma 7.24) at rank r: Props 7.x.
 Start with S1 in C:\fc\ScratchStep.lean (= ScratchLimit content + step lemmas).
 S1 progress: PROVED (std axioms) hasPeriod_flatten_replicate, getElem?_flatten_replicate, eq_flatten_of_hasPeriod,
   fine_wilf_free (Lemma 4.9, via Mathlib List.HasPeriod.gcd), fine_wilf_prim (long common prefix of powers of
   primitive cyclically reduced words ⇒ equal), cycRed_of_pow, root_unique.
 S1 NEXT: rel_shape (relators = x^n, x primitive & cycred, per RelDef i for i ≤ r); Cycl_{r-1} ∩ RelU 0 (r-1) = ∅
   (Lemma 4.3(4), via root uniqueness/fine_wilf_prim); Cor 4.6; Lemma 4.10 (same-rank IH5); Lemma 4.3(3) +
   Lemma 4.7 + Cor 4.8; Cor 4.11 (cross-rank IH5); assemble `ih5_new : Stage can Rel r → ∀ i ≤ r, IH5 Rel i r`
   and `ih3_new` (Lemma 4.5).
 PR: level-1 reduction OPENED as https://github.com/lefttosolve2/open-math-agents/pull/185111 (19:47 UTC Dec 2),
   after ~7 h of GitHub 502s; old fork deleted and re-forked (default branch only) on the way. Recorded in .oma/batch/sent.tsv.
   NEXT after it merges: proof of <id>.R1.H2 (filing/proof_R1_H1_R1_H2_R1_H2.lean), then level-2 reduction, base + limit proofs.

- SESSION 2 cont. (step S1): PROVED in Step.lean (std axioms): prim_pow_eq, single_letter_prim, stage_relDef,
  cycl_cycRed, rel_root (relators = x^n, x primitive cycred, x^n ∈ Cycl_{i-1}), rel_ne_one, rel_not_lower
  (Lemma 4.3(4)), rel_cond / rel_cond2 / rel_one_len, cor46 (Cor 4.6), ih5_same (Lemma 4.10), pow_tau_word,
  can_chain (IH 2 iterated), cycl_prim_not_rel, pump_cycl (Lemma 4.3(3) via IH11), relU_mono, rel_mem_relU,
  lemma47 (Lemma 4.7, form used), cor411 (Cor 4.11), ih5_upto : Stage r → ∀ 1 ≤ i ≤ j ≤ r, IH5 Rel i j
  ==> IH 5 AT THE NEW RANK r IS DONE (Cor 4.12).
  NEXT: IH 3 for Rel_r (Lemma 4.5): disjointness (rel_not_lower), powers of primitive (rel_root), inverses and
  cyclic shifts (need Cycl_{r-1} closed under inverse via IH7 and under cyclic shift via IH11 pumping, Lemma 4.3(2)).
  PR 185111 open since 19:41 UTC Dec 2; site CI backlogged (no runs yet). Lease released by submit (normal).
- S1 COMPLETE (std axioms): invRev_infix, cycRed_inv, pow_inv_toWord, prim_inv, cycContains_inv, cycl_inv
  (Lemma 4.3(2) inverses, via IH7), rel_inv, rot_pow, short_factor, cycContains_rot, mk_flatten_pow, rel_rot,
  rel_shift (cyclic shifts), rel_mem_pow, ih3_new : Stage r → 1 ≤ r → IH3 Rel r  (Lemma 4.5).
  ==> Of the stage-(r+1) clauses at rank r, IH3 and IH5 (all pairs up to r) are DONE; RelDef r is given by Stage r.
  Everything else at rank r (IH1/2, IH4, IH6-13, IH13s, RelDef r+1) depends on the new canonical form can_r, i.e. the
  construction of Sections 4.4–6 (S2–S5). Gotcha: never `obtain ⟨x, rfl⟩` on `y = x ^ nE` (maxRecDepth); rw instead.
- FIDELITY FIX 3: CanTri now uses FreeMod Rel tau i (rank i), not i + 1. Paper Def 3.6 prints "modulo rank i + 1"
  but Cor 3.10 ("D τ-free of rank i + 1"), Lemma 4.25/Cor 4.29 (rank r-1 sides "τ-free of rank r") and Section 7
  ("E1 is τ-free modulo rank r - 1") need modulo rank i. Updated ScratchIH/Base/Limit/Step/All + gen_l2 (+ regenerated
  filing draft); canTri_congr now uses relU_congr h 1 i. ALL re-verified (std axioms). Cor 3.5 (stage) proved.
  NEXT: Cor 3.7 (powers at the ends of canonical words), Cor 3.8–3.10, then §4.4 turns (Def 4.14–4.21, Lemma 4.24/4.25).
- Cor 3.7 first claim PROVED (cor37_inst, cor37; std axioms): L a^N (N ≥ 2τ) prefix of a word in Can_i, a primitive
  cycred, a^n ∉ RelU 0 i ⇒ can_i(L a^N) = L a^(N-τ) X with X ≡ a^τ, X uniform in L, N (IH12 + rank-i triangle
  freeness + IH11 + IH8/IH6). NEXT: Cor 3.7 second/third claims (by inverses: can_i(a^N R) = Y a^(N-τ) R; and the
  middle form), then Cor 3.8, 3.9, 3.10, then §4.4.
- 00:18 Cor 3.7 second claim PROVED (relU_inv_not, can_inv_mem, cor37_right; via inverses + IH7/IH3). NEXT: Cor 3.8-3.10, then 4.4.
- 01:14 Cor 3.8 PROVED (cor38: inserting M ≡ a^α, α∈ℤ, into a power; via IH11 + IH6/IH8). NEXT: Cor 3.9, 3.10, then 4.4.
- 01:57 Cor 3.9 PROVED in proof-generality (cor39: can(A·B1)=P a^τ R, B2=Q a^τ R1 ⇒ can(A·B2)=P a^τ R1; triangle data unused) and Cor 3.10 PROVED (cor310, via IH12p + rank-i triangle freeness + IH11). Section 3 toolkit complete. NEXT: §4.4 turns (Def 4.14-4.21), Lemma 4.24/4.25.
- 02:33 §4.4 started: FracPow def; pow_take_eq; Remark 4.13 PROVED (rem413: common prefix of powers of two rank-j relators with ≥ (τ+1)·min root length ⇒ same relator; rem413_unique). NEXT: occurrences/maximal occurrences (Def 4.14, Rem 4.17), Cor 4.18/4.19, complements & turns (Def 4.21), Lemma 4.24/4.25.
- 02:36 Cor 4.19 PROVED in abstract form (cor419: a factor of a power of x and prefix of a power of y, x,y rank-j roots, |x|≤|y|, no cyclic shift of x^n equal to y^n ⇒ |c| < min((τ+1)|x|, 2|y|)); helpers infix_pow_rot (factor of X^K is prefix of a power of a cyclic shift), prefix_take_pow, overlap_pow (IH5 for arbitrary powers). NEXT: occurrences/maximal occurrences (Def 4.14, Rem 4.17, Cor 4.18), complements & turns (Rem 4.20, Def 4.21), Lemma 4.24/4.25.
- 02:37 Remark 4.22(i) PROVED (rem422: (a1a2)^m a1 = a1 (a2a1)^m, m∈ℤ) and cor37_pair PROVED (Cor 3.7 left + right with the SAME X: can(L a^N)=L a^(N-τ) X, can(a^-N R)=X⁻¹ a^-(N-τ) R) — first step of Lemma 4.24. NEXT: Lemma 4.24 proper (product can(L a2 a^M · a^-K a3⁻¹ R) via Cor 3.5 + cor37_pair + IH10 seam with maximal cancellation W = a3 a^(K-τ) X; needs a Λ_r-measure def), then Prop 4.25.
- 03:28 Lemma 4.24 PROVED in integral-period form (lemma424: a^n ∈ Rel_{i+1}, L a^M prefix / a^-K R suffix of Can_i words, M-τ ≥ K ≥ 2τ, a^K maximal ⇒ ∃ canonical triangle (D1,D2,D3) of rank i with can_i(L a^M · a^-K R) = L~ D3 R', L~ D1 = L a^(M-K), R = D2 R'; via Cor 3.5 + cor37_pair + explicit seam W = a^(K-τ)X + IH10 + seam_X_unique). NEXT: Lemma 4.24 'furthermore' (L~ = L w0, |w0| > (M-K-τ)|a|, from τ-freeness of D1), fractional a2/a3 version via cyclic shifts, then Prop 4.25 (result of a turn).
- 03:29 Lemma 4.24 'furthermore' PROVED (free_suffix_pow: a τ-free suffix of L a^N sits in the last τ periods; lemma424_full: can_i(L a^M · a^-K R) = L w0 D3 R', w0 D1 = a^(M-K), |w0| > (M-K-τ)|a|, R = D2 R'). NEXT: Prop 4.25 (word after a turn of a maximal occurrence of measure ≥ τ); fractional a2/a3 version of 4.24 when needed.
- 03:39 Lemma 4.25 Type 1 PROVED (lemma425_type1: k ≥ n+τ ⇒ can_i(L · a^-n · a^k a1 R) = L a^(k-n) a1 R, via IH11 + IH6, exact group identity). NEXT: Lemma 4.25 Type 2 (τ ≤ Λ(u) ≤ n-2τ): decomposition (4) Z1 = L a^N X, Z2 = X⁻¹ a^(-2N+k-n) Y⁻¹, Z3 = Y a^N a1 R via cor37_pair, then lemma424_full twice (left seam D, right seam E).
- 03:43 Cor 3.7 third claim PROVED (cor37_all: uniform X, Y ≡ a^τ with left, right, and middle form can_i(a^N) = Y a^(N-2τ) X for a factor a^N, N ≥ 3τ, of a canonical word). NEXT: Lemma 4.25 Type 2 assembly: g = (L a^(N+τ))·a^-(2N+2τ+n-k)·(a^(N+τ) R); Z1, Z3 by cor37_all (pumped via IH11), Z2 by middle form for a⁻¹; then lemma424_full at both seams.
