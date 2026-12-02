# Atkarskaya–Rips–Tent (arXiv 2303.15997v5) structure map (line numbers = art.txt)

Constants: n odd >= 557, nesting constant tau = 15. Exponent 667 satisfies everything.

## Objects (Sec 3, l.180–230)
- Can_{-1} = all words; Can_0 = reduced words; can_0 = free reduction.
- Rel_i ⊆ {w^n : w primitive}, pairwise disjoint, closed under cyclic shift/inverse; Rel_0 = {1}.
- can_i : Can_{i-1} -> Can_i, extended by can_i = can_i ∘ ... ∘ can_0.
- Def 3.1 fractional power u of a (u subword of a^k), measure mu_a(u) = |u|/|a|; rank-i measure when a^n ∈ Rel_i.

## Induction hypotheses IH1..IH13 (l.224–345), for ranks i < r
1 can_i well-defined, Can_i = image.   2 Can_i ⊆ Can_{i-1}.   3 Rel_i properties.
4 A ∈ Can_{i-1} with no rank-i fractional power of measure > n/2 - 5tau - 2 => A ∈ Can_i.   (used by Rem 8.8)
5 small cancellation between relators.   6 can_i idempotent on Can_i.   7 can_i(A^-1) = can_i(A)^-1.
8 A ≡ B mod <<Rel_0..Rel_i>> iff can_i A = can_i B.   (normal-form property; core of Thm 8.1)
9 nonempty subwords of canonical words are nontrivial mod <<Rel_≤i>>.
10 canonical triangle (multiplication smoothing).  11 pumping of primitive A.  12 prefixes.  13 powers A^M.

## Construction (Sec 4–7, l.400–3500): occurrences, turns, stable sequences, certification sequences (Def 5.3),
deglex tiebreak (Def 5.16), canonical form of rank r (Def 6.21), induction step (Sec 7).

## Endgame (Sec 8, l.3560–3660)
- Prop 8.2: can_i(A) stabilises; Def 8.3 can(A).
- Lemma 8.5 / Prop 8.6 / Cor 8.7: <<Rel_i | i>> = <<w^n | w ∈ F>>.
- Thm 8.1: A, B equal in B(m,n) iff can A = can B.   (uses IH8 + Cor 8.7)
- Rem 8.8: A ∈ Can_0 whose fractional powers a^k a1 all have measure <= n/2 - 5tau - 2 lies in every Can_i (iterate IH4).
- Thm 2.1: cube-free words have measure < 3 <= n/2 - 77 => canonical => distinct in B(m,n).

## Takeaway for H2
H2 = Thm 8.1 + Rem 8.8 specialised to positive cube-free binary words, n = 667.
All of IH1–IH13 must be built: this is the entire paper (~55 pages of iterated small cancellation).
Mathlib has FreeGroup, FreeGroup.Red, toWord, normalClosure; no small-cancellation theory, no fractional-power/occurrence machinery.
