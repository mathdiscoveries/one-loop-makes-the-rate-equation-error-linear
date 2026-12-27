# Formalization Status (`OneSelfAnnihilationLoopTurnsSquareRootRate`)

**Remaining barriers: 0 of 8 compared theorems. External hypotheses: 0.**

All 8 compared theorems are proved in Lean 4 without `sorry`, without `native_decide` and without a hypothesis
taken from the literature. They use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Main modules |
|---|---|---|---|
| 1 | `loop_changes_undercount_order` | proved | `Slope`, `Graphs`, `StarLoopForest` |
| 2 | `model_well_posed` | proved | `Existence`, `Uniqueness`, `Steady`, `Calculus`, `Setting` |
| 3 | `worstUndercount_well_defined` | proved | `Moments`, `Setting` |
| 4 | `linear_undercount` | proved | `Variance`, `Tail`, `Perturb`, `LinearInner`, `LinearCentre`, `Slope` |
| 5 | `star_loop_contrast` | proved | `Slope`, `Graphs`, `StarLoopForest` |
| 6 | `star_undercount` | proved | `StarUpper`, `StarLower`, `Forest`, `StarLoopForest` |
| 7 | `sublinear_undercount_graphs` | proved | `Slope`, `Graphs` |
| 8 | `looped_graph_undercount` | proved | `Slope`, `Graphs` |

`Main.lean` combines the modules and proves the compared theorems.

## Adapted proofs

Two earlier Lean packages by the same author are the sources of some modules. The proofs are contained here in
full, and neither package is imported, so the count of external hypotheses is 0.

- *The rate equation undercounts mean totals on star-loop forests by sqrt(pK/pi) + O(1)* (not published). `Components`, `Mills`, `Pointwise`, `StarGen`,
  `Taylor`, `Profile`, `StarUpper`, `StarLower` and `Forest` are adapted from it. `StarLoopForest` applies them.
  The square-root law for one star in theorems 1, 5 and 6 is a case of its result.
- *A factor-two flux law and dimensional thresholds for rate-equation error in a growing cell* (not published). `FiniteChain`, `Reactions`, `Existence`, `Moments`,
  `Calculus`, `Balance`, `Uniqueness`, `Steady`, `Explicit` and `Resolvent` are adapted from it. They give theorem
  2, and `Variance` uses the resolvent equation.

## Earlier statement without adapted proofs

- *An all-or-nothing law for rate-equation error in pairwise co-removal networks* (not published), by the same author. It states the case F1 of theorem 4,
  that the lower limit of Under_G(K)/K is at least 1/3 for every graph G that contains this pattern, with a written
  proof only. No module is adapted
  from it.

## Words of the two studies on the pattern F1 and on two species

Both studies are unpublished. These passages are copied from their texts of 2026-12-25, so that the attributions in
this package and in the paper can be compared with the words. They are no evidence that the statements are true, and
no theorem here uses them.

*A factor-two flux law and dimensional thresholds for rate-equation error in a growing cell*, statement of results:

> For fixed d, [...] alpha_-(d) = limsup_{K->infinity} sup (E[T] - T_ode) / K, where each supremum is over all
> k_i > 0 with sum_i k_i = K and all c_ij >= 0.

> **Part 3 (undercount is sub-macroscopic for d <= 2).** [...] (b) alpha_-(2) = 0, the supremum being over all
> k_1, k_2 > 0 with k_1 + k_2 = K and all c_11, c_12, c_22 >= 0.

> **Part 4 (macroscopic undercount from d = 3 on).** For every d >= 3, alpha_-(d) >= 1/3. For d = 3 and every fixed
> beta in (0,1), the bound is realised by three species Z, Y, X with k_Z = k_Y = k_X = u = K/3, whose only nonzero
> co-removal rates are c_ZZ = u^7, c_ZY = u^3 and c_YX = K^{-beta}: along this family
> liminf_{K->infinity} (E[T] - T_ode)/K >= 1/3.

Part 3(b) is a statement about a limit and gives no rate. The three species in Part 4 form the pattern F1.

*An all-or-nothing law for rate-equation error in pairwise co-removal networks*, proposition "A linear underestimate":

> Suppose G contains a path z,y,x of three distinct vertices and a loop at z. Then
> liminf_{K->infinity} Under_G(K)/K >= 1/3.

This is the pattern F1. The text says of the proposition: "It is an additional result, proved in writing only. It is not part of
the Lean development, and we do not count it among the main results."

## Outside the compared statements

- The Markov chain as a process in continuous time is not constructed. A stationary law is a probability vector
  that satisfies the balance equation at every state.
- The constants 1/3, 1/6728 and 202 are not claimed to be optimal.
- `sublinear_undercount_graphs` is a necessary condition. It does not say that every graph in its list has a
  sublinear undercount.
