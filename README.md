# One self-annihilation loop changes the worst rate-equation undercount on multi-leaf stars from square-root to linear in total synthesis at unit dilution (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Molecules of `d` species are made at random in a cell. Species `i` is made at rate `k_i > 0`, and `K` is the
sum of the `k_i`. Every molecule is diluted at rate 1. A pair of molecules of two different species `i` and `j`
is removed at rate `c_ij n_i n_j`, and two molecules of species `i` are removed together at rate
`c_ii n_i (n_i - 1)`, where `c_ij = c_ji >= 0`. The package compares two numbers:

- `E[T]`, the mean of the total copy number `T` under the stationary law of this Markov chain;
- `T_ode`, the sum of the `x_i` for the positive solution `x` of the rate equations
  `k_i = x_i (1 + sum_j a_ij x_j)`, where `a_ij = c_ij` for `i != j` and `a_ii = 2 c_ii`.

The pairs with `c_ij > 0` are the edges of a graph `G` on the species, with a loop at `i` if `c_ii > 0`. For
`K > 0`, `Under_G(K)` is the supremum of `E[T] - T_ode` over all synthesis rates `k_i > 0` with sum `K` and all
pair-removal rates that are positive exactly on the edges of `G`.

For a star with at least two leaves and no loop, `Under_G(K)` is within 202 of `sqrt(K/pi)` for `K >= 30000`.
If any one of its species also reacts with itself, `Under_G(K)` has exact order `K`.

Five graphs, the patterns, appear in the theorems. `G` contains a pattern if the pattern is isomorphic to a
subgraph of `G`, not necessarily induced.

- `F1`: the path on three vertices with a loop at an end vertex.
- `F2`: the path on six vertices.
- `F3`: the cycle on five vertices.
- `F4`: the triangle with one pendant edge.
- `F5`: the path on three vertices with a loop at the middle vertex.

## Scope and Verified Claims

The package proves **8 of 8** compared theorems. They are stated in `Challenge.lean`, exported by
`Solution.lean` and listed in `comparator.json`. There is no `sorry` outside `Challenge.lean`, no
`native_decide` and no hypothesis taken from the literature. The only axioms are `propext`,
`Classical.choice` and `Quot.sound`. `Verify.lean` prints 610 axiom reports, for
theorems, definitions and generated names, and `Sanity.lean` has 78 theorems. The audit in
`fidelity.json` grades 9 claims. Two of them are the two
numbered lower bounds in `linear_undercount`, which also states the common upper bound. So the 9 claims rest on the
8 theorems.

1. `loop_changes_undercount_order`. For every star with m >= 2 leaves and no loop, and every K >= 30000,
   Under_G(K) differs from sqrt(K/pi) by at most 202. If one loop is added to such a star, at any vertex, then
   for every eps > 0, Under_G(K) >= (1/6728 - eps)K for all large K. This lower bound also holds for every
   connected graph with at least three vertices and at least one loop, and for such a graph Under_G(K) <= K
   for every K > 0.
2. `model_well_posed`. Every network of d species with synthesis rates k_i > 0 and symmetric pair-removal
   rates c_ij >= 0 has exactly one stationary law and exactly one positive solution of its rate equations.
   Under the stationary law all moments of the total copy number are finite, and E[T] <= K.
3. `worstUndercount_well_defined`. For every graph G with at least one vertex and every K > 0, the set of the
   numbers E[T] - T_ode over all networks with total synthesis rate K and pair-removal rates positive exactly
   on G is not empty, Under_G(K) is its least upper bound, and Under_G(K) <= K.
4. `linear_undercount`. If G contains F1, F2, F3 or F4, then the lower limit of Under_G(K)/K as K
   tends to infinity is at least 1/3. If G contains F5, this lower limit is at least 1/6728. For every graph
   and every K > 0, Under_G(K) <= K.
5. `star_loop_contrast`. For the star with m >= 2 leaves and no loop, Under_G(K) differs from
   sqrt(K/pi) by at most 202 for every K >= 30000. If one loop is added, at any vertex, the lower limit of
   Under_G(K)/K as K tends to infinity is at least 1/6728, and it is at least 1/3 if the loop is at a leaf.
6. `star_undercount`. For the star with m >= 1 leaves and no loop, Under_G(K) differs from sqrt(K/pi) by at
   most 202 for every K >= 30000, and Under_G(K)/K tends to 0 as K tends to infinity.
7. `sublinear_undercount_graphs`. Let G be a connected graph such that no c > 0 satisfies
   Under_G(K)/K >= c for all large K. Then G has at most two vertices, or it is the triangle without loops, or
   it is a loopless bipartite graph that contains no path on six vertices. This is a necessary condition only.
8. `looped_graph_undercount`. For every connected graph with at least three vertices and at least one loop,
   the lower limit of Under_G(K)/K as K tends to infinity is at least 1/6728, and Under_G(K) <= K for every K
   > 0.

The constants 1/3, 1/6728 and 202 are not claimed to be optimal. Statement 7 does not say which graphs in its list
have a sublinear undercount. For stars, `star_undercount` shows that they do.

The comments in the Lean files and the files in `sources/` number the theorems as `sources/target.md` does:
Theorem 1 there is statement 4, Theorem 2 is statement 5 and Theorem 3 is statement 7. In the companion paper
the main theorem is Theorem 3, the linear lower bounds are the two parts of Theorem 4, the comparison of stars is
Theorem 5, the bound for every star is Theorem 6, and the condition on graphs is Theorem 7 with Corollary 8.
Propositions 1 and 2 are the facts on the model and on Under_G(K).

The library also proves two further results in `StarLoopForest.lean`. `one_star_undercount` bounds
`E[T] - T_ode` for every network whose pair-removal rates are positive exactly on one loopless star with at least
one leaf. `star_loop_forest_undercount` is a square-root law for graphs with at least one such star as a
component, in which every other component is such a star, a single vertex with a loop or an isolated vertex
without a loop. They are results of an earlier work by the same author, listed first under Prior Work. The compared
bounds for loopless stars use `star_loop_forest_undercount`.

## How the proof goes

- *Variance.* Under the stationary law the variance of every copy number is at most `3K/2`. The proof iterates
  the resolvent of the chain, which contracts Lipschitz constants.
- *Patterns F1 to F4.* Two rare species, or one rare species and itself, get a very large pair-removal rate. In the
  rate equation nearly all of their molecules are removed this way. In the chain two rare molecules are almost
  never present together, so this flux stays bounded, and other molecules are left in excess.
- *Pattern F5.* The centre has a loop and two neighbours, one of them with a very large pair-removal rate. The proof
  uses the balance of the event that the centre exceeds this neighbour by at least two. It gives a positive lower
  bound on the mean of `N_0 (N_0 - 1)` for large `K`, where `N_0` is the copy number of the centre. The loop has a
  pair-removal rate of order `K`, so its flux is of order `K`.
- *Other edges.* `E[T]` and `T_ode` are continuous in the pair-removal rates, so edges outside the pattern may have
  rate zero in the lower bounds.
- *Graphs.* A connected graph with a loop and at least three vertices contains `F5` or `F1`. A connected loopless
  graph that is not bipartite is the triangle or contains `F4`, `F3` or `F2`.
- *Stars without loops.* A test function of a weighted difference of the copy numbers gives the upper bound
  `sqrt(K/pi) + 202`. A balanced star with a large pair-removal rate gives the lower bound.

`sources/lean-proof.md` compares the Lean proof with the written proof step by step.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: statements, proofs and configuration for the
  comparator.

The library files are in `OneSelfAnnihilationLoopTurnsSquareRootRate/`:

- `Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Reactions.lean`, `Moments.lean`, `Calculus.lean`, `Balance.lean`, `SymmGen.lean`, `Explicit.lean`: the generator,
  the moments of a stationary law, the stationary identity and molecule balance.
- `FiniteChain.lean`, `Existence.lean`, `Uniqueness.lean`, `Steady.lean`, `Setting.lean`: existence and uniqueness of
  the stationary law and of the solution of the rate equations, and the worst undercount as a least upper bound.
- `Resolvent.lean`, `Variance.lean`: the resolvent equation and the variance bound.
- `Tail.lean`, `Perturb.lean`: the tail of the total copy number, and continuity in the pair-removal rates.
- `PatternNet.lean`, `LinearInner.lean`: the lower bound for `F1` to `F4`.
- `LinearCentre.lean`: the lower bound for `F5`.
- `Slope.lean`, `Graphs.lean`: graphs that contain a pattern, and the patterns in connected graphs.
- `Mills.lean`, `Taylor.lean`, `Pointwise.lean`, `Profile.lean`, `StarGen.lean`, `StarUpper.lean`,
  `StarLower.lean`, `Components.lean`, `Forest.lean`, `StarLoopForest.lean`: the square-root law for stars and
  star-loop forests.
- `Main.lean`: the compared theorems.
- `SinglePair.lean`, `TestNets.lean`, `Sanity.lean`, `Verify.lean`: one reacting pair, example networks and graphs,
  tests of the hypotheses and definitions, and printed axioms.

## Conventions

- A stationary law is a probability vector on the states that satisfies the balance equation, flow out equals
  flow in, at every state. The chain as a process in continuous time is not constructed.
- `Under_G(K)` is a supremum of real numbers. `worstUndercount_well_defined` shows that it is a true least upper
  bound for at least one species and `K > 0`.
- The lower limit of `Under_G(K)/K` is taken in the extended real numbers.
- In the stars the centre is the vertex `0`.

## Prior Work and Antecedents

- **Tyler B. Hughes** (2026), *"The rate equation undercounts mean totals on star-loop forests by sqrt(pK/pi)
  + O(1)"* (not published). An earlier work by the same author.
  star_loop_forest_undercount and one_star_undercount formalize its result on star-loop forests and its bound
  for one star. The square-root law for stars in star_undercount, star_loop_contrast and
  loop_changes_undercount_order is the case of one star. The identifier is the slug of that work. Generated
  and checked by AI systems. No human mathematician has yet refereed the proof.
- **Tyler B. Hughes** (2026), *"A factor-two flux law and dimensional thresholds for rate-equation error in a
  growing cell"* (not published). An earlier work by the same
  author on the same stochastic model. model_well_posed adapts its proofs that the stationary law and the
  rate-equation state exist and are unique, and IsStationary.var_coord_le adapts its use of the resolvent
  equation. For every number of species from three on it also gives networks, with the pattern F1, for which
  the lower limit of the undercount over K is at least 1/3. For two species, with self-removal allowed, it states that the worst undercount is
  o(K). That result is not used here. The identifier is the slug of that work. Generated and checked by AI systems. No human
  mathematician has yet refereed the proof.
- **Tyler B. Hughes** (2026), *"An all-or-nothing law for rate-equation error in pairwise co-removal
  networks"* (not published). An earlier work by the same author
  on the same stochastic model. It states that the lower limit of Under_G(K)/K is at least 1/3 for every
  graph G that contains the pattern F1, with a written proof and no Lean proof. This is the case F1 of linear_undercount.
  No Lean module is adapted from it, and the proof here is another one. The identifier is the slug of that work.
  Generated and checked by AI systems. No human mathematician has yet refereed the proof.
- **Adina Lederhendler and Ofer Biham** (2008), *"Validity of rate equation results for reaction rates in
  reaction networks with fluctuations"* (`https://doi.org/10.1103/PhysRevE.78.041105`). Physical Review E 78,
  041105 (2008). It studies when rate equations give the reaction rates of networks with fluctuations. Only
  the abstract was read.
- **Ramon Grima** (2010), *"An effective rate equation approach to reaction kinetics in small volumes: Theory
  and application to biochemical reactions in nonequilibrium steady-state conditions"*
  (`https://doi.org/10.1063/1.3454685`). The Journal of Chemical Physics 133 (2010). It corrects rate
  equations for small volumes. Only the abstract was read.
- **Thierry Platini, Tao Jia and Rahul V. Kulkarni** (2011), *"Regulation by small RNAs via coupled
  degradation: mean-field and variational approaches"* (`https://arxiv.org/abs/1102.3991`). Physical Review E
  84, 021928 (2011). It treats two species that degrade each other by mean-field and variational
  approximations.
- **Ofer Biham and Azi Lipshtat** (2002), *"Exact results for hydrogen recombination on dust grain surfaces"*
  (`https://arxiv.org/abs/cond-mat/0208550`). Physical Review E 66, 056103 (2002). It solves the stationary
  master equation of one species with pair removal.
- **Angelos Aveklouris, Levi DeValve, Maximiliano Stock and Amy R. Ward** (2025), *"Matching Impatient and
  Heterogeneous Demand and Supply"* (`https://arxiv.org/abs/2102.02710`). Operations Research 73 (2025),
  1637-1658. Appendix B computes the stationary law of the signed queue length when one demand class and one
  supply class are matched at once and leave at a constant rate. This is the case of one edge with an infinite
  pair-removal rate. The constant sqrt(K/pi) for one edge with equal synthesis rates can be recovered from
  this law. The present package treats finite rates.
- **Francisco Castro, Hamid Nazerzadeh and Chiwei Yan** (2020), *"Matching Queues with Reneging: a Product
  Form Solution"* (`https://arxiv.org/abs/2005.10728`). It gives product forms for the stationary laws of
  matching queues in which waiting items leave.
- **Xin Liu** (2016), *"Diffusion Approximations for Double-ended Queues with Reneging in Heavy Traffic"*
  (`https://arxiv.org/abs/1607.01744`). Theorem 4.3 gives the stationary law of the limit diffusion of a queue
  with two sides whose items leave after a random time. Correction to row C7 of `sources/litsearch.md`: for
  Poisson arrivals, exponential patience and c = 0 the law is a centred Gaussian only if both sides leave at the
  same rate. With different rates it consists of two half-Gaussians of different widths.
- **Doan Dai Nguyen and Ana Bušić** (2026), *"Stability in stochastic hypergraph matching III: general
  reneging"* (`https://arxiv.org/abs/2609.15532`). It studies the stability of matching models in which
  waiting items leave.
- **Angelos Aveklouris, Amber L. Puha and Amy R. Ward** (2024), *"A fluid approximation for a matching model
  with general reneging distributions"* (`https://doi.org/10.1007/s11134-023-09892-w`). Queueing Systems 106
  (2024), 199-238. It treats fluid limits and invariant states of matching queues in which waiting items
  leave.
- **Vlad Elgart** (2009), *"Multi-species stochastic models: small RNA regulation of gene expression"*
  (`https://arxiv.org/abs/0910.2278`). It treats two species that remove each other, with synthesis in bursts.
- **Niraj Kumar, Kourosh Zarringhalam and Rahul V. Kulkarni** (2018), *"Stochastic Modeling of Gene Regulation
  by Noncoding Small RNAs in the Strong Interaction Limit"* (`https://doi.org/10.1016/j.bpj.2018.04.044`).
  Biophysical Journal 114 (2018), 2530-2539. It derives the steady-state generating function of the joint law
  of two species that degrade each other, in the limit of strong interaction. The abstract was read, and
  one passage of the text, which says that this generating function can be written explicitly. It is quoted in
  row C11 of `sources/litsearch.md`. The present package treats finite rates.
- **Charles Baker, Tao Jia and Rahul V. Kulkarni** (2012), *"Stochastic modeling of regulation of gene
  expression by multiple small RNAs"* (`https://arxiv.org/abs/1101.5861`). Physical Review E 85, 061915
  (2012). It models one messenger RNA that binds one of several small RNAs. The interaction diagram is a star,
  but the amounts of the small RNAs are taken as constant, so the messenger RNA switches between states at
  constant rates. In the stars here the count of every leaf fluctuates and pairs are removed together.
- **Carla Bosia, Andrea Pagnani and Riccardo Zecchina** (2012), *"Modeling competing endogenous RNAs
  networks"* (`https://arxiv.org/abs/1210.2336`). It studies networks of RNA species that compete for common
  microRNAs.
- **Ramon Grima, Philipp Thomas and Arthur V. Straube** (2011), *"How accurate are the non-linear chemical
  Fokker-Planck and chemical Langevin equations?"* (`https://arxiv.org/abs/1106.4891`). Journal of Chemical
  Physics 135 (2011). It studies the accuracy of approximations of the chemical master equation.
- **Baruch Barzel and Ofer Biham** (2009), *"Stochastic Analysis of Dimerization Systems"*
  (`https://arxiv.org/abs/0910.3365`). Physical Review E 80, 031117 (2009). It analyses fluctuations in
  systems in which molecules form pairs. Row C15 of `sources/litsearch.md` says "one or two species". This counts
  the reacting monomer species only. The dimers that they form are further species in that work.
- **T. Stantcheva, V. I. Shematovich and E. Herbst** (2002), *"On the master equation approach to diffusive
  grain-surface chemistry: the H, O, CO system"* (`https://arxiv.org/abs/astro-ph/0306545`). Astronomy &
  Astrophysics (2002). It compares surface abundances from a master equation with those from rate equations by
  numerical computation.
- **Philipp Thomas, Arthur V. Straube and Ramon Grima** (2010), *"Stochastic theory of large-scale
  enzyme-reaction networks: Finite copy number corrections to rate equation models"*
  (`https://arxiv.org/abs/1107.4963`). The Journal of Chemical Physics 133, 195101 (2010). It treats
  corrections to the rate equations of enzyme-reaction networks in a small volume.
- **Jocelyn Begeot, Irène Marcovici, Pascal Moyal and Youssef Rahme** (2021), *"A general stochastic matching
  model on multigraphs"* (`https://arxiv.org/abs/2011.05169`). ALEA 18 (2021), 1325. It studies matching
  models on graphs with self-loops, in which waiting items do not leave.
- **Thomas Masanet and Pascal Moyal** (2024), *"Perfect sampling of stochastic matching models with reneging"*
  (`https://arxiv.org/abs/2202.09341`). Advances in Applied Probability 56 (2024), 1307-1339. It gives a
  simulation algorithm for the stationary laws of matching models in which waiting items leave.
- **Lei Ying** (2016), *"On the Approximation Error of Mean-Field Models"*
  (`https://doi.org/10.1145/2896377.2901463`). Proceedings of ACM SIGMETRICS 2016, 285-297. It bounds the mean
  square distance between the stationary law of a system of size M and the equilibrium of one fixed mean-field
  model by O(1/M). Only the abstract was read.
- **Lei Ying** (2015), *"On the Rate of Convergence of Mean-Field Models: Stein's Method Meets the
  Perturbation Theory"* (`https://arxiv.org/abs/1510.00761`). It proves a rate of convergence of
  stationary laws of finite systems to one fixed mean-field model. The abstract, the introduction and
  the main theorem were read.
- **Jun Ohkubo** (2011), *"Approximation scheme based on effective interactions for stochastic gene
  regulation"* (`https://arxiv.org/abs/1009.3085`). Physical Review E 83, 041915 (2011). It approximates
  stochastic models of gene switches. Only the abstract was read.
- **Baruch Barzel, Ofer Biham and Raz Kupferman** (2007), *"Evaluation of the multiplane method for efficient
  simulations of reaction networks"* (`https://arxiv.org/abs/0710.2264`). Physical Review E 76, 026703 (2007).
  It draws networks of pair reactions as graphs and tests an approximation of the master equation by smaller
  systems, one for each maximal clique.
- **Azi Lipshtat and Ofer Biham** (2004), *"Efficient simulations of gas-grain chemistry in interstellar
  clouds"* (`https://arxiv.org/abs/astro-ph/0405609`). Physical Review Letters 93, 170601 (2004). It draws a
  reaction network as a graph with an edge for each pair of species that react.
- **Theodore W. Grunberg and Domitilla Del Vecchio** (2023), *"A Stein's Method Approach to the Linear Noise
  Approximation for Stationary Distributions of Chemical Reaction Networks"*
  (`https://arxiv.org/abs/2309.07386`). It proves a rate of convergence of stationary laws of reaction
  networks, with constants that depend on the propensities.
- **Bowen Xie** (2024), *"Multi-component Matching Queues in Heavy Traffic"* (`https://arxiv.org/abs/2207.11604`).
  Queueing Systems 106 (2024), 285-331. It proves a heavy-traffic limit of the queue lengths when each match
  takes one item of every class and waiting items leave. The abstract, the related work and Theorem 1 were read.
- **Angela Kohlenberg and Itai Gurvich** (2025), *"The Cost of Impatience in Dynamic Matching: Scaling Laws
  and Operating Regimes"* (`https://doi.org/10.1287/mnsc.2023.01513`). Management Science 71 (2025),
  3303-3319. For one pair with instant matching it gives the mean number of waiting customers given that
  customers have to wait, and the probability that they have to wait. Both are up to constant factors that
  depend only on bounds for the ratios of the rates.
- **Xin Liu, Qi Gong and Vidyadhar G. Kulkarni** (2015), *"Diffusion models for double-ended queues with
  renewal arrival processes"* (`https://arxiv.org/abs/1401.5146`). Stochastic Systems 5 (2015), 1-61. It
  proves that the stationary laws of queues with two sides and reneging converge to that of the limit
  diffusion.
- **Thomas G. Kurtz** (1972), *"The Relationship between Stochastic and Deterministic Models for Chemical
  Reactions"* (`https://doi.org/10.1063/1.1678692`). The Journal of Chemical Physics 57 (1972), 2976-2978. It
  shows that the differential equation model is the infinite volume limit of the Markov chain model. Only the
  abstract was read.
- **Michael S. Samoilov and Adam P. Arkin** (2006), *"Deviant effects in molecular reaction pathways"*
  (`https://doi.org/10.1038/nbt1253`). Nature Biotechnology 24 (2006), 1235-1240. It describes mechanisms by
  which rate equations can be largely wrong without small molecule numbers. Only the abstract was read.
- **Siqi He, Yehua Wei and Jiaming Xu** (2026), *"Longest-Queue Policies in Dynamic Matching with
  Abandonments"* (`https://arxiv.org/abs/2611.01431`). It bounds matching policies on a compatibility network
  against a fluid benchmark. Only the abstract was read.

## Verification

```sh
lake exe cache get
lake build OneSelfAnnihilationLoopTurnsSquareRootRate Solution
lake env lean OneSelfAnnihilationLoopTurnsSquareRootRate/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/one-loop-makes-the-rate-equation-error-linear

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
