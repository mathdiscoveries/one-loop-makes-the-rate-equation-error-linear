# The Lean proof and the written proof

> This package omits the external script described here.

The statements are those of `target.md`. This file goes through `proof.md` from start to end and names, for
each lemma or separate argument in the proofs of the theorems, the theorem of the library that proves it or that
takes its place. Remarks 2 and 4 of Section 5 are not steps of these proofs. They contain calculations that are
proved in writing only, and the part on Section 5 below says which.
"Proved" means that the named theorem states the step itself. "Replaced" means that Lean takes another route or
states something else that is enough, and the text says what it proves.

Throughout, `S` is a network, `p` a stationary law of `S`, `x` a positive solution of its rate equations and
`Ex p f` the mean of `f` under `p`. `S.gen` is the generator $L$. `Tame f` says that $|f(n)|\le C\,R^{T(n)}$ for
some $C\ge0$ and $R\ge1$. `S.a i j` is $a_{ij}$. `pr i j` is $N_iN_j$ for $i\ne j$ and $N_i(N_i-1)$ for $i=j$, and
`pres i` is the indicator of $N_i\ge1$. `GrowsAt a G` says that for every $\varepsilon>0$,
$\mathrm{Under}_G(K)\ge(a-\varepsilon)K$ for all large $K$. In the appendix `mills` is $R$, `sig` is
$\sigma=\sqrt{2\pi}$ and `c0` is $C_0=1/\sigma$, so $b=\sigma/4$. `S.IsStarAt z L` says that the species $z\notin L$
and the species in $L$ form a star with centre $z$ that is separate from the rest of the network: $c_{zj}=0$ for
$j\notin L$, and $c_{ij}=0$ for $i\in L$ and $j\ne z$.

## Where the routes differ

1. **No process in continuous time.** A stationary law is a probability vector that satisfies the balance
   equation at every state. Moments come from the balance between the levels $T=m$ and $T=m+1$, and the balance
   $E[Lf]=0$ from an exchange of sums.
2. **Lemma 1 without a semigroup or a coupling.** Let $\lambda>0$ and $c,\ell\ge0$, and let
   $0\le f\le T+c$ change by at most $\ell$ when one molecule is added. Lean constructs a solution of
   $\lambda u-Lu=\lambda f$ with $0\le u\le T+c+K/\lambda$. It has $E\,u=E\,f$ and changes by at most
   $\ell\lambda/(\lambda+1)$ when one molecule is added. The balance of
   $u^2$ bounds the loss of variance in this step. Lean repeats the step and then lets $\lambda\to\infty$.
3. **No small rates $s$.** The networks of Sections 2 and 3 have rate zero on the other edges of $G$, and
   $\mathrm{Under}_G(K)$ still bounds their undercount, because $E[T]$ and $T_{ode}$ are continuous in the
   pair-removal rates. So the errors $\sigma$ and the terms with $s$ do not occur. The other vertices have synthesis
   rate 1 in place of $s$ and are never removed in pairs, so they add the same amount to $E[T]$ and to $T_{ode}$.
4. **An explicit $H$.** `proof.md` lets $H\to\infty$ for fixed $K$. In Section 2 Lean sets the
   coefficient $a_{ij}$ of the inner edge in the rate equations to $H=(1+K^2)^3K$. So the pair-removal constant
   $c_{ij}$ is $H$ for the inner edge of F2, F3 and F4, and $c_{ii}=H/2$ for the loop of F1. In Section 3 Lean takes
   $H=K(1+K+2K^2)$ for the edge $0j$. Explicit bounds take the place of the terms $o(1)$.
5. **The patterns F1 to F4 as a structure.** `Pattern` has an index $t$ for each species in $I$, the species $i_t$,
   $a_t=\alpha(i_t)$ and $b_t=\beta(a_t)$, and an involution on the indices that gives the inner edge. Rates and
   coefficients are sums over $t$. If two $b_t$ coincide, as in F3 and F4, the synthesis rates add up as in
   `proof.md`. If also the $a_t$ coincide, as in F4, the coefficient of the edge $ab$ is $2C/K$ in place of $C/K$.
6. **The star law.** In the appendix Lean works with the stationary law of the whole network and test functions of
   the copy numbers in one star, so the independence of the components is not used. The lower bound takes a
   larger pair-removal rate and holds for every $K>0$.

## Section 1: general facts

| Step of `proof.md` | Status | Theorems |
|---|---|---|
| the rate equation has exactly one positive solution | replaced | `exists_isSteady` (`Steady.lean`) by a minimum of the same convex function, and `IsSteady.unique` (`Uniqueness.lean`) by the monotonicity of the logarithm. Strict convexity is not stated. |
| $x_i\le k_i\le K$ and $a_{ij}x_ix_j\le K$ | replaced | `IsSteady.le_rate` (`Forest.lean`) is $x_i\le k_i$. The other bounds are used inside the proofs of `Pattern.lower` and `Centre.ode_upper`, for the species and pairs that occur there. |
| there is a unique stationary law (used from `target.md`) | proved | `exists_isStationary` (`Existence.lean`), `IsStationary.unique` (`Uniqueness.lean`) |
| domination by a Poisson variable, all moments finite | replaced | `IsStationary.level_succ_le` (`Calculus.lean`): $(m+1)P(T=m+1)\le K\,P(T=m)$. Lean derives from it that every tame function is summable against `p` (`IsStationary.summable_tame`), so all moments of $T$ are finite. The comparison itself is not proved. |
| $E\,T\le K$ | proved | last part of `model_well_posed` (`Main.lean`) |
| $E\,T^2\le K^2+K$ | proved | `IsStationary.Ex_count_sq_le` (`Perturb.lean`) |
| the balance of $f$, $E[Lf]=0$ | proved | `IsStationary.Ex_gen` (`Calculus.lean`), for every tame $f$, which includes polynomial growth |
| (1.1), $\tau_K\to0$ | replaced | `IsStationary.Ex_tail_le` (`Tail.lean`): $E[T^2;T>2K]\le90$ for $K\ge1$. It follows from the balances of the second and the fourth power of $\max(T-K,0)$. That $\tau_K$ tends to $0$ is not proved. A bounded $\tau_K$ is enough, because (3.2) and (3.4) divide it by $K$. |
| Lemma 1, the coupling and the contraction of $P_t$ | replaced | `Net.exists_resolvent` and `Net.resolvent_lipschitz` (`Resolvent.lean`), see point 2. If $f$ changes by at most $(\lambda+1)c$ when one molecule is added, then a solution $w$ of $\lambda w-Lw=f$ with $\lvert w\rvert\le C(T+1)$ changes by at most $c$. The coupling is not constructed. |
| Lemma 1, Dynkin's formula and $\rho\le3K$ | replaced | `IsStationary.Ex_activity_le` (`Variance.lean`) is $\rho\le3K$. `IsStationary.resolvent_step` bounds the loss of the second moment in one step, and `IsStationary.var_iter` adds the losses. |
| Lemma 1, $\mathrm{Var}\,N_v\le3K/2$ | proved | `IsStationary.var_coord_le`, from `IsStationary.var_le` for functions $0\le f\le T+c$ with $c\ge0$ that change by at most 1 when one molecule is added |
| Lemma 1, the covariances | proved | `IsStationary.abs_cov_le` |
| small extra rates, (1.2) | replaced | `le_worstUndercount_of_support` (`Perturb.lean`): if the pair-removal rates of a network with total synthesis rate $K$ vanish outside the edges of $G$, then $E[T]-T_{ode}\le\mathrm{Under}_G(K)$. It uses `tendsto_meanTotal` and `tendsto_odeTotal`, the continuity of the two totals for fixed synthesis rates. |

## Section 2: Theorem 1(a)

| Step of `proof.md` | Status | Theorems |
|---|---|---|
| the common description of F1 to F4 | replaced | the structure `Pattern` (`PatternNet.lean`), see point 5, with the four instances `pat1`, `pat2`, `pat3`, `pat4` (`Slope.lean`) |
| the rates and constants | replaced | `Pattern.rate`, `Pattern.coeff` and `Pattern.sum_rate`: the sum of the rates is $r+\lvert I\rvert(3+2\eta)k$, where $r$ is the number of other vertices. The bound $k\ge K/12$ is replaced by $k\ge K/(10\lvert I\rvert)$ for $K\ge2r$, a step inside the proof of `Pattern.linear`. |
| Step 1, (2.1) | replaced | `Pattern.sgn_balance` and `Pattern.sgn_le`. Lean uses $T-2\sum_AN_a$ in place of $W$, which also counts the other vertices. |
| Step 2, (2.2) | replaced | `Pattern.row_a` is $\eta k-c\,E[N_aN_b]\le m_a$, where $c$ is the parameter for the edges $ab$. The bound $m_a\ge gK$ is a step inside the proof of `Pattern.lower`, for every $g>0$ with $(1+C)gK\le\eta k-3C/2$. `Pattern.linear` takes $g=\eta/(20\lvert I\rvert(1+C))$. |
| Step 3, (2.3) | proved | `IsStationary.Ex_pres_le` (`LinearInner.lean`): $P(N_u\ge1)\le6K/m_v^2+2/m_v$ if $u\ne v$, $m_v>0$ and $E[N_uN_v]\le1$. The bound $Q_1/K$ is a step inside the proof of `Pattern.lower`. |
| Step 4, the inner flux | proved | `IsStationary.a_mul_Ex_pr_le_prob` (`SymmGen.lean`): $a_{ij}E[\mathrm{pr}_{ij}]\le k_iP(N_j\ge1)+k_jP(N_i\ge1)$ for all $i,j$. For $i=j$ this is $2F\le2k_iP(N_i\ge1)$, the case of a loop. |
| (2.4) | replaced | a step inside the proof of `Pattern.lower` |
| Step 5, $x_i\to0$, the species in $A$ and $B$, and (2.5) | replaced | `Pattern.a_le_b` is $x_a\le x_b$ and `Pattern.le_sgn` is $T_{ode}\le(T_{ode}-2\sum_Ax_a)+2\sum_tx_{a_t}$. The proof of `Pattern.lower` shows $x_{a_t}\le K/\sqrt C$ and $H\,x_{i_t}x_{i_{\sigma(t)}}\ge k-1$ for each $t$, where $\sigma$ is the involution of point 5 and $H$ the coefficient of point 4. This bounds the rate at which molecules of $i_t$ are lost through the inner edge. For the loop of F1 each removal takes two of them, so the rate of removals is half of it. The two totals are then compared through the balance of $T-2\sum_AN_a$. The limits and (2.5) are not stated. |
| Conclusion | proved | `Pattern.lower` for one $K$: $\lvert I\rvert(k-1-2Q_1-2K/\sqrt C)\le\mathrm{Under}_G(K)$ with $Q_1=6/g^2+2/g$, if the synthesis rates have the sum $K$, $0<k\le K$, $\eta\ge0$, $C>0$ and $g$ is as in Step 2. `Pattern.linear`: for every $\varepsilon>0$, $\mathrm{Under}_G(K)\ge(1/3-\varepsilon)K$ for all large $K$. |
| Theorem 1(a) for a graph that contains F1, F2, F3 or F4 | proved | `grows_F1`, `grows_F2`, `grows_F3`, `grows_F4` (`Slope.lean`), and the first part of `linear_undercount` |

## Section 3: Theorem 1(b)

| Step of `proof.md` | Status | Theorems |
|---|---|---|
| the rates | replaced | `Centre.rate` and `Centre.coeff` (`LinearCentre.lean`), with rate 1 at the other vertices, see point 3 |
| Step 1, (3.1) | replaced | `Centre.total`: an identity for the total, from the balance of $T-2N_0$ in place of $W$. It holds for $E[T]$ and for $T_{ode}$ and contains the terms $2m_0+2Kq$, respectively $2x_0+2Kx_0^2$. |
| Step 2, (3.2) | replaced | `Centre.rows`, the balances of $N_0$, $N_j$ and $N_b$, and `mul_le_tail` (`Tail.lean`), $N_iN_j\le2KN_i+T^2\mathbf 1\{T>2K\}$. The inequality (3.2) is a step inside the proof of `Centre.flux_lower`. |
| Step 3, (3.3) | replaced | `Centre.centre_le`: $N_0\le\mathbf 1\{D=1\}+N_0(N_0-1)+N_0N_j$ at every state |
| Step 3, the balance of $\mathbf 1\{D\ge2\}$ | replaced | `Centre.gen_two_ge`, a lower bound at every state for the generator applied to this indicator. Its mean gives the bound for $P(D=1)$ inside the proof of `Centre.flux_lower`. |
| (3.4) | replaced | `Centre.flux_lower`: $\varepsilon K/58-82\le2Kq$ for $K\ge1$, $\varepsilon\ge0$ and $H\ge K^2$ |
| Step 4, the rate equation and (3.5) | replaced | `Centre.ode_upper`: $x_0\le1$ and $2Kx_0^2\le K\varepsilon^2/2+4(r+2)+8(r+2)^2$ for $0<\varepsilon<1$, $K\ge8(r+2)$ and $H\ge K(1+K+2K^2)$, where $r$ is the number of other vertices. The limits are not stated. |
| Conclusion | proved | `Centre.linear`: a constant $c_0$ exists with $\mathrm{Under}_G(K)\ge K/6728-c_0$ for all large $K$, if $G$ has the edges $0b$ and $0j$ and the loop at $0$ |
| Theorem 1(b) for a graph that contains F5 | proved | `grows_F5` (`Slope.lean`), and the second part of `linear_undercount` |
| $\mathrm{Under}_G(K)\le K$ | proved | `worstUndercount_le` (`Setting.lean`), and the third part of `linear_undercount` |

## Section 4: Theorems 2 and 3

| Step of `proof.md` | Status | Theorems |
|---|---|---|
| Theorem 2, the star without a loop | proved | `abs_star_sub_le` (`StarLoopForest.lean`): the bound 202 for every star with at least one leaf and every $K>0$. It comes from Theorem F of the appendix with $p=1$ and $l=0$. |
| Theorem 2, the star with a loop | proved | for a star with at least two leaves, `grows_star_loop` with the constant $1/6728$ for a loop at any vertex, and `grows_star_leaf` with $1/3$ for a loop at a leaf (`Graphs.lean`) |
| Theorem 3, $G$ has a loop | proved | `contains_of_loop` (`Graphs.lean`): a connected graph with a loop and at least three vertices contains F5 or F1. It uses `LoopGraph.Connected.exit`. |
| Theorem 3, $G$ has no loop and is not bipartite | proved | `contains_of_odd`: a connected graph of this kind is the triangle or contains F4, F3 or F2. Lean takes a shortest odd closed walk in place of a shortest odd cycle. `exists_odd_closedWalk` shows that there is an odd closed walk, and `shortest_injOn` that a shortest one has no repeated vertex. `contains_of_triangle` is the case of length 3. |
| Theorem 3, $G$ has no loop and is bipartite | proved | the case `G.IsBipartite` in the proof of `graphs_of_not_linear`, with `grows_F2` |
| Theorem 3 | proved | `graphs_of_not_linear`, and `sublinear_undercount_graphs` (`Main.lean`). An edge is not needed as a hypothesis. |
| the particular case of a graph with a loop | proved | `grows_of_loop`, and `looped_graph_undercount` (`Main.lean`) |

## Section 5: remarks

No theorem of the library depends on Remarks 2, 3 or 4.

| Remark of `proof.md` | Status | Theorems |
|---|---|---|
| Remark 1, the patterns are needed only as subgraphs | proved | `le_worstUndercount_of_support` (`Perturb.lean`) |
| Remark 2, $F_{ode}/K\to 1/(2(3+2\eta))$ as $H\to\infty$ and $s\to0$ together at fixed $K$ in Section 2 | written only | No theorem states this joint limit. Lean has no rate $s$ and uses the finite coefficient $H=(1+K^2)^3K$ of point 4. For this construction the proof of `Pattern.lower` gives $H\,x_{i_t}x_{i_{\sigma(t)}}\ge k-1$ for each $t$. Summing over $t$ counts each inner-edge event twice, once per molecule removed, including for the loop where $c_{ii}=H/2$. |
| Remark 2, the mean rate of these removals in the chain is at most $2Q_1$ | written only | The bound is Step 4 of Section 2. `IsStationary.a_mul_Ex_pr_le_prob` and `IsStationary.Ex_pres_le` are its two parts, and the proof of `Pattern.lower` combines them. No theorem states the bound separately. |
| Remark 3, the examples computed by the external script | no mathematical claim | The program is outside this package. No proof uses its output. |
| Remark 4, the loop removes more molecules of $0$ in the chain than in the rate equation, by at least $(\varepsilon/58-\varepsilon^2/2)K-o(K)$ | written only | `Centre.flux_lower` bounds $2Kq$ from below and `Centre.ode_upper` bounds $2Kx_0^2$ from above, each under the hypotheses given in the rows on (3.4) and Step 4 above. The proof of `Centre.linear` uses both at $\varepsilon=1/58$. No theorem states the difference. |
| Remark 4, $m_j\le1/\varepsilon+o(1)$, from the balance of the square of $M=\max(N_j-N_0,0)$ | written only | Neither this balance nor the bound on $m_j$ is stated in Lean, and no theorem needs them. |
| Remark 4, $x_0x_b-E[N_0N_b]\ge(\varepsilon/58-\varepsilon^2/2)K-o(K)$ for the reaction of $0$ with $b$ | written only | `Centre.rows` gives the balances of $N_0$ and $N_j$ and the equations of $0$ and $j$ that are subtracted here. `Centre.linear` and `linear_undercount` bound the undercount of the total. They do not compare the two fluxes of this reaction. |
| Remark 4, $E[N_b]\ge k_b-k_0-2\sigma$, and $x_b\ge K/2-o(1)$ | written only | `Centre.rows` contains the balances of $N_0$ and $N_b$ and the equations of $0$ and $b$. The two lower bounds are not stated in Lean. |

## Appendix A0: preliminaries

| Step of `proof.md` | Status | Theorems |
|---|---|---|
| comparison of $T$ with the immigration-death process, all moments finite | replaced | `IsStationary.level_succ_le` and `IsStationary.summable_tame` (`Calculus.lean`), as in Section 1 |
| the martingale, and $E[Lg(N)]=0$, (A.0) | replaced | `IsStationary.Ex_gen` (`Calculus.lean`): (A.0) for every tame $g$, which includes polynomial growth. The martingale is not used. |
| (M1) | replaced | `mul_mills_le_one`: $tR(t)\le1$, and `one_sub_mul_mills_le_sq`: $1-tR(t)\le R(t)^2$, both for $t\ge0$ (`Mills.lean`). The strict inequalities and the conditional variance are not stated. |
| (M2) | replaced | `hasDerivAt_mills`: $R'(t)=tR(t)-1$ for all $t$. `mills_zero_mul_one_sub_le`: $\frac{\sigma}{2}(1-tR(t))\le R(t)$ for $t\ge0$, which is $1/R(t)\le t+\sqrt{2/\pi}$ multiplied by $\frac{\sigma}{2}R(t)$. The statement $h'<1$ is not used. |
| (M3) | replaced | `mul_one_sub_mul_mills_le`: $t(1-tR(t))\le R(t)$ for $t\ge0$, which is $R(t)\ge t/(1+t^2)$ rearranged. The strict inequality for the conditional mean and the bound $1/2$ for $t(1-tR)$ are not stated. |
| (M4) | replaced | `millsMoment_one_sub`: for $0\le s\le t$, $1-sR(s)-\frac{\sigma}{2}(t-s)\le1-tR(t)\le1-sR(s)$. This is the bound $0\le R''\le\sqrt{\pi/2}$ integrated. $R''$ is not defined in Lean. |

## Appendix A1: one star

| Step of `proof.md` | Status | Theorems |
|---|---|---|
| Lemma A.1, $E[T]-T_{ode}=2(E[N_0]-x)$ | proved | `Net.IsStarAt.undercount_eq` (`StarUpper.lean`), for the molecules of a star inside a network. The first step is `Net.IsStarAt.mean_sub`. |
| the rate equations of centre and leaves | proved | `Net.IsStarAt.steady_centre`, `Net.IsStarAt.steady_leaf` |
| (A.1), $\sum_i\theta_ik_i=k-x$ and $2k\le K+x$ | replaced | They are steps inside the proofs of `Net.IsStarAt.mean_centre_le` and `Net.IsStarAt.upper`, not separate theorems. |
| Lemma A.2, the drift of $D$, and Lemma A.3, the jump sizes | replaced | `Net.IsStarAt.gen_lead` (`StarGen.lean`) is the exact formula for $L$ on a function $G(D)$ with any weights. The proof of `Net.IsStarAt.mean_centre_le` inserts the weights $\theta_i$ and bounds the first-order and the second-order terms of each kind of reaction as in the two lemmas. The two lemmas are not separate theorems. |

## Appendix A2: the test function

| Step of `proof.md` | Status | Theorems |
|---|---|---|
| the function $f$ in the four cases, its continuity and its derivative | replaced | `exists_profile_small` for $0<\xi\le\sigma$ (Cases 1 to 3) and `exists_profile_large` for $\xi\ge\sigma$ (Case 4), both in `Profile.lean`. They say that a continuous function with a right derivative at every point exists for which Lemma A.4 and the side conditions hold. Their proofs use the branches of `proof.md`. The Mills branch is `millsF`. |
| Lemma A.4 | replaced | The field `main` of `IsProfile.good`, in scaled form: $f'(s)+a-\xi-f(s)(s-\xi+ab/\xi)\le\beta$ for all $a,b\ge0$ with $a-b=s$, where $\beta=C_0$ in Cases 1 to 3 and $\beta=1/\xi$ in Case 4. The maximum of the left side over $a,b$ is the left side of Lemma A.4. The branches are `good_mills_left`, `good_mills_right`, `good_rational_left`, `good_hyperbola`, `good_linear`, `good_one_middle` and `good_one_large`. |
| Lemma A.4, the linear piece of Case 3 | replaced | `linear_piece_ends` proves a polynomial inequality at $\xi=0.6266$ and $\xi=2.5067$ for $0\le s\le5/3$ and $q\ge0$. At the lower endpoint it splits the interval at $s=0.8351$ and includes equality in both cases. `good_linear` uses the affine dependence on $\xi$ to cover $[b,4b]$. This avoids the rounded estimate at $4b$ and the calculation of the root of $fs=b$. |
| in Case 4, $k/x\le C_0\sqrt k$ | replaced | a step inside the proof of `Net.IsStarAt.upper`, in the form $1/\xi\le C_0$ |
| Lemma A.5 | replaced | The fields `slope_le` and `abs_mul_slope` of `IsProfile.good` are $f'\le Wf^2$ and $\lvert s\rvert f'\le1$, with $W=\sigma$ in Cases 1 to 3 and $W=1/\xi$ in Case 4. `IsProfile.isTest` scales them to $\varphi'\le\omega\varphi^2$ and $\lvert D\rvert\varphi'\le1$ with $\omega=W/\sqrt k$. The bound on $\omega x$ is $6.3$ in place of $2\pi$. |

## Appendix A3: the bound on the centre

| Step of `proof.md` | Status | Theorems |
|---|---|---|
| Taylor bound for $g$ | proved | `taylor_le` (`Taylor.lean`), for any upper bound of the right derivative on $[D-1,D+1]$ |
| (A.3) | replaced | a step inside the proof of `Net.IsStarAt.mean_centre_le` |
| size of $\hat\varphi$: $\varphi$ near $D$ is at most $\frac43\varphi(D)$ | proved | `IsTest.near_le` (`Pointwise.lean`), for every test function and $t\le D+1$ |
| $\hat\varphi\le2\omega\varphi^2$ and $\hat\varphi\lvert D\rvert\le\frac54$ | replaced | steps inside the proof of `IsTest.exists_slope`, for a number $M'$ that bounds the slope on $[D-1,D+1]$ |
| (A.4), (A.5), the maximum over $\mu$ and the step from $\hat\varphi$ to $\varphi'$ | replaced | `IsTest.val_add_le` bounds the second-order terms at a value of $\mu$ by the constant 20 and a change of $\mu$. `IsTest.slope_add_val_near` passes from the slope at a point of $[D-1,D+1]$ to the values at $D$ with the constant 19. `IsTest.exists_slope` combines them with the constant 40. No Lipschitz constant of $\Psi$ is stated. |
| Proposition A.6 | replaced | `Net.IsStarAt.mean_centre_le`: $E[N_0]-x\le B+40$ for every test function with bound $B$. It is applied for $k\ge101$, where `proof.md` has $B+33$ for $k\ge32\pi$. |

## Appendix A4: Theorem S

| Step of `proof.md` | Status | Theorems |
|---|---|---|
| $E[N_0]\le k$ | proved | `IsStationary.Ex_coord_le` (`Balance.lean`), for every species |
| $B\le\sqrt{K/(4\pi)}+1$ | replaced | steps inside the proof of `Net.IsStarAt.upper`, with the same two cases $x\le4\sqrt K$ and $x\ge4\sqrt K$. The case of small $k$ is $k\le101$. |
| Theorem S | proved | `one_star_undercount` (`StarLoopForest.lean`), from `Net.IsStarAt.upper`: a star with total synthesis rate $K'$ inside a network has at most $\sqrt{K'/\pi}+202$ molecules more on average than in the rate equation. The sharper intermediate bound $\sqrt{K/\pi}+68$ for $k\ge32\pi$ is not stated. |

## Appendix A5: the upper bound of Theorem F

| Step of `proof.md` | Status | Theorems |
|---|---|---|
| the components of a star-loop forest | proved | `LoopGraph.IsStarLoopForest.exists_parts` (`Components.lean`): a star-loop forest has a set of centres, the leaves of each centre, a set of looped vertices and a set of isolated vertices, with the adjacency of the theorem |
| components evolve independently | replaced | not used, see point 6 above. `LoopGraph.Parts.undercount_split` (`Forest.lean`) writes $E[T]-T_{ode}$ as the sum of the contributions of the components under the stationary law of the whole network. |
| isolated vertex | proved | `mean_isolated` (`StarLower.lean`): $E[N_i]=x_i$ if $c_{ij}=0$ for all $j$ |
| lone loop | proved | `mean_loop_le`: $E[N_i]-x_i\le1$ if $c_{ij}=0$ for all $j\ne i$ |
| stars, Cauchy-Schwarz and the sum | proved | `LoopGraph.Parts.upper`: $E[T]-T_{ode}\le\sqrt{pK/\pi}+202p+l$ for every network supported exactly on $G$. The bound for $\mathrm{Under}_G(K)$ is the second part of `star_loop_forest_undercount`. |

## Appendix A6: the lower bound of Theorem F

| Step of `proof.md` | Status | Theorems |
|---|---|---|
| the differential equation $y'-sy=\sqrt{2/\pi}-\lvert s\rvert$ | proved | `mills_equation` (`StarLower.lean`), with $y=2\,$`millsF`$-1$ and $y'=2\,$`millsFr`, for every real $s$ |
| $0<y'\le2C_0$, and $y'$ is 1-Lipschitz | replaced | `millsFr_nonneg`: $y'\ge0$. `millsFr_sub_le`: $\frac12y'(s)-\frac12\lvert t-s\rvert\le\frac12y'(t)$ for all $s,t$, which is the Lipschitz bound. The upper bound $2C_0$ is not needed. |
| one balanced star with $c_i=k$ and $k\ge10^4$, undercount at least $\sqrt{K_j/\pi}-4$ | replaced | `Net.IsStarAt.lower`: if the centre is made at rate $k>0$, the leaves together at rate $k$, and the centre has the pair-removal rate $100k$ with every leaf, then the undercount of the star is at least $\sqrt{2k/\pi}-2$. The leaves need not have equal rates. The primitive of $y$ is convex, so the second-order part of the dilution terms has the right sign and needs no bound. The proof shows $E\lvert S\rvert\ge\sqrt{2k/\pi}-1$ and $T_{ode}\le1/5$ for the star. |
| the forest, for $K\ge30000p$ | replaced | `LoopGraph.Parts.exists_lower` (`Forest.lean`): for $p\ge1$ and every $K>0$ some network with total synthesis rate $K$ supported exactly on $G$ has $E[T]-T_{ode}\ge\sqrt{pK/\pi}-3p-1$. The vertices outside the stars together have the rate $\min(1,K/2)$, or $0$ if there are none. Loops and isolated vertices contribute at least $-1$ together. The bound $\sqrt{pK/\pi}-4p-2$ is the third part of `star_loop_forest_undercount`. |
| Theorem F | proved | `star_loop_forest_undercount` (`StarLoopForest.lean`), second and third parts |
| the limit of $\mathrm{Under}_G(K)/\sqrt K$ | proved | fifth part of `star_loop_forest_undercount` |
