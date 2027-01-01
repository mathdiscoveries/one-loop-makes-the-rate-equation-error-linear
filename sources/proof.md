# Proof

> This package omits the external script described here.

Statements and notation are as in `target.md`. Section 1 collects general facts. Section 2 proves Theorem 1(a), Section 3 proves Theorem 1(b), and Section 4 deduces Theorems 2 and 3. The square-root law for stars, used in Theorem 2, is proved in the Appendix.

**Idea.** The rate equation lets two rare species react with each other at a macroscopic rate through a huge rate constant, although both concentrations are close to 0. In the stochastic system two rare molecules almost never coexist, so this flux is lost, and the molecules react with other partners instead. In the patterns F1-F4 the partner so consumed would otherwise have removed a molecule of an abundant species, and that species is left in excess. In F5 the mechanism is different. For large K, states with at least two molecules of the centre occur often enough to feed the quadratic self-removal, at the expense of the reaction with the abundant leaf (Section 5, remark 4).

## 1. General facts

**Rate equation.** In the variables z_i = log x_i the steady states are the critical points of the function sum_i e^{z_i} + (1/2) sum_{i,j} a_ij e^{z_i+z_j} - sum_i k_i z_i. It is strictly convex and tends to infinity at infinity, so there is exactly one. Clearly x_i <= k_i <= K, and a_ij x_i x_j <= K.

**Domination and moments.** T goes up by 1 at rate K and goes down at rate at least T. Hence T is stochastically dominated by a Poisson(K) variable, all moments of T are finite, E T <= K and E T^2 <= K^2 + K. Therefore the stationary expectation of Lf vanishes for every f of polynomial growth, L being the generator. We call this *the balance of f*. Also

    tau_K := E[T^2 ; T > 2K] <= E[P^2 ; P > 2K] -> 0   as K -> infinity, with P ~ Poisson(K).      (1.1)

**Lemma 1.** For every graph and all rates, Var N_v <= 3K/2 for each species v. Hence |Cov(N_v,N_w)| <= 3K/2.

*Proof.* Let P_t be the semigroup and |.|_1 the l^1 distance on states. View the reactions as acting on individual molecules: each molecule dies at rate 1, and each unordered pair of molecules is annihilated at a rate depending on its two species (c_ij for species i != j, and 2c_ii for two molecules of species i, which gives the total rate c_ii n_i(n_i-1)). Start one copy from n + e_i and one from n, and let common molecules evolve together. The copies differ by one extra molecule v. It dies at rate 1, and then the copies agree. If v is annihilated with a common molecule v', the first copy loses both and the second keeps v'; now the copies differ by the single extra molecule v', in the second copy. So the distance is 1 until an event of rate 1 occurs, and is 0 afterwards. Hence P_t f is e^{-t}-Lipschitz whenever f is 1-Lipschitz for |.|_1.

Let f be bounded and 1-Lipschitz and N stationary. Dynkin's formula for (P_{t-s}f)^2 along the chain gives

    E f(N_t)^2 - E (P_t f)(N_0)^2 = E int_0^t sum_{jumps} rate * (Delta P_{t-s}f)^2 ds <= (rho/2)(1 - e^{-2t}),

where rho is the stationary mean of sum(rate * |jump|_1^2). With N_0' an independent copy of N_0, Var (P_t f)(N_0) <= (1/2) e^{-2t} E|N_0 - N_0'|_1^2 -> 0. So Var f <= rho/2. If A is the mean total rate of pair removals, the balance of T is K = E T + 2A, so rho = K + E T + 4A = 3K - E T <= 3K. Apply this to f = min(N_v,R) and let R -> infinity. QED

**Small extra rates.** Suppose the edges of G are divided into *main* edges and *other* edges, and every other edge has constant s. As n_i n_j (i != j) and n_i(n_i-1) sum over distinct edges to at most T^2, the mean total rate of removals along other edges is at most

    sigma := s (K^2 + K) .                                                                        (1.2)

In the rate equation, the terms a_ij x_i x_j coming from other edges are at most 2sK^2 each. Below K is fixed first, and then s is taken small, depending on K. So sigma and these terms are as small as we wish.

In both constructions the vertices of G outside the pattern receive synthesis rate s each. They have x_v <= s.

## 2. Proof of Theorem 1(a)

**A common description of F1-F4.** In each case there are disjoint nonempty vertex sets I, A, B and surjections alpha: I -> A and beta: A -> B such that i alpha(i) (i in I) and a beta(a) (a in A) are edges, and either I = {i} and there is a loop at i, or I = {i,j} and ij is an edge.

- F1: the path b - a - i, with I = {i}, A = {a}, B = {b}.
- F2: the path b - a - i - j - a' - b', with I = {i,j}, A = {a,a'}, B = {b,b'}.
- F3: the same with b = b': the five-cycle b a i j a'.
- F4: the same with a = a' and b = b': the triangle a i j with the pendant edge ab.

Call the loop at i, respectively the edge ij, the *inner edge*.

**Rates.** Fix eta in (0,1] and C >= 1. Let r be the number of vertices of G outside I, A, B. Put

    k_i = k (i in I),   k_a = (1+eta) k |alpha^{-1}(a)| (a in A),   k_b = sum_{beta(a)=b} k_a (b in B),

and synthesis rate s for the r other vertices. The total is |I| k (3+2eta) + rs = K, which defines k. As |I| <= 2 and 3 + 2 eta <= 5, k >= K/12 once rs <= K/6. The constants are

    c_{i alpha(i)} = K,     c_{a beta(a)} = C/K,     inner edge: H,     every other edge of G: s.

Here s is small and H is large, both depending on K.

**Step 1: a lower bound for E T.** Let W = sum_B N_b - sum_A N_a + sum_I N_i. A removal along i alpha(i) or a beta(a) does not change W. A removal along the inner edge lowers W by 2, and one along another edge lowers it by at most 2. Let F be the mean rate of removals along the inner edge. Since sum_B k_b = sum_A k_a, the balance of W gives E W >= |I| k - 2F - 2 sigma. As T >= W,

    E T >= |I| k - 2F - 2 sigma.                                                                  (2.1)

**Step 2: species a in A stays abundant.** Let b = beta(a) and m_v = E N_v. The balance of N_i gives K E[N_i N_a] <= k for alpha(i) = a. The balance of N_a is

    k_a = m_a + (C/K) E[N_a N_b] + sum_{alpha(i)=a} K E[N_i N_a] + (at most 2 sigma).

So m_a + (C/K) E[N_a N_b] >= eta k - 2 sigma. By Lemma 1 and m_b <= K, E[N_a N_b] <= K m_a + 3K/2. Therefore (1+C) m_a >= eta k - 2 sigma - 3C/2. If sigma <= 1 and K is large (depending on eta and C), then

    m_a >= g K,   where g = eta/(24(1+C)).                                                        (2.2)

**Step 3: species i in I is almost always absent.** Let a = alpha(i). By Chebyshev's inequality with Lemma 1, by Markov's inequality, and by E[N_i N_a] <= k/K <= 1,

    P(N_i >= 1) <= P(N_a <= m_a/2) + E[N_i N_a]/(m_a/2) <= 6K/m_a^2 + 2/m_a <= Q_1/K,   Q_1 = 6/g^2 + 2/g.   (2.3)

This holds for every H.

**Step 4: the inner flux is bounded.** *Loop.* Let M = floor(N_i/2). A removal along the loop lowers M by exactly 1. M increases only at a birth of i when N_i is odd, so at rate at most k 1{N_i >= 1}. No other event increases M. The balance of M gives F <= k P(N_i >= 1). *Edge ij.* Let M = min(N_i,N_j). A removal along ij lowers M by exactly 1. M increases, by 1, only at a birth of i when N_j > N_i, or a birth of j when N_i > N_j. So F <= k P(N_j >= 1) + k P(N_i >= 1). In both cases (2.3) gives F <= 2k Q_1/K <= 2 Q_1. With (2.1),

    E T >= |I| k - 4 Q_1 - 2 sigma    for all K >= K_1(eta,C), all H, and all small s.             (2.4)

**Step 5: the rate equation.** Keep K fixed and let H -> infinity and s -> 0. All x_v are at most K. Write o(1) for quantities tending to 0 in this limit.

*x_i -> 0 for i in I.* For the loop, 2H x_i^2 <= k. For the edge ij, H x_i x_j <= k, so x_i x_j -> 0. Subtracting the equations of i and j, which have equal synthesis rates, removes the inner term and gives

    x_i (1 + K x_{alpha(i)} + o(1)) = x_j (1 + K x_{alpha(j)} + o(1)).

The brackets lie between 1 and 2 + K^2, so x_i/x_j stays between two positive constants, and both tend to 0.

*Species in A and B.* For b in B, subtract from the equation of b the equations of all a with beta(a) = b. The terms (C/K) x_a x_b cancel, and k_b = sum k_a, so

    0 = x_b - sum_{beta(a)=b} x_a - sum_{beta(alpha(i))=b} K x_i x_{alpha(i)} + o(1).

The last sum tends to 0. So x_b = sum_{beta(a)=b} x_a + o(1), and in particular x_b >= x_a - o(1). As (C/K) x_a x_b <= k_a <= K, we get x_a^2 <= K^2/C + o(1). Since |A| <= 2 and the other vertices have x_v <= s,

    T_ode = 2 sum_A x_a + o(1) <= 4K/sqrt(C) + o(1).                                              (2.5)

**Conclusion.** Choose s small and H large (depending on K) so that rs <= 1, sigma <= 1 and the error o(1) in (2.5) is at most 1. By (2.4), (2.5) and |I| k >= (K-1)/(3+2eta), for K >= K_1(eta,C),

    Under_G(K) >= (K-1)/(3+2eta) - 4 Q_1 - 2 - 4K/sqrt(C) - 1.

Divide by K and let K -> infinity: liminf Under_G(K)/K >= 1/(3+2eta) - 4/sqrt(C). Now let C -> infinity and eta -> 0. This proves (a). QED

## 3. Proof of Theorem 1(b)

Let b - 0 - j be the path, with a loop at 0. Fix eps in (0,1), let r be the number of other vertices, and put

    k_0 = K/4,   k_j = (1-eps) K/4,   k_b = K - k_0 - k_j - rs = (1/2 + eps/4) K - rs,
    c_0b = 1,    c_00 = K,    c_0j = H,    every other edge of G: s,    every other vertex: rate s.

Put q = E[N_0(N_0-1)], so that loop removals occur at mean rate Kq, and let m_0 = E N_0 and D = N_0 - N_j.

**Step 1.** Let W = N_b - N_0 + N_j. Removals along 0b and 0j do not change W, a loop removal raises it by 2, and a removal along another edge changes it by at most 2. So

    E T >= E W >= k_b - k_0 + k_j + 2Kq - 2 sigma.                                                (3.1)

**Step 2: the flux that must leave the centre.** The balance of N_j gives H E[N_0 N_j] <= k_j. The balance of N_0 then gives

    eps K/4 = k_0 - k_j <= m_0 + E[N_0 N_b] + 2Kq + 2 sigma.

By (1.1), E[N_0 N_b] <= 2K m_0 + tau_K. So

    eps K/4 <= (2K+1) m_0 + 2Kq + tau_K + 2 sigma.                                                (3.2)

Also 2Kq <= k_0, so q <= 1/8.

**Step 3: m_0 is at most a constant times q.** If N_j = 0, then N_0 <= 1{D = 1} + N_0(N_0-1). If N_j >= 1, then N_0 <= N_0 N_j. Hence

    m_0 <= P(D = 1) + q + K/H.                                                                    (3.3)

To bound P(D = 1), use the balance of 1{D >= 2}. Births of 0 at D = 1 carry D to 2, so the mean rate of entering {D >= 2} is at least k_0 P(D = 1). Leaving occurs only as follows:

- from D = 2, by a birth of j (rate k_j), a death of 0 (rate N_0), or a removal along 0b (rate N_0 N_b);
- from D = 2 or D = 3, by a loop removal (rate K N_0(N_0-1));
- by removals along other edges, at mean rate at most sigma.

A removal along 0j does not change D. On {D >= 2} we have N_0 >= 2, so 1 <= N_0(N_0-1)/2 and N_0 <= N_0(N_0-1). Moreover N_0 N_b <= 2K N_0 when T <= 2K. With k_j <= K/4 this gives

    (K/4) P(D = 1) <= (K/8) q + q + 2Kq + tau_K + Kq + sigma,
    P(D = 1) <= 12.5 q + (4/K)(q + tau_K + sigma).

Insert this in (3.3) and (3.2), and divide by K. Since q <= 1/8, and 2 * 13.5 + 2 = 29,

    eps/4 <= 29 q + delta,      delta <= C_0 (1 + tau_K + sigma)/K + 3K/H,                         (3.4)

with an absolute constant C_0. With H >= K^3 and sigma <= 1, delta -> 0 as K -> infinity. So q >= eps/116 - o(1).

**Step 4: the rate equation.** Keep K fixed and let H -> infinity and s -> 0; o(1) refers to this limit. From H x_0 x_j <= k_j, x_0 x_j -> 0. Subtract the equations of 0 and j:

    eps K/4 = x_0 - x_j + x_0 x_b + 2K x_0^2 + o(1).

If x_j did not tend to 0, then along a subsequence x_j would have a positive limit and x_0 -> 0, and the right side would have a negative limit. So x_j -> 0, and x_0 x_b <= eps K/4 + o(1). The equation of b is k_b = x_b + x_0 x_b + o(1), hence x_b >= K/2 - o(1), and so x_0 <= eps/2 + o(1). The combination b - 0 + j of the equations gives x_b - x_0 + x_j = k_b - k_0 + k_j + 2K x_0^2 + o(1), so

    T_ode = k_b - k_0 + k_j + 2K x_0^2 + 2x_0 + o(1) <= k_b - k_0 + k_j + K eps^2/2 + eps + o(1).    (3.5)

**Conclusion.** For each K choose H >= K^3 and s so small that sigma <= 1 and the error in (3.5) is at most 1. By (3.1) and (3.5),

    Under_G(K)/K >= 2q - eps^2/2 - (eps + 3)/K >= eps/58 - eps^2/2 - o(1).

At eps = 1/58 the limit is 1/(2 * 58^2) = 1/6728. This proves (b). QED

In both cases Under_G(K) <= K, since E T <= K. So the undercount has exact order K, and Theorem 1 is proved.

## 4. Proof of Theorems 2 and 3

**Theorem 2.** The upper bound for S is Theorem S of the Appendix. The lower bound for S is Theorem F there with p = 1 and l = 0, which gives Under_S(K) >= sqrt(K/pi) - 6 for K >= 30000. Now add a loop. If it is at the centre, the centre and two leaves form F5. If it is at a leaf i, then i, the centre and another leaf form F1. Apply Theorem 1. QED

**Theorem 3.** We show that a connected graph G outside the list contains one of F1-F5. Theorem 1 then gives liminf Under_G(K)/K > 0.

*G has a loop.* As G is outside the list it has at least three vertices. Let there be a loop at v. If v has two neighbours other than itself, they form F5 with v. Otherwise v has exactly one neighbour a, by connectedness. Since G has a third vertex and is connected, a has a neighbour b different from v and a, and b - a - v is F1.

*G has no loop and is not bipartite.* Let Z be a shortest odd cycle. If Z has length at least 7 it contains a path on six vertices, F2. If it has length 5 it is F3. If it is a triangle, then G is not the triangle itself, so G has a fourth vertex, and by connectedness some vertex outside Z is adjacent to Z. This gives F4.

*G has no loop and is bipartite.* As G is outside the list, it contains F2. QED

## 5. Remarks

1. The patterns are needed only as subgraphs, because extra edges may be given arbitrarily small constants.
2. In Theorem 1(a) the undercount comes from the loss of a constant fraction of the synthesis flux K, and not from fluctuations of size sqrt(K). It appears at the constant 1/3 because, per molecule of species i, one molecule of a and one of b must also be made. To see the loss of flux, let F_ode be the rate of inner-edge events in the rate equation, H x_i^2 for the loop and H x_i x_j for the edge ij. Add the equations with the signs of W. In the limit of Step 5 (K fixed, H -> infinity, s -> 0) this gives |I| k = sum_B x_b - sum_A x_a + sum_I x_i + 2 F_ode + o(1), and by Step 5 the three sums together are o(1). So F_ode = |I| k/2 + o(1), which is the fraction 1/(2(3+2eta)) + o(1) >= 1/10 + o(1) of K. In the chain the corresponding rate F is at most 2 Q_1 for all K >= K_1(eta,C), a bound that does not grow with K. This remark is only an explanation. The proof uses the bound on F from Step 4 and the bound (2.5) on T_ode.
3. The external script illustrates some of the steps on examples. No step of the proof uses its output. It computes the following.
   - Section 4, Theorem 3: it goes through all connected graphs with at most six vertices and all sets of loops on them (at least one edge or loop), and compares "contains one of F1-F5" with "is not in the list". It also checks the shapes and the weights W of F1-F4.
   - Sections 2 and 3: for a few small rates it solves the stationary equations on a truncated box in floating-point arithmetic, and evaluates selected inequalities there. For F1 these are the balance of W, the variance bound of Lemma 1 and some of the inequalities in Steps 2-4. For an inner edge ij it is the bound on F in Step 4. For F5 these are the balance of W behind (3.1), the inequalities (3.2) and (3.3), and the bound on P(D = 1). It does not test (3.4) as stated, nor the rate-equation bounds (2.5) and (3.5).
   - Growth: it simulates F1-F4 at three values of K with one choice of eta and C. For F5 with c_0j = infinity it solves a truncated chain for (N_b,D) at three values of K. It compares the results with a number computed from a truncated chain for D alone, in which N_b/K is replaced by a constant that solves a fixed-point equation. It also compares this number, at the rates of Section 3 with eps = 1/58, with 1/6728. That the original chain converges to this simplified model is neither proved nor tested.
   - Constants: it recomputes 25/2, 29 and 1/6728 of Section 3 exactly, and evaluates the inequality of Lemma A.4 on a finite grid in floating-point arithmetic.
4. This remark makes the description of F5 at the beginning precise. It is only an explanation, and the proof does not use it. Take the rates of Section 3 with eps < 1/29. For large K, and with H large enough and s small enough depending on K, the loop removes more molecules of the centre in the chain than in the rate equation, the reaction 0b removes fewer, and b is abundant in both. Below, o(1) refers to the limit H -> infinity, s -> 0 with K fixed.
   - *The loop.* It removes molecules of 0 at mean rate 2Kq in the chain and at rate 2K x_0^2 in the rate equation. By (3.4), q >= eps/116 - delta/29, and by Step 4, x_0 <= eps/2 + o(1). So 2K(q - x_0^2) >= (eps/58 - eps^2/2) K - 2K delta/29 - o(1). Here delta -> 0 as K -> infinity, and eps/58 - eps^2/2 > 0 because eps < 1/29. Since N_0(N_0-1) vanishes unless N_0 >= 2, the bound on q is the sense in which states with at least two molecules of the centre occur often enough.
   - *The mean of N_j.* We show m_j = E N_j <= 1/eps + o(1). Let M = max(N_j - N_0, 0), and let J be the event that N_0 >= 1 and N_j >= 1. Then P(J) <= E[N_0 N_j] <= k_j/H = o(1). Outside J one of N_0, N_j is 0, and N_j = M. There a birth of j raises M by 1 if N_0 = 0 and leaves M = 0 if N_0 >= 1. A birth of 0 lowers M by 1 if M >= 1, and a death of j lowers M. A death of 0, a removal along 0b and a loop removal need N_0 >= 1 and leave M = 0. A removal along 0j never changes N_j - N_0. A removal along another edge changes M by at most 2, so these removals contribute at most s E[T^2 (4T+4)] = o(1) to the balance of M^2. On J, the events other than removals along 0j contribute at most a polynomial in T whose coefficients depend on K but not on H. As the moments of T are bounded by those of a Poisson(K) variable and P(J) = o(1), the Cauchy-Schwarz inequality makes this contribution o(1). So the balance of M^2 gives

         0 <= E[k_j (2M+1) - k_0 (2M-1) 1{M >= 1}] + o(1) <= -2(k_0 - k_j) E M + k_0 + k_j + o(1).

     As k_0 - k_j = eps K/4 and k_0 + k_j <= K/2, E M <= 1/eps + o(1). Finally m_j <= E M + E[T ; J] = E M + o(1).
   - *The reaction 0b.* Subtract the balances of N_0 and N_j, and likewise the equations of 0 and j. Since c_0b = 1,

         k_0 - k_j = m_0 - m_j + E[N_0 N_b] + 2Kq + (a term of absolute value at most 2 sigma),
         k_0 - k_j = x_0 - x_j + x_0 x_b + 2K x_0^2 + o(1).

     Hence, as m_0 >= 0 and x_j >= 0,

         x_0 x_b - E[N_0 N_b] >= 2K(q - x_0^2) - m_j - x_0 - 2 sigma - o(1) >= (eps/58 - eps^2/2) K - o(K),

     where o(K) refers to K -> infinity, with H large enough and s small enough for each K. At eps = 1/58 the right side is K/6728 - o(K), which is positive for large K. This bound says nothing for small K, where it may be negative.
   - *The leaf b is abundant.* The balance of N_0 gives E[N_0 N_b] <= k_0, and then the balance of N_b gives E N_b >= k_b - k_0 - 2 sigma >= K/4 - rs - 2 sigma. In the rate equation x_b >= K/2 - o(1) by Step 4.
4. In Theorem 1(b) the extra flux through the loop is taken from the reaction of 0 with b. The proof does not need this, and here is the reason. Take eps = 1/58 and H and s as in the Conclusion of Section 3. The balances of N_0 and N_j, and the same difference of the rate equations, give

        x_0 x_b - E[N_0 N_b] >= 2K(q - x_0^2) - m_j - x_0 - 2 sigma - o(1).

   Here m_j = E N_j has order at most sqrt(K). Indeed, Step 4 of Section 2 applies to the loop at 0 with M = floor(N_0/2) and gives Kq <= (K/4) P(N_0 >= 1), so P(N_0 >= 1) >= 4q. Since E[N_0 N_j] <= K/H, we get P(N_j = 0) >= 4q - K/H, which stays above a positive constant because q >= eps/116 - o(1). By Lemma 1, m_j^2 P(N_j = 0) <= Var N_j <= 3K/2. With x_0 <= eps/2 + o(1) the right side is at least K(eps/58 - eps^2/2) - o(K) = K/6728 - o(K). So for all large K the rate equation overstates the flux to b by an amount of order K. For small K the term m_j can outweigh the others. The leaf b is abundant, since the balance of N_b - N_0 gives E N_b >= k_b - k_0 - 2 sigma, and k_b - k_0 is about K/4.

## Appendix. The square-root law for stars and star-loop forests

This appendix proves the two statements used in Theorem 2. Equation, lemma and section numbers carry the prefix A.

**Theorem S (one star, every K and all rates).** Let G be one star with m >= 1 leaves. For every K > 0, all k_i > 0 with sum K, and all c_0i > 0,

    E[T] - T_ode <= sqrt(K/pi) + 202.

**Theorem F (star-loop forests).** Let every component of G be a star, a single vertex with a loop (a lone loop) or an isolated vertex, with p >= 1 stars and l >= 0 lone loops. Then

    Under_G(K) <= sqrt(pK/pi) + 202 p + l            for every K > 0,
    Under_G(K) >= sqrt(pK/pi) - 4p - 2               for every K >= 30000 p.

Constants: C0 = 1/sqrt(2 pi) = 0.39894..., b = sqrt(2 pi)/4 = 1/(4 C0) = 0.62665... . Write y_+ = max(y,0).

**Idea.** For a star with centre 0, a weighted difference D = N_0 - sum theta_i N_i, with weights chosen from the rate-equation steady state, has a drift that depends on the leaves only through D and M = sum theta_i N_i. This removes the number of leaves from the problem. One explicit test function g(D) then bounds E N_0 - x uniformly in all rates.

### A0. Preliminaries

**Moments.** Pair removal and dilution only decrease T, and T increases by 1 at rate K. So T is dominated by the immigration-death process with immigration rate K, whose stationary law is Poisson(K), and all moments of T are finite. Let L be the generator. In a stationary run on [0,t], T is at most T(0) plus the number of births, so its supremum has all moments. Hence for every g of polynomial growth, g(N_t) - int_0^t Lg(N_s) ds is a martingale and

    E[Lg(N)] = 0.                                                     (A.0)

**Mills ratio.** For t >= 0 let R(t) = e^{t^2/2} int_t^oo e^{-u^2/2} du = int_0^oo e^{-tu-u^2/2} du and h = 1/R. With Z standard normal, h(t) = E[Z | Z>t], so h > t. Also E[Z^2 | Z>t] = 1 + th. Then:

- (M1) Var(Z | Z>t) = 1 + th - h^2 > 0, so 0 < h(h-t) < 1. Multiplying by R^2 gives 0 < 1 - tR <= R^2.
- (M2) R' = tR - 1, so h' = h(h-t) < 1. Since h(0) = sqrt(2/pi), 1/R(t) <= t + sqrt(2/pi).
- (M3) E[(Z-t)^2 | Z>t] = 1 + t^2 - th > 0, so R(t) >= t/(1+t^2), and t(1-tR) <= t/(1+t^2) <= 1/2.
- (M4) 0 < R''(t) = int u^2 e^{-tu-u^2/2} du <= R''(0) = sqrt(pi/2).

### A1. One star: reduction to the centre

Let the centre be 0, with synthesis rate k := k_0, and let the leaves be i = 1..m with rates k_i and constants c_i := c_0i > 0. Write x := x_0, so

    k = x(1 + sum c_i x_i),    k_i = x_i(1 + c_i x).

**Lemma A.1.** E[T] - T_ode = 2(E[N_0] - x).

*Proof.* S = N_0 - sum N_i is unchanged by pair removal, so LS = k - sum k_i - S and E S = k - sum k_i by (A.0). The rate equations give x - sum x_i = k - sum k_i as well. So E N_0 - x = sum(E N_i - x_i). QED

Put

    theta_i = c_i x/(1 + c_i x) in (0,1),   M = sum theta_i N_i >= 0,   D = N_0 - M.

Since c_i x x_i = theta_i k_i,

    k - x = sum theta_i k_i <= K - k,   hence   2k <= K + x.          (A.1)

**Lemma A.2 (closed drift).** The drift of D is -F, where F = D - x + N_0 M/x.

*Proof.* A pair removal with leaf i changes D by -(1-theta_i), and (1-theta_i)c_i = theta_i/x. So the drift is k - sum theta_i k_i - N_0 + M - sum (theta_i/x) N_0 N_i = x - D - N_0 M/x. QED

**Lemma A.3 (jump sizes).** All jumps of D have size at most 1, and the sum over transitions of rate times (jump)^2 is at most 2k + N_0 + M + N_0 M/x.

*Proof.* The sum is k + sum theta_i^2 k_i + N_0 + sum theta_i^2 N_i + sum (1-theta_i)^2 c_i N_0 N_i. Here k + sum theta_i^2 k_i <= k + (k-x) <= 2k by (A.1), theta_i^2 <= theta_i, and (1-theta_i)^2 c_i <= theta_i/x. QED

### A2. The test function

Let xi = x/sqrt(k) and s = D/sqrt(k). Let g be a function of D with g' = phi, phi(D) = f(s), where f is the following continuous nondecreasing function. In all cases f(0) = 1/2.

- **Mills branch**: f(s) = C0 R(|s|) for s <= 0 and f(s) = 1 - C0 R(s) for s >= 0.
- **Case 1**, 0 < xi <= C0: Mills branch for all s.
- **Case 2**, C0 < xi <= b: f = b/(2b+|s|) for s <= 0; Mills branch for s >= 0.
- **Case 3**, b < xi < 4b: f = xi/(2xi+|s|) for s <= 0; f = min(1, 1/2 + 0.3 s) for s >= 0.
- **Case 4**, xi >= 4b = sqrt(2 pi): f = xi/(2xi - s) for s <= xi; f = 1 for s >= xi.

So 0 < f <= 1, f is Lipschitz and piecewise C^1, and g has at most linear growth. Derivatives below are one-sided at the kinks.

Define, for phi in (0,1] and w = phi|D|/x,

    Psi(D,phi) = D_+ - phi D - x(1-phi) + (x/(4 phi)) (1-w)_+^2 .

**Lemma A.4 (main scalar inequality).** For all D,

    k phi'(D) + Psi(D,phi(D)) <= B,   where B = C0 sqrt(k) in Cases 1-3 and B = k/x in Case 4.

In Case 4, B = k/x <= C0 sqrt(k).

*Proof.* Divide by sqrt(k). With w = f|s|/xi the claim is f' + P <= C0 (Cases 1-3) or f' + P <= 1/xi (Case 4), where

    P = s_+ - f s - xi(1-f) + (xi/(4f))(1-w)_+^2.

Put u = 2f - 1. Since 4f(1-f) = 1-u^2, expansion gives, **when w <= 1**,

    P = xi (w-u)^2/(4f)  for s >= 0,     P = xi (w+u)^2/(4f)  for s <= 0.      (A.2)

When w >= 1, P = (1-f)(s-xi) for s >= 0 and P = f|s| - xi(1-f) for s <= 0.

*Mills branch.* By R' = tR - 1, f' = C0 - s_+ + s f, and 0 < f' = C0(1-|s|R(|s|)) <= C0. So

    f' + P = C0 + xi[ (1-w)_+^2/(4f) - (1-f) ],

and it is enough that (1-w)_+^2 <= 4f(1-f) = 1-u^2. This is clear if w >= 1, so let w < 1.

 - s >= 0 and xi <= b. Here 0 <= u < 1 and u <= 2 C0 s since f' <= C0. As f >= 1/2, w >= s/(2 xi) >= s/(2b) = 2 C0 s >= u >= u^2. Since w(2-w) >= w, u^2 <= w(2-w), i.e. (1-w)^2 <= 1-u^2.
 - s = -t <= 0 and xi <= C0. Here w = C0 t R/xi >= tR. By (M2), 1-w <= 1-tR <= sqrt(2/pi) R = 2f. Since 2f <= 1, (1-w)^2 <= 4f^2 <= 4f(1-f).

This proves Case 1, and Case 2 for s >= 0.

*Case 2, s = -t <= 0.* Write t = 2b tau and rho = b/xi, so rho >= 1. Then f = 1/(2(1+tau)), |u| = tau/(1+tau), w = rho|u|, and f' = b/(2b+t)^2 = C0/(1+tau)^2. So

    C0 - f' = C0 tau(2+tau)/(1+tau)^2 >= C0 tau/(1+tau).

If w <= 1, then (rho-1)tau <= 1 and (A.2) gives P = xi(rho-1)^2 tau^2/(2(1+tau)) <= xi(rho-1) tau/(2(1+tau)) = ((b-xi)/2) tau/(1+tau).
If w >= 1, then f t = b tau/(1+tau) and 1-f = (1+2tau)/(2(1+tau)) >= tau/(1+tau), so P <= (b-xi) tau/(1+tau).
Both are at most C0 tau/(1+tau), because b - xi <= b - C0 < 0.228 < C0.

*Case 3, s = -t <= 0.* Here w = t/(2xi+t) = |u| < 1, so P = 0 by (A.2), and f' <= 1/(4 xi) < 1/(4b) = C0.

*Case 3, s >= 5/3.* Here f = 1, f' = 0 to the right of 5/3, w = s/xi. If s >= xi then P = 0. If s < xi then P = (xi-s)^2/(4 xi) <= (4b-5/3)^2/(4*5/3) < 0.106 < C0.

*Case 3, 0 <= s <= 5/3.* Here f = 1/2 + 0.3 s, u = 0.6 s, f' = 0.3. We need P <= C0 - 0.3 = 0.09894... .

 - If w >= 1 (fs >= xi): P = 0.3(5/3-s)(s-xi). If s <= xi this is <= 0. Otherwise it is at most 0.3((5/3-xi)/2)^2 <= 0.3((5/3-b)/2)^2 < 0.0812.
 - If w <= 1: P = s^2 (f-0.6 xi)^2/(4 f xi). For fixed s, (f-0.6xi)^2/xi = f^2/xi - 1.2 f + 0.36 xi is convex in xi, so P is at most its largest value at the ends of the range max(b, fs) <= xi <= 4b.
   - xi = fs: P = s(1-0.6s)^2/4 <= 5/81 < 0.062 on [0,5/3], with maximum at s = 5/9.
   - xi = 4b: P = s^2(2.4b-1/2-0.3s)^2/(16 b f) <= s^2(1.00398-0.3s)^2/(16 b f), because 2.4b - 1/2 = 1.003976... < 1.00398 and 2.4b - 1/2 - 0.3s >= 2.4b - 1 > 0 on [0,5/3]. The product s(1.00398-0.3s) increases on [0,5/3]. For s <= 0.8 use f >= 1/2: P <= 0.3736/5.01 < 0.075. For 0.8 <= s <= 5/3 use f >= 0.74: P <= 0.7056/7.41 < 0.0953.
   - xi = b, which occurs only if fs <= b. The function fs = s/2 + 0.3s^2 is increasing on [0,5/3] and exceeds 0.6267 > b at s = 0.8351, so fs <= b implies s < 0.8351. (Equality fs = b holds at s = (sqrt(25+120b)-5)/6 = 0.83498... .) Here 0 < f - 0.6b <= 0.1241 + 0.3s, so P <= (0.8351)^2 (0.3747)^2/(4*0.5*0.6266) < 0.0783.

 All are below 0.0989.

*Case 4.* For s <= 0, w = |u| <= 1 as in Case 3 and P = 0. For 0 <= s <= xi, u = s/(2xi-s) = w <= 1 and P = 0. For s >= xi, f = 1 and w >= 1, so P = 0. Finally f' = xi/(2xi-s)^2 <= 1/xi for s <= xi, and f' = 0 beyond. The bound 1/xi <= C0 is xi >= sqrt(2 pi). QED

**Lemma A.5 (side conditions).** Let omega = sqrt(2 pi/k) in Cases 1-3 and omega = 1/x in Case 4. Then

    phi' <= omega phi^2,    omega x <= 2 pi,    omega <= sqrt(2 pi/k),    |D| phi' <= 1.

*Proof.* In Cases 1-3, x <= sqrt(2 pi k) gives omega x <= 2 pi. In Case 4, x >= sqrt(2 pi k).

First inequality, in scaled form f' <= sqrt(2 pi) f^2 for Cases 1-3:

 - Mills, s <= 0: f' = C0(1-tR) <= C0 R^2 = f^2/C0 by (M1).
 - Mills, s >= 0: f' <= C0 < sqrt(2 pi)/4 <= sqrt(2 pi) f^2.
 - f = a/(2a+t) with a >= b: f' = f^2/a <= f^2/b.
 - Linear part: 0.3 < sqrt(2 pi)/4.

In Case 4, f' = f^2/xi or 0, which is phi' <= phi^2/x.

Last inequality, |s| f' <= 1: the Mills branch gives at most C0/2 by (M3); f = a/(2a+t) gives at/(2a+t)^2 <= 1/8; the linear part gives at most 0.5; Case 4 with 0 <= s <= xi gives s xi/(2xi-s)^2 <= 1. QED

### A3. The uniform bound on the centre

**Proposition A.6.** If k >= 32 pi then E[N_0] - x <= B + 33.

*Proof.* Let phi^(D) be the essential supremum of phi' over [D-1,D+1]. For |Delta| <= 1, g(D+Delta) - g(D) <= phi(D) Delta + Delta^2 phi^(D)/2. By Lemmas A.2 and A.3,

    Lg <= -phi F + (phi^/2)(2k + N_0 + M + N_0 M/x).                   (A.3)

Let mu = min(N_0,M) >= 0. Then N_0 = D_+ + mu, N_0 + M = |D| + 2mu, N_0 M = mu(mu+|D|).

*Size of phi^.* Since k >= 32 pi, omega <= 1/4. By Lemma A.5, 1/phi decreases at rate at most omega, and 1/phi >= 1, so phi(D+1) <= phi(D)/(1-omega) <= (4/3)phi(D). Hence phi^ <= (16/9) omega phi^2 <= 2 omega phi^2. Also phi^|D| <= sup phi'(D')(|D'|+1) <= 1 + omega <= 5/4.

Insert these into (A.3), using F = D - x + N_0 M/x:

    Lg + N_0 - x <= k phi^ + 5/8 + D_+ - phi D - x(1-phi)
                    + mu(1 + 2 omega phi^2) - phi(1-omega phi) mu(mu+|D|)/x.      (A.4)

*Maximum over mu >= 0.* Put 1+eps = (1+2 omega phi^2)/(1-omega phi). Then eps <= 3 omega phi/(3/4) = 4 omega phi <= 1. The maximum of the last two terms is

    (x(1-omega phi)/(4 phi)) (1+eps-w)_+^2 <= (x/(4phi)) [ (1-w)_+^2 + 2 eps + eps^2 ].

Since 2eps + eps^2 <= 3eps <= 12 omega phi, the extra contribution is at most 3 omega x <= 6 pi. So

    Lg + N_0 - x <= k phi^(D) + Psi(D,phi(D)) + 5/8 + 6 pi.            (A.5)

*From phi^ to phi'.* D -> Psi(D,phi(D)) is Lipschitz. It equals D_+ - phi D - x(1-phi) + max over mu >= 0 of [mu - phi mu(mu+|D|)/x], with maximizer mu* = x(1-w)_+/(2phi). So its derivative is, almost everywhere,

    1_{D>0} - phi - D phi' + x phi' - phi' mu*(mu*+|D|)/x - phi sgn(D) mu*/x.

The terms are bounded as follows: |1_{D>0} - phi| <= 1; |D phi'| <= 1; x phi' <= omega x <= 2 pi; phi' mu*^2/x <= omega x/4; phi mu*/x <= 1/2; and phi' mu*|D|/x <= omega x/2, by the following two cases. If w >= 1, then mu* = 0 and this term is 0. If w < 1, then mu* <= x/(2phi) and phi|D| = wx < x, so phi' mu*|D|/x <= omega phi|D|/2 <= omega x/2. The Lipschitz constant is therefore at most 5/2 + 2 pi + (3/4) 2 pi = 5/2 + 7 pi/2. For |D'-D| <= 1, Lemma A.4 at D' gives k phi'(D') + Psi(D,phi(D)) <= B + 5/2 + 7 pi/2. Taking the supremum over D' in (A.5),

    Lg + N_0 - x <= B + 5/8 + 6 pi + 5/2 + 7 pi/2 < B + 33

at every state. Take expectations and use (A.0). QED

### A4. Proof of Theorem S

If k < 32 pi: E N_0 <= k, since the centre has birth rate k and death rate at least N_0. By Lemma A.1, E[T] - T_ode <= 2k < 64 pi < 202.

If k >= 32 pi, we show B <= sqrt(K/(4 pi)) + 1.

 - x <= 4 sqrt(K). By (A.1), 2k <= K + 4 sqrt(K) <= (sqrt(K)+2)^2. By Lemma A.4, B <= C0 sqrt(k) = sqrt(2k/(4 pi)) <= sqrt(K/(4 pi)) + 2/sqrt(4 pi), and 2/sqrt(4 pi) < 1.
 - x > 4 sqrt(K). Then x > sqrt(2 pi k), so Case 4 applies and B = k/x < K/(4 sqrt(K)) = sqrt(K)/4 < sqrt(K/(4 pi)).

By Lemma A.1 and Proposition A.6, E[T] - T_ode <= 2( sqrt(K/(4 pi)) + 34 ) = sqrt(K/pi) + 68. QED

### A5. Proof of Theorem F, upper bound

Distinct components evolve independently, and E[T] - T_ode is the sum of the component contributions. Let K_1,...,K_p be the total synthesis rates of the stars, so sum K_j <= K.

- *Isolated vertex.* E N = k = x; contribution 0.
- *Lone loop* with constant c and rate k. Put mu = E N. By (A.0), mu + 2c E[N(N-1)] = k = x + 2c x^2. As E N^2 >= mu^2, mu + 2c mu^2 - 2c mu <= x + 2c x^2, i.e. (mu-x)(1+2c(mu+x)) <= 2c mu. So mu - x <= 1.
- *Stars.* Theorem S and Cauchy-Schwarz: sum_j ( sqrt(K_j/pi) + 202 ) <= sqrt(pK/pi) + 202p.

Adding, Under_G(K) <= sqrt(pK/pi) + 202p + l.

### A6. Proof of Theorem F, lower bound

**One balanced star.** Let its total rate be K_j = 2k with k >= 10^4. Give the centre rate k, each leaf rate k/m, and set every c_i = k. Then x = sum x_i and x + k x^2 = k, so x <= 1 and T_ode = 2x <= 2.

Let S = N_0 - sum N_i. It moves by +1 and by -1 at rate k each through births, by -1 at rate N_0 and by +1 at rate T - N_0 through dilution, and not at all through pair removal. Let f be the Mills branch and y = 2f - 1. By f' = C0 - s_+ + s f,

    y'(s) - s y(s) = sqrt(2/pi) - |s|,

with 0 < y' <= 2C0. By (M4), |y''| <= 2 C0 sqrt(pi/2) = 1 for s != 0, so y' is 1-Lipschitz. Let H'(S) = y(S/sqrt(k)). Then |H''| <= 2C0/sqrt(k), and H'' is (1/k)-Lipschitz. Taylor expansion of the births (error at most k * 1/(3k)) and of the dilutions (error at most T C0/sqrt(k)) gives

    LH = k H'' - S H' + err = sqrt(2k/pi) - |S| + err,   |err| <= 1/3 + C0 T/sqrt(k).

By (A.0), E|S| >= sqrt(2k/pi) - 1/3 - C0 E[T]/sqrt(k). Theorem S gives E[T] <= sqrt(2k/pi) + 204, so the last term is at most C0(0.798 + 2.04) < 1.14. Since T >= |S|,

    E[T] - T_ode >= sqrt(K_j/pi) - 1/3 - 1.14 - 2 >= sqrt(K_j/pi) - 4.

**The forest.** Let K >= 30000p. If there are components other than stars, give their vertices positive rates with sum 1 and arbitrary positive loop constants. Isolated vertices contribute 0, and the loops together contribute at least -(sum of their x) >= -1. Give each star total rate K_j = (K-1)/p, or K/p if there are only stars. Then K_j >= 20000, so the one-star bound applies. Since sqrt(p/pi)(sqrt(K) - sqrt(K-1)) <= sqrt(p/(pi K)) < 1,

    Under_G(K) >= sqrt(p(K-1)/pi) - 4p - 1 >= sqrt(pK/pi) - 4p - 2.

Dividing both bounds by sqrt(K) gives lim Under_G(K)/sqrt(K) = sqrt(p/pi). QED
