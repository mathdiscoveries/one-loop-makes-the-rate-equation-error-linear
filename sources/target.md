# Self-annihilation and long reaction chains make the rate-equation undercount linear in total synthesis

## Setting

A cell contains d >= 1 molecular species 1,...,d. Data: synthesis rates k_i > 0 with K = k_1 + ... + k_d, and symmetric pair-removal constants c_ij = c_ji >= 0. The state n = (n_1,...,n_d) is a vector of nonnegative integers, and N is the continuous-time Markov chain with transitions

- n -> n + e_i at rate k_i,
- n -> n - e_i at rate n_i,
- n -> n - e_i - e_j at rate c_ij n_i n_j, for i < j,
- n -> n - 2e_i at rate c_ii n_i (n_i - 1).

It has a unique stationary law; E is expectation under it, and T = N_1 + ... + N_d. The rate equation has a unique steady state x with all x_i > 0:

    k_i = x_i (1 + sum_j a_ij x_j),   a_ij = c_ij (i != j),   a_ii = 2 c_ii,

and T_ode = x_1 + ... + x_d.

Let G be a finite graph on {1,...,d} with at least one edge; loops are allowed, multiple edges are not. Rates are *supported exactly on G* if c_ij > 0 when ij is an edge (a loop at i when i = j) and c_ij = 0 otherwise. For K > 0 define

    Under_G(K) = sup ( E[T] - T_ode ),

the supremum being over all k_i > 0 with k_1 + ... + k_d = K and all rates supported exactly on G. Always Under_G(K) <= K, because E[T] <= K.

A *star* with m >= 1 leaves is a loopless graph consisting of a centre joined to m leaves and no other edges. A graph H is *contained* in G if H is isomorphic to a subgraph of G, not necessarily induced: G may have further edges and loops on the vertices of H.

## The five patterns

- **F1**: the path b - a - i on three vertices with a loop at the end vertex i.
- **F2**: the path on six vertices.
- **F3**: the cycle on five vertices.
- **F4**: a triangle with one pendant edge (four vertices, four edges).
- **F5**: the path b - 0 - j on three vertices with a loop at the middle vertex 0.

## Results claimed

**Theorem 1 (linear undercount).** Let G be a finite graph.

(a) If G contains F1, F2, F3 or F4, then liminf_{K -> infinity} Under_G(K)/K >= 1/3.

(b) If G contains F5, then liminf_{K -> infinity} Under_G(K)/K >= 1/6728.

In both cases Under_G(K) is of exact order K.

**Theorem 2 (one loop changes the order of growth).** Let S be a star with m >= 2 leaves, and let S' be S with one loop added, at any vertex. Then

    | Under_S(K) - sqrt(K/pi) | <= 202   for every K >= 30000,

while

    liminf_{K -> infinity} Under_{S'}(K)/K >= 1/6728,

and this last bound improves to 1/3 if the loop is at a leaf.

**Theorem 3 (which connected graphs can have a sublinear undercount).** Let G be a connected finite graph with at least one edge, and suppose Under_G(K)/K does not stay bounded away from 0 as K -> infinity. Then G is one of the following:

1. a graph with at most two vertices;
2. the triangle without loops;
3. a loopless bipartite graph that contains no path on six vertices.

In particular every connected graph that has a loop and at least three vertices has an undercount of exact order K.

Theorem 3 is a necessary condition. It is not claimed that every graph in the list has a sublinear undercount. Stars, which belong to class 1 or 3, do, by the first bound of Theorem 2 (which holds for m = 1 as well).

The constants 1/3 and 1/6728 are lower bounds and are not claimed to be optimal.
