# Search log

> This package omits the external scripts described here.

Claim: One self-annihilation loop turns a square-root rate-equation undercount into a linear one
Role: novelty.
Written with the external script (the literature-search skill).

## Budget

Read 2026-12-26T01:55:44Z (the external script -b, exit 0):

```
scholar provider: serper (requested: auto)
caps: SERPER_HOUR_STOP=200 SERPER_DAY_STOP=1500 SERPER_POD_MONTH_CAP=250 SERPER_CREDIT_CAP=52400 SCHOLAR_HOUR_STOP=45 SCHOLAR_MONTH_FLOOR=6 POD_SCHOLAR_MONTH_CAP=40 CORE_MINUTE_CAP=8 CORE_DAY_CAP=950
scholar searches this month, this search: 2
scholar searches this month, all pods: 1423
core requests in the last minute: 4; today (UTC): 164
reservations with no outcome: 1 in flight, 0 abandoned (both counted toward the caps)
serper key: present (ok)
serper credits logged: 1496; cap: 52400; cap remaining: 50904
serper searches in the last hour: 0 (stop 200)
serper searches in the last 24 hours: 1500 (stop 1500)
serper searches this month, this search: 2 (cap 250)
```

Not recorded: 544 lines on the local ledger and on other searches' usage.

## Restatements

- **A (queueing theory: multiclass matching queues with abandonment).** Species i = customer class i; k_i = Poisson arrival rate; unit dilution = every waiting customer reneges at rate 1; c_ij n_i n_j = matching rate of a pair on the compatibility graph G, a loop at i meaning that class i matches with itself at rate c_ii n_i(n_i-1). E[T] = stationary mean number waiting; T_ode = the equilibrium of the fluid model k_i = x_i(1 + sum_j a_ij x_j), a_ii = 2c_ii. Claim: over all arrival splits with total K and all matching rates supported exactly on G, sup(E[T]-T_ode) is sqrt(K/pi)+O(1) for a loopless star with >= 2 leaves and is Theta(K) once a loop is added, and is Theta(K) for every connected G with a loop and >= 3 vertices. Reneging rate normalized to 1; K -> infinity after the supremum over rates. Search lead: gap between the fluid approximation and the stationary mean, uniformly in the matching rates.
- **B (Markov population processes: density-dependent chains and mean-field error).** N is a d-type immigration-death process with pairwise catastrophes (pair annihilation), generator with quadratic rates; x is the unique zero of the drift field. Claim: the bias E[T]-T_ode, maximised over immigration vectors on the simplex sum k_i = K and over nonnegative quadratic coefficients with a prescribed zero pattern G, has order sqrt(K) for G a star and order K for G connected with a loop and >= 3 vertices. The classical fixed-rate scaling (c_ij = c/K) of Kurtz type gives o(K) bias; here coefficients are unrestricted, so that theorem does not apply. Search lead (uncertain translation): uniform-in-parameters mean-field / rate-equation error bounds, interchange of limits.

- **Search record for A.** Google Scholar was refused by the shared daily cap, so A was searched on OpenAlex: `matching queue abandonment general compatibility graph self-matching fluid approximation stationary mean queue length`, `general stochastic matching model multigraphs self-loops reneging`, `double-ended queue with reneging stationary distribution`. Outcome: C5-C9, C18, C19; none bounds the fluid error uniformly in the matching rates.
- **Search record for B.** CORE ran `density dependent Markov population process mean-field stationary bias uniform in parameters pair annihilation` (no relevant record on the first page); OpenAlex ran `mean-field approximation error stationary distribution density dependent population process Stein method`. Outcome: C22 and C23, whose O(1/M) error concerns one fixed mean-field model as M grows; it is not uniform over unbounded rate constants, so it neither gives nor contradicts the linear undercount.

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-26T01:59:20Z | arxiv |  |  | all:"rate equations" AND all:annihilation AND all:"master equation" AND all:"small systems" | 0 | 0 | records/20261226T015920Z-arxiv-all-rate-equations-and-all-annihilation.json |
| 2026-12-26T01:59:27Z | arxiv |  |  | abs:"rate equations" AND abs:"reaction networks" AND abs:fluctuations AND abs:validity | 0 | 0 | records/20261226T015927Z-arxiv-abs-rate-equations-and-abs-reaction-netw.json |
| 2026-12-26T01:59:39Z | arxiv |  |  | abs:"matching queues" AND abs:reneging | 1 | 1 | records/20261226T015939Z-arxiv-abs-matching-queues-and-abs-reneging.json |
| 2026-12-26T01:59:46Z | arxiv |  |  | abs:"mean-field" AND abs:"stationary" AND abs:"chemical reaction networks" AND abs:"deterministic" AND abs:discrepancy | 0 | 0 | records/20261226T015946Z-arxiv-abs-mean-field-and-abs-stationary-and-ab.json |
| 2026-12-26T01:59:52Z | hexagon |  |  | stochastic versus deterministic mean pair annihilation reaction network growing cell dilution | 0 | 0 | records/20261226T015952Z-hexagon-stochastic-versus-deterministic-mean-pai.json |
| 2026-12-26T01:59:56Z | hexagon |  |  | rate equation error stationary mean self-annihilation dimerization | 0 | 0 | records/20261226T015956Z-hexagon-rate-equation-error-stationary-mean-self.json |
| 2026-12-26T02:00:06Z | datacite |  |  | Grima AND ("rate equations" OR "linear noise approximation") | 23 | 10 | records/20261226T020006Z-datacite-grima-and-rate-equations-or-linear-noise.json |
| 2026-12-26T02:00:24Z | datacite |  |  | Biham AND ("rate equations" OR "master equation") | 30 | 10 | records/20261226T020024Z-datacite-biham-and-rate-equations-or-master-equat.json |
| 2026-12-26T02:00:37Z | oeis |  |  | 6728 | 10+ | 10 | records/20261226T020037Z-oeis-6728.json |
| 2026-12-26T02:00:39Z | oeis |  |  | pair annihilation | 10+ | 10 | records/20261226T020039Z-oeis-pair-annihilation.json |
| 2026-12-26T02:00:49Z | zbmath |  |  | rate equations master equation annihilation dimerization mean stationary |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-26T02:00:53Z | epmc |  |  | heterodimerization degradation stochastic mean versus deterministic rate equation small RNA titration | 10 | 10 | records/20261226T020053Z-epmc-heterodimerization-degradation-stochasti.json |
| 2026-12-26T02:00:56Z | core |  | novelty | density dependent Markov population process mean-field stationary bias uniform in parameters pair annihilation | 147463498 | 10 | records/20261226T020056Z-core-density-dependent-markov-population-proc.json |
| 2026-12-26T02:04:17Z | openalex |  |  | matching queue abandonment general compatibility graph self-matching fluid approximation stationary mean queue length | 13 | 10 | records/20261226T020417Z-openalex-matching-queue-abandonment-general-compa.json |
| 2026-12-26T02:04:19Z | arxiv |  |  | abs:"dynamic matching" AND abs:abandonment AND abs:"mean-field" AND abs:stationary |  | 0 | error: export.arxiv.org stopped until 2026-12-26T02:14:47Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-26T02:04:20Z | epmc |  |  | "Validity of rate equation results for reaction rates in reaction networks with fluctuations" | 1 | 1 | records/20261226T020420Z-epmc-validity-of-rate-equation-results-for-re.json |
| 2026-12-26T02:04:22Z | openalex |  |  | double-ended queue with reneging stationary distribution | 188 | 10 | records/20261226T020422Z-openalex-double-ended-queue-with-reneging-station.json |
| 2026-12-26T02:04:23Z | arxiv |  |  | abs:"rate equations" AND abs:dimerization AND abs:stochastic AND abs:"copy numbers" |  | 0 | error: export.arxiv.org stopped until 2026-12-26T02:14:47Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-26T02:04:24Z | openalex |  |  | small RNA multiple mRNA targets stochastic model titration mean fluctuations | 829 | 10 | records/20261226T020424Z-openalex-small-rna-multiple-mrna-targets-stochast.json |
| 2026-12-26T02:04:26Z | arxiv |  |  | all:"mean-field" AND abs:"steady-state" AND abs:Stein AND abs:"approximation error" AND abs:"population" |  | 0 | error: export.arxiv.org stopped until 2026-12-26T02:14:47Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-26T02:04:27Z | openalex |  |  | hub species self-annihilation star reaction network stochastic mean rate equation | 61 | 10 | records/20261226T020427Z-openalex-hub-species-self-annihilation-star-react.json |
| 2026-12-26T02:04:29Z | arxiv |  |  | abs:"stochastic" AND abs:"deterministic" AND abs:"growing cells" AND abs:binding AND abs:accuracy |  | 0 | error: export.arxiv.org stopped until 2026-12-26T02:14:47Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-26T02:04:30Z | openalex |  |  | validity of rate equations reaction networks grain surface hydrogen oxygen master equation comparison | 3055 | 10 | records/20261226T020430Z-openalex-validity-of-rate-equations-reaction-netw.json |
| 2026-12-26T02:04:31Z | arxiv |  |  | abs:"complex-forming" OR (abs:"binding" AND abs:"dilution" AND abs:"chemical master equation" AND abs:"rate equations") |  | 0 | error: export.arxiv.org stopped until 2026-12-26T02:14:47Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-26T02:04:33Z | zbmath |  |  | double-ended queue reneging |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-26T02:05:04Z | openalex |  |  | stochastic mean versus deterministic steady state bimolecular reaction network error bound uniform in rate constants | 378 | 10 | records/20261226T020504Z-openalex-stochastic-mean-versus-deterministic-ste.json |
| 2026-12-26T02:05:06Z | arxiv |  |  | abs:"two-species annihilation" AND abs:"stationary" AND abs:"zero-dimensional" |  | 0 | error: export.arxiv.org stopped until 2026-12-26T02:14:47Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-26T02:05:07Z | hexagon |  |  | annihilation reaction network | 1 | 1 | records/20261226T020507Z-hexagon-annihilation-reaction-network.json |
| 2026-12-26T02:05:08Z | datacite |  |  | Lederhendler AND ("rate equation" OR "reaction networks") | 2 | 2 | records/20261226T020508Z-datacite-lederhendler-and-rate-equation-or-reacti.json |
| 2026-12-26T02:06:59Z | openalex |  |  | H, O, CO system grain-surface master equation | 63296 | 10 | records/20261226T020659Z-openalex-h-o-co-system-grain-surface-master-equat.json |
| 2026-12-26T02:07:02Z | openalex |  |  | general stochastic matching model multigraphs self-loops reneging | 7 | 7 | records/20261226T020702Z-openalex-general-stochastic-matching-model-multig.json |
| 2026-12-26T02:07:03Z | openalex |  |  | mean-field approximation error stationary distribution density dependent population process Stein method | 5051 | 10 | records/20261226T020703Z-openalex-mean-field-approximation-error-stationar.json |
| 2026-12-26T02:07:05Z | epmc |  |  | star network annihilation reaction deterministic approximation stochastic mean | 20 | 10 | records/20261226T020705Z-epmc-star-network-annihilation-reaction-deter.json |
| 2026-12-26T02:10:48Z | arxiv |  |  | abs:"growing cells" AND abs:stochastic AND abs:"rate equations" |  | 0 | error: export.arxiv.org stopped until 2026-12-26T02:14:47Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-26T02:11:52Z | zbmath |  |  | double-ended queue reneging | 2 | 2 | records/20261226T021152Z-zbmath-double-ended-queue-reneging.json |
| 2026-12-26T02:12:09Z | zbmath |  |  | rate equations master equation annihilation dimerization |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-26T02:12:18Z | zbmath |  |  | stochastic matching model reneging self-loops |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-26T02:12:20Z | arxiv |  |  | abs:"growing cells" AND abs:stochastic AND abs:"rate equations" |  | 0 | error: export.arxiv.org stopped until 2026-12-26T02:14:47Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-26T02:12:21Z | arxiv |  |  | abs:"rate equations" AND abs:dimerization AND abs:stochastic |  | 0 | error: export.arxiv.org stopped until 2026-12-26T02:14:47Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-26T02:12:22Z | arxiv |  |  | abs:matching AND abs:abandonment AND abs:"mean-field" AND abs:stationary |  | 0 | error: export.arxiv.org stopped until 2026-12-26T02:14:47Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-26T02:12:24Z | arxiv |  |  | abs:annihilation AND abs:"master equation" AND abs:"rate equations" |  | 0 | error: export.arxiv.org stopped until 2026-12-26T02:14:47Z: HTTP 429 stating no period: 664 s; nothing sent |
| 2026-12-26T02:14:51Z | arxiv |  |  | abs:"growing cells" AND abs:stochastic AND abs:"rate equations" | 0 | 0 | records/20261226T021451Z-arxiv-abs-growing-cells-and-abs-stochastic-and.json |
| 2026-12-26T02:15:03Z | arxiv |  |  | abs:"rate equations" AND abs:dimerization AND abs:stochastic | 2 | 2 | records/20261226T021503Z-arxiv-abs-rate-equations-and-abs-dimerization.json |
| 2026-12-26T02:15:29Z | arxiv |  |  | abs:matching AND abs:abandonment AND abs:"mean-field" AND abs:stationary | 0 | 0 | records/20261226T021529Z-arxiv-abs-matching-and-abs-abandonment-and-abs.json |
| 2026-12-26T02:15:48Z | arxiv |  |  | abs:annihilation AND abs:"master equation" AND abs:"rate equations" | 2 | 2 | records/20261226T021548Z-arxiv-abs-annihilation-and-abs-master-equation.json |

## arXiv (web search fallback)

| time_utc | query | returned | outcome |
|---|---|---|---|
| 2026-12-26T02:05Z | domain:arxiv.org matching model compatibility graph with self-loops multigraph reneging stationary number of waiting items fluid limit not uniform in matching rate | 10 | 10 results |
| 2026-12-26T02:09Z | domain:arxiv.org stochastic versus deterministic mean copy number binding growing cells pair annihilation dilution rate equations accuracy bound | 10 | 10 results |
| 2026-12-26T02:09Z | domain:arxiv.org two-species annihilation A+B→0 A+A→0 zero-dimensional input stationary mean exceeds mean-field linear in input rate | 10 | 10 results |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | openalex | doi:10.1103/PhysRevE.78.041105 | Validity of rate equation results for reaction rates in reaction networks with fluctuations (doi:10.1103/PhysRevE.78.041105) | relative | We show that the rate equations fail to accurately reproduce the reaction rates when the system size is reduced below these scales. Surprisingly, the rate equations are found to be applicable in a wider range than expected. [original abstract, read at https://api.openaire.eu/search/publications?doi=10.1103%2FPhysRevE.78.041105&format=json] |
| C2 | openalex | doi:10.1063/1.3454685 | An effective rate equation approach to reaction kinetics in small volumes: Theory and application to biochemical reactions in nonequilibrium steady-state conditions, 2010, doi:10.1063/1.3454685 | relative | We show that these differences depend sensitively on the Fano factors and on the inherent structure and topology of the chemical network. [original abstract, read at https://api.openaire.eu/search/publications?doi=10.1063%2F1.3454685&format=json] |
| C3 | arxiv | arXiv:1102.3991 | Regulation by small RNAs via coupled degradation: mean-field and variational approaches, arXiv:1102.3991 | relative | p. 2: 'The figures indicate that both quantities converge towards the MF predictions in the limit ns, nm >> 1' - one mRNA-sRNA pair, numerical, no loops, no bound in total synthesis. |
| C4 | arxiv | arXiv:cond-mat/0208550 | Exact Results for Hydrogen Recombination on Dust Grain Surfaces, arXiv:cond-mat/0208550 | relative | Sec. III.B: 'the solution of the master equation can be expressed in terms of Bessel functions' (Eqs. 34-35) - exact law for a single self-annihilating species only. |
| C5 | arxiv | arXiv:2102.02710 | Matching Impatient and Heterogeneous Demand and Supply, arXiv:2102.02710 | relative | Abstract: 'The fluid model invariant states approximate the steady-state mean queue-lengths in the stochastic system' - on fluid scale, bipartite graph, matching policies with prescribed matching rates. |
| C6 | arxiv | arXiv:2005.10728 | Matching Queues with Reneging: a Product Form Solution, arXiv:2005.10728 | relative | Theorem 2: 'The steady state probabilities for the two sided N-system with reneging are given by' an explicit product form - one loopless four-class graph, FCFS matching, no fluid comparison. |
| C7 | arxiv | arXiv:1607.01744 | Diffusion Approximations for Double-ended Queues with Reneging in Heavy Traffic, arXiv:1607.01744 | relative | Theorem 4.3: 'Then Q has a unique stationary distribution with density function given by' C0 exp{...}; for Poisson arrivals and exponential patience with c=0 this is a centred Gaussian. Two classes, one edge, no loop. |
| C8 | arxiv | arXiv:2609.15532 | Stability in stochastic hypergraph matching III: general reneging, https://core.ac.uk/works/456248930 | relative | Theorem 6.1: 'Condition (1) is necessary and sufficient for the stability of (G, mu, R).' - stability only, no stationary mean and no fluid error. |
| C9 | web | https://par.nsf.gov/servlets/purl/10515883 | A fluid approximation for a matching model with general reneging distributions, https://par.nsf.gov/servlets/purl/10515883 | relative | Theorem 4 (interchange of limits): the fluid-scaled stationary state converges in distribution to the invariant state, 'which justifies regarding invariant states as first order approximations to stationary distributions' - under a fixed matching policy whose scaled matching process converges, bipartite graph. |
| C10 | arxiv | arXiv:0910.2278 | Multi-species stochastic models: small RNA regulation of gene expression, arXiv:0910.2278 | relative | p. 8: 'This mean-field threshold-like solution [6, 7] is, in fact, a crude lower bound for the stochastic average Eq. (19)' - two species with bursts in the infinite pairing limit; no rate in total synthesis. |
| C11 | epmc | doi:10.1016/j.bpj.2018.04.044 | Stochastic Modeling of Gene Regulation by Noncoding Small RNAs in the Strong Interaction Limit, 2018, doi:10.1016/j.bpj.2018.04.044 | relative | Eq. (8) and text (PMC6129477): 'the steady-state probability generating function G ( z 1 , z 2 ) in the limiting case of γ → ∞ can be written explicitly' - one mRNA-sRNA pair, no self-reaction. |
| C12 | openalex | doi:10.1103/physreve.85.061915 | Stochastic modeling of regulation of gene expression by multiple small RNAs, doi:10.1103/physreve.85.061915 | relative | p. 2 (author version arXiv:1101.5861v2): 'fluctuations in their concentration can be ignored; correspondingly the rates αi are taken to be constant' - linear mRNA switching model without a fluctuating annihilation partner. |
| C13 | arxiv | arXiv:1210.2336 | Modeling competing endogenous RNAs networks, arXiv:1210.2336 | relative | p. 2: 'a shrewd use of the moment generating function approach plus a simple Gaussian approximation are enough to obtain analytical expressions for noise' - approximation on bipartite networks, no error theorem, no loops. |
| C14 | arxiv | arXiv:1106.4891 | How accurate are the non-linear chemical Fokker-Planck and chemical Langevin equations?, arXiv:1106.4891 | relative | Sec. I: average concentration of monomers for dimerization is 'φ + (8Ω)−1' to order 1/Ω - large-volume expansion at fixed concentrations and rates, compares CFPE with CME. |
| C15 | web | arXiv:0910.3365 | Stochastic Analysis of Dimerization Systems | relative | Abstract: 'the rate equations apply only when these copy numbers are large.' Homo- and hetero-dimer (one or two species) moment equations; no network with three species, no worst-case bound. |
| C16 | web | arXiv:astro-ph/0306545 | On the master equation approach to diffusive grain-surface chemistry: the H, O, CO system | relative | Abstract: surface abundances 'can differ considerably from those obtained with standard rate equations' - numerical tables for physical parameter values; no theorem and no scaling in total accretion. |
| C17 | web | arXiv:1107.4963 | Stochastic theory of large-scale enzyme-reaction networks: Finite copy number corrections to rate equation models | relative | Abstract: 'We prove that the predictions of the rate equations will always underestimate the actual steady-state substrate concentrations for an enzyme-reaction network confined in a small volume.' - enzyme catalysis networks, leading finite-volume correction, not pair removal. |
| C18 | openalex | arXiv:2011.05169 | A general stochastic matching model on multigraphs | relative | Abstract: extends the model 'to matching models on multigraphs, that is, graphs with self-loops' - stability and FCFM stationary law, no reneging and no fluid error. |
| C19 | openalex | arXiv:2202.09341 | Perfect sampling of stochastic matching models with reneging | relative | Abstract: 'a class of models for which the steady state distribution of the system is in general unknown in closed form' - simulation algorithm. |
| C20 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/demaine-cs0106019-edge-blocking/TARGET.md | demaine cs0106019 edge blocking (refuter repository entry) | irrelevant | Title line: 'Exact Complexity of Edge Blocking on General Directed Graphs' - complexity of a token game. |
| C21 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/fg87-annihilation-cyclic/TARGET.md | fg87 annihilation cyclic (refuter repository entry) | irrelevant | Title field: 'Exact complexity of impartial Annihilation, Hit, and Remove on cyclic and acyclic directed graphs' - a combinatorial game named Annihilation, not a reaction network. |
| C22 | openalex | doi:10.1145/2896377.2901463 | On the Approximation Error of Mean-Field Models | relative | the mean square difference between the stationary distribution of the stochastic system with size M and the equilibrium point of the corresponding mean-field system is O(1/M) [abstract as indexed at https://api.openalex.org/works/W2414210137] |
| C23 | web | arXiv:1510.00761 | On the Rate of Convergence of Mean-Field Models: Stein's Method Meets the Perturbation Theory | relative | More importantly, this approach quantifies the rate of convergence, which reveals the approximation error of using mean-field models for approximating finite-size systems. [original abstract, read at https://arxiv.org/abs/1510.00761; rate O(1/M) for the Mth chain of one family with a fixed mean-field model] |
| C24 | arxiv | arXiv:1009.3085 | Approximation scheme based on effective interactions for stochastic gene regulation | irrelevant | We apply the approximation scheme to self-regulating systems with monomer or dimer interactions, and a two-gene system with an exclusive switch. [abstract; gene switches, no pair removal and no error bound] |

## Unavailable

- scholar: the external script exit 3 at 2026-12-26T02:00:55Z: "refused: cap SERPER_DAY_STOP: 1500 Serper searches in the last 24 hours (stop at 1500)"
- scholar: the external script exit 3 at 2026-12-26T02:01:05Z: "refused: cap SERPER_DAY_STOP: 1500 Serper searches in the last 24 hours (stop at 1500)"

## Not searched

- Google Scholar: both keyed queries were refused by the shared daily cap; OpenAlex and CORE were used instead.
- arXiv API: a cooldown of about 11 minutes blocked part of the second batch. Four reworded queries ran successfully after it ended; the other blocked phrasings were not repeated, and domain-worded web searches are logged as the fallback.
- zbMATH Open: only `double-ended queue reneging` succeeded; the rate-equation queries returned HTTP 502, so reviews on that topic were not searched.
- Publisher full texts of doi:10.1103/PhysRevE.78.041105 (link.aps.org returned HTTP 403) and doi:10.1063/1.3454685 (not attempted at the publisher); only the original abstracts were read, through OpenAIRE.
- core.ac.uk/works/456248930 returned HTTP 403; the same work was read as arXiv:2609.15532.
- doi:10.1103/physreve.85.061915 was read in the authors' arXiv version 1101.5861v2, not in the journal version.
- MathSciNet, printed monographs on stochastic chemical kinetics, and unindexed theses or seminar notes were not searched.
<!-- every source not reached: books in print, paywalled sources, sites that refused -->
