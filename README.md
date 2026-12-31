# Closed-Disk Phase Diagram for 3-Color Cyclic CA Transients

This Lean 4 library accompanies the [paper by Tyler B. Hughes](https://mathdiscoveries.org/results/closed-disk-phase-diagram-for-3-color-cyclic-ca). For a ring of size at least three, each site advances modulo three exactly when a nearest neighbor has its next color. All sites update together. The transient is the number of updates before the first periodic configuration.

## Classification

Let the sites be i.i.d. at each size n, with probabilities p₀, p₁ and p₂ that can vary arbitrarily with n. Write λ = n p₀ p₁ p₂. For each color a, with indices modulo three, put uₐ = n pₐ² pₐ₊₁ when pₐ₊₁ ≤ 1/2 and uₐ = 0 otherwise. The complex coordinate has radius 1/(1+λ) and angle 2π times the sum of uₐ/(1+uₐ).

The laws of twice the transient divided by n converge weakly if and only if these coordinates converge. The limit is the law assigned to the limiting point by a homeomorphism from the closed disk onto the attainable limits. See `three_color_cyclic_ca_closed_disk_classification` and `subsequence_classification` in DiskTheorem.

* At a nonzero disk point of radius r and angle 2πt with 0 ≤ t < 1, the limit is the Poisson step-and-spike law with winding rate 1/r − 1 and spike rate t/(1−t). At the center it is the law of the largest fragment of the independent beta construction. See `disk_identifiability`.
* Every point is realized by the explicit probability triples in `complete_realization`. Convergence to the central law is equivalent to λ tending to infinity by `infinite_winding_iff`. Within the step-and-spike family, divergence of the winding rate suffices for convergence to the central law for any sequence of spike rates by `center_limit`.

## Further results

* For every initial coloring, orient the integer lift to have nonnegative winding. The transient equals the largest gap between consecutive weak records divided by two, rounded down. The same formula holds for the longest first return following a down-step, with zero for an empty collection. In particular twice the transient is at most the ring size. See `deterministic_transient`.
* Cyclic relabeling of any probability triple preserves the disk coordinate at every size at least three. See `rotation_invariance`.
* At each fixed nonnegative winding rate, the step-and-spike laws converge weakly to the spike-free law both as the spike rate decreases to zero and as it tends to infinity. See `spike_limits`.
* With i.i.d. colors and arbitrary size-dependent probabilities, twice the transient divided by the ring size converges in law to zero exactly when the intensity tends to zero and the complex phase tends to one. If the intensity tends to zero, divergence of the smallest expected color count suffices. See `zero_winding_iff`.
* For i.i.d. colors with arbitrary size-dependent probabilities and a positive finite rate a, convergence of twice the transient divided by n in law to the spike-free law of rate a is equivalent to convergence of the intensity to a and divergence of the minimum expected count. See `spike_free_iff`.
* For c > 0, put mass c/n on one rare color and the remaining mass on color zero for n ≥ max(3, ⌈c⌉). With independent initial colors, twice the transient divided by n converges in law to zero for rare color two and to the distinct Poisson maximum-gap law with rate c for rare color one. See `chiral_pair`.
* The modified Bessel series of order one converges at every real argument. For every nonnegative rate the quotient in the atom formula is continuous on the closed unit interval and equals the rate at one. See `bessel_extension`.
* For all finite nonnegative winding and spike rates, the step-and-spike law has a positive atom at zero. Its only other possible atom is at one, with positive mass exactly when the spike rate is positive. `finite_atoms` gives both masses and continuity of the distribution function on (0,1).
* For finite nonnegative rates a and b, let P denote the step-and-spike law. The ratio P((1−ε,1))/ε tends to a exp(−2a) I₁(2a) + (2a+b) P({1}) as ε decreases to zero. See `left_density`. This gives uniqueness of the two rates in `finite_parameters`, and `disk_injective` separates all disk points.
* At zero winding rate and any nonnegative spike rate b, the distribution of the maximum gap has the finite inclusion–exclusion formula on (0,1) and upper tail b exp(−bx) on [1/2,1). See `boundary_distribution`.
* For the largest fragment of the independent Beta(1/2, j/2) stick construction, with j starting at one, the law is atomless, gives full mass to (0,1), has continuous distribution function and has upper tail (2/π)√((1−x)/x) for 1/2 ≤ x ≤ 1. See `infinite_distribution`.

See [the proof map](lean-proof.md) for the discrete proof at diverging intensity and [the dependency summary](BARRIERS.md) for the role of each regime.

## Files

Lean and Mathlib are pinned to v4.35.0. The root library imports the proofs and the named tests in `Sanity.lean` and `HelperTests.lean`. The implementation entry point is `Solution.lean`. The specification `Challenge.lean` uses placeholders. The list in `comparator.json` includes all 17 main statements. The axiom queries in `Verify.lean` cover each declaration explicitly listed there.

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Licensed under Apache 2.0.

## Prior Work and Antecedents

- **Jim Pitman and Marc Yor** (1997), *"The two-parameter Poisson-Dirichlet distribution derived from a stable subordinator"* (`https://doi.org/10.1214/aop/1024404422`) — The construction of lawLInfty uses the stick lengths at parameters (1/2, 0). Taking their supremum makes sorting unnecessary.
- **Kenji Handa**, *"The two-parameter Poisson–Dirichlet point process"* (`https://doi.org/10.3150/08-BEJ180`) — All of infinite_distribution is a specialization at parameters (1/2, 0): full mass on (0,1), absence of atoms, a continuous distribution function and the upper tail on [1/2, 1]. The Lean proof obtains the tail from moments of the fragments and polynomial approximation. Also arXiv:0705.3496.
- **W. L. Stevens** (1939), *"Solution to a geometrical problem in probability"* (`https://doi.org/10.1111/j.1469-1809.1939.tb02216.x`) — Lean independently proves the fixed-count circle coverage formula in conditional_coverage (FixedCoverage.lean) and mixes it over Poisson counts for boundary_distribution; Stevens (1939) was compared from bibliographic records only.
- **Andrew F. Siegel and Lars Holst** (1982), *"Covering the circle with random arcs of random sizes"* (`https://doi.org/10.2307/3213488`) — Background on circle covering with random arcs extending Stevens's fixed equal-arc formula, compared from its abstract only.
- **B. M. Brown**, *"Martingale Central Limit Theorems"* (`https://doi.org/10.1214/aoms/1177693494`) — An earlier written proof uses the martingale invariance principle toward infinite_winding_iff. Lean replaces this step by counting sign words in high_forward.
- **Patrick Billingsley**, *"Convergence of Probability Measures"* (`https://doi.org/10.1002/9780470316962`) — An earlier written proof also cites this martingale invariance principle toward infinite_winding_iff. Lean replaces this step by counting sign words in high_forward.
- **Claude Godrèche, Satya N. Majumdar, and Gregory Schehr**, *"The longest excursion of stochastic processes in nonequilibrium systems"* (`arXiv:0903.3414`).
- **Benjamin Hellouin de Menibus and Mathieu Sablik**, *"Entry times in automata with simple defect dynamics"* (`arXiv:1208.2757`).
- **Claude Godrèche, Satya N. Majumdar, and Gregory Schehr**, *"Universal statistics of longest lasting records of random walks and Lévy flights"* (`arXiv:1403.6187`).
- **Claude Godrèche, Satya N. Majumdar, and Gregory Schehr**, *"Record statistics for random walk bridges"* (`arXiv:1505.06053`).
- **Réka Szabó and Bálint Vető**, *"Ages of records in random walks"* (`arXiv:1510.01152`).
- **Benjamin Hellouin de Menibus and Mathieu Sablik**, *"Self-organisation in cellular automata with coalescent particles: qualitative and quantitative approaches"* (`arXiv:1602.06093`).
- **Janko Gravner, Hanbaek Lyu, and David Sivakoff**, *"Limiting behavior of 3-color excitable media on arbitrary graphs"* (`arXiv:1610.07320`).
- **Claude Godrèche**, *"Longest interval between zeros of the tied-down random walk, the Brownian bridge and related renewal processes"* (`arXiv:1611.01434`).
- **Ander Aguirre, Hanbaek Lyu, and David Sivakoff**, *"Phase transition in one-dimensional excitable media with variable interaction range"* (`arXiv:1701.00319`).
- **Hanbaek Lyu and David Sivakoff**, *"Persistence of sums of correlated increments and clustering in cellular automata"* (`arXiv:1706.08117`).
- **Benjamin Hellouin de Menibus and Yvan Le Borgne**, *"Asymptotic behaviour of the one-dimensional "rock-paper-scissors" cyclic cellular automaton"* (`arXiv:1903.12622`).
- **Aryaman Jha, Kurt Wiesenfeld, and Jorge Laval**, *"Equilibrium-like statistical mechanics in space-time for a deterministic traffic model far from equilibrium"* (`arXiv:2602.08991`).
- **Ofer Biham, Gilad Hertzberg Rabinovich, and Eytan Katzav**, *"First-passage processes in a deterministic one-dimensional cellular automaton model of traffic flow"* (`arXiv:2605.19023`).
- **Francisco J. Muñoz and Juan Carlos Nuño**, *"Symmetry-resolved periods in a cyclic-dominance automaton: separating intrinsic from lattice-induced periodicity"* (`arXiv:2610.37990`).
- **E. Levine, G. Ziv, L. Gray, and D. Mukamel**, *"Traffic jams and ordering far from thermal equilibrium"* (`arXiv:cond-mat/0402071`).
- **L. Frachebourg, P. L. Krapivsky, and E. Ben-Naim**, *"Spatial organization in cyclic Lotka-Volterra systems"* (`arXiv:cond-mat/9606069`).
- **M. J. E. Richardson**, *"Exact Solution of Two-Species Ballistic Annihilation with General Pair-Reaction Probability"* (`arXiv:cond-mat/9705042`).
- **Philippe Chassaing and Guy Louchard**, *"Phase transition for parking blocks, Brownian excursion and coalescence"* (`arXiv:math/0501060`).
- **Vladimir Belitsky and Pablo A. Ferrari**, *"Invariant Measures and Convergence for Cellular Automaton 184 and Related Processes"* (`arXiv:math/9811103`).
- **Michael Blank**, *"Dynamics of traffic jams: order and chaos"* (`arXiv:nlin/0101051`).
- **Richard Durrett and David Griffeath**, *"Asymptotic Behavior of Excitable Cellular Automata"* (`arXiv:patt-sol/9303002`).
- **Robert Fisch, Janko Gravner, and David Griffeath**, *"Threshold-Range Scaling of Excitable Cellular Automata"* (`arXiv:patt-sol/9304001`).
- **Martín Matamala and Eric Goles**, *"Cyclic automata networks on finite graphs"* (`doi:10.1007/3-540-59175-3_105`).
- **Martín Matamala and Eric Goles**, *"Dynamic behavior of cyclic automata networks"* (`doi:10.1016/s0166-218x(97)84104-2`).
- **Aryaman Jha, Kurt Wiesenfeld, Garyoung Lee, and Jorge Laval**, *"Simple traffic model as a space-time clustering phenomenon"* (`doi:10.1103/gx56-gmz9`) — Background on traffic relaxation. The preprint arXiv:2501.08417 was titled *Evidence of Non-Equilibrium Critical Phenomena in a Simple Model of Traffic*.
- **Robert Fisch**, *"Clustering in the One-Dimensional Three-Color Cyclic Cellular Automaton"* (`doi:10.1214/aop/1176989705`).
- **Andreas Lindell and Lars Holst**, *"Distributions of the Longest Excursions in a Tied Down Simple Random Walk and in a Brownian Bridge"* (`doi:10.1239/jap/1197908824`).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
