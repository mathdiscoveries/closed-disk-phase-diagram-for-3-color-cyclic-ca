# Proof dependencies

All 17 statements have proofs in the library. There are no external mathematical hypotheses or registered open problems.

## Diverging intensity

An earlier written proof (`sources/proof.md`) passes through a martingale functional central limit theorem and a Brownian record functional. Lean uses a discrete argument. Section 4 of the paper uses the same discrete sign-word argument as Lean and needs no Brownian limit. For i.i.d. colors with arbitrary size-dependent probabilities and diverging intensity, the number of nonzero height changes between successive visits to color zero grows in probability. The signs are uniform conditional on the set of active sites. A comparison of weak and strict record gaps transfers a counting estimate for binary words to the scaled transient.

The estimate uses weighted lists of Dyck words. Counting large nested excursions gives lower bounds on open-set probabilities. Iterative deletion of a block with weight proportional to its length introduces the independent beta factors. This proves the required limit without assuming a path invariance principle. The intermediate Brownian statements are not separately formalized.

## Finite intensity and identification

For sizes tending to infinity, convergence of the disk coordinate to a nonzero point gives the corresponding step-and-spike limit. The argument uses probabilities of separated marked triples, with a binary comparison in the zero-intensity regime. Endpoint masses and the left density at one identify the finite rates. Explicit realizing sequences and a diagonal argument give continuity even at the disk center.

See [the proof map](lean-proof.md) for the correspondence with the earlier written proof, whose numbering it follows, and Table 1 of the paper for the correspondence between the paper's 17 statements and the Lean declarations.
