# Planar Schrödinger scaling

This project proves existence, uniqueness, uniform convergence as the inverse temperature goes to infinity, and the large-deviation bounds for the planar squared-cost scaling equations. The results are in the namespace `Selection`.

## Read these declarations first

* `Balanced.lean` defines `quadCost` and `slack`. Two continuous coordinates are used on each compact metric space. They need not be injective.
* `Existence.lean` defines `Solves`. The pointwise equations prescribe both marginals of the density exp(−b(c−f−g)) relative to the product. The first potential vanishes at a fixed point.
* `Planar.lean` defines `ZeroLimit`. Its `planarTheorem` proves existence and uniqueness for every real b > 0 and convergence in both uniform norms. It assumes full-support Borel probability measures on the two parameter spaces.
* `LDP.lean` defines `massOn`, `UpperRate` and `LowerRate`. The theorem `planarLDP` proves the exponential upper bounds on Borel sets and lower bounds on open sets. Both bounds use the continuous limiting slack.

## Replay

The build uses Lean 4.30.0 and Mathlib at commit `c5ea00351c28e24afc9f0f84379aa41082b1188f`. With Lean and Lake installed, run the following commands in this directory. The first two may need network access and substantial space for Mathlib.

```text
lake update
lake exe cache get
lake build
lake env lean LDP.lean
lake env leanchecker -v --fresh LDP
```

The last command sends the declarations of the terminal module and its imports through Lean's kernel again. It can take several minutes. This uses the same Lean kernel. It is not an independent proof assistant.

## What was checked

The source files here were copied into a clean directory, compiled in the order shown in `replay.txt` with the pinned compiler and a local build of the pinned dependencies, and checked by `leanchecker -v --fresh LDP` with exit code zero in `kernel.txt`. The Lake configuration was parsed separately. The actual build used the compiler directly with the dependencies on LEAN_PATH, so it did not test a new network download through Lake.

The axiom reports for the main declarations contain only `propext`, `Classical.choice`, and `Quot.sound`. No local mathematical axiom, `sorry`, or unproved step is used. The result is conditional on the ordinary formal foundations of Lean and the correspondence of the formal statement with the intended mathematics.

## Structure of the proof

1. `Square` proves the null-image result for quadratically continuous data on planar subsets. A fully occupied square grid gives short chains. A missing cell lowers the maximum possible image length.
2. `Balanced` uses that estimate to prove uniqueness of a pair of balanced slacks on a common contact relation.
3. `Gibbs`, `Contact`, and `Joint` derive feasibility, simultaneous contacts and cut balance from the marginal equations.
4. `Ascoli` and `Convergence` prove compactness and sequential convergence.
5. `Scaling` and `Existence` prove the finite-temperature statements by minimizing the displacement of two consecutive one-sided normalizations.
6. `Planar` and `LDP` give the full real-parameter statements.

## Scope

The formal result concerns the scaling equations and the integrals of their density. The short argument identifying this density as the relative-entropy minimizer is in the accompanying paper. That argument, the examples of failure of convergence, the extension to general mixed Hessians, and the other manuscripts are outside this formalization.
