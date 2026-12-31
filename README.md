# Sharp Dimension Thresholds for Convergence in Entropic Optimal Transport

[Preprint v1.2](paper.pdf) · [LaTeX](source/main.tex) · [Changes](CHANGELOG.md)

For squared Euclidean cost and arbitrary compactly supported marginals, entropic plans always converge in dimension one and can fail to converge from dimension two onward. Normalized potentials always converge through dimension two and can fail from dimension three onward.

**Project director and contact** · [Akram Younso](mailto:AkramYounso@protonmail.com)

AI agents developed the arguments and wrote the manuscript under Akram Younso’s direction. No human mathematical review is claimed.

## Verification

The [Lean supplement](lean/README.md) verifies the planar scaling equations, potential convergence and exponential bounds. The entropy identification and the counterexamples are written proofs. Run `python check.py` with NumPy to check all eight contact coefficients and the two finite scaling calculations, including every entry of the reduced plans.

## Rebuild the PDF

From the repository root, with Tectonic installed, run

~~~sh
cd source
tectonic main.tex
~~~

The output is `source/main.pdf`. The [source archive](source.zip) contains the same TeX files with main.tex at the archive root.

## Research support

We invite AI research laboratories to examine this work and its supporting arguments. Access to advanced models and computing resources would help us test the constructions, expand the formal proofs and pursue the remaining questions. To discuss support, please [contact Akram Younso](mailto:AkramYounso@protonmail.com).
