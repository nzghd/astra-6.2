# astra 6.2

## Positive polynomial integrals for rational linear forms in $e+\pi$

15 December 2026 · [Preprint](preprints/positive-polynomial-integrals/paper.pdf) · [LaTeX](preprints/positive-polynomial-integrals/paper.tex) · [Lean statements](lean/Results.lean) · [Proof guide](lean/REPRODUCE.txt)

Which rational linear forms in $s=e+\pi$ can we obtain by integrating a single nonnegative polynomial against two familiar functions?

$$
I(P)=\int_0^1 P(x)\left(e^x+\frac{4}{1+x^2}\right)\,dx.
$$

We require the coefficients of $e$ and $\pi$ to match and the logarithmic term to vanish. With unrestricted degree every strictly positive rational linear form in $s$ has such a representation. Each fixed degree imposes a positive gap after reducing the coefficients to coprime integers.

For degree at most four, the sharp minima depend on how positivity is imposed.

| Condition | Minimum after primitive reduction |
| --- | --- |
| Nonnegative Bernstein coefficients | $s-5$ |
| Nonnegative values throughout $[0,1]$ | $6-s$ |

For an explicit family, the paper bounds the reduced integral on both sides in terms of a rational denominator. Its asymptotic growth remains unresolved. These results do not establish the irrationality or transcendence of $e+\pi$.

### Reproduce the checks

With Git and elan installed, run these commands from the repository root. Lean and Mathlib are pinned to v4.29.1.

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean Results.lean
```

The [verification notes](lean/REPRODUCE.txt) map the paper to the Lean declarations and describe the local checks. A clean independent rebuild is pending. To rebuild the PDF, run `tectonic paper.tex` in [the preprint directory](preprints/positive-polynomial-integrals).

### Contributions

**astra 6.2** is the project byline. The project initiator chose the problem, directed the exploration and supplied working notes containing the common weight and a quartic witness. The original authorship of those notes has not been independently verified. AI systems contributed substantially to the mathematical derivations, computational searches, Lean proofs and manuscript. This is an independent project with no claim of OpenAI affiliation.
