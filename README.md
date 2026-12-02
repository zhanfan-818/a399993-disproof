# Infinitely Many Counterexamples to the OEIS A399993 Conjecture

**Author:** Shi Hanghang (Zhuhai, China)  
**Target Problem:** OEIS [A399993](https://oeis.org/A399993) (*Least middle term of an arithmetic progression of three squares that each have exactly $6n-3$ divisors*)  
**Zenodo Preprint / DOI:** [10.5281/zenodo.24751971](https://doi.org/10.5281/zenodo.24751971) (Concept DOI: [10.5281/zenodo.24751970](https://doi.org/10.5281/zenodo.24751970))

---

## Overview

This repository contains the manuscript (`main.tex`, `main.pdf`), a standalone Python exhaustive verification script (`verify_a399993.py`), and a Lean 4 / Mathlib formal verification suite (`lean/`) disproving the conjecture in **OEIS [A399993](https://oeis.org/A399993)** (Sajid Hussain, created December 1, 2026).

### Main Results

1. **Theorem 1 (Infinite Family of Counterexamples):**  
   Using the primitive base triple $(7, 17, 23)$ instead of $(7, 13, 17)$ frees the prime $13$ to serve as a multiplier factor with exponent $1$. For every prime $p \ge 7$, setting $k = (p - 1)/2 \ge 3$ and $n(p) = (81p + 1)/2$, we prove that
   $$a(n(p)) \le \bigl(36465 \cdot 2^k\bigr)^2 < \bigl(38610 \cdot 2^k\bigr)^2 \le 169\,m_0(n(p))^2,$$
   where $m_0(n)$ denotes the least positive integer coprime to $7 \cdot 13 \cdot 17$ with $\tau(m_0(n)^2) = 2n - 1$. In particular, the conjecture fails for infinitely many $n \ge 1$.

2. **Corollary 1 (Concrete Counterexample at $n = 284$):**  
   Setting $p = 7$ ($n = 284$, $2n - 1 = 567$, $6n - 3 = 1701$) gives $m_0(284) = 2^4 \cdot 3^3 \cdot 5 \cdot 11 = 23760$ and conjectured value $169\,m_0(284)^2 = 308880^2 = 95{,}406{,}854{,}400$. However, the triple $(120120^2, 291720^2, 394680^2) = (7, 17, 23)^2 \cdot 17160^2$ has $1701$ divisors per term, yielding
   $$a(284) \le 291720^2 = 85{,}100{,}558{,}400 < 95{,}406{,}854{,}400 = 169\,m_0(284)^2.$$

3. **Proposition 1 (Computational Exactness & Minimality for $1 \le n \le 284$):**  
   Exhaustive Gaussian-integer enumeration of all three-term arithmetic progressions of squares $x^2 + z^2 = 2y^2$ with middle root $y < 13\,m_0(n)$ across $1 \le n \le 284$ confirms that $n = 284$ is the exact smallest counterexample and that $a(284) = 291720^2$ uniquely.

---

## Repository Contents

- [`main.pdf`](main.pdf) — Compiled manuscript (7 pages).
- [`main.tex`](main.tex) — Self-contained `amsart` $\LaTeX$ source.
- [`verify_a399993.py`](verify_a399993.py) — Standalone standard-library Python script verifying $n = 284$ exactness, minimality across $1 \le n \le 284$, and small instances of the infinite prime family $p \ge 7$.
- [`lean/A399993.lean`](lean/A399993.lean) — Lean 4 / Mathlib formalization proving `conjM_lower_bound_family`, `a399993_conjM_284`, `a399993_counterexample_284`, `a399993_counterexample_family`, `a399993_conjecture_false`, and `a399993_infinitely_many_counterexamples`.
- [`lean/lakefile.toml`](lean/lakefile.toml), [`lean/lean-toolchain`](lean/lean-toolchain), [`lean/lake-manifest.json`](lean/lake-manifest.json) — Lean `v4.37.0-rc1` + Mathlib project manifest pinned to the verified commit.
- [`SUBMISSION_METADATA.md`](SUBMISSION_METADATA.md) — Publication metadata and drafted OEIS update text.

---

## Usage

### Run Lean 4 formal verification

```bash
cd lean
lake exe cache get
lake build
```

All five top-level theorems in [`lean/A399993.lean`](lean/A399993.lean) compile under Lean `v4.37.0-rc1` + Mathlib with `0` `sorry`s, and `#print axioms` reports only the three standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`). Exact equality $a(284) = 291720^2$ and absence of counterexamples for $1 \le n \le 283$ are verified by exhaustive Gaussian-integer search in Python rather than inside Lean 4, as they are not required to refute the conjecture.

### Run computational verification

```bash
python verify_a399993.py
```

### Compile the manuscript

```bash
pdflatex main.tex
pdflatex main.tex
```

---

## Disclosure of AI Assistance

Generative AI tools (Gemini / Antigravity) were used to assist in counterexample discovery, Python computational verification, Lean 4 formalization, and $\LaTeX$ drafting. The author reviewed, verified, and takes full responsibility for all mathematical arguments, calculations, formalizations, and references in this manuscript.

## License

The manuscript (`main.tex`, `main.pdf`) is distributed under the [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) license.
