# Submission Metadata & Publication Plan

**Author**: Shi Hanghang (Zhuhai, China) — no institutional affiliation listed.  
**Manuscript**: `main.tex` / `main.pdf`

---

## Step 1 (GitHub Repository)

- **Suggested repository**: `https://github.com/zhanfan-818/a399993-disproof`
- **Contents**: `main.tex`, `main.pdf`, `verify_a399993.py`, `lean/`, `README.md`, `SUBMISSION_METADATA.md`, `.gitignore`

---

## Step 2 (Primary Preprint): Zenodo (`https://zenodo.org/uploads/new`)

- **Upload type**: `Publication` -> `Preprint`
- **Title**: `Infinitely Many Counterexamples to the OEIS A399993 Conjecture`
- **Creators**:
  - Family name: `Shi`
  - Given names: `Hanghang`
  - Affiliation: *(leave blank)*
- **Publication date**: `2026-12-02`
- **Description / Abstract**:
  > For $n \ge 1$, OEIS A399993 defines $a(n)$ as the least positive integer $y^2$ forming the middle term of a strictly increasing three-term arithmetic progression of squares $x^2 < y^2 < z^2$ ($x^2 + z^2 = 2y^2$) such that $\tau(x^2) = \tau(y^2) = \tau(z^2) = 6n - 3$, where $\tau$ is the divisor-counting function. The OEIS entry conjectures that $a(n) = 169\,m_0(n)^2$ for all $n \ge 1$, where $m_0(n)$ is the least positive integer coprime to $7 \cdot 13 \cdot 17$ with $\tau(m_0(n)^2) = 2n - 1$.
  >
  > We disprove this conjecture and construct an explicit infinite family of counterexamples. Using the alternative base triple $(7, 17, 23)$ instead of $(7, 13, 17)$ frees the prime $13$ as an available multiplier factor. For every prime $p \ge 7$, setting $k = (p - 1)/2$ and $n(p) = (81p + 1)/2$, we prove that $a(n(p)) \le (36465 \cdot 2^k)^2 < (38610 \cdot 2^k)^2 \le 169\,m_0(n(p))^2$. At $p = 7$, this yields the smallest counterexample $n = 284$, where $m_0(284) = 23760$ gives conjectured value $308880^2 = 95{,}406{,}854{,}400$, whereas the triple $(120120^2, 291720^2, 394680^2)$ yields $a(284) = 291720^2 = 85{,}100{,}558{,}400$. The infinite counterexample theorem, the exact value $m_0(284) = 23760$, and the refutation at $n = 284$ are formally verified in Lean 4 / Mathlib with zero `sorry`s and only standard axioms, alongside exhaustive Python verification for $1 \le n \le 284$.
  >
  > Disclosure of AI Assistance: Generative AI tools (Gemini / Antigravity) were used to assist in counterexample discovery, Python computational verification, Lean 4 formalization, and LaTeX drafting. The author reviewed, verified, and takes full responsibility for all mathematical arguments, calculations, formalizations, and references in this manuscript.
- **Keywords**: `OEIS A399993`, `OEIS A016017`, `arithmetic progression of squares`, `divisor function`, `counterexample`, `Lean 4`
- **License**: `Creative Commons Attribution 4.0 International (CC BY 4.0)`
- **Related identifiers**:
  - `https://oeis.org/A399993` (`isSupplementTo` / `cites`)
  - `https://github.com/zhanfan-818/a399993-disproof` (`isDerivedFrom` / `isSupplementedBy`)

---

## Step 3 (OEIS Record Update): OEIS A399993 (`https://oeis.org/A399993`)

Once the Zenodo DOI is obtained, submit a comment/edit on OEIS A399993:

- **COMMENTS** update (below the conjecture):
  > The conjecture is false for infinitely many $n$, with smallest counterexample $n = 284$ ($2n - 1 = 567$, $6n - 3 = 1701$): here $m_0(284) = 2^4 \cdot 3^3 \cdot 5 \cdot 11 = 23760$ gives $(13 \cdot 23760)^2 = 308880^2$, whereas $(7, 17, 23) \cdot (2^3 \cdot 3 \cdot 5 \cdot 11 \cdot 13) = (120120, 291720, 394680)$ gives $a(284) = 291720^2 < 308880^2$. More generally, for every prime $p \ge 7$, at $n(p) = (81p + 1)/2$ and $k = (p - 1)/2$, the triple $(7, 17, 23) \cdot (2^k \cdot 3 \cdot 5 \cdot 11 \cdot 13)$ gives $a(n(p)) \le (36465 \cdot 2^k)^2 < (38610 \cdot 2^k)^2 \le 169\,m_0(n(p))^2$. - _Shi Hanghang_, Dec 02 2026
- **LINKS** addition:
  > Shi Hanghang, <a href="https://doi.org/10.5281/zenodo.24751971">Infinitely Many Counterexamples to the OEIS A399993 Conjecture</a>, Zenodo preprint and Lean 4 formalization (2026).

---

## Step 4 (`lefttosolve.com` Status Note)

As of `2026-12-02`, `https://lefttosolve.com/api/problems/oeis-a399993` returns HTTP `404` (entry A399993 was created on OEIS on `2026-12-01` and has not yet been ingested into `lefttosolve.com`), so there is no board or `open-math-agents` statement file to claim or PR at this time.
