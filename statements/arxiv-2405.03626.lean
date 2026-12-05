import Mathlib

/-!
# Problems and results on determinants involving Legendre symbols

Source: https://arxiv.org/abs/2405.03626 (Zhi-Wei Sun), abstract, Theorem 1.1 (i) and
Theorem 1.2 (i), equation (1.11).

Abstract of the source (excerpt): In this paper we investigate determinants whose entries are
linear combinations of Legendre symbols. We deduce some new results in this direction; [...]
We also pose many conjectures for further research. [...]

Results of the source formalized here, for an odd prime `p` and the Legendre symbol `(·/p)`:
* Theorem 1.1 (i): for `m, n ∈ ℤ` with `n ≥ m + 3` and complex numbers `a, b, c, d`,
  `det [a + b (j/p) + c (k/p) + d (jk/p)]_{m ≤ j, k ≤ n} = 0`;
* Theorem 1.2 (i), equation (1.11) (the first part of the central result of the source): for
  `a_i, b_i ∈ ℤ`, `c_i ∈ ℂ` (`i = 1, ..., m`) and each `n ∈ {1, ..., p - 1}`,
  `det [∑_i c_i ((a_i j + b_i k)/p) + (jk/p) x]_{0 ≤ j, k ≤ n}
    = det [∑_i c_i ((a_i j + b_i k)/p)]_{0 ≤ j, k ≤ n}`.

Formalization notes:
* `(a/p)` is `legendreSym p a`, cast to `ℂ`, with `p` an odd prime (`p ≠ 2`).
* In Theorem 1.1 (i) the rows and columns `j = m, ..., n` are indexed by `Fin N` with
  `j = m + i`, where `N = n - m + 1`, so `n ≥ m + 3` is `N ≥ 4`.
* In Theorem 1.2 (i) the rows and columns `0, ..., n` are indexed by `Fin (n + 1)`, the
  indices `i = 1, ..., m` by `Fin m`, and `x` is any complex number.
* The evaluation in the abstract and Theorems 1.3, 1.4, equation (1.12), part (ii) of
  Theorems 1.1 and 1.2, and the conjectures are not asserted here.
-/

namespace OMA.S_arxiv_2405_03626

/-- The Legendre symbol `(a/p)` as a complex number. -/
noncomputable def L (p : ℕ) [Fact p.Prime] (a : ℤ) : ℂ := (legendreSym p a : ℂ)

theorem main :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (m : ℤ) (N : ℕ), 4 ≤ N → ∀ a b c d : ℂ,
      (Matrix.of fun j k : Fin N =>
        a + b * L p (m + j) + c * L p (m + k) + d * L p ((m + j) * (m + k))).det = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (m : ℕ) (a b : Fin m → ℤ) (c : Fin m → ℂ) (n : ℕ),
      1 ≤ n → n ≤ p - 1 → ∀ x : ℂ,
      (Matrix.of fun j k : Fin (n + 1) =>
        (∑ i, c i * L p (a i * j + b i * k)) + L p ((j : ℤ) * k) * x).det =
      (Matrix.of fun j k : Fin (n + 1) => ∑ i, c i * L p (a i * j + b i * k)).det) := by
  sorry

end OMA.S_arxiv_2405_03626
