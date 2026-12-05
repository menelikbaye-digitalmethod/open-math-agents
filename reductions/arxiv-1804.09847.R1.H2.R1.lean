import OMAReductions.R_arxiv_1804_09847_R1
import Mathlib

/-!
# The second Ω-result of Lumley (Theorem 1.6): Weil, Mertens, reciprocity, and the argument

Reduction of `OMA.R_arxiv_1804_09847_R1.H2`: for `q ≡ 1 (mod 4)` and all large `n`, some
`D ∈ ℋ_n` has `L(1, χ_D) ≤ ζ_𝔸(2) e^{-γ} (log_q n + log_q log_q n - C)⁻¹`.

The proof (Lumley, Section 6) takes `D = Q` monic irreducible of degree `n`. It needs three
inputs, which are the first three hypotheses.
* `H1`, the Riemann Hypothesis for `L(u, χ_D)` (Weil). For `D` monic, square-free, of degree
  `≥ 1`, the prime sums `∑_{deg h = k} Λ(h) χ_D(h) = ∑_{d ∣ k} d ∑_{deg P = d} χ_D(P)^{k/d}` are
  `O(deg D · q^{k/2})`. They are `-∑ α_i^k` over the inverse zeros of the polynomial
  `L(u, χ_D)`, of which there are fewer than `deg D`, and Weil's theorem for the curve
  `y² = D(T)` gives `|α_i| ≤ √q`.
* `H2`, Mertens' theorem in `𝔽_q[T]` (Lumley, Lemma 2.3):
  `-∑_{deg P ≤ M} ln(1 - |P|⁻¹) = ln M + γ + O(1/M)`.
* `H3`, quadratic reciprocity in `𝔽_q[T]` for `q ≡ 1 (mod 4)` (Rosen, Theorem 3.5; Lumley
  (2.6)): `χ_A(B) = χ_B(A)` for monic `A, B`.

`H4` is the argument itself: these three facts imply the Ω-result. The input from Weil is
essential. The extreme value needs `χ_Q(P) = -1` for all `P` of degree up to
`log_q n + log_q log_q n - O(1)`, and these primes have product of degree about `n log_q n`.
Counting such `Q` needs character sums `∑_{deg Q = n} χ_Q(m)` for moduli `m` of that degree,
far beyond the range `deg m ≤ n` where orthogonality over polynomials of degree `n` is exact.
-/

namespace OMA.R_arxiv_1804_09847_R1_H2_R1

open OMA.S_arxiv_1804_09847 Polynomial

open scoped Classical

/-- The Riemann Hypothesis for `L(u, χ_D)` (Weil), in the form of the prime sums:
`|∑_{deg h = k} Λ(h) χ_D(h)| ≤ A · deg D · q^{k/2}`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K % 4 = 1 →
    ∃ A : ℝ, ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k

/-- Mertens' theorem in `𝔽_q[T]` (Lumley, Lemma 2.3):
`-∑_{deg P ≤ M} ln(1 - q^{-deg P}) = ln M + γ + O(1/M)`. The `π_d` monic irreducibles of
degree `d` each contribute `-ln(1 - q^{-d})`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], ∃ B : ℝ, ∀ M : ℕ, 0 < M →
    |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
        -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M -
        Real.eulerMascheroniConstant| ≤ B / M

/-- Quadratic reciprocity in `𝔽_q[T]` for `q ≡ 1 (mod 4)`: `(A / B) = (B / A)` for monic `A, B`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K % 4 = 1 →
    ∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A

/-- Lumley's argument: Weil's bound, Mertens' theorem and reciprocity give the second Ω-result. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K % 4 = 1 →
    (∃ A : ℝ, ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k) →
    (∃ B : ℝ, ∀ M : ℕ, 0 < M →
      |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M -
          Real.eulerMascheroniConstant| ≤ B / M) →
    (∀ A B : K[X], A.Monic → B.Monic → chi A B = chi B A) →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ D : K[X], IsInH n D ∧
      L1 D ≤ zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) * (logPlusLogLog K n - C)⁻¹

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_09847_R1.H2 := by
  intro h1 h2 h3 h4 K _ _ hq
  exact h4 K hq (h1 K hq) (h2 K) (h3 K hq)

end OMA.R_arxiv_1804_09847_R1_H2_R1
