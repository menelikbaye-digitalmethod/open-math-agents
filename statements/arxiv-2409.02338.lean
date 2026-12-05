import Mathlib

/-!
# Values of p_k(s, 1) for s = ±1, ±√2, ±√3

Source: https://arxiv.org/abs/2409.02338 (Kimball Martin, Distribution of local signs of modular
forms and murmurations of Fourier coefficients, Section 2.2 (definition of p_k) and
Section 3.1.2, "Computing Ã_{1,0}(r;M) when ℓ = 1")

Definition (Section 2.2):
> Fix $s \in \Z$ and $\ell \ge 1$. Let $\rho, \bar \rho$ denote the roots of $x^2 - s X + \ell$.
> Define
> \[ p_k(s,\ell) = \begin{cases} \frac{\rho^{k-1} - \bar \rho^{k-1}}{\rho - \bar \rho} &
> \text{if }s^2 \ne 4 \ell, \\ (k-1) ( \frac s 2 )^{k-2} &\text{if } s^2 = 4 \ell. \end{cases} \]

Values (Section 3.1.2; there k ≥ 2 is a fixed even weight, Section 3):
> \[ p_k(\pm 1, 1) = \frac{\zeta_6^{k-1} + \zeta_3^{k-1}}{\zeta_6+\zeta_3} =
> \begin{cases} -1 & \text{if }k \equiv 0 \mod 6, \\ 1 & \text{if }k \equiv 2 \mod 6, \\
> 0 & \text{if }k \equiv 4 \mod 6; \end{cases} \]
> \[ p_k(\pm 2, 1) = k-1; \]
> \[ p_k(\pm \sqrt 2, 1) = \begin{cases} -1 & \text{if }k \equiv 0, 6 \mod 8, \\
> 1 & \text{if }k \equiv 2, 4 \mod 8; \end{cases} \]
> and
> \[ p_k(\pm \sqrt 3, 1) = \begin{cases} -1 & \text{if }k \equiv 0, 8 \mod 12, \\
> 1 & \text{if }k \equiv 2, 6 \mod 12, \\ 2 & \text{if }k \equiv 4 \mod 12, \\
> -2 & \text{if }k \equiv 10 \mod 12. \end{cases} \]

What is stated: the three evaluations p_k(±1, 1), p_k(±√2, 1) and p_k(±√3, 1), for every even
k ≥ 2 and both signs of s. In all of them s² ≠ 4 = 4ℓ, so the first branch of the definition
applies. (The paper's definition is written for s ∈ ℤ but is applied to s = ±√2, ±√3 in exactly
this way.) The value p_k(±2, 1) = k − 1, which is immediate from the second branch of the
definition, is not stated.

Conventions: "ρ, ρ̄ are the roots of x² − s x + ℓ" is expressed by Vieta's formulas
ρ + ρ' = s and ρ ρ' = ℓ = 1 for complex numbers ρ, ρ' (the quotient is symmetric in ρ, ρ', so
the labelling of the roots does not matter); √2, √3 are `Real.sqrt` coerced to ℂ. Since k is
even, k mod 6 ∈ {0, 2, 4}, k mod 8 ∈ {0, 2, 4, 6} and k mod 12 ∈ {0, 2, 4, 6, 8, 10}, so the
final `else` branches are the cases k ≡ 4 (mod 6), k ≡ 2, 4 (mod 8) and k ≡ 10 (mod 12).
-/

namespace OMA.S_arxiv_2409_02338

theorem main :
    (∀ k : ℕ, 2 ≤ k → Even k → ∀ s : ℂ, (s = 1 ∨ s = -1) →
      ∀ ρ ρ' : ℂ, ρ + ρ' = s → ρ * ρ' = 1 →
        (ρ ^ (k - 1) - ρ' ^ (k - 1)) / (ρ - ρ') =
          if k % 6 = 0 then -1 else if k % 6 = 2 then 1 else 0) ∧
    (∀ k : ℕ, 2 ≤ k → Even k →
      ∀ s : ℂ, (s = (Real.sqrt 2 : ℂ) ∨ s = -(Real.sqrt 2 : ℂ)) →
      ∀ ρ ρ' : ℂ, ρ + ρ' = s → ρ * ρ' = 1 →
        (ρ ^ (k - 1) - ρ' ^ (k - 1)) / (ρ - ρ') =
          if k % 8 = 0 ∨ k % 8 = 6 then -1 else 1) ∧
    (∀ k : ℕ, 2 ≤ k → Even k →
      ∀ s : ℂ, (s = (Real.sqrt 3 : ℂ) ∨ s = -(Real.sqrt 3 : ℂ)) →
      ∀ ρ ρ' : ℂ, ρ + ρ' = s → ρ * ρ' = 1 →
        (ρ ^ (k - 1) - ρ' ^ (k - 1)) / (ρ - ρ') =
          if k % 12 = 0 ∨ k % 12 = 8 then -1
          else if k % 12 = 2 ∨ k % 12 = 6 then 1
          else if k % 12 = 4 then 2 else -2) := by
  sorry

end OMA.S_arxiv_2409_02338
