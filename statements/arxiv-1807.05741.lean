import Mathlib

/-!
# Moments of the two auxiliary discrete distributions in Fang's Wasserstein-2 paper

Source: https://arxiv.org/abs/1807.05741 (Xiao Fang, Wasserstein-2 bounds in normal approximation
under local dependence; Section 3, the two straightforward computations: in the proof of the main
Theorem (subsection on approximating L(W) by a sum of i.i.d. random variables) and in the
subsection Supporting arguments for the Conjecture on Wasserstein-p bounds, case p = 3)

> Let {ξ_i : i=1,…,n} be i.i.d. such that P(ξ_1=−3/2)=3/16−√n β/6, P(ξ_1=−1/2)=5/16+√n β/2,
> P(ξ_1=1/2)=5/16−√n β/2, P(ξ_1=3/2)=3/16+√n β/6, where we choose c_2 to be small enough so that
> the above is indeed a probability distribution [...]. By straightforward computation, we have
> E ξ_i=0, E ξ_i^2=1, E ξ_i^3=√n β, E ξ_i^4 ≤ C.

> Let {ξ_i : i=1,…,n} be i.i.d. such that P(ξ_1=−2)=1/12+(−2√n κ_3+nκ_4)/24,
> P(ξ_1=−1)=1/6+(√n κ_3−nκ_4)/6, P(ξ_1=0)=1/2+nκ_4/4, P(ξ_1=1)=1/6−(√n κ_3+nκ_4)/6,
> P(ξ_1=2)=1/12+(2√n κ_3+nκ_4)/24, where we choose c_2 to be small enough so that the above is
> indeed a probability distribution [...]. By straightforward computation, we have
> E ξ_1=0, E ξ_2^2=1, κ_3(ξ_1)=√n κ_3, κ_4(ξ_1)=nκ_4, E|ξ_1|^5 ≤ C.

What is stated: both computations. (i) For the four-point law: the masses sum to 1, the first three
moments are 0, 1, √n β, and the fourth moment equals 31/16 (so E ξ⁴ ≤ C holds with C = 31/16).
These identities hold for every n and β. (ii) For the five-point law: the masses sum to 1, the
mean is 0, the second moment is 1 (the source's E ξ_2^2 is a typo for E ξ_1^2, the ξ_i being
i.i.d.), the third and fourth cumulants are √n κ₃ and n κ₄ (for all n, κ₃, κ₄), and, whenever the
five masses are nonnegative (i.e. they define a probability distribution, as the source assumes),
E|ξ|⁵ ≤ 8 (an explicit value of the source's C).

Conventions: n ∈ ℕ (cast to ℝ), β, κ₃, κ₄ ∈ ℝ, √ is `Real.sqrt`. The law of ξ₁ is given by
its values `vals₁ i`/`vals₂ i` and masses `mass₁ i`/`mass₂ i`; the expectation of g(ξ₁) is the
finite sum ∑ᵢ massᵢ · g(valᵢ) (`expect₁`, `expect₂`). Cumulants are expressed through the raw moments
mₖ = E ξᵏ in the standard way: κ₃ = m₃ − 3m₂m₁ + 2m₁³ and κ₄ = m₄ − 4m₃m₁ − 3m₂² + 12m₂m₁² − 6m₁⁴.
-/

namespace OMA.S_arxiv_1807_05741

/-- Values of the four-point law in the proof of the main theorem. -/
noncomputable def vals₁ : Fin 4 → ℝ := ![-3 / 2, -1 / 2, 1 / 2, 3 / 2]

/-- Masses of the four-point law, with parameters n and β. -/
noncomputable def mass₁ (n : ℕ) (β : ℝ) : Fin 4 → ℝ :=
  ![3 / 16 - Real.sqrt n * β / 6, 5 / 16 + Real.sqrt n * β / 2,
    5 / 16 - Real.sqrt n * β / 2, 3 / 16 + Real.sqrt n * β / 6]

/-- E g(ξ₁) for the four-point law. -/
noncomputable def expect₁ (n : ℕ) (β : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ i, mass₁ n β i * g (vals₁ i)

/-- Values of the five-point law in the supporting argument for p = 3. -/
noncomputable def vals₂ : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]

/-- Masses of the five-point law, with parameters n, κ₃, κ₄. -/
noncomputable def mass₂ (n : ℕ) (κ₃ κ₄ : ℝ) : Fin 5 → ℝ :=
  ![1 / 12 + (-2 * Real.sqrt n * κ₃ + n * κ₄) / 24,
    1 / 6 + (Real.sqrt n * κ₃ - n * κ₄) / 6,
    1 / 2 + n * κ₄ / 4,
    1 / 6 - (Real.sqrt n * κ₃ + n * κ₄) / 6,
    1 / 12 + (2 * Real.sqrt n * κ₃ + n * κ₄) / 24]

/-- E g(ξ₁) for the five-point law. -/
noncomputable def expect₂ (n : ℕ) (κ₃ κ₄ : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ i, mass₂ n κ₃ κ₄ i * g (vals₂ i)

/-- Third cumulant from the raw moments m₁, m₂, m₃. -/
def cumulant₃ (m₁ m₂ m₃ : ℝ) : ℝ := m₃ - 3 * m₂ * m₁ + 2 * m₁ ^ 3

/-- Fourth cumulant from the raw moments m₁, m₂, m₃, m₄. -/
def cumulant₄ (m₁ m₂ m₃ m₄ : ℝ) : ℝ :=
  m₄ - 4 * m₃ * m₁ - 3 * m₂ ^ 2 + 12 * m₂ * m₁ ^ 2 - 6 * m₁ ^ 4

theorem main :
    (∀ (n : ℕ) (β : ℝ),
      ∑ i, mass₁ n β i = 1 ∧
      expect₁ n β (fun x => x) = 0 ∧
      expect₁ n β (fun x => x ^ 2) = 1 ∧
      expect₁ n β (fun x => x ^ 3) = Real.sqrt n * β ∧
      expect₁ n β (fun x => x ^ 4) = 31 / 16) ∧
    (∀ (n : ℕ) (κ₃ κ₄ : ℝ),
      ∑ i, mass₂ n κ₃ κ₄ i = 1 ∧
      expect₂ n κ₃ κ₄ (fun x => x) = 0 ∧
      expect₂ n κ₃ κ₄ (fun x => x ^ 2) = 1 ∧
      cumulant₃ (expect₂ n κ₃ κ₄ (fun x => x)) (expect₂ n κ₃ κ₄ (fun x => x ^ 2))
          (expect₂ n κ₃ κ₄ (fun x => x ^ 3)) = Real.sqrt n * κ₃ ∧
      cumulant₄ (expect₂ n κ₃ κ₄ (fun x => x)) (expect₂ n κ₃ κ₄ (fun x => x ^ 2))
          (expect₂ n κ₃ κ₄ (fun x => x ^ 3)) (expect₂ n κ₃ κ₄ (fun x => x ^ 4)) = n * κ₄ ∧
      ((∀ i, 0 ≤ mass₂ n κ₃ κ₄ i) → expect₂ n κ₃ κ₄ (fun x => |x| ^ 5) ≤ 8)) := by
  sorry

end OMA.S_arxiv_1807_05741
