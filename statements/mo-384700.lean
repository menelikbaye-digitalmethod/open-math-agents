import Mathlib

/-!
# Young–Fibonacci version of Nekrasov–Okounkov

Source: https://mathoverflow.net/questions/384700
Credit: @SantaDemolisher

The question asks for a special-function expression for the partition function
F(z;t). We state a coefficientwise expression in terms of the local Heun
function, so no choice of an analytic continuation in z is needed.
-/

namespace OMA.S_mo_384700

/-- Words in 1 and 2 whose digits sum to the specified rank. -/
def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[1]]
  | n + 2 => (words (n + 1)).map (1 :: ·) ++ (words n).map (2 :: ·)

/-- By the hook formula, the summand including both factorial denominators
is the product of (1 − t/h²) over boxes. The bottom box of the first column
has hook equal to the remaining rank, and an upper box has hook one. -/
noncomputable def wordWeight (t : ℂ) : List ℕ → ℂ
  | [] => 1
  | d :: rest =>
    (1 - t / ((d + rest.sum : ℕ) : ℂ) ^ 2) * (1 - t) ^ (d - 1) * wordWeight t rest

noncomputable def partitionCoeff (t : ℂ) (n : ℕ) : ℂ :=
  ((words n).map (wordWeight t)).sum

/-- Coefficients at zero of the normalized local Heun function.
The standard recurrence is https://dlmf.nist.gov/31.3.E3, with ε = α+β+1−γ−δ.
It also gives the coefficientwise extension at a=1 when the two
nonzero finite singularities coalesce. -/
noncomputable def heunCoeff (a q α β γ δ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => q / (a * γ)
  | n + 2 =>
    let j : ℂ := (n : ℂ) + 1
    let ε := α + β + 1 - γ - δ
    let Q := j * ((j - 1 + γ) * (1 + a) + a * δ + ε)
    let P := (j - 1 + α) * (j - 1 + β)
    ((Q + q) * heunCoeff a q α β γ δ (n + 1) -
      P * heunCoeff a q α β γ δ n) / (a * (j + 1) * (j + γ))

/-- In the Heun coordinate w = ρ z, the other finite singularity is a=ρ/μ.
Here ρ and μ are the roots of X²−X+t−1 and s is either square root of t.
At t=1 all nonempty words contribute zero. -/
theorem main :
    (∀ n : ℕ, partitionCoeff 1 n = if n = 0 then 1 else 0) ∧
    ∀ t ρ μ s : ℂ, t ≠ 1 → ρ + μ = 1 → ρ * μ = t - 1 → s ^ 2 = t →
      ∀ n : ℕ, partitionCoeff t n =
        ρ ^ n * heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 n := by
  sorry

end OMA.S_mo_384700

