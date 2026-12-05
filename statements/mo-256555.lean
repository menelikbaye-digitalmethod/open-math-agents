import Mathlib

/-!
# Parity functions and the `p`-biased product measure on the Boolean cube

Source: https://mathoverflow.net/questions/256555
Credit: @yhay81

The question asks for explicit orthonormal ("Fourier") bases of `L²(𝒳ⁿ, π^{⊗n})` for product
probability measures. As a known example it states that the parity functions form an
orthonormal basis of `L²({0,1}ⁿ, π_p^{⊗n})`, where `π_p` is the Bernoulli distribution with
parameter `p`.

That example claim is stated here, in its orthonormality part: for every `p` with
`0 < p < 1`, every `n` and all `S, T ⊆ {1, …, n}`, the parity functions
`χ_S(x) = (-1)^{#{i ∈ S | xᵢ = 1}}` satisfy `E[χ_S χ_T] = 1` if `S = T` and `0` otherwise,
where `E` is the expectation for independent coordinates with `P(xᵢ = 1) = p`. (A family that
is not orthonormal is in particular not an orthonormal basis.)

Not stated here: the question's request for other explicitly computable bases.
-/

namespace OMA.S_mo_256555

/-- The parity function `χ_S(x) = (-1)^{#{i ∈ S | xᵢ = 1}}` on `{0,1}ⁿ` (with `true` for `1`). -/
def parity {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  (-1) ^ (S.filter fun i => x i = true).card

/-- `E[f g]` for the product of `n` Bernoulli(`p`) distributions. -/
noncomputable def inner {n : ℕ} (p : ℝ) (f g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, (∏ i, if x i = true then p else 1 - p) * f x * g x

/-- The claim: parity functions are orthonormal in `L²({0,1}ⁿ, π_p^{⊗n})` for every `p`. -/
theorem main :
    ∀ p : ℝ, 0 < p → p < 1 → ∀ (n : ℕ) (S T : Finset (Fin n)),
      inner p (parity S) (parity T) = if S = T then 1 else 0 := by
  sorry

end OMA.S_mo_256555
