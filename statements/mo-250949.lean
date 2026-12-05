import Mathlib

/-!
# Smoothness of coefficients of remainder term in Taylor expansion

Source: https://mathoverflow.net/questions/250949
Credit: @yhay81

Let `f : ℝ^d → ℝ` be of class `C^k`. Taylor's theorem writes
`f(x) = ∑_{|α| ≤ k-1} c_α x^α + R(x)` with `R(x) = ∑_{|α| = k} h_α(x) x^α` for some coefficient
functions `h_α`, which are not unique. The question (in its edited form) asks whether the
`h_α` can always be chosen so that every term `h_α x^α` is `C^k`.

Stated here: yes, for all `d` and all `k ≥ 1`. Multi-indices are tuples `α : Fin d → ℕ`,
`|α| = ∑ i, α i` and `x^α = ∏ i, x i ^ α i`. The Taylor polynomial of degree `k - 1` at `0` is
described by its defining property: it is the polynomial `∑_{|α| ≤ k-1} c_α x^α` whose
difference with `f` is `o(‖x‖^(k-1))` as `x → 0` (for a `C^k` function this property holds for
the Taylor coefficients `c_α = ∂^α f(0) / α!` and determines them). The coefficient functions
`h_α` are only required to be functions; the condition is that each product `h_α x^α` is `C^k`
on all of `ℝ^d`.
-/

namespace OMA.S_mo_250949

/-- Every `C^k` remainder can be split into `C^k` terms `h_α x^α` with `|α| = k`. -/
theorem main :
    ∀ (d k : ℕ), 1 ≤ k → ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ k f →
      ∀ c : (Fin d → ℕ) → ℝ,
        (fun x => f x - ∑ α ∈ (Fintype.piFinset fun _ : Fin d => Finset.range k).filter
            (fun α => ∑ i, α i ≤ k - 1), c α * ∏ i, x i ^ α i)
          =o[nhds 0] (fun x => ‖x‖ ^ (k - 1)) →
        ∃ h : (Fin d → ℕ) → (Fin d → ℝ) → ℝ,
          (∀ x, f x - ∑ α ∈ (Fintype.piFinset fun _ : Fin d => Finset.range k).filter
              (fun α => ∑ i, α i ≤ k - 1), c α * ∏ i, x i ^ α i
            = ∑ α ∈ (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
                (fun α => ∑ i, α i = k), h α x * ∏ i, x i ^ α i) ∧
          ∀ α ∈ (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
              (fun α => ∑ i, α i = k),
            ContDiff ℝ k (fun x => h α x * ∏ i, x i ^ α i) := by
  sorry

end OMA.S_mo_250949
