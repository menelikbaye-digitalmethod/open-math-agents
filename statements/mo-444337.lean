import Mathlib

/-!
# MO 444337: the weighted Hilbert inequality with constant π

Source: https://mathoverflow.net/questions/444337
Credit: Sudharsan Rajendiran

Let `x_1, …, x_N` be distinct real numbers and `δ_m = min {|x_m - x_n| : n ≠ m}`. Consider the
matrix `B` with entries `B_{mn} = δ_m^{1/2} δ_n^{1/2} / (x_m - x_n)` for `m ≠ n` and zero
diagonal. After Montgomery and Vaughan and Preissmann (who proved `‖B‖ ≤ 1.32 π` roughly),
the question records the conjecture that the operator norm of `B` on `ℓ²` is at most `π`.

Conventions: `N ≥ 2` so that every `δ_m` is a minimum over a nonempty set. The operator norm
bound `‖B‖ ≤ π` is stated in its equivalent bilinear form: for all complex vectors `a, b`,
`|Σ_{m,n} B_{mn} a_n conj(b_m)| ≤ π ‖a‖₂ ‖b‖₂`.
-/

namespace OMA.S_mo_444337

/-- The minimal gap `δ_m = min_{n ≠ m} |x_m - x_n|`. -/
noncomputable def delta {N : ℕ} (x : Fin N → ℝ) (m : Fin N) : ℝ :=
  sInf ((fun n => |x m - x n|) '' {n | n ≠ m})

/-- The weighted Hilbert matrix entry `δ_m^{1/2} δ_n^{1/2} / (x_m - x_n)`, zero on the diagonal. -/
noncomputable def B {N : ℕ} (x : Fin N → ℝ) (m n : Fin N) : ℝ :=
  if m = n then 0 else Real.sqrt (delta x m) * Real.sqrt (delta x n) / (x m - x n)

theorem main :
    ∀ (N : ℕ) (x : Fin N → ℝ), 2 ≤ N → Function.Injective x →
      ∀ a b : Fin N → ℂ,
        ‖∑ m, ∑ n, (B x m n : ℂ) * a n * starRingEnd ℂ (b m)‖ ≤
          Real.pi * Real.sqrt (∑ n, ‖a n‖ ^ 2) * Real.sqrt (∑ m, ‖b m‖ ^ 2) := by
  sorry

end OMA.S_mo_444337
