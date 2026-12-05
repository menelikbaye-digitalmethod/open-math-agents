import Mathlib

/-!
# MathOverflow 315784: Is $\ell_2(A)$ a Hilbert C$^*$-module with Opial property?

Source: https://mathoverflow.net/questions/315784
Credit: @YevhenDiachenko0

The question: for `A = Mat_{n×n}(ℂ)`, does the standard Hilbert `A`-module `ℓ₂(A)` have the Opial
property: if `w-lim x_m = 0` then `liminf ‖x_m‖ < liminf ‖x_m - y‖` for all `y ≠ 0`?

Conventions. `ℓ₂(A)` is the set of sequences `x : ℕ → A` such that `∑ x_k* x_k` converges in
`A`; the `A`-valued inner product is `⟨x, y⟩ = ∑ x_k* y_k` and the norm is
`‖x‖ = ‖⟨x, x⟩‖^{1/2}`, where the norm of a matrix is its C*-norm (operator norm on Euclidean
`ℂⁿ`). `w-lim x_m = 0` is stated as `⟨y, x_m⟩ → 0` in `A` for every `y ∈ ℓ₂(A)`; since `A` is
finite dimensional this is the same as weak convergence in the Banach space `ℓ₂(A)` (every bounded
functional is `x ↦ tr ⟨y, x⟩`). The claim is stated for all `n`.
-/

namespace OMA.S_mo_315784

open Filter Topology Matrix

/-- The C*-algebra `A = M_n(ℂ)`. -/
abbrev A (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

/-- `x ∈ ℓ₂(A)`: the series `∑ x_k* x_k` converges in `A`. -/
def Mem (n : ℕ) (x : ℕ → A n) : Prop := Summable (fun k => (x k)ᴴ * x k)

/-- The `A`-valued inner product `⟨x, y⟩ = ∑ x_k* y_k`. -/
noncomputable def ip (n : ℕ) (x y : ℕ → A n) : A n := ∑' k, (x k)ᴴ * y k

/-- The C*-norm of a matrix: its operator norm on Euclidean `ℂⁿ`. -/
noncomputable def cnorm (n : ℕ) (a : A n) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) a‖

/-- The Hilbert module norm `‖x‖ = ‖⟨x, x⟩‖^{1/2}`. -/
noncomputable def nrm (n : ℕ) (x : ℕ → A n) : ℝ := Real.sqrt (cnorm n (ip n x x))

theorem main :
    ∀ (n : ℕ) (x : ℕ → ℕ → A n), (∀ m, Mem n (x m)) →
      (∀ y, Mem n y → Tendsto (fun m => ip n y (x m)) atTop (𝓝 0)) →
      ∀ y, Mem n y → y ≠ 0 →
        liminf (fun m => nrm n (x m)) atTop < liminf (fun m => nrm n (x m - y)) atTop := by
  sorry

end OMA.S_mo_315784
