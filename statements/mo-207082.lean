import Mathlib

/-!
# Scaling of first-passage times for random walk on integer lattices

Source: https://mathoverflow.net/questions/207082
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Consider simple symmetric random walk `S_n = (S_n^(1), ..., S_n^(d))` on the d-dimensional
> integer lattice with starting point the origin.
>
> Let `τ_N` be the first time `S_n` exits the box `[-N,N] × ... × [-N,N]`. For `d ≥ 2`, is
> anything known about the behaviour of `E(τ_N)` as `N → ∞` ?
>
> Pointers about the corresponding results for Brownian motion also very welcome.

Reading choices (for the reviewer):

* Simple symmetric random walk on `ℤ^d` (`d ≥ 1`; the case `d = 1` is included, it is the
  classical case): at each step the walk moves by one of the `2d` vectors `± e_i`, each with
  probability `1/(2d)`. Steps are indexed by `s : Fin d × Bool`, with
  `step s = Pi.single s.1 (±1)` (`true ↦ +1`, `false ↦ -1`).
* Instead of building a probability space, the survival probabilities
  `surv n x = P_x(τ_N > n)` are defined by the first-step (backward Kolmogorov) recursion:
  `surv 0 x = [x ∈ box]` and `surv (n+1) x = [x ∈ box] * (1/(2d)) * ∑_s surv n (x + step s)`.
  Equivalently `surv n x` is the fraction of the `(2d)^n` walks of length `n` from `x` that
  stay in the box `{x | ∀ i, |x i| ≤ N}` at times `0, ..., n`; here `τ_N` is the first time
  the walk is outside the box.
* `E τ_N = ∑_{n ≥ 0} P(τ_N > n)` (tail-sum formula), written as the `tsum` of `surv n 0`. The
  claim pairs it with `Summable` so that the `tsum` is not Lean's junk value `0`.
* The phrase `the behaviour of E(τ_N) as N → ∞` is read as its order of growth: the claim is that
  `E τ_N` is finite for every `N` and `E τ_N = Θ(N^2)` as `N → ∞`, for every dimension `d`.
  The sharp constant `c_d` in `E τ_N ~ c_d N^2` is not part of the claim.
* The Brownian-motion pointer part of the question is not modelled.
-/

namespace OMA.S_mo_207082

/-- The box `[-N, N]^d` in `ℤ^d`. -/
abbrev inBox (d N : ℕ) (x : Fin d → ℤ) : Prop := ∀ i, |x i| ≤ (N : ℤ)

/-- The step `± e_i` labelled by `s = (i, b)`: `+e_i` if `b = true`, `-e_i` if `b = false`. -/
def step {d : ℕ} (s : Fin d × Bool) : Fin d → ℤ :=
  Pi.single s.1 (if s.2 then 1 else -1)

/-- `surv d N n x = P_x(τ_N > n)`: the probability that simple symmetric random walk on `ℤ^d`
started at `x` stays in the box `[-N, N]^d` at times `0, 1, ..., n`, defined by the first-step
recursion (each of the `2d` steps has probability `1/(2d)`). -/
noncomputable def surv (d N : ℕ) : ℕ → (Fin d → ℤ) → ℝ
  | 0, x => if inBox d N x then 1 else 0
  | n + 1, x =>
      if inBox d N x then (1 / (2 * d : ℝ)) * ∑ s : Fin d × Bool, surv d N n (x + step s) else 0

/-- `E τ_N = ∑_{n ≥ 0} P_0(τ_N > n)`, the expected exit time from the box `[-N, N]^d` of the
walk started at the origin. -/
noncomputable def expectedExitTime (d N : ℕ) : ℝ := ∑' n : ℕ, surv d N n 0

/-- For every dimension `d ≥ 1`: the expected exit time `E τ_N` is finite for every `N`, and
`E τ_N` grows like `N^2` as `N → ∞` (`E τ_N = Θ(N^2)`). -/
theorem main :
    ∀ d : ℕ, 1 ≤ d →
      (∀ N : ℕ, Summable (fun n : ℕ => surv d N n 0)) ∧
        (fun N : ℕ => expectedExitTime d N) =Θ[Filter.atTop] (fun N : ℕ => (N : ℝ) ^ 2) := by
  sorry

end OMA.S_mo_207082
