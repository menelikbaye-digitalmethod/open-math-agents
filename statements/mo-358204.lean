import Mathlib

/-! # Discrete curve-shortening flow – numerical implementation
https://mathoverflow.net/questions/358204

A fixed-endpoint planar graphical scheme. With horizontal mesh width one,
the graph equation is u_t = u_xx/(1+u_x^2) (vertical motion with the correct
normal velocity). Use centered differences and forward Euler. The theorem
asserts convergence of the iteration, not a continuum limit.
-/
namespace OMA.S_mo_358204

noncomputable def iterate (N : ℕ) (τ : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | k+1 => fun i => if 0 < i ∧ i < N then
      let u := iterate N τ f k
      u i + (τ / (1 + ((u (i+1) - u (i-1))/2)^2)) * (u (i-1) - 2*u i + u (i+1))
    else f i

theorem main : ∀ (N : ℕ), 0 < N → ∀ (τ : ℝ), 0 < τ → τ ≤ 1/2 → ∀ (f : ℕ → ℝ),
  let u := iterate N τ f
  (∀ k, u k 0 = f 0 ∧ u k N = f N) ∧
  ∀ i ≤ N, Filter.Tendsto (fun k => u k i) Filter.atTop
    (nhds (f 0 + (i : ℝ) * ((f N - f 0) / N))) := by sorry
end OMA.S_mo_358204
