import Mathlib

/-!
# Green's functions on linear subspaces and relations to boundary conditions

Source: https://mathoverflow.net/questions/219416
Credit: @pankajarm

What is stated: the asker considers `-Δ = -d^2/dt^2` on `[0,1]` with Dirichlet conditions
`f(0) = f(1) = 0`, whose Green's function is `min(s,t) - s t`, and asks whether on the subspace of
functions that also satisfy the Neumann conditions `f'(0) = f'(1) = 0` there is a functional form of
the Green's function that itself obeys both types of conditions (as the asker's kernel
`min(s,t) - s t - 3 (1-s) s (1-t) t` does for the subspace of mean-zero functions).  The answer is
yes.  The Lean statement says that the explicit kernel
`G(s,t) = min(s,t) - s t - s (1-s)^2 + s (1-s) (1-2s) t`
(first conjunct) is a Green's function on that subspace: every `C^2` function `f` with
`f(0) = f(1) = 0` and `f'(0) = f'(1) = 0` satisfies `f(s) = ∫_0^1 G(s,t) (-f''(t)) dt` for all
`s ∈ [0,1]` (second conjunct); and for every source point `t ∈ (0,1)` the function `s ↦ G(s,t)`
obeys all four boundary conditions: it vanishes at `s = 0` and `s = 1` and its derivative in `s`
(taken within `[0,1]`) vanishes at `s = 0` and at `s = 1` (third conjunct).
Reading choices: twice differentiable is read as `ContDiff ℝ 2 f` for `f : ℝ → ℝ` (only the values
on `[0,1]` matter), `f'` is `deriv f` and `f''` is `deriv (deriv f)`.  A kernel obeys the conditions
when, as in the asker's mean-zero example, `G(·,t)` lies in the subspace for each fixed `t`; the
boundary derivatives are one-sided (`HasDerivWithinAt` on `Set.Icc 0 1`).  The source point ranges
over the open interval `(0,1)`: for a kernel continuous in `t` the Neumann condition cannot hold at
`t = 0` and `t = 1` as well.
Asks left out: the remarks about the Neumann conditions being non-restricting and the request for
related literature; no symmetry of the kernel is claimed (this kernel is not symmetric).
How it is settled: proved in the proof file, by splitting the integral at `t = s` and applying the
fundamental theorem of calculus to explicit antiderivatives, and by differentiating the kernel in
`s` near the two endpoints.
-/

namespace OMA.S_mo_219416

theorem main : ∃ G : ℝ → ℝ → ℝ,
    (∀ s t : ℝ, G s t = min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → f 0 = 0 → f 1 = 0 → deriv f 0 = 0 → deriv f 1 = 0 →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, f s = ∫ t in (0 : ℝ)..1, G s t * (-(deriv (deriv f) t))) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, G 0 t = 0 ∧ G 1 t = 0 ∧
      HasDerivWithinAt (fun s => G s t) 0 (Set.Icc 0 1) 0 ∧
      HasDerivWithinAt (fun s => G s t) 0 (Set.Icc 0 1) 1) := by sorry

end OMA.S_mo_219416
