import Mathlib

/-!
# OEIS A396695: spectral radius of the prime lcm matrix

Source: https://oeis.org/A396695
Credit: Sudharsan Rajendiran

A396695 is the decimal expansion of `λ_∞ = 0.674036...`, the spectral radius of the infinite real
symmetric matrix `L[p, q] = 1/lcm(p, q)` indexed by the primes. Writing `L = D + v vᵀ` with
`v_p = 1/p` and `D = diag((p-1)/p^2)`, the entry gives `λ_∞` as the unique solution `x > 1/4` of
`Sum_{p prime} 1/(x p^2 - p + 1) = 1`. Alessandro Munari (Jun 2026) conjectures (numerical evidence) that
`λ_max(W'_N)/N → λ_∞`, where `W'_N[i, j] = floor(N/lcm(p_i, p_j))` for primes `p_i, p_j ≤ N`.

Conventions: we characterize `λ_∞` by the equation above (the secular equation of `D + v vᵀ`, as
given in the entry's formula section) and state the conjecture for every `x > 1/4` satisfying it.
`W'_N` is indexed by `Fin (Nat.primeCounting N)`, index `i` standing for the prime
`Nat.nth Nat.Prime i` (the `(i+1)`-st prime); as it is real symmetric, its largest eigenvalue is
the supremum of its real spectrum.
-/

namespace OMA.S_oeis_a396695

/-- The `(i+1)`-st prime. -/
noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- The matrix `W'_N[i, j] = floor(N / lcm(p_i, p_j))` over the primes `p_i, p_j ≤ N`. -/
noncomputable def W (N : ℕ) : Matrix (Fin (Nat.primeCounting N)) (Fin (Nat.primeCounting N)) ℝ :=
  Matrix.of fun i j => ((N / Nat.lcm (p i) (p j) : ℕ) : ℝ)

/-- The largest eigenvalue of `W'_N`. -/
noncomputable def lamMax (N : ℕ) : ℝ := sSup (spectrum ℝ (W N))

theorem main :
    ∀ x : ℝ, 1 / 4 < x →
      HasSum (fun i : ℕ => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) 1 →
      Filter.Tendsto (fun N : ℕ => lamMax N / (N : ℝ)) Filter.atTop (nhds x) := by
  sorry

end OMA.S_oeis_a396695
