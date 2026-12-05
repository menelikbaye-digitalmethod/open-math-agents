import Mathlib
/-! # Hermitian connections on real hypersurfaces of complex Euclidean space
https://mathoverflow.net/questions/53340

Curvewise local formulation: N is the smooth local unit normal pulled back along
any smooth curve of the hypersurface. The real tangent hyperplane is given by
Re ⟪N,v⟫ = 0 and its maximal complex subspace by ⟪N,v⟫ = 0.
-/
namespace OMA.S_mo_53340
open scoped InnerProductSpace ContDiff
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))
noncomputable def lc {n} (N v : E n) := v - ((⟪N,v⟫_ℂ).re : ℂ) • N
noncomputable def proj {n} (N v : E n) := v - ⟪N,v⟫_ℂ • N
noncomputable def D {n} (N u : ℝ → E n) (t : ℝ) := proj (N t) (lc (N t) (deriv u t))
theorem main : ∀ (n : ℕ), 0 < n → ∀ (N u v : ℝ → E n) (f : ℝ → ℂ),
    ContDiff ℝ ∞ N → (∀ t, ⟪N t,N t⟫_ℂ = 1) → ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → ContDiff ℝ ∞ f →
    (∀ t, ⟪N t,u t⟫_ℂ = 0) → (∀ t, ⟪N t,v t⟫_ℂ = 0) →
    ∀ t, ⟪N t,D N u t⟫_ℂ = 0 ∧
    D N (fun s => u s + v s) t = D N u t + D N v t ∧
    D N (fun s => f s • u s) t = deriv f t • u t + f t • D N u t ∧
    deriv (fun s => ⟪u s,v s⟫_ℂ) t = ⟪D N u t,v t⟫_ℂ + ⟪u t,D N v t⟫_ℂ := by sorry
end OMA.S_mo_53340
