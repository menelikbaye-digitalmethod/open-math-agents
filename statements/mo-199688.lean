import Mathlib
/-! # Geodesic rays in a toric variety
https://mathoverflow.net/questions/199688

We use positive homogeneous lifts. A constant-norm real lift is horizontal for the Hopf projection and the Fubini–Study metric is the quotient of the round metric (up to scale). Thus the affine geodesic equation is orthogonality of lift acceleration to all lifted tangent vectors. For log-coordinate velocity `v` the constant-radius tangent lift has entries `y_j (⟨a_j,v⟩ - μ)`, by differentiating the normalized monomials. Angular directions are imaginary and automatically orthogonal. This gives an ODE description; `main` asks whether the images must be straight. -/
namespace OMA.S_mo_199688
abbrev Rn (n : ℕ) := Fin n → ℝ
def pairing {n : ℕ} (a : Fin n → ℤ) (x : Rn n) : ℝ := ∑ i, (a i : ℝ) * x i
def Embedded {n m : ℕ} (a : Fin m → Fin n → ℤ) : Prop :=
  Submodule.span ℤ {z | ∃ i j, z = a i - a j} = ⊤
def Geodesic {n m : ℕ} (a : Fin m → Fin n → ℤ) (I : Set ℝ) (x : ℝ → Rn n) : Prop :=
  ∃ (y : Fin m → ℝ → ℝ) (R : ℝ), 0 < R ∧ ∀ t ∈ I,
    (∀ j, ContDiffAt ℝ 2 (y j) t) ∧
    (∃ c > 0, ∀ j, y j t = c * Real.exp (pairing (a j) (x t))) ∧
    (∑ j, (y j t)^2) = R ∧
    ∀ v : Rn n, (∑ j, deriv (deriv (y j)) t * y j t * (pairing (a j) v - (∑ k, (y k t)^2 * pairing (a k) v) / R)) = 0

theorem main : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ a : Fin m → Fin n → ℤ,
  Embedded a → ∀ l u : ℝ, l < u → ∀ x : ℝ → Rn n, Geodesic a (Set.Ioo l u) x →
  ∃ p v : Rn n, ∀ t ∈ Set.Ioo l u, ∃ s : ℝ, x t = p + s • v := by sorry
end OMA.S_mo_199688
