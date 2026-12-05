import Mathlib
/-! # Dynamics of pairwise distances in the n-body problem
https://mathoverflow.net/questions/237784

A closed first-order realization with auxiliary scalar Gram variables. Write the potential in squared-distance coordinates (smooth coordinates off collisions); `p` gives its partial derivatives in ordered matrix entries, so both orientations contribute to the force.
-/
namespace OMA.S_mo_237784
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev M (n : ℕ) := Fin n → Fin n → ℝ
abbrev I (n : ℕ) := Bool × Fin n × Fin n

def coeff {n} (m : Fin n → ℝ) (p : M n → M n) (s : M n) (i k : Fin n) := -2 * (p s i k + p s k i) / m i

def rhs {n} (m : Fin n → ℝ) (p : M n → M n) (s : M n) (g : I n → ℝ) : I n → ℝ
  | (false,i,j) => g (true,i,j)
  | (true,i,j) => (∑ k, coeff m p s i k * g (false,i,k)) - ∑ k, coeff m p s j k * g (false,j,k)

theorem main : ∀ (n : ℕ) (_ : 2 ≤ n) (m : Fin n → ℝ) (_ : ∀ i, 0 < m i)
    (U : M n → ℝ) (p : M n → M n) (x v : Fin n → ℝ → E) (T : Set ℝ) (D : ℝ → M n),
    (∀ t i j, D t i j = ‖x i t - x j t‖) →
    (let s := fun t i j => D t i j ^ 2
     (∀ t ∈ T, ∀ i j, i ≠ j → 0 < D t i j) →
     (∀ t ∈ T, ∀ h : M n, HasDerivAt (fun r : ℝ => U (s t + r • h)) (∑ i, ∑ j, p (s t) i j * h i j) 0) →
     (∀ t ∈ T, ∀ i, HasDerivAt (x i) (v i t) t) →
     (∀ t ∈ T, ∀ i, HasDerivAt (v i) (∑ k, coeff m p (s t) i k • (x i t - x k t)) t) →
     ∃ G : ℝ → I n → I n → ℝ, (∀ t i j, G t (false,i,j) (false,i,j) = s t i j) ∧
       (∀ t ∈ T, ∀ a b, HasDerivAt (fun u => G u a b)
         (rhs m p (s t) (fun k => G t k b) a + rhs m p (s t) (fun k => G t a k) b) t)) := by sorry
end
end OMA.S_mo_237784
