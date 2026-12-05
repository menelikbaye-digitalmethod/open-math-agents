import Mathlib
/-! # Algorithm for numerically approximating the Prokhorov metric?
https://mathoverflow.net/questions/111865

Bisection for finite rational metric spaces with rational atomic masses. -/
namespace OMA.S_mo_111865
variable {n : ℕ}
def mass (w : Fin n → ℚ) (A : Finset (Fin n)) := ∑ i ∈ A, w i
def ok (d : Fin n → Fin n → ℚ) (u v : Fin n → ℚ) (r : ℚ) : Prop := 0 < r ∧ ∀ A : Finset (Fin n), mass u A ≤ mass v (Finset.univ.filter fun j => ∃ i ∈ A, d i j < r) + r
instance (d : Fin n → Fin n → ℚ) (u v : Fin n → ℚ) (r : ℚ) : Decidable (ok d u v r) := by unfold ok; infer_instance
def bisect (d : Fin n → Fin n → ℚ) (u v : Fin n → ℚ) : ℕ → ℚ × ℚ
| 0 => (0, mass u Finset.univ + 1)
| k+1 => let (a,b) := bisect d u v k; let m := (a+b)/2; if ok d u v m then (a,m) else (m,b)
def admissible (d : Fin n → Fin n → ℚ) (u v : Fin n → ℚ) (r : ℝ) : Prop := 0 < r ∧ ∀ A : Finset (Fin n), (mass u A : ℝ) ≤ (mass v (Finset.univ.filter fun j => ∃ i ∈ A, (d i j : ℝ) < r) : ℝ) + r
 theorem main : ∀ (n : ℕ), 0 < n → ∀ (d : Fin n → Fin n → ℚ), (∀ i j, 0 ≤ d i j) → (∀ i j, d i j = 0 ↔ i = j) → (∀ i j, d i j = d j i) → (∀ i j k, d i k ≤ d i j + d j k) → ∀ (u v : Fin n → ℚ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → ∀ k : ℕ, let p := bisect d u v k; (p.1 : ℝ) ≤ sInf {r | admissible d u v r} ∧ sInf {r | admissible d u v r} ≤ (p.2 : ℝ) ∧ p.2 - p.1 = (mass u Finset.univ + 1) / 2^k := by sorry
end OMA.S_mo_111865
