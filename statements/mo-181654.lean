import Mathlib
/-! # Top Chern class from the character by removing colliding root indices
https://mathoverflow.net/questions/181654 -/
namespace OMA.S_mo_181654
/-- Inclusion-exclusion evaluation of the ordered distinct-index moment. -/
noncomputable def compute {A : Type*} [CommRing A] (p : ℕ → A) : (k : ℕ) → (Fin k → ℕ) → A
  | 0, _ => 1
  | k+1, a => p (a 0) * compute p k (fun j => a j.succ) - ∑ j : Fin k, compute p k (fun i => a i.succ + if i = j then a 0 else 0)
noncomputable def ch {A : Type*} [CommRing A] [Algebra ℚ A] {n : ℕ} (x : Fin n → A) (k : ℕ) : A := algebraMap ℚ A (1 / k.factorial) * ∑ i, x i ^ k
theorem main : ∀ (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) (x : Fin n → A),
  (∏ i, x i) = algebraMap ℚ A (1 / n.factorial) * compute (fun k => (k.factorial : A) * ch x k) n (fun _ => 1) := by sorry
end OMA.S_mo_181654
