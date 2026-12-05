import Mathlib
/-! # Number of rational curves on varieties over finite fields
https://mathoverflow.net/questions/160270

A transfer recurrence with states (partial power sum, partial gcd) gives a formula
for the two cardinalities, including a test for an undefined quotient. -/
namespace OMA.S_mo_160270
open scoped BigOperators
abbrev B (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
abbrev Form (k : Type*) (r : ℕ) := Fin (r+1) → k
noncomputable def poly {k : Type*} [Field k] {r : ℕ} (a : Form k r) : B k := ∑ i, MvPolynomial.C (a i) * MvPolynomial.X (0 : Fin 2) ^ (i : ℕ) * MvPolynomial.X (1 : Fin 2) ^ (r-i.val)
noncomputable def M (k : Type*) [Field k] [Fintype k] (m d r : ℕ) := by
  classical
  exact (Finset.univ : Finset (Fin m → Form k r)).filter (fun x => (∑ i, poly (x i) ^ d) = 0 ∧ ∀ p : B k, (∀ i, p ∣ poly (x i)) → IsUnit p)
noncomputable def T {k : Type*} [Field k] [Fintype k] (d r : ℕ) : ℕ → B k → B k → ℕ := by
  classical
  letI : GCDMonoid (B k) := UniqueFactorizationMonoid.toGCDMonoid _
  exact Nat.rec (motive := fun _ => B k → B k → ℕ) (fun s g => if s = 0 ∧ IsUnit g then 1 else 0)
    (fun _ prev s g => ∑ a : Form k r, prev (s + poly a ^ d) (GCDMonoid.gcd g (poly a)))

theorem main : ∀ (k : Type*) [Field k] [Fintype k] (n d r : ℕ), d < r →
  let A := fun t => T d t (n+1) (0 : B k) 0
  (M k (n+1) d r).card = A r ∧ (M k (n+1) d (r-d)).card = A (r-d) ∧
  (A (r-d) ≠ 0 → ((M k (n+1) d r).card : ℚ) / (M k (n+1) d (r-d)).card = (A r : ℚ) / A (r-d)) := by sorry
end OMA.S_mo_160270
