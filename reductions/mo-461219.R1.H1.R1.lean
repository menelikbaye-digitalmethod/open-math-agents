import OMAReductions.R_mo_461219_R1

/-! A prime factor p of n = kp with p ≥ 8k+4 forces the lower neighbor to be prime. -/
-- Credit: @witeg4
open Finset Nat
namespace OMA.R_mo_461219_R1_H1_R1

/-- A local test for each of the two neighboring divisor sums. -/
def H1 : Prop := ∀ p N k : ℕ, p.Prime → 8*k+4 ≤ p → (N+1=2*k*p ∨ N=2*k*p+1) →
    (p ∣ ∑ d ∈ N.divisors, d) → N ≠ 0 → N.Prime ∧ N+1=2*k*p

/-- The outstanding even case in which every prime factor is small relative to its cofactor. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → Even n → (∀ p k : ℕ, p.Prime → n=k*p → p < 8*k+4) →
    (2*n*Nat.totient n ∣ (∑ d ∈ (2*n-1).divisors,d)*(∑ d ∈ (2*n+1).divisors,d)) →
    (2*n-1).Prime

theorem main : H1 → H2 → OMA.R_mo_461219_R1.H1 := by
  intro localTest remaining n hn even test
  by_cases small : ∀ p k : ℕ, p.Prime → n=k*p → p < 8*k+4
  · exact remaining n hn even small test
  push_neg at small
  obtain ⟨p,k,hp,eq,large⟩ := small
  subst n
  have div := (show p ∣ 2*(k*p)*Nat.totient (k*p) from
    ⟨2*k*Nat.totient (k*p),by ring⟩).trans test
  rcases hp.dvd_mul.mp div with h|h
  · apply (localTest p _ k hp large (Or.inl ?_) h (by omega)).1
    rw [Nat.sub_add_cancel (by omega)]; ring
  · have bad := (localTest p _ k hp large (Or.inr (by ring)) h (by omega)).2
    rw [Nat.mul_assoc] at bad
    omega

end OMA.R_mo_461219_R1_H1_R1
