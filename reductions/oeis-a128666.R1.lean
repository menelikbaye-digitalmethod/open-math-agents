import OMAStatements.S_oeis_a128666

/-!
# Reduction of A128666
The finite range covers orders 1 through 7. In the tail, all order dependence
in the divisibility test is in the signed binomial coefficient.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a128666_R1

open OMA.S_oeis_a128666

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 7 → ∃ p : ℕ, IsGenWilsonPrime n p

def H2 : Prop :=
  ∀ n : ℕ, 7 < n → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧
    ((p : ℤ) ^ 2 ∣ ((p - 1).factorial : ℤ) -
      (-1 : ℤ) ^ n * ((p - 1).choose (n - 1) : ℤ))

theorem factorial_divisibility_iff {n p : ℕ} (hn : 1 ≤ n) (hnp : n ≤ p)
    (hp : p.Prime) :
    ((p : ℤ) ^ 2 ∣ ((n - 1).factorial * (p - n).factorial : ℤ) - (-1) ^ n) ↔
    ((p : ℤ) ^ 2 ∣ ((p - 1).factorial : ℤ) -
      (-1 : ℤ) ^ n * ((p - 1).choose (n - 1) : ℤ)) := by
  have hchoose := Nat.choose_mul_factorial_mul_factorial
    (show n - 1 ≤ p - 1 by omega)
  rw [show p - 1 - (n - 1) = p - n by omega] at hchoose
  have hc : (p - 1).choose (n - 1) ∣ (p - 1).factorial := by
    refine ⟨(n - 1).factorial * (p - n).factorial, ?_⟩
    simpa only [Nat.mul_assoc] using hchoose.symm
  have hlt : p - 1 < p := by have := hp.pos; omega
  have hcoprime : IsCoprime ((p : ℤ) ^ 2) ((p - 1).choose (n - 1) : ℤ) :=
    ((hp.coprime_factorial_of_lt hlt).coprime_dvd_right hc).isCoprime.pow_left
  have hcast :
      ((p - 1).choose (n - 1) : ℤ) * ((n - 1).factorial : ℤ) * ((p - n).factorial : ℤ) =
        ((p - 1).factorial : ℤ) := by exact_mod_cast hchoose
  have hmul :
      ((p - 1).factorial : ℤ) - (-1 : ℤ) ^ n * ((p - 1).choose (n - 1) : ℤ) =
        (((n - 1).factorial * (p - n).factorial : ℤ) - (-1) ^ n) *
          ((p - 1).choose (n - 1) : ℤ) := by
    rw [← hcast]
    ring
  rw [hmul]
  exact ⟨fun h => dvd_mul_of_dvd_left h _, hcoprime.dvd_of_dvd_mul_right⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128666.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 7 n with hlarge | hsmall
  · obtain ⟨p, hp, hnp, hdiv⟩ := h2 n hlarge
    exact ⟨p, hp, hnp, (factorial_divisibility_iff hn hnp hp).mpr hdiv⟩
  · exact h1 n hn hsmall

end OMA.R_oeis_a128666_R1
