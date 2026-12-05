import OMAStatements.S_oeis_a072296
import Mathlib

-- Reduction oeis-a072296.R1 of A072296: every odd number is a cototient x - phi(x).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A072296 to Goldbach-type statements
Credit: @loopstudioapp

Proved here: 1 = 2 - phi(2); an odd prime m is m^2 - phi(m^2); and for distinct primes
q, r the cototient of q r is q + r - 1. So an odd composite m (at least 9) is a cototient
once m + 1 is a sum of two distinct primes. If (m + 1)/2 is a prime q (at least 5) this
is H2. Otherwise any Goldbach representation of m + 1 (H1) has distinct parts.
-/

namespace OMA.R_oeis_a072296_R1

/-- Binary Goldbach for even numbers at least 8. -/
def H1 : Prop := ∀ m : ℕ, Even m → 8 ≤ m → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

/-- Twice a prime at least 5 is a sum of two distinct primes. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r + s = 2 * q

lemma cototient_mul {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    q * r - Nat.totient (q * r) = q + r - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hq hr).2 hne), Nat.totient_prime hq,
    Nat.totient_prime hr]
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
  have h : (a + 1) * (b + 1) = a * b + (a + b + 1) := by ring
  simp only [Nat.add_sub_cancel]
  rw [h]
  omega

lemma cototient_sq {p : ℕ} (hp : p.Prime) : p ^ 2 - Nat.totient (p ^ 2) = p := by
  rw [Nat.totient_prime_pow hp (by norm_num)]
  have hp2 := hp.two_le
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  have h : (a + 1) ^ 2 = (a + 1) ^ (2 - 1) * (a + 1 - 1) + (a + 1) := by
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072296.main := by
  intro h1 h2 m hm
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨2, by norm_num, by rw [Nat.totient_prime Nat.prime_two]⟩
  by_cases hmp : m.Prime
  · exact ⟨m ^ 2, Nat.one_le_pow _ _ hmp.pos, cototient_sq hmp⟩
  have hm9 : 9 ≤ m := by
    by_contra hlt
    push_neg at hlt
    have hm' := Nat.odd_iff.1 hm
    interval_cases m <;> first | omega | norm_num at hmp
  have hrep : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = m + 1 := by
    rcases hm with ⟨t, ht⟩
    by_cases hq : (t + 1).Prime
    · obtain ⟨r, s, hr, hs, hne, hrs⟩ := h2 (t + 1) hq (by omega)
      exact ⟨r, s, hr, hs, hne, by omega⟩
    · obtain ⟨q, r, hq', hr, hqr⟩ := h1 (m + 1) ⟨t + 1, by omega⟩ (by omega)
      refine ⟨q, r, hq', hr, ?_, hqr⟩
      rintro rfl
      exact hq (by rw [show t + 1 = q by omega]; exact hq')
  obtain ⟨q, r, hq, hr, hne, hqr⟩ := hrep
  refine ⟨q * r, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hq.ne_zero hr.ne_zero), ?_⟩
  rw [cototient_mul hq hr hne]
  omega

end OMA.R_oeis_a072296_R1
