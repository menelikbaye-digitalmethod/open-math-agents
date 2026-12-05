import OMAReductions.R_Brocard_brocard_conjecture_R2

/-!
# Brocard's conjecture from index 40: the twin-prime case and Legendre's conjecture

For `n ≥ 40` let `p = p_n` and `q = p_{n+1}` (`Nat.nth Nat.Prime`, so `p ≥ 40`). Both are odd,
so the gap `q - p` is even and the glue below rules out every odd gap. Two cases remain:

* `q = p + 2` (twin primes): this is H1, the step itself restricted to twin pairs.
* `q ≥ p + 4`: then `(p^2, q^2)` contains the four disjoint Legendre intervals
  `((p+i)^2, (p+i+1)^2)` for `i = 0, 1, 2, 3`, so four primes follow from H2, Legendre's
  conjecture for `m ≥ 40`. This case is proved in the glue.
-/

-- Reduction Brocard.brocard_conjecture.R2.H2.R1 of step Brocard.brocard_conjecture.R2.H2
-- Credit: @journeyseeker29-dotcom

namespace OMA.R_Brocard_brocard_conjecture_R2_H2_R1

/-- The twin-prime case: when `p_{n+1} = p_n + 2` (with `n ≥ 40`), the interval
`(p_n^2, p_{n+1}^2)` contains at least four primes. -/
def H1 : Prop := ∀ n : ℕ, 40 ≤ n →
    letI prev := n.nth Nat.Prime;
    letI next := (n+1).nth Nat.Prime;
    next = prev + 2 →
    4 ≤ ((Finset.Ioo (prev^2) (next^2)).filter Nat.Prime).card

/-- Legendre's conjecture for `m ≥ 40`: there is a prime strictly between `m^2` and `(m+1)^2`. -/
def H2 : Prop := ∀ m : ℕ, 40 ≤ m → ∃ r : ℕ, r.Prime ∧ m ^ 2 < r ∧ r < (m + 1) ^ 2

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R2.H2 := by
  intro h1 h2 n hn
  have hinf := Nat.infinite_setOf_prime
  have hp : (n.nth Nat.Prime).Prime := Nat.prime_nth_prime n
  have hq : ((n+1).nth Nat.Prime).Prime := Nat.prime_nth_prime (n+1)
  have hpq : n.nth Nat.Prime < (n+1).nth Nat.Prime := Nat.nth_strictMono hinf (by omega)
  have hle : n ≤ n.nth Nat.Prime := (Nat.nth_strictMono hinf).id_le n
  set p := n.nth Nat.Prime with hpdef
  set q := (n+1).nth Nat.Prime with hqdef
  have hp40 : 40 ≤ p := le_trans hn hle
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  rcases (show q = p + 2 ∨ p + 4 ≤ q by omega) with htwin | hwide
  · exact h1 n hn htwin
  · obtain ⟨r0, hr0, a0, b0⟩ := h2 p hp40
    obtain ⟨r1, hr1, a1, b1⟩ := h2 (p+1) (by omega)
    obtain ⟨r2, hr2, a2, b2⟩ := h2 (p+2) (by omega)
    obtain ⟨r3, hr3, a3, b3⟩ := h2 (p+3) (by omega)
    have hq2 : (p + 3 + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have c01 : r0 < r1 := lt_trans b0 a1
    have c12 : r1 < r2 := lt_trans b1 a2
    have c23 : r2 < r3 := lt_trans b2 a3
    have hsub : ({r0, r1, r2, r3} : Finset ℕ) ⊆ (Finset.Ioo (p^2) (q^2)).filter Nat.Prime := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_Ioo]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨⟨a0, by omega⟩, hr0⟩
      · exact ⟨⟨by omega, by omega⟩, hr1⟩
      · exact ⟨⟨by omega, by omega⟩, hr2⟩
      · exact ⟨⟨by omega, by omega⟩, hr3⟩
    have hcard : ({r0, r1, r2, r3} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair (by omega)]
    calc 4 = ({r0, r1, r2, r3} : Finset ℕ).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub

end OMA.R_Brocard_brocard_conjecture_R2_H2_R1
