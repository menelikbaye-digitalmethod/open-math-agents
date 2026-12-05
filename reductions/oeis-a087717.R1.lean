import OMAStatements.S_oeis_a087717
import Mathlib

/-!
Reduction oeis-a087717.R1 of A087717 (iterate x -> 2x - 1 on primes, x -> largest proper
divisor on composites; every n > 1 reaches 3 or 19).

Strong induction on n.  A composite n goes to n / minFac n, which lies in [2, n).  A prime p
goes to 2p - 1; if that is composite its least prime factor is odd, so the next value is at
most (2p - 1) / 3 < p.  If 2p - 1 is prime but 4p - 3 is composite, then for p other than 3 the
least prime factor of 4p - 3 is at least 5 (4p - 3 is odd and is congruent to p modulo 3), and
the third iterate is at most (4p - 3) / 5 < p.  The start 2 reaches 3 in one step and 3 is a
target.  What is left are the primes p for which p, 2p - 1, 4p - 3 are all prime (Cunningham
chains of the second kind of length at least 3), split by p modulo 4.
-/

namespace OMA.R_oeis_a087717_R1

open OMA.S_oeis_a087717

/-- Primes p = 1 (mod 4) with 2p - 1 and 4p - 3 prime reach 3 or 19. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 1 →
  ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19

/-- Primes p = 3 (mod 4) with 2p - 1 and 4p - 3 prime reach 3 or 19. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 3 →
  ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19

lemma step_prime (p : ℕ) (hp : p.Prime) : step p = 2 * p - 1 := by
  unfold step; rw [if_pos (Or.inr hp)]

lemma step_comp (x : ℕ) (hx : 2 ≤ x) (hc : ¬ x.Prime) : step x = x / x.minFac := by
  unfold step; rw [if_neg (by rintro (h | h) <;> [omega; exact hc h])]

/-- For composite x ≥ 2: the image x / minFac x is in [minFac x, x). -/
lemma comp_bounds (x : ℕ) (hx : 2 ≤ x) (hc : ¬ x.Prime) :
    x.minFac ≤ x / x.minFac ∧ x / x.minFac < x := by
  have hq : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hq2 := hq.two_le
  have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hc
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
  · exact Nat.div_lt_self (by omega) (by omega)

lemma minFac_ne_two (y : ℕ) (hy : y % 2 = 1) : y.minFac ≠ 2 := by
  intro h
  have := Nat.minFac_dvd y
  rw [h] at this
  omega

lemma shift (n m j : ℕ) (hj : step^[j] n = m)
    (hm : ∃ k : ℕ, step^[k] m = 3 ∨ step^[k] m = 19) :
    ∃ k : ℕ, step^[k] n = 3 ∨ step^[k] n = 19 := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨k + j, by rw [Function.iterate_add_apply, hj]; exact hk⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087717.main := by
  intro h1 h2 n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hp : n.Prime
    · by_cases hn2 : n = 2
      · subst hn2; exact ⟨1, Or.inl (by rw [Function.iterate_one, step_prime 2 Nat.prime_two])⟩
      by_cases hn3 : n = 3
      · subst hn3; exact ⟨0, Or.inl rfl⟩
      have hn5 : 5 ≤ n := by
        have := hp.two_le
        have h4 : n ≠ 4 := by rintro rfl; norm_num at hp
        omega
      have hodd : n % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hn2)
      by_cases hq1 : (2 * n - 1).Prime
      · by_cases hq2 : (4 * n - 3).Prime
        · have : n % 4 = 1 ∨ n % 4 = 3 := by omega
          rcases this with h | h
          · exact h1 n hp hq1 hq2 h
          · exact h2 n hp hq1 hq2 h
        · have hy : 2 ≤ 4 * n - 3 := by omega
          have hb := comp_bounds (4 * n - 3) hy hq2
          have hqp := Nat.minFac_prime (by omega : 4 * n - 3 ≠ 1)
          have hq2' := minFac_ne_two (4 * n - 3) (by omega)
          have hq3 : (4 * n - 3).minFac ≠ 3 := by
            intro h
            have hd := Nat.minFac_dvd (4 * n - 3)
            rw [h] at hd
            obtain ⟨c, hc⟩ := hd
            have h3 : 3 ∣ n := ⟨c - n + 1, by omega⟩
            rcases hp.eq_one_or_self_of_dvd 3 h3 with h' | h' <;> omega
          have hq4 : (4 * n - 3).minFac ≠ 4 := by
            intro h; rw [h] at hqp; norm_num at hqp
          have hq5 : 5 ≤ (4 * n - 3).minFac := by have := hqp.two_le; omega
          have hlt : (4 * n - 3) / (4 * n - 3).minFac < n := by
            have hm := Nat.mul_le_mul_left n hq5
            rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
          have e : step^[3] n = (4 * n - 3) / (4 * n - 3).minFac := by
            show step (step (step n)) = _
            rw [step_prime n hp, step_prime _ hq1, show 2 * (2 * n - 1) - 1 = 4 * n - 3 by omega,
              step_comp _ hy hq2]
          exact shift n _ 3 e (ih _ hlt (by omega))
      · have hy : 2 ≤ 2 * n - 1 := by omega
        have hb := comp_bounds (2 * n - 1) hy hq1
        have hqp := Nat.minFac_prime (by omega : 2 * n - 1 ≠ 1)
        have hq2' := minFac_ne_two (2 * n - 1) (by omega)
        have hq3 : 3 ≤ (2 * n - 1).minFac := by have := hqp.two_le; omega
        have hlt : (2 * n - 1) / (2 * n - 1).minFac < n := by
          have hm := Nat.mul_le_mul_left n hq3
          rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        have e : step^[2] n = (2 * n - 1) / (2 * n - 1).minFac := by
          show step (step n) = _
          rw [step_prime n hp, step_comp _ hy hq1]
        exact shift n _ 2 e (ih _ hlt (by omega))
    · have hb := comp_bounds n (by omega) hp
      have hq := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
      exact shift n (n / n.minFac) 1 (by rw [Function.iterate_one, step_comp n (by omega) hp])
        (ih _ hb.2 (by omega))

end OMA.R_oeis_a087717_R1
