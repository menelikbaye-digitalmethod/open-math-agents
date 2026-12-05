import OMAReductions.R_Erdos647_erdos_647_R3
import Mathlib

-- Step Erdos647.erdos_647.R3.H1
-- Credit: @soumynona-dev
--
-- Multiplying by one more prime at most doubles the number of divisors,
-- so a list of k primes multiplies the divisor count by at most 2^k.

theorem divisor_count_mul_prime_le (j : ℕ) {p : ℕ} (hp : p.Prime) :
    (j * p).divisors.card ≤ 2 * j.divisors.card := by
  by_cases hj : j = 0
  · simp [hj]
  let scaled := j.divisors.image (p * ·)
  have hsub : (j * p).divisors ⊆ j.divisors ∪ scaled := by
    intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    apply Finset.mem_union.mpr
    by_cases hpd : p ∣ d
    · obtain ⟨k, rfl⟩ := hpd
      have hk : k ∣ j := (mul_dvd_mul_iff_left hp.ne_zero).mp (by
        simpa only [mul_comm j p] using hdvd)
      exact Or.inr (Finset.mem_image.mpr ⟨k, Nat.mem_divisors.mpr ⟨hk, hj⟩, rfl⟩)
    · exact Or.inl (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hdvd, hj⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hscaled : scaled.card ≤ j.divisors.card := Finset.card_image_le
  omega

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R3.H1 := by
  intro u L hL
  induction L generalizing u with
  | nil =>
    simp
  | cons p t ih =>
    have hp : p.Prime := hL p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hL q (List.mem_cons_of_mem p hq)
    calc (u * (p :: t).prod).divisors.card
        = ((u * t.prod) * p).divisors.card := by
            rw [List.prod_cons, mul_comm p t.prod, ← mul_assoc]
      _ ≤ 2 * (u * t.prod).divisors.card := divisor_count_mul_prime_le _ hp
      _ ≤ 2 * (2 ^ t.length * u.divisors.card) :=
          Nat.mul_le_mul_left _ (ih u ht)
      _ = 2 ^ (t.length + 1) * u.divisors.card := by ring
      _ = 2 ^ (p :: t).length * u.divisors.card := by simp
