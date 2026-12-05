import OMAReductions.R_OeisA218656_conjecture_2_R1

/-!
# A sieve and a semiprime bound for the odd-sum partitions
-/

-- Reduction OeisA218656.conjecture_2.R1.H2.R2 of step OeisA218656.conjecture_2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA218656_conjecture_2_R1_H2_R2

private def candidate (n x : ℕ) : ℕ :=
  x ^ 2 + (2 * n + 1 - x) ^ 2

private def sieveLimit (n : ℕ) : ℕ :=
  n + n / 2

private def cutoffCount (n : ℕ) : ℕ :=
  n / (n.log2 * n.log2.sqrt)

private def survivors (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun x => sieveLimit n < (candidate n x).minFac

open scoped Classical in
private noncomputable def largeSemiprimes (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun x =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ sieveLimit n < p ∧ sieveLimit n < q ∧
      candidate n x = p * q

/-- Lower bound for the count after sieving by primes at most ⌊3n/2⌋. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → cutoffCount n < (survivors n).card

/-- Upper bound for the count of candidates equal to products of two primes above ⌊3n/2⌋. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → (largeSemiprimes n).card ≤ cutoffCount n

private theorem factor_large_composite {n m : ℕ} (hm : 2 ≤ m)
    (hbound : m < (n + 1) ^ 3) (hrough : n < m.minFac) (hcomposite : ¬m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ n < q ∧ m = p * q := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hproper : p < m := (Nat.not_prime_iff_minFac_lt hm).mp hcomposite
  obtain ⟨q, hmul : m = p * q⟩ := Nat.minFac_dvd m
  have hq : 2 ≤ q := by
    by_contra! h
    have hle : p * q ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
    rw [← hmul, mul_one] at hle
    exact (not_le_of_gt hproper) hle
  have large_of_dvd (d : ℕ) (hd : 2 ≤ d) (hdq : d ∣ q) : n < d := by
    apply hrough.trans_le (Nat.minFac_le_of_dvd hd ?_)
    rw [hmul]
    exact dvd_mul_of_dvd_right hdq p
  have hqprime : q.Prime := by
    by_contra h
    have hmin : n + 1 ≤ q.minFac :=
      Nat.succ_le_of_lt
        (large_of_dvd _ (Nat.minFac_prime (by omega : q ≠ 1)).two_le (Nat.minFac_dvd q))
    have hsq : (n + 1) ^ 2 ≤ q :=
      (pow_le_pow_left₀ (Nat.zero_le _) hmin 2).trans
        (Nat.minFac_sq_le_self (by omega) h)
    have hcube : (n + 1) ^ 3 ≤ m := by
      rw [pow_succ', hmul]
      exact Nat.mul_le_mul (Nat.succ_le_of_lt hrough) hsq
    exact (not_le_of_gt hbound) hcube
  exact ⟨p, q, hp, hqprime, hrough, large_of_dvd q hq dvd_rfl, hmul⟩

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_2_R1.H2 := by
  classical
  intro h1 h2 n hn
  by_contra hnone
  have hincl : survivors n ⊆ largeSemiprimes n := by
    intro x hx
    have hmem : x ∈ Finset.Icc 1 n ∧ sieveLimit n < (candidate n x).minFac :=
      Finset.mem_filter.mp hx
    obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp hmem.1
    have hnonprime : ¬(candidate n x).Prime := fun hp => hnone ⟨x, hx1, hxn, hp⟩
    have hsmall : 2 ≤ candidate n x := by
      have hy : 2 ≤ 2 * n + 1 - x := by omega
      have hsq := pow_le_pow_left₀ (Nat.zero_le _) hy 2
      norm_num at hsq
      unfold candidate
      omega
    have hbound : candidate n x < (sieveLimit n + 1) ^ 3 := calc
      candidate n x ≤ (x + (2 * n + 1 - x)) ^ 2 := by
        unfold candidate
        nlinarith [Nat.zero_le (x * (2 * n + 1 - x))]
      _ = (2 * n + 1) ^ 2 := by
        congr 1
        omega
      _ ≤ (2 * (n + 1)) ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) (by omega) 2
      _ = 4 * (n + 1) ^ 2 := by ring
      _ < (n + 1) ^ 3 := by
        rw [pow_succ' (n + 1) 2]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (Nat.succ_pos n) 2)
      _ ≤ (sieveLimit n + 1) ^ 3 := by
        apply pow_le_pow_left₀ (Nat.zero_le _) _ 3
        unfold sieveLimit
        omega
    exact Finset.mem_filter.mpr
      ⟨hmem.1, factor_large_composite hsmall hbound hmem.2 hnonprime⟩
  exact (not_le_of_gt (h1 n hn)) ((Finset.card_le_card hincl).trans (h2 n hn))

end OMA.R_OeisA218656_conjecture_2_R1_H2_R2
