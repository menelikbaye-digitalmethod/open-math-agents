import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1

/-! A block of indices may have a common multiplier d in its divisibility tests.
If the block is long compared with d, it contains a whole window ending just
before a multiple of d and of the required small prime powers. Large primes
dividing a member of this window cannot divide d, so the multiplier cancels. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2

private lemma aligned_window (a k D : ℕ) (hD : 0 < D) :
    ∃ n : ℕ, a + k < n ∧ n ≤ a + k + D ∧ D ∣ n + 1 := by
  let x := a + k + D + 1
  have hrem := Nat.mod_lt x hD
  have heq := Nat.mod_add_div x D
  refine ⟨D * (x / D) - 1, ?_, ?_, ?_⟩
  · dsimp [x] at *
    omega
  · dsimp [x] at *
    omega
  · refine ⟨x / D, ?_⟩
    dsimp [x] at *
    omega

private lemma exclude_prime {p n i : ℕ} (hi : i ≤ n) (hip : i + 1 < p)
    (h : p ∣ n + 1) : ¬ p ∣ n - i := by
  intro hd
  rw [show n + 1 = (n-i) + (i+1) by omega] at h
  exact (Nat.not_dvd_of_pos_of_lt (by omega) hip) ((Nat.dvd_add_iff_right hd).mpr h)

/-- Removing trailing base-p zeros preserves the carry count for doubling. -/
def H1 : Prop :=
  ∀ p v u : ℕ, p.Prime →
    (p ^ v * u).centralBinom.factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * u))).filter
        (fun j => p ^ j ≤ 2 * (u % p ^ j))).card

/-- Blocks of consecutive divisibility tests with length arbitrarily large
relative to their common multiplier. The multiplier may vary with the block. -/
def H2 : Prop :=
  ∀ r : ℕ, ∃ a d : ℕ, 0 < d ∧
    ∀ j : ℕ, j < r * d → a + j + 1 ∣ d * (a + j + 1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro hcarry hblocks k hk
  let B := (2*k).factorial ^ (k+1)
  have hB : 0 < B := pow_pos (Nat.factorial_pos _) _
  obtain ⟨a, d, hd, hblock⟩ := hblocks (k+B)
  obtain ⟨n, hlo, hhi, hD⟩ := aligned_window a k (B*d) (Nat.mul_pos hB hd)
  have hsmall (p : ℕ) (hp : p.Prime) (hpB : p ≤ 2*k) : p^(k+1) ∣ n+1 :=
    (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpB) _).trans
      ((dvd_mul_right B d).trans hD)
  refine ⟨n, by omega, fun p hp hpk => hsmall p hp (by omega), ?_, ?_⟩
  · intro p hp hkp hpk i hi
    have hpN := (dvd_pow_self p (Nat.succ_ne_zero k)).trans (hsmall p hp hpk)
    rw [Nat.factorization_eq_zero_of_not_dvd (exclude_prime (by omega) (by omega) hpN)]
    exact Nat.zero_le _
  · intro p hp hpk i hi hpm
    have hpd : ¬ p ∣ d := fun h =>
      exclude_prime (by omega) (by omega) (h.trans ((dvd_mul_left d B).trans hD)) hpm
    have hklen : k ≤ k*d := Nat.le_mul_of_pos_right k hd
    have hj : n-i-a-1 < (k+B)*d := by rw [Nat.add_mul]; omega
    have hm := hblock (n-i-a-1) hj
    rw [show a + (n-i-a-1) + 1 = n-i by omega] at hm
    have hv := (Nat.factorization_le_iff_dvd (by omega : n-i ≠ 0)
      (Nat.mul_ne_zero hd.ne' (Nat.centralBinom_ne_zero _))).mpr hm p
    rw [Nat.factorization_mul hd.ne' (Nat.centralBinom_ne_zero _), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpd, zero_add] at hv
    have he := hcarry p ((n-i).factorization p) ((n-i) / p^(n-i).factorization p) hp
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd (n-i) p)] at he
    exact hv.trans he.le

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2
