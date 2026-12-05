import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3

/-!
# Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R3.H1

Write `1 + q = 2 ^ v * r` (`v ≥ 5`). A prime `r ≡ 1 (mod 3)` with `r % 5 ∈ {1, 2}` is at least `7`, so `q ≥ 32 * 7 - 1 = 223`. As `2 ^ 3 ≡ 1 (mod 7)`, `2 ^ (v % 3) * r ≡ 1 + q (mod 7)`; a residue `1` would give `7 ∣ q`, impossible for a prime `q ≥ 223`.
-/

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R3
-- Credit: @SulkBash

namespace Erdos1052DyadicResidue

/-- `2 ^ t ≡ 1 (mod m)` makes `2 ^ v (mod m)` depend only on `v % t`. -/
theorem two_pow_mod_period (v m t : ℕ) (h : 2 ^ t % m = 1) : 2 ^ v % m = 2 ^ (v % t) % m := by
  calc 2 ^ v % m = (2 ^ t) ^ (v / t) * 2 ^ (v % t) % m := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ = ((2 ^ t % m) ^ (v / t) % m) * (2 ^ (v % t) % m) % m := by
        rw [Nat.mul_mod, Nat.pow_mod (2 ^ t)]
    _ = 2 ^ (v % t) % m := by
        rw [h, one_pow, ← Nat.mul_mod, one_mul]

/-- `1 + q = 2 ^ v * r` with `v = (1 + q).factorization 2 ≥ 5` when `32 ∣ 1 + q`. -/
theorem decomp (q : ℕ) (h32 : 32 ∣ 1 + q) :
    2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q ∧ 5 ≤ (1 + q).factorization 2 :=
  ⟨Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2,
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (show 2 ^ 5 ∣ 1 + q from h32)⟩

/-- A residue `1` of `2 ^ (v % t) * r` modulo `m` is a residue `1` of `1 + q`. -/
theorem residue_one {q v r m t : ℕ} (hmul : 2 ^ v * r = 1 + q) (ht : 2 ^ t % m = 1)
    (h : (2 ^ (v % t) * r) % m = 1) : (1 + q) % m = 1 := by
  rw [← hmul, Nat.mul_mod, two_pow_mod_period v m t ht, ← Nat.mul_mod]
  exact h

end Erdos1052DyadicResidue

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3.H1 := by
  intro q hqp
  dsimp only
  intro hr h32 h3 h5
  obtain ⟨hmul, hv⟩ := Erdos1052DyadicResidue.decomp q h32
  generalize ordCompl[2] (1 + q) = r at hr h3 h5 hmul ⊢
  generalize (1 + q).factorization 2 = v at hmul hv ⊢
  have hr7 : 7 ≤ r := by
    by_contra hlt
    push_neg at hlt
    interval_cases r <;> first | omega | (exfalso; norm_num at hr)
  have hpow : 32 ≤ 2 ^ v :=
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv
  have hq : 223 ≤ q := by
    have := Nat.mul_le_mul hpow hr7
    rw [hmul] at this
    omega
  refine ⟨hr7, hq, ?_⟩
  intro h
  have h1 := Erdos1052DyadicResidue.residue_one hmul (show 2 ^ 3 % 7 = 1 by norm_num) h
  have h7 : 7 ∣ q := by omega
  have := Nat.Prime.eq_one_or_self_of_dvd hqp 7 h7
  omega
