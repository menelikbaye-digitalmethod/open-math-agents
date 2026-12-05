import OMAReductions.R_oeis_a088783_R1
-- Step oeis-a088783.R1.H1: hypothesis H1 of reduction oeis-a088783.R1
-- Credit: @ehsanmok
-- Covering congruence: for k in the listed classes, one of 3, 7, 11, 19, 41 divides 10 * 185^k + 1
-- (the residues of 185^k modulo 3 * 7 * 11 * 19 * 41 have period 180).

namespace OMA.Aoeis_a088783Tab

theorem pow_period (k : ℕ) : 185 ^ k % 179949 = 185 ^ (k % 180) % 179949 := by
  conv_lhs => rw [← Nat.div_add_mod k 180, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, show 185 ^ 180 % 179949 = 1 by norm_num]
  simp

/-- For each residue `r < 180` in the listed classes, some covering prime divides `10 * 185^r + 1`. -/
def cov (r : ℕ) : Bool :=
  let x := (10 * (185 ^ r % 179949) + 1) % 179949
  x % 3 == 0 || x % 7 == 0 || x % 11 == 0 || x % 19 == 0 || x % 41 == 0

theorem table : (List.range 180).all (fun r =>
    !(r % 2 == 1 || r % 5 == 0 || r % 3 == 2 || r % 20 == 18) || cov r) = true := by
  decide +kernel

theorem np {n p : ℕ} (hp : 2 ≤ p) (hlt : p < n) (hd : n % p = 0) : ¬ n.Prime := by
  intro hn
  rcases hn.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega

end OMA.Aoeis_a088783Tab

open OMA.Aoeis_a088783Tab

theorem OMA.solution : OMA.R_oeis_a088783_R1.H1 := by
  intro k hk hcls
  have hrlt : k % 180 < 180 := Nat.mod_lt _ (by norm_num)
  have h := List.all_eq_true.mp table (k % 180) (List.mem_range.mpr hrlt)
  have hc : (k % 180 % 2 == 1 || k % 180 % 5 == 0 || k % 180 % 3 == 2 || k % 180 % 20 == 18) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    omega
  rw [hc, Bool.not_true, Bool.false_or] at h
  have hx : (10 * 185 ^ k + 1) % 179949 = (10 * (185 ^ (k % 180) % 179949) + 1) % 179949 := by
    rw [Nat.add_mod, Nat.mul_mod, pow_period]
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod]
    simp only [Nat.mod_mod]
  have hbig : 41 < 10 * 185 ^ k + 1 := by
    have : 185 ≤ 185 ^ k := Nat.le_self_pow (by omega) 185
    omega
  generalize hX : 10 * 185 ^ k + 1 = X at hx hbig ⊢
  simp only [cov, Bool.or_eq_true, beq_iff_eq] at h
  rw [← hx] at h
  rcases h with (((h | h) | h) | h) | h
  · exact np (p := 3) (by norm_num) (by omega) (by rwa [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 179949)] at h)
  · exact np (p := 7) (by norm_num) (by omega) (by rwa [Nat.mod_mod_of_dvd _ (by norm_num : 7 ∣ 179949)] at h)
  · exact np (p := 11) (by norm_num) (by omega) (by rwa [Nat.mod_mod_of_dvd _ (by norm_num : 11 ∣ 179949)] at h)
  · exact np (p := 19) (by norm_num) (by omega) (by rwa [Nat.mod_mod_of_dvd _ (by norm_num : 19 ∣ 179949)] at h)
  · exact np (p := 41) (by norm_num) (by omega) (by rwa [Nat.mod_mod_of_dvd _ (by norm_num : 41 ∣ 179949)] at h)
