import OMAStatements.S_mo_202423
import Mathlib

open Polynomial

private theorem prime_with_small_root (N : ℕ) :
    ∃ p a : ℕ, p.Prime ∧ N + 2 < p ∧ a < p ∧ p ∣ a ^ 2 + 1 := by
  let b := (N + 2).factorial
  have hb : 0 < b := Nat.factorial_pos _
  have hb2 : 0 < b ^ 2 := pow_pos hb _
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (n := b ^ 2 + 1) (by omega)
  have hlarge : N + 2 < p := by
    by_contra! h
    have hpd : p ∣ b := Nat.dvd_factorial hp.pos h
    have hpdsq : p ∣ b ^ 2 := dvd_pow hpd (by decide)
    have hunit : p ∣ 1 := (Nat.dvd_add_iff_right hpdsq).mpr hpb
    exact hp.ne_one (Nat.dvd_one.mp hunit)
  have hmod : (b % p) ^ 2 + 1 ≡ b ^ 2 + 1 [MOD p] :=
    ((Nat.mod_modEq b p).pow 2).add_right 1
  exact ⟨p, b % p, hp, hlarge, Nat.mod_lt _ hp.pos, (hmod.dvd_iff dvd_rfl).mpr hpb⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202423.main) := by
  classical
  intro h
  let f : Polynomial ℤ := (X ^ 2 + 1) ^ 3
  have hf (x : ℚ) : f.eval₂ (Int.castRingHom ℚ) x ≠ 0 := by
    simp [f, eval₂_pow]
    positivity
  have heval (z : ℤ) : f.eval z = (z ^ 2 + 1) ^ 3 := by
    simp [f]
  obtain ⟨N, hN⟩ := (h f hf 3 (by norm_num)).bddAbove
  obtain ⟨p, a, hp, hpN, ha, hd⟩ := prime_with_small_root N
  have haRoot : ∃ z : ℤ, z.natAbs = a ∧ ((p ^ 3 : ℕ) : ℤ) ∣ f.eval z := by
    refine ⟨a, by simp, ?_⟩
    rw [heval]
    exact_mod_cast (pow_dvd_pow_of_dvd hd 3)
  let P (r : ℕ) : Prop := ∃ z : ℤ, z.natAbs = r ∧ ((p ^ 3 : ℕ) : ℤ) ∣ f.eval z
  have hex : ∃ r, P r := ⟨a, haRoot⟩
  let r := Nat.find hex
  have hr : OMA.S_mo_202423.IsLeastRootSize f (p ^ 3) r :=
    ⟨Nat.find_spec hex, fun _ hk => Nat.find_min' hex hk⟩
  have hrp : r < p := (hr.2 haRoot).trans_lt ha
  have hr1 : 1 < r := by
    by_contra! hsmall
    obtain ⟨z, hzr, hz⟩ := hr.1
    have hzsq : z ^ 2 ≤ (1 : ℤ) ^ 2 := by
      apply Int.natAbs_le_iff_sq_le.mp
      simpa [hzr] using hsmall
    have hval : (z ^ 2 + 1) ^ 3 ≤ (2 : ℤ) ^ 3 := by
      gcongr
      norm_num at hzsq ⊢
      omega
    have hp2 : (2 : ℤ) < p := by exact_mod_cast (show 2 < p by omega)
    have hp3 : (2 : ℤ) ^ 3 < (p : ℤ) ^ 3 := by gcongr
    have hdiv : (p : ℤ) ^ 3 ≤ (z ^ 2 + 1) ^ 3 := by
      rw [heval, Nat.cast_pow] at hz
      exact Int.le_of_dvd (by positivity) hz
    exact (not_lt_of_ge (hdiv.trans hval)) hp3
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hr1)
  have hlogp : Real.log (r : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hrp.le)
  have hratio : (3 : ℝ) ≤ Real.log ((p ^ 3 : ℕ) : ℝ) / Real.log (r : ℝ) := by
    apply (le_div_iff₀ hlogr).mpr
    rw [Nat.cast_pow, Real.log_pow]
    simpa using mul_le_mul_of_nonneg_left hlogp (by norm_num : (0 : ℝ) ≤ 3)
  have hbound : p ^ 3 ≤ N := hN (show _ ∈ _ from
    ⟨⟨p, 3, hp, by decide, rfl⟩, r, hr1, hr, hratio⟩)
  have hpower : p ≤ p ^ 3 := le_self_pow₀ hp.one_le (by decide)
  omega
