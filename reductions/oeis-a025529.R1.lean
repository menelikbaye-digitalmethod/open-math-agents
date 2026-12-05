import OMAStatements.S_oeis_a025529
import Mathlib

/-!
For the scaled harmonic sum, the exact contribution of clearing denominators
at p is log_p(m), rounded down. The 2- and 3-adic estimates below eliminate
all even n and all multiples of 9 from the converse in A025529.
-/

namespace OMA.R_oeis_a025529_R1

open OMA.S_oeis_a025529

def H1 : Prop := ∀ p e : ℕ, p.Prime → 3 < p → 2 ≤ e →
    padicValRat p (harmonic (p ^ e - 1)) < (e : ℤ) + 1

def H2 : Prop := ∀ n : ℕ, 3 < n → ¬ 2 ∣ n → ¬ 9 ∣ n → ¬ IsPrimePow n →
    ∃ p ∈ n.primeFactors, padicValRat p (harmonic (n - 1)) + (Nat.log p (n - 1) : ℤ) <
      2 * (n.factorization p : ℤ)

lemma scaled (m : ℕ) : (a m : ℚ) = (Nat.lcmUpto m : ℚ) * harmonic m := by
  unfold a
  push_cast
  calc
    _ = ∑ k ∈ Finset.Icc 1 m, (Nat.lcmUpto m : ℚ) * (k : ℚ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hd : k ∣ Nat.lcmUpto m := Finset.dvd_lcm (f := id) hk
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      change ((Nat.lcmUpto m / k : ℕ) : ℚ) = _
      rw [Nat.cast_div hd hk0, div_eq_mul_inv]
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      have endpoints : Finset.Icc 1 m = Finset.Ico 1 (m+1) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [endpoints, Finset.sum_Ico_eq_sum_range]
      simp [harmonic, add_comm]

lemma local_value (m p : ℕ) (hm : m ≠ 0) (hp : p.Prime) :
    (padicValNat p (a m) : ℤ) = padicValRat p (harmonic m) + Nat.log p m := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hL : (Nat.lcmUpto m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero _)
  rw [← padicValRat.of_nat, scaled, padicValRat.mul hL (harmonic_pos hm).ne',
    padicValRat.of_nat, ← Nat.factorization_def _ hp, Nat.factorization_lcmUpto m hp, add_comm]

lemma local_lower {n p : ℕ} (hn : 3 < n) (hp : p.Prime) (sq : n^2 ∣ a (n-1)) :
    2 * (n.factorization p : ℤ) ≤ padicValRat p (harmonic (n-1)) + Nat.log p (n-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hm : n-1 ≠ 0 := by omega
  have hapos : (0 : ℚ) < a (n-1) := by
    rw [scaled]
    exact mul_pos (by exact_mod_cast Nat.lcmUpto_pos _) (harmonic_pos hm)
  have ha : a (n-1) ≠ 0 := by exact_mod_cast hapos.ne'
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega : n ≠ 0)) ha).mpr sq p
  rw [Nat.factorization_def _ hp, padicValNat.pow, Nat.factorization_def _ hp] at h
  rw [← local_value _ _ hm hp, Nat.factorization_def _ hp]
  exact_mod_cast h

/-
The following two 3-adic harmonic estimates are adapted from the repository's
proof of OeisA110566.conjecture (original PR 2986, shorter proof in PR 11549).
-/
lemma remainder_three (n : ℕ) : 0 ≤ padicValRat 3 (harmonic n - harmonic (n / 3) / 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hd : 3 ∣ n + 1
    · have hn : (n + 1 : ℚ) = 3 * ((n / 3 : ℕ) + 1 : ℚ) := by
        exact_mod_cast (by omega : n + 1 = 3 * (n / 3 + 1))
      rw [show (n + 1) / 3 = n / 3 + 1 by omega, harmonic_succ, harmonic_succ]
      convert ih using 1; congr 1; push_cast; rw [hn, mul_inv_rev]; ring
    · rw [show (n + 1) / 3 = n / 3 by omega, harmonic_succ,
        show harmonic n + ((n + 1 : ℕ) : ℚ)⁻¹ - harmonic (n / 3) / 3 =
          (harmonic n - harmonic (n / 3) / 3) + ((n + 1 : ℕ) : ℚ)⁻¹ by ring]
      by_cases hz : (harmonic n - harmonic (n / 3) / 3) + ((n + 1 : ℕ) : ℚ)⁻¹ = 0
      · rw [hz]; simp
      · refine le_trans (le_min ih ?_) (padicValRat.min_le_padicValRat_add hz)
        rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]; simp

lemma bound_three (n : ℕ) (hn : 27 ≤ n) : padicValRat 3 (harmonic n) + Nat.log 3 n ≤ 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h81 : n < 81
    · interval_cases n <;> decide +kernel
    have prev := ih (n / 3) (by omega) (by omega)
    have lg : 3 ≤ Nat.log 3 (n / 3) := Nat.le_log_of_pow_le (by decide) (by omega)
    have qpos := (harmonic_pos (by omega : n / 3 ≠ 0)).ne'
    have hv : padicValRat 3 (harmonic (n / 3) / 3) = padicValRat 3 (harmonic (n / 3)) - 1 := by
      rw [padicValRat.div qpos (by norm_num), show padicValRat 3 3 = 1 by decide +kernel]
    let R := harmonic n - harmonic (n / 3) / 3
    have he : harmonic n = harmonic (n / 3) / 3 + R := by dsimp [R]; ring
    have vr : 0 ≤ padicValRat 3 R := remainder_three n
    have step : padicValRat 3 (harmonic n) = padicValRat 3 (harmonic (n / 3)) - 1 := by
      rw [he]; by_cases hz : R = 0
      · simpa [hz] using hv
      · rw [padicValRat.add_eq_of_lt (he ▸ (harmonic_pos (by omega : n ≠ 0)).ne')
          (div_ne_zero qpos (by norm_num)) hz (by omega), hv]
    have := Nat.log_div_base 3 n
    omega

lemma exclude_two {n : ℕ} (hn : 3 < n) (sq : n^2 ∣ a (n-1)) : ¬ 2 ∣ n := by
  intro h
  have bound := local_lower hn Nat.prime_two sq
  rw [padicValRat_two_harmonic, Nat.factorization_def _ Nat.prime_two] at bound
  have := one_le_padicValNat_of_dvd (by omega : n ≠ 0) h
  omega

lemma exclude_nine {n : ℕ} (hn : 3 < n) (sq : n^2 ∣ a (n-1)) : ¬ 9 ∣ n := by
  intro h9
  by_cases small : n < 28
  · rcases (show n = 9 ∨ n = 18 ∨ n = 27 by omega) with rfl | rfl | rfl <;>
      revert sq <;> decide +kernel
  have ord := (Nat.factorization_le_iff_dvd (by decide : 9 ≠ 0) (by omega : n ≠ 0)).mpr h9 3
  have v9 : (9 : ℕ).factorization 3 = 2 := Nat.factorization_pow_self (n := 2) Nat.prime_three
  rw [v9] at ord
  have upper := bound_three (n-1) (by omega)
  have lower := local_lower hn Nat.prime_three sq
  omega

lemma log_pred_prime_pow {p j : ℕ} (hp : p.Prime) :
    Nat.log p (p ^ (j + 1) - 1) = j := by
  have strict : p ^ j < p ^ (j+1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a025529.main := by
  intro powers mixed n hn sq
  have odd := exclude_two hn sq
  have nine := exclude_nine hn sq
  by_contra composite
  by_cases pp : IsPrimePow n
  · obtain ⟨p, e, hp, he, eqn⟩ := (isPrimePow_nat_iff n).mp pp
    cases e with
    | zero => omega
    | succ j =>
      have hj : 0 < j := by
        by_contra! hz
        have : n = p := by simpa [show j = 0 by omega] using eqn.symm
        exact composite (this ▸ hp)
      have hpd : p ∣ n := eqn ▸ dvd_pow_self p (by omega : j+1 ≠ 0)
      have hp2 : p ≠ 2 := fun eq => odd (eq ▸ hpd)
      have hp3 : p ≠ 3 := by
        rintro rfl
        apply nine
        rw [← eqn]
        exact pow_dvd_pow 3 (by omega : 2 ≤ j+1)
      have hplarge : 3 < p := by have := hp.two_le; omega
      have upper := powers p (j+1) hp hplarge (by omega)
      have lower := local_lower hn hp sq
      rw [← eqn, Nat.factorization_pow_self hp, log_pred_prime_pow hp] at lower
      omega
  · obtain ⟨p, hp, upper⟩ := mixed n hn odd nine pp
    exact (not_lt_of_ge (local_lower hn (Nat.prime_of_mem_primeFactors hp) sq)) upper

end OMA.R_oeis_a025529_R1
