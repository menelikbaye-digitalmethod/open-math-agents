import OMAStatements.S_oeis_a050931

open ArithmeticFunction Complex

/-!
Proof of Mats Granvik's Möbius-sum conjecture in OEIS A050931.
The imaginary part is a nonzero constant times the Euler product
of 1 minus the real Dirichlet character modulo 3.
The principal character controls the real part when that product vanishes.
Credit: @rgoldman73-dev. Initial statement: @esracummings31-blip, PR #18997.
Current statement: @ivillar, PR #54051. The same proof is adapted to its
indicator-product sum and reversed equivalence; no competing proof code is used.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace A050931Proof

def chi : ArithmeticFunction ℤ :=
  ⟨fun n => if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0, by decide⟩

def unit3 : ArithmeticFunction ℤ :=
  ⟨fun n => if n % 3 = 0 then 0 else 1, by decide⟩

lemma chi_mul (m n : ℕ) : chi (m*n) = chi m * chi n := by
  simp only [chi, coe_mk]
  rw [Nat.mul_mod]
  have hm := Nat.mod_lt m (by decide : 0 < 3)
  have hn := Nat.mod_lt n (by decide : 0 < 3)
  interval_cases m % 3 <;> interval_cases n % 3 <;> norm_num

lemma unit3_mul (m n : ℕ) : unit3 (m*n) = unit3 m * unit3 n := by
  simp only [unit3, coe_mk]
  rw [Nat.mul_mod]
  have hm := Nat.mod_lt m (by decide : 0 < 3)
  have hn := Nat.mod_lt n (by decide : 0 < 3)
  interval_cases m % 3 <;> interval_cases n % 3 <;> norm_num

lemma chi_mult : chi.IsMultiplicative := ⟨by decide, fun {_ _} _ => chi_mul _ _⟩
lemma unit3_mult : unit3.IsMultiplicative := ⟨by decide, fun {_ _} _ => unit3_mul _ _⟩

lemma euler (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative) (n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, moebius d * f d) = ∏ p ∈ n.primeFactors, (1 - f p) := by
  have heq : (pmul moebius f) * zeta = prodPrimeFactors (fun p => 1 - f p) := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
      ((isMultiplicative_moebius.pmul hf).mul isMultiplicative_zeta.natCast)
      _ (IsMultiplicative.prodPrimeFactors _)).mpr
    intro p i hp
    rw [coe_mul_zeta_apply]
    cases i with
    | zero => simp [pmul_apply, hf.1]
    | succ i =>
      rw [Nat.sum_divisors_prime_pow hp, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
        Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hz : ∀ k : ℕ, moebius (p ^ (k+1+1)) = 0 := by
        intro k
        rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
      simp [pmul_apply, hz, hf.1, moebius_apply_prime hp]
      ring
  have h := DFunLike.congr_fun heq n
  rw [coe_mul_zeta_apply, prodPrimeFactors_apply hn] at h
  simpa only [pmul_apply] using h

noncomputable def w : ℂ := exp (2 * Real.pi * I / 3)

lemma w_cube : w ^ 3 = 1 := by
  rw [w, ← exp_nat_mul]
  convert exp_two_pi_mul_I using 1 <;> ring

lemma w_im : w.im = Real.sqrt 3 / 2 := by
  simp only [w, exp_im]
  norm_num
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

lemma w_im_pos : 0 < w.im := by rw [w_im]; positivity

lemma w_ne_one : w ≠ 1 := by
  intro h
  have := w_im_pos
  simpa [h] using this

lemma w_rel : w + w^2 = -1 := by
  have h : (w - 1) * (w^2 + w + 1) = 0 := by linear_combination w_cube
  have := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr w_ne_one)
  linear_combination this

lemma cpow_eq (k : ℕ) : (-1 : ℂ) ^ ((2 * (k : ℂ)) / 3) = w ^ k := by
  rw [cpow_def_of_ne_zero (by norm_num), log_neg_one, w,
    ← exp_nat_mul]
  congr 1
  ring

lemma power_three (k : ℕ) :
    2 * w ^ k = 2 - 3 * (unit3 k : ℂ) + (w - w^2) * (chi k : ℂ) := by
  have he : w ^ k = w ^ (k % 3) := by
    conv_lhs => rw [← Nat.mod_add_div k 3]
    rw [pow_add, pow_mul, w_cube, one_pow, mul_one]
  rw [he]
  simp only [unit3, chi, coe_mk]
  have hk := Nat.mod_lt k (by decide : 0 < 3)
  interval_cases k % 3 <;> norm_num <;> linear_combination w_rel

lemma sum_identity (n : ℕ) :
    2 * (∑ d ∈ n.divisors, (moebius d : ℂ) * w ^ d) =
      2 * ((∑ d ∈ n.divisors, moebius d : ℤ) : ℂ) -
      3 * ((∑ d ∈ n.divisors, moebius d * unit3 d : ℤ) : ℂ) +
      (w - w^2) * ((∑ d ∈ n.divisors, moebius d * chi d : ℤ) : ℂ) := by
  push_cast
  simp only [mul_sum]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  linear_combination (moebius d : ℂ) * power_three d

lemma sum_im (n : ℕ) :
    (∑ d ∈ n.divisors, (moebius d : ℂ) * w ^ d).im =
      w.im * ((∑ d ∈ n.divisors, moebius d * chi d : ℤ) : ℝ) := by
  have h := congrArg im (sum_identity n)
  have hw := congrArg im w_rel
  simp only [add_im, neg_im, one_im] at hw
  simp only [mul_im,
    intCast_re, intCast_im, sub_im, add_im,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero] at h
  norm_num at h
  rw [show (w^2).im = -w.im by linarith] at h
  simp only [im_sum, mul_im, intCast_re,
    intCast_im, zero_mul, add_zero]
  push_cast
  nlinarith

lemma chi_one_iff (p : ℕ) : chi p = 1 ↔ p % 3 = 1 := by
  simp only [chi, coe_mk]
  split_ifs <;> norm_num <;> assumption

lemma prime_mod_iff {p : ℕ} (hp : p.Prime) : p % 3 = 1 ↔ p % 6 = 1 := by
  have h2 := hp.eq_two_or_odd
  have h6 := Nat.mod_lt p (by decide : 0 < 6)
  have h3 : p % 3 = (p % 6) % 3 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)).symm
  rcases h2 with rfl | h2
  · norm_num
  · rw [h3]
    have hh : p % 2 = (p % 6) % 2 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)).symm
    interval_cases p % 6 <;> omega

lemma char_sum_zero_iff {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, moebius d * chi d) = 0 ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 6 = 1 := by
  rw [euler chi chi_mult n hn.ne', Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨p,hp,hz⟩
    obtain ⟨hpp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨p,hpp,hpn,(prime_mod_iff hpp).mp ((chi_one_iff p).mp (by omega))⟩
  · rintro ⟨p,hp,hd,hm⟩
    refine ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩,?_⟩
    rw [(chi_one_iff p).mpr ((prime_mod_iff hp).mpr hm)]
    norm_num

lemma unit_sum_zero {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n)
    (hm : p % 6 = 1) : (∑ d ∈ n.divisors, moebius d * unit3 d) = 0 := by
  rw [euler unit3 unit3_mult n hn.ne']
  apply Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)
  simp [unit3, (prime_mod_iff hp).mpr hm]

lemma moebius_sum_zero {n : ℕ} (hn : n ≠ 1) : (∑ d ∈ n.divisors, moebius d) = 0 := by
  have h := DFunLike.congr_fun moebius_mul_coe_zeta n
  rw [coe_mul_zeta_apply] at h
  simpa [hn] using h

lemma root_sum_zero_iff {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (moebius d : ℂ) * w^d) = 0 ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 6 = 1 := by
  constructor
  · intro h
    have hzero : ((∑ d ∈ n.divisors, moebius d * chi d : ℤ) : ℝ) = 0 := by
      have hi := sum_im n
      rw [h, zero_im] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left w_im_pos.ne'
    exact (char_sum_zero_iff hn).mp (by exact_mod_cast hzero)
  · intro hex
    obtain ⟨p,hp,hd,hm⟩ := hex
    have hu := unit_sum_zero hn hp hd hm
    have hc := (char_sum_zero_iff hn).mpr ⟨p,hp,hd,hm⟩
    have h1 : n ≠ 1 := fun h => hp.not_dvd_one (h ▸ hd)
    have h := sum_identity n
    rw [moebius_sum_zero h1, hu, hc] at h
    norm_num at h
    exact h

lemma original_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
      if k ∣ n then (moebius k : ℂ) * (-1 : ℂ) ^ ((2 * (k : ℂ)) / 3) else 0) =
    ∑ d ∈ n.divisors, (moebius d : ℂ) * w^d := by
  simp_rw [cpow_eq]
  rw [← Finset.sum_filter]
  congr 1

theorem candidate : ∀ m : ℕ, 1 ≤ m →
    ((∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 6 = 1) ↔
      ‖∑ k ∈ Finset.Icc 1 m,
        (if k ∣ m then ((moebius k : ℤ) : ℂ) * (-1 : ℂ) ^ ((2 * (k : ℂ)) / 3) else 0)‖ = 0) := by
  intro m hm
  rw [original_sum, norm_eq_zero]
  exact (root_sum_zero_iff (by omega)).symm


end A050931Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a050931.main := by
  intro m hm
  simpa only [OMA.S_oeis_a050931.S, ite_mul, one_mul, zero_mul] using
    (A050931Proof.candidate m hm).symm
