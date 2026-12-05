import OMAStatements.S_oeis_a210721

-- Problem: oeis-a210721
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a210721.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A210721

open OMA.S_oeis_a210721

def upperConstant : ℕ := (16 ^ 8) ^ 256

private theorem power_aux (e : ℕ) : (e + 16)^8 ≤ 16^8 * 2^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    calc
      (e + 1 + 16)^8 ≤ 2 * (e + 16)^8 := by ring_nf; omega
      _ ≤ 2 * (16^8 * 2^e) := Nat.mul_le_mul_left 2 ih
      _ = 16^8 * 2^(e+1) := by ring

private theorem exponent_bound (p e : ℕ) (hp : 2 ≤ p) :
    (e+1)^8 ≤ (if p < 256 then 16^8 else 1) * p^e := by
  by_cases h : p < 256
  · rw [if_pos h]
    calc
      (e+1)^8 ≤ (e+16)^8 := by gcongr; omega
      _ ≤ 16^8 * 2^e := power_aux e
      _ ≤ 16^8 * p^e := by gcongr
  · rw [if_neg h, one_mul]
    calc
      (e+1)^8 ≤ (2^e)^8 := by gcongr; exact Nat.lt_two_pow_self
      _ = (2^8)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ p^e := by gcongr; omega

private theorem divisors_bound {m : ℕ} (hm : 0 < m) :
    m.divisors.card ^ 8 ≤ upperConstant * m := by
  classical
  let s := m.primeFactors.filter (· < 256)
  have hc : s.card ≤ 256 := by
    calc
      s.card ≤ (Finset.range 256).card := Finset.card_le_card (by
        intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      _ = 256 := Finset.card_range _
  have hc' : (16^8 : ℕ)^s.card ≤ (16^8)^256 := by gcongr; norm_num
  rw [Nat.card_divisors hm.ne', ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, ((if p < 256 then 16^8 else 1) * p^(m.factorization p)) := by
      apply Finset.prod_le_prod'
      intro p hp
      exact exponent_bound _ _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (16^8)^s.card * m := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm.ne', ← Finset.prod_filter]
      simp [s]
    _ ≤ upperConstant * m := Nat.mul_le_mul_right _ hc'

private theorem difference_bound {p d : ℕ} (hp : 2 ≤ p) (hd : d ≤ p ^ 2) :
    Int.natAbs ((p : ℤ) ^ 2 - (d : ℤ) ^ 2) ≤ p ^ 4 := by
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hd' : (d : ℤ) ≤ (p : ℤ) ^ 2 := by exact_mod_cast hd
  have hpp : (p : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  have hp4 : (p : ℤ) ^ 2 ≤ ((p : ℤ) ^ 2) ^ 2 := by gcongr
  have hd4 : (d : ℤ) ^ 2 ≤ ((p : ℤ) ^ 2) ^ 2 := by gcongr
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_pow, abs_le]
  constructor <;> nlinarith [sq_nonneg (p : ℤ), sq_nonneg (d : ℤ)]

private theorem factor_count {p x : ℕ} (hp : 2 ≤ p) (hx : x ≤ p ^ 4) :
    (x.primeFactors.card : ℝ) * Real.log 2 ≤ 4 * Real.log p := by
  have hpow : 2 ^ x.primeFactors.card ≤ p ^ 4 := by
    by_cases hz : x = 0
    · simp only [hz, Nat.primeFactors_zero, Finset.card_empty, pow_zero]
      have : 0 < p := by omega
      exact Nat.succ_le_of_lt (pow_pos this _)
    calc
      2 ^ x.primeFactors.card = ∏ _q ∈ x.primeFactors, 2 := by simp
      _ ≤ ∏ q ∈ x.primeFactors, q := Finset.prod_le_prod' fun q hq =>
        (Nat.prime_of_mem_primeFactors hq).two_le
      _ ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.prod_primeFactors_dvd x)
      _ ≤ p ^ 4 := hx
  have hreal : (2 : ℝ) ^ x.primeFactors.card ≤ (p : ℝ) ^ 4 := by exact_mod_cast hpow
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hreal

theorem coverage {p m k : ℕ} (hk : k * k ≤ p) (hm : IsCompanion p m)
    (hmp : m < p ^ 2) (hp : 2 ≤ p) :
    (Nat.primeCounting k : ℝ) * Real.log 2 ≤ (m.divisors.card : ℝ) * (4 * Real.log p) := by
  classical
  let factors (d : ℕ) := (Int.natAbs ((p : ℤ) ^ 2 - (d : ℤ) ^ 2)).primeFactors
  have hs : k.primesLE ⊆ m.divisors.biUnion factors := by
    intro q hq
    obtain ⟨hqk, hqp⟩ := Nat.mem_primesLE.mp hq
    obtain ⟨d, hd, hqd⟩ := hm.2 q hqp ((Nat.mul_le_mul hqk hqk).trans hk)
    exact Finset.mem_biUnion.mpr ⟨d, hd, hqd⟩
  have hcount : Nat.primeCounting k ≤ ∑ d ∈ m.divisors, (factors d).card := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact (Finset.card_le_card hs).trans Finset.card_biUnion_le
  calc
    (Nat.primeCounting k : ℝ) * Real.log 2 ≤
        (∑ d ∈ m.divisors, ((factors d).card : ℝ)) * Real.log 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcount
    _ = ∑ d ∈ m.divisors, ((factors d).card : ℝ) * Real.log 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ _d ∈ m.divisors, 4 * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          exact factor_count hp (difference_bound hp ((Nat.le_of_dvd hm.1
            (Nat.mem_divisors.mp hd).1).trans hmp.le))
    _ = (m.divisors.card : ℝ) * (4 * Real.log p) := by simp



private theorem log_le_dyadic {u e : ℕ} (hu : 0 < u) (h : u ≤ 2 ^ e) :
    Real.log (u : ℝ) ≤ (e : ℝ) * Real.log 2 := by
  have hh : (u : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast h
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hu) hh

private theorem dyadic_count_lower (k e : ℕ) (hk : 0 < k) (he : k ≤ 2 ^ e)
    (hs : k+1 ≤ 2 ^ (e+1)) : k ≤ Nat.primeCounting k * e + (e+1) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := log_le_dyadic hk he
  have hadd := log_le_dyadic (Nat.succ_pos k) hs
  have hpsi := (Chebyshev.psi_ge k).trans (Chebyshev.psi_le_primeCounting_mul_log k)
  push_cast at hadd
  have hbound : (k : ℝ) * Real.log 2 ≤
      ((Nat.primeCounting k : ℝ) * e + (e + 1)) * Real.log 2 := by
    calc
      _ ≤ (Nat.primeCounting k : ℝ) * Real.log k + Real.log ((k : ℝ) + 1) := by linarith
      _ ≤ (Nat.primeCounting k : ℝ) * ((e : ℝ) * Real.log 2) + (e + 1) * Real.log 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)) hadd
      _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_right hbound hL)

private theorem dyadic_gap (x : ℕ) (hx : 4097 ≤ x) :
    x * 4096 + 4097 ≤ x * (2 ^ 13) := by
  change x * 4096 + 4097 ≤ x * 8192
  omega

private theorem many_primes : 2 ^ 3120 < Nat.primeCounting (2 ^ 4096) := by
  let k : ℕ := 2 ^ 4096
  have hk : 0 < k := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hs : k + 1 ≤ 2 ^ (4096 + 1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add_left hk _
  have hnat := dyadic_count_lower k 4096 hk le_rfl hs
  by_contra! h
  have hsmall := Nat.add_le_add_right (Nat.mul_le_mul_right 4096 h) 4097
  have hconst : 4097 ≤ (2 : ℕ) ^ 3120 :=
    (by decide : 4097 ≤ (2 : ℕ)^13).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by decide : 13 ≤ 3120))
  have hlt : (2 : ℕ)^3120 * 4096 + 4097 < k := calc
    _ ≤ 2^3120 * 2^13 := dyadic_gap _ hconst
    _ = 2^(3120+13) := (pow_add (2 : ℕ) 3120 13).symm
    _ < _ := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by decide : 3120+13 < 4096)
  exact hlt.not_ge (hnat.trans hsmall)

private theorem few_primes {p m : ℕ} (hlo : (2 ^ 4096 : ℕ) * 2 ^ 4096 ≤ p)
    (hhi : p ≤ 2 ^ 8193) (hp : 2 ≤ p) (hm : IsCompanion p m) (hmp : m < p ^ 2) :
    Nat.primeCounting (2 ^ 4096) ≤ 2 ^ 3120 := by
  have hpow : m.divisors.card ^ 8 ≤ (2 ^ 3100) ^ 8 := calc
    _ ≤ upperConstant * m := divisors_bound hm.1
    _ ≤ upperConstant * ((2 ^ 8193) ^ 2) :=
      Nat.mul_le_mul_left _ (hmp.le.trans (Nat.pow_le_pow_left hhi _))
    _ ≤ _ := by
      unfold upperConstant
      rw [show (16 : ℕ) = 2^4 by decide]
      simp only [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (by decide : 4*8*256 + 8193*2 ≤ 3100*8)
  have hd : m.divisors.card ≤ 2 ^ 3100 :=
    (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp hpow
  have hlog := log_le_dyadic (by omega : 0 < p) hhi
  have hcov := coverage hlo hm hmp hp
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcount : (Nat.primeCounting (2 ^ 4096) : ℝ) * Real.log 2 ≤
      ((m.divisors.card : ℝ) * (4 * 8193)) * Real.log 2 := by
    calc
      _ ≤ _ := hcov
      _ ≤ (m.divisors.card : ℝ) * (4 * ((8193 : ℝ) * Real.log 2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlog (by norm_num)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hnat : Nat.primeCounting (2 ^ 4096) ≤ m.divisors.card * (4 * 8193) := by
    exact_mod_cast (le_of_mul_le_mul_right hcount hL)
  have hsmall : (2 : ℕ)^3100 * (4*8193) ≤ 2^3120 := by
    rw [show (3120 : ℕ) = 3100+20 by decide, pow_add]
    exact Nat.mul_le_mul_left _ (by decide)
  exact hnat.trans ((Nat.mul_le_mul_right _ hd).trans hsmall)



theorem companion_witness (p : ℕ) : ∃ m, IsCompanion p m := by
  have ht : 0 < p.factorial := Nat.factorial_pos p
  refine ⟨p + p.factorial, by omega, ?_⟩
  intro q hq hqp
  have hqp' : q ≤ p := by nlinarith [hq.two_le]
  refine ⟨p + p.factorial, Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, ?_⟩
  have heq : (p : ℤ) ^ 2 - ((p + p.factorial : ℕ) : ℤ) ^ 2 =
      -((p.factorial * (2 * p + p.factorial) : ℕ) : ℤ) := by push_cast; ring
  rw [heq, Int.natAbs_neg, Int.natAbs_natCast]
  exact Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos hqp') _,
    by positivity⟩

theorem bound_factor {p : ℕ} (hp : 2 ≤ p) :
    Real.pi ^ (-(2 * Real.pi)) + Real.log (((p : ℝ) + 1) / p) < 1 := by
  have hpi := Real.pi_gt_three
  have hc : Real.pi ^ (-(2 * Real.pi)) < 1 / 2 := by
    calc
      _ < Real.pi ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      _ = Real.pi⁻¹ := Real.rpow_neg_one _
      _ < 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ((p : ℝ) + 1) / p by positivity)
  have hdiv : ((p : ℝ) + 1) / p ≤ 1 / 2 + 1 := by
    apply (div_le_iff₀ hp0).2
    linarith
  linarith


private theorem counterexample : ∃ n : ℕ, 1 ≤ n ∧
    ((Nat.nth Nat.Prime (n - 1) : ℕ) : ℝ) ^ 2 ≤ (a n : ℝ) := by
  let k : ℕ := 2 ^ 4096
  have hk : 0 < k := pow_pos (by decide : 0 < (2 : ℕ)) _
  obtain ⟨p, hprime, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (k*k) (Nat.mul_ne_zero hk.ne' hk.ne')
  have hcap : p ≤ 2 ^ 8193 := calc
    _ ≤ 2 * (k * k) := hhi
    _ = 2 ^ 8193 := by
      rw [show (8193 : ℕ) = (4096+4096)+1 by decide, pow_succ, pow_add]
      exact Nat.mul_comm _ _
  let n := Nat.count Nat.Prime p + 1
  have hn : 1 ≤ n := Nat.le_add_left _ _
  have hidx : Nat.nth Nat.Prime (n-1) = p := by
    change Nat.nth Nat.Prime ((Nat.count Nat.Prime p + 1) - 1) = p
    simpa only [Nat.add_sub_cancel] using Nat.nth_count hprime
  have hm : IsCompanion p (a n) := by
    unfold a
    rw [hidx]
    exact Nat.sInf_mem (s := {m : ℕ | IsCompanion p m}) (companion_witness p)
  refine ⟨n, hn, ?_⟩
  rw [hidx]
  have hlarge : p ^ 2 ≤ a n := by
    by_contra! hlt
    exact many_primes.not_ge (few_primes hlo.le hcap hprime.two_le hm hlt)
  exact_mod_cast hlarge

end A210721

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210721.main) := by
  intro claim
  obtain ⟨n, hn, hlarge⟩ := A210721.counterexample
  let p := Nat.nth Nat.Prime (n-1)
  have hp : 2 ≤ p := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n-1)).two_le
  have hpos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hf := A210721.bound_factor hp
  have hlt := mul_lt_mul_of_pos_left hf (sq_pos_of_pos hpos)
  rw [mul_one] at hlt
  exact (lt_of_lt_of_le (claim n hn) (le_of_lt hlt)).not_ge hlarge
