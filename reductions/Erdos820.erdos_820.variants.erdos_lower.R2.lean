import FormalConjectures.ErdosProblems.«820»
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

/-! A reduction of the lower bound for H to the small values of the Carmichael function. -/

-- Reduction Erdos820.erdos_820.variants.erdos_lower.R2
-- Credit: @aptimass

namespace OMA.R_Erdos820_erdos_820_variants_erdos_lower_R2

open ArithmeticFunction hiding log
open Filter Real

/-- A small-value estimate for the Carmichael function, with an extra factor
of log log log m allowed relative to the Erdős–Pomerance–Schmutz bound. -/
def H1 : Prop :=
  ∃ A > (0 : ℝ), ∃ᶠ m : ℕ in atTop,
    log (carmichael m : ℝ) ≤ A * log (log m) * log (log (log m)) ^ 2

/-- The factor of two accounts for powers of two in the modulus. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → m ∣ 2 * carmichael m * ∏ p ∈ m.primeFactors, p

theorem repeatedPrimeFactors : H2 := by
  intro m hm
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p j hp hj
  cases j with
  | zero => simp
  | succ j =>
    have pd : p ∣ m := (dvd_pow_self p (Nat.succ_ne_zero j)).trans hj
    have pr : p ∣ ∏ q ∈ m.primeFactors, q :=
      Finset.dvd_prod_of_mem (fun q : ℕ => q) (Nat.mem_primeFactors.mpr ⟨hp,pd,hm.ne'⟩)
    have lc := carmichael_dvd hj
    have jp : p^j ∣ 2 * carmichael (p^(j+1)) := by
      by_cases ht : p = 2
      · subst p
        by_cases h : j+1 ≤ 2
        · rw [carmichael_two_pow_of_le_two h, Nat.add_sub_cancel]
          exact dvd_mul_left _ _
        · rw [carmichael_two_pow_of_ne_two (by omega), ← pow_succ']
          exact dvd_of_eq (congrArg (fun t : ℕ => 2^t) (by omega))
      · rw [carmichael_pow_of_prime_ne_two _ hp ht, Nat.totient_prime_pow_succ hp]
        exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
    rw [pow_succ]
    exact Nat.mul_dvd_mul (jp.trans (Nat.mul_dvd_mul_left 2 lc)) pr

private lemma primePeriod (p : ℕ) (hp : p.Prime) : carmichael p = p-1 := by
  by_cases h : p = 2
  · subst p
    simpa using carmichael_two_pow_of_le_two (n := 1) (by decide)
  · simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h

/-- For any multiple of the unit-group exponent, each prime of the modulus
must divide at least one member of the pair attaining H. -/
private lemma radical_lt {m n : ℕ} (hn : 0 < n) (hd : carmichael m ∣ n) :
    (∏ p ∈ m.primeFactors, p) < Erdos820.H n ^ 2 := by
  obtain ⟨k,hk,hkl,hcop⟩ := Erdos820.H_spec hn
  have divides : ∀ p ∈ m.primeFactors, p ∣ k * Erdos820.H n := by
    intro p hpm
    obtain ⟨hp,pd,-⟩ := Nat.mem_primeFactors.mp hpm
    have period := (carmichael_dvd pd).trans hd
    rw [primePeriod p hp] at period
    by_contra h
    have aux (a : ℕ) (ha : ¬p ∣ a) : p ∣ a^n-1 := by
      have he := Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr ha).symm)
      rw [Nat.totient_prime hp] at he
      obtain ⟨r,hr⟩ := period
      have hpow : a^n ≡ 1 [MOD p] := by
        rw [hr,pow_mul]
        simpa using he.pow r
      have ha0 : 0 < a := Nat.pos_of_ne_zero (fun eq => ha (eq ▸ dvd_zero p))
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha0)).mp hpow.symm
    have hg := Nat.dvd_gcd (aux k fun d => h (d.mul_right _))
      (aux _ fun d => h (d.mul_left _))
    rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  have hdvd := Finset.prod_primes_dvd (k * Erdos820.H n)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) divides
  calc
    _ ≤ k * Erdos820.H n := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
    _ < Erdos820.H n ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hkl (by omega)

/-- The logarithmic cost of the modulus and the square in the product bound
are both absorbed at this scale. -/
private lemma absorbCost {A u : ℝ} (hA : 0 < A) (hu : 384*(A+2) ≤ u) :
    log 2 + (A+2)*u^3 + 2*exp (u/2) < exp u := by
  have u0 : 0 ≤ u := by linarith
  have bound := Real.pow_div_factorial_le_exp (u/2) (by positivity) 4
  norm_num [Nat.factorial] at bound
  have cost : (A+2)*u^3 ≤ exp (u/2) := by
    nlinarith only [bound,mul_le_mul_of_nonneg_right hu (pow_nonneg u0 3)]
  have big : 5 ≤ exp (u/2) := by linarith [Real.add_one_le_exp (u/2)]
  have log2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have twice : exp u = exp (u/2) * exp (u/2) := by rw [← Real.exp_add]; congr 1; ring
  rw [twice]
  nlinarith only [cost,big,log2,mul_nonneg (sub_nonneg.mpr big) (Real.exp_pos (u/2)).le]

theorem main : H1 → H2 → type_of% @Erdos820.erdos_820.variants.erdos_lower := by
  rintro ⟨A,hA,hfreq⟩ hdiv
  let c := 1/(2*(A+2))
  have c0 : 0 < c := by dsimp [c]; positivity
  refine ⟨c,c0,frequently_atTop.mpr ?_⟩
  intro N
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim₂ := Real.tendsto_log_atTop.comp lim
  obtain ⟨m,small,hm,large,atN⟩ := (hfreq.and_eventually
    ((eventually_ge_atTop 2).and ((lim₂.eventually_ge_atTop (384*(A+2))).and
      (lim.eventually_ge_atTop (N:ℝ))))).exists
  let u := log (log (m:ℝ))
  change 384*(A+2) ≤ u at large
  change (N:ℝ) ≤ log (m:ℝ) at atN
  change log (carmichael m : ℝ) ≤ A*u*log u^2 at small
  have u10 : 10 ≤ u := by linarith
  have u0 : 0 < u := by linarith
  have v1 : 1 ≤ log u := (Real.le_log_iff_exp_le u0).2 (by linarith [Real.exp_one_lt_d9])
  have v2 : 1 ≤ log u ^ 2 := by nlinarith
  have vu : log u ≤ u := by linarith [Real.log_le_sub_one_of_pos u0]
  have mpos : 0 < m := by omega
  have mR : (0:ℝ) < m := by exact_mod_cast mpos
  have lm0 : 0 < log (m:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have eu : exp u = log (m:ℝ) := Real.exp_log lm0
  have lm1 : 1 ≤ log (m:ℝ) := by linarith [Real.add_one_le_exp u]
  let t := ⌈log (m:ℝ)⌉₊
  let n := carmichael m * t
  have t0 : 0 < t := Nat.ceil_pos.mpr lm0
  have l0 : 0 < carmichael m := Nat.pos_of_dvd_of_pos (carmichael_dvd_totient m)
    (Nat.totient_pos.mpr mpos)
  have n0 : 0 < n := Nat.mul_pos l0 t0
  have nR : (0:ℝ) < n := by exact_mod_cast n0
  have tR : (0:ℝ) < t := by exact_mod_cast t0
  have lR : (0:ℝ) < carmichael m := by exact_mod_cast l0
  have tn : t ≤ n := by simpa [n] using Nat.mul_le_mul_right t l0
  have lnLower : log (m:ℝ) ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast tn)
  refine ⟨n,by exact_mod_cast atN.trans lnLower,?_⟩
  have un : u ≤ log (n:ℝ) := Real.log_le_log lm0 lnLower
  have vn := Real.log_le_log u0 un
  have vn2 : log u^2 ≤ log (log (n:ℝ))^2 := by gcongr
  have tUpper : (t:ℝ) ≤ 2*log (m:ℝ) := by
    have := Nat.ceil_lt_add_one lm0.le
    change (t:ℝ) < _ at this
    linarith
  have ltUpper := Real.log_le_log tR tUpper
  rw [Real.log_mul (by norm_num) lm0.ne'] at ltUpper
  change log (t:ℝ) ≤ log 2 + u at ltUpper
  have lnEq : log (n:ℝ) = log (carmichael m:ℝ) + log (t:ℝ) := by
    rw [show (n:ℝ) = (carmichael m : ℝ) * t by simp [n],Real.log_mul lR.ne' tR.ne']
  have log2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have lnBound : log (n:ℝ) ≤ (A+2)*u*log u^2 := by
    nlinarith only [small,lnEq,ltUpper,log2,u10,mul_le_mul_of_nonneg_left v2 u0.le]
  have hpow : (n:ℝ)^(c/log (log (n:ℝ))^2) ≤ exp (u/2) := by
    rw [Real.rpow_def_of_pos nR,Real.exp_le_exp,← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < log (log (n:ℝ))^2)).2
    calc
      _ ≤ (A+2)*u*log u^2*c := mul_le_mul_of_nonneg_right lnBound c0.le
      _ = u/2 * log u^2 := by dsimp [c]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left vn2 (by positivity)
  have rn := radical_lt (m := m) n0 (dvd_mul_right _ t)
  have hnH : 0 < Erdos820.H n := by
    obtain ⟨k,hk,hkl,-⟩ := Erdos820.H_spec n0
    omega
  have Hpos : (0:ℝ) < Erdos820.H n := by exact_mod_cast hnH
  have rpos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have product := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) l0) rpos)
    (hdiv m mpos)
  have cmp : m ≤ 2*carmichael m*Erdos820.H n^2 :=
    product.trans (Nat.mul_le_mul_left _ rn.le)
  have realCmp : (m:ℝ) ≤ 2*(carmichael m:ℝ)*(Erdos820.H n:ℝ)^2 := by exact_mod_cast cmp
  have logCmp := Real.log_le_log mR realCmp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) lR.ne',
    Real.log_pow] at logCmp
  have cube : log u^2 ≤ u^2 := by gcongr
  have lcBound : log (carmichael m:ℝ) ≤ (A+2)*u^3 := calc
    _ ≤ A*u*log u^2 := small
    _ ≤ A*u*u^2 := mul_le_mul_of_nonneg_left cube (by positivity)
    _ ≤ (A+2)*u^3 := by nlinarith only [pow_nonneg u0.le 3]
  have cost := absorbCost hA large
  apply (Real.lt_log_iff_exp_lt Hpos).1
  apply hpow.trans_lt
  norm_num only [Nat.cast_ofNat] at logCmp
  nlinarith only [logCmp,lcBound,cost,eu]

end OMA.R_Erdos820_erdos_820_variants_erdos_lower_R2
