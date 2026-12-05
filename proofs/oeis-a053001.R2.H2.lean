import OMAReductions.R_oeis_a053001_R2
import Mathlib

-- Credit: @anuragbhatnagar

namespace A053001.HarmonicComparison

open Real Filter Finset
open scoped Topology BigOperators

theorem harmonic_upper_error (n : ℕ) (hn : 0 < n) :
    (harmonic n : ℝ) - log n - eulerMascheroniConstant ≤ 1 / (2 * (n : ℝ)) := by
  let F (k : ℕ) : ℝ := (harmonic (k+1) : ℝ) - log (k+1 : ℕ) - 1/(2*(k+1 : ℕ))
  have inc : Monotone F := by
    apply monotone_nat_of_le_succ
    intro k
    let u : ℝ := k+1
    have hu : 0 < u := by dsimp [u]; positivity
    have hup : 0 < u+1 := by positivity
    have hratio : 1 ≤ (u+1)/u := (le_div_iff₀ hu).mpr (by linarith)
    have hlog := Real.self_le_sinh_iff.mpr (log_nonneg hratio)
    rw [sinh_eq, exp_neg, exp_log (div_pos hup hu), log_div hup.ne' hu.ne'] at hlog
    have htrap : log (u+1) - log u ≤ (1/u + 1/(u+1))/2 := by
      convert hlog using 1
      field_simp
      ring
    change (harmonic (k+1) : ℝ) - log (k+1 : ℕ) - 1/(2*(k+1 : ℕ)) ≤
      (harmonic ((k+1)+1) : ℝ) - log ((k+1)+1 : ℕ) - 1/(2*((k+1)+1 : ℕ))
    rw [harmonic_succ (k+1)]
    push_cast
    change (harmonic (k+1) : ℝ)-log u-1/(2*u) ≤
      (harmonic (k+1) : ℝ)+(u+1)⁻¹-log (u+1)-1/(2*(u+1))
    simp only [one_div, mul_inv_rev] at htrap ⊢
    ring_nf at htrap ⊢
    linarith
  have hlim : Tendsto F atTop (𝓝 eulerMascheroniConstant) := by
    have hmain := tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ)/(2*(k+1 : ℕ))) atTop (𝓝 0) := by
      simp only [Nat.cast_add, Nat.cast_one]
      have hinf : Tendsto (fun k : ℕ => (2 : ℝ)*(↑k+1)) atTop atTop := by
        apply Filter.Tendsto.const_mul_atTop (by norm_num)
        exact Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hinf
    simpa [F, Function.comp_def] using hmain.sub hinv
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := inc.ge_of_tendsto hlim m
  dsimp [F] at h
  linarith

theorem corrected_harmonic_error {t : ℝ} (ht : 1 ≤ t) :
    |(harmonic ⌊t⌋₊ : ℝ) - eulerMascheroniConstant * ⌊t⌋₊ / t - log t| ≤ 1/(2*t) := by
  let k := ⌊t⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa using ht)
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have ht0 : 0 < t := by linarith
  have hlo : (k:ℝ) ≤ t := Nat.floor_le ht0.le
  have hup : t ≤ (k:ℝ)+1 := (Nat.lt_floor_add_one t).le
  let g (u : ℝ) := u*((harmonic k : ℝ)-log u) - eulerMascheroniConstant*k
  have anti {u v : ℝ} (hu : (k:ℝ) ≤ u) (hv : u ≤ v) : g v ≤ g u := by
    have hupos : 0 < u := hk0.trans_le hu
    have hvpos : 0 < v := hupos.trans_le hv
    have harr : (harmonic k : ℝ) ≤ 1+log u :=
      (harmonic_le_one_add_log k).trans (by linarith [Real.log_le_log hk0 hu])
    have hlog := Real.log_le_sub_one_of_pos (div_pos hupos hvpos)
    rw [log_div hupos.ne' hvpos.ne'] at hlog
    have hm := mul_le_mul_of_nonneg_right hlog hvpos.le
    field_simp [hvpos.ne'] at hm
    dsimp [g]
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr harr)]
  have upper : g t ≤ 1/2 := by
    apply (anti (le_refl _) hlo).trans
    have h := mul_le_mul_of_nonneg_right (harmonic_upper_error k (by omega)) hk0.le
    dsimp [g]
    field_simp [hk0.ne'] at h
    linarith
  have lower : -(1/2 : ℝ) ≤ g t := by
    apply le_trans _ (anti hlo hup)
    have hh := eulerMascheroniConstant_lt_eulerMascheroniSeq' (k+1)
    simp [eulerMascheroniSeq', harmonic_succ] at hh
    have hpos : 0 < (k:ℝ)+1 := by positivity
    have h := mul_le_mul_of_nonneg_right hh.le hpos.le
    dsimp [g]
    field_simp [hpos.ne'] at h
    linarith [one_half_lt_eulerMascheroniConstant]
  change |(harmonic k : ℝ) - eulerMascheroniConstant * k/t - log t| ≤ 1/(2*t)
  rw [abs_le]
  dsimp [g] at lower upper
  constructor
  · field_simp [ht0.ne']; linarith
  · field_simp [ht0.ne']; linarith

end A053001.HarmonicComparison

namespace A053001.HarmonicComparison

open Real Finset
open scoped BigOperators

theorem sum_hyperbola (N : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N/d), g d m) =
      ∑ k ∈ Icc 1 N, ∑ d ∈ k.divisors, g d (k/d) := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨a.1*a.2, a.1⟩) (fun a _ => ⟨a.2,a.1/a.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,m⟩ h
    simp only [mem_sigma, mem_Icc] at h
    obtain ⟨⟨hd, _⟩, hm, hmn⟩ := h
    have hk := (Nat.le_div_iff_mul_le hd).mp hmn
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
    exact ⟨⟨Nat.mul_pos hd hm, by simpa [mul_comm] using hk⟩, dvd_mul_right _ _, (Nat.mul_pos hd hm).ne'⟩
  · rintro ⟨k,d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h
    obtain ⟨⟨hk, hkN⟩, hdk, _⟩ := h
    have hd := Nat.pos_of_dvd_of_pos hdk hk
    have hle := Nat.le_of_dvd hk hdk
    simp only [mem_sigma, mem_Icc]
    exact ⟨⟨hd, hle.trans hkN⟩, Nat.div_pos hle hd, Nat.div_le_div_right hkN⟩
  · rintro ⟨d,m⟩ h
    simp only [mem_sigma, mem_Icc] at h
    simp [Nat.mul_div_cancel_left _ h.1.1]
  · rintro ⟨k,d⟩ h
    simp only [mem_sigma, Nat.mem_divisors] at h
    simp [Nat.mul_div_cancel' h.2.1]
  · rintro ⟨d,m⟩ h
    simp only [mem_sigma, mem_Icc] at h
    simp [Nat.mul_div_cancel_left _ h.1.1]

/-- Finite comparison valid for every coefficient sequence, with no asymptotic input. -/
theorem weighted_log_comparison (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) :
    |(∑ d ∈ Icc 1 N, f d / d * log ((N:ℝ)/d)) -
      ∑ k ∈ Icc 1 N, (1/(k:ℝ)-eulerMascheroniConstant/N) * ∑ d ∈ k.divisors, f d| ≤
      (∑ d ∈ Icc 1 N, |f d|)/(2*N) := by
  classical
  let w (k : ℕ) : ℝ := 1/(k:ℝ)-eulerMascheroniConstant/N
  let K (d : ℕ) : ℝ := (harmonic (N/d) : ℝ)-eulerMascheroniConstant*(N/d : ℕ)/((N:ℝ)/d)
  have expand : (∑ d ∈ Icc 1 N, f d / d * K d) =
      ∑ k ∈ Icc 1 N, w k * ∑ d ∈ k.divisors, f d := by
    calc
      _ = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N/d), f d * w (d*m) := by
        apply sum_congr rfl
        intro d hd
        have hdpos : 0 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
        have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
        dsimp [K,w]
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Nat.cast_mul, Rat.cast_inv, Rat.cast_natCast, mul_sub, sum_sub_distrib,
          sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [mul_sum]
        congr 1
        · apply sum_congr rfl
          intro m hm
          field_simp
        · field_simp
      _ = _ := by
        rw [sum_hyperbola]
        apply sum_congr rfl
        intro k _
        rw [mul_sum]
        apply sum_congr rfl
        intro d hd
        rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1, mul_comm]
  change |(∑ d ∈ Icc 1 N, _) - ∑ k ∈ Icc 1 N, w k * ∑ d ∈ k.divisors, f d| ≤ _
  rw [← expand, ← sum_sub_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast h1
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht : 1 ≤ (N:ℝ)/d := (le_div_iff₀ hdpos).mpr (by exact_mod_cast (show 1*d ≤ N by simpa using h2))
  have h := corrected_harmonic_error ht
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at h
  rw [← mul_sub, abs_mul, abs_div, abs_of_pos hdpos, abs_sub_comm]
  calc
    _ ≤ |f d|/d * (1/(2*((N:ℝ)/d))) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

end A053001.HarmonicComparison

namespace A053001.BaselineCoefficients

open Finset ArithmeticFunction
open scoped ArithmeticFunction BigOperators

noncomputable def f : ArithmeticFunction ℝ :=
  ⟨fun d => if d.Coprime 30 then (liouville d : ℝ) else 0, by simp⟩

noncomputable def coeff := f * (zeta : ArithmeticFunction ℝ)

theorem coeff_sum (k : ℕ) : coeff k = ∑ d ∈ k.divisors, f d := coe_mul_zeta_apply

theorem f_mult : f.IsMultiplicative := by
  constructor
  · simp [f, liouville_apply_one]
  · intro a b _
    change (if (a*b).Coprime 30 then (liouville (a*b) : ℝ) else 0) = _
    by_cases ha : a.Coprime 30 <;> by_cases hb : b.Coprime 30 <;>
      simp [f, Nat.coprime_mul_iff_left, ha, hb, liouville_apply_mul]
    rw [if_pos ⟨ha,hb⟩, if_pos hb, if_pos ha]

theorem coeff_mult : coeff.IsMultiplicative := f_mult.mul isMultiplicative_zeta.natCast

theorem coeff_prime_pow (p e : ℕ) (hp : p.Prime) :
    coeff (p^e) = if p ∣ 30 ∨ Even e then 1 else 0 := by
  rw [coeff_sum, Nat.sum_divisors_prime_pow hp]
  by_cases hd : p ∣ 30
  · have hv (j : ℕ) : f (p^(j+1)) = 0 := by
      have hn : ¬ (p^(j+1)).Coprime 30 := by
        intro h
        exact (hp.coprime_iff_not_dvd.mp (h.coprime_dvd_left (dvd_pow_self p (by omega : j+1 ≠ 0)))) hd
      simp [f, hn]
    rw [sum_range_succ']
    simp only [hv, sum_const_zero, pow_zero, zero_add, hd, true_or, if_true]
    simp [f, liouville_apply_one]
  · have hv (j : ℕ) : f (p^j) = (-1:ℝ)^j := by
      have hc : (p^j).Coprime 30 := (hp.coprime_iff_not_dvd.mpr hd).pow_left j
      simp [f, hc, liouville_apply (pow_ne_zero j hp.ne_zero), cardFactors_apply_prime_pow hp]
    simp_rw [hv]
    rw [neg_one_geom_sum]
    rcases Nat.even_or_odd e with h|h
    · simp [hd,h, Nat.even_add_one]
    · simp [hd,h, Nat.not_even_iff_odd.mpr h]

def good (n : ℕ) := ∀ p : ℕ, p.Prime → ¬ p ∣ 30 → Even (n.factorization p)

theorem good_left {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b)
    (h : good (a*b)) : good a := by
  intro p hp h30
  by_cases hd : p ∣ a
  · have hb' : ¬ p ∣ b := hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hd)
    have hh := h p hp h30
    simpa [Nat.factorization_mul ha hb, Nat.factorization_eq_zero_of_not_dvd hb'] using hh
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem coeff_values (k : ℕ) : 0 ≤ coeff k ∧ (k ≠ 0 → good k → coeff k = 1) := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero => simp [coeff]
  | one => simp [coeff_mult.map_one]
  | prime_pow p e hp _ =>
    rw [coeff_prime_pow _ _ hp]
    constructor
    · split <;> norm_num
    · intro _ h
      by_cases hd : p ∣ 30
      · simp [hd]
      · have he := h p hp hd
        simp [hp.factorization_pow] at he
        simp [he]
  | coprime a b ha hb hc ia ib =>
    rw [coeff_mult.map_mul_of_coprime hc]
    constructor
    · exact mul_nonneg ia.1 ib.1
    · intro _ h
      have ga := good_left (by omega) (by omega) hc h
      have gb := good_left (by omega) (by omega) hc.symm (by simpa [mul_comm] using h)
      rw [ia.2 (by omega) ga, ib.2 (by omega) gb, one_mul]

theorem coeff_square (q v : ℕ) (hq : q ∣ 30) (hv : 0 < v) : coeff (q*v^2) = 1 := by
  have hq0 : q ≠ 0 := by rintro rfl; norm_num at hq
  apply (coeff_values _).2 (mul_ne_zero hq0 (pow_ne_zero _ hv.ne'))
  intro p _ hp
  have hd : ¬ p ∣ q := fun h => hp (dvd_trans h hq)
  simp [Nat.factorization_mul hq0 (pow_ne_zero _ hv.ne'), Nat.factorization_pow,
    Nat.factorization_eq_zero_of_not_dvd hd, two_mul]

end A053001.BaselineCoefficients

namespace A053001.Wheel

open Finset Real
open scoped BigOperators

/-- Integers prime to 30 in the half-open interval (a,a+k]. -/
def count (a k : ℕ) := ∑ i ∈ range k, if (a+i+1).Coprime 30 then 1 else 0

theorem count_add (a k l : ℕ) : count a (k+l) = count a k + count (a+k) l := by
  simp only [count, sum_range_add, add_assoc]

theorem count_mod_start (a k : ℕ) : count a k = count (a%30) k := by
  apply sum_congr rfl
  intro i _
  rw [show a+i+1 = (a%30+i+1)+30*(a/30) by omega]
  simp

theorem count_period (a : ℕ) : count a 30 = 8 := by
  rw [count_mod_start]
  have h : ∀ r : Fin 30, count r 30 = 8 := by decide +kernel
  exact h ⟨a%30, Nat.mod_lt _ (by decide)⟩

theorem prefix_periods (k n : ℕ) : count 0 (n+30*k) = count 0 n + 8*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+30*(k+1)=n+30*k+30 by omega, count_add, count_period, ih]
    omega

theorem prefix_bounds {t : ℝ} (ht : 0 ≤ t) :
    |(count 0 ⌊t⌋₊ : ℝ)-4*t/15| ≤ 14/15 := by
  let m := ⌊t⌋₊
  have hm0 : (m:ℝ) ≤ t := Nat.floor_le ht
  have hm1 : t ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one t).le
  have hrep : m%30+30*(m/30) = m := Nat.mod_add_div _ _
  have hc : count 0 m = count 0 (m%30)+8*(m/30) := by
    simpa only [hrep] using prefix_periods (m/30) (m%30)
  have tab : ∀ i : Fin 30, 4*(i.val+1) ≤ 15*count 0 i.val+14 ∧
      15*count 0 i.val ≤ 4*i.val+14 := by decide +kernel
  have ⟨hlo,hu⟩ := tab ⟨m%30,by omega⟩
  dsimp only at hlo hu
  change |(count 0 m : ℝ) - 4*t/15| ≤ 14/15
  have l : 4*(m+1) ≤ 15*count 0 m +14 := by omega
  have u : 15*count 0 m ≤ 4*m + 14 := by omega
  have lr : 4*((m:ℝ)+1) ≤ 15*(count 0 m:ℝ)+14 := by exact_mod_cast l
  have ur : 15*(count 0 m:ℝ) ≤ 4*(m:ℝ)+14 := by exact_mod_cast u
  rw [abs_le]
  constructor <;> linarith

theorem interval_bounds {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    |(count ⌊t⌋₊ (⌊u⌋₊-⌊t⌋₊) : ℝ) - 4*(u-t)/15| ≤ 28/15 := by
  have hn := Nat.floor_mono htu
  have hc := count_add 0 ⌊t⌋₊ (⌊u⌋₊-⌊t⌋₊)
  simp only [Nat.add_sub_of_le hn, zero_add] at hc
  have hr : (count 0 ⌊u⌋₊ : ℝ) = count 0 ⌊t⌋₊ + count ⌊t⌋₊ (⌊u⌋₊-⌊t⌋₊) := by exact_mod_cast hc
  obtain ⟨h1,h2⟩ := abs_le.mp (prefix_bounds ht)
  obtain ⟨h3,h4⟩ := abs_le.mp (prefix_bounds (ht.trans htu))
  rw [abs_le]
  constructor <;> linarith

/-- Numerator of the saving on the global error in the j-th half-unit length band. -/
def gain (j : ℕ) : ℕ := ([0,0,0,0,6,8,10,12,10,8,6,4,7,9,11,11,0,2,4,3,8,10,12,10,
  1,3,4,2,9,11,11,9,2,4,3,1,10,12,10,8] : List ℕ)[j]?.getD 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem length_table : ∀ j : Fin 40, 4 ≤ j.val → ∀ r : Fin 30,
    2*(j.val+1)+gain j.val ≤ 15*count r.val (j.val/2)+28 ∧
    15*count r.val (j.val/2+1)+gain j.val ≤ 2*j.val+28 := by
  decide +kernel

theorem count_mono (a : ℕ) {k l : ℕ} (h : k ≤ l) : count a k ≤ count a l := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [count_add]
  omega

theorem band_bound {t s : ℝ} (ht : 0 ≤ t) (j : Fin 40) (hj : 4 ≤ j.val)
    (hl : (j.val:ℝ) ≤ 2*s) (hu : 2*s < (j.val:ℝ)+1) :
    15*|(count ⌊t⌋₊ (⌊t+s⌋₊-⌊t⌋₊):ℝ)-4*s/15| + gain j.val ≤ 28 := by
  have hs : 0 ≤ s := by
    have h : 0 ≤ (j.val:ℝ) := by positivity
    linarith
  let k := ⌊t+s⌋₊-⌊t⌋₊
  have hf := Nat.floor_le ht
  have hg := Nat.floor_le (add_nonneg ht hs)
  have hF := Nat.lt_floor_add_one t
  have hG := Nat.lt_floor_add_one (t+s)
  have hm : ⌊t⌋₊ ≤ ⌊t+s⌋₊ := Nat.floor_mono (by linarith)
  have hk : (k:ℝ) = (⌊t+s⌋₊:ℝ)-(⌊t⌋₊:ℝ) := Nat.cast_sub hm
  have hjr : (j.val/2 : ℕ)*2 ≤ j.val := Nat.div_mul_le_self _ _
  have hjR : j.val < (j.val/2+1)*2 := by omega
  have lj : ((j.val/2 : ℕ):ℝ)*2 ≤ j.val := by exact_mod_cast hjr
  have uj : (j.val:ℝ) ≤ ((j.val/2:ℕ):ℝ)*2+1 := by exact_mod_cast (show j.val ≤ (j.val/2)*2+1 by omega)
  have hlow : j.val/2 ≤ k := by
    have hh : ((j.val/2:ℕ):ℝ) < (k:ℝ)+1 := by linarith
    have hnat : j.val/2 < k+1 := by exact_mod_cast hh
    omega
  have hhigh : k ≤ j.val/2+1 := by
    have hh : (k:ℝ) < ((j.val/2:ℕ):ℝ)+2 := by linarith
    have : k < j.val/2+2 := by exact_mod_cast hh
    omega
  have htab := length_table j hj ⟨⌊t⌋₊%30, by omega⟩
  simp only at htab
  have l := count_mono ⌊t⌋₊ hlow
  have u := count_mono ⌊t⌋₊ hhigh
  rw [← count_mod_start ⌊t⌋₊, ← count_mod_start ⌊t⌋₊] at htab
  have h1 : 2*((j.val:ℝ)+1)+gain j.val ≤ 15*(count ⌊t⌋₊ k:ℝ)+28 := by
    exact_mod_cast (show 2*(j.val+1)+gain j.val ≤ 15*count ⌊t⌋₊ k+28 by omega)
  have h2 : 15*(count ⌊t⌋₊ k:ℝ)+gain j.val ≤ 2*(j.val:ℝ)+28 := by
    exact_mod_cast (show 15*count ⌊t⌋₊ k+gain j.val ≤ 2*j.val+28 by omega)
  change 15*|(count ⌊t⌋₊ k:ℝ)-4*s/15| + gain j.val ≤ 28
  rcases le_or_gt (4*s/15) (count ⌊t⌋₊ k:ℝ) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  · rw [abs_of_neg (sub_neg.mpr h)]; linarith

set_option maxRecDepth 12000 in
theorem gain_total :
    (37/1000 : ℚ) ≤ ∑ j ∈ Icc 4 39, (8/15 : ℚ) * (gain j / 15) *
      (harmonic j-harmonic 4) / (j*(j+1):ℕ) := by decide +kernel

end A053001.Wheel

namespace A053001.Wheel

open Finset Real
open scoped BigOperators

theorem sum_interval (a k : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range k, g (a+i+1)) = ∑ d ∈ Ioc a (a+k), g d := by
  refine sum_bij' (fun i _ => a+i+1) (fun d _ => d-(a+1)) ?_ ?_ ?_ ?_ ?_
  all_goals intro i hi; simp only [mem_range, mem_Ioc] at * <;> omega

theorem count_card (a k : ℕ) :
    count a k = ((Ioc a (a+k)).filter (fun d => d.Coprime 30)).card := by
  have h := sum_interval a k (fun d => if d.Coprime 30 then (1:ℝ) else 0)
  simp only [sum_boole] at h
  simpa only [count, sum_boole, Nat.cast_id] using (Nat.cast_inj (R := ℝ)).mp h

theorem count_weighted_upper (N : ℕ) :
    (∑ i ∈ range N, if (i+1).Coprime 30 then log N-log (i+1:ℕ) else 0) ≤
      4*(N:ℝ)/15+(14/15)*log N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hpos : 0 < (n:ℝ)+1 := by positivity
    let w := log ((n:ℝ)+1) - log n
    have hw : 0 ≤ w := sub_nonneg.mpr (log_le_log hn' (by linarith))
    have hsmall : (n:ℝ)*w ≤ 1 := by
      have h := log_le_sub_one_of_pos (div_pos hpos hn')
      rw [log_div hpos.ne' hn'.ne'] at h
      dsimp [w]
      field_simp [hn'.ne'] at h
      linarith
    have hcount := (abs_le.mp (prefix_bounds (show 0 ≤ (n:ℝ) by positivity))).2
    simp only [Nat.floor_natCast] at hcount
    have hc : (count 0 n : ℝ) ≤ 4*n/15+14/15 := by linarith
    have hsum : (∑ i ∈ range n, if (i+1).Coprime 30 then log ((n:ℝ)+1)-log (i+1:ℕ) else 0) =
        (∑ i ∈ range n, if (i+1).Coprime 30 then log n-log (i+1:ℕ) else 0) + (count 0 n : ℝ)*w := by
      dsimp [count]
      push_cast
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [zero_add]
      split <;> simp_all only [one_mul, zero_mul, zero_add]
      dsimp [w]
      ring
    rw [sum_range_succ]
    simp only [sub_self, ite_self, add_zero, Nat.cast_succ]
    simp only [Nat.cast_add_one] at hsum ih
    rw [hsum]
    dsimp [w] at hw ⊢
    nlinarith [mul_le_mul_of_nonneg_right hc hw, hsmall]

theorem sum_log_lower (n : ℕ) (hn : 4 ≤ n) :
    (harmonic n : ℝ)-harmonic 4 ≤ log ((n:ℝ)/4) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
    have hk1 : 0 < (k:ℝ)+1 := by positivity
    have h := log_le_sub_one_of_pos (div_pos hk' hk1)
    rw [log_div hk'.ne' hk1.ne'] at h
    rw [log_div hk'.ne' (by norm_num)] at ih
    rw [harmonic_succ]
    push_cast
    rw [log_div hk1.ne' (by norm_num : (4:ℝ) ≠ 0)]
    field_simp [hk1.ne'] at h ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr ih) hk1.le]

end A053001.Wheel

namespace A053001.BaselineMass

open Finset Real ArithmeticFunction
open A053001.BaselineCoefficients A053001.HarmonicComparison A053001.Wheel

def rect := (Nat.divisors 30) ×ˢ Icc (1:ℕ) 200
def index (a : ℕ × ℕ) := a.1*a.2^2

theorem rect_injective : Set.InjOn index (rect : Set (ℕ × ℕ)) := by
  rintro ⟨q,v⟩ h ⟨r,w⟩ h' he
  simp only [rect, mem_coe, mem_product, Nat.mem_divisors, mem_Icc] at h h'
  have hq : q ≠ 0 := (Nat.pos_of_dvd_of_pos h.1.1 (by decide)).ne'
  have hr : r ≠ 0 := (Nat.pos_of_dvd_of_pos h'.1.1 (by decide)).ne'
  have h30 : Squarefree (30:ℕ) := by decide +kernel
  have sq := Squarefree.squarefree_of_dvd h.1.1 h30
  have sr := Squarefree.squarefree_of_dvd h'.1.1 h30
  change q*v^2=r*w^2 at he
  have hqr : q=r := by
    apply Nat.factorization_inj hq hr
    ext p
    have hf := congrArg (fun n : ℕ => n.factorization p) he
    simp only [Nat.factorization_mul hq (pow_ne_zero _ (by omega : v≠0)),
      Nat.factorization_mul hr (pow_ne_zero _ (by omega : w≠0)),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at hf
    have h1 := sq.natFactorization_le_one p
    have h2 := sr.natFactorization_le_one p
    omega
  subst r
  exact Prod.ext rfl (Nat.pow_left_injective (by decide : 2≠0) (Nat.mul_left_cancel (Nat.pos_of_ne_zero hq) he))

set_option maxRecDepth 12000 in
theorem reciprocals : (3935/1000 : ℚ) ≤
    (∑ q ∈ Nat.divisors 30, 1/(q:ℚ)) * (∑ v ∈ Icc (1:ℕ) 200, 1/(v:ℚ)^2) := by decide +kernel

theorem positive_mass (N : ℕ) (hN : 1200000 ≤ N) :
    (3935/1000 : ℝ) - 1600/N ≤
      ∑ k ∈ Icc 1 N, (1/(k:ℝ)-eulerMascheroniConstant/N)*coeff k := by
  classical
  let W (k : ℕ) := 1/(k:ℝ)-eulerMascheroniConstant/N
  have npos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hg : eulerMascheroniConstant ≤ 1 := by linarith [eulerMascheroniConstant_lt_two_thirds]
  have sub : rect.image index ⊆ Icc 1 N := by
    intro k hk
    obtain ⟨⟨q,v⟩,h,rfl⟩ := mem_image.mp hk
    obtain ⟨hq,hv⟩ := mem_product.mp h
    have qpos := Nat.pos_of_mem_divisors hq
    have qle := Nat.le_of_dvd (by decide : 0<30) (Nat.mem_divisors.mp hq).1
    obtain ⟨vpos,vle⟩ := mem_Icc.mp hv
    apply mem_Icc.mpr
    exact ⟨Nat.mul_pos qpos (pow_pos vpos _), (Nat.mul_le_mul qle (Nat.pow_le_pow_left vle 2)).trans hN⟩
  have mono := sum_le_sum_of_subset_of_nonneg (f := fun k => W k * coeff k) sub (by
    intro k hk _
    obtain ⟨hk,hkn⟩ := mem_Icc.mp hk
    have kp : 0 < (k:ℝ) := by exact_mod_cast hk
    apply mul_nonneg _ (coeff_values k).1
    apply sub_nonneg.mpr
    exact (div_le_div_of_nonneg_right hg npos.le).trans
      (one_div_le_one_div_of_le kp (by exact_mod_cast hkn)))
  rw [sum_image rect_injective] at mono
  have one (a : ℕ × ℕ) (ha : a ∈ rect) : coeff (index a) = 1 :=
    coeff_square _ _ (Nat.mem_divisors.mp (mem_product.mp ha).1).1 (mem_Icc.mp (mem_product.mp ha).2).1
  have simpW : (∑ a ∈ rect, W (index a)*coeff (index a)) = ∑ a ∈ rect, W (index a) :=
    sum_congr rfl (fun a ha => by rw [one a ha,mul_one])
  rw [simpW] at mono
  have sumrec : (∑ a ∈ rect, 1/(index a:ℝ)) =
      (∑ q ∈ Nat.divisors 30, 1/(q:ℝ)) * (∑ v ∈ Icc (1:ℕ) 200, 1/(v:ℝ)^2) := by
    rw [rect, sum_product, sum_mul]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    simp [index, div_eq_inv_mul, mul_comm]
  have hcard : rect.card = 1600 := by decide +kernel
  simp only [W, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, Nat.cast_ofNat, sumrec] at mono
  have hrec : (3935/1000 : ℝ) ≤
      (∑ q ∈ Nat.divisors 30, 1/(q:ℝ)) * (∑ v ∈ Icc (1:ℕ) 200, 1/(v:ℝ)^2) := by
    have hr := (Rat.cast_le (K := ℝ)).mpr reciprocals
    push_cast at hr
    exact hr
  apply le_trans _ mono
  have hγ := div_le_div_of_nonneg_right hg npos.le
  rw [div_eq_mul_inv (1600:ℝ)]
  rw [one_div] at hγ
  linarith

theorem abs_f (d : ℕ) (hd : 0 < d) : |f d| = if d.Coprime 30 then 1 else 0 := by
  change |if d.Coprime 30 then (liouville d:ℝ) else 0| = _
  split <;> simp_all [liouville_apply hd.ne',abs_pow]

theorem log_mass (N : ℕ) (hN : 1200000 ≤ N) :
    (3935/1000 : ℝ) - 1600/N - (4*N/15+14/15)/(2*N) ≤
      ∑ d ∈ Icc 1 N, f d / d * log ((N:ℝ)/d) := by
  have hn : 0 < N := by omega
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have h := (abs_le.mp (weighted_log_comparison N hn f)).1
  simp_rw [← coeff_sum] at h
  have hsum : (∑ d ∈ Icc 1 N, |f d|) = (count 0 N : ℝ) := by
    rw [sum_congr rfl (fun d hd => abs_f d (mem_Icc.mp hd).1), sum_boole, count_card]
    have he : Ioc 0 (0+N) = Icc 1 N := by
      apply Finset.ext; intro d; simp only [mem_Ioc,mem_Icc,zero_add]; omega
    rw [he]
  rw [hsum] at h
  have hp := (abs_le.mp (prefix_bounds (show 0 ≤ (N:ℝ) by positivity))).2
  rw [Nat.floor_natCast] at hp
  have hh := div_le_div_of_nonneg_right (show (count 0 N:ℝ) ≤ 4*N/15+14/15 by linarith) (by positivity : 0 ≤ 2*(N:ℝ))
  linarith [positive_mass N hN]

end A053001.BaselineMass

namespace A053001.BaselineGeometry

open Finset Real
open scoped BigOperators

def units (a b : ℕ) := (Ioc a b).filter (fun d => d.Coprime 30)
def larger (N d : ℕ) := units (N^2/d) ((N^2+2*N)/d)

theorem sum_cell (N : ℕ) (G : ℕ → ℕ → ℝ) :
    (∑ k ∈ (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30),
       ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1 < a.2), G a.1 a.2) =
    ∑ d ∈ units 0 N, ∑ m ∈ larger N d, G d m := by
  classical
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2.1,a.2.2⟩) (fun a _ => ⟨a.1*a.2, (a.1,a.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,d,m⟩ h
    simp only [mem_sigma, mem_filter, mem_Ioo, Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨⟨⟨hl,hu⟩,hc⟩,⟨rfl,hk⟩,hdm⟩ := h
    obtain ⟨hdc,hmc⟩ := Nat.coprime_mul_iff_left.mp hc
    have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hk)
    have hdN : d ≤ N := by
      by_contra! he
      have hh := Nat.mul_le_mul he (le_trans he hdm.le)
      nlinarith
    simp only [units, larger, mem_sigma, mem_filter, mem_Ioc]
    exact ⟨⟨⟨hd,hdN⟩,hdc⟩,⟨(Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using hl),
      (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)⟩,hmc⟩
  · rintro ⟨d,m⟩ h
    simp only [units, larger, mem_sigma, mem_filter, mem_Ioc] at h
    obtain ⟨⟨⟨hd,hdN⟩,hdc⟩,⟨hlo,hhi⟩,hmc⟩ := h
    have hl := (Nat.div_lt_iff_lt_mul hd).mp hlo
    have hu := (Nat.le_div_iff_mul_le hd).mp hhi
    have hdm : d < m := by
      by_contra! he
      have hh := Nat.mul_le_mul (he.trans hdN) hdN
      nlinarith
    simp only [mem_sigma, mem_filter, mem_Ioo, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨⟨by nlinarith,by nlinarith⟩,Nat.coprime_mul_iff_left.mpr ⟨hdc,hmc⟩⟩,
      ⟨trivial,(Nat.mul_pos hd (hd.trans hdm)).ne'⟩,hdm⟩
  · rintro ⟨k,d,m⟩ h
    simp only [mem_sigma, mem_filter, Nat.mem_divisorsAntidiagonal] at h
    obtain rfl := h.2.1.1
    rfl
  · rintro ⟨d,m⟩ _; rfl
  · rintro ⟨k,d,m⟩ _; rfl

theorem log_pair_error {N d m : ℕ} (hd : d ∈ units 0 N) (hm : m ∈ larger N d) :
    0 ≤ (log m-log d)/2 - log ((N:ℝ)/d) ∧
    (log m-log d)/2 - log ((N:ℝ)/d) ≤ 1/(N:ℝ) := by
  obtain ⟨hd0,hdN⟩ := mem_Ioc.mp (mem_filter.mp hd).1
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
  have hl' : N^2 < m*d := (Nat.div_lt_iff_lt_mul hd0).mp hl
  have hu' := (Nat.le_div_iff_mul_le hd0).mp hu
  have hN : 0 < (N:ℝ) := by exact_mod_cast (hd0.trans_le hdN)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd0
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hl
  have hlo : (N:ℝ)^2 < m*d := by exact_mod_cast hl'
  have hhi : (m:ℝ)*d ≤ (N:ℝ)^2+2*N := by exact_mod_cast hu'
  let x := ((m:ℝ)*d)/(N:ℝ)^2
  have hx : 1 ≤ x := (le_div_iff₀ (sq_pos_of_pos hN)).mpr (by linarith)
  have hid : (log m-log d)/2-log ((N:ℝ)/d) = log x/2 := by
    dsimp [x]
    rw [log_div hN.ne' hd'.ne', log_div (mul_ne_zero hm'.ne' hd'.ne') (pow_ne_zero _ hN.ne'),
      log_mul hm'.ne' hd'.ne', log_pow]
    ring
  rw [hid]
  refine ⟨by linarith [log_nonneg hx], ?_⟩
  have h := log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hx)
  have hbd : x ≤ 1+2/N := (div_le_iff₀ (sq_pos_of_pos hN)).mpr (by
    field_simp [hN.ne']; nlinarith [mul_le_mul_of_nonneg_right hhi hN.le])
  rw [div_eq_mul_inv (2:ℝ)] at hbd
  rw [one_div]
  linarith

end A053001.BaselineGeometry

namespace A053001.BaselineRounding

open Finset Real A053001.BaselineGeometry A053001.Wheel
open scoped BigOperators

def J := Icc (4:ℕ) 39
def tag (N d : ℕ) := 4*N/d
def creditQ (j : ℕ) : ℚ := (gain j / 15)*(harmonic j-harmonic 4)
noncomputable def credit (j : ℕ) : ℝ := creditQ j
noncomputable def err (N d : ℕ) : ℝ := ((larger N d).card:ℝ) - 4*(2*N/d)/15

theorem credit_eq (j : ℕ) : credit j = (gain j / 15:ℝ)*((harmonic j:ℝ)-harmonic 4) := by
  simp [credit,creditQ]

theorem credit_nonneg {j : ℕ} (hj : j ∈ J) : 0 ≤ credit j := by
  rw [credit_eq]
  apply mul_nonneg (by positivity)
  have mono : Monotone harmonic := monotone_nat_of_le_succ (fun n => by rw [harmonic_succ]; simp; positivity)
  exact sub_nonneg.mpr (by exact_mod_cast mono (mem_Icc.mp hj).1)

theorem units_count (a b : ℕ) (h : a ≤ b) : (units a b).card = count a (b-a) := by
  rw [count_card, Nat.add_sub_of_le h]
  rfl

theorem larger_count (N d : ℕ) : (larger N d).card =
    count ⌊(N:ℝ)^2/d⌋₊ (⌊(N:ℝ)^2/d+2*N/d⌋₊ - ⌊(N:ℝ)^2/d⌋₊) := by
  rw [← add_div]
  have h1 : (N:ℝ)^2 = (↑(N^2:ℕ):ℝ) := by push_cast; rfl
  have h2 : (N:ℝ)^2+2*N = (↑(N^2+2*N:ℕ):ℝ) := by push_cast; rfl
  rw [h2,h1]
  simp only [Nat.floor_div_natCast, Nat.floor_natCast]
  exact units_count _ _ (Nat.div_le_div_right (by omega))

theorem err_bound (N d : ℕ) : |err N d| ≤ 28/15 := by
  have t : 0 ≤ (N:ℝ)^2/d := by positivity
  have s : 0 ≤ 2*(N:ℝ)/d := by positivity
  have h := interval_bounds t (show (N:ℝ)^2/d ≤ (N:ℝ)^2/d+2*N/d by linarith)
  rw [add_sub_cancel_left] at h
  simpa only [err,larger_count] using h

theorem fiber_set (N : ℕ) {j : ℕ} (hj : j ∈ J) :
    (units 0 N).filter (fun d => tag N d=j) = units (4*N/(j+1)) (4*N/j) := by
  have hj4 := (mem_Icc.mp hj).1
  have jp : 0<j := by omega
  apply Finset.ext
  intro d
  simp only [mem_filter,units,mem_Ioc]
  unfold tag
  constructor
  · rintro ⟨⟨⟨hd,_⟩,hc⟩,he⟩
    have hu := (Nat.le_div_iff_mul_le hd).mp he.ge
    have hl := (Nat.div_lt_iff_lt_mul hd).mp (he.trans_lt (Nat.lt_succ_self j))
    exact ⟨⟨(Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mpr (by simpa [mul_comm] using hl),
      (Nat.le_div_iff_mul_le jp).mpr (by simpa [mul_comm] using hu)⟩,hc⟩
  · rintro ⟨⟨hl,hu⟩,hc⟩
    have hd : 0<d := (Nat.zero_le _).trans_lt hl
    have he := (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp hl
    have hf := (Nat.le_div_iff_mul_le jp).mp hu
    have hN : d ≤ N := by nlinarith [Nat.mul_le_mul_left d hj4]
    refine ⟨⟨⟨hd,hN⟩,hc⟩,le_antisymm ?_ ?_⟩
    · have hi := (Nat.div_lt_iff_lt_mul hd).mpr (show 4*N < (j+1)*d by simpa [mul_comm] using he)
      omega
    · apply (Nat.le_div_iff_mul_le hd).mpr
      simpa [mul_comm] using hf

theorem fiber_lower (N : ℕ) {j : ℕ} (hj : j ∈ J) :
    (4/15:ℝ)*(4*N)/(j*(j+1):ℕ)-28/15 ≤
      (((units 0 N).filter (fun d => tag N d=j)).card : ℝ) := by
  have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0<j from by have := (mem_Icc.mp hj).1; omega)
  have jr : 0 < (j:ℝ)+1 := by positivity
  let x := (4*(N:ℝ))/((j:ℝ)+1)
  let y := (4*(N:ℝ))/(j:ℝ)
  have hxy : x ≤ y := div_le_div_of_nonneg_left (by positivity) jp (by linarith)
  have h := (abs_le.mp (interval_bounds (show 0≤x by dsimp [x]; positivity) hxy)).1
  have fx : ⌊x⌋₊ = 4*N/(j+1) := by
    have hr := Nat.floor_div_natCast (K := ℝ) (↑(4*N:ℕ):ℝ) (j+1)
    rw [Nat.floor_natCast] at hr
    simpa [x] using hr
  have fy : ⌊y⌋₊ = 4*N/j := by
    have hr := Nat.floor_div_natCast (K := ℝ) (↑(4*N:ℕ):ℝ) j
    rw [Nat.floor_natCast] at hr
    simpa [y] using hr
  have hn := Nat.floor_mono hxy
  rw [fx,fy] at h hn
  rw [fiber_set N hj, units_count _ _ hn]
  have id : (4/15:ℝ)*(4*N)/(j*(j+1):ℕ) = 4*(y-x)/15 := by
    dsimp [x,y]
    push_cast
    field_simp
    ring
  linarith

theorem point_error {N d : ℕ} (hd : d ∈ units 0 N) :
    |err N d| *log ((N:ℝ)/d) + (∑ j ∈ J, if tag N d=j then credit j else 0) ≤
      (28/15)*log ((N:ℝ)/d) := by
  obtain ⟨dp,dN⟩ := mem_Ioc.mp (mem_filter.mp hd).1
  have dr : 0 < (d:ℝ) := by exact_mod_cast dp
  have hlog := log_nonneg (show (1:ℝ) ≤ N/d from (le_div_iff₀ dr).mpr (by simpa using (show (d:ℝ)≤N by exact_mod_cast dN)))
  rw [sum_ite_eq]
  split_ifs with hh
  · let j := tag N d
    have hj : j∈J := hh
    have ⟨j4,j39⟩ := mem_Icc.mp hj
    have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0<j from by omega)
    have low : (j:ℝ)*d ≤ 4*N := by exact_mod_cast (Nat.div_mul_le_self (4*N) d)
    have high : 4*(N:ℝ) < ((j:ℝ)+1)*d := by
      have hi : 4*N < (j+1)*d := by simpa [j,tag,Nat.mul_comm] using Nat.lt_mul_div_succ (4*N) dp
      exact_mod_cast hi
    have h1 : (j:ℝ) ≤ 2*(2*N/d) := by
      rw [← mul_div_assoc]; exact (le_div_iff₀ dr).mpr (by linarith)
    have h2 : 2*(2*(N:ℝ)/d) < (j:ℝ)+1 := by
      rw [← mul_div_assoc]; exact (div_lt_iff₀ dr).mpr (by linarith)
    have h := band_bound (show 0 ≤ (N:ℝ)^2/d by positivity) ⟨j,by omega⟩ j4 h1 h2
    change 15*|(count _ _:ℝ)-4*(2*N/d)/15|+gain j ≤ 28 at h
    rw [← larger_count] at h
    change 15*|err N d| +gain j ≤ 28 at h
    have harg : (j:ℝ)/4 ≤ N/d := (le_div_iff₀ dr).mpr (by linarith)
    have hl := (sum_log_lower j j4).trans (log_le_log (by positivity) harg)
    rw [credit_eq]
    have hu := mul_le_mul_of_nonneg_left hl (show 0 ≤ (gain j:ℝ)/15 by positivity)
    have hb := mul_le_mul_of_nonneg_right h hlog
    change |err N d| *log ((N:ℝ)/d)+(gain j/15:ℝ)*((harmonic j:ℝ)-harmonic 4) ≤ _
    linarith
  · simpa using mul_le_mul_of_nonneg_right (err_bound N d) hlog

end A053001.BaselineRounding

namespace A053001.BaselineRounding

open Finset Real A053001.BaselineGeometry A053001.Wheel
open scoped BigOperators

def rateQ (j : ℕ) : ℚ := (8/15)*creditQ j/(j*(j+1):ℕ)

set_option maxRecDepth 12000 in
theorem credit_cost : (28/15:ℚ)*(∑ j ∈ J, creditQ j) ≤ 44 := by decide +kernel

theorem credits_total (N : ℕ) :
    2*(N:ℝ)*(37/1000)-44 ≤
      ∑ d ∈ units 0 N, ∑ j ∈ J, if tag N d=j then credit j else 0 := by
  have hr : (37/1000:ℚ) ≤ ∑ j ∈ J, rateQ j := by
    simpa only [J,rateQ,creditQ,mul_assoc] using gain_total
  have hr' := (Rat.cast_le (K := ℝ)).mpr hr
  have hc' := (Rat.cast_le (K := ℝ)).mpr credit_cost
  push_cast at hr' hc'
  have cr : (28/15:ℝ)*(∑ j ∈ J, credit j) ≤ 44 := hc'
  have hs (j : ℕ) : (∑ d ∈ units 0 N, if tag N d=j then credit j else 0) =
      (((units 0 N).filter (fun d => tag N d=j)).card:ℝ)*credit j := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_comm]
  simp_rw [hs]
  have term (j : ℕ) (hj : j∈J) : (2*(N:ℝ))*(rateQ j:ℝ)-(28/15)*credit j ≤
      (((units 0 N).filter (fun d => tag N d=j)).card:ℝ)*credit j := by
    have h := mul_le_mul_of_nonneg_right (fiber_lower N hj) (credit_nonneg hj)
    have id : (2*(N:ℝ))*(rateQ j:ℝ)-(28/15)*credit j = ((4/15:ℝ)*(4*N)/(j*(j+1):ℕ)-28/15)*credit j := by
      simp [rateQ,credit]
      ring
    rw [id]
    exact h
  have combined := sum_le_sum term
  rw [sum_sub_distrib, ←mul_sum, ←mul_sum] at combined
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hr' (by positivity)) cr) combined

theorem weighted_log_upper (N : ℕ) (hn : 0 < N) :
    ∑ d ∈ units 0 N, log ((N:ℝ)/d) ≤ 4*N/15 + (14/15)*log N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have he := sum_interval 0 N (fun d => if d.Coprime 30 then log N-log d else 0)
  simp only [zero_add] at he
  have hu := count_weighted_upper N
  rw [he, ←sum_filter] at hu
  refine le_trans (le_of_eq ?_) hu
  apply sum_congr rfl
  intro d hd
  have dr : 0 < (d:ℝ) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hd).1).1
  exact log_div hp.ne' dr.ne'

theorem rounding_error (N : ℕ) (hn : 0 < N) :
    (∑ d ∈ units 0 N, |err N d| * log ((N:ℝ)/d)) ≤
      (28/15)*(4*N/15+(14/15)*log N)-2*N*(37/1000)+44 := by
  have step := sum_le_sum (fun d (hd : d ∈ units 0 N) => point_error hd)
  rw [sum_add_distrib,← mul_sum] at step
  linarith [credits_total N, weighted_log_upper N hn]

end A053001.BaselineRounding

namespace A053001.BaselineConclusion

open Finset Real ArithmeticFunction A053001.BaselineGeometry A053001.BaselineCoefficients
open A053001.BaselineRounding A053001.BaselineMass

theorem units_eq (N : ℕ) : units 0 N = (Icc 1 N).filter (fun d => d.Coprime 30) := by
  apply Finset.ext; intro d
  simp only [units, mem_filter,mem_Ioc,mem_Icc]
  rfl

theorem row (N d : ℕ) (hd : d ∈ units 0 N) :
    ((2*N)*(4/15:ℝ)) * (f d / d * Real.log ((N:ℝ)/d)) -
      |err N d| * Real.log ((N:ℝ)/d) - (larger N d).card/N ≤
      ∑ m ∈ larger N d, (liouville d:ℝ)*((Real.log m-Real.log d)/2) := by
  obtain ⟨⟨dp,dN⟩,hc⟩ := (show (0<d ∧ d≤N) ∧ d.Coprime 30 from
    ⟨mem_Ioc.mp (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩)
  have dr : 0 < (d:ℝ) := by exact_mod_cast dp
  let b : ℝ := Real.log ((N:ℝ)/d)
  let l : ℝ := liouville d
  have hb : 0 ≤ b := log_nonneg ((le_div_iff₀ dr).mpr (by simpa using (show (d:ℝ)≤N by exact_mod_cast dN)))
  have hl : |l|=1 := by simp [l,liouville_apply dp.ne',abs_pow]
  have hf : f d=l := by simp [f,hc,l]
  have hneg := (abs_le.mp hl.le).1
  have hm (m : ℕ) (hm : m∈larger N d) : l*b-1/N ≤ l*((Real.log m-Real.log d)/2) := by
    obtain ⟨ha,hb'⟩ := log_pair_error hd hm
    change 0 ≤ _-b at ha
    change _-b ≤ _ at hb'
    nlinarith [mul_nonneg (by linarith : 0 ≤ l+1) ha]
  have whole := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul] at whole
  have hloss := (abs_le.mp (le_of_eq (show |err N d*l| = |err N d| by rw [abs_mul,hl,mul_one]))).1
  have hmul := mul_le_mul_of_nonneg_right hloss hb
  have hid : ((larger N d).card:ℝ)*l*b = (2*N)*(4/15:ℝ)*(l/d*b)+(err N d*l)*b := by
    dsimp only [err]; ring
  rw [hf]
  change (2*N)*(4/15:ℝ)*(l/d*b)-|err N d| * b-(larger N d).card/N ≤ _
  apply le_trans _ whole
  rw [mul_sub]
  simp only [div_eq_mul_inv,one_mul] at hid ⊢
  linarith

theorem card_loss (N : ℕ) (hn : 0<N) :
    (∑ d ∈ units 0 N, ((larger N d).card:ℝ)/N) ≤ 2*(1+Real.log N)+2 := by
  have nr : 0 < (N:ℝ) := by exact_mod_cast hn
  have step (d : ℕ) (_ : d ∈ units 0 N) : ((larger N d).card:ℝ)/N ≤ 2*(d:ℝ)⁻¹ + 2/N := by
    have he := (abs_le.mp (err_bound N d)).2
    dsimp [err] at he
    apply (div_le_iff₀ nr).mpr
    have nn : 0 ≤ (N:ℝ)*(d:ℝ)⁻¹ := by positivity
    rw [add_mul,div_mul_cancel₀ _ nr.ne']
    simp only [div_eq_mul_inv] at he
    nlinarith
  have sub : units 0 N ⊆ Icc 1 N := by rw [units_eq]; exact filter_subset _ _
  have h := (sum_le_sum step).trans (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
  rw [sum_add_distrib,←mul_sum,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at h
  have hs := congrArg (fun x:ℚ => (x:ℝ)) (harmonic_eq_sum_Icc (n := N))
  push_cast at hs
  rw [←hs] at h
  have hc : (N:ℝ)*(2/N)=2 := by field_simp
  rw [hc] at h
  linarith [harmonic_le_one_add_log N]

theorem sum_model (N : ℕ) :
    (∑ d ∈ units 0 N, f d/d*Real.log ((N:ℝ)/d)) =
      ∑ d ∈ Icc 1 N, f d/d*Real.log ((N:ℝ)/d) := by
  rw [units_eq,sum_filter]
  apply sum_congr rfl
  intro d _
  split_ifs with hc
  · rfl
  · simp [f,hc]

theorem log_small (x : ℝ) (hx : 10^12 ≤ x) : Real.log x ≤ x/500000 := by
  have xp : 0 < x := by linarith
  have hs : (1000000:ℝ) ≤ √x := (le_sqrt (by norm_num) xp.le).mpr (by norm_num at hx ⊢; exact hx)
  have hh := log_le_sub_one_of_pos (sqrt_pos.mpr xp)
  rw [log_sqrt xp.le] at hh
  nlinarith [sq_sqrt xp.le,mul_nonneg (sub_nonneg.mpr hs) (sqrt_nonneg x)]

theorem small_factor : OMA.R_oeis_a053001_R2.H2 := by
  intro N hn
  have np : 0 < N := by omega
  have nr : (10:ℝ)^12 ≤ N := by exact_mod_cast hn
  have npos : 0 < (N:ℝ) := by exact_mod_cast np
  rw [sum_cell N (fun d m => (liouville d:ℝ)*((Real.log m-Real.log d)/2))]
  have rows := sum_le_sum (fun d (hd : d∈units 0 N) => row N d hd)
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,sum_model] at rows
  apply le_trans _ rows
  have hb := log_mass N (by omega)
  have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ (2*N)*(4/15:ℝ) by positivity)
  have herr := rounding_error N np
  have hcost := card_loss N np
  have hex : ((2*N)*(4/15:ℝ))*((3935/1000:ℝ)-1600/N-(4*N/15+14/15)/(2*N)) =
      (2*N)*(4/15:ℝ)*(3935/1000)-3200*(4/15:ℝ)-(4/15:ℝ)*(4*N/15+14/15) := by
    field_simp
    ring
  rw [hex] at hmul
  linarith [log_small N nr]

end A053001.BaselineConclusion

theorem OMA.solution : OMA.R_oeis_a053001_R2.H2 :=
  A053001.BaselineConclusion.small_factor
