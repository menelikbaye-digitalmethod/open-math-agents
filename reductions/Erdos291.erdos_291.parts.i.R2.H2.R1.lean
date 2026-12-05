import OMAReductions.R_Erdos291_erdos_291_parts_i_R2
import Mathlib.NumberTheory.Chebyshev

/-! A finite local sieve and a logarithmic prime cutoff for the harmonic denominator problem. -/

-- Credit: @Aranduil
-- Shiu's leading-digit criterion uses the accepted Lean proof by @jeonbik (PR 637).
namespace OMA.R_Erdos291_erdos_291_parts_i_R2_H2_R1

/-- The locally admissible leading-digit windows recur at bounded multiplicative
spacing. The bound can depend arbitrarily on the chosen finite prime cutoff. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ D ≥ 1, ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ t : ℕ, t ≤ X ∧ X ≤ D*t ∧
    ∀ n : ℕ, 10*t ≤ n → n ≤ 12*t → ∀ p : ℕ, p.Prime → p ≤ K →
      n / p ^ Nat.log p n = 1

/-- A sieve question about ordinary leading digits and short harmonic numerators.
For some fixed cutoff, the surviving integers meet every proportional window
throughout arbitrarily wide multiplicative bands. Only primes above the
cutoff and below the explicit logarithmic height bound are tested. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ D M : ℕ, 1 ≤ D → ∃ X ≥ M, ∀ t : ℕ, t ≤ X → X ≤ D*t →
    ∃ n : ℕ, 10*t ≤ n ∧ n ≤ 12*t ∧ ∀ p : ℕ, p.Prime → K < p → p ≤ n →
      (p : ℝ)*Real.log p ≤ (5+Real.log 4)*n →
      let d := n / p ^ Nat.log p n
      ¬ (p : ℤ) ∣ (∑ j ∈ Finset.Icc 1 d, (1 : ℚ)/j).num

open Finset

theorem source_numDvd {p D S : ℕ} (hp : p.Prime) (hD : ¬ p ∣ D) {r : ℚ}
    (hr : r = (S : ℚ) / D) : (p ∣ S) ↔ (p : ℤ) ∣ r.num := by
  obtain ⟨c, hc, hc'⟩ := Rat.num_den_mk (n := S) (d := D)
    (Nat.cast_ne_zero.2 fun h => hD (h.symm ▸ dvd_zero p)) (by simpa [Rat.divInt_eq_div] using hr)
  rw [← Int.natCast_dvd_natCast, hc, (Nat.prime_iff_prime_int.mp hp).dvd_mul, or_iff_right]
  exact fun h => hD (by exact_mod_cast (show (p : ℤ) ∣ D from hc'.symm ▸ dvd_mul_of_dvd_left h _))

theorem source_leading_digit : type_of% @Erdos291.erdos_291.variants.steinerberger_generalization := by
  intro n p hp hpn
  dsimp
  let e := Nat.log p n
  let b := p ^ e
  let J := Icc 1 (n / b)
  let L := Erdos291.L n
  let D := L / b
  change p ∣ Nat.gcd (Erdos291.a n) L ↔ (p : ℤ) ∣ (∑ j ∈ J, (1 : ℚ) / j).num
  have hb0 : 0 < b := pow_pos hp.pos _
  have hlcm (j : ℕ) (hj : j ∈ Icc 1 n) : j ∣ L := dvd_lcm (f := id) hj
  have hL0 : L ≠ 0 := Nat.lcmUpto_ne_zero n
  have he : L.factorization p = e := Nat.factorization_lcmUpto n hp
  have hD : ¬ p ∣ D := by have := Nat.not_dvd_ordCompl hp hL0; rwa [he] at this
  have hm (j : ℕ) (hj : j ∈ J) : b * j ∈ Icc 1 n := by
    have := mem_Icc.1 hj
    exact mem_Icc.2 ⟨Nat.mul_pos hb0 this.1, (Nat.mul_le_mul_left b this.2).trans (Nat.mul_div_le n b)⟩
  have hdiv (t : ℕ) (ht : t ∈ Icc 1 n \ J.image (b * ·)) : p ∣ L / t := by
    obtain ⟨ht, hB⟩ := mem_sdiff.1 ht
    have h := mem_Icc.1 ht
    have hLt := hlcm t ht
    rw [hp.dvd_iff_one_le_factorization ((Nat.div_pos (Nat.le_of_dvd (by omega) hLt) (by omega)).ne'),
      Nat.factorization_div hLt, Finsupp.coe_tsub, Pi.sub_apply, he]
    by_contra! hc
    obtain ⟨j, rfl⟩ := (hp.pow_dvd_iff_le_factorization (by omega)).2 (by omega : e ≤ t.factorization p)
    exact hB (mem_image.2 ⟨j, mem_Icc.2 ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h),
      (Nat.le_div_iff_mul_le hb0).2 (by rw [mul_comm]; exact h.2)⟩, rfl⟩)
  have hrat : (∑ j ∈ J, (1 : ℚ) / j) = ((∑ j ∈ J, D / j : ℕ) : ℚ) / D := by
    rw [eq_div_iff (Nat.cast_ne_zero.2 fun h => hD (h.symm ▸ dvd_zero p) : (D : ℚ) ≠ 0), sum_mul]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.cast_div (Nat.dvd_div_of_mul_dvd (hlcm _ (hm j hj)) : j ∣ D)
      (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hj).1))]
    ring
  rw [Nat.dvd_gcd_iff, and_iff_left (hlcm p (mem_Icc.2 ⟨hp.pos, hpn⟩)), ← source_numDvd hp hD hrat]
  change p ∣ ∑ t ∈ Icc 1 n, L / t ↔ _
  rw [← sum_sdiff (image_subset_iff.2 hm), sum_image]
  · simp only [D, Nat.div_div_eq_div_mul]
    exact Nat.dvd_add_right (Finset.dvd_sum hdiv : p ∣ ∑ t ∈ _, L / t)
  · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hb0

private lemma rational_harmonic (d : ℕ) :
    (∑ j ∈ Finset.Icc 1 d, (1 : ℚ)/j) = (Erdos291.a d : ℚ) / Erdos291.L d := by
  have pos : 0 < Erdos291.L d := Nat.lcmUpto_pos d
  apply (eq_div_iff (by exact_mod_cast pos.ne' : (Erdos291.L d : ℚ) ≠ 0)).mpr
  rw [Finset.sum_mul, Erdos291.a, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ∣ Erdos291.L d := Finset.dvd_lcm hj
  rw [Nat.cast_div_charZero hjd]
  ring

private lemma digit_facts {p n : ℕ} (prime : p.Prime) (pn : p ≤ n) :
    let b := p ^ Nat.log p n
    let d := n / b
    0 < d ∧ d < p ∧ d*p ≤ n := by
  let e := Nat.log p n
  let b := p^e
  have ep : 1 ≤ e := (Nat.le_log_iff_pow_le prime.one_lt (by have := prime.pos; omega)).mpr (by simpa using pn)
  have bp : 0 < b := pow_pos prime.pos _
  have ge : p ≤ b := by simpa [b] using Nat.pow_le_pow_right prime.pos ep
  have nl := Nat.lt_pow_succ_log_self prime.one_lt n
  rw [pow_succ, Nat.mul_comm] at nl
  exact ⟨Nat.div_pos (Nat.pow_log_le_self _ (by have := prime.pos; omega)) bp,
    (Nat.div_lt_iff_lt_mul bp).mpr nl,
    (Nat.mul_le_mul_left (n/b) ge).trans (Nat.div_mul_le_self n b)⟩

private lemma exact_digit_test {n p : ℕ} (prime : p.Prime) (pn : p ≤ n) :
    let d := n / p ^ Nat.log p n
    p ∣ Nat.gcd (Erdos291.a n) (Erdos291.L n) ↔ p ∣ Erdos291.a d := by
  let d := n / p ^ Nat.log p n
  have hD : ¬ p ∣ Erdos291.L d := by
    intro h
    have hdf := dvd_trans h (Nat.lcmUpto_dvd_factorial d)
    have le := (prime.dvd_factorial).mp hdf
    exact (digit_facts prime pn).2.1.not_ge le
  exact (source_leading_digit n p prime pn).trans
    (source_numDvd prime hD (rational_harmonic d)).symm

/-- An unconditional explicit restriction on every prime causing cancellation
in the nth harmonic sum. Here log is the natural logarithm. -/
theorem prime_log_bound {n p : ℕ} (prime : p.Prime)
    (divides : p ∣ Nat.gcd (Erdos291.a n) (Erdos291.L n)) :
    (p : ℝ) * Real.log p ≤ (5 + Real.log 4) * n := by
  have pn : p ≤ n := prime.dvd_factorial.mp (dvd_trans
    (dvd_trans divides (Nat.gcd_dvd_right ..)) (Nat.lcmUpto_dvd_factorial n))
  let d := n / p^Nat.log p n
  have h := digit_facts prime pn
  have dpos : 0 < d := h.1
  have lpos : 0 < Erdos291.L d := Nat.lcmUpto_pos _
  have anum : 0 < Erdos291.a d := by
    have one := Finset.single_le_sum (f:=fun i => Erdos291.L d/i)
      (fun i (_ : i ∈ Finset.Icc 1 d) => Nat.zero_le _)
      (show 1 ∈ Finset.Icc 1 d by simp; omega)
    simp only [Nat.div_one] at one
    exact lpos.trans_le one
  have bound : Erdos291.a d ≤ d*Erdos291.L d := calc
    _ ≤ ∑ _j ∈ Finset.Icc 1 d, Erdos291.L d := Finset.sum_le_sum (fun j _ => Nat.div_le_self _ _)
    _ = _ := by simp
  have pb := (Nat.le_of_dvd anum ((exact_digit_test prime pn).mp divides)).trans bound
  have hd : (0 : ℝ)<d := by exact_mod_cast dpos
  have hl : (0 : ℝ) < Erdos291.L d := by exact_mod_cast lpos
  have hp : (0 : ℝ)<p := by exact_mod_cast prime.pos
  have logb := Real.log_le_log hp (show (p : ℝ) ≤ d * (Erdos291.L d : ℝ) by exact_mod_cast pb)
  rw [Real.log_mul hd.ne' hl.ne'] at logb
  have lcm : Real.log (Erdos291.L d) ≤ (Real.log 4+4)*d := by
    change Real.log (Nat.lcmUpto d) ≤ _
    rw [←Chebyshev.psi_eq_log_lcmUpto]
    exact Chebyshev.psi_le_const_mul_self hd.le
  have digitbound : Real.log p ≤ (5+Real.log 4)*d := by linarith [Real.log_le_sub_one_of_pos hd]
  have dp : (d : ℝ)*p ≤ n := by exact_mod_cast h.2.2
  have constant : 0 ≤ 5+Real.log (4:ℝ) := by positivity
  calc (p : ℝ)*Real.log p ≤ p*((5+Real.log 4)*d) := mul_le_mul_of_nonneg_left digitbound hp.le
       _ = (5+Real.log 4)*(d*p) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left dp constant


theorem main : H1 → H2 → OMA.R_Erdos291_erdos_291_parts_i_R2.H2 := by
  intro windows sieve
  obtain ⟨K,survive⟩ := sieve
  obtain ⟨D,Dpos,X₀,window⟩ := windows K
  let G : Set ℕ := {n | Nat.gcd (Erdos291.a n) (Erdos291.L n)=1}
  have unbounded (m : ℕ) : ∃ n ≥ m, n ∈ G := by
    obtain ⟨X,hX,band⟩ := survive D (max X₀ (D*m)) Dpos
    obtain ⟨t,tX,Xt,allSmall⟩ := window X ((le_max_left ..).trans hX)
    obtain ⟨n,lo,hi,allMiddle⟩ := band t tX Xt
    have mt : m ≤ t := Nat.le_of_mul_le_mul_left (((le_max_right ..).trans hX).trans Xt) Dpos
    refine ⟨n,by omega,?_⟩
    change Nat.gcd (Erdos291.a n) (Erdos291.L n)=1
    by_contra bad
    obtain ⟨p,prime,div⟩ := Nat.exists_prime_and_dvd bad
    have pn := prime.dvd_factorial.mp (dvd_trans
      (dvd_trans div (Nat.gcd_dvd_right ..)) (Nat.lcmUpto_dvd_factorial n))
    by_cases small : p ≤ K
    · have h := (exact_digit_test prime pn).mp div
      rw [allSmall n lo hi p prime small] at h
      simp [Erdos291.a,Erdos291.L,prime.not_dvd_one] at h
    · exact (allMiddle p prime (by omega) pn (prime_log_bound prime div))
        ((source_leading_digit n p prime pn).mp div)
  have infinite : G.Infinite := by
    intro finite
    obtain ⟨b,hb⟩ := finite.bddAbove
    obtain ⟨n,hn,mem⟩ := unbounded (b+1)
    have := hb mem
    omega
  intro m
  obtain ⟨s,sub,fin,count⟩ := infinite.exists_subset_ncard_eq m
  obtain ⟨b,hb⟩ := fin.bddAbove
  refine ⟨b+1,?_⟩
  rw [←count]
  apply Set.ncard_le_ncard _ ((Set.finite_Iio _).inter_of_right _)
  intro x hx
  exact ⟨sub hx,show x<b+1 by have := hb hx; omega⟩

end OMA.R_Erdos291_erdos_291_parts_i_R2_H2_R1
