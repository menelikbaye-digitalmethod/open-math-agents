import OMAReductions.R_mse_5049175_R1_H2_R1
import Mathlib

open Polynomial OMA.S_mse_5049175 OMA.R_mse_5049175_R1_H2_R1
private def bound (n m : ℕ) : Prop := gcd (f n) (f m) ∣
  (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1)

namespace FaulhaberSmall
private noncomputable abbrev U : ℚ[X] := X * (X+1)
private theorem forms : f 1 = U * C (1/2) ∧ f 2 * C (3/2) = f 1 * (X-C (-1/2)) ∧ f 3 * C 4 = U * U := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Polynomial.funext <;> intro z <;>
    norm_num [f,U,Polynomial.bernoulli,Finset.sum_range_succ, Polynomial.eval_comp, Nat.choose] <;> ring

private theorem nonzero {n : ℕ} (h : Even n) (hn : 0<n) : _root_.bernoulli n ≠ 0 := by
  obtain ⟨k,hk⟩ := h
  have he : n = 2*k := by omega
  rw [he]; intro hb
  have hs := hasSum_zeta_nat (k:=k) (by omega)
  have hp := hs.summable.tsum_pos (fun i => by positivity) 1 (by norm_num)
  rw [hs.tsum_eq,hb] at hp
  norm_num at hp

private theorem noHalf {n : ℕ} (h : Odd n) (hn : 1<n) : (f n).eval (-1/2) ≠ 0 := by
  have hb := nonzero (n:=n+1) (by obtain ⟨k,hk⟩ := h; exact ⟨k+1,by omega⟩) (by omega)
  intro hz
  have hh : (Polynomial.bernoulli (n+1)).eval (2:ℚ)⁻¹ = _root_.bernoulli (n+1) := by
    simpa [f,eval_comp, show (-1/2:ℚ)+1 = 2⁻¹ by norm_num, sub_eq_zero, Nat.cast_add_one, show (n:ℚ)+1 ≠ 0 by positivity] using hz
  have hr := bernoulliFun_eval_half (n+1)
  rw [bernoulliFun, show (2:ℝ)⁻¹ = (algebraMap ℚ ℝ) (2:ℚ)⁻¹ by norm_num, eval_map_apply, hh] at hr
  change (_root_.bernoulli (n+1) : ℝ) = _ at hr
  have hb' : (_root_.bernoulli (n+1) : ℝ) ≠ 0 := by exact_mod_cast hb
  have hp : (1:ℝ) < 2^(n+1) := one_lt_pow₀ (by norm_num) (by omega)
  have hfactor : 2/(2:ℝ)^(n+1)-1 = 1 := (mul_right_cancel₀ hb' (by linarith [hr] : (2/(2:ℝ)^(n+1)-1)*(_root_.bernoulli (n+1):ℝ) = 1*(_root_.bernoulli (n+1):ℝ)))
  field_simp at hfactor; linarith

private theorem cop {q : ℚ[X]} {r : ℚ} (h : q.eval r ≠ 0) : IsCoprime q (X-C r) := by
  rcases (irreducible_X_sub_C r).isCoprime_or_dvd q with hc|hd
  · exact hc.symm
  · exact (h (dvd_iff_isRoot.mp hd)).elim

private theorem twoOdd {n : ℕ} (hn : 1<n) (ho : Odd n) : gcd (f n) (f 2) ∣ f 1 := by
  exact ((cop (noHalf ho hn)).of_isCoprime_of_dvd_left (gcd_dvd_left _ _)).dvd_of_dvd_mul_right
    (forms.2.1 ▸ (gcd_dvd_right (f n) (f 2)).mul_right (C (3/2)))

private theorem threeEven {n : ℕ} (hn : 1<n) (he : Even n) : gcd (f n) (f 3) ∣ f 1 := by
  have ev (z : ℚ) (hz : z=0 ∨ z= -1) : (f n).eval z = 0 := by
    rcases hz with rfl|rfl <;> simp [f,eval_comp, ←bernoulli_eq_bernoulli'_of_ne_one (show n+1≠1 by omega)]
  have lin : IsCoprime (X : ℚ[X]) (X+1) := by simpa using (isCoprime_X_sub_C_of_isUnit_sub (a:=(0:ℚ)) (b:=-1) (by norm_num))
  obtain ⟨q,hq⟩ : U ∣ f n := lin.mul_dvd (by simpa using (dvd_iff_isRoot.mpr (ev 0 (Or.inl rfl)))) (by simpa using (dvd_iff_isRoot.mpr (ev (-1) (Or.inr rfl))))
  have de (z : ℚ) (hz : z=0 ∨ z= -1) : (derivative (f n)).eval z ≠ 0 := by
    rcases hz with rfl|rfl <;>
      simp [f,derivative_comp,derivative_bernoulli_add_one,eval_comp, ←bernoulli_eq_bernoulli'_of_ne_one (show n≠1 by omega), nonzero he (by omega), show (n:ℚ)+1 ≠ 0 by positivity]
  have nq (z : ℚ) (hz : z=0 ∨ z= -1) : q.eval z ≠ 0 := by
    intro hh; apply de z hz; rw [hq,derivative_mul]; rcases hz with rfl|rfl <;> simp [U,hh]
  have hc : IsCoprime q U := (show IsCoprime q X by simpa using cop (nq 0 (Or.inl rfl))).mul_right
    (show IsCoprime q (X+1) by simpa using cop (nq (-1) (Or.inr rfl)))
  obtain ⟨s,t,hst⟩ := hc
  have d1 : gcd (f n) (f 3) ∣ U*q := hq ▸ gcd_dvd_left _ _
  have d2 : gcd (f n) (f 3) ∣ U*U := forms.2.2 ▸ (gcd_dvd_right (f n) (f 3)).mul_right (C 4)
  have hd : gcd (f n) (f 3) ∣ U := by
    have h := dvd_add (d1.mul_left s) (d2.mul_left t)
    convert h using 1; linear_combination - U * hst
  rw [forms.1]; exact hd.mul_right _

private theorem small {n m : ℕ} (hn : 1<n) (hm : 1 < m) (hle : m≤3) : bound n m := by
  have h : m=2 ∨ m=3 := by omega
  rcases h with rfl|rfl <;> rcases Nat.even_or_odd n with he|ho
  · simpa [bound,he,Nat.not_odd_iff_even.mpr he,show ¬ Even (3:ℕ) by decide] using gcd_dvd_right (f n) (f 2)
  · simpa [bound,ho,Nat.not_even_iff_odd.mpr ho,show ¬ Odd (2:ℕ) by decide,show Odd (3:ℕ) by decide] using twoOdd hn ho
  · simpa [bound,he,Nat.not_odd_iff_even.mpr he,show ¬ Even (3:ℕ) by decide] using threeEven hn he
  · simpa [bound,ho,Nat.not_even_iff_odd.mpr ho,show ¬ Odd (2:ℕ) by decide,show Odd (3:ℕ) by decide] using gcd_dvd_right (f n) (f 3)
end FaulhaberSmall

theorem OMA.solution : OMA.R_mse_5049175_R1_H2_R1.H1 := by
  intro n m hn hm h
  rcases le_total n m with hle|hle
  · simpa [bound,gcd_comm, and_comm] using FaulhaberSmall.small hm hn (by omega)
  · exact FaulhaberSmall.small hn hm (by omega)
