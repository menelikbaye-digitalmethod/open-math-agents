import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-! # Prime-interval discrepancies from the Bombieri–Vinogradov theorem -/
-- Credit: @carterleffen

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
open Finset Real Filter ArithmeticFunction
open scoped Classical
def H1 : Prop := ∀ θ : ℝ, θ < 1/2 → ∀ A : ℝ, 0 < A → ∃ C > (0:ℝ),
  ∀ x : ℕ, 2 < x → ∃ M : ℕ → ℝ,
  (∀ q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
    |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
      - 1 / q.totient) * (Λ n : ℝ)| ≤ M q) ∧
  ∑ q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, M q ≤ C*x/(Real.log x)^A



def H2 : Prop := ∀ (x : ℕ) (f : ℕ → ℝ) (M : ℝ), 2 ≤ x →
  (∀ n ≤ x, |f n| ≤ 1) →
  (∀ t ≤ x, |∑ n ∈ Icc 1 t, f n * (Λ n : ℝ)| ≤ M) →
  |∑ p ∈ Nat.primesLE x, f p| ≤ (M + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2

lemma power_saving {θ A c : ℝ} (ht : θ < 1/2) (ha : 0<A) :
    ∃ D > (0:ℝ), ∀ x : ℕ, 2<x →
      (⌊(x:ℝ)^θ⌋₊:ℝ) * (c * sqrt x) ≤ D*x/(Real.log x)^A := by
  let K := max c 1
  have hk : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let e := (1/2-θ)/A
  have he : 0<e := div_pos (sub_pos.mpr ht) ha
  refine ⟨K/e^A,by positivity,?_⟩
  intro x hx
  have xp : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have xl : (1:ℝ)<x := by exact_mod_cast (by omega : 1<x)
  have lg := log_pos xl
  have lw := rpow_le_rpow lg.le (log_natCast_le_rpow_div x he) ha.le
  rw [div_rpow (by positivity) he.le, ← rpow_mul xp.le] at lw
  have expid : θ + 1/2 + e*A = 1 := by dsimp [e]; field_simp; ring
  apply (le_div_iff₀ (rpow_pos_of_pos lg A)).2
  calc
    _ ≤ ((x:ℝ)^θ * (K*sqrt x)) * (Real.log x)^A := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg lg.le A)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left c 1) (sqrt_nonneg _)) (Nat.cast_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (rpow_nonneg xp.le θ)) (mul_nonneg hk.le (sqrt_nonneg _))
    _ ≤ ((x:ℝ)^θ * (K*sqrt x)) * (x^(e*A)/e^A) := by gcongr
    _ = K/e^A*((x:ℝ)^θ*x^(1/2:ℝ)*x^(e*A)) := by rw [sqrt_eq_rpow]; ring
    _ = _ := by rw [← rpow_add xp,← rpow_add xp,expid,rpow_one]


lemma interval_bound (weighted : H1) (abel : H2) :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
  classical
  intro A hA
  obtain ⟨C,hC,h⟩ := weighted (1/4) (by norm_num) A hA
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let k := max c 1
  have hk : 0 ≤ k := (zero_le_one.trans (le_max_right _ _))
  obtain ⟨D,hD,err⟩ := power_saving (c := k) (θ := 1/4) (by norm_num) hA
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨6*(C+D)/Real.log 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ)] with R hR
  intro V hV hVR
  let x := ⌈2*R⌉₊
  let l := ⌊R⌋₊
  let r := ⌊R+V⌋₊
  let Q := ⌊(x:ℝ)^(1/4:ℝ)⌋₊
  let L := ⌊R^(1/4:ℝ)⌋₊
  have hxR : R ≤ (x:ℝ) := by have := Nat.le_ceil (2*R);dsimp [x];linarith
  have hx : 2 < x := by exact_mod_cast (show (2:ℝ)<x by linarith)
  have hx3 : (x:ℝ) ≤ 3*R := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ 2*R by linarith);dsimp [x];linarith
  have hL : L ≤ Q := Nat.floor_mono (Real.rpow_le_rpow (by linarith) hxR (by norm_num))
  have lh : 2 ≤ l := (Nat.le_floor_iff (by linarith : 0 ≤ R)).mpr (by norm_num;linarith)
  have lr : l ≤ r := Nat.floor_mono (by linarith)
  have rx : r ≤ x := by
    have ht : (r:ℝ) ≤ R+V := Nat.floor_le (by linarith)
    exact_mod_cast (show (r:ℝ) ≤ x by have := Nat.le_ceil (2*R);dsimp [x];linarith)
  obtain ⟨M,major,mean⟩ := h x hx
  have sub : Icc 1 L ⊆ Icc 1 Q := fun q hq =>
    mem_Icc.mpr ⟨(mem_Icc.mp hq).1,(mem_Icc.mp hq).2.trans hL⟩
  have mnon (q : ℕ) (hq : q∈Icc 1 Q) : 0 ≤ M q := (abs_nonneg _).trans (major q hq 1 0 (Nat.zero_le _))
  let B := fun q => (M q+k*sqrt x)/Real.log 2
  refine ⟨fun q => 2*B q,?_,?_⟩
  · intro q hq u hu huc
    have hqQ := sub hq
    have hq1 := (mem_Icc.mp hqQ).1
    let a : (ZMod q)ˣ := ((ZMod.isUnit_iff_coprime u q).mpr huc).unit
    have eq (n : ℕ) : (n:ZMod q)=(a:ZMod q) ↔ n%q=u := by
      have ha : (a:ZMod q)=(u:ZMod q) := IsUnit.unit_spec _
      rw [ha,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hu]
    let f := fun n : ℕ => (if (n:ZMod q)=(a:ZMod q) then (1:ℝ) else 0)-1/q.totient
    have fbound (n : ℕ) : |f n| ≤ 1 := by
      have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
      have nn : (0:ℝ) ≤ 1/q.totient := by positivity
      have le : (1:ℝ)/q.totient ≤ 1 := (div_le_one (by linarith)).mpr hφ
      dsimp [f]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have endpt (n : ℕ) (hn : 2 ≤ n) (hnx : n ≤ x) : |∑ p∈Nat.primesLE n,f p| ≤ B q := by
      refine (abel n f (M q) hn (fun p _ => fbound p) (fun t ht => major q hqQ a t (ht.trans hnx))).trans ?_
      apply div_le_div_of_nonneg_right _ hl.le
      exact add_le_add le_rfl ((hc n).trans ((mul_le_mul_of_nonneg_right (le_max_left c 1) (sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hnx)) hk)))
    let J := Nat.primesLE r \ Nat.primesLE l
    have hs := Finset.sum_sdiff (Nat.primesLE_mono lr) (f:=f)
    have hsum : (∑ p∈J,f p) = (∑ p∈Nat.primesLE r,f p)-(∑ p∈Nat.primesLE l,f p) :=
      eq_sub_of_add_eq hs
    have disc : (∑ p∈J,f p) = ((J.filter fun p => p%q=u).card:ℝ)-(J.card:ℝ)/q.totient := by
      simp only [f,eq,Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul]
      ring
    rw [←disc,hsum]
    exact (abs_sub _ _).trans (by linarith [endpt r (lh.trans lr) rx,endpt l lh (lr.trans rx)])
  · have logR : 0 < Real.log R := Real.log_pos (by linarith)
    have logx := Real.log_le_log (by linarith : 0<R) hxR
    have hscale : (x:ℝ)/(Real.log x)^A ≤ 3*R/(Real.log R)^A :=
      div_le_div₀ (by positivity) hx3 (Real.rpow_pos_of_pos logR _) (Real.rpow_le_rpow logR.le logx hA.le)
    have majorant : (∑ q∈Icc 1 L,B q) ≤ ∑ q∈Icc 1 Q,B q := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro q hq _
      exact div_nonneg (add_nonneg (mnon q hq) (mul_nonneg hk (Real.sqrt_nonneg _))) hl.le
    have total : (∑ q∈Icc 1 Q,B q) ≤ (C+D)*((x:ℝ)/(Real.log x)^A)/Real.log 2 := by
      dsimp [B]
      rw [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp only [Nat.add_sub_cancel]
      apply div_le_div_of_nonneg_right _ hl.le
      calc
        _ ≤ C*x/(Real.log x)^A + D*x/(Real.log x)^A := add_le_add mean (err x hx)
        _ = _ := by ring
    rw [←mul_sum]
    calc
      _ ≤ 2*((C+D)*((x:ℝ)/(Real.log x)^A)/Real.log 2) :=
        mul_le_mul_of_nonneg_left (majorant.trans total) (by norm_num)
      _ ≤ 2*((C+D)*(3*R/(Real.log R)^A)/Real.log 2) := by gcongr
      _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := interval_bound
end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
