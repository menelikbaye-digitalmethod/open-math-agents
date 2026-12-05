import OMAStatements.S_oeis_a174846
import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# OEIS A174846 and the two parity classes of AGM coefficients

Paul D. Hanna defined this sequence. Václav Kotěšovec identified the value π/4.
The two signed limits account for a cancellation in the even coefficients.
-/

section
open scoped NNReal

namespace OMA.A174846Bridge

open OMA.S_oeis_a174846

private theorem coordinates (x y : ℝ≥0) (k : ℕ) :
    agmStep^[k+1] ((x : ℝ), (y : ℝ)) =
      (((NNReal.agmSequences x y k).2 : ℝ), ((NNReal.agmSequences x y k).1 : ℝ)) := by
  induction k with
  | zero => simp [agmStep]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, NNReal.agmSequences_succ']
    simp [agmStep, add_comm, mul_comm]

theorem registered_agm (x y : ℝ≥0) : agm (x : ℝ) y = (NNReal.agm x y : ℝ) := by
  simp only [agm, coordinates, NNReal.agm_eq_ciSup, NNReal.coe_iSup]

/-- One Gauss iteration separates the exponential factor from an even function. -/
theorem registered_factorization (x : ℝ) :
    agm 1 (Real.exp (4*x)) = Real.exp (2*x) * agm 1 (Real.cosh (2*x)) := by
  let u : ℝ≥0 := ⟨Real.exp (2*x), (Real.exp_pos _).le⟩
  let c : ℝ≥0 := ⟨Real.cosh (2*x), (Real.cosh_pos _).le⟩
  let E : ℝ≥0 := ⟨Real.exp (4*x), (Real.exp_pos _).le⟩
  have square : Real.exp (4*x) = Real.exp (2*x) * Real.exp (2*x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have gm : NNReal.sqrt (1*E) = u := by
    ext
    rw [one_mul, Real.coe_sqrt]
    change Real.sqrt (Real.exp (4*x)) = Real.exp (2*x)
    rw [square, Real.sqrt_mul_self (Real.exp_pos _).le]
  have am : (1+E)/2 = u*c := by
    ext
    change (1+Real.exp (4*x))/2 = Real.exp (2*x) * Real.cosh (2*x)
    rw [Real.cosh_eq, Real.exp_neg, square]
    field_simp
    <;> ring
  change agm (↑(1 : ℝ≥0)) (E : ℝ) = (u : ℝ) * agm (↑(1 : ℝ≥0)) (c : ℝ)
  simp only [registered_agm, ← NNReal.coe_mul, NNReal.coe_inj]
  calc
    NNReal.agm 1 E = NNReal.agm u (u*c) := by
      rw [NNReal.agm_eq_agm_gm_am, gm, am]
    _ = u * NNReal.agm 1 c := by
      simpa only [mul_one] using (NNReal.agm_mul_distrib (k := u) (x := 1) (y := c))

end OMA.A174846Bridge
end

section
open Filter Topology
open scoped ContDiff

namespace OMA.A174846Transfer

private theorem log_weight_limits {k : ℕ → ℕ} (hk : ∀ m, m ≤ k m) :
    Tendsto (fun m : ℕ => Real.log m / (k m : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ => Real.log (Real.log m) / (k m : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun m : ℕ => Real.log m / (m : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hm : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log (m : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have h₁ : Tendsto (fun m : ℕ => Real.log m / (k m : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hlog
    · filter_upwards [hm] with m hm
      exact div_nonneg (by linarith) (by positivity)
    · filter_upwards [hm, eventually_ge_atTop 1] with m hm hm1
      exact div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hm1) (by exact_mod_cast hk m)
  refine ⟨h₁, squeeze_zero' ?_ ?_ h₁⟩
  · filter_upwards [hm] with m hm
    exact div_nonneg (Real.log_nonneg hm) (by positivity)
  · filter_upwards [hm] with m hm
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.log (m : ℝ) by linarith)
    linarith

/-- Polynomial and squared logarithmic factors in a signed coefficient limit disappear
after taking the negative inverse-index power. -/
private theorem root_of_weighted {R C : ℝ} (hR : 0 < R) (hC : C ≠ 0)
    (k s : ℕ → ℕ) (p : ℕ) (q : ℕ → ℝ) (hk : ∀ m, m ≤ k m)
    (h : Tendsto (fun m : ℕ =>
      (-1 : ℝ) ^ s m * R ^ k m * (m : ℝ) ^ p * (Real.log m) ^ 2 * q m)
      atTop (𝓝 C)) :
    Tendsto (fun m : ℕ => |q m| ^ (-(1 / (k m : ℝ)))) atTop (𝓝 R) := by
  let v (m : ℕ) := (-1 : ℝ) ^ s m * R ^ k m * (m : ℝ) ^ p * (Real.log m) ^ 2 * q m
  change Tendsto v atTop (𝓝 C) at h
  have ht : Tendsto (fun m : ℕ => (k m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono hk tendsto_id)
  have hv : Tendsto (fun m : ℕ => Real.log (v m) / (k m : ℝ)) atTop (𝓝 0) :=
    (h.log hC).div_atTop ht
  obtain ⟨h₁,h₂⟩ := log_weight_limits hk
  have hd : Tendsto (fun m : ℕ => Real.log R +
      ((p : ℝ)*(Real.log m / (k m : ℝ)) +
        2*(Real.log (Real.log m) / (k m : ℝ)) - Real.log (v m) / (k m : ℝ)))
      atTop (𝓝 (Real.log R)) := by
    simpa using (((h₁.const_mul (p : ℝ)).add (h₂.const_mul 2)).sub hv).const_add (Real.log R)
  have hne : ∀ᶠ m : ℕ in atTop, v m ≠ 0 := h.eventually_ne hC
  rw [← Real.exp_log hR]
  apply (Real.continuous_exp.continuousAt.tendsto.comp hd).congr'
  filter_upwards [hne, eventually_ge_atTop 2] with m hn hm
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hkpos : 0 < (k m : ℝ) := by exact_mod_cast (show 0 < k m by have := hk m; omega)
  have hlpos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hq : q m ≠ 0 := by
    intro hq
    exact hn (by simp [v,hq])
  have hlog : Real.log (v m) = (k m : ℝ)*Real.log R + (p : ℝ)*Real.log m +
      2*Real.log (Real.log m) + Real.log (q m) := by
    dsimp [v]
    repeat' rw [Real.log_mul (by positivity) (by positivity)]
    simp [Real.log_pow]
  change Real.exp (Real.log R + ((p : ℝ)*(Real.log m / (k m : ℝ)) +
    2*(Real.log (Real.log m) / (k m : ℝ)) - Real.log (v m) / (k m : ℝ))) =
    |q m| ^ (-(1 / (k m : ℝ)))
  rw [Real.rpow_def_of_pos (abs_pos.mpr hq), Real.log_abs, hlog]
  congr 1
  field_simp
  <;> ring

private theorem from_two_parities {u : ℕ → ℝ} {R : ℝ}
    (he : Tendsto (fun m => u (2*m)) atTop (𝓝 R))
    (ho : Tendsto (fun m => u (2*m+1)) atTop (𝓝 R)) : Tendsto u atTop (𝓝 R) := by
  intro s hs
  obtain ⟨a,ha⟩ := eventually_atTop.1 (he hs)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (ho hs)
  apply eventually_atTop.2
  refine ⟨2*(a+b), ?_⟩
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have H : u (2*(n/2)) ∈ s := ha (n/2) (by omega)
    rwa [show 2*(n/2) = n by omega] at H
  · have H : u (2*(n/2)+1) ∈ s := hb (n/2) (by omega)
    rwa [show 2*(n/2)+1 = n by omega] at H

/-- The two derivative asymptotics yield the ordinary full-sequence root limit. -/
theorem root_of_parity_limits (E O : ℝ → ℝ) {R C D : ℝ} (hR : 0 < R)
    (hC : C ≠ 0) (hD : D ≠ 0)
    (hEven : ∀ x, E (-x) = E x) (hOdd : ∀ x, O (-x) = -O x)
    (hE : ContDiffAt ℝ ∞ E 0) (hO : ContDiffAt ℝ ∞ O 0)
    (he : Tendsto (fun m : ℕ => (-1 : ℝ)^m * R^(2*m) * (m : ℝ)^2 * (Real.log m)^2 *
      (iteratedDeriv (2*m) E 0 / ((2*m).factorial : ℝ))) atTop (𝓝 C))
    (ho : Tendsto (fun m : ℕ => (-1 : ℝ)^(m+1) * R^(2*m+1) * (m : ℝ) * (Real.log m)^2 *
      (iteratedDeriv (2*m+1) O 0 / ((2*m+1).factorial : ℝ))) atTop (𝓝 D)) :
    Tendsto (fun n : ℕ => |iteratedDeriv n (fun x => E x + O x) 0 / (n.factorial : ℝ)| ^
      (-(1 / (n : ℝ)))) atTop (𝓝 R) := by
  have fE : (fun x => E (-x)) = E := funext hEven
  have fO : (fun x => O (-x)) = (fun x => -O x) := funext hOdd
  have hadd (n : ℕ) := iteratedDeriv_fun_add (contDiffAt_infty.1 hE n) (contDiffAt_infty.1 hO n)
  have vanishE (m : ℕ) : iteratedDeriv (2*m+1) E 0 = 0 := by
    have h := iteratedDeriv_comp_neg (2*m+1) E 0
    rw [fE] at h
    simp [pow_add,pow_mul,smul_eq_mul] at h
    linarith
  have vanishO (m : ℕ) : iteratedDeriv (2*m) O 0 = 0 := by
    have h := iteratedDeriv_comp_neg (2*m) O 0
    rw [fO] at h
    simp [pow_mul,smul_eq_mul] at h
    linarith
  apply from_two_parities
  · have h := root_of_weighted hR hC (fun m => 2*m) id 2 _ (by intro m; omega) he
    simpa only [hadd,vanishO,add_zero] using h
  · have h := root_of_weighted hR hD (fun m => 2*m+1) (fun m => m+1) 1 _
        (by intro m; omega) (by simpa only [pow_one] using ho)
    simpa only [hadd,vanishE,zero_add] using h

end OMA.A174846Transfer
end

section
open Filter Topology
open scoped ContDiff
open OMA.S_oeis_a174846

namespace OMA.R_oeis_a174846_R1

/-- The simple zero of the cosine factor gives an extra power of m on even indices. -/
def H1 : Prop :=
  let E := fun x : ℝ => Real.cosh (2*x) * agm 1 (Real.cosh (2*x))
  let R := Real.pi / 4
  ContDiffAt ℝ ∞ E 0 ∧
    Tendsto (fun m : ℕ => (-1 : ℝ)^m * R^(2*m) * (m : ℝ)^2 * (Real.log m)^2 *
      (iteratedDeriv (2*m) E 0 / ((2*m).factorial : ℝ))) atTop (𝓝 (Real.pi*R/2))

/-- The odd part has a reciprocal logarithmic singularity with nonzero leading jump. -/
def H2 : Prop :=
  let O := fun x : ℝ => Real.sinh (2*x) * agm 1 (Real.cosh (2*x))
  let R := Real.pi / 4
  ContDiffAt ℝ ∞ O 0 ∧
    Tendsto (fun m : ℕ => (-1 : ℝ)^(m+1) * R^(2*m+1) * (m : ℝ) * (Real.log m)^2 *
      (iteratedDeriv (2*m+1) O 0 / ((2*m+1).factorial : ℝ))) atTop (𝓝 (Real.pi/2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174846.main := by
  intro h1 h2
  let E := fun x : ℝ => Real.cosh (2*x) * agm 1 (Real.cosh (2*x))
  let O := fun x : ℝ => Real.sinh (2*x) * agm 1 (Real.cosh (2*x))
  have he : ∀ x, E (-x) = E x := by intro x; simp [E]
  have ho : ∀ x, O (-x) = -O x := by intro x; simp [O]
  have hfun : (fun x : ℝ => agm 1 (Real.exp (4*x))) = fun x => E x + O x := by
    funext x
    rw [OMA.A174846Bridge.registered_factorization]
    dsimp [E, O]
    rw [← add_mul, Real.cosh_add_sinh]
  have lim := OMA.A174846Transfer.root_of_parity_limits E O (R := Real.pi/4)
    (C := Real.pi*(Real.pi/4)/2) (D := Real.pi/2) (by positivity)
    (by positivity) (by positivity) he ho h1.1 h2.1 h1.2 h2.2
  refine ⟨Real.pi/4, ?_, by linarith [Real.pi_lt_d2]⟩
  simpa only [a, hfun] using lim

end OMA.R_oeis_a174846_R1
end
