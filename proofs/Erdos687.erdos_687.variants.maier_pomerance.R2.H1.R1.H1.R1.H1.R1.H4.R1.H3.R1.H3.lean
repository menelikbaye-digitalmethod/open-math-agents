import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib


-- Step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H3.R1.H3: hypothesis H3 of reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H3.R1
-- Credit: @carterleffen

/-! # Continuity of the finite boundary reference and sieve correction -/

open Filter Real Finset Set MeasureTheory
open scoped Classical Topology
namespace BoundaryContinuity
abbrev Profile := Bool → ℝ → ℝ → ℝ

def JointContinuous (H : Profile) : Prop :=
  ∀ i, Continuous (fun p : ℝ × ℝ => H i p.1 p.2)

noncomputable def upperCutoff (i : Bool) (r b : ℝ) : ℝ :=
  if i then max 1 (min (min 2 b) ((r - 2) / 2)) else max 1 (min 2 b)

noncomputable def gate (H : Profile) (i : Bool) (r b : ℝ) : ℝ :=
  ∫ x : ℝ in 1..upperCutoff i r b, H (!i) (r - x) x / max 1 x

noncomputable def gateIterate : ℕ → Profile → Profile
  | 0, H => H
  | n + 1, H => gate (gateIterate n H)

theorem gateIterate_eq_iterate (n : ℕ) (H : Profile) :
    gateIterate n H = gate^[n] H := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gateIterate, Function.iterate_succ_apply', ih]

theorem upperCutoff_bounds (i : Bool) (r b : ℝ) :
    1 ≤ upperCutoff i r b ∧ upperCutoff i r b ≤ 2 := by
  cases i
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le (by norm_num) ((min_le_left _ _).trans (min_le_left _ _))⟩

theorem upperCutoff_continuous (i : Bool) :
    Continuous (fun p : ℝ × ℝ => upperCutoff i p.1 p.2) := by
  cases i <;> simp only [upperCutoff, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem upperCutoff_odd_small {r b : ℝ} (hr : r ≤ 4) : upperCutoff true r b = 1 := by
  change max 1 (min (min 2 b) ((r - 2) / 2)) = 1
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem continuous_variable_upper_integral
    (F : (ℝ × ℝ) → ℝ → ℝ) (hF : Continuous F.uncurry)
    (c : (ℝ × ℝ) → ℝ) (hc : Continuous c) :
    Continuous (fun p => ∫ x in (1 : ℝ)..c p, F p x) := by
  let G : (ℝ × ℝ) → ℝ → ℝ := fun p t => F p ((c p - 1) * t + 1)
  have hG : Continuous G.uncurry := by
    change Continuous (F.uncurry ∘ (fun q : (ℝ × ℝ) × ℝ => (q.1, (c q.1 - 1) * q.2 + 1)))
    apply hF.comp
    exact continuous_fst.prodMk
      (((hc.comp continuous_fst).sub continuous_const).mul continuous_snd |>.add continuous_const)
  have hi : Continuous (fun p => ∫ t in Icc (0 : ℝ) 1, G p t) :=
    continuous_parametric_integral_of_continuous hG isCompact_Icc
  have heq (p : ℝ × ℝ) : (c p - 1) * (∫ t in Icc (0 : ℝ) 1, G p t) = ∫ x in (1 : ℝ)..c p, F p x := by
    have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) (fun x => F p x) (c p - 1) 1
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc] at h
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel, G] using h
  exact ((hc.sub continuous_const).mul hi).congr heq

theorem gate_continuous {H : Profile} (hH : JointContinuous H) : JointContinuous (gate H) := by
  intro i
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p x => H (!i) (p.1 - x) x / max 1 x
  have hc : Continuous (fun q : (ℝ × ℝ) × ℝ => H (!i) (q.1.1 - q.2) q.2) :=
    (hH (!i)).comp ((continuous_fst.fst.sub continuous_snd).prodMk continuous_snd)
  have hd : Continuous (fun q : (ℝ × ℝ) × ℝ => max 1 q.2) := continuous_const.max continuous_snd
  have hF : Continuous F.uncurry := hc.div hd (fun q => ne_of_gt
    ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left 1 q.2)))
  exact continuous_variable_upper_integral F hF (fun p => upperCutoff i p.1 p.2) (upperCutoff_continuous i)

theorem gateIterate_continuous {H : Profile} (hH : JointContinuous H) (n : ℕ) :
    JointContinuous (gateIterate n H) := by
  induction n with
  | zero => exact hH
  | succ n ih => exact gate_continuous ih

theorem gate_odd_small (H : Profile) {r b : ℝ} (hr : r ≤ 4) : gate H true r b=0 := by
  rw [gate,upperCutoff_odd_small hr,intervalIntegral.integral_same]

theorem gateIterate_depth_zero (H : Profile) (n : ℕ) (i : Bool) {r b : ℝ}
    (hr : r ≤ (n:ℝ)+1) : gateIterate (n+2) H i r b=0 := by
  induction n generalizing i r b with
  | zero =>
    cases i with
    | true => exact gate_odd_small (gateIterate 1 H) (by norm_num at hr; linarith)
    | false =>
      change (∫ x in (1:ℝ)..upperCutoff false r b,gate H true (r-x) x/(max 1 x))=0
      calc
        _ = ∫ _x in (1:ℝ)..upperCutoff false r b,(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le (upperCutoff_bounds false r b).1] at hx
          dsimp only
          rw [gate_odd_small H (by norm_num at hr; linarith [hx.1]),zero_div]
        _ = 0 := by simp
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,gateIterate,gate]
    calc
      _ = ∫ _x in (1:ℝ)..upperCutoff i r b,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (upperCutoff_bounds i r b).1] at hx
        dsimp only
        have hchild : r-x ≤ (n:ℝ)+1 := by push_cast at hr; linarith [hx.1]
        rw [ih (!i) hchild,zero_div]
      _ = 0 := by simp

noncomputable def boundaryTerm (n : ℕ) : Profile := gateIterate n (fun _ _ _ => 1)
theorem boundaryTerm_continuous (n : ℕ) : JointContinuous (boundaryTerm n) := gateIterate_continuous (fun _ => continuous_const) n
theorem boundaryTerm_depth_zero (n : ℕ) (i : Bool) {r b : ℝ} (hr : r ≤ (n:ℝ)+1) : boundaryTerm (n+2) i r b=0 := gateIterate_depth_zero _ n i hr
noncomputable def truncatedReference (N : ℕ) (i : Bool) (r b : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,(-1:ℝ)^n*boundaryTerm n i r b

theorem boundaryTerm_zero_of_index (n : ℕ) (hn : 2 ≤ n) (i : Bool) {r b : ℝ}
    (hr : r ≤ (n:ℝ)-1) : boundaryTerm n i r b=0 := by
  have he : n=(n-2)+2 := by omega
  rw [he]
  apply boundaryTerm_depth_zero
  have hc : ((n-2:ℕ):ℝ)=(n:ℝ)-2 := by rw [Nat.cast_sub hn]; norm_num
  linarith

theorem truncatedReference_stable {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (i : Bool) {r b : ℝ} (hr : r ≤ (N:ℝ)-1) :
    truncatedReference N i r b=truncatedReference M i r b := by
  unfold truncatedReference
  apply Finset.sum_subset (Finset.range_mono hNM)
  intro n _hnM hnN
  have hNn : N ≤ n := le_of_not_gt (by simpa only [Finset.mem_range] using hnN)
  have hrn : r ≤ (n:ℝ)-1 := hr.trans (sub_le_sub_right (by exact_mod_cast hNn) 1)
  rw [boundaryTerm_zero_of_index n (hN.trans hNn) i hrn,mul_zero]

noncomputable def referenceDepth (r : ℝ) : ℕ := ⌈max r 0⌉₊+3

theorem referenceDepth_bounds (r : ℝ) : 2 ≤ referenceDepth r ∧ r ≤ (referenceDepth r : ℝ)-1 := by
  have h := Nat.le_ceil (max r 0)
  have hr : r ≤ max r 0 := le_max_left _ _
  unfold referenceDepth
  constructor
  · omega
  · push_cast
    linarith

noncomputable def boundaryReference (i : Bool) (r b : ℝ) : ℝ :=
  truncatedReference (referenceDepth r) i r b

theorem boundaryReference_eq_truncated (N : ℕ) (hN : 2 ≤ N) (i : Bool)
    {r b : ℝ} (hr : r ≤ (N:ℝ)-1) : boundaryReference i r b=truncatedReference N i r b := by
  unfold boundaryReference
  rcases le_total (referenceDepth r) N with h | h
  · exact truncatedReference_stable (referenceDepth_bounds r).1 h i (referenceDepth_bounds r).2
  · exact (truncatedReference_stable hN h i hr).symm

theorem truncatedReference_continuous (N : ℕ) (i : Bool) :
    Continuous (fun p : ℝ×ℝ => truncatedReference N i p.1 p.2) := by
  apply continuous_finsetSum
  intro n _hn
  exact continuous_const.mul (boundaryTerm_continuous n i)

theorem boundaryReference_continuous (i : Bool) :
    Continuous (fun p : ℝ×ℝ => boundaryReference i p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let N := referenceDepth (p.1+1)
  have hc := (truncatedReference_continuous N i).continuousAt (x:=p)
  apply hc.congr_of_eventuallyEq
  have he : ∀ᶠ q : ℝ×ℝ in 𝓝 p,q.1 < p.1+1 :=
    continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith : p.1 < p.1+1))
  filter_upwards [he] with q hq
  exact boundaryReference_eq_truncated N (referenceDepth_bounds (p.1+1)).1 i
    (hq.le.trans (referenceDepth_bounds (p.1+1)).2)


noncomputable def kernel (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t - 1) / max 1 t

theorem kernel_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (kernel f) := by
  apply Continuous.div (hf.comp (continuous_id.sub continuous_const)) (continuous_const.max continuous_id)
  intro t
  change max (1 : ℝ) t ≠ 0
  have h := le_max_left (1 : ℝ) t
  linarith

noncomputable def stepApprox (σ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun u => 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t

theorem stepApprox_continuous (σ : ℝ) (n : ℕ) : Continuous (stepApprox σ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      have hk := kernel_continuous ih
      have hInt : Continuous (fun u : ℝ => ∫ t in (1 : ℝ)..u, kernel (stepApprox σ n) t) :=
        (intervalIntegral.differentiable_integral_of_continuous hk).continuous
      exact continuous_const.add (continuous_const.mul (hInt.comp (continuous_const.max continuous_id)))

theorem stepApprox_initial (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ 1) : stepApprox σ n u = 1 := by
  cases n <;> simp [stepApprox, max_eq_left hu]

theorem stepApprox_succ_stable (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    stepApprox σ (n + 1) u = stepApprox σ n u := by
  induction n generalizing u with
  | zero => simp only [Nat.cast_zero, zero_add] at hu; simp [stepApprox, max_eq_left hu]
  | succ n ih =>
      change 1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ (n + 1)) t) =
        1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t)
      apply congrArg (fun I : ℝ => 1 + σ * I)
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
      have hmax : max 1 u ≤ (n : ℝ) + 2 := by
        apply max_le
        · have hn0 := Nat.cast_nonneg (α := ℝ) n
          linarith
        · push_cast at hu
          linarith
      have htbound : t - 1 ≤ (n : ℝ) + 1 := by linarith [ht.2]
      unfold kernel
      rw [ih htbound]

theorem stepApprox_stable (σ : ℝ) {n m : ℕ} (hnm : n ≤ m) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 1) : stepApprox σ m u = stepApprox σ n u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      rw [stepApprox_succ_stable σ m, ih]
      have hcast : (n : ℝ) ≤ m := by exact_mod_cast hm
      linarith

noncomputable def delay (σ u : ℝ) : ℝ := stepApprox σ ⌈u⌉₊ u

theorem delay_eq_stepApprox (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    delay σ u = stepApprox σ n u := by
  unfold delay
  have hceil : u ≤ (⌈u⌉₊ : ℝ) + 1 := by have h := Nat.le_ceil u; linarith
  rcases le_total n ⌈u⌉₊ with h | h
  · exact stepApprox_stable σ h hu
  · exact (stepApprox_stable σ h hceil).symm

theorem delay_continuous (σ : ℝ) : Continuous (delay σ) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let n := ⌈u⌉₊ + 1
  have hu : u < (n : ℝ) + 1 := by have h := Nat.le_ceil u; dsimp [n]; push_cast; linarith
  have heq : delay σ =ᶠ[𝓝 u] stepApprox σ n := by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact delay_eq_stepApprox σ n hx.le
  exact (continuousAt_congr heq).mpr (stepApprox_continuous σ n).continuousAt

theorem delay_initial (σ : ℝ) {u : ℝ} (hu : u ≤ 1) : delay σ u = 1 := by
  rw [delay_eq_stepApprox σ 0 (by simpa using hu)]
  rfl

private theorem delay_rec_form (c : ℝ) (n : ℕ) :
  Nat.rec (motive := fun _ => ℝ → ℝ)
    (fun _ => 1) (fun _ g v => 1 + c * ∫ t in (1 : ℝ)..max 1 v,
      g (t - 1) / max 1 t) n = stepApprox c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun v => 1 + c * ∫ t in (1 : ℝ)..max 1 v, _ / max 1 t) = _
    rw [ih]
    rfl


lemma baseline_eq (A s : ℝ) :
    (if s ≤ 2 then 0 else A*(delay 1 (s-1)-delay (-1) (s-1))/(2*s)) =
      A*(delay 1 (s-1)-delay (-1) (s-1))/(2*s) := by
  split_ifs with hs
  · rw [delay_initial 1 (by linarith : s-1≤1), delay_initial (-1) (by linarith : s-1≤1)]
    simp
  · rfl

lemma pair (A : ℝ) (i : Bool) :
    ContinuousOn (fun r : ℝ => boundaryReference i r 2 -
      (if i then A*(delay 1 (r/2-1)+delay (-1) (r/2-1))/(2*(r/2)) else
        if r/2≤2 then 0 else A*(delay 1 (r/2-1)-delay (-1) (r/2-1))/(2*(r/2)))/2) (Ici 2) := by
  have ref : Continuous (fun r : ℝ => boundaryReference i r 2) :=
    (boundaryReference_continuous i).comp (continuous_id.prodMk continuous_const)
  have plus : Continuous (fun r : ℝ => delay 1 (r/2-1)) :=
    (delay_continuous 1).comp ((continuous_id.div_const 2).sub continuous_const)
  have minus : Continuous (fun r : ℝ => delay (-1) (r/2-1)) :=
    (delay_continuous (-1)).comp ((continuous_id.div_const 2).sub continuous_const)
  have denom : Continuous (fun r : ℝ => 2*(r/2)) := continuous_const.mul (continuous_id.div_const 2)
  have nz : ∀ r ∈ Ici (2:ℝ), 2*(r/2) ≠ 0 := fun r hr => by
    change 2 ≤ r at hr
    linarith
  apply ref.continuousOn.sub
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte, baseline_eq]
    exact (((continuous_const.mul (plus.sub minus)).continuousOn.div denom.continuousOn nz).div_const 2)
  · simp only [↓reduceIte]
    exact (((continuous_const.mul (plus.add minus)).continuousOn.div denom.continuousOn nz).div_const 2)
end BoundaryContinuity

open BoundaryContinuity in
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro i
  have hgate : gate = (fun (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) =>
    ∫ x in (1:ℝ)..(if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)), v (!i) (r-x) x/max 1 x) := rfl
  simpa only [boundaryReference, truncatedReference, boundaryTerm, referenceDepth,
    gateIterate_eq_iterate, hgate, delay, ← delay_rec_form] using
    pair (2*exp eulerMascheroniConstant) i
