import OMAStatements.S_oeis_a135406
import Mathlib

open Filter Asymptotics Topology
open OMA.S_oeis_a135406

private theorem cast_top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem log_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp cast_top

private theorem loglog_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp log_top

private theorem shift_scale : (fun n : ℕ => heathBrownScale (n+1)) ~[atTop] heathBrownScale := by
  have hone : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    apply isLittleO_const_left.mpr
    right
    have heq : (fun n : ℕ => ‖(n : ℝ)‖) = (fun n : ℕ => (n : ℝ)) := by
      funext n
      exact Real.norm_of_nonneg (Nat.cast_nonneg n)
    change Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop
    rw [heq]
    exact cast_top
  have hr : (fun n : ℕ => (n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) := IsEquivalent.refl
  have hx : (fun n : ℕ => ((n+1 : ℕ) : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) := by
    apply (hr.add_isLittleO hone).congr_left
    apply Eventually.of_forall
    intro n
    change (n : ℝ) + 1 = ((n+1 : ℕ) : ℝ)
    simp
  have hl := hx.log cast_top
  have hll := hl.log log_top
  have hc : (fun _ : ℕ => (2 : ℝ)) ~[atTop] (fun _ : ℕ => (2 : ℝ)) := IsEquivalent.refl
  exact (((hc.mul hx).mul hl).div hll)

private theorem scales (h : semiprimeCount ~[atTop] countingScale) :
    wolfScale ~[atTop] heathBrownScale := by
  have hx : (fun n : ℕ => 2 * (n : ℝ)^2) ~[atTop] (fun n : ℕ => 2 * (n : ℝ)^2) := IsEquivalent.refl
  apply (hx.div h).congr_right
  filter_upwards [cast_top.eventually_ge_atTop 1, log_top.eventually_ge_atTop 1,
    loglog_top.eventually_ge_atTop 1] with n hn hl hll
  change 2 * (n : ℝ)^2 / countingScale n = heathBrownScale n
  unfold countingScale heathBrownScale
  have hn' : (n : ℝ) ≠ 0 := by linarith
  have hl' : Real.log (n : ℝ) ≠ 0 := by linarith
  have hll' : Real.log (Real.log (n : ℝ)) ≠ 0 := by linarith
  field_simp

private theorem unshift {f g : ℕ → ℝ} (h : (fun n => f (n+1)) ~[atTop] (fun n => g (n+1))) : f ~[atTop] g := by
  have hh : (fun n => (f-g) (n+1)) =o[atTop] (fun n => g (n+1)) := h.isLittleO
  change (f-g) =o[atTop] g
  rw [Asymptotics.isLittleO_iff] at hh ⊢
  intro c hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hh hc)
  apply eventually_atTop.2
  refine ⟨N+1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact hN n (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a135406.main := by
  intro h
  have hw := scales h
  constructor
  · intro hsum
    have hstrict := unshift (hsum.trans shift_scale.symm)
    exact ⟨gapSum - wolfScale, (hstrict.trans hw.symm).isLittleO,
      fun n => by change gapSum n = wolfScale n + (gapSum n - wolfScale n); ring⟩
  · rintro ⟨e, he, heq⟩
    have hr : wolfScale ~[atTop] wolfScale := IsEquivalent.refl
    have hs : gapSum ~[atTop] wolfScale :=
      (hr.add_isLittleO he).congr_left (Eventually.of_forall fun n => (heq n).symm)
    have hi := (hs.trans hw).comp_tendsto (tendsto_add_atTop_nat 1)
    exact hi.trans shift_scale
