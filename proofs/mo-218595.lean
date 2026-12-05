import OMAStatements.S_mo_218595
import Mathlib
open Filter Asymptotics

lemma hderiv218 : deriv (fun x : ℝ => 2 - Real.exp (-x)) = fun x => Real.exp (-x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => 2 - Real.exp (-x)) (Real.exp (-x)) x := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h2 := (hasDerivAt_const x (2:ℝ)).sub h1
    have e : Real.exp (-x) = 0 - Real.exp (-x) * (-1) := by ring
    rw [e]; exact h2
  exact h.deriv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218595.main) := by
  intro h
  have hpos : ∀ x : ℝ, 1 ≤ 2 - Real.exp (-x) ∨ True := fun _ => Or.inr trivial
  have hb : ∀ x : ℝ, 0 ≤ x → 1 ≤ 2 - Real.exp (-x) := by
    intro x hx
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hle2 : ∀ x : ℝ, 2 - Real.exp (-x) ≤ 2 := fun x => by linarith [Real.exp_pos (-x)]
  have hORV : OMA.S_mo_218595.IsORV (fun x : ℝ => 2 - Real.exp (-x)) := by
    refine ⟨⟨0, fun x hx => by linarith [hb x hx]⟩, ?_⟩
    intro c hc
    constructor
    · apply IsBigO.of_bound 2
      filter_upwards [eventually_ge_atTop 0] with x hx
      have h1 := hb x hx
      have h2 := hle2 (c * x)
      have h3 := hb (c * x) (by positivity)
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      linarith
    · apply IsBigO.of_bound 2
      filter_upwards [eventually_ge_atTop 0] with x hx
      have h1 := hb x hx
      have h2 := hle2 x
      have h3 := hb (c * x) (by positivity)
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      linarith
  have key := h (fun x => 2 - Real.exp (-x)) 0 le_rfl
    (fun x hx => by linarith [hb x hx])
    (fun x _ => by fun_prop)
    hORV
    ⟨0, fun x _ => by rw [hderiv218]; exact Real.exp_pos _⟩
    ⟨0, Or.inr (by
      rw [hderiv218]
      intro x _ y _ hxy
      exact Real.exp_le_exp.mpr (by linarith))⟩
  rw [hderiv218] at key
  obtain ⟨_, hθ⟩ := key
  have hO := (hθ 2 (by norm_num)).2
  obtain ⟨C, hC⟩ := hO.bound
  have hev := hC.and ((Real.tendsto_exp_atTop).eventually_gt_atTop C)
  obtain ⟨x, hx1, hx2⟩ := hev.exists
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le] at hx1
  have e : Real.exp (-x) = Real.exp x * Real.exp (-(2 * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e] at hx1
  have hp := Real.exp_pos (-(2 * x))
  nlinarith
