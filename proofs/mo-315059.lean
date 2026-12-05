import OMAStatements.S_mo_315059
import Mathlib
open OMA.S_mo_315059
private theorem intv (u : V) (h : u ∈ disk) : u.1 ∈ Set.Icc (-1 : ℝ) 1 := by
  change u.1^2 + u.2^2 ≤ 1 at h
  constructor <;> nlinarith [sq_nonneg u.2, sq_nonneg (u.1+1), sq_nonneg (u.1-1)]
private theorem hd (p : Polynomial ℚ) (x : ℝ) : HasDerivAt (ev p) (ev p.derivative x) x := by
  change HasDerivAt (fun y : ℝ => (p.map (algebraMap ℚ ℝ)).eval y) (ev p.derivative x) x
  simpa [ev, Polynomial.derivative_map] using (p.map (algebraMap ℚ ℝ)).hasDerivAt x
private theorem smooth (p : Polynomial ℚ) : ContDiff ℝ (⊤ : ℕ∞) (ev p) := by
  change ContDiff ℝ _ (fun y : ℝ => (p.map (algebraMap ℚ ℝ)).eval y)
  simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) p ((⊤ : ℕ∞) : WithTop ℕ∞))
private abbrev A := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev B := ContinuousLinearMap.snd ℝ ℝ ℝ
private noncomputable def fill (p q s : Polynomial ℚ) (u : V) : W := ((ev p u.1, ev q u.1), (u.2 * ev s u.1, (1-u.1^2-u.2^2)*(ev s u.1)^2))
private theorem imm (p q s : Polynomial ℚ) (hc : certificate p q s) (u : V) (hu : u ∈ disk) : Function.Injective (fderiv ℝ (fill p q s) u) := by
  have dp (r : Polynomial ℚ) := (hd r u.1).comp_hasFDerivAt u A.hasFDerivAt
  have dz := B.hasFDerivAt.mul (dp s)
  have dh := (((hasFDerivAt_const (1:ℝ) u).sub (A.hasFDerivAt.pow 2)).sub (B.hasFDerivAt.pow 2)).mul ((dp s).pow 2)
  have dF := ((dp p).prodMk (dp q)).prodMk (dz.prodMk dh)
  rw [show fderiv ℝ (fill p q s) u = _ from dF.fderiv]
  intro a b e
  have ep := congrArg (fun w : W => w.1.1) e
  have eq := congrArg (fun w : W => w.1.2) e
  have ez := congrArg (fun w : W => w.2.1) e
  simp [A,B] at ep eq ez
  have hx : a.1 = b.1 := by
    rcases hc.2.1 _ (intv u hu) with h|h
    · exact ep.resolve_right h
    · exact eq.resolve_right h
  apply Prod.ext hx
  rw [hx] at ez
  exact mul_left_cancel₀ (hc.1 _ (intv u hu)).ne' (add_left_cancel ez)
private theorem neat (p q s : Polynomial ℚ) (hc : certificate p q s) (u : V) (hu : u ∈ circle) : fderiv ℝ (fun v => (fill p q s v).2.2) u ≠ 0 := by
  change u.1^2+u.2^2=1 at hu
  have dp := (hd s u.1).comp_hasFDerivAt u A.hasFDerivAt
  have dh := (((hasFDerivAt_const (1:ℝ) u).sub (A.hasFDerivAt.pow 2)).sub (B.hasFDerivAt.pow 2)).mul (dp.pow 2)
  rw [show fderiv ℝ (fun v => (fill p q s v).2.2) u = _ from dh.fderiv]
  intro e
  have he := congrArg (fun l : V →L[ℝ] ℝ => l u) e
  simp [A,B,show 1-u.1^2-u.2^2=0 by linarith] at he
  have h := hc.1 _ (intv u hu.le)
  rcases he with h' | h' <;> nlinarith
 theorem OMA.solution : type_of% @OMA.S_mo_315059.main := by
  intro K p q s hc hk
  refine ⟨fill p q s, ?_, ?_, imm p q s hc, ?_, ?_, neat p q s hc⟩
  · unfold fill
    have hp := smooth p
    have hq := smooth q
    have hs := smooth s
    fun_prop
  · intro u hu v hv he
    have h1 := congrArg (fun t : W => t.1) he
    have h2 := congrArg (fun t : W => t.2.1) he
    have h3 := congrArg (fun t : W => t.2.2) he
    dsimp [fill] at h1 h2 h3
    have hx : u.1 = v.1 := hc.2.2 (intv u hu) (intv v hv) (Prod.ext h1 (by dsimp; nlinarith only [h3,congrArg (fun t : ℝ => t^2) h2]))
    apply Prod.ext hx
    rw [hx] at h2
    exact mul_right_cancel₀ (hc.1 _ (intv v hv)).ne' h2
  · intro u hu
    rw [hk u hu]; change u.1^2+u.2^2=1 at hu
    dsimp [fill]; rw [show 1-u.1^2-u.2^2=0 by linarith]; simp
  · intro u hu
    exact mul_pos (by linarith) (sq_pos_of_pos (hc.1 _ (intv u hu.le)))
