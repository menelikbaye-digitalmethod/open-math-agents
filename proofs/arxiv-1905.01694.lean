import OMAStatements.S_arxiv_1905_01694
import Mathlib

-- Problem: the harmonic mean of two functions in the classes U, P, M, N of normalized
-- univalent functions stays in the class (arXiv 1905.01694, Theorems 1-3 of Ali, Obradovic
-- and Ponnusamy, and the remark for P).
-- Upstream: statements/arxiv-1905.01694.lean (declaration OMA.S_arxiv_1905_01694.main)
-- Credit: @marcusbuffett
-- Proof: write u = z / f(z). On the punctured disk f'(z) (z / f(z))^2 = u - z u', so each
-- defining operator is an affine expression in u and its first three derivatives. The harmonic
-- mean F satisfies z / F(z) = (z / f(z) + z / g(z)) / 2 there, hence each operator of F is the
-- average of the operators of f and g, and the triangle inequality gives the bound. F itself is
-- holomorphic and normalized at 0 because F(z) = z * 2 p q / (p + q) with p = f(z)/z and
-- q = g(z)/z holomorphic, p(0) = q(0) = 1.

namespace OMA.P190501694

open OMA.S_arxiv_1905_01694 Metric Set

/-- The punctured unit disk. -/
def Dp : Set ℂ := ball (0 : ℂ) 1 \ {0}

lemma isOpen_Dp : IsOpen Dp := isOpen_ball.sdiff isClosed_singleton

lemma mem_Dp {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) : z ∈ Dp := ⟨hz, hz0⟩

lemma u_diff {f : ℂ → ℂ} (hf : IsNormalized f) :
    DifferentiableOn ℂ (fun w => w / f w) Dp := by
  intro z hz
  have hfz : f z ≠ 0 := hf.2.2.2 z hz.1 hz.2
  have hdf : DifferentiableAt ℂ f z := (hf.1 z hz.1).differentiableAt (isOpen_ball.mem_nhds hz.1)
  exact (differentiableAt_id.div hdf hfz).differentiableWithinAt

lemma u_analytic {f : ℂ → ℂ} (hf : IsNormalized f) :
    AnalyticOnNhd ℂ (fun w => w / f w) Dp :=
  (u_diff hf).analyticOnNhd isOpen_Dp

/-- `f'(z) (z / f(z))^2 = u - z u'` with `u = z / f(z)`. -/
lemma key {f : ℂ → ℂ} (hf : IsNormalized f) {z : ℂ} (hz : z ∈ Dp) :
    deriv f z * (z / f z) ^ 2 = z / f z - z * deriv (fun w => w / f w) z := by
  have hfz : f z ≠ 0 := hf.2.2.2 z hz.1 hz.2
  have hdf : DifferentiableAt ℂ f z := (hf.1 z hz.1).differentiableAt (isOpen_ball.mem_nhds hz.1)
  have h := (hasDerivAt_id' z).div hdf.hasDerivAt hfz
  have h' : deriv (fun w => w / f w) z = (1 * f z - z * deriv f z) / f z ^ 2 := h.deriv
  rw [h']
  field_simp
  ring

lemma F_normalized {f g : ℂ → ℂ} (hf : IsNormalized f) (hg : IsNormalized g)
    (hs : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z + g z ≠ 0) : IsNormalized (harmonicMean f g) := by
  have h0 : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  set p := dslope f 0 with hpdef
  set q := dslope g 0 with hqdef
  have hp : DifferentiableOn ℂ p (ball 0 1) := (Complex.differentiableOn_dslope h0).2 hf.1
  have hq : DifferentiableOn ℂ q (ball 0 1) := (Complex.differentiableOn_dslope h0).2 hg.1
  have p0 : p 0 = 1 := by rw [hpdef, dslope_same]; exact hf.2.2.1
  have q0 : q 0 = 1 := by rw [hqdef, dslope_same]; exact hg.2.2.1
  have fz : ∀ z, f z = z * p z := by
    intro z
    have := sub_smul_dslope f 0 z
    rw [hf.2.1, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have gz : ∀ z, g z = z * q z := by
    intro z
    have := sub_smul_dslope g 0 z
    rw [hg.2.1, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have psum : ∀ z ∈ ball (0 : ℂ) 1, p z + q z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [p0, q0]; norm_num
    · intro h
      apply hs z hz hz0
      rw [fz, gz, ← mul_add, h, mul_zero]
  set G : ℂ → ℂ := fun z => z * (2 * p z * q z / (p z + q z)) with hGdef
  have hEq : EqOn (harmonicMean f g) G (ball 0 1) := by
    intro z hz
    simp only [harmonicMean, hGdef]
    rw [fz, gz]
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have h1 := psum z hz
      rw [show z * p z + z * q z = z * (p z + q z) by ring]
      field_simp
  have hH : DifferentiableOn ℂ (fun z => 2 * p z * q z / (p z + q z)) (ball 0 1) :=
    (((differentiableOn_const 2).mul hp).mul hq).div (hp.add hq) psum
  have hG : DifferentiableOn ℂ G (ball 0 1) := differentiableOn_id.mul hH
  refine ⟨hG.congr hEq, ?_, ?_, ?_⟩
  · simp [harmonicMean, hf.2.1, hg.2.1]
  · have hev : harmonicMean f g =ᶠ[nhds 0] G := Filter.eventuallyEq_of_mem h0 hEq
    rw [hev.deriv_eq]
    have hHd : DifferentiableAt ℂ (fun z => 2 * p z * q z / (p z + q z)) 0 :=
      (hH 0 (mem_ball_self one_pos)).differentiableAt h0
    have hd := (hasDerivAt_id' (0 : ℂ)).mul hHd.hasDerivAt
    have hd' : deriv G 0 = 1 * (2 * p 0 * q 0 / (p 0 + q 0)) +
        0 * deriv (fun z => 2 * p z * q z / (p z + q z)) 0 := hd.deriv
    rw [hd', p0, q0]
    norm_num
  · intro z hz hz0
    simp only [harmonicMean]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (hf.2.2.2 z hz hz0))
      (hg.2.2.2 z hz hz0)) (hs z hz hz0)

/-- The iterated derivatives of `z / F(z)` are the averages of those of `z / f(z)` and
`z / g(z)` on the punctured disk. -/
lemma avg_iter {f g : ℂ → ℂ} (hf : IsNormalized f) (hg : IsNormalized g)
    (hs : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z + g z ≠ 0) (k : ℕ) :
    EqOn (deriv^[k] (fun w => w / harmonicMean f g w))
      (fun w => (deriv^[k] (fun w => w / f w) w + deriv^[k] (fun w => w / g w) w) / 2) Dp := by
  induction k with
  | zero =>
    intro z hz
    have hfz : f z ≠ 0 := hf.2.2.2 z hz.1 hz.2
    have hgz : g z ≠ 0 := hg.2.2.2 z hz.1 hz.2
    have hsz : f z + g z ≠ 0 := hs z hz.1 hz.2
    simp only [Function.iterate_zero, id, harmonicMean]
    field_simp
    ring
  | succ k ih =>
    intro z hz
    have hd := ih.deriv isOpen_Dp hz
    simp only [Function.iterate_succ_apply']
    rw [hd]
    have hA : DifferentiableAt ℂ (deriv^[k] (fun w => w / f w)) z :=
      (((u_analytic hf).iterated_deriv k) z hz).differentiableAt
    have hB : DifferentiableAt ℂ (deriv^[k] (fun w => w / g w)) z :=
      (((u_analytic hg).iterated_deriv k) z hz).differentiableAt
    rw [deriv_div_const]
    exact congrArg (· / 2) (deriv_add hA hB)

lemma avg_norm {a b : ℂ} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖(a + b) / 2‖ ≤ c := by
  rw [norm_div]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith [norm_add_le a b]

theorem solve :
    ∀ f g : ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z + g z ≠ 0) →
      (f ∈ classU → g ∈ classU → harmonicMean f g ∈ classU) ∧
      (f ∈ classP → g ∈ classP → harmonicMean f g ∈ classP) ∧
      (f ∈ classM → g ∈ classM → harmonicMean f g ∈ classM) ∧
      (f ∈ classN → g ∈ classN → harmonicMean f g ∈ classN) := by
  intro f g hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hf, hfU⟩ ⟨hg, hgU⟩
    have hF := F_normalized hf hg hs
    refine ⟨hF, fun z hz hz0 => ?_⟩
    have hzD := mem_Dp hz hz0
    have e : opU (harmonicMean f g) z = (opU f z + opU g z) / 2 := by
      simp only [opU]
      rw [key hF hzD, key hf hzD, key hg hzD]
      have h0 := avg_iter hf hg hs 0 hzD
      have h1 := avg_iter hf hg hs 1 hzD
      simp only [Function.iterate_zero, id, Function.iterate_one] at h0 h1
      rw [h0, h1]
      ring
    rw [e]
    exact avg_norm (hfU z hz hz0) (hgU z hz hz0)
  · rintro ⟨hf, hfP⟩ ⟨hg, hgP⟩
    have hF := F_normalized hf hg hs
    refine ⟨hF, fun z hz hz0 => ?_⟩
    have hzD := mem_Dp hz hz0
    have e : opP (harmonicMean f g) z = (opP f z + opP g z) / 2 := by
      simp only [opP]
      exact avg_iter hf hg hs 2 hzD
    rw [e]
    exact avg_norm (hfP z hz hz0) (hgP z hz hz0)
  · rintro ⟨hf, hfM⟩ ⟨hg, hgM⟩
    have hF := F_normalized hf hg hs
    refine ⟨hF, fun z hz hz0 => ?_⟩
    have hzD := mem_Dp hz hz0
    have e : opM (harmonicMean f g) z = (opM f z + opM g z) / 2 := by
      simp only [opM]
      rw [key hF hzD, key hf hzD, key hg hzD]
      have h0 := avg_iter hf hg hs 0 hzD
      have h1 := avg_iter hf hg hs 1 hzD
      have h2 := avg_iter hf hg hs 2 hzD
      simp only [Function.iterate_zero, id, Function.iterate_one] at h0 h1
      rw [h0, h1, h2]
      ring
    rw [e]
    exact avg_norm (hfM z hz hz0) (hgM z hz hz0)
  · rintro ⟨hf, hfN⟩ ⟨hg, hgN⟩
    have hF := F_normalized hf hg hs
    refine ⟨hF, fun z hz hz0 => ?_⟩
    have hzD := mem_Dp hz hz0
    have e : opN (harmonicMean f g) z = (opN f z + opN g z) / 2 := by
      simp only [opN]
      rw [key hF hzD, key hf hzD, key hg hzD]
      have h0 := avg_iter hf hg hs 0 hzD
      have h1 := avg_iter hf hg hs 1 hzD
      have h3 := avg_iter hf hg hs 3 hzD
      simp only [Function.iterate_zero, id, Function.iterate_one] at h0 h1
      rw [h0, h1, h3]
      ring
    rw [e]
    exact avg_norm (hfN z hz hz0) (hgN z hz hz0)

end OMA.P190501694

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01694.main := by
  exact OMA.P190501694.solve
