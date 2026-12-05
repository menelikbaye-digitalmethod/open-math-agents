import OMAReductions.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1

-- Reduction InscribedSquare.exists_inscribed_rectangle_of_smooth.R1.H1.R1.H1.R1 of step InscribedSquare.exists_inscribed_rectangle_of_smooth.R1.H1.R1.H1
-- Credit: @andrewleber

/-!
# Descent of the smoothed chord torus to a Lagrangian Klein bottle

Reference: Greene and Lobb, The Rectangular Peg Problem, Proposition 1.1 and the proof
of the main theorem. The punctured-plane fold identifies precisely opposite vectors.
-/

namespace OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1

open Topology ContDiff Manifold
open scoped EuclideanGeometry

/-- The equivariant orientable torus supplied by Greene and Lobb's smoothing
in Proposition 1.1 of The Rectangular Peg Problem. Its two periods are 2 and 1,
and translation by one in the first coordinate combined with reflection in the
second lifts the ambient sign involution. Every extra double point is inherited
from a crossing of the original tori, with its location recorded. -/
def H1 : Prop :=
  ∀ (γ : Circle → ℝ²), IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ →
    ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 →
      let e := Complex.orthonormalBasisOneI.repr.symm
      let f (v : ℂ) := v^2 / ((Real.sqrt 2 : ℂ) * (‖v‖ : ℂ))
      ∃ G : ℝ × ℝ → ℂ × ℂ,
        ContDiff ℝ ∞ G ∧ (∀ p, (G p).2 ≠ 0) ∧
        (∀ x y : ℝ, G (x + 1, -y) = ((G (x,y)).1, -(G (x,y)).2) ∧ G (x,y+1) = G (x,y)) ∧
        (∀ p : ℝ × ℝ, LinearIndependent ℝ ![fderiv ℝ G p (1,0), fderiv ℝ G p (0,1)]) ∧
        (∀ p q : ℝ × ℝ, G p = G q →
          (∃ m n : ℤ, q.1 = p.1 + 2 * (m : ℝ) ∧ q.2 = p.2 + (n : ℝ)) ∨
          ∃ a b c d : Circle, a ≠ c ∧ b ≠ d ∧
            (e (γ a) + e (γ c)) / 2 = (e (γ b) + e (γ d)) / 2 ∧
            f ((e (γ b) - e (γ d)) / 2) = w * f ((e (γ a) - e (γ c)) / 2) ∧
            ((e (γ b) + e (γ d)) / 2, (e (γ b) - e (γ d)) / 2) = G p) ∧
        (∀ p : ℝ × ℝ,
          let dx := fderiv ℝ G p (1,0)
          let dy := fderiv ℝ G p (0,1)
          (starRingEnd ℂ dx.1 * dy.1 + starRingEnd ℂ dx.2 * dy.2).im = 0)

/-- The radial angle-doubling map on the punctured plane is smooth and preserves
the standard area form. This is the analytic ingredient in descent. -/
def H2 : Prop :=
  let f (z : ℂ) := z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))
  ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ f z ∧
    ∀ a b : ℂ, (starRingEnd ℂ (fderiv ℝ f z a) * fderiv ℝ f z b).im =
      (starRingEnd ℂ a * b).im

private lemma norm_fold (z : ℂ) :
    ‖z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))‖ = ‖z‖ / Real.sqrt 2 := by
  by_cases hz : z = 0
  · simp [hz]
  · have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    simp only [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs, abs_of_nonneg (norm_nonneg _)]
    field_simp [hs.ne', norm_ne_zero_iff.mpr hz]

private lemma fold_fibers {a b : ℂ} (ha : a ≠ 0)
    (h : a^2 / ((Real.sqrt 2 : ℂ) * (‖a‖ : ℂ)) = b^2 / ((Real.sqrt 2 : ℂ) * (‖b‖ : ℂ))) :
    b = a ∨ b = -a := by
  have hn := congrArg norm h
  simp only [norm_fold] at hn
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hab : ‖a‖ = ‖b‖ := (div_left_inj' hs).mp hn
  rw [← hab] at h
  have hh : (Real.sqrt 2 : ℂ) * (‖a‖ : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hs) (by exact_mod_cast norm_ne_zero_iff.mpr ha)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp ((div_left_inj' hh).mp h).symm

private lemma area_injective (L : ℂ →L[ℝ] ℂ)
    (h : ∀ a b, (starRingEnd ℂ (L a) * L b).im = (starRingEnd ℂ a * b).im) :
    Function.Injective L := by
  apply (injective_iff_map_eq_zero L).mpr
  intro a ha
  have hz := h a (Complex.I*a)
  have he : starRingEnd ℂ a * (Complex.I * a) = Complex.I * (Complex.normSq a : ℂ) := by
    rw [← Complex.mul_conj]; ring
  simp only [ha, map_zero, zero_mul, Complex.zero_im, he, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] at hz
  exact Complex.normSq_eq_zero.mp hz.symm

theorem main : H1 → H2 → OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1.H1 := by
  intro upstairs area γ hγ w hw hw1 e hdis
  obtain ⟨G, smooth, offAxis, periods, immersion, classify, lagrangian⟩ := upstairs γ hγ w hw hw1
  have fibers (p q : ℝ × ℝ) (he : G p = G q) :
      ∃ m n : ℤ, q.1 = p.1 + 2 * (m : ℝ) ∧ q.2 = p.2 + (n : ℝ) := by
    refine (classify p q he).resolve_right ?_
    rintro ⟨a,b,c,d,hac,hbd,hmid,hrot,_⟩
    exact hdis a b c d hac hbd ⟨hmid,hrot⟩
  let f (z : ℂ) := z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))
  let P : ℂ × ℂ → ℂ × ℂ := Prod.map id f
  let F := P ∘ G
  have hf (p : ℝ × ℝ) : ContDiffAt ℝ ∞ f (G p).2 := (area _ (offAxis p)).1
  let L (p : ℝ × ℝ) := (ContinuousLinearMap.id ℝ ℂ).prodMap (fderiv ℝ f (G p).2)
  have dF (p : ℝ × ℝ) : fderiv ℝ F p = (L p).comp (fderiv ℝ G p) := by
    have dp : HasFDerivAt P (L p) (G p) :=
      HasFDerivAt.prodMap (G p) (hasFDerivAt_id (G p).1) ((hf p).differentiableAt (by simp)).hasFDerivAt
    exact (dp.comp p ((smooth.differentiable (by simp)) p).hasFDerivAt).fderiv
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    have hs : ContDiffAt ℝ ∞ (fun x => f (G x).2) p := by
      simpa only [Function.comp_def] using (hf p).comp p smooth.snd.contDiffAt
    exact smooth.fst.contDiffAt.prodMk hs
  · intro x y
    obtain ⟨hgl, hper⟩ := periods x y
    change P (G (x+1,-y)) = P (G (x,y)) ∧ P (G (x,y+1)) = P (G (x,y))
    rw [hgl, hper]
    simp [P, f, Prod.map]
  · intro p
    have hinj : Function.Injective (L p) := by
      intro a b he
      change (a.1, fderiv ℝ f (G p).2 a.2) = (b.1, fderiv ℝ f (G p).2 b.2) at he
      exact Prod.ext (Prod.mk.inj he).1
        (area_injective _ (area _ (offAxis p)).2 (Prod.mk.inj he).2)
    have hli := (immersion p).map' (L p).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
    rw [dF]
    have hfamily : ![((L p).comp (fderiv ℝ G p)) (1,0), ((L p).comp (fderiv ℝ G p)) (0,1)] =
        (L p).toLinearMap ∘ ![fderiv ℝ G p (1,0), fderiv ℝ G p (0,1)] := by
      funext i
      fin_cases i <;> rfl
    rw [hfamily]
    exact hli
  · intro p q he
    change ((G p).1, f (G p).2) = ((G q).1, f (G q).2) at he
    have hfst : (G p).1 = (G q).1 := (Prod.mk.inj he).1
    have hsnd : f (G p).2 = f (G q).2 := (Prod.mk.inj he).2
    rcases fold_fibers (offAxis p) hsnd with hpos | hneg
    · obtain ⟨m,n,hm,hn⟩ := fibers p q (Prod.ext hfst hpos.symm)
      refine ⟨2*m, n, ?_, ?_⟩
      · simpa using hm
      · simpa using hn
    · have hgl := (periods p.1 p.2).1
      have hhit : G (p.1+1,-p.2) = G q := hgl.trans (Prod.ext hfst hneg.symm)
      obtain ⟨m,n,hm,hn⟩ := fibers _ q hhit
      refine ⟨2*m+1, n, ?_, ?_⟩
      · dsimp only at hm
        push_cast
        linarith
      · have ho : ¬ Even (2*m+1) := by rintro ⟨k,hk⟩; omega
        simpa only [if_neg ho] using hn
  · intro p
    dsimp only
    rw [dF]
    change (starRingEnd ℂ (fderiv ℝ G p (1,0)).1 * (fderiv ℝ G p (0,1)).1 +
      starRingEnd ℂ (fderiv ℝ f (G p).2 (fderiv ℝ G p (1,0)).2) *
        fderiv ℝ f (G p).2 (fderiv ℝ G p (0,1)).2).im = 0
    rw [Complex.add_im, (area _ (offAxis p)).2]
    exact (Complex.add_im ..) ▸ lagrangian p

end OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1
