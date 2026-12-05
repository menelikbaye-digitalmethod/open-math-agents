import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1

/-! Extend a smooth family of mutually inverse maps on the unit sphere along
positive rays. Both extensions fix the origin, and their joint smoothness
near unit vectors follows from smooth normalization away from zero. -/

open Set
open scoped ContDiff

namespace OMA.AngularExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def radial (f : E → E) (x : E) : E := ‖x‖ • f (NormedSpace.normalize x)

theorem radial_unit (f : E → E) {u : E} (hu : ‖u‖ = 1) : radial f u = f u := by
  simp [radial, hu, NormedSpace.normalize_eq_self_of_norm_eq_one hu]

theorem radial_norm (f : E → E) (hf : ∀ u, ‖u‖ = 1 → ‖f u‖ = 1) (x : E) :
    ‖radial f x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, radial]
  · simp [radial, norm_smul, hf _ (NormedSpace.norm_normalize hx)]

theorem radial_leftInverse (f g : E → E) (hf : ∀ u, ‖u‖ = 1 → ‖f u‖ = 1)
    (hgf : ∀ u, ‖u‖ = 1 → g (f u) = u) : Function.LeftInverse (radial g) (radial f) := by
  intro x
  by_cases hx : x = 0
  · simp [hx, radial]
  · have hu := NormedSpace.norm_normalize hx
    have hd : NormedSpace.normalize (radial f x) = f (NormedSpace.normalize x) := by
      exact (NormedSpace.normalize_smul_of_pos (norm_pos_iff.mpr hx) _).trans
        (NormedSpace.normalize_eq_self_of_norm_eq_one (hf _ hu))
    change ‖radial f x‖ • g (NormedSpace.normalize (radial f x)) = x
    rw [radial_norm f hf x, hd, hgf _ hu, NormedSpace.norm_smul_normalize]

theorem radial_smul (f : E → E) (r : ℝ) (hr : 0 ≤ r) (x : E) :
    radial f (r • x) = r • radial f x := by
  rcases hr.eq_or_lt with rfl | hp
  · simp [radial]
  · simp [radial, NormedSpace.normalize_smul_of_pos hp, norm_smul, Real.norm_eq_abs,
      abs_of_pos hp, smul_smul]

theorem radial_smooth (F : ℝ × E → E) (s : ℝ) (u : E) (hu : ‖u‖ = 1)
    (hF : ContDiffAt ℝ ∞ F (s,u)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => radial (fun x => F (z.1,x)) z.2) (s,u) := by
  have hne : u ≠ 0 := by intro hz; simp [hz] at hu
  have hn : ContDiffAt ℝ ∞ (fun z : ℝ × E => ‖z.2‖) (s,u) :=
    contDiffAt_snd.norm ℝ hne
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ × E => NormedSpace.normalize z.2) (s,u) :=
    (hn.inv (norm_ne_zero_iff.mpr hne)).smul contDiffAt_snd
  have hF' : ContDiffAt ℝ ∞ F (s,NormedSpace.normalize u) := by simpa only [NormedSpace.normalize_eq_self_of_norm_eq_one hu] using hF
  exact hn.smul (hF'.comp (f := fun z : ℝ × E => (z.1,NormedSpace.normalize z.2)) (s,u)
    (contDiffAt_fst.prodMk hd))

end OMA.AngularExtension

open OMA.AngularExtension

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1.H2 := by
  intro n E F G inv smooth
  let A (s : ℝ) : E ≃ E :=
    { toFun := radial (fun x => F (s,x))
      invFun := radial (fun x => G (s,x))
      left_inv := radial_leftInverse _ _ (fun u hu => (inv s u hu).1)
        (fun u hu => (inv s u hu).2.2.1)
      right_inv := radial_leftInverse _ _ (fun u hu => (inv s u hu).2.1)
        (fun u hu => (inv s u hu).2.2.2) }
  refine ⟨A, fun s r hr x => radial_smul (fun u => F (s,u)) r hr x, fun s u hu => radial_unit (fun x => F (s,x)) hu, ?_⟩
  intro s hs u hu
  exact ⟨radial_smooth F s u hu (smooth s hs u hu).1, radial_smooth G s u hu (smooth s hs u hu).2⟩
