import OMAStatements.S_mo_251929
import Mathlib
open Matrix OMA.S_mo_251929
private theorem mvD {n k : ℕ} {B B' : ℝ → Matrix (Fin n) (Fin k) ℝ} {u : ℝ → Fin k → ℝ} {v : Fin k → ℝ} {t : ℝ}
 (h : ∀ i j, HasDerivAt (fun s => B s i j) (B' t i j) t) (hu : HasDerivAt u v t) :
 HasDerivAt (fun s => B s *ᵥ u s) (B' t *ᵥ u t + B t *ᵥ v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (h i j).mul (hasDerivAt_pi.mp hu j))
private theorem massD {M : Mass} {u : ℝ → V} {v : V} {t : ℝ} (h : HasDerivAt u v t) : HasDerivAt (fun s => M⁻¹ *ᵥ u s) (M⁻¹ *ᵥ v) t := by
  simpa using mvD (B := fun _ => M⁻¹) (B' := fun _ => 0) (fun i j => hasDerivAt_const t (M⁻¹ i j)) h
private theorem solveJet (M : Mass) (J : Jac) (c : U) (f : V) (x : U)
    (h : IsUnit (J * M⁻¹ * J.transpose).det) :
    c + J *ᵥ (M⁻¹ *ᵥ (f + J.transpose *ᵥ x)) = 0 ↔ x = (J * M⁻¹ * J.transpose)⁻¹ *ᵥ (-(c + J *ᵥ (M⁻¹ *ᵥ f))) := by
  let S := J * M⁻¹ * J.transpose
  let y := -(c + J *ᵥ (M⁻¹ *ᵥ f))
  have he : c + J *ᵥ (M⁻¹ *ᵥ (f + J.transpose *ᵥ x)) = 0 ↔ S *ᵥ x = y := by
    dsimp [S,y]
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    constructor <;> intro hh <;> abel_nf at * <;> linear_combination (norm := abel) hh
  rw [he]
  change S *ᵥ x = y ↔ x = S⁻¹ *ᵥ y
  constructor
  · intro hx
    rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S h, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S h, Matrix.one_mulVec]
private theorem zeroder {f g : ℝ → U} (h : ∀ t, HasDerivAt f (g t) t) (hf : ∀ t, f t = 0) (t : ℝ) : g t = 0 := by
  have H : f = fun _ => 0 := funext hf
  exact (h t).unique (H ▸ hasDerivAt_const t (0 : U))
private theorem fromzero {f : ℝ → U} (h : ∀ t, HasDerivAt f 0 t) (hf : f 0 = 0) (t : ℝ) : f t = 0 := by
  exact (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0).trans hf

theorem OMA.solution : type_of% @OMA.S_mo_251929.main := by
  intro M A A₁ J J₁ J₂ J₃ w p m hm hs hA hj hj' hj'' hw hp hμ hw0 hp0
  let v := fun t => M⁻¹ *ᵥ p t
  let a := fun t => M⁻¹ *ᵥ (A t *ᵥ w t + (J t).transpose *ᵥ m t)
  let f := fun t => A₁ t *ᵥ w t + A t *ᵥ v t + (J₁ t).transpose *ᵥ m t
  let b := fun t r => M⁻¹ *ᵥ (f t + (J t).transpose *ᵥ r)
  let C := fun t => J t *ᵥ w t
  let D := fun t => J₁ t *ᵥ w t + J t *ᵥ v t
  let E := fun t => J₂ t *ᵥ w t + (2:ℝ) • (J₁ t *ᵥ v t) + J t *ᵥ a t
  let L := fun t => J₃ t *ᵥ w t + (3:ℝ) • (J₂ t *ᵥ v t) + (3:ℝ) • (J₁ t *ᵥ a t)
  have hv (t) : HasDerivAt v (a t) t := massD (hp t)
  have ha (t) : HasDerivAt a (b t (deriv m t)) t := by
    have hat := (mvD (hA t) (hw t)).fun_add (mvD (B := fun s => (J s).transpose) (B' := fun s => (J₁ s).transpose) (fun i j => hj t j i) (hμ t).hasDerivAt)
    have hat' := massD (M := M) hat
    change HasDerivAt a (M⁻¹ *ᵥ (((A₁ t *ᵥ w t + A t *ᵥ v t) + (J₁ t).transpose *ᵥ m t) + (J t).transpose *ᵥ deriv m t)) t
    rw [add_assoc (A₁ t *ᵥ w t + A t *ᵥ v t)]
    exact hat'
  have hc (t) : HasDerivAt C (D t) t := mvD (hj t) (hw t)
  have hd (t) : HasDerivAt D (E t) t := by
    have eqv : E t = (J₂ t *ᵥ w t + J₁ t *ᵥ v t) + (J₁ t *ᵥ v t + J t *ᵥ a t) := by unfold E; rw [two_smul]; abel
    rw [eqv]
    exact (mvD (hj' t) (hw t)).add (mvD (hj t) (hv t))
  have hE (t) : HasDerivAt E (L t + J t *ᵥ b t (deriv m t)) t := by
    have HH := ((mvD (hj'' t) (hw t)).add ((mvD (hj' t) (hv t)).const_smul (2:ℝ))).add (mvD (hj t) (ha t))
    convert HH using 1 <;> try rfl
    ext i
    simp only [L, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have he t : E t = 0 ↔ m t = F M (A t) (J t) (J₁ t) (J₂ t) (w t) (p t) := solveJet _ _ _ _ _ (hs t)
  have hD0 : D 0 = J 0 *ᵥ (M⁻¹ *ᵥ ![1,0,0]) := by simp [D,v,hw0,hp0]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro H
    have H' := zeroder hc H
    exact ⟨hD0 ▸ H' 0, fun t => (he t).1 (zeroder hd H' t)⟩
  · rintro ⟨H,H'⟩
    have hdz t : HasDerivAt D 0 t := (he t).2 (H' t) ▸ hd t
    have hdall := fromzero hdz (hD0.trans H)
    exact fromzero (fun t => hdall t ▸ hc t) (by simp [hw0])
  · intro t
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hm, Matrix.one_mulVec]
  · intro H t k hk
    have HD := zeroder hc H
    have HE := zeroder hd HD
    have HL := zeroder hE HE t
    let ok := ArrayOK k M (A t) (A₁ t) (J t) (J₁ t) (J₂ t) (J₃ t) (w t) (p t) (m t)
    have good : ok (deriv m t) := ⟨H t, fun _ => HD t, fun _ => HE t, fun _ => HL⟩
    refine ⟨good, ?_, ?_⟩
    · intro ⟨r,hr,unique⟩
      by_contra hn
      have allok (x : U) : ok x := ⟨H t, fun _ => HD t, fun _ => HE t, fun h => by omega⟩
      exact zero_ne_one ((unique 0 (allok 0)).trans (unique 1 (allok 1)).symm)
    · intro h3
      refine ⟨_, good, fun x hx => ?_⟩
      exact ((solveJet M (J t) (L t) (f t) x (hs t)).1 (hx.2.2.2 (by omega))).trans ((solveJet M (J t) (L t) (f t) _ (hs t)).1 HL).symm
