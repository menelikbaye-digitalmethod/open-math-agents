import OMAStatements.S_mo_423694
section
open OMA.S_mo_423694 Matrix MeasureTheory Set

namespace HaarBias
noncomputable section
local instance (L : ℕ) : MeasurableSpace (U L) := borel _
local instance (L : ℕ) : BorelSpace (U L) := ⟨rfl⟩
lemma compactU (L : ℕ) : CompactSpace (U L) := by
  apply isCompact_iff_compactSpace.mp
  let box : Set (Matrix (Fin L) (Fin L) ℂ) := Set.pi univ (fun _ => Set.pi univ (fun _ => Metric.closedBall 0 1))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hbox.of_isClosed_subset isClosed_unitary
  intro A hA i _ j _
  simpa only [Metric.mem_closedBall,dist_zero_right] using entry_norm_bound_of_unitary hA i j
lemma continuous_occ {L} (J : Finset (Fin L)) (i : Fin L) : Continuous (fun A : U L => occupancy J A i) := by
  unfold occupancy; apply continuous_finsetSum; intro j _
  have he : Continuous (fun A : Matrix (Fin L) (Fin L) ℂ => A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact ((he.comp (continuous_subtype_val (p:=fun A => A ∈ Matrix.unitaryGroup (Fin L) ℂ))).norm).pow 2
lemma continuous_den {L} (J : Finset (Fin L)) (ω : Fin L → ℝ) : Continuous (density J ω) := by
  unfold density
  exact Real.continuous_exp.comp ((continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_occ J i))).neg)
def permU {L} (σ : Equiv.Perm (Fin L)) : U L :=
  ⟨σ.permMatrix ℂ,Matrix.mem_unitaryGroup_iff.mpr (by
    change σ.permMatrix ℂ * (σ.permMatrix ℂ).conjTranspose = _
    rw [Matrix.conjTranspose_permMatrix,←Matrix.permMatrix_mul,inv_mul_cancel,Matrix.permMatrix_one])⟩
lemma occ_perm {L} (σ : Equiv.Perm (Fin L)) (J : Finset (Fin L)) (A : U L) (k : Fin L) :
    occupancy J (permU σ * A) k = occupancy J A (σ k) := by
  have h : (((permU σ * A):U L):Matrix _ _ ℂ) = A.val.submatrix σ id :=
    PEquiv.toMatrix_toPEquiv_mul σ A.val
  simp [occupancy,h]
lemma swap_energy {L} (i j : Fin L) (x w : Fin L → ℝ) :
   (∑ k, w k*x ((Equiv.swap i j) k)) - (∑ k, w k*x k) = (w i-w j)*(x j-x i) := by
  classical
  by_cases h : i=j
  · subst j; simp
  rw [←Finset.sum_sub_distrib]
  let f (k : Fin L) := w k*x ((Equiv.swap i j) k)-w k*x k
  change ∑ k, f k = _
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ←Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ j⟩)]
  have rest : ∑ k ∈ (Finset.univ.erase i).erase j, f k = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    have hj := (Finset.mem_erase.mp hk).1; have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [f,Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [rest]; simp [f]; ring
end
end HaarBias
end
section
open OMA.S_mo_423694 MeasureTheory Set
namespace HaarBias
noncomputable section
local instance (L : ℕ) : MeasurableSpace (U L) := borel _
local instance (L : ℕ) : BorelSpace (U L) := ⟨rfl⟩
lemma order {L} (P : Measure (U L)) [IsProbabilityMeasure P] [P.IsMulLeftInvariant]
    (J : Finset (Fin L)) (w : Fin L → ℝ) (i j : Fin L) (hw : w i ≤ w j) : mean P J w j ≤ mean P J w i := by
  letI := compactU L
  let T := permU (Equiv.swap i j)
  let F (A : U L) := (occupancy J A i - occupancy J A j)*density J w A
  have hF : Continuous F := ((continuous_occ J i).sub (continuous_occ J j)).mul (continuous_den J w)
  have intF := hF.integrable_of_hasCompactSupport (μ:=P) (HasCompactSupport.of_compactSpace F)
  have intT : Integrable (fun A => F (T*A)) P := (hF.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
    (μ:=P) (HasCompactSupport.of_compactSpace (fun A => F (T*A)))
  have hp (A : U L) : 0 ≤ F A + F (T*A) := by
    let x := occupancy J A
    let E := ∑ k, w k * x k
    let E' := ∑ k, w k * x ((Equiv.swap i j) k)
    have hd : E' - E = (w i - w j)*(x j-x i) := swap_energy i j x w
    have he : density J w (T*A) = Real.exp (-E') := by simp [density,T,E',x,occ_perm]
    calc
      0 ≤ (x i-x j)*(Real.exp (-E) - Real.exp (-E')) := by
        rcases le_total (x i) (x j) with hx|hx
        · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx)
          apply sub_nonpos.mpr; apply Real.exp_le_exp.mpr
          linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (sub_nonneg.mpr hx)]
        · apply mul_nonneg (sub_nonneg.mpr hx)
          apply sub_nonneg.mpr; apply Real.exp_le_exp.mpr
          linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hw) (sub_nonpos.mpr hx)]
      _ = _ := by
        simp only [F,he,T,occ_perm,Equiv.swap_apply_left,Equiv.swap_apply_right]
        change _ = (x i-x j)*Real.exp (-E) + (x j-x i)*Real.exp (-E')
        ring
  have hpos := integral_nonneg (μ:=P) (f:=fun A => F A + F (T*A)) hp
  rw [integral_add intF intT,integral_mul_left_eq_self F T] at hpos
  have intO (k : Fin L) : Integrable (fun A => occupancy J A k * density J w A) P := ((continuous_occ J k).mul (continuous_den J w)).integrable_of_hasCompactSupport
    (μ:=P) (HasCompactSupport.of_compactSpace _)
  have hnum : (∫ A, occupancy J A j*density J w A ∂P) ≤ ∫ A, occupancy J A i*density J w A ∂P := by
    have he : (∫ A, F A ∂P) = (∫ A, occupancy J A i*density J w A ∂P) -
        ∫ A, occupancy J A j*density J w A ∂P := by simp only [F,sub_mul,integral_sub (intO i) (intO j)]
    linarith
  exact div_le_div_of_nonneg_right hnum (integral_nonneg fun _ => (Real.exp_pos _).le)

lemma monotone_proposed (L : ℕ) {p a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) : proposed L p a ≤ proposed L p b := by
  have he (t : ℝ) (h : 0 < t) (h' : t < 1) :
      proposed L p t = L*((1-p)/(1-t)-p/t) := by
    unfold proposed; field_simp [h.ne', (sub_pos.mpr h').ne']; ring
  rw [he a ha (hab.trans hb),he b (ha.trans hab) hb]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sub_le_sub
  · exact div_le_div_of_nonneg_left (sub_nonneg.mpr hp'.le) (sub_pos.mpr hb) (by linarith)
  · exact div_le_div_of_nonneg_left hp.le ha hab.le

end
end HaarBias

end

open HaarBias OMA.S_mo_423694 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_423694.main := by
  intro L P _ _ J; refine ⟨order P J,?_⟩
  intro t i j p w hp hp' ha hab hb
  have h := order P J w i j (monotone_proposed L hp hp' ha hab hb)
  linarith [le_abs_self (mean P J w i - t i), neg_le_abs (mean P J w j - t j)]
