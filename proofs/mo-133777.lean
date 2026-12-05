import OMAStatements.S_mo_133777
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ByContra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/- Disk.lean -/

namespace Hex133777
open Set
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
@[simp] theorem pt_x (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_y (x y : ℝ) : pt x y 1 = y := rfl

theorem pt_eta (x : Plane) : pt (x 0) (x 1) = x := by
  ext j
  fin_cases j <;> rfl

theorem pt_ext {p q : Plane} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  exact (pt_eta p).symm.trans ((congrArg₂ pt hx hy).trans (pt_eta q))

def top : Set Plane := {p | 0 ≤ p 1 ∧ 2 * p 1 ≤ p 0 ∧ p 0 + p 1 ≤ 3}
def bot : Set Plane := {p | p 1 ≤ 0 ∧ 2 ≤ p 0 ∧ p 0 - 3 * p 1 ≤ 5}
def P : Set Plane := top ∪ bot

def square : Set Plane :=
  (fun p : Plane => p 0) ⁻¹' Set.Icc 0 1 ∩ (fun p : Plane => p 1) ⁻¹' Set.Icc 0 1

theorem square_cl : IsClosed square :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

theorem square_bdd : Bornology.IsBounded square := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2)).subset ?_
  intro p hp
  rcases hp with ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx₀, abs_of_nonneg hy₀,
    Real.sqrt_le_left (by norm_num)]
  nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁), mul_nonneg hy₀ (sub_nonneg.mpr hy₁)]

theorem square_cvx : Convex ℝ square := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩
  rcases hq with ⟨⟨hx₂,hx₃⟩,⟨hy₂,hy₃⟩⟩
  change (0 ≤ a * p 0 + b * q 0 ∧ a * p 0 + b * q 0 ≤ 1) ∧
    0 ≤ a * p 1 + b * q 1 ∧ a * p 1 + b * q 1 ≤ 1
  exact ⟨⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hx₂), by
          simpa [hab] using add_le_add (mul_le_mul_of_nonneg_left hx₁ ha)
            (mul_le_mul_of_nonneg_left hx₃ hb)⟩,
    add_nonneg (mul_nonneg ha hy₀) (mul_nonneg hb hy₂), by
      simpa [hab] using add_le_add (mul_le_mul_of_nonneg_left hy₁ ha)
        (mul_le_mul_of_nonneg_left hy₃ hb)⟩

theorem square_int : (interior square).Nonempty := by
  let x : Plane → ℝ := fun p => p 0
  let y : Plane → ℝ := fun p => p 1
  let O := x ⁻¹' Set.Ioo 0 1 ∩ y ⁻¹' Set.Ioo 0 1
  have hO : IsOpen O :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
  have hsub : O ⊆ square := fun _ hp =>
    ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  refine ⟨pt (1/2) (1/2), interior_maximal hsub hO ?_⟩
  change ((0 : ℝ) < 1/2 ∧ 1/2 < 1) ∧ ((0 : ℝ) < 1/2 ∧ 1/2 < 1)
  norm_num

noncomputable def hinge (p : Plane) : Plane :=
  let x := p 0
  let y := p 1
  pt (2 + y + min 0 (2*x-1) + min 0 (2*x+y-1) + 2 * max 0 (2*x+y-2))
    (1 - 2*x + min 0 (2*x+y-1) + max 0 (2*x+y-2))

theorem hinge_cont : Continuous hinge := by
  unfold hinge pt
  apply (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp
  apply continuous_pi
  intro j
  have hx : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hy : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  fin_cases j <;> dsimp <;> fun_prop

theorem hinge1 (p : Plane) (hx : p 0 ≤ 1/2) (hy : 0 ≤ p 1) (hy' : p 1 ≤ 1)
    (h : 2*p 0+p 1 ≤ 1) : hinge p = pt (4*p 0+2*p 1) (p 1) := by
  dsimp only [hinge]
  rw [min_eq_right (show 2*p 0-1 ≤ 0 by linarith),
      min_eq_right (show 2*p 0+p 1-1 ≤ 0 by linarith),
      max_eq_left (show 2*p 0+p 1-2 ≤ 0 by linarith)]
  apply pt_ext <;> simp <;> ring

theorem hinge2 (p : Plane) (hx : p 0 ≤ 1/2) (hy' : p 1 ≤ 1)
    (h : 1 ≤ 2*p 0+p 1) : hinge p = pt (1+2*p 0+p 1) (1-2*p 0) := by
  dsimp only [hinge]
  rw [min_eq_right (show 2*p 0-1 ≤ 0 by linarith),
      min_eq_left (show 0 ≤ 2*p 0+p 1-1 by linarith),
      max_eq_left (show 2*p 0+p 1-2 ≤ 0 by linarith)]
  apply pt_ext <;> simp <;> ring

theorem hinge3 (p : Plane) (hx : 1/2 ≤ p 0) (hy : 0 ≤ p 1)
    (h : 2*p 0+p 1 ≤ 2) : hinge p = pt (2+p 1) (1-2*p 0) := by
  dsimp only [hinge]
  rw [min_eq_left (show 0 ≤ 2*p 0-1 by linarith),
      min_eq_left (show 0 ≤ 2*p 0+p 1-1 by linarith),
      max_eq_left (show 2*p 0+p 1-2 ≤ 0 by linarith)]
  apply pt_ext <;> simp

theorem hinge4 (p : Plane) (hx : 1/2 ≤ p 0) (hy : 0 ≤ p 1)
    (h : 2 ≤ 2*p 0+p 1) : hinge p = pt (-2+4*p 0+3*p 1) (p 1-1) := by
  dsimp only [hinge]
  rw [min_eq_left (show 0 ≤ 2*p 0-1 by linarith),
      min_eq_left (show 0 ≤ 2*p 0+p 1-1 by linarith),
      max_eq_right (show 0 ≤ 2*p 0+p 1-2 by linarith)]
  apply pt_ext <;> simp <;> ring

noncomputable def inv (p : Plane) : Plane :=
  if 0 ≤ p 1 ∧ p 0 ≤ 3 then
    if p 0 ≤ 2 then pt ((p 0-2*p 1)/4) (p 1)
    else pt ((1-p 1)/2) (p 0+p 1-2)
  else
    if p 0-p 1 ≤ 3 then pt ((1-p 1)/2) (p 0-2)
    else pt ((p 0-3*p 1-1)/4) (p 1+1)

theorem hinge_mem {p : Plane} (hp : p ∈ square) : hinge p ∈ P := by
  rcases hp with ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩
  rcases le_or_gt (p 0) (1/2) with hx|hx
  · rcases le_or_gt (2*p 0+p 1) 1 with h|h
    · rw [hinge1 p hx hy₀ hy₁ h]
      left; simp [top]; constructor <;> try linarith
      constructor <;> linarith
    · rw [hinge2 p hx hy₁ h.le]
      left; simp [top]; constructor <;> try linarith
      constructor <;> linarith
  · rcases le_or_gt (2*p 0+p 1) 2 with h|h
    · rw [hinge3 p hx.le hy₀ h]
      right; simp [bot]; constructor <;> try linarith
      constructor <;> linarith
    · rw [hinge4 p hx.le hy₀ h.le]
      right; simp [bot]; constructor <;> try linarith
      constructor <;> linarith

theorem inv_mem {p : Plane} (hp : p ∈ P) : inv p ∈ square := by
  obtain ht|hb := hp
  · rcases ht with ⟨hy,hx,hh⟩
    have hT : 0 ≤ p 1 ∧ p 0 ≤ 3 := ⟨hy, by linarith⟩
    unfold inv
    rw [if_pos hT]
    split_ifs <;> change (_ ∧ _) ∧ _ ∧ _ <;> simp only [pt_x, pt_y] <;>
      (constructor <;> constructor <;> linarith)
  · rcases hb with ⟨hy,hx,hh⟩
    unfold inv
    by_cases hc : 0 ≤ p 1 ∧ p 0 ≤ 3
    · rcases hc with ⟨hc₀,hc₁⟩
      rw [if_pos (And.intro hc₀ hc₁)]
      split_ifs <;> change (_ ∧ _) ∧ _ ∧ _ <;> simp only [pt_x, pt_y] <;>
        (constructor <;> constructor <;> linarith)
    · rw [if_neg hc]
      split_ifs <;> change (_ ∧ _) ∧ _ ∧ _ <;> simp only [pt_x, pt_y] <;>
        (constructor <;> constructor <;> linarith)

theorem inv1 (p : Plane) (hA : 0 ≤ p 1 ∧ p 0 ≤ 3) (hB : p 0 ≤ 2) :
    inv p = pt ((p 0-2*p 1)/4) (p 1) := by
  rw [inv,if_pos hA,if_pos hB]

theorem inv2 (p : Plane) (hA : 0 ≤ p 1 ∧ p 0 ≤ 3) (hB : ¬ p 0 ≤ 2) :
    inv p = pt ((1-p 1)/2) (p 0+p 1-2) := by
  rw [inv,if_pos hA,if_neg hB]

theorem inv3 (p : Plane) (hA : ¬ (0 ≤ p 1 ∧ p 0 ≤ 3)) (hB : p 0-p 1 ≤ 3) :
    inv p = pt ((1-p 1)/2) (p 0-2) := by
  rw [inv,if_neg hA,if_pos hB]

theorem inv4 (p : Plane) (hA : ¬ (0 ≤ p 1 ∧ p 0 ≤ 3)) (hB : ¬ p 0-p 1 ≤ 3) :
    inv p = pt ((p 0-3*p 1-1)/4) (p 1+1) := by
  rw [inv,if_neg hA,if_neg hB]

theorem inv_hinge {p : Plane} (hp : p ∈ square) : inv (hinge p) = p := by
  rcases hp with ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩
  rcases le_or_gt (p 0) (1/2) with hx|hx
  · rcases le_or_gt (2*p 0+p 1) 1 with h|h
    · rw [hinge1 p hx hy₀ hy₁ h, inv1]
      · apply pt_ext <;> simp only [pt_x,pt_y] <;> linarith
      · simp only [pt_x,pt_y]
        exact ⟨hy₀,by linarith⟩
      · simp only [pt_x,pt_y]; linarith
    · rw [hinge2 p hx hy₁ h.le, inv2]
      · apply pt_ext <;> simp only [pt_x,pt_y] <;> linarith
      · simp only [pt_x,pt_y]
        exact ⟨by linarith,by linarith⟩
      · simp only [pt_x,pt_y]; linarith
  · rcases le_or_gt (2*p 0+p 1) 2 with h|h
    · rw [hinge3 p hx.le hy₀ h, inv3]
      · apply pt_ext <;> simp only [pt_x,pt_y] <;> linarith
      · simp only [pt_x,pt_y]
        intro H; linarith [H.1]
      · simp only [pt_x,pt_y]; linarith
    · rw [hinge4 p hx.le hy₀ h.le, inv4]
      · apply pt_ext <;> simp only [pt_x,pt_y] <;> linarith
      · simp only [pt_x,pt_y]
        intro H; linarith [H.1,H.2]
      · simp only [pt_x,pt_y]; linarith

theorem hinge_inv_top {p : Plane} (ht : p ∈ top) : hinge (inv p) = p := by
  rcases ht with ⟨hy,hx,hh⟩
  have hT : 0 ≤ p 1 ∧ p 0 ≤ 3 := ⟨hy, by linarith⟩
  by_cases H : p 0 ≤ 2
  · rw [inv, if_pos hT, if_pos H, hinge1] <;> simp <;> try linarith
    apply pt_ext <;> simp <;> ring
  · rw [inv, if_pos hT, if_neg H, hinge2] <;> simp <;> try linarith
    apply pt_ext <;> simp <;> ring

theorem hinge_inv {p : Plane} (hp : p ∈ P) : hinge (inv p) = p := by
  obtain ht|hb := hp
  · exact hinge_inv_top ht
  · rcases hb with ⟨hy,hx,hh⟩
    by_cases h₀ : 0 ≤ p 1 ∧ p 0 ≤ 3
    · exact hinge_inv_top ⟨h₀.1, by linarith [h₀.1,h₀.2], by linarith [h₀.1,h₀.2]⟩
    · by_cases h₁ : p 0-p 1 ≤ 3
      · rw [inv, if_neg h₀, if_pos h₁, hinge3] <;> simp <;> try linarith
        apply pt_ext <;> simp <;> ring
      · rw [inv, if_neg h₀, if_neg h₁, hinge4] <;> simp <;> try linarith
        apply pt_ext <;> simp <;> ring

noncomputable def squareEquivP : square ≃ P where
  toFun p := ⟨hinge p, hinge_mem p.2⟩
  invFun p := ⟨inv p, inv_mem p.2⟩
  left_inv p := Subtype.ext (inv_hinge p.2)
  right_inv p := Subtype.ext (hinge_inv p.2)

noncomputable def squareHomeoP : square ≃ₜ P := by
  letI : CompactSpace square :=
    isCompact_iff_compactSpace.mp (Metric.isCompact_iff_isClosed_bounded.mpr ⟨square_cl,square_bdd⟩)
  exact Continuous.homeoOfEquivCompactToT2 (f := squareEquivP)
    ((hinge_cont.comp continuous_subtype_val).subtype_mk _)

theorem disk : Nonempty (P ≃ₜ Metric.closedBall (0 : Plane) 1) := by
  obtain ⟨g,-,hg,-⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    square_cvx square_int square_bdd
  have hg' : g '' square = Metric.closedBall (0 : Plane) 1 := by
    simpa [square_cl.closure_eq] using hg
  exact ⟨squareHomeoP.symm.trans ((g.image square).trans (Homeomorph.setCongr hg'))⟩

end Hex133777

/- GeometryLite.lean -/

namespace Hex133777Geom
open Set MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
@[simp] theorem pt_x (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_y (x y : ℝ) : pt x y 1 = y := rfl

theorem pt_eta (x : Plane) : pt (x 0) (x 1) = x := by
  ext j
  fin_cases j <;> rfl

theorem pt_ext {p q : Plane} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  exact (pt_eta p).symm.trans ((congrArg₂ pt hx hy).trans (pt_eta q))

def top : Set Plane := {p | 0 ≤ p 1 ∧ 2 * p 1 ≤ p 0 ∧ p 0 + p 1 ≤ 3}
def bot : Set Plane := {p | p 1 ≤ 0 ∧ 2 ≤ p 0 ∧ p 0 - 3 * p 1 ≤ 5}
def P : Set Plane := top ∪ bot


noncomputable def B0 : Fin 3 → Plane := ![pt 0 0, pt 1 0, pt 0 1]
def triangle (a b c : Plane) : Set Plane := convexHull ℝ (Set.range ![a,b,c])
def simplex2 : Set Plane := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0+p 1≤1}

theorem simplex2_cvx : Convex ℝ simplex2 := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp₀,hp₁,hp₂⟩
  rcases hq with ⟨hq₀,hq₁,hq₂⟩
  change 0 ≤ a*p 0+b*q 0 ∧ 0 ≤ a*p 1+b*q 1 ∧
    (a*p 0+b*q 0)+(a*p 1+b*q 1) ≤ 1
  refine ⟨add_nonneg (mul_nonneg ha hp₀) (mul_nonneg hb hq₀),
    add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hq₁), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hp₂ ha, mul_le_mul_of_nonneg_left hq₂ hb]

theorem triangle_base : triangle (pt 0 0) (pt 1 0) (pt 0 1) = simplex2 := by
  refine Subset.antisymm (convexHull_min ?_ simplex2_cvx) ?_
  · rintro _ ⟨j,rfl⟩
    fin_cases j <;> norm_num [simplex2]
  · rintro p ⟨hx,hy,hs⟩
    let w : Fin 3 → ℝ := ![1-p 0-p 1,p 0,p 1]
    have hw₀ : ∀ j, 0 ≤ w j := by
      intro j
      fin_cases j <;> simp [w] <;> linarith
    have hw : ∑ j, w j = 1 := by
      simp [w,Fin.sum_univ_three]
      ring
    have hh : ∑ j, w j • B0 j = p := by
      apply pt_ext <;> simp [w,B0,Fin.sum_univ_three]
    exact mem_convexHull_of_exists_fintype w B0 hw₀ hw (fun j => ⟨j,rfl⟩) hh

theorem base_independent : AffineIndependent ℝ B0 := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs j
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hs
  have h₀ := congrArg (fun p : Plane => p 0) hs
  have h₁ := congrArg (fun p : Plane => p 1) hs
  simp [B0,Fin.sum_univ_three] at h₀ h₁
  simp [Fin.sum_univ_three] at hw
  have h₂ : w 0 = 0 := by linarith
  fin_cases j
  · exact h₂
  · exact h₀
  · exact h₁

def coord : Plane ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toLinearEquiv

noncomputable def triMatrix (a b c : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b 0-a 0,c 0-a 0;b 1-a 1,c 1-a 1]

noncomputable def triLin (a b c : Plane) : Plane →ₗ[ℝ] Plane :=
  coord.symm.toLinearMap ∘ₗ Matrix.toLin' (triMatrix a b c) ∘ₗ coord.toLinearMap

noncomputable def triAff (a b c : Plane) : Plane →ᵃ[ℝ] Plane where
  toFun p := a + triLin a b c p
  linear := triLin a b c
  map_vadd' p v := by simp [vadd_eq_add, map_add, add_left_comm, add_assoc]

noncomputable def det3 (a b c : Plane) : ℝ :=
  (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)

theorem triLin_det (a b c : Plane) : LinearMap.det (triLin a b c) = det3 a b c := by
  change LinearMap.det ((coord.symm : (Fin 2 → ℝ) →ₗ[ℝ] Plane) ∘ₗ
    Matrix.toLin' (triMatrix a b c) ∘ₗ (coord.symm.symm : Plane →ₗ[ℝ] (Fin 2 → ℝ))) = _
  rw [LinearMap.det_conj, LinearMap.det_toLin']
  simp [triMatrix,det3,Matrix.det_fin_two_of,mul_comm]

theorem triAff_apply (a b c p : Plane) : triAff a b c p =
    pt (a 0+(b 0-a 0)*p 0+(c 0-a 0)*p 1) (a 1+(b 1-a 1)*p 0+(c 1-a 1)*p 1) := by
  apply pt_ext <;>
    simp [triAff,triLin,triMatrix,coord,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      add_assoc]

theorem triAff_corners (a b c : Plane) : triAff a b c ∘ B0 = ![a,b,c] := by
  funext j
  fin_cases j <;> simp [B0,triAff_apply,pt_eta]

theorem triAff_image (a b c : Plane) : triAff a b c '' simplex2 = triangle a b c := by
  rw [← triangle_base]
  change triAff a b c '' convexHull ℝ (Set.range B0) = _
  rw [AffineMap.image_convexHull, ← Set.range_comp,triAff_corners]
  rfl

theorem triangle_independent (a b c : Plane) (hc : det3 a b c ≠ 0) :
    AffineIndependent ℝ ![a,b,c] := by
  have hd : LinearMap.det (triLin a b c) ≠ 0 := by simpa [triLin_det] using hc
  have hL : Function.Injective (triLin a b c) :=
    (LinearMap.equivOfDetNeZero (triLin a b c) hd).injective
  have hA : Function.Injective (triAff a b c) := fun p q hpq =>
    hL (by simpa [triAff] using hpq)
  exact triAff_corners a b c ▸ ((triAff a b c).affineIndependent_iff hA).mpr base_independent

theorem triangle_volume (a b c : Plane) :
    volume (triangle a b c) = ENNReal.ofReal |det3 a b c| * volume simplex2 := by
  rw [← triAff_image]
  have hEq : triAff a b c '' simplex2 = (fun p : Plane => a + p) '' (triLin a b c '' simplex2) := by
    rw [Set.image_image]
    rfl
  rw [hEq]
  have hm := measurePreserving_add_left (volume : Measure Plane) a
  have hEq' : volume ((fun p : Plane => a+p) '' (triLin a b c '' simplex2)) =
      volume (triLin a b c '' simplex2) := by
    let e : Plane ≃ᵐ Plane := (Homeomorph.addLeft a).toMeasurableEquiv
    change volume (e '' _) = _
    calc
      volume (e '' (triLin a b c '' simplex2)) =
          Measure.map e volume (e '' (triLin a b c '' simplex2)) := by
        exact congrArg (fun μ : Measure Plane => μ (e '' (triLin a b c '' simplex2))) hm.map_eq.symm
      _ = volume (triLin a b c '' simplex2) := by rw [e.map_apply, e.preimage_image]
  rw [hEq', Measure.addHaar_image_linearMap,triLin_det]

theorem triangle_mem_iff {a b c p : Plane} : p ∈ triangle a b c ↔
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t≤1 ∧
      p 0 = a 0+(b 0-a 0)*s+(c 0-a 0)*t ∧
      p 1 = a 1+(b 1-a 1)*s+(c 1-a 1)*t := by
  constructor
  · rw [← triAff_image]
    rintro ⟨w,⟨hs,ht,hst⟩,rfl⟩
    exact ⟨w 0,w 1,hs,ht,hst,by simp [triAff_apply],by simp [triAff_apply]⟩
  · rintro ⟨s,t,hs,ht,hst,hpx,hpy⟩
    rw [← triAff_image]
    refine ⟨pt s t, ⟨hs,ht,hst⟩, ?_⟩
    apply pt_ext <;> simp [triAff_apply,hpx,hpy]

def A : Plane := pt 0 0
def F : Plane := pt 2 0
def V : Plane := pt 2 (-1)
def D : Plane := pt 5 0
def C : Plane := pt 3 0
def U : Plane := pt 2 1

def leftPart : Set Plane := {p | 0≤p 1 ∧ 2*p 1≤p 0 ∧ p 0≤2}
def midPart : Set Plane := {p | 2≤p 0 ∧ p 0+p 1≤3 ∧ p 0-p 1≤3}
def rightPart : Set Plane := {p | p 1≤0 ∧ 3≤p 0-p 1 ∧ p 0-3*p 1≤5}

theorem tri_top : triangle A C U = top := by
  ext p
  rw [triangle_mem_iff]
  change _ ↔ 0 ≤ p 1 ∧ 2*p 1≤p 0 ∧ p 0+p 1≤3
  constructor
  · rintro ⟨s,t,hs,ht,hst,hx,hy⟩
    norm_num [A,F,V,D,C,U] at hx hy
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨(p 0 - 2*p 1)/3,p 1,?_,?_,?_,?_,?_⟩ <;>
      norm_num [A,F,V,D,C,U] <;> linarith

theorem tri_bot : triangle F V D = bot := by
  ext p
  rw [triangle_mem_iff]
  change _ ↔ p 1≤0 ∧ 2≤p 0 ∧ p 0-3*p 1≤5
  constructor
  · rintro ⟨s,t,hs,ht,hst,hx,hy⟩
    norm_num [A,F,V,D,C,U] at hx hy
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨-p 1,(p 0-2)/3,?_,?_,?_,?_,?_⟩ <;>
      norm_num [A,F,V,D,C,U] <;> linarith

theorem tri_left : triangle A F U = leftPart := by
  ext p
  rw [triangle_mem_iff]
  change _ ↔ 0≤p 1 ∧ 2*p 1≤p 0 ∧ p 0≤2
  constructor
  · rintro ⟨s,t,hs,ht,hst,hx,hy⟩
    norm_num [A,F,V,D,C,U] at hx hy
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨(p 0-2*p 1)/2,p 1,?_,?_,?_,?_,?_⟩ <;>
      norm_num [A,F,V,D,C,U] <;> linarith

theorem tri_mid : triangle U V C = midPart := by
  ext p
  rw [triangle_mem_iff]
  change _ ↔ 2≤p 0 ∧ p 0+p 1≤3 ∧ p 0-p 1≤3
  constructor
  · rintro ⟨s,t,hs,ht,hst,hx,hy⟩
    norm_num [A,F,V,D,C,U] at hx hy
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨(3-p 0-p 1)/2,p 0-2,?_,?_,?_,?_,?_⟩ <;>
      norm_num [A,F,V,D,C,U] <;> linarith

theorem tri_right : triangle C V D = rightPart := by
  ext p
  rw [triangle_mem_iff]
  change _ ↔ p 1≤0 ∧ 3≤p 0-p 1 ∧ p 0-3*p 1≤5
  constructor
  · rintro ⟨s,t,hs,ht,hst,hx,hy⟩
    norm_num [A,F,V,D,C,U] at hx hy
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨-p 1,(p 0-3-p 1)/2,?_,?_,?_,?_,?_⟩ <;>
      norm_num [A,F,V,D,C,U] <;> linarith

theorem P_three : P = leftPart ∪ midPart ∪ rightPart := by
  ext p
  change ((0 ≤ p 1 ∧ 2*p 1≤p 0 ∧ p 0+p 1≤3) ∨
    (p 1≤0 ∧ 2≤p 0 ∧ p 0-3*p 1≤5)) ↔
    (((0≤p 1 ∧ 2*p 1≤p 0 ∧ p 0≤2) ∨
      (2≤p 0 ∧ p 0+p 1≤3 ∧ p 0-p 1≤3)) ∨ (p 1≤0 ∧ 3≤p 0-p 1 ∧ p 0-3*p 1≤5))
  constructor
  · rintro (⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩)
    · by_cases h : p 0≤2
      · exact Or.inl (Or.inl ⟨h₀,h₁,h⟩)
      · exact Or.inl (Or.inr ⟨by linarith,h₂,by linarith⟩)
    · by_cases h : p 0-p 1≤3
      · exact Or.inl (Or.inr ⟨h₁,by linarith,h⟩)
      · exact Or.inr ⟨h₀,by linarith,h₂⟩
  · rintro ((⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩)|⟨h₀,h₁,h₂⟩)
    · exact Or.inl ⟨h₀,h₁,by linarith⟩
    · rcases le_total 0 (p 1) with h|h
      · exact Or.inl ⟨h,by linarith,h₁⟩
      · exact Or.inr ⟨h,h₀,by linarith⟩
    · exact Or.inr ⟨h₀,by linarith,h₂⟩

end Hex133777Geom

/- PositiveBundleLite.lean -/

open MeasureTheory


namespace Hex133777Geom
open Set MeasureTheory

def linearCoord (u v : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun p := u * p 0 + v * p 1
  map_add' a b := by
    change u*(a 0+b 0)+v*(a 1+b 1) = _
    ring
  map_smul' r a := by
    change u*(r*a 0)+v*(r*a 1) = _
    rw [RingHom.id_apply,smul_eq_mul]
    ring

@[simp] theorem linearCoord_apply (u v : ℝ) (p : Plane) :
    linearCoord u v p = u * p 0 + v * p 1 := rfl

theorem linearCoord_surj {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) :
    Function.Surjective (linearCoord u v) := by
  intro x
  rcases h with h|h
  · use pt (x/u) 0
    simpa [mul_comm] using div_mul_cancel₀ x h
  · use pt 0 (x/v)
    simpa [mul_comm] using div_mul_cancel₀ x h

theorem separates_interior {S T : Set Plane} {u v k : ℝ} (h : u ≠ 0 ∨ v ≠ 0)
    (hS : ∀ p ∈ S, u*p 0+v*p 1≤k) (hT : ∀ p ∈ T, k≤u*p 0+v*p 1) :
    Disjoint (interior S) (interior T) := by
  let l := linearCoord u v
  have ho : IsOpenMap l := l.isOpenMap_of_finiteDimensional (linearCoord_surj h)
  exact Set.disjoint_left.2 (fun p hp hq => by
    have hsub : S ⊆ l ⁻¹' Iic k := hS
    have hp' : p ∈ l ⁻¹' interior (Iic k) :=
      ho.interior_preimage_subset_preimage_interior (interior_mono hsub hp)
    have hlt : u*p 0+v*p 1 < k := by
      simpa [interior_Iic, l] using hp'
    exact (not_lt_of_ge (hT p (interior_subset hq))) hlt)

theorem disj_two : Disjoint (interior bot) (interior top) := by
  refine separates_interior (u:=0) (v:=1) (k:=0) (Or.inr one_ne_zero) ?_ ?_
  · intro p hp
    simpa using hp.1
  · intro p hp
    simpa using hp.1

theorem disj_left_mid : Disjoint (interior leftPart) (interior midPart) := by
  refine separates_interior (u:=1) (v:=0) (k:=2) (Or.inl one_ne_zero) ?_ ?_
  · intro p hp
    simpa using hp.2.2
  · intro p hp
    simpa using hp.1

theorem disj_left_right : Disjoint (interior leftPart) (interior rightPart) := by
  refine separates_interior (u:=1) (v:=0) (k:=2) (Or.inl one_ne_zero) ?_ ?_
  · intro p hp
    simpa using hp.2.2
  · intro p hp
    simp
    rcases hp with ⟨h₀,h₁,h₂⟩
    linarith

theorem disj_mid_right : Disjoint (interior midPart) (interior rightPart) := by
  refine separates_interior (u:=1) (v:=(-1)) (k:=3) (Or.inl one_ne_zero) ?_ ?_
  · intro p hp
    simpa [sub_eq_add_neg] using hp.2.2
  · intro p hp
    simpa [sub_eq_add_neg] using hp.2.1

def coordsTwo : Fin 2 → Fin 3 → Plane := ![![A,C,U], ![F,V,D]]
def coordsThree : Fin 3 → Fin 3 → Plane := ![![A,F,U], ![U,V,C], ![C,V,D]]

theorem hasTwo : OMA.S_mo_133777.HasEquidissection P 2 := by
  refine ⟨coordsTwo, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      exact triangle_independent _ _ _ (by norm_num [det3,A,C,U,F,V,D])
  · ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro (h|h)
      · refine ⟨0,?_⟩
        change p∈triangle A C U
        rwa [tri_top]
      · refine ⟨1,?_⟩
        change p∈triangle F V D
        rwa [tri_bot]
    · rintro ⟨i,h⟩
      fin_cases i
      · change p ∈ triangle A C U at h
        exact Or.inl (tri_top ▸ h)
      · change p ∈ triangle F V D at h
        exact Or.inr (tri_bot ▸ h)
  · intro i j h
    fin_cases i <;> fin_cases j <;> try contradiction
    · change Disjoint (interior (triangle A C U)) (interior (triangle F V D))
      simpa [tri_top,tri_bot] using disj_two.symm
    · change Disjoint (interior (triangle F V D)) (interior (triangle A C U))
      simpa [tri_top,tri_bot] using disj_two
  · have hsingle (i : Fin 2) : volume (convexHull ℝ (Set.range (coordsTwo i))) =
        ENNReal.ofReal 3 * volume simplex2 := by
      fin_cases i
      · change volume (triangle A C U) = _
        rw [triangle_volume]
        norm_num [det3,A,C,U]
      · change volume (triangle F V D) = _
        rw [triangle_volume]
        norm_num [det3,F,V,D]
    exact fun i j => (hsingle i).trans (hsingle j).symm

theorem hasThree : OMA.S_mo_133777.HasEquidissection P 3 := by
  refine ⟨coordsThree, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      exact triangle_independent _ _ _ (by norm_num [det3,A,C,U,F,V,D])
  · ext p
    rw [P_three]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ((h|h)|h)
      · refine ⟨0,?_⟩
        change p∈triangle A F U
        rwa [tri_left]
      · refine ⟨1,?_⟩
        change p∈triangle U V C
        rwa [tri_mid]
      · refine ⟨2,?_⟩
        change p∈triangle C V D
        rwa [tri_right]
    · rintro ⟨i,h⟩
      fin_cases i
      · change p ∈ triangle A F U at h
        exact Or.inl (Or.inl (tri_left ▸ h))
      · change p ∈ triangle U V C at h
        exact Or.inl (Or.inr (tri_mid ▸ h))
      · change p ∈ triangle C V D at h
        exact Or.inr (tri_right ▸ h)
  · intro i j h
    fin_cases i <;> fin_cases j <;> try contradiction
    · change Disjoint (interior (triangle A F U)) (interior (triangle U V C))
      simpa [tri_left,tri_mid] using disj_left_mid
    · change Disjoint (interior (triangle A F U)) (interior (triangle C V D))
      simpa [tri_left,tri_right] using disj_left_right
    · change Disjoint (interior (triangle U V C)) (interior (triangle A F U))
      simpa [tri_left,tri_mid] using disj_left_mid.symm
    · change Disjoint (interior (triangle U V C)) (interior (triangle C V D))
      simpa [tri_mid,tri_right] using disj_mid_right
    · change Disjoint (interior (triangle C V D)) (interior (triangle A F U))
      simpa [tri_left,tri_right] using disj_left_right.symm
    · change Disjoint (interior (triangle C V D)) (interior (triangle U V C))
      simpa [tri_mid,tri_right] using disj_mid_right.symm
  · have hsingle (i : Fin 3) : volume (convexHull ℝ (Set.range (coordsThree i))) =
        ENNReal.ofReal 2 * volume simplex2 := by
      fin_cases i
      · change volume (triangle A F U) = _
        rw [triangle_volume]
        norm_num [det3,A,F,U]
      · change volume (triangle U V C) = _
        rw [triangle_volume]
        norm_num [det3,U,V,C]
      · change volume (triangle C V D) = _
        rw [triangle_volume]
        norm_num [det3,C,V,D]
    exact fun i j => (hsingle i).trans (hsingle j).symm

end Hex133777Geom
namespace Hex133777Geom
open Set MeasureTheory
open scoped ENNReal

theorem convex_aedisjoint {S T : Set Plane} (hS : Convex ℝ S) (hT : Convex ℝ T)
    (h : Disjoint (interior S) (interior T)) : AEDisjoint (volume : Measure Plane) S T := by
  change volume (S ∩ T) = 0
  have hsub : S ∩ T ⊆ frontier S ∪ frontier T := by
    rintro p ⟨hp,hq⟩
    by_cases hin : p ∈ interior S
    · right
      exact ⟨subset_closure hq,fun hj => Set.disjoint_left.mp h hin hj⟩
    · left
      exact ⟨subset_closure hp,hin⟩
  refine le_antisymm ((measure_mono hsub).trans_eq ?_) bot_le
  exact measure_union_null (hS.addHaar_frontier volume) (hT.addHaar_frontier volume)

theorem simplex2_mpos : 0 < volume simplex2 := by
  apply Measure.measure_pos_of_nonempty_interior
  let O : Set Plane := { p | 0 < p 0 ∧ 0 < p 1 ∧ p 0+p 1 < 1 }
  have hx : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hy : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have ho : IsOpen O := (isOpen_lt continuous_const hx).inter
    ((isOpen_lt continuous_const hy).inter (isOpen_lt (hx.add hy) continuous_const))
  refine ⟨pt (1/3) (1/3),interior_maximal ?_ ho ?_⟩
  · rintro p ⟨h₀,h₁,h₂⟩
    exact ⟨h₀.le,h₁.le,h₂.le⟩
  · change (0 : ℝ)<1/3 ∧ 0<1/3 ∧ 1/3+1/3<1
    norm_num

theorem simplex2_mfinite : volume simplex2 < ∞ := by
  apply IsCompact.measure_lt_top
  rw [←triangle_base]
  exact (Set.finite_range _).isCompact_convexHull ℝ

theorem volume_P : volume P = 6 * volume simplex2 := by
  have ht : Convex ℝ top := by rw [←tri_top]; exact convex_convexHull _ _
  have hb : Convex ℝ bot := by rw [←tri_bot]; exact convex_convexHull _ _
  have h := convex_aedisjoint hb ht disj_two
  rw [P,union_comm,measure_union₀ (ht.nullMeasurableSet volume) h,←tri_top,←tri_bot,
    triangle_volume,triangle_volume]
  norm_num [det3,A,C,U,F,V,D,←add_mul]

theorem vec3_eta (v : Fin 3 → Plane) : ![v 0,v 1,v 2]=v := by
  funext i
  fin_cases i <;> rfl

theorem equal_volume_forces_det {vertices : Fin 5 → Fin 3 → Plane}
    (hP : P = ⋃ i, convexHull ℝ (Set.range (vertices i)))
    (hd : ∀ ⦃i j⦄, i ≠ j → Disjoint (interior (convexHull ℝ (Set.range (vertices i))))
      (interior (convexHull ℝ (Set.range (vertices j)))))
    (hv : ∀ i j, volume (convexHull ℝ (Set.range (vertices i))) =
      volume (convexHull ℝ (Set.range (vertices j)))) :
    ∀ i, |det3 (vertices i 0) (vertices i 1) (vertices i 2)| = 6/5 := by
  intro i
  let T : Fin 5 → Set Plane := fun j => convexHull ℝ (Set.range (vertices j))
  have hc (j) : Convex ℝ (T j) := convex_convexHull _ _
  have ha : Pairwise (fun j k => AEDisjoint (volume : Measure Plane) (T j) (T k)) :=
    fun j k h => convex_aedisjoint (hc j) (hc k) (hd h)
  have hsum : volume P = 5 * volume (T i) := by
    calc
      volume P = ∑ j, volume (T j) := by
        rw [hP]
        change volume (⋃ j,T j) = _
        rw [measure_iUnion₀ ha (fun j => (hc j).nullMeasurableSet volume),tsum_fintype]
      _ = ∑ _j : Fin 5, volume (T i) := Finset.sum_congr rfl fun j _ => hv j i
      _ = 5 * volume (T i) := by simp [nsmul_eq_mul]
  have htriangle : T i = triangle (vertices i 0) (vertices i 1) (vertices i 2) := by
    simp only [T,triangle,vec3_eta]
  have hsum' : volume P = 5 * (ENNReal.ofReal |det3 (vertices i 0) (vertices i 1) (vertices i 2)|
      * volume simplex2) := by
    rw [hsum,htriangle,triangle_volume]
  have hh := congrArg ENNReal.toReal hsum'
  change (volume P).toReal = _ at hh
  rw [volume_P,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at hh
  have hp : 0 < (volume simplex2).toReal :=
    ENNReal.toReal_pos simplex2_mpos.ne' simplex2_mfinite.ne
  norm_num at hh
  apply mul_right_cancel₀ hp.ne'
  linarith

end Hex133777Geom

namespace Hex133777Geom
open Set

noncomputable def ccwOrder (v : Fin 3 → Plane) : Fin 3 → Plane :=
  if 0 ≤ det3 (v 0) (v 1) (v 2) then v else v ∘ Equiv.swap (1 : Fin 3) 2

theorem ccwOrder_range (v : Fin 3 → Plane) : Set.range (ccwOrder v) = Set.range v := by
  unfold ccwOrder
  split_ifs
  · rfl
  · rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ]

theorem ccwOrder_det (v : Fin 3 → Plane) (h : |det3 (v 0) (v 1) (v 2)| = 6/5) :
    det3 (ccwOrder v 0) (ccwOrder v 1) (ccwOrder v 2) = 6/5 := by
  unfold ccwOrder
  split_ifs with h₀
  · rwa [abs_of_nonneg h₀] at h
  · have hh : det3 (v 0) (v 2) (v 1) = -(det3 (v 0) (v 1) (v 2)) := by
      unfold det3; ring
    have h₁ : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have h₂ : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have h₃ : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    simp only [Function.comp_apply,h₁,h₂,h₃,hh]
    rwa [abs_of_neg (lt_of_not_ge h₀)] at h

theorem extract_ccw_start (h : OMA.S_mo_133777.HasEquidissection P 5) :
    ∃ w : Fin 5 → Fin 3 → Plane,
      (P = ⋃ i, triangle (w i 0) (w i 1) (w i 2)) ∧
      (∀ ⦃i j⦄, i ≠ j →
        Disjoint (interior (triangle (w i 0) (w i 1) (w i 2)))
          (interior (triangle (w j 0) (w j 1) (w j 2)))) ∧
      (∀ i, det3 (w i 0) (w i 1) (w i 2) = 6/5) := by
  obtain ⟨v,_,hu,hdis,hvol⟩ := h
  have hdet := equal_volume_forces_det hu hdis hvol
  let w : Fin 5 → Fin 3 → Plane := fun i => ccwOrder (v i)
  have he (i : Fin 5) :
      triangle (w i 0) (w i 1) (w i 2) = convexHull ℝ (Set.range (v i)) := by
    simp only [triangle,vec3_eta,w,ccwOrder_range]
  refine ⟨w,?_,?_,fun i => ccwOrder_det (v i) (hdet i)⟩
  · simpa only [he] using hu
  · intro i j hn
    simpa only [he] using hdis hn

end Hex133777Geom
namespace Hex133777Geom
open Set

theorem det_cyclic (a b c : Plane) : det3 a b c = det3 b c a := by unfold det3; ring

theorem det_flip (a b c : Plane) : det3 a c b = -det3 a b c := by unfold det3; ring

theorem det_sides_sum (a b c p : Plane) :
    det3 a b p + det3 b c p + det3 c a p = det3 a b c := by unfold det3; ring

theorem tri_orient_iff {a b c p : Plane} (hdet : 0 < det3 a b c) :
    p ∈ triangle a b c ↔ 0≤det3 a b p ∧ 0≤det3 b c p ∧ 0≤det3 c a p := by
  rw [triangle_mem_iff]
  constructor
  · rintro ⟨s,t,hs,ht,hst,hx,hy⟩
    have hab : det3 a b p = det3 a b c * t := by unfold det3; rw [hx,hy]; ring
    have hbc : det3 b c p = det3 a b c * (1-s-t) := by unfold det3; rw [hx,hy]; ring
    have hca : det3 c a p = det3 a b c * s := by unfold det3; rw [hx,hy]; ring
    rw [hab,hbc,hca]
    exact ⟨mul_nonneg hdet.le ht, mul_nonneg hdet.le (by linarith),mul_nonneg hdet.le hs⟩
  · rintro ⟨hab,hbc,hca⟩
    let d := det3 a b c
    let s := det3 c a p/d
    let t := det3 a b p/d
    have hs : s*d = det3 c a p := div_mul_cancel₀ _ hdet.ne'
    have ht : t*d = det3 a b p := div_mul_cancel₀ _ hdet.ne'
    refine ⟨s,t,div_nonneg hca hdet.le,div_nonneg hab hdet.le,?_,?_,?_⟩
    · apply le_of_mul_le_mul_right _ hdet
      change (s+t)*d ≤ 1*d
      rw [add_mul,hs,ht,one_mul]
      linarith [det_sides_sum a b c p]
    · apply mul_right_cancel₀ hdet.ne'
      change p 0*d = (a 0+(b 0-a 0)*s+(c 0-a 0)*t)*d
      rw [add_mul,add_mul,mul_assoc ((b 0-a 0)),mul_assoc ((c 0-a 0)),hs,ht]
      unfold d det3
      ring
    · apply mul_right_cancel₀ hdet.ne'
      change p 1*d = (a 1+(b 1-a 1)*s+(c 1-a 1)*t)*d
      rw [add_mul,add_mul,mul_assoc ((b 1-a 1)),mul_assoc ((c 1-a 1)),hs,ht]
      unfold d det3
      ring

theorem det_continuous (a b : Plane) : Continuous (det3 a b) := by
  have hx : Continuous (fun p : Plane => p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hy : Continuous (fun p : Plane => p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  unfold det3
  fun_prop

theorem det_open {a b : Plane} (hne : a ≠ b) : IsOpenMap (det3 a b) := by
  let u := a 1-b 1
  let v := b 0-a 0
  have hv : u ≠ 0 ∨ v ≠ 0 := by
    by_cases hu : u = 0
    · right
      intro hz
      exact hne (pt_ext (by linarith [show b 0-a 0=0 from hz])
        (by linarith [show a 1-b 1=0 from hu]))
    · exact Or.inl hu
  let k := (b 1-a 1)*a 0 - (b 0-a 0)*a 1
  have hEq : det3 a b = fun p => k + linearCoord u v p := by
    funext p
    simp only [det3,k,u,v,linearCoord_apply]
    ring
  rw [hEq]
  exact (Homeomorph.addLeft k).isOpenMap.comp
    ((linearCoord u v).isOpenMap_of_finiteDimensional (linearCoord_surj hv))

theorem tri_iOrient_iff {a b c p : Plane} (hdet : 0 < det3 a b c) :
    p ∈ interior (triangle a b c) ↔ 0<det3 a b p ∧ 0<det3 b c p ∧ 0<det3 c a p := by
  constructor
  · intro hp
    have hab : a ≠ b := by
      intro h
      simp [h,det3,mul_comm] at hdet
    have hbc : b ≠ c := by
      intro h
      simp [h,det3,mul_comm] at hdet
    have hca : c ≠ a := by
      intro h
      simp [h,det3,mul_comm] at hdet
    have get (u v : Plane) (hne : u ≠ v)
        (h : triangle a b c ⊆ det3 u v ⁻¹' Set.Ici 0) : 0<det3 u v p := by
      have H := (det_open hne).interior_preimage_subset_preimage_interior (interior_mono h hp)
      simpa [interior_Ici] using H
    exact ⟨get a b hab (fun p h => ((tri_orient_iff hdet).1 h).1),
      get b c hbc (fun p h => ((tri_orient_iff hdet).1 h).2.1),
      get c a hca (fun p h => ((tri_orient_iff hdet).1 h).2.2)⟩
  · intro hp
    let O : Set Plane := {p | 0<det3 a b p ∧ 0<det3 b c p ∧ 0<det3 c a p}
    have ho : IsOpen O :=
      (isOpen_lt continuous_const (det_continuous a b)).inter
        ((isOpen_lt continuous_const (det_continuous b c)).inter
          (isOpen_lt continuous_const (det_continuous c a)))
    have hs : O ⊆ triangle a b c := by
      rintro x ⟨h₁,h₂,h₃⟩
      exact (tri_orient_iff hdet).mpr ⟨h₁.le,h₂.le,h₃.le⟩
    exact interior_maximal hs ho hp

end Hex133777Geom

/- Tangent.lean -/

namespace Hex133777Geom

open Set

noncomputable def rayAt (p d : Plane) (r : ℝ) : Plane :=
  pt (p 0+r*d 0) (p 1+r*d 1)

noncomputable def sideSlope (a b d : Plane) : ℝ :=
  (b 0-a 0)*d 1-(b 1-a 1)*d 0

theorem det_rayAt (a b p d : Plane) (r : ℝ) :
    det3 a b (rayAt p d r) = det3 a b p + r*sideSlope a b d := by
  simp only [det3,rayAt,pt_x,pt_y,sideSlope]
  ring

def germNonneg (a b : ℝ) : Prop := 0 < a ∨ a = 0 ∧ 0 ≤ b
def germPos (a b : ℝ) : Prop := 0 < a ∨ a = 0 ∧ 0 < b

noncomputable def signRadius (a b : ℝ) : ℝ :=
  if a = 0 then 1 else |a|/(|b|+1)

theorem signRadius_pos (a b : ℝ) : 0 < signRadius a b := by
  by_cases h : a = 0
  · simp [signRadius, h]
  · rw [signRadius,if_neg h]
    exact div_pos (abs_pos.mpr h) (by linarith [abs_nonneg b])

theorem affine_germ {a b r : ℝ} (hr : 0 < r) (hR : r < signRadius a b) :
    (0 ≤ a+r*b ↔ germNonneg a b) ∧ (0 < a+r*b ↔ germPos a b) := by
  by_cases ha : a = 0
  · subst a
    simp [germNonneg,germPos, mul_nonneg_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]
  · rw [signRadius, if_neg ha] at hR
    have hden : 0 < |b|+1 := by linarith [abs_nonneg b]
    have hbnd : |r*b| < |a| := calc
      |r*b| = r*|b| := by rw [abs_mul,abs_of_pos hr]
      _ < r*(|b|+1) := mul_lt_mul_of_pos_left (by linarith) hr
      _ < |a| := (lt_div_iff₀ hden).mp hR
    rcases lt_or_gt_of_ne ha with hneg|hpos
    · have hsum : a+r*b < 0 := by
        linarith [(le_abs_self (r*b)).trans_lt hbnd, abs_of_neg hneg]
      simp [germNonneg,germPos,ha, hneg.not_gt,hsum.not_ge,hsum.not_gt]
    · have hsum : 0 < a+r*b := by
        linarith [(abs_lt.mp hbnd).1,abs_of_pos hpos]
      simp [germNonneg,germPos,hpos,hsum,hsum.le]

/-- A local cone can be defined using oriented edge tests alone. -/
structure OrientedTri where
  a : Plane
  b : Plane
  c : Plane
  ccw : 0 < det3 a b c

def OrientedTri.region (T : OrientedTri) : Set Plane := triangle T.a T.b T.c

def OrientedTri.closedCone (T : OrientedTri) (p d : Plane) : Prop :=
  germNonneg (det3 T.a T.b p) (sideSlope T.a T.b d) ∧
  germNonneg (det3 T.b T.c p) (sideSlope T.b T.c d) ∧
  germNonneg (det3 T.c T.a p) (sideSlope T.c T.a d)

def OrientedTri.openCone (T : OrientedTri) (p d : Plane) : Prop :=
  germPos (det3 T.a T.b p) (sideSlope T.a T.b d) ∧
  germPos (det3 T.b T.c p) (sideSlope T.b T.c d) ∧
  germPos (det3 T.c T.a p) (sideSlope T.c T.a d)

noncomputable def OrientedTri.germRadius (T : OrientedTri) (p d : Plane) : ℝ :=
  min (signRadius (det3 T.a T.b p) (sideSlope T.a T.b d))
    (min (signRadius (det3 T.b T.c p) (sideSlope T.b T.c d))
      (signRadius (det3 T.c T.a p) (sideSlope T.c T.a d)))

theorem OrientedTri.germRadius_pos (T : OrientedTri) (p d : Plane) : 0 < T.germRadius p d := by
  simp [OrientedTri.germRadius, signRadius_pos]

theorem OrientedTri.germ (T : OrientedTri) (p d : Plane) {r : ℝ}
    (hr : 0 < r) (hR : r < T.germRadius p d) :
    (rayAt p d r ∈ T.region ↔ T.closedCone p d) ∧
    (rayAt p d r ∈ interior T.region ↔ T.openCone p d) := by
  simp only [OrientedTri.germRadius,lt_min_iff] at hR
  have hab := affine_germ hr hR.1
  have hbc := affine_germ hr hR.2.1
  have hca := affine_germ hr hR.2.2
  constructor
  · rw [OrientedTri.region,tri_orient_iff T.ccw]
    simp only [OrientedTri.closedCone,det_rayAt,hab.1,hbc.1,hca.1]
  · rw [OrientedTri.region,tri_iOrient_iff T.ccw]
    simp only [OrientedTri.openCone,det_rayAt,hab.2,hbc.2,hca.2]

private theorem finite_pos_minorant {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 < f i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ f i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ,hδ,hm⟩ := ih (fun i hi => h i (Finset.mem_insert.mpr (Or.inr hi)))
    have hfa : 0 < f a := h a (Finset.mem_insert_self _ _)
    refine ⟨min δ (f a), lt_min_iff.mpr ⟨hδ,hfa⟩, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with hia|hs
    · subst i
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (hm i hs)

theorem uniform_germs {ι : Type*} [Fintype ι] (T : ι → OrientedTri) (p d : Plane) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (r : ℝ), 0 < r → r < δ → ∀ i,
        (rayAt p d r ∈ (T i).region ↔ (T i).closedCone p d) ∧
        (rayAt p d r ∈ interior (T i).region ↔ (T i).openCone p d) := by
  classical
  obtain ⟨δ,hδ,hbound⟩ := finite_pos_minorant Finset.univ
    (fun i => (T i).germRadius p d) (fun i _ => (T i).germRadius_pos p d)
  exact ⟨δ,hδ,fun r hr hR i => (T i).germ p d hr
    (hR.trans_le (hbound i (Finset.mem_univ _)))⟩

/-- Closed membership of two finite triangle unions agrees pointwise on all local directions. -/
theorem equal_fan_union {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ι → OrientedTri) (Q : κ → OrientedTri)
    (h : (⋃ i, (T i).region) = ⋃ j, (Q j).region) (p d : Plane) :
    (∃ i, (T i).closedCone p d) ↔ ∃ j, (Q j).closedCone p d := by
  obtain ⟨δ,hδ,hT⟩ := uniform_germs T p d
  obtain ⟨η,hη,hQ⟩ := uniform_germs Q p d
  let r := min δ η / 2
  have hmin : 0 < min δ η := lt_min_iff.mpr ⟨hδ,hη⟩
  have hr : 0 < r := half_pos hmin
  have hm : r < min δ η := half_lt_self hmin
  have h1 := hT r hr (hm.trans_le (min_le_left _ _))
  have h2 := hQ r hr (hm.trans_le (min_le_right _ _))
  constructor
  · rintro ⟨i,hi⟩
    have hU : rayAt p d r ∈ ⋃ i, (T i).region := Set.mem_iUnion.mpr ⟨i,(h1 i).1.mpr hi⟩
    rw [h] at hU
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hU
    exact ⟨j,(h2 j).1.mp hj⟩
  · rintro ⟨j,hj⟩
    have hU : rayAt p d r ∈ ⋃ j, (Q j).region := Set.mem_iUnion.mpr ⟨j,(h2 j).1.mpr hj⟩
    rw [←h] at hU
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hU
    exact ⟨i,(h1 i).1.mp hi⟩

/-- Strict germs of distinct tiles are disjoint without any angle theorem. -/
theorem distinct_fan_open {ι : Type*} [Fintype ι] (T : ι → OrientedTri)
    (h : ∀ ⦃i j⦄, i ≠ j → Disjoint (interior (T i).region) (interior (T j).region))
    (p d : Plane) {i j : ι} (hij : i ≠ j)
    (hi : (T i).openCone p d) (hj : (T j).openCone p d) : False := by
  obtain ⟨δ,hδ,hT⟩ := uniform_germs T p d
  have hr := half_pos hδ
  have hR := half_lt_self hδ
  exact Set.disjoint_left.mp (h hij) ((hT _ hr hR i).2.mpr hi) ((hT _ hr hR j).2.mpr hj)


theorem germPos_imp_nonneg {a b : ℝ} (h : germPos a b) : germNonneg a b := by
  rcases h with ha|⟨ha,hb⟩
  · exact Or.inl ha
  · exact Or.inr ⟨ha,hb.le⟩

theorem germNonneg_imp_pos {a b : ℝ} (hb : b ≠ 0) (h : germNonneg a b) : germPos a b := by
  rcases h with ha|⟨ha,hb'⟩
  · exact Or.inl ha
  · exact Or.inr ⟨ha,lt_of_le_of_ne hb' (Ne.symm hb)⟩

theorem OrientedTri.open_imp_closed {T : OrientedTri} {p d : Plane}
    (h : T.openCone p d) : T.closedCone p d :=
  ⟨germPos_imp_nonneg h.1,germPos_imp_nonneg h.2.1,germPos_imp_nonneg h.2.2⟩

theorem OrientedTri.closed_imp_open {T : OrientedTri} {p d : Plane}
    (hab : sideSlope T.a T.b d ≠ 0) (hbc : sideSlope T.b T.c d ≠ 0)
    (hca : sideSlope T.c T.a d ≠ 0) (h : T.closedCone p d) : T.openCone p d :=
  ⟨germNonneg_imp_pos hab h.1,germNonneg_imp_pos hbc h.2.1,germNonneg_imp_pos hca h.2.2⟩

theorem OrientedTri.closed_base {T : OrientedTri} {p d : Plane}
    (h : T.closedCone p d) : p ∈ T.region := by
  have hn {a b : ℝ} (hab : germNonneg a b) : 0 ≤ a := by
    rcases hab with hp|⟨he,_⟩
    · exact hp.le
    · exact he.ge
  exact (tri_orient_iff T.ccw).mpr ⟨hn h.1,hn h.2.1,hn h.2.2⟩

private theorem det_self_left (a b : Plane) : det3 a b a = 0 := by simp [det3]

private theorem det_self_right (a b : Plane) : det3 a b b = 0 := by unfold det3; ring

theorem OrientedTri.germ_at_corner (T : OrientedTri) (d : Plane) :
    (T.closedCone T.a d ↔ 0 ≤ sideSlope T.a T.b d ∧ 0 ≤ sideSlope T.c T.a d) ∧
    (T.openCone T.a d ↔ 0 < sideSlope T.a T.b d ∧ 0 < sideSlope T.c T.a d) := by
  have hbc : 0 < det3 T.b T.c T.a := (det_cyclic T.a T.b T.c) ▸ T.ccw
  simp [OrientedTri.closedCone,OrientedTri.openCone,germNonneg,germPos,det_self_left,
    det_self_right,hbc]

theorem OrientedTri.germ_at_flat {T : OrientedTri} {p d : Plane}
    (hab : det3 T.a T.b p = 0) (hbc : 0 < det3 T.b T.c p) (hca : 0 < det3 T.c T.a p) :
    (T.closedCone p d ↔ 0 ≤ sideSlope T.a T.b d) ∧
    (T.openCone p d ↔ 0 < sideSlope T.a T.b d) := by
  simp [OrientedTri.closedCone,OrientedTri.openCone,germNonneg,germPos,hab,hbc,hca]

theorem unique_transverse_owner {ι : Type*} [Fintype ι] (T : ι → OrientedTri)
    (h : ∀ ⦃i j⦄, i ≠ j → Disjoint (interior (T i).region) (interior (T j).region))
    {p d : Plane} (hd : ∀ i, sideSlope (T i).a (T i).b d ≠ 0 ∧
      sideSlope (T i).b (T i).c d ≠ 0 ∧ sideSlope (T i).c (T i).a d ≠ 0) :
    (∃ i, (T i).closedCone p d) ↔ ∃! i, (T i).openCone p d := by
  constructor
  · rintro ⟨i,hi⟩
    have hi' := OrientedTri.closed_imp_open (hd i).1 (hd i).2.1 (hd i).2.2 hi
    refine ⟨i,hi',fun j hj => ?_⟩
    by_contra hjne
    exact distinct_fan_open T h p d hjne hj hi'
  · rintro ⟨i,hi,_⟩
    exact ⟨i,OrientedTri.open_imp_closed hi⟩

end Hex133777Geom

/- HorizontalIntervalsLower.lean -/

namespace Hex133777Geom

open Set

def horizontalSlice (S : Set Plane) (y : ℝ) : Set ℝ :=
  {x | pt x y ∈ S}

noncomputable def cutX (a b : Plane) (y : ℝ) : ℝ :=
  a 0 + (b 0-a 0)*((y-a 1)/(b 1-a 1))

noncomputable def betweenX (a b : ℝ) : Set ℝ :=
  Icc (min a b) (max a b)

theorem mix_betweenX {a b x weight : ℝ} (h₀ : 0≤weight) (h₁ : weight≤1)
    (hx : x=weight*a+(1-weight)*b) : x∈betweenX a b := by
  change min a b≤x ∧ x≤max a b
  have h₁' : 0≤1-weight := sub_nonneg.mpr h₁
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h,hx]
    constructor <;>
      nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h),mul_nonneg h₁' (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_left h,hx]
    constructor <;>
      nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h),mul_nonneg h₁' (sub_nonneg.mpr h)]

theorem betweenX_as_mix_of_lt {a b x : ℝ} (h : a<b) (hlo : a≤x) (hhi : x≤b) :
    ∃ weight, 0≤weight ∧ weight≤1 ∧ x=weight*a+(1-weight)*b := by
  let weight := (b-x)/(b-a)
  have hn := sub_pos.mpr h
  have hProd : weight*(b-a)=b-x := div_mul_cancel₀ _ hn.ne'
  refine ⟨weight,div_nonneg (sub_nonneg.mpr hhi) hn.le,(div_le_one hn).mpr (by linarith),?_⟩
  calc
    x = b-weight*(b-a) := by linarith
    _ = weight*a+(1-weight)*b := by ring

theorem betweenX_as_mix {a b x : ℝ} (hx : x∈betweenX a b) :
    ∃ weight, 0≤weight ∧ weight≤1 ∧ x=weight*a+(1-weight)*b := by
  change min a b≤x ∧ x≤max a b at hx
  rcases lt_trichotomy a b with h|h|h
  · rw [min_eq_left h.le,max_eq_right h.le] at hx
    exact betweenX_as_mix_of_lt h hx.1 hx.2
  · subst b
    have he : x=a := le_antisymm (by simpa using hx.2) (by simpa using hx.1)
    exact ⟨0,le_rfl,zero_le_one,by simp [he]⟩
  · rw [min_eq_right h.le,max_eq_left h.le] at hx
    obtain ⟨weight,h₀,h₁,hx⟩ := betweenX_as_mix_of_lt h hx.1 hx.2
    exact ⟨1-weight,sub_nonneg.mpr h₁,by linarith,by rw [hx]; ring⟩

theorem betweenX_strict_as_mix {a b x : ℝ} (hx₀ : min a b<x) (hx₁ : x<max a b) :
    ∃ weight, 0<weight ∧ weight<1 ∧ x=weight*a+(1-weight)*b := by
  obtain ⟨weight,hl₀,hl₁,he⟩ := betweenX_as_mix (show x∈betweenX a b from ⟨hx₀.le,hx₁.le⟩)
  refine ⟨weight,?_,?_,he⟩
  · by_contra hn
    have hz : weight=0 := le_antisymm (le_of_not_gt hn) hl₀
    rw [hz,zero_mul,sub_zero,one_mul,zero_add] at he
    subst x
    rcases le_total a b with h|h
    · exact (lt_irrefl b) (by simpa only [max_eq_right h] using hx₁)
    · exact (lt_irrefl b) (by simpa only [min_eq_right h] using hx₀)
  · by_contra hn
    have hz : weight=1 := le_antisymm hl₁ (le_of_not_gt hn)
    rw [hz,one_mul,sub_self,zero_mul,add_zero] at he
    subst x
    rcases le_total a b with h|h
    · exact (lt_irrefl a) (by simpa only [min_eq_left h] using hx₀)
    · exact (lt_irrefl a) (by simpa only [max_eq_left h] using hx₁)

theorem triangle_swap_tail (a b c : Plane) : triangle a c b = triangle a b c := by
  unfold triangle
  congr 1
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩

theorem triangle_cycle (a b c : Plane) : triangle b c a = triangle a b c := by
  unfold triangle
  congr 1
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

theorem strict_barycentric_interior {a b c p : Plane} (hD : det3 a b c≠0)
    {s t : ℝ} (hs : 0<s) (ht : 0<t) (hst : s+t<1)
    (hx : p 0=a 0+(b 0-a 0)*s+(c 0-a 0)*t)
    (hy : p 1=a 1+(b 1-a 1)*s+(c 1-a 1)*t) :
    p∈interior (triangle a b c) := by
  have positive_det_version (b' c' : Plane) (h : 0<det3 a b' c') {u v : ℝ}
      (hu : 0<u) (hv : 0<v) (huv : u+v<1)
      (hx' : p 0=a 0+(b' 0-a 0)*u+(c' 0-a 0)*v)
      (hy' : p 1=a 1+(b' 1-a 1)*u+(c' 1-a 1)*v) :
      p∈interior (triangle a b' c') := by
    apply (tri_iOrient_iff h).mpr
    have h₁ : det3 a b' p=det3 a b' c'*v := by unfold det3; rw [hx',hy']; ring
    have h₂ : det3 b' c' p=det3 a b' c'*(1-u-v) := by unfold det3; rw [hx',hy']; ring
    have h₃ : det3 c' a p=det3 a b' c'*u := by unfold det3; rw [hx',hy']; ring
    rw [h₁,h₂,h₃]
    exact ⟨mul_pos h hv,mul_pos h (by linarith),mul_pos h hu⟩
  rcases lt_or_gt_of_ne hD with h|h
  · have hPos : 0<det3 a c b := by rw [det_flip]; linarith
    rw [←triangle_swap_tail a b c]
    exact positive_det_version c b hPos ht hs (by linarith)
      (by simpa [add_comm,add_left_comm,add_assoc] using hx)
      (by simpa [add_comm,add_left_comm,add_assoc] using hy)
  · exact positive_det_version b c h hs ht hst hx hy

theorem cutX_lower_weights {a b c : Plane} {y weight : ℝ}
    (hAB : a 1 < b 1) (hBC : b 1≤c 1) (hy₀ : a 1≤y) (hy₁ : y≤b 1)
    (hweight₀ : 0≤weight) (hweight₁ : weight≤1) :
    let u := weight*((y-a 1)/(b 1-a 1))
    let v := (1-weight)*((y-a 1)/(c 1-a 1))
    0≤u ∧ 0≤v ∧ u+v≤1 ∧
    y=a 1+(b 1-a 1)*u+(c 1-a 1)*v := by
  dsimp only
  have hB : 0<b 1-a 1 := sub_pos.mpr hAB
  have hC : 0<c 1-a 1 := sub_pos.mpr (hAB.trans_le hBC)
  let r := (y-a 1)/(b 1-a 1)
  let q := (y-a 1)/(c 1-a 1)
  have hr₀ : 0≤r := div_nonneg (sub_nonneg.mpr hy₀) hB.le
  have hq₀ : 0≤q := div_nonneg (sub_nonneg.mpr hy₀) hC.le
  have hr₁ : r≤1 := (div_le_one hB).mpr (by linarith)
  have hq₁ : q≤1 := (div_le_one hC).mpr (by linarith)
  have hM : 0≤1-weight := sub_nonneg.mpr hweight₁
  have hrMul : r*(b 1-a 1)=y-a 1 := div_mul_cancel₀ _ hB.ne'
  have hqMul : q*(c 1-a 1)=y-a 1 := div_mul_cancel₀ _ hC.ne'
  change 0≤weight*r ∧ 0≤(1-weight)*q ∧ weight*r+(1-weight)*q≤1 ∧
    y=a 1+(b 1-a 1)*(weight*r)+(c 1-a 1)*((1-weight)*q)
  refine ⟨mul_nonneg hweight₀ hr₀,mul_nonneg hM hq₀,?_,?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left hr₁ hweight₀
    have h₂ := mul_le_mul_of_nonneg_left hq₁ hM
    linarith
  · calc
      y = a 1+weight*(y-a 1)+(1-weight)*(y-a 1) := by ring
      _ = a 1+weight*(r*(b 1-a 1))+(1-weight)*(q*(c 1-a 1)) := by rw [hrMul,hqMul]
      _ = _ := by ring

/-- For sorted heights, every lower horizontal section is exactly the
interval cut by the two edges issuing from the lowest vertex. -/
theorem horizontal_slice_lower {a b c : Plane} (hAB : a 1<b 1)
    (hBC : b 1≤c 1) {y : ℝ} (hy₀ : a 1≤y) (hy₁ : y≤b 1) :
    horizontalSlice (triangle a b c) y = betweenX (cutX a b y) (cutX a c y) := by
  ext x
  change pt x y ∈ triangle a b c ↔ x∈betweenX (cutX a b y) (cutX a c y)
  rw [triangle_mem_iff]
  constructor
  · rintro ⟨s,t,hs,ht,_hST,hx,hy⟩
    change x=a 0+(b 0-a 0)*s+(c 0-a 0)*t at hx
    change y=a 1+(b 1-a 1)*s+(c 1-a 1)*t at hy
    have hB : 0<b 1-a 1 := sub_pos.mpr hAB
    have hC : 0<c 1-a 1 := sub_pos.mpr (hAB.trans_le hBC)
    rcases lt_or_eq_of_le hy₀ with hya|hya
    · let weight := s*(b 1-a 1)/(y-a 1)
      let μ := t*(c 1-a 1)/(y-a 1)
      have hd : 0<y-a 1 := sub_pos.mpr hya
      have hl : 0≤weight := div_nonneg (mul_nonneg hs hB.le) hd.le
      have hm : 0≤μ := div_nonneg (mul_nonneg ht hC.le) hd.le
      have hSum : weight+μ=1 := by
        have hNum : s*(b 1-a 1)+t*(c 1-a 1)=y-a 1 := by linarith
        change s*(b 1-a 1)/(y-a 1)+t*(c 1-a 1)/(y-a 1)=1
        calc
          _ = (s*(b 1-a 1)+t*(c 1-a 1))/(y-a 1) := (add_div _ _ _).symm
          _ = (y-a 1)/(y-a 1) := congrArg (fun k : ℝ => k/(y-a 1)) hNum
          _ = 1 := div_self hd.ne'
      have hs' : weight*((y-a 1)/(b 1-a 1))=s := by
        dsimp only [weight]
        field_simp [hd.ne',hB.ne'] <;> ring
      have ht' : μ*((y-a 1)/(c 1-a 1))=t := by
        dsimp only [μ]
        field_simp [hd.ne',hC.ne'] <;> ring
      apply mix_betweenX hl (show weight≤1 by linarith)
      have hM : 1-weight=μ := by linarith
      rw [hM]
      calc
        x = a 0+(b 0-a 0)*s+(c 0-a 0)*t := hx
        _ = (weight+μ)*a 0+(b 0-a 0)*(weight*((y-a 1)/(b 1-a 1)))+
             (c 0-a 0)*(μ*((y-a 1)/(c 1-a 1))) := by rw [hSum,hs',ht',one_mul]
        _ = _ := by unfold cutX; ring
    · have hS : s*(b 1-a 1)=0 := by
        linarith [mul_nonneg hs hB.le,mul_nonneg ht hC.le]
      have hT : t*(c 1-a 1)=0 := by
        linarith [mul_nonneg hs hB.le,mul_nonneg ht hC.le]
      have hS' : s=0 := (mul_eq_zero.mp hS).resolve_right hB.ne'
      have hT' : t=0 := (mul_eq_zero.mp hT).resolve_right hC.ne'
      simp [hS',hT'] at hx
      rw [hx,←hya]
      simp [betweenX,cutX]
  · intro h
    obtain ⟨weight,hl₀,hl₁,hx⟩ := betweenX_as_mix h
    let u := weight*((y-a 1)/(b 1-a 1))
    let v := (1-weight)*((y-a 1)/(c 1-a 1))
    have ⟨hu,hv,hSum,hy⟩ := cutX_lower_weights hAB hBC hy₀ hy₁ hl₀ hl₁
    refine ⟨u,v,hu,hv,hSum,?_,hy⟩
    change x=a 0+(b 0-a 0)*u+(c 0-a 0)*v
    rw [hx]
    dsimp [cutX,u,v]
    ring

/-- A point strictly between the two lower slice endpoints is interior
whenever the level is strictly above the lowest vertex and strictly below
the highest one. This includes the level of a distinct middle vertex. -/
theorem horizontal_lower_strict_inside {a b c : Plane} (hD : det3 a b c≠0)
    (hAB : a 1<b 1) (hBC : b 1≤c 1)
    {x y : ℝ} (hy₀ : a 1<y) (hy₁ : y≤b 1) (hy₂ : y<c 1)
    (hx₀ : min (cutX a b y) (cutX a c y)<x)
    (hx₁ : x<max (cutX a b y) (cutX a c y)) :
    pt x y∈interior (triangle a b c) := by
  obtain ⟨weight,hweight₀,hweight₁,hx⟩ := betweenX_strict_as_mix hx₀ hx₁
  let r := (y-a 1)/(b 1-a 1)
  let q := (y-a 1)/(c 1-a 1)
  have hB : 0<b 1-a 1 := sub_pos.mpr hAB
  have hC : 0<c 1-a 1 := sub_pos.mpr (hAB.trans_le hBC)
  have hr₀ : 0<r := div_pos (sub_pos.mpr hy₀) hB
  have hq₀ : 0<q := div_pos (sub_pos.mpr hy₀) hC
  have hr₁ : r≤1 := (div_le_one hB).mpr (by linarith)
  have hq₁ : q<1 := (div_lt_one hC).mpr (by linarith)
  have hM : 0<1-weight := sub_pos.mpr hweight₁
  have hSum : weight*r+(1-weight)*q<1 := by
    have h₁ := mul_le_mul_of_nonneg_left hr₁ hweight₀.le
    have h₂ := mul_lt_mul_of_pos_left hq₁ hM
    linarith
  have hy := (cutX_lower_weights hAB hBC hy₀.le hy₁ hweight₀.le hweight₁.le).2.2.2
  refine strict_barycentric_interior hD (mul_pos hweight₀ hr₀) (mul_pos hM hq₀) hSum ?_ hy
  change x=a 0+(b 0-a 0)*(weight*r)+(c 0-a 0)*((1-weight)*q)
  rw [hx]
  dsimp [cutX,r,q]
  ring

theorem cutX_abs_diff_lower {a b c : Plane} (hAB : a 1<b 1)
    (hAC : a 1<c 1) {y : ℝ} (hy : a 1≤y) :
    |cutX a b y-cutX a c y| =
      (y-a 1)*|det3 a b c|/((b 1-a 1)*(c 1-a 1)) := by
  have hB : b 1-a 1≠0 := (sub_pos.mpr hAB).ne'
  have hC : c 1-a 1≠0 := (sub_pos.mpr hAC).ne'
  have h : cutX a b y-cutX a c y =
      (y-a 1)*det3 a b c/((b 1-a 1)*(c 1-a 1)) := by
    unfold cutX det3
    field_simp [hB,hC]
    <;> ring
  rw [h,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr hy),
    abs_of_pos (mul_pos (sub_pos.mpr hAB) (sub_pos.mpr hAC))]

end Hex133777Geom

/- HorizontalIntervalsUpper.lean -/

namespace Hex133777Geom

open Set

def heightFlip (p : Plane) : Plane := pt (p 0) (-p 1)

@[simp] theorem heightFlip_x (p : Plane) : heightFlip p 0 = p 0 := rfl
@[simp] theorem heightFlip_y (p : Plane) : heightFlip p 1 = -(p 1) := rfl

theorem triangle_reverse (a b c : Plane) : triangle c b a = triangle a b c := by
  calc
    triangle c b a = triangle c a b := triangle_swap_tail c a b
    _ = triangle b c a := triangle_cycle b c a
    _ = triangle a b c := triangle_cycle a b c

theorem heightFlip_in_triangle {a b c p : Plane} :
    heightFlip p ∈ triangle (heightFlip a) (heightFlip b) (heightFlip c) ↔
      p ∈ triangle a b c := by
  rw [triangle_mem_iff,triangle_mem_iff]
  constructor
  · rintro ⟨s,t,hs,ht,hst,hx,hy⟩
    simp only [heightFlip_x,heightFlip_y] at hx hy
    exact ⟨s,t,hs,ht,hst,hx,by linarith only [hy]⟩
  · rintro ⟨s,t,hs,ht,hst,hx,hy⟩
    refine ⟨s,t,hs,ht,hst,?_,?_⟩
    · simpa only [heightFlip_x] using hx
    · simp only [heightFlip_y]
      linarith only [hy]

noncomputable def heightFlipHomeo : Plane ≃ₜ Plane where
  toFun := heightFlip
  invFun := heightFlip
  left_inv p := by apply pt_ext <;> simp
  right_inv p := by apply pt_ext <;> simp
  continuous_toFun := by
    unfold heightFlip pt
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi _)
    intro i
    fin_cases i
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).neg
  continuous_invFun := by
    unfold heightFlip pt
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi _)
    intro i
    fin_cases i
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).neg

theorem heightFlip_in_interior {a b c p : Plane} :
    heightFlip p ∈ interior (triangle (heightFlip a) (heightFlip b) (heightFlip c)) ↔
      p ∈ interior (triangle a b c) := by
  have hPre : heightFlipHomeo ⁻¹' triangle (heightFlip a) (heightFlip b) (heightFlip c) =
      triangle a b c := Set.ext fun _ => heightFlip_in_triangle
  change p∈heightFlipHomeo ⁻¹' interior (triangle (heightFlip a) (heightFlip b) (heightFlip c)) ↔ _
  rw [heightFlipHomeo.preimage_interior,hPre]

theorem cutX_heightFlip (a b : Plane) (y : ℝ) :
    cutX (heightFlip a) (heightFlip b) (-y) = cutX a b y := by
  unfold cutX
  simp only [heightFlip_x,heightFlip_y]
  rw [show -y - -a 1 = -(y-a 1) by ring,
    show -b 1 - -a 1 = -(b 1-a 1) by ring,neg_div_neg_eq]

theorem det_heightFlip (a b c : Plane) :
    det3 (heightFlip a) (heightFlip b) (heightFlip c) = -det3 a b c := by
  unfold det3
  simp only [heightFlip_x,heightFlip_y]
  ring

theorem det_reverse (a b c : Plane) : det3 c b a = -det3 a b c := by
  unfold det3
  ring

/-- For sorted heights, every upper section is cut by the two edges
issuing from the highest vertex. -/
theorem horizontal_slice_upper {a b c : Plane} (hAB : a 1≤b 1)
    (hBC : b 1<c 1) {y : ℝ} (hy₀ : b 1≤y) (hy₁ : y≤c 1) :
    horizontalSlice (triangle a b c) y = betweenX (cutX c b y) (cutX c a y) := by
  have hL := horizontal_slice_lower
    (a:=heightFlip c) (b:=heightFlip b) (c:=heightFlip a) (y:=-y)
    (by simpa only [heightFlip_y,neg_lt_neg_iff] using hBC)
    (by simpa only [heightFlip_y,neg_le_neg_iff] using hAB)
    (by simp [hy₁]) (by simp [hy₀])
  rw [cutX_heightFlip,cutX_heightFlip] at hL
  ext x
  change pt x y ∈ triangle a b c ↔ x∈betweenX (cutX c b y) (cutX c a y)
  rw [←triangle_reverse a b c,←heightFlip_in_triangle]
  change x ∈ horizontalSlice (triangle (heightFlip c) (heightFlip b) (heightFlip a)) (-y) ↔ _
  rw [hL]

theorem horizontal_upper_strict_inside {a b c : Plane} (hD : det3 a b c≠0)
    (hAB : a 1≤b 1) (hBC : b 1<c 1)
    {x y : ℝ} (hy₀ : a 1<y) (hy₁ : b 1≤y) (hy₂ : y<c 1)
    (hx₀ : min (cutX c b y) (cutX c a y)<x)
    (hx₁ : x<max (cutX c b y) (cutX c a y)) :
    pt x y ∈ interior (triangle a b c) := by
  have hD' : det3 (heightFlip c) (heightFlip b) (heightFlip a) ≠ 0 := by
    rw [det_heightFlip,det_reverse,neg_neg]
    exact hD
  have h := horizontal_lower_strict_inside hD'
    (by simpa only [heightFlip_y,neg_lt_neg_iff] using hBC)
    (by simpa only [heightFlip_y,neg_le_neg_iff] using hAB)
    (y:=-y) (x:=x)
    (by simp [hy₂]) (by simp [hy₁]) (by simp [hy₀])
    (by simpa only [cutX_heightFlip] using hx₀)
    (by simpa only [cutX_heightFlip] using hx₁)
  have h' : heightFlip (pt x y) ∈
      interior (triangle (heightFlip c) (heightFlip b) (heightFlip a)) := h
  rw [heightFlip_in_interior,triangle_reverse] at h'
  exact h'

theorem cutX_abs_diff_upper {a b c : Plane} (hAC : a 1<c 1)
    (hBC : b 1<c 1) {y : ℝ} (hy : y≤c 1) :
    |cutX c b y-cutX c a y| =
      (c 1-y)*|det3 a b c|/((c 1-b 1)*(c 1-a 1)) := by
  have h := cutX_abs_diff_lower
    (a:=heightFlip c) (b:=heightFlip b) (c:=heightFlip a) (y:=-y)
    (by simpa only [heightFlip_y,neg_lt_neg_iff] using hBC)
    (by simpa only [heightFlip_y,neg_lt_neg_iff] using hAC)
    (by simp [hy])
  rw [cutX_heightFlip,cutX_heightFlip,det_heightFlip,det_reverse,neg_neg] at h
  simp only [heightFlip_y] at h
  rw [show -y - -c 1 = c 1-y by ring,
    show -b 1 - -c 1 = c 1-b 1 by ring,
    show -a 1 - -c 1 = c 1-a 1 by ring] at h
  exact h

/-- No section can have height outside the extremal vertex heights. -/
theorem triangle_height_bounds {a b c p : Plane} (hAB : a 1≤b 1)
    (hBC : b 1≤c 1) (hp : p∈triangle a b c) :
    a 1≤p 1 ∧ p 1≤c 1 := by
  obtain ⟨s,t,hs,ht,hst,_hx,hy⟩ := triangle_mem_iff.mp hp
  have h₁ : 0≤(b 1-a 1)*s := mul_nonneg (sub_nonneg.mpr hAB) hs
  have h₂ : 0≤(c 1-a 1)*t := mul_nonneg (sub_nonneg.mpr (hAB.trans hBC)) ht
  have h₃ : 0≤(1-s-t)*(c 1-a 1) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (hAB.trans hBC))
  have h₄ : 0≤s*(c 1-b 1) := mul_nonneg hs (sub_nonneg.mpr hBC)
  exact ⟨by linarith,by linarith⟩

theorem interval_width_abs (x y : ℝ) : max x y-min x y = |x-y| := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]

end Hex133777Geom

/- SortedYTriangles.lean -/

namespace Hex133777Geom

open Set

structure SortedYTriangle (S : Set Plane) (area2 : ℝ) where
  a : Plane
  b : Plane
  c : Plane
  low_mid : a 1 ≤ b 1
  mid_high : b 1 ≤ c 1
  region : triangle a b c = S
  abs_det : |det3 a b c| = area2

theorem triangle_rotate2 (a b c : Plane) : triangle c a b = triangle a b c := by
  rw [triangle_cycle b c a,triangle_cycle a b c]

theorem triangle_swap_head (a b c : Plane) : triangle b a c = triangle a b c := by
  rw [triangle_cycle c b a,triangle_reverse a b c]

theorem det_swap_head (a b c : Plane) : det3 b a c = -det3 a b c := by
  unfold det3
  ring

theorem sorted_y_triangle (a b c : Plane) :
    Nonempty (SortedYTriangle (triangle a b c) (|det3 a b c|)) := by
  rcases le_total (a 1) (b 1) with hAB|hBA
  · rcases le_total (b 1) (c 1) with hBC|hCB
    · exact ⟨⟨a,b,c,hAB,hBC,rfl,rfl⟩⟩
    · rcases le_total (a 1) (c 1) with hAC|hCA
      · exact ⟨⟨a,c,b,hAC,hCB,triangle_swap_tail a b c,by rw [det_flip,abs_neg]⟩⟩
      · exact ⟨⟨c,a,b,hCA,hAB,triangle_rotate2 a b c,by
          rw [←det_cyclic b c a,←det_cyclic a b c]⟩⟩
  · rcases le_total (a 1) (c 1) with hAC|hCA
    · exact ⟨⟨b,a,c,hBA,hAC,triangle_swap_head a b c,by rw [det_swap_head,abs_neg]⟩⟩
    · rcases le_total (b 1) (c 1) with hBC|hCB
      · exact ⟨⟨b,c,a,hBC,hCA,triangle_cycle a b c,by rw [←det_cyclic a b c]⟩⟩
      · exact ⟨⟨c,b,a,hCB,hBA,triangle_reverse a b c,by rw [det_reverse,abs_neg]⟩⟩

theorem sorted_tile (T : OrientedTri) (hArea : det3 T.a T.b T.c = 6/5) :
    Nonempty (SortedYTriangle T.region (6/5)) := by
  change Nonempty (SortedYTriangle (triangle T.a T.b T.c) _)
  simpa only [hArea,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6/5)] using
    sorted_y_triangle T.a T.b T.c

theorem triangle_has_vertex (a b c : Plane) (j : Fin 3) :
    (![a,b,c] : Fin 3→Plane) j ∈ triangle a b c :=
  subset_convexHull ℝ _ ⟨j,rfl⟩

theorem P_height_bounds {p : Plane} (hp : p ∈ P) : -1≤p 1 ∧ p 1≤1 := by
  rcases hp with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    exact ⟨by linarith,by linarith⟩

namespace SortedYTriangle
variable {S : Set Plane} {area2 : ℝ} (Q : SortedYTriangle S area2)

theorem det_ne_zero (hA : area2≠0) : det3 Q.a Q.b Q.c ≠ 0 := by
  intro hz
  have h := Q.abs_det
  rw [hz,abs_zero] at h
  exact hA h.symm

theorem span_pos (hA : area2≠0) : Q.a 1<Q.c 1 := by
  have hlo := Q.low_mid
  have hhi := Q.mid_high
  refine lt_of_le_of_ne (hlo.trans hhi) ?_
  intro hEq
  have h₂ : Q.b 1=Q.a 1 := by linarith
  have h₃ : Q.c 1=Q.a 1 := hEq.symm
  apply Q.det_ne_zero hA
  simp [det3,h₂,h₃]

theorem range_of_subset (h : S⊆P) : -1≤Q.a 1 ∧ Q.c 1≤1 := by
  have ha : Q.a∈S := (congrArg (fun U : Set Plane => Q.a∈U) Q.region).mp
    (triangle_has_vertex Q.a Q.b Q.c 0)
  have hc : Q.c∈S := (congrArg (fun U : Set Plane => Q.c∈U) Q.region).mp
    (triangle_has_vertex Q.a Q.b Q.c 2)
  exact ⟨(P_height_bounds (h ha)).1,(P_height_bounds (h hc)).2⟩

noncomputable def profileWidth (y : ℝ) : ℝ :=
  if y≤Q.a 1 then 0
  else if y<Q.b 1 then (area2/(Q.c 1-Q.a 1))*(y-Q.a 1)/(Q.b 1-Q.a 1)
  else if y<Q.c 1 then (area2/(Q.c 1-Q.a 1))*(Q.c 1-y)/(Q.c 1-Q.b 1)
  else 0

/-- At every generic height, the slice is an interval (possibly empty), its
strict interior consists of interior tile points, and its width is the
algebraic tent/jump profile used by the scalar argument. -/
theorem section_at_generic (hA : area2≠0) {y : ℝ}
    (hya : y≠Q.a 1) (hyb : y≠Q.b 1) (hyc : y≠Q.c 1) :
    ∃ l r : ℝ, horizontalSlice S y=Icc l r ∧
      (∀ x∈Ioo l r, pt x y∈interior S) ∧
      max 0 (r-l)=Q.profileWidth y := by
  by_cases hLo : y≤Q.a 1
  · have hlt : y<Q.a 1 := lt_of_le_of_ne hLo hya
    refine ⟨1,0,?_,?_,by simp [profileWidth,hLo]⟩
    · ext x
      constructor
      · intro hx
        have hp : pt x y∈triangle Q.a Q.b Q.c :=
          (congrArg (fun U : Set Plane => pt x y∈U) Q.region.symm).mp hx
        have hBound := (triangle_height_bounds Q.low_mid Q.mid_high hp).1
        exact False.elim (hlt.not_ge hBound)
      · intro hx
        have h₁ : (1:ℝ)≤x := hx.1
        have h₂ : x≤0 := hx.2
        linarith
    · intro x hx
      have h₁ : (1:ℝ)<x := hx.1
      have h₂ : x<0 := hx.2
      linarith
  by_cases hMid : y<Q.b 1
  · have ha : Q.a 1<y := lt_of_not_ge hLo
    have hb : Q.a 1<Q.b 1 := ha.trans hMid
    have hc : Q.a 1<Q.c 1 := Q.span_pos hA
    let q := cutX Q.a Q.b y
    let r := cutX Q.a Q.c y
    refine ⟨min q r,max q r,?_,?_,?_⟩
    · exact (congrArg (fun U => horizontalSlice U y) Q.region.symm).trans
        (horizontal_slice_lower hb Q.mid_high ha.le hMid.le)
    · intro x hx
      apply (congrArg (fun U : Set Plane => pt x y∈interior U) Q.region).mp
      exact horizontal_lower_strict_inside (Q.det_ne_zero hA)
        hb Q.mid_high ha hMid.le (hMid.trans_le Q.mid_high) hx.1 hx.2
    · have hm : min q r≤max q r := (min_le_left _ _).trans (le_max_left _ _)
      rw [max_eq_right (sub_nonneg.mpr hm),interval_width_abs]
      dsimp only [q,r]
      rw [cutX_abs_diff_lower hb hc ha.le,Q.abs_det]
      simp only [profileWidth,if_neg hLo,if_pos hMid]
      field_simp [(sub_pos.mpr hb).ne',(sub_pos.mpr hc).ne'] <;> ring
  by_cases hHi : y<Q.c 1
  · have ha : Q.a 1<y := lt_of_not_ge hLo
    have hb : Q.b 1≤y := le_of_not_gt hMid
    have hc : Q.b 1<Q.c 1 := hb.trans_lt hHi
    have hp : Q.a 1<Q.c 1 := Q.span_pos hA
    let q := cutX Q.c Q.b y
    let r := cutX Q.c Q.a y
    refine ⟨min q r,max q r,?_,?_,?_⟩
    · exact (congrArg (fun U => horizontalSlice U y) Q.region.symm).trans
        (horizontal_slice_upper Q.low_mid hc hb hHi.le)
    · intro x hx
      apply (congrArg (fun U : Set Plane => pt x y∈interior U) Q.region).mp
      exact horizontal_upper_strict_inside (Q.det_ne_zero hA)
        Q.low_mid hc ha hb hHi hx.1 hx.2
    · have hm : min q r≤max q r := (min_le_left _ _).trans (le_max_left _ _)
      rw [max_eq_right (sub_nonneg.mpr hm),interval_width_abs]
      dsimp only [q,r]
      rw [cutX_abs_diff_upper hp hc hHi.le,Q.abs_det]
      simp only [profileWidth,if_neg hLo,if_neg hMid,if_pos hHi]
      field_simp [(sub_pos.mpr hc).ne',(sub_pos.mpr hp).ne'] <;> ring
  · have hgt : Q.c 1<y := lt_of_le_of_ne (le_of_not_gt hHi) hyc.symm
    refine ⟨1,0,?_,?_,by simp [profileWidth,hLo,hMid,hHi]⟩
    · ext x
      constructor
      · intro hx
        have hp : pt x y∈triangle Q.a Q.b Q.c :=
          (congrArg (fun U : Set Plane => pt x y∈U) Q.region.symm).mp hx
        have hBound := (triangle_height_bounds Q.low_mid Q.mid_high hp).2
        exact False.elim (hgt.not_ge hBound)
      · intro hx
        have h₁ : (1:ℝ)≤x := hx.1
        have h₂ : x≤0 := hx.2
        linarith
    · intro x hx
      have h₁ : (1:ℝ)<x := hx.1
      have h₂ : x<0 := hx.2
      linarith

end SortedYTriangle

end Hex133777Geom

/- SeamTileGeometry.lean -/

namespace Hex133777Geom

open Set

def TileAbove (S : Set Plane) : Prop := ∀ p ∈ S, 0 ≤ p 1
def TileBelow (S : Set Plane) : Prop := ∀ p ∈ S, p 1 ≤ 0
def TileCrosses (S : Set Plane) : Prop :=
  (∃ p ∈ S, p 1 < 0) ∧ (∃ p ∈ S, 0 < p 1)

theorem not_crossing_either_side {S : Set Plane} (hN : ¬TileCrosses S) :
    TileAbove S ∨ TileBelow S := by
  by_cases hPos : ∃ p ∈ S, 0<p 1
  · left
    intro p hp
    exact le_of_not_gt (fun h => hN ⟨⟨p,hp,h⟩,hPos⟩)
  · right
    intro p hp
    exact le_of_not_gt (fun h => hPos ⟨p,hp,h⟩)

theorem no_crossing_with_upper {S : Set Plane} (hN : ¬ TileCrosses S)
    (hP : ∃ p ∈ S, 0 < p 1) : TileAbove S := by
  intro p hp
  exact le_of_not_gt (fun hn => hN ⟨⟨p,hp,hn⟩,hP⟩)

theorem no_crossing_with_lower {S : Set Plane} (hN : ¬ TileCrosses S)
    (hP : ∃ p ∈ S, p 1 < 0) : TileBelow S := by
  intro p hp
  exact le_of_not_gt (fun hn => hN ⟨hP,⟨p,hp,hn⟩⟩)

theorem triangle_closed (a b c : Plane) : IsClosed (triangle a b c) :=
  ((Set.finite_range (![a,b,c] : Fin 3→Plane)).isCompact_convexHull ℝ).isClosed

theorem triangle_has_interior (a b c : Plane) (hD : det3 a b c ≠ 0) :
    (interior (triangle a b c)).Nonempty := by
  let p := pt (a 0+(b 0-a 0)*(1/3)+(c 0-a 0)*(1/3))
    (a 1+(b 1-a 1)*(1/3)+(c 1-a 1)*(1/3))
  exact ⟨p,strict_barycentric_interior hD (s:=1/3) (t:=1/3)
    (by norm_num) (by norm_num) (by norm_num) rfl rfl⟩

theorem triangle_regular (a b c : Plane) (hD : det3 a b c ≠ 0) :
    closure (interior (triangle a b c)) = triangle a b c := by
  have hC : Convex ℝ (triangle a b c) := convex_convexHull _ _
  rw [hC.closure_interior_eq_closure_of_nonempty_interior (triangle_has_interior a b c hD),
    (triangle_closed a b c).closure_eq]

theorem tile_regular (T : OrientedTri) : closure (interior T.region) = T.region :=
  triangle_regular T.a T.b T.c T.ccw.ne'

theorem slice_cont_x : Continuous (fun p : Plane => p 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0

theorem slice_cont_y : Continuous (fun p : Plane => p 1) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1

theorem slice_pt_cont {X : Type*} [TopologicalSpace X] {u v : X→ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun q => pt (u q) (v q)) := by
  unfold pt
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi ?_)
  intro i
  fin_cases i
  · exact hu
  · exact hv

theorem slice_top_closed : IsClosed top := by
  exact (isClosed_le continuous_const slice_cont_y).inter
    ((isClosed_le (continuous_const.mul slice_cont_y) slice_cont_x).inter
      (isClosed_le (slice_cont_x.add slice_cont_y) continuous_const))

theorem slice_bot_closed : IsClosed bot := by
  exact (isClosed_le slice_cont_y continuous_const).inter
    ((isClosed_le continuous_const slice_cont_x).inter
      (isClosed_le (slice_cont_x.sub (continuous_const.mul slice_cont_y)) continuous_const))

theorem interior_vertical_move {S : Set Plane} {p : Plane} (hp : p∈interior S) (σ : ℝ) :
    ∃ r : ℝ, 0<r ∧ pt (p 0) (p 1+r*σ)∈S := by
  let f : ℝ→Plane := fun r => pt (p 0) (p 1+r*σ)
  have hf : Continuous f :=
    slice_pt_cont continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  have hOpen : IsOpen (f ⁻¹' interior S) := isOpen_interior.preimage hf
  have h0 : (0:ℝ) ∈ f ⁻¹' interior S := by simpa [f,pt_eta] using hp
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp hOpen 0 h0
  have hE : ε/2 ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  exact ⟨ε/2,half_pos hε,interior_subset (hB hE)⟩

theorem interior_positive_of_above {S : Set Plane} (hS : TileAbove S)
    {p : Plane} (hp : p ∈ interior S) : 0 < p 1 := by
  by_contra h
  obtain ⟨r,hr,hR⟩ := interior_vertical_move hp (-1)
  have hh := hS _ hR
  simp only [pt_y,mul_neg_one] at hh
  linarith [le_of_not_gt h]

theorem interior_negative_of_below {S : Set Plane} (hS : TileBelow S)
    {p : Plane} (hp : p ∈ interior S) : p 1 < 0 := by
  by_contra h
  obtain ⟨r,hr,hR⟩ := interior_vertical_move hp 1
  have hh := hS _ hR
  simp only [pt_y,mul_one] at hh
  linarith [le_of_not_gt h]

theorem tile_subset_top (T : OrientedTri) (hP : T.region⊆P)
    (hA : TileAbove T.region) : T.region⊆top := by
  rw [←tile_regular T]
  apply closure_minimal _ slice_top_closed
  intro p hp
  have hy := interior_positive_of_above hA hp
  rcases hP (interior_subset hp) with ht|hb
  · exact ht
  · exact False.elim (hy.not_ge hb.1)

theorem tile_subset_bot (T : OrientedTri) (hP : T.region⊆P)
    (hB : TileBelow T.region) : T.region⊆bot := by
  rw [←tile_regular T]
  apply closure_minimal _ slice_bot_closed
  intro p hp
  have hy := interior_negative_of_below hB hp
  rcases hP (interior_subset hp) with ht|hb
  · exact False.elim (hy.not_ge ht.1)
  · exact hb

/-- Finite uniform germs supply a tile touching a chosen seam point from
the prescribed side. It is enough to have arbitrarily short feasible rays
inside the polygon; no local edge-to-edge assumption is used. -/
theorem tile_touches_from_side (T : Fin 5→OrientedTri) (hP : P=⋃ i,(T i).region)
    (x σ ε : ℝ) (hσ : σ≠0) (hε : 0<ε)
    (hNear : ∀ r, 0<r → r<ε → pt x (r*σ)∈P) :
    ∃ i, pt x 0∈(T i).region ∧ ∃ q∈(T i).region,0<σ*q 1 := by
  obtain ⟨δ,hδ,hG⟩ := uniform_germs T (pt x 0) (pt 0 σ)
  let r := min ε δ/2
  have hmin : 0<min ε δ := lt_min_iff.mpr ⟨hε,hδ⟩
  have hr : 0<r := half_pos hmin
  have hlt : r<min ε δ := half_lt_self hmin
  have hRay : rayAt (pt x 0) (pt 0 σ) r=pt x (r*σ) := by
    apply pt_ext <;> simp [rayAt]
  have hQ := hNear r hr (hlt.trans_le (min_le_left _ _))
  rw [hP,Set.mem_iUnion] at hQ
  obtain ⟨i,hi⟩ := hQ
  have hCone := (hG r hr (hlt.trans_le (min_le_right _ _)) i).1.mp (hRay.symm ▸ hi)
  refine ⟨i,OrientedTri.closed_base hCone,pt x (r*σ),hi,?_⟩
  rw [pt_y]
  nlinarith [mul_pos hr (sq_pos_of_ne_zero hσ)]

theorem tile_touches_upper (T : Fin 5→OrientedTri) (hP : P=⋃ i,(T i).region)
    {x : ℝ} (hX : 0<x) (hX' : x<3) :
    ∃ i, pt x 0∈(T i).region ∧ ∃ q∈(T i).region,0<q 1 := by
  let ε := min (x/2) (3-x)
  have hε : 0<ε := lt_min_iff.mpr ⟨half_pos hX,sub_pos.mpr hX'⟩
  obtain ⟨i,hM,q,hQ,hY⟩ := tile_touches_from_side T hP x 1 ε one_ne_zero hε (by
    intro r hr hR
    have h₀ := hR.trans_le (min_le_left (x/2) (3-x))
    have h₁ := hR.trans_le (min_le_right (x/2) (3-x))
    refine Or.inl ⟨?_,?_,?_⟩ <;> simp only [pt_x,pt_y,mul_one] <;> linarith)
  exact ⟨i,hM,q,hQ,by simpa using hY⟩

theorem tile_touches_lower (T : Fin 5→OrientedTri) (hP : P=⋃ i,(T i).region)
    {x : ℝ} (hX : 2<x) (hX' : x<5) :
    ∃ i, pt x 0∈(T i).region ∧ ∃ q∈(T i).region,q 1<0 := by
  let ε := (5-x)/3
  have hε : 0<ε := div_pos (sub_pos.mpr hX') (by norm_num)
  obtain ⟨i,hM,q,hQ,hY⟩ := tile_touches_from_side T hP x (-1) ε (by norm_num) hε (by
    intro r hr hR
    change r<(5-x)/3 at hR
    refine Or.inr ⟨?_,?_,?_⟩ <;> simp only [pt_x,pt_y,mul_neg_one] <;> linarith)
  exact ⟨i,hM,q,hQ,by linarith⟩

end Hex133777Geom

/- SeamBases.lean -/

namespace Hex133777Geom

open Set

structure ZeroBase (S : Set Plane) where
  left : ℝ
  right : ℝ
  left_lt : left<right
  apex : Plane
  apex_height : apex 1≠0
  region : triangle (pt left 0) (pt right 0) apex = S
  determinant : (right-left)*|apex 1|=6/5

theorem ordered_zero_base {S : Set Plane} {a b c : Plane}
    (ha : a 1=0) (hb : b 1=0) (hc : c 1≠0) (hX : a 0<b 0)
    (hArea : |det3 a b c|=6/5) (hS : triangle a b c=S) :
    ∃ Z : ZeroBase S, Z.left=a 0 ∧ Z.right=b 0 ∧ Z.apex=c := by
  have hPa : pt (a 0) 0=a := pt_ext (by simp) (by simpa using ha.symm)
  have hPb : pt (b 0) 0=b := pt_ext (by simp) (by simpa using hb.symm)
  have hD : det3 a b c=(b 0-a 0)*c 1 := by simp [det3,ha,hb]
  have hDet : (b 0-a 0)*|c 1|=6/5 := by
    simpa only [hD,abs_mul,abs_of_pos (sub_pos.mpr hX)] using hArea
  have hReg : triangle (pt (a 0) 0) (pt (b 0) 0) c=S := by rw [hPa,hPb,hS]
  exact ⟨⟨a 0,b 0,hX,c,hc,hReg,hDet⟩,rfl,rfl,rfl⟩

theorem zero_base_of_flat_pair {S : Set Plane} {a b c : Plane}
    (ha : a 1=0) (hb : b 1=0) (hc : c 1≠0)
    (hArea : |det3 a b c|=6/5) (hS : triangle a b c=S) :
    ∃ Z : ZeroBase S, Z.apex=c := by
  have hN : a 0≠b 0 := by
    intro hEq
    norm_num [det3,ha,hb,hEq] at hArea
  rcases lt_or_gt_of_ne hN with h|h
  · obtain ⟨Z,_,_,hZ⟩ := ordered_zero_base ha hb hc h hArea hS
    exact ⟨Z,hZ⟩
  · have hD : |det3 b a c|=6/5 := by rw [det_swap_head,abs_neg,hArea]
    have hR : triangle b a c=S := (triangle_swap_head a b c).trans hS
    obtain ⟨Z,_,_,hZ⟩ := ordered_zero_base hb ha hc h hD hR
    exact ⟨Z,hZ⟩

namespace ZeroBase
variable {S : Set Plane} (Z : ZeroBase S)

theorem left_mem : pt Z.left 0∈S := by
  exact (congrArg (fun U : Set Plane => pt Z.left 0∈U) Z.region).mp
    (triangle_has_vertex (pt Z.left 0) (pt Z.right 0) Z.apex 0)

theorem right_mem : pt Z.right 0∈S := by
  exact (congrArg (fun U : Set Plane => pt Z.right 0∈U) Z.region).mp
    (triangle_has_vertex (pt Z.left 0) (pt Z.right 0) Z.apex 1)

theorem apex_mem : Z.apex∈S := by
  exact (congrArg (fun U : Set Plane => Z.apex∈U) Z.region).mp
    (triangle_has_vertex (pt Z.left 0) (pt Z.right 0) Z.apex 2)

theorem slice_zero : horizontalSlice S 0 = Icc Z.left Z.right := by
  calc
    horizontalSlice S 0 = horizontalSlice (triangle (pt Z.left 0) (pt Z.right 0) Z.apex) 0 :=
      congrArg (fun U => horizontalSlice U 0) Z.region.symm
    _ = _ := by
      ext x
      change pt x 0∈triangle (pt Z.left 0) (pt Z.right 0) Z.apex ↔
        Z.left≤x ∧ x≤Z.right
      rw [triangle_mem_iff]
      constructor
      · rintro ⟨s,t,hs,ht,hSum,hx,hy⟩
        simp only [pt_y,sub_zero,sub_self,mul_zero,zero_mul,zero_add] at hy
        have hT : t=0 := (mul_eq_zero.mp hy.symm).resolve_left Z.apex_height
        simp only [pt_x,hT,mul_zero,add_zero] at hx
        have hs' : s≤1 := by linarith
        have hPos := sub_pos.mpr Z.left_lt
        have hLo := mul_nonneg hPos.le hs
        have hHi := mul_le_mul_of_nonneg_left hs' hPos.le
        exact ⟨by linarith,by linarith⟩
      · rintro ⟨hx₀,hx₁⟩
        let s := (x-Z.left)/(Z.right-Z.left)
        have hPos := sub_pos.mpr Z.left_lt
        have hs : 0≤s := div_nonneg (sub_nonneg.mpr hx₀) hPos.le
        have hs' : s≤1 := (div_le_one hPos).mpr (by linarith)
        have hm : s*(Z.right-Z.left)=x-Z.left := div_mul_cancel₀ _ hPos.ne'
        refine ⟨s,0,hs,le_rfl,by simpa using hs',?_,?_⟩
        · simp only [pt_x,mul_zero,add_zero]
          linarith
        · simp only [pt_y,sub_self,zero_mul,mul_zero,zero_add,add_zero]

theorem width_ge (hS : S⊆P) : 6/5≤Z.right-Z.left := by
  obtain ⟨h₁,h₂⟩ := P_height_bounds (hS Z.apex_mem)
  have hAbs : |Z.apex 1|≤1 := abs_le.mpr ⟨by simpa using h₁,h₂⟩
  have hLe := mul_le_mul_of_nonneg_left hAbs (sub_pos.mpr Z.left_lt).le
  simpa only [Z.determinant,mul_one] using hLe

theorem width_fixes_height (hW : Z.right-Z.left=2) : |Z.apex 1|=3/5 := by
  have hD := Z.determinant
  rw [hW] at hD
  linarith

end ZeroBase

theorem above_tile_has_zero_base {S : Set Plane} (Q : SortedYTriangle S (6/5))
    (hA : TileAbove S) {x : ℝ} (hP : pt x 0∈S) (hX : x≠Q.a 0) :
    ∃ Z : ZeroBase S, 0<Z.apex 1 := by
  have ha_mem : Q.a∈S := (congrArg (fun U : Set Plane => Q.a∈U) Q.region).mp
    (triangle_has_vertex Q.a Q.b Q.c 0)
  have hA' : Q.a 1≥0 := hA _ ha_mem
  have hpt : pt x 0∈triangle Q.a Q.b Q.c := Q.region.symm ▸ hP
  have hLow : Q.a 1=0 := by
    have h := (triangle_height_bounds Q.low_mid Q.mid_high hpt).1
    simp only [pt_y] at h
    exact le_antisymm h hA'
  have hMid_nonneg : 0≤Q.b 1 := hA'.trans Q.low_mid
  have hMid : Q.b 1=0 := by
    by_contra hn
    have hB : 0<Q.b 1 := lt_of_le_of_ne hMid_nonneg (fun he => hn he.symm)
    have hC := hB.trans_le Q.mid_high
    obtain ⟨s,t,hs,ht,_,hx,hy⟩ := triangle_mem_iff.mp hpt
    simp only [pt_y,hLow,sub_zero,zero_add] at hy
    have hs0 : Q.b 1*s=0 := by linarith [mul_nonneg hB.le hs,mul_nonneg hC.le ht]
    have ht0 : Q.c 1*t=0 := by linarith [mul_nonneg hB.le hs,mul_nonneg hC.le ht]
    have hse : s=0 := (mul_eq_zero.mp hs0).resolve_left hB.ne'
    have hte : t=0 := (mul_eq_zero.mp ht0).resolve_left hC.ne'
    exact hX (by simpa [hse,hte] using hx)
  have hHigh : 0<Q.c 1 := by
    have h := Q.span_pos (by norm_num)
    rwa [hLow] at h
  obtain ⟨Z,hZ⟩ := zero_base_of_flat_pair hLow hMid hHigh.ne' Q.abs_det Q.region
  exact ⟨Z,by simpa only [hZ] using hHigh⟩

theorem below_tile_has_zero_base {S : Set Plane} (Q : SortedYTriangle S (6/5))
    (hB : TileBelow S) {x : ℝ} (hP : pt x 0∈S) (hX : x≠Q.c 0) :
    ∃ Z : ZeroBase S, Z.apex 1<0 := by
  have hc_mem : Q.c∈S := (congrArg (fun U : Set Plane => Q.c∈U) Q.region).mp
    (triangle_has_vertex Q.a Q.b Q.c 2)
  have hB' : Q.c 1≤0 := hB _ hc_mem
  have hpt : pt x 0∈triangle Q.a Q.b Q.c := Q.region.symm ▸ hP
  have hHigh : Q.c 1=0 := by
    have h := (triangle_height_bounds Q.low_mid Q.mid_high hpt).2
    simp only [pt_y] at h
    exact le_antisymm hB' h
  have hMid_nonpos : Q.b 1≤0 := Q.mid_high.trans hB'
  have hMid : Q.b 1=0 := by
    by_contra hn
    have hB₀ : Q.b 1<0 := lt_of_le_of_ne hMid_nonpos hn
    have hA₀ := Q.low_mid.trans_lt hB₀
    have hp : pt x 0∈triangle Q.c Q.b Q.a := by rw [triangle_reverse]; exact hpt
    obtain ⟨s,t,hs,ht,_,hx,hy⟩ := triangle_mem_iff.mp hp
    simp only [pt_y,hHigh,sub_zero,zero_add] at hy
    have hs0 : Q.b 1*s=0 := by linarith [mul_nonpos_of_nonpos_of_nonneg hB₀.le hs,
      mul_nonpos_of_nonpos_of_nonneg hA₀.le ht]
    have ht0 : Q.a 1*t=0 := by linarith [mul_nonpos_of_nonpos_of_nonneg hB₀.le hs,
      mul_nonpos_of_nonpos_of_nonneg hA₀.le ht]
    have hse : s=0 := (mul_eq_zero.mp hs0).resolve_left hB₀.ne
    have hte : t=0 := (mul_eq_zero.mp ht0).resolve_left hA₀.ne
    exact hX (by simpa [hse,hte] using hx)
  have hLow : Q.a 1<0 := by
    have h := Q.span_pos (by norm_num)
    rwa [hHigh] at h
  have hD : |det3 Q.b Q.c Q.a|=6/5 := by rw [←det_cyclic,Q.abs_det]
  have hR := (triangle_cycle Q.a Q.b Q.c).trans Q.region
  obtain ⟨Z,hZ⟩ := zero_base_of_flat_pair hMid hHigh hLow.ne hD hR
  exact ⟨Z,by simpa only [hZ] using hLow⟩

end Hex133777Geom

/- CrossingSections.lean -/

namespace Hex133777Geom

open Set MeasureTheory
open scoped ENNReal BigOperators

theorem region_subset_from_cover (T : Fin 5→OrientedTri) (hP : P=⋃ j,(T j).region) (i : Fin 5) :
    (T i).region⊆P := by
  intro p hp
  rw [hP,Set.mem_iUnion]
  exact ⟨i,hp⟩

theorem interior_seam_of_crossing (T : OrientedTri) (h : TileCrosses T.region) :
    ∃ x : ℝ, pt x 0∈interior T.region := by
  obtain ⟨⟨p,hp,hy⟩,⟨q,hq,hz⟩⟩ := h
  have hp' : p∈closure (interior T.region) := by rwa [tile_regular T]
  have hq' : q∈closure (interior T.region) := by rwa [tile_regular T]
  obtain ⟨p',hpy,hpI⟩ := (mem_closure_iff.mp hp') {z : Plane | z 1<0}
    (isOpen_lt slice_cont_y continuous_const) hy
  obtain ⟨q',hqy,hqI⟩ := (mem_closure_iff.mp hq') {z : Plane | 0<z 1}
    (isOpen_lt continuous_const slice_cont_y) hz
  change p' 1<0 at hpy
  change 0<q' 1 at hqy
  let r := (-p' 1)/(q' 1-p' 1)
  have hd : 0<q' 1-p' 1 := by linarith
  have hr₀ : 0<r := div_pos (neg_pos.mpr hpy) hd
  have hr₁ : r<1 := (div_lt_one hd).mpr (by linarith)
  have hm : r*(q' 1-p' 1)=-(p' 1) := div_mul_cancel₀ _ hd.ne'
  have hC : Convex ℝ (interior T.region) := (convex_convexHull ℝ _).interior
  have hP := hC hpI hqI (sub_nonneg.mpr hr₁.le) hr₀.le (show 1-r+r=1 by ring)
  refine ⟨(1-r)*p' 0+r*q' 0,?_⟩
  have he : pt ((1-r)*p' 0+r*q' 0) 0 = (1-r) • p' + r • q' := by
    apply pt_ext
    · rfl
    · change 0=(1-r)*p' 1+r*q' 1
      linarith
  exact he.symm ▸ hP

/-- A point on y=0 of a convex tile which has points above (respectively
below) also belongs to the closed upper (respectively lower) lobe. -/
theorem seam_contact_in_lobe (T : OrientedTri) (hS : T.region⊆P)
    {p q : Plane} (hp : p∈T.region) (hq : q∈T.region) (hpy : p 1=0)
    (upper : Bool) (hqSign : if upper then 0<q 1 else q 1<0) :
    p ∈ (if upper then top else bot) := by
  let U : Set Plane := if upper then top else bot
  have hU : IsClosed U := by cases upper <;> simp [U,slice_top_closed,slice_bot_closed]
  let f := fun r : ℝ => (1-r) • p + r • q
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hIncl : Ioc (0:ℝ) 1 ⊆ f ⁻¹' U := by
    intro r hr
    have hC : Convex ℝ T.region := convex_convexHull ℝ _
    have hR : f r∈T.region := hC hp hq (sub_nonneg.mpr hr.2) hr.1.le (by ring)
    have hY : f r 1=r*q 1 := by
      change (1-r)*p 1+r*q 1=r*q 1
      rw [hpy,mul_zero,zero_add]
    have hInside := hS hR
    change f r∈U
    cases upper
    · have hQ : q 1<0 := by simpa using hqSign
      have hNeg : f r 1<0 := by rw [hY]; exact mul_neg_of_pos_of_neg hr.1 hQ
      rcases hInside with ht|hb
      · exact False.elim (hNeg.not_ge ht.1)
      · exact hb
    · have hQ : 0<q 1 := by simpa using hqSign
      have hPos : 0<f r 1 := by rw [hY]; exact mul_pos hr.1 hQ
      rcases hInside with ht|hb
      · exact ht
      · exact False.elim (hPos.not_ge hb.1)
  have h0 : (0:ℝ)∈closure (Ioc (0:ℝ) 1) := by
    rw [closure_Ioc (by norm_num : (0:ℝ)≠1)]
    exact ⟨le_rfl,zero_le_one⟩
  have h := closure_minimal hIncl (hU.preimage hf) h0
  simpa [f] using h

theorem crossing_seam_in_Icc (T : OrientedTri) (hS : T.region⊆P)
    (h : TileCrosses T.region) {x : ℝ} (hx : pt x 0∈T.region) : x∈Icc (2:ℝ) 3 := by
  obtain ⟨⟨p,hp,hpy⟩,⟨q,hq,hqy⟩⟩ := h
  have hT : pt x 0∈top := seam_contact_in_lobe T hS hx hq rfl true hqy
  have hB : pt x 0∈bot := seam_contact_in_lobe T hS hx hp rfl false hpy
  exact ⟨by simpa only [pt_x] using hB.2.1,
    by simpa only [pt_x,pt_y,add_zero] using hT.2.2⟩

/-- A closed real set containing each generic point of the open interval
contains the entire closed interval; only finitely many points are ignored. -/
theorem closed_interval_from_generic {l r : ℝ} {U : Set ℝ} (hU : IsClosed U) (hlr : l<r)
    (bad : Finset ℝ) (h : ∀ x∈Ioo l r, x∉bad → x∈U) : Icc l r⊆U := by
  rw [←closure_Ioo hlr.ne]
  apply closure_minimal _ hU
  intro x hx
  by_contra hn
  let O := Uᶜ ∩ Ioo l r
  have hO : IsOpen O := hU.isOpen_compl.inter isOpen_Ioo
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hO x ⟨hn,hx⟩
  have hInf := Ioo_infinite (show x-ε/2<x+ε/2 by linarith)
  obtain ⟨y,hy,hY⟩ := hInf.exists_notMem_finite bad.finite_toSet
  have hyB : y∈Metric.ball x ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hyO := hBall hyB
  exact hyO.1 (h y hyO.2 hY)

theorem exists_crossing_tile (T : Fin 5→OrientedTri)
    (hP : P=⋃ j,(T j).region)
    (hD : ∀ ⦃i j⦄, i≠j → Disjoint (interior (T i).region) (interior (T j).region))
    (hArea : ∀ i, det3 (T i).a (T i).b (T i).c=6/5) :
    ∃ i, TileCrosses (T i).region := by
  classical
  by_contra hNo
  have hn (i : Fin 5) : ¬TileCrosses (T i).region := fun h => hNo ⟨i,h⟩
  let Ids : Finset (Fin 5) := Finset.univ.filter fun i => TileAbove (T i).region
  let S : Set Plane := ⋃ i : ↥Ids,(T i.1).region
  have hSclosed : IsClosed S := isClosed_iUnion_of_finite (fun i : ↥Ids =>
    triangle_closed (T i.1).a (T i.1).b (T i.1).c)
  have hS_top : S⊆top := by
    intro p hp
    change p∈⋃ i : ↥Ids,(T i.1).region at hp
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp hp
    have ha : TileAbove (T i.1).region := (Finset.mem_filter.mp i.2).2
    exact tile_subset_top (T i.1) (region_subset_from_cover T hP i.1) ha h
  have htop_S : top⊆S := by
    have hReg : closure (interior top)=top := by
      rw [←tri_top]
      exact triangle_regular A C U (by norm_num [det3,A,C,U])
    rw [←hReg]
    apply closure_minimal _ hSclosed
    intro p hp
    have hA : TileAbove top := fun _ h => h.1
    have hPos := interior_positive_of_above hA hp
    have hpP : p∈P := Or.inl (interior_subset hp)
    rw [hP,Set.mem_iUnion] at hpP
    obtain ⟨i,hi⟩ := hpP
    have hAbove := no_crossing_with_upper (hn i) ⟨p,hi,hPos⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hAbove⟩⟩,hi⟩
  have hEq : top=S := Subset.antisymm htop_S hS_top
  have hConv (i : ↥Ids) : Convex ℝ (T i.1).region := convex_convexHull _ _
  have hAD : Pairwise (fun i j : ↥Ids => AEDisjoint (volume : Measure Plane) (T i.1).region (T j.1).region) :=
    fun i j h => convex_aedisjoint (hConv i) (hConv j) (hD (fun h' => h (Subtype.ext h')))
  have hSingle (i : ↥Ids) : volume (T i.1).region = ENNReal.ofReal (6/5)*volume simplex2 := by
    change volume (triangle (T i.1).a (T i.1).b (T i.1).c)=_
    rw [triangle_volume,hArea]
    norm_num
  have hSum : volume top = (Ids.card:ℝ≥0∞)*(ENNReal.ofReal (6/5)*volume simplex2) := by
    calc
      volume top = ∑ i : ↥Ids, volume (T i.1).region := by
        rw [hEq]
        change volume (⋃ i : ↥Ids,(T i.1).region)=_
        rw [measure_iUnion₀ hAD (fun i => (hConv i).nullMeasurableSet volume),tsum_fintype]
      _ = ∑ _i : ↥Ids, ENNReal.ofReal (6/5)*volume simplex2 :=
        Finset.sum_congr rfl (fun i _ => hSingle i)
      _ = _ := by simp [nsmul_eq_mul]
  have hTop : volume top=ENNReal.ofReal 3*volume simplex2 := by
    rw [←tri_top,triangle_volume]
    norm_num [det3,A,C,U]
  have hR := congrArg ENNReal.toReal (hTop.symm.trans hSum)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤6/5)] at hR
  have hMu : 0 < (volume simplex2).toReal :=
    ENNReal.toReal_pos simplex2_mpos.ne' simplex2_mfinite.ne
  have hK : (Ids.card:ℝ)*(6/5)=3 := by
    apply mul_right_cancel₀ hMu.ne'
    rw [mul_assoc]
    exact hR.symm
  have hK' : (Ids.card:ℝ)*6=15 := by linarith
  have hh : Ids.card*6=15 := by exact_mod_cast hK'
  omega

end Hex133777Geom

/- SeamCoverage.lean -/

namespace Hex133777Geom

open Set

noncomputable def seamModel (T : Fin 5→OrientedTri)
    (hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5) (i : Fin 5) :
    SortedYTriangle (T i).region (6/5) := Classical.choice (sorted_tile (T i) (hA i))

noncomputable def seamExceptions (T : Fin 5→OrientedTri)
    (hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5) : Finset ℝ :=
  Finset.univ.biUnion fun i => {(seamModel T hA i).a 0,(seamModel T hA i).c 0}

theorem seam_avoids_low {T : Fin 5→OrientedTri}
    {hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5} {x : ℝ}
    (hx : x∉seamExceptions T hA) (i : Fin 5) : x≠(seamModel T hA i).a 0 := by
  intro he
  apply hx
  rw [he,seamExceptions]
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩

theorem seam_avoids_high {T : Fin 5→OrientedTri}
    {hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5} {x : ℝ}
    (hx : x∉seamExceptions T hA) (i : Fin 5) : x≠(seamModel T hA i).c 0 := by
  intro he
  apply hx
  rw [he,seamExceptions]
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩

theorem not_crossing_of_above {S : Set Plane} (h : TileAbove S) : ¬TileCrosses S := by
  rintro ⟨⟨p,hp,hneg⟩,_⟩
  exact hneg.not_ge (h p hp)

theorem not_crossing_of_below {S : Set Plane} (h : TileBelow S) : ¬TileCrosses S := by
  rintro ⟨_,⟨p,hp,hpos⟩⟩
  exact hpos.not_ge (h p hp)

theorem regular_tile_avoids_other_interior (T U : OrientedTri)
    (hD : Disjoint (interior T.region) (interior U.region))
    {p : Plane} (hI : p∈interior T.region) (hM : p∈U.region) : False := by
  have hc : p∈closure (interior U.region) := by rwa [tile_regular U]
  obtain ⟨z,hZ,hZ'⟩ := (mem_closure_iff.mp hc) (interior T.region) isOpen_interior hI
  exact Set.disjoint_left.mp hD hZ hZ'

def seamCrossingUnion (T : Fin 5→OrientedTri) : Set ℝ :=
  ⋃ i : {i : Fin 5 // TileCrosses (T i).region}, horizontalSlice (T i.1).region 0

theorem mem_seam_crossing_union {T : Fin 5→OrientedTri} {x : ℝ} :
    x∈seamCrossingUnion T ↔ ∃ i, TileCrosses (T i).region ∧ pt x 0∈(T i).region := by
  unfold seamCrossingUnion
  constructor
  · intro hx
    obtain ⟨⟨i,hi⟩,h⟩ := Set.mem_iUnion.mp hx
    exact ⟨i,hi,h⟩
  · rintro ⟨i,hi,h⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩

theorem seamCrossingUnion_closed (T : Fin 5→OrientedTri) : IsClosed (seamCrossingUnion T) := by
  unfold seamCrossingUnion
  apply isClosed_iUnion_of_finite
  intro i
  exact (triangle_closed (T i.1).a (T i.1).b (T i.1).c).preimage
    (slice_pt_cont continuous_id continuous_const)

theorem zeroBase_upper_endpoints {S : Set Plane} (Z : ZeroBase S) (hS : S⊆top) :
    0≤Z.left ∧ Z.right≤3 := by
  have hl := hS Z.left_mem
  have hr := hS Z.right_mem
  exact ⟨by simpa [top] using hl.2.1,by simpa [top] using hr.2.2⟩

theorem zeroBase_lower_endpoints {S : Set Plane} (Z : ZeroBase S) (hS : S⊆bot) :
    2≤Z.left ∧ Z.right≤5 := by
  have hl := hS Z.left_mem
  have hr := hS Z.right_mem
  exact ⟨by simpa [bot] using hl.2.1,by simpa [bot] using hr.2.2⟩

theorem ZeroBase.seam_mem_iff {S : Set Plane} (Z : ZeroBase S) (x : ℝ) :
    pt x 0∈S ↔ x∈Icc Z.left Z.right := by
  change x∈horizontalSlice S 0 ↔ _
  rw [Z.slice_zero]

/-- Every point of the shared seam belongs to a crossing tile. An open
miss in the finite closed union puts an upper and a lower base through
one generic point; their union covers the seam and rules out even one
crossing tile, including at a T-junction. -/
theorem seam_crossing_coverage (T : Fin 5→OrientedTri) (hP : P=⋃ j,(T j).region)
    (hD : ∀ ⦃i j⦄, i≠j → Disjoint (interior (T i).region) (interior (T j).region))
    (hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5) :
    seamCrossingUnion T = Icc (2:ℝ) 3 := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi,hM⟩ := mem_seam_crossing_union.mp hx
    exact crossing_seam_in_Icc (T i) (region_subset_from_cover T hP i) hi hM
  · apply closed_interval_from_generic (seamCrossingUnion_closed T) (by norm_num)
      (seamExceptions T hA)
    intro x hx hBad
    by_contra hNo
    obtain ⟨u,hu,uq,huq,huPos⟩ := tile_touches_upper T hP (by linarith [hx.1]) hx.2
    obtain ⟨v,hv,vq,hvq,hvNeg⟩ := tile_touches_lower T hP hx.1 (by linarith [hx.2])
    have huNC : ¬TileCrosses (T u).region := fun hc =>
      hNo (mem_seam_crossing_union.mpr ⟨u,hc,hu⟩)
    have hvNC : ¬TileCrosses (T v).region := fun hc =>
      hNo (mem_seam_crossing_union.mpr ⟨v,hc,hv⟩)
    have huUp := no_crossing_with_upper huNC ⟨uq,huq,huPos⟩
    have hvLo := no_crossing_with_lower hvNC ⟨vq,hvq,hvNeg⟩
    obtain ⟨ZU,_⟩ := above_tile_has_zero_base (seamModel T hA u) huUp hu
      (seam_avoids_low hBad u)
    obtain ⟨ZV,_⟩ := below_tile_has_zero_base (seamModel T hA v) hvLo hv
      (seam_avoids_high hBad v)
    have hSu := region_subset_from_cover T hP u
    have hSv := region_subset_from_cover T hP v
    have hXU := (ZU.seam_mem_iff x).mp hu
    have hXV := (ZV.seam_mem_iff x).mp hv
    have huR := (zeroBase_upper_endpoints ZU (tile_subset_top (T u) hSu huUp)).2
    have hvL := (zeroBase_lower_endpoints ZV (tile_subset_bot (T v) hSv hvLo)).1
    have huL : ZU.left<2 := by linarith [ZU.width_ge hSu]
    have hvR : 3<ZV.right := by linarith [ZV.width_ge hSv]
    obtain ⟨j,hj⟩ := exists_crossing_tile T hP hD hA
    obtain ⟨z,hZ⟩ := interior_seam_of_crossing (T j) hj
    have hz := crossing_seam_in_Icc (T j) (region_subset_from_cover T hP j) hj (interior_subset hZ)
    by_cases hzx : z≤x
    · have hJ : j≠u := by rintro rfl; exact huNC hj
      have hzU : z∈Icc ZU.left ZU.right := ⟨huL.le.trans hz.1,hzx.trans hXU.2⟩
      exact regular_tile_avoids_other_interior (T j) (T u) (hD hJ)
        hZ ((ZU.seam_mem_iff z).mpr hzU)
    · have hJ : j≠v := by rintro rfl; exact hvNC hj
      have hzV : z∈Icc ZV.left ZV.right :=
        ⟨hXV.1.trans (le_of_not_ge hzx),hz.2.trans hvR.le⟩
      exact regular_tile_avoids_other_interior (T j) (T v) (hD hJ)
        hZ ((ZV.seam_mem_iff z).mpr hzV)

/-- The interior section of a crossing triangle is dense in its seam
section. A base interval with any positive-length overlap is therefore
forbidden, even if the initially chosen point was a crossing endpoint. -/
theorem interior_crossing_inside_open_interval (T : OrientedTri) (hC : TileCrosses T.region)
    {l r x : ℝ} (hx : x∈Ioo l r) (hp : pt x 0∈T.region) :
    ∃ z∈Ioo l r, pt z 0∈interior T.region := by
  obtain ⟨q,hQ⟩ := interior_seam_of_crossing T hC
  let f := fun t : ℝ => (1-t)*x+t*q
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hOpen : IsOpen (f ⁻¹' Ioo l r) := isOpen_Ioo.preimage hf
  have h0 : (0:ℝ)∈f ⁻¹' Ioo l r := by simpa [f] using hx
  obtain ⟨δ,hδ,hB⟩ := Metric.isOpen_iff.mp hOpen 0 h0
  let t := min δ 1/2
  have hmin : 0<min δ 1 := lt_min_iff.mpr ⟨hδ,zero_lt_one⟩
  have ht : 0<t := half_pos hmin
  have htδ : t<δ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have ht1 : t<1 := (half_lt_self hmin).trans_le (min_le_right _ _)
  have htB : t∈Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact htδ
  have hS : pt (f t) 0∈openSegment ℝ (pt x 0) (pt q 0) := by
    refine ⟨1-t,t,sub_pos.mpr ht1,ht,by ring,?_⟩
    apply pt_ext
    · rfl
    · change (1-t)*0+t*0=(0:ℝ)
      ring
  have hCv : Convex ℝ T.region := convex_convexHull _ _
  exact ⟨f t,hB htB,hCv.openSegment_self_interior_subset_interior hp hQ hS⟩

theorem crossing_forbids_open_base (T U : OrientedTri)
    (hD : Disjoint (interior T.region) (interior U.region))
    (hC : TileCrosses T.region) (Z : ZeroBase U.region) {x : ℝ}
    (hx : x∈Ioo Z.left Z.right) (hp : pt x 0∈T.region) : False := by
  obtain ⟨z,hz,hZi⟩ := interior_crossing_inside_open_interval T hC hx hp
  have hZu := (Z.seam_mem_iff z).mpr ⟨hz.1.le,hz.2.le⟩
  exact regular_tile_avoids_other_interior T U hD hZi hZu

theorem upper_base_confined_to_tail (T : Fin 5→OrientedTri) (hP : P=⋃ j,(T j).region)
    (hD : ∀ ⦃i j⦄, i≠j → Disjoint (interior (T i).region) (interior (T j).region))
    (hCov : seamCrossingUnion T = Icc (2:ℝ) 3) {i : Fin 5}
    (hUp : TileAbove (T i).region) (Z : ZeroBase (T i).region) :
    0≤Z.left ∧ Z.right≤2 := by
  have hB := zeroBase_upper_endpoints Z (tile_subset_top (T i) (region_subset_from_cover T hP i) hUp)
  refine ⟨hB.1,?_⟩
  by_contra hn
  have hR : 2<Z.right := lt_of_not_ge hn
  obtain ⟨x,hx₀,hx₁⟩ := exists_between (max_lt_iff.mpr ⟨Z.left_lt,hR⟩)
  have hx : x∈Icc (2:ℝ) 3 :=
    ⟨(le_max_right _ _).trans hx₀.le,hx₁.le.trans hB.2⟩
  rw [←hCov] at hx
  obtain ⟨j,hj,hM⟩ := mem_seam_crossing_union.mp hx
  have hJ : j≠i := by rintro rfl; exact not_crossing_of_above hUp hj
  exact crossing_forbids_open_base (T j) (T i) (hD hJ) hj Z
    ⟨(le_max_left _ _).trans_lt hx₀,hx₁⟩ hM

theorem lower_base_confined_to_tail (T : Fin 5→OrientedTri) (hP : P=⋃ j,(T j).region)
    (hD : ∀ ⦃i j⦄, i≠j → Disjoint (interior (T i).region) (interior (T j).region))
    (hCov : seamCrossingUnion T = Icc (2:ℝ) 3) {i : Fin 5}
    (hLo : TileBelow (T i).region) (Z : ZeroBase (T i).region) :
    3≤Z.left ∧ Z.right≤5 := by
  have hB := zeroBase_lower_endpoints Z (tile_subset_bot (T i) (region_subset_from_cover T hP i) hLo)
  refine ⟨?_,hB.2⟩
  by_contra hn
  have hL : Z.left<3 := lt_of_not_ge hn
  obtain ⟨x,hx₀,hx₁⟩ := exists_between (lt_min_iff.mpr ⟨Z.left_lt,hL⟩)
  have hx : x∈Icc (2:ℝ) 3 :=
    ⟨hB.1.trans hx₀.le,hx₁.le.trans (min_le_right _ _)⟩
  rw [←hCov] at hx
  obtain ⟨j,hj,hM⟩ := mem_seam_crossing_union.mp hx
  have hJ : j≠i := by rintro rfl; exact not_crossing_of_below hLo hj
  exact crossing_forbids_open_base (T j) (T i) (hD hJ) hj Z
    ⟨hx₀,hx₁.trans_le (min_le_left _ _)⟩ hM

end Hex133777Geom

/- SeamCaps.lean -/

namespace Hex133777Geom

open Set

/-- Above a positive-length horizontal base, a short vertical segment
through any strictly interior base point lies inside the tile. -/
theorem ZeroBase.vertical_inside_upper {S : Set Plane} (Z : ZeroBase S)
    (hY : 0<Z.apex 1) {x : ℝ} (hx : x∈Ioo Z.left Z.right) :
    ∃ δ>0, ∀ y, 0<y → y<δ → pt x y∈interior S := by
  let Q : OrientedTri := ⟨pt Z.left 0,pt Z.right 0,Z.apex,by
    simpa [det3] using mul_pos (sub_pos.mpr Z.left_lt) hY⟩
  let p := pt x 0
  let d := pt 0 1
  have hAB : det3 Q.a Q.b p=0 := by simp [Q,p,det3]
  have hBC : 0<det3 Q.b Q.c p := by
    simp only [Q,p,det3,pt_x,pt_y]
    nlinarith [mul_pos (sub_pos.mpr hx.2) hY]
  have hCA : 0<det3 Q.c Q.a p := by
    simp only [Q,p,det3,pt_x,pt_y]
    nlinarith [mul_pos (sub_pos.mpr hx.1) hY]
  have hD := (Q.germ_at_flat hAB hBC hCA).2.mpr (show 0<sideSlope Q.a Q.b d by
    simpa [sideSlope,Q,d] using sub_pos.mpr Z.left_lt)
  refine ⟨Q.germRadius p d,Q.germRadius_pos p d,?_⟩
  intro y hy hlt
  have hI := (Q.germ p d hy hlt).2.mpr hD
  have he : rayAt p d y=pt x y := by apply pt_ext <;> simp [rayAt,p,d]
  rw [he] at hI
  have hR : Q.region=S := Z.region
  exact hR ▸ hI

theorem ZeroBase.vertical_inside_lower {S : Set Plane} (Z : ZeroBase S)
    (hY : Z.apex 1<0) {x : ℝ} (hx : x∈Ioo Z.left Z.right) :
    ∃ δ>0, ∀ y, 0<y → y<δ → pt x (-y)∈interior S := by
  let Q : OrientedTri := ⟨pt Z.right 0,pt Z.left 0,Z.apex,by
    simpa [det3] using mul_pos_of_neg_of_neg (sub_neg.mpr Z.left_lt) hY⟩
  let p := pt x 0
  let d := pt 0 (-1)
  have hAB : det3 Q.a Q.b p=0 := by simp [Q,p,det3]
  have hBC : 0<det3 Q.b Q.c p := by
    simp only [Q,p,det3,pt_x,pt_y]
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hx.1) hY]
  have hCA : 0<det3 Q.c Q.a p := by
    simp only [Q,p,det3,pt_x,pt_y]
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) hY]
  have hD := (Q.germ_at_flat hAB hBC hCA).2.mpr (show 0<sideSlope Q.a Q.b d by
    simpa [sideSlope,Q,d] using mul_pos_of_neg_of_neg (sub_neg.mpr Z.left_lt)
      (show (-1:ℝ)<0 by norm_num))
  refine ⟨Q.germRadius p d,Q.germRadius_pos p d,?_⟩
  intro y hy hlt
  have hI := (Q.germ p d hy hlt).2.mpr hD
  have he : rayAt p d y=pt x (-y) := by apply pt_ext <;> simp [rayAt,p,d]
  rw [he] at hI
  have hR : Q.region=S := (triangle_swap_head (pt Z.left 0) (pt Z.right 0) Z.apex).trans Z.region
  exact hR ▸ hI

theorem upper_base_at_exposed (T : Fin 5→OrientedTri)
    (hP : P=⋃ i,(T i).region)
    (hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5)
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 2) (hx' : x∉seamExceptions T hA) :
    ∃ i, ∃ Z : ZeroBase (T i).region,
      TileAbove (T i).region ∧ 0<Z.apex 1 ∧ pt x 0∈(T i).region := by
  obtain ⟨i,hi,q,hq,hq'⟩ := tile_touches_upper T hP hx.1 (by linarith [hx.2])
  have hNo : ¬TileCrosses (T i).region := by
    intro h
    exact hx.2.not_ge (crossing_seam_in_Icc (T i) (region_subset_from_cover T hP i) h hi).1
  have hUp := no_crossing_with_upper hNo ⟨q,hq,hq'⟩
  obtain ⟨Z,hZ⟩ := above_tile_has_zero_base (seamModel T hA i) hUp hi (seam_avoids_low hx' i)
  exact ⟨i,Z,hUp,hZ,hi⟩

theorem lower_base_at_exposed (T : Fin 5→OrientedTri)
    (hP : P=⋃ i,(T i).region)
    (hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5)
    {x : ℝ} (hx : x∈Ioo (3:ℝ) 5) (hx' : x∉seamExceptions T hA) :
    ∃ i, ∃ Z : ZeroBase (T i).region,
      TileBelow (T i).region ∧ Z.apex 1<0 ∧ pt x 0∈(T i).region := by
  obtain ⟨i,hi,q,hq,hq'⟩ := tile_touches_lower T hP (by linarith [hx.1]) hx.2
  have hNo : ¬TileCrosses (T i).region := by
    intro h
    exact hx.1.not_ge (crossing_seam_in_Icc (T i) (region_subset_from_cover T hP i) h hi).2
  have hLo := no_crossing_with_lower hNo ⟨q,hq,hq'⟩
  obtain ⟨Z,hZ⟩ := below_tile_has_zero_base (seamModel T hA i) hLo hi (seam_avoids_high hx' i)
  exact ⟨i,Z,hLo,hZ,hi⟩

theorem upper_bases_unique (T : Fin 5→OrientedTri) (hP : P=⋃ j,(T j).region)
    (hD : ∀ ⦃i j⦄, i≠j → Disjoint (interior (T i).region) (interior (T j).region))
    (hSeam : seamCrossingUnion T=Icc (2:ℝ) 3) {i j : Fin 5}
    (Zi : ZeroBase (T i).region) (Zj : ZeroBase (T j).region)
    (hI : TileAbove (T i).region) (hJ : TileAbove (T j).region)
    (hi : 0<Zi.apex 1) (hj : 0<Zj.apex 1) : i=j := by
  by_contra hn
  have hbI := upper_base_confined_to_tail T hP hD hSeam hI Zi
  have hbJ := upper_base_confined_to_tail T hP hD hSeam hJ Zj
  have hWᵢ := Zi.width_ge (region_subset_from_cover T hP i)
  have hWⱼ := Zj.width_ge (region_subset_from_cover T hP j)
  have hxI : (1:ℝ)∈Ioo Zi.left Zi.right := ⟨by linarith [hbI.2],by linarith [hbI.1]⟩
  have hxJ : (1:ℝ)∈Ioo Zj.left Zj.right := ⟨by linarith [hbJ.2],by linarith [hbJ.1]⟩
  obtain ⟨δi,hδi,hi⟩ := Zi.vertical_inside_upper hi hxI
  obtain ⟨δj,hδj,hj⟩ := Zj.vertical_inside_upper hj hxJ
  let y := min δi δj/2
  have hm : 0<min δi δj := lt_min_iff.mpr ⟨hδi,hδj⟩
  have hY : 0<y := half_pos hm
  have hy := half_lt_self hm
  exact Set.disjoint_left.mp (hD hn) (hi y hY (hy.trans_le (min_le_left _ _)))
    (hj y hY (hy.trans_le (min_le_right _ _)))

theorem lower_bases_unique (T : Fin 5→OrientedTri) (hP : P=⋃ j,(T j).region)
    (hD : ∀ ⦃i j⦄, i≠j → Disjoint (interior (T i).region) (interior (T j).region))
    (hSeam : seamCrossingUnion T=Icc (2:ℝ) 3) {i j : Fin 5}
    (Zi : ZeroBase (T i).region) (Zj : ZeroBase (T j).region)
    (hI : TileBelow (T i).region) (hJ : TileBelow (T j).region)
    (hi : Zi.apex 1<0) (hj : Zj.apex 1<0) : i=j := by
  by_contra hn
  have hbI := lower_base_confined_to_tail T hP hD hSeam hI Zi
  have hbJ := lower_base_confined_to_tail T hP hD hSeam hJ Zj
  have hWᵢ := Zi.width_ge (region_subset_from_cover T hP i)
  have hWⱼ := Zj.width_ge (region_subset_from_cover T hP j)
  have hxI : (4:ℝ)∈Ioo Zi.left Zi.right := ⟨by linarith [hbI.2],by linarith [hbI.1]⟩
  have hxJ : (4:ℝ)∈Ioo Zj.left Zj.right := ⟨by linarith [hbJ.2],by linarith [hbJ.1]⟩
  obtain ⟨δi,hδi,hi⟩ := Zi.vertical_inside_lower hi hxI
  obtain ⟨δj,hδj,hj⟩ := Zj.vertical_inside_lower hj hxJ
  let y := min δi δj/2
  have hm : 0<min δi δj := lt_min_iff.mpr ⟨hδi,hδj⟩
  have hY : 0<y := half_pos hm
  have hy := half_lt_self hm
  exact Set.disjoint_left.mp (hD hn) (hi y hY (hy.trans_le (min_le_left _ _)))
    (hj y hY (hy.trans_le (min_le_right _ _)))

theorem upper_full_tail_base (T : Fin 5→OrientedTri) (hP : P=⋃ j,(T j).region)
    (hD : ∀ ⦃i j⦄, i≠j → Disjoint (interior (T i).region) (interior (T j).region))
    (hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5)
    (hSeam : seamCrossingUnion T=Icc (2:ℝ) 3) :
    ∃ i, ∃ Z : ZeroBase (T i).region,
      TileAbove (T i).region ∧ 0<Z.apex 1 ∧ Z.left=0 ∧ Z.right=2 := by
  let E := seamExceptions T hA
  obtain ⟨x,hx,hX⟩ := (Ioo_infinite (show (0:ℝ)<2 by norm_num)).exists_notMem_finite E.finite_toSet
  obtain ⟨i,Z,hI,hZ,_⟩ := upper_base_at_exposed T hP hA hx hX
  have hBounds := upper_base_confined_to_tail T hP hD hSeam hI Z
  have hAll : Icc (0:ℝ) 2 ⊆ Icc Z.left Z.right := by
    apply closed_interval_from_generic isClosed_Icc (by norm_num) E
    intro y hy hY
    obtain ⟨j,Zj,hJ,hZj,hYj⟩ := upper_base_at_exposed T hP hA hy hY
    have hEq := upper_bases_unique T hP hD hSeam Z Zj hI hJ hZ hZj
    subst j
    exact (Z.seam_mem_iff y).mp hYj
  have h0 : (0:ℝ)∈Icc Z.left Z.right := hAll (by norm_num)
  have h2 : (2:ℝ)∈Icc Z.left Z.right := hAll (by norm_num)
  exact ⟨i,Z,hI,hZ,le_antisymm h0.1 hBounds.1,le_antisymm hBounds.2 h2.2⟩

theorem lower_full_tail_base (T : Fin 5→OrientedTri) (hP : P=⋃ j,(T j).region)
    (hD : ∀ ⦃i j⦄, i≠j → Disjoint (interior (T i).region) (interior (T j).region))
    (hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5)
    (hSeam : seamCrossingUnion T=Icc (2:ℝ) 3) :
    ∃ i, ∃ Z : ZeroBase (T i).region,
      TileBelow (T i).region ∧ Z.apex 1<0 ∧ Z.left=3 ∧ Z.right=5 := by
  let E := seamExceptions T hA
  obtain ⟨x,hx,hX⟩ := (Ioo_infinite (show (3:ℝ)<5 by norm_num)).exists_notMem_finite E.finite_toSet
  obtain ⟨i,Z,hI,hZ,_⟩ := lower_base_at_exposed T hP hA hx hX
  have hBounds := lower_base_confined_to_tail T hP hD hSeam hI Z
  have hAll : Icc (3:ℝ) 5 ⊆ Icc Z.left Z.right := by
    apply closed_interval_from_generic isClosed_Icc (by norm_num) E
    intro y hy hY
    obtain ⟨j,Zj,hJ,hZj,hYj⟩ := lower_base_at_exposed T hP hA hy hY
    have hEq := lower_bases_unique T hP hD hSeam Z Zj hI hJ hZ hZj
    subst j
    exact (Z.seam_mem_iff y).mp hYj
  have h3 : (3:ℝ)∈Icc Z.left Z.right := hAll (by norm_num)
  have h5 : (5:ℝ)∈Icc Z.left Z.right := hAll (by norm_num)
  exact ⟨i,Z,hI,hZ,le_antisymm h3.1 hBounds.1,le_antisymm hBounds.2 h5.2⟩

/-- The two exposed straight tails are bases of distinct tiles, each of
vertical span three fifths. Their horizontal apex positions do not matter. -/
theorem exact_two_seam_bases (T : Fin 5→OrientedTri) (hP : P=⋃ j,(T j).region)
    (hD : ∀ ⦃i j⦄, i≠j → Disjoint (interior (T i).region) (interior (T j).region))
    (hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5) :
    ∃ upper lower : Fin 5, upper≠lower ∧ ∃ α β : ℝ,
      (T upper).region = triangle A F (pt α (3/5)) ∧
      (T lower).region = triangle C D (pt β (-3/5)) := by
  have hSeam := seam_crossing_coverage T hP hD hA
  obtain ⟨i,Zi,hI,hi,hil,hir⟩ := upper_full_tail_base T hP hD hA hSeam
  obtain ⟨j,Zj,hJ,hj,hjl,hjr⟩ := lower_full_tail_base T hP hD hA hSeam
  have hN : i≠j := by
    intro h
    subst j
    exact hj.not_ge (hI _ Zj.apex_mem)
  have hiY := Zi.width_fixes_height (by rw [hil,hir] <;> norm_num)
  have hjY := Zj.width_fixes_height (by rw [hjl,hjr] <;> norm_num)
  rw [abs_of_pos hi] at hiY
  rw [abs_of_neg hj] at hjY
  have hiA : Zi.apex=pt (Zi.apex 0) (3/5) := pt_ext (by simp) (by simpa using hiY)
  have hjA : Zj.apex=pt (Zj.apex 0) (-3/5) := pt_ext (by simp) (by simp; linarith)
  have hRi := Zi.region
  have hRj := Zj.region
  rw [hil,hir,hiA] at hRi
  rw [hjl,hjr,hjA] at hRj
  exact ⟨i,j,hN,Zi.apex 0,Zj.apex 0,hRi.symm,hRj.symm⟩

/-- Preserve the actual cap base witnesses and the seam coverage in the
form used by the exact width/profile adapter. -/
theorem two_exposed_bases_with_seam (T : Fin 5→OrientedTri) (hP : P=⋃ j,(T j).region)
    (hD : ∀ ⦃i j⦄, i≠j → Disjoint (interior (T i).region) (interior (T j).region))
    (hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5) :
    seamCrossingUnion T=Icc (2:ℝ) 3 ∧
      ∃ upper lower : Fin 5, upper≠lower ∧
        ∃ ZU : ZeroBase (T upper).region, ∃ ZD : ZeroBase (T lower).region,
          ZU.right-ZU.left=2 ∧ ZD.right-ZD.left=2 ∧
          0<ZU.apex 1 ∧ ZD.apex 1<0 ∧
          TileAbove (T upper).region ∧ TileBelow (T lower).region := by
  have hSeam := seam_crossing_coverage T hP hD hA
  obtain ⟨u,ZU,hU,hu,ul,ur⟩ := upper_full_tail_base T hP hD hA hSeam
  obtain ⟨v,ZD,hV,hv,vl,vr⟩ := lower_full_tail_base T hP hD hA hSeam
  have hNe : u≠v := by
    intro hh
    subst v
    exact hv.not_ge (hU _ ZD.apex_mem)
  exact ⟨hSeam,u,v,hNe,ZU,ZD,by rw [ul,ur] <;> norm_num,
    by rw [vl,vr] <;> norm_num,hu,hv,hU,hV⟩

end Hex133777Geom

/- ScalarRemoval-v5.frozen.lean -/

namespace HexSlice

/-- A value jump plus a slope jump at a single height. The convention is
the left value at the knot; only strict one-sided values will be used. -/
structure Jet where
  atHeight : ℝ
  mass : ℝ
  bend : ℝ

noncomputable def Jet.eval (j : Jet) (t : ℝ) : ℝ :=
  if j.atHeight< t then j.mass+j.bend*(t-j.atHeight) else 0

noncomputable def eval (js : List Jet) (t : ℝ) : ℝ := (js.map fun j => j.eval t).sum

abbrev activeAt (right : Bool) (x : ℝ) (j : Jet) : Prop :=
  j.atHeight< x ∨ right= true ∧ j.atHeight= x

noncomputable def base (right : Bool) (x : ℝ) (js : List Jet) : ℝ :=
  (js.map fun j => if activeAt right x j then j.mass+j.bend*(x-j.atHeight) else 0).sum

noncomputable def slope (right : Bool) (x : ℝ) (js : List Jet) : ℝ :=
  (js.map fun j => if activeAt right x j then j.bend else 0).sum

noncomputable def valueJump (x : ℝ) (js : List Jet) : ℝ :=
  (js.map fun j => if j.atHeight= x then j.mass else 0).sum

noncomputable def slopeJump (x : ℝ) (js : List Jet) : ℝ :=
  (js.map fun j => if j.atHeight= x then j.bend else 0).sum

@[simp] theorem eval_append (js ks : List Jet) (t : ℝ) :
    eval (js++ks) t = eval js t + eval ks t := by
  simp [eval,List.sum_append]

@[simp] theorem valueJump_append (x : ℝ) (js ks : List Jet) :
    valueJump x (js++ks) = valueJump x js + valueJump x ks := by
  simp [valueJump,List.sum_append]

@[simp] theorem slopeJump_append (x : ℝ) (js ks : List Jet) :
    slopeJump x (js++ks) = slopeJump x js + slopeJump x ks := by
  simp [slopeJump,List.sum_append]

theorem base_left_eq_eval (x : ℝ) (js : List Jet) : base false x js = eval js x := by
  simp [base,eval,Jet.eval,activeAt]

theorem base_difference (x : ℝ) (js : List Jet) :
    base true x js - base false x js = valueJump x js := by
  induction js with
  | nil => simp [base,valueJump]
  | cons j js ih =>
    by_cases he : j.atHeight= x
    · simp [base,valueJump,activeAt,he] at ih ⊢
      linarith
    · by_cases hl : j.atHeight< x
      · simp [base,valueJump,activeAt,he,hl] at ih ⊢
        linarith
      · simp [base,valueJump,activeAt,he,hl] at ih ⊢
        linarith

theorem slope_difference (x : ℝ) (js : List Jet) :
    slope true x js - slope false x js = slopeJump x js := by
  induction js with
  | nil => simp [slope,slopeJump]
  | cons j js ih =>
    by_cases he : j.atHeight= x
    · simp [slope,slopeJump,activeAt,he] at ih ⊢
      linarith
    · by_cases hl : j.atHeight< x
      · simp [slope,slopeJump,activeAt,he,hl] at ih ⊢
        linarith
      · simp [slope,slopeJump,activeAt,he,hl] at ih ⊢
        linarith

noncomputable def radius (x : ℝ) : List ℝ → ℝ
  | [] => 1
  | y::ys => min (if y= x then 1 else |y-x|) (radius x ys)

theorem radius_spec (x : ℝ) (ys : List ℝ) :
    0< radius x ys ∧ ∀ y∈ys, y ≠ x → radius x ys ≤ |y-x| := by
  induction ys with
  | nil => simp [radius]
  | cons y ys ih =>
    have hp : 0<(if y= x then 1 else |y-x|) := by
      split
      · norm_num
      · rename_i he
        exact abs_pos.mpr (sub_ne_zero.mpr he)
    refine ⟨lt_min hp ih.1,?_⟩
    intro z hz hne
    rcases List.mem_cons.mp hz with hz|hz
    · subst z
      change min (if y= x then 1 else |y-x|) (radius x ys) ≤ |y-x|
      rw [if_neg hne]
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih.2 z hz hne)

theorem avoids_near {x d : ℝ} {ys : List ℝ} (hd : d ≠0) (hr : |d|< radius x ys) :
    x+d∉ys := by
  intro hm
  have hne : x+d ≠ x := by intro h; exact hd (by linarith)
  have hh := (radius_spec x ys).2 (x+d) hm hne
  rw [show x+d-x= d by ring] at hh
  exact (not_lt_of_ge hh) hr

/-- A one-sided affine expansion from the finite breakpoint list. -/
theorem eval_near {x d : ℝ} {js : List Jet} (_hd : d ≠0)
    (hNear : ∀ j∈js, j.atHeight ≠ x → |d|< |j.atHeight-x|) :
    eval js (x+d) =
      base (decide (0< d)) x js + slope (decide (0< d)) x js * d := by
  induction js with
  | nil => simp [eval,base,slope]
  | cons j js ih =>
    have hh := ih (fun k hk hn => hNear k (List.mem_cons_of_mem _ hk) hn)
    have hl : j.atHeight< x+d ↔ activeAt (decide (0< d)) x j := by
      unfold activeAt
      simp only [decide_eq_true_eq]
      by_cases he : j.atHeight= x
      · rw [he]
        constructor <;> intro h
        · exact Or.inr ⟨by linarith,rfl⟩
        · rcases h with h|h <;> linarith
      · have hc := hNear j List.mem_cons_self he
        have hdle := le_abs_self d
        have hdneg := neg_le_abs d
        by_cases ht : j.atHeight< x
        · rw [abs_of_neg (sub_neg.mpr ht)] at hc
          exact ⟨fun _ => Or.inl ht,fun _ => by linarith⟩
        · have ht' : x< j.atHeight := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm he)
          rw [abs_of_pos (sub_pos.mpr ht')] at hc
          constructor
          · intro he'
            linarith
          · rintro (hu|⟨_,hu⟩)
            · exact False.elim (ht hu)
            · exact False.elim (he hu)
    have hE : j.eval (x+d) =
      (if activeAt (decide (0< d)) x j then j.mass+j.bend*(x-j.atHeight) else 0) +
      (if activeAt (decide (0< d)) x j then j.bend else 0)*d := by
      simp only [Jet.eval,hl]
      split <;> ring
    simp only [eval,base,slope,List.map_cons,List.sum_cons] at hh ⊢
    rw [hE,hh]
    ring

theorem eval_near_radius {x d : ℝ} {js : List Jet} {ys : List ℝ} (hd : d ≠0)
    (hr : |d|< radius x ys) (hM : ∀ j∈js, j.atHeight∈ys) :
    eval js (x+d) = base (decide (0< d)) x js + slope (decide (0< d)) x js*d :=
  eval_near hd (fun j hj he => hr.trans_le ((radius_spec x ys).2 _ (hM j hj) he))

/-- Equality away from finitely many levels determines both one-sided
affine germs, hence the exact value and slope jumps at every level. -/
theorem jumps_equal_of_generic_eq (js ks : List Jet) (E : List ℝ)
    (h : ∀ t, t∉E → eval js t= eval ks t) (x : ℝ) :
    valueJump x js= valueJump x ks ∧ slopeJump x js= slopeJump x ks := by
  let ys := (js.map Jet.atHeight)++(ks.map Jet.atHeight)++E
  let r := radius x ys
  have hr : 0< r := (radius_spec x ys).1
  have h1 (d : ℝ) (hd : d ≠0) (hD : |d|< r) :
      base (decide (0< d)) x js + slope (decide (0< d)) x js*d =
      base (decide (0< d)) x ks + slope (decide (0< d)) x ks*d := by
    rw [←eval_near_radius hd hD (js:= js) (fun j hj => by simp [ys,List.mem_map_of_mem hj]),
        ←eval_near_radius hd hD (js:= ks) (fun j hj => by simp [ys,List.mem_map_of_mem hj])]
    apply h
    intro he
    exact avoids_near hd hD (by simp [ys,he])
  have hP₁ := h1 (r/4) (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
  have hP₂ := h1 (r/2) (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
  have hN₁ := h1 (-r/4) (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  have hN₂ := h1 (-r/2) (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  simp only [decide_eq_true (show 0< r/4 by positivity),decide_eq_true (show 0< r/2 by positivity)] at hP₁ hP₂
  simp only [decide_eq_false (show ¬0< -r/4 by linarith),decide_eq_false (show ¬0< -r/2 by linarith)] at hN₁ hN₂
  have hS₁ : slope true x js= slope true x ks := by
    have hp : (slope true x js-slope true x ks)*r=0 := by linear_combination 4*(hP₂-hP₁)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hr.ne')
  have hS₂ : slope false x js= slope false x ks := by
    have hp : (slope false x js-slope false x ks)*r=0 := by linear_combination 4*(hN₁-hN₂)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hr.ne')
  rw [hS₁] at hP₁
  rw [hS₂] at hN₁
  have hB₁ : base true x js= base true x ks := by linarith
  have hB₂ : base false x js= base false x ks := by linarith
  constructor
  · rw [←base_difference,←base_difference,hB₁,hB₂]
  · rw [←slope_difference,←slope_difference,hS₁,hS₂]

/-- A generic pointwise inequality extends to both one-sided values. -/
theorem base_le_of_generic_le (js ks : List Jet) (E : List ℝ)
    (h : ∀ t, t∉E → eval js t ≤ eval ks t) (x : ℝ) (right : Bool) :
    base right x js ≤ base right x ks := by
  let ys := (js.map Jet.atHeight)++(ks.map Jet.atHeight)++E
  let r := radius x ys
  have hr : 0< r := (radius_spec x ys).1
  by_contra hn
  have he : 0< base right x js-base right x ks := by linarith
  let A := slope right x js-slope right x ks
  let d₀ := min (r/2) ((base right x js-base right x ks)/(2*(|A|+1)))
  have hd₀ : 0< d₀ := lt_min (by positivity) (div_pos he (by positivity))
  have h₀r : d₀< r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let d := if right then d₀ else -d₀
  have hDa : |d|= d₀ := by cases right <;> simp [d,abs_of_pos hd₀]
  have hD : d ≠0 := by intro hh; rw [hh,abs_zero] at hDa; linarith
  have hDr : |d|< r := hDa.symm ▸ h₀r
  have hSign : decide (0< d)= right := by cases right <;> simp [d,hd₀,hd₀.le]
  have hJ := eval_near_radius hD hDr (js:= js) (fun j hj => by simp [ys,List.mem_map_of_mem hj])
  have hK := eval_near_radius hD hDr (js:= ks) (fun j hj => by simp [ys,List.mem_map_of_mem hj])
  have hh := h (x+d) (fun hm => avoids_near hD hDr (by simp [ys,hm]))
  rw [hJ,hK,hSign] at hh
  have hh' : -(A*d) ≤ |A*d| := neg_le_abs _
  rw [abs_mul,hDa] at hh'
  have hb : d₀ ≤(base right x js-base right x ks)/(2*(|A|+1)) := min_le_right _ _
  have hm := (le_div_iff₀ (show 0<2*(|A|+1) by positivity)).mp hb
  dsimp [A] at hh' hm
  have hP : 0 ≤ d₀*|slope right x js-slope right x ks| := mul_nonneg hd₀.le (abs_nonneg _)
  nlinarith

end HexSlice

namespace HexSlice

/-- The three sorted heights of a nondegenerate area-3/5 triangle; equal
adjacent heights are allowed pending the width-jump argument. -/
structure Shape where
  a : ℝ
  b : ℝ
  c : ℝ
  hab : a ≤ b
  hbc : b ≤ c
  hac : a< c
  lower : -1 ≤ a
  upper : c ≤1

noncomputable def peak (s : Shape) : ℝ := (6/5)/(s.c-s.a)

noncomputable def upRate (s : Shape) : ℝ := peak s/(s.b-s.a)
noncomputable def downRate (s : Shape) : ℝ := peak s/(s.c-s.b)

noncomputable def width (s : Shape) (t : ℝ) : ℝ :=
  if t ≤ s.a then 0 else if t< s.b then upRate s*(t-s.a)
  else if t< s.c then downRate s*(s.c-t) else 0

noncomputable def tent (s : Shape) : List Jet :=
  if s.a= s.b then
    [⟨s.a,peak s,-downRate s⟩,⟨s.c,0,downRate s⟩]
  else if s.b= s.c then
    [⟨s.a,0,upRate s⟩,⟨s.c,-peak s,-upRate s⟩]
  else
    [⟨s.a,0,upRate s⟩,⟨s.b,0,-upRate s-downRate s⟩,⟨s.c,0,downRate s⟩]

theorem peak_pos (s : Shape) : 0< peak s := div_pos (by norm_num) (sub_pos.mpr s.hac)

theorem upRate_pos {s : Shape} (h : s.a< s.b) : 0< upRate s :=
  div_pos (peak_pos s) (sub_pos.mpr h)

theorem downRate_pos {s : Shape} (h : s.b< s.c) : 0< downRate s :=
  div_pos (peak_pos s) (sub_pos.mpr h)

theorem upRate_times {s : Shape} (h : s.a< s.b) : upRate s*(s.b-s.a)= peak s := by
  unfold upRate
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')

theorem downRate_times {s : Shape} (h : s.b< s.c) : downRate s*(s.c-s.b)= peak s := by
  unfold downRate
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')

theorem width_nonneg (s : Shape) (t : ℝ) : 0 ≤ width s t := by
  unfold width
  split
  · exact le_rfl
  · rename_i ha
    split
    · rename_i hb
      exact mul_nonneg (upRate_pos (lt_trans (lt_of_not_ge ha) hb)).le
        (sub_nonneg.mpr (lt_of_not_ge ha).le)
    · split
      · rename_i hc
        exact mul_nonneg (downRate_pos (lt_of_le_of_lt (le_of_not_gt ‹¬t< s.b›) hc)).le
          (sub_nonneg.mpr hc.le)
      · exact le_rfl

theorem eval_tent (s : Shape) (t : ℝ) (ht : t ≠ s.c) : eval (tent s) t = width s t := by
  rcases eq_or_lt_of_le s.hab with hab|hab
  · have hbc : s.b< s.c := hab ▸ s.hac
    have he : downRate s*(s.c-s.a)= peak s := by rw [hab]; exact downRate_times hbc
    rw [tent,if_pos hab]
    by_cases ha : t ≤ s.a
    · have hc : ¬s.c< t := by linarith [s.hac]
      simp [eval,Jet.eval,width,ha,not_lt.mpr ha,hc]
    · have ha' : s.a< t := lt_of_not_ge ha
      have hb : ¬t< s.b := by linarith
      rcases lt_trichotomy t s.c with hc|hc|hc
      · simp [eval,Jet.eval,width,ha,ha',hb,hc,not_lt.mpr hc.le]
        nlinarith [he]
      · exact False.elim (ht hc)
      · simp [eval,Jet.eval,width,ha,ha',hb,hc,not_lt.mpr hc.le]
        nlinarith [he]
  · rcases eq_or_lt_of_le s.hbc with hbc|hbc
    · have he : upRate s*(s.c-s.a)= peak s := by rw [←hbc]; exact upRate_times hab
      rw [tent,if_neg hab.ne,if_pos hbc]
      by_cases ha : t ≤ s.a
      · have hc : ¬s.c< t := by linarith [s.hac]
        simp [eval,Jet.eval,width,ha,not_lt.mpr ha,hc]
      · have ha' : s.a< t := lt_of_not_ge ha
        rcases lt_trichotomy t s.c with hc|hc|hc
        · have hb : t< s.b := by linarith
          simp [eval,Jet.eval,width,ha,ha',hb,not_lt.mpr hc.le]
        · exact False.elim (ht hc)
        · have hb : ¬t< s.b := by linarith
          simp [eval,Jet.eval,width,ha,ha',hb,hc,not_lt.mpr hc.le]
          nlinarith [he]
    · have hp := upRate_times hab
      have hn := downRate_times hbc
      by_cases ha : t ≤ s.a
      · have hb : ¬s.b< t := by linarith
        have hc : ¬s.c< t := by linarith
        simp [tent,hab.ne,hbc.ne,eval,Jet.eval,width,ha,not_lt.mpr ha,hb,hc]
      · have ha' := lt_of_not_ge ha
        rcases lt_trichotomy t s.b with hb|hb|hb
        · have hc : ¬s.c< t := by linarith
          simp [tent,hab.ne,hbc.ne,eval,Jet.eval,width,ha,ha',hb,not_lt.mpr hb.le,hc]
        · subst t
          simp [tent,hab.ne,hbc.ne,eval,Jet.eval,width,hab,not_le.mpr hab,hbc,not_lt.mpr hbc.le]
          linarith
        · rcases lt_trichotomy t s.c with hc|hc|hc
          · simp [tent,hab.ne,hbc.ne,eval,Jet.eval,width,ha,ha',hb,not_lt.mpr hb.le,hc,not_lt.mpr hc.le]
            nlinarith
          · subst t
            simp [tent,hab.ne,hbc.ne,eval,Jet.eval,width,s.hac,not_le.mpr s.hac,hbc,not_lt.mpr hbc.le]
            nlinarith
          · simp [tent,hab.ne,hbc.ne,eval,Jet.eval,width,ha,ha',hb,not_lt.mpr hb.le,hc,not_lt.mpr hc.le]
            nlinarith

theorem tent_value_jump (s : Shape) (t : ℝ) :
    valueJump t (tent s) =
      (if s.a= t ∧ s.a= s.b then peak s else 0) -
      (if s.c= t ∧ s.b= s.c then peak s else 0) := by
  by_cases hab : s.a= s.b
  · have hbc : s.b ≠ s.c := fun h => s.hac.ne (hab.trans h)
    simp [tent,hab,hbc,valueJump]
  · by_cases hbc : s.b= s.c
    · rw [tent,if_neg hab,if_pos hbc,if_neg (fun bad : s.a= t ∧ s.a= s.b => hab bad.2)]
      by_cases hz : s.c= t <;> simp [valueJump,hbc,hz]
    · simp [tent,hab,hbc,valueJump]

theorem strict_tent_slope {s : Shape} (ha : s.a< s.b) (hb : s.b< s.c) (t : ℝ) :
    slopeJump t (tent s) =
      (if s.a= t then upRate s else 0) -
      (if s.b= t then upRate s+downRate s else 0) +
      (if s.c= t then downRate s else 0) := by
  rw [tent,if_neg ha.ne,if_neg hb.ne]
  by_cases h₁ : s.a= t <;> by_cases h₂ : s.b= t <;> by_cases h₃ : s.c= t <;>
    simp [slopeJump,h₁,h₂,h₃] <;> ring

theorem peak_is_germ (s : Shape) :
    (if s.a= s.b then base true s.b (tent s) else base false s.b (tent s))= peak s := by
  rcases eq_or_lt_of_le s.hab with ha|ha
  · have hc : s.b< s.c := ha ▸ s.hac
    simp [tent,ha,base,activeAt,hc.ne',not_lt.mpr hc.le]
  · by_cases hc : s.b= s.c
    · rw [if_neg ha.ne,tent,if_neg ha.ne,if_pos hc]
      simp [base,activeAt,ha,not_lt.mpr s.hbc,upRate_times ha]
    · have hb : s.b< s.c := lt_of_le_of_ne s.hbc hc
      simp [tent,ha.ne,hc,base,activeAt,ha,not_lt.mpr hb.le,upRate_times ha]

end HexSlice

open scoped BigOperators

namespace HexSlice

noncomputable def profile (t : ℝ) : ℝ :=
  max 0 (min (1+|t|/3) (3*(1-|t|)))

noncomputable def profileJets : List Jet :=
  [⟨-1,0,3⟩, ⟨-3/5,0,-10/3⟩, ⟨0,0,2/3⟩, ⟨3/5,0,-10/3⟩, ⟨1,0,3⟩]

theorem eval_profile (t : ℝ) : eval profileJets t= profile t := by
  by_cases ht : t ≤0
  · rw [profile,abs_of_nonpos ht,sub_neg_eq_add]
    by_cases h₁ : t ≤ -1
    · rw [min_eq_right (show 3*(1+t) ≤1+ -t/3 by linarith),
        max_eq_left (show 3*(1+t) ≤0 by linarith)]
      simp [profileJets,eval,Jet.eval,not_lt.mpr h₁,not_lt.mpr ht,
        show ¬(-3/5:ℝ)< t by linarith,show ¬(3/5:ℝ)< t by linarith,show ¬(1:ℝ)< t by linarith]
    · have hl : (-1:ℝ)< t := lt_of_not_ge h₁
      by_cases h₂ : t ≤ -3/5
      · rw [min_eq_right (show 3*(1+t) ≤1+ -t/3 by linarith),
          max_eq_right (show 0 ≤3*(1+t) by linarith)]
        simp [profileJets,eval,Jet.eval,hl,not_lt.mpr h₂,not_lt.mpr ht,
          show ¬(3/5:ℝ)< t by linarith,show ¬(1:ℝ)< t by linarith]
        ring
      · have hp : (-3/5:ℝ)< t := lt_of_not_ge h₂
        rw [min_eq_left (show 1+ -t/3 ≤3*(1+t) by linarith),
          max_eq_right (show 0 ≤1+ -t/3 by linarith)]
        simp [profileJets,eval,Jet.eval,hl,hp,not_lt.mpr ht,
          show ¬(3/5:ℝ)< t by linarith,show ¬(1:ℝ)< t by linarith]
        ring
  · have hp : 0< t := lt_of_not_ge ht
    rw [profile,abs_of_pos hp]
    have hm1 : (-1:ℝ)< t := by linarith
    have hm3 : (-3/5:ℝ)< t := by linarith
    by_cases h₃ : t ≤3/5
    · simp [profileJets,eval,Jet.eval,hm1,hm3,hp,not_lt.mpr h₃,
        min_eq_left (by linarith : 1+t/3 ≤3*(1-t)),
        max_eq_right (by linarith : 0 ≤1+t/3),
        show ¬(1:ℝ)< t by linarith]
      ring
    · have hP : (3/5:ℝ)< t := lt_of_not_ge h₃
      by_cases h₄ : t ≤1
      · simp [profileJets,eval,Jet.eval,hm1,hm3,hp,hP,not_lt.mpr h₄,
          min_eq_right (by linarith : 3*(1-t) ≤1+t/3),
          max_eq_right (by linarith : 0 ≤3*(1-t))]
        ring
      · have hQ : (1:ℝ)< t := lt_of_not_ge h₄
        simp [profileJets,eval,Jet.eval,hm1,hm3,hp,hP,hQ,
          min_eq_right (by linarith : 3*(1-t) ≤1+t/3),
          max_eq_left (by linarith : 3*(1-t) ≤0)]
        ring

@[simp] theorem profile_reflection (t : ℝ) : profile (-t)= profile t := by simp [profile]

theorem profile_bound (t : ℝ) : profile t ≤6/5 := by
  apply max_le (by norm_num)
  by_cases h : |t|≤3/5
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem profile_peak_location {t : ℝ} (h : 6/5 ≤ profile t) : t=3/5 ∨ t= -3/5 := by
  have h' : (6/5:ℝ) ≤ min (1+|t|/3) (3*(1-|t|)) :=
    (le_max_iff.mp h).resolve_left (by norm_num)
  have hL := h'.trans (min_le_left (1+|t|/3) (3*(1-|t|)))
  have hR := h'.trans (min_le_right (1+|t|/3) (3*(1-|t|)))
  by_cases hneg : t<0
  · right
    rw [abs_of_neg hneg] at hL hR
    linarith
  · left
    rw [abs_of_nonneg (le_of_not_gt hneg)] at hL hR
    linarith

theorem profile_base (r : Bool) (t : ℝ) : base r t profileJets= profile t := by
  have hzero : valueJump t profileJets=0 := by simp [profileJets,valueJump]
  cases r
  · rw [base_left_eq_eval,eval_profile]
  · have he : base true t profileJets= base false t profileJets :=
        sub_eq_zero.mp ((base_difference _ _).trans hzero)
    rw [he,base_left_eq_eval,eval_profile]

noncomputable def profileBend (x : ℝ) : ℝ :=
  (if x= -1 then 3 else 0) - (if x= -3/5 then 10/3 else 0) +
  (if x=0 then 2/3 else 0) - (if x=3/5 then 10/3 else 0) +
  (if x=1 then 3 else 0)

theorem profile_slope_jump (x : ℝ) : slopeJump x profileJets= profileBend x := by
  unfold slopeJump profileJets profileBend
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [eq_comm]
  split <;> split <;> split <;> split <;> split <;> ring

def Generic (S : Fin 3→Shape) : Prop :=
  ∀ t : ℝ, t ≠0 → (∀ i, t ≠(S i).a ∧ t ≠(S i).b ∧ t ≠(S i).c) →
    (∑ i, width (S i) t)= profile t

noncomputable def allTentJets (S : Fin 3→Shape) : List Jet :=
  tent (S 0)++tent (S 1)++tent (S 2)

def exceptions (S : Fin 3→Shape) : List ℝ :=
  [0,(S 0).a,(S 0).b,(S 0).c,(S 1).a,(S 1).b,(S 1).c,(S 2).a,(S 2).b,(S 2).c]

theorem not_exceptions {S : Fin 3→Shape} {t : ℝ} (ht : t∉exceptions S) :
    t ≠0 ∧ ∀ i, t ≠(S i).a ∧ t ≠(S i).b ∧ t ≠(S i).c := by
  have h0 : t ≠0 := fun he => ht (by simp [exceptions,he])
  refine ⟨h0,?_⟩
  intro i
  fin_cases i <;> exact ⟨fun he => ht (by simp [exceptions,he]),
    fun he => ht (by simp [exceptions,he]),fun he => ht (by simp [exceptions,he])⟩

theorem eval_all_tents {S : Fin 3→Shape} (h : Generic S) {t : ℝ} (ht : t∉exceptions S) :
    eval (allTentJets S) t= eval profileJets t := by
  obtain ⟨h0,hs⟩ := not_exceptions ht
  rw [allTentJets,eval_append,eval_append,eval_tent _ _ (hs 0).2.2,
    eval_tent _ _ (hs 1).2.2,eval_tent _ _ (hs 2).2.2,eval_profile]
  have he := h t h0 hs
  simpa only [Fin.sum_univ_three,add_assoc] using he

theorem value_jumps_zero {S : Fin 3→Shape} (h : Generic S) (t : ℝ) :
    ∑ i, valueJump t (tent (S i)) = 0 := by
  have e := (jumps_equal_of_generic_eq (allTentJets S) profileJets (exceptions S)
    (fun _ ht => eval_all_tents h ht) t).1
  simpa [allTentJets,profileJets,valueJump,Fin.sum_univ_three,List.map_append,List.sum_append,add_assoc] using e

theorem slope_jumps_eq {S : Fin 3→Shape} (h : Generic S) (t : ℝ) :
    ∑ i, slopeJump t (tent (S i)) = profileBend t := by
  have e := (jumps_equal_of_generic_eq (allTentJets S) profileJets (exceptions S)
    (fun _ ht => eval_all_tents h ht) t).2
  rw [profile_slope_jump] at e
  simpa only [allTentJets,slopeJump_append,Fin.sum_univ_three,add_assoc] using e

theorem peak_le_profile {S : Fin 3→Shape} (h : Generic S) (i : Fin 3) :
    peak (S i) ≤ profile (S i).b := by
  have he (t : ℝ) (ht : t∉exceptions S) : eval (tent (S i)) t ≤ eval profileJets t := by
    obtain ⟨h0,hs⟩ := not_exceptions ht
    rw [eval_tent _ _ (hs i).2.2,eval_profile,←h t h0 hs]
    exact Finset.single_le_sum (fun j _ => width_nonneg (S j) t) (Finset.mem_univ i)
  let r := decide ((S i).a=(S i).b)
  have hB := base_le_of_generic_le (tent (S i)) profileJets (exceptions S) he (S i).b r
  rw [profile_base] at hB
  by_cases hab : (S i).a=(S i).b
  · have hPk := peak_is_germ (S i)
    simp only [hab,if_true] at hPk
    simpa [r,hab,hPk] using hB
  · have hPk := peak_is_germ (S i)
    simp only [hab,if_false] at hPk
    simpa [r,hab,hPk] using hB

theorem unit_span {S : Fin 3→Shape} (h : Generic S) (i : Fin 3) :
    1 ≤(S i).c-(S i).a := by
  have hp := (peak_le_profile h i).trans (profile_bound _)
  unfold peak at hp
  have hq := (div_le_iff₀ (sub_pos.mpr (S i).hac)).mp hp
  linarith

end HexSlice

open scoped BigOperators

namespace HexSlice

theorem sum_has_positive {v : Fin 3→ℝ} (h : 0<∑ i,v i) : ∃ i,0< v i := by
  by_contra! hn
  exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => hn i)) h

theorem sum_has_negative {v : Fin 3→ℝ} (h : (∑ i,v i)<0) : ∃ i,v i<0 := by
  by_contra! hn
  exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => hn i)) h

theorem no_horizontal_bottom {S : Fin 3→Shape} (h : Generic S) (i : Fin 3) :
    (S i).a ≠ (S i).b := by
  intro he
  let x := (S i).a
  let v : Fin 3→ℝ := fun j => valueJump x (tent (S j))
  have hZ : ∑ j,v j=0 := value_jumps_zero h x
  have hc : (S i).c ≠ x := (S i).hac.ne'
  have hi : v i= peak (S i) := by
    dsimp only [v]
    rw [tent_value_jump,if_pos ⟨rfl,he⟩,if_neg (fun bad => hc bad.1),sub_zero]
  have hPos : 0< v i := hi.symm ▸ peak_pos _
  have hOther : ∃ j,v j<0 := by
    by_contra! hm
    have hh : v i ≤∑ j,v j := Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ i)
    rw [hZ] at hh
    exact (not_le_of_gt hPos) hh
  obtain ⟨j,hj⟩ := hOther
  have hjTop : (S j).c= x ∧ (S j).b=(S j).c := by
    by_contra hn
    dsimp only [v] at hj
    rw [tent_value_jump,if_neg hn,sub_zero] at hj
    split at hj
    · exact (not_lt_of_ge (peak_pos _).le) hj
    · exact (lt_irrefl _ hj)
  have hSpanI := unit_span h i
  have hSpanJ := unit_span h j
  have hX : x=0 := by
    have hiU := (S i).upper
    have hjL := (S j).lower
    dsimp only [x] at hjTop ⊢
    linarith [hjTop.1]
  have hB : (S i).b=0 := he.symm.trans hX
  have hC : (S i).c=1 := by linarith [(S i).upper,show (S i).a=0 from hX]
  have hp := peak_le_profile h i
  norm_num [peak,profile,show (S i).a=0 from hX,hB,hC] at hp

theorem no_horizontal_top {S : Fin 3→Shape} (h : Generic S) (i : Fin 3) :
    (S i).b ≠ (S i).c := by
  intro hh
  let x := (S i).c
  let v : Fin 3→ℝ := fun j => valueJump x (tent (S j))
  have hZ : ∑ j,v j=0 := value_jumps_zero h x
  have hV : ∀ j,v j ≤0 := by
    intro j
    dsimp only [v]
    rw [tent_value_jump,if_neg (fun hbad => no_horizontal_bottom h j hbad.2),zero_sub]
    split
    · exact neg_nonpos.mpr (peak_pos _).le
    · exact neg_nonpos.mpr le_rfl
  have hV' : v i= -peak (S i) := by
    simp [v,x,tent_value_jump,hh,(S i).hac.ne]
  have hn : -(v i) ≤∑ j,-(v j) :=
    Finset.single_le_sum (fun j _ => neg_nonneg.mpr (hV j)) (Finset.mem_univ i)
  rw [Finset.sum_neg_distrib,hZ,neg_zero,hV'] at hn
  linarith [peak_pos (S i)]

theorem strict_a {S : Fin 3→Shape} (h : Generic S) (i : Fin 3) :
    (S i).a < (S i).b := lt_of_le_of_ne (S i).hab (no_horizontal_bottom h i)

theorem strict_c {S : Fin 3→Shape} (h : Generic S) (i : Fin 3) :
    (S i).b < (S i).c := lt_of_le_of_ne (S i).hbc (no_horizontal_top h i)

def reflect (s : Shape) : Shape :=
  ⟨-s.c,-s.b,-s.a,neg_le_neg s.hbc,neg_le_neg s.hab,neg_lt_neg s.hac,by linarith [s.upper],
    by linarith [s.lower]⟩

@[simp] theorem peak_reflect (s : Shape) : peak (reflect s)= peak s := by
  unfold peak reflect
  dsimp
  rw [show -s.a - -s.c = s.c-s.a by ring]

@[simp] theorem up_reflect (s : Shape) : upRate (reflect s)= downRate s := by
  unfold upRate downRate
  rw [peak_reflect]
  change peak s / (-s.b - -s.c)=_
  rw [show -s.b - -s.c= s.c-s.b by ring]

@[simp] theorem down_reflect (s : Shape) : downRate (reflect s)= upRate s := by
  unfold upRate downRate
  rw [peak_reflect]
  change peak s / (-s.a - -s.b)=_
  rw [show -s.a - -s.b= s.b-s.a by ring]

theorem width_reflect {s : Shape} {t : ℝ}
    (_ha : t ≠ -s.a) (hb : t ≠ -s.b) (hc : t ≠ -s.c) :
    width (reflect s) t= width s (-t) := by
  unfold width
  simp only [up_reflect,down_reflect]
  change (if t ≤ -s.c then 0 else if t< -s.b then downRate s*(t- -s.c)
    else if t< -s.a then upRate s*(-s.a-t) else 0) = _
  by_cases hC : t ≤ -s.c
  · have hC' : t< -s.c := lt_of_le_of_ne hC hc
    have hA' : ¬-t ≤ s.a := by linarith [s.hac]
    have hB' : ¬-t< s.b := by linarith [s.hbc]
    have hD' : ¬-t< s.c := by linarith
    simp [hC,hA',hB',hD']
  · by_cases hB : t< -s.b
    · have hA' : ¬-t ≤ s.a := by linarith [s.hab]
      have hB' : ¬-t< s.b := by linarith
      have hD' : -t< s.c := by linarith
      simp only [if_neg hC,if_pos hB,if_neg hA',if_neg hB',if_pos hD']
      ring
    · have hB' : -t< s.b := by
        have hb' := lt_of_le_of_ne (le_of_not_gt hB) (Ne.symm hb)
        linarith
      by_cases hA : t< -s.a
      · have hA' : ¬-t ≤ s.a := by linarith
        simp only [if_neg hC,if_neg hB,if_pos hA,if_neg hA',if_pos hB']
        ring
      · have hA' : -t ≤ s.a := by linarith
        simp [hC,hB,hA,hA']

theorem generic_reflect {S : Fin 3→Shape} (h : Generic S) :
    Generic (fun i => reflect (S i)) := by
  intro t ht hs
  have h₀ : -t ≠0 := neg_ne_zero.mpr ht
  have hOther (i : Fin 3) :
      -t ≠(S i).a ∧ -t ≠(S i).b ∧ -t ≠(S i).c := by
    have hI := hs i
    change t ≠ -(S i).c ∧ t ≠ -(S i).b ∧ t ≠ -(S i).a at hI
    exact ⟨fun he => hI.2.2 (by linarith),fun he => hI.2.1 (by linarith),fun he => hI.1 (by linarith)⟩
  calc
    (∑ i, width (reflect (S i)) t) = ∑ i, width (S i) (-t) := by
      apply Finset.sum_congr rfl
      intro i _
      exact width_reflect (hs i).2.2 (hs i).2.1 (hs i).1
    _ = profile (-t) := h (-t) h₀ hOther
    _ = profile t := profile_reflection t

end HexSlice

namespace Hex133777DirectSlice

/-- In the original checked coordinates, the section at height 3/5 is
    [6/5,12/5], the section at height -3/5 is [2,16/5], and the seam is [2,3].
    If the crossing tile's non-seam side met the seam at an endpoint, its
    midpoint abscissa would be 2 or 3. No pair of slice endpoints does this. -/
theorem endpoint_midpoint_impossible (xt xb : ℝ)
    (ht : xt = 6 / 5 ∨ xt = 12 / 5)
    (hb : xb = 2 ∨ xb = 16 / 5) :
    (xt + xb) / 2 ≠ 2 ∧ (xt + xb) / 2 ≠ 3 := by
  rcases ht with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- The right-side width slope of a tent whose middle and upper vertex heights
    are b,c is det / ((c-a)*(c-b)), the positive magnitude. Two such
    tents with upper height 3/5, midpoints -3/5 and 0, and lower vertices
    not below -1 have slope magnitude at least 15/8. This exceeds 5/3,
    the magnitude of the residual polygon width. -/
theorem two_right_tents_too_steep (s₁ s₂ : ℝ)
    (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hb₁ : s₁ ≤ 8 / 5) (hb₂ : s₂ ≤ 8 / 5) :
    (6 / 5 : ℝ) / (s₁ * (6 / 5)) + (6 / 5 : ℝ) / (s₂ * (3 / 5)) > 5 / 3 := by
  have hden₁ : 0 < s₁ * (6 / 5 : ℝ) := mul_pos h₁ (by norm_num)
  have hden₂ : 0 < s₂ * (3 / 5 : ℝ) := mul_pos h₂ (by norm_num)
  have hmul₁ : (5 / 8 : ℝ) * (s₁ * (6 / 5)) ≤ 6 / 5 := by linarith
  have hmul₂ : (5 / 4 : ℝ) * (s₂ * (3 / 5)) ≤ 6 / 5 := by linarith
  have hlo₁ := (le_div_iff₀ hden₁).2 hmul₁
  have hlo₂ := (le_div_iff₀ hden₂).2 hmul₂
  linarith

end Hex133777DirectSlice

open scoped BigOperators

namespace HexSlice

def heights (s : Shape) (a b c : ℝ) : Prop := s.a= a ∧ s.b= b ∧ s.c= c

noncomputable def bendAt (s : Shape) (x : ℝ) : ℝ := slopeJump x (tent s)

theorem bend_nonneg_off_peak {s : Shape} (ha : s.a< s.b) (hc : s.b< s.c)
    {x : ℝ} (hb : s.b ≠ x) : 0 ≤ bendAt s x := by
  unfold bendAt
  rw [strict_tent_slope ha hc,if_neg hb,sub_zero]
  have hU := (upRate_pos ha).le
  have hD := (downRate_pos hc).le
  split <;> split <;> linarith

theorem bend_nonpos_off_ends {s : Shape} (ha : s.a< s.b) (hc : s.b< s.c)
    {x : ℝ} (hl : s.a ≠ x) (hr : s.c ≠ x) : bendAt s x ≤0 := by
  unfold bendAt
  rw [strict_tent_slope ha hc,if_neg hl,if_neg hr]
  have hU := upRate_pos ha
  have hD := downRate_pos hc
  split <;> linarith

theorem bend_at_top {s : Shape} (ha : s.a< s.b) (hc : s.b< s.c) :
    bendAt s s.c= downRate s := by
  simp [bendAt,strict_tent_slope ha hc,(ha.trans hc).ne,hc.ne]

theorem bend_upper {s : Shape} (h : heights s 0 (3/5) 1) (x : ℝ) :
    bendAt s x=(if x=0 then 2 else 0)-(if x=3/5 then 5 else 0)+(if x=1 then 3 else 0) := by
  obtain ⟨ha,hb,hc⟩ := h
  have h1 : s.a< s.b := by norm_num [ha,hb]
  have h2 : s.b< s.c := by norm_num [hb,hc]
  have hu : upRate s=2 := by norm_num [upRate,peak,ha,hb,hc]
  have hd : downRate s=3 := by norm_num [downRate,peak,ha,hb,hc]
  unfold bendAt
  rw [strict_tent_slope h1 h2,hu,hd,ha,hb,hc]
  norm_num
  simp only [eq_comm]

theorem bend_lower {s : Shape} (h : heights s (-1) (-3/5) 0) (x : ℝ) :
    bendAt s x=(if x= -1 then 3 else 0)-(if x= -3/5 then 5 else 0)+(if x=0 then 2 else 0) := by
  obtain ⟨ha,hb,hc⟩ := h
  have h1 : s.a< s.b := by norm_num [ha,hb]
  have h2 : s.b< s.c := by norm_num [hb,hc]
  have hu : upRate s=3 := by norm_num [upRate,peak,ha,hb,hc]
  have hd : downRate s=2 := by norm_num [downRate,peak,ha,hb,hc]
  unfold bendAt
  rw [strict_tent_slope h1 h2,hu,hd,ha,hb,hc]
  norm_num
  simp only [eq_comm]

theorem residual_right {s : Shape} (hTop : heights s 0 (3/5) 1)
    {x : ℝ} (hx : 0< x) :
    profileBend x-bendAt s x = if x=3/5 then 5/3 else 0 := by
  rw [bend_upper hTop]
  have hminus1 : x ≠ -1 := by linarith
  have hminus3 : x ≠ -3/5 := by linarith
  have hminus3' : x ≠ -(3/5:ℝ) := by linarith
  have hZero : x ≠0 := hx.ne'
  by_cases hP : x=3/5 <;> by_cases h1 : x=1 <;>
    norm_num [profileBend,hminus1,hminus3,hminus3',hZero,hP,h1]

theorem sum_negative_away {v : Fin 3→ℝ} (i : Fin 3)
    (h : (∑ j,v j)< v i) : ∃ j,j ≠ i ∧ v j<0 := by
  by_contra! hn
  let f : Fin 3→ℝ := fun j => if j= i then v i else 0
  have hOne : ∑ j,f j= v i := by simp [f]
  have hLe : ∑ j,f j ≤∑ j,v j := by
    apply Finset.sum_le_sum
    intro j _
    by_cases he : j= i
    · subst j
      simp [f]
    · simpa [f,he] using hn j he
  rw [hOne] at hLe
  exact (not_le_of_gt h) hLe

theorem sum_3 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3→ℝ) :
    (∑ z,f z)= f i+f j+f k := by
  have h : ({i,j,k} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem (by simp [hij,hik])]
    rw [Finset.card_insert_of_notMem (by simp [hjk])]
    simp
  rw [←h]
  simp [hij,hik,hjk,add_assoc]

theorem endpoint_zero {S : Fin 3→Shape} (h : Generic S) :
    ∃ i,(S i).a=0 ∨ (S i).c=0 := by
  have hEq := slope_jumps_eq h 0
  have hPos : 0<∑ i,bendAt (S i) 0 := by
    change 0<∑ i,slopeJump 0 (tent (S i))
    rw [hEq]
    norm_num [profileBend]
  obtain ⟨i,hi⟩ := sum_has_positive hPos
  refine ⟨i,?_⟩
  by_contra! he
  exact (not_le_of_gt hi) (bend_nonpos_off_ends (strict_a h i) (strict_c h i) he.1 he.2)

theorem zero_lower_forces_top {S : Fin 3→Shape} (h : Generic S) {i : Fin 3}
    (ha : (S i).a=0) : heights (S i) 0 (3/5) 1 := by
  have hC : (S i).c=1 := by linarith [(S i).upper,unit_span h i]
  have hPeak : peak (S i)=6/5 := by norm_num [peak,ha,hC]
  have hp := peak_le_profile h i
  rw [hPeak] at hp
  have hb := (profile_peak_location hp).resolve_right (by
    have hB := strict_a h i
    intro he
    linarith)
  exact ⟨ha,hb,hC⟩

/-- Once the upper unit-span tent is known, the other two are forced by
negative jumps at -3/5 and 0 and the positive-endpoint slope budget. -/
theorem force_given_top {S : Fin 3→Shape} (h : Generic S) {i : Fin 3}
    (hI : heights (S i) 0 (3/5) 1) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      heights (S j) (-1) (-3/5) 0 ∧ heights (S k) (-3/5) 0 (3/5) := by
  have jumpEq (x : ℝ) : (∑ l,bendAt (S l) x)= profileBend x := slope_jumps_eq h x
  have hJN : (∑ l,bendAt (S l) (-3/5))< bendAt (S i) (-3/5) := by
    rw [jumpEq,bend_upper hI]
    norm_num [profileBend]
  obtain ⟨j,hji,hjN⟩ := sum_negative_away i hJN
  have hKN : (∑ l,bendAt (S l) 0)< bendAt (S i) 0 := by
    rw [jumpEq,bend_upper hI]
    norm_num [profileBend]
  obtain ⟨k,hki,hkN⟩ := sum_negative_away i hKN
  have hJB : (S j).b = -3/5 := by
    by_contra he
    exact (not_le_of_gt hjN) (bend_nonneg_off_peak (strict_a h j) (strict_c h j) he)
  have hKB : (S k).b = 0 := by
    by_contra he
    exact (not_le_of_gt hkN) (bend_nonneg_off_peak (strict_a h k) (strict_c h k) he)
  have hjk : j ≠ k := by
    intro he
    rw [he,hKB] at hJB
    norm_num at hJB
  have triple (x : ℝ) :
      bendAt (S i) x+bendAt (S j) x+bendAt (S k) x= profileBend x := by
    rw [←sum_3 hji.symm hki.symm hjk (fun l => bendAt (S l) x),jumpEq]
  have restRight {x : ℝ} (hx : 0< x) :
      bendAt (S j) x+bendAt (S k) x=(if x=3/5 then 5/3 else 0) := by
    calc
      _ = profileBend x-bendAt (S i) x := by linarith [triple x]
      _ = _ := residual_right hI hx
  have endJ {x : ℝ} (hx : 0< x) (he : (S j).c= x) : x=3/5 := by
    have hkP : (S k).b ≠ x := by rw [hKB]; exact hx.ne
    have hjPos : 0< bendAt (S j) x := by
      rw [←he,bend_at_top (strict_a h j) (strict_c h j)]
      exact downRate_pos (strict_c h j)
    have hkNon := bend_nonneg_off_peak (strict_a h k) (strict_c h k) hkP
    by_contra he'
    have hh := restRight hx
    rw [if_neg he'] at hh
    linarith
  have endK {x : ℝ} (hx : 0< x) (he : (S k).c= x) : x=3/5 := by
    have hjP : (S j).b ≠ x := by rw [hJB]; intro hh; linarith
    have hkPos : 0< bendAt (S k) x := by
      rw [←he,bend_at_top (strict_a h k) (strict_c h k)]
      exact downRate_pos (strict_c h k)
    have hjNon := bend_nonneg_off_peak (strict_a h j) (strict_c h j) hjP
    by_contra he'
    have hh := restRight hx
    rw [if_neg he'] at hh
    linarith
  have hkCpos : 0<(S k).c := hKB ▸ strict_c h k
  have hKC : (S k).c=3/5 := endK hkCpos rfl
  have hJCnonpos : (S j).c ≤0 := by
    by_contra! hpos
    have hJC : (S j).c=3/5 := endJ hpos rfl
    have hSizeJ : (S j).c-(S j).a ≤8/5 := by linarith [(S j).lower]
    have hSizeK : (S k).c-(S k).a ≤8/5 := by linarith [(S k).lower]
    have hToo := Hex133777DirectSlice.two_right_tents_too_steep _ _
      (sub_pos.mpr (S j).hac) (sub_pos.mpr (S k).hac) hSizeJ hSizeK
    have eJ : downRate (S j)=
        (6/5)/(((S j).c-(S j).a)*(6/5)) := by
      rw [downRate,peak,div_div]
      have he : (S j).c-(S j).b=6/5 := by linarith
      rw [he]
    have eK : downRate (S k)=
        (6/5)/(((S k).c-(S k).a)*(3/5)) := by
      rw [downRate,peak,div_div,hKB,sub_zero]
      rw [hKC]
    have hbJ : bendAt (S j) (3/5)= downRate (S j) :=
      hJC ▸ bend_at_top (strict_a h j) (strict_c h j)
    have hbK : bendAt (S k) (3/5)= downRate (S k) :=
      hKC ▸ bend_at_top (strict_a h k) (strict_c h k)
    have hh := restRight (show 0<(3/5:ℝ) by norm_num)
    rw [if_pos rfl,hbJ,hbK,eJ,eK] at hh
    exact (ne_of_gt hToo) hh
  have hJA : (S j).a = -1 := by linarith [(S j).lower,unit_span h j]
  have hJC : (S j).c = 0 := by linarith [unit_span h j]
  have hJ : heights (S j) (-1) (-3/5) 0 := ⟨hJA,hJB,hJC⟩
  have hKpos : 0< bendAt (S k) (-3/5) := by
    have hs := triple (-3/5)
    rw [bend_upper hI,bend_lower hJ] at hs
    norm_num [profileBend] at hs
    linarith
  have hKA : (S k).a = -3/5 := by
    by_contra he
    have hc : (S k).c ≠ -3/5 := by rw [hKC]; norm_num
    exact (not_le_of_gt hKpos) (bend_nonpos_off_ends (strict_a h k) (strict_c h k) he hc)
  exact ⟨j,k,hji.symm,hki.symm,hjk,hJ,⟨hKA,hKB,hKC⟩⟩

/-- Exact scalar classification, independent of any symmetry of the
underlying polygon. Only its width function is even. -/
theorem forced_heights {S : Fin 3→Shape} (h : Generic S) :
    ∃ (i j k : Fin 3), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ heights (S i) 0 (3/5) 1 ∧
      heights (S j) (-1) (-3/5) 0 ∧ heights (S k) (-3/5) 0 (3/5) := by
  obtain ⟨i,hi|hi⟩ := endpoint_zero h
  · have hTop := zero_lower_forces_top h hi
    obtain ⟨j,k,hij,hik,hjk,hBottom,hMid⟩ := force_given_top h hTop
    exact ⟨i,j,k,hij,hik,hjk,hTop,hBottom,hMid⟩
  · have hR := generic_reflect h
    have ha : (reflect (S i)).a=0 := by simp [reflect,hi]
    have hTop := zero_lower_forces_top hR ha
    obtain ⟨j,k,hij,hik,hjk,hBottom,hMid⟩ := force_given_top hR hTop
    refine ⟨j,i,k,hij.symm,hjk,hik,?_,?_,?_⟩
    · rcases hBottom with ⟨hA,hB,hC⟩
      change -(S j).c= -1 at hA
      change -(S j).b= (-3:ℝ)/5 at hB
      change -(S j).a=0 at hC
      exact ⟨by linarith,by linarith,by linarith⟩
    · rcases hTop with ⟨hA,hB,hC⟩
      change -(S i).c=0 at hA
      change -(S i).b=3/5 at hB
      change -(S i).a=1 at hC
      exact ⟨by linarith,by linarith,by linarith⟩
    · rcases hMid with ⟨hA,hB,hC⟩
      change -(S k).c= (-3:ℝ)/5 at hA
      change -(S k).b=0 at hB
      change -(S k).a=3/5 at hC
      exact ⟨by linarith,by linarith,by linarith⟩

end HexSlice

open scoped BigOperators

namespace HexSlice

def remaining (u v : Fin 5) : Finset (Fin 5) := (Finset.univ.erase u).erase v

theorem mem_remaining {u v i : Fin 5} : i∈remaining u v ↔ i ≠ u ∧ i ≠ v := by
  simp [remaining,and_comm]

theorem remaining_card {u v : Fin 5} (hne : u ≠ v) : (remaining u v).card=3 := by
  have hv : v∈Finset.univ.erase u := by simp [hne.symm]
  rw [remaining,Finset.card_erase_of_mem hv,
    Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ,Fintype.card_fin]

noncomputable def remainingIndex {u v : Fin 5} (hne : u ≠ v) : Fin 3 ≃ ↥(remaining u v) :=
  (Finset.equivFinOfCardEq (remaining_card hne)).symm

theorem remainingIndex_ne {u v : Fin 5} (hne : u ≠ v) (i : Fin 3) :
    (remainingIndex hne i : Fin 5) ≠ u ∧ (remainingIndex hne i : Fin 5) ≠ v :=
  mem_remaining.mp (remainingIndex hne i).2

theorem remainingIndex_surj {u v i : Fin 5} (hne : u ≠ v) (hi : i ≠ u ∧ i ≠ v) :
    ∃ j : Fin 3, (remainingIndex hne j : Fin 5)= i := by
  exact ⟨(remainingIndex hne).symm ⟨i,mem_remaining.mpr hi⟩,
    congrArg Subtype.val ((remainingIndex hne).apply_symm_apply _)⟩

theorem remainingIndex_inj {u v : Fin 5} (hne : u ≠ v) :
    Function.Injective (fun i : Fin 3 => (remainingIndex hne i : Fin 5)) :=
  fun _ _ h => (remainingIndex hne).injective (Subtype.ext h)

theorem sum_remaining_index {u v : Fin 5} (hne : u ≠ v) {M : Type*} [AddCommMonoid M]
    (f : Fin 5→M) :
    (∑ i : Fin 3, f (remainingIndex hne i)) = ∑ i ∈ remaining u v, f i := by
  refine Finset.sum_bij (fun i _ => (remainingIndex hne i : Fin 5)) ?_ ?_ ?_ ?_
  · intro i _
    exact (remainingIndex hne i).2
  · intro i _ j _ h
    exact remainingIndex_inj hne h
  · intro j hj
    obtain ⟨i,hi⟩ := remainingIndex_surj hne (mem_remaining.mp hj)
    exact ⟨i,Finset.mem_univ _,hi⟩
  · intros
    rfl

theorem sum_five_split {u v : Fin 5} (hne : u ≠ v) {M : Type*} [AddCommMonoid M]
    (f : Fin 5→M) :
    (∑ i : Fin 5, f i) = f u+f v+∑ i : Fin 3, f (remainingIndex hne i) := by
  have hu := Finset.sum_erase_add Finset.univ f (Finset.mem_univ u)
  have hv : v∈Finset.univ.erase u := by simp [hne.symm]
  have hv' := Finset.sum_erase_add (Finset.univ.erase u) f hv
  rw [sum_remaining_index hne,←hu,←hv']
  simp only [remaining]
  ac_rfl

theorem mem_five_union_split {α : Type*} {u v : Fin 5} (hne : u ≠ v)
    (S : Fin 5→Set α) (x : α) :
    x∈(⋃ i,S i) ↔ x∈S u ∨ x∈S v ∨ ∃ j : Fin 3, x∈S (remainingIndex hne j) := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    by_cases hu : i= u
    · exact Or.inl (hu ▸ hi)
    · by_cases hv : i= v
      · exact Or.inr (Or.inl (hv ▸ hi))
      · obtain ⟨j,hj⟩ := remainingIndex_surj hne ⟨hu,hv⟩
        exact Or.inr (Or.inr ⟨j,hj.symm ▸ hi⟩)
  · rintro (hu|hv|⟨j,hj⟩)
    · exact Set.mem_iUnion.mpr ⟨u,hu⟩
    · exact Set.mem_iUnion.mpr ⟨v,hv⟩
    · exact Set.mem_iUnion.mpr ⟨_,hj⟩

/-- The polygon is the upper/lower profile with total base length 3.
The two forced base tiles have base length 2 and vertical span 3/5. -/
noncomputable def fullWidth (t : ℝ) : ℝ := max 0 (3*(1-|t|))
noncomputable def capWidth (t : ℝ) : ℝ := max 0 (2*(1-(5/3)*|t|))

theorem residual_width_arithmetic (t : ℝ) :
    fullWidth t-capWidth t= profile t := by
  unfold fullWidth capWidth profile
  by_cases h : |t|≤3/5
  · rw [max_eq_right (show 0 ≤3*(1-|t|) by linarith),
      max_eq_right (show 0 ≤2*(1-5/3*|t|) by linarith),
      min_eq_left (show 1+|t|/3 ≤3*(1-|t|) by linarith),
      max_eq_right (show 0 ≤1+|t|/3 by positivity)]
    ring
  · rw [max_eq_left (show 2*(1-5/3*|t|) ≤0 by linarith),
      min_eq_right (show 3*(1-|t|) ≤1+|t|/3 by linarith),sub_zero]

/-- Arbitrary additional finite exceptions in the geometric width equality
do not alter the continuous affine-germ classification. -/
theorem generic_of_finite_exceptions (S : Fin 3→Shape) (E : List ℝ)
    (h : ∀ t : ℝ, t∉E → t ≠0 →
      (∀ i, t ≠(S i).a ∧ t ≠(S i).b ∧ t ≠(S i).c) →
      (∑ i, width (S i) t)= profile t) : Generic S := by
  let L := E++exceptions S
  have he (t : ℝ) (ht : t∉L) : eval (allTentJets S) t= eval profileJets t := by
    have h1 : t∉E := fun hh => ht (List.mem_append.mpr (Or.inl hh))
    have h2 : t∉exceptions S := fun hh => ht (List.mem_append.mpr (Or.inr hh))
    obtain ⟨h0,hN⟩ := not_exceptions h2
    rw [allTentJets,eval_append,eval_append,eval_tent _ _ (hN 0).2.2,
      eval_tent _ _ (hN 1).2.2,eval_tent _ _ (hN 2).2.2,eval_profile]
    simpa only [Fin.sum_univ_three,add_assoc] using h t h1 h0 hN
  intro t h0 hArg
  have hbase : base false t (allTentJets S)= base false t profileJets :=
    le_antisymm (base_le_of_generic_le _ _ L (fun x hx => (he x hx).le) t false)
      (base_le_of_generic_le _ _ L (fun x hx => (he x hx).ge) t false)
  rw [base_left_eq_eval,base_left_eq_eval,allTentJets,eval_append,eval_append,
    eval_tent _ _ (hArg 0).2.2,eval_tent _ _ (hArg 1).2.2,eval_tent _ _ (hArg 2).2.2,
    eval_profile] at hbase
  simpa only [Fin.sum_univ_three,add_assoc] using hbase

/-- The only input from geometry is additivity of the five widths away
from a finite set, plus the two exact base widths and three triangle-width
formulas. No matching of endpoint order is required here. -/
theorem generic_from_five_widths {u v : Fin 5} (hne : u ≠ v) (S : Fin 3→Shape)
    (W : Fin 5→ℝ→ℝ) (E : List ℝ)
    (hAll : ∀ t, t∉E → t ≠0 → (∑ i, W i t)= fullWidth t)
    (hCaps : ∀ t, t∉E → t ≠0 → W u t+W v t= capWidth t)
    (hTriangles : ∀ t, t∉E → t ≠0 →
      (∀ i, t ≠(S i).a ∧ t ≠(S i).b ∧ t ≠(S i).c) →
      ∀ i, W (remainingIndex hne i) t= width (S i) t) :
    Generic S := by
  apply generic_of_finite_exceptions S E
  intro t ht h0 hBreak
  have hWhole := hAll t ht h0
  rw [sum_five_split hne (fun i => W i t),hCaps t ht h0] at hWhole
  have hEqSum : (∑ i : Fin 3, W (remainingIndex hne i) t) = ∑ i, width (S i) t :=
    Finset.sum_congr rfl (fun i _ => hTriangles t ht h0 hBreak i)
  rw [hEqSum] at hWhole
  have hEq := residual_width_arithmetic t
  linarith

end HexSlice

/- WidthOrder.lean -/

namespace Hex133777Slices

open Set
open scoped BigOperators

private theorem exists_in_Ioo_avoiding (F : Finset ℝ) {a b : ℝ} (h : a < b) :
    ∃ x : ℝ, x ∈ Ioo a b ∧ x ∉ F := by
  have hN : ¬Ioo a b ⊆ (F : Set ℝ) := by
    intro hs
    exact (Set.Ioo_infinite h) (F.finite_toSet.subset hs)
  exact Set.not_subset.mp hN

/-- A finite family of positive-width closed intervals with disjoint open
interiors that covers the generic interior of [L,R] telescopes in length.
No assumption is made about coverage of the finitely many exceptional points. -/
theorem sum_positive_widths_by_cover {ι : Type*} [DecidableEq ι] (F : Finset ℝ)
    (l r : ι → ℝ) (I : Finset ι) :
    ∀ L R : ℝ, L ≤ R →
      (∀ i ∈ I, l i < r i) →
      (∀ i ∈ I, L ≤ l i) → (∀ i ∈ I, r i ≤ R) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))) →
      (∀ x ∈ Ioo L R, x ∉ F → ∃ i ∈ I, x ∈ Ioo (l i) (r i)) →
      (∑ i ∈ I, (r i-l i)) = R-L := by
  refine I.strongInductionOn ?_
  intro J ih L R hLR hp hl hr hd hc
  by_cases hne : J.Nonempty
  · obtain ⟨j, hj, hm⟩ := J.exists_min_image l hne
    have hLj : l j = L := by
      apply le_antisymm _ (hl j hj)
      apply le_of_not_gt
      intro he
      obtain ⟨x,hx,hxF⟩ := exists_in_Ioo_avoiding F he
      have hxR : x < R :=
        hx.2.trans ((hp j hj).trans_le (hr j hj))
      obtain ⟨i,hi,hxi⟩ := hc x ⟨hx.1,hxR⟩ hxF
      exact (not_lt_of_ge (hm i hi)) (hxi.1.trans hx.2)
    have hsep : ∀ i ∈ J.erase j, r j ≤ l i := by
      intro i hi
      have hiJ := (Finset.mem_erase.mp hi).2
      have hji := (Finset.mem_erase.mp hi).1.symm
      apply le_of_not_gt
      intro hn
      obtain ⟨x, hix, hxM⟩ := exists_between (lt_min hn (hp i hiJ))
      have hXj : x ∈ Ioo (l j) (r j) :=
        ⟨lt_of_le_of_lt (hm i hiJ) hix, hxM.trans_le (min_le_left _ _)⟩
      have hXi : x ∈ Ioo (l i) (r i) :=
        ⟨hix, hxM.trans_le (min_le_right _ _)⟩
      exact (Set.disjoint_left.mp (hd j hj i hiJ hji)) hXj hXi
    have hc' : ∀ x ∈ Ioo (r j) R, x ∉ F →
        ∃ i ∈ J.erase j, x ∈ Ioo (l i) (r i) := by
      intro x hx hxF
      have hLx : L < x := (hl j hj).trans_lt ((hp j hj).trans hx.1)
      obtain ⟨i, hi, hxi⟩ := hc x ⟨hLx, hx.2⟩ hxF
      refine ⟨i, Finset.mem_erase.mpr ⟨?_, hi⟩, hxi⟩
      intro he
      subst i
      exact (not_lt_of_ge hx.1.le) hxi.2
    have hRest := ih (J.erase j) (Finset.erase_ssubset hj) (r j) R (hr j hj)
      (fun i hi => hp i (Finset.mem_erase.mp hi).2)
      hsep (fun i hi => hr i (Finset.mem_erase.mp hi).2)
      (fun i hi k hk hik => hd i (Finset.mem_erase.mp hi).2
        k (Finset.mem_erase.mp hk).2 hik) hc'
    calc
      (∑ i ∈ J, (r i-l i)) = (∑ i ∈ J.erase j, (r i-l i)) + (r j-l j) :=
        (Finset.sum_erase_add J (fun i => r i-l i) hj).symm
      _ = R-r j + (r j-L) := by rw [hRest,hLj]
      _ = R-L := sub_add_sub_cancel _ _ _
  · have hJ : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hRL : R = L := by
      apply le_antisymm _ hLR
      apply le_of_not_gt
      intro hlt
      obtain ⟨x,hx,hxF⟩ := exists_in_Ioo_avoiding F hlt
      obtain ⟨i,hi,_⟩ := hc x hx hxF
      exact hne ⟨i,hi⟩
    simp [hJ,hRL]

/-- Elementary interval-cover additivity, with arbitrary empty and
singleton summands and possibly empty reference interval. -/
theorem interval_width_partition {ι : Type*} [Fintype ι]
    (l r : ι → ℝ) (L R : ℝ)
    (hcover : (⋃ i, Icc (l i) (r i)) = Icc L R)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))) :
    (∑ i, max (r i-l i) 0) = max (R-L) 0 := by
  classical
  let J : Finset ι := Finset.univ.filter (fun i => l i < r i)
  let F : Finset ℝ := (Finset.univ.image l) ∪ (Finset.univ.image r)
  have hp : ∀ i ∈ J, l i < r i := fun _ hi => (Finset.mem_filter.mp hi).2
  have hsub (i : ι) : Icc (l i) (r i) ⊆ Icc L R := by
    intro x hx
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i,hx⟩
  have hl : ∀ i ∈ J, L ≤ l i := fun i hi =>
    (hsub i ⟨le_rfl,(hp i hi).le⟩).1
  have hr : ∀ i ∈ J, r i ≤ R := fun i hi =>
    (hsub i ⟨(hp i hi).le,le_rfl⟩).2
  have hsum : (∑ i, max (r i-l i) 0) = ∑ i ∈ J, (r i-l i) := by
    simp only [J, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : l i < r i
    · simp [hi,max_eq_left (sub_nonneg.mpr hi.le)]
    · simp [hi,max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
  rw [hsum]
  by_cases HLR : L ≤ R
  · have hCov : ∀ x ∈ Ioo L R, x ∉ F → ∃ i ∈ J, x ∈ Ioo (l i) (r i) := by
      intro x hx hxF
      have hU : x ∈ ⋃ i, Icc (l i) (r i) := by
        rw [hcover]
        exact ⟨hx.1.le,hx.2.le⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hU
      have hxi₁ : l i ≠ x := fun he =>
        hxF (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)))
      have hxi₂ : x ≠ r i := fun he =>
        hxF (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩)))
      have hxi : x ∈ Ioo (l i) (r i) :=
        ⟨lt_of_le_of_ne hi.1 hxi₁,lt_of_le_of_ne hi.2 hxi₂⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxi.1.trans hxi.2⟩,hxi⟩
    rw [sum_positive_widths_by_cover F l r J L R HLR hp hl hr
        (fun i _ j _ hij => hdisj hij) hCov, max_eq_left (sub_nonneg.mpr HLR)]
  · have hJ : J = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact HLR ((hl i hi).trans ((hp i hi).le.trans (hr i hi)))
    simp [hJ,max_eq_right (sub_nonpos.mpr (le_of_not_ge HLR))]

end Hex133777Slices

/- ReferenceWidths.lean -/

namespace Hex133777Geom

open Set

/-- This expression describes the reference width away from y=0. At
y=0 the actual closed set is the union of both base segments, so that
exceptional height is deliberately *not* included in the section lemma. -/
noncomputable def referenceWidth (y : ℝ) : ℝ := max 0 (3*(1-|y|))

theorem reference_section_pos {y : ℝ} (hy : 0 < y) :
    horizontalSlice P y = Icc (2*y) (3-y) := by
  ext x
  change ((0 ≤ y ∧ 2*y ≤ x ∧ x+y ≤ 3) ∨ (y ≤ 0 ∧ 2 ≤ x ∧ x-3*y ≤ 5)) ↔
    (2*y ≤ x ∧ x ≤ 3-y)
  constructor
  · rintro (⟨_, hx, hr⟩ | ⟨hNeg, _, _⟩)
    · exact ⟨hx,by linarith⟩
    · exact False.elim ((not_le_of_gt hy) hNeg)
  · rintro ⟨hl,hr⟩
    exact Or.inl ⟨hy.le,hl,by linarith⟩

theorem reference_section_neg {y : ℝ} (hy : y < 0) :
    horizontalSlice P y = Icc 2 (5+3*y) := by
  ext x
  change ((0 ≤ y ∧ 2*y ≤ x ∧ x+y ≤ 3) ∨ (y ≤ 0 ∧ 2 ≤ x ∧ x-3*y ≤ 5)) ↔
    (2 ≤ x ∧ x ≤ 5+3*y)
  constructor
  · rintro (⟨hPos, _, _⟩ | ⟨_, hx, hr⟩)
    · exact False.elim ((not_le_of_gt hy) hPos)
    · exact ⟨hx,by linarith⟩
  · rintro ⟨hl,hr⟩
    exact Or.inr ⟨hy.le,hl,by linarith⟩

/-- All nonzero reference slices are exact intervals, possibly empty
with reversed endpoints when |y|>1. -/
theorem reference_section_generic {y : ℝ} (hy : y ≠ 0) :
    ∃ L R : ℝ, horizontalSlice P y = Icc L R ∧
      max 0 (R-L) = referenceWidth y := by
  rcases lt_or_gt_of_ne hy with h | h
  · refine ⟨2,5+3*y,reference_section_neg h,?_⟩
    unfold referenceWidth
    rw [abs_of_neg h]
    congr 1
    ring
  · refine ⟨2*y,3-y,reference_section_pos h,?_⟩
    unfold referenceWidth
    rw [abs_of_pos h]
    congr 1
    ring

theorem reference_seam_full_section : horizontalSlice P 0 = Icc 0 5 := by
  ext x
  change ((0 ≤ (0:ℝ) ∧ 2*0 ≤ x ∧ x+0 ≤ 3) ∨
      ((0:ℝ) ≤ 0 ∧ 2 ≤ x ∧ x-3*0 ≤ 5)) ↔ (0 ≤ x ∧ x ≤ 5)
  constructor
  · rintro (⟨_,hl,hr⟩ | ⟨_,hl,hr⟩) <;> exact ⟨by linarith,by linarith⟩
  · rintro ⟨hl,hr⟩
    by_cases hx : x ≤ 3
    · exact Or.inl ⟨le_rfl,by linarith,by linarith⟩
    · exact Or.inr ⟨le_rfl,by linarith,by linarith⟩

end Hex133777Geom

/- CapWidths.lean -/

namespace Hex133777Geom

open Set

theorem closed_interval_width_eq {a b c d : ℝ} (h : Icc a b = Icc c d) :
    max 0 (b-a) = max 0 (d-c) := by
  by_cases hab : a≤b
  · have ha : a∈Icc c d := h ▸ ⟨le_rfl,hab⟩
    have hb : b∈Icc c d := h ▸ ⟨hab,le_rfl⟩
    have hcd : c≤d := ha.1.trans ha.2
    have hc : c∈Icc a b := h.symm ▸ ⟨le_rfl,hcd⟩
    have hd : d∈Icc a b := h.symm ▸ ⟨hcd,le_rfl⟩
    rw [le_antisymm hc.1 ha.1,le_antisymm hb.2 hd.2]
  · have hcd : ¬c≤d := by
      intro he
      have hc : c∈Icc a b := h.symm ▸ ⟨le_rfl,he⟩
      exact hab (hc.1.trans hc.2)
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hab)),
      max_eq_left (sub_nonpos.mpr (le_of_not_ge hcd))]

/-- Width is geometric, independent of how the original vertices were
sorted, when the height is generic for both representations. -/
theorem profileWidths_eq_of_same_region {S : Set Plane}
    (Q R : SortedYTriangle S (6/5)) {y : ℝ}
    (hq : y≠Q.a 1 ∧ y≠Q.b 1 ∧ y≠Q.c 1)
    (hr : y≠R.a 1 ∧ y≠R.b 1 ∧ y≠R.c 1) :
    Q.profileWidth y = R.profileWidth y := by
  have hA : (6/5 : ℝ) ≠ 0 := by norm_num
  obtain ⟨l,r,hS,_,hW⟩ := Q.section_at_generic hA hq.1 hq.2.1 hq.2.2
  obtain ⟨l',r',hS',_,hW'⟩ := R.section_at_generic hA hr.1 hr.2.1 hr.2.2
  have he := closed_interval_width_eq (hS.symm.trans hS')
  rwa [hW,hW'] at he

theorem ZeroBase.abs_det_base_first {S : Set Plane} (Z : ZeroBase S) :
    |det3 (pt Z.left 0) (pt Z.right 0) Z.apex| = 6/5 := by
  have he : det3 (pt Z.left 0) (pt Z.right 0) Z.apex =
      (Z.right-Z.left)*Z.apex 1 := by simp [det3]
  rw [he,abs_mul,abs_of_pos (sub_pos.mpr Z.left_lt)]
  exact Z.determinant

noncomputable def ZeroBase.sortedAbove {S : Set Plane} (Z : ZeroBase S) (h : 0<Z.apex 1) :
    SortedYTriangle S (6/5) :=
  ⟨pt Z.left 0,pt Z.right 0,Z.apex,by simp,by simpa only [pt_y] using h.le,
    Z.region,Z.abs_det_base_first⟩

noncomputable def ZeroBase.sortedBelow {S : Set Plane} (Z : ZeroBase S) (h : Z.apex 1<0) :
    SortedYTriangle S (6/5) :=
  ⟨Z.apex,pt Z.left 0,pt Z.right 0,by simpa only [pt_y] using h.le,by simp,
    (triangle_rotate2 (pt Z.left 0) (pt Z.right 0) Z.apex).trans Z.region,
    by rw [det_cyclic]; exact Z.abs_det_base_first⟩

/-- Exact two removed cap widths at all nonseam heights. Each cap is
allowed to have two vertices of equal height, unlike the three surviving tents. -/
theorem two_cap_profiles {SU SD : Set Plane} (U : SortedYTriangle SU (6/5))
    (D : SortedYTriangle SD (6/5)) {y : ℝ}
    (hu : U.a 1=0 ∧ U.b 1=0 ∧ U.c 1=3/5)
    (hd : D.a 1= -3/5 ∧ D.b 1=0 ∧ D.c 1=0)
    (hy : y ≠ 0) :
    U.profileWidth y + D.profileWidth y = HexSlice.capWidth y := by
  rcases hu with ⟨hu₀,hu₁,hu₂⟩
  rcases hd with ⟨hd₀,hd₁,hd₂⟩
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · unfold HexSlice.capWidth
    rw [abs_of_neg hneg]
    by_cases ht : y ≤ -3/5
    · rw [max_eq_left (show 2*(1-(5/3)*(-y)) ≤ 0 by linarith)]
      simp [SortedYTriangle.profileWidth,hu₀,hu₁,hu₂,hd₀,hd₁,hd₂,hneg.le,ht]
    · rw [max_eq_right (show 0 ≤ 2*(1-(5/3)*(-y)) by linarith [lt_of_not_ge ht])]
      norm_num [SortedYTriangle.profileWidth,hu₀,hu₁,hu₂,hd₀,hd₁,hd₂,hneg.le,hneg,ht] <;> ring
      split
      · rename_i hbad
        exfalso
        linarith [lt_of_not_ge ht]
      · rfl
  · unfold HexSlice.capWidth
    rw [abs_of_pos hpos]
    have h0 : ¬y≤0 := not_le_of_gt hpos
    have h1 : ¬y<0 := not_lt_of_ge hpos.le
    have h2 : ¬y≤(-3/5 : ℝ) := by linarith
    by_cases ht : y < 3/5
    · rw [max_eq_right (show 0 ≤ 2*(1-(5/3)*y) by linarith)]
      norm_num [SortedYTriangle.profileWidth,hu₀,hu₁,hu₂,hd₀,hd₁,hd₂,h0,h1,h2,ht] <;> ring
    · rw [max_eq_left (show 2*(1-(5/3)*y) ≤ 0 by linarith [le_of_not_gt ht])]
      simp [SortedYTriangle.profileWidth,hu₀,hu₁,hu₂,hd₀,hd₁,hd₂,h0,h1,h2,ht]

/-- The cap identity for any sorted representation of the two actual
base tiles: compare the real horizontal intervals, not the labels. -/
theorem two_zero_bases_profile {SU SD : Set Plane}
    (U : SortedYTriangle SU (6/5)) (D : SortedYTriangle SD (6/5))
    (ZU : ZeroBase SU) (ZD : ZeroBase SD)
    (hUW : ZU.right-ZU.left=2) (hDW : ZD.right-ZD.left=2)
    (hU : 0<ZU.apex 1) (hD : ZD.apex 1<0)
    {y : ℝ} (hy : y ≠ 0) (hyU : y≠3/5) (hyD : y≠ -3/5)
    (hUG : y≠U.a 1 ∧ y≠U.b 1 ∧ y≠U.c 1)
    (hDG : y≠D.a 1 ∧ y≠D.b 1 ∧ y≠D.c 1) :
    U.profileWidth y + D.profileWidth y = HexSlice.capWidth y := by
  let U' := ZU.sortedAbove hU
  let D' := ZD.sortedBelow hD
  have hYu : ZU.apex 1=3/5 := by
    have h := ZU.width_fixes_height hUW
    rwa [abs_of_pos hU] at h
  have hYd : ZD.apex 1= -3/5 := by
    have h := ZD.width_fixes_height hDW
    rw [abs_of_neg hD] at h
    linarith
  have hu' : U'.a 1=0 ∧ U'.b 1=0 ∧ U'.c 1=3/5 :=
    ⟨rfl,rfl,hYu⟩
  have hd' : D'.a 1= -3/5 ∧ D'.b 1=0 ∧ D'.c 1=0 :=
    ⟨hYd,rfl,rfl⟩
  have hG1 : y≠U'.a 1 ∧ y≠U'.b 1 ∧ y≠U'.c 1 := by
    simpa only [hu'.1,hu'.2.1,hu'.2.2] using (show y≠0 ∧ y≠0 ∧ y≠3/5 from ⟨hy,hy,hyU⟩)
  have hG2 : y≠D'.a 1 ∧ y≠D'.b 1 ∧ y≠D'.c 1 := by
    simpa only [hd'.1,hd'.2.1,hd'.2.2] using (show y≠ -3/5 ∧ y≠0 ∧ y≠0 from ⟨hyD,hy,hy⟩)
  rw [profileWidths_eq_of_same_region U U' hUG hG1,
    profileWidths_eq_of_same_region D D' hDG hG2]
  exact two_cap_profiles U' D' hu' hd' hy

end Hex133777Geom

/- ProfileSum.lean -/

namespace Hex133777Geom

open Set
open scoped BigOperators

/-- At each nonseam height avoiding the finitely many triangle vertices,
combine the actual horizontal intervals using the elementary telescoping
certificate. There is no planar measure slicing assumption. -/
theorem profile_sum_eq_reference {ι : Type*} [Fintype ι] (T : ι → Set Plane)
    (Q : (i : ι) → SortedYTriangle (T i) (6/5))
    (hCover : P = ⋃ i, T i)
    (hD : Pairwise fun i j => Disjoint (interior (T i)) (interior (T j)))
    {y : ℝ} (hy : y≠0)
    (hyv : ∀ i, y≠(Q i).a 1 ∧ y≠(Q i).b 1 ∧ y≠(Q i).c 1) :
    (∑ i, (Q i).profileWidth y) = referenceWidth y := by
  classical
  obtain ⟨L,R,hP,hW⟩ := reference_section_generic hy
  have hArea : (6/5 : ℝ) ≠ 0 := by norm_num
  have hs (i : ι) : ∃ l r : ℝ, horizontalSlice (T i) y = Icc l r ∧
      (∀ x ∈ Ioo l r, pt x y ∈ interior (T i)) ∧
      max 0 (r-l) = (Q i).profileWidth y :=
    (Q i).section_at_generic hArea (hyv i).1 (hyv i).2.1 (hyv i).2.2
  let l : ι → ℝ := fun i => (hs i).choose
  let r : ι → ℝ := fun i => (hs i).choose_spec.choose
  have hinterval (i : ι) : horizontalSlice (T i) y = Icc (l i) (r i) :=
    (hs i).choose_spec.choose_spec.1
  have hinter (i : ι) : ∀ x ∈ Ioo (l i) (r i), pt x y ∈ interior (T i) :=
    (hs i).choose_spec.choose_spec.2.1
  have htileWidth (i : ι) : max 0 (r i-l i) = (Q i).profileWidth y :=
    (hs i).choose_spec.choose_spec.2.2
  have hUnion : (⋃ i, Icc (l i) (r i)) = Icc L R := by
    calc
      (⋃ i, Icc (l i) (r i)) = ⋃ i, horizontalSlice (T i) y :=
        iUnion_congr (fun i => (hinterval i).symm)
      _ = horizontalSlice P y := by
        rw [hCover]
        ext x
        change (x ∈ ⋃ i, horizontalSlice (T i) y) ↔ (pt x y ∈ ⋃ i, T i)
        simp only [Set.mem_iUnion,horizontalSlice,Set.mem_ofPred]
      _ = Icc L R := hP
  have hdisj : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact (Set.disjoint_left.mp (hD hij)) (hinter i x hi) (hinter j x hj)
  calc
    (∑ i, (Q i).profileWidth y) = ∑ i, max (r i-l i) 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (htileWidth i).symm.trans (max_comm _ _)
    _ = max (R-L) 0 := Hex133777Slices.interval_width_partition l r L R hUnion hdisj
    _ = referenceWidth y := (max_comm _ _).trans hW

end Hex133777Geom

/- ShapeFromSortedGeometry.lean -/

namespace Hex133777Geom.SortedYTriangle

open Set

variable {S : Set Plane}

/-- Positive determinant forces at least two different vertical levels. -/
theorem vertical_span_pos (Q : SortedYTriangle S (6/5)) : Q.a 1 < Q.c 1 :=
  Q.span_pos (by norm_num)

theorem vertex_a_mem (Q : SortedYTriangle S (6/5)) : Q.a∈S :=
  (congrArg (fun U : Set Plane => Q.a∈U) Q.region).mp
    (triangle_has_vertex Q.a Q.b Q.c 0)

theorem vertex_c_mem (Q : SortedYTriangle S (6/5)) : Q.c∈S :=
  (congrArg (fun U : Set Plane => Q.c∈U) Q.region).mp
    (triangle_has_vertex Q.a Q.b Q.c 2)

noncomputable def toShape (Q : SortedYTriangle S (6/5))
    (hStrip : ∀ p∈S, -1≤p 1 ∧ p 1≤1) : HexSlice.Shape :=
  ⟨Q.a 1,Q.b 1,Q.c 1,Q.low_mid,Q.mid_high,Q.vertical_span_pos,
    (hStrip Q.a Q.vertex_a_mem).1,(hStrip Q.c Q.vertex_c_mem).2⟩

theorem toShape_width (Q : SortedYTriangle S (6/5))
    (hStrip : ∀ p∈S, -1≤p 1 ∧ p 1≤1) (t : ℝ) :
    HexSlice.width (Q.toShape hStrip) t = Q.profileWidth t := by
  unfold HexSlice.width HexSlice.upRate HexSlice.downRate HexSlice.peak profileWidth toShape
  dsimp only
  by_cases ha : t≤Q.a 1
  · simp [ha]
  · by_cases hb : t<Q.b 1
    · simp only [if_neg ha,if_pos hb,div_eq_mul_inv]
      ring
    · by_cases hc : t<Q.c 1
      · simp only [if_neg ha,if_neg hb,if_pos hc,div_eq_mul_inv]
        ring
      · simp [ha,hb,hc]

/-- Read the already-proved interval geometrically and as the matching
scalar width with its three normalized heights. -/
theorem toShape_section (Q : SortedYTriangle S (6/5))
    (hStrip : ∀ p∈S, -1≤p 1 ∧ p 1≤1) {t : ℝ}
    (ht : t≠(Q.toShape hStrip).a ∧ t≠(Q.toShape hStrip).b ∧ t≠(Q.toShape hStrip).c) :
    ∃ l r : ℝ, horizontalSlice S t=Icc l r ∧
      (∀ x∈Ioo l r, pt x t∈interior S) ∧
      max 0 (r-l)=HexSlice.width (Q.toShape hStrip) t := by
  rw [Q.toShape_width]
  exact Q.section_at_generic (by norm_num) ht.1 ht.2.1 ht.2.2

end Hex133777Geom.SortedYTriangle

/- SliceGeometryLink.lean -/

open scoped BigOperators

namespace Hex133777Geom

open Set

def sortedVertexHeights {T : Fin 5→Set Plane} (Q : ∀ i, SortedYTriangle (T i) (6/5)) :
    List ℝ := (List.ofFn (fun i => [(Q i).a 1,(Q i).b 1,(Q i).c 1])).flatten

theorem avoid_sortedVertexHeights {T : Fin 5→Set Plane}
    (Q : ∀ i, SortedYTriangle (T i) (6/5)) {y : ℝ}
    (hy : y∉sortedVertexHeights Q) (i : Fin 5) :
    y≠(Q i).a 1 ∧ y≠(Q i).b 1 ∧ y≠(Q i).c 1 := by
  have hm : ∀ x∈[(Q i).a 1,(Q i).b 1,(Q i).c 1],x∈sortedVertexHeights Q := by
    intro x hx
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hx⟩
  exact ⟨fun hh => hy (hm _ (by simp [hh])),
    fun hh => hy (hm _ (by simp [hh])),fun hh => hy (hm _ (by simp [hh]))⟩

/-- Seam caps separated from the five actual geometric tiles leave
exactly the scalar atlas classified by the forced-heights theorem. -/
theorem remaining_shapes_generic
    {T : Fin 5→Set Plane} {u v : Fin 5} (hne : u≠v)
    (Q : ∀ i, SortedYTriangle (T i) (6/5))
    (hStrip : ∀ i, ∀ p∈T i, -1≤p 1 ∧ p 1≤1)
    (hCover : P=⋃ i,T i)
    (hD : Pairwise fun i j => Disjoint (interior (T i)) (interior (T j)))
    (ZU : ZeroBase (T u)) (ZD : ZeroBase (T v))
    (hUW : ZU.right-ZU.left=2) (hDW : ZD.right-ZD.left=2)
    (hU : 0<ZU.apex 1) (hL : ZD.apex 1<0) :
    HexSlice.Generic (fun i => (Q (HexSlice.remainingIndex hne i)).toShape
      (hStrip (HexSlice.remainingIndex hne i))) := by
  let S := fun (i : Fin 3) => (Q (HexSlice.remainingIndex hne i)).toShape
    (hStrip (HexSlice.remainingIndex hne i))
  let E := (3/5 : ℝ) :: (-3/5 : ℝ) :: sortedVertexHeights Q
  let width := fun i y => (Q i).profileWidth y
  have notVertex (y : ℝ) (hy : y∉E) (i : Fin 5) :
      y≠(Q i).a 1 ∧ y≠(Q i).b 1 ∧ y≠(Q i).c 1 :=
    avoid_sortedVertexHeights Q (fun h => hy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) i
  apply HexSlice.generic_from_five_widths hne S width E
  · intro y hy h0
    exact profile_sum_eq_reference T Q hCover hD h0 (notVertex y hy)
  · intro y hy h0
    have hp : y≠3/5 := fun h => hy (h.symm ▸ List.mem_cons_self)
    have hn : y≠ -3/5 := fun h => hy (h.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    exact two_zero_bases_profile (Q u) (Q v) ZU ZD hUW hDW hU hL h0 hp hn
      (notVertex y hy u) (notVertex y hy v)
  · intro y _ _ _ i
    exact ((Q (HexSlice.remainingIndex hne i)).toShape_width
      (hStrip (HexSlice.remainingIndex hne i)) y).symm

end Hex133777Geom

/- EndpointFinal.lean -/

namespace Hex133777Geom

open Set

/-- The two nonzero reference sections needed at the final tips, in the
original (not vertically reflected) witness coordinates. -/
theorem reference_slice_pos_three_fifths :
    horizontalSlice P (3/5) = Icc (6/5) (12/5) := by
  ext x
  change ((0 ≤ (3/5 : ℝ) ∧ 2*(3/5) ≤ x ∧ x+(3/5) ≤ 3) ∨
      ((3/5 : ℝ) ≤ 0 ∧ 2 ≤ x ∧ x-3*(3/5) ≤ 5)) ↔ (6/5 ≤ x ∧ x ≤ 12/5)
  constructor
  · rintro (⟨_, h₁, h₂⟩ | ⟨h₀, _, _⟩)
    · exact ⟨by linarith, by linarith⟩
    · norm_num at h₀
  · rintro ⟨h₁,h₂⟩
    exact Or.inl ⟨by norm_num, by linarith, by linarith⟩

theorem reference_slice_neg_three_fifths :
    horizontalSlice P (-3/5) = Icc 2 (16/5) := by
  ext x
  change ((0 ≤ (-3/5 : ℝ) ∧ 2*(-3/5) ≤ x ∧ x+(-3/5) ≤ 3) ∨
      ((-3/5 : ℝ) ≤ 0 ∧ 2 ≤ x ∧ x-3*(-3/5) ≤ 5)) ↔ (2 ≤ x ∧ x ≤ 16/5)
  constructor
  · rintro (⟨h₀, _, _⟩ | ⟨_, h₁, h₂⟩)
    · norm_num at h₀
    · exact ⟨h₁, by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact Or.inr ⟨by norm_num, h₁, by linarith⟩

private theorem betweenX_full_endpoints {p q L R : ℝ}
    (hsub : betweenX p q ⊆ Icc L R) (hw : |p-q| = R-L) :
    min p q = L ∧ max p q = R := by
  have hl : L ≤ min p q := (hsub ⟨le_rfl,min_le_max⟩).1
  have hr : max p q ≤ R := (hsub ⟨min_le_max,le_rfl⟩).2
  have hw' : max p q - min p q = R-L := (interval_width_abs p q).trans hw
  exact ⟨by linarith, by linarith⟩

/-- At the strictly intermediate vertex height, a triangle that has the
whole reference width fills the reference interval, and every point
strictly between its endpoints belongs to the planar interior. -/
theorem entire_peak_slice {S : Set Plane} {a2 : ℝ} (Q : SortedYTriangle S a2)
    (hA : a2 ≠ 0) {y L R : ℝ}
    (ha : Q.a 1 < y) (hy : y = Q.b 1) (hc : y < Q.c 1)
    (hsub : S ⊆ P) (hP : horizontalSlice P y = Icc L R)
    (hwidth : a2 / (Q.c 1 - Q.a 1) = R-L) :
    horizontalSlice S y = Icc L R ∧
      ∀ x ∈ Ioo L R, pt x y ∈ interior S := by
  have hAB : Q.a 1 < Q.b 1 := hy ▸ ha
  have hBC : Q.b 1 < Q.c 1 := hy ▸ hc
  have hslice := horizontal_slice_lower hAB hBC.le ha.le hy.le
  rw [Q.region] at hslice
  have hAbs := cutX_abs_diff_lower hAB (hAB.trans hBC) ha.le
  rw [Q.abs_det, ← hy, mul_div_mul_left _ _ (sub_pos.mpr ha).ne', hwidth] at hAbs
  have hin : betweenX (cutX Q.a Q.b y) (cutX Q.a Q.c y) ⊆ Icc L R := by
    intro x hx
    have hxS : x ∈ horizontalSlice S y := by rwa [hslice]
    rw [← hP]
    exact hsub hxS
  obtain ⟨hl,hr⟩ := betweenX_full_endpoints hin hAbs
  refine ⟨?_, ?_⟩
  · rw [hslice, betweenX, hl, hr]
  · intro x hx
    have hm : min (cutX Q.a Q.b y) (cutX Q.a Q.c y) < x := by
      rw [hl]
      exact hx.1
    have hM : x < max (cutX Q.a Q.b y) (cutX Q.a Q.c y) := by
      rw [hr]
      exact hx.2
    rw [← Q.region]
    exact horizontal_lower_strict_inside (Q.det_ne_zero hA) hAB hBC.le ha hy.le hc hm hM

private theorem disjoint_closed_of_regular {S T : Set Plane}
    (hd : Disjoint (interior S) (interior T)) (hT : closure (interior T) = T) :
    Disjoint (interior S) T := by
  have h : interior T ⊆ (interior S)ᶜ := by
    intro x hx hi
    exact (Set.disjoint_left.mp hd) hi hx
  have hy := closure_minimal h isOpen_interior.isClosed_compl
  rw [hT] at hy
  apply Set.disjoint_left.mpr
  intro x hs ht
  exact hy ht hs

private theorem abscissa_is_endpoint {S T : Set Plane} {x y L R : ℝ}
    (hx : x ∈ Icc L R) (hpt : pt x y ∈ T)
    (hin : ∀ z ∈ Ioo L R, pt z y ∈ interior S)
    (hd : Disjoint (interior S) T) :
    x=L ∨ x=R := by
  rcases lt_or_eq_of_le hx.1 with hL | hL
  · rcases lt_or_eq_of_le hx.2 with hR | hR
    · exact False.elim ((Set.disjoint_left.mp hd) (hin x ⟨hL,hR⟩) hpt)
    · exact Or.inr hR
  · exact Or.inl hL.symm

private theorem right_point_endpoint {p q L R : ℝ} (hLR : L ≤ R)
    (he : betweenX p q = Icc L R) :
    q=L ∨ q=R := by
  have hm : min p q = L := by
    have h₁ : min p q ∈ Icc L R := by rw [← he]; exact ⟨le_rfl,min_le_max⟩
    have h₂ : L ∈ betweenX p q := by rw [he]; exact ⟨le_rfl,hLR⟩
    exact le_antisymm h₂.1 h₁.1
  have hM : max p q = R := by
    have h₁ : max p q ∈ Icc L R := by rw [← he]; exact ⟨min_le_max,le_rfl⟩
    have h₂ : R ∈ betweenX p q := by rw [he]; exact ⟨hLR,le_rfl⟩
    exact le_antisymm h₁.2 h₂.2
  rcases le_total q p with h | h
  · exact Or.inl (by simpa only [min_eq_right h] using hm)
  · exact Or.inr (by simpa only [max_eq_right h] using hM)

/-- The three forced remaining height profiles and full seam crossing are
incompatible with the actual positions of the two reference slices. All
triangle vertices and x-coordinates remain in the original witness. -/
theorem profile_endpoint_contradiction {SU SD SX : Set Plane}
    (Qup : SortedYTriangle SU (6/5)) (Qdown : SortedYTriangle SD (6/5))
    (Qcross : SortedYTriangle SX (6/5))
    (hu : Qup.a 1 = 0 ∧ Qup.b 1 = 3/5 ∧ Qup.c 1 = 1)
    (hd : Qdown.a 1 = -1 ∧ Qdown.b 1 = -3/5 ∧ Qdown.c 1 = 0)
    (hx : Qcross.a 1 = -3/5 ∧ Qcross.b 1 = 0 ∧ Qcross.c 1 = 3/5)
    (hU : SU ⊆ P) (hD : SD ⊆ P) (hX : SX ⊆ P)
    (hUX : Disjoint (interior SU) (interior SX))
    (hDX : Disjoint (interior SD) (interior SX))
    (hSeam : horizontalSlice SX 0 = Icc 2 3) :
    False := by
  have hn : (6/5 : ℝ) ≠ 0 := by norm_num
  rcases hu with ⟨hu₁,hu₂,hu₃⟩
  rcases hd with ⟨hd₁,hd₂,hd₃⟩
  rcases hx with ⟨hx₁,hx₂,hx₃⟩
  obtain ⟨_, hUInt⟩ := entire_peak_slice Qup hn
    (y := (3/5 : ℝ)) (by norm_num [hu₁]) hu₂.symm (by norm_num [hu₃])
    hU reference_slice_pos_three_fifths (by norm_num [hu₁,hu₃])
  obtain ⟨_, hDInt⟩ := entire_peak_slice Qdown hn
    (y := (-3/5 : ℝ)) (by norm_num [hd₁]) hd₂.symm (by norm_num [hd₃])
    hD reference_slice_neg_three_fifths (by norm_num [hd₁,hd₃])
  have hReg : closure (interior SX) = SX := by
    rw [← Qcross.region]
    exact triangle_regular Qcross.a Qcross.b Qcross.c (Qcross.det_ne_zero hn)
  have hCmem : Qcross.c ∈ SX :=
    (congrArg (fun U : Set Plane => Qcross.c∈U) Qcross.region).mp
      (triangle_has_vertex Qcross.a Qcross.b Qcross.c 2)
  have hAmem : Qcross.a ∈ SX :=
    (congrArg (fun U : Set Plane => Qcross.a∈U) Qcross.region).mp
      (triangle_has_vertex Qcross.a Qcross.b Qcross.c 0)
  have hCpt : pt (Qcross.c 0) (3/5) = Qcross.c := by
    apply pt_ext <;> simp [hx₃]
  have hApt : pt (Qcross.a 0) (-3/5) = Qcross.a := by
    apply pt_ext <;> simp [hx₁]
  have hCutC : Qcross.c 0 ∈ Icc (6/5) (12/5) := by
    rw [← reference_slice_pos_three_fifths]
    change pt (Qcross.c 0) (3/5) ∈ P
    exact hCpt.symm ▸ hX hCmem
  have hCutA : Qcross.a 0 ∈ Icc 2 (16/5) := by
    rw [← reference_slice_neg_three_fifths]
    change pt (Qcross.a 0) (-3/5) ∈ P
    exact hApt.symm ▸ hX hAmem
  have hTop := abscissa_is_endpoint hCutC (hCpt.symm ▸ hCmem)
    hUInt (disjoint_closed_of_regular hUX hReg)
  have hBot := abscissa_is_endpoint hCutA (hApt.symm ▸ hAmem)
    hDInt (disjoint_closed_of_regular hDX hReg)
  have hMidAB : cutX Qcross.a Qcross.b 0 = Qcross.b 0 := by
    norm_num [cutX,hx₁,hx₂] <;> ring
  have hMidAC : cutX Qcross.a Qcross.c 0 = (Qcross.c 0 + Qcross.a 0)/2 := by
    norm_num [cutX,hx₁,hx₃] <;> ring
  have hh := horizontal_slice_lower (a:=Qcross.a) (b:=Qcross.b) (c:=Qcross.c)
    (y:=0) (by norm_num [hx₁,hx₂]) (by norm_num [hx₂,hx₃])
    (by norm_num [hx₁]) (by norm_num [hx₂])
  rw [Qcross.region, hSeam, hMidAB, hMidAC] at hh
  have hMid := right_point_endpoint (by norm_num : (2:ℝ) ≤ 3) hh.symm
  have hImpossible := Hex133777DirectSlice.endpoint_midpoint_impossible _ _ hTop hBot
  exact hMid.elim hImpossible.1 hImpossible.2

end Hex133777Geom

/- UniqueCrossing.lean -/

namespace Hex133777Geom

open Set

theorem SortedYTriangle.crosses_iff_extreme_heights {S : Set Plane} {a2 : ℝ}
    (Q : SortedYTriangle S a2) :
    TileCrosses S ↔ Q.a 1 < 0 ∧ 0 < Q.c 1 := by
  constructor
  · rintro ⟨⟨p,hp,hpneg⟩,⟨q,hq,hqpos⟩⟩
    have ha := (triangle_height_bounds Q.low_mid Q.mid_high (Q.region.symm ▸ hp)).1
    have hc := (triangle_height_bounds Q.low_mid Q.mid_high (Q.region.symm ▸ hq)).2
    exact ⟨ha.trans_lt hpneg,hqpos.trans_le hc⟩
  · rintro ⟨ha,hc⟩
    exact ⟨⟨Q.a,(congrArg (fun U : Set Plane => Q.a∈U) Q.region).mp
      (triangle_has_vertex Q.a Q.b Q.c 0),ha⟩,
      ⟨Q.c,(congrArg (fun U : Set Plane => Q.c∈U) Q.region).mp
        (triangle_has_vertex Q.a Q.b Q.c 2),hc⟩⟩

private theorem distinct_three_exhaust {i j k p : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    p=i ∨ p=j ∨ p=k := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hp := p.isLt
  simp only [Fin.ext_iff] at *
  omega

/-- The classified profiles leave precisely one crossing tile. This uses
the genuine reindexing of the three non-base tiles, not an extra geometric
assumption about tile adjacency. -/
theorem unique_crossing_of_forced_profiles {u v : Fin 5} (hne : u≠v)
    (T : Fin 5 → Set Plane) (Q : (i : Fin 5) → SortedYTriangle (T i) (6/5))
    (hU : ¬TileCrosses (T u)) (hD : ¬TileCrosses (T v))
    {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (ha : (Q (HexSlice.remainingIndex hne i)).a 1 = 0)
    (hc : (Q (HexSlice.remainingIndex hne j)).c 1 = 0)
    (hCross : (Q (HexSlice.remainingIndex hne k)).a 1 < 0 ∧
      0 < (Q (HexSlice.remainingIndex hne k)).c 1) :
    ∀ p : Fin 5, TileCrosses (T p) ↔ p = HexSlice.remainingIndex hne k := by
  intro p
  constructor
  · intro hp
    have hpu : p≠u := fun e => hU (e ▸ hp)
    have hpv : p≠v := fun e => hD (e ▸ hp)
    obtain ⟨q,hq⟩ := HexSlice.remainingIndex_surj hne ⟨hpu,hpv⟩
    rcases distinct_three_exhaust (p:=q) hij hik hjk with he | he | he
    · subst q
      have hh : TileCrosses (T (HexSlice.remainingIndex hne i)) := hq.symm ▸ hp
      have ht := ((Q (HexSlice.remainingIndex hne i)).crosses_iff_extreme_heights.mp hh).1
      exact False.elim ((lt_irrefl 0) (ha ▸ ht))
    · subst q
      have hh : TileCrosses (T (HexSlice.remainingIndex hne j)) := hq.symm ▸ hp
      have ht := ((Q (HexSlice.remainingIndex hne j)).crosses_iff_extreme_heights.mp hh).2
      exact False.elim ((lt_irrefl 0) (hc ▸ ht))
    · subst q
      exact hq.symm
  · intro he
    subst p
    exact (Q (HexSlice.remainingIndex hne k)).crosses_iff_extreme_heights.mpr hCross

theorem crossing_section_eq_Icc_of_unique {ι : Type*}
    (T : ι → Set Plane) (k : ι)
    (hUnique : ∀ i, TileCrosses (T i) ↔ i=k)
    (hSubset : horizontalSlice (T k) 0 ⊆ Icc 2 3)
    (hCover : ∀ x ∈ Icc (2:ℝ) 3, ∃ i, TileCrosses (T i) ∧ pt x 0 ∈ T i) :
    horizontalSlice (T k) 0 = Icc 2 3 := by
  apply Subset.antisymm hSubset
  intro x hx
  obtain ⟨i,hi,hix⟩ := hCover x hx
  have he := (hUnique i).mp hi
  exact he ▸ hix

end Hex133777Geom

/- PositiveCounterexample.lean -/

namespace Hex133777Geom

/-- The polygon supplied to the disk homeomorphism is definitionally the
same subset used by the area witnesses and the geometric extractor. -/
theorem disk_polygon_agrees : Hex133777.P = P := rfl

theorem hexagon_disk_and_small_spectra :
    Nonempty (P ≃ₜ Metric.closedBall (0 : Plane) 1) ∧
    OMA.S_mo_133777.HasEquidissection P 2 ∧
    OMA.S_mo_133777.HasEquidissection P 3 := by
  have hDisk : Nonempty (P ≃ₜ Metric.closedBall (0 : Plane) 1) := by
    rw [←disk_polygon_agrees]
    exact Hex133777.disk
  exact ⟨hDisk,hasTwo,hasThree⟩

theorem not_additive_of_noFive (h : ¬ OMA.S_mo_133777.HasEquidissection P 5) :
    ¬ (∀ Q : Set Plane, Nonempty (Q ≃ₜ Metric.closedBall (0 : Plane) 1) →
      ∀ (m n : ℕ), 0<m → 0<n →
        OMA.S_mo_133777.HasEquidissection Q m →
        OMA.S_mo_133777.HasEquidissection Q n →
        OMA.S_mo_133777.HasEquidissection Q (m+n)) := by
  intro hClaim
  obtain ⟨hDisk,hTwo,hThree⟩ := hexagon_disk_and_small_spectra
  exact h (hClaim P hDisk 2 3 (by decide) (by decide) hTwo hThree)

end Hex133777Geom

/- ExactDirectProof.lean -/

namespace Hex133777Geom

open Set

/-- Exact polygon exclusion by horizontal sections only; in particular
this proof does not enumerate subdivisions or assume edge-to-edge tilings. -/
theorem direct_no_five (h : OMA.S_mo_133777.HasEquidissection P 5) : False := by
  classical
  obtain ⟨w,hCover,hDisjoint,hArea⟩ := extract_ccw_start h
  let T : Fin 5 → OrientedTri := fun i =>
    ⟨w i 0,w i 1,w i 2,by rw [hArea i] <;> norm_num⟩
  have hCov : P = ⋃ i,(T i).region := hCover
  have hD : ∀ ⦃i j⦄, i≠j → Disjoint (interior (T i).region) (interior (T j).region) :=
    hDisjoint
  have hA : ∀ i, det3 (T i).a (T i).b (T i).c=6/5 := hArea
  obtain ⟨hSeam,u,v,hNe,ZU,ZD,hUW,hDW,hU,hV,hAbove,hBelow⟩ :=
    two_exposed_bases_with_seam T hCov hD hA
  let Q := seamModel T hA
  let id : Fin 3 → Fin 5 := fun i => (HexSlice.remainingIndex hNe i : Fin 5)
  have hId : Function.Injective id := HexSlice.remainingIndex_inj hNe
  have hBound (i : Fin 5) (p : Plane) (hp : p∈(T i).region) : -1≤p 1 ∧ p 1≤1 :=
    P_height_bounds (region_subset_from_cover T hCov i hp)
  have hPair : Pairwise fun i j : Fin 5 =>
      Disjoint (interior (T i).region) (interior (T j).region) :=
    fun _ _ h => hD h
  have hG := remaining_shapes_generic hNe Q hBound hCov hPair ZU ZD hUW hDW hU hV
  obtain ⟨i,j,k,hij,hik,hjk,hUp,hDown,hCross⟩ := HexSlice.forced_heights hG
  change (Q (id i)).a 1=0 ∧ (Q (id i)).b 1=3/5 ∧ (Q (id i)).c 1=1 at hUp
  change (Q (id j)).a 1= -1 ∧ (Q (id j)).b 1= -3/5 ∧ (Q (id j)).c 1=0 at hDown
  change (Q (id k)).a 1= -3/5 ∧ (Q (id k)).b 1=0 ∧ (Q (id k)).c 1=3/5 at hCross
  have hOnly : ∀ p : Fin 5, TileCrosses (T p).region ↔ p=id k :=
    unique_crossing_of_forced_profiles hNe (fun p => (T p).region) Q
      (not_crossing_of_above hAbove) (not_crossing_of_below hBelow)
      hij hik hjk hUp.1 hDown.2.2
      ⟨by rw [hCross.1] <;> norm_num,by rw [hCross.2.2] <;> norm_num⟩
  have hYes : TileCrosses (T (id k)).region := (hOnly (id k)).mpr rfl
  have hInside : horizontalSlice (T (id k)).region 0 ⊆ Icc 2 3 :=
    fun _ hx => crossing_seam_in_Icc (T (id k))
      (region_subset_from_cover T hCov (id k)) hYes hx
  have hCoverSeam : ∀ x∈Icc (2:ℝ) 3, ∃ l, TileCrosses (T l).region ∧ pt x 0∈(T l).region := by
    intro x hx
    rw [←hSeam] at hx
    exact mem_seam_crossing_union.mp hx
  have hActualSeam := crossing_section_eq_Icc_of_unique (fun l => (T l).region)
    (id k) hOnly hInside hCoverSeam
  exact profile_endpoint_contradiction (Q (id i)) (Q (id j)) (Q (id k)) hUp hDown hCross
    (region_subset_from_cover T hCov (id i)) (region_subset_from_cover T hCov (id j))
    (region_subset_from_cover T hCov (id k))
    (hD (fun h => hik (hId h))) (hD (fun h => hjk (hId h))) hActualSeam

theorem direct_not_additive :
    ¬ (∀ Q : Set Plane, Nonempty (Q ≃ₜ Metric.closedBall (0 : Plane) 1) →
      ∀ (m n : ℕ), 0 < m → 0 < n →
        OMA.S_mo_133777.HasEquidissection Q m →
        OMA.S_mo_133777.HasEquidissection Q n →
        OMA.S_mo_133777.HasEquidissection Q (m+n)) :=
  not_additive_of_noFive direct_no_five

end Hex133777Geom

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133777.main) :=
  Hex133777Geom.direct_not_additive
