import OMAStatements.S_mo_392789
import Mathlib

/-!
# Reduction of the entropy derivative estimate
Credit: @mwbimh

For a convex differentiable function, secants on [t/2,t] and [t,2t] enclose
the derivative at t. An O(t) error in the function-value expansion therefore
contributes only O(1) to these secants. This separates the spectral estimate
at the boundary from regularity on the open segment.
-/
namespace OMA.R_mo_392789_R1

open OMA.S_mo_392789 Set Matrix Finset
open scoped RealInnerProductSpace

/-- The kernel is constant on the open segment, where the entropy is differentiable. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun s : ℝ => spectralEntropy (A + s • (B-A))) t

/-- The first singular term in the values of the entropy at the boundary. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    ∃ M r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
      |spectralEntropy (A + t • (B-A)) - spectralEntropy A -
        kerProjTrace A B * t * Real.log t| ≤ M*t

theorem convex_segment {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ => spectralEntropy (A + t • (B-A))) := by
  let quad (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪A.toEuclideanLin v, v⟫
  let φ (x : ℝ) := x * Real.log x

  have eigenvec {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (j : Fin n) :
      A.toEuclideanLin (h.eigenvectorBasis j) = h.eigenvalues j • h.eigenvectorBasis j := by
    apply PiLp.ext
    intro i
    exact congrFun (h.mulVec_eigenvectorBasis j) i

  have quad_eigen {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (j : Fin n) :
      quad A (h.eigenvectorBasis j) = h.eigenvalues j := by
    dsimp only [quad]
    rw [eigenvec h, real_inner_smul_left, real_inner_self_eq_norm_sq,
      h.eigenvectorBasis.orthonormal.1 j]
    ring

  have quad_expansion {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
      quad A v = ∑ j, ⟪h.eigenvectorBasis j,v⟫^2 * h.eigenvalues j := by
    unfold quad
    nth_rw 1 [← h.eigenvectorBasis.sum_repr' v]
    simp only [map_sum, map_smul, eigenvec h, sum_inner, real_inner_smul_left]
    apply sum_congr rfl
    intro j _
    ring

  have quad_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ quad A v := by
    rw [quad_expansion h.1]
    exact sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (h.eigenvalues_nonneg j))

  have peierls {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef)
      (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
      ∑ i, φ (quad A (b i)) ≤ spectralEntropy A := by
    have row (i : Fin n) : ∑ j, ⟪h.1.eigenvectorBasis j,b i⟫^2 = 1 := by
      rw [h.1.eigenvectorBasis.sum_sq_inner_right, b.orthonormal.1]; norm_num
    have col (j : Fin n) : ∑ i, ⟪h.1.eigenvectorBasis j,b i⟫^2 = 1 := by
      rw [b.sum_sq_inner_left, h.1.eigenvectorBasis.orthonormal.1]; norm_num
    calc
      ∑ i, φ (quad A (b i)) ≤ ∑ i, ∑ j, ⟪h.1.eigenvectorBasis j,b i⟫^2 * φ (h.1.eigenvalues j) := by
        apply sum_le_sum
        intro i _
        rw [quad_expansion h.1]
        exact Real.convexOn_mul_log.map_sum_le (fun j _ => sq_nonneg _) (row i) (fun j _ => h.eigenvalues_nonneg j)
      _ = spectralEntropy A := by
        rw [sum_comm, spectralEntropy, dif_pos h.1]
        simp_rw [← sum_mul, col, one_mul]; rfl

  have quad_comb (A B : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
      quad (a • A + b • B) v = a * quad A v + b * quad B v := by
    simp [quad, map_add, map_smul, inner_add_left, real_inner_smul_left]

  have entropy_comb {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
      spectralEntropy (a • A + b • B) ≤ a * spectralEntropy A + b * spectralEntropy B := by
    let C := a • A + b • B
    have hC : C.PosSemidef := (hA.smul ha).add (hB.smul hb)
    let v := hC.1.eigenvectorBasis
    have he : spectralEntropy C = ∑ i, φ (quad C (v i)) := by
      rw [spectralEntropy, dif_pos hC.1]
      simp only [v, quad_eigen, φ]
    change spectralEntropy C ≤ _
    rw [he]
    calc
      _ ≤ ∑ i, (a * φ (quad A (v i)) + b * φ (quad B (v i))) := by
        apply sum_le_sum
        intro i _
        rw [show C = _ from rfl, quad_comb]
        exact Real.convexOn_mul_log.2 (quad_nonneg hA _) (quad_nonneg hB _) ha hb hs
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (peierls hA v) ha)
          (mul_le_mul_of_nonneg_left (peierls hB v) hb)

  let F := fun t : ℝ => A + t • (B-A)
  have hp (t : ℝ) (ht : t ∈ Set.Icc 0 1) : (F t).PosSemidef := by
    have h : F t = (1-t) • A + t • B := by dsimp [F]; module
    rw [h]; exact (hA.smul (sub_nonneg.mpr ht.2)).add (hB.smul ht.1)
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hs
  change spectralEntropy (F (a*x+b*y)) ≤ _
  have he : F (a*x+b*y) = a • F x + b • F y := by
    rw [show b = 1-a by linarith only [hs]]
    dsimp [F]; module
  rw [he]; exact entropy_comb (hp x hx) (hp y hy) ha hb hs

/-- Use two secants to differentiate the leading logarithmic term with a bounded error. -/
theorem entropy_secants {f : ℝ → ℝ} {c M r : ℝ} (hr : 0 < r)
    (hc : ConvexOn ℝ (Set.Icc 0 1) f)
    (hd : ∀ x ∈ Set.Ioo 0 1, DifferentiableAt ℝ f x)
    (he : ∀ x : ℝ, 0 < x → x < r → |f x - f 0 - c*x*Real.log x| ≤ M*x) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → |deriv f x - c*Real.log x| ≤ C := by
  refine ⟨3*M + 2*|c * Real.log 2|, min r 1 / 2, by positivity, ?_⟩
  intro x hx hδ
  have xr : 2*x < r := by linarith [min_le_left r (1:ℝ)]
  have x1 : 2*x < 1 := by linarith [min_le_right r (1:ℝ)]
  have hleft := hc.slope_le_deriv (x := x/2) (y := x) ⟨by positivity, by linarith⟩
    ⟨hx.le, by linarith⟩ (by linarith) (hd x ⟨hx, by linarith⟩)
  have hright := hc.deriv_le_slope (x := x) (y := 2*x) ⟨hx.le, by linarith⟩
    ⟨by positivity, x1.le⟩ (by linarith) (hd x ⟨hx, by linarith⟩)
  rw [slope_def_field, div_le_iff₀ (by linarith)] at hleft
  rw [slope_def_field, le_div_iff₀ (by linarith)] at hright
  have hl := abs_le.mp (he (x/2) (by positivity) (by linarith))
  have hm := abs_le.mp (he x hx (by linarith))
  have hu := abs_le.mp (he (2*x) (by positivity) xr)
  rw [Real.log_div hx.ne' (by norm_num)] at hl
  rw [Real.log_mul (by norm_num) hx.ne'] at hu
  have hlow : c*Real.log x+c*Real.log 2-3*M ≤ deriv f x := by
    apply le_of_mul_le_mul_right (a := x) _ hx
    linarith only [hl.2, hm.1, hleft]
  have hhigh : deriv f x ≤ c*Real.log x+2*(c*Real.log 2)+3*M := by
    apply le_of_mul_le_mul_right (a := x) _ hx
    linarith only [hm.2, hu.2, hm.1, hright]
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le (c * Real.log 2), le_abs_self (c * Real.log 2),
    abs_nonneg (c * Real.log 2)]


theorem main : H1 → H2 → type_of% @OMA.S_mo_392789.main := by
  intro hd he n A B hA hB hA₁ hB₁
  obtain ⟨M,r,hr,h⟩ := he n A B hA hB hA₁ hB₁
  apply entropy_secants (M := M) hr (convex_segment hA hB) (hd n A B hA hB hA₁ hB₁)
  simpa using h

end OMA.R_mo_392789_R1
