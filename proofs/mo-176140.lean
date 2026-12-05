import OMAStatements.S_mo_176140

namespace CliffordNorm

open OMA.S_mo_176140
open scoped TensorProduct
open Set

lemma continuous_of_formal_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T U : E →ₗ[ℂ] E)
    (h : ∀ x y, inner ℂ (T x) y = inner ℂ x (U y)) : Continuous T := by
  apply T.continuous_of_isClosed_graph
  have heq : (T.graph : Set (E × E)) =
      ⋂ y : E, {p : E × E | inner ℂ p.2 y = inner ℂ p.1 (U y)} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq]
    change p.2 = T p.1 ↔ _
    constructor
    · intro hp y
      rw [hp, h]
    · intro hp
      exact ext_inner_right ℂ (fun y => (hp y).trans (h _ _).symm)
  rw [heq]
  exact isClosed_iInter fun y => isClosed_eq
    (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)

lemma norm_unique {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (n : RingNorm A) (hn : IsCStarNorm n) (a : A) :
    n a = Real.sqrt (spectralRadius ℂ (star a * a)).toReal := by
  let _ : NormedRing A := n.toNormedRing
  let _ : NormedAlgebra ℂ A :=
    { (inferInstance : Algebra ℂ A) with norm_smul_le := hn.1 }
  let _ : CompleteSpace A := hn.2.1
  let _ : CStarRing A := hn.2.2
  let _ : CStarAlgebra A := {
    toNormedRing := n.toNormedRing
    toStarRing := ‹StarRing A›
    toCompleteSpace := hn.2.1
    toCStarRing := hn.2.2
    toNormedAlgebra := ‹NormedAlgebra ℂ A›
    toStarModule := ‹StarModule ℂ A› }
  exact (CStarAlgebra.sqrt_toReal_spectralRadius_star_mul_self_eq_norm a).symm

lemma pullback_norm {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] [StarRing B] [CStarRing B] [CompleteSpace B]
    (f : A →ₐ[ℂ] B) (hf : Function.Injective f) (hclosed : IsClosed (range f))
    (hstar : ∀ a, f (star a) = star (f a)) :
    ∃ n : RingNorm A, IsCStarNorm n := by
  let _ : NormedRing A := NormedRing.induced A B f hf
  let n := NormedRing.toRingNorm A
  let _ : NormedRing A := n.toNormedRing
  have hiso : Isometry f := by
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    rfl
  refine ⟨n, ?_, hiso.isUniformInducing.completeSpace hclosed.isComplete, ?_⟩
  · intro z a
    change ‖f (z • a)‖ ≤ ‖z‖ * ‖f a‖
    rw [map_smul]
    exact norm_smul_le z (f a)
  · refine ⟨fun a => ?_⟩
    change ‖f a‖ * ‖f a‖ ≤ ‖f (star a * a)‖
    rw [map_mul, hstar]
    exact CStarRing.norm_mul_self_le (f a)

lemma clifford_star_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) (z : ℂ) (a : ComplexClifford g) :
    star (z • a) = star z • star a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change star ((z * x) ⊗ₜ[ℝ] y) = star z • star (x ⊗ₜ[ℝ] y)
    rw [TensorProduct.star_tmul, TensorProduct.star_tmul, star_mul, mul_comm (star x)]
    rfl
  | add x y hx hy => simp [smul_add, star_add, hx, hy]

theorem solve : type_of% @OMA.S_mo_176140.main := by
  intro V _ _ g _ τ
  let C := ComplexClifford g
  let _ : StarModule ℂ C := ⟨clifford_star_smul g⟩
  let _ : InnerProductSpace.Core ℂ C := τ.core
  let _ : NormedAddCommGroup C := τ.core.toNormedAddCommGroup
  let _ : NormedSpace ℂ C := InnerProductSpace.Core.toNormedSpace
  let _ : InnerProductSpace ℂ C := InnerProductSpace.ofCore inferInstance
  let _ : CompleteSpace C := τ.complete
  have hinner (a b : C) : inner ℂ a b = τ.trace (star a * b) := τ.inner_eq a b
  let L (a : C) : C →ₗ[ℂ] C := Algebra.lmul ℂ C a
  let R (a : C) : C →ₗ[ℂ] C := LinearMap.mulRight ℂ a
  have hL (a x y : C) : inner ℂ (L a x) y = inner ℂ x (L (star a) y) := by
    simp only [hinner]
    change τ.trace (star (a * x) * y) = τ.trace (star x * (star a * y))
    rw [star_mul, mul_assoc]
  have hR (a x y : C) : inner ℂ (R a x) y = inner ℂ x (R (star a) y) := by
    simp only [hinner]
    change τ.trace (star (x * a) * y) = τ.trace (star x * (y * star a))
    rw [star_mul, mul_assoc, τ.cyclic (star a), mul_assoc]
  let Lc (a : C) : C →L[ℂ] C := ⟨L a, continuous_of_formal_adjoint _ _ (hL a)⟩
  let Rc (a : C) : C →L[ℂ] C := ⟨R a, continuous_of_formal_adjoint _ _ (hR a)⟩
  let f : C →ₐ[ℂ] (C →L[ℂ] C) :=
    { toFun := Lc
      map_one' := by ext x; exact one_mul x
      map_mul' := fun x y => by ext z; exact mul_assoc x y z
      map_zero' := by ext x; exact zero_mul x
      map_add' := fun x y => by ext z; exact add_mul x y z
      commutes' := fun z => by ext x; exact Algebra.smul_def z x |>.symm }
  have hf : Function.Injective f := by
    intro x y h
    have hh := congrArg (fun k : C →L[ℂ] C => k 1) h
    change x * 1 = y * 1 at hh
    simpa using hh
  have hstar (a : C) : f (star a) = star (f a) := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change inner ℂ (L (star a) x) y = inner ℂ x (L a y)
    rw [hL, star_star]
  have hclosed : IsClosed (range f) := by
    have heq : range f = ⋂ x : C, {T : C →L[ℂ] C | T x = Rc x (T 1)} := by
      ext T
      simp only [mem_range, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨a, rfl⟩ x
        change a * x = (a * 1) * x
        rw [mul_one]
      · intro h
        refine ⟨T 1, ContinuousLinearMap.ext fun x => ?_⟩
        exact (h x).symm
    rw [heq]
    exact isClosed_iInter fun x => isClosed_eq
      (ContinuousLinearMap.apply ℂ C x).continuous
      ((Rc x).continuous.comp (ContinuousLinearMap.apply ℂ C 1).continuous)
  obtain ⟨n, hn⟩ := pullback_norm f hf hclosed hstar
  refine ⟨n, hn, fun m hm => RingNorm.ext fun a => ?_⟩
  rw [norm_unique m hm, norm_unique n hn]

end CliffordNorm

theorem OMA.solution : type_of% @OMA.S_mo_176140.main := by
  exact CliffordNorm.solve
