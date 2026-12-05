import OMAStatements.S_mo_494956

namespace OMA.S_mo_494956

/-- Right multiplications by a centrally independent family satisfy no nonzero
finite relation, even with coefficients in the whole division ring. -/
private theorem right_mul_relation {D ι : Type*} [DivisionRing D] (v : ι → D)
    (hv : LinearIndependent (Subring.center D) v) (s : Finset ι) (c : ι → D)
    (hc : ∀ x : D, ∑ j ∈ s, c j * x * v j = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    intro i hi
    by_contra hci
    let a : ι → D := fun j => (c i)⁻¹ * c j
    have hai : a i = 1 := inv_mul_cancel₀ hci
    have ha (x : D) : ∑ j ∈ s, a j * x * v j = 0 := by
      simpa only [a, Finset.mul_sum, mul_assoc, mul_zero] using
        congrArg (fun z => (c i)⁻¹ * z) (hc x)
    have hcenter (j : ι) (hj : j ∈ s) : a j ∈ Subring.center D := by
      rw [Subring.mem_center_iff]
      intro t
      let e : ι → D := fun k => a k * t - t * a k
      have hei : e i = 0 := by simp [e, hai]
      have he (x : D) : ∑ k ∈ s, e k * x * v k = 0 := by
        calc
          _ = (∑ k ∈ s, a k * (t * x) * v k) - t * (∑ k ∈ s, a k * x * v k) := by
            simp only [e, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
          _ = 0 := by rw [ha (t * x), ha x, mul_zero, sub_zero]
      have hsmall (x : D) : ∑ k ∈ s.erase i, e k * x * v k = 0 := by
        have hsum := Finset.sum_erase_add s (fun k => e k * x * v k) hi
        simpa only [hei, zero_mul, add_zero, he x] using hsum
      have hej : e j = 0 := by
        by_cases hji : j = i
        · simpa only [hji] using hei
        · exact ih (s.erase i) (Finset.erase_ssubset hi) e hsmall j
            (Finset.mem_erase.mpr ⟨hji, hj⟩)
      exact (sub_eq_zero.mp hej).symm
    let z : ι → Subring.center D := fun j => if hj : j ∈ s then ⟨a j, hcenter j hj⟩ else 0
    have hz : ∑ j ∈ s, z j • v j = 0 := by
      convert ha 1 using 1
      apply Finset.sum_congr rfl
      intro j hj
      simp [z, hj, Subring.smul_def, smul_eq_mul]
    have hzi := (linearIndependent_iff'.mp hv) s z hz i hi
    have hzival := congrArg (fun y : Subring.center D => (y : D)) hzi
    simp [z, hi, hai] at hzival

/-- Finite left dimension over a commutative subfield forces finite central dimension. -/
private theorem finite_over_center {D : Type*} [DivisionRing D] (F : Subfield D)
    (hcomm : IsMulCommutative F) [Module.Finite F D] :
    Module.Finite (Subring.center D) D := by
  let _ : Field F :=
    { (inferInstance : DivisionRing F) with
      mul_comm := hcomm.is_comm.comm }
  let basis := Module.Free.chooseBasis (Subring.center D) D
  have independent : LinearIndependent F (fun i => LinearMap.mulRight F (basis i)) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    apply Subtype.ext
    apply right_mul_relation basis basis.linearIndependent s (fun j => (c j : D)) _ i hi
    intro x
    have hx := congrArg (fun f : D →ₗ[F] D => f x) hc
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.mulRight_apply,
      LinearMap.zero_apply, Subfield.smul_def, smul_eq_mul, mul_assoc] using hx
  let _ := independent.finite
  exact Module.Finite.of_basis basis

/-- Commutativity is preserved by reversing multiplication. -/
private theorem oppositeSubfield_commutative {D : Type*} [DivisionRing D]
    (F : Subfield D) (hcomm : IsMulCommutative F) : IsMulCommutative (oppositeSubfield F) := by
  constructor
  constructor
  intro a b
  let a' : F := ⟨(a : Dᵐᵒᵖ).unop, a.property⟩
  let b' : F := ⟨(b : Dᵐᵒᵖ).unop, b.property⟩
  apply Subtype.ext
  apply MulOpposite.unop_injective
  exact congrArg (fun x : F => (x : D)) (hcomm.is_comm.comm b' a')

/-- Reversing a division ring preserves finiteness over its center. -/
private theorem finite_over_center_of_opposite {D : Type*} [DivisionRing D]
    [Module.Finite (Subring.center Dᵐᵒᵖ) Dᵐᵒᵖ] : Module.Finite (Subring.center D) D := by
  let e := (Subring.centerToMulOpposite (R := D)).symm
  let unop : Dᵐᵒᵖ →ₛₗ[e.toRingHom] D :=
    { toFun := MulOpposite.unop
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro z x
        change x.unop * (e z : D) = (e z : D) * x.unop
        exact Subring.mem_center_iff.mp (e z).property x.unop }
  exact Module.Finite.of_surjective unop MulOpposite.unop_surjective

end OMA.S_mo_494956

open OMA.S_mo_494956 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_494956.main) := by
  intro h
  obtain ⟨_, _, D, d, F, hmax, hdim, hinfinite⟩ := h
  let _ := d
  apply hinfinite
  rcases hdim with ⟨hfinite, _⟩ | ⟨hfinite, _⟩
  · let _ := hfinite
    exact finite_over_center F hmax.prop
  · let _ := hfinite
    have := finite_over_center (oppositeSubfield F) (oppositeSubfield_commutative F hmax.prop)
    exact finite_over_center_of_opposite
