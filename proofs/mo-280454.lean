import OMAStatements.S_mo_280454
import Mathlib
open OMA.S_mo_280454 Set
open scoped Topology
 theorem OMA.solution : type_of% @OMA.S_mo_280454.main := by
  intro n ι F d hF
  let S := {x : V n | ‖x‖ = 1 ∧ ∀ i, MvPolynomial.eval x (F i) = 0}
  have hc (p : MvPolynomial (Fin (n+1)) ℂ) : Continuous (fun x : V n => MvPolynomial.eval x p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa using (continuous_const : Continuous (fun _ : V n => a))
    | add p q hp hq => simpa using hp.fun_add hq
    | mul_X p i hp => simpa using hp.fun_mul (continuous_apply i)
  have hclosed : IsClosed S := by
    change IsClosed ({x : V n | ‖x‖ = 1} ∩ {x : V n | ∀ i, MvPolynomial.eval x (F i) = 0})
    apply (isClosed_eq continuous_norm continuous_const).inter
    have e : {x : V n | ∀ i, MvPolynomial.eval x (F i) = 0} = ⋂ i, {x | MvPolynomial.eval x (F i) = 0} := by ext; simp
    rw [e]
    exact isClosed_iInter (fun i => isClosed_eq (hc (F i)) continuous_const)
  have hcompact : IsCompact S := (isCompact_closedBall (0 : V n) 1).of_isClosed_subset hclosed (by intro x hx; simp [Metric.mem_closedBall, dist_zero_right, hx.1])
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hcompact
  let lift : S → NZ n := fun x => ⟨x.val, by intro e; have h := x.property.1; simp [e] at h⟩
  have hl : Continuous lift := continuous_subtype_val.subtype_mk _
  have hr := (isCompact_univ (X := S)).image ((continuous_quot_mk (r := rel n)).comp hl)
  convert hr using 1
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    let c : ℂ := (‖x.val‖ : ℂ)⁻¹
    have hn := norm_pos_iff.mpr x.property
    have hc0 : c ≠ 0 := by simp [c, hn.ne']
    have hs : c • x.val ∈ S := by
      constructor
      · simp [norm_smul, c, hn.ne']
      · intro i; rw [hF, hx i, mul_zero]
    exact ⟨⟨_,hs⟩, trivial, (Quot.sound (show rel n x (lift ⟨_,hs⟩) from ⟨c,hc0,rfl⟩)).symm⟩
  · rintro ⟨x,-,rfl⟩
    exact ⟨lift x,x.property.2,rfl⟩
