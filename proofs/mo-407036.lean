import OMAStatements.S_mo_407036
import Mathlib
open OMA.S_mo_407036 CliffordAlgebra
private theorem memMap {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {Q : QuadraticForm ℝ V} {P : QuadraticForm ℝ W} (f : Q →qᵢ P) {x} (hx : x ∈ SpinSub Q) : map f x ∈ SpinSub P := by
  induction hx using Submonoid.closure_induction with
  | mem z h => obtain ⟨u,v,hu,hv,rfl⟩ := h; apply Submonoid.subset_closure; exact ⟨f u,f v,by simpa using hu,by simpa using hv,by simp⟩
  | one => simp
  | mul a b ha hb ia ib => simpa using (SpinSub P).mul_mem ia ib
 theorem OMA.solution : type_of% @OMA.S_mo_407036.main := by
  intro n m hn hm
  let Q := eucl n
  let P := eucl m
  let L := map (left Q P)
  let R := map (right Q P)
  let A := fun (u : Fin n → ℝ) => ι (Q.prod P) (u,0)
  let B := fun (v : Fin m → ℝ) => ι (Q.prod P) (0,v)
  have anti u v : A u * B v = -(B v * A u) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [A,B,QuadraticMap.polar,QuadraticMap.prod_apply] using (ι_mul_ι_add_swap (Q := Q.prod P) (u,0) (0,v))
  have pairComm u s v : Commute (A u * A s) (B v) := by
    show A u * A s * B v = B v * (A u * A s)
    rw [mul_assoc, anti, mul_neg, ← mul_assoc, anti, neg_mul, neg_neg, mul_assoc]
  have cross {x y} (hx : x ∈ SpinSub Q) (hy : y ∈ SpinSub P) : Commute (L x) (R y) := by
    induction hx using Submonoid.closure_induction with
    | one => simp
    | mul a b ha hb ia ib => simpa using ia.mul_left ib
    | mem z h =>
      obtain ⟨u,s,hu,hs,rfl⟩ := h
      induction hy using Submonoid.closure_induction with
      | one => simp
      | mul a b ha hb ia ib => simpa using ia.mul_right ib
      | mem z h =>
        obtain ⟨v,t,hv,ht,rfl⟩ := h
        simp only [L,R,map_mul,map_apply_ι]
        change Commute (A u * A s) (B v * B t)
        exact (pairComm u s v).mul_right (pairComm u s t)
  let f : (SpinSub Q × SpinSub P) →* SpinSub (Q.prod P) := { toFun := fun z => ⟨L z.1.val * R z.2.val, (SpinSub _).mul_mem (memMap _ z.1.property) (memMap _ z.2.property)⟩, map_one' := by apply Subtype.ext; simp, map_mul' := by intro a b; apply Subtype.ext; change L (a.1.val * b.1.val) * R (a.2.val * b.2.val) = _; rw [map_mul,map_mul]; exact (cross b.1.property a.2.property).mul_mul_mul_comm _ _ }
  let g : Spin Q × Spin P →* (SpinSub Q × SpinSub P)ˣ := { toFun := fun z => ⟨(z.1.val,z.2.val),(z.1.inv,z.2.inv),by ext <;> simp,by ext <;> simp⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact ⟨(Units.map f).comp g, fun _ _ => rfl⟩
