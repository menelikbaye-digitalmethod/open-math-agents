import OMAStatements.S_mo_253719
import Mathlib
namespace OMA.S_mo_253719
variable {Q : Type*} [Ring Q] [IsDomain Q] {R : Subring Q} {X : Submonoid R}
private theorem admiss {F : X → Ideal R} {S : Subring Q} (H : Realizes R X S F)
    (hu : ∀ x : X, IsUnit (x.val : Q)) : Admissible R X F := by
  refine ⟨fun x => (H.2 x _).2 ⟨1,S.one_mem,one_mul _⟩, ?_, ?_⟩
  · intro x z t a e
    have E := congrArg (fun r : R => (r : Q)) e
    change (x.val : Q) * (t : Q) = (z.val : Q) at E
    constructor
    · intro ha
      obtain ⟨s,hs,eq⟩ := (H.2 x a).1 ha
      exact (H.2 z _).2 ⟨s,hs,by rw [← E, ← mul_assoc,eq]; rfl⟩
    · intro ha
      obtain ⟨s,hs,eq⟩ := (H.2 z _).1 ha
      have ht : (t : Q) ≠ 0 := by
        intro h
        exact (hu z).ne_zero (by rw [← E,h,mul_zero])
      apply (H.2 x a).2
      exact ⟨s,hs,mul_right_cancel₀ ht (by rw [mul_assoc,E]; exact eq)⟩
  · intro x y u a b v ha hb eq
    obtain ⟨p,hp,ep⟩ := (H.2 x a).1 ha
    obtain ⟨q,hq,eq'⟩ := (H.2 y b).1 hb
    have E := congrArg (fun r : R => (r : Q)) eq
    change (b : Q) * (u.val : Q) = (x.val : Q) * (v : Q) at E
    apply (H.2 (y*u) _).2
    refine ⟨p*q,S.mul_mem hp hq,?_⟩
    change p*q*((y.val : Q)*(u.val : Q)) = (a : Q)*(v : Q)
    rw [mul_assoc,← mul_assoc q,eq',E,← mul_assoc,ep]
private def num (S : Subring Q) (h : R ≤ S) (x : X) : Ideal R where
  carrier := {a | ∃ s ∈ S, s*(x.val : Q)=(a : Q)}
  zero_mem' := ⟨0,S.zero_mem,zero_mul _⟩
  add_mem' := by rintro a b ⟨p,hp,ep⟩ ⟨q,hq,eq⟩; exact ⟨_,S.add_mem hp hq,by rw [add_mul,ep,eq]; rfl⟩
  smul_mem' := by rintro a b ⟨q,hq,eq⟩; exact ⟨_,S.mul_mem (h a.property) hq,by rw [mul_assoc,eq]; rfl⟩
end OMA.S_mo_253719
open OMA.S_mo_253719 in
theorem OMA.solution : type_of% @OMA.S_mo_253719.main := by
  intro Q _ _ R X hu hf hc ho
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro F
    constructor
    · intro A
      let P := fun q : Q => ∃ (x : X) (a : R), a ∈ F x ∧ q*(x.val : Q)=(a : Q)
      have rep (q : Q) (x : X) (a : R) (eq : q*(x.val : Q)=(a : Q)) : P q ↔ a ∈ F x := by
        refine ⟨?_,fun h => ⟨x,a,h,eq⟩⟩
        rintro ⟨y,b,hb,eb⟩
        obtain ⟨z,t,s,et,es⟩ := hc x y
        apply (A.2.1 x z t a et).2
        have E : a*t=b*s := by
          apply Subtype.ext
          change (a : Q)*(t : Q)=(b : Q)*(s : Q)
          rw [← eq,← eb,mul_assoc,mul_assoc]
          exact congrArg (q * ·) (congrArg (fun r : R => (r : Q)) (et.trans es.symm))
        rw [E]; exact (A.2.1 y z s b es).1 hb
      let T : Subring Q := {
        carrier := P
        zero_mem' := ⟨1,0,(F 1).zero_mem,zero_mul _⟩
        one_mem' := ⟨1,1,A.1 1,one_mul _⟩
        neg_mem' := by rintro q ⟨x,a,ha,eq⟩; exact ⟨x,-a,(F x).neg_mem ha,by rw [neg_mul,eq]; rfl⟩
        add_mem' := by
          rintro p q ⟨x,a,ha,ep⟩ ⟨y,b,hb,eq⟩
          obtain ⟨z,t,s,et,es⟩ := hc x y
          have expand (k : Q) (w : X) (d l : R) (e : k*(w.val : Q)=(d : Q)) (el : w.val*l=z.val) : k*(z.val : Q)=(d*l : R) := by
            rw [← el]; change k*((w.val : Q)*(l : Q))=(d : Q)*(l : Q); rw [← mul_assoc,e]
          exact ⟨z,_,(F z).add_mem ((A.2.1 x z t a et).1 ha) ((A.2.1 y z s b es).1 hb),by rw [add_mul,expand p x a t ep et,expand q y b s eq es]; rfl⟩
        mul_mem' := by
          rintro p q ⟨x,a,ha,ep⟩ ⟨y,b,hb,eq⟩
          obtain ⟨u,v,ev⟩ := ho x b
          refine ⟨y*u,a*v,A.2.2 x y u a b v ha hb ev,?_⟩
          change p*q*((y.val : Q)*(u.val : Q))=(a : Q)*(v : Q)
          have E := congrArg (fun r : R => (r : Q)) ev
          change (b : Q)*(u.val : Q)=(x.val : Q)*(v : Q) at E
          rw [mul_assoc,← mul_assoc q,eq,E,← mul_assoc,ep] }
      refine ⟨T,⟨?_,?_⟩,?_⟩
      · intro a ha
        exact ⟨1,⟨a,ha⟩,by simpa using (F 1).mul_mem_left (⟨a,ha⟩ : R) (A.1 1),mul_one _⟩
      · intro x a
        obtain ⟨u,eu⟩ := hu x
        let q := (a : Q)*(↑u⁻¹ : Q)
        have e : q*(x.val : Q)=(a : Q) := by simp [q,← eu,mul_assoc]
        refine ⟨fun ha => ⟨q,(rep q x a e).2 ha,e⟩,?_⟩
        rintro ⟨s,hs,es⟩; exact (rep s x a es).1 hs
      · intro S H
        ext q
        obtain ⟨x,a,e⟩ := hf q
        change q ∈ S ↔ P q
        rw [rep q x a e,H.2]
        exact ⟨fun h => ⟨q,h,e⟩,by rintro ⟨s,hs,es⟩; rwa [← mul_right_cancel₀ (hu x).ne_zero (es.trans e.symm)]⟩
    · rintro ⟨S,H,-⟩; exact admiss H hu
  · intro S h
    refine ⟨num S h,⟨h,fun _ _ => Iff.rfl⟩,?_⟩
    intro F H; funext x; ext a; exact H.2 x a
  · intro S h
    letI := (Subring.inclusion h).toModule
    intro _ _
    letI : IsScalarTower R S S := ⟨fun r a b => mul_assoc ((Subring.inclusion h) r) a b⟩
    exact ⟨isNoetherian_of_tower R (inferInstance : IsNoetherian R S),inferInstance⟩
  · intro S F H
    constructor
    · rintro rfl x a ha
      obtain ⟨r,hr,e⟩ := (H.2 x a).1 ha
      exact ⟨⟨r,hr⟩,Subtype.ext e.symm⟩
    · intro D; apply le_antisymm _ H.1; intro q hq
      obtain ⟨x,a,e⟩ := hf q
      obtain ⟨r,er⟩ := D x a ((H.2 x a).2 ⟨q,hq,e⟩)
      have E : q=(r : Q) := mul_right_cancel₀ (hu x).ne_zero (e.trans (congrArg (fun b : R => (b : Q)) er))
      rw [E]; exact r.property
