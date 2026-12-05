import OMAStatements.S_mo_257853
import Mathlib
open OMA.S_mo_257853
private theorem finIndexHEq {m n : ℕ} (i : Fin m) (j : Fin n) (h : m = n) (v : i.val = j.val) : HEq i j := by subst n; exact heq_of_eq (Fin.ext v)
private def Stable {n} {X : Type} (f : X → G n) := ∀ g t : G n, Nat.card {x // f x = g*t*g⁻¹} = Nat.card {x // f x = t}
private noncomputable def liftE {n} {X : Type} [Finite X] {f : X → G n} (h : Stable f) (g : G n) : X ≃ X := by
  classical
  let c : G n ≃ G n := (MulAut.conj g).toEquiv
  letI := Fintype.ofFinite X
  exact (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongr c (fun t => Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact (h g t).symm))).trans (Equiv.sigmaFiberEquiv f))
private theorem lift_spec {n} {X : Type} [Finite X] {f : X → G n} (h : Stable f) (g : G n) (x : X) : f (liftE h g x) = g*f x*g⁻¹ := by classical
  letI := Fintype.ofFinite X
  let e : {y // f y = f x} ≃ {y // f y = g*f x*g⁻¹} := Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact (h g (f x)).symm)
  exact (e ⟨x,rfl⟩).property
private theorem pairStable {n} {X Y : Type} [Finite X] [Finite Y] {f : X → G n} {j : Y → G n} (hf : Stable f) (hj : Stable j) : Stable (fun z : X × Y => f z.1 * j z.2) := by
  intro g t
  let e := (liftE hf g).prodCongr (liftE hj g)
  apply Nat.card_congr
  apply Equiv.symm
  apply e.subtypeEquiv
  intro z
  change f z.1 * j z.2 = t ↔ f (liftE hf g z.1) * j (liftE hj g z.2) = g*t*g⁻¹
  rw [lift_spec hf, lift_spec hj]
  simp [mul_assoc]; rw [← mul_assoc, mul_right_cancel_iff]
private abbrev good {n} (X Y : Family n) := {z : X.carrier × Y.carrier // X.bound z.1 ≤ Y.bound z.2}
private def v {n} (X Y : Family n) (z : good X Y) := X.prod z.val.1 * Y.prod z.val.2
private theorem splitCount {n} (k p : ℕ) (t : G n) : Nat.card {z : (strict n k).carrier × (weak n (p+1)).carrier // (strict n k).prod z.1 * (weak n (p+1)).prod z.2 = t} = Nat.card {z // v (strict n k) (weak n (p+1)) z = t} + Nat.card {z // v (strict n (k+1)) (weak n p) z = t} := by
  classical
  rw [← Nat.card_sum]
  apply Nat.card_congr
  refine { toFun := fun ⟨⟨x,⟨⟨a,y⟩,hay⟩⟩,ht⟩ => if h : (strict n k).bound x ≤ key a then Sum.inl ⟨⟨(x,⟨(a,y),hay⟩),h⟩,ht⟩ else Sum.inr ⟨⟨(⟨(x,a),lt_of_not_ge h⟩,y),hay⟩,?_⟩
           invFun := fun z => match z with
             | Sum.inl ⟨⟨(x,y),_⟩,ht⟩ => ⟨(x,y),ht⟩
             | Sum.inr ⟨⟨(⟨(x,a),h⟩,y),hay⟩,ht⟩ => ⟨(x,⟨(a,y),hay⟩),?_⟩
           left_inv := ?_
           right_inv := ?_ }
  · simpa [v,strict,weak,mul_assoc] using ht
  · simpa [v,strict,weak,mul_assoc] using ht
  · rintro ⟨⟨x,⟨⟨a,y⟩,hy⟩⟩,ht⟩; by_cases hh : (strict n k).bound x ≤ key a <;> simp [hh]
  · rintro (⟨⟨⟨x,⟨⟨a,y⟩,hy⟩⟩,h⟩,ht⟩ | ⟨⟨⟨⟨⟨x,a⟩,h⟩,y⟩,hy⟩,ht⟩)
    · simp [show (strict n k).bound x ≤ key a from h]
    · simp [not_le.mpr h]
theorem OMA.solution : type_of% @OMA.S_mo_257853.main := by
  intro n H
  have hs (k) : Stable (strict n k).prod := by
    intro g t
    change count _ _ = count _ _
    rw [H,H]
    have hc : IsConj t (g*t*g⁻¹) := isConj_iff.mpr ⟨g,rfl⟩
    rw [Equiv.Perm.isConj_iff_cycleType_eq.mp hc]
  intro p
  have hw (q) : Stable (weak n q).prod := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      cases q with
      | zero => exact hs 0
      | succ q =>
        have aux (r k : ℕ) (hr : r ≤ q) : Stable (v (strict n k) (weak n r)) := by
          induction r generalizing k with
          | zero =>
            have hb (x : (strict n k).carrier) : (strict n k).bound x ≤ n := by cases k with
                                                                                    | zero => rfl
                                                                                    | succ k => exact Nat.le_of_lt x.val.2.val.2.isLt
            have eqc (t : G n) : Nat.card {z // v (strict n k) (weak n 0) z = t} = count (strict n k) t := by
              apply Nat.card_congr
              refine ⟨fun z => ⟨z.val.val.1,?_⟩,fun x => ⟨⟨(x.val,PUnit.unit),hb _⟩,?_⟩,?_,?_⟩
              · simpa [v,weak,nilFam] using z.property
              · simpa [v,weak,nilFam] using x.property
              · rintro ⟨⟨⟨x,⟨⟩⟩,h⟩,hh⟩; rfl
              · intro; rfl
            intro g t; rw [eqc,eqc]; exact hs k g t
          | succ r rec =>
            intro g t
            have a := pairStable (hs k) (ih (r+1) (by omega)) g t
            have b := rec (k+1) (by omega) g t
            rw [splitCount,splitCount] at a
            omega
        have eqc (t : G n) : Nat.card {w // (weak n (q+1)).prod w = t} = Nat.card {z // v (strict n 1) (weak n q) z = t} := by
          apply Nat.card_congr
          refine ⟨fun ⟨⟨(a,y),h⟩,ht⟩ => ⟨⟨(⟨(PUnit.unit,a),a.val.2.isLt⟩,y),h⟩,?_⟩,fun ⟨⟨(⟨(u,a),h⟩,y),hy⟩,ht⟩ => ⟨⟨(a,y),hy⟩,?_⟩,?_,?_⟩
          · simpa [v,strict,weak,nilFam] using ht
          · simpa [v,strict,weak,nilFam] using ht
          · intro; rfl
          · intro; rfl
        intro g t; rw [eqc,eqc]; exact aux q 1 le_rfl g t
  classical
  let f := (weak n p).prod
  let X := (weak n p).carrier
  letI := Fintype.ofFinite X
  let C (t : G n) := Fintype.card {x // f x = t}
  have hinj (q) : Function.Injective (letters n q) := by
    induction q with
    | zero => intro a b _; exact Subsingleton.elim (α := PUnit) a b
    | succ q ih =>
      rintro ⟨⟨a,u⟩,hu⟩ ⟨⟨b,v⟩,hv⟩ h
      obtain ⟨hab,huv⟩ := List.cons.inj h
      exact Subtype.ext (Prod.ext (Subtype.ext hab) (ih huv))
  letI : LinearOrder X := LinearOrder.lift' (letters n p) (hinj p)
  let R (t : G n) := (Fintype.orderIsoFinOfCardEq (α := {x // f x = t}) (rfl : Fintype.card _ = C t)).symm
  let E : X ≃ (Σ t, Fin (C t)) := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight (fun t => (R t).toEquiv))
  have hc (g t : G n) : C t = C (g*t*g⁻¹) := by simpa [C,f,Nat.card_eq_fintype_card] using (hw p g t).symm
  letI : MulAction (G n) (Σ t, Fin (C t)) := {
    smul := fun g z => ⟨g*z.1*g⁻¹,z.2.cast (hc g z.1)⟩
    one_smul := by rintro ⟨t,i⟩; apply Sigma.ext (by change 1*t*1⁻¹ = t; simp); exact finIndexHEq _ _ (congrArg C (show 1*t*1⁻¹ = t by simp)) rfl
    mul_smul := by rintro a b ⟨t,i⟩; apply Sigma.ext (by change (a*b)*t*(a*b)⁻¹ = a*(b*t*b⁻¹)*a⁻¹; simp [mul_assoc]); exact finIndexHEq _ _ (congrArg C (show (a*b)*t*(a*b)⁻¹ = a*(b*t*b⁻¹)*a⁻¹ by simp [mul_assoc])) rfl }
  refine ⟨E.mulAction (G n),?_⟩
  constructor
  · intro g w
    exact ((Equiv.sigmaCongrRight (fun t => (R t).toEquiv)).symm (g • E w)).2.property
  · intro g u v huv hlt
    let j (x : X) := (R (f x)) ⟨x,rfl⟩
    have hh : (j u).val < (j v).val := by
      let m (t : G n) (x : X) (h : f x = t) := ((R t) ⟨x,h⟩).val
      change m (f u) u rfl < m (f v) v rfl
      have aux (t) (h : f v = t) : m t v h = m (f v) v rfl := by subst t; rfl
      have hv := aux (f u) huv.symm
      rw [← hv]
      exact (R _).strictMono (show (⟨u,rfl⟩ : {x // f x = f u}) < ⟨v,huv.symm⟩ from hlt)
    let out (t : G n) (i : Fin (C t)) := ((R t).symm i).val
    change (out (g*f u*g⁻¹) ((j u).cast (hc g (f u))) < out (g*f v*g⁻¹) ((j v).cast (hc g (f v))) : Prop)
    have aux (s t : G n) (h : s = t) (i : Fin (C s)) (j' : Fin (C t)) (hij : i.val < j'.val) : out s i < out t j' := by subst t; exact (R s).symm.strictMono hij
    exact aux _ _ (congrArg (fun t => g*t*g⁻¹) huv) _ _ hh
