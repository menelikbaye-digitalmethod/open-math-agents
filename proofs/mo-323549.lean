import OMAStatements.S_mo_323549
import Mathlib
open OMA.S_mo_323549

theorem OMA.solution : type_of% @OMA.S_mo_323549.main := by
 intro X BG BH EG EH G H _ _ _ _ _ _ _ _ _ _ _ _ _ θ π ρ Bθ F f divH cov eqv invρ transG freeH ds sections
 let Q := PB (fun x => Bθ (f x)) ρ
 let raw (a : PB f π × H) : Q := ⟨(a.1.val.1, a.2 • F a.1.val.2), by
   change Bθ (f a.1.val.1) = ρ (a.2 • F a.1.val.2)
   rw [invρ,cov,a.1.property]⟩
 let A := Quot.lift raw (fun a b (r : rel θ f π a b) => by
   obtain ⟨g,hx,he,hm⟩ := r
   apply Subtype.ext
   apply Prod.ext
   · exact hx.symm
   · change a.2 • F a.1.val.2 = b.2 • F b.1.val.2
     rw [he,eqv,← mul_smul,hm])
 have inj : Function.Injective A := by
   intro a b
   induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
     intro hab
     change raw a = raw b at hab
     have hx := congrArg (fun q : Q => q.val.1) hab
     change a.1.val.1 = b.1.val.1 at hx
     obtain ⟨g,hg⟩ := transG _ _ (a.1.property.symm.trans ((congrArg f hx).trans b.1.property))
     apply Quot.sound
     refine ⟨g,hx.symm,hg,freeH _ _ (F a.1.val.2) ?_⟩
     have he := congrArg (fun q : Q => q.val.2) hab
     change a.2 • F a.1.val.2 = b.2 • F b.1.val.2 at he
     rw [mul_smul,← eqv,← hg]
     exact he.symm
 have loc (q : Q) : ∃ V : Set Q, IsOpen V ∧ q ∈ V ∧ ∃ t : C(V,Quot (rel θ f π)), ∀ v, A (t v) = v.val := by
   obtain ⟨U,ho,hu,s,hs⟩ := sections q.val.1
   let V : Set Q := (fun v : Q => v.val.1) ⁻¹' U
   refine ⟨V,ho.preimage (continuous_fst.comp continuous_subtype_val),hu,?_⟩
   let u (v : V) : U := ⟨v.val.val.1,v.property⟩
   have cx : Continuous (fun v : V => v.val.val.1) := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
   have cy : Continuous (fun v : V => v.val.val.2) := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
   have cu : Continuous u := cx.subtype_mk _
   let p (v : V) : PB f π := ⟨(v.val.val.1,s (u v)),(hs (u v)).symm⟩
   let d (v : V) : {z : EH × EH // ρ z.1 = ρ z.2} := ⟨(v.val.val.2,F (s (u v))),by rw [cov,hs]; exact v.val.property.symm⟩
   have cp : Continuous p := (cx.prodMk (s.continuous.comp cu)).subtype_mk _
   have cd : Continuous d := (cy.prodMk (F.continuous.comp (s.continuous.comp cu))).subtype_mk _
   refine ⟨⟨fun v => Quot.mk _ (p v,divH (d v)),continuous_quot_mk.comp (cp.prodMk (divH.continuous.comp cd))⟩,fun v => ?_⟩
   exact Subtype.ext (Prod.ext rfl (ds (d v)))
 have sur : Function.Surjective A := by
   intro q
   obtain ⟨V,_,hq,t,ht⟩ := loc q
   exact ⟨_,ht ⟨q,hq⟩⟩
 let e := Equiv.ofBijective A ⟨inj,sur⟩
 have ca : Continuous A := by
   apply continuous_quot_lift
   unfold raw
   fun_prop
 have ci : Continuous e.symm := by
   apply continuous_iff_continuousAt.mpr
   intro q
   obtain ⟨V,ho,hq,t,ht⟩ := loc q
   have hh : ContinuousOn e.symm V := by
     apply continuousOn_iff_continuous_restrict.mpr
     convert t.continuous using 1
     funext v
     apply inj
     exact (e.apply_symm_apply _).trans (ht v).symm
   exact (hh q hq).continuousAt (ho.mem_nhds hq)
 exact ⟨⟨e,ca,ci⟩,fun _ _ => rfl⟩
