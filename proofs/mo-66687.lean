import OMAStatements.S_mo_66687
import Mathlib
open OMA.S_mo_66687 Set TopologicalSpace
private theorem extOpen : usual.IsOpen Dᶜ := isClosed_Icc.isOpen_compl
private theorem traceB (b : D ≃ E) (s : Set ℝ) : (Subtype.val : D → ℝ) ⁻¹' back b s = (fun x : D => (b x : ℝ)) ⁻¹' s := by
 ext x
 exact ⟨fun h => h x.property, fun h _ => h⟩
theorem OMA.solution : type_of% @OMA.S_mo_66687.main := by
 intro t
 constructor
 · rintro ⟨ht,b,hb⟩
   refine ⟨b,{s | t.IsOpen s},fun s hs => ht s hs, le_antisymm ?_ ?_⟩
   · apply le_generateFrom
     rintro u ⟨s,hs,n,rfl⟩
     induction n with
     | zero => exact hs
     | succ n ih =>
       rw [Function.iterate_succ_apply']
       generalize (back b)^[n] s = v at ih ⊢
       have ho := hb.isOpen_preimage ((Subtype.val : E → ℝ) ⁻¹' v) (show (t.induced (Subtype.val : E → ℝ)).IsOpen _ from ⟨v,ih,rfl⟩)
       obtain ⟨w,hw,he⟩ := ho
       have heq : back b v = w ∪ Dᶜ := by
         ext x
         by_cases hx : x ∈ D
         · have h := Set.ext_iff.mp he (⟨x,hx⟩ : D)
           change x ∈ w ↔ (b ⟨x,hx⟩ : ℝ) ∈ v at h
           exact ⟨fun f => Or.inl (h.mpr (f hx)),fun p _ => h.mp (p.resolve_right (fun hn => hn hx))⟩
         · exact ⟨fun _ => Or.inr hx,fun _ hx' => (hx hx').elim⟩
       rw [heq]
       exact hw.union (ht _ extOpen)
   · intro s hs
     exact GenerateOpen.basic _ ⟨s,hs,0,rfl⟩
 · rintro ⟨b,A,hA,rfl⟩
   refine ⟨fun s hs => GenerateOpen.basic _ ⟨s,hA s hs,0,rfl⟩,b,?_⟩
   apply continuous_iff_le_induced.mpr
   rw [induced_compose, induced_generateFrom_eq (f := Subtype.val ∘ (b : D → E))]
   apply le_generateFrom
   rintro _ ⟨v,⟨s,hs,n,rfl⟩,rfl⟩
   refine ⟨(back b)^[n+1] s, GenerateOpen.basic _ ⟨s,hs,n+1,rfl⟩,?_⟩
   rw [Function.iterate_succ_apply']
   exact traceB b _
