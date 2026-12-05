import OMAStatements.S_mo_409865
import Mathlib
open CategoryTheory Opposite OMA.S_mo_409865
theorem OMA.solution : type_of% @OMA.S_mo_409865.main := by
 intro A s hs hq h hn h0 h1
 let pt : D (.mk 0) := stdSimplex.vertex 0
 let j : C(Q A,R A) := ⟨fun z => Quot.mk _ (⟨.mk 0,s z,pt⟩ : Cells A), continuous_quot_mk.comp (continuous_sigmaMk.comp (s.continuous.prodMk continuous_const))⟩
 let F (c : Cells A) := q A c.1 c.2.1
 have hf : ∀ a b, Glue A a b → F a = F b := by intro a b r; cases r; apply hq
 let p : C(R A,Q A) := ⟨Quot.lift F hf, continuous_quot_lift hf (continuous_sigma (fun n => continuous_quot_mk.comp ((A.map (vertex n).op).hom.continuous.comp continuous_fst)))⟩
 let B (n : S) : C((A.obj (op n) × D n) × unitInterval,R A) := ⟨fun v => Quot.mk _ ⟨n,h n (v.2,v.1.1),v.1.2⟩, continuous_quot_mk.comp (continuous_sigmaMk.comp (((h n).continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk (continuous_snd.comp continuous_fst)))⟩
 let L (c : Cells A) := (B c.1).curry c.2
 have hl : ∀ a b, Glue A a b → L a = L b := by
  intro a b r
  cases r with
  | rel f x t =>
   ext u
   change Quot.mk (Glue A) ⟨_,h _ (u,A.map f.op x),t⟩ = _
   rw [hn]; exact Quot.sound (.rel _ _ _)
 let H : C(R A,C(unitInterval,R A)) := ⟨Quot.lift L hl, continuous_quot_lift hl (continuous_sigma (fun n => (B n).curry.continuous))⟩
 refine ⟨⟨p,j,?_,?_⟩,fun _ _ _ => rfl⟩
 · apply ContinuousMap.Homotopic.symm
   refine ⟨⟨⟨fun v => H v.2 v.1, H.uncurry.continuous.comp continuous_swap⟩,?_,?_⟩⟩
   · intro x; induction x using Quot.ind with | _ c =>
      change Quot.mk (Glue A) ⟨c.1,h _ (0,c.2.1),c.2.2⟩ = _; rw [h0]; rfl
   · intro x; induction x using Quot.ind with | _ c =>
      rcases c with ⟨n,x,t⟩; change Quot.mk (Glue A) ⟨n,h n (1,x),t⟩ = _; rw [h1]; let f := SimplexCategory.const n (.mk 0) 0
      have he := Quot.sound (Glue.rel f (s (q A n x)) t)
      rw [Subsingleton.elim (stdSimplex.map f.toOrderHom t) pt] at he; exact he
 · have he : p.comp j = ContinuousMap.id _ := ContinuousMap.ext hs
   rw [he]
