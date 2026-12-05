import OMAStatements.S_mo_374817
import Mathlib
open OMA.S_mo_374817
namespace ExtFlag
variable {K : Type*} [Field K] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {S T : Submodule K (∀ i, V i)}
private theorem diff {n} (x y : ∀ i, V i) : Agree n (x-y) 0 ↔ Agree n x y := by simp [Agree,sub_eq_zero]
private theorem extend (h : Full S) (f : S ≃ₗ[K] T) (hf : ∀ n (s : S), Agree n (f s).val 0 ↔ Agree n s.val 0) : ∃ g : (∀ i, V i) →ₗ[K] (∀ i, V i), ∀ n x (s : S), Agree n x s.val → Agree n (g x) (f s).val := by
 classical
 have hf' (n) (s t : S) : Agree n s.val t.val → Agree n (f s).val (f t).val := by
  intro a
  apply (diff _ _).mp
  change Agree n ((f s - f t : T).val) 0
  rw [← map_sub]
  exact (hf n _).2 ((diff _ _).2 a)
 let p (i : ℕ) (x : ∀ j, V j) := (h (i+1) x).choose
 have hp (i) (x) := (h (i+1) x).choose_spec
 let g (x : ∀ j, V j) (i : ℕ) := (f (p i x)).val i
 have spec (n) (x) (s : S) (a : Agree n x s.val) : Agree n (g x) (f s).val := by
  intro i hi
  apply hf' (i+1) _ _ _ i (by omega)
  intro j hj
  exact ((hp i x) j hj).trans (a j (by omega))
 refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ }, spec⟩
 · intro x y
   funext i
   have a := spec (i+1) (x+y) (p i x + p i y) (fun j hj => congrArg₂ (·+·) ((hp i x) j hj).symm ((hp i y) j hj).symm) i (by omega)
   simpa [g] using a
 · intro c x
   funext i
   have a := spec (i+1) (c • x) (c • p i x) (fun j hj => congrArg (c • ·) ((hp i x) j hj).symm) i (by omega)
   simpa [g] using a
end ExtFlag
theorem OMA.solution : type_of% @OMA.S_mo_374817.main := by
 intro K _ V _ _ S T hS hT
 constructor
 · rintro ⟨b, rfl, hb⟩
   exact ⟨b.submoduleMap S, fun n s => hb n s.val⟩
 · rintro ⟨f,hf⟩
   obtain ⟨g,hg⟩ := ExtFlag.extend hS f hf
   obtain ⟨k,hk⟩ := ExtFlag.extend hT f.symm (fun n t => by simpa using (hf n (f.symm t)).symm)
   let b : (∀ i, V i) ≃ₗ[K] (∀ i, V i) := { g with
     invFun := k
     left_inv := by
      intro x; funext i
      obtain ⟨s,hs⟩ := hS (i+1) x
      have a := hk (i+1) (g x) (f s) (hg _ x s (fun j hj => (hs j hj).symm)) i (by omega)
      simpa using a.trans (by simpa using hs i (by omega))
     right_inv := by
      intro x; funext i
      obtain ⟨t,ht⟩ := hT (i+1) x
      have a := hg (i+1) (k x) (f.symm t) (hk _ x t (fun j hj => (ht j hj).symm)) i (by omega)
      simpa using a.trans (by simpa using ht i (by omega)) }
   have onS (s : S) : b s.val = (f s).val := funext fun i => hg (i+1) _ s (fun _ _ => rfl) i (by omega)
   refine ⟨b, ?_, ?_⟩
   · ext x; constructor
     · rintro ⟨y,hy,rfl⟩
       change b y ∈ T
       rw [onS ⟨y,hy⟩]; exact (f _).property
     · intro hx
       obtain ⟨s,hs⟩ := f.surjective ⟨x,hx⟩
       exact ⟨s.val,s.property,(onS s).trans (congrArg Subtype.val hs)⟩
   · intro n x
     obtain ⟨s,hs⟩ := hS n x
     have a := hg n x s (fun j hj => (hs j hj).symm)
     constructor
     · intro z
       have u := (hf n s).1 (fun j hj => (a j hj).symm.trans (z j hj))
       exact fun j hj => (hs j hj).symm.trans (u j hj)
     · intro z
       have u := (hf n s).2 (fun j hj => (hs j hj).trans (z j hj))
       exact fun j hj => (a j hj).trans (u j hj)
