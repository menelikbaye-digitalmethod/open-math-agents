import OMAStatements.S_mo_41843
import Mathlib
open OMA.S_mo_41843
namespace BT
variable {q : ℕ}
def col (x : V q) : ZMod 2 := x.1 + x.2.length
def root (q : ℕ) : V q := (0,[])
private lemma edge {x y : V q} (h : (tree q).Adj x y) : col x ≠ col y := by
 have aux : ∀ a b : V q, link a b → col a ≠ col b := by
  intro ⟨a,l⟩ ⟨b,k⟩ h
  rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,i,rfl⟩
  · simpa [col] using h
  · simp [col, ← add_assoc]
 rcases (SimpleGraph.fromRel_adj ..).mp h with ⟨_,h|h⟩
 · exact aux _ _ h
 · exact (aux _ _ h).symm
private lemma shift (g : Aut q) (x : V q) : col (g x) = col x + col (g (root q)) := by
 have step (a b : V q) (h : (tree q).Adj a b) (ha : col (g a) = col a + col (g (root q))) : col (g b) = col b + col (g (root q)) := by
  have h₁ := edge h
  have h₂ := edge (g.map_adj_iff.mpr h)
  have aux : ∀ A B C D F : ZMod 2, C ≠ D → A ≠ B → A = C+F → B = D+F := by decide
  exact aux _ _ _ _ _ h₁ h₂ ha
 obtain ⟨a,l⟩ := x
 induction l with
 | nil =>
   by_cases h : a = 0
   · subst a; simp [root,col]
   · apply step (root q)
     · apply (SimpleGraph.fromRel_adj ..).2
       exact ⟨fun e => h (congrArg Prod.fst e.symm), Or.inl (Or.inl ⟨rfl,rfl,Ne.symm h⟩)⟩
     · simp [root,col]
 | cons i l ih =>
   refine step (a,l) _ ?_ ih
   apply (SimpleGraph.fromRel_adj ..).2
   exact ⟨by simp, Or.inl (Or.inr ⟨rfl,i,rfl⟩)⟩
def char (q : ℕ) : Aut q →* Multiplicative (ZMod 2) where
 toFun g := Multiplicative.ofAdd (col (g (root q)))
 map_one' := by rfl
 map_mul' g h := by change col (g (h (root q))) = col (g (root q)) + col (h (root q)); rw [shift g,add_comm]
def flip (q : ℕ) : Aut q where
 toFun x := (x.1+1,x.2)
 invFun x := (x.1+1,x.2)
 left_inv := by rintro ⟨a,l⟩; fin_cases a <;> rfl
 right_inv := by rintro ⟨a,l⟩; fin_cases a <;> rfl
 map_rel_iff' := by intro a b; simp [tree,SimpleGraph.fromRel_adj,link,Prod.ext_iff]
abbrev C (n : ℕ) := Multiplicative (ZMod n)
def red : C 4 →* C 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative
def ext (q : ℕ) : Subgroup (Aut q × C 4) where
 carrier := {x | char q x.1 = red x.2}
 one_mem' := by simp
 mul_mem' := by intro a b ha hb; change char q (a.1*b.1) = red (a.2*b.2); rw [map_mul,map_mul,ha,hb]
 inv_mem' := by intro a ha; change char q a.1⁻¹ = red a.2⁻¹; rw [map_inv,map_inv,ha]
def proj (q : ℕ) : ext q →* Aut q := (MonoidHom.fst ..).comp (ext q).subtype
end BT
open BT
theorem OMA.solution : type_of% @OMA.S_mo_41843.main := by
 intro q _
 refine ⟨ext q,inferInstance,proj q,?_,?_,?_⟩
 · intro g
   have H : ∀ a : C 2, ∃ b : C 4, a = red b := by decide
   obtain ⟨b,h⟩ := H (char q g)
   exact ⟨⟨(g,b),h⟩,rfl⟩
 · intro x hx
   change x.val.1 = 1 at hx
   apply Subgroup.mem_center_iff.mpr
   intro y
   apply Subtype.ext
   apply Prod.ext
   · change y.val.1 * x.val.1 = x.val.1 * y.val.1; simp [hx]
   · exact mul_comm ..
 · rintro ⟨s,hs⟩
   let f := BT.flip q
   have hf : f*f = 1 := by apply RelIso.ext; intro x; exact (BT.flip q).left_inv x
   have hh : s f * s f = 1 := by rw [← map_mul,hf,map_one]
   have h₂ := congrArg (fun x : ext q => x.val.2) hh
   change (s f).val.2 * (s f).val.2 = 1 at h₂
   have hk := (s f).property
   change char q (proj q (s f)) = red (s f).val.2 at hk
   rw [hs] at hk
   have bad : ∀ b : C 4, b*b = 1 → red b ≠ Multiplicative.ofAdd (1 : ZMod 2) := by decide
   exact bad _ h₂ hk.symm
