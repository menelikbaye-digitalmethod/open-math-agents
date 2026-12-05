import OMAStatements.S_mo_384114
import Mathlib
open OMA.S_mo_384114
private theorem growing {n} (r : Finset (F n)) : Monotone (stage r) := by
 apply monotone_nat_of_le_succ
 intro k x hx
 simp only [stage, Finset.mem_union]
 exact Or.inl (Or.inl (Or.inl hx))
private def covered {n} (r : Finset (F n)) : Subgroup (F n) where
 carrier := {x | ∃ k, x ∈ stage r k}
 one_mem' := ⟨0, by simp [stage]⟩
 inv_mem' := by
  rintro x ⟨k,h⟩
  exact ⟨k+1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))⟩
 mul_mem' := by
  rintro x y ⟨i,hi⟩ ⟨j,hj⟩
  let k := max i j
  have hx := growing r (le_max_left i j) hi
  have hy := growing r (le_max_right i j) hj
  exact ⟨k+1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product hx hy)))⟩
private instance {n} (r : Finset (F n)) : (covered r).Normal where
 conj_mem := by
  rintro x ⟨i,hi⟩ g
  let j := Encodable.encode g.toWord
  let k := max i j
  have hg : conjugator n j = g := by simp [conjugator,j,Encodable.encodek,FreeGroup.mk_toWord]
  rw [←hg]
  exact ⟨k+1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right i j))) (growing r (le_max_left i j) hi)))⟩
private theorem sound {n} (r : Finset (F n)) (k : ℕ) : ∀ {x}, x ∈ stage r k → x ∈ Subgroup.normalClosure (r : Set (F n)) := by
 let N := Subgroup.normalClosure (r : Set (F n))
 induction k with
 | zero =>
  intro x hx
  simp only [stage,Finset.mem_insert] at hx
  rcases hx with rfl|h
  · exact N.one_mem
  · exact Subgroup.subset_normalClosure h
 | succ k ih =>
  intro x hx
  simp only [stage,Finset.mem_union,Finset.mem_image,Prod.exists,Finset.mem_product] at hx
  rcases hx with ((h|⟨y,hy,rfl⟩)|⟨u,v,⟨hu,hv⟩,rfl⟩)|⟨j,y,⟨_,hy⟩,rfl⟩
  · exact ih h
  · exact N.inv_mem (ih hy)
  · exact N.mul_mem (ih hu) (ih hv)
  · exact Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ (ih hy) _
theorem OMA.solution : type_of% @OMA.S_mo_384114.main := by
 intro n r e a b h hc p
 have hz : valIn r (word a b (0,0)) = 1 := by simp [word,valIn]
 have he : valIn r (word a b p) ≠ 1 ↔ p ≠ (0,0) := by
  constructor
  · rintro hh rfl; exact hh hz
  · intro hp hh; exact hp (h (hh.trans hz.symm))
 rw [he, valIn, PresentedGroup.mk_eq_one_iff]
 constructor
 · rintro ⟨k,hk⟩
   obtain ⟨_,hp,hs⟩ := Finset.mem_filter.mp hk
   exact ⟨sound _ k hs,hp⟩
 · rintro ⟨hm,hp⟩
   have inc : (↑(r ∪ e) : Set (F n)) ⊆ covered (r ∪ e) := fun x hx => ⟨0,Finset.mem_insert_of_mem hx⟩
   obtain ⟨i,hi⟩ := (Subgroup.normalClosure_le_normal inc hm : _ ∈ covered (r ∪ e))
   let k := max i (Encodable.encode p)
   refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Encodable.encode p,Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _)), ?_⟩, hp, growing _ (le_max_left _ _) hi⟩⟩
   exact congrArg (fun t : Option (ℤ × ℤ) => t.getD (0,0)) (Encodable.encodek p)
