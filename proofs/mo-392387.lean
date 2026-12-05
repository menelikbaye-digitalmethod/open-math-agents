import OMAStatements.S_mo_392387
import Mathlib
open CategoryTheory OMA.S_mo_392387
private theorem inc (k a : ℕ) : a ≤ reach k a := by
 induction k generalizing a with
 | zero => simp [reach]
 | succ k ih => exact Function.id_le_iterate_of_id_le ih _ _
private theorem monoR (k : ℕ) : Monotone (reach k) := by
 induction k with
 | zero => intro a b h; simp [reach,h]
 | succ k ih =>
   intro a b h
   change (reach k)^[a+1] a ≤ (reach k)^[b+1] b
   apply le_trans ((ih.iterate (a+1)) h)
   exact Function.monotone_iterate_of_id_le (inc k) (Nat.succ_le_succ h) b
private theorem blocks {R : ℕ → ℕ → Prop} {g : ℕ → ℕ} (hm : Monotone g) (hi : ∀ x, x ≤ g x) (hr : ∀ a b, R a b ↔ a ≤ b ∧ b ≤ g a) (t a b : ℕ) : Blocks R t a b ↔ a ≤ b ∧ b ≤ g^[t] a := by
 induction t generalizing a b with
 | zero => constructor
           · intro h; cases h; simp
           · rintro ⟨h,j⟩; have : a = b := le_antisymm h j; subst b; constructor
 | succ t ih =>
   rw [Function.iterate_succ_apply]
   constructor
   · intro h; cases h with
     | cons h j => obtain ⟨u,v⟩ := (hr _ _).1 h; obtain ⟨w,z⟩ := (ih _ _).1 j; exact ⟨u.trans w,z.trans ((hm.iterate _) v)⟩
   · rintro ⟨u,v⟩
     by_cases e : b ≤ g a
     · exact .cons ((hr _ _).2 ⟨u,e⟩) ((ih _ _).2 ⟨le_rfl, Function.id_le_iterate_of_id_le hi _ _⟩)
     · exact .cons ((hr _ _).2 ⟨hi _, le_rfl⟩) ((ih _ _).2 ⟨by omega,v⟩)
private theorem bound (k a b : ℕ) : admiss k a b ↔ a ≤ b ∧ b ≤ reach k a := by
 induction k generalizing a b with
 | zero => rfl
 | succ k ih => exact blocks (monoR k) (inc k) ih _ _ _
private def ends (n : ℕ) : Interval n ≃ Fin (reach (n+1) n - n) where
 toFun x := ⟨x.val-n-1, by have := ((bound _ _ _).1 x.property.2).2; have := x.property.1; omega⟩
 invFun x := ⟨n+1+x.val, by have := x.isLt; exact ⟨by omega,(bound _ _ _).2 ⟨by omega,by omega⟩⟩⟩
 left_inv x := by apply Subtype.ext; dsimp; have := x.property.1; omega
 right_inv x := by apply Fin.ext; dsimp; omega
private def fibers (n : ℕ) : Fiber n ≃ Interval n where
 toFun x := ((Nat.card_fin x.val.as.1).symm.trans x.property) ▸ x.val.as.2
 invFun x := ⟨⟨⟨n,x⟩⟩,Nat.card_fin n⟩
 left_inv := by rintro ⟨⟨⟨m,x⟩⟩,h⟩; have e : m = n := (Nat.card_fin m).symm.trans h; cases e; rfl
 right_inv := by intro; rfl
private theorem lower (k a : ℕ) (ha : 1 ≤ a) : ack k a ≤ reach k a := by
 induction k generalizing a with
 | zero => simp [ack_zero,reach]
 | succ k ih =>
   have aux (t : ℕ) : ack (k+1) t ≤ (reach k)^[t+1] a := by
     induction t with
     | zero => rw [ack_succ_zero]; exact ((ack_strictMono_right k).monotone ha).trans (ih _ ha)
     | succ t ht => rw [ack_succ_succ, Function.iterate_succ_apply']; exact ((ack_strictMono_right k).monotone ht).trans (ih _ (by have := lt_ack_right (k+1) t; omega))
   exact aux a
theorem OMA.solution : type_of% @OMA.S_mo_392387.main := by
 have size (n : ℕ) := Nat.card_congr ((fibers n).trans (ends n))
 simp only [Nat.card_fin] at size
 refine ⟨⟨fun _ => Subsingleton.elim _ _⟩, ?_, fun n => ⟨Finite.of_equiv _ ((fibers n).trans (ends n)).symm,size n⟩, ?_⟩
 · intro x y; constructor
   · rintro ⟨i⟩; exact Discrete.ext (Discrete.eq_of_hom i.hom)
   · rintro rfl; exact ⟨Iso.refl _⟩
 · intro f hf
   obtain ⟨m,hm⟩ := exists_lt_ack_of_nat_primrec (Nat.Primrec.add.comp (hf.pair Nat.Primrec.id))
   refine ⟨m+1,fun n hn => ?_⟩
   have h : f n + n < ack m n := by simpa [Nat.unpaired] using hm n
   have j := (ack_strictMono_left n).monotone (show m ≤ n+1 by omega)
   have l := lower (n+1) n (by omega)
   rw [size]; omega
