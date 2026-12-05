import OMAStatements.S_mo_381189
import Mathlib
open OMA.S_mo_381189

private theorem compat {A : Type*} [NonAssocRing A] [StarRing A] : Compatible (A := A) product := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intros <;> apply Prod.ext <;> simp [product,E,rot,coeffStar,conj,star_mul,mul_add,add_mul] <;> abel

private def rep {A : Type*} [CommRing A] [StarRing A] (x : A × A) : Matrix (Fin 2) (Fin 2) A := !![x.1, -x.2; star x.2, star x.1]

private theorem rep_mul {A : Type*} [CommRing A] [StarRing A] (x y : A × A) : rep (product x y) = rep x * rep y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rep,product,Matrix.mul_apply,Fin.sum_univ_two,star_mul] <;> ring

private theorem rep_inj {A : Type*} [CommRing A] [StarRing A] : Function.Injective (rep (A := A)) := by
  intro x y h
  apply Prod.ext
  · simpa [rep] using congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 0) h
  · simpa [rep] using congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 1) h

theorem OMA.solution : type_of% @OMA.S_mo_381189.main := by
  intro A _ _
  have split' (x : A × A) : E x.1 + rot (E x.2) = x := by ext <;> simp [E,rot]
  have inv (x : A × A) : conj (conj x) = x := by simp [conj]
  constructor
  · intro m
    constructor
    · rintro ⟨hl,hr,he,hrot,hc⟩
      have hoe (a b : A) : m (rot (E a)) (E b) = rot (E (a*star b)) := by
        rw [hrot, show coeffStar (E b) = E (star b) by simp [E,coeffStar], he]
      have heo (a b : A) : m (E a) (rot (E b)) = rot (E (b*a)) := by
        rw [← inv (m _ _), hc]
        simp only [show conj (rot (E b)) = rot (E (-b)) by simp [conj,rot,E], show conj (E a) = E (star a) by simp [conj,E], hoe]
        simp [conj,rot,E]
      have hoo (a b : A) : m (rot (E a)) (rot (E b)) = E (-(star b*a)) := by
        rw [hrot, show coeffStar (rot (E b)) = rot (E (star b)) by simp [E,rot,coeffStar], heo]
        simp [rot,E]
      funext x y
      conv_lhs => rw [← split' x, ← split' y, hl, hr, hr, he, heo, hoe, hoo]
      ext <;> simp [rot,E,product,sub_eq_add_neg]
    · rintro rfl
      exact compat
  refine ⟨inv,?_,?_⟩
  · intro h
    constructor
    · intro a b c
      simpa [product,E] using congrArg Prod.fst (h (E a) (E b) (E c))
    · intro a b
      simpa [product,E,rot] using congrArg Prod.snd (h (E a) (E b) (rot (E 1)))
  · rintro ⟨ha,hc⟩ x y z
    letI : CommRing A := { ‹NonAssocRing A› with mul_assoc := ha, mul_comm := hc }
    apply rep_inj
    simp only [rep_mul, Matrix.mul_assoc]
