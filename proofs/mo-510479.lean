import OMAStatements.S_mo_510479
import Mathlib

namespace P510479

open OMA.S_mo_510479

def V : Type := Fin 16

instance : DecidableEq V := inferInstanceAs (DecidableEq (Fin 16))
instance : Fintype V := inferInstanceAs (Fintype (Fin 16))

def vadd (a b : V) : V := Fin.ofNat 16 ((a : Fin 16).val ^^^ (b : Fin 16).val)
def vzero : V := (0 : Fin 16)

instance : Zero V := ⟨vzero⟩
instance : Add V := ⟨vadd⟩
instance : Neg V := ⟨id⟩

instance : AddCommGroup V where
  add_assoc := by decide +kernel
  zero_add := by decide +kernel
  add_zero := by decide +kernel
  neg_add_cancel := by decide +kernel
  add_comm := by decide +kernel
  nsmul := nsmulRec
  zsmul := zsmulRec

def bas : Fin 4 → Fin 4 → ℕ :=
  ![![1, 2, 4, 8], ![2, 3, 10, 14], ![4, 13, 6, 3], ![8, 6, 3, 9]]

def rowMul (y : ℕ) (i : Fin 4) : ℕ :=
  (if y.testBit 0 then bas i 0 else 0) ^^^ (if y.testBit 1 then bas i 1 else 0) ^^^
    (if y.testBit 2 then bas i 2 else 0) ^^^ (if y.testBit 3 then bas i 3 else 0)

def smul' (a b : V) : V :=
  let x := (a : Fin 16).val
  let y := (b : Fin 16).val
  Fin.ofNat 16 (
    (if x.testBit 0 then rowMul y 0 else 0) ^^^
    (if x.testBit 1 then rowMul y 1 else 0) ^^^
    (if x.testBit 2 then rowMul y 2 else 0) ^^^
    (if x.testBit 3 then rowMul y 3 else 0))

def S : SemifieldMul V where
  mul := smul'
  one := (1 : Fin 16)
  left_distrib := by decide +kernel
  right_distrib := by decide +kernel
  eq_zero_or_eq_zero := by decide +kernel
  mul_one := by decide +kernel
  one_mul := by decide +kernel

def sing (x : V) : V :=
  let v := (x : Fin 16).val
  Fin.ofNat 16 (if 8 ≤ v then (2 * v) ^^^ 19 else 2 * v)

lemma sing_add : ∀ x y : V, sing (vadd x y) = vadd (sing x) (sing y) := by decide +kernel

lemma sing_iter_add (n : ℕ) : ∀ x y : V, sing^[n] (vadd x y) = vadd (sing^[n] x) (sing^[n] y) := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro x y; simp only [Function.iterate_succ_apply, sing_add, ih]

lemma sing_mod : ∀ a b : Fin 15, ∀ x : V,
    sing^[(a.val + b.val) % 15] x = sing^[a.val] (sing^[b.val] x) := by decide +kernel

abbrev G := Multiplicative (ZMod 15)

instance : MulAction G V where
  smul g x := sing^[(Multiplicative.toAdd g).val] x
  one_smul _ := rfl
  mul_smul g h x := by
    change sing^[(g.toAdd + h.toAdd).val] x = _
    rw [ZMod.val_add]; exact sing_mod g.toAdd h.toAdd x

end P510479

open P510479 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510479.main) := by
  intro h
  have htr : ∀ x y : V, x ≠ vzero → y ≠ vzero → ∃ k : Fin 15, sing^[k.val] x = y := by
    decide +kernel
  have hcard : Fintype.card V = Fintype.card G + 1 := by
    rw [Fintype.card_multiplicative, ZMod.card]; rfl
  have ha := (h V S G hcard (fun _ x y => sing_iter_add _ x y) fun x y hx hy => by
    obtain ⟨k, hk⟩ := htr x y hx hy; exact ⟨.ofAdd (k : ZMod 15), hk⟩).1
    (2 : Fin 16) (2 : Fin 16) (4 : Fin 16)
  exact (by decide +kernel : smul' (smul' (2 : Fin 16) (2 : Fin 16)) (4 : Fin 16) ≠
    smul' (2 : Fin 16) (smul' (2 : Fin 16) (4 : Fin 16))) ha
