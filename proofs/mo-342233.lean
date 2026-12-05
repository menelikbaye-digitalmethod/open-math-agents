import OMAStatements.S_mo_342233
import Mathlib

namespace OMA.P_mo_342233

/-- The field with four elements: 0, 1, a, b = a + 1 = a ^ 2. -/
inductive F4 : Type
  | z | o | a | b
  deriving DecidableEq

instance : Fintype F4 where
  elems := {F4.z, F4.o, F4.a, F4.b}
  complete := by intro x; cases x <;> decide

namespace F4

def add : F4 → F4 → F4
  | z, x => x
  | x, z => x
  | o, o => z
  | o, a => b
  | o, b => a
  | a, o => b
  | a, a => z
  | a, b => o
  | b, o => a
  | b, a => o
  | b, b => z

def mul : F4 → F4 → F4
  | z, _ => z
  | _, z => z
  | o, x => x
  | x, o => x
  | a, a => b
  | a, b => o
  | b, a => o
  | b, b => a

def inv : F4 → F4
  | z => z
  | o => o
  | a => b
  | b => a

instance : Zero F4 := ⟨z⟩
instance : One F4 := ⟨o⟩
instance : Add F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Neg F4 := ⟨id⟩

instance : CommRing F4 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide

instance : Inv F4 := ⟨inv⟩

instance : Field F4 :=
  { (inferInstance : CommRing F4), (inferInstance : Inv F4) with
    exists_pair_ne := ⟨z, o, by decide⟩
    mul_inv_cancel := by decide
    inv_zero := rfl
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

lemma zero_eq : (0 : F4) = z := rfl
lemma one_eq : (1 : F4) = o := rfl

instance : CharP F4 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero (by decide) (by
    have h : (2 : F4) = 1 + 1 := by norm_num
    rw [h]; decide)

instance : Algebra (ZMod 2) F4 := ZMod.algebra F4 2

/-- the code: a doubled copy of the code {00, 11, 10, 01} -/
def f : F4 → Fin 4 → ZMod 2
  | z => ![0, 0, 0, 0]
  | o => ![1, 1, 1, 1]
  | a => ![1, 0, 1, 0]
  | b => ![0, 1, 0, 1]

lemma f_add : ∀ x y : F4, f (x + y) = f x + f y := by decide

def fHom : F4 →+ (Fin 4 → ZMod 2) where
  toFun := f
  map_zero' := by decide
  map_add' := f_add

def e : F4 →ₗ[ZMod 2] (Fin 4 → ZMod 2) := fHom.toZModLinearMap 2

lemma e_apply (x : F4) : e x = f x := rfl

/-- the weight -/
def w (x : F4) : ℤ := ((Finset.univ.filter (fun i : Fin 4 => f x i ≠ 0)).card : ℤ)

lemma f_inj : ∀ x y : F4, f x = f y → x = y := by decide

lemma f_orth : ∀ x y : F4, (∑ i : Fin 4, f x i * f y i) = 0 := by decide

lemma w_z : w z = 0 := by decide
lemma w_o : w o = 4 := by decide
lemma w_a : w a = 2 := by decide
lemma w_b : w b = 2 := by decide

lemma w_eq_four : ∀ x : F4, w x = w 1 → x = 1 := by
  intro x hx
  rw [one_eq, w_o] at hx
  cases x
  · rw [w_z] at hx; omega
  · rfl
  · rw [w_a] at hx; omega
  · rw [w_b] at hx; omega

lemma w_aut (σ : F4 ≃+* F4) (x : F4) : w (σ x) = w x := by
  have h0 : σ z = z := map_zero σ
  have h1 : σ o = o := map_one σ
  have key : ∀ y : F4, y ≠ z → y ≠ o → w y = 2 := by
    intro y hz ho
    cases y
    · exact absurd rfl hz
    · exact absurd rfl ho
    · exact w_a
    · exact w_b
  cases x
  · rw [h0]
  · rw [h1]
  · rw [w_a]
    refine key _ (fun h => ?_) (fun h => ?_)
    · have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
    · have := σ.injective (h.trans h1.symm); exact absurd this (by decide)
  · rw [w_b]
    refine key _ (fun h => ?_) (fun h => ?_)
    · have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
    · have := σ.injective (h.trans h1.symm); exact absurd this (by decide)

lemma finrank_eq : Module.finrank (ZMod 2) F4 = 2 := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := F4)
  have h4 : Fintype.card F4 = 4 := rfl
  rw [h4, ZMod.card] at h
  have h2 : (2 : ℕ) ^ 2 = 2 ^ Module.finrank (ZMod 2) F4 := by rw [← h]; norm_num
  exact (Nat.pow_right_injective (le_refl 2) h2).symm

end F4

end OMA.P_mo_342233

open OMA.P_mo_342233 in
theorem OMA.solution : type_of% @OMA.S_mo_342233.main := by
  intro h
  obtain ⟨b, -, hb⟩ := h 2 (by norm_num) F4 F4.finrank_eq F4.w
    ⟨4, F4.e, fun x y hxy => F4.f_inj x y hxy, fun x => rfl, F4.f_orth⟩ F4.w_aut
  have h0 := F4.w_eq_four _ (by simpa using hb 0 1)
  have h1 := F4.w_eq_four _ (by simpa using hb 1 1)
  have := b.injective (h0.trans h1.symm)
  exact absurd this (by decide)
