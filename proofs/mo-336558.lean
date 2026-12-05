import OMAStatements.S_mo_336558
import Mathlib

namespace MO336558

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

lemma add_self (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]

lemma zadd_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zneg (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

lemma P_zero {B : LinearMap.BilinForm (ZMod 2) V} {P : V → ZMod 2}
    (hP : ∀ x y, P (x + y) = P x + P y + B x y) : P 0 = 0 := by
  have h := hP 0 0
  simp only [add_zero, map_zero, LinearMap.zero_apply] at h
  have : P 0 + P 0 = 0 := zadd_self _
  rw [this] at h
  exact h

lemma alt_of {B : LinearMap.BilinForm (ZMod 2) V} {P : V → ZMod 2}
    (hP : ∀ x y, P (x + y) = P x + P y + B x y) (x : V) : B x x = 0 := by
  have h := hP x x
  rw [add_self, P_zero hP, zadd_self, zero_add] at h
  exact h.symm

lemma symm_of {B : LinearMap.BilinForm (ZMod 2) V} (hB : ∀ x, B x x = 0) (x y : V) :
    B x y = B y x := by
  have h := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB x, hB y, zero_add, add_zero] at h
  have : B x y = -B y x := eq_neg_of_add_eq_zero_right h
  rw [this, zneg]

variable [FiniteDimensional (ZMod 2) V]

noncomputable def C (B : LinearMap.BilinForm (ZMod 2) V) : LinearMap.BilinForm (ZMod 2) V :=
  Matrix.toLinearMap₂ (Module.finBasis (ZMod 2) V) (Module.finBasis (ZMod 2) V)
    (fun i j => if i < j then B (Module.finBasis (ZMod 2) V i) (Module.finBasis (ZMod 2) V j) else 0)

lemma C_basis (B : LinearMap.BilinForm (ZMod 2) V) (i j : Fin (Module.finrank (ZMod 2) V)) :
    C B (Module.finBasis (ZMod 2) V i) (Module.finBasis (ZMod 2) V j) =
      if i < j then B (Module.finBasis (ZMod 2) V i) (Module.finBasis (ZMod 2) V j) else 0 :=
  Matrix.toLinearMap₂_apply_basis _ _ _ _ _

lemma C_add_flip {B : LinearMap.BilinForm (ZMod 2) V} (hB : ∀ x, B x x = 0) (x y : V) :
    C B x y + C B y x = B x y := by
  have key : C B + (C B).flip = B := by
    refine (Module.finBasis (ZMod 2) V).ext fun i => (Module.finBasis (ZMod 2) V).ext fun j => ?_
    show C B (Module.finBasis (ZMod 2) V i) (Module.finBasis (ZMod 2) V j) +
      C B (Module.finBasis (ZMod 2) V j) (Module.finBasis (ZMod 2) V i) = _
    rw [C_basis, C_basis]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp [hB]
    · simp [h, not_lt.mpr h.le, symm_of hB (Module.finBasis (ZMod 2) V i)]
  have := congrArg (fun F : LinearMap.BilinForm (ZMod 2) V => F x y) key
  simpa using this

lemma exists_P {B : LinearMap.BilinForm (ZMod 2) V} (hB : ∀ x, B x x = 0) :
    ∀ x y, C B (x + y) (x + y) = C B x x + C B y y + B x y := by
  intro x y
  simp only [map_add, LinearMap.add_apply]
  rw [← C_add_flip hB x y]
  ring

theorem solve : type_of% @OMA.S_mo_336558.main := by
  intro V _ _ _ B
  refine ⟨⟨fun ⟨P, hP⟩ => alt_of hP, fun hB => ⟨fun z => C B z z, exists_P hB⟩⟩, fun hB => ?_⟩
  set S := {P : V → ZMod 2 // ∀ x y, P (x + y) = P x + P y + B x y}
  let P0 : V → ZMod 2 := fun z => C B z z
  have h0 : ∀ x y, P0 (x + y) = P0 x + P0 y + B x y := exists_P hB
  let e : S ≃ Module.Dual (ZMod 2) V :=
    { toFun := fun P =>
        { toFun := fun z => P.1 z - P0 z
          map_add' := fun x y => by
            show P.1 (x + y) - P0 (x + y) = (P.1 x - P0 x) + (P.1 y - P0 y)
            rw [P.2 x y, h0 x y]; ring
          map_smul' := fun c z => by
            have hz : P.1 0 - P0 0 = 0 := by
              rw [P_zero P.2, P_zero h0, sub_zero]
            rcases (show c = 0 ∨ c = 1 by fin_cases c; exacts [Or.inl rfl, Or.inr rfl]) with rfl | rfl
            · simpa using hz
            · simp }
      invFun := fun f => ⟨fun z => P0 z + f z, fun x y => by
          show P0 (x + y) + f (x + y) = (P0 x + f x) + (P0 y + f y) + B x y
          rw [h0 x y, map_add]; ring⟩
      left_inv := fun P => by
        apply Subtype.ext; funext z
        show P0 z + (P.1 z - P0 z) = P.1 z
        ring
      right_inv := fun f => by
        ext z
        show (P0 z + f z) - P0 z = f z
        ring }
  rw [Nat.card_congr (e.trans (Module.finBasis (ZMod 2) V).dualBasis.equivFun.toEquiv)]
  simp [Nat.card_eq_fintype_card]

end MO336558

theorem OMA.solution : type_of% @OMA.S_mo_336558.main := MO336558.solve
