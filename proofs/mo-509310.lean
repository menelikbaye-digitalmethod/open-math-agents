import OMAStatements.S_mo_509310
import Mathlib
open OMA.S_mo_509310
private abbrev D := TrivSqZeroExt k k
private def prodEquiv : D ≃ k × k where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; cases x; rfl
private def dual : Obj where
  R := D
  fin := Fintype.ofEquiv (k × k) prodEquiv.symm
  aug := TrivSqZeroExt.fstHom k k k
  nilker := by
    intro x hx
    change x.fst = 0 at hx
    use 2
    ext <;> simp [pow_two, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hx]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509310.main) := by
  rintro ⟨P, hi, hc, hf⟩
  let f : Hom pt dual := TrivSqZeroExt.inlAlgHom k k k
  let g : Hom dual pt := TrivSqZeroExt.fstHom k k k
  have e : g.comp f = AlgHom.id k pt.R := by ext
  have h := hc f g
  rw [e, hi] at h
  have hh := DFunLike.congr_fun h (1 : ℤ)
  change 1 = P g (P f 1) at hh
  have a := hf dual f
  have card : Fintype.card dual.R = 4 := by
    rw [Fintype.card_congr (show dual.R ≃ k × k from prodEquiv), Fintype.card_prod, ZMod.card]
  rw [card] at a
  change P f 1 = 2 at a
  rw [a, show (2:ℤ) = 1+1 by norm_num, map_add] at hh
  omega
