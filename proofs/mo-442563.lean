import OMAStatements.S_mo_442563
import Mathlib

private def swapAlg : (ZMod 2 × ZMod 2) ≃ₐ[ZMod 2] (ZMod 2 × ZMod 2) where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def rho : Multiplicative (ZMod 2) →* ((ZMod 2 × ZMod 2) ≃ₐ[ZMod 2] (ZMod 2 × ZMod 2)) where
  toFun g := if g = 1 then 1 else swapAlg
  map_one' := by simp
  map_mul' g h := by
    have hg : g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by revert g; decide
    have hh : h = 1 ∨ h = Multiplicative.ofAdd (1 : ZMod 2) := by revert h; decide
    have hn : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have hs : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
    have he : swapAlg * swapAlg = 1 := by ext x <;> rfl
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;> simp [hn, hs, he]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442563.main) := by
  intro H
  letI : Module (ZMod 2 × ZMod 2) (ZMod 2) := Module.compHom _ (RingHom.fst _ _)
  obtain ⟨d, hd, _⟩ := (H (ZMod 2) (ZMod 2 × ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) rho).2 ⟨1⟩
  let g := Multiplicative.ofAdd (1 : ZMod 2)
  have hn : g ≠ 1 := by decide
  have hh := hd g (1, 0) 1
  have hl : ((1, 0) : ZMod 2 × ZMod 2) • (1 : ZMod 2) = 1 := by change (1 : ZMod 2) * 1 = 1; simp
  have hr : rho g (1, 0) = (0, 1) := by change (if g = 1 then 1 else swapAlg) (1, 0) = _; rw [if_neg hn]; rfl
  rw [hl, hr] at hh
  change d g 1 = (0 : ZMod 2) * d g 1 at hh
  have hz : d g 1 = d g 0 := by simpa using hh
  exact one_ne_zero ((d g).injective hz)
