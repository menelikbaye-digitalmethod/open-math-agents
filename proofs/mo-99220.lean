import OMAStatements.S_mo_99220
import Mathlib

namespace DiamondExample
open CategoryTheory CategoryTheory.Limits
inductive M | bot | a | b | c | top deriving DecidableEq
open M
private def rel (x y : M) := x = bot ∨ y = top ∨ x = y
private def meet (x y : M) := if x = y then x else if x = top then y else if y = top then x else bot
instance : SemilatticeInf M where
  le := rel
  inf := meet
  le_refl := by intro x; exact Or.inr (Or.inr rfl)
  le_trans := by intro x y z; cases x <;> cases y <;> cases z <;> simp [rel]
  le_antisymm := by intro x y; cases x <;> cases y <;> simp [rel]
  inf_le_left := by intro x y; cases x <;> cases y <;> simp [rel, meet]
  inf_le_right := by intro x y; cases x <;> cases y <;> simp [rel, meet]
  le_inf := by intro x y z; cases x <;> cases y <;> cases z <;> simp [rel, meet]
instance : OrderTop M where
  top := M.top
  le_top := by intro x; exact Or.inr (Or.inl rfl)
lemma obstruction (g : M) : b ≤ g → c ≤ g → a ⊓ g ≤ b → False := by
  change rel b g → rel c g → rel (meet a g) b → False
  cases g <;> simp [rel, meet]
end DiamondExample

open CategoryTheory CategoryTheory.Limits DiamondExample DiamondExample.M
open scoped MonoidalCategory
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_99220.main := by
  refine ⟨M, inferInstance, inferInstance, ?_⟩
  intro D _ _ _ F _ _ _ hs
  have ht := IsTerminal.isTerminalObj F (⊤ : M) isTerminalTop
  have hb : IsSubterminal (F.obj b) := by
    intro Z f g
    apply (cancel_mono (F.map (homOfLE (le_top : b ≤ ⊤)))).mp
    exact ht.hom_ext _ _
  let E := (ihom (F.obj a)).obj (F.obj b)
  have he : IsSubterminal E := by
    intro Z f g
    have h := hb (MonoidalClosed.uncurry f) (MonoidalClosed.uncurry g)
    simpa only [MonoidalClosed.curry_uncurry] using congrArg MonoidalClosed.curry h
  let m := ht.from E
  have : Mono m := ⟨fun f g _ => he f g⟩
  obtain ⟨g, _, _, i, _⟩ := hs ⊤ E m
  have h (x : M) : a ⊓ x ≤ b ↔ x ≤ g := by
    constructor
    · intro hx
      let p := isLimitOfHasBinaryProductOfPreservesLimit F a x
      let q := BinaryFan.IsLimit.lift p (CartesianMonoidalCategory.fst (F.obj a) (F.obj x)) (CartesianMonoidalCategory.snd (F.obj a) (F.obj x))
      have hh : (a ⨯ x) ≤ a ⊓ x := le_inf (leOfHom prod.fst) (leOfHom prod.snd)
      exact leOfHom (F.preimage (MonoidalClosed.curry (q ≫ F.map (homOfLE (hh.trans hx))) ≫ i.hom))
    · intro hx
      let p := CartesianMonoidalCategory.lift (F.map (homOfLE (inf_le_left : a ⊓ x ≤ a))) (F.map (homOfLE (inf_le_right : a ⊓ x ≤ x)))
      exact leOfHom (F.preimage (p ≫ MonoidalClosed.uncurry (F.map (homOfLE hx) ≫ i.inv)))
  exact obstruction g ((h b).mp (Or.inl rfl)) ((h c).mp (Or.inl rfl)) ((h g).mpr le_rfl)
