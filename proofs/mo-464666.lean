import OMAStatements.S_mo_464666
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_464666.main := by
  have gc : GaloisConnection Nat.pred Nat.succ := by
    intro n m
    cases n <;> simp
  let F := gc.monotone_l.functor
  let G := gc.monotone_u.functor
  have adj : F ⊣ G := gc.adjunction
  haveI : G.Full := by
    constructor
    intro a b f
    have h : a.succ ≤ b.succ := leOfHom f
    exact ⟨homOfLE (Nat.le_of_succ_le_succ h), Subsingleton.elim _ _⟩
  refine ⟨F, adj.isLocalization, ?_⟩
  intro he
  let t : F.obj 1 ⟶ F.obj 0 := homOfLE (by decide : Nat.pred 1 ≤ Nat.pred 0)
  have h : (1 : ℕ) ≤ 0 := leOfHom (F.preimage t)
  omega
