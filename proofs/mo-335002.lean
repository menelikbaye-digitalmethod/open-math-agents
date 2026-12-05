import OMAStatements.S_mo_335002
import Mathlib

open OMA.S_mo_335002
namespace StarExample
private abbrev V := Bool × Fin 3

private def bip : SimpleGraph V where
  Adj a b := a.1 ≠ b.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

private def prism : SimpleGraph V where
  Adj a b := (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)
  symm := by
    constructor
    intro a b h
    rcases h with ⟨h, k⟩ | ⟨h, k⟩
    · exact Or.inl ⟨h.symm, Ne.symm k⟩
    · exact Or.inr ⟨Ne.symm h, k.symm⟩
  loopless := by constructor; intro a h; exact h.elim (fun k => k.2 rfl) (fun k => k.1 rfl)

private def swapSide : V ≃ V where
  toFun v := (!v.1, v.2)
  invFun v := (!v.1, v.2)
  left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
  right_inv := by rintro ⟨b,i⟩; cases b <;> rfl

private theorem star_eq (v : V) :
    insert v (prism.neighborSet v) = insert (swapSide v) (bip.neighborSet (swapSide v)) := by
  rcases v with ⟨b,i⟩
  ext x
  rcases x with ⟨c,j⟩
  rw [Set.mem_insert_iff, Set.mem_insert_iff, SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet]
  cases b <;> cases c <;> simp [prism, bip, swapSide] <;> tauto

private theorem triangle_free (a b c : V) : bip.Adj a b → bip.Adj b c → ¬ bip.Adj a c := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  rcases c with ⟨c,k⟩
  cases a <;> cases b <;> cases c <;> simp [bip]
end StarExample
open StarExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335002.main) := by
  intro h
  have hs : stars bip = stars prism := by
    unfold stars
    simp_rw [star_eq]
    let f := fun v => insert v (bip.neighborSet v)
    change Multiset.map f _ = Multiset.map (f ∘ swapSide) _
    rw [← Multiset.map_map]
    exact congrArg (Multiset.map f) (congrArg Finset.val (Finset.map_univ_equiv swapSide)).symm
  obtain ⟨e⟩ := h V bip prism triangle_free hs
  let a : V := (false, 0)
  let b : V := (false, 1)
  let c : V := (false, 2)
  have hab : prism.Adj a b := by dsimp [prism,a,b]; decide
  have hbc : prism.Adj b c := by dsimp [prism,b,c]; decide
  have hac : prism.Adj a c := by dsimp [prism,a,c]; decide
  exact triangle_free (e.symm a) (e.symm b) (e.symm c)
    (e.symm.map_adj_iff.mpr hab) (e.symm.map_adj_iff.mpr hbc) (e.symm.map_adj_iff.mpr hac)
