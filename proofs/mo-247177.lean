import OMAStatements.S_mo_247177
import Mathlib

/-!
Disproof of mo-247177. Let `V` be the three-element poset `{∅, {0}, {1}}` of subsets of
`{0, 1}` with at most one element (a bottom with two incomparable elements above it), viewed
as a thin finite category, and `Vᵒᵈ` its dual. Chains of `m` composable morphisms are monotone
maps `Fin (m + 1) → V`, and reversing `Fin (m + 1)` matches them with monotone maps into `Vᵒᵈ`,
so the two categories have the same chain counts and hence the same zeta function. They are not
equivalent: an equivalence of posets is an order isomorphism, which would send the bottom of `V`
to a bottom of `Vᵒᵈ`, that is a top of `V`, and `V` has no top.
Credit: @yhay81
-/

open CategoryTheory
open OMA.S_mo_247177

private abbrev V2 := {s : Finset (Fin 2) // s.card ≤ 1}

private theorem chain_eq (m : ℕ) : chainCount V2 m = chainCount V2ᵒᵈ m := by
  unfold chainCount
  rw [← Nat.card_congr (OrderHom.equivFunctor (X := Fin (m + 1)) (Y := V2)),
    ← Nat.card_congr (OrderHom.equivFunctor (X := Fin (m + 1)) (Y := V2ᵒᵈ))]
  apply Nat.card_congr
  exact
    { toFun := fun f => ⟨fun x => OrderDual.toDual (f (Fin.rev x)),
          fun x y hxy => OrderDual.toDual_le_toDual.2 (f.monotone (Fin.rev_le_rev.2 hxy))⟩
      invFun := fun g => ⟨fun x => OrderDual.ofDual (g (Fin.rev x)),
          fun x y hxy => OrderDual.ofDual_le_ofDual.2 (g.monotone (Fin.rev_le_rev.2 hxy))⟩
      left_inv := fun f => OrderHom.ext _ _ (funext fun x => by
        show f (Fin.rev (Fin.rev x)) = f x; rw [Fin.rev_rev])
      right_inv := fun g => OrderHom.ext _ _ (funext fun x => by
        show OrderDual.toDual (OrderDual.ofDual (g (Fin.rev (Fin.rev x)))) = g x; rw [Fin.rev_rev]; rfl) }

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247177.main) := by
  intro hmain
  have hz : zeta V2 = zeta V2ᵒᵈ := by
    unfold zeta
    congr 2
    funext m
    rw [chain_eq]
  obtain ⟨e⟩ := hmain V2 V2ᵒᵈ hz
  let o := e.toOrderIso
  set bot : V2 := ⟨∅, by simp⟩
  set t : V2 := OrderDual.ofDual (o bot)
  have hbot : ∀ y : V2, bot ≤ y := fun y => by
    show (∅ : Finset (Fin 2)) ⊆ y.1
    exact Finset.empty_subset _
  have htop : ∀ y : V2, y ≤ t := by
    intro y
    have h := (o.le_iff_le (x := bot) (y := o.symm (OrderDual.toDual y))).2 (hbot _)
    rw [OrderIso.apply_symm_apply] at h
    exact h
  have h0 : ({0} : Finset (Fin 2)) ⊆ t.1 := htop ⟨{0}, by simp⟩
  have h1 : ({1} : Finset (Fin 2)) ⊆ t.1 := htop ⟨{1}, by simp⟩
  have : ({0, 1} : Finset (Fin 2)) ⊆ t.1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0 (by simp)
    · exact h1 (by simp)
  have := Finset.card_le_card this
  have ht := t.2
  simp at this
  omega
