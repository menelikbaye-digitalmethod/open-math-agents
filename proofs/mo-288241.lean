import OMAStatements.S_mo_288241

/-!
Disproof. Take `X` the one-vertex graph and `Y` the path `0 - 1 - 2 - 3` (whose complement
`1 - 3 - 0 - 2` is again a path). All four graphs are connected, and `X` is isomorphic to neither
`Y` nor `Ȳ` (different numbers of vertices). The modular product has no edges (two distinct
vertices of `X ◇ Y` share their single `X`-coordinate, which is adjacent in neither `X` nor `X̄`),
so the transposition of `(0, 0)` and `(0, 1)` is an automorphism. It is not of the form
`(σ₁, σ₂)`: `σ₂` would swap `0` and `1` and fix `2`, sending the edge `1 - 2` to the non-edge
`0 - 2`.
-/

open OMA.S_mo_288241

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288241.main) := by
  intro h
  let X : SimpleGraph (Fin 1) := ⊥
  let Y : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
  have hX : X.Connected := by
    refine ⟨fun u v => ?_⟩
    rw [Subsingleton.elim u v]
  have hXc : Xᶜ.Connected := by
    refine ⟨fun u v => ?_⟩
    rw [Subsingleton.elim u v]
  have hY : Y.Connected := SimpleGraph.pathGraph_connected 3
  have hYc : Yᶜ.Connected := by
    have adj : ∀ a b : Fin 4, (a, b) ∈ [((0 : Fin 4), (2 : Fin 4)), (0, 3), (3, 1)] → Yᶜ.Adj a b := by
      intro a b hab
      simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Y, SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
    have r0 : ∀ v : Fin 4, Yᶜ.Reachable 0 v := by
      intro v
      fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact (adj 0 3 (by simp)).reachable.trans (adj 3 1 (by simp)).reachable
      · exact (adj 0 2 (by simp)).reachable
      · exact (adj 0 3 (by simp)).reachable
    exact ⟨fun u v => (r0 u).symm.trans (r0 v)⟩
  have hXY : IsEmpty (X ≃g Y) := ⟨fun e => by
    have := Fintype.card_congr e.toEquiv
    simp at this⟩
  have hXYc : IsEmpty (X ≃g Yᶜ) := ⟨fun e => by
    have := Fintype.card_congr e.toEquiv
    simp at this⟩
  have hnoadj : ∀ p q : Fin 1 × Fin 4, ¬ (modularProduct X Y).Adj p q := by
    intro p q hpq
    simp only [modularProduct, SimpleGraph.fromRel_adj] at hpq
    rcases hpq with ⟨-, h1 | h1⟩ <;> rcases h1 with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact h2
    · exact h2.1 (Subsingleton.elim _ _)
    · exact h2
    · exact h2.1 (Subsingleton.elim _ _)
  let φ : modularProduct X Y ≃g modularProduct X Y :=
    { toEquiv := Equiv.swap ((0 : Fin 1), (0 : Fin 4)) ((0 : Fin 1), (1 : Fin 4))
      map_rel_iff' := fun {a b} => by
        constructor
        · intro hab; exact absurd hab (hnoadj _ _)
        · intro hab; exact absurd hab (hnoadj _ _) }
  obtain ⟨σ₁, σ₂, hσ⟩ := h 1 4 X Y hX hY hXc hYc hXY hXYc φ
  have e0 := hσ 0 0
  have e1 := hσ 0 1
  have e2 := hσ 0 2
  simp only [φ, RelIso.coe_fn_mk, Equiv.swap_apply_left, Equiv.swap_apply_right] at e0 e1
  have e2' : φ (0, 2) = (0, 2) := by
    simp only [φ, RelIso.coe_fn_mk]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> decide
  rw [e2'] at e2
  have s1 : σ₂ 1 = 0 := (congrArg Prod.snd e1).symm
  have s2 : σ₂ 2 = 2 := (congrArg Prod.snd e2).symm
  have hadj : Y.Adj 1 2 := by simp [Y, SimpleGraph.pathGraph_adj]
  have := σ₂.map_adj_iff.2 hadj
  rw [s1, s2] at this
  simp [Y, SimpleGraph.pathGraph_adj] at this
