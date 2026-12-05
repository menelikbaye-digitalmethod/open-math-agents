import OMAStatements.S_mo_308423

namespace OMA.X_mo_308423

open OMA.S_mo_308423

def P3 : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> omega⟩

theorem tree_single {n : ℕ} (U : Finset (Fin n)) (a : Fin n) (ha : a ∈ U)
    (hU : ∀ x ∈ U, x = a) : (⊥ : SimpleGraph {u // u ∈ U}).IsTree := by
  have hsub : ∀ x y : {u // u ∈ U}, x = y := fun x y =>
    Subtype.ext ((hU x.1 x.2).trans (hU y.1 y.2).symm)
  haveI : Nonempty {u // u ∈ U} := ⟨⟨a, ha⟩⟩
  exact ⟨SimpleGraph.Connected.mk (fun x y => by rw [hsub x y]), SimpleGraph.isAcyclic_bot⟩

theorem indep_single {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    independent G {a} {b} := by
  refine ⟨{a}, {b}, subset_rfl, subset_rfl, Finset.disjoint_singleton.mpr hab,
    ⟨⊥, bot_le, tree_single {a} a (Finset.mem_singleton_self a) (fun x hx => Finset.mem_singleton.mp hx)⟩,
    ⟨⊥, bot_le, tree_single {b} b (Finset.mem_singleton_self b) (fun x hx => Finset.mem_singleton.mp hx)⟩⟩

instance : DecidableRel P3.Adj := fun a b =>
  inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

theorem adj_one : ∀ x y : Fin 3, P3.Adj x y → x = 1 ∨ y = 1 := by decide

theorem indep_mono {n : ℕ} (G : SimpleGraph (Fin n)) (A B A' B' : Finset (Fin n))
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : independent G A B) : independent G A' B' := by
  obtain ⟨U, V, hAU, hBV, rest⟩ := h
  exact ⟨U, V, hA.trans hAU, hB.trans hBV, rest⟩

end OMA.X_mo_308423

open OMA.X_mo_308423 in
theorem OMA.solution : type_of% @OMA.S_mo_308423.main := by
  refine ⟨3, P3, {0, 2}, {1}, by decide, ?_, ?_⟩
  · rintro ⟨U, V, hA, hB, hUV, ⟨T, hT, htree⟩, -⟩
    have h1 : (1 : Fin 3) ∉ U := fun h => Finset.disjoint_left.mp hUV h (hB (Finset.mem_singleton_self 1))
    have h0 : (0 : Fin 3) ∈ U := hA (by decide)
    have h2 : (2 : Fin 3) ∈ U := hA (by decide)
    have hbot : ∀ T' : SimpleGraph {u // u ∈ U}, T' ≤ P3.induce (↑U : Set (Fin 3)) → T' = ⊥ := by
      intro T' hT'
      ext x y
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hxy
      have h' := hT' hxy
      simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply] at h'
      rcases adj_one _ _ h' with e | e
      · exact h1 (e ▸ x.2)
      · exact h1 (e ▸ y.2)
    have hr := htree.connected.preconnected ⟨0, h0⟩ ⟨2, h2⟩
    rw [hbot T hT, SimpleGraph.reachable_bot] at hr
    have e := congrArg Subtype.val hr
    simp only at e
    exact absurd e (by decide)
  · intro A' hA' B' hB' hc
    rcases Finset.subset_singleton_iff.mp hB' with rfl | rfl
    · rw [Finset.card_empty, Finset.card_eq_zero] at hc
      subst hc
      exact indep_mono P3 {0} {1} ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _)
        (indep_single P3 0 1 (by decide))
    · rw [Finset.card_singleton, Finset.card_eq_one] at hc
      obtain ⟨a, rfl⟩ := hc
      have ha : a ∈ ({0, 2} : Finset (Fin 3)) := hA' (Finset.mem_singleton_self a)
      exact indep_single P3 a 1 (by
        intro e; subst e; revert ha; decide)
