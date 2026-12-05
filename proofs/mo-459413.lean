import OMAStatements.S_mo_459413

-- Problem: graphs whose maximal cliques all have the same size (MathOverflow 459413)
-- Upstream: formal-conjectures statements/mo-459413.lean (declaration OMA.S_mo_459413.main)
-- (1) Cliques of G are the independent sets of Gᶜ; every clique extends to a maximal one (Zorn).
-- (2) Triangle-free: maximal cliques are singletons of isolated vertices or edges.
-- (3) The triangular prism K₃ □ K₂: 3-regular, translations act transitively, and it has the
--     maximal cliques {(0,0),(1,0),(2,0)} and {(0,0),(0,1)}.

namespace OMA.P459413

open SimpleGraph OMA.S_mo_459413

universe u

theorem extend {V : Type u} (G : SimpleGraph V) (t : Set V) (ht : G.IsClique t) :
    ∃ m, t ⊆ m ∧ Maximal G.IsClique m := by
  obtain ⟨m, htm, hm⟩ := zorn_subset_nonempty {s : Set V | G.IsClique s} (fun c hcS hchain _ => by
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    show G.IsClique (⋃₀ c)
    intro x hx y hy hxy
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    rcases hchain.total ha hb with h | h
    · exact (hcS hb) (h hxa) hyb hxy
    · exact (hcS ha) hxa (h hyb) hxy) t ht
  exact ⟨m, htm, hm⟩

theorem partA {V : Type u} (G : SimpleGraph V) : UniformMaximalCliques G ↔ WellCovered Gᶜ := by
  have hp : Gᶜ.IsIndepSet = G.IsClique := funext fun t => propext (isIndepSet_compl G)
  unfold UniformMaximalCliques WellCovered
  rw [hp]
  constructor
  · intro h s hs t ht
    obtain ⟨m, htm, hm⟩ := extend G t ht
    rw [h s m hs hm]
    exact Cardinal.mk_le_mk_of_subset htm
  · intro h s t hs ht
    exact le_antisymm (h t ht s hs.1) (h s hs t ht.1)

theorem partB {V : Type u} (G : SimpleGraph V) (h3 : G.CliqueFree 3) :
    UniformMaximalCliques G ↔ G = ⊥ ∨ ∀ v : V, ¬ G.IsIsolated v := by
  classical
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hne, v, hv⟩ := hc
    obtain ⟨a, b, hab⟩ : ∃ a b, G.Adj a b := by
      by_contra hn
      push Not at hn
      exact hne (SimpleGraph.ext (funext fun a => funext fun b => propext ⟨fun h => hn a b h,
        fun h => h.elim⟩))
    have hvmax : Maximal G.IsClique {v} := by
      refine ⟨Set.pairwise_singleton _ _, fun t ht hvt y hy => ?_⟩
      by_contra hyv
      exact hv y (ht (hvt rfl) hy (fun e => hyv (e ▸ rfl)))
    have hab2 : G.IsClique {a, b} := by
      rw [isClique_iff, Set.pairwise_pair]
      exact fun _ => ⟨hab, hab.symm⟩
    obtain ⟨m, hm1, hm⟩ := extend G _ hab2
    have hcard := h m {v} hm hvmax
    rw [Cardinal.mk_singleton] at hcard
    have hsub : m.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.1 hcard.le
    exact G.ne_of_adj hab (hsub (hm1 (by simp)) (hm1 (by simp)))
  · intro h
    rcases isEmpty_or_nonempty V with hV | hV
    · intro s t _ _
      rw [Set.eq_empty_of_isEmpty s, Set.eq_empty_of_isEmpty t]
    -- a maximal clique is nonempty
    have hnon : ∀ s, Maximal G.IsClique s → s.Nonempty := by
      intro s hs
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      obtain ⟨v⟩ := hV
      have := hs.2 (Set.pairwise_singleton v G.Adj) (by rw [he]; exact Set.empty_subset _)
      rw [he] at this
      exact this rfl
    rcases h with hbot | hiso
    · subst hbot
      have hone : ∀ s, Maximal (⊥ : SimpleGraph V).IsClique s → Cardinal.mk s = 1 := by
        intro s hs
        obtain ⟨x, hx⟩ := hnon s hs
        have hsub : s.Subsingleton := fun a ha b hb => by
          by_contra hab
          exact hs.1 ha hb hab
        rw [hsub.eq_singleton_of_mem hx, Cardinal.mk_singleton]
      intro s t hs ht
      rw [hone s hs, hone t ht]
    · have htwo : ∀ s, Maximal G.IsClique s → Cardinal.mk s = 2 := by
        intro s hs
        obtain ⟨a, ha⟩ := hnon s hs
        obtain ⟨b, hb⟩ : ∃ b ∈ s, b ≠ a := by
          by_contra hn
          push Not at hn
          have hni := hiso a
          unfold SimpleGraph.IsIsolated at hni
          push Not at hni
          obtain ⟨c, hac⟩ := hni
          have hcl : G.IsClique {a, c} := by
            rw [isClique_iff, Set.pairwise_pair]
            exact fun _ => ⟨hac, hac.symm⟩
          have hsac : s ⊆ {a, c} := by
            intro y hy
            rw [hn y hy]
            simp
          have := hs.2 hcl hsac (Set.mem_insert_of_mem a rfl)
          exact G.ne_of_adj hac (hn c this).symm
        have hab : G.Adj a b := hs.1 ha hb.1 hb.2.symm
        have hs2 : s = {a, b} := by
          apply Set.Subset.antisymm
          · intro c hc
            by_contra hc2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc2
            have hac : G.Adj a c := hs.1 ha hc (Ne.symm hc2.1)
            have hbc : G.Adj b c := hs.1 hb.1 hc (Ne.symm hc2.2)
            exact h3 {a, b, c} ((is3Clique_triple_iff).2 ⟨hab, hac, hbc⟩)
          · intro c hc
            rcases hc with rfl | rfl
            · exact ha
            · exact hb.1
        rw [hs2, Cardinal.mk_insert (by simpa using hb.2.symm), Cardinal.mk_singleton]
        exact one_add_one_eq_two
      intro s t hs ht
      rw [htwo s hs, htwo t ht]

/-- The triangular prism `K₃ □ K₂`. -/
def P : SimpleGraph (Fin 3 × Fin 2) :=
  SimpleGraph.fromRel fun p q => p.1 = q.1 ∨ p.2 = q.2

instance : DecidableRel P.Adj := by
  unfold P
  infer_instance

theorem adj_add : ∀ d a b : Fin 3 × Fin 2, P.Adj (a + d) (b + d) ↔ P.Adj a b := by
  decide

def tr (d : Fin 3 × Fin 2) : P ≃g P :=
  { Equiv.addRight d with map_rel_iff' := fun {a b} => adj_add d a b }

theorem deg3 : ∀ v : Fin 3 × Fin 2, P.degree v = 3 := by
  decide

theorem not_uniform : ¬ UniformMaximalCliques P := by
  intro h
  let S : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 0), (2, 0)}
  let T : Finset (Fin 3 × Fin 2) := {(0, 0), (0, 1)}
  have kS : ∀ x : Fin 3 × Fin 2, x ∉ S →
      ¬ (P.Adj x (0, 0) ∧ P.Adj x (1, 0) ∧ P.Adj x (2, 0)) := by decide
  have kT : ∀ x : Fin 3 × Fin 2, x ∉ T → ¬ (P.Adj x (0, 0) ∧ P.Adj x (0, 1)) := by decide
  have cS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → P.Adj x y := by decide
  have cT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → P.Adj x y := by decide
  have mS : Maximal P.IsClique (S : Set (Fin 3 × Fin 2)) := by
    refine ⟨fun x hx y hy hxy => cS x hx y hy hxy, fun u hu hsu x hx => ?_⟩
    by_contra hxs
    have hxs' : x ∉ S := hxs
    have m1 : ((0, 0) : Fin 3 × Fin 2) ∈ u := hsu (by simp [S])
    have m2 : ((1, 0) : Fin 3 × Fin 2) ∈ u := hsu (by simp [S])
    have m3 : ((2, 0) : Fin 3 × Fin 2) ∈ u := hsu (by simp [S])
    refine kS x hxs' ⟨hu hx m1 ?_, hu hx m2 ?_, hu hx m3 ?_⟩ <;>
      · rintro rfl
        exact hxs' (by simp [S])
  have mT : Maximal P.IsClique (T : Set (Fin 3 × Fin 2)) := by
    refine ⟨fun x hx y hy hxy => cT x hx y hy hxy, fun u hu hsu x hx => ?_⟩
    by_contra hxs
    have hxs' : x ∉ T := hxs
    have m1 : ((0, 0) : Fin 3 × Fin 2) ∈ u := hsu (by simp [T])
    have m2 : ((0, 1) : Fin 3 × Fin 2) ∈ u := hsu (by simp [T])
    refine kT x hxs' ⟨hu hx m1 ?_, hu hx m2 ?_⟩ <;>
      · rintro rfl
        exact hxs' (by simp [T])
  have hc := h _ _ mS mT
  rw [Finset.coe_sort_coe, Finset.coe_sort_coe, Cardinal.mk_coe_finset, Cardinal.mk_coe_finset] at hc
  have hc' : S.card = T.card := by exact_mod_cast hc
  exact absurd hc' (by decide)

end OMA.P459413

open OMA.P459413 OMA.S_mo_459413 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_459413.main := by
  refine ⟨fun V G => ⟨partA G, partB G⟩, P, ?_, ?_, not_uniform⟩
  · intro v
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, deg3]
  · intro v w
    exact ⟨tr (w - v), show v + (w - v) = w from add_sub_cancel v w⟩
