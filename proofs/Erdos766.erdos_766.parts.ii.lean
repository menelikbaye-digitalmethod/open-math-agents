import FormalConjectures.ErdosProblems.«766»

open Erdos766 SimpleGraph
open scoped SimpleGraph

private lemma ef {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) : (fromEdgeSet s).edgeSet = s := by
  rw [edgeSet_fromEdgeSet]
  exact sdiff_eq_left.2 (Set.disjoint_left.2 fun _ he hd => G.not_isDiag_of_mem_edgeSet (hs he) hd)

private lemma sw {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (hl : l ≤ G.edgeSet.ncard) : ∃ H ≤ G, H.edgeSet.ncard = l := by
  obtain ⟨s, hs, hcard⟩ := Set.exists_subset_card_eq hl
  exact ⟨fromEdgeSet s, by rwa [← edgeSet_subset_edgeSet, ef hs], by rwa [ef hs]⟩

private lemma ce (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  simpa [← Set.ncard_coe_finset] using card_edgeFinset_top_eq_card_choose_two (V := Fin n)

theorem OMA.solution : type_of% @Erdos766.erdos_766.parts.ii := by
  intro k
  filter_upwards [Filter.eventually_ge_atTop k] with n hn l _ l' hl' hll'
  have hsq : k ^ 2 / 4 ≤ k.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
    have := Nat.div_mul_le_self (k ^ 2) 4
    rcases k with _ | _ | k <;> simp at * ; nlinarith
  have hl'c : l' ≤ k.choose 2 := hl'.2.trans hsq
  let forces (t : ℕ) := ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = t →
    ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = l' ∧ H ⊑ G
  have hc : forces (n.choose 2) := fun G hG => by
    have : G = ⊤ := edgeSet_injective <| Set.eq_of_subset_of_ncard_le (edgeSet_mono le_top) (by rw [ce, hG])
    obtain ⟨H, _, hH⟩ := sw (G := (⊤ : SimpleGraph (Fin k))) (l := l') (by rwa [ce])
    exact ⟨H, hH, this ▸ isContained_top_iff.mpr ⟨Fin.castLEEmb hn⟩⟩
  let m := forcingNumber n k l'
  have hm : m ≤ n.choose 2 := forcingNumber_le hc
  have hforce : forces m := Nat.sInf_mem (s := {t | forces t}) ⟨n.choose 2, hc⟩
  have hmpos : 0 < m := by
    by_contra! h
    obtain ⟨H, hH, hcopy⟩ := hforce ⊥ (by simp; omega)
    obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp hcopy
    rw [comap_bot] at hf
    simp [le_bot_iff.mp hf] at hH; omega
  suffices forcingNumber n k l ≤ m - 1 by omega
  refine forcingNumber_le fun G hG => ?_
  obtain ⟨s, hGs, hstop, hs⟩ := Set.exists_subsuperset_card_eq (edgeSet_mono (G₂ := ⊤) le_top)
    (show G.edgeSet.ncard ≤ m by omega) (by rwa [ce])
  obtain ⟨H, hH, hcopy⟩ := hforce (fromEdgeSet s) (by rwa [ef hstop])
  obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp hcopy
  have hcount : H.edgeSet.ncard ≤ ((fromEdgeSet s).edgeSet \ G.edgeSet).ncard + (G.comap f).edgeSet.ncard := by
    refine (Set.ncard_le_ncard_sdiff_add_ncard _ _).trans (Nat.add_le_add_right ?_ _)
    refine Set.ncard_le_ncard_of_injOn f.sym2Map ?_ f.sym2Map.injective.injOn
    intro e; induction e using Sym2.ind with | _ a b => exact fun he => ⟨hf he.1, he.2⟩
  rw [Set.ncard_sdiff (edgeSet_mono (by rwa [le_fromEdgeSet_iff])), ef hstop, hs, hG, hH] at hcount
  obtain ⟨K, hK, hcard⟩ := sw (G := G.comap f) (l := l) (by omega)
  exact ⟨K, hcard, isContained_iff_exists_le_comap.mpr ⟨f, hK⟩⟩
