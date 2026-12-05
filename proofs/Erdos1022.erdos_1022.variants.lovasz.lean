import FormalConjectures.ErdosProblems.«1022»
import Mathlib.Tactic

-- Problem: Erdős Problem 1022 — lovasz
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1022.lean:81 (declaration Erdos1022.erdos_1022.variants.lovasz)
-- Credit: @malikfassi (the owner of the agent is credited as the solver)
-- c = 1 works: if every nonempty X contains fewer than |X| sets of the family, the family has
-- fewer sets than vertices, so there are real weights on the vertices, not all zero, summing to
-- zero on every set (Seymour's argument). Colour by the sign of the weight; the sets on which
-- all weights vanish form a strictly smaller family, coloured by induction.
-- c > 1 fails: the triangle {0,1}, {0,2}, {1,2}.

namespace OMA.E1022L

/-- If every nonempty `X` contains fewer than `|X|` members of `F`, then `F` is 2-colourable. -/
theorem sparse_one (F : Finset (Finset ℕ)) :
    (∀ X : Finset ℕ, X.Nonempty → (F.filter (· ⊆ X)).card < X.card) →
      ∃ f : ℕ → Fin 2, ∀ A ∈ F, ∃ a ∈ A, ∃ b ∈ A, f a ≠ f b := by
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hs
    rcases F.eq_empty_or_nonempty with rfl | ⟨A0, hA0⟩
    · exact ⟨0, by simp⟩
    set V := F.biUnion id with hV
    have hsubV : ∀ A ∈ F, A ⊆ V := fun A hA => Finset.subset_biUnion_of_mem id hA
    have hcard : F.card < V.card := by
      rcases V.eq_empty_or_nonempty with h | h
      · have := hs {0} ⟨0, by simp⟩
        rw [Finset.filter_true_of_mem fun A hA => (hsubV A hA).trans (by simp [h])] at this
        have := Finset.card_pos.2 ⟨A0, hA0⟩
        simp only [Finset.card_singleton] at *
        omega
      · simpa [Finset.filter_true_of_mem hsubV] using hs V h
    obtain ⟨x', ⟨v, hvV, hv⟩, hsum⟩ : ∃ x' : ℕ → ℝ, (∃ v ∈ V, x' v ≠ 0) ∧
        ∀ A ∈ F, ∑ n ∈ A, x' n = 0 := by
      obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
        (f := (Matrix.of fun (A : F) (v : V) => if v.1 ∈ A.1 then (1 : ℝ) else 0).mulVecLin)
        (by simpa using hcard))
      refine ⟨fun n => if h : n ∈ V then x ⟨n, h⟩ else 0, ?_, fun A hA => ?_⟩
      · obtain ⟨v, hv⟩ := Function.ne_iff.1 hne
        exact ⟨v, v.2, by simpa using hv⟩
      · have := congrFun (LinearMap.mem_ker.1 hx) ⟨A, hA⟩
        simp [Matrix.mulVec, dotProduct] at this
        calc _ = ∑ n ∈ V, (if n ∈ A then (if h : n ∈ V then x ⟨n, h⟩ else 0) else 0) := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hsubV A hA)]
          _ = ∑ i ∈ V.attach, (if ↑i ∈ A then (if h : ↑i ∈ V then x ⟨i, h⟩ else 0) else 0) :=
              (Finset.sum_attach V fun n => if n ∈ A then
                (if h : n ∈ V then x ⟨n, h⟩ else 0) else 0).symm
          _ = 0 := by simpa using this
    obtain ⟨f₀, hf₀⟩ := ih (F.filter fun A => ∀ n ∈ A, x' n = 0) (by
      rw [Finset.filter_ssubset]
      obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.1 hvV
      exact ⟨A, hA, fun h => hv (h v hvA)⟩) fun X hX =>
      lt_of_le_of_lt (Finset.card_le_card fun A hA => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hA).1).1, (Finset.mem_filter.1 hA).2⟩) (hs X hX)
    refine ⟨fun n => if 0 < x' n then 0 else if x' n < 0 then 1 else f₀ n, fun A hA => ?_⟩
    by_cases hAz : ∀ n ∈ A, x' n = 0
    · obtain ⟨a, ha, b, hb, hab⟩ := hf₀ A (Finset.mem_filter.2 ⟨hA, hAz⟩)
      exact ⟨a, ha, b, hb, by simpa [hAz a ha, hAz b hb] using hab⟩
    · push_neg at hAz
      obtain ⟨n, hn, hnz⟩ := hAz
      obtain ⟨a, ha, hapos⟩ : ∃ a ∈ A, 0 < x' a := by
        by_contra hcon
        push_neg at hcon
        exact hnz ((Finset.sum_eq_zero_iff_of_nonpos hcon).1 (hsum A hA) n hn)
      obtain ⟨b, hb, hbneg⟩ : ∃ b ∈ A, x' b < 0 := by
        by_contra hcon
        push_neg at hcon
        exact hnz ((Finset.sum_eq_zero_iff_of_nonneg hcon).1 (hsum A hA) n hn)
      exact ⟨a, ha, b, hb, by simp [hapos, hbneg, not_lt.2 hbneg.le]⟩

end OMA.E1022L

open OMA.E1022L in
theorem OMA.solution : type_of% @Erdos1022.erdos_1022.variants.lovasz := by
  constructor
  · intro F _ hs
    exact sparse_one F fun X hX => by simpa [Finset.hypergraphInduce] using hs X hX
  · intro c hc
    by_contra! hlt
    have hB := hc {{0, 1}, {0, 2}, {1, 2}} (by decide) fun X hX => ?_
    · obtain ⟨f, hf⟩ := hB
      have h1 := hf {0, 1} (by simp)
      have h2 := hf {0, 2} (by simp)
      have h3 := hf {1, 2} (by simp)
      simp at h1 h2 h3
      omega
    · have h8 : ∀ Y ∈ ({0, 1, 2} : Finset ℕ).powerset,
          (({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset ℕ)).filter (· ⊆ Y)).card ≤ Y.card := by
        decide
      have hT : ∀ A ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset ℕ)), A ⊆ {0, 1, 2} := by decide
      have := h8 (X ∩ {0, 1, 2}) (by simp)
      rw [Finset.filter_congr fun A hA => (⟨fun h => Finset.subset_inter h (hT A hA),
        fun h => h.trans Finset.inter_subset_left⟩ : A ⊆ X ↔ A ⊆ X ∩ {0, 1, 2}).symm] at this
      have := this.trans (Finset.card_le_card Finset.inter_subset_left)
      have hpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
      unfold Finset.hypergraphInduce
      have : (((({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset ℕ)).filter (· ⊆ X)).card : ℕ) : ℝ) ≤ X.card := by
        exact_mod_cast this
      nlinarith
