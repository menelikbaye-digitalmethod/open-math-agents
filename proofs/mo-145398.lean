import OMAStatements.S_mo_145398
import Mathlib
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_145398.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ ν _ _
    refine ⟨{ Has := fun A => MeasurableSet A ∧ μ A = ν A,
              has_empty := ⟨MeasurableSet.empty, by simp⟩,
              has_compl := ?_,
              has_iUnion_nat := ?_ }, fun A => Iff.rfl⟩
    · intro a h
      refine ⟨h.1.compl, ?_⟩
      rw [measure_compl h.1 (measure_ne_top μ a), measure_compl h.1 (measure_ne_top ν a), h.2,
        measure_univ, measure_univ]
    · intro f hd hf
      refine ⟨MeasurableSet.iUnion (fun i => (hf i).1), ?_⟩
      rw [measure_iUnion hd (fun i => (hf i).1), measure_iUnion hd (fun i => (hf i).1)]
      congr 1
      funext i
      exact (hf i).2
  · intro μ ν _ _ h
    apply Measure.ext_of_singleton
    have hpair : ∀ i j : Fin 4, i ≠ j → μ {i, j} = ν {i, j} := fun i j hij =>
      h _ (Or.inr (Or.inr (Set.ncard_pair hij)))
    have hsplit : ∀ (m : Measure (Fin 4)) (i j : Fin 4), i ≠ j → m {i, j} = m {i} + m {j} := by
      intro m i j hij
      rw [Set.insert_eq, measure_union (Set.disjoint_singleton.2 hij) (measurableSet_singleton j)]
    have key : ∀ i j : Fin 4, i ≠ j →
        (μ {i}).toReal + (μ {j}).toReal = (ν {i}).toReal + (ν {j}).toReal := by
      intro i j hij
      have := congrArg ENNReal.toReal (hpair i j hij)
      rw [hsplit μ i j hij, hsplit ν i j hij, ENNReal.toReal_add (measure_ne_top _ _)
        (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
      exact this
    intro a
    obtain ⟨b, c, hab, hac, hbc⟩ : ∃ b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      revert a
      decide
    have h1 := key a b hab
    have h2 := key a c hac
    have h3 := key b c hbc
    have : (μ {a}).toReal = (ν {a}).toReal := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
