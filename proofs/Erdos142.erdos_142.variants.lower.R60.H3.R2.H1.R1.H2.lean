import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1
import Mathlib

/-!
# Average-Share Member Extraction for Finite Covers (`Erdos142...R60.H3.R2.H1.R1.H2`)

Given a nonempty finite set `s : Finset ℕ` covered by `U : Fin q → Set ℕ`, the induced finite pieces
`F j = s.filter (· ∈ U j)` cover `s`, and `q > 0` follows from `s.Nonempty`. Choosing `j : Fin q`
maximizing `(F j).card` gives `s.card ≤ ∑ i, (F i).card ≤ q * (F j).card`.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1.H2 := by
  intro s q U hs hcov
  classical
  obtain ⟨x₀, hx₀⟩ := hs
  obtain ⟨j₀, _⟩ := hcov x₀ hx₀
  let F : Fin q → Finset ℕ := fun j => s.filter (fun x => x ∈ U j)
  have huniv : (Finset.univ : Finset (Fin q)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image Finset.univ (fun i => (F i).card) huniv
  refine ⟨j, F j, Finset.filter_subset _ s, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  · have hsub : s ⊆ Finset.univ.biUnion F := by
      intro x hx
      obtain ⟨i, hi⟩ := hcov x hx
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
    calc s.card
        ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin q, (F i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin q, (F j).card := Finset.sum_le_sum (fun i hi => hjmax i hi)
      _ = q * (F j).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
