import OMAStatements.S_mo_364520
import Mathlib

open OMA.S_mo_364520 Set

noncomputable def U : Matroid (Fin 4) :=
  (IndepMatroid.ofFinite finite_univ (fun I => I.ncard ≤ 2) (by simp)
    (fun I J hJ hIJ => (ncard_le_ncard hIJ).trans hJ)
    (fun I J hI hJ hlt => by
      obtain ⟨e, heJ, heI⟩ := not_subset.1 fun h => (ncard_le_ncard h).not_gt hlt
      exact ⟨e, heJ, heI, by have := ncard_insert_le e I; omega⟩)
    (fun I _ => subset_univ I)).matroid

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364520.main) := by
  intro h
  have hi (I : Set (Fin 4)) : U.Indep I ↔ I.ncard ≤ 2 := by simp [U]
  have hc (C : Set (Fin 4)) : U.IsCircuit C ↔ C.ncard = 3 := by
    simp only [Matroid.isCircuit_iff_forall_ssubset, Matroid.Dep, hi]
    refine ⟨fun ⟨⟨h1, _⟩, h2⟩ => ?_, fun h3 => ⟨⟨by omega, subset_univ C⟩, fun I hI => ?_⟩⟩
    · by_contra
      obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (show 3 ≤ C.ncard by omega)
      have := h2 (ht.ssubset_of_ne (by rintro rfl; omega))
      omega
    · have := ncard_lt_ncard hI
      omega
  obtain ⟨B, hB⟩ := U.exists_isBase
  have hb := (hi B).1 hB.indep
  have hm := h _ U B.ncard 3 (toFinite _) ⟨B, hB, rfl⟩ (by decide)
    ⟨{0, 1, 2}, (hc _).2 (by rw [ncard_eq_toFinset_card']; decide), by rw [ncard_eq_toFinset_card']; decide⟩
    (fun C hC => ((hc C).1 hC).ge)
  simp only [hc, and_self] at hm
  have hn : {C : Set (Fin 4) | C.ncard = 3}.ncard = 4 := by simpa using ncard_powerset_ncard (finite_univ (α := Fin 4)) 3
  rw [hn, show U.E = univ from rfl, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hm
  generalize B.ncard = r at hb hm
  interval_cases r <;> omega
