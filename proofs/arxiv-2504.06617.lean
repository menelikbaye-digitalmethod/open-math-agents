import OMAStatements.S_arxiv_2504_06617
import Mathlib

open Finset SimpleGraph OMA.S_arxiv_2504_06617

namespace TreeRadiusExample

private lemma path_spectrum : ∃ a : ℝ, 9/5 ≤ a ∧ a ≤ 181/100 ∧ TreeRadius a := by
  let P : ℝ → ℝ := fun a => a^3-a^2-2*a+1
  obtain ⟨a, ha, hroot⟩ := intermediate_value_Icc (f := P)
    (by norm_num : (9/5:ℝ) ≤ 181/100) (by dsimp [P]; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (P (9/5)) (P (181/100)) by constructor <;> norm_num [P])
  obtain ⟨hlo,hhi⟩ := ha
  change a^3-a^2-2*a+1 = 0 at hroot
  let G := pathGraph 6
  letI adjDec : DecidableRel G.Adj := fun i j =>
    decidable_of_iff _ (pathGraph_adj (u := i) (v := j)).symm
  refine ⟨a, hlo, hhi, 6, by decide, G, adjDec, ?_, ?_⟩
  · apply G.isTree_iff_connected_and_card.mpr
    refine ⟨pathGraph_connected 5, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, G.card_edgeSet, Fintype.card_fin]
    have h : 2 * G.edgeFinset.card = 10 := G.two_mul_card_edgeFinset.trans (by decide +kernel)
    omega
  · let f : Fin 6 → ℝ := ![1,a,a^2-1,a^2-1,a,1]
    refine ⟨f, ?_, ?_⟩
    · intro v
      fin_cases v <;> norm_num [f] <;> nlinarith [le_abs_self a, sq_nonneg (a-1)]
    · intro v
      rw [G.neighborFinset_eq_filter, Finset.sum_filter]
      fin_cases v <;> norm_num [Fin.sum_univ_succ, f, G, pathGraph_adj] <;> nlinarith

private lemma gap {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (lo : 9/5 ≤ a) (hi : a ≤ 181/100) (hr : HasRadius G a) :
    G.maxDegree ≠ 3 := by
  intro deg
  obtain ⟨f, pf, hf⟩ := hr
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u, hdeg⟩ := G.exists_maximal_degree_vertex
  have card : (G.neighborFinset u).card = 3 := by rw [G.card_neighborFinset_eq_degree, ← hdeg, deg]
  have single {i j : Fin n} (hij : G.Adj i j) : f j ≤ a*f i := by
    rw [hf i]
    exact single_le_sum (fun k _ => (pf k).le) ((G.mem_neighborFinset _ _).mpr hij)
  have upper (i : Fin n) : a*f i ≤ (181/100)*f i :=
    mul_le_mul_of_nonneg_right hi (pf i).le
  have lower (i : Fin n) : (9/5)*f i ≤ a*f i :=
    mul_le_mul_of_nonneg_right lo (pf i).le
  have ex : ∃ v ∈ G.neighborFinset u, (59/100)*f u < f v := by
    by_contra! hh
    have h := sum_le_sum hh
    rw [sum_const, card, ← hf u] at h
    norm_num at h
    linarith [lower u, pf u]
  obtain ⟨v, hv, heavy⟩ := ex
  have vu := ((G.mem_neighborFinset _ _).mp hv).symm
  have uv := (G.mem_neighborFinset _ _).mpr vu
  have extra : ∃ w ∈ (G.neighborFinset v).erase u, True := by
    by_contra! hh
    have he : (G.neighborFinset v).erase u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      simpa using hh
    have hs := sum_erase_add (G.neighborFinset v) f uv
    rw [he, sum_empty, zero_add, ← hf v] at hs
    linarith [lower v, pf u]
  obtain ⟨w, hw, _⟩ := extra
  have hsw := single_le_sum (fun k _ => (pf k).le) hw
  have hvsum := sum_erase_add (G.neighborFinset v) f uv
  rw [← hf v] at hvsum
  have hwv := single ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hw)).symm
  have hc : ((G.neighborFinset u).erase v).card = 2 := by rw [card_erase_of_mem hv, card]
  have hrest : ∑ j ∈ (G.neighborFinset u).erase v, f u ≤
      ∑ j ∈ (G.neighborFinset u).erase v, (181/100:ℝ)*f j := by
    apply sum_le_sum
    intro j hj
    exact (single ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hj)).symm).trans (upper j)
  rw [sum_const, hc, ← mul_sum] at hrest
  norm_num at hrest
  have husum := sum_erase_add (G.neighborFinset u) f hv
  rw [← hf u] at husum
  linarith [upper u, upper v, upper w, pf u]

end TreeRadiusExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_06617.main) := by
  intro h
  obtain ⟨a, hlo, hhi, hr⟩ := TreeRadiusExample.path_spectrum
  have hsq : a^2 ≤ (181/100:ℝ)^2 := sq_le_sq₀ (by linarith) (by norm_num) |>.2 hhi
  have hlow : (9/5:ℝ)^2 ≤ a^2 := (sq_le_sq₀ (by norm_num) (by linarith)).2 hlo
  obtain ⟨n, hn, G, inst, _, hrad, hd⟩ := h a hr (by linarith) 3 (by norm_num at * <;> linarith)
    (by norm_num at * <;> linarith)
  exact TreeRadiusExample.gap hn G a hlo hhi hrad hd
