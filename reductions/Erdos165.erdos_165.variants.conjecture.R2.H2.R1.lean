import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R2

/-! Separate graphs of average degree at most k/2 using Shearer's independence
bound. At higher average degree it suffices to find one independent set of
large total degree. Triangle-freeness bounds
every degree by k-1, and edge minimality supplies exchange witnesses. -/

namespace OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1

open Filter SimpleGraph

/-- A weak form of Shearer's average-degree bound (Discrete Math. 46, 1983, doi:10.1016/0012-365X(83)90273-X).
Writing the degree condition as a sum avoids division for an empty graph. -/
def H1 : Prop :=
  ∀ (d : ℝ), 2 ≤ d → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
    2 * (G.edgeSet.ncard : ℝ) ≤ n * d →
    ∃ S : Finset (Fin n), G.IsIndepSet S ∧ n * (Real.log d - 1) ≤ S.card * d

/-- A sufficient weighted independence estimate for dense graphs. At every edge either endpoint extends the same independent (k-2)-set.
The disjoint-set and exchange hypotheses are available for choosing this set. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → G.IndepSetFree k →
    (n : ℝ) * (k / 2 : ℝ) < 2 * (G.edgeSet.ncard : ℝ) →
    (∀ u v, G.Adj u v → ∃ S : Finset (Fin n), u ∉ S ∧ v ∉ S ∧
      S.card = k - 2 ∧ G.IsNIndepSet (k - 1) (insert u S) ∧
      G.IsNIndepSet (k - 1) (insert v S)) →
    (∀ S : Finset (Fin n), G.IsIndepSet S →
      ∃ T : Finset (Fin n), Disjoint S T ∧ G.IsNIndepSet (k - 1) T) →
    ∃ S : Finset (Fin n), G.IsIndepSet S ∧
      2 * n * Real.log k ≤ (1 + ε) * (∑ v ∈ S, (G.neighborSet v).ncard : ℕ)

lemma edge_witness {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    (hm : Minimal (fun H : SimpleGraph V ↦ H.IndepSetFree (r + 2)) G)
    {u v : V} (huv : G.Adj u v) :
    ∃ S : Finset V, u ∉ S ∧ v ∉ S ∧ S.card = r ∧
      G.IsNIndepSet (r + 1) (insert u S) ∧ G.IsNIndepSet (r + 1) (insert v S) := by
  have hc : Maximal (fun H : SimpleGraph V ↦ H.CliqueFree (r + 2)) Gᶜ := by
    refine ⟨G.cliqueFree_compl.mpr hm.prop, ?_⟩
    intro H hH hle
    have hHG : Hᶜ ≤ G := by simpa using compl_le_compl hle
    have hGH := hm.le_of_le (H.indepSetFree_compl.mpr hH) hHG
    exact le_compl_comm.mp hGH
  obtain ⟨S, hu, hv, h₁, h₂⟩ := exists_of_maximal_cliqueFree_not_adj hc huv.ne
    (fun h ↦ h.2 huv)
  refine ⟨S, hu, hv, ?_, G.isNClique_compl.mp h₁, G.isNClique_compl.mp h₂⟩
  have hcard := h₁.card_eq
  simpa [Finset.card_insert_of_notMem hu] using hcard

lemma indep_card_lt {n k : ℕ} {G : SimpleGraph (Fin n)} (hi : G.IndepSetFree k)
    {S : Finset (Fin n)} (hS : G.IsIndepSet S) : S.card < k := by
  by_contra! h
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq h
  exact hi T ⟨hS.mono (by exact_mod_cast hTS), hT⟩

lemma total_degree_bound {n k : ℕ} {G : SimpleGraph (Fin n)}
    (ht : G.CliqueFree 3) (hi : G.IndepSetFree k) {S : Finset (Fin n)}
    (hS : G.IsIndepSet S) :
    ∑ v ∈ S, (G.neighborSet v).ncard ≤ (k - 1) ^ 2 := by
  classical
  have degree (v : Fin n) : (G.neighborSet v).ncard ≤ k - 1 := by
    have hn := G.isIndepSet_neighborSet_of_triangleFree ht v
    rw [← G.coe_neighborFinset v] at hn ⊢
    rw [Set.ncard_coe_finset]
    have := indep_card_lt hi hn
    omega
  calc
    ∑ v ∈ S, (G.neighborSet v).ncard ≤ ∑ _v ∈ S, (k - 1) :=
      Finset.sum_le_sum (fun v _ ↦ degree v)
    _ = S.card * (k - 1) := by simp
    _ ≤ (k - 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by have := indep_card_lt hi hS; omega)

lemma small_degree_bound {ε : ℝ} (hε : 0 < ε) {n k : ℕ} (hk : 4 ≤ k)
    (hlog : (1 + ε) * (Real.log 2 + 1) / ε ≤ Real.log k)
    (G : SimpleGraph (Fin n)) (hi : G.IndepSetFree k)
    (S : Finset (Fin n)) (hS : G.IsIndepSet S)
    (hsize : (n : ℝ) * (Real.log (k / 2 : ℝ) - 1) ≤ S.card * (k / 2 : ℝ)) :
    (n : ℝ) + 1 ≤ (1 + ε) * ((k : ℝ) ^ 2 / (2 * Real.log k)) := by
  have hcard' : (S.card : ℝ) + 1 ≤ k := by exact_mod_cast indep_card_lt hi hS
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < k := by linarith
  have hlogpos : 0 < Real.log k := Real.log_pos (by linarith)
  have hcor := (div_le_iff₀ hε).mp hlog
  rw [Real.log_div hpos.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hsize
  have hslack := Real.log_le_sub_one_of_pos (show 0 < (k / 2 : ℝ) by positivity)
  rw [Real.log_div hpos.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hslack
  have hprod := mul_le_mul_of_nonneg_right hcard' (show 0 ≤ (k / 2 : ℝ) by positivity)
  have bound : ((n : ℝ) + 1) * (Real.log k - Real.log 2 - 1) ≤ (k : ℝ)^2 / 2 := by
    nlinarith only [hsize, hslack, hprod]
  have hz : Real.log k ≤ (1 + ε) * (Real.log k - Real.log 2 - 1) := by
    linarith only [hcor]
  have ha := mul_le_mul_of_nonneg_left hz (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hb := mul_le_mul_of_nonneg_left bound (show 0 ≤ 1 + ε by linarith)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [ha, hb]

theorem main : H1 → H2 → OMA.R_Erdos165_erdos_165_variants_conjecture_R2.H2 := by
  intro shear dense ε hε
  have grow : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [dense ε hε, eventually_ge_atTop 4,
      grow.eventually_ge_atTop ((1 + ε) * (Real.log 2 + 1) / ε)] with k hd hk hlog
  intro n G ht hm avoid
  by_cases low : 2 * (G.edgeSet.ncard : ℝ) ≤ n * (k / 2 : ℝ)
  · have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨S, hS, hsize⟩ := shear (k / 2) (by linarith) n G ht low
    exact small_degree_bound hε hk hlog G hm.prop S hS hsize
  · by_contra! large
    have exchange : ∀ u v, G.Adj u v → ∃ S : Finset (Fin n), u ∉ S ∧ v ∉ S ∧
        S.card = k - 2 ∧ G.IsNIndepSet (k - 1) (insert u S) ∧
        G.IsNIndepSet (k - 1) (insert v S) := by
      intro u v huv
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      simpa using edge_witness hm huv
    obtain ⟨S, hs, weight⟩ := hd n G ht hm.prop (lt_of_not_ge low) exchange avoid
    have hw := total_degree_bound ht hm.prop hs
    have hw' : ((∑ v ∈ S, (G.neighborSet v).ncard : ℕ) : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by
      have castBound : ((∑ v ∈ S, (G.neighborSet v).ncard : ℕ) : ℝ) ≤ (((k - 1) ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hw
      simpa [Nat.cast_sub (show 1 ≤ k by omega)] using castBound
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have logpos : 0 < Real.log k := Real.log_pos (by linarith)
    have slack := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by linarith)
    have waste : 2 * Real.log k ≤ (1 + ε) * (2 * (k : ℝ) - 1) := by
      nlinarith only [slack, mul_nonneg hε.le (show 0 ≤ 2 * (k : ℝ) - 1 by linarith)]
    have cap := mul_le_mul_of_nonneg_left hw' (show 0 ≤ 1 + ε by linarith)
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at large
    linarith only [large, weight, cap, waste]

end OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1
