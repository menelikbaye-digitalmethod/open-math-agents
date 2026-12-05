import OMAReductions.R_Erdos611_erdos_611_parts_i_R1

-- Credit: @Oceanswave
/-! Maximal-clique equivalence and rational threshold transfer for `Erdos611.erdos_611.parts.i.R1.H1`. -/

open Filter SimpleGraph
open scoped Classical

private lemma maximal_clique_iff {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S ↔
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∧
      (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) := by
  constructor
  · intro hmax
    refine ⟨fun u hu v hv hne => hmax.1 hu hv hne, fun w hw => ?_⟩
    by_contra hall
    push Not at hall
    have hclq : G.IsClique ((insert w S : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxS <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyS
      · exact (hxy rfl).elim
      · exact hall y hyS
      · exact (hall x hxS).symm
      · exact hmax.1 hxS hyS hxy
    have hsub : insert w S ⊆ S := hmax.2 hclq (Finset.subset_insert w S)
    exact hw (hsub (Finset.mem_insert_self w S))
  · rintro ⟨hclq, hmax⟩
    refine ⟨fun u hu v hv hne => hclq u hu v hv hne, fun T hTclq hST => ?_⟩
    intro w hwT
    by_contra hwS
    obtain ⟨u, huS, hnadj⟩ := hmax w hwS
    have hwu : w ≠ u := fun h => hwS (h ▸ huS)
    exact hnadj (hTclq hwT (hST huS) hwu)

theorem OMA.solution : OMA.R_Erdos611_erdos_611_parts_i_R1.H1 := by
  intro h2 c hc ε hε
  obtain ⟨k, hk⟩ := exists_nat_ge (max (1 / c) 1)
  have hk1 : 1 ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1k_le : 1 / (k : ℝ) ≤ c := by
    rw [div_le_iff₀ hk_pos]
    have := (div_le_iff₀ hc).mp (le_trans (le_max_left _ _) hk)
    linarith
  obtain ⟨m, hm⟩ := exists_nat_ge (max (1 / ε) 1)
  have hm1 : 1 ≤ m := by exact_mod_cast le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1m_le : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have := (div_le_iff₀ hε).mp (le_trans (le_max_left _ _) hm)
    linarith
  obtain ⟨N, hN⟩ := h2 k m hk1 hm1
  rw [eventually_atTop]
  refine ⟨N, fun n hn G hG => ?_⟩
  have hG' : ∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
      (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) → n ≤ k * S.card := by
    intro S hclq hmax
    have hmem : S.card ∈ G.cliqueSizes := ⟨S, (maximal_clique_iff G S).mpr ⟨hclq, hmax⟩, rfl⟩
    have hle : c * (n : ℝ) ≤ (S.card : ℝ) := hG S.card hmem
    have hle2 : (1 / (k : ℝ)) * (n : ℝ) ≤ (S.card : ℝ) :=
      (mul_le_mul_of_nonneg_right h1k_le (Nat.cast_nonneg n)).trans hle
    have hreal : (n : ℝ) ≤ (k : ℝ) * (S.card : ℝ) := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hk_pos] at hle2
      linarith
    exact_mod_cast hreal
  obtain ⟨T, hTcard, hThit⟩ := hN n hn G hG'
  have hTtrans : G.IsCliqueTransversal T := by
    intro S ⟨hSmax, hS2⟩
    obtain ⟨hclq, hmax⟩ := (maximal_clique_iff G S).mp hSmax
    obtain ⟨v, hv⟩ := hThit S hS2 hclq hmax
    exact ⟨v, (Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩
  have htau_le : G.cliqueTransversalNumber ≤ T.card :=
    Nat.sInf_le ⟨T, hTtrans, rfl⟩
  have hmtau : m * G.cliqueTransversalNumber ≤ n :=
    (Nat.mul_le_mul_left m htau_le).trans hTcard
  have hreal : (m : ℝ) * (G.cliqueTransversalNumber : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmtau
  have hdiv : (G.cliqueTransversalNumber : ℝ) ≤ (1 / (m : ℝ)) * (n : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm_pos]
    linarith
  exact hdiv.trans (mul_le_mul_of_nonneg_right h1m_le (Nat.cast_nonneg n))
