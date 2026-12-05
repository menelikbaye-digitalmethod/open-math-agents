import OMAReductions.R_Erdos563_erdos_563_R1

-- Credit: @Oceanswave
/-! Ordered-edge double counting `2 * (G.induce X).edgeFinset.card = #{(u,v) ∈ X×X | G.Adj u v}`,
`sInf` characterization of `Erdos563.F n α`, and `Tendsto` bridge (`Erdos563.erdos_563.R1.H1`). -/

open Filter SimpleGraph
open scoped Classical

private lemma induced_twice_edgeFinset_eq {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    2 * (G.induce (X : Set (Fin n))).edgeFinset.card =
    ((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card := by
  let GX := G.induce (X : Set (Fin n))
  have hhand := GX.sum_degrees_eq_twice_card_edges
  have hord : ((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card = ∑ v : (X : Set (Fin n)), GX.degree v := by
    have hsum : ((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card =
        ∑ v ∈ X, (X.filter fun w => G.Adj v w).card := by
      have hbi : ((X ×ˢ X).filter fun p => G.Adj p.1 p.2) =
          X.biUnion fun v => (X.filter fun w => G.Adj v w).image (fun w => (v, w)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨hu, hv⟩, hadj⟩
          exact ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩
        · rintro ⟨u', hu', v', ⟨hv', hadj⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨hu', hv'⟩, hadj⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ =>
          Finset.card_image_of_injective _ (fun a b h => by simpa using h)
      · intro u _ v _ huv
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, h2⟩ := hp2
        exact huv (congrArg Prod.fst h2).symm
    rw [hsum, ← Finset.sum_attach X]
    refine Finset.sum_bij' (fun v _ => ⟨v.1, v.2⟩) (fun v _ => ⟨v.1, v.2⟩)
      (by simp) (by simp) (by simp) (by simp) ?_
    intro v _
    rw [SimpleGraph.degree]
    have hbij : (X.filter fun w => G.Adj v.1 w) = (GX.neighborFinset ⟨v.1, v.2⟩).image Subtype.val := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset, GX]
      constructor
      · rintro ⟨hwX, hadj⟩
        exact ⟨⟨w, hwX⟩, hadj, rfl⟩
      · rintro ⟨w', hadj, rfl⟩
        exact ⟨w'.2, hadj⟩
    rw [hbij, Finset.card_image_of_injective _ Subtype.val_injective]
  rw [hord, hhand]

private lemma balanced_iff_ordered {n m : ℕ} {α : ℝ} (G : SimpleGraph (Fin n)) :
    Erdos563.HasBalancedSubsets n m α G ↔
    ∀ X : Finset (Fin n), m ≤ X.card →
      α * ((X.card * (X.card - 1) : ℕ) : ℝ) <
        (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) ∧
      (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) <
        (1 - α) * ((X.card * (X.card - 1) : ℕ) : ℝ) := by
  unfold Erdos563.HasBalancedSubsets
  refine forall_congr' fun X => imp_congr_right fun _ => ?_
  have h2e : (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) =
      2 * ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) := by
    exact_mod_cast (induced_twice_edgeFinset_eq G X).symm
  have hch : ((X.card * (X.card - 1) : ℕ) : ℝ) = 2 * (X.card.choose 2 : ℝ) := by
    have hnat : X.card * (X.card - 1) = 2 * X.card.choose 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self X.card).two_dvd).symm
    exact_mod_cast hnat
  rw [h2e, hch]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem OMA.solution : OMA.R_Erdos563_erdos_563_R1.H1 := by
  intro h2 α hα0 hαhalf
  obtain ⟨c, hc, hcrit⟩ := h2 α hα0 hαhalf
  refine ⟨c, hc, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hcrit (ε / 2) (by positivity)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨⟨m₁, G₁, hm₁_le, hG₁_bal⟩, hlow⟩ := hN n hnN
  have hne : {m | ∃ G : SimpleGraph (Fin n), Erdos563.HasBalancedSubsets n m α G}.Nonempty :=
    ⟨m₁, G₁, (balanced_iff_ordered G₁).mpr hG₁_bal⟩
  have hF_le : Erdos563.F n α ≤ m₁ :=
    Nat.sInf_le ⟨G₁, (balanced_iff_ordered G₁).mpr hG₁_bal⟩
  have hF_upper : (Erdos563.F n α : ℝ) ≤ (c + ε / 2) * Real.log (n : ℝ) :=
    le_trans (by exact_mod_cast hF_le) hm₁_le
  have hF_lower : (c - ε / 2) * Real.log (n : ℝ) ≤ (Erdos563.F n α : ℝ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨G₀, hG₀_bal⟩ := Nat.sInf_mem hne
    have hG₀_ord := (balanced_iff_ordered G₀).mp hG₀_bal
    obtain ⟨X, hXcard, hXfail⟩ := hlow (Erdos563.F n α) G₀ hlt
    have ⟨h1, h2'⟩ := hG₀_ord X hXcard
    rcases hXfail with hf | hf <;> linarith
  have hdiv_upper : (Erdos563.F n α : ℝ) / Real.log (n : ℝ) ≤ c + ε / 2 :=
    (div_le_iff₀ hlog_pos).mpr hF_upper
  have hdiv_lower : c - ε / 2 ≤ (Erdos563.F n α : ℝ) / Real.log (n : ℝ) :=
    (le_div_iff₀ hlog_pos).mpr hF_lower
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
