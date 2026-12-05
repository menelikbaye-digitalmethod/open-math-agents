import OMAStatements.S_arxiv_2307_08361

/-! Proof of Proposition 6.7 of Du, Girão, Hunter, McCarty, and Scott (arXiv:2307.08361):
every C4-free graph on n vertices has an independent set of size at least n / (3 + √n). -/

namespace OMA.Proof_arxiv_2307_08361

open Finset

lemma exists_low_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hC4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (U : Finset (Fin n)) (hU : U.Nonempty) :
    ∃ v ∈ U, ((U.filter (G.Adj v)).card : ℝ) ≤ 1 + Real.sqrt (U.card : ℝ) := by
  let N (v : Fin n) : Finset (Fin n) := U.filter (G.Adj v)
  have hdisj : (U : Set (Fin n)).PairwiseDisjoint fun v => (N v).offDiag := by
    intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    simp only [mem_offDiag, N, mem_filter] at h1 h2
    rcases hC4 u v₁ w v₂ h1.1.2.symm h1.2.1.2 h2.2.1.2.symm h2.1.2 with rfl | rfl
    · exact h1.2.2 rfl
    · exact hne rfl
  have hsub : U.biUnion (fun v => (N v).offDiag) ⊆ U.offDiag := by
    rintro ⟨u, w⟩ h
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp h
    simp only [mem_offDiag, N, mem_filter] at hv ⊢
    exact ⟨hv.1.1, hv.2.1.1, hv.2.2⟩
  have hcherries : ∑ v ∈ U, (N v).card * ((N v).card - 1) ≤ U.card * (U.card - 1) := by
    have h1 := card_le_card hsub
    rw [card_biUnion hdisj] at h1
    simpa only [offDiag_card, Nat.mul_sub_one] using h1
  set S : ℝ := ∑ v ∈ U, ((N v).card : ℝ)
  have hsq : ∑ v ∈ U, ((N v).card : ℝ) ^ 2 ≤ (U.card : ℝ) * ((U.card : ℝ) - 1) + S := by
    have hsum : ∑ v ∈ U, (N v).card ^ 2 =
        ∑ v ∈ U, (N v).card * ((N v).card - 1) + ∑ v ∈ U, (N v).card := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      cases (N v).card with
      | zero => simp
      | succ k => simp [Nat.mul_succ, sq]
    have hUpos : 1 ≤ U.card := hU.card_pos
    have hchR : (∑ v ∈ U, ((N v).card * ((N v).card - 1) : ℕ) : ℝ) ≤
        ((U.card * (U.card - 1) : ℕ) : ℝ) := by exact_mod_cast hcherries
    have hcast : ((U.card * (U.card - 1) : ℕ) : ℝ) = (U.card : ℝ) * ((U.card : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hUpos, Nat.cast_one]
    have hsumR : ∑ v ∈ U, ((N v).card : ℝ) ^ 2 =
        (∑ v ∈ U, ((N v).card * ((N v).card - 1) : ℕ) : ℝ) + S := by
      have : ((∑ v ∈ U, (N v).card ^ 2 : ℕ) : ℝ) =
          ((∑ v ∈ U, (N v).card * ((N v).card - 1) + ∑ v ∈ U, (N v).card : ℕ) : ℝ) := by
        exact_mod_cast hsum
      simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_pow, S] using this
    linarith
  have hcs : S ^ 2 ≤ (U.card : ℝ) * ∑ v ∈ U, ((N v).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hS : S ≤ (U.card : ℝ) * (1 + Real.sqrt (U.card : ℝ)) := by
    by_contra! hgt
    have hm : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
    have hsqU : Real.sqrt (U.card : ℝ) ^ 2 = U.card := Real.sq_sqrt hm.le
    have hsqrt_pos : 0 < Real.sqrt (U.card : ℝ) := Real.sqrt_pos.mpr hm
    have h1 : S ^ 2 ≤ (U.card : ℝ) * ((U.card : ℝ) * ((U.card : ℝ) - 1) + S) :=
      hcs.trans (mul_le_mul_of_nonneg_left hsq hm.le)
    have h2 : (U.card : ℝ) * (1 + Real.sqrt (U.card : ℝ)) * ((U.card : ℝ) * Real.sqrt (U.card : ℝ)) <
        S * (S - U.card) := by
      have hlt2 : (U.card : ℝ) * Real.sqrt (U.card : ℝ) < S - U.card := by linarith
      exact mul_lt_mul'' hgt hlt2 (by positivity) (by positivity)
    have h3 : (U.card : ℝ) * (1 + Real.sqrt (U.card : ℝ)) * ((U.card : ℝ) * Real.sqrt (U.card : ℝ)) =
        (U.card : ℝ) ^ 2 * Real.sqrt (U.card : ℝ) + (U.card : ℝ) ^ 3 := by
      linear_combination (U.card : ℝ) ^ 2 * hsqU
    nlinarith [sq_nonneg (U.card : ℝ)]
  by_contra! hall
  have hsum_gt : (U.card : ℝ) * (1 + Real.sqrt (U.card : ℝ)) < S := by
    calc (U.card : ℝ) * (1 + Real.sqrt (U.card : ℝ))
        = ∑ _ ∈ U, (1 + Real.sqrt (U.card : ℝ)) := by simp [mul_add]
      _ < ∑ v ∈ U, ((N v).card : ℝ) := sum_lt_sum_of_nonempty hU hall
  linarith

lemma indep_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (hC4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d) :
    ∀ k : ℕ, ∀ U : Finset (Fin n), U.card ≤ k →
      ∃ s : Finset (Fin n), s ⊆ U ∧ (∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v) ∧
        (U.card : ℝ) ≤ (2 + Real.sqrt (n : ℝ)) * (s.card : ℝ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro U hU
    have h0 : U.card = 0 := Nat.le_zero.mp hU
    exact ⟨∅, empty_subset _, by simp, by simp [h0]⟩
  | succ k ih =>
    intro U hU
    by_cases hne : U.Nonempty
    · obtain ⟨v, hvU, hvdeg⟩ := exists_low_deg G hC4 U hne
      let U' : Finset (Fin n) := (U.erase v).filter fun w => ¬ G.Adj v w
      have hU'sub : U' ⊆ U := (filter_subset _ _).trans (erase_subset _ _)
      have hvnot : v ∉ U' := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have hU'lt : U'.card < U.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU'sub, fun e => hvnot (e ▸ hvU)⟩)
      obtain ⟨s', hs'sub, hs'ind, hs'bd⟩ := ih U' (by omega)
      have hvns' : v ∉ s' := fun h => hvnot (hs'sub h)
      have hcov : U ⊆ insert v (U' ∪ U.filter (G.Adj v)) := by
        intro w hw
        by_cases hwv : w = v
        · exact mem_insert.mpr (Or.inl hwv)
        · refine mem_insert.mpr (Or.inr (mem_union.mpr ?_))
          by_cases hadj : G.Adj v w
          · exact Or.inr (mem_filter.mpr ⟨hw, hadj⟩)
          · exact Or.inl (mem_filter.mpr ⟨mem_erase.mpr ⟨hwv, hw⟩, hadj⟩)
      have hUcard : U.card ≤ 1 + U'.card + (U.filter (G.Adj v)).card := by
        calc U.card ≤ (insert v (U' ∪ U.filter (G.Adj v))).card := card_le_card hcov
          _ ≤ (U' ∪ U.filter (G.Adj v)).card + 1 := card_insert_le _ _
          _ ≤ U'.card + (U.filter (G.Adj v)).card + 1 := Nat.add_le_add_right (card_union_le _ _) 1
          _ = 1 + U'.card + (U.filter (G.Adj v)).card := by omega
      have hUn : (U.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ U).trans_eq (Fintype.card_fin n)
      have hsqrt_le : Real.sqrt (U.card : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hUn
      refine ⟨insert v s', insert_subset hvU (hs'sub.trans hU'sub), ?_, ?_⟩
      · intro a ha b hb
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact G.loopless.irrefl _
        · exact (mem_filter.mp (hs'sub hb')).2
        · exact fun h => (mem_filter.mp (hs'sub ha')).2 h.symm
        · exact hs'ind a ha' b hb'
      · rw [card_insert_of_notMem hvns', Nat.cast_add, Nat.cast_one]
        have hUcardR : (U.card : ℝ) ≤ 1 + (U'.card : ℝ) + ((U.filter (G.Adj v)).card : ℝ) := by
          exact_mod_cast hUcard
        nlinarith
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Subset.rfl, by simp, by simp⟩

end OMA.Proof_arxiv_2307_08361

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_08361.main := by
  intro n G hC4
  obtain ⟨s, _, hind, hbd⟩ := OMA.Proof_arxiv_2307_08361.indep_bound G hC4 n Finset.univ (by simp)
  refine ⟨s, hind, ?_⟩
  have hpos : (0 : ℝ) < 3 + Real.sqrt (n : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  simp only [Finset.card_univ, Fintype.card_fin] at hbd
  nlinarith [Nat.cast_nonneg (α := ℝ) s.card]
