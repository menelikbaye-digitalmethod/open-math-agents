import OMAStatements.S_arxiv_2208_13683

-- Credit: @Oceanswave
/-! Direct proof of `arxiv-2208.13683`: fiberwise counting by subset cardinalities and the binomial theorem evaluate the H-triangle. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_13683.main := by
  intro m n R _ q t
  have hfib : ∀ {α : Type} [DecidableEq α] (S : Finset α) (f : ℕ → R),
      ∑ T ∈ S.powerset, f T.card = ∑ a ∈ Finset.range (S.card + 1), (S.card.choose a : R) * f a := fun S f => by
    rw [← Finset.sum_fiberwise_of_maps_to' (g := Finset.card) (t := Finset.range (S.card + 1))
      (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT)))) f]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
  have hL : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
      ∑ L ∈ (OMA.S_arxiv_2208_13683.unused A B).powerset, (q * t) ^ L.card = (q * t + 1) ^ ((m - A.card) + (n - B.card)) := fun A B => by
    have hcard : (OMA.S_arxiv_2208_13683.unused A B).card = (m - A.card) + (n - B.card) := by
      rw [OMA.S_arxiv_2208_13683.unused, Finset.card_disjSum, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    rw [hfib _ (fun k => (q * t) ^ k), hcard, add_pow]
    exact Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, mul_comm]
  have hinner : ∀ A : Finset (Fin m),
      (∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
        if A.card = B.card then q ^ A.card * (q * t + 1) ^ ((m - A.card) + (n - B.card)) else 0) =
      if A.card < n + 1 then (n.choose A.card : R) * (q ^ A.card * (q * t + 1) ^ ((m - A.card) + (n - A.card))) else 0 := fun A => by
    rw [hfib (Finset.univ : Finset (Fin n)) (fun b => if A.card = b then q ^ A.card * (q * t + 1) ^ ((m - A.card) + (n - b)) else 0)]
    simp only [Finset.card_univ, Fintype.card_fin, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  unfold OMA.S_arxiv_2208_13683.hTriangle
  simp_rw [hL, hinner]
  rw [hfib (Finset.univ : Finset (Fin m)) (fun a => if a < n + 1 then (n.choose a : R) * (q ^ a * (q * t + 1) ^ ((m - a) + (n - a))) else 0)]
  simp only [Finset.card_univ, Fintype.card_fin, mul_ite, mul_zero, ← Finset.sum_filter]
  have hfilt : (Finset.range (m + 1)).filter (fun a => a < n + 1) = Finset.range (min m n + 1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hlt : a < min m n + 1 := Finset.mem_range.mp ha
  rw [show m - a + (n - a) = m + n - 2 * a by omega]
  simp only [mul_assoc]
