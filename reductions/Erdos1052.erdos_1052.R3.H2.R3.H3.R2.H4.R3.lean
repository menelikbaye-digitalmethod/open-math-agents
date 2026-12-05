import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2

/-!
The primes of the seed `2 ^ v₂(n) + 1` and the remaining odd primes partition
the odd support. Bounding their counts bounds the total number of prime powers.
At fixed length, tuples of positive prime powers with unitary abundancy two
form an antichain in the coordinatewise order. Dickson's lemma then gives the
fixed-support finiteness theorem of Subbarao and Warren
(`Unitary Perfect Numbers`, 1966, Theorem 4, DOI 10.4153/CMB-1966-018-4).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3

/-- Bound the number of distinct primes supplied by the seed. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K

/-- For bounded seed support, bound the number of odd primes outside it. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    (∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣ (1 + 2 ^ n.factorization 2) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    ((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).card ≤ L

/-- Increasing any coordinate strictly decreases the abundancy product.
Cross multiplication lets us compare two tuples entirely in the naturals. -/
lemma finite_balanced_tuples (k : ℕ) :
    {x : Fin k → ℕ | (∀ i, 0 < x i) ∧ (∏ i, (1 + x i)) = 2 * ∏ i, x i}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hxy
  obtain ⟨j, hj⟩ : ∃ j, x j < y j := by
    by_contra! h
    exact hne (funext fun i => le_antisymm (hxy i) (h i))
  have hlt : (∏ i, (1 + y i) * x i) < ∏ i, (1 + x i) * y i := by
    apply Finset.prod_lt_prod
    · intro i _
      exact Nat.mul_pos (by omega) (hx.1 i)
    · intro i _
      simpa only [add_mul, one_mul, Nat.mul_comm (y i) (x i)] using
        Nat.add_le_add_right (hxy i) (x i * y i)
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      simpa only [add_mul, one_mul, Nat.mul_comm (y j) (x j)] using
        Nat.add_lt_add_right hj (x j * y j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hx.2, hy.2] at hlt
  simp [mul_comm, mul_left_comm] at hlt

lemma finite_balanced_support (k : ℕ) :
    {n : ℕ | 0 < n ∧ (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n ∧
      n.primeFactors.card ≤ k}.Finite := by
  classical
  let values (j : ℕ) := (fun x : Fin j → ℕ => ∏ i, x i) ''
    {x | (∀ i, 0 < x i) ∧ (∏ i, (1 + x i)) = 2 * ∏ i, x i}
  have hfin (j : ℕ) : (values j).Finite := (finite_balanced_tuples j).image _
  refine ((Finset.range (k + 1)).finite_toSet.biUnion (fun j _ => hfin j)).subset ?_
  rintro n ⟨hn, hbalance, hcard⟩
  refine Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, Finset.mem_range.mpr (by omega), ?_⟩
  let e := (n.primeFactors.orderIsoOfFin rfl).toEquiv
  let x := fun i => (e i : ℕ) ^ n.factorization (e i)
  have reindex (f : ℕ → ℕ) : (∏ i, f (e i)) = ∏ p ∈ n.primeFactors, f p := by
    exact (e.prod_comp (fun p : n.primeFactors => f p)).trans (Finset.prod_coe_sort _ f)
  have hx : (∏ i, x i) = n :=
    (reindex (fun p => p ^ n.factorization p)).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  refine ⟨x, ⟨fun i => pow_pos (Nat.prime_of_mem_primeFactors (e i).property).pos _, ?_⟩, hx⟩
  rw [hx]
  exact (reindex (fun p => 1 + p ^ n.factorization p)).trans hbalance

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H4 := by
  classical
  rintro ⟨K, hK⟩ h
  obtain ⟨L, hL⟩ := h K
  let weight (n : ℕ) :=
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
      (1 + p ^ n.factorization p).factorization 2
  obtain ⟨W, hW⟩ := ((finite_balanced_support (K + L + 1)).image weight).bddAbove
  refine ⟨max (K + L + 1) W, ?_⟩
  intro n hn hbalance _ _ hseed hcross
  have hs := hK n hn hbalance hseed
  have ho := hL n hn hbalance hseed hs hcross
  have hsplit := Finset.card_sdiff_add_card_eq_card hseed
  have herase := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  have hcard : n.primeFactors.card ≤ K + L + 1 := by omega
  refine ⟨(Finset.card_filter_le _ _).trans (hcard.trans (le_max_left _ _)), ?_⟩
  exact (hW ⟨n, ⟨hn, hbalance, hcard⟩, rfl⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3
