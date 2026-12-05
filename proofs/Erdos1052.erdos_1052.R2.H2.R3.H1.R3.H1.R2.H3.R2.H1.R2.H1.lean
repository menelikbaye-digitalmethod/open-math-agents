import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H3.R2.H1.R2.H1
open Finset

private lemma oma_cntT (w : ℕ → Bool) (n : ℕ) (T : Finset ℕ) (hT : n.primeFactors ⊆ T) :
    n.primeFactorsList.countP w = ∑ ℓ ∈ T with w ℓ, n.factorization ℓ := by
  have h1 : n.primeFactorsList.countP w = ∑ ℓ ∈ n.primeFactors with w ℓ, n.factorization ℓ := by
    rw [← List.sum_map_count_dedup_filter_eq_countP]
    simp only [Nat.primeFactorsList_count_eq]
    rw [Finset.sum, ← Nat.toFinset_factors, Finset.filter_val, List.toFinset_val, Multiset.filter_coe,
      Multiset.map_coe, Multiset.sum_coe]
    simp
  rw [h1]
  apply Finset.sum_subset (Finset.filter_subset_filter _ hT)
  intro x hx hx'
  simp only [Finset.mem_filter] at hx hx'
  exact Finsupp.notMem_support_iff.mp (fun h => hx' ⟨h, hx.2⟩)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2.H1 := by
  intro A j d P Q hA hd hP hQ w hw2 hcov heq
  classical
  set T := A.primeFactors ∪ d.primeFactors ∪ P ∪ Q with hTdef
  have hPT : P ⊆ T := fun x hx => by simp [hTdef, hx]
  have hQT : Q ⊆ T := fun x hx => by simp [hTdef, hx]
  have hP0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero
  have hP10 : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by omega
  have hfe : ∀ ℓ, A.factorization ℓ + ∑ p ∈ P, (p+1).factorization ℓ
      = j * (Nat.factorization 2 ℓ) + d.factorization ℓ + ∑ p ∈ P, (if p = ℓ then 1 else 0) := by
    intro ℓ
    have := congrArg (fun n => n.factorization ℓ) heq
    rw [Nat.factorization_mul (by omega) hP10, Nat.factorization_mul (by positivity) hP0,
      Nat.factorization_mul (by positivity) (by omega), Nat.factorization_pow,
      Nat.factorization_prod (fun p hp => by omega), Nat.factorization_prod (fun p hp => (hP p hp).ne_zero)] at this
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_finsetSum, Finset.sum_apply] at this
    rw [this]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [(hP p hp).factorization, Finsupp.single_apply]
  have hsum1 : ∀ ℓ, ∑ p ∈ P, (if p = ℓ then 1 else 0) = if ℓ ∈ P then 1 else 0 := by
    intro ℓ; rw [Finset.sum_ite_eq']
  have h2 : ∀ ℓ, ℓ ≠ 2 → Nat.factorization 2 ℓ = 0 := by
    intro ℓ hℓ; rw [Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hℓ)]
  -- bound 1
  have b1 : ∀ ℓ, w ℓ = true → A.factorization ℓ ≤ d.factorization ℓ + (if ℓ ∈ P then 1 else 0) := by
    intro ℓ hℓ
    have hne : ℓ ≠ 2 := by rintro rfl; simp [hw2] at hℓ
    have := hfe ℓ
    rw [h2 ℓ hne, hsum1] at this
    omega
  -- bound 2
  have b2 : ∀ q ∈ Q, (P.filter (fun p => q ∣ p + 1)).card ≤ d.factorization q + 1 := by
    intro q hq
    have := hfe q
    rw [h2 q (hQ q hq).2, hsum1] at this
    have hle : (P.filter (fun p => q ∣ p + 1)).card ≤ ∑ p ∈ P, (p+1).factorization q := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with h
      · exact (hQ q hq).1.factorization_pos_of_dvd (by omega) h
      · exact Nat.zero_le _
    split_ifs at this <;> omega
  have hcA := oma_cntT w A T (fun x hx => by simp [hTdef, hx])
  have hcd := oma_cntT w d T (fun x hx => by simp [hTdef, hx])
  have hcQ := oma_cntT (fun q => decide (q ∈ Q)) d T (fun x hx => by simp [hTdef, hx])
  rw [hcA, hcd, hcQ]
  have hfQ : (T.filter fun ℓ => decide (ℓ ∈ Q) = true) = Q := by
    ext x; simp only [Finset.mem_filter, decide_eq_true_eq]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨hQT h, h⟩
  rw [hfQ]
  have s1 : ∑ ℓ ∈ T with w ℓ, A.factorization ℓ ≤
      ∑ ℓ ∈ T with w ℓ, d.factorization ℓ + ∑ ℓ ∈ T with w ℓ, (if ℓ ∈ P then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ℓ hℓ
    exact b1 ℓ (Finset.mem_filter.mp hℓ).2
  have s2 : ∑ ℓ ∈ T with w ℓ, (if ℓ ∈ P then 1 else 0) = (P.filter fun p => w p).card := by
    rw [Finset.sum_boole, Finset.filter_filter]
    simp only [Nat.cast_id]
    congr 1
    ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨hPT h1, h2, h1⟩
  have s3 : (P.filter fun p => w p).card ≤ ∑ q ∈ Q, (P.filter (fun p => q ∣ p + 1)).card := by
    calc (P.filter fun p => w p).card ≤ (Q.biUnion fun q => P.filter (fun p => q ∣ p + 1)).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          obtain ⟨q, hq, hqd⟩ := hcov p hp.1 hp.2
          rw [Finset.mem_biUnion]
          exact ⟨q, hq, Finset.mem_filter.mpr ⟨hp.1, hqd⟩⟩
      _ ≤ _ := Finset.card_biUnion_le
  have s4 : ∑ q ∈ Q, (P.filter (fun p => q ∣ p + 1)).card ≤ ∑ q ∈ Q, d.factorization q + Q.card := by
    rw [Finset.card_eq_sum_ones Q, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum b2
  omega
