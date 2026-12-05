import OMAStatements.S_oeis_a262599

open OMA.S_oeis_a262599

private theorem a_eq_of_pos {n : ℕ} (hn : 0 < n) :
    a n = chooseTerm n (fun i => a (i : ℕ)) := by
  rw [a.eq_def, if_neg (Nat.ne_of_gt hn)]

private theorem eligible_of_pos_output {n : ℕ} (hn : 0 < n) (ha : 0 < a n) :
    Eligible n (fun i => a (i : ℕ)) (a n) := by
  classical
  rw [a_eq_of_pos hn] at ha ⊢
  unfold chooseTerm at ha ⊢
  split at ha
  next h =>
    rw [dif_pos h]
    exact (Nat.find_spec h).2
  next h =>
    rw [dif_neg h]
    split at ha
    next h' =>
      rw [dif_pos h']
      exact Nat.find_spec h'
    next =>
      exact (Nat.lt_irrefl 0 ha).elim

private theorem a_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  classical
  -- Earlier indices of this totient cannot cover the entire fiber up through n.
  let aa := (Finset.range (n + 1)).filter
    (fun m => 0 < m ∧ m.totient = n.totient)
  have hnCandidates : n ∈ aa := by
    simp [aa, hn]
  have af : ∃ m, Eligible n (fun i => a (i : ℕ)) m := by
    by_contra h
    have covers : Set.SurjOn a (↑(aa.erase n)) (↑aa) := by
      intro m hm
      have hmFiber : 0 < m ∧ m.totient = n.totient :=
        (Finset.mem_filter.mp (show m ∈ aa from hm)).2
      have used : ∃ i : Fin n, 0 < (i : ℕ) ∧ a (i : ℕ) = m := by
        by_contra! unused
        exact h ⟨m, hmFiber.1, hmFiber.2, unused⟩
      obtain ⟨i, hi, him⟩ := used
      have hiOutput : 0 < a (i : ℕ) := him ▸ hmFiber.1
      have ad := (eligible_of_pos_output hi hiOutput).2.1
      rw [him] at ad
      have hiFiber : (i : ℕ).totient = n.totient := ad.symm.trans hmFiber.2
      have hiRange : (i : ℕ) < n + 1 := Nat.lt_succ_of_lt i.isLt
      refine ⟨i, ?_, him⟩
      change (i : ℕ) ∈ aa.erase n
      simp [aa, Nat.ne_of_lt i.isLt, hi, hiFiber, hiRange]
    exact (Finset.card_erase_lt_of_mem hnCandidates).not_ge
      (Finset.card_le_card_of_surjOn a covers)
  rw [a_eq_of_pos hn]
  unfold chooseTerm
  split
  next h => exact (Nat.find_spec h).2.1
  next => exact (Nat.find_spec af).1

private theorem choose_above {n m : ℕ} (hn : 0 < n) (hnm : n < m)
    (hm : Eligible n (fun i => a (i : ℕ)) m) : n < a n ∧ a n ≤ m := by
  classical
  have af : ∃ k, n < k ∧ Eligible n (fun i => a (i : ℕ)) k :=
    ⟨m, hnm, hm⟩
  rw [a_eq_of_pos hn]
  unfold chooseTerm
  rw [dif_pos af]
  exact ⟨(Nat.find_spec af).1, Nat.find_min' af ⟨hnm, hm⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a262599.main := by
  classical
  intro carmichael n hn fixed
  obtain ⟨m, hm, hmn, hmTotient⟩ := carmichael n hn
  have nUnused : ∀ i : Fin n, 0 < (i : ℕ) → a (i : ℕ) ≠ n := by
    have h := (eligible_of_pos_output hn (a_pos hn)).2.2
    rwa [fixed] at h
  -- Before n, a putative fixed point n is still af at any index in its fiber.
  have nEligibleEarlier {i : ℕ} (hin : i < n) (ad : i.totient = n.totient) :
      Eligible i (fun j => a (j : ℕ)) n := by
    refine ⟨hn, ad.symm, ?_⟩
    intro j hj
    exact nUnused ⟨j, j.isLt.trans hin⟩ hj
  rcases lt_or_gt_of_ne hmn with hmn | hnm
  · -- At the largest smaller member of the fiber, the greedy rule must choose n.
    let ag := fun k : ℕ => 0 < k ∧ k.totient = n.totient
    let p := Nat.findGreatest ag (n - 1)
    have hp : ag p := Nat.findGreatest_spec (by omega : m ≤ n - 1) ⟨hm, hmTotient⟩
    have hpBound : p ≤ n - 1 := Nat.findGreatest_le (P := ag) _
    have hpn : p < n := by omega
    obtain ⟨hpa, han⟩ := choose_above hp.1 hpn (nEligibleEarlier hpn hp.2)
    have hEqual : a p = n := by
      apply le_antisymm han
      by_contra! hlt
      have haTotient := (eligible_of_pos_output hp.1 (a_pos hp.1)).2.1
      have hInFiber : ag (a p) := ⟨a_pos hp.1, haTotient.trans hp.2⟩
      have haBound : a p ≤ p := Nat.le_findGreatest (by omega : a p ≤ n - 1) hInFiber
      exact (not_lt_of_ge haBound) hpa
    exact nUnused ⟨p, hpn⟩ hp.1 hEqual
  · -- A larger member is still af, since earlier choices in this fiber are at most n.
    have mEligible : Eligible n (fun i => a (i : ℕ)) m := by
      refine ⟨hm, hmTotient, ?_⟩
      intro i hi him
      change a (i : ℕ) = m at him
      have hiOutput : 0 < a (i : ℕ) := him ▸ hm
      have ad := (eligible_of_pos_output hi hiOutput).2.1
      rw [him] at ad
      have hiFiber := ad.symm.trans hmTotient
      have hiBound := (choose_above hi i.isLt (nEligibleEarlier i.isLt hiFiber)).2
      rw [him] at hiBound
      exact (not_lt_of_ge hiBound) hnm
    have hGreater := (choose_above hn hnm mEligible).1
    rw [fixed] at hGreater
    exact (Nat.lt_irrefl n) hGreater
