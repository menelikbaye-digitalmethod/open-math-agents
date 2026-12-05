import OMAReductions.R_mo_17058_R1

private def isAllowed (n k : ℕ) : Bool :=
  (n == 4 && k == 2) || (n == 10 && k == 3) || (n == 10 && k == 7) ||
  (n == 16 && k == 2) || (n == 16 && k == 14)

private def isFactAux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, target, m, acc =>
    if acc == target then true
    else if target < acc then false
    else isFactAux fuel target (m + 1) (acc * (m + 1))

private def isFact (target : ℕ) : Bool :=
  isFactAux 40 target 0 1

private lemma isFactAux_sound :
    ∀ fuel target m acc, acc = m.factorial →
      ∀ r, m ≤ r → r < m + fuel → target = r.factorial →
        isFactAux fuel target m acc = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro target m acc hacc r hmr hlt htr
    unfold isFactAux
    by_cases hmr_eq : r = m
    · subst hmr_eq
      have : (acc == target) = true := by simp [hacc, htr]
      simp [this]
    · have hm_lt_r : m < r := by omega
      by_cases heq : acc == target
      · simp [heq]
      · have hacc_le : acc ≤ target := by
          rw [hacc, htr]
          exact Nat.factorial_le hmr
        have hnotgt : ¬ (target < acc) := by omega
        simp only [heq, Bool.false_eq_true, ↓reduceIte, hnotgt]
        exact ih target (m + 1) (acc * (m + 1))
          (by rw [hacc, Nat.factorial_succ, mul_comm]) r (by omega) (by omega) htr

private def checkPair (n k : ℕ) : Bool :=
  if isAllowed n k then true else !isFact (n.choose k)

private def checkRow (n : ℕ) : Bool :=
  (List.range n).all fun k => if 2 ≤ k && k + 2 ≤ n then checkPair n k else true

private def checkAll : Bool :=
  (List.range 101).all checkRow

private lemma checkAll_true : checkAll = true := by decide +kernel

private lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  have := Nat.sum_range_choose n
  by_cases hkn : k ≤ n
  · have hle : n.choose k ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma fact_35_gt_two_pow_100 : 2 ^ 100 < (35 : ℕ).factorial := by decide +kernel

theorem OMA.solution : OMA.R_mo_17058_R1.H1 := by
  intro n k m hk hkn hn100 hcm
  have hm_lt : m < 35 := by
    by_contra hge
    have h35 : 35 ≤ m := by omega
    have h1 : (35 : ℕ).factorial ≤ m.factorial := Nat.factorial_le h35
    have h2 : n.choose k ≤ 2 ^ n := choose_le_two_pow n k
    have h3 : 2 ^ n ≤ 2 ^ 100 := Nat.pow_le_pow_right (by omega) hn100
    have h4 := fact_35_gt_two_pow_100
    omega
  have his : isFact (n.choose k) = true :=
    isFactAux_sound 40 (n.choose k) 0 1 rfl m (by omega) (by omega) hcm
  have hall := List.all_eq_true.mp checkAll_true n (List.mem_range.mpr (by omega))
  have hrow := List.all_eq_true.mp hall k (List.mem_range.mpr (by omega))
  have hcond : (2 ≤ k && k + 2 ≤ n) = true := by simp [hk, hkn]
  rw [hcond] at hrow
  simp only [↓reduceIte, checkPair] at hrow
  have hallow : isAllowed n k = true := by
    by_contra hna
    have hna' : isAllowed n k = false := Bool.eq_false_iff.mpr hna
    rw [hna', his] at hrow
    simp at hrow
  unfold isAllowed at hallow
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hallow
  rcases hallow with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;>
    simp
