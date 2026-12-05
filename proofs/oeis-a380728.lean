import OMAStatements.S_oeis_a380728

open OMA.S_oeis_a380728

private theorem weight_bit0 (n : ℕ) : weight (2 * n) = weight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · simp [weight, Nat.bit0_bits n hn]

private theorem weight_bit1 (n : ℕ) : weight (2 * n + 1) = weight n + 1 := by
  simp [weight, Nat.bit1_bits]

private theorem weight_shift (k n : ℕ) : weight (2 ^ k * n) = weight n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, weight_bit0, ih]

private theorem odd_part (n : ℕ) (hn : 0 < n) : ∃ k d : ℕ, n = 2 ^ k * (2 * d + 1) := by
  obtain ⟨k, _, ⟨d, rfl⟩, h⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  exact ⟨k, d, h⟩

private theorem weight_pos {n : ℕ} (hn : 0 < n) : 0 < weight n := by
  obtain ⟨k, d, rfl⟩ := odd_part n hn
  rw [weight_shift, weight_bit1]
  omega

private theorem power_iff_weight {n : ℕ} : PowerOfTwo n ↔ weight n = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    have h : weight 1 = 1 := by decide
    simpa only [mul_one, h] using weight_shift k 1
  · intro hw
    have hn : 0 < n := by
      by_contra! h
      have he : n = 0 := by omega
      simp [he, weight] at hw
    obtain ⟨k, d, rfl⟩ := odd_part n hn
    rw [weight_shift, weight_bit1] at hw
    have hd : d = 0 := by
      by_contra h
      have := weight_pos (Nat.pos_of_ne_zero h)
      omega
    exact ⟨k, by simp [hd]⟩

-- Shifting the bits above the units bit of the odd part gives arbitrarily large candidates.
private theorem eligible_above {n : ℕ} (hn : 0 < n) (hp : ¬ PowerOfTwo n)
    (B : ℕ) : ∃ m, B < m ∧ Eligible n m := by
  obtain ⟨k, d, rfl⟩ := odd_part n hn
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := by omega
    exact hp ⟨k, by simp [he]⟩
  let e := (2 * d + 1).totient * B
  let m := 2 * (2 ^ e * (2 * d)) + 1
  have hodd : Nat.Coprime 2 (2 * d + 1) := Nat.coprime_two_left.mpr ⟨d, rfl⟩
  have hpow : 2 ^ e ≡ 1 [MOD 2 * d + 1] := by
    dsimp [e]
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient hodd).pow B
  have hmOddPart : Nat.Coprime m (2 * d + 1) := by
    have hmod := ((hpow.mul_right (2 * d)).mul_left 2).add_right 1
    rw [Nat.Coprime, hmod.gcd_eq]
    have he : 2 * (1 * (2 * d)) + 1 = 2 * d + (2 * d + 1) := by omega
    rw [he, ← Nat.Coprime, Nat.coprime_add_self_left, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hmTwo : Nat.Coprime m 2 :=
    Nat.coprime_two_right.mpr ⟨2 ^ e * (2 * d), rfl⟩
  have he : B ≤ e := by
    have hpos : 0 < (2 * d + 1).totient := Nat.totient_pos.mpr (by omega)
    exact Nat.le_mul_of_pos_left _ hpos
  have hm : B < m := by
    have hle : 2 ^ e ≤ 2 ^ e * (2 * d) := Nat.le_mul_of_pos_right _ (by omega)
    have hlt : e < 2 ^ e := Nat.lt_two_pow_self
    dsimp [m]
    omega
  refine ⟨m, hm, by omega, ((hmTwo.pow_right k).mul_right hmOddPart).symm, ?_⟩
  dsimp only [m]
  rw [weight_bit1, weight_shift, weight_bit0, weight_shift, weight_bit1]

private theorem available_exists {n : ℕ} (hn : 0 < n) (hp : ¬ PowerOfTwo n) :
    ∃ m, Available n (fun i => a i.val) m := by
  let B := (Finset.range n).sup a
  obtain ⟨m, hm, h⟩ := eligible_above hn hp B
  refine ⟨m, h, fun i _ hprev => ?_⟩
  change a i.val = m at hprev
  have hi : a i.val ≤ B := Finset.le_sup (Finset.mem_range.mpr i.isLt)
  omega

private theorem a_zero : a 0 = 0 := by rw [a]; simp

private theorem a_of_power {n : ℕ} (hn : 0 < n) (hp : PowerOfTwo n) : a n = n := by
  rw [a, if_neg hn.ne', if_pos hp]

private theorem chosen_spec {n : ℕ} (hn : 0 < n) (hp : ¬ PowerOfTwo n) :
    Available n (fun i => a i.val) (a n) ∧
      ∀ m, Available n (fun i => a i.val) m → a n ≤ m := by
  classical
  have ha := available_exists hn hp
  have he : a n = Nat.find ha := by rw [a, if_neg hn.ne', if_neg hp, dif_pos ha]
  rw [he]
  exact ⟨Nat.find_spec ha, fun _ hm => Nat.find_min' ha hm⟩

private theorem a_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  by_cases hp : PowerOfTwo n
  · rwa [a_of_power hn hp]
  · exact (chosen_spec hn hp).1.1.1

private theorem a_weight {n : ℕ} (hn : 0 < n) : weight (a n) = weight n := by
  by_cases hp : PowerOfTwo n
  · rw [a_of_power hn hp]
  · exact (chosen_spec hn hp).1.1.2.2

private theorem a_ne_of_lt {i j : ℕ} (hi : 0 < i) (hij : i < j) : a i ≠ a j := by
  have hj : 0 < j := hi.trans hij
  by_cases hp : PowerOfTwo j
  · intro he
    rw [a_of_power hj hp] at he
    have hpi : PowerOfTwo i := power_iff_weight.mpr
      ((a_weight hi).symm.trans (he ▸ power_iff_weight.mp hp))
    rw [a_of_power hi hpi] at he
    omega
  · exact (chosen_spec hj hp).1.2 ⟨i, hij⟩ hi

private theorem a_injective : Function.Injective a := by
  have hne {i j : ℕ} (h : i < j) : a i ≠ a j := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [a_zero]
      exact (a_pos h).ne
    · exact a_ne_of_lt hi h
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (hne hij h).elim
  · exact hij
  · exact (hne hji h.symm).elim

-- Beyond the finitely many indices with output at most y, a missing y
-- would force another such index by symmetry of the eligibility conditions.
private theorem a_surjective_pos {y : ℕ} (hy : 0 < y) :
    ∃ n, 0 < n ∧ a n = y := by
  by_cases hp : PowerOfTwo y
  · exact ⟨y, hy, a_of_power hy hp⟩
  · by_contra hmissing
    have hfinite : (a ⁻¹' {u | u ≤ y}).Finite :=
      (Set.finite_le_nat y).preimage a_injective.injOn
    obtain ⟨B, hB⟩ := hfinite.bddAbove
    obtain ⟨n, hBn, hn⟩ := eligible_above hy hp B
    have hnp : ¬ PowerOfTwo n := by
      intro h
      exact hp (power_iff_weight.mpr (hn.2.2.symm.trans (power_iff_weight.mp h)))
    have hav : Available n (fun i => a i.val) y :=
      ⟨⟨hy, hn.2.1.symm, hn.2.2.symm⟩, fun i hip h => hmissing ⟨i.val, hip, h⟩⟩
    have hle := (chosen_spec hn.1 hnp).2 y hav
    exact (not_le_of_gt hBn) (hB hle)

private theorem a_one : a 1 = 1 := a_of_power (by decide) ⟨0, rfl⟩
private theorem a_two : a 2 = 2 := a_of_power (by decide) ⟨1, rfl⟩
private theorem a_four : a 4 = 4 := a_of_power (by decide) ⟨2, rfl⟩

private theorem chosen_eq {n m : ℕ} (hn : 0 < n) (hp : ¬ PowerOfTwo n)
    (hav : Available n (fun i => a i.val) m) (hmin : ∀ j < m, ¬ Eligible n j) : a n = m := by
  obtain ⟨ha, h⟩ := chosen_spec hn hp
  exact le_antisymm (h m hav) (le_of_not_gt fun hlt => hmin _ hlt ha.1)

private theorem a_three : a 3 = 5 := by
  apply chosen_eq (n := 3) (m := 5) (by decide) (by rw [power_iff_weight]; decide)
  · refine ⟨by unfold Eligible; decide, ?_⟩
    intro i _
    change a i.val ≠ 5
    fin_cases i <;> norm_num [a_zero, a_one, a_two]
  · intro j hj
    interval_cases j <;> unfold Eligible <;> decide

private theorem a_five : a 5 = 3 := by
  apply chosen_eq (n := 5) (m := 3) (by decide) (by rw [power_iff_weight]; decide)
  · refine ⟨by unfold Eligible; decide, ?_⟩
    intro i _
    change a i.val ≠ 3
    fin_cases i <;> norm_num [a_zero, a_one, a_two, a_three, a_four]
  · intro j hj
    interval_cases j <;> unfold Eligible <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a380728.main := by
  refine ⟨⟨fun _ hn => a_pos hn, a_injective.injOn, fun y hy => a_surjective_pos hy⟩, ?_⟩
  exact ⟨3, 5, by rw [a_three, a_five]; decide⟩
