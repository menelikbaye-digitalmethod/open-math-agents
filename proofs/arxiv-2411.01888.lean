import OMAStatements.S_arxiv_2411_01888

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_01888.main := by
  have hfl : ∀ n : ℕ, ⌊(n : ℝ) + 1 / 2⌋₊ = n := by
    intro n
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  have hcl : ∀ n : ℕ, ⌈(n : ℝ) + 1 / 2⌉₊ = n + 1 := by
    intro n
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> (simp; try linarith)
  have hIcc : ∀ (f : ℕ → ℝ) (n : ℕ), ∏ i ∈ Finset.Icc 1 n, f i = ∏ i ∈ Finset.range n, f (i + 1) := by
    intro f n
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]
  have hstep : ∀ n : ℕ, Real.Gamma ((n : ℝ) + 1 + 1 / 2) =
      ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    intro n
    have h := Real.Gamma_add_one (s := (n : ℝ) + 1 / 2) (by positivity)
    rw [← h]
    congr 1
    ring
  have hprod : ∀ n : ℕ, Real.Gamma ((n : ℝ) + 1 / 2) =
      Real.sqrt Real.pi * ∏ i ∈ Finset.range n, ((n : ℝ) + 1 / 2 - ((i + 1 : ℕ) : ℝ)) := by
    intro n
    induction n with
    | zero => simpa using Real.Gamma_one_half_eq
    | succ m ih =>
      push_cast
      rw [hstep m, ih, Finset.prod_range_succ']
      have : ∀ i ∈ Finset.range m, ((m : ℝ) + 1 + 1 / 2 - (((i + 1 : ℕ) : ℝ) + 1)) =
          ((m : ℝ) + 1 / 2 - ((i + 1 : ℕ) : ℝ)) := by
        intro i _
        ring
      rw [Finset.prod_congr rfl this]
      push_cast
      ring
  have hpi1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt' (by norm_num)]
    linarith [Real.pi_gt_three]
  have hpi2 : Real.sqrt Real.pi ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith [Real.pi_le_four]
  have hbd : ∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * ((n - 1).factorial : ℝ) ≤ Real.Gamma ((n : ℝ) + 1 / 2) ∧
      Real.Gamma ((n : ℝ) + 1 / 2) ≤ 2 * (n.factorial : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h := hstep 0
      simp only [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq] at h
      simp only [Nat.cast_one, h, Nat.sub_self, Nat.factorial_zero, Nat.factorial_one, mul_one]
      constructor <;> linarith
    | succ m hm ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hf : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        simp [Nat.factorial_succ]
      have hpos : (0 : ℝ) < ((m - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hpos2 : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hg : 0 < Real.Gamma ((m : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
      push_cast
      rw [hstep m, Nat.factorial_succ]
      push_cast
      constructor
      · rw [hf]
        nlinarith
      · nlinarith
  refine ⟨?_, ?_⟩
  · rintro n _ k rfl
    rw [hfl n, hIcc, hprod n]
  · rintro k (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [Nat.floor_natCast, Nat.ceil_natCast, Nat.add_sub_cancel]
      push_cast
      rw [Real.Gamma_nat_eq_factorial]
      have hpos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hbd n hn
      rw [hfl n, hcl n, Nat.add_sub_cancel]
      have hpos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      constructor <;> linarith
