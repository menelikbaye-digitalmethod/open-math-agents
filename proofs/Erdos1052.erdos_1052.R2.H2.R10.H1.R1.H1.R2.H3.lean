import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2

/-! Finiteness of bounded-cardinality fixed products, following sibling reduction R10.H1.R2. -/
private theorem pow_le_linear {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ j : ℕ, (1 + x) ^ j ≤ 1 + ((2 : ℚ) ^ j - 1) * x := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hc : (0 : ℚ) ≤ 2 ^ j - 1 := by
      have := one_le_pow₀ (M₀ := ℚ) (a := 2) (by norm_num) (n := j)
      linarith
    have hxx : x * x ≤ x := by nlinarith
    calc (1 + x) ^ (j + 1) = (1 + x) ^ j * (1 + x) := pow_succ _ _
      _ ≤ (1 + ((2 : ℚ) ^ j - 1) * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + (2 ^ j) * x + (2 ^ j - 1) * (x * x) := by ring
      _ ≤ 1 + (2 ^ j) * x + (2 ^ j - 1) * x := by
          have := mul_le_mul_of_nonneg_left hxx hc
          linarith
      _ = 1 + ((2 : ℚ) ^ (j + 1) - 1) * x := by ring

private theorem one_le_prod_aux (S : Finset ℕ) :
    1 ≤ ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
  have h := Finset.prod_le_prod (s := S) (f := fun _ : ℕ => (1 : ℚ))
    (g := fun q : ℕ => 1 + 1 / (q : ℚ)) (fun _ _ => zero_le_one) (fun q _ => by
      have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith)
  simpa using h

-- Bound on the least element.
private theorem min_le_bound {k : ℕ} {r : ℚ} {T : Finset ℕ} (hT : T ∈ {T : Finset ℕ | T.card ≤ (k + 1) ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + 1 / (q : ℚ)) = r}) {m : ℕ}
    (hm : m ∈ T) (hmin : ∀ q ∈ T, m ≤ q) :
    m ≤ ⌈(2 : ℚ) ^ (k + 1) / (r - 1)⌉₊ := by
  obtain ⟨hcard, hpos, hprod⟩ := hT
  have hm0 : 0 < m := hpos m hm
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm0
  have hx0 : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
  have hx1 : 1 / (m : ℚ) ≤ 1 := by
    rw [div_le_one hmq]; exact_mod_cast hm0
  -- lower bound: r ≥ 1 + 1 / m
  have hlow : 1 + 1 / (m : ℚ) ≤ r := by
    rw [← hprod, ← Finset.mul_prod_erase T _ hm]
    have h1 := one_le_prod_aux (T.erase m)
    have h2 : (0 : ℚ) ≤ 1 + 1 / (m : ℚ) := by linarith
    nlinarith
  -- upper bound: r ≤ 1 + (2 ^ (k+1) - 1) / m
  have hup : r ≤ 1 + ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) := by
    have h1 : r ≤ (1 + 1 / (m : ℚ)) ^ T.card := by
      rw [← hprod, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun q hq => ?_) (fun q hq => ?_)
      · have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
        linarith
      · have hq0 : (0 : ℚ) < q := by exact_mod_cast hpos q hq
        have hmq' : (m : ℚ) ≤ q := by exact_mod_cast hmin q hq
        have : 1 / (q : ℚ) ≤ 1 / (m : ℚ) := one_div_le_one_div_of_le hmq hmq'
        linarith
    have h2 : (1 + 1 / (m : ℚ)) ^ T.card ≤ (1 + 1 / (m : ℚ)) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith) hcard
    exact h1.trans (h2.trans (pow_le_linear hx0 hx1 (k + 1)))
  have hm1 : (0 : ℚ) < 1 / (m : ℚ) := by positivity
  have hr : 0 < r - 1 := by linarith
  have key : (r - 1) * m ≤ (2 : ℚ) ^ (k + 1) := by
    have h3 : (r - 1) * m ≤ ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) * m :=
      mul_le_mul_of_nonneg_right (by linarith) hmq.le
    have h4 : ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) * m = (2 : ℚ) ^ (k + 1) - 1 := by
      field_simp
    linarith
  have hmle : (m : ℚ) ≤ (2 : ℚ) ^ (k + 1) / (r - 1) := by
    rw [le_div_iff₀ hr]; linarith
  have := hmle.trans (Nat.le_ceil _)
  exact_mod_cast this

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2.H3 := by
  intro k
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    intro T hT
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp hT.1)
  | succ k ih =>
    intro r
    set B := ⌈(2 : ℚ) ^ (k + 1) / (r - 1)⌉₊
    refine ((Set.finite_singleton (∅ : Finset ℕ)).union
      ((Finset.range (B + 1)).finite_toSet.biUnion fun m _ =>
        (ih (r / (1 + 1 / (m : ℚ)))).image (insert m))).subset ?_
    intro T hT
    rcases T.eq_empty_or_nonempty with hE | hne
    · exact Or.inl hE
    right
    set m := T.min' hne
    have hm : m ∈ T := T.min'_mem hne
    have hmin : ∀ q ∈ T, m ≤ q := fun q hq => T.min'_le q hq
    have hB := min_le_bound hT hm hmin
    obtain ⟨hcard, hpos, hprod⟩ := hT
    simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    refine ⟨m, by omega, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hm⟩
    · rw [Finset.card_erase_of_mem hm]; omega
    · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
    · have hmq : (0 : ℚ) < m := by exact_mod_cast hpos m hm
      have hf : (0 : ℚ) < 1 + 1 / (m : ℚ) := by positivity
      rw [eq_div_iff hf.ne', mul_comm]
      exact (Finset.mul_prod_erase T (fun q : ℕ => 1 + 1 / (q : ℚ)) hm).trans hprod
