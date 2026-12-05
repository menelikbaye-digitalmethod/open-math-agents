import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1_H2_R1

lemma e142r9_col_ne {p q : ℕ} (hp : 1 ≤ p) (h1 : 5 * p < 3 * q) (h2 : q < 2 * p) :
    Nat.log 2 (p ^ 2) % 3 ≠ Nat.log 2 (q ^ 2) % 3 := by
  set l := Nat.log 2 (p ^ 2) with hl
  have hp2 : p ^ 2 ≠ 0 := by positivity
  have a1 : 2 ^ l ≤ p ^ 2 := Nat.pow_log_le_self 2 hp2
  have a2 : p ^ 2 < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hq2 : 2 * p ^ 2 ≤ q ^ 2 := by nlinarith
  have hq3 : q ^ 2 < 4 * p ^ 2 := by nlinarith
  have hq0 : 0 < q := by omega
  have b1 : l + 1 ≤ Nat.log 2 (q ^ 2) :=
    Nat.le_log_of_pow_le (by norm_num) (by rw [pow_succ]; omega)
  have b2 : Nat.log 2 (q ^ 2) < l + 3 :=
    Nat.log_lt_of_lt_pow (by positivity) (by rw [pow_add]; norm_num; omega)
  omega

lemma e142r9_glue (k : ℕ) (hk : 3 ≤ k) (B A : Finset ℕ) (U : ℕ)
    (hB : (B : Set ℕ).IsAPOfLengthFree k) (hA : (A : Set ℕ).IsAPOfLengthFree k)
    (hBU : ∀ x ∈ B, 1 ≤ x ∧ x ≤ U) (hAU : ∀ y ∈ A, 3 * U + 1 ≤ y)
    (hgood : ∀ p ∈ A, ∀ q ∈ A, 5 * p < 3 * q → 2 * p ≤ q) :
    ((B ∪ A : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  obtain ⟨a, d, hcard, rfl⟩ := hAP
  have mem : ∀ n < k, a + n * d ∈ B ∨ a + n * d ∈ A := by
    intro n hn
    have : a + n • d ∈ {x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < k), a + n • d = x} :=
      ⟨n, by exact_mod_cast hn, rfl⟩
    have h := ht this
    simpa [smul_eq_mul] using h
  have memt : ∀ x ∈ {x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < k), a + n • d = x}, ∃ n < k, x = a + n * d := by
    rintro x ⟨n, hn, rfl⟩
    exact ⟨n, by exact_mod_cast hn, by simp [smul_eq_mul]⟩
  have h0 := mem 0 (by omega)
  have h1 := mem 1 (by omega)
  have h2 := mem 2 (by omega)
  simp only [zero_mul, add_zero, one_mul] at h0 h1
  rcases h0 with h0 | h0
  · rcases h1 with h1 | h1
    · -- all terms in B
      have hall : ∀ n < k, a + n * d ∈ B := by
        intro n
        induction n with
        | zero => intro _; simpa using h0
        | succ n ih =>
          intro hn
          have hn' := ih (by omega)
          rcases mem (n + 1) hn with h | h
          · exact h
          · exfalso
            have e1 := hBU _ hn'
            have e2 := hAU _ h
            have e3 := hBU _ h1
            have : a + (n + 1) * d = a + n * d + d := by ring
            omega
      apply hB
      · intro x hx
        obtain ⟨n, hn, rfl⟩ := memt x hx
        exact hall n hn
      · exact ⟨a, d, hcard, rfl⟩
    · exfalso
      rcases h2 with h2 | h2
      · have := hBU _ h2; have := hAU _ h1; omega
      · have e0 := hBU _ h0
        have e1 := hAU _ h1
        have := hgood _ h1 _ h2 (by omega)
        omega
  · -- all terms in A
    have hall : ∀ n < k, a + n * d ∈ A := by
      intro n hn
      rcases mem n hn with h | h
      · exfalso
        have := hBU _ h; have := hAU _ h0
        have : a ≤ a + n * d := Nat.le_add_right _ _
        omega
      · exact h
    apply hA
    · intro x hx
      obtain ⟨n, hn, rfl⟩ := memt x hx
      exact hall n hn
    · exact ⟨a, d, hcard, rfl⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1_H2_R1.H2 := by
  intro k hk δ hδ hrem M
  have step : ∀ N : ℕ, ∃ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k ∧ (∀ x ∈ B, 1 ≤ x) ∧
      (N : ℝ) * (δ / 3) ≤ ∑ n ∈ B, (n : ℝ)⁻¹ := by
    intro N
    induction N with
    | zero =>
      refine ⟨∅, ?_, by simp, by simp⟩
      intro t ht hAP
      have : t = ∅ := by simpa using ht
      subst this
      exact absurd hAP (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega)))
    | succ N ih =>
      obtain ⟨B, hBf, hB1, hBs⟩ := ih
      set U := B.sup id with hU
      have hBU : ∀ x ∈ B, 1 ≤ x ∧ x ≤ U := fun x hx =>
        ⟨hB1 x hx, Finset.le_sup (f := id) hx⟩
      obtain ⟨A, hAL, hAf, hAs⟩ := hrem (3 * U + 1)
      have hmap : ∀ n ∈ A, Nat.log 2 (n ^ 2) % 3 ∈ Finset.range 3 := fun n _ =>
        Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))
      obtain ⟨c, -, hc⟩ := Finset.exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
        (w := fun n : ℕ => (n : ℝ)⁻¹) (b := δ / 3) hmap
        (by simp only [Finset.card_range, nsmul_eq_mul]; push_cast; linarith)
      set A' := A.filter (fun n => Nat.log 2 (n ^ 2) % 3 = c) with hA'
      have hA'f : (A' : Set ℕ).IsAPOfLengthFree k := by
        intro t ht hAP
        exact hAf t (ht.trans (by intro x hx; simp only [hA', Finset.coe_filter] at hx; exact hx.1)) hAP
      have hA'U : ∀ y ∈ A', 3 * U + 1 ≤ y := fun y hy => hAL y (Finset.mem_filter.mp hy).1
      have hgood : ∀ p ∈ A', ∀ q ∈ A', 5 * p < 3 * q → 2 * p ≤ q := by
        intro p hp q hq hpq
        by_contra hlt
        replace hlt := not_le.mp hlt
        have hp1 : 1 ≤ p := by have := hA'U p hp; omega
        exact e142r9_col_ne hp1 hpq hlt (by rw [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2])
      refine ⟨B ∪ A', e142r9_glue k hk B A' U hBf hA'f hBU hA'U hgood, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact hB1 x h
        · have := hA'U x h; omega
      · have hdisj : Disjoint B A' := by
          rw [Finset.disjoint_left]
          intro x hx hx'
          have := hBU x hx; have := hA'U x hx'; omega
        rw [Finset.sum_union hdisj]
        push_cast
        linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (δ / 3))
  obtain ⟨B, hBf, -, hBs⟩ := step N
  refine ⟨B, hBf, ?_⟩
  have h3 : 0 < δ / 3 := by positivity
  have : M < (N : ℝ) * (δ / 3) := by rwa [div_lt_iff₀ h3] at hN
  linarith
