import OMAStatements.S_mo_22697

open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_22697.main := by
  intro d hd g K hg hK _hsum hconv_sum hconv
  let i0 : Fin d := ⟨0, hd⟩
  let pt : ℤ → (Fin d → ℤ) := fun m i => if i = i0 then m else 0
  have hpt_inj : Function.Injective pt := by
    intro m₁ m₂ h
    have := congrFun h i0
    simpa [pt] using this
  have hnorm : ∀ a b : ℤ, OMA.S_mo_22697.latticeNorm (pt a - pt b) = (a - b).natAbs := by
    intro a b
    unfold OMA.S_mo_22697.latticeNorm
    rw [Finset.sum_eq_single i0]
    · simp [pt]
    · intro i _ hi
      simp [pt, hi]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  have hfin : ∀ (S : Finset ℤ) (a b : ℤ),
      ∑ m ∈ S, g (((a - m).natAbs : ℕ) : ℝ≥0) * g (((m - b).natAbs : ℕ) : ℝ≥0) ≤
        K * g (((a - b).natAbs : ℕ) : ℝ≥0) := by
    intro S a b
    have h1 :
        ∑ z ∈ S.image pt,
            g (OMA.S_mo_22697.latticeNorm (pt a - z)) *
              g (OMA.S_mo_22697.latticeNorm (z - pt b)) ≤
          ∑' z,
            g (OMA.S_mo_22697.latticeNorm (pt a - z)) *
              g (OMA.S_mo_22697.latticeNorm (z - pt b)) :=
      (hconv_sum (pt a) (pt b)).sum_le_tsum (S.image pt) (fun z _ =>
        mul_nonneg (hg _).le (hg _).le)
    have h2 := hconv (pt a) (pt b)
    rw [Finset.sum_image (fun x _ y _ h => hpt_inj h)] at h1
    have hsum_eq :
        ∑ m ∈ S,
            g (OMA.S_mo_22697.latticeNorm (pt a - pt m)) *
              g (OMA.S_mo_22697.latticeNorm (pt m - pt b)) =
          ∑ m ∈ S, g (((a - m).natAbs : ℕ) : ℝ≥0) * g (((m - b).natAbs : ℕ) : ℝ≥0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hnorm a m, hnorm m b]
    rw [hsum_eq] at h1
    rw [hnorm a b] at h2
    exact h1.trans h2
  have hpart1 : 2 * g 0 < K := by
    have hS := hfin ({0, 1, -1} : Finset ℤ) 0 1
    have hcalc :
        ∑ m ∈ ({0, 1, -1} : Finset ℤ),
            g (((0 - m).natAbs : ℕ) : ℝ≥0) * g (((m - 1).natAbs : ℕ) : ℝ≥0) =
          g 0 * g 1 + g 1 * g 0 + g 1 * g 2 := by
      simp [Finset.sum_insert, add_assoc]
    have h01 : ((0 - 1 : ℤ).natAbs : ℕ) = 1 := by decide
    rw [hcalc, h01] at hS
    simp only [Nat.cast_one] at hS
    have hpos1 : 0 < g 1 := hg 1
    have hpos2 : 0 < g 2 := hg 2
    have hmul : 2 * g 0 * g 1 < K * g 1 := by nlinarith
    exact lt_of_mul_lt_mul_right hmul hpos1.le
  have hpart2 : ∀ n : ℕ, g 1 / K ≤ g (n + 1 : ℕ) / g n := by
    intro n
    have hS := hfin ({1} : Finset ℤ) 0 (n + 1 : ℤ)
    simp only [Finset.sum_singleton] at hS
    have ha1 : ((0 - 1 : ℤ).natAbs : ℕ) = 1 := by decide
    have ha2 : ((1 - (n + 1 : ℤ)).natAbs : ℕ) = n := by omega
    have ha3 : ((0 - (n + 1 : ℤ)).natAbs : ℕ) = n + 1 := by omega
    rw [ha1, ha2, ha3] at hS
    simp only [Nat.cast_one] at hS
    rw [div_le_div_iff₀ hK (hg (n : ℝ≥0))]
    linarith
  have hpart3 : ∀ n : ℕ, (catalan n : ℝ) * g 1 ^ (n + 1) / (K - 2 * g 0) ^ n ≤ g (n + 1 : ℕ) := by
    have hK2 : 0 < K - 2 * g 0 := sub_pos.mpr hpart1
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero =>
        simp [catalan_zero]
      | succ m =>
        let T : Finset ℤ := (Finset.range (m + 1)).image (fun k : ℕ => (k + 1 : ℤ))
        let S : Finset ℤ := insert 0 (insert (m + 2 : ℤ) T)
        have hm2_not_mem : (m + 2 : ℤ) ∉ T := by
          simp only [T, Finset.mem_image, Finset.mem_range]
          rintro ⟨k, hk, hkeq⟩
          omega
        have h0_not_mem : (0 : ℤ) ∉ insert (m + 2 : ℤ) T := by
          simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          rintro (h | ⟨k, _, h⟩) <;> omega
        have hS := hfin S 0 (m + 2 : ℤ)
        have hsumS :
            ∑ j ∈ S,
                g (((0 - j).natAbs : ℕ) : ℝ≥0) *
                  g (((j - (m + 2 : ℤ)).natAbs : ℕ) : ℝ≥0) =
              2 * g 0 * g (m + 2 : ℕ) +
                ∑ k ∈ Finset.range (m + 1),
                  g (k + 1 : ℕ) * g (m - k + 1 : ℕ) := by
          simp only [S]
          rw [Finset.sum_insert h0_not_mem, Finset.sum_insert hm2_not_mem]
          have hT :
              ∑ j ∈ T,
                  g (((0 - j).natAbs : ℕ) : ℝ≥0) *
                    g (((j - (m + 2 : ℤ)).natAbs : ℕ) : ℝ≥0) =
                ∑ k ∈ Finset.range (m + 1),
                  g (k + 1 : ℕ) * g (m - k + 1 : ℕ) := by
            simp only [T]
            rw [Finset.sum_image (fun x _ y _ h => by omega)]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            have hk1 : ((0 - (k + 1 : ℤ)).natAbs : ℕ) = k + 1 := by omega
            have hk2 : (((k + 1 : ℤ) - (m + 2 : ℤ)).natAbs : ℕ) = m - k + 1 := by omega
            rw [hk1, hk2]
          have hz1 : ((0 - 0 : ℤ).natAbs : ℕ) = 0 := by decide
          have hz2 : ((0 - (m + 2 : ℤ)).natAbs : ℕ) = m + 2 := by omega
          have hz3 : (((m + 2 : ℤ) - (m + 2 : ℤ)).natAbs : ℕ) = 0 := by omega
          rw [hT, hz1, hz2, hz3]
          simp only [Nat.cast_zero]
          ring
        have hab : ((0 - (m + 2 : ℤ)).natAbs : ℕ) = m + 2 := by omega
        rw [hsumS, hab] at hS
        have hmid :
            ∑ k ∈ Finset.range (m + 1), g (k + 1 : ℕ) * g (m - k + 1 : ℕ) ≤
              (K - 2 * g 0) * g (m + 2 : ℕ) := by
          linarith
        have hterm : ∀ k ∈ Finset.range (m + 1),
            ((catalan k * catalan (m - k) : ℕ) : ℝ) *
                (g 1 ^ (m + 2) / (K - 2 * g 0) ^ m) ≤
              g (k + 1 : ℕ) * g (m - k + 1 : ℕ) := by
          intro k hk
          rw [Finset.mem_range] at hk
          have ih1 := ih k (by omega)
          have ih2 := ih (m - k) (by omega)
          have hg1 : 0 < g 1 := hg 1
          have hmul := mul_le_mul ih1 ih2 (by positivity) (hg _).le
          have hpow1 : g 1 ^ (k + 1) * g 1 ^ (m - k + 1) = g 1 ^ (m + 2) := by
            rw [← pow_add]
            congr 1
            omega
          have hpow2 : (K - 2 * g 0) ^ k * (K - 2 * g 0) ^ (m - k) = (K - 2 * g 0) ^ m := by
            rw [← pow_add]
            congr 1
            omega
          have hlhs :
              (catalan k : ℝ) * g 1 ^ (k + 1) / (K - 2 * g 0) ^ k *
                  ((catalan (m - k) : ℝ) * g 1 ^ (m - k + 1) / (K - 2 * g 0) ^ (m - k)) =
                ((catalan k * catalan (m - k) : ℕ) : ℝ) *
                  (g 1 ^ (m + 2) / (K - 2 * g 0) ^ m) := by
            push_cast
            rw [div_mul_div_comm, hpow2]
            calc
              (catalan k : ℝ) * g 1 ^ (k + 1) * ((catalan (m - k) : ℝ) * g 1 ^ (m - k + 1)) /
                  (K - 2 * g 0) ^ m
                = (catalan k : ℝ) * (catalan (m - k) : ℝ) *
                    (g 1 ^ (k + 1) * g 1 ^ (m - k + 1)) / (K - 2 * g 0) ^ m := by ring
              _ = (catalan k : ℝ) * (catalan (m - k) : ℝ) * g 1 ^ (m + 2) /
                    (K - 2 * g 0) ^ m := by rw [hpow1]
              _ = (catalan k : ℝ) * (catalan (m - k) : ℝ) *
                    (g 1 ^ (m + 2) / (K - 2 * g 0) ^ m) := by ring
          rw [hlhs] at hmul
          exact hmul
        have hsum_le := (Finset.sum_le_sum hterm).trans hmid
        rw [← Finset.sum_mul, ← Nat.cast_sum] at hsum_le
        have hcat :
            ∑ k ∈ Finset.range (m + 1), catalan k * catalan (m - k) = catalan (m + 1) := by
          rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun k => catalan k * catalan (m - k))]
        rw [hcat] at hsum_le
        have hgoal :
            (catalan (m + 1) : ℝ) * g 1 ^ (m + 2) / (K - 2 * g 0) ^ (m + 1) ≤
              g (m + 2 : ℕ) := by
          rw [pow_succ (K - 2 * g 0) m, ← div_div, div_le_iff₀ hK2]
          calc
            (catalan (m + 1) : ℝ) * g 1 ^ (m + 2) / (K - 2 * g 0) ^ m
              = (catalan (m + 1) : ℝ) * (g 1 ^ (m + 2) / (K - 2 * g 0) ^ m) := by ring
            _ ≤ (K - 2 * g 0) * g (m + 2 : ℕ) := hsum_le
            _ = g (m + 2 : ℕ) * (K - 2 * g 0) := by ring
        simpa [Nat.add_assoc] using hgoal
  exact ⟨hpart1, hpart2, hpart3⟩
