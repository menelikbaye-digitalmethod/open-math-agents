import OMAStatements.S_mo_315759
import Mathlib

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_315759.main := by
  intro a b C hab hb hT
  -- choose indices
  have hex : ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ (2:ℝ) ^ j ≤ a k / b k := by
    intro j
    have h1 := (tendsto_atTop.1 hT ((2:ℝ) ^ j)).and (eventually_ge_atTop j)
    obtain ⟨k, hk1, hk2⟩ := h1.exists
    exact ⟨k, hk2, hk1⟩
  choose k hk1 hk2 using hex
  have hapos : ∀ j, 0 < a (k j) := by
    intro j
    have h2 : (0:ℝ) < a (k j) / b (k j) := lt_of_lt_of_le (by positivity) (hk2 j)
    by_contra hneg
    have h0 : a (k j) = 0 := le_antisymm (not_lt.1 hneg) (hab (k j)).1
    rw [h0, zero_div] at h2
    exact lt_irrefl _ h2
  have hCpos : 0 ≤ C := le_trans (hab 0).1 (hab 0).2
  let n : ℕ → ℕ := fun j => ⌈1 / a (k j)⌉₊
  have hn1 : ∀ j, 1 ≤ n j := by
    intro j
    have : 0 < n j := Nat.ceil_pos.2 (one_div_pos.2 (hapos j))
    omega
  have hnge : ∀ j, 1 ≤ (n j : ℝ) * a (k j) := by
    intro j
    have h1 : 1 / a (k j) ≤ (n j : ℝ) := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 (hapos j).le
    rwa [one_div, inv_mul_cancel₀ (hapos j).ne'] at h2
  have hnle : ∀ j, (n j : ℝ) * b (k j) ≤ (1 + C) * (1 / 2) ^ j := by
    intro j
    have h1 : (n j : ℝ) < 1 / a (k j) + 1 := Nat.ceil_lt_add_one (one_div_pos.2 (hapos j)).le
    have h2 : b (k j) * 2 ^ j ≤ a (k j) := by
      have := (le_div_iff₀ (hb (k j))).1 (hk2 j)
      linarith
    have h3 : b (k j) ≤ a (k j) * (1 / 2) ^ j := by
      have h4 : (0:ℝ) < 2 ^ j := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h4]
      exact h2
    have h5 : (0:ℝ) ≤ (1 / 2) ^ j := by positivity
    calc (n j : ℝ) * b (k j) ≤ (1 / a (k j) + 1) * (a (k j) * (1 / 2) ^ j) :=
          mul_le_mul h1.le h3 (hb _).le (by have := one_div_pos.2 (hapos j); linarith)
      _ = (1 + a (k j)) * (1 / 2) ^ j := by
          field_simp [(hapos j).ne']
      _ ≤ (1 + C) * (1 / 2) ^ j := by
          apply mul_le_mul_of_nonneg_right _ h5
          linarith [(hab (k j)).2]
  -- the index type
  let S := Σ j : ℕ, Fin (n j)
  have : Infinite S := by
    apply Infinite.of_surjective (fun s : S => s.1)
    intro j
    exact ⟨⟨j, ⟨0, hn1 j⟩⟩, rfl⟩
  have : Denumerable S := Denumerable.ofEncodableOfInfinite S
  let e : ℕ ≃ S := (Denumerable.eqv S).symm
  refine ⟨fun i => k ((e i).1), ?_, ?_, ?_⟩
  · -- tends to infinity
    rw [tendsto_atTop]
    intro N
    have hfin : Set.Finite {s : S | s.1 < N} := by
      have : {s : S | s.1 < N} ⊆ ⋃ j ∈ {j : ℕ | j < N}, Set.range (fun x : Fin (n j) => (⟨j, x⟩ : S)) := by
        rintro ⟨j, x⟩ hs
        simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
        exact ⟨j, hs, x, rfl⟩
      exact Set.Finite.subset
        (Set.Finite.biUnion (Set.finite_lt_nat N) (fun j _ => Set.finite_range _)) this
    have hfin' : Set.Finite (e ⁻¹' {s : S | s.1 < N}) := hfin.preimage e.injective.injOn
    have h1 := hfin'.compl_mem_cofinite
    rw [Nat.cofinite_eq_atTop] at h1
    filter_upwards [h1] with i hi
    have h2 : ¬ (e i).1 < N := hi
    exact le_trans (not_lt.1 h2) (hk1 _)
  · -- divergence of the a-series
    intro hs
    have hs' : Summable (fun s : S => a (k s.1)) := (e.summable_iff (f := fun s : S => a (k s.1))).1 hs
    have h1 := ((summable_sigma_of_nonneg (fun s => (hab _).1)).1 hs').2
    have h2 : (fun j : ℕ => ∑' y : Fin (n j), a (k j)) = fun j => (n j : ℝ) * a (k j) := by
      funext j
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : Summable (fun j : ℕ => (n j : ℝ) * a (k j)) := by
      rw [← h2]; exact h1
    have h4 := h3.tendsto_atTop_zero
    have h5 : ∀ᶠ j in atTop, (n j : ℝ) * a (k j) < 1 := h4.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨j, hj⟩ := h5.exists
    exact absurd (hnge j) (not_le.2 hj)
  · -- convergence of the b-series
    have hs' : Summable (fun s : S => b (k s.1)) := by
      rw [summable_sigma_of_nonneg (fun s => (hb _).le)]
      refine ⟨fun j => (hasSum_fintype _).summable, ?_⟩
      have h2 : (fun j : ℕ => ∑' y : Fin (n j), b (k j)) = fun j => (n j : ℝ) * b (k j) := by
        funext j
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h2]
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (Nat.cast_nonneg _) (hb _).le) hnle ?_
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    exact (e.summable_iff (f := fun s : S => b (k s.1))).2 hs'
