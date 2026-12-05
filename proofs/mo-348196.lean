import OMAStatements.S_mo_348196

/-!
# Positive upper density forces infinitely many short gaps

If all gaps of a strictly increasing sequence eventually exceed `L`, the counting function
grows at most like `n / (L + 1)`, which contradicts positive upper density once `L > 2 / c`.
So short gaps occur beyond every bound, and an interval `[a k, a (k + 1)]` spanning one short
gap has no long gap at all, giving the weak property with sum zero.
-/

open Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348196.main) := by
  intro h
  apply h
  rintro a ha ⟨c, hc, hfreq⟩ ε hε
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 2 / c < (L : ℝ) + 1 :=
    ⟨⌈2 / c⌉₊, by linarith [Nat.le_ceil (2 / c)]⟩
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have key : ∀ N, ∃ k, N ≤ k ∧ a (k + 1) - a k ≤ L + 1 := by
    intro N
    by_contra hN
    push Not at hN
    have grow : ∀ j, a N + j * (L + 2) ≤ a (N + j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := hN (N + j) (by omega)
        have h' : a (N + j) + (L + 2) ≤ a (N + j + 1) := by omega
        rw [← add_assoc, add_mul, one_mul]
        linarith
    obtain ⟨n, hn, hcn⟩ := Filter.frequently_atTop.mp hfreq (⌈2 * (N + 1) / c⌉₊ + 1)
    have hsub : (range (n + 1)).filter (fun k => a k ≤ n) ⊆ range (N + n / (L + 2) + 1) := by
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      by_cases hkN : k < N
      · exact Nat.lt_of_lt_of_le hkN (by simp only [add_assoc, Nat.le_add_right])
      · have := grow (k - N)
        rw [Nat.add_sub_cancel' (by omega)] at this
        have : (k - N) ≤ n / (L + 2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    have h1 : (((range (n + 1)).filter (fun k => a k ≤ n)).card : ℝ) ≤ N + (n / (L + 2) : ℕ) + 1 := by
      exact_mod_cast hcard
    have h2 : ((n / (L + 2) : ℕ) : ℝ) ≤ (n : ℝ) / ((L : ℝ) + 2) := by
      have := Nat.cast_div_le (α := ℝ) (m := n) (n := L + 2)
      push_cast at this
      exact this
    have h3 : (n : ℝ) / ((L : ℝ) + 2) ≤ c * n / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 2 < c * ((L : ℝ) + 1) := by rwa [div_lt_iff₀ hc, mul_comm] at hL
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have h4 : 2 * (N + 1) / c < (n : ℝ) := by
      have := Nat.le_ceil (2 * ((N : ℝ) + 1) / c)
      have : ((⌈2 * ((N : ℝ) + 1) / c⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this
      linarith
    rw [div_lt_iff₀ hc] at h4
    nlinarith
  refine ⟨L + 1, by omega, fun N => ?_⟩
  obtain ⟨k, hk, hgap⟩ := key N
  refine ⟨k, k + 1, by omega, le_trans hk (ha.id_le k), ?_⟩
  rw [Nat.Ico_succ_singleton, filter_singleton, if_neg (by omega), sum_empty]
  have : (a k : ℝ) < a (k + 1) := by exact_mod_cast ha (Nat.lt_succ_self k)
  nlinarith
