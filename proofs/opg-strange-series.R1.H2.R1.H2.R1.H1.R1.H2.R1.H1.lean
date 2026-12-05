import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `opg-strange-series.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1`

Shows by induction on `j` that `f^[j] y = y / 2 ^ j` whenever `2 ^ j ∣ y` and `y ≠ 0`, deduces
that one Syracuse step `S m = (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2` on any odd `m > 1`
returns an odd integer realized by `1 + (3 * m + 1).factorization 2` steps of `f`, and iterates by
induction on `r`.
-/

open Function OMA.S_opg_strange_series

private lemma f_iterate_div_pow_two :
    ∀ j y : ℕ, 2 ^ j ∣ y → y ≠ 0 → f^[j] y = y / 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro y _ _
    simp
  | succ j ih =>
    intro y hdvd hy0
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact hy0 hq
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
    have hy_even : y % 2 = 0 := by rw [hq, hpow, mul_assoc]; omega
    have hy_ne1 : y ≠ 1 := by
      have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
      rw [hq, hpow]; nlinarith
    have hfy : f y = y / 2 :=
      OMA.R_opg_strange_series_R1_H2_R1_H2_R1.f_even y hy_even hy_ne1
    have hdiv_dvd : 2 ^ j ∣ y / 2 := by
      refine ⟨q, ?_⟩
      rw [hq, hpow, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    have hdiv_ne0 : y / 2 ≠ 0 := by
      have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
      rw [hq, hpow, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
      nlinarith
    rw [Function.iterate_succ_apply, hfy, ih (y / 2) hdiv_dvd hdiv_ne0,
      Nat.div_div_eq_div_mul, ← hpow]

private lemma syracuse_step (S : ℕ → ℕ)
    (hS : ∀ m, S m = (3 * m + 1) / 2 ^ (3 * m + 1).factorization 2)
    {m : ℕ} (hm : 1 < m) (hodd : m % 2 = 1) :
    S m % 2 = 1 ∧ ∃ s : ℕ, f^[s] m = S m := by
  let y : ℕ := 3 * m + 1
  have hy0 : y ≠ 0 := by omega
  let v : ℕ := y.factorization 2
  have hdvd : 2 ^ v ∣ y := Nat.ordProj_dvd y 2
  have hnot2 : ¬ 2 ∣ y / 2 ^ v := Nat.not_dvd_ordCompl Nat.prime_two hy0
  have hSodd : S m % 2 = 1 := by
    rw [hS m]
    change (y / 2 ^ v) % 2 = 1
    omega
  refine ⟨hSodd, v + 1, ?_⟩
  rw [Function.iterate_succ_apply,
    OMA.R_opg_strange_series_R1_H2_R1_H2_R1.f_odd m hodd (by omega),
    f_iterate_div_pow_two v y hdvd hy0, hS m]

theorem OMA.solution :
    OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro S hS n hn hodd ⟨r, hr⟩
  have hiter : ∀ j : ℕ, (∃ k : ℕ, f^[k] n < n) ∨ (S^[j] n % 2 = 1 ∧ ∃ k : ℕ, f^[k] n = S^[j] n) := by
    intro j
    induction j with
    | zero => exact Or.inr ⟨hodd, 0, rfl⟩
    | succ j ih =>
      rcases ih with hd | ⟨hx_odd, k, hk⟩
      · exact Or.inl hd
      · by_cases hlt : S^[j] n < n
        · exact Or.inl ⟨k, by rwa [hk]⟩
        · have hx1 : 1 < S^[j] n := by omega
          obtain ⟨hSx_odd, s, hs⟩ := syracuse_step S hS hx1 hx_odd
          refine Or.inr ⟨?_, s + k, ?_⟩
          · rwa [Function.iterate_succ_apply']
          · rw [Function.iterate_add_apply, hk, hs, Function.iterate_succ_apply']
  rcases hiter r with hd | ⟨_, k, hk⟩
  · exact hd
  · exact ⟨k, by rwa [hk]⟩
