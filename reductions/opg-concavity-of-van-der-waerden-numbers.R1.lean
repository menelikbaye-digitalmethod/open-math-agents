import OMAStatements.S_opg_concavity_of_van_der_waerden_numbers

-- Reduction opg-concavity-of-van-der-waerden-numbers.R1 of Concavity of van der Waerden numbers
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Landman's conjecture `w(k + 1, ℓ - 1) ≤ w(k, ℓ)` split by the blue length `ℓ`.

Proved here, the first two columns:
* `ℓ = 1`: `w(k + 1, 0) = 1` (the empty blue progression), while `w(k, 1) ≥ 1` (`n = k` forces a red
  `k`-term or a blue 1-term progression, so the defining set is nonempty and consists of positive
  numbers).
* `ℓ = 2`: `w(k + 1, 1) ≤ k + 1` (every point blue gives a blue 1-term progression, otherwise
  `1, …, k + 1` is red), and `w(k, 2) ≥ k + 1`: `2k` forces a red `k`-term or a blue 2-term
  progression, and for `n ≤ k` the colouring with the single blue point `n` has neither (a red `k`-term
  progression in `[1, n]` would end at `n`; a blue 2-term one needs two blue points).

`H1` is the column `ℓ = 3` and `H2` the columns `ℓ ≥ 4`.
-/

namespace OMA.R_opg_concavity_of_van_der_waerden_numbers_R1

open OMA.S_opg_concavity_of_van_der_waerden_numbers

/-- The first open column, `ℓ = 3`: `w(k + 1, 2) ≤ w(k, 3)` for `k ≥ 3`. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → w (k + 1) 2 ≤ w k 3

/-- The remaining lengths `ℓ ≥ 4`. -/
def H2 : Prop := ∀ k ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ k → w (k + 1) (ℓ - 1) ≤ w k ℓ

lemma w_le {k ℓ n : ℕ} (hn : 0 < n) (h : ∀ color : ℕ → Bool,
    hasProgression color n k true ∨ hasProgression color n ℓ false) : w k ℓ ≤ n :=
  Nat.sInf_le ⟨hn, h⟩

lemma w_mem {k ℓ n : ℕ} (hn : 0 < n) (h : ∀ color : ℕ → Bool,
    hasProgression color n k true ∨ hasProgression color n ℓ false) :
    0 < w k ℓ ∧ ∀ color : ℕ → Bool,
      hasProgression color (w k ℓ) k true ∨ hasProgression color (w k ℓ) ℓ false :=
  Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ ∀ color : ℕ → Bool,
    hasProgression color n k true ∨ hasProgression color n ℓ false}) ⟨n, hn, h⟩

/-- On `[1, n]` with `k ≤ n`: some point is blue, or `1, …, k` is a red progression. -/
lemma red_or_blue1 (k n : ℕ) (hkn : k ≤ n) (color : ℕ → Bool) :
    hasProgression color n k true ∨ hasProgression color n 1 false := by
  by_cases h : ∃ j, 1 ≤ j ∧ j ≤ n ∧ color j = false
  · obtain ⟨j, hj1, hjn, hj⟩ := h
    right
    exact ⟨j, 1, hj1, one_pos, fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using ⟨hjn, hj⟩⟩
  · push Not at h
    left
    refine ⟨1, 1, one_pos, one_pos, fun i hi => ⟨by omega, ?_⟩⟩
    have := h (1 + i * 1) (by omega) (by omega)
    simpa using this

lemma w_succ_zero (k : ℕ) : w k 0 ≤ 1 :=
  w_le one_pos fun _ => Or.inr ⟨1, 1, one_pos, one_pos, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

lemma w_one_le (k : ℕ) (hk : 1 ≤ k) : w k 1 ≤ k :=
  w_le (by omega) fun color => red_or_blue1 k k le_rfl color

lemma one_le_w_one (k : ℕ) (hk : 1 ≤ k) : 1 ≤ w k 1 :=
  (w_mem (n := k) (by omega) fun color => red_or_blue1 k k le_rfl color).1

/-- `2k` forces a red `k`-term or a blue 2-term progression. -/
lemma two_k_forces (k : ℕ) (hk : 2 ≤ k) (color : ℕ → Bool) :
    hasProgression color (2 * k) k true ∨ hasProgression color (2 * k) 2 false := by
  by_cases hpair : ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ 2 * k ∧ color a = false ∧ color b = false
  · obtain ⟨a, b, ha, hab, hb, hca, hcb⟩ := hpair
    right
    refine ⟨a, b - a, ha, by omega, fun i hi => ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa using ⟨by omega, hca⟩
    · have : a + 1 * (b - a) = b := by omega
      rw [this]; exact ⟨hb, hcb⟩
  · push Not at hpair
    left
    by_cases hlow : ∀ j, 1 ≤ j → j ≤ k → color j = true
    · refine ⟨1, 1, one_pos, one_pos, fun i hi => ⟨by omega, ?_⟩⟩
      exact hlow _ (by omega) (by omega)
    · push Not at hlow
      obtain ⟨a, ha1, hak, hca⟩ := hlow
      have hca' : color a = false := by simpa using hca
      refine ⟨k + 1, 1, by omega, one_pos, fun i hi => ⟨by omega, ?_⟩⟩
      by_contra hc
      have hc' : color (k + 1 + i * 1) = false := by simpa using hc
      exact absurd hc' (by simpa using hpair a (k + 1 + i * 1) ha1 (by omega) (by omega) hca')

/-- Below `k + 1` a single blue point at `n` avoids both progressions. -/
lemma lt_w_two (k : ℕ) (hk : 2 ≤ k) : k + 1 ≤ w k 2 := by
  obtain ⟨hpos, hforce⟩ := w_mem (k := k) (ℓ := 2) (n := 2 * k) (by omega) (two_k_forces k hk)
  by_contra hlt
  push Not at hlt
  set n := w k 2 with hn
  rcases hforce (fun j => decide (j ≠ n)) with ⟨s, d, hs, hd, h⟩ | ⟨s, d, hs, hd, h⟩
  · have hlast := h (k - 1) (by omega)
    have hge : k ≤ s + (k - 1) * d := by
      have : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right _ hd
      omega
    have heq : s + (k - 1) * d = n := by omega
    have := hlast.2
    rw [heq] at this
    simp at this
  · have h0 := (h 0 (by omega)).2
    have h1 := (h 1 (by omega)).2
    simp only [zero_mul, add_zero, one_mul, decide_eq_false_iff_not, not_not] at h0 h1
    omega

theorem main : H1 → H2 → type_of% @OMA.S_opg_concavity_of_van_der_waerden_numbers.main := by
  intro h1 h2 k ℓ hℓ hℓk
  rcases (by omega : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ 4 ≤ ℓ) with rfl | rfl | rfl | h4
  · exact le_trans (w_succ_zero (k + 1)) (one_le_w_one k hℓk)
  · exact le_trans (w_one_le (k + 1) (by omega)) (lt_w_two k hℓk)
  · exact h1 k hℓk
  · exact h2 k ℓ h4 hℓk

end OMA.R_opg_concavity_of_van_der_waerden_numbers_R1
