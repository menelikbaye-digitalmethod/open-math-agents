import OMAStatements.S_arxiv_1810_01210

/-!
# Grytczuk's (k+2)-conjecture on k-Thue sequences: prefix-monotone, small-n, and k = 1 / k ≥ 2 split

Proves:
1. Prefix monotonicity `IsKThue_mono` (`n' ≤ n → IsKThue k n x → IsKThue k n' x`),
2. Unconditional `n ≤ k + 2` for all `k ≥ 1` via the distinct-prefix map `i ↦ i % (k + 2)`,
3. Explicit `k = 1` square-free word of length `16` (`0120210121020120`),

and reduces the remaining `k + 2 < n` cases to `H1` (`k = 1`, `16 < n`) and `H2` (`2 ≤ k`, `k + 2 < n`).
-/

namespace OMA.R_arxiv_1810_01210_R1

open OMA.S_arxiv_1810_01210

private lemma isKThue_mono {m k n n' : ℕ} {x : ℕ → Fin m}
    (hle : n' ≤ n) (hx : IsKThue k n x) : IsKThue k n' x := by
  intro d hd i hi t ht hbound
  have hi' : i ∈ Finset.range n := Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hle)
  have ht' : t ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc] at ht ⊢
    exact ⟨ht.1, le_trans ht.2 hle⟩
  exact hx d hd i hi' t ht' (lt_of_lt_of_le hbound hle)

private lemma isKThue_of_le {k n : ℕ} (hle : n ≤ k + 2) :
    IsKThue k n (fun i => ⟨i % (k + 2), Nat.mod_lt _ (by omega)⟩) := by
  intro d hd i hi t ht hbound heq
  rw [Finset.mem_Icc] at hd ht
  have hi_lt : i < n := Finset.mem_range.mp hi
  have h0 : (0 : ℕ) ∈ Finset.range t := Finset.mem_range.mpr (by omega)
  have hval := congrArg Fin.val (heq 0 h0)
  simp only [zero_mul, add_zero, zero_add] at hval
  have hlt1 : i < k + 2 := lt_of_lt_of_le hi_lt hle
  have hlt2 : i + t * d < k + 2 := by
    have ht1 : t ≤ 2 * t - 1 := by omega
    have hmul : t * d ≤ (2 * t - 1) * d := Nat.mul_le_mul_right d ht1
    exact lt_of_le_of_lt (Nat.add_le_add_left hmul i) (lt_of_lt_of_le hbound hle)
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  have hpos : 0 < t * d := Nat.mul_pos ht.1 hd.1
  omega

private def thue16 : ℕ → Fin 3 := fun i =>
  #[0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0].getD i 0

private lemma thue16_is1Thue : IsKThue 1 16 thue16 := by
  have hdec : ∀ i ∈ Finset.range 16, ∀ t ∈ Finset.Icc 1 16,
      i + (2 * t - 1) < 16 → ¬ ∀ j ∈ Finset.range t, thue16 (i + j) = thue16 (i + (j + t)) := by
    decide
  intro d hd i hi t ht hbound heq
  rw [Finset.mem_Icc] at hd
  have hd1 : d = 1 := by omega
  subst hd1
  simp only [mul_one] at hbound heq
  exact hdec i hi t ht hbound heq

def H1 : Prop :=
  ∀ n : ℕ, 16 < n → ∃ x : ℕ → Fin 3, IsKThue 1 n x

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, k + 2 < n → ∃ x : ℕ → Fin (k + 2), IsKThue k n x

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1810_01210.main := by
  intro h1 h2 k hk n
  by_cases hle : n ≤ k + 2
  · exact ⟨_, isKThue_of_le hle⟩
  push Not at hle
  rcases eq_or_lt_of_le hk with rfl | hk2
  · by_cases hn16 : n ≤ 16
    · exact ⟨thue16, isKThue_mono hn16 thue16_is1Thue⟩
    · push Not at hn16
      exact h1 n hn16
  · exact h2 k hk2 n hle

end OMA.R_arxiv_1810_01210_R1
