import OMAStatements.S_erdos_222

-- Reduction erdos-222.R1 of Erdős Problem 222
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 222: the first bound follows from the second, the third from an elementary lemma

The statement is a conjunction of three recorded bounds on the gaps `gap k = a (k + 1) - a k`
between consecutive sums of two squares.

* `H1` is the second conjunct, word for word: for every `ε > 0`,
  `(0.868 - ε) * log (a k) ≤ gap k` for infinitely many `k` (the bound the statement file
  attributes to [DEKKM22]). This is the deep part.
* `H2` is the elementary fact behind the third conjunct (the bound the statement file attributes
  to Bambah and Chowla), with no enumeration and no `O`: there is `C` such that for every
  `n ≥ 1` some sum of two squares lies in `(n, n + C n^(1/4)]`. (Take `x = ⌊√n⌋` and `y` least
  with `x² + y² > n`.)

The reduction proves the rest. The first conjunct (a gap of size
`c log a_k / √(log log a_k)` infinitely often) is weaker than `H1`: once `k ≥ 21` we have
`a k ≥ 21 > e³`, so `√(log log a_k) ≥ 1`, and `c = 1/2` works with `ε = 0.368`. The third
conjunct follows from `H2` because `a (k + 1)` is the least sum of two squares above `a k`,
which is read off `Nat.nth` through `Nat.count`.
-/

namespace OMA.R_erdos_222_R1

open OMA.S_erdos_222 Filter Asymptotics

/-- Gaps of size `(0.868 - ε) log a_k` occur infinitely often (second conjunct of the target). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in atTop, (0.868 - ε) * Real.log (a k) ≤ (gap k : ℝ)

/-- Every interval `(n, n + C n^(1/4)]` with `n ≥ 1` contains a sum of two squares. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ x y : ℕ, n < x ^ 2 + y ^ 2 ∧
    ((x ^ 2 + y ^ 2 : ℕ) : ℝ) ≤ n + C * (n : ℝ) ^ ((1 : ℝ) / 4)

/-- There are infinitely many sums of two squares (every square is one). -/
lemma infinite_setOf : (setOf IsSumTwoSquares).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => n ^ 2) ?_ ?_
  · intro m n h
    exact Nat.pow_left_injective (by norm_num) h
  · intro n
    exact ⟨n, 0, by simp⟩

lemma a_strictMono : StrictMono a := Nat.nth_strictMono infinite_setOf

lemma le_a (k : ℕ) : k ≤ a k := a_strictMono.le_apply

/-- `a (k + 1)` is the least sum of two squares above `a k`. -/
lemma a_succ_le {k m : ℕ} (hm : IsSumTwoSquares m) (h : a k < m) : a (k + 1) ≤ m := by
  classical
  have hm' : Nat.nth IsSumTwoSquares (Nat.count IsSumTwoSquares m) = m := Nat.nth_count hm
  have hk : k < Nat.count IsSumTwoSquares m := by
    by_contra hcon
    push_neg at hcon
    have h' := a_strictMono.monotone hcon
    unfold a at h' h
    rw [hm'] at h'
    omega
  have h' := a_strictMono.monotone (Nat.succ_le_of_lt hk)
  unfold a at h' ⊢
  rw [hm'] at h'
  exact h'

theorem main : H1 → H2 → type_of% @OMA.S_erdos_222.main := by
  intro h1 h2
  refine ⟨⟨1 / 2, by norm_num, ?_⟩, h1, ?_⟩
  · have hf := h1 0.368 (by norm_num)
    have hev : ∀ᶠ k : ℕ in atTop, 21 ≤ k := eventually_ge_atTop 21
    refine (hf.and_eventually hev).mono ?_
    rintro k ⟨hk1, hk2⟩
    have hak : (21 : ℝ) ≤ a k := by exact_mod_cast le_trans hk2 (le_a k)
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he3 : Real.exp 3 ≤ 21 := by
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h3]
      calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 3
        _ ≤ 21 := by norm_num
    have hL : 3 ≤ Real.log (a k) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith
    have hLL : 1 ≤ Real.log (Real.log (a k)) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith
    have hs : 1 ≤ Real.sqrt (Real.log (Real.log (a k))) := by
      rw [Real.one_le_sqrt]
      exact hLL
    have hdiv : 1 / 2 * Real.log (a k) / Real.sqrt (Real.log (Real.log (a k))) ≤
        1 / 2 * Real.log (a k) :=
      div_le_self (by linarith) hs
    have heq : (0.868 - 0.368) * Real.log (a k) = 1 / 2 * Real.log (a k) := by norm_num
    linarith
  · obtain ⟨C, hC⟩ := h2
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hak : 1 ≤ a k := le_trans hk (le_a k)
    obtain ⟨x, y, hlt, hle⟩ := hC (a k) hak
    have hsucc : a (k + 1) ≤ x ^ 2 + y ^ 2 := a_succ_le ⟨x, y, rfl⟩ hlt
    have hmono : a k ≤ a (k + 1) := a_strictMono.monotone (Nat.le_succ k)
    have hgap : (gap k : ℝ) = (a (k + 1) : ℝ) - a k := by
      unfold gap
      rw [Nat.cast_sub hmono]
    have h3 : (a (k + 1) : ℝ) ≤ ((x ^ 2 + y ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsucc
    have hpos : 0 ≤ (a k : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos, hgap]
    linarith

end OMA.R_erdos_222_R1
