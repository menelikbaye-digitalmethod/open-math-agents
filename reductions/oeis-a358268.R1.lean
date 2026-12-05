import OMAStatements.S_oeis_a358268

/-!
# Binary weight invariants and small-base elimination for A358268

Reduces `OMA.S_oeis_a358268.main` (`Filter.Tendsto a Filter.atTop Filter.atTop`) by:
1. Proving `binWeight (2 * m) = binWeight m`, `binWeight (2 ^ e) = 1`, and
   `binWeight m ≤ (Nat.digits 2 m).length`.
2. Unconditionally eliminating `k = 2 ^ e` for all `n ≥ 2` and `k = 3` (hence `k = 1, 2, 3`)
   for all `n ≥ 3` via `3 ^ n < 2 ^ (2 * n - 1)`.
3. Reducing `Filter.Tendsto a Filter.atTop Filter.atTop` to `H1` (nonemptiness of
   `{k | 0 < k ∧ binWeight (k ^ n) = n * binWeight k}` for `n ≥ 3`) and `H2`
   (asymptotic elimination of `4 ≤ k < B`).
-/

namespace OMA.R_oeis_a358268_R1

open OMA.S_oeis_a358268

private lemma binWeight_zero : binWeight 0 = 0 := by
  simp [binWeight]

private lemma binWeight_one : binWeight 1 = 1 := by
  simp [binWeight]

private lemma binWeight_two_mul (m : ℕ) : binWeight (2 * m) = binWeight m := by
  by_cases hm : m = 0
  · subst hm; simp [binWeight_zero]
  · have hpos : 0 < 2 * m := by omega
    rw [binWeight, Nat.digits_def' (by decide) hpos]
    have hmod : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    simp [binWeight, hmod, hdiv]

private lemma binWeight_pow_two (e : ℕ) : binWeight (2 ^ e) = 1 := by
  induction e with
  | zero => simpa using binWeight_one
  | succ e ih =>
    rw [pow_succ', binWeight_two_mul, ih]

private lemma pow_two_not_mem {n e : ℕ} (hn : 2 ≤ n) :
    binWeight ((2 ^ e) ^ n) ≠ n * binWeight (2 ^ e) := by
  rw [← pow_mul, binWeight_pow_two, binWeight_pow_two]
  omega

private lemma list_sum_le_length (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 1) :
    l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd : d ≤ 1 := hl d (by simp)
    have hl' : ∀ x ∈ l, x ≤ 1 := fun x hx => hl x (by simp [hx])
    have := ih hl'
    simp only [List.sum_cons, List.length_cons]
    omega

private lemma binWeight_le_digits_length (m : ℕ) :
    binWeight m ≤ (Nat.digits 2 m).length := by
  rw [binWeight]
  apply list_sum_le_length
  intro d hd
  have := Nat.digits_lt_base (by decide) hd
  omega

private lemma digits_length_le_of_lt_pow {m L : ℕ} (hm : m < 2 ^ L) :
    (Nat.digits 2 m).length ≤ L := by
  by_contra hlt
  push Not at hlt
  have hpos : (Nat.digits 2 m).length ≠ 0 := by omega
  have hne : m ≠ 0 := by
    intro hm0
    subst hm0
    simp at hpos
  have h1 := Nat.base_pow_length_digits_le 2 m (by decide) hne
  have h2 : 2 ^ (L + 1) ≤ 2 ^ (Nat.digits 2 m).length := Nat.pow_le_pow_right (by decide) hlt
  rw [pow_succ'] at h2
  omega

private lemma three_pow_lt_two_pow (n : ℕ) (hn : 3 ≤ n) :
    3 ^ n < 2 ^ (2 * n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn2 : n = 2
    · subst hn2; norm_num
    · have hn3 : 3 ≤ n := by omega
      have ih' := ih hn3
      have hp : 0 < 2 ^ (2 * n - 1) := by positivity
      calc 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ', mul_comm]
        _ < 3 * 2 ^ (2 * n - 1) := by linarith
        _ < 4 * 2 ^ (2 * n - 1) := by linarith
        _ = 2 ^ ((2 * n - 1) + 2) := by rw [pow_add]; ring
        _ = 2 ^ (2 * (n + 1) - 1) := by congr 1; omega

private lemma three_not_mem {n : ℕ} (hn : 3 ≤ n) :
    binWeight (3 ^ n) ≠ n * binWeight 3 := by
  have hb3 : binWeight 3 = 2 := by decide
  rw [hb3]
  have hlt : 3 ^ n < 2 ^ (2 * n - 1) := three_pow_lt_two_pow n hn
  have hlen : (Nat.digits 2 (3 ^ n)).length ≤ 2 * n - 1 := digits_length_le_of_lt_pow hlt
  have hle : binWeight (3 ^ n) ≤ (Nat.digits 2 (3 ^ n)).length := binWeight_le_digits_length (3 ^ n)
  omega

/-- Nonemptiness of the valid `k` set for `3 ≤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 0 < k ∧ binWeight (k ^ n) = n * binWeight k

/-- Asymptotic elimination of small bases `4 ≤ k < B`. -/
def H2 : Prop :=
  ∀ B : ℕ, 4 ≤ B → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 4 ≤ k → k < B →
    binWeight (k ^ n) ≠ n * binWeight k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358268.main := by
  intro h1 h2
  rw [Filter.tendsto_atTop_atTop]
  intro B
  rcases h2 (max B 4) (le_max_right B 4) with ⟨N, hN⟩
  refine ⟨max N 3, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right N 3) hn
  have hnN : N ≤ n := le_trans (le_max_left N 3) hn
  have hne : {k : ℕ | 0 < k ∧ binWeight (k ^ n) = n * binWeight k}.Nonempty := h1 n hn3
  apply le_csInf hne
  intro k hk
  rcases hk with ⟨hk_pos, hk_eq⟩
  by_contra hlt
  push Not at hlt
  have hk_lt_max : k < max B 4 := lt_of_lt_of_le hlt (le_max_left B 4)
  by_cases hk1 : k = 1
  · subst hk1
    have hpow := pow_two_not_mem (e := 0) (by omega : 2 ≤ n)
    simpa using hpow hk_eq
  · by_cases hk2 : k = 2
    · subst hk2
      have hpow := pow_two_not_mem (e := 1) (by omega : 2 ≤ n)
      simpa using hpow hk_eq
    · by_cases hk3 : k = 3
      · subst hk3
        exact three_not_mem hn3 hk_eq
      · have hk4 : 4 ≤ k := by omega
        exact hN n hnN k hk4 hk_lt_max hk_eq

end OMA.R_oeis_a358268_R1
