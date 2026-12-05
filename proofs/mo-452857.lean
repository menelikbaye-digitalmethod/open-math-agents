import OMAStatements.S_mo_452857
import Mathlib

/-!
Proof of the conjecture of MathOverflow question 452857: n! s(n) = a(n) (OEIS A343685).

For 1 <= j <= wt(n), g(n, j) is n with its j lowest one-bits and everything below them removed:
g(2N+1, j+1) = g(N, j) and g(2N, j) = g(N, j) for N >= 1 (`g_odd`, `g_even`). Let
U(j, n) be the sum of b(g(N, j)) over the N < 2^n with at least j one-bits, so U(0, n) = s(n).
Splitting N < 2^(n+1) into even and odd numbers gives

  U(j+1, n+1) = U(j+1, n) + U(j, n)                                  (`U_succ`),

a Pascal recurrence, hence U(j+1, n+1) = Sum_{k+L=n} binomial(L, j) s(k) (`U_conv`). Summing
the recurrence of b over all N < 2^(n+1) gives

  s(n+1) = 2 s(n) + Sum_{j>=1} ((-1)^(j-1) / j) U(j, n+1)
         = 2 s(n) + Sum_{k+L=n} s(k) / (L + 1),

by Sum_i (-1)^i binomial(L, i) / (i + 1) = 1 / (L + 1) (`alt_sum`). Multiplying by (n+1)! turns
this into the recurrence of a, because (n+1)! / (L+1) = binomial(n+1, k) (n-k)! k! for k + L = n;
the claim follows by strong induction.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_mo_452857

open Finset

lemma wt_zero : wt 0 = 0 := by rw [wt]

lemma wt_even (N : ℕ) : wt (2 * N) = wt N := by
  cases N with
  | zero => rfl
  | succ N =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 from by ring, wt,
      show (2 * N + 1 + 1) / 2 = N + 1 from by omega,
      show (2 * N + 1 + 1) % 2 = 0 from by omega, Nat.add_zero]

lemma wt_odd (N : ℕ) : wt (2 * N + 1) = wt N + 1 := by
  rw [wt, show (2 * N + 1) / 2 = N from by omega, show (2 * N + 1) % 2 = 1 from by omega]

lemma f_even (N : ℕ) : f (2 * N) = N := by
  cases N with
  | zero => rw [Nat.mul_zero, f]
  | succ N =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 from by ring, f, if_pos (by omega)]
    omega

lemma f_odd (N : ℕ) : f (2 * N + 1) = f N := by
  rw [f, if_neg (by omega), show (2 * N + 1) / 2 = N from by omega]

/-- Removing `j + 1` low one-bits of `2N + 1` is removing `j` low one-bits of `N`. -/
lemma g_odd (N j : ℕ) : g (2 * N + 1) (j + 1) = g N j := by
  induction j with
  | zero =>
    show f (2 * N + 1 - 1) = N
    rw [Nat.add_sub_cancel, f_even]
  | succ j ih =>
    show f (g (2 * N + 1) (j + 1) - 1) = f (g N j - 1)
    rw [ih]

lemma g_even (N j : ℕ) (hN : 1 ≤ N) : g (2 * N) (j + 1) = g N (j + 1) := by
  induction j with
  | zero =>
    show f (2 * N - 1) = f (N - 1)
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [show 2 * (M + 1) - 1 = 2 * M + 1 from by omega, f_odd, Nat.add_sub_cancel]
  | succ j ih =>
    show f (g (2 * N) (j + 1) - 1) = f (g N (j + 1) - 1)
    rw [ih]

lemma wt_lt : ∀ n M : ℕ, M < 2 ^ n → wt M ≤ n := by
  intro n
  induction n with
  | zero =>
    intro M h
    have hM : M = 0 := by simpa using h
    rw [hM, wt_zero]
  | succ n ih =>
    intro M h
    rw [pow_succ] at h
    obtain ⟨N, rfl | rfl⟩ := Nat.even_or_odd' M
    · rw [wt_even]
      have := ih N (by omega)
      omega
    · rw [wt_odd]
      have := ih N (by omega)
      omega

lemma sum_range_two_mul (F : ℕ → ℚ) (K : ℕ) :
    ∑ M ∈ range (2 * K), F M = ∑ N ∈ range K, (F (2 * N) + F (2 * N + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 from by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- A sum over `1 ≤ j ≤ d` as a sum over `i < d`, with `j = i + 1`. -/
lemma sum_Icc_one (F : ℕ → ℚ) (d : ℕ) :
    ∑ j ∈ Icc 1 d, F j = ∑ i ∈ range d, F (i + 1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- `s(n)`, the sum of `b` over `0 ≤ k < 2^n`. -/
def S (b : ℕ → ℚ) (n : ℕ) : ℚ := ∑ k ∈ range (2 ^ n), b k

/-- The sum of `b (g N j)` over the `N < 2^n` with at least `j` one-bits. -/
def U (b : ℕ → ℚ) (j n : ℕ) : ℚ := ∑ N ∈ range (2 ^ n), if j ≤ wt N then b (g N j) else 0

lemma U_zero_left (b : ℕ → ℚ) (n : ℕ) : U b 0 n = S b n := by
  unfold U S
  apply sum_congr rfl
  intro N _
  rw [if_pos (Nat.zero_le _)]
  rfl

lemma U_succ (b : ℕ → ℚ) (j n : ℕ) : U b (j + 1) (n + 1) = U b (j + 1) n + U b j n := by
  unfold U
  rw [pow_succ, mul_comm, sum_range_two_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro N _
  rw [wt_even, wt_odd, g_odd]
  congr 1
  · by_cases h : j + 1 ≤ wt N
    · have hN : 1 ≤ N := by
        rcases Nat.eq_zero_or_pos N with rfl | h0
        · rw [wt_zero] at h; omega
        · exact h0
      rw [if_pos h, if_pos h, g_even N j hN]
    · rw [if_neg h, if_neg h]
  · by_cases h : j ≤ wt N
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]

/-- `U b (j+1) (n+1) = Sum_{k + L = n} binomial(L, j) s(k)`. -/
lemma U_conv (b : ℕ → ℚ) : ∀ n j : ℕ, U b (j + 1) (n + 1) =
    ∑ p ∈ antidiagonal n, (p.2.choose j : ℚ) * S b p.1 := by
  intro n
  induction n with
  | zero =>
    intro j
    rw [U_succ, Finset.Nat.antidiagonal_zero, sum_singleton]
    unfold U S
    simp only [pow_zero, range_one, sum_singleton, wt_zero]
    cases j with
    | zero => simp [g]
    | succ j => simp
  | succ n ih =>
    intro j
    rw [U_succ, Finset.Nat.sum_antidiagonal_succ']
    cases j with
    | zero =>
      rw [ih 0, U_zero_left]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
      ring
    | succ j =>
      rw [ih (j + 1), ih j, ← sum_add_distrib]
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, zero_add]
      apply sum_congr rfl
      intro p _
      rw [Nat.choose_succ_succ' p.2 j]
      push_cast
      ring

/-- `Sum_i (-1)^i binomial(L, i) / (i + 1) = 1 / (L + 1)`. -/
lemma alt_sum (L n : ℕ) (h : L ≤ n) :
    ∑ i ∈ range (n + 1), (-1 : ℚ) ^ i / ((i : ℚ) + 1) * (L.choose i : ℚ) =
      1 / ((L : ℚ) + 1) := by
  have hsub : range (L + 1) ⊆ range (n + 1) := range_mono (by omega)
  rw [← sum_subset hsub (by
    intro i _ hi
    rw [mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp)]
  have hL : ((L : ℚ) + 1) ≠ 0 := by positivity
  have hterm : ∀ i ∈ range (L + 1), (-1 : ℚ) ^ i / ((i : ℚ) + 1) * (L.choose i : ℚ) =
      (-1 : ℚ) ^ i * ((L + 1).choose (i + 1) : ℚ) / ((L : ℚ) + 1) := by
    intro i _
    have h1 : ((L + 1 : ℕ) : ℚ) * (L.choose i : ℚ) =
        ((L + 1).choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq L i
    push_cast at h1
    have hi : ((i : ℚ) + 1) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_eq_div_iff hi hL]
    linear_combination ((-1 : ℚ) ^ i) * h1
  rw [sum_congr rfl hterm, ← sum_div]
  have halt := Int.alternating_sum_range_choose (n := L + 1)
  rw [sum_range_succ', if_neg (Nat.succ_ne_zero L)] at halt
  have hq : (∑ i ∈ range (L + 1), (-1 : ℚ) ^ (i + 1) * ((L + 1).choose (i + 1) : ℚ)) +
      (-1 : ℚ) ^ 0 * ((L + 1).choose 0 : ℚ) = 0 := by exact_mod_cast halt
  have hneg : ∑ i ∈ range (L + 1), (-1 : ℚ) ^ (i + 1) * ((L + 1).choose (i + 1) : ℚ) =
      -∑ i ∈ range (L + 1), (-1 : ℚ) ^ i * ((L + 1).choose (i + 1) : ℚ) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]; ring
  rw [hneg] at hq
  have hone : ∑ i ∈ range (L + 1), (-1 : ℚ) ^ i * ((L + 1).choose (i + 1) : ℚ) = 1 := by
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hq
    linarith
  rw [hone]

lemma choose_fact (i m : ℕ) :
    ((i + m).choose i : ℚ) * (i.factorial : ℚ) * (m.factorial : ℚ) = ((i + m).factorial : ℚ) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial i m
  rw [← Nat.choose_symm_add] at h
  exact_mod_cast h

end OMA.S_mo_452857

open OMA.S_mo_452857 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_452857.main := by
  intro a b ha0 ha hb0 hb
  -- the recurrence for b, at every index and with the sum over `i = j - 1`
  have hball : ∀ M : ℕ, b M = b (M / 2) +
      ∑ i ∈ range (wt M), (-1 : ℚ) ^ i / ((i : ℚ) + 1) * b (g M (i + 1)) := by
    intro M
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · rw [wt_zero]; simp
    · rw [hb M hM, sum_Icc_one]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [Nat.add_sub_cancel]
      push_cast
      rfl
  -- the recurrence for the block sums
  have hstep : ∀ n : ℕ, S b (n + 1) =
      2 * S b n + ∑ p ∈ antidiagonal n, S b p.1 / ((p.2 : ℚ) + 1) := by
    intro n
    have h1 : S b (n + 1) = ∑ M ∈ range (2 ^ (n + 1)), (b (M / 2) +
        ∑ i ∈ range (n + 1), if i + 1 ≤ wt M then
          (-1 : ℚ) ^ i / ((i : ℚ) + 1) * b (g M (i + 1)) else 0) := by
      unfold S
      apply sum_congr rfl
      intro M hM
      rw [mem_range] at hM
      have hw := wt_lt (n + 1) M hM
      conv_lhs => rw [hball M]
      congr 1
      rw [← sum_subset (range_mono hw) (by
        intro i _ hi
        rw [mem_range] at hi
        rw [if_neg (by omega)])]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [if_pos (by omega)]
    have h2 : ∑ M ∈ range (2 ^ (n + 1)), b (M / 2) = 2 * S b n := by
      unfold S
      rw [pow_succ, mul_comm, sum_range_two_mul, mul_sum]
      apply sum_congr rfl
      intro N _
      rw [show 2 * N / 2 = N from by omega, show (2 * N + 1) / 2 = N from by omega]
      ring
    have h3 : ∀ i ∈ range (n + 1), ∑ M ∈ range (2 ^ (n + 1)), (if i + 1 ≤ wt M then
        (-1 : ℚ) ^ i / ((i : ℚ) + 1) * b (g M (i + 1)) else 0) =
        (-1 : ℚ) ^ i / ((i : ℚ) + 1) * ∑ p ∈ antidiagonal n, (p.2.choose i : ℚ) * S b p.1 := by
      intro i _
      rw [← U_conv b n i]
      unfold U
      rw [mul_sum]
      apply sum_congr rfl
      intro M _
      split_ifs <;> simp
    rw [h1, sum_add_distrib, sum_comm, h2, sum_congr rfl h3]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    have hp2 : p.2 ≤ n := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      omega
    rw [div_eq_mul_one_div, ← alt_sum p.2 n hp2, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  -- strong induction
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha0, hb0]
    · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
      show ((N + 1).factorial : ℚ) * S b (N + 1) = (a (N + 1) : ℚ)
      have ihN : (N.factorial : ℚ) * S b N = (a N : ℚ) := ih N (by omega)
      have hsum : ∑ j ∈ range (N + 1), ((N + 1).choose j : ℚ) *
          ((N + 1 - j - 1).factorial : ℚ) * (a j : ℚ) =
          ((N + 1).factorial : ℚ) * ∑ p ∈ antidiagonal N, S b p.1 / ((p.2 : ℚ) + 1) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
        apply sum_congr rfl
        intro k hk
        rw [mem_range] at hk
        have ihk : (k.factorial : ℚ) * S b k = (a k : ℚ) := ih k (by omega)
        rw [← ihk]
        obtain ⟨L, rfl⟩ : ∃ L, N = k + L := ⟨N - k, by omega⟩
        have hcf := choose_fact k (L + 1)
        rw [Nat.factorial_succ L] at hcf
        push_cast at hcf
        have hL : ((L : ℚ) + 1) ≠ 0 := by positivity
        rw [show k + L + 1 - k - 1 = L from by omega, show k + L - k = L from by omega,
          show k + L + 1 = k + (L + 1) from by omega, ← mul_div_assoc, eq_div_iff hL]
        linear_combination (S b k) * hcf
      have hcast : (a (N + 1) : ℚ) = 2 * ((N + 1 : ℕ) : ℚ) * (a N : ℚ) +
          ∑ j ∈ range (N + 1), ((N + 1).choose j : ℚ) *
            ((N + 1 - j - 1).factorial : ℚ) * (a j : ℚ) := by
        have h := ha (N + 1) (by omega)
        rw [Nat.add_sub_cancel] at h
        exact_mod_cast h
      rw [hstep N, hcast, hsum, ← ihN, Nat.factorial_succ]
      push_cast
      ring
