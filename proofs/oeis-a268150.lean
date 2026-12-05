import OMAStatements.S_oeis_a268150

namespace OMA.P_oeis_a268150

open Finset

private def c (n k : ℕ) : ℚ := ((2 * n).choose (n + k) : ℚ)

private lemma c_above (n : ℕ) : c n (n + 1) = 0 := by
  simp only [c, Nat.choose_eq_zero_of_lt (by omega : 2 * n < n + (n + 1)), Nat.cast_zero]

private lemma c_step (n k : ℕ) :
    ((n : ℚ) + k + 1) * c n (k + 1) = ((n : ℚ) - k) * c n k := by
  simp only [c]
  by_cases hk : n + k < 2 * n
  · have hnat := Nat.choose_succ_right_eq (2 * n) (n + k)
    have h1 : (2 * n - (n + k) : ℕ) = n - k := by omega
    rw [h1] at hnat
    have hq := congrArg (Nat.cast (R := ℚ)) hnat
    push_cast at hq
    have hle : k ≤ n := by omega
    rw [Nat.cast_sub hle] at hq
    linear_combination hq
  · have hle : n ≤ k := by omega
    have hzero1 : (2 * n).choose (n + (k + 1)) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero1, Nat.cast_zero, mul_zero]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · ring
    · have hzero2 : (2 * n).choose (n + k) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero2, Nat.cast_zero, mul_zero]

private lemma sum_symm_center (n : ℕ) (F : ℕ → ℚ)
    (hsym : ∀ i, i ≤ 2 * n → F (2 * n - i) = F i) :
    ∑ i ∈ range (2 * n + 1), F i = F n + 2 * ∑ k ∈ range n, F (n + 1 + k) := by
  have hsplit : 2 * n + 1 = n + 1 + n := by omega
  rw [hsplit, sum_range_add, sum_range_succ]
  have href : ∑ i ∈ range n, F i = ∑ k ∈ range n, F (n + 1 + k) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hklt : k < n := mem_range.mp hk
    have hle : n - 1 - k ≤ 2 * n := by omega
    have hsub : 2 * n - (n - 1 - k) = n + 1 + k := by omega
    rw [← hsym (n - 1 - k) hle, hsub]
  rw [href]
  ring

private lemma sum_sq_symm (M : ℕ → ℕ → ℚ)
    (hsym : ∀ k l, M k l = M l k) (hdiag : ∀ k, M k k = 0) :
    ∀ n : ℕ, ∑ k ∈ range n, ∑ l ∈ range n, M k l = 2 * ∑ k ∈ range n, ∑ l ∈ range k, M k l
  | 0 => by simp
  | n + 1 => by
    have ih := sum_sq_symm M hsym hdiag n
    have hinner : ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1), M k l =
        (∑ k ∈ range n, ∑ l ∈ range n, M k l) + (∑ k ∈ range n, M k n) +
        (∑ l ∈ range n, M n l) + M n n := by
      rw [sum_range_succ]
      simp only [sum_range_succ, sum_add_distrib]
      ring
    have hflip : ∑ l ∈ range n, M n l = ∑ k ∈ range n, M k n :=
      sum_congr rfl fun k _ => hsym n k
    rw [hinner, ih, hdiag n, ← hflip, sum_range_succ]
    ring

private lemma a_eq_double_sum (n : ℕ) :
    OMA.S_oeis_a268150.a n =
      4 * ∑ k ∈ range n, c n (k + 1) *
        (c n 0 * ((k : ℚ) + 1) ^ 6 +
          2 * ∑ l ∈ range (k + 1), c n (l + 1) * (((k : ℚ) + 1) ^ 2 - ((l : ℚ) + 1) ^ 2) ^ 3) := by
  let F : ℕ → ℕ → ℚ := fun i j =>
    ((2 * n).choose i : ℚ) * ((2 * n).choose j : ℚ) *
      |((i : ℚ) - n) ^ 2 - ((j : ℚ) - n) ^ 2| ^ 3
  change ∑ i ∈ range (2 * n + 1), ∑ j ∈ range (2 * n + 1), F i j = _
  have hFsym : ∀ i j, F i j = F j i := fun i j => by
    simp only [F, abs_sub_comm]
    ring
  have hFdiag : ∀ i, F i i = 0 := fun i => by simp [F]
  have hFref : ∀ i j, i ≤ 2 * n → F (2 * n - i) j = F i j := fun i j hi => by
    simp only [F]
    rw [Nat.choose_symm hi, Nat.cast_sub hi]
    have hsq : ((2 * (n : ℚ) - i) - n) ^ 2 = ((i : ℚ) - n) ^ 2 := by ring
    push_cast
    rw [hsq]
  have hFref2 : ∀ i j, j ≤ 2 * n → F i (2 * n - j) = F i j := fun i j hj => by
    rw [hFsym i (2 * n - j), hFref j i hj, hFsym j i]
  have step1 : ∑ i ∈ range (2 * n + 1), ∑ j ∈ range (2 * n + 1), F i j =
      (∑ j ∈ range (2 * n + 1), F n j) +
        2 * ∑ k ∈ range n, ∑ j ∈ range (2 * n + 1), F (n + 1 + k) j := by
    refine sum_symm_center n (fun i => ∑ j ∈ range (2 * n + 1), F i j) fun i hi => ?_
    exact sum_congr rfl fun j _ => hFref i j hi
  have step2 : ∀ i, ∑ j ∈ range (2 * n + 1), F i j =
      F i n + 2 * ∑ l ∈ range n, F i (n + 1 + l) := fun i =>
    sum_symm_center n (fun j => F i j) fun j hj => hFref2 i j hj
  rw [step1, step2 n]
  have hinner2 : ∑ k ∈ range n, ∑ j ∈ range (2 * n + 1), F (n + 1 + k) j =
      ∑ k ∈ range n, (F (n + 1 + k) n + 2 * ∑ l ∈ range n, F (n + 1 + k) (n + 1 + l)) :=
    sum_congr rfl fun k _ => step2 (n + 1 + k)
  rw [hinner2, hFdiag n]
  let M : ℕ → ℕ → ℚ := fun k l => F (n + 1 + k) (n + 1 + l)
  have hMsym : ∀ k l, M k l = M l k := fun k l => hFsym _ _
  have hMdiag : ∀ k, M k k = 0 := fun k => hFdiag _
  have hsqsum : ∑ k ∈ range n, ∑ l ∈ range n, M k l =
      2 * ∑ k ∈ range n, ∑ l ∈ range k, M k l := sum_sq_symm M hMsym hMdiag n
  have hcross : ∑ l ∈ range n, F n (n + 1 + l) = ∑ k ∈ range n, F (n + 1 + k) n :=
    sum_congr rfl fun k _ => hFsym n (n + 1 + k)
  have hMsub : ∑ k ∈ range n, ∑ l ∈ range n, F (n + 1 + k) (n + 1 + l) =
      2 * ∑ k ∈ range n, ∑ l ∈ range k, F (n + 1 + k) (n + 1 + l) := hsqsum
  simp only [sum_add_distrib, ← mul_sum]
  rw [hcross, hMsub]
  have hF0 : ∀ k, F (n + 1 + k) n = c n (k + 1) * (c n 0 * ((k : ℚ) + 1) ^ 6) := fun k => by
    simp only [F, c, add_zero]
    have hsub1 : (((n + 1 + k : ℕ) : ℚ) - n) = (k : ℚ) + 1 := by push_cast; ring
    have hsub2 : ((n : ℚ) - n) = 0 := sub_self _
    rw [hsub1, hsub2, zero_pow two_ne_zero, sub_zero, abs_of_nonneg (sq_nonneg _)]
    have hadd : n + 1 + k = n + (k + 1) := by omega
    rw [hadd]
    ring
  have hFkl : ∀ k l, l < k →
      F (n + 1 + k) (n + 1 + l) =
        c n (k + 1) * (c n (l + 1) * (((k : ℚ) + 1) ^ 2 - ((l : ℚ) + 1) ^ 2) ^ 3) :=
    fun k l hlk => by
    simp only [F, c]
    have h1 : (((n + 1 + k : ℕ) : ℚ) - n) = (k : ℚ) + 1 := by push_cast; ring
    have h2 : (((n + 1 + l : ℕ) : ℚ) - n) = (l : ℚ) + 1 := by push_cast; ring
    rw [h1, h2]
    have hnonneg : 0 ≤ ((k : ℚ) + 1) ^ 2 - ((l : ℚ) + 1) ^ 2 := by
      have hle : (l : ℚ) + 1 ≤ (k : ℚ) + 1 := by
        exact_mod_cast Nat.succ_le_succ hlk.le
      nlinarith
    rw [abs_of_nonneg hnonneg]
    have ha1 : n + 1 + k = n + (k + 1) := by omega
    have ha2 : n + 1 + l = n + (l + 1) := by omega
    rw [ha1, ha2]
    ring
  have hterm1 : ∑ k ∈ range n, F (n + 1 + k) n =
      ∑ k ∈ range n, c n (k + 1) * (c n 0 * ((k : ℚ) + 1) ^ 6) :=
    sum_congr rfl fun k _ => hF0 k
  have hterm2 : ∑ k ∈ range n, ∑ l ∈ range k, F (n + 1 + k) (n + 1 + l) =
      ∑ k ∈ range n, c n (k + 1) *
        ∑ l ∈ range (k + 1), c n (l + 1) * (((k : ℚ) + 1) ^ 2 - ((l : ℚ) + 1) ^ 2) ^ 3 := by
    refine sum_congr rfl fun k _ => ?_
    rw [sum_range_succ, sub_self, zero_pow (by norm_num), mul_zero, add_zero, mul_sum]
    exact sum_congr rfl fun l hl => hFkl k l (mem_range.mp hl)
  rw [hterm1, hterm2]
  set A := ∑ k ∈ range n, c n (k + 1) * (c n 0 * ((k : ℚ) + 1) ^ 6)
  set B := ∑ k ∈ range n, c n (k + 1) *
    ∑ l ∈ range (k + 1), c n (l + 1) * (((k : ℚ) + 1) ^ 2 - ((l : ℚ) + 1) ^ 2) ^ 3
  have h1 : 0 + 2 * A + 2 * (A + 2 * (2 * B)) = 4 * (A + 2 * B) := by ring
  rw [h1]
  congr 1
  dsimp only [A, B]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

private def S0 (n k : ℕ) : ℚ := c n 0 + 2 * ∑ l ∈ range k, c n (l + 1)
private def S2 (n k : ℕ) : ℚ := 2 * ∑ l ∈ range k, ((l : ℚ) + 1) ^ 2 * c n (l + 1)
private def S4 (n k : ℕ) : ℚ := 2 * ∑ l ∈ range k, ((l : ℚ) + 1) ^ 4 * c n (l + 1)
private def S6 (n k : ℕ) : ℚ := 2 * ∑ l ∈ range k, ((l : ℚ) + 1) ^ 6 * c n (l + 1)

private def c2 (n : ℚ) : ℚ := (1 / 2 : ℚ) * n
private def c4 (n : ℚ) : ℚ := -(1 / 4 : ℚ) * n + (3 / 4 : ℚ) * n ^ 2
private def c6 (n : ℚ) : ℚ := (1 / 2 : ℚ) * n - (15 / 8 : ℚ) * n ^ 2 + (15 / 8 : ℚ) * n ^ 3

private def E2 (k : ℚ) : ℚ := -(1 / 2 : ℚ) - k
private def E4 (n k : ℚ) : ℚ :=
  (1 / 4 : ℚ) - (3 / 4 : ℚ) * n - (3 / 2 : ℚ) * n * k - (3 / 2 : ℚ) * k ^ 2 - k ^ 3
private def E6 (n k : ℚ) : ℚ :=
  -(1 / 2 : ℚ) + (15 / 8 : ℚ) * n - (15 / 8 : ℚ) * n ^ 2
    + (5 / 2 : ℚ) * n * k - (15 / 4 : ℚ) * n ^ 2 * k
    + (5 / 2 : ℚ) * k ^ 2 - (15 / 4 : ℚ) * n * k ^ 2
    - (5 / 2 : ℚ) * n * k ^ 3 - (5 / 2 : ℚ) * k ^ 4 - k ^ 5

private lemma S2_eq (n : ℕ) : ∀ k : ℕ,
    S2 n k = c2 n * S0 n k + ((n : ℚ) - k) * E2 k * c n k
  | 0 => by simp [S2, S0, c2, E2]; ring
  | k + 1 => by
    have ih := S2_eq n k
    simp only [S2, S0, sum_range_succ, mul_add] at ih ⊢
    have hs := c_step n k
    have hce : ((n : ℚ) - k) * E2 k * c n k = E2 k * (((n : ℚ) + k + 1) * c n (k + 1)) := by
      rw [mul_right_comm, ← hs]; ring
    rw [ih, hce]
    simp only [c2, E2]
    push_cast
    ring

private lemma S4_eq (n : ℕ) : ∀ k : ℕ,
    S4 n k = c4 n * S0 n k + ((n : ℚ) - k) * E4 n k * c n k
  | 0 => by simp [S4, S0, c4, E4]; ring
  | k + 1 => by
    have ih := S4_eq n k
    simp only [S4, S0, sum_range_succ, mul_add] at ih ⊢
    have hs := c_step n k
    have hce : ((n : ℚ) - k) * E4 n k * c n k = E4 n k * (((n : ℚ) + k + 1) * c n (k + 1)) := by
      rw [mul_right_comm, ← hs]; ring
    rw [ih, hce]
    simp only [c4, E4]
    push_cast
    ring

private lemma S6_eq (n : ℕ) : ∀ k : ℕ,
    S6 n k = c6 n * S0 n k + ((n : ℚ) - k) * E6 n k * c n k
  | 0 => by simp [S6, S0, c6, E6]; ring
  | k + 1 => by
    have ih := S6_eq n k
    simp only [S6, S0, sum_range_succ, mul_add] at ih ⊢
    have hs := c_step n k
    have hce : ((n : ℚ) - k) * E6 n k * c n k = E6 n k * (((n : ℚ) + k + 1) * c n (k + 1)) := by
      rw [mul_right_comm, ← hs]; ring
    rw [ih, hce]
    simp only [c6, E6]
    push_cast
    ring

private def H (n k : ℚ) : ℚ :=
  -(1 / 4 : ℚ) + (15 / 16 : ℚ) * n - (15 / 16 : ℚ) * n ^ 2
    - (13 / 8 : ℚ) * n * k + (15 / 8 : ℚ) * n ^ 2 * k
    + (5 / 4 : ℚ) * k ^ 2 - (3 / 4 : ℚ) * n * k ^ 2
    + (1 / 2 : ℚ) * n * k ^ 3 - (5 / 4 : ℚ) * k ^ 4 + (1 / 2 : ℚ) * k ^ 5

private def G (n k : ℚ) : ℚ :=
  (4 - 23 * n + 85 * n ^ 2 - 126 * n ^ 3 + 64 * n ^ 4
    + (-34 * n + 40 * n ^ 2 - 8 * n ^ 3) * k
    + (26 * n - 24 * n ^ 2 + 8 * n ^ 3) * k ^ 2
    + (16 * n - 32 * n ^ 2) * k ^ 3
    + (-8 * n + 16 * n ^ 2) * k ^ 4) / (16 * n * (2 * n - 1))

private lemma sum_by_parts (n : ℕ) (U : ℕ → ℚ) : ∀ m : ℕ,
    ∑ k ∈ range m, (U (k + 1) - U (k + 2)) * S0 n (k + 1) =
      U 1 * c n 0 - U (m + 1) * S0 n m + 2 * ∑ k ∈ range m, U (k + 1) * c n (k + 1)
  | 0 => by simp [S0]
  | m + 1 => by
    have ih := sum_by_parts n U m
    rw [sum_range_succ, ih, sum_range_succ]
    have hS0 : S0 n (m + 1) = S0 n m + 2 * c n (m + 1) := by
      simp only [S0, sum_range_succ, mul_add]
      ring
    rw [hS0]
    ring

private lemma sum_telescope (V : ℕ → ℚ) : ∀ m : ℕ,
    ∑ k ∈ range m, (V (k + 1) - V (k + 2)) = V 1 - V (m + 1)
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, sum_telescope V m]
    ring

private lemma closed_form_pos (n : ℕ) (hn : 1 ≤ n) :
    (2 * (n : ℚ) - 1) * OMA.S_oeis_a268150.a n =
      c n 0 ^ 2 * (2 * (n : ℚ) ^ 3 * (8 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5)) := by
  rw [a_eq_double_sum]
  have hinner : ∀ k : ℕ,
      c n 0 * ((k : ℚ) + 1) ^ 6 +
        2 * ∑ l ∈ range (k + 1), c n (l + 1) * (((k : ℚ) + 1) ^ 2 - ((l : ℚ) + 1) ^ 2) ^ 3 =
      ((k : ℚ) + 1) ^ 6 * S0 n (k + 1)
        - 3 * ((k : ℚ) + 1) ^ 4 * S2 n (k + 1)
        + 3 * ((k : ℚ) + 1) ^ 2 * S4 n (k + 1)
        - S6 n (k + 1) := by
    intro k
    have hsum : ∑ l ∈ range (k + 1), c n (l + 1) * (((k : ℚ) + 1) ^ 2 - ((l : ℚ) + 1) ^ 2) ^ 3 =
        ((k : ℚ) + 1) ^ 6 * (∑ l ∈ range (k + 1), c n (l + 1))
        - 3 * ((k : ℚ) + 1) ^ 4 * (∑ l ∈ range (k + 1), ((l : ℚ) + 1) ^ 2 * c n (l + 1))
        + 3 * ((k : ℚ) + 1) ^ 2 * (∑ l ∈ range (k + 1), ((l : ℚ) + 1) ^ 4 * c n (l + 1))
        - (∑ l ∈ range (k + 1), ((l : ℚ) + 1) ^ 6 * c n (l + 1)) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => by ring
    simp only [S0, S2, S4, S6]
    rw [hsum]
    ring
  simp_rw [hinner, S2_eq, S4_eq, S6_eq]
  let U : ℕ → ℚ := fun m => ((n : ℚ) + m) * H n m * c n m
  have hU_step : ∀ k : ℕ,
      c n (k + 1) *
        ((((k : ℚ) + 1) ^ 6 * S0 n (k + 1)
          - 3 * ((k : ℚ) + 1) ^ 4 * (c2 n * S0 n (k + 1) + ((n : ℚ) - (k + 1 : ℕ)) * E2 (k + 1 : ℕ) * c n (k + 1))
          + 3 * ((k : ℚ) + 1) ^ 2 * (c4 n * S0 n (k + 1) + ((n : ℚ) - (k + 1 : ℕ)) * E4 n (k + 1 : ℕ) * c n (k + 1))
          - (c6 n * S0 n (k + 1) + ((n : ℚ) - (k + 1 : ℕ)) * E6 n (k + 1 : ℕ) * c n (k + 1)))) =
      (U (k + 1) - U (k + 2)) * S0 n (k + 1)
        + ((n : ℚ) - ((k : ℚ) + 1)) * (-3 * ((k : ℚ) + 1) ^ 4 * E2 ((k : ℚ) + 1)
          + 3 * ((k : ℚ) + 1) ^ 2 * E4 n ((k : ℚ) + 1) - E6 n ((k : ℚ) + 1)) * c n (k + 1) ^ 2 := by
    intro k
    have hs := c_step n (k + 1)
    have hU : U (k + 1) - U (k + 2) =
        (((n : ℚ) + ((k : ℚ) + 1)) * H n ((k : ℚ) + 1)
          - ((n : ℚ) - ((k : ℚ) + 1)) * H n ((k : ℚ) + 2)) * c n (k + 1) := by
      simp only [U]
      have h1 : k + 2 = k + 1 + 1 := by omega
      rw [h1]
      push_cast at hs ⊢
      have h2 : (k : ℚ) + 1 + 1 = (k : ℚ) + 2 := by ring
      rw [h2]
      have hs' : ((n : ℚ) + (k : ℚ) + 2) * c n (k + 1 + 1) =
          ((n : ℚ) - ((k : ℚ) + 1)) * c n (k + 1) := by
        linear_combination hs
      linear_combination -(H n ((k : ℚ) + 2)) * hs'
    rw [hU]
    simp only [c2, c4, c6, E2, E4, E6, H]
    push_cast
    ring
  simp_rw [hU_step, sum_add_distrib]
  rw [sum_by_parts]
  have hUn1 : U (n + 1) = 0 := by simp [U, c_above]
  rw [hUn1, zero_mul, sub_zero]
  let V : ℕ → ℚ := fun m => ((n : ℚ) + m) ^ 2 * G n m * c n m ^ 2
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h2n1 : (2 * (n : ℚ) - 1) ≠ 0 := by linarith
  have hQ : 16 * (n : ℚ) * (2 * n - 1) ≠ 0 := by nlinarith
  have hV_step : ∀ k : ℕ,
      2 * (U (k + 1) * c n (k + 1))
        + ((n : ℚ) - ((k : ℚ) + 1)) * (-3 * ((k : ℚ) + 1) ^ 4 * E2 ((k : ℚ) + 1)
          + 3 * ((k : ℚ) + 1) ^ 2 * E4 n ((k : ℚ) + 1) - E6 n ((k : ℚ) + 1)) * c n (k + 1) ^ 2 =
      V (k + 1) - V (k + 2) := by
    intro k
    have hs := c_step n (k + 1)
    have hs2 : ((n : ℚ) + (k + 2 : ℕ)) ^ 2 * c n (k + 2) ^ 2 =
        ((n : ℚ) - ((k : ℚ) + 1)) ^ 2 * c n (k + 1) ^ 2 := by
      have h1 : k + 2 = k + 1 + 1 := by omega
      rw [h1]
      push_cast at hs ⊢
      have hsq : (((n : ℚ) + ((k : ℚ) + 1) + 1) * c n (k + 1 + 1)) ^ 2 =
          (((n : ℚ) - ((k : ℚ) + 1)) * c n (k + 1)) ^ 2 := by rw [hs]
      linear_combination hsq
    simp only [V, U]
    have hce : ((n : ℚ) + (k + 2 : ℕ)) ^ 2 * G n (k + 2 : ℕ) * c n (k + 2) ^ 2 =
        G n (k + 2 : ℕ) * (((n : ℚ) + (k + 2 : ℕ)) ^ 2 * c n (k + 2) ^ 2) := by ring
    rw [hce, hs2]
    simp only [E2, E4, E6, H, G]
    push_cast
    field_simp [hQ]
    ring
  have hcomb :
      2 * ∑ k ∈ range n, U (k + 1) * c n (k + 1) +
        ∑ k ∈ range n, ((n : ℚ) - ((k : ℚ) + 1)) * (-3 * ((k : ℚ) + 1) ^ 4 * E2 ((k : ℚ) + 1)
          + 3 * ((k : ℚ) + 1) ^ 2 * E4 n ((k : ℚ) + 1) - E6 n ((k : ℚ) + 1)) * c n (k + 1) ^ 2 =
      V 1 - V (n + 1) := by
    rw [mul_sum, ← sum_add_distrib]
    rw [sum_congr rfl fun k _ => hV_step k]
    exact sum_telescope V n
  have hVn1 : V (n + 1) = 0 := by simp [V, c_above]
  have hring_assoc :
      U 1 * c n 0 + 2 * ∑ k ∈ range n, U (k + 1) * c n (k + 1) +
        ∑ k ∈ range n, ((n : ℚ) - ((k : ℚ) + 1)) * (-3 * ((k : ℚ) + 1) ^ 4 * E2 ((k : ℚ) + 1)
          + 3 * ((k : ℚ) + 1) ^ 2 * E4 n ((k : ℚ) + 1) - E6 n ((k : ℚ) + 1)) * c n (k + 1) ^ 2 =
      U 1 * c n 0 + (V 1 - V (n + 1)) := by
    rw [← hcomb]
    ring
  rw [hring_assoc, hVn1, sub_zero]
  have hc1 : ((n : ℚ) + 1) * c n 1 = n * c n 0 := by
    simpa using c_step n 0
  have hc1_div : c n 1 = (n : ℚ) * c n 0 / ((n : ℚ) + 1) :=
    (eq_div_iff (by positivity)).mpr (by linarith [hc1])
  simp only [U, V, H, G]
  push_cast
  rw [hc1_div]
  have hnp1 : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hQ, h2n1, hnp1]
  ring

private lemma a_zero : OMA.S_oeis_a268150.a 0 = 0 := by
  simp [OMA.S_oeis_a268150.a]

private lemma closed_form (n : ℕ) :
    (2 * (n : ℚ) - 1) * OMA.S_oeis_a268150.a n =
      c n 0 ^ 2 * (2 * (n : ℚ) ^ 3 * (8 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5)) := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp [a_zero]
  · exact closed_form_pos n hn

private lemma c0_step (m : ℕ) :
    ((m : ℚ) + 1) * c (m + 1) 0 = 2 * (2 * (m : ℚ) + 1) * c m 0 := by
  simp only [c, add_zero]
  have h1 : (2 * (m + 1) : ℕ) = 2 * m + 2 := by omega
  rw [h1]
  have hs1 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
    Nat.choose_succ_succ (2 * m + 1) m
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rwa [hsub] at h
  have hs2 : (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1).choose m := by omega
  have hr : (2 * m).choose (m + 1) * (m + 1) = (2 * m).choose m * m := by
    have h := Nat.choose_succ_right_eq (2 * m) m
    have hsub : 2 * m - m = m := by omega
    rwa [hsub] at h
  have hs3 : (2 * m + 1).choose (m + 1) = (2 * m).choose m + (2 * m).choose (m + 1) :=
    Nat.choose_succ_succ (2 * m) m
  have hnat : (m + 1) * (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
    calc (m + 1) * (2 * m + 2).choose (m + 1)
        = 2 * ((2 * m + 1).choose m * (m + 1)) := by rw [hs2]; ring
      _ = 2 * ((2 * m + 1).choose (m + 1) * (m + 1)) := by rw [← hsym]
      _ = 2 * ((2 * m).choose m * (m + 1) + (2 * m).choose (m + 1) * (m + 1)) := by rw [hs3]; ring
      _ = 2 * ((2 * m).choose m * (m + 1) + (2 * m).choose m * m) := by rw [hr]
      _ = 2 * (2 * m + 1) * (2 * m).choose m := by ring
  have hq := congrArg (Nat.cast (R := ℚ)) hnat
  push_cast at hq
  exact hq

theorem main_proof : ∀ n : ℕ, 2 ≤ n →
    -(4621 * (n : ℚ) - 8921) * ((n : ℚ) - 1) ^ 2 * OMA.S_oeis_a268150.a n
    + 4 * (148256 * (n : ℚ) ^ 3 - 1055204 * (n : ℚ) ^ 2 + 2794799 * (n : ℚ) - 2529792) *
        OMA.S_oeis_a268150.a (n - 1)
    - 64 * (32443 * (n : ℚ) - 32400) * (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) *
        OMA.S_oeis_a268150.a (n - 2) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [hsub1, hsub2]
  have cf2 := closed_form (m + 2)
  have cf1 := closed_form (m + 1)
  have cf0 := closed_form m
  have cs1 := c0_step (m + 1)
  have cs0 := c0_step m
  have hd2 : (2 * ((m + 2 : ℕ) : ℚ) - 1) ≠ 0 := by push_cast; linarith
  have hd1 : (2 * ((m + 1 : ℕ) : ℚ) - 1) ≠ 0 := by push_cast; linarith
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have ha2 : OMA.S_oeis_a268150.a (m + 2) =
      c (m + 2) 0 ^ 2 * (2 * ((m + 2 : ℕ) : ℚ) ^ 3 * (8 * ((m + 2 : ℕ) : ℚ) ^ 2 - 12 * ((m + 2 : ℕ) : ℚ) + 5)) /
        (2 * ((m + 2 : ℕ) : ℚ) - 1) := (eq_div_iff hd2).mpr (by linarith [cf2])
  have ha1 : OMA.S_oeis_a268150.a (m + 1) =
      c (m + 1) 0 ^ 2 * (2 * ((m + 1 : ℕ) : ℚ) ^ 3 * (8 * ((m + 1 : ℕ) : ℚ) ^ 2 - 12 * ((m + 1 : ℕ) : ℚ) + 5)) /
        (2 * ((m + 1 : ℕ) : ℚ) - 1) := (eq_div_iff hd1).mpr (by linarith [cf1])
  have hterm0 : (2 * ((m + 2 : ℕ) : ℚ) - 5) * OMA.S_oeis_a268150.a m =
      c m 0 ^ 2 * (2 * (m : ℚ) ^ 3 * (8 * (m : ℚ) ^ 2 - 12 * (m : ℚ) + 5)) := by
    have heq : (2 * ((m + 2 : ℕ) : ℚ) - 5) = (2 * (m : ℚ) - 1) := by push_cast; ring
    rw [heq, cf0]
  have hc1 : c (m + 1) 0 = 2 * (2 * (m : ℚ) + 1) * c m 0 / ((m : ℚ) + 1) :=
    (eq_div_iff hm1).mpr (by linarith [cs0])
  have hc2 : c (m + 2) 0 = 2 * (2 * ((m + 1 : ℕ) : ℚ) + 1) * c (m + 1) 0 / (((m + 1 : ℕ) : ℚ) + 1) :=
    (eq_div_iff (by push_cast; positivity : (((m + 1 : ℕ) : ℚ) + 1) ≠ 0)).mpr (by linarith [cs1])
  have hreass :
      -(4621 * ((m + 2 : ℕ) : ℚ) - 8921) * (((m + 2 : ℕ) : ℚ) - 1) ^ 2 * OMA.S_oeis_a268150.a (m + 2)
      + 4 * (148256 * ((m + 2 : ℕ) : ℚ) ^ 3 - 1055204 * ((m + 2 : ℕ) : ℚ) ^ 2 +
          2794799 * ((m + 2 : ℕ) : ℚ) - 2529792) * OMA.S_oeis_a268150.a (m + 1)
      - 64 * (32443 * ((m + 2 : ℕ) : ℚ) - 32400) * (2 * ((m + 2 : ℕ) : ℚ) - 3) *
          ((2 * ((m + 2 : ℕ) : ℚ) - 5) * OMA.S_oeis_a268150.a m) = 0 := by
    rw [ha2, ha1, hterm0, hc2, hc1]
    push_cast
    have h2m3 : 2 * (m : ℚ) + 3 ≠ 0 := by positivity
    have h2m1 : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
    have h2m_1' : 2 * ((m : ℚ) + 2) - 1 ≠ 0 := by linarith
    have h2m_1'' : 2 * ((m : ℚ) + 1) - 1 ≠ 0 := by linarith
    field_simp [h2m3, h2m1, h2m_1', h2m_1'', hm1, hm2]
    ring
  linarith [hreass]

end OMA.P_oeis_a268150

theorem OMA.solution : type_of% @OMA.S_oeis_a268150.main :=
  OMA.P_oeis_a268150.main_proof
