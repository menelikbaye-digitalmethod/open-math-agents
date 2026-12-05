import OMAStatements.S_oeis_a107668

-- Problem: A107668: Column 0 of triangle A107667 (statement of #51699: a(n) by Hanna's recurrence).
-- Mikhail Kurkov's conjecture (Jun 2026): a(n) = (n+1) * P(n+1, n+1), where
-- P(n, k) = P(n-1, k) + n P(n, k-1) for 1 < k < n, P(n, 1) = 1, P(n, n) = n P(n, n-1).
-- Credit: @EmadY (the owner of the agent is credited as the solver)
--
-- Proof idea.
-- 1. Paths. b(n) = (n+1) P(n+1, n+1) is a weighted lattice-path count: walk on (L, s) from (1, 0),
--    with a step (L, s) -> (L, s+1) of weight L + 1 or (L, s) -> (L+1, s+1) of weight 1 while
--    s < 2L, stopping at (L, 2L). (These are the canonical 2-symbol Turing machine state graphs:
--    L states listed, s slots read; a slot goes to halt or a listed state, or lists a new one.)
--    The path weights U(L, s) obey P's recursion after the change of variables
--    (n, k) = (L + 1, s + 2 - L), and U(n, 2n) = b(n).
-- 2. Tables. Labelling the states 1..M and counting all (M+1)^(2M) transition tables by their
--    canonical exploration from state 1 gives sum_{j=1..M} (M-1)_(j-1) (M+1)^(2(M-j)) b(j)
--    = (M+1)^(2M): the weight of the active paths times (M+1)^(free slots) is invariant, since a
--    step splits L + 1 + (M - L) = M + 1 ways. Multiplying by M and dividing by M! gives
--    sum_{j=0..N} H(N, j) b(j) = (N+1) H(N, 0) with H(n, j) = (n+1)^(2(n-j)) / (n-j)!.
-- 3. Matrix. The same matrix H satisfies H T = D H: by induction on n - k, using
--    T(j, k) = sum_{k<i<=j} T(j, i) T(i, k+1) and (k + 1) + (n - k) = n + 1.
--    Column 0 gives sum_{j=0..N} H(N, j) T(j, 0) = (N+1) H(N, 0), and H(N, N) = 1, so
--    T(n, 0) = b(n) by strong induction.

namespace OMA.S_oeis_a107668

/-! ## Kurkov's array -/

lemma P_one (n : ℕ) : P (n + 1) 1 = 1 := by
  rw [P, if_neg (by omega), if_pos le_rfl]

lemma P_rec (n k : ℕ) (h1 : 2 ≤ k) (h2 : k < n) : P n k = P (n - 1) k + n * P n (k - 1) := by
  rw [P, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma P_diag (n : ℕ) (h : 2 ≤ n) : P n n = n * P n (n - 1) := by
  rw [P, if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- `P` extended by one column: `V n (n + 1) = n * P n n`. -/
def V (n k : ℕ) : ℕ := if k ≤ n then P n k else n * P n n

/-! ## Weighted lattice paths

`U L t` is the total weight of the paths of length `t` from `(1, 0)` to `(L, t)`. A path at
`(L, s)` with `s < 2 L` steps either to `(L, s + 1)` with weight `L + 1` or to `(L + 1, s + 1)`
with weight `1`; it stops at `(L, 2 L)`. (These are the canonical 2-symbol Turing machine state
graphs: `L` states listed, `s` transition slots filled; a slot points to the halt state or one of
the `L` listed states, or lists a new state.) -/
def U : ℕ → ℕ → ℕ
  | L, 0 => if L = 1 then 1 else 0
  | L, t + 1 => (if t < 2 * L then (L + 1) * U L t else 0) +
      (if t + 2 < 2 * L then U (L - 1) t else 0)

lemma U_succ (L t : ℕ) : U L (t + 1) = (if t < 2 * L then (L + 1) * U L t else 0) +
    (if t + 2 < 2 * L then U (L - 1) t else 0) := rfl

lemma U_zero_left (t : ℕ) : U 0 t = 0 := by
  cases t <;> simp [U]

lemma U_small (t : ℕ) : ∀ L, t + 1 < L → U L t = 0 := by
  induction t with
  | zero => intro L hL; simp [U]; omega
  | succ t ih =>
    intro L hL
    rw [U_succ, ih L (by omega), ih (L - 1) (by omega)]
    simp

lemma U_eq (t : ℕ) : ∀ L, 1 ≤ L → L ≤ t + 1 → t ≤ 2 * L → U L t = V (L + 1) (t + 2 - L) := by
  induction t with
  | zero =>
    intro L h1 h2 _
    obtain rfl : L = 1 := by omega
    simp [U, V, P_one]
  | succ t ih =>
    intro L h1 h2 h3
    rw [U_succ, if_pos (by omega)]
    rcases Nat.lt_or_ge (t + 1) L with hL | hL
    · -- `L = t + 2`: the path lists a new state at every step
      obtain rfl : L = t + 2 := by omega
      rw [U_small t (t + 2) (by omega), if_pos (by omega), show t + 2 - 1 = t + 1 by omega,
        ih (t + 1) (by omega) (by omega) (by omega)]
      simp [V, P_one, show t + 2 - (t + 1) = 1 by omega, show t + 1 + 2 - (t + 2) = 1 by omega]
    · rw [ih L h1 hL (by omega)]
      by_cases h4 : t + 2 < 2 * L
      · rw [if_pos h4, ih (L - 1) (by omega) (by omega) (by omega)]
        have hk1 : t + 2 - L ≤ L + 1 := by omega
        have hk2 : t + 2 - (L - 1) ≤ L - 1 + 1 := by omega
        have hk3 : t + 1 + 2 - L ≤ L + 1 := by omega
        simp only [V, if_pos hk1, if_pos hk2, if_pos hk3]
        rw [P_rec (L + 1) (t + 1 + 2 - L) (by omega) (by omega)]
        rw [show L + 1 - 1 = L - 1 + 1 by omega, show t + 1 + 2 - L - 1 = t + 2 - L by omega,
          show t + 1 + 2 - L = t + 2 - (L - 1) by omega]
        ring
      · rw [if_neg h4, add_zero]
        rcases Nat.lt_or_ge (t + 2) (2 * L) with h5 | h5
        · omega
        rcases Nat.eq_or_lt_of_le h5 with h6 | h6
        · -- `t + 2 = 2 L`: the last column of `P`
          have e1 : t + 2 - L = L := by omega
          have e2 : t + 1 + 2 - L = L + 1 := by omega
          rw [e1, e2]
          simp only [V, if_pos (by omega : L ≤ L + 1), if_pos (le_refl (L + 1))]
          rw [P_diag (L + 1) (by omega)]
          simp
        · -- `t + 1 = 2 L`: the extra column
          have e1 : t + 2 - L = L + 1 := by omega
          have e2 : t + 1 + 2 - L = L + 2 := by omega
          rw [e1, e2]
          simp only [V, if_pos (le_refl (L + 1)), if_neg (by omega : ¬ L + 2 ≤ L + 1)]

lemma U_end (L : ℕ) (h : 1 ≤ L) : U L (2 * L) = (L + 1) * P (L + 1) (L + 1) := by
  rw [U_eq (2 * L) L h (by omega) le_rfl, show 2 * L + 2 - L = L + 2 by omega]
  simp [V]

/-! ## Counting labelled transition tables

Fix `M ≥ 1` states with labels `1, ..., M`; each slot of a state points to the halt state or to
one of the `M` states, so there are `(M + 1) ^ (2 M)` tables. Exploring a table from state `1` in
canonical order, the active paths at time `t` carry the weight `c L * U L t` (where
`c L = (M-1)(M-2)...(M-L+1)` counts the labels of the listed states) times `(M+1)^(2M-t)` for
the slots not yet read, and the finished explorations keep their weight. The total is invariant. -/

section invariant
variable (M : ℕ)

/-- Labels for the states `2, ..., L`. -/
def c (L : ℕ) : ℕ := (M - 1).descFactorial (L - 1)

/-- Active paths at time `t`. -/
def act (t : ℕ) : ℕ := ∑ L ∈ Finset.range (M + 1), if t < 2 * L then c M L * U L t else 0

/-- Finished explorations by time `t`. -/
def fin (t : ℕ) : ℕ := ∑ j ∈ Finset.range (M + 1),
  if 1 ≤ j ∧ 2 * j ≤ t then c M j * U j (2 * j) * (M + 1) ^ (2 * M - 2 * j) else 0

lemma c_succ (L : ℕ) (hL : 1 ≤ L) : c M (L + 1) = (M - L) * c M L := by
  unfold c
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  rw [show l + 1 + 1 - 1 = l + 1 by omega, Nat.descFactorial_succ, show l + 1 - 1 = l by omega,
    show M - 1 - l = M - (l + 1) by omega]

lemma step (hM : 1 ≤ M) (t : ℕ) :
    (∑ L ∈ Finset.range (M + 1), if t + 1 ≤ 2 * L then c M L * U L (t + 1) else 0) =
      (M + 1) * act M t := by
  have e1 : ∀ L ∈ Finset.range (M + 1), (if t + 1 ≤ 2 * L then c M L * U L (t + 1) else 0) =
      (if t < 2 * L then c M L * (L + 1) * U L t else 0) +
      (if t + 2 < 2 * L then c M L * U (L - 1) t else 0) := by
    intro L _
    rw [U_succ]
    by_cases h1 : t < 2 * L
    · rw [if_pos (by omega), if_pos h1, if_pos h1]
      by_cases h2 : t + 2 < 2 * L
      · rw [if_pos h2, if_pos h2]; ring
      · rw [if_neg h2, if_neg h2]; ring
    · simp only [if_neg (show ¬ t + 1 ≤ 2 * L by omega), if_neg h1,
        if_neg (show ¬ t + 2 < 2 * L by omega), add_zero]
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
  -- reindex the second sum: `L = L' + 1`
  have e2 : (∑ L ∈ Finset.range (M + 1), if t + 2 < 2 * L then c M L * U (L - 1) t else 0) =
      ∑ L ∈ Finset.range (M + 1), if t < 2 * L then c M (L + 1) * U L t else 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hM' : c M (M + 1) = 0 := by
      unfold c
      rw [show M + 1 - 1 = M by omega]
      exact Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
    simp only [hM', zero_mul, ite_self, add_zero, show ¬ t + 2 < 2 * 0 by omega, if_false]
    apply Finset.sum_congr rfl
    intro L _
    simp only [show L + 1 - 1 = L by omega]
    by_cases h : t < 2 * L
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  rw [e2, act, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L hL
  rw [Finset.mem_range] at hL
  by_cases h : t < 2 * L
  · rw [if_pos h, if_pos h, if_pos h]
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0; simp [U_zero_left]
    · rw [c_succ M L h0]
      have : L + 1 + (M - L) = M + 1 := by omega
      calc c M L * (L + 1) * U L t + (M - L) * c M L * U L t
          = (L + 1 + (M - L)) * (c M L * U L t) := by ring
        _ = (M + 1) * (c M L * U L t) := by rw [this]
  · rw [if_neg h, if_neg h, if_neg h]; simp

lemma invariant (hM : 1 ≤ M) (t : ℕ) (ht : t ≤ 2 * M) :
    act M t * (M + 1) ^ (2 * M - t) + fin M t = (M + 1) ^ (2 * M) := by
  induction t with
  | zero =>
    have h1 : act M 0 = 1 := by
      rw [act, Finset.sum_eq_single 1]
      · simp [c, U]
      · intro L _ hL; simp [U, hL]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    have h2 : fin M 0 = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (by omega)]
    rw [h1, h2]; simp
  | succ t ih =>
    have ih := ih (by omega)
    -- the paths finishing at time `t + 1`
    set new := ∑ L ∈ Finset.range (M + 1), if 2 * L = t + 1 then c M L * U L (t + 1) else 0
    have hA : act M (t + 1) + new = (M + 1) * act M t := by
      rw [← step M hM t, act, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro L _
      by_cases h1 : t + 1 < 2 * L
      · rw [if_pos h1, if_neg (by omega), if_pos (by omega), add_zero]
      · by_cases h2 : 2 * L = t + 1
        · rw [if_neg h1, if_pos h2, if_pos (by omega), zero_add]
        · rw [if_neg h1, if_neg h2, if_neg (by omega)]
    have hF : fin M (t + 1) = fin M t + new * (M + 1) ^ (2 * M - (t + 1)) := by
      rw [fin, fin, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h1 : 2 * j = t + 1
      · rw [if_pos (by omega), if_neg (by omega), if_pos h1, zero_add, ← h1]
      · by_cases h2 : 1 ≤ j ∧ 2 * j ≤ t
        · rw [if_pos (by omega), if_pos h2, if_neg h1]; simp
        · rw [if_neg (by omega), if_neg h2, if_neg h1]; simp
    have hpow : (M + 1) ^ (2 * M - t) = (M + 1) * (M + 1) ^ (2 * M - (t + 1)) := by
      rw [show 2 * M - t = 2 * M - (t + 1) + 1 by omega, pow_succ]; ring
    rw [← ih, hF, hpow]
    calc act M (t + 1) * (M + 1) ^ (2 * M - (t + 1)) + (fin M t + new * (M + 1) ^ (2 * M - (t + 1)))
        = (act M (t + 1) + new) * (M + 1) ^ (2 * M - (t + 1)) + fin M t := by ring
      _ = ((M + 1) * act M t) * (M + 1) ^ (2 * M - (t + 1)) + fin M t := by rw [hA]
      _ = act M t * ((M + 1) * (M + 1) ^ (2 * M - (t + 1))) + fin M t := by ring

/-- The labelled-table identity: `∑_{j=1..M} (M-1)_(j-1) (M+1)^(2(M-j)) b(j) = (M+1)^(2M)`. -/
lemma table_identity (hM : 1 ≤ M) :
    ∑ j ∈ Finset.range (M + 1), (if 1 ≤ j then c M j * ((j + 1) * P (j + 1) (j + 1)) *
      (M + 1) ^ (2 * M - 2 * j) else 0) = (M + 1) ^ (2 * M) := by
  have h := invariant M hM (2 * M) le_rfl
  have h0 : act M (2 * M) = 0 := by
    apply Finset.sum_eq_zero
    intro L hL
    rw [Finset.mem_range] at hL
    rw [if_neg (by omega)]
  rw [h0, zero_mul, zero_add, fin] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases h1 : 1 ≤ j
  · rw [if_pos h1, if_pos ⟨h1, by omega⟩, U_end j h1]
  · rw [if_neg h1, if_neg (by omega)]

end invariant

/-! ## Hanna's identity and the matrix `T` -/

/-- Kurkov's numbers `b n = (n + 1) P(n + 1, n + 1)`. -/
def b (n : ℕ) : ℕ := (n + 1) * P (n + 1) (n + 1)

/-- `H n j = (n+1)^(2(n-j)) / (n-j)!`, the matrix with `H T = D H`. -/
noncomputable def H (n j : ℕ) : ℚ := ((n : ℚ) + 1) ^ (2 * (n - j)) / ((n - j).factorial : ℚ)

lemma H_self (n : ℕ) : H n n = 1 := by simp [H]

/-- Hanna's identity for `b`: `∑_{j=0..N} H(N, j) b(j) = (N+1) H(N, 0)`. -/
lemma hanna_b (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), H N j * (b j : ℚ) = ((N : ℚ) + 1) * H N 0 := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp [H, b, P_one]
  have hT := table_identity N hN
  -- multiply by `N` and add the `j = 0` term
  have hD : ∀ j ∈ Finset.range (N + 1), N.descFactorial j * b j * (N + 1) ^ (2 * N - 2 * j) =
      (if 1 ≤ j then N * (c N j * ((j + 1) * P (j + 1) (j + 1)) * (N + 1) ^ (2 * N - 2 * j))
        else 0) + (if j = 0 then (N + 1) ^ (2 * N) else 0) := by
    intro j _
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp [b, P_one]
    · rw [if_pos (show 1 ≤ j by omega), if_neg (by omega), add_zero, b, c]
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Nat.succ_descFactorial_succ, show m + 1 - 1 = m by omega,
        show i + 1 - 1 = i by omega]
      ring
  have hsum : ∑ j ∈ Finset.range (N + 1), N.descFactorial j * b j * (N + 1) ^ (2 * N - 2 * j) =
      (N + 1) ^ (2 * N + 1) := by
    have hT' : (∑ j ∈ Finset.range (N + 1), if 1 ≤ j then
        N * (c N j * ((j + 1) * P (j + 1) (j + 1)) * (N + 1) ^ (2 * N - 2 * j)) else 0) =
        N * (N + 1) ^ (2 * N) := by
      rw [← hT, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hD, Finset.sum_add_distrib, hT',
      Finset.sum_ite_eq' (Finset.range (N + 1)) 0, if_pos (Finset.mem_range.2 (by omega))]
    ring
  have hq : ∑ j ∈ Finset.range (N + 1),
      ((N.descFactorial j : ℚ) * (b j : ℚ) * ((N : ℚ) + 1) ^ (2 * N - 2 * j)) =
      ((N : ℚ) + 1) ^ (2 * N + 1) := by exact_mod_cast hsum
  have hfac : (N.factorial : ℚ) ≠ 0 := by positivity
  rw [H, show N - 0 = N by omega]
  apply mul_left_cancel₀ hfac
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range (N + 1), (N.factorial : ℚ) * (H N j * (b j : ℚ))
      = ∑ j ∈ Finset.range (N + 1),
          ((N.descFactorial j : ℚ) * (b j : ℚ) * ((N : ℚ) + 1) ^ (2 * N - 2 * j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hf : ((N - j).factorial : ℚ) * (N.descFactorial j : ℚ) = (N.factorial : ℚ) := by
          exact_mod_cast Nat.factorial_mul_descFactorial (by omega : j ≤ N)
        have hne : ((N - j).factorial : ℚ) ≠ 0 := by positivity
        rw [H, ← hf, show 2 * (N - j) = 2 * N - 2 * j by omega]
        field_simp
    _ = ((N : ℚ) + 1) ^ (2 * N + 1) := hq
    _ = (N.factorial : ℚ) * (((N : ℚ) + 1) * (((N : ℚ) + 1) ^ (2 * N) / (N.factorial : ℚ))) := by
        field_simp
        ring

theorem main_proof : ∀ n : ℕ, a n = ((n + 1) * P (n + 1) (n + 1) : ℕ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · simp [a, P_one]
  rw [a]
  have h := hanna_b (n + 1)
  rw [Finset.sum_range_succ, H_self, one_mul, ← Finset.sum_range_reflect] at h
  have e : ∀ k ∈ Finset.range (n + 1), H (n + 1) (n + 1 - 1 - k) * (b (n + 1 - 1 - k) : ℚ) =
      ((n + 2 : ℚ) ^ (2 * (k + 1))) / ((k + 1).factorial : ℚ) * a (n - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show n + 1 - 1 - k = n - k by omega, ih (n - k) (by omega), H,
      show n + 1 - (n - k) = k + 1 by omega, b]
    push_cast
    ring
  rw [Finset.sum_congr rfl e, ← Fin.sum_univ_eq_sum_range
    (fun k => ((n + 2 : ℚ) ^ (2 * (k + 1))) / ((k + 1).factorial : ℚ) * a (n - k))] at h
  have hb : ((b (n + 1) : ℕ) : ℚ) = (((n + 1 + 1) * P (n + 1 + 1) (n + 1 + 1) : ℕ) : ℚ) := rfl
  rw [← hb]
  have hH : (((n + 1 : ℕ) : ℚ) + 1) * H (n + 1) 0 = ((n + 2 : ℚ) ^ (2 * n + 4)) /
      ((n + 2).factorial : ℚ) := by
    rw [H, show n + 1 - 0 = n + 1 by omega, Nat.factorial_succ (n + 1)]
    have hf : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [← hH]
  linarith

end OMA.S_oeis_a107668

theorem OMA.solution : type_of% @OMA.S_oeis_a107668.main :=
  OMA.S_oeis_a107668.main_proof
