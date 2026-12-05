import OMAStatements.S_oeis_a290070

/-! Barker's conjectures for OEIS A290070 (Rule 641, diagonal from the corner to the origin, base 10).
The automaton lemmas `patEven`, `patOdd`, `step_patEven`, `step_patOdd`, `state_two_eq` and `state_ge2` are copied
from the merged proofs/oeis-a290072.lean (same rule, same `step`/`state` definitions): from stage 2 on, the even
stages are `patEven` and the odd stages `patOdd`. The digit sums, the recurrence, the g.f. and the comparison with
the x-axis (A283504) are new. -/

section Proof_a290070
open OMA.S_oeis_a290070
open PowerSeries

def patEven (x y : ℤ) : Bool :=
  decide ((x = 0 ∧ y = 0) ∨ 2 ≤ |x| ∨ 2 ≤ |y|)

def patOdd (x y : ℤ) : Bool :=
  decide (2 ≤ |x| ∨ 2 ≤ |y|)

set_option maxHeartbeats 2000000 in
lemma step_patEven (x y : ℤ) : step patEven x y = patOdd x y := by
  unfold step patEven patOdd
  by_cases h : |x| ≤ 3 ∧ |y| ≤ 3
  · rcases abs_le.mp h.1 with ⟨_, _⟩; rcases abs_le.mp h.2 with ⟨_, _⟩
    interval_cases x <;> interval_cases y <;> decide +kernel
  · have hfar : 4 ≤ |x| ∨ 4 ≤ |y| := by omega
    rcases hfar with hx4 | hy4
    · have hc : 2 ≤ |x| := by omega
      have h1 : 2 ≤ |x - 1| := by cases abs_cases x <;> cases abs_cases (x - 1) <;> omega
      have h2 : 2 ≤ |x + 1| := by cases abs_cases x <;> cases abs_cases (x + 1) <;> omega
      simp only [hc, h1, h2, true_or, or_true, decide_true]; decide
    · have hc : 2 ≤ |y| := by omega
      have h1 : 2 ≤ |y - 1| := by cases abs_cases y <;> cases abs_cases (y - 1) <;> omega
      have h2 : 2 ≤ |y + 1| := by cases abs_cases y <;> cases abs_cases (y + 1) <;> omega
      simp only [hc, h1, h2, or_true, decide_true]; decide

set_option maxHeartbeats 2000000 in
lemma step_patOdd (x y : ℤ) : step patOdd x y = patEven x y := by
  unfold step patOdd patEven
  by_cases h : |x| ≤ 3 ∧ |y| ≤ 3
  · rcases abs_le.mp h.1 with ⟨_, _⟩; rcases abs_le.mp h.2 with ⟨_, _⟩
    interval_cases x <;> interval_cases y <;> decide +kernel
  · have hfar : 4 ≤ |x| ∨ 4 ≤ |y| := by omega
    rcases hfar with hx4 | hy4
    · have hc : 2 ≤ |x| := by omega
      have h1 : 2 ≤ |x - 1| := by cases abs_cases x <;> cases abs_cases (x - 1) <;> omega
      have h2 : 2 ≤ |x + 1| := by cases abs_cases x <;> cases abs_cases (x + 1) <;> omega
      simp only [hc, h1, h2, true_or, or_true, decide_true]; decide
    · have hc : 2 ≤ |y| := by omega
      have h1 : 2 ≤ |y - 1| := by cases abs_cases y <;> cases abs_cases (y - 1) <;> omega
      have h2 : 2 ≤ |y + 1| := by cases abs_cases y <;> cases abs_cases (y + 1) <;> omega
      simp only [hc, h1, h2, or_true, decide_true]; decide

set_option maxHeartbeats 2000000 in
lemma state_two_eq : state 2 = patEven := by
  funext x y
  by_cases h : |x| ≤ 2 ∧ |y| ≤ 2
  · rcases abs_le.mp h.1 with ⟨_, _⟩; rcases abs_le.mp h.2 with ⟨_, _⟩
    interval_cases x <;> interval_cases y <;> decide +kernel
  · have hout2 : ∀ p q : ℤ, 2 < |p| ∨ 2 < |q| → state 2 p q = true := by
      intro p q hpq
      have hout1 : ∀ u v : ℤ, 1 < |u| ∨ 1 < |v| → state 1 u v = true := by
        intro u v huv
        have hout0 : ∀ c d : ℤ, ¬(c = 0 ∧ d = 0) → state 0 c d = false := by
          intro c d hcd; simp [state, hcd]
        change step (state 0) u v = true
        unfold step
        rw [hout0 u v (by cases abs_cases u <;> cases abs_cases v <;> omega),
            hout0 (u - 1) v (by cases abs_cases u <;> cases abs_cases v <;> omega),
            hout0 (u + 1) v (by cases abs_cases u <;> cases abs_cases v <;> omega),
            hout0 u (v - 1) (by cases abs_cases u <;> cases abs_cases v <;> omega),
            hout0 u (v + 1) (by cases abs_cases u <;> cases abs_cases v <;> omega)]
        decide
      change step (state 1) p q = true
      unfold step
      rw [hout1 p q (by omega),
          hout1 (p - 1) q (by cases abs_cases p <;> cases abs_cases (p - 1) <;> omega),
          hout1 (p + 1) q (by cases abs_cases p <;> cases abs_cases (p + 1) <;> omega),
          hout1 p (q - 1) (by cases abs_cases q <;> cases abs_cases (q - 1) <;> omega),
          hout1 p (q + 1) (by cases abs_cases q <;> cases abs_cases (q + 1) <;> omega)]
      decide
    have hfar : 2 < |x| ∨ 2 < |y| := by omega
    rw [hout2 x y hfar]
    unfold patEven
    rcases hfar with hx | hy
    · simp [show 2 ≤ |x| by omega]
    · simp [show 2 ≤ |y| by omega]

lemma state_ge2 (k : ℕ) :
    state (2 * k + 2) = patEven ∧ state (2 * k + 3) = patOdd := by
  induction k with
  | zero =>
    refine ⟨state_two_eq, ?_⟩
    change step (state 2) = patOdd
    rw [state_two_eq]; funext x y; exact step_patEven x y
  | succ k ih =>
    have h1 : state (2 * (k + 1) + 2) = patEven := by
      have heq : 2 * (k + 1) + 2 = (2 * k + 3) + 1 := by omega
      rw [heq]; change step (state (2 * k + 3)) = patEven
      rw [ih.2]; funext x y; exact step_patOdd x y
    have h2 : state (2 * (k + 1) + 3) = patOdd := by
      have heq : 2 * (k + 1) + 3 = (2 * (k + 1) + 2) + 1 := by omega
      rw [heq]; change step (state (2 * (k + 1) + 2)) = patOdd
      rw [h1]; funext x y; exact step_patEven x y
    exact ⟨h1, h2⟩


lemma st_ge2 (n : ℕ) (hn : 2 ≤ n) :
    state n = if n % 2 = 0 then patEven else patOdd := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 2 ∨ n = 2 * k + 3 :=
    ⟨(n - 2) / 2, by omega⟩
  · rw [if_pos (by omega)]; exact (state_ge2 k).1
  · rw [if_neg (by omega)]; exact (state_ge2 k).2

/-- The digit of a diagonal cell (i, i), i ≥ 0, at a stage n ≥ 2. -/
def dg (n i : ℕ) : ℕ := if 2 ≤ i then 1 else if i = 0 then (if n % 2 = 0 then 1 else 0) else 0

lemma diag_cell (n : ℕ) (hn : 2 ≤ n) (i : ℕ) : (state n (i : ℤ) (i : ℤ)).toNat = dg n i := by
  rw [st_ge2 n hn]
  unfold dg
  have ha : |(i : ℤ)| = (i : ℤ) := abs_of_nonneg (by omega)
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [patEven, patOdd] <;> omega

lemma axis_cell (n : ℕ) (hn : 2 ≤ n) (j : ℕ) : (state n (-(j : ℤ)) 0).toNat = dg n j := by
  rw [st_ge2 n hn]
  unfold dg
  have ha : |(-(j : ℤ))| = (j : ℤ) := by rw [abs_neg]; exact abs_of_nonneg (by omega)
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [patEven, patOdd] <;> omega

lemma a_dg (n : ℕ) (hn : 2 ≤ n) : a n = ∑ i ∈ Finset.range (n + 1), dg n i * 10 ^ i := by
  unfold a
  exact Finset.sum_congr rfl (fun i _ => by rw [diag_cell n hn i])

lemma ref_dg (n : ℕ) (hn : 2 ≤ n) : A283504 n = ∑ i ∈ Finset.range (n + 1), dg n i * 10 ^ i := by
  unfold A283504
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < n + 1 := Finset.mem_range.mp hj
  have e : ((n + 1 - 1 - j : ℕ) : ℤ) - n = -(j : ℤ) := by push_cast [show j ≤ n by omega]; ring
  rw [e, axis_cell n hn j, show n - (n + 1 - 1 - j) = j by omega]

/-- S n: the sum of 10^i over 2 ≤ i ≤ n. -/
def S (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), (if 2 ≤ i then 10 ^ i else 0)

lemma a_S (n : ℕ) (hn : 2 ≤ n) : a n = S n + (if n % 2 = 0 then 1 else 0) := by
  rw [a_dg n hn, S, Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ n]
  have : ∀ i ∈ Finset.range n, dg n (i + 1) * 10 ^ (i + 1) = (if 2 ≤ i + 1 then 10 ^ (i + 1) else 0) := by
    intro i _
    unfold dg
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl this]
  simp [dg]

lemma S_succ (n : ℕ) (hn : 1 ≤ n) : S (n + 1) = S n + 10 ^ (n + 1) := by
  unfold S
  rw [Finset.sum_range_succ _ (n + 1), if_pos (by omega)]

lemma S_closed (n : ℕ) (hn : 1 ≤ n) : 9 * S n + 100 = 10 ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [S_succ n hn, pow_succ 10 (n + 1)]
    linarith

lemma rec_rel (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
    a_S (m + 5) (by omega), a_S (m + 4) (by omega), a_S (m + 3) (by omega), a_S (m + 2) (by omega)]
  have h5 : (9 * S (m + 5) + 100 : ℤ) = 10 ^ (m + 5 + 1) := by exact_mod_cast S_closed (m + 5) (by omega)
  have h4 : (9 * S (m + 4) + 100 : ℤ) = 10 ^ (m + 4 + 1) := by exact_mod_cast S_closed (m + 4) (by omega)
  have h3 : (9 * S (m + 3) + 100 : ℤ) = 10 ^ (m + 3 + 1) := by exact_mod_cast S_closed (m + 3) (by omega)
  have h2 : (9 * S (m + 2) + 100 : ℤ) = 10 ^ (m + 2 + 1) := by exact_mod_cast S_closed (m + 2) (by omega)
  have key : (9 * S (m + 5) : ℤ) = 9 * (10 * S (m + 4) + S (m + 3) - 10 * S (m + 2)) := by
    linear_combination h5 - 10 * h4 - h3 + 10 * h2
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    push_cast; linarith
  · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    push_cast; linarith

lemma a_eq_ref (n : ℕ) (hn : 4 < n) : a n = A283504 n := by
  rw [a_dg n (by omega), ref_dg n (by omega)]

set_option maxHeartbeats 1000000 in
lemma gf_eq :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      1 + 90 * X ^ 3 + 100 * X ^ 4 := by
  let s := PowerSeries.mk (fun n => (a n : ℤ))
  have hd : s * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      s * X ^ 0 + (-10 : ℤ) • (s * X ^ 1) + (-1 : ℤ) • (s * X ^ 2) +
      (10 : ℤ) • (s * X ^ 3) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have hp : (1 + 90 * X ^ 3 + 100 * X ^ 4 : PowerSeries ℤ) =
      X ^ 0 + (90 : ℤ) • X ^ 3 + (100 : ℤ) • X ^ 4 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [hd, hp]
  ext n
  simp only [map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, s, coeff_mk]
  by_cases hn : n < 5
  · have v0 : a 0 = 1 := by decide
    have v1 : a 1 = 10 := by decide
    have v2 : a 2 = 101 := by decide
    have v3 : a 3 = 1100 := by decide
    have v4 : a 4 = 11101 := by decide
    interval_cases n <;> norm_num [zsmul_eq_mul, v0, v1, v2, v3, v4]
  · have hr := rec_rel n (by omega)
    simp only [if_pos (show 0 ≤ n by omega), Nat.sub_zero, zsmul_eq_mul,
      if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega)]
    norm_num
    linarith only [hr]

end Proof_a290070

theorem OMA.solution : type_of% @OMA.S_oeis_a290070.main :=
  ⟨gf_eq, rec_rel, a_eq_ref⟩
