import OMAStatements.S_mo_210709

namespace OMA.P_mo_210709

open PowerSeries

/-! ### Identity (1) -/

lemma part1 (n : ℕ) (hn : 1 ≤ n) :
    (2 * n).choose n + (2 * n).choose (n - 1) =
      ∑ i ∈ Finset.range n, (4 * i + 3) * catalan i * catalan (n - i - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsum : ∀ i ∈ Finset.range (m + 1), (4 * i + 3) * catalan i * catalan (m + 1 - i - 1) =
      3 * (catalan i * catalan (m - i)) + 4 * (i * catalan i * catalan (m - i)) := by
    intro i _
    have : m + 1 - i - 1 = m - i := by omega
    rw [this]; ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcat : ∑ i ∈ Finset.range (m + 1), catalan i * catalan (m - i) = catalan (m + 1) := by
    rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (m - i))]
  have hrefl : ∑ i ∈ Finset.range (m + 1), i * catalan i * catalan (m - i) =
      ∑ i ∈ Finset.range (m + 1), (m - i) * catalan i * catalan (m - i) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : m + 1 - 1 - i = m - i := by omega
    have h2 : m - (m - i) = i := by omega
    rw [h1, h2]; ring
  have h2S : 2 * ∑ i ∈ Finset.range (m + 1), i * catalan i * catalan (m - i) =
      m * catalan (m + 1) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hrefl]
    rw [← Finset.sum_add_distrib, ← hcat, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    have : i + (m - i) = m := by omega
    calc i * catalan i * catalan (m - i) + (m - i) * catalan i * catalan (m - i)
        = (i + (m - i)) * (catalan i * catalan (m - i)) := by ring
      _ = m * (catalan i * catalan (m - i)) := by rw [this]
  rw [hcat]
  -- LHS = choose (2m+3) (m+1) = (2m+3) * catalan (m+1)
  have hpascal : (2 * (m + 1)).choose (m + 1) + (2 * (m + 1)).choose (m + 1 - 1) =
      (2 * m + 3).choose (m + 1) := by
    have e1 : 2 * (m + 1) = 2 * m + 2 := by ring
    have e2 : m + 1 - 1 = m := by omega
    rw [e1, e2, show 2 * m + 3 = (2 * m + 2) + 1 by ring, Nat.choose_succ_succ (2 * m + 2) m]
    ring
  have hc : (m + 2) * catalan (m + 1) = (2 * m + 2).choose (m + 1) := by
    have := succ_mul_catalan_eq_centralBinom (m + 1)
    rw [Nat.centralBinom] at this
    rw [show 2 * (m + 1) = 2 * m + 2 by ring] at this
    rw [← this]
  have hsm := Nat.add_one_mul_choose_eq (2 * m + 2) (m + 1)
  have hsym : (2 * m + 2 + 1).choose (m + 1 + 1) = (2 * m + 3).choose (m + 1) := by
    rw [show 2 * m + 2 + 1 = 2 * m + 3 by ring]
    exact Nat.choose_symm_of_eq_add (by ring)
  rw [hsym] at hsm
  rw [hpascal]
  have key : (2 * m + 3).choose (m + 1) * (m + 2) = ((2 * m + 3) * catalan (m + 1)) * (m + 2) := by
    calc (2 * m + 3).choose (m + 1) * (m + 2) = (2 * m + 2 + 1) * (2 * m + 2).choose (m + 1) := by
          rw [hsm]
      _ = ((2 * m + 3) * catalan (m + 1)) * (m + 2) := by rw [← hc]; ring
  have hval := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + 2) key
  rw [hval]
  calc (2 * m + 3) * catalan (m + 1) = 3 * catalan (m + 1) + 2 * (m * catalan (m + 1)) := by ring
    _ = 3 * catalan (m + 1) + 2 * (2 * ∑ i ∈ Finset.range (m + 1), i * catalan i * catalan (m - i)) := by
          rw [h2S]
    _ = 3 * catalan (m + 1) + 4 * ∑ i ∈ Finset.range (m + 1), i * catalan i * catalan (m - i) := by
          ring

/-! ### Identity (2) -/

/-- Coefficients of powers of the Catalan series. -/
noncomputable def a (r N : ℕ) : ℕ := coeff N (catalanSeries ^ r)

/-- Ballot numbers in difference form. -/
def B (r : ℕ) : ℕ → ℤ
  | 0 => 1
  | N + 1 => ((2 * N + r + 1).choose (N + 1) : ℤ) - ((2 * N + r + 1).choose N : ℤ)

lemma pow_rec (r : ℕ) : catalanSeries ^ (r + 1) = catalanSeries ^ r + X * catalanSeries ^ (r + 2) := by
  have h := catalanSeries_sq_mul_X_add_one
  calc catalanSeries ^ (r + 1) = catalanSeries ^ r * catalanSeries := pow_succ _ _
    _ = catalanSeries ^ r * (catalanSeries ^ 2 * X + 1) := by rw [h]
    _ = catalanSeries ^ r + X * catalanSeries ^ (r + 2) := by ring

lemma a_zero (r : ℕ) : a r 0 = 1 := by
  unfold a
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, catalanSeries_constantCoeff, one_pow]

lemma a_rec (r N : ℕ) : a (r + 1) (N + 1) = a r (N + 1) + a (r + 2) N := by
  unfold a
  rw [pow_rec, map_add, coeff_succ_X_mul]

lemma a_eq_B : ∀ N r, (a r N : ℤ) = B r N := by
  intro N
  induction N with
  | zero => intro r; simp [a_zero, B]
  | succ N ih =>
    intro r
    induction r with
    | zero =>
      have h0 : a 0 (N + 1) = 0 := by
        unfold a; simp [coeff_one]
      rw [h0, B]
      have : (2 * N + 0 + 1).choose (N + 1) = (2 * N + 0 + 1).choose N := by
        rw [show 2 * N + 0 + 1 = 2 * N + 1 by ring]; exact Nat.choose_symm_half N
      rw [this]; simp
    | succ r ihr =>
      rw [a_rec, Nat.cast_add, ihr, ih (r + 2)]
      cases N with
      | zero =>
        simp only [B]
        simp [Nat.choose_one_right]
      | succ N =>
        simp only [B]
        have e1 : 2 * (N + 1) + (r + 1) + 1 = (2 * N + r + 3) + 1 := by ring
        have e2 : 2 * (N + 1) + r + 1 = 2 * N + r + 3 := by ring
        have e3 : 2 * N + (r + 2) + 1 = 2 * N + r + 3 := by ring
        rw [e1, e2, e3, Nat.choose_succ_succ (2 * N + r + 3) (N + 1),
          Nat.choose_succ_succ (2 * N + r + 3) N]
        push_cast
        ring

lemma ballot_odd (j t : ℕ) :
    ((B (2 * j + 1) t : ℤ) : ℚ) =
      ((2 * j + 1 : ℕ) : ℚ) / ((t + 2 * j + 1 : ℕ) : ℚ) *
        ((2 * (j + t)).choose (t + 2 * j) : ℚ) := by
  cases t with
  | zero =>
    simp only [B]
    have : (2 * (j + 0)).choose (0 + 2 * j) = 1 := by
      rw [show 2 * (j + 0) = 0 + 2 * j by ring]; exact Nat.choose_self _
    rw [this, show 0 + 2 * j + 1 = 2 * j + 1 by ring]
    have hpos : ((2 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    simp
  | succ s =>
    simp only [B]
    set M := 2 * s + (2 * j + 1) + 1 with hM
    have hM' : 2 * (j + (s + 1)) = M := by rw [hM]; ring
    have hsym : M.choose (s + 1 + 2 * j) = M.choose (s + 1) :=
      Nat.choose_symm_of_eq_add (by rw [hM]; ring)
    rw [hM', hsym]
    have hrel := Nat.choose_succ_right_eq M s
    have hMs : M - s = s + 2 * j + 2 := by rw [hM]; omega
    rw [hMs] at hrel
    have hrelQ : ((M.choose (s + 1) : ℕ) : ℚ) * ((s + 1 : ℕ) : ℚ) =
        ((M.choose s : ℕ) : ℚ) * ((s + 2 * j + 2 : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hrel]
    have hpos : ((s + 1 + 2 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hpos2 : ((s + 2 * j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at hrelQ hpos hpos2 ⊢
    field_simp
    have : (s : ℚ) + 1 + 2 * j + 1 = s + 2 * j + 2 := by ring
    rw [this]
    linear_combination hrelQ

lemma ballot_even (j u : ℕ) :
    ((B (2 * j + 2) u : ℤ) : ℚ) =
      ((j + 1 : ℕ) : ℚ) / ((j + 1 + u : ℕ) : ℚ) *
        ((2 * (j + 1 + u)).choose ((j + 1 + u) + (j + 1)) : ℚ) := by
  cases u with
  | zero =>
    simp only [B]
    have : (2 * (j + 1 + 0)).choose ((j + 1 + 0) + (j + 1)) = 1 := by
      rw [show 2 * (j + 1 + 0) = (j + 1 + 0) + (j + 1) by ring]; exact Nat.choose_self _
    rw [this]
    have hpos : ((j + 1 + 0 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at hpos ⊢
    field_simp
    simp
  | succ s =>
    simp only [B]
    set M := 2 * s + (2 * j + 2) + 1 with hM
    have hM' : 2 * (j + 1 + (s + 1)) = M + 1 := by rw [hM]; ring
    have hsym : (M + 1).choose ((j + 1 + (s + 1)) + (j + 1)) = (M + 1).choose (s + 1) :=
      Nat.choose_symm_of_eq_add (by rw [hM]; ring)
    rw [hM', hsym]
    have hrel := Nat.choose_succ_right_eq M s
    have hMs : M - s = s + 2 * j + 3 := by rw [hM]; omega
    rw [hMs] at hrel
    have hrel2 := Nat.choose_mul_succ_eq M (s + 1)
    have hMs2 : M + 1 - (s + 1) = s + 2 * j + 3 := by rw [hM]; omega
    rw [hMs2] at hrel2
    have hrelQ : ((M.choose (s + 1) : ℕ) : ℚ) * ((s + 1 : ℕ) : ℚ) =
        ((M.choose s : ℕ) : ℚ) * ((s + 2 * j + 3 : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hrel]
    have hrelQ2 : ((M.choose (s + 1) : ℕ) : ℚ) * ((M + 1 : ℕ) : ℚ) =
        (((M + 1).choose (s + 1) : ℕ) : ℚ) * ((s + 2 * j + 3 : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hrel2]
    have hpos : ((j + 1 + (s + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    have hpos2 : ((s + 2 * j + 3 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hM] at hrelQ hrelQ2
    push_cast at hrelQ hrelQ2 hpos hpos2 ⊢
    field_simp
    nlinarith [hrelQ, hrelQ2]

lemma part2 (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k) (hk : k ≤ 2 * n - 1) :
    ((k - n + 1 : ℕ) : ℚ) / n * ((2 * n).choose (k + 1) : ℚ) =
      ∑ i ∈ Finset.range (2 * n - k),
        ((2 * k - 2 * n + 1 : ℕ) : ℚ) / ((k - i : ℕ) : ℚ) *
          ((2 * (n - i - 1)).choose (k - i - 1) : ℚ) * (catalan i : ℚ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, n = j + 1 + u := ⟨n - j - 1, by omega⟩
  -- left side is a ballot number
  have hL : ((j + 1 + u + j - (j + 1 + u) + 1 : ℕ) : ℚ) / ((j + 1 + u : ℕ) : ℚ) *
      ((2 * (j + 1 + u)).choose (j + 1 + u + j + 1) : ℚ) = ((B (2 * j + 2) u : ℤ) : ℚ) := by
    rw [ballot_even]
    have e1 : j + 1 + u + j - (j + 1 + u) + 1 = j + 1 := by omega
    have e2 : j + 1 + u + j + 1 = (j + 1 + u) + (j + 1) := by ring
    rw [e1, e2]
  rw [hL, ← a_eq_B]
  have hrange : 2 * (j + 1 + u) - (j + 1 + u + j) = u + 1 := by omega
  rw [hrange]
  -- expand the coefficient as a convolution
  have hconv : (a (2 * j + 2) u : ℚ) =
      ∑ i ∈ Finset.range (u + 1), (catalan i : ℚ) * (a (2 * j + 1) (u - i) : ℚ) := by
    unfold a
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, pow_succ', coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q =>
        coeff p catalanSeries * coeff q (catalanSeries ^ (2 * j + 1)))]
    push_cast
    simp [catalanSeries_coeff]
  have hnat : ((a (2 * j + 2) u : ℤ) : ℚ) = (a (2 * j + 2) u : ℚ) := by push_cast; rfl
  rw [hnat, hconv]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  have hb : (a (2 * j + 1) (u - i) : ℚ) = ((B (2 * j + 1) (u - i) : ℤ) : ℚ) := by
    rw [← a_eq_B]; push_cast; rfl
  rw [hb, ballot_odd]
  have f1 : 2 * (j + 1 + u + j) - 2 * (j + 1 + u) + 1 = 2 * j + 1 := by omega
  have f2 : j + 1 + u + j - i = u - i + 2 * j + 1 := by omega
  have f3 : 2 * (j + 1 + u - i - 1) = 2 * (j + (u - i)) := by omega
  have f4 : j + 1 + u + j - i - 1 = u - i + 2 * j := by omega
  rw [f1, f4, f2, f3]
  ring

theorem solution_main :
    (∀ n : ℕ, 1 ≤ n →
      (2 * n).choose n + (2 * n).choose (n - 1) =
        ∑ i ∈ Finset.range n, (4 * i + 3) * catalan i * catalan (n - i - 1)) ∧
    (∀ n k : ℕ, 1 ≤ n → n ≤ k → k ≤ 2 * n - 1 →
      ((k - n + 1 : ℕ) : ℚ) / n * ((2 * n).choose (k + 1) : ℚ) =
        ∑ i ∈ Finset.range (2 * n - k),
          ((2 * k - 2 * n + 1 : ℕ) : ℚ) / ((k - i : ℕ) : ℚ) *
            ((2 * (n - i - 1)).choose (k - i - 1) : ℚ) * (catalan i : ℚ)) :=
  ⟨part1, part2⟩

end OMA.P_mo_210709

theorem OMA.solution : type_of% @OMA.S_mo_210709.main := OMA.P_mo_210709.solution_main
