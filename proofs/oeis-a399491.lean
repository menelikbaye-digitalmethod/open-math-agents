import OMAStatements.S_oeis_a399491

/-!
The conjecture was posed by Chai Wah Wu in OEIS A399491.
Original formal proof credit: @Squee451. The proof was found with Claude
(claude-fable-5-2) and Codex, and the Lean text was written by Codex.

A positive fundamental solution has y < 2n² + 1. If y is larger than n,
it is a square partner below the cubic bound. If y is smaller than n,
reflection by the norm-one unit gives such a partner instead. Both cases
can use the same integer formulation of minimality.
-/

open OMA.S_oeis_a399491

private theorem least_partner_int (n : ℕ)
    (h : IsLeast {m : ℕ | n < m ∧ IsSquare ((n ^ 2 + 1) * (m ^ 2 + 1))}
      (4 * n ^ 3 + 3 * n)) {m w : ℤ} (hm : (n : ℤ) < m)
    (hw : w ^ 2 = ((n : ℤ) ^ 2 + 1) * (m ^ 2 + 1)) :
    4 * (n : ℤ) ^ 3 + 3 * n ≤ m := by
  lift m to ℕ using (show 0 ≤ m by omega)
  have hsq : w.natAbs ^ 2 = (n ^ 2 + 1) * (m ^ 2 + 1) := by
    exact_mod_cast (show (w.natAbs : ℤ) ^ 2 = ((n : ℤ) ^ 2 + 1) * ((m : ℤ) ^ 2 + 1) by
      rw [Int.natAbs_sq, hw])
  have hnm : n < m := by exact_mod_cast hm
  exact_mod_cast h.2 ⟨hnm, w.natAbs, by simpa only [pow_two] using hsq.symm⟩

private theorem y_eq {n x y : ℤ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (heq : x ^ 2 = (n ^ 2 + 1) * (y ^ 2 + 1))
    (hred : (2 * n ^ 2 + 1) * y < 2 * n * x)
    (hmin : ∀ {m w : ℤ}, n < m → w ^ 2 = (n ^ 2 + 1) * (m ^ 2 + 1) →
      4 * n ^ 3 + 3 * n ≤ m) : y = n := by
  by_contra hne
  have hn0 : 0 ≤ n := by omega
  have hn3 := mul_le_mul_of_nonneg_left hn (sq_nonneg n)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlow : n * y + 1 < x := by
      have hdiff : 0 < (n - y) ^ 2 := sq_pos_of_ne_zero (by omega)
      apply (sq_lt_sq₀ (by positivity) hx).mp
      nlinarith only [heq, hdiff]
    have hhigh : x ≤ n ^ 2 + 1 := by
      apply (sq_le_sq₀ hx (by positivity)).mp
      rw [heq, pow_two (n ^ 2 + 1)]
      gcongr
    let m := 2 * n * x - (2 * n ^ 2 + 1) * y
    let w := (2 * n ^ 2 + 1) * x - (n ^ 2 + 1) * 2 * n * y
    have hm : n < m := by
      dsimp [m]
      have := mul_le_mul_of_nonneg_left (show n * y + 2 ≤ x by omega)
        (show 0 ≤ 2 * n by positivity)
      nlinarith only [this, hlt, hn]
    have hw : w ^ 2 = (n ^ 2 + 1) * (m ^ 2 + 1) := calc
      _ = (n ^ 2 + 1) * m ^ 2 + (x ^ 2 - (n ^ 2 + 1) * y ^ 2) := by dsimp [w, m]; ring
      _ = _ := by rw [heq]; ring
    have := hmin hm hw
    dsimp [m] at this
    nlinarith only [this, hn, hn3, mul_nonneg (show 0 ≤ 2 * n ^ 2 + 1 by positivity) hy,
      mul_le_mul_of_nonneg_left hhigh (show 0 ≤ 2 * n by positivity)]
  · have hsq := (sq_lt_sq₀ (by positivity) (by positivity)).2 hred
    have hmul := congrArg (fun z : ℤ => (2 * n) ^ 2 * z) heq
    have hbound : y < 2 * n ^ 2 + 1 := (sq_lt_sq₀ hy (by positivity)).mp (by
      nlinarith only [hsq, hmul])
    nlinarith only [hbound, hmin hgt heq, hn3, hn]

theorem OMA.solution : type_of% @OMA.S_oeis_a399491.main := by
  intro n hn hleast
  refine ⟨(n ^ 2 + 1, n), ⟨by positivity, by omega, by ring, by nlinarith⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy, heq, hred⟩
  have hy' : y = n := by
    exact_mod_cast y_eq (n := (n : ℤ)) (x := (x : ℤ)) (y := (y : ℤ))
      (by exact_mod_cast hn) (by positivity) (by positivity)
      (by exact_mod_cast heq) (by exact_mod_cast hred) (least_partner_int n hleast)
  subst y
  refine Prod.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ?_) rfl
  simpa only [pow_two] using heq
