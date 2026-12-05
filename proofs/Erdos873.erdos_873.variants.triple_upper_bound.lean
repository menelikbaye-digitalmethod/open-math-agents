import FormalConjectures.ErdosProblems.«873»

/-! Upper bound for triples (Erdős–Szemerédi).
Reused from the incumbent proof: the constant C = 4; s = X ^ (1/3) with 1 ≤ s and s ^ 3 = X; the gap inequality x ^ 3 ≤ lcm(x, y, z) * (z - x) ^ 3 for three
consecutive terms and its consequence x ≤ X ^ (1/3) * (z - x); the idea of a telescoping logarithmic increment, so that
every counted index forces a step of size about X ^ (-1/3) in the logarithm of a; the facts i ≤ a i and a (i + j) ≤ lcm < X,
used to make the counted set a filter of a finite range; and the passage of the cardinality to EReal.
New here: (1) the gap inequality comes from one divisibility, x y z ∣ l (y - x) (z - y) (z - x) (an explicit
Vandermonde identity for the three cofactors of l), with no gcd computations; (2) the telescoping sum and the truncated
logarithms are replaced by one induction on Nat.count for (1 + 1/s) ^ count ≤ a n * a (n + 1), which also carries the
bound X ^ 2; logarithms are taken only once, at the end. -/

theorem OMA.solution : type_of% @Erdos873.erdos_873.variants.triple_upper_bound := by
  classical
  refine ⟨4, by simp, fun a o m => (Filter.eventually_ge_atTop 1).mono fun X e => ?_⟩
  let l i := (Finset.range 3).lcm fun j => a (i + j)
  let P i := l i < X
  generalize r : X ^ (1 / 3 : ℝ) = s
  have S : 1 ≤ s := r ▸ Real.one_le_rpow e (by simp)
  have E : s ^ 3 = X := by rw [← r, ← Real.rpow_mul_natCast (by linarith)]; norm_num
  have M := m.monotone
  have O i := o.trans_le (M (Nat.zero_le i))
  have L i : 0 < l i := pos_of_ne_zero (by simp [l, (O _).ne'])
  have D i (j : Fin 3) : a (i + j) ∣ l i := Finset.dvd_lcm (by simp)
  have J i j (h : P i) := (Nat.cast_le.2 (Nat.le_of_dvd (L i) (D i j))).trans_lt h
  have G n : (1 + 1 / s) ^ n.count P ≤ X * X ∧ (1 + 1 / s) ^ n.count P ≤ a n * a (n + 1) := by
    induction n with
    | zero => exact ⟨by simp; nlinarith, by simp; exact_mod_cast Nat.mul_pos (O 0) (O 1)⟩
    | succ n i =>
    rw [Nat.count_succ]
    split_ifs with h
    · refine (and_iff_right_of_imp (·.trans (mul_le_mul (J n 1 h).le (J n 2 h).le (by simp) (by linarith)))).2 ?_
      grw [pow_succ, i.2, mul_rotate, mul_assoc]
      gcongr
      have ⟨p, _, A⟩ := exists_pos_add_of_lt' (m n.lt_add_one)
      have ⟨q, _, B⟩ := exists_pos_add_of_lt' (m (n + 1).lt_add_one)
      have ⟨u, (U : _ = a n * u)⟩ := D n 0
      have ⟨v, (V : _ = a (n + 1) * v)⟩ := D n 1
      have ⟨w, (W : _ = a (n + 1 + 1) * w)⟩ := D n 2
      simp only [← B, ← A] at V W ⊢
      zify at U V W
      have K : (a n * a n * a n : ℤ) ≤ l n * ((p + q) * (p + q) * (p + q)) := calc
        _ ≤ (a n * (a n + p) * (a n + p + q) : ℤ) := by gcongr <;> omega
        _ ≤ l n * (p * q * (p + q)) := Int.le_of_dvd (by have := L n; positivity)
          ⟨u * q - v * (p + q) + w * p, by
            linear_combination (a n + p) * (a n + p + q) * q * U - a n * (a n + p + q) * (p + q) * V + a n * (a n + p) * p * W⟩
        _ ≤ _ := by gcongr <;> omega
      have := le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (by
        grw [mul_pow, E, ← (show l n < X from h), pow_three', pow_three']; exact mod_cast K : (a n : ℝ) ^ 3 ≤ (s * (p + q)) ^ 3)
      push_cast
      field_simp
      linarith
    exact ⟨i.1, i.2.trans (by gcongr <;> exact M (by simp))⟩
  have g := Real.log_le_log (by positivity) (G ⌈X⌉₊).1
  simp [← sq] at g
  grw [← Real.le_log_one_add_of_nonneg (by positivity)] at g
  field_simp at g
  change ({i | P i}.encard : EReal) ≤ _
  rw [show {i | P i} = ((Finset.range ⌈X⌉₊).filter P : Set ℕ) by
    ext i; simp; exact fun h => Nat.lt_ceil.2 ((Nat.cast_le.2 m.le_apply).trans_lt (J i 0 h)),
    Set.encard_coe_eq_coe_finsetCard, ← Nat.count_eq_card_filter_range]
  exact EReal.coe_le_coe (x := (_ : ℕ)) (by nlinarith [Real.log_nonneg e])
