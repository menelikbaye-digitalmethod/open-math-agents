import OMAStatements.S_oeis_a200039

-- Problem: A200039: Number of -n..n arrays x(0..2) of 3 elements with sum zero and with zeroth through 2nd differences all nonzero.
-- Upstream: formal-conjectures statements/oeis-a200039.lean:0 (declaration OMA.S_oeis_a200039.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: negation swaps the arrays with x(1) < 0 and those with x(1) > 0. An array with
-- x(1) > 0 is (p, q, -(p+q)), (-(p+q), p, q) or (-p, p+q, -q) with p, q >= 1 and p + q <= n,
-- and the conditions only exclude p = q in the first two forms. The pairs (p, q) correspond to
-- (p + q - 1, p - 1) with 0 <= p - 1 < p + q - 1 < n, so there are n(n-1)/2 of them, and n/2
-- of them have p = q. Hence a(n) = 2 (3 n(n-1)/2 - 2 (n/2)) = 3n^2 - 3n - 4 floor(n/2), which
-- gives both closed forms and the recurrence behind the g.f. (coefficient comparison).
open OMA.S_oeis_a200039 Finset in
theorem OMA.a200039_card (n : ℕ) : (a n : ℤ) = 3 * n ^ 2 - 3 * n - 4 * (n / 2 : ℕ) := by
  let G := goodSet n
  let T := (range n).sigma fun s => range s
  let H := G.filter (0 < ·.2.1)
  let K := H.filter (¬ 0 < ·.1)
  have e1 := card_filter_add_card_filter_not (s := G) (0 < ·.2.1)
  have e2 := card_filter_add_card_filter_not (s := H) (0 < ·.1)
  have e3 := card_filter_add_card_filter_not (s := K) (0 < ·.2.2)
  have e4 := card_filter_add_card_filter_not (s := T) fun x => x.1 = 2 * x.2 + 1
  have hT : #T * 2 = n * (n - 1) := by simp [T, sum_range_id_mul_two]
  have h0 : #(G.filter (¬ 0 < ·.2.1)) = #H := card_nbij' (- ·) (- ·)
    (by intro x; simp [G, H, goodSet]; omega) (by intro x; simp [G, H, goodSet]; omega)
    (by intro x; simp) (by intro x; simp)
  have h1 : #(H.filter (0 < ·.1)) = #(T.filter fun x => ¬ x.1 = 2 * x.2 + 1) :=
    card_nbij' (fun x => ⟨(x.1 + x.2.1 - 1).toNat, (x.1 - 1).toNat⟩)
      (fun y => ((y.2 : ℤ) + 1, (y.1 : ℤ) - y.2, -(y.1 : ℤ) - 1))
      (by intro x; simp [G, H, T, goodSet]; omega) (by intro x; simp [G, H, T, goodSet]; omega)
      (by intro x; simp [G, H, goodSet, Prod.ext_iff]; omega)
      (by intro x; simp [T, Sigma.ext_iff] <;> omega)
  have h2 : #(K.filter (0 < ·.2.2)) = #(T.filter fun x => ¬ x.1 = 2 * x.2 + 1) :=
    card_nbij' (fun x => ⟨(x.2.1 + x.2.2 - 1).toNat, (x.2.1 - 1).toNat⟩)
      (fun y => (-(y.1 : ℤ) - 1, (y.2 : ℤ) + 1, (y.1 : ℤ) - y.2))
      (by intro x; simp [G, H, K, T, goodSet]; omega) (by intro x; simp [G, H, K, T, goodSet]; omega)
      (by intro x; simp [G, H, K, goodSet, Prod.ext_iff]; omega)
      (by intro x; simp [T, Sigma.ext_iff] <;> omega)
  have h3 : #(K.filter (¬ 0 < ·.2.2)) = #T :=
    card_nbij' (fun x => ⟨(x.2.1 - 1).toNat, (-x.1 - 1).toNat⟩)
      (fun y => (-(y.2 : ℤ) - 1, (y.1 : ℤ) + 1, (y.2 : ℤ) - y.1))
      (by intro x; simp [G, H, K, T, goodSet]; omega) (by intro x; simp [G, H, K, T, goodSet]; omega)
      (by intro x; simp [G, H, K, goodSet, Prod.ext_iff]; omega)
      (by intro x; simp [T, Sigma.ext_iff] <;> omega)
  have h4 : #(T.filter fun x => x.1 = 2 * x.2 + 1) = #(range (n / 2)) :=
    card_nbij' (·.2) (fun k => ⟨2 * k + 1, k⟩) (by intro x; simp [T]; omega)
      (by intro x; simp [T]; omega) (by intro x; simp [Sigma.ext_iff]; omega) (by intro x; simp)
  simp only [G, H, K, T] at *
  rw [card_range, Nat.mul_sub_one] at *
  have := Nat.le_mul_self n
  have h : #(goodSet n) + 4 * (n / 2) + 3 * n = 3 * (n * n) := by omega
  have := congrArg (Nat.cast : ℕ → ℤ) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
  rw [show a n = #(goodSet n) from rfl]
  linear_combination this

open OMA.S_oeis_a200039 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a200039.main := by
  have hA := OMA.a200039_card
  have hQ : ∀ n : ℕ, (a n : ℚ) = 3 * (n : ℚ) ^ 2 - 3 * n - 4 * ((n / 2 : ℕ) : ℚ) := fun n => by
    rw [← Int.cast_natCast, hA n]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
  have hc : ∀ m, (a (m + 1) : ℚ) - (if 1 ≤ m then (a (m - 1 + 1) : ℚ) else 0) -
      (if 1 ≤ m then (a (m - 1 + 1) : ℚ) else 0) + (if 3 ≤ m then (a (m - 3 + 1) : ℚ) else 0) +
      (if 3 ≤ m then (a (m - 3 + 1) : ℚ) else 0) - (if 4 ≤ m then (a (m - 4 + 1) : ℚ) else 0) =
      (if 1 ≤ m then coeff (m - 1) (C (2 : ℚ)) else 0) +
        if 2 ≤ m then coeff (m - 2) (C (10 : ℚ)) else 0 := by
    intro m
    rcases Nat.lt_or_ge m 4 with hm | hm
    · interval_cases m <;> simp [hQ, coeff_C] <;> norm_num
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
      have hf : (j + 5) / 2 + 2 * ((j + 2) / 2) = 2 * ((j + 4) / 2) + (j + 1) / 2 := by omega
      have hf' : (((j + 5) / 2 : ℕ) : ℚ) + 2 * ((j + 2) / 2 : ℕ) = 2 * ((j + 4) / 2 : ℕ) + ((j + 1) / 2 : ℕ) := by
        exact_mod_cast hf
      simp only [show j + 4 - 1 + 1 = j + 4 by omega, show j + 4 - 3 + 1 = j + 2 by omega,
        show j + 4 - 4 + 1 = j + 1 by omega, coeff_C, hQ, if_pos (show 1 ≤ j + 4 by omega),
        if_pos (show 3 ≤ j + 4 by omega), if_pos (show 4 ≤ j + 4 by omega),
        if_pos (show 2 ≤ j + 4 by omega), if_neg (show ¬ j + 4 - 1 = 0 by omega),
        if_neg (show ¬ j + 4 - 2 = 0 by omega)]
      push_cast
      linear_combination (-4) * hf'
  refine ⟨?_, fun n _ ⟨m, hn⟩ => ?_, fun n _ ⟨m, hn⟩ => ?_⟩
  · rw [mul_assoc, show ((1 : ℚ⟦X⟧) - X) ^ 3 * (1 + X) = 1 - X ^ 1 - X ^ 1 + X ^ 3 + X ^ 3 - X ^ 4 by ring]
    rw [show (2 * X ^ 2 * (1 + 5 * X) : ℚ⟦X⟧) = X * (C 2 * X ^ 1 + C 10 * X ^ 2) by simp only [map_ofNat]; ring]
    congr 1
    ext m
    simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk,
      ]
    exact hc m
  · rw [hA, hn, show (m + m) / 2 = m by omega]
    push_cast
    ring
  · rw [hA, hn, show (2 * m + 1) / 2 = m by omega]
    push_cast
    ring
