import OMAStatements.S_oeis_a185087

section Proof

private def g (m k : ℕ) : ℚ :=
  if k ≤ m / 2 then (Nat.choose (m - k) k : ℚ) * (catalan (k + 1) : ℚ) else 0

private def f (n k : ℕ) : ℚ :=
  if k = 0 ∨ n < 2 * k then 0
  else if 2 * k = n then -((n : ℚ) + 4) * (catalan (k + 1) : ℚ)
  else
    -((4 * (k : ℚ) + 2) * ((n : ℚ) - 2) *
      (Nat.choose (n - k - 2) (k - 1) : ℚ) * (catalan k : ℚ)) /
      ((n : ℚ) - 2 * (k : ℚ))

private lemma b {m k : ℕ} (h : k ≤ m / 2) :
    g m k = (Nat.choose (m - k) k : ℚ) * (catalan (k + 1) : ℚ) := by
  simp [g, h]

private lemma c {m k : ℕ} (h : m / 2 < k) :
    g m k = 0 := by
  simp [g, show ¬ (k ≤ m / 2) by omega]

private lemma p (n : ℕ) : f n 0 = 0 := by
  simp [f]

private lemma i {n k : ℕ} (h : n < 2 * k) : f n k = 0 := by
  simp [f, h]

private lemma s {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k = n) :
    f n k = -((n : ℚ) + 4) * (catalan (k + 1) : ℚ) := by
  simp [f, show ¬ k = 0 by omega, h]

private lemma j {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k < n) :
    f n k =
      -((4 * (k : ℚ) + 2) * ((n : ℚ) - 2) *
        (Nat.choose (n - k - 2) (k - 1) : ℚ) * (catalan k : ℚ)) /
        ((n : ℚ) - 2 * (k : ℚ)) := by
  simp [f, show ¬ k = 0 by omega, show ¬ n < 2 * k by omega, show 2 * k ≠ n by omega]

private lemma d (m : ℕ) :
    (catalan (m + 1) : ℚ) = (4 * (m : ℚ) + 2) * (catalan m : ℚ) / ((m : ℚ) + 2) := by
  have V : (m + 1) * catalan m = m.centralBinom := succ_mul_catalan_eq_centralBinom m
  have Z : (m + 2) * catalan (m + 1) = (m + 1).centralBinom :=
    succ_mul_catalan_eq_centralBinom (m + 1)
  have h3 : (m + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom :=
    Nat.succ_mul_centralBinom_succ m
  have N : (m + 1) * ((m + 2) * catalan (m + 1)) = (m + 1) * ((4 * m + 2) * catalan m) := by
    rw [Z, h3, ← V]
    ring
  have r : ((m : ℚ) + 1) * (((m : ℚ) + 2) * (catalan (m + 1) : ℚ)) =
      ((m : ℚ) + 1) * ((4 * (m : ℚ) + 2) * (catalan m : ℚ)) := by
    exact_mod_cast N
  have W : (m : ℚ) + 1 ≠ 0 := by positivity
  have E := mul_left_cancel₀ W r
  rw [eq_div_iff (by positivity)]
  linarith

private lemma e {m n : ℕ} (hm : m ≤ n) :
    (OMA.S_oeis_a185087.a m : ℚ) = ∑ k ∈ Finset.range (n / 2 + 2), g m k := by
  unfold OMA.S_oeis_a185087.a
  push_cast
  have V :
      (∑ k ∈ Finset.range (m / 2 + 1), (Nat.choose (m - k) k : ℚ) * (catalan (k + 1) : ℚ)) =
        ∑ k ∈ Finset.range (m / 2 + 1), g m k :=
    Finset.sum_congr rfl fun k hk =>
      (b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm
  rw [V]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hknot => ?_
  rw [Finset.mem_range] at hk hknot
  exact c (by omega)

private lemma F (n k : ℕ) (hn : 3 ≤ n) :
    ((n : ℚ) + 4) * g n k -
      (2 * (n : ℚ) + 5) * g (n - 1) k -
      3 * ((n : ℚ) + 1) * g (n - 2) k +
      2 * (2 * (n : ℚ) - 1) * g (n - 3) k =
    f n (k + 1) - f n k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [b (by omega), b (by omega), b (by omega), b (by omega),
      p, j (by omega) (by omega)]
    rw [show (1 : ℕ) - 1 = 0 by rfl, show catalan 1 = 1 by simp [catalan_succ]]
    simp only [Nat.choose_zero_right]
    have t : (n : ℚ) - 2 ≠ 0 := by
      have : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    push_cast
    field_simp [t]
    ring
  · have l : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rcases lt_trichotomy n (2 * k) with hlt | heq | hgt
    · rw [c (by omega), c (by omega), c (by omega),
        c (by omega), i (by omega), i (by omega)]
      ring
    · subst heq
      rw [b (by omega), c (by omega), c (by omega),
        c (by omega), i (by omega), s l rfl]
      rw [show 2 * k - k = k by omega, Nat.choose_self]
      push_cast
      ring
    · by_cases h2k1 : n = 2 * k + 1
      · subst h2k1
        rw [b (by omega), b (by omega), c (by omega),
          c (by omega), i (by omega), j l (by omega)]
        rw [show 2 * k + 1 - k - 2 = k - 1 by omega,
          show 2 * k + 1 - k = k + 1 by omega,
          show 2 * k + 1 - 1 - k = k by omega,
          Nat.choose_succ_self_right k, Nat.choose_self, Nat.choose_self, d k]
        have o : (k : ℚ) + 2 ≠ 0 := by positivity
        have t : (2 * (k : ℚ) + 1 - 2 * (k : ℚ)) ≠ 0 := by
          intro h
          linarith
        push_cast
        field_simp [o, t]
        ring
      · by_cases h2k2 : n = 2 * k + 2
        · subst h2k2
          have J : k.choose (k - 1) = k := by
            have := Nat.choose_succ_self_right (k - 1)
            rwa [Nat.sub_add_cancel l] at this
          have B : (k + 1) * (k + 2) = (k + 2).choose k * 2 := by
            have E := Nat.choose_mul_succ_eq (k + 1) k
            have O : k + 1 + 1 - k = 2 := by omega
            rw [Nat.add_assoc, O, Nat.choose_succ_self_right k] at E
            exact E
          have P : ((k + 2).choose k : ℚ) = ((k : ℚ) + 1) * ((k : ℚ) + 2) / 2 := by
            have r : ((k : ℚ) + 1) * ((k : ℚ) + 2) = ((k + 2).choose k : ℚ) * 2 := by
              exact_mod_cast B
            linarith
          rw [b (by omega), b (by omega), b (by omega),
            c (by omega), s (by omega) (by omega), j l (by omega)]
          rw [show 2 * k + 2 - k - 2 = k by omega,
            show 2 * k + 2 - k = k + 2 by omega,
            show 2 * k + 2 - 1 - k = k + 1 by omega,
            show 2 * k + 2 - 2 - k = k by omega,
            Nat.choose_succ_self_right k, Nat.choose_self, J]
          push_cast
          rw [P, d (k + 1), d k]
          have o : (k : ℚ) + 2 ≠ 0 := by positivity
          have I : ((k + 1 : ℕ) : ℚ) + 2 ≠ 0 := by positivity
          have t : (2 * (k : ℚ) + 2 - 2 * (k : ℚ)) ≠ 0 := by
            intro h
            linarith
          push_cast
          field_simp [o, I, t]
          ring
        · have Y : 2 * k + 3 ≤ n := by omega
          set a : ℕ := n - k - 3 with ha_def
          have K : k ≤ a := by omega
          have a0 : (k : ℚ) ≤ a := by exact_mod_cast K
          have C : a.choose k * k = a.choose (k - 1) * (a + 1 - k) := by
            have := Nat.choose_succ_right_eq a (k - 1)
            rwa [Nat.sub_add_cancel l, show a - (k - 1) = a + 1 - k by omega] at this
          have x : (a + 1) * a.choose (k - 1) = (a + 1).choose k * k := by
            have := Nat.add_one_mul_choose_eq a (k - 1)
            rwa [Nat.sub_add_cancel l] at this
          have y : (a + 1).choose k * (a + 2) = (a + 2).choose k * (a + 2 - k) := by
            simpa [Nat.add_assoc] using Nat.choose_mul_succ_eq (a + 1) k
          have z : (a + 2).choose k * (a + 3) = (a + 3).choose k * (a + 3 - k) := by
            simpa [Nat.add_assoc] using Nat.choose_mul_succ_eq (a + 2) k
          have A : a.choose (k - 1) * (a + 1) = (a + 1).choose (k - 1) * (a + 2 - k) := by
            have := Nat.choose_mul_succ_eq a (k - 1)
            rwa [show a + 1 - (k - 1) = a + 2 - k by omega] at this
          have w : (k : ℚ) ≠ 0 := by
            have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast l
            linarith
          have q : (a : ℚ) + 2 - (k : ℚ) ≠ 0 := by linarith
          have v : (a : ℚ) + 3 - (k : ℚ) ≠ 0 := by linarith
          have o : (k : ℚ) + 2 ≠ 0 := by positivity
          have G : (n : ℚ) = (a : ℚ) + (k : ℚ) + 3 := by
            have : n = a + k + 3 := by omega
            exact_mod_cast this
          have X : (a.choose k : ℚ) =
              (a.choose (k - 1) : ℚ) * ((a : ℚ) + 1 - (k : ℚ)) / (k : ℚ) := by
            have r : (a.choose k : ℚ) * (k : ℚ) =
                (a.choose (k - 1) : ℚ) * ((a : ℚ) + 1 - (k : ℚ)) := by
              have u : k ≤ a + 1 := by omega
              have := congrArg (Nat.cast (R := ℚ)) C
              push_cast [u] at this
              exact this
            rw [eq_div_iff w]
            exact r
          have Q : ((a + 1).choose k : ℚ) =
              ((a : ℚ) + 1) * (a.choose (k - 1) : ℚ) / (k : ℚ) := by
            have r : ((a : ℚ) + 1) * (a.choose (k - 1) : ℚ) =
                ((a + 1).choose k : ℚ) * (k : ℚ) := by exact_mod_cast x
            rw [eq_div_iff w]
            exact r.symm
          have S : ((a + 2).choose k : ℚ) =
              ((a + 1).choose k : ℚ) * ((a : ℚ) + 2) / ((a : ℚ) + 2 - (k : ℚ)) := by
            have r : ((a + 1).choose k : ℚ) * ((a : ℚ) + 2) =
                ((a + 2).choose k : ℚ) * ((a : ℚ) + 2 - (k : ℚ)) := by
              have u : k ≤ a + 2 := by omega
              have := congrArg (Nat.cast (R := ℚ)) y
              push_cast [u] at this
              exact this
            rw [eq_div_iff q]
            exact r.symm
          have T : ((a + 3).choose k : ℚ) =
              ((a + 2).choose k : ℚ) * ((a : ℚ) + 3) / ((a : ℚ) + 3 - (k : ℚ)) := by
            have r : ((a + 2).choose k : ℚ) * ((a : ℚ) + 3) =
                ((a + 3).choose k : ℚ) * ((a : ℚ) + 3 - (k : ℚ)) := by
              have u : k ≤ a + 3 := by omega
              have := congrArg (Nat.cast (R := ℚ)) z
              push_cast [u] at this
              exact this
            rw [eq_div_iff v]
            exact r.symm
          have U : ((a + 1).choose (k - 1) : ℚ) =
              (a.choose (k - 1) : ℚ) * ((a : ℚ) + 1) / ((a : ℚ) + 2 - (k : ℚ)) := by
            have r : (a.choose (k - 1) : ℚ) * ((a : ℚ) + 1) =
                ((a + 1).choose (k - 1) : ℚ) * ((a : ℚ) + 2 - (k : ℚ)) := by
              have u : k ≤ a + 2 := by omega
              have := congrArg (Nat.cast (R := ℚ)) A
              push_cast [u] at this
              exact this
            rw [eq_div_iff q]
            exact r.symm
          rw [b (by omega), b (by omega), b (by omega),
            b (by omega), j (by omega) (by omega), j l (by omega)]
          rw [show n - k - 2 = a + 1 by omega,
            show n - k = a + 3 by omega,
            show n - 1 - k = a + 2 by omega,
            show n - 2 - k = a + 1 by omega,
            show n - 3 - k = a by omega,
            show n - (k + 1) - 2 = a by omega,
            show k + 1 - 1 = k by omega]
          rw [T, S, Q, X, U, d k, G]
          push_cast
          have H : (a : ℚ) + 1 - (k : ℚ) ≠ 0 := by linarith
          have L : ((a : ℚ) + (k : ℚ) + 3 - 2 * (k : ℚ)) = (a : ℚ) + 3 - (k : ℚ) := by ring
          have M : ((a : ℚ) + (k : ℚ) + 3 - 2 * ((k : ℚ) + 1)) = (a : ℚ) + 1 - (k : ℚ) := by ring
          have D : 3 + (a : ℚ) - (k : ℚ) ≠ 0 := by linarith
          rw [L, M]
          field_simp [w, H, q, v, D, o]
          ring

end Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a185087.main := by
  intro n hn
  qify
  rw [e le_rfl, e (n.sub_le 1), e (n.sub_le 2),
    e (n.sub_le 3)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun k _ => F n k hn, Finset.sum_range_sub (f n),
    p, i (by omega), sub_zero]
