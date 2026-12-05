import OMAReductions.R_Erdos677_erdos_677_R2

-- Reduction Erdos677.erdos_677.R2.H1.R1 of Erdős Problem 677
-- Credit: @phase-shift-lab
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Erdős 677, windows of length 3 (step H1 of reduction R2), reduced to two cubic Thue equations.

If `lcm(m+1, m+2, m+3) = lcm(n+1, n+2, n+3)` with `m ≥ n + 3`, then `P(b) = 2 P(a)` with `b = m+1`
even and `a = n+1` odd (`P(x) = x(x+1)(x+2)`), so `X = m+2` (odd) and `Y = n+2` (even) satisfy
`X³ - X = 2(Y³ - Y)` and `Y + 3 ≤ X`. With `d = gcd(X, Y)`, `X = d u`, `Y = d v`, one gets
`X < 2Y`, `d² (2v³ - u³) = 2v - u`, so `q = 2v³ - u³` is positive, divides `6 v³`, is coprime to
`v` and odd: `q = 1` or `q = 3`. These are the Thue equations `u³ + 1 = 2v³` and `u³ + 3 = 2v³`.
The solutions given by H1 and H2, `(1, 1)` and `(5, 4)`, give `X = Y` or the gap-one pair (3..5, 4..6).

* H1: `u³ + 1 = 2v³` has only `u = v = 1` (the case `y = 1` of the classical fact that
  `x³ + y³ = 2z³` has no solution in distinct positive integers; not formalized here).
* H2: `u³ + 3 = 2v³` has only `u = 5`, `v = 4`. This is an unproved hypothesis here; an exact
  computer search found no other solution with `v ≤ 2·10⁶` (evidence only, not used in the proof).
-/

namespace OMA.R_Erdos677_erdos_677_R2_H1_R1

/-- `u³ + 1 = 2 v³` in natural numbers only for `u = v = 1`. -/
def H1 : Prop :=
  ∀ u v : ℕ, u ^ 3 + 1 = 2 * v ^ 3 → u = 1 ∧ v = 1

/-- `u³ + 3 = 2 v³` in natural numbers only for `u = 5`, `v = 4`. -/
def H2 : Prop :=
  ∀ u v : ℕ, u ^ 3 + 3 = 2 * v ^ 3 → u = 5 ∧ v = 4


lemma lcmInterval_three (n : ℕ) :
    Finset.lcmInterval n 3 = Nat.lcm (n + 1) (Nat.lcm (n + 2) (n + 3)) := by
  have hs : Finset.Ioc n (n + 3) = {n + 1, n + 2, n + 3} := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
  simp only [Finset.lcmInterval, hs, Finset.lcm_insert, Finset.lcm_singleton, id, normalize_eq]
  rfl

/-- `gcd(n+1, 2) · lcm(n+1, n+2, n+3) = (n+1)(n+2)(n+3)`. -/
lemma window3 (n : ℕ) :
    Nat.gcd (n + 1) 2 * Nat.lcm (n + 1) (Nat.lcm (n + 2) (n + 3)) = (n + 1) * (n + 2) * (n + 3) := by
  have hY : Nat.lcm (n + 2) (n + 3) = (n + 2) * (n + 3) := by
    apply Nat.Coprime.lcm_eq_mul
    rw [show n + 3 = (n + 2) + 1 by ring]
    exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  rw [hY]
  have hg : Nat.gcd (n + 1) ((n + 2) * (n + 3)) = Nat.gcd (n + 1) 2 := by
    rw [show (n + 2) * (n + 3) = 2 + (n + 4) * (n + 1) by ring, Nat.gcd_add_mul_right_right]
  have := Nat.gcd_mul_lcm (n + 1) ((n + 2) * (n + 3))
  rw [hg] at this
  rw [this]; ring

lemma gcd_two (x : ℕ) : Nat.gcd x 2 = 1 ∨ Nat.gcd x 2 = 2 :=
  (Nat.dvd_prime Nat.prime_two).1 (Nat.gcd_dvd_right _ _)

lemma q13 (q : ℤ) (h0 : 0 < q) (h6 : q ∣ 6) (hodd : q % 2 = 1) : q = 1 ∨ q = 3 := by
  have hle : q ≤ 6 := Int.le_of_dvd (by norm_num) h6
  interval_cases q <;> omega

/-- The arithmetic core: no solution of `X³ - X = 2(Y³ - Y)` with `X` odd, `Y` even, `X ≥ Y + 3`. -/
lemma core (T1 : ∀ u v : ℕ, u ^ 3 + 1 = 2 * v ^ 3 → u = 1 ∧ v = 1)
    (T3 : ∀ u v : ℕ, u ^ 3 + 3 = 2 * v ^ 3 → u = 5 ∧ v = 4) (X Y : ℕ)
    (hXo : X % 2 = 1) (hYe : Y % 2 = 0) (hYpos : 2 ≤ Y) (hXY3 : Y + 3 ≤ X)
    (eqZ : ((X : ℤ)) ^ 3 - X = 2 * ((Y : ℤ) ^ 3 - Y)) : False := by
  -- d = gcd X Y, X = d u, Y = d v
  obtain ⟨d, u, v, hcop, hXd, hYd⟩ : ∃ d u v : ℕ, Nat.Coprime u v ∧ X = d * u ∧ Y = d * v := by
    obtain ⟨g, u, v, hg, hc, hu, hv⟩ := Nat.exists_coprime' (show 0 < Nat.gcd X Y from
      Nat.gcd_pos_of_pos_right _ (by omega))
    exact ⟨g, u, v, hc, by rw [hu]; ring, by rw [hv]; ring⟩
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h] at hYd; omega
    · exact h
  -- X < 2 Y
  have hX2Y : X < 2 * Y := by
    by_contra hc
    push Not at hc
    have hc' : (2 * (Y : ℤ)) ≤ X := by exact_mod_cast hc
    have hY1 : (2 : ℤ) ≤ Y := by exact_mod_cast hYpos
    nlinarith [eqZ, hc', hY1, sq_nonneg ((X : ℤ) - 2 * Y), sq_nonneg ((X : ℤ) + 2 * Y),
      mul_pos (show (0:ℤ) < X by omega) (show (0:ℤ) < X by omega)]
  have huv2 : u < 2 * v := by
    rw [hXd, hYd] at hX2Y
    by_contra hc; push Not at hc
    have := Nat.mul_le_mul_left d hc
    nlinarith [this]
  -- the equation d² (2 v³ - u³) = 2 v - u in ℤ
  have hdz : (0 : ℤ) < d := by exact_mod_cast hdpos
  have eq2 : (d : ℤ) ^ 2 * (2 * (v : ℤ) ^ 3 - (u : ℤ) ^ 3) = 2 * v - u := by
    have e := eqZ
    rw [hXd, hYd] at e
    push_cast at e
    have : (d : ℤ) * ((d : ℤ) ^ 2 * (2 * (v : ℤ) ^ 3 - (u : ℤ) ^ 3) - (2 * v - u)) = 0 := by
      linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (ne_of_gt hdz)
    · linarith
  set q : ℤ := 2 * (v : ℤ) ^ 3 - (u : ℤ) ^ 3 with hq
  have hqpos : 0 < q := by
    have h2 : (0 : ℤ) < 2 * v - u := by
      have : u < 2 * v := huv2
      have : (u : ℤ) < 2 * v := by exact_mod_cast this
      linarith
    have : (0 : ℤ) < (d : ℤ) ^ 2 * q := by rw [eq2]; exact h2
    exact pos_of_mul_pos_right this (by positivity)
  -- q ∣ 6 v³
  have hq6 : q ∣ 6 * (v : ℤ) ^ 3 := by
    have hu : (u : ℤ) = 2 * v - (d : ℤ) ^ 2 * q := by linarith
    refine ⟨12 * (v : ℤ) ^ 2 * (d : ℤ) ^ 2 - 6 * v * (d : ℤ) ^ 4 * q + (d : ℤ) ^ 6 * q ^ 2 - 1, ?_⟩
    have hq' : q = 2 * (v : ℤ) ^ 3 - (u : ℤ) ^ 3 := hq
    rw [hu] at hq'
    linear_combination hq'
  -- gcd(q, v) = 1
  have hcopq : IsCoprime q ((v : ℤ) ^ 3) := by
    have h1 : IsCoprime (u : ℤ) (v : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
    have h2 : IsCoprime ((u : ℤ) ^ 3) ((v : ℤ) ^ 3) := h1.pow
    have h3 : IsCoprime (-(u : ℤ) ^ 3) ((v : ℤ) ^ 3) := h2.neg_left
    have : q = -(u : ℤ) ^ 3 + 2 * (v : ℤ) ^ 3 := by rw [hq]; ring
    rw [this]
    exact h3.add_mul_right_left 2
  have hq6' : q ∣ 6 := by
    have : q ∣ (v : ℤ) ^ 3 * 6 := by rw [mul_comm]; exact hq6
    exact hcopq.dvd_of_dvd_mul_left this
  -- parity: u odd, v even, so q odd
  have hdodd : d % 2 = 1 := by
    rcases Nat.even_or_odd d with ⟨c, hc⟩ | h
    · exfalso; rw [hXd, hc] at hXo; simp [Nat.add_mul, Nat.mul_mod] at hXo; omega
    · exact Nat.odd_iff.1 h
  have huodd : u % 2 = 1 := by
    rcases Nat.even_or_odd u with ⟨c, hc⟩ | h
    · exfalso; rw [hXd, hc] at hXo; simp [Nat.mul_add, Nat.mul_mod] at hXo; omega
    · exact Nat.odd_iff.1 h
  have hveven : v % 2 = 0 := by
    rcases Nat.even_or_odd v with ⟨c, hc⟩ | h
    · omega
    · exfalso; obtain ⟨c, hc⟩ := h; rw [hYd, hc] at hYe
      obtain ⟨e, he⟩ : ∃ e, d = 2 * e + 1 := ⟨d / 2, by omega⟩
      rw [he] at hYe; ring_nf at hYe; omega
  have hqodd : q % 2 = 1 := by
    have hu3n : (u ^ 3) % 2 = 1 := by simp [Nat.pow_mod, huodd]
    have hu3 : ((u : ℤ) ^ 3) % 2 = 1 := by exact_mod_cast hu3n
    rw [hq]
    generalize (u : ℤ) ^ 3 = B at hu3 ⊢
    generalize (v : ℤ) ^ 3 = A
    omega
  have hq13 : q = 1 ∨ q = 3 := q13 q hqpos hq6' hqodd
  -- back to ℕ
  rcases hq13 with h1 | h3
  · have hn : u ^ 3 + 1 = 2 * v ^ 3 := by
      have : (u : ℤ) ^ 3 + 1 = 2 * (v : ℤ) ^ 3 := by linarith [hq]
      exact_mod_cast this
    obtain ⟨rfl, rfl⟩ := T1 u v hn
    omega
  · have hn : u ^ 3 + 3 = 2 * v ^ 3 := by
      have : (u : ℤ) ^ 3 + 3 = 2 * (v : ℤ) ^ 3 := by linarith [hq]
      exact_mod_cast this
    obtain ⟨rfl, rfl⟩ := T3 u v hn
    have hd1 : (d : ℤ) ^ 2 * 3 = 3 := by rw [← h3]; push_cast at eq2 ⊢; linarith [eq2]
    have hd : d = 1 := by
      have : (d : ℤ) ^ 2 = 1 := by linarith
      have : d ^ 2 = 1 := by exact_mod_cast this
      nlinarith [this]
    subst hd
    omega


/-- From the two Thue equations to the case k = 3. -/
lemma k3_of_thue (T1 : ∀ u v : ℕ, u ^ 3 + 1 = 2 * v ^ 3 → u = 1 ∧ v = 1)
    (T3 : ∀ u v : ℕ, u ^ 3 + 3 = 2 * v ^ 3 → u = 5 ∧ v = 4) :
    ∀ m n : ℕ, m ≥ n + 3 → Finset.lcmInterval m 3 ≠ Finset.lcmInterval n 3 := by
  intro m n hmn heq
  rw [lcmInterval_three, lcmInterval_three] at heq
  have wb := window3 m
  have wa := window3 n
  rw [heq] at wb
  have hPlt : (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)
  generalize hL : Nat.lcm (n + 1) (Nat.lcm (n + 2) (n + 3)) = L at wa wb
  -- only gcd(m+1,2) = 2 and gcd(n+1,2) = 1 is possible
  have key : Nat.gcd (m + 1) 2 = 2 ∧ Nat.gcd (n + 1) 2 = 1 := by
    rcases gcd_two (m + 1) with gb | gb <;> rcases gcd_two (n + 1) with ga | ga <;>
      rw [gb] at wb <;> rw [ga] at wa
    · omega
    · omega
    · exact ⟨gb, ga⟩
    · omega
  obtain ⟨gb, ga⟩ := key
  rw [gb] at wb; rw [ga] at wa
  have hPm : (m + 1) * (m + 2) * (m + 3) = 2 * ((n + 1) * (n + 2) * (n + 3)) := by omega
  have hmeven : 2 ∣ m + 1 := by rw [← gb]; exact Nat.gcd_dvd_left _ _
  have hnodd : ¬ 2 ∣ n + 1 := fun h => by rw [Nat.gcd_eq_right h] at ga; omega
  -- X = m + 2 (odd), Y = n + 2 (even)
  set X := m + 2 with hX
  set Y := n + 2 with hY
  have hXo : X % 2 = 1 := by omega
  have hYe : Y % 2 = 0 := by omega
  have hYpos : 2 ≤ Y := by omega
  have hXY3 : Y + 3 ≤ X := by omega
  have eqZ : ((X : ℤ)) ^ 3 - X = 2 * ((Y : ℤ) ^ 3 - Y) := by
    have : ((m + 1 : ℕ) : ℤ) * (m + 2) * (m + 3) = 2 * (((n + 1 : ℕ) : ℤ) * (n + 2) * (n + 3)) := by
      exact_mod_cast hPm
    simp only [hX, hY]; push_cast at this ⊢; nlinarith [this]
  exact core T1 T3 X Y hXo hYe hYpos hXY3 eqZ


theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2.H1 := by
  intro h1 h2
  exact k3_of_thue h1 h2

end OMA.R_Erdos677_erdos_677_R2_H1_R1
