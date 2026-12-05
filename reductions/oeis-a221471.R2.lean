import OMAStatements.S_oeis_a221471

/-!
# Square differences of Lucas numbers

The periodic sieve and the effective even-index gap estimate strengthen the remaining hypotheses.
The gap estimate uses binomial expansion, dyadic denominators, and the quadratic norm of
nonintegral powers of the golden ratio. The residue sieve covers 31 periodic classes.


This reduction classifies every same-parity pair of distinct indices and all gaps one
and three. The two remaining hypotheses concern opposite-parity pairs at gap at least
five, one hypothesis for each parity of the upper index. For an even upper index it also
uses the previously verified sector that bounds the lower index.

The same-parity classification is Theorem 8 of Şiar and Keskin (2021). The proof below
uses the standard Lucas shift congruence, Jacobi reciprocity for a Lucas quotient, and
the Fibonacci multiplication-by-five identity. A short descent for the equation
u² - 5v² = -1 supplies the quartic obstruction.

Credit: @vick33, @jh005479-sudo (PR #154934), and @perturbedmuffin (factorization).
The upper-index estimates, finite initial check, enumeration, recurrence, and power-series
bridge are adapted from @jh005479-sudo's reduction, with its supporting identities reused
from the proofs below.

Sources: https://oeis.org/A221471
https://doi.org/10.18514/MMN.2021.2852
https://doi.org/10.1007/s12044-014-0194-3
https://www.mathstat.dal.ca/FQ/Scanned/2-2/cohn2.pdf
-/

namespace OMA.A221471
open S_oeis_a221471
open scoped goldenRatio

theorem lucas_pos (n : ℕ) : 0 < L n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [L]; omega

theorem lucas_binet (n : ℕ) : (L n : ℝ) = φ ^ n + ψ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [L]
  | one => simp [L, Real.goldenRatio_add_goldenConj]
  | more n h0 h1 =>
    rw [L, Int.cast_add, h1, h0]
    simp only [pow_add, pow_one, Real.goldenRatio_sq, Real.goldenConj_sq]
    ring

theorem lucas_trace (m t : ℕ) : L (m + 2 * t) + (-1 : ℤ) ^ t * L m = L t * L (m + t) := by
  have hprod : φ ^ t * ψ ^ t = (-1 : ℝ) ^ t := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [lucas_binet, lucas_binet, lucas_binet, lucas_binet, ← hprod]
  rw [show 2 * t = t + t by omega]
  simp only [pow_add]
  ring

theorem lucas_double (t : ℕ) : L (2 * t) = L t ^ 2 - 2 * (-1 : ℤ) ^ t := by
  have h := lucas_trace 0 t
  norm_num [L] at h
  nlinarith

private theorem trace_shift (Q : ℕ → ℤ) (t : ℕ)
    (trace : ∀ n : ℕ, Q (n + 2 * t) + (-1 : ℤ) ^ t * Q n = L t * Q (n + t))
    (m u : ℕ) :
    Q (m + 2 * t * u) ≡ (-((-1 : ℤ) ^ t)) ^ u * Q m [ZMOD L t] := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hstep (n : ℕ) : Q (n + 2 * t) ≡ -((-1 : ℤ) ^ t) * Q n [ZMOD L t] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-Q (n + t), ?_⟩
      linear_combination -(trace n)
    rw [show m + 2 * t * (u + 1) = (m + 2 * t * u) + 2 * t by ring, pow_succ']
    refine (hstep (m + 2 * t * u)).trans ?_
    simpa only [mul_assoc] using Int.ModEq.mul (Int.ModEq.refl (n := L t) (-((-1 : ℤ) ^ t))) ih

theorem lucas_shift (m t u : ℕ) :
    L (m + 2 * t * u) ≡ (-((-1 : ℤ) ^ t)) ^ u * L m [ZMOD L t] :=
  trace_shift L t (fun n => lucas_trace n t) m u

private theorem lucas_double_modfour {t : ℕ} (ht : Even t) (hmod : L t % 4 = 3) :
    L (2 * t) % 4 = 3 := by
  have h : L t ≡ 3 [ZMOD 4] := by simpa [Int.ModEq] using hmod
  have he := (h.pow 2).sub (Int.ModEq.refl (n := 4) 2)
  have hd : L (2 * t) = L t ^ 2 - 2 := by rw [lucas_double, ht.neg_one_pow, mul_one]
  rw [← hd] at he
  simpa [Int.ModEq] using he

/-- Factor a positive multiple of four with odd quotient and index modulus 3 mod 4. -/
theorem lucas_shift_decomposition (s : ℕ) (hs : 0 < s) :
    ∃ t u : ℕ, 2 ≤ t ∧ Even t ∧ L t % 4 = 3 ∧ Odd u ∧ 4 * s = 2 * t * u := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hodd : Odd s
    · exact ⟨2, s, by decide, by decide, by decide, hodd, by ring⟩
    have hs2 : s = 2 * (s / 2) := by
      rw [Nat.odd_iff] at hodd
      omega
    obtain ⟨t, u, ht, he, hm, hu, htu⟩ := ih (s / 2) (by omega) (by omega)
    refine ⟨2 * t, u, by omega, ⟨t, by ring⟩, lucas_double_modfour he hm, hu, ?_⟩
    calc
      4 * s = 2 * (4 * (s / 2)) := by omega
      _ = 2 * (2 * t * u) := by rw [htu]
      _ = 2 * (2 * t) * u := by ring

/-- The negative of a unit square cannot be a square modulo a number congruent to 3 mod 4. -/
theorem neg_sq_not_sq {M : ℕ} (hM : M % 4 = 3) {a x : ℤ} (hc : a.gcd (M : ℤ) = 1) :
    ¬ x ^ 2 ≡ -(a ^ 2) [ZMOD (M : ℤ)] := by
  intro h
  have ho : Odd M := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hM)
  have he : jacobiSym (x ^ 2) M = jacobiSym (-(a ^ 2)) M := jacobiSym.mod_left' h
  rw [jacobiSym.pow_left, ← neg_one_mul, jacobiSym.mul_left,
    jacobiSym.sq_one' hc, mul_one, jacobiSym.at_neg_one ho,
    ZMod.χ₄_nat_three_mod_four hM] at he
  nlinarith [sq_nonneg (jacobiSym x M)]

private theorem square_modfour (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [pow_two, Int.mul_emod]
  have h0 := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  interval_cases (x % 4) <;> decide

private theorem no_sq_eq_lucas_even {t : ℕ} {x : ℤ} (h : L (2 * t) = x ^ 2) : False := by
  have h2 : (2 * (-1 : ℤ) ^ t) % 4 = 2 := by
    rcases Nat.even_or_odd t with he | ho
    · rw [he.neg_one_pow]; decide
    · rw [ho.neg_one_pow]; decide
  have hs := congrArg (fun z : ℤ => z % 4) ((lucas_double t).symm.trans h)
  change (L t ^ 2 - 2 * (-1 : ℤ) ^ t) % 4 = x ^ 2 % 4 at hs
  rw [Int.sub_emod, h2] at hs
  rcases square_modfour (L t) with hz | hz <;> rw [hz] at hs <;> norm_num at hs <;>
    rcases square_modfour x with hx | hx <;> omega

private theorem gcd_lucas_two {t : ℕ} (h : L t % 4 = 3) :
    (2 : ℤ).gcd ((L t).toNat : ℤ) = 1 := by
  apply (Int.gcd_natCast_natCast 2 _).trans
  apply Nat.Coprime.gcd_eq_one
  apply Nat.coprime_two_left.mpr
  rw [Nat.odd_iff]
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hm : (L t).toNat % 4 = 3 := by
    exact_mod_cast (show (((L t).toNat % 4 : ℕ) : ℤ) = 3 by rw [Int.natCast_mod, hcast]; exact h)
  omega

/-- Cohn's classification of squares in the Lucas sequence. -/
theorem lucas_square_iff (n : ℕ) : (∃ x : ℤ, L n = x ^ 2) ↔ n = 1 ∨ n = 3 := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hn : Even n
    · obtain ⟨t, ht⟩ := hn
      rw [show n = 2 * t by omega] at hx
      exact (no_sq_eq_lucas_even hx).elim
    by_contra hb
    let b := n % 4
    have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn)
    have hbase : b = 1 ∨ b = 3 := by dsimp [b]; omega
    let s := n / 4
    have hns : n = b + 4 * s := by dsimp [b, s]; omega
    have hs : 0 < s := by omega
    obtain ⟨t, u, _, hte, hmod, huo, htu⟩ := lucas_shift_decomposition s hs
    have hh := lucas_shift b t u
    rw [hte.neg_one_pow, huo.neg_one_pow, neg_one_mul, ← htu, ← hns, hx] at hh
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    have hm : (L t).toNat % 4 = 3 := by
      exact_mod_cast (show (((L t).toNat % 4 : ℕ) : ℤ) = 3 by rw [Int.natCast_mod, hcast]; exact hmod)
    rw [← hcast] at hh
    rcases hbase with h1 | h3
    · rw [h1] at hh
      exact neg_sq_not_sq hm (a := 1) (by simp) (by simpa [L] using hh)
    · rw [h3] at hh
      exact neg_sq_not_sq hm (a := 2) (gcd_lucas_two hmod) (by norm_num [L] at hh ⊢; exact hh)
  · rintro (rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

private theorem lucas_period (M : ℤ) (P : ℕ)
    (h0 : L P ≡ L 0 [ZMOD M]) (h1 : L (P + 1) ≡ L 1 [ZMOD M]) (n : ℕ) :
    L (n + P) ≡ L n [ZMOD M] := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [zero_add] using h0
  | one => simpa only [add_comm 1 P] using h1
  | more n h0 h1 =>
    rw [show n + 2 + P = (n + P) + 2 by omega, L, L,
      show n + P + 1 = n + 1 + P by omega]
    exact h1.add h0

private theorem lucas_period_reduce (M : ℤ) {P : ℕ}
    (h0 : L P ≡ L 0 [ZMOD M]) (h1 : L (P + 1) ≡ L 1 [ZMOD M]) (n : ℕ) :
    L n ≡ L (n % P) [ZMOD M] := by
  let m := n % P
  have per (a k : ℕ) : L (a + k * P) ≡ L a [ZMOD M] := by
    induction k with
    | zero => simp
    | succ k h =>
      rw [show a + (k + 1) * P = (a + k * P) + P by ring]
      exact (lucas_period M P h0 h1 _).trans h
  have h := per m (n / P)
  rwa [show m + n / P * P = n by dsimp [m]; rw [mul_comm]; exact Nat.mod_add_div n P] at h

private theorem lucas_mod_three {t : ℕ} (ht : 4 ∣ t) : L t % 3 ≠ 0 := by
  have hm := lucas_period_reduce (P := 8) 3 (by decide) (by decide) t
  change L t % 3 = L (t % 8) % 3 at hm
  obtain ⟨k, hk⟩ := ht
  have hcases : t % 8 = 0 ∨ t % 8 = 4 := by omega
  rcases hcases with h | h <;> rw [h] at hm <;> norm_num [L] at hm <;> omega

private theorem lucas_mod_eight_odd {t : ℕ} (ht : Odd t) :
    L t % 8 ≠ 0 ∧ L t % 8 ≠ 2 := by
  have hm := lucas_period_reduce (P := 12) 8 (by decide) (by decide) t
  change L t % 8 = L (t % 12) % 8 at hm
  have hs := Nat.odd_iff.mp ht
  have hp : t % 12 < 12 := Nat.mod_lt _ (by decide)
  interval_cases h : t % 12 <;> norm_num [L] at hm <;> omega

private theorem two_sq_mod8 (x : ℤ) : (2 * x ^ 2) % 8 = 0 ∨ (2 * x ^ 2) % 8 = 2 := by
  rcases square_modfour x with hz | ho
  · have hm : x ^ 2 ≡ 0 [ZMOD 4] := by simpa [Int.ModEq] using hz
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm
    left
    have e : 2 * x ^ 2 = 8 * (-k) := by linarith
    simp [e]
  · have hm : x ^ 2 ≡ 1 [ZMOD 4] := by simpa [Int.ModEq] using ho
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm
    right
    have e : 2 * x ^ 2 = 2 + 8 * (-k) := by linarith
    rw [e]
    omega

private theorem lucas_shift_even_odd (m t u : ℕ) (ht : Even t) (hu : Odd u) :
    L (m + 2 * t * u) ≡ -L m [ZMOD L t] := by
  simpa only [ht.neg_one_pow, hu.neg_one_pow, neg_one_mul] using lucas_shift m t u

private theorem lucas_shift_decomposition_eight (s : ℕ) (hs : 0 < s) :
    ∃ t u : ℕ, 4 ∣ t ∧ Even t ∧ L t % 4 = 3 ∧ Odd u ∧ 8 * s = 2 * t * u := by
  obtain ⟨v, u, _, hv, hm, hu, htu⟩ := lucas_shift_decomposition s hs
  have hv4 : 4 ∣ 2 * v := by
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, by omega⟩
  refine ⟨2 * v, u, hv4, ⟨v, by ring⟩, lucas_double_modfour hv hm, hu, ?_⟩
  calc
    8 * s = 2 * (4 * s) := by ring
    _ = 2 * (2 * v * u) := congrArg (2 * ·) htu
    _ = 2 * (2 * v) * u := by ring

private theorem lucas_nat_mod_four {t : ℕ} (ht : L t % 4 = 3) : (L t).toNat % 4 = 3 := by
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  exact_mod_cast (show (((L t).toNat % 4 : ℕ) : ℤ) = 3 by rw [Int.natCast_mod, hcast]; exact ht)

private theorem lucas_gcd_six {t : ℕ} (ht : 4 ∣ t) (hm : L t % 4 = 3) :
    (6 : ℤ).gcd ((L t).toNat : ℤ) = 1 := by
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  change ((6 : ℕ) : ℤ).gcd ((L t).toNat : ℤ) = 1
  rw [Int.gcd_natCast_natCast]
  apply Nat.Coprime.gcd_eq_one
  have h2 : (2 : ℕ).Coprime (L t).toNat :=
    Nat.coprime_two_left.mpr <| Nat.odd_iff.mpr <| Nat.odd_of_mod_four_eq_three (lucas_nat_mod_four hm)
  have h3 : (3 : ℕ).Coprime (L t).toNat := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    rw [Nat.dvd_iff_mod_eq_zero]
    intro h
    apply lucas_mod_three ht
    have e := congrArg (fun x : ℕ => (x : ℤ)) h
    simpa [Int.natCast_mod, hcast] using e
  exact h2.mul_left h3

private theorem double_lucas_neg_six_obstruction {n t : ℕ} {x : ℤ}
    (ht : 4 ∣ t) (hm : L t % 4 = 3) (hn : L n ≡ -L 6 [ZMOD L t])
    (hx : L n = 2 * x ^ 2) : False := by
  have hh := hn.mul_left 2
  rw [hx] at hh
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have h : (2 * x) ^ 2 ≡ -((6 : ℤ) ^ 2) [ZMOD ((L t).toNat : ℤ)] := by
    rw [hcast, show (2 * x) ^ 2 = 2 * (2 * x ^ 2) by ring]
    norm_num [L] at hh ⊢
    exact hh
  exact neg_sq_not_sq (lucas_nat_mod_four hm) (lucas_gcd_six ht hm) h

/-- Cohn's classification of Lucas numbers equal to twice a square. -/
theorem lucas_twice_square_iff (n : ℕ) : (∃ x : ℤ, L n = 2 * x ^ 2) ↔ n = 0 ∨ n = 6 := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hn : Odd n
    · obtain ⟨h0, h2⟩ := lucas_mod_eight_odd hn
      rw [hx] at h0 h2
      exact ((two_sq_mod8 x).elim h0 h2).elim
    by_contra hb
    have hpos : 0 < n := by omega
    have hne : n ≠ 6 := by omega
    have he : n % 2 = 0 := by rw [Nat.odd_iff] at hn; omega
    by_cases h4 : n % 4 = 0
    · let s := n / 4
      have hns : n = 4 * s := by dsimp [s]; omega
      obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
      have hh := (lucas_shift_even_odd 0 t u hte huo).mul_left 2
      rw [zero_add, ← htu, ← hns, hx] at hh
      have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have h : (2 * x) ^ 2 ≡ -((2 : ℤ) ^ 2) [ZMOD ((L t).toNat : ℤ)] := by
        rw [hcast, show (2 * x) ^ 2 = 2 * (2 * x ^ 2) by ring]
        norm_num [L] at hh ⊢
        exact hh
      exact neg_sq_not_sq (lucas_nat_mod_four hm) (gcd_lucas_two hm) h
    rcases (show n % 8 = 2 ∨ n % 8 = 6 by omega) with hn2 | hn6
    · let s := (n + 6) / 8
      have hns : n + 6 = 8 * s := by dsimp [s]; omega
      obtain ⟨t, u, ht, hte, hm, huo, htu⟩ := lucas_shift_decomposition_eight s (by omega)
      have hP : L (n + 6) ≡ -L 0 [ZMOD L t] := by
        rw [hns, htu, ← zero_add (2 * t * u)]
        exact lucas_shift_even_odd 0 t u hte huo
      have hP6 : L (n + 12) ≡ -L 6 [ZMOD L t] := by
        rw [show n + 12 = 6 + (n + 6) by omega, hns, htu]
        exact lucas_shift_even_odd 6 t u hte huo
      have hnL : L n = L 6 * L (n + 6) - L (n + 12) := by
        have h := lucas_trace n 6
        norm_num at h
        linarith
      have hnMod := (hP.mul_left (L 6)).sub hP6
      rw [← hnL, show L 6 * -L 0 - -L 6 = -L 6 by norm_num [L]] at hnMod
      exact double_lucas_neg_six_obstruction ht hm hnMod hx
    · let s := (n - 6) / 8
      have hns : n = 6 + 8 * s := by dsimp [s]; omega
      obtain ⟨t, u, ht, hte, hm, huo, htu⟩ := lucas_shift_decomposition_eight s (by omega)
      have hnMod : L n ≡ -L 6 [ZMOD L t] := by
        rw [hns, htu]
        exact lucas_shift_even_odd 6 t u hte huo
      exact double_lucas_neg_six_obstruction ht hm hnMod hx
  · rintro (rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩

theorem lucas_difference_odd_half_gap (m t : ℕ) (ht : Odd t) :
    L (m + 2 * t) - L m = L t * L (m + t) := by
  have h := lucas_trace m t
  rw [ht.neg_one_pow, neg_one_mul] at h
  linarith

theorem lucas_difference_even_half_gap (m t : ℕ) (ht : Even t) :
    L (m + 2 * t) - L m = 5 * (Nat.fib t : ℤ) * (Nat.fib (m + t) : ℤ) := by
  have hprod : φ ^ t * ψ ^ t = (1 : ℝ) := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, ht.neg_one_pow]
  have hsqrt : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [lucas_binet, lucas_binet, Real.coe_fib_eq, Real.coe_fib_eq]
  rw [show 2*t = t+t by omega]
  simp only [pow_add]
  field_simp
  linear_combination
    ((φ ^ m + ψ ^ m) * (Real.sqrt 5)^2) * hprod +
    (φ ^ m * φ ^ t * φ ^ t + ψ ^ m * ψ ^ t * ψ ^ t -
      (φ ^ m + ψ ^ m) * φ ^ t * ψ ^ t) * hsqrt

theorem fib_trace (m t : ℕ) :
    (Nat.fib (m + 2 * t) : ℤ) + (-1 : ℤ) ^ t * (Nat.fib m : ℤ) =
      L t * (Nat.fib (m + t) : ℤ) := by
  have hprod : φ ^ t * ψ ^ t = (-1 : ℝ) ^ t := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [Real.coe_fib_eq, Real.coe_fib_eq, Real.coe_fib_eq, lucas_binet, ← hprod]
  rw [show 2*t = t+t by omega]
  simp only [pow_add, div_eq_mul_inv]
  ring

theorem fib_lucas_double (t : ℕ) : (Nat.fib (2 * t) : ℤ) = L t * (Nat.fib t : ℤ) := by
  simpa using fib_trace 0 t

theorem fib_lucas_pell (t : ℕ) :
    L t ^ 2 - 5 * (Nat.fib t : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ t := by
  have hsqrt : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hprod : φ ^ t * ψ ^ t = (-1 : ℝ) ^ t := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [lucas_binet, Real.coe_fib_eq, ← hprod]
  field_simp
  linear_combination (φ ^ t - ψ ^ t) ^ 2 * hsqrt

theorem lucas_fib_gcd_le_two (t : ℕ) : (L t).toNat.gcd (Nat.fib t) ≤ 2 := by
  let g := (L t).toNat.gcd (Nat.fib t)
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hL : (g : ℤ) ∣ L t := hcast ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hF : (g : ℤ) ∣ (Nat.fib t : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hd : (g : ℤ) ^ 2 ∣ 4 * (-1 : ℤ) ^ t := by
    rw [← fib_lucas_pell]
    have hL2 : (g : ℤ)^2 ∣ L t ^ 2 := by simpa only [pow_two] using mul_dvd_mul hL hL
    have hF2 : (g : ℤ)^2 ∣ (Nat.fib t : ℤ)^2 := by simpa only [pow_two] using mul_dvd_mul hF hF
    exact hL2.sub (dvd_mul_of_dvd_right hF2 _)
  have h4 : (g : ℤ) ^ 2 ∣ 4 := by
    rcases Nat.even_or_odd t with he | ho
    · simpa only [he.neg_one_pow, mul_one] using hd
    · simpa only [ho.neg_one_pow, mul_neg, mul_one, dvd_neg] using hd
  have h4' : g ^ 2 ∣ (4 : ℕ) := by exact_mod_cast h4
  have hle : g ^ 2 ≤ 4 := Nat.le_of_dvd (by decide) h4'
  by_contra! hgt
  have h : (3 : ℕ) ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left (by omega) _
  omega

/-- A square product is a common gcd times two square factors. -/
theorem square_product_split {a b x : ℕ} (ha : 0 < a) (h : a * b = x ^ 2) :
    ∃ r s : ℕ, a = a.gcd b * r ^ 2 ∧ b = a.gcd b * s ^ 2 := by
  let d := a.gcd b
  let a' := a / d
  let b' := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have ha' : d * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : d * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hd2 : d ^ 2 ∣ x ^ 2 := by
    use a' * b'
    rw [← h, ← ha', ← hb']
    ring
  obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by decide)).mp hd2
  have hprod : a' * b' = y ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
    calc
      d ^ 2 * (a' * b') = (d * a') * (d * b') := by ring
      _ = x ^ 2 := by rw [ha', hb', h]
      _ = d ^ 2 * y ^ 2 := by rw [hy, mul_pow]
  have hcp : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hd
  have hunit : IsUnit (gcd a' b') := by
    change IsUnit (a'.gcd b')
    rw [hcp.gcd_eq_one]
    exact isUnit_one
  obtain ⟨r, hr⟩ := exists_eq_pow_of_mul_eq_pow hunit hprod
  have hunit' : IsUnit (gcd b' a') := by simpa only [gcd_comm] using hunit
  have hprod' : b' * a' = y ^ 2 := by rwa [mul_comm]
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow hunit' hprod'
  exact ⟨r, s, by simpa only [hr] using ha'.symm, by simpa only [hs] using hb'.symm⟩

private theorem fib_shift_even_odd (m t u : ℕ) (ht : Even t) (hu : Odd u) :
    (Nat.fib (m + 2 * t * u) : ℤ) ≡ -(Nat.fib m : ℤ) [ZMOD L t] := by
  simpa only [ht.neg_one_pow, hu.neg_one_pow, neg_one_mul] using
    trace_shift (fun n => (Nat.fib n : ℤ)) t (fun n => fib_trace n t) m u

private theorem fib_not_square_odd {n : ℕ} {x : ℕ} (hn : Odd n) (h1 : n ≠ 1)
    (hx : Nat.fib n = x ^ 2) : False := by
  have hodd : n % 2 = 1 := Nat.odd_iff.mp hn
  by_cases hn4 : n % 4 = 1
  · let s := n / 4
    have hns : n = 1 + 4 * s := by dsimp [s]; omega
    obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
    have h := fib_shift_even_odd 1 t u hte huo
    rw [← htu, ← hns, hx] at h
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at h
    exact neg_sq_not_sq (lucas_nat_mod_four hm) (a := 1) (by simp) (by simpa using h)
  let s := (n + 1) / 4
  have hns : n + 1 = 4 * s := by dsimp [s]; omega
  obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
  have h0 := fib_shift_even_odd 0 t u hte huo
  have h1 := fib_shift_even_odd 1 t u hte huo
  rw [zero_add, ← htu, ← hns] at h0
  rw [← htu, ← hns, show 1 + (n + 1) = n + 2 by omega] at h1
  have h := h1.sub h0
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hf : (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) = Nat.fib n := by
    rw [Nat.fib_add_two, Nat.cast_add, add_sub_cancel_right]
  rw [hf, hx, ← hcast] at h
  exact neg_sq_not_sq (lucas_nat_mod_four hm) (a := 1) (by simp) (by simpa using h)

private theorem eight_not_square_nat (x : ℕ) : (8 : ℕ) ≠ x ^ 2 := by
  intro h
  by_cases h3 : x < 3
  · interval_cases x <;> norm_num at h
  have hl : (3 : ℕ) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) _
  omega

/-- Cohn's classification of squares in the Fibonacci sequence. -/
theorem fib_square_iff (n : ℕ) :
    (∃ x : ℕ, Nat.fib n = x ^ 2) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 12 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨t, ht⟩ := hn
      have hnt : n = 2 * t := by omega
      by_cases ht0 : t = 0
      · exact Or.inl (by omega)
      let a := (L t).toNat
      let b := Nat.fib t
      have hcast : (a : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have ha : 0 < a := by
        have h := lucas_pos t
        exact_mod_cast (show (0 : ℤ) < (a : ℤ) by rwa [hcast])
      have hab : a * b = x ^ 2 := by
        have h := fib_lucas_double t
        rw [← hnt, hx, ← hcast] at h
        exact_mod_cast h.symm
      have hg0 : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
      have hg2 : a.gcd b ≤ 2 := lucas_fib_gcd_le_two t
      obtain ⟨r, _, hr, _⟩ := square_product_split ha hab
      by_cases hg1 : a.gcd b = 1
      · have ht13 := (lucas_square_iff t).mp ⟨r, by
          have hr' := congrArg (fun z : ℕ => (z : ℤ)) hr
          simpa [hg1, hcast] using hr'⟩
        rcases ht13 with ht1 | ht3
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · have hn6 : n = 6 := by omega
          rw [hn6] at hx
          exact (eight_not_square_nat x hx).elim
      have hg : a.gcd b = 2 := by omega
      have ht06 := (lucas_twice_square_iff t).mp ⟨r, by
        have hr' := congrArg (fun z : ℕ => (z : ℤ)) hr
        simpa [hg, hcast] using hr'⟩
      exact Or.inr (Or.inr (Or.inr (by omega)))
    by_cases h1 : n = 1
    · exact Or.inr (Or.inl h1)
    exact (fib_not_square_odd hn h1 hx).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨12, by decide⟩

private theorem lucas_five_not_dvd (t : ℕ) : ¬ (5 : ℤ) ∣ L t := by
  rintro ⟨k, hk⟩
  have he := fib_lucas_pell t
  rw [hk] at he
  have hd : (5 : ℤ) ∣ 4 * (-1 : ℤ)^t := by
    refine ⟨5*k^2 - (Nat.fib t : ℤ)^2, ?_⟩
    linear_combination -he
  rcases Nat.even_or_odd t with ht | ht
  · rw [ht.neg_one_pow, mul_one] at hd
    norm_num at hd
  · rw [ht.neg_one_pow, mul_neg, mul_one, dvd_neg] at hd
    norm_num at hd

private theorem lucas_gcd_five {t : ℕ} : (5 : ℤ).gcd ((L t).toNat : ℤ) = 1 := by
  change ((5 : ℕ) : ℤ).gcd ((L t).toNat : ℤ) = 1
  rw [Int.gcd_natCast_natCast]
  apply Nat.Coprime.gcd_eq_one
  apply Nat.prime_five.coprime_iff_not_dvd.mpr
  intro hd
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  exact lucas_five_not_dvd t (hcast ▸ Int.natCast_dvd_natCast.mpr hd)

private theorem fib_five_sq_odd {n : ℕ} {x : ℕ} (hn : Odd n) (h5 : n ≠ 5)
    (hx : Nat.fib n = 5 * x ^ 2) : False := by
  have hodd : n % 2 = 1 := Nat.odd_iff.mp hn
  have hn1 : n ≠ 1 := by
    intro he
    rw [he] at hx
    have d : 5 ∣ Nat.fib 1 := ⟨x^2, hx⟩
    norm_num at d
  have obstruct {t : ℕ} (hm : L t % 4 = 3)
      (hf : (Nat.fib n : ℤ) ≡ -(Nat.fib 5 : ℤ) [ZMOD L t]) : False := by
    have h := hf.mul_left 5
    rw [hx] at h
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at h
    apply neg_sq_not_sq (lucas_nat_mod_four hm) lucas_gcd_five (x := 5 * (x : ℤ))
    norm_num [mul_pow, Nat.fib] at h ⊢
    convert h using 1
    ring
  by_cases hn4 : n % 4 = 1
  · let s := (n - 5) / 4
    have hns : n = 5 + 4 * s := by dsimp [s]; omega
    obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
    have h := fib_shift_even_odd 5 t u hte huo
    rw [← htu, ← hns] at h
    exact obstruct hm h
  let s := (n + 5) / 4
  have hns : n + 5 = 4 * s := by dsimp [s]; omega
  obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
  have hP := fib_shift_even_odd 0 t u hte huo
  have hP5 := fib_shift_even_odd 5 t u hte huo
  rw [zero_add, ← htu, ← hns] at hP
  rw [← htu, ← hns, show 5 + (n + 5) = n + 10 by omega] at hP5
  have hnF : (Nat.fib n : ℤ) =
      (Nat.fib (n + 10) : ℤ) - L 5 * (Nat.fib (n + 5) : ℤ) := by
    have h := fib_trace n 5
    norm_num at h
    linarith
  have hnMod := hP5.sub (hP.mul_left (L 5))
  rw [← hnF, show -(Nat.fib 5 : ℤ) - L 5 * -(Nat.fib 0 : ℤ) = -(Nat.fib 5 : ℤ) by simp] at hnMod
  exact obstruct hm hnMod

private theorem prime_weighted_square_coprime {p a b x : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hc : a.Coprime b) (he : p * (a * b) = x ^ 2) :
    (∃ r s : ℕ, a = p * r ^ 2 ∧ b = s ^ 2) ∨
      (∃ r s : ℕ, a = r ^ 2 ∧ b = p * s ^ 2) := by
  have hx : p ∣ x := hp.dvd_of_dvd_pow (he ▸ dvd_mul_right _ _)
  obtain ⟨y, hy⟩ := hx
  have hab : a * b = p * y ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p * (a * b) = x ^ 2 := he
      _ = p * (p * y ^ 2) := by rw [hy]; ring
  have hpa : p ∣ a * b := hab ▸ dvd_mul_right _ _
  rcases hp.dvd_mul.mp hpa with h | h
  · obtain ⟨w, hw⟩ := h
    have hwb : w * b = y ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← mul_assoc, ← hw, hab]
    have hwpos : 0 < w := by by_contra! hz; simp [show w = 0 by omega] at hw; omega
    have hcp : w.Coprime b := hc.coprime_dvd_left ⟨p, by simpa [mul_comm] using hw⟩
    obtain ⟨r, s, hr, hs⟩ := square_product_split hwpos hwb
    rw [hcp.gcd_eq_one, one_mul] at hr hs
    exact Or.inl ⟨r, s, hw.trans (congrArg (p * ·) hr), hs⟩
  · obtain ⟨w, hw⟩ := h
    have haw : a * w = y ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← hab, hw]
      ring
    have hcp : a.Coprime w := hc.coprime_dvd_right ⟨p, by simpa [mul_comm] using hw⟩
    obtain ⟨r, s, hr, hs⟩ := square_product_split ha haw
    rw [hcp.gcd_eq_one, one_mul] at hr hs
    exact Or.inr ⟨r, s, hr, hw.trans (congrArg (p * ·) hs)⟩

theorem prime_weighted_square_split {p a b x : ℕ} (hp : p.Prime)
    (ha : 0 < a) (he : p * (a * b) = x ^ 2) :
    (∃ r s : ℕ, a = a.gcd b * (p * r ^ 2) ∧ b = a.gcd b * s ^ 2) ∨
      (∃ r s : ℕ, a = a.gcd b * r ^ 2 ∧ b = a.gcd b * (p * s ^ 2)) := by
  let d := a.gcd b
  let a' := a / d
  let b' := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have ha' : d * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : d * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hd2 : d ^ 2 ∣ x ^ 2 := by
    use p * (a' * b')
    rw [← he, ← ha', ← hb']
    ring
  obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by decide)).mp hd2
  have hprod : p * (a' * b') = y ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
    calc
      d ^ 2 * (p * (a' * b')) = p * ((d * a') * (d * b')) := by ring
      _ = x ^ 2 := by rw [ha', hb', he]
      _ = d ^ 2 * y ^ 2 := by rw [hy, mul_pow]
  have hcp : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hd
  have hap : 0 < a' := by
    by_contra! h
    have hz : a' = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, mul_zero] at ha'
    omega
  rcases prime_weighted_square_coprime hp hap hcp hprod with ⟨r, s, hr, hs⟩ | ⟨r, s, hr, hs⟩
  · exact Or.inl ⟨r, s, by simpa only [hr] using ha'.symm, by simpa only [hs] using hb'.symm⟩
  · exact Or.inr ⟨r, s, by simpa only [hr] using ha'.symm, by simpa only [hs] using hb'.symm⟩

theorem fib_five_square_iff (n : ℕ) :
    (∃ x : ℕ, Nat.fib n = 5 * x ^ 2) ↔ n = 0 ∨ n = 5 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨t, ht⟩ := hn
      have hnt : n = 2 * t := by omega
      by_cases ht0 : t = 0
      · exact Or.inl (by omega)
      let a := (L t).toNat
      let b := Nat.fib t
      have hcast : (a : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have ha : 0 < a := by
        exact_mod_cast (show (0 : ℤ) < (a : ℤ) by rw [hcast]; exact lucas_pos t)
      have hab : a * b = 5 * x ^ 2 := by
        have h := fib_lucas_double t
        rw [← hnt, hx, ← hcast] at h
        exact_mod_cast h.symm
      have hweighted : 5 * (a * b) = (5 * x)^2 := by rw [hab]; ring
      have hn5 : 5 ∣ Nat.fib n := ⟨x^2, hx⟩
      rcases prime_weighted_square_split Nat.prime_five ha hweighted with
        ⟨r, _, hr, _⟩ | ⟨r, _, hr, _⟩
      · have hd : 5 ∣ a := ⟨a.gcd b * r ^ 2, hr.trans (by ring)⟩
        exact (lucas_five_not_dvd t (hcast ▸ Int.natCast_dvd_natCast.mpr hd)).elim
      have hg0 : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
      have hg2 : a.gcd b ≤ 2 := lucas_fib_gcd_le_two t
      have hrt : t = 1 ∨ t = 3 ∨ t = 6 := by
        by_cases hg1 : a.gcd b = 1
        · have e := (lucas_square_iff t).mp ⟨r, by
            have hh := congrArg (fun z : ℕ => (z : ℤ)) hr
            simpa [hg1, hcast] using hh⟩
          tauto
        have hg1 : a.gcd b = 2 := by omega
        have e := (lucas_twice_square_iff t).mp ⟨r, by
          have hh := congrArg (fun z : ℕ => (z : ℤ)) hr
          simpa [hg1, hcast] using hh⟩
        omega
      rcases hrt with rfl | rfl | rfl <;> rw [hnt] at hn5 <;>
        norm_num [Nat.fib] at hn5
    by_cases h5 : n = 5
    · exact Or.inr h5
    exact (fib_five_sq_odd hn h5 hx).elim
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private theorem lucasNat_pos (n : ℕ) : 0 < (L n).toNat := by
  exact_mod_cast (show (0 : ℤ) < ((L n).toNat : ℤ) by
    rw [Int.toNat_of_nonneg (lucas_pos n).le]
    exact lucas_pos n)

private theorem lucasNat_fib_double (n : ℕ) :
    Nat.fib (2*n) = (L n).toNat * Nat.fib n := by
  have h := fib_lucas_double n
  rw [← Int.toNat_of_nonneg (lucas_pos n).le] at h
  exact_mod_cast h

private theorem lucas_common_divides_fib {i j D : ℕ} (hi : D ∣ (L i).toNat)
    (hj : D ∣ (L j).toNat) : D ∣ Nat.fib (2 * i.gcd j) := by
  rw [← Nat.gcd_mul_left, Nat.fib_gcd, lucasNat_fib_double, lucasNat_fib_double]
  exact Nat.dvd_gcd (hi.trans (dvd_mul_right _ _)) (hj.trans (dvd_mul_right _ _))

theorem lucas_gcd_odd_even {i j : ℕ} (hi : Odd i) (hj : Even j) :
    (L i).toNat.gcd (L j).toNat ≤ 2 := by
  let d := i.gcd j
  let D := (L i).toNat.gcd (L j).toNat
  have hD : D ∣ Nat.fib (2*d) :=
    lucas_common_divides_fib (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hodd : Odd d := by
    rw [Nat.odd_iff]
    by_contra! h
    have h2d : 2 ∣ d := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    exact (Nat.not_even_iff_odd.mpr hi) (even_iff_two_dvd.mpr (h2d.trans (Nat.gcd_dvd_left _ _)))
  have hcp : (2 : ℕ).Coprime d := Nat.coprime_two_left.mpr hodd
  have hdj : 2*d ∣ j :=
    hcp.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hj) (Nat.gcd_dvd_right _ _)
  have hf : D ∣ Nat.fib j := hD.trans (Nat.fib_dvd _ _ hdj)
  have hg : D ∣ (L j).toNat.gcd (Nat.fib j) := Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hf
  exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (lucasNat_pos j)) hg).trans
    (lucas_fib_gcd_le_two j)

private theorem lucas_mod_two (t : ℕ) : L t % 2 = 0 ↔ 3 ∣ t := by
  have hm := lucas_period_reduce (P := 3) 2 (by decide) (by decide) t
  change L t % 2 = L (t % 3) % 2 at hm
  rw [Nat.dvd_iff_mod_eq_zero]
  have hb : t % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases ht : t % 3 <;> norm_num [L] at hm ⊢ <;> omega

private theorem lucas_even_at_odd_mod8 {t : ℕ} (hodd : Odd t) (hdiv : 3 ∣ t) :
    L t % 8 = 4 := by
  have hm := lucas_period_reduce (P := 12) 8 (by decide) (by decide) t
  change L t % 8 = L (t % 12) % 8 at hm
  have ho := Nat.odd_iff.mp hodd
  have ht := Nat.dvd_iff_mod_eq_zero.mp hdiv
  have hv : t % 12 = 3 ∨ t % 12 = 9 := by omega
  rcases hv with h | h <;> rw [h] at hm <;> norm_num [L] at hm <;> omega

private theorem lucas_odd_mul_dvd (d r : ℕ) (hr : Odd r) : (L d).toNat ∣ (L (d*r)).toNat := by
  obtain ⟨k, hk⟩ := hr
  have h := lucas_shift d d k
  rw [show d + 2*d*k = d*r by rw [hk]; ring] at h
  have hz : (-((-1 : ℤ)^d))^k * L d ≡ 0 [ZMOD L d] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hdv := Int.modEq_zero_iff_dvd.mp (h.trans hz)
  rw [← Int.toNat_of_nonneg (lucas_pos d).le, ← Int.toNat_of_nonneg (lucas_pos (d*r)).le] at hdv
  exact_mod_cast hdv

theorem lucas_gcd_both_odd {i j : ℕ} (hi : Odd i) (hj : Odd j) :
    (L i).toNat.gcd (L j).toNat = (L (i.gcd j)).toNat := by
  let d := i.gcd j
  let D := (L i).toNat.gcd (L j).toNat
  obtain ⟨ri, hri⟩ : d ∣ i := Nat.gcd_dvd_left _ _
  obtain ⟨rj, hrj⟩ : d ∣ j := Nat.gcd_dvd_right _ _
  have hriOdd : Odd ri := (Nat.odd_mul.mp (hri ▸ hi)).2
  have hrjOdd : Odd rj := (Nat.odd_mul.mp (hrj ▸ hj)).2
  have hdOdd : Odd d := (Nat.odd_mul.mp (hri ▸ hi)).1
  have hdiv : (L d).toNat ∣ D := Nat.dvd_gcd
    (by simpa only [← hri] using lucas_odd_mul_dvd d ri hriOdd)
    (by simpa only [← hrj] using lucas_odd_mul_dvd d rj hrjOdd)
  obtain ⟨k, hk⟩ := hdiv
  have hD : D ∣ Nat.fib (2*d) :=
    lucas_common_divides_fib (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  rw [hk, lucasNat_fib_double] at hD
  have hkf : k ∣ Nat.fib d := Nat.dvd_of_mul_dvd_mul_left (lucasNat_pos d) hD
  have hkD : k ∣ D := hk ▸ dvd_mul_left _ _
  have hki : k ∣ (L i).toNat := hkD.trans (Nat.gcd_dvd_left _ _)
  have hkj : k ∣ (L j).toNat := hkD.trans (Nat.gcd_dvd_right _ _)
  have hf : k ∣ Nat.fib i := hkf.trans (Nat.fib_dvd _ _ ⟨ri, hri⟩)
  have hk2 : k ≤ 2 :=
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (lucasNat_pos i)) (Nat.dvd_gcd hki hf)).trans
      (lucas_fib_gcd_le_two i)
  have hDpos : 0 < D := Nat.gcd_pos_of_pos_left _ (lucasNat_pos i)
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
  have hk1 : k = 1 := by
    by_contra hb
    have hk2' : k = 2 := by omega
    rw [hk2'] at hki hkj hk
    have hd3 : 3 ∣ d := by
      apply Nat.dvd_gcd
      · apply (lucas_mod_two _).mp
        have h : (2 : ℤ) ∣ L i := by
          rw [← Int.toNat_of_nonneg (lucas_pos i).le]
          exact_mod_cast hki
        exact Int.dvd_iff_emod_eq_zero.mp h
      · apply (lucas_mod_two _).mp
        have h : (2 : ℤ) ∣ L j := by
          rw [← Int.toNat_of_nonneg (lucas_pos j).le]
          exact_mod_cast hkj
        exact Int.dvd_iff_emod_eq_zero.mp h
    have hdi : 3 ∣ i := hd3.trans ⟨ri,hri⟩
    have he := lucas_even_at_odd_mod8 hi hdi
    have hd8 := lucas_even_at_odd_mod8 hdOdd hd3
    have h4 : 4 ∣ (L d).toNat := by
      have hh : (4 : ℤ) ∣ L d := by
        apply Int.dvd_iff_emod_eq_zero.mpr
        omega
      rw [← Int.toNat_of_nonneg (lucas_pos d).le] at hh
      exact_mod_cast hh
    have h8 : 8 ∣ D := by
      obtain ⟨l, hl⟩ := h4
      exact ⟨l, by rw [hk, hl]; ring⟩
    have hi8 : 8 ∣ (L i).toNat := h8.trans (Nat.gcd_dvd_left _ _)
    have hI : (8 : ℤ) ∣ L i := by
      rw [← Int.toNat_of_nonneg (lucas_pos i).le]
      exact_mod_cast hi8
    exact (by omega : ¬ L i % 8 = 0) (Int.dvd_iff_emod_eq_zero.mp hI)
  simpa only [hk1, mul_one] using hk

private theorem lucas_shift_index_coprime {d t : ℕ}
    (hd : Odd d) (ht : Even t) (hmod : L t % 4 = 3) : (L t).gcd (L d) = 1 := by
  let g := (L d).toNat.gcd (L t).toNat
  have hpos : 0 < g := Nat.gcd_pos_of_pos_left _ (lucasNat_pos d)
  have hle : g ≤ 2 := lucas_gcd_odd_even hd ht
  have hgo : g ≠ 2 := by
    intro he
    have hg : g ∣ (L t).toNat := Nat.gcd_dvd_right _ _
    rw [he, Nat.dvd_iff_mod_eq_zero] at hg
    have ho := Nat.odd_of_mod_four_eq_three (lucas_nat_mod_four hmod)
    omega
  have he : g = 1 := by omega
  rw [← Int.toNat_of_nonneg (lucas_pos t).le, ← Int.toNat_of_nonneg (lucas_pos d).le,
    Int.gcd_comm, Int.gcd_natCast_natCast]
  exact he

private theorem lucas_triple_odd {d : ℕ} (hd : Odd d) :
    L (3*d) = L d * (L d ^ 2 + 3) := by
  have htrace := lucas_trace d d
  rw [show d+2*d=3*d by omega, show d+d=2*d by omega,
    hd.neg_one_pow, neg_one_mul, lucas_double, hd.neg_one_pow] at htrace
  linear_combination htrace

private theorem lucas_mod16_at_odd_three {d : ℕ} (hd : d % 12 = 3 ∨ d % 12 = 9) :
    L d % 16 = if d % 12 = 3 then 4 else 12 := by
  have hm := lucas_period_reduce (P := 24) 16 (by decide) (by decide) d
  change L d % 16 = L (d % 24) % 16 at hm
  have hb : d % 24 < 24 := Nat.mod_lt _ (by decide)
  interval_cases h : d % 24 <;> norm_num [L] at hm <;> split <;> omega

private theorem square_mod16 (z : ℤ) :
    z^2 % 16 = 0 ∨ z^2 % 16 = 1 ∨ z^2 % 16 = 4 ∨ z^2 % 16 = 9 := by
  rw [pow_two, Int.mul_emod]
  have h0 := Int.emod_nonneg z (by decide : (16 : ℤ) ≠ 0)
  have h16 := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 16)
  interval_cases (z % 16) <;> decide

private theorem lucas_even_base_ratio_not_three {d r : ℕ} {x : ℤ}
    (hd : Odd d) (he : L d % 2 = 0) (hr : r % 4 = 3)
    (hx : L (d*r) = L d*x^2) : False := by
  have ht := Nat.dvd_iff_mod_eq_zero.mp ((lucas_mod_two d).mp he)
  have ho := Nat.odd_iff.mp hd
  have hc : d % 12 = 3 ∨ d % 12 = 9 := by omega
  have hrc : r % 12 = 3 ∨ r % 12 = 7 ∨ r % 12 = 11 := by omega
  have hd3 : d % 12 = 3 → d*r % 12 = 9 := by
    intro h
    rw [Nat.mul_mod, h]
    rcases hrc with h | h | h <;> rw [h]
  have hd9 : d % 12 = 9 → d*r % 12 = 3 := by
    intro h
    rw [Nat.mul_mod, h]
    rcases hrc with h | h | h <;> rw [h]
  have hm := congrArg (fun z : ℤ => z % 16) hx
  change L (d*r) % 16 = (L d*x^2) % 16 at hm
  rw [Int.mul_emod] at hm
  rcases hc with h3 | h9
  · have hc3 := lucas_mod16_at_odd_three (Or.inl h3)
    have hc9 := lucas_mod16_at_odd_three (Or.inr (hd3 h3))
    rw [if_pos h3] at hc3
    rw [if_neg (by omega)] at hc9
    rw [hc3, hc9] at hm
    rcases square_mod16 x with h | h | h | h <;> rw [h] at hm <;> norm_num at hm
  · have hc9 := lucas_mod16_at_odd_three (Or.inr h9)
    have hc3 := lucas_mod16_at_odd_three (Or.inl (hd9 h9))
    rw [if_neg (by omega)] at hc9
    rw [if_pos (hd9 h9)] at hc3
    rw [hc9, hc3] at hm
    rcases square_mod16 x with h | h | h | h <;> rw [h] at hm <;> norm_num at hm

private theorem shift_decompose_powtwo (s : ℕ) (hs : 0 < s) :
    ∃ k u : ℕ, Odd u ∧ 4*s = 2*2^(k+1)*u := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hodd : Odd s
    · exact ⟨0, s, hodd, by ring⟩
    have hs2 : s = 2*(s/2) := by rw [Nat.odd_iff] at hodd; omega
    obtain ⟨k, u, hu, h⟩ := ih (s/2) (by omega) (by omega)
    refine ⟨k+1, u, hu, ?_⟩
    calc
      4*s = 2*(4*(s/2)) := by omega
      _ = 2*(2*2^(k+1)*u) := congrArg (2*·) h
      _ = _ := by rw [pow_succ]; ring

private theorem odd_square_plus_three {P : ℤ} (hP : P % 2 = 1) :
    ∃ B : ℕ, Odd B ∧ P^2 + 3 = 4 * (B : ℤ) := by
  have h8 : (P^2 + 3) % 8 = 4 := by
    rw [Int.add_emod, pow_two, Int.mul_emod]
    have h0 := Int.emod_nonneg P (by decide : (8 : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos P (by decide : (0 : ℤ) < 8)
    interval_cases h : P % 8 <;> norm_num <;> omega
  let B := ((P^2+3)/4).toNat
  have hBcast : (B : ℤ) = (P^2+3)/4 := Int.toNat_of_nonneg (by positivity)
  have hP4 : P^2+3 = 4*(B:ℤ) := by rw [hBcast]; omega
  have hBo : B % 2 = 1 := by
    have he : (B : ℤ) % 2 = 1 := by rw [hBcast]; omega
    exact_mod_cast (show ((B%2 : ℕ) : ℤ) = 1 by rw [Int.natCast_mod]; exact he)
  exact ⟨B, Nat.odd_iff.mpr hBo, hP4⟩

private theorem lucas_scaled_powtwo_mod {d B : ℕ} (hd : Odd d) (hP : L d % 2 = 1)
    (hB : L d ^ 2 + 3 = 4 * (B : ℤ)) (k : ℕ) :
    L (d*2^(k+1)) % 4 = 3 ∧ L (d*2^(k+1)) ≡ -1 [ZMOD (B : ℤ)] := by
  induction k with
  | zero =>
    have hd2 : L (d*2^(0+1)) = L d ^ 2 + 2 := by
      rw [show d*2^(0+1) = 2*d by ring, lucas_double, hd.neg_one_pow]
      ring
    rw [hd2]
    constructor
    · have hsq := square_modfour (L d)
      have he : L d ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hP]; decide
      omega
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨-4, ?_⟩
      linear_combination -hB
  | succ k ih =>
    let t := d*2^(k+1)
    have he : Even t := by
      have hh : t = (d*2^k)+(d*2^k) := by dsimp [t]; rw [pow_succ]; ring
      exact ⟨d*2^k, hh⟩
    rw [show d*2^(k+1+1) = 2*t by dsimp [t]; rw [pow_succ]; ring]
    refine ⟨lucas_double_modfour he ih.1, ?_⟩
    rw [lucas_double, he.neg_one_pow, mul_one]
    have hh := (ih.2.pow 2).sub (Int.ModEq.refl (n := (B:ℤ)) 2)
    norm_num at hh
    exact hh

private theorem lucas_jacobi_four_factor {d t B : ℕ}
    (hB : Odd B) (hB4 : L d^2 + 3 = 4 * (B : ℤ))
    (hM4 : L t % 4 = 3) (hMneg : L t ≡ -1 [ZMOD (B : ℤ)]) :
    jacobiSym (L d ^ 2 + 3) (L t).toNat = 1 := by
  let M := (L t).toNat
  have hMcast : (M : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hMc : M % 4 = 3 := lucas_nat_mod_four hM4
  have hMo : Odd M := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hMc)
  have hMB : jacobiSym (M : ℤ) B = jacobiSym (-1) B := by
    rw [hMcast]
    exact jacobiSym.mod_left' hMneg
  have hJ : jacobiSym (B : ℤ) M = 1 := by
    have ho := Nat.odd_iff.mp hB
    by_cases h1 : B % 4 = 1
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hMo, hMB,
        jacobiSym.at_neg_one hB, ZMod.χ₄_nat_one_mod_four h1]
    have h3 : B % 4 = 3 := by omega
    rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hMc, hMB,
      jacobiSym.at_neg_one hB, ZMod.χ₄_nat_three_mod_four h3, neg_neg]
  have h4 : jacobiSym 4 M = 1 := by
    have h := jacobiSym.sq_one' (gcd_lucas_two hM4)
    norm_num at h
    exact h
  rw [hB4, jacobiSym.mul_left]
  change jacobiSym 4 M * jacobiSym (B : ℤ) M = 1
  rw [h4, hJ, mul_one]

private theorem lucas_three_shift_obstruction {d r : ℕ} {x : ℤ}
    (hd : Odd d) (hr : r % 4 = 3) (hr3 : 3 < r)
    (hP : L d % 2 = 1) (hx : L (d*r) = L d*x^2) : False := by
  obtain ⟨B, hBo, hB⟩ := odd_square_plus_three hP
  let s := (r-3)/4
  have hrs : r = 3+4*s := by dsimp [s]; omega
  obtain ⟨k, u, hu, hku⟩ := shift_decompose_powtwo s (by omega)
  let t := d*2^(k+1)
  have htEven : Even t := by
    have hh : t = d*2^k + d*2^k := by dsimp [t]; rw [pow_succ]; ring
    exact ⟨d*2^k, hh⟩
  have ht := lucas_scaled_powtwo_mod hd hP hB k
  change L t % 4 = 3 ∧ L t ≡ -1 [ZMOD (B : ℤ)] at ht
  have hmod := lucas_shift_even_odd (3*d) t u htEven hu
  have he : d*r = 3*d + 2*t*u := by
    rw [hrs, hku]
    dsimp [t]
    ring
  rw [← he, hx, lucas_triple_odd hd, neg_mul_eq_mul_neg] at hmod
  have hc := Int.ModEq.cancel_left_div_gcd (lucas_pos t) hmod
  rw [lucas_shift_index_coprime hd htEven ht.1, Int.natCast_one, Int.ediv_one] at hc
  let M := (L t).toNat
  have hMcast : (M : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  rw [← hMcast] at hc
  have hJ := jacobiSym.mod_left' hc
  have hM4 := lucas_nat_mod_four ht.1
  have hMo : Odd M := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hM4)
  have hJL := lucas_jacobi_four_factor hBo hB ht.1 ht.2
  rw [jacobiSym.pow_left, ← neg_one_mul, jacobiSym.mul_left,
    jacobiSym.at_neg_one hMo, ZMod.χ₄_nat_three_mod_four hM4, hJL, mul_one] at hJ
  nlinarith [sq_nonneg (jacobiSym x M)]

private theorem lucas_ge_three {d : ℕ} (hd : 2 ≤ d) : 3 ≤ L d := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk, add_comm 2 k]
  clear hk hd d
  induction k with
  | zero => decide
  | succ k ih =>
    rw [L, show k+1+1 = k+2 by omega]
    have hpos := lucas_pos (k+1)
    omega

/-- A square quotient of two Lucas numbers with odd index and odd index quotient. -/
theorem lucas_odd_square_ratio {d r : ℕ} (hd : Odd d) (hr : Odd r) {x : ℤ}
    (hx : L (d*r) = L d * x^2) : r = 1 ∨ (d = 1 ∧ r = 3) := by
  by_cases hr1 : r = 1
  · exact Or.inl hr1
  have hrOdd := Nat.odd_iff.mp hr
  by_cases hr4 : r % 4 = 1
  · let s := r/4
    have hrs : r = 1 + 4*s := by dsimp [s]; omega
    obtain ⟨k, u, hu, hku⟩ := shift_decompose_powtwo s (by omega)
    let t := 2^(k+1)
    have htEven : Even t := by
      have h : t = 2^k+2^k := by dsimp [t]; rw [pow_succ]; ring
      exact ⟨2^k, h⟩
    have ht4 : L t % 4 = 3 := by
      have hh := (lucas_scaled_powtwo_mod (d := 1) (B := 1)
        (by decide) (by decide) (by decide) k).1
      simpa only [one_mul] using hh
    let u' := d*u
    have hOdd : Odd u' := hd.mul hu
    have he : d*r = d+2*t*u' := by
      rw [hrs,hku]
      dsimp [t,u']
      ring
    have h := lucas_shift_even_odd d t u' htEven hOdd
    rw [← he, hx, show -L d = L d * (-1) by ring] at h
    have hcancel := Int.ModEq.cancel_left_div_gcd (lucas_pos t) h
    rw [lucas_shift_index_coprime hd htEven ht4, Int.natCast_one, Int.ediv_one] at hcancel
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at hcancel
    exact (neg_sq_not_sq (lucas_nat_mod_four ht4) (a := 1) (by simp)
      (by simpa using hcancel)).elim
  have hr3 : r % 4 = 3 := by omega
  by_cases hr3' : r = 3
  · subst r
    rw [show d*3 = 3*d by ring, lucas_triple_odd hd] at hx
    have hpos := lucas_pos d
    have hs : L d^2+3 = x^2 := mul_left_cancel₀ hpos.ne' hx
    have hd1 : d = 1 := by
      by_contra hn
      have hd2 : 2 ≤ d := by have := Nat.odd_iff.mp hd; omega
      have h3 := lucas_ge_three hd2
      have hxabs : x.natAbs ^ 2 = (L d).toNat ^ 2 + 3 := by
        have hcast := Int.toNat_of_nonneg hpos.le
        exact_mod_cast (show ((x.natAbs:ℤ)^2) = ((L d).toNat:ℤ)^2 + 3 by
          rw [hcast, Int.natCast_natAbs, sq_abs]
          exact hs.symm)
      have hl : 3 ≤ (L d).toNat := by
        exact_mod_cast (show (3:ℤ) ≤ ((L d).toNat:ℤ) by rwa [Int.toNat_of_nonneg hpos.le])
      by_cases hle : x.natAbs ≤ (L d).toNat
      · have ht := Nat.pow_le_pow_left hle 2
        omega
      · have ht := Nat.pow_le_pow_left (show (L d).toNat+1 ≤ x.natAbs by omega) 2
        nlinarith
    exact Or.inr ⟨hd1,rfl⟩
  by_cases hP : L d % 2 = 1
  · exact (lucas_three_shift_obstruction hd hr3 (by omega) hP hx).elim
  exact (lucas_even_base_ratio_not_three hd (by omega) hr3 hx).elim

private theorem lucasNat_to_int_square {i d w : ℕ}
    (h : (L i).toNat = (L d).toNat * w^2) : L i = L d * (w : ℤ)^2 := by
  have hh := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at hh
  rwa [Int.toNat_of_nonneg (lucas_pos i).le, Int.toNat_of_nonneg (lucas_pos d).le] at hh

/-- All square Lucas differences with an odd half-gap. -/
theorem lucas_difference_odd_half_gap_square_iff (m t : ℕ) (ht : Odd t) :
    (∃ x : ℤ, L (m+2*t) - L m = x^2) ↔ m = 0 ∨ (m = 2 ∧ t = 1) := by
  constructor
  · rintro ⟨x, hx⟩
    rw [lucas_difference_odd_half_gap m t ht] at hx
    let a := (L t).toNat
    let b := (L (m+t)).toNat
    have hprod : a*b = x.natAbs^2 := by
      have hA : (a:ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have hB : (b:ℤ) = L (m+t) := Int.toNat_of_nonneg (lucas_pos (m+t)).le
      exact_mod_cast (show (a:ℤ)*(b:ℤ) = (x.natAbs:ℤ)^2 by
        rw [hA, hB, Int.natCast_natAbs, sq_abs]
        exact hx)
    obtain ⟨y,z,hy,hz⟩ := square_product_split (lucasNat_pos t) hprod
    rcases Nat.even_or_odd (m+t) with he | ho
    · have h2 : a.gcd b ≤ 2 := lucas_gcd_odd_even ht he
      have hpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ (lucasNat_pos t)
      by_cases hg1 : a.gcd b = 1
      · rw [hg1, one_mul] at hz
        have hz' := (lucas_square_iff (m+t)).mp ⟨z, by
          have hh := congrArg (fun v : ℕ => (v : ℤ)) hz
          simpa [b, Int.toNat_of_nonneg (lucas_pos (m+t)).le] using hh⟩
        have hmod := Nat.even_iff.mp he
        omega
      have hg2 : a.gcd b = 2 := by omega
      rw [hg2] at hy
      have hy' := (lucas_twice_square_iff t).mp ⟨y, by
        have hh := congrArg (fun v : ℕ => (v : ℤ)) hy
        simpa [a, Int.toNat_of_nonneg (lucas_pos t).le] using hh⟩
      have hmod := Nat.odd_iff.mp ht
      omega
    let d := t.gcd (m+t)
    have hg : a.gcd b = (L d).toNat := lucas_gcd_both_odd ht ho
    rw [hg] at hy hz
    obtain ⟨r, hr⟩ : d ∣ t := Nat.gcd_dvd_left _ _
    obtain ⟨s, hs⟩ : d ∣ m+t := Nat.gcd_dvd_right _ _
    have hodd1 := Nat.odd_mul.mp (hr ▸ ht)
    have hodd2 := Nat.odd_mul.mp (hs ▸ ho)
    have hy' : L (d*r) = L d * (y:ℤ)^2 := by
      rw [← hr]
      exact lucasNat_to_int_square hy
    have hz' : L (d*s) = L d * (z:ℤ)^2 := by
      rw [← hs]
      exact lucasNat_to_int_square hz
    rcases lucas_odd_square_ratio hodd1.1 hodd1.2 hy' with h1 | ⟨hd1,h3⟩ <;>
      rcases lucas_odd_square_ratio hodd2.1 hodd2.2 hz' with h2 | ⟨hd2,h4⟩
    · rw [h1, mul_one] at hr
      rw [h2, mul_one] at hs
      exact Or.inl (by omega)
    · rw [h1, mul_one, hd2] at hr
      rw [h4, hd2] at hs
      exact Or.inr ⟨by omega, hr⟩
    · rw [h3, hd1] at hr
      rw [h2, mul_one, hd1] at hs
      omega
    · rw [h3, hd1] at hr
      rw [h4, hd1] at hs
      exact Or.inl (by omega)
  · rintro (rfl | ⟨rfl,rfl⟩)
    · refine ⟨L t, ?_⟩
      rw [zero_add, lucas_double, ht.neg_one_pow]
      norm_num [L]
    · exact ⟨2, by decide⟩

private theorem lucas_fib_shift_six (n : ℕ) :
    L (n+6) = 9*L n+20*(Nat.fib n:ℤ) ∧
    (Nat.fib (n+6):ℤ) = 4*L n+9*(Nat.fib n:ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 =>
    have hL : L (n+2+6) = L (n+1+6)+L (n+6) := by
      rw [show n+2+6=n+6+2 by omega, L, show n+6+1=n+1+6 by omega]
    have hF : (Nat.fib (n+2+6):ℤ) = (Nat.fib (n+1+6):ℤ)+(Nat.fib (n+6):ℤ) := by
      rw [show n+2+6=n+6+2 by omega, Nat.fib_add_two, Nat.cast_add,
        show n+6+1=n+1+6 by omega, add_comm]
    constructor
    · rw [hL, h1.1, h0.1, L, Nat.fib_add_two, Nat.cast_add]
      ring
    · rw [hF, h1.2, h0.2, L, Nat.fib_add_two, Nat.cast_add]
      ring

/-- Positive norm-minus-one solutions arise from odd powers of 2 + √5. -/
theorem pell_five_negative (v : ℕ) (u : ℤ) (hu : 0 < u)
    (h : u^2 - 5*(v:ℤ)^2 = -1) :
    ∃ z : ℕ, Odd z ∧ 2*u = L (3*z) ∧ 2*(v:ℤ) = (Nat.fib (3*z):ℤ) := by
  induction v using Nat.strong_induction_on generalizing u with
  | h v ih =>
    by_cases h5 : 5 ≤ v
    · have h5i : (5:ℤ) ≤ (v:ℤ) := by exact_mod_cast h5
      have hv2 : (5:ℤ)^2 ≤ (v:ℤ)^2 := sq_le_sq' (by omega) h5i
      have hu2 : 2*(v:ℤ) < u := by
        by_contra! hle
        have hsq : u^2 ≤ (2*(v:ℤ))^2 := sq_le_sq' (by omega) hle
        nlinarith
      let k := 9*u-20*(v:ℤ)
      let w := 9*(v:ℤ)-4*u
      have hk : 0 < k := by
        dsimp [k]
        by_contra! hle
        have haux : 9*u ≤ 20*(v:ℤ) := by omega
        have hsq : (9*u)^2 ≤ (20*(v:ℤ))^2 := sq_le_sq' (by omega) haux
        nlinarith
      have hw : 0 < w := by
        dsimp [w]
        by_contra! hle
        have haux : 9*(v:ℤ) ≤ 4*u := by omega
        have hsq : (9*(v:ℤ))^2 ≤ (4*u)^2 := sq_le_sq' (by omega) haux
        nlinarith
      have hwv : w < (v:ℤ) := by dsimp [w]; omega
      have hwcast : (w.toNat:ℤ) = w := Int.toNat_of_nonneg hw.le
      have hwn : w.toNat < v := by
        exact_mod_cast (show (w.toNat:ℤ) < (v:ℤ) by rwa [hwcast])
      have hnorm : k^2 - 5*(w.toNat:ℤ)^2 = -1 := by
        rw [hwcast]
        dsimp [k,w]
        linear_combination h
      obtain ⟨z, hz, hkL, hwF⟩ := ih w.toNat hwn k hk hnorm
      rw [hwcast] at hwF
      have hshift := lucas_fib_shift_six (3*z)
      have hi : 3*(z+2) = 3*z+6 := by omega
      have hu' : 9*k+20*w=u := by dsimp [k,w]; ring
      have hv' : 4*k+9*w=(v:ℤ) := by dsimp [k,w]; ring
      refine ⟨z+2, hz.add_even (by decide), ?_, ?_⟩
      · rw [hi, hshift.1, ← hkL, ← hwF]
        linarith
      · rw [hi, hshift.2, ← hkL, ← hwF]
        linarith
    have hv4 : (v:ℤ) ≤ 4 := by exact_mod_cast (show v ≤ 4 by omega)
    have hU9 : u ≤ 9 := by
      by_contra! hh
      have hU : (10:ℤ)^2 ≤ u^2 := sq_le_sq' (by omega) (by omega)
      have hV : (v:ℤ)^2 ≤ (4:ℤ)^2 := sq_le_sq' (by omega) hv4
      nlinarith
    interval_cases v <;> interval_cases u <;> norm_num at h
    exact ⟨1,by decide,by decide,by decide⟩

private theorem fib_three_odd_shift {z : ℕ} (hodd : Odd z) (hz : 3 < z) :
    ∃ t : ℕ, L t % 4 = 3 ∧ (Nat.fib (3*z):ℤ) ≡ -2 [ZMOD L t] := by
  have ho := Nat.odd_iff.mp hodd
  by_cases h4 : z % 4 = 1
  · let s := (3*z-3)/4
    have hs : 3*z = 3+4*s := by dsimp [s]; omega
    obtain ⟨t,u,_,he,hm,hu,htu⟩ := lucas_shift_decomposition s (by omega)
    refine ⟨t,hm,?_⟩
    rw [hs,htu]
    simpa [Nat.fib] using fib_shift_even_odd 3 t u he hu
  let s := (3*z+3)/4
  have hs : 3*z+3 = 4*s := by dsimp [s]; omega
  obtain ⟨t,u,_,he,hm,hu,htu⟩ := lucas_shift_decomposition s (by omega)
  have hP : (Nat.fib (3*z+3):ℤ) ≡ 0 [ZMOD L t] := by
    rw [hs,htu,← zero_add (2*t*u)]
    simpa using fib_shift_even_odd 0 t u he hu
  have hP3 : (Nat.fib (3*z+6):ℤ) ≡ -2 [ZMOD L t] := by
    rw [show 3*z+6=3+(3*z+3) by omega,hs,htu]
    simpa [Nat.fib] using fib_shift_even_odd 3 t u he hu
  have h := fib_trace (3*z) 3
  norm_num at h
  have hh : (Nat.fib (3*z):ℤ) =
      (Nat.fib (3*z+6):ℤ)-L 3*(Nat.fib (3*z+3):ℤ) := by linarith
  refine ⟨t,hm,?_⟩
  rw [hh]
  simpa using hP3.sub (hP.mul_left (L 3))

private theorem lucas_gcd_four {t : ℕ} (hmod : L t % 4 = 3) :
    (4:ℤ).gcd ((L t).toNat:ℤ) = 1 := by
  change ((4:ℕ):ℤ).gcd ((L t).toNat:ℤ) = 1
  rw [Int.gcd_natCast_natCast, show (4:ℕ)=2^2 by decide]
  apply Nat.Coprime.gcd_eq_one
  apply Nat.Coprime.pow_left
  exact Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three (lucas_nat_mod_four hmod)))

/-- The nontrivial factor in multiplication of the index by five cannot be a square. -/
theorem lucas_fifth_factor_not_square {k : ℕ} (hk : 1 < k) {x : ℕ}
    (h : L k^4 - 3*(-1:ℤ)^k*L k^2 + 1 = 5*(x:ℤ)^2) : False := by
  let e := (-1:ℤ)^k
  let P := L k
  let F := (Nat.fib k:ℤ)
  change P^4 - 3*e*P^2 + 1 = 5*(x:ℤ)^2 at h
  have hP : 3 ≤ P := lucas_ge_three hk
  have hF : 1 ≤ F := by
    change 1 ≤ (Nat.fib k : ℤ)
    exact_mod_cast (show 1 ≤ Nat.fib k from Nat.fib_pos.mpr (by omega))
  have he : e = 1 ∨ e = -1 := by
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inl he.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  have he2 : e^2 = 1 := by rcases he with h | h <;> rw [h] <;> decide
  have hX : 0 < (x:ℤ) := by
    by_contra! hx
    have h0 : (x:ℤ) = 0 := by omega
    rw [h0] at h
    have hb : (9:ℤ) ≤ P^2 := by
      have hh := sq_le_sq' (a:=3) (b:=P) (by omega) hP
      norm_num at hh
      exact hh
    rcases he with hh | hh <;> rw [hh] at h <;>
      nlinarith only [h,hb,sq_nonneg (P^2-6)]
  let v := (2*F^2+e).toNat
  have hv : (v:ℤ)=2*F^2+e := by
    apply Int.toNat_of_nonneg
    rcases he with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (F-1)]
  have hpell : P^2 - 5*F^2 = 4*e := fib_lucas_pell k
  have hPv : 5*(v:ℤ) = 2*P^2-3*e := by rw [hv]; linarith
  have hsquare : (2*P^2-3*e)^2 = 20*(x:ℤ)^2+5 := by
    linear_combination 4*h+9*he2
  have hnorm : (2*(x:ℤ))^2-5*(v:ℤ)^2 = -1 := by
    nlinarith [congrArg (fun z : ℤ => z^2) hPv, hsquare]
  obtain ⟨z,hz,_,hvz⟩ := pell_five_negative v (2*(x:ℤ)) (by omega) hnorm
  have hFz : 4*P^2 = 5*(Nat.fib (3*z):ℤ)+6*e := by linarith
  by_cases h3 : 3 < z
  · obtain ⟨t,hm,ht⟩ := fib_three_odd_shift hz h3
    have hs := (ht.mul_left 5).add (Int.ModEq.refl (n:=L t) (6*e))
    rw [← hFz, show 4*P^2=(2*P)^2 by ring] at hs
    have hcast : ((L t).toNat:ℤ)=L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at hs
    rcases he with h | h
    · rw [h] at hs
      exact neg_sq_not_sq (lucas_nat_mod_four hm) (gcd_lucas_two hm) (by norm_num at hs ⊢; exact hs)
    · rw [h] at hs
      exact neg_sq_not_sq (lucas_nat_mod_four hm) (lucas_gcd_four hm) (by norm_num at hs ⊢; exact hs)
  have ho := Nat.odd_iff.mp hz
  have hzc : z=1 ∨ z=3 := by omega
  rcases hzc with rfl | rfl
  · have hF3 : (Nat.fib (3*1):ℤ)=2 := by decide
    rw [hF3] at hFz
    rcases he with h | h <;> rw [h] at hFz <;> nlinarith [sq_nonneg (P-3)]
  · have hF9 : (Nat.fib (3*3):ℤ)=34 := by decide
    rw [hF9] at hFz
    by_cases h6 : P≤6
    · have hs : P^2 ≤ (6:ℤ)^2 := sq_le_sq' (by omega) h6
      rcases he with h | h <;> rw [h] at hFz <;> nlinarith
    · have hs : (7:ℤ)^2 ≤ P^2 := sq_le_sq' (by omega) (by omega)
      rcases he with h | h <;> rw [h] at hFz <;> nlinarith

private theorem fib_fifth_polynomial (n : ℕ) :
    (Nat.fib (5*n):ℤ) =
      (Nat.fib n:ℤ) * (L n^4 - 3*(-1:ℤ)^n*L n^2 + 1) := by
  let e := (-1:ℤ)^n
  let P := L n
  let F := (Nat.fib n:ℤ)
  have he : e^2 = 1 := by
    rcases Nat.even_or_odd n with h | h <;> dsimp [e] <;> rw [h.neg_one_pow] <;> decide
  have h2 : (Nat.fib (2*n):ℤ) = P*F := fib_lucas_double n
  have h3 : (Nat.fib (3*n):ℤ) = (P^2-e)*F := by
    have h := fib_trace n n
    rw [show n+2*n=3*n by ring, show n+n=2*n by ring, h2] at h
    change (Nat.fib (3*n):ℤ)+e*F = P*(P*F) at h
    linear_combination h
  have h4 : (Nat.fib (4*n):ℤ) = P*(P^2-2*e)*F := by
    have h := fib_trace (2*n) n
    rw [show 2*n+2*n=4*n by ring, show 2*n+n=3*n by ring,h2,h3] at h
    change (Nat.fib (4*n):ℤ)+e*(P*F) = P*((P^2-e)*F) at h
    linear_combination h
  have h5 := fib_trace (3*n) n
  rw [show 3*n+2*n=5*n by ring, show 3*n+n=4*n by ring,h3,h4] at h5
  change (Nat.fib (5*n):ℤ)+e*((P^2-e)*F) = P*(P*(P^2-2*e)*F) at h5
  change (Nat.fib (5*n):ℤ) = F*(P^4-3*e*P^2+1)
  linear_combination h5 + F*he

private theorem fib_fifth_factor (n : ℕ) :
    ∃ G : ℕ, Nat.fib (5*n) = 5*(Nat.fib n*G) ∧ G%5=1 ∧
      (G:ℤ) ≡ 1 [ZMOD (Nat.fib n:ℤ)] ∧
      L n^4 - 3*(-1:ℤ)^n*L n^2 + 1 = 5*(G:ℤ) := by
  let e := (-1:ℤ)^n
  let P := L n
  let F := (Nat.fib n:ℤ)
  let A := 5*F^4+5*e*F^2+1
  have he : e=1 ∨ e= -1 := by
    rcases Nat.even_or_odd n with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have he2 : e^2=1 := by rcases he with h | h <;> rw [h] <;> decide
  have hA : 0 ≤ A := by
    by_cases hn : n=0
    · subst n
      decide
    have hF : 1 ≤ F := by
      change 1 ≤ (Nat.fib n:ℤ)
      exact_mod_cast (show 1≤Nat.fib n from Nat.fib_pos.mpr (by omega))
    have hF2 : 1 ≤ F^2 := by nlinarith [sq_nonneg (F-1)]
    have hb : 0 ≤ F^2+e := by rcases he with h | h <;> omega
    have hfactor : A=5*F^2*(F^2+e)+1 := by dsimp [A]; ring
    rw [hfactor]
    positivity
  let G := A.toNat
  have hG : (G:ℤ)=A := Int.toNat_of_nonneg hA
  have hpell : P^2-5*F^2=4*e := fib_lucas_pell n
  have hP : P^4 - 3*e*P^2 + 1 = 5*(G:ℤ) := by
    rw [hG]
    change P^4 - 3*e*P^2 + 1 = 5*(5*F^4+5*e*F^2+1)
    linear_combination (P^2+5*F^2+e)*hpell + 4*he2
  refine ⟨G, ?_, ?_, ?_, hP⟩
  · have h := fib_fifth_polynomial n
    change (Nat.fib (5*n):ℤ) = F*(P^4-3*e*P^2+1) at h
    rw [hP] at h
    exact_mod_cast (show (Nat.fib (5*n):ℤ)=5*((Nat.fib n:ℤ)*(G:ℤ)) by
      change (Nat.fib (5*n):ℤ)=5*(F*(G:ℤ))
      linear_combination h)
  · have hs : (G:ℤ) % 5 = 1 := by
      rw [hG]
      have hfactor : A=5*(F^4+e*F^2)+1 := by dsimp [A]; ring
      rw [hfactor]
      omega
    exact_mod_cast (show ((G%5 : ℕ) : ℤ)=1 by rw [Int.natCast_mod]; exact hs)
  · change (G:ℤ) ≡ 1 [ZMOD F]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(5*F^3+5*e*F), ?_⟩
    rw [hG]
    dsimp [A]
    ring

private theorem five_dvd_fib_iff (n : ℕ) : 5 ∣ Nat.fib n ↔ 5 ∣ n := by
  constructor
  · intro hn
    let d := (5:ℕ).gcd n
    have hd : Nat.fib d = 5 := by
      change Nat.fib ((5:ℕ).gcd n) = 5
      rw [Nat.fib_gcd, show Nat.fib 5=5 by decide, Nat.gcd_eq_left_iff_dvd.mpr hn]
    have hdl : d ≤ 5 := Nat.gcd_le_left n (by decide)
    have he : d=5 := by
      interval_cases d <;> norm_num [Nat.fib] at hd
      rfl
    rw [← he]
    exact Nat.gcd_dvd_right _ _
  · intro hn
    have h := Nat.fib_dvd _ _ hn
    rwa [show Nat.fib 5=5 by decide] at h

private theorem fib_v5 (n : ℕ) (hn : 0<n) : (Nat.fib n).factorization 5 = n.factorization 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : 5 ∣ n
    · obtain ⟨k,hk⟩ := hp
      have hk0 : 0<k := by omega
      have hkn : k<n := by omega
      have hfk : Nat.fib k ≠ 0 := (Nat.fib_pos.mpr hk0).ne'
      obtain ⟨G,hG,hG5,_,_⟩ := fib_fifth_factor k
      have hG0 : G ≠ 0 := by omega
      have hGv : G.factorization 5=0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      have hp0 : (5:ℕ) ≠ 0 := by decide
      rw [hk,hG,Nat.factorization_mul hp0 (Nat.mul_ne_zero hfk hG0),
        Nat.factorization_mul hfk hG0,Nat.factorization_mul hp0 hk0.ne',
        Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,hGv,add_zero,ih k hkn hk0]
    · rw [Nat.factorization_eq_zero_of_not_dvd hp,
        Nat.factorization_eq_zero_of_not_dvd (mt (five_dvd_fib_iff n).mp hp)]

private theorem fib_factor_coprime {k G : ℕ} (hm : (G:ℤ) ≡ 1 [ZMOD (Nat.fib k:ℤ)]) :
    (Nat.fib k).Coprime G := by
  change (Nat.fib k).gcd G=1
  let d := (Nat.fib k).gcd G
  have hdF : (d:ℤ) ∣ (Nat.fib k:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hdG : (d:ℤ) ∣ (G:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h0 := (hdF.trans hm.dvd).add hdG
  have h1 : (d:ℤ) ∣ (1:ℤ) := by simpa using h0
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (show (d:ℤ) ∣ ((1:ℕ):ℤ) from h1))

/-- The factor five in a square Fibonacci quotient forces the indices 1 and 5. -/
theorem fib_weighted_five_ratio {n d x : ℕ} (hn : 0<n) (hd : 0<d) (hdn : d∣n)
    (hx : Nat.fib n = 5 * (Nat.fib d*x^2)) : n=5 ∧ d=1 := by
  obtain ⟨r, hr⟩ := hdn
  have hr0 : r≠0 := by intro h; rw [h,mul_zero] at hr; omega
  have hfd : Nat.fib d ≠ 0 := (Nat.fib_pos.mpr hd).ne'
  have hx0 : x≠0 := by
    intro h
    rw [h] at hx
    have hfn := Nat.fib_pos.mpr hn
    norm_num at hx
    omega
  have h5r : 5∣r := by
    by_contra hf
    have hrv : r.factorization 5=0 := Nat.factorization_eq_zero_of_not_dvd hf
    have hp0 : (5:ℕ) ≠ 0 := by decide
    have hv := fib_v5 n hn
    rw [hx,Nat.factorization_mul hp0 (Nat.mul_ne_zero hfd (pow_ne_zero _ hx0)),
      Nat.factorization_mul hfd (pow_ne_zero _ hx0),
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,
      fib_v5 d hd] at hv
    have hnv : n.factorization 5=d.factorization 5 := by
      rw [hr,Nat.factorization_mul hd.ne' hr0,Finsupp.add_apply,hrv,add_zero]
    rw [hnv,Nat.prime_five.factorization_self] at hv
    omega
  obtain ⟨s, hs⟩ := h5r
  let k := d*s
  have hnK : n=5*k := by rw [hr,hs]; dsimp [k]; ring
  have hk : 0<k := by omega
  obtain ⟨G,hG,_,hGmod,hGP⟩ := fib_fifth_factor k
  obtain ⟨q,hq⟩ := Nat.fib_dvd d k (show d∣k from ⟨s,rfl⟩)
  have hProd : Nat.fib d * (q*G) = Nat.fib d * x^2 := by
    have h := hx
    rw [hnK,hG,hq] at h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    simpa only [mul_assoc] using h
  have hProd' : q*G=x^2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfd) hProd
  have hcp : q.Coprime G :=
    (fib_factor_coprime hGmod).coprime_dvd_left ⟨Nat.fib d,by simpa only [mul_comm] using hq⟩
  have hunit : IsUnit (gcd G q) := by
    change IsUnit (G.gcd q)
    rw [hcp.symm.gcd_eq_one]
    exact isUnit_one
  have hProd'' : G*q=x^2 := by rwa [mul_comm]
  obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow hunit hProd''
  have hy' : (G:ℤ)=(y:ℤ)^2 := by exact_mod_cast hy
  rw [hy'] at hGP
  have hk1 : k=1 := by
    by_contra hb
    exact lucas_fifth_factor_not_square (by omega) hGP
  have hdd : d∣k := ⟨s,rfl⟩
  exact ⟨by omega,Nat.dvd_one.mp (hk1 ▸ hdd)⟩

private theorem fib_five_product_even {t r : ℕ} (ht : Even t) (ht0 : 0<t)
    (htr : t≤r) {x : ℕ} (hx : 5 * (Nat.fib t*Nat.fib r) = x^2) :
    t=2 ∧ r=5 := by
  let d := t.gcd r
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ ht0
  have hr0 : 0<r := ht0.trans_le htr
  have htd : d∣t := Nat.gcd_dvd_left _ _
  have hrd : d∣r := Nat.gcd_dvd_right _ _
  rcases prime_weighted_square_split Nat.prime_five (Nat.fib_pos.mpr ht0) hx with
    ⟨y,z,hy,hz⟩ | ⟨y,z,hy,hz⟩
  · rw [← Nat.fib_gcd] at hy
    change Nat.fib t = Nat.fib d*(5*y^2) at hy
    have he : Nat.fib t = 5*(Nat.fib d*y^2) := hy.trans (by ring)
    have h5 := (fib_weighted_five_ratio ht0 hd htd he).1
    have hmod := Nat.even_iff.mp ht
    omega
  rw [← Nat.fib_gcd] at hy hz
  change Nat.fib t = Nat.fib d*y^2 at hy
  change Nat.fib r = Nat.fib d*(5*z^2) at hz
  have he : Nat.fib r = 5*(Nat.fib d*z^2) := hz.trans (by ring)
  obtain ⟨hr5,hd1⟩ := fib_weighted_five_ratio hr0 hd hrd he
  rw [hd1,Nat.fib_one,one_mul] at hy
  have hclass := (fib_square_iff t).mp ⟨y,hy⟩
  have hmod := Nat.even_iff.mp ht
  exact ⟨by omega,hr5⟩

/-- All square Lucas differences with a nonzero even half-gap. -/
theorem lucas_difference_even_half_gap_square_iff (m t : ℕ)
    (ht : Even t) (ht0 : 0<t) :
    (∃ x : ℤ, L (m+2*t)-L m=x^2) ↔ m=3 ∧ t=2 := by
  constructor
  · rintro ⟨x,hx⟩
    rw [lucas_difference_even_half_gap m t ht] at hx
    have hNat : 5*(Nat.fib t*Nat.fib (m+t))=x.natAbs^2 := by
      exact_mod_cast (show 5*((Nat.fib t:ℤ)*(Nat.fib (m+t):ℤ))=(x.natAbs:ℤ)^2 by
        rw [Int.natCast_natAbs,sq_abs,← mul_assoc]
        exact hx)
    obtain ⟨ht2,hr5⟩ := fib_five_product_even ht ht0 (by omega) hNat
    exact ⟨by omega,ht2⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨5,by decide⟩

/-- Şiar–Keskin's same-parity classification for nonnegative roots and distinct indices. -/
theorem lucas_difference_same_parity {i j m : ℕ} (hji : j < i) (hpar : i % 2 = j % 2)
    (hm : (m:ℤ)^2=L i-L j) :
    (i=4 ∧ j=2 ∧ m=2) ∨ (i=7 ∧ j=3 ∧ m=5) ∨
      ∃ t : ℕ, Odd t ∧ i=2*t ∧ j=0 ∧ (m:ℤ)=L t := by
  let t := (i-j)/2
  have hi : i=j+2*t := by dsimp [t]; omega
  have ht0 : 0<t := by omega
  have he : L (j+2*t)-L j=(m:ℤ)^2 := hi ▸ hm.symm
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨hj,ht2⟩ := (lucas_difference_even_half_gap_square_iff j t ht ht0).mp ⟨_,he⟩
    have hi7 : i=7 := by omega
    rw [hi7,hj,show L 7-L 3=(5:ℤ)^2 by decide] at hm
    have h := (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤5)).mp hm
    exact Or.inr (Or.inl ⟨hi7,hj,by exact_mod_cast h⟩)
  rcases (lucas_difference_odd_half_gap_square_iff j t ht).mp ⟨_,he⟩ with hj | ⟨hj,ht1⟩
  · have hi2 : i=2*t := by omega
    rw [hi2,hj,lucas_double,ht.neg_one_pow] at hm
    have hsq : (m:ℤ)^2=L t^2 := by norm_num [L] at hm ⊢; exact hm
    exact Or.inr (Or.inr ⟨t,ht,hi2,hj,(sq_eq_sq₀ (by positivity) (lucas_pos t).le).mp hsq⟩)
  · have hi4 : i=4 := by omega
    rw [hi4,hj,show L 4-L 2=(2:ℤ)^2 by decide] at hm
    have h := (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤2)).mp hm
    exact Or.inl ⟨hi4,hj,by exact_mod_cast h⟩

/-- The gap-one square differences have upper index 3 or 5. -/
theorem lucas_difference_gap_one {j m : ℕ} (hm : (m:ℤ)^2=L (j+1)-L j) :
    (j=2 ∧ m=1) ∨ (j=4 ∧ m=2) := by
  rcases j with _ | j
  · norm_num [L] at hm
    nlinarith
  have h : (m:ℤ)^2=L j := by
    change (m:ℤ)^2=L (j+2)-L (j+1) at hm
    rw [L,add_sub_cancel_left] at hm
    exact hm
  rcases (lucas_square_iff j).mp ⟨_,h.symm⟩ with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    have h1 : (m:ℤ)^2=(1:ℤ)^2 := h.trans (by decide)
    exact_mod_cast (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤1)).mp h1
  · right
    refine ⟨rfl,?_⟩
    have h2 : (m:ℤ)^2=(2:ℤ)^2 := h.trans (by decide)
    exact_mod_cast (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤2)).mp h2

/-- The gap-three square difference is L 8 - L 5. -/
theorem lucas_difference_gap_three {j m : ℕ} (hm : (m:ℤ)^2=L (j+3)-L j) :
    j=5 ∧ m=6 := by
  have h : (m:ℤ)^2=2*L (j+1) := by
    rw [show j+3=(j+1)+2 by omega,L,L] at hm
    linarith
  have hd : (2:ℕ) ∣ m := by
    apply Nat.prime_two.dvd_of_dvd_pow
    have hz : (2:ℤ) ∣ (m:ℤ)^2 := ⟨L (j+1),h⟩
    exact_mod_cast hz
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.cast_mul] at h
  have hkL : L (j+1)=2*(k:ℤ)^2 := by push_cast at h; nlinarith
  have hj := (lucas_twice_square_iff (j+1)).mp ⟨k,hkL⟩
  have hje : j=5 := by omega
  rw [hje,show L (5+1)=(18:ℤ) by decide] at hkL
  have hsq : (k:ℤ)^2=(3:ℤ)^2 := by linarith
  have hk3 : k=3 := by
    exact_mod_cast (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤3)).mp hsq
  exact ⟨hje,by omega⟩

end OMA.A221471

namespace LucasDifferences
open OMA.S_oeis_a221471
open scoped goldenRatio

theorem closed (n : ℕ) : (L n : ℝ) = φ^n + ψ^n :=
  OMA.A221471.lucas_binet n

theorem product_identity (r d : ℕ) :
    L (r+2*d) = L (r+d)*L d - (-1:ℤ)^d*L r := by
  have h := OMA.A221471.lucas_trace r d
  linear_combination h

theorem twice (k : ℕ) : L (2*k) = L k ^ 2 - 2 * (-1:ℤ)^k :=
  OMA.A221471.lucas_double k

theorem positive (n : ℕ) : 0 < L n :=
  OMA.A221471.lucas_pos n

theorem increasing : StrictMono (fun n => L (n+1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change L (n+1) < L (n+2)
  rw [L]; have := positive n; omega

theorem monotone {i j : ℕ} (hi : 1 ≤ i) (hij : i≤j) : L i ≤ L j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  exact increasing.monotone (by omega : a≤b)

theorem twice_le (r : ℕ) (hr : 2≤r) : 2*L r ≤ L (r+2) := by
  have h := monotone (i:=r) (j:=r+1) (by omega) (by omega)
  rw [L]; omega

theorem three_halves (r : ℕ) (hr : 3≤r) : 3*L r ≤ 2*L (r+1) := by
  obtain ⟨t,rfl⟩ : ∃ t, r=t+2 := ⟨r-2,by omega⟩
  have h := monotone (i:=t) (j:=t+1) (by omega) (by omega)
  change 3*L (t+2) ≤ 2*L ((t+1)+2)
  change 3*(L (t+1)+L t) ≤ 2*((L (t+1)+L t)+L (t+1))
  omega

theorem sign_cases (k : ℕ) : (-1:ℤ)^k=1 ∨ (-1:ℤ)^k= -1 := by
  rcases Nat.even_or_odd k with h|h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem square_gap {x b : ℤ} (hx : 0≤x) (hb : 1≤b)
    (lo : -(2*b-1)<x^2-b^2) (hi : x^2-b^2<2*b-1) : x=b := by
  rcases lt_trichotomy x b with h|h|h
  · have g : x^2 ≤ (b-1)^2 := sq_le_sq' (by omega) (by omega)
    nlinarith
  · exact h
  · have g : (b+1)^2 ≤ x^2 := sq_le_sq' (by omega) (by omega)
    nlinarith

theorem small_index {k j m : ℕ} (hk : 6≤k) (hj : j≤k)
    (hs : (m:ℤ)^2=L (2*k)-L j) : (m:ℤ)=L k ∧ j=0 := by
  have base := monotone (i:=6) (j:=k) (by decide) hk
  have minA : 18≤L k := by simpa only [show L 6=18 by decide] using base
  have hjk : L j ≤ L k := by
    by_cases h : j=0
    · subst j; change 2≤L k; omega
    · exact monotone (by omega) hj
  have p := positive j
  rw [twice] at hs
  have near : (m:ℤ)=L k := by
    apply square_gap (by positivity) (by omega)
    all_goals rcases sign_cases k with h|h <;> rw [h] at hs <;> linarith
  refine ⟨near,?_⟩
  rw [near] at hs
  have val : L j=2 := by rcases sign_cases k with h|h <;> rw [h] at hs <;> linarith
  by_contra h
  have hj2 : 2≤j := by
    by_contra! hj1
    have hjone : j=1 := by omega
    subst j; contradiction
  have lim := monotone (i:=2) (j:=j) (by decide) hj2
  change 3≤L j at lim
  omega

/-- The error in the Lucas product identity is too large for equality and
too small to reach either adjacent square. All comparisons are integral. -/
theorem no_offset_square {a d e m s t : ℤ} (hm : 0 ≤ m) (hd : 0<d)
    (large : d^2+2*d+10 ≤ e) (ratio : 3*e≤2*a)
    (signS : s=1 ∨ s= -1) (signT : t=1 ∨ t= -1)
    (eq : m^2=a^2-2*t-(a*d-s*e)) : False := by
  have disc : (2*m)^2-(2*a-d)^2=4*s*e-8*t-d^2 := by nlinarith
  have bound : 2*m=2*a-d := by
    apply square_gap (by omega) (by nlinarith [sq_nonneg d])
    all_goals rcases signS with rfl|rfl <;> rcases signT with rfl|rfl <;> nlinarith [sq_nonneg d]
  rw [bound,sub_self] at disc
  rcases signS with rfl|rfl <;> rcases signT with rfl|rfl <;> nlinarith [sq_nonneg d]

theorem middle_index {k d m : ℕ} (hd : 1≤d) (hk : 3*d+6≤k) :
    (m:ℤ)^2 ≠ L (2*k)-L (k+d) := by
  let r := k-d
  have rk : r+d=k := by dsimp [r]; omega
  have rbig : 2*d+6≤r := by dsimp [r]; omega
  have ld := positive d
  have le1 := monotone hd (j:=2*d) (by omega)
  have ld2 := twice d
  have p2 : 3 ≤ L (2*d) := by
    have h := monotone (i:=2) (j:=2*d) (by decide) (by omega)
    exact h
  have g1 := twice_le (2*d) (by omega)
  have g2 := twice_le (2*d+2) (by omega)
  have g3 := twice_le (2*d+4) (by omega)
  have g4 := monotone (i:=2*d+6) (j:=r) (by omega) rbig
  have large : L d^2+2*L d+10 ≤ L r := by
    rcases sign_cases d with h|h <;> rw [h] at ld2 <;> linarith
  have ratio := three_halves r (by omega)
  have le2 := monotone (i:=r+1) (j:=k) (by omega) (by omega)
  have add := product_identity r d
  rw [show r+2*d=k+d by omega,rk] at add
  intro eq
  rw [twice,add] at eq
  exact no_offset_square (by positivity) ld large (by omega) (sign_cases d) (sign_cases k) eq

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem odd_witness (t : ℕ) : L (2*t+1)^2=L (2*(2*t+1))-L 0 := by
  have odd : Odd (2*t+1) := ⟨t,by omega⟩
  rw [twice,odd.neg_one_pow]
  change _ = _ - 2
  ring

theorem in_sector {i j m k : ℕ} (hi : i=2*k) (hk : 6≤k)
    (bound : 3*j+6 ≤ 4*k) (eq : (m:ℤ)^2=L i-L j) :
    ∃ t : ℕ, (m:ℤ)=L (2*t+1) := by
  subst i
  by_cases hj : j≤k
  · obtain ⟨hm,rfl⟩ := small_index hk hj eq
    rcases Nat.even_or_odd k with even|⟨t,ht⟩
    · rw [hm,twice,even.neg_one_pow] at eq
      change _ = _ - 2 at eq
      linarith
    · exact ⟨t,by rwa [← ht]⟩
  · let d := j-k
    have hd : 1≤d := by dsimp [d]; omega
    have kd : 3*d+6≤k := by dsimp [d]; omega
    have off : j=k+d := by dsimp [d]; omega
    exact False.elim (middle_index hd kd (off ▸ eq))

theorem expected_witness {m : ℕ}
    (h : m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)) :
    ∃ i j : ℕ, (m:ℤ)^2=L i-L j := by
  rcases h with mem|⟨t,h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,0,by decide⟩
    · exact ⟨4,2,by decide⟩
    · exact ⟨5,0,by decide⟩
    · exact ⟨7,3,by decide⟩
    · exact ⟨8,5,by decide⟩
    · exact ⟨11,2,by decide⟩
    · exact ⟨17,12,by decide⟩
  · exact ⟨2*(2*t+1),0,by rw [h,odd_witness]⟩

theorem enumerate (upper : ∀ m : ℕ, (∃ i j : ℕ, (m:ℤ)^2=L i-L j) →
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)) :
    ∀ n, a (n+1) = if n<12 then [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0
      else (L (2*(n-12)+11)).toNat := by
  let f (n : ℕ) : ℕ := if n<12 then [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0
    else (L (2*(n-12)+11)).toNat
  have tail (n : ℕ) (h : 12≤n) : (f n:ℤ)=L (2*(n-12)+11) := by
    simp [f,show ¬n<12 by omega,Int.toNat_of_nonneg (positive _).le]
  have mono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases hn : n<12
    · interval_cases n <;> decide
    · have h := increasing (a:=2*(n-12)+10) (b:=2*(n+1-12)+10) (by omega)
      change L (2*(n-12)+11)<L (2*(n+1-12)+11) at h
      rw [← tail n (by omega),← tail (n+1) (by omega)] at h
      exact_mod_cast h
  let p (m : ℕ) := ∃ i j : ℕ, (m:ℤ)^2=L i-L j
  have onto (m : ℕ) (mem : p m) : ∃ n, f n=m := by
    rcases upper m mem with mem|⟨t,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exacts [⟨0,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩,⟨5,rfl⟩,⟨6,rfl⟩,⟨8,rfl⟩,⟨10,rfl⟩]
    · by_cases ht : t<5
      · interval_cases t <;> norm_num [L] at h
        exacts [⟨1,by change 1=m; omega⟩,⟨4,by change 4=m; omega⟩,⟨7,by change 11=m; omega⟩,⟨9,by change 29=m; omega⟩,⟨11,by change 76=m; omega⟩]
      · refine ⟨t+7,?_⟩
        have id := tail (t+7) (by omega)
        rw [show 2*(t+7-12)+11=2*t+1 by omega,←h] at id
        exact_mod_cast id
  have into (n : ℕ) : p (f n) := by
    by_cases hn : n<12
    · interval_cases n
      exacts [⟨0,0,by decide⟩,⟨0,1,by decide⟩,⟨4,2,by decide⟩,⟨5,0,by decide⟩,
        ⟨6,0,by decide⟩,⟨7,3,by decide⟩,⟨8,5,by decide⟩,⟨10,0,by decide⟩,
        ⟨11,2,by decide⟩,⟨14,0,by decide⟩,⟨17,12,by decide⟩,⟨18,0,by decide⟩]
    · apply expected_witness
      exact Or.inr ⟨n-12+5,by rw [tail n (by omega),show 2*(n-12+5)+1=2*(n-12)+11 by omega]⟩
  have inf : (Set.ofPred p).Infinite := by
    apply (Set.infinite_range_of_injective mono.injective).mono
    rintro m ⟨n,rfl⟩
    exact into n
  intro n
  change Nat.nth p n=f n
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=p) f _ (fun _ _ => into _) (mono.strictMonoOn _) (fun hf => (inf hf).elim)
  intro m hm
  obtain ⟨n,hn⟩ := onto m hm
  exact ⟨n,fun hf => (inf hf).elim,hn⟩

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem step_four (j : ℕ) : L (j+4)=3*L (j+2)-L j := by
  change (L (j+2)+L (j+1))+L (j+2) = 3*L (j+2)-L j
  change ((L (j+1)+L j)+L (j+1))+(L (j+1)+L j) = 3*(L (j+1)+L j)-L j
  ring

open PowerSeries in
theorem from_enumeration (value : ∀ n : ℕ, a (n+1) = if n<12 then
    [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0 else (L (2*(n-12)+11)).toNat) :
    type_of% @OMA.S_oeis_a221471.main := by
  have tail (t : ℕ) : (a (t+13):ℤ)=L (2*t+11) := by
    rw [show t+13=(t+12)+1 by omega,value,if_neg (by omega),
      show t+12-12=t by omega,Int.toNat_of_nonneg (positive _).le]
  have av (n : ℕ) (h : 1≤n) : a n = if n-1<12 then
      [0,1,2,3,4,5,6,11,14,29,57,76].getD (n-1) 0 else (L (2*(n-1-12)+11)).toNat := by
    simpa only [Nat.sub_add_cancel h] using value (n-1)
  have recur (n : ℕ) (hn : 13<n) : (a n:ℤ)=3*a (n-1)-a (n-2) := by
    by_cases h : n=14
    · subst n
      norm_num [av 14 (by decide),av 13 (by decide),av 12 (by decide),L]
    · obtain ⟨t,rfl⟩ : ∃ t,n=t+15 := ⟨n-15,by omega⟩
      rw [show t+15=(t+2)+13 by omega,show t+2+13-1=(t+1)+13 by omega,
        show t+2+13-2=t+13 by omega,tail,tail,tail]
      rw [show 2*(t+2)+11=(2*t+11)+4 by omega,show 2*(t+1)+11=(2*t+11)+2 by omega]
      exact step_four _
  refine ⟨recur,?_,?_⟩
  · intro n hn
    obtain ⟨t,rfl⟩ : ∃ t,n=t+13 := ⟨n-13,by omega⟩
    rw [tail,show 2*(t+13-8)+1=2*t+11 by omega]
  · let F : PowerSeries ℚ := PowerSeries.mk fun n => if n=0 then 0 else (a n:ℚ)
    change F*(X^2-3*X+1) = _
    rw [show F*(X^2-3*X+1)=F*X^2-C (3:ℚ)*(F*X)+F by simp only [map_ofNat]; ring]
    rw [show X ^ 2 * (28 * X ^ 11 - 66 * X ^ 10 - 16 * X ^ 9 - 2 * X ^ 8 - 13 * X ^ 7 - 2 * X ^ 6 -
        5 * X ^ 5 - 4 * X ^ 4 - 3 * X ^ 3 - 2 * X ^ 2 - X + 1) =
        (C (28:ℚ) * X^13) + (C (-66:ℚ) * X^12) + (C (-16:ℚ) * X^11) + (C (-2:ℚ) * X^10) + (C (-13:ℚ) * X^9) + (C (-2:ℚ) * X^8) + (C (-5:ℚ) * X^7) + (C (-4:ℚ) * X^6) + (C (-3:ℚ) * X^5) + (C (-2:ℚ) * X^4) + (C (-1:ℚ) * X^3) + (C (1:ℚ) * X^2) by simp only [map_ofNat,map_neg,map_one]; ring]
    ext n
    have one := coeff_mul_X_pow' F 1 n
    simp only [pow_one] at one
    simp only [map_add,map_sub,coeff_C_mul_X_pow]
    simp only [coeff_C_mul,coeff_mul_X_pow',one,
      F,coeff_mk]
    by_cases hn : n≤13
    · interval_cases n <;> norm_num [av, L,Int.toNat]
    · have eq := recur n (by omega)
      simp only [if_pos (show 2≤n by omega),if_pos (show 1≤n by omega),
        if_neg (show n-2≠0 by omega),if_neg (show n-1≠0 by omega),if_neg (show n≠0 by omega)]
      simp only [if_neg (show n≠2 by omega), if_neg (show n≠3 by omega), if_neg (show n≠4 by omega), if_neg (show n≠5 by omega), if_neg (show n≠6 by omega), if_neg (show n≠7 by omega), if_neg (show n≠8 by omega), if_neg (show n≠9 by omega), if_neg (show n≠10 by omega), if_neg (show n≠11 by omega), if_neg (show n≠12 by omega), if_neg (show n≠13 by omega),add_zero]
      exact_mod_cast (show (a (n-2):ℤ)-3*a (n-1)+a n=0 by linarith)

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem small_initial {i j m : ℕ} (hi : i<18) (eq : (m:ℤ)^2=L i-L j) :
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1) := by
  have bound : L i≤L 17 := by
    by_cases z : i=0
    · subst i; decide
    · exact monotone (by omega) (by omega)
  have hj : j<18 := by
    by_contra! h
    have gt := increasing (a:=16) (b:=j-1) (by omega)
    change L 17 < L (j-1+1) at gt
    rw [show j-1+1=j by omega] at gt
    nlinarith [sq_nonneg (m:ℤ)]
  have hm60 : m<60 := by
    change L i≤3571 at bound
    have pos:=positive j
    by_contra! h
    have ge : (60:ℤ) ≤ m := by exact_mod_cast h
    nlinarith [sq_le_sq' (show -(m:ℤ)≤60 by omega) ge]
  let tbl : List ℤ := [2,1,3,4,7,11,18,29,47,76,123,199,322,521,843,1364,2207,3571]
  have vals : ∀ n : Fin 18, L n.val=tbl.getD n.val 0 := by decide
  have table : ∀ k l : Fin 18, ∀ u : Fin 60, (u.val:ℤ)^2=tbl.getD k.val 0-tbl.getD l.val 0 →
      u.val ∈ ([0,1,2,3,4,5,6,11,14,29,57] : List ℕ) := by decide
  rw [vals ⟨i,hi⟩,vals ⟨j,hj⟩] at eq
  have hm := table ⟨i,hi⟩ ⟨j,hj⟩ ⟨m,hm60⟩ eq
  change m ∈ ([0,1,2,3,4,5,6,11,14,29,57] : List ℕ) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact Or.inl (by decide) | exact Or.inr ⟨0,by decide⟩ |
    exact Or.inr ⟨1,by decide⟩ | exact Or.inr ⟨2,by decide⟩ | exact Or.inr ⟨3,by decide⟩

end LucasDifferences


/-! Modular and Pell-norm restrictions on opposite-parity Lucas differences. -/

namespace OMA.A221471
open S_oeis_a221471
open scoped goldenRatio

/-- A return to the initial two residues makes the Lucas sequence periodic
modulo the indicated modulus. -/
theorem lucas_mod_period (p : ℤ) (period : ℕ)
    (h0 : L period ≡ L 0 [ZMOD p]) (h1 : L (period+1) ≡ L 1 [ZMOD p]) :
    ∀ n : ℕ, L (period+n) ≡ L n [ZMOD p] := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => exact h1
  | more n h0 h1 =>
    rw [show period+(n+2)=(period+n)+2 by omega,L,L]
    exact h1.add h0

theorem lucas_reduce_modulus (p : ℤ) {period : ℕ} (hperiod : 0 < period)
    (h0 : L period ≡ L 0 [ZMOD p]) (h1 : L (period+1) ≡ L 1 [ZMOD p]) (n : ℕ) :
    L n ≡ L (n % period) [ZMOD p] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < period
    · simp [Nat.mod_eq_of_lt hn]
    · have he : period + (n-period) = n := by omega
      have hh := lucas_mod_period p period h0 h1 (n-period)
      rw [he] at hh
      have hn' : (n-period)%period = n%period := by
        simpa [Nat.add_mod] using (congrArg (fun a => a%period) he)
      exact hh.trans (hn' ▸ ih (n-period) (by omega))

/-- Each modular return of the Lucas sequence supplies an exact necessary
square condition for a candidate difference of Lucas numbers. -/
theorem lucas_square_modulus {i j : ℕ} {m p : ℤ} {period : ℕ}
    (hperiod : 0 < period) (h0 : L period ≡ L 0 [ZMOD p])
    (h1 : L (period+1) ≡ L 1 [ZMOD p]) (hm : m^2=L i-L j) :
    (m%p)^2 ≡ L (i%period)-L (j%period) [ZMOD p] := by
  have he : m%p ≡ m [ZMOD p] := by simp [Int.ModEq]
  have h := (lucas_reduce_modulus p hperiod h0 h1 i).sub
    (lucas_reduce_modulus p hperiod h0 h1 j)
  rw [← hm] at h
  exact (he.pow 2).trans h

private theorem check_mod_five :
    ∀ i j : Fin 4, ∀ m : Fin 5, i.val%2 ≠ j.val%2 →
      ((m.val : ℤ)^2 ≡ L i.val-L j.val [ZMOD 5]) → (i.val+j.val)%4=1 := by
  decide +kernel

/-- An opposite-parity square difference can occur only when the sum of
the two indices is 1 modulo 4. -/
theorem opposite_square_index_sum {i j : ℕ} {m : ℤ}
    (hop : i%2 ≠ j%2) (hm : m^2=L i-L j) : (i+j)%4=1 := by
  let a : Fin 4 := ⟨i%4,Nat.mod_lt _ (by decide)⟩
  let b : Fin 4 := ⟨j%4,Nat.mod_lt _ (by decide)⟩
  let c : Fin 5 := ⟨(m%5).toNat,by
    have hl := Int.emod_nonneg m (by decide : (5:ℤ)≠0)
    have hu := Int.emod_lt_of_pos m (by decide : (0:ℤ)<5)
    omega⟩
  have hmod := lucas_square_modulus (p:=5) (period:=4)
    (by decide) (by decide) (by decide) hm
  have hcast : ((c.val : ℕ) : ℤ)=m%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have h := check_mod_five a b c (by dsimp [a,b]; omega) (by simpa [hcast,a,b] using hmod)
  simpa [a,b,Nat.add_mod] using h

/-- The gap in Lucas and Fibonacci numbers has a norm depending only on
the gap and the parity of the initial index. -/
theorem lucas_fib_difference_norm (j d : ℕ) :
    (L (j+d)-L j)^2 - 5*((Nat.fib (j+d) : ℤ)-(Nat.fib j : ℤ))^2 =
      4*(-1:ℤ)^j*((-1:ℤ)^d+1-L d) := by
  have hn (n : ℕ) : φ^n*ψ^n=(-1:ℝ)^n := by
    rw [← mul_pow,Real.goldenRatio_mul_goldenConj]
  have hsqrt : (Real.sqrt 5 : ℝ)^2=5 := Real.sq_sqrt (by norm_num)
  apply Int.cast_injective (α:=ℝ)
  push_cast
  rw [lucas_binet,lucas_binet,lucas_binet,Real.coe_fib_eq,Real.coe_fib_eq,
    ← hn j,← hn d]
  simp only [pow_add]
  field_simp
  linear_combination
    ((φ^j*(φ^d-1)-ψ^j*(ψ^d-1))^2)*hsqrt

/-- For an odd gap, every square Lucas difference gives an integral point
of a quartic Pell curve with the gap's Lucas number on the right. -/
theorem odd_gap_quartic {j d : ℕ} {m : ℤ} (hd : Odd d) (hm : m^2=L (j+d)-L j) :
    m^4 - 5*((Nat.fib (j+d) : ℤ)-(Nat.fib j : ℤ))^2 =
      -4*(-1:ℤ)^j*L d := by
  have h := lucas_fib_difference_norm j d
  rw [← hm,← pow_mul,hd.neg_one_pow] at h
  convert h using 1
  all_goals ring


/-- The gap-five difference continued two steps backwards and doubled.
The shifted sequence includes Cohn's anchor 1 at index 0. -/
private def lucasFibLinear (A B : ℤ) (n : ℕ) : ℤ := A * L n + B * (Nat.fib n : ℤ)

private abbrev gapFive := lucasFibLinear 1 15

private theorem lucasFibLinear_recurrence (A B : ℤ) (n : ℕ) :
    lucasFibLinear A B (n+2) = lucasFibLinear A B (n+1)+lucasFibLinear A B n := by
  unfold lucasFibLinear
  rw [L,Nat.fib_add_two,Int.natCast_add]
  ring

theorem lucasFibLinear_gap (A B : ℤ) (shift gap : ℕ)
    (base : lucasFibLinear A B shift = 2*(L gap-L 0))
    (next : lucasFibLinear A B (1+shift) = 2*(L (1+gap)-L 1))
    (j : ℕ) : lucasFibLinear A B (j+shift) = 2*(L (j+gap)-L j) := by
  induction j using Nat.twoStepInduction with
  | zero => simpa using base
  | one => exact next
  | more n h0 h1 =>
    have h : lucasFibLinear A B (n+2+shift) =
        lucasFibLinear A B (n+1+shift)+lucasFibLinear A B (n+shift) := by
      rw [show n+2+shift=(n+shift)+2 by omega,show n+1+shift=(n+shift)+1 by omega]
      exact lucasFibLinear_recurrence A B (n+shift)
    have hL (k : ℕ) : L (k+2)=L (k+1)+L k := rfl
    rw [h,h1,h0,show n+2+gap=(n+gap)+2 by omega,hL (n+gap),hL n]
    rw [show n+1+gap=(n+gap)+1 by omega]
    ring

private theorem gapFive_eq (j : ℕ) : gapFive (j+2) = 2*(L (j+5)-L j) :=
  lucasFibLinear_gap 1 15 2 5 (by decide) (by decide) j

private theorem lucasFibLinear_shift (A B : ℤ) (m t u : ℕ) (ht : Even t) (hu : Odd u) :
    lucasFibLinear A B (m+2*t*u) ≡ -lucasFibLinear A B m [ZMOD L t] := by
  have trace (n : ℕ) :
      lucasFibLinear A B (n+2*t) + lucasFibLinear A B n = L t * lucasFibLinear A B (n+t) := by
    have hl := lucas_trace n t
    have hf := fib_trace n t
    rw [ht.neg_one_pow,one_mul] at hl hf
    unfold lucasFibLinear
    linear_combination A * hl + B * hf
  have step (n : ℕ) : lucasFibLinear A B (n+2*t) ≡ -lucasFibLinear A B n [ZMOD L t] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-lucasFibLinear A B (n+t),by linear_combination -trace n⟩
  have all (r : ℕ) : lucasFibLinear A B (m+2*t*r) ≡ (-1:ℤ)^r * lucasFibLinear A B m [ZMOD L t] := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show m+2*t*(r+1)=(m+2*t*r)+2*t by ring,pow_succ']
      exact (step _).trans (by simpa only [neg_one_mul,mul_assoc,neg_mul,one_mul] using ih.neg)
  simpa [hu.neg_one_pow] using all u

private theorem positive_four_split (s : ℕ) (hs : 0 < s) :
    ∃ r u : ℕ, 1 ≤ r ∧ Odd u ∧ 4*s = 2*(2^r)*u := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : Odd s
    · exact ⟨1,s,by decide,h,by ring⟩
    have sh : s=2*(s/2) := by rw [Nat.odd_iff] at h; omega
    obtain ⟨r,u,hr,hu,h⟩ := ih (s/2) (by omega) (by omega)
    refine ⟨r+1,u,by omega,hu,?_⟩
    calc
      4*s = 2*(4*(s/2)) := by omega
      _ = 2*(2*2^r*u) := by rw [h]
      _ = _ := by rw [pow_succ]; ring

private theorem lucas_dyadic_mod_four (r : ℕ) :
    L (2^(r+1)) % 4 = 3 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have he : Even (2^(r+1) : ℕ) := even_two.pow_of_ne_zero (by omega)
    have h : L (2^(r+1)) ≡ 3 [ZMOD 4] := by simpa [Int.ModEq] using ih
    have h' := (h.pow 2).sub (Int.ModEq.refl (n:=4) 2)
    rw [show 2^(r+1+1) = 2*2^(r+1) by ring, lucas_double,he.neg_one_pow,mul_one]
    change L (2^(r+1))^2-2 ≡ (3:ℤ) [ZMOD 4]
    exact h'.trans (by decide)

private theorem lucas_dyadic_mod_57 (r : ℕ) :
    L (2^(r+2)) % 57 ∈ ({7,47,41,26} : Finset ℤ) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have he : Even (2^(r+2) : ℕ) := even_two.pow_of_ne_zero (by omega)
    rw [show 2^(r+1+2) = 2*2^(r+2) by ring,lucas_double,he.neg_one_pow,mul_one]
    have submod (z : ℤ) (hz : L (2^(r+2))%57=z) :
        (L (2^(r+2))^2-2)%57=(z^2-2)%57 := by
      have hm : L (2^(r+2)) ≡ z [ZMOD 57] := by rw [← hz]; simp [Int.ModEq]
      exact (hm.pow 2).sub (Int.ModEq.refl (n:=57) 2)
    simp only [Finset.mem_insert,Finset.mem_singleton] at ih
    rcases ih with h|h|h|h
    all_goals
      rw [submod _ h]
      decide

theorem lucasFibLinear_dyadic_exclusion (A B : ℤ) {anchor d : ℕ} {a x : ℤ}
    (hd : 0 < d) (hfour : 4 ∣ d)
    (base : lucasFibLinear A B anchor = 2*a^2)
    (later : lucasFibLinear A B (anchor+d) = 2*x^2)
    (coprime : ∀ r u : ℕ, 1 ≤ r → Odd u → d = 2*2^r*u → a.gcd (L (2^r))=1) : False := by
  obtain ⟨s,hs⟩ := hfour
  have hs0 : 0 < s := by omega
  obtain ⟨r,u,hr,hu,hstep⟩ := positive_four_split s hs0
  have hr0 : r≠0 := by omega
  have he : Even (2^r : ℕ) := even_two.pow_of_ne_zero hr0
  have hnorm : L (2^r) % 4 = 3 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    exact lucas_dyadic_mod_four k
  have ht := lucasFibLinear_shift A B anchor (2^r) u he hu
  rw [← hstep,← hs,later,base] at ht
  have ht' : 2*x^2 ≡ 2*(-(a^2)) [ZMOD L (2^r)] := by
    simpa only [mul_neg] using ht
  let M := (L (2^r)).toNat
  have hcast : (M : ℤ) = L (2^r) := Int.toNat_of_nonneg (lucas_pos _).le
  have hM : M%4=3 := by omega
  have h2 : (L (2^r)).gcd 2 = 1 := by
    rw [← hcast,Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    exact (Nat.coprime_two_left.mpr
      (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hM))).symm
  have hcancel := Int.ModEq.cancel_left_div_gcd (lucas_pos _) ht'
  rw [h2,Int.natCast_one,Int.ediv_one,← hcast] at hcancel
  exact neg_sq_not_sq hM (by simpa [hcast] using coprime r u hr hu (hs.trans hstep)) hcancel



private theorem dyadic_coprime_three_57 (a : ℤ) (ha : a=3 ∨ a=57)
    (r : ℕ) (hr : 2 ≤ r) : a.gcd (L (2^r))=1 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hr
  have hh : L (2^r) % 57 ∈ ({7,47,41,26} : Finset ℤ) := by
    simpa [hk,add_comm 2 k] using lucas_dyadic_mod_57 k
  rcases ha with rfl|rfl
  · have hh' : L (2^r) % 3 = 1 ∨ L (2^r)%3=2 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh
      omega
    rw [Int.gcd_comm,← Int.gcd_emod]
    rcases hh' with h|h
    all_goals rw [h]; decide
  · rw [Int.gcd_comm,← Int.gcd_emod]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with h|h|h|h
    all_goals rw [h]; decide

theorem dyadic_ge_two {d r u : ℕ} (h8 : d%8=0) (hr : 1≤r)
    (hu : Odd u) (he : d=2*2^r*u) : 2≤r := by
  by_contra! h
  have hr' : r=1 := by omega
  rw [hr'] at he
  simp at he
  rw [Nat.odd_iff] at hu
  omega

private theorem gapFive_mod_eight :
    ∀ j : Fin 12, ∀ m : Fin 8, j.val % 2 = 0 →
      ((m.val : ℤ)^2 ≡ L ((j.val+5)%12)-L j.val [ZMOD 8]) →
      j.val=0 ∨ j.val=10 := by
  decide +kernel

/-- Cohn's dyadic argument specialized to the literal positive Lucas
sequence. The only square differences at gap five are 9 and 3249. -/
theorem lucas_difference_gap_five {j : ℕ} {m : ℤ} :
    m^2=L (j+5)-L j ↔ (j=0 ∧ m^2=9) ∨ (j=12 ∧ m^2=3249) := by
  constructor
  · intro hm
    have hi := opposite_square_index_sum (i:=j+5) (j:=j) (by omega) hm
    have h_even : j%2=0 := by omega
    let j0 : Fin 12 := ⟨j%12,Nat.mod_lt _ (by decide)⟩
    let m0 : Fin 8 := ⟨(m%8).toNat,by
      have hl := Int.emod_nonneg m (by decide : (8:ℤ)≠0)
      have hu := Int.emod_lt_of_pos m (by decide : (0:ℤ)<8)
      omega⟩
    have hmod := lucas_square_modulus (p:=8) (period:=12)
      (by decide) (by decide) (by decide) hm
    have hcast : ((m0.val : ℕ) : ℤ)=m%8 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have hj0 : (j0.val+5)%12 = (j+5)%12 := by dsimp [j0]; omega
    have hcases : j%12=0 ∨ j%12=10 := gapFive_mod_eight j0 m0
      (by dsimp [j0]; omega) (by rw [hcast,hj0]; exact hmod)
    have hQ : gapFive (j+2)=2*m^2 := by rw [gapFive_eq,← hm]
    by_cases hj_zero : j=0
    · exact Or.inl ⟨hj_zero,hm.trans (by rw [hj_zero]; decide)⟩
    by_cases hj_twelve : j=12
    · exact Or.inr ⟨hj_twelve,hm.trans (by rw [hj_twelve]; decide)⟩
    exfalso
    rcases hcases with hzero|hten
    · by_cases h8 : j%8=0
      · exact lucasFibLinear_dyadic_exclusion 1 15 (anchor:=2) (d:=j) (a:=3) (x:=m)
          (by omega) (by omega) (by decide) (by simpa [add_comm 2 j] using hQ)
          (fun r u hr hu hd => dyadic_coprime_three_57 3 (Or.inl rfl) r
            (dyadic_ge_two h8 hr hu hd))
      · have hj12 : 12 < j := by omega
        have hlen : 14+(j-12)=j+2 := by omega
        exact lucasFibLinear_dyadic_exclusion 1 15 (anchor:=14) (d:=j-12) (a:=57) (x:=m)
          (by omega) (by omega) (by decide) (hlen.symm ▸ hQ)
          (fun r u hr hu hd => dyadic_coprime_three_57 57 (Or.inr rfl) r
            (dyadic_ge_two (by omega) hr hu hd))
    · exact lucasFibLinear_dyadic_exclusion 1 15 (anchor:=0) (d:=j+2) (a:=1) (x:=m)
        (by omega) (by omega) (by decide) (by simpa using hQ)
        (fun _ _ _ _ _ => by simp)
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact h.trans (by decide)
    · exact h.trans (by decide)



end OMA.A221471


/-! Exact modular and dyadic restrictions on small opposite-parity gaps. -/

namespace OMA.A221471.SmallGaps

open OMA.S_oeis_a221471

private def lucasPair : ℕ → ℤ × ℤ
  | 0 => (2,1)
  | n+1 => let (a,b) := lucasPair n; (b,a+b)

private theorem lucasPair_eq (n : ℕ) : lucasPair n = (L n,L (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lucasPair,ih]
    simp only [Prod.mk.injEq,true_and]
    rw [show L (n+1+1)=L (n+1)+L n by rfl]
    ring

private def fastL (n : ℕ) : ℤ := (lucasPair n).1

private theorem fastL_eq (n : ℕ) : fastL n = L n := congrArg Prod.fst (lucasPair_eq n)

private def feasible (p period i j : ℕ) : Bool :=
  (List.range p).any fun x =>
    decide ((x:ℤ)^2 ≡ fastL (i%period)-fastL (j%period) [ZMOD (p:ℤ)])

private theorem feasible_of_square {p period i j : ℕ} {m : ℤ}
    (hp : 0 < p) (hP : 0 < period)
    (h0 : fastL period ≡ fastL 0 [ZMOD (p:ℤ)])
    (h1 : fastL (period+1) ≡ fastL 1 [ZMOD (p:ℤ)])
    (hm : m^2=L i-L j) : feasible p period i j=true := by
  have hp' : (0:ℤ)<p := by exact_mod_cast hp
  have hl := Int.emod_nonneg m (ne_of_gt hp')
  have hu := Int.emod_lt_of_pos m hp'
  have hh := lucas_square_modulus hP (by simpa only [fastL_eq] using h0)
    (by simpa only [fastL_eq] using h1) hm
  let x := (m%(p:ℤ)).toNat
  have hx : (x:ℤ) = m%(p:ℤ) := Int.toNat_of_nonneg hl
  have hxp : x<p := by omega
  apply List.any_eq_true.mpr
  refine ⟨x,List.mem_range.mpr hxp,?_⟩
  exact decide_eq_true (by simpa only [hx,fastL_eq] using hh)

private theorem feasible_reduce_left {p period total j d : ℕ} (h : period ∣ total) :
    feasible p period (j%total+d) (j%total) = feasible p period (j+d) j := by
  have hj : (j%total)%period=j%period := Nat.mod_mod_of_dvd j h
  have hi : (j%total+d)%period=(j+d)%period := by
    calc
      _ = ((j%total)%period+d%period)%period := Nat.add_mod _ _ _
      _ = (j+d)%period := by rw [hj,← Nat.add_mod]
  simp only [feasible,hi,hj]

private theorem filter80 :
    ∀ i j : Fin 24, (i.val+24-j.val)%2 = 1 →
      feasible 80 24 i.val j.val=true →
      (i.val+24-j.val)%24 ∈ ([1,3,5,9,11,13,17,23] : List ℕ) := by
  decide +kernel

/-- A square difference at any odd gap is excluded in four residue
classes modulo 24, by the combined square restrictions modulo 80. -/
theorem square_odd_gap_classes {j d : ℕ} {m : ℤ} (hd : Odd d)
    (hm : m^2=L (j+d)-L j) :
    d%24 ∈ ([1,3,5,9,11,13,17,23] : List ℕ) := by
  let i0 : Fin 24 := ⟨(j+d)%24,Nat.mod_lt _ (by decide)⟩
  let j0 : Fin 24 := ⟨j%24,Nat.mod_lt _ (by decide)⟩
  have hf := feasible_of_square (p:=80) (period:=24) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm
  have hi : (i0.val+24-j0.val)%24=d%24 := by
    dsimp [i0,j0]
    omega
  have hpar : (i0.val+24-j0.val)%2=1 := by
    dsimp [i0,j0]
    rw [Nat.odd_iff] at hd
    omega
  have hp : feasible 80 24 i0.val j0.val=true := by
    simpa [i0,j0,feasible] using hf
  rw [← hi]
  exact filter80 i0 j0 hpar hp

private theorem filter9 :
    ∀ j : Fin 48, feasible 69 48 (j.val+9) j.val=true →
      feasible 80 24 (j.val+9) j.val=true →
      j.val%16=2 ∨ j.val%16=12 := by
  decide +kernel

private theorem filter11 :
    ∀ j : Fin 48, j.val%2=1 → feasible 32 48 (j.val+11) j.val=true →
      feasible 72 24 (j.val+11) j.val=true → (j.val+7)%8=0 := by
  decide +kernel

private theorem filter13 :
    ∀ j : Fin 48, feasible 69 48 (j.val+13) j.val=true →
      feasible 80 24 (j.val+13) j.val=true → (j.val+2)%16=0 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem filter17 :
    ∀ j : Fin 240, j.val%2=0 → feasible 41 40 (j.val+17) j.val=true →
      feasible 69 48 (j.val+17) j.val=true →
      feasible 77 80 (j.val+17) j.val=true → False := by
  decide +kernel

theorem gap_nine_classes {j : ℕ} {m : ℤ} (hm : m^2=L (j+9)-L j) :
    j%16=2 ∨ j%16=12 := by
  have h69 := feasible_of_square (p:=69) (period:=48) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm
  have h80 := feasible_of_square (p:=80) (period:=24) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm
  rw [← feasible_reduce_left (total:=48) (by decide)] at h69 h80
  have h := filter9 ⟨j%48,Nat.mod_lt _ (by decide)⟩ h69 h80
  simpa only [Nat.mod_mod_of_dvd j (by decide : 16∣48)] using h

theorem gap_eleven_class {j : ℕ} {m : ℤ} (hm : m^2=L (j+11)-L j) :
    (j+7)%8=0 := by
  have h32 := feasible_of_square (p:=32) (period:=48) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm
  have h72 := feasible_of_square (p:=72) (period:=24) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm
  rw [← feasible_reduce_left (total:=48) (by decide)] at h32 h72
  have hs := opposite_square_index_sum (i:=j+11) (j:=j) (by omega) hm
  have h := filter11 ⟨j%48,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) h32 h72
  dsimp at h
  omega

theorem gap_thirteen_class {j : ℕ} {m : ℤ} (hm : m^2=L (j+13)-L j) :
    (j+2)%16=0 := by
  have h69 := feasible_of_square (p:=69) (period:=48) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm
  have h80 := feasible_of_square (p:=80) (period:=24) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm
  rw [← feasible_reduce_left (total:=48) (by decide)] at h69 h80
  have h := filter13 ⟨j%48,Nat.mod_lt _ (by decide)⟩ h69 h80
  dsimp at h
  omega

theorem no_gap_seventeen {j : ℕ} {m : ℤ} (hm : m^2=L (j+17)-L j) : False := by
  have h41 := feasible_of_square (p:=41) (period:=40) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm
  have h69 := feasible_of_square (p:=69) (period:=48) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm
  have h77 := feasible_of_square (p:=77) (period:=80) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hm
  rw [← feasible_reduce_left (total:=240) (by decide)] at h41 h69 h77
  have hs := opposite_square_index_sum (i:=j+17) (j:=j) (by omega) hm
  exact filter17 ⟨j%240,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) h41 h69 h77



private theorem dyadic_residues (a : ℤ) (start : ℕ) (hstart : 0 < start)
    (S : Finset ℤ) (base : L (2^start) % a ∈ S)
    (closed : ∀ x∈S, (x^2-2)%a ∈ S) (r : ℕ) (hr : start≤r) :
    L (2^r) % a ∈ S := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hr
  subst r
  clear hr
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have he : Even (2^(start+k) : ℕ) := even_two.pow_of_ne_zero (by omega)
    rw [show 2^(start+(k+1))=2*2^(start+k) by rw [← Nat.add_assoc,pow_succ]; ring,
      lucas_double,he.neg_one_pow,mul_one]
    have hm : L (2^(start+k)) ≡ L (2^(start+k))%a [ZMOD a] := by simp [Int.ModEq]
    have hs := (hm.pow 2).sub (Int.ModEq.refl (n:=a) 2)
    change _ % a = _ % a at hs
    rw [hs]
    exact closed _ ih

private theorem dyadic_coprime (a : ℤ) (start : ℕ) (hstart : 0 < start)
    (S : Finset ℤ) (base : L (2^start) % a ∈ S)
    (closed : ∀ x∈S, (x^2-2)%a ∈ S)
    (gcd_one : ∀ x∈S, x.gcd a=1) (r : ℕ) (hr : start≤r) :
    a.gcd (L (2^r))=1 := by
  rw [Int.gcd_comm,← Int.gcd_emod]
  exact gcd_one _ (dyadic_residues a start hstart S base closed r hr)

private theorem coprime_2 (r : ℕ) (hr : 1≤r) : (2:ℤ).gcd (L (2^r))=1 :=
  dyadic_coprime 2 1 (by decide) {1} (by decide) (by decide) (by decide) r hr

private theorem coprime_6 (r : ℕ) (hr : 2≤r) : (6:ℤ).gcd (L (2^r))=1 :=
  dyadic_coprime 6 2 (by decide) {1,5} (by decide) (by decide) (by decide) r hr

private theorem coprime_14 (r : ℕ) (hr : 3≤r) : (14:ℤ).gcd (L (2^r))=1 :=
  dyadic_coprime 14 3 (by decide) {5,9} (by decide) (by decide) (by decide) r hr

private theorem dyadic_ge_three {d r u : ℕ} (h16 : d%16=0) (hr : 1≤r)
    (hu : Odd u) (he : d=2*2^r*u) : 3≤r := by
  have hr2 := dyadic_ge_two (by omega : d%8=0) hr hu he
  by_contra! h
  have hr' : r=2 := by omega
  rw [hr'] at he
  norm_num at he
  rw [Nat.odd_iff] at hu
  omega

/-- At gap nine there is exactly one square difference. -/
theorem lucas_difference_gap_nine {j : ℕ} {m : ℤ} :
    m^2=L (j+9)-L j ↔ j=2 ∧ m^2=196 := by
  constructor
  · intro hm
    have eq := lucasFibLinear_gap 4 40 4 9 (by decide) (by decide) j
    rw [← hm] at eq
    by_cases hj : j=2
    · exact ⟨hj,hm.trans (by rw [hj]; decide)⟩
    exfalso
    rcases gap_nine_classes hm with h2|h12
    · have hJ : 2<j := by omega
      exact lucasFibLinear_dyadic_exclusion 4 40 (anchor:=6) (d:=j-2) (a:=14) (x:=m)
        (by omega) (by omega) (by decide)
        ((show 6+(j-2)=j+4 by omega).symm ▸ eq)
        (fun r u hr hu hd => coprime_14 r (dyadic_ge_three (by omega) hr hu hd))
    · exact lucasFibLinear_dyadic_exclusion 4 40 (anchor:=0) (d:=j+4) (a:=2) (x:=m)
        (by omega) (by omega) (by decide) (by simpa using eq)
        (fun r _ hr _ _ => coprime_2 r hr)
  · rintro ⟨rfl,h⟩
    exact h.trans (by decide)

/-- Gap eleven is impossible, by comparing with the signed-index anchor −7. -/
theorem no_gap_eleven {j : ℕ} {m : ℤ} (hm : m^2=L (j+11)-L j) : False := by
  have eq := lucasFibLinear_gap 36 (-50) 7 11 (by decide) (by decide) j
  rw [← hm] at eq
  have h8 := gap_eleven_class hm
  exact lucasFibLinear_dyadic_exclusion 36 (-50) (anchor:=0) (d:=j+7) (a:=6) (x:=m)
    (by omega) (by omega) (by decide) (by simpa using eq)
    (fun r u hr hu hd => coprime_6 r (dyadic_ge_two h8 hr hu hd))

/-- Gap thirteen is impossible, by comparing with the signed-index anchor −2. -/
theorem no_gap_thirteen {j : ℕ} {m : ℤ} (hm : m^2=L (j+13)-L j) : False := by
  have eq := lucasFibLinear_gap 196 450 2 13 (by decide) (by decide) j
  rw [← hm] at eq
  have h16 := gap_thirteen_class hm
  exact lucasFibLinear_dyadic_exclusion 196 450 (anchor:=0) (d:=j+2) (a:=14) (x:=m)
    (by omega) (by omega) (by decide) (by simpa using eq)
    (fun r u hr hu hd => coprime_14 r (dyadic_ge_three h16 hr hu hd))

/-- The only possible odd gaps below 23 are 1, 3, 5 and 9.
The last two satisfy the corresponding exact equality cases. -/
theorem square_odd_gap_at_least_twenty_three {j d : ℕ} {m : ℤ} (hd : Odd d)
    (hm : m^2=L (j+d)-L j) :
    d=1 ∨ d=3 ∨ (d=5 ∧ (j=0 ∨ j=12)) ∨ (d=9 ∧ j=2) ∨ 23≤d := by
  by_cases h : 23≤d
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hh := square_odd_gap_classes hd hm
  rw [Nat.mod_eq_of_lt (by omega : d<24)] at hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · have hg := lucas_difference_gap_five.mp hm
    exact Or.inr (Or.inr (Or.inl ⟨rfl,hg.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,(lucas_difference_gap_nine.mp hm).1⟩)))
  · exact (no_gap_eleven hm).elim
  · exact (no_gap_thirteen hm).elim
  · exact (no_gap_seventeen hm).elim
  · omega



private structure SqProbe where
  modulus : ℕ
  period : ℕ
  squareMask : ℕ

private def SqProbe.valid (T : ℕ) (p : SqProbe) : Bool :=
  decide (0<p.modulus ∧ 0<p.period ∧ p.period∣T) &&
  decide (fastL p.period ≡ fastL 0 [ZMOD (p.modulus:ℤ)]) &&
  decide (fastL (p.period+1) ≡ fastL 1 [ZMOD (p.modulus:ℤ)]) &&
  (List.range p.modulus).all (fun x => p.squareMask.testBit (x*x % p.modulus))

private def SqProbe.holds (p : SqProbe) (d j : ℕ) : Bool :=
  p.squareMask.testBit (((fastL ((j+d)%p.period)-fastL (j%p.period)) %
    (p.modulus:ℤ)).toNat)

private theorem SqProbe.holds_of_square {p : SqProbe} {T j d : ℕ} {m : ℤ}
    (h : p.valid T=true) (hm : m^2=L (j+d)-L j) :
    p.holds d (j%T)=true := by
  simp only [SqProbe.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,hP,ht⟩,h0⟩,h1⟩,hmask⟩ := h
  have hh := lucas_square_modulus hP (by simpa only [fastL_eq] using h0)
    (by simpa only [fastL_eq] using h1) hm
  let q := p.modulus
  let x := (m%(q:ℤ)).toNat
  have hp' : (0:ℤ)<q := by exact_mod_cast hp
  have hx : (x:ℤ)=m%(q:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp'))
  have hxp : x<q := by
    have hu := Int.emod_lt_of_pos m hp'
    omega
  have hbit := List.all_eq_true.mp hmask x (List.mem_range.mpr hxp)
  have he : x*x%q = ((L ((j+d)%p.period)-L (j%p.period))%(q:ℤ)).toNat := by
    change (m%(q:ℤ))^2%(q:ℤ) =
      (L ((j+d)%p.period)-L (j%p.period))%(q:ℤ) at hh
    rw [← hx] at hh
    rw [← hh,pow_two]
    exact (by rw [← Int.natCast_mul,← Int.natCast_emod,Int.toNat_natCast])
  have hj : (j%T)%p.period=j%p.period := Nat.mod_mod_of_dvd j ht
  have hjd : (j%T+d)%p.period=(j+d)%p.period := by
    calc
      _ = ((j%T)%p.period+d%p.period)%p.period := Nat.add_mod _ _ _
      _ = (j+d)%p.period := by rw [hj,← Nat.add_mod]
  change p.squareMask.testBit (x*x % q)=true at hbit
  rw [he] at hbit
  simpa only [SqProbe.holds,fastL_eq,hj,hjd] using hbit

private theorem all_probes_hold {T j d : ℕ} {m : ℤ} {ps : List SqProbe}
    (h : ps.all (SqProbe.valid T)=true) (hm : m^2=L (j+d)-L j) :
    ps.all (fun p => p.holds d (j%T))=true := by
  apply List.all_eq_true.mpr
  intro p hp
  exact SqProbe.holds_of_square (List.all_eq_true.mp h p hp) hm

private def verifyGapFilter (d T : ℕ) (ps : List SqProbe) (conclusion : ℕ→Bool) : Bool :=
  decide (0<T ∧ T%4=0) &&
  ps.all (SqProbe.valid T) &&
  (List.range T).all fun j =>
    if (2*j+d)%4=1 && ps.all (fun p => p.holds d j) then conclusion j else true

private theorem verifiedGapFilter_sound {T j d : ℕ} {m : ℤ} {ps : List SqProbe}
    {conclusion : ℕ→Bool}
    (h : verifyGapFilter d T ps conclusion=true)
    (odd_gap : Odd d) (hm : m^2=L (j+d)-L j) : conclusion (j%T)=true := by
  simp only [verifyGapFilter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpos,hT⟩,hprobes⟩,hcheck⟩ := h
  have hd : d%2=1 := Nat.odd_iff.mp odd_gap
  have hs := opposite_square_index_sum (i:=j+d) (j:=j) (by omega) hm
  have hsT : (2*(j%T)+d)%4=1 := by
    have hdiv : 4∣T := Nat.dvd_of_mod_eq_zero hT
    have he := Nat.mod_mod_of_dvd j hdiv
    have h₁ : (2*(j%T)+d)%4=((2*(j%T))%4+d%4)%4 := Nat.add_mod _ _ _
    have h₂ : (2*j+d)%4=(2*j%4+d%4)%4 := Nat.add_mod _ _ _
    rw [h₁,h₂] at *
    have hm : 2*(j%T)%4=2*j%4 := by omega
    rw [hm]
    omega
  have hh := all_probes_hold hprobes hm
  have hv := List.all_eq_true.mp hcheck (j%T) (List.mem_range.mpr (Nat.mod_lt _ hpos))
  simpa [hsT,hh] using hv


private def probe_29 : SqProbe := ⟨29,14,0x13d122f3⟩

private def probe_32 : SqProbe := ⟨32,48,0x2030213⟩

private def probe_41 : SqProbe := ⟨41,40,0x1b382b50737⟩

private def probe_44 : SqProbe := ⟨44,30,0x3202111233⟩

private def probe_54 : SqProbe := ⟨54,72,0x1249349a492693⟩

private def probe_55 : SqProbe := ⟨55,20,0x230148611ca33⟩

private def probe_56 : SqProbe := ⟨56,48,0x2101112010313⟩

private def probe_61 : SqProbe := ⟨61,60,0x1713e6940a59f23b⟩

private def probe_62 : SqProbe := ⟨62,30,0x90ea3db921d47b7⟩

private def probe_68 : SqProbe := ⟨68,36,0x11032001302232313⟩

private def probe_69 : SqProbe := ⟨69,48,0x104d340908b05325b⟩

private def probe_70 : SqProbe := ⟨70,48,0x3110e50986221ca13⟩

private def probe_75 : SqProbe := ⟨75,40,0x25204a409483290253⟩

private def probe_76 : SqProbe := ⟨76,18,0x2112202301013130233⟩

private def probe_77 : SqProbe := ⟨77,80,0xc91522143002c1ca13⟩

private def probe_80 : SqProbe := ⟨80,24,0x30002021002110213⟩

private def probe_95 : SqProbe := ⟨95,36,0x23140520c2309847190a73⟩

private def probe_160 : SqProbe := ⟨160,48,0x3000202000211020300030002021002010213⟩

private def probe_232 : SqProbe := ⟨232,84,0x1201131010001003020103111203110011110300030212001213110213⟩

private def probe_305 : SqProbe := ⟨305,60,0x1310e6100a519023388e30804209805184e12102121c86280641080431c47310262940219c233⟩

private def probe_421 : SqProbe := ⟨421,84,0x1756731e5683b44a660dfb81977f38db0e4ead3405d0eba5e252001291e975c2e80b2d5c9c36c73fba6077ec19948b705a9e339abb⟩

private def probe_440 : SqProbe := ⟨440,60,0x100031002000012100300001100001002111003010001100310020210021102000001010012000110020300011102101002110213⟩

private def probe_445 : SqProbe := ⟨445,44,0x131c23100a6318402140731c8619c81114a428023018a6090e6008821044019c241946031005094a2204e6184e3380a10086319402310e33⟩

private def probe_480 : SqProbe := ⟨480,48,0x200000200001002010003000202000201001200010002000002010203000200000210000002010003000202000211000200010002001002010213⟩

private def probe_620 : SqProbe := ⟨620,60,0x220102001002100022102121003310032002200001210002000310000310203002220021100010002131001010220100320003110001002311021100232002030000310210102231002110233⟩

private def probe_645 : SqProbe := ⟨645,88,0x100020980410c001144209000300a6114810106500486004832904000080110830882030c020900301840204200848109844100a60904001824200221044308865200a019041280051042011083218653⟩

private def probe_672 : SqProbe := ⟨672,48,0x3000200010201000202000002000202000011000002010200001200010202000002010203001000000003000200010201001202000012000202000001000002010210000200010202001002010213⟩

private def probe_680 : SqProbe := ⟨680,36,0x10030000100002110010100011020300031102000000000211100010001300030102110000010002100111001200030002031001010001100210001110020002020003110003000110021210011002001002010213⟩

private def probe_760 : SqProbe := ⟨760,36,0x2000201000110021210020000101003000201100001000110000102110002100013100211001200030100111003100002000010021300030102000001010010000211020210001102021001100003000111000310010002101003110213⟩

private def probe_816 : SqProbe := ⟨816,72,0x200010002001000000200000202010211000000000212001000000013000202010003000000000211001002000202000202010200001002000011001200010203001200010001000202010010000002000203001002000010001200010012001202010213⟩

private def probe_844 : SqProbe := ⟨844,42,0x2312023323010012312001300113301332102133130200232102202210033030201302210132102222023303113323201100212101010311221301022001203313111010032133223130122110313131212331132020011030023222231201312230132303003312233⟩

private def probe_856 : SqProbe := ⟨856,72,0x302111300000212130111030301001302000100021211020110011003110010111103131100130103010201021213111302001301101001111002020303101112101212011202001000010312021302130013100103111011131003101210120210010313131202011213⟩

private def probe_903 : SqProbe := ⟨903,176,0x14080830402480030414804020c801045800100140920800a04241021024148860200a0520482800c141000008301265029104049820840000221008000109120a48800264020300141940244204061809204141960804801224801220040140a4c20020580012c0091602081002218213⟩

private def probe_912 : SqProbe := ⟨912,72,0x1200010001001002000002001000010202000002000201001000010211000200000213001200000003000000000212000202000013000202010200000000010003001002000010001202010012000200010010001200000210001202000201000002010011000202010202001002010213⟩

private def probe_967 : SqProbe := ⟨967,176,0x172e19bc46d79ba1303da66e82de8d060a011ab3993d69a99409f6fc90e3147c05cd400613c9de4b96865be23896d887976155d7fb38fab1d750a95b17256af51472a0e320145579161ee496e3b8259e962d846c379ffd4c5fc1d738f6c0906fd66a69436632a77faf9f4e84be899a43f37a26149dc2678b17⟩

private def probe_995 : SqProbe := ⟨995,44,0x21114822148031805380c0194460180438426290a3294673104328c2408c0021022384a0388a40102038c6510066108c72848611840198200006538c61310610804139ce3204e521486188042948139441080e331cc2280e2180a3318e708cc308825390011082230883180c721c85104e438047210e6118a6114633⟩

private def probe_1060 : SqProbe := ⟨1060,108,0x1023010011100031000000233000320022010023000301003200212000110003210231000000020210220000311022110033002211022300001102101000000023102130002200012100130020300031002011001300033100000023000222002031023210203102221002210010102210021000002100211020200211002111023010213⟩

private def probe_1104 : SqProbe := ⟨1104,48,0x202000010001200010010000200000202000200010202001200010001001002010002000000010211000002010202001000000012001200000203000002000003001202000212000000010210001000000201001202010201001202000210001000000013001002010000000200010013000202000001000002000211000202010013001002010213⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_17_check :
    verifyGapFilter 17 240 [probe_41,probe_69,probe_77] (fun _ => false) = true := by decide +kernel

private theorem no_gap_17 {j : ℕ} {m : ℤ} (hm : m^2=L (j+17)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_17_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_23_check :
    verifyGapFilter 23 48 [probe_32,probe_69,probe_70] (fun _ => false) = true := by decide +kernel

private theorem no_gap_23 {j : ℕ} {m : ℤ} (hm : m^2=L (j+23)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_23_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_25_check :
    verifyGapFilter 25 240 [probe_32,probe_41,probe_62,probe_75] (fun _ => false) = true := by decide +kernel

private theorem no_gap_25 {j : ℕ} {m : ℤ} (hm : m^2=L (j+25)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_25_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_27_check :
    verifyGapFilter 27 48 [probe_32] (fun _ => false) = true := by decide +kernel

private theorem no_gap_27 {j : ℕ} {m : ℤ} (hm : m^2=L (j+27)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_27_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_33_check :
    verifyGapFilter 33 48 [probe_32] (fun _ => false) = true := by decide +kernel

private theorem no_gap_33 {j : ℕ} {m : ℤ} (hm : m^2=L (j+33)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_33_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_35_check :
    verifyGapFilter 35 80 [probe_77] (fun _ => false) = true := by decide +kernel

private theorem no_gap_35 {j : ℕ} {m : ℤ} (hm : m^2=L (j+35)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_35_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_37_check :
    verifyGapFilter 37 80 [probe_41,probe_77] (fun _ => false) = true := by decide +kernel

private theorem no_gap_37 {j : ℕ} {m : ℤ} (hm : m^2=L (j+37)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_37_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_41_check :
    verifyGapFilter 41 240 [probe_44,probe_61,probe_62] (fun _ => false) = true := by decide +kernel

private theorem no_gap_41 {j : ℕ} {m : ℤ} (hm : m^2=L (j+41)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_41_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_47_check :
    verifyGapFilter 47 240 [probe_41,probe_61,probe_62] (fun _ => false) = true := by decide +kernel

private theorem no_gap_47 {j : ℕ} {m : ℤ} (hm : m^2=L (j+47)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_47_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_49_check :
    verifyGapFilter 49 112 [probe_29] (fun _ => false) = true := by decide +kernel

private theorem no_gap_49 {j : ℕ} {m : ℤ} (hm : m^2=L (j+49)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_49_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_51_check :
    verifyGapFilter 51 240 [probe_44,probe_61] (fun _ => false) = true := by decide +kernel

private theorem no_gap_51 {j : ℕ} {m : ℤ} (hm : m^2=L (j+51)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_51_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_53_check :
    verifyGapFilter 53 240 [probe_41,probe_44,probe_61] (fun _ => false) = true := by decide +kernel

private theorem no_gap_53 {j : ℕ} {m : ℤ} (hm : m^2=L (j+53)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_53_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_57_check :
    verifyGapFilter 57 176 [probe_645,probe_903,probe_445,probe_995,probe_967] (fun _ => false) = true := by decide +kernel

private theorem no_gap_57 {j : ℕ} {m : ℤ} (hm : m^2=L (j+57)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_57_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_59_check :
    verifyGapFilter 59 144 [probe_32,probe_54,probe_76] (fun _ => false) = true := by decide +kernel

private theorem no_gap_59 {j : ℕ} {m : ℤ} (hm : m^2=L (j+59)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_59_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_61_check :
    verifyGapFilter 61 240 [probe_41,probe_77,probe_80] (fun _ => false) = true := by decide +kernel

private theorem no_gap_61 {j : ℕ} {m : ℤ} (hm : m^2=L (j+61)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_61_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_65_check :
    verifyGapFilter 65 144 [probe_56,probe_68,probe_69,probe_76] (fun _ => false) = true := by decide +kernel

private theorem no_gap_65 {j : ℕ} {m : ℤ} (hm : m^2=L (j+65)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_65_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_71_check :
    verifyGapFilter 71 48 [probe_480,probe_672,probe_1104] (fun _ => false) = true := by decide +kernel

private theorem no_gap_71 {j : ℕ} {m : ℤ} (hm : m^2=L (j+71)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_71_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_73_check :
    verifyGapFilter 73 84 [probe_232,probe_844,probe_421] (fun _ => false) = true := by decide +kernel

private theorem no_gap_73 {j : ℕ} {m : ℤ} (hm : m^2=L (j+73)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_73_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_75_check :
    verifyGapFilter 75 20 [probe_55] (fun _ => false) = true := by decide +kernel

private theorem no_gap_75 {j : ℕ} {m : ℤ} (hm : m^2=L (j+75)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_75_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_77_check :
    verifyGapFilter 77 28 [probe_29] (fun _ => false) = true := by decide +kernel

private theorem no_gap_77 {j : ℕ} {m : ℤ} (hm : m^2=L (j+77)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_77_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_81_check :
    verifyGapFilter 81 48 [probe_160] (fun _ => false) = true := by decide +kernel

private theorem no_gap_81 {j : ℕ} {m : ℤ} (hm : m^2=L (j+81)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_81_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_83_check :
    verifyGapFilter 83 60 [probe_620,probe_440,probe_305] (fun _ => false) = true := by decide +kernel

private theorem no_gap_83 {j : ℕ} {m : ℤ} (hm : m^2=L (j+83)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_83_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_85_check :
    verifyGapFilter 85 44 [probe_995,probe_445] (fun _ => false) = true := by decide +kernel

private theorem no_gap_85 {j : ℕ} {m : ℤ} (hm : m^2=L (j+85)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_85_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_89_check :
    verifyGapFilter 89 108 [probe_680,probe_760,probe_1060] (fun _ => false) = true := by decide +kernel

private theorem no_gap_89 {j : ℕ} {m : ℤ} (hm : m^2=L (j+89)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_89_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_95_check :
    verifyGapFilter 95 20 [probe_55] (fun _ => false) = true := by decide +kernel

private theorem no_gap_95 {j : ℕ} {m : ℤ} (hm : m^2=L (j+95)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_95_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_97_check :
    verifyGapFilter 97 72 [probe_816,probe_912,probe_856] (fun _ => false) = true := by decide +kernel

private theorem no_gap_97 {j : ℕ} {m : ℤ} (hm : m^2=L (j+97)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_97_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_99_check :
    verifyGapFilter 99 36 [probe_95] (fun _ => false) = true := by decide +kernel

private theorem no_gap_99 {j : ℕ} {m : ℤ} (hm : m^2=L (j+99)-L j) : False :=
  Bool.false_ne_true (verifiedGapFilter_sound filter_99_check (by decide) hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem filter_29_check :
    verifyGapFilter 29 144 [probe_56,probe_68,probe_69,probe_76] (fun j => decide ((j+12)%8=0)) = true := by decide +kernel

private theorem no_gap_twenty_nine {j : ℕ} {m : ℤ} (hm : m^2=L (j+29)-L j) : False := by
  have eq := lucasFibLinear_gap 3249 8705 12 29 (by decide +kernel) (by decide +kernel) j
  rw [← hm] at eq
  have hcut := verifiedGapFilter_sound filter_29_check (by decide) hm
  have h8 : (j+12)%8=0 := by
    have hh := of_decide_eq_true hcut
    omega
  exact lucasFibLinear_dyadic_exclusion 3249 8705 (anchor:=0) (d:=j+12) (a:=57) (x:=m)
    (by omega) (by omega) (by decide) (by simpa using eq)
    (fun r u hr hu hd => dyadic_coprime 57 2 (by decide) {7,47,41,26}
      (by decide) (by decide) (by decide) r (dyadic_ge_two h8 hr hu hd))


private theorem cover_odd_gaps_under_101 :
    ∀ d : Fin 101, d.val%2=1 →
      d.val%24 ∈ ([1,3,5,9,11,13,17,23] : List ℕ) →
      d.val ∈ ([1,3,5,9,11,13,29] : List ℕ) ∨ d.val ∈ ([17,23,25,27,33,35,37,41,47,49,51,53,57,59,61,65,71,73,75,77,81,83,85,89,95,97,99] : List ℕ) := by
  decide +kernel

private theorem excluded_gaps_under_101 {j d : ℕ} {m : ℤ}
    (hd : d ∈ ([17,23,25,27,33,35,37,41,47,49,51,53,57,59,61,65,71,73,75,77,81,83,85,89,95,97,99] : List ℕ)) (hm : m^2=L (j+d)-L j) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact no_gap_17 hm

  · exact no_gap_23 hm

  · exact no_gap_25 hm

  · exact no_gap_27 hm

  · exact no_gap_33 hm

  · exact no_gap_35 hm

  · exact no_gap_37 hm

  · exact no_gap_41 hm

  · exact no_gap_47 hm

  · exact no_gap_49 hm

  · exact no_gap_51 hm

  · exact no_gap_53 hm

  · exact no_gap_57 hm

  · exact no_gap_59 hm

  · exact no_gap_61 hm

  · exact no_gap_65 hm

  · exact no_gap_71 hm

  · exact no_gap_73 hm

  · exact no_gap_75 hm

  · exact no_gap_77 hm

  · exact no_gap_81 hm

  · exact no_gap_83 hm

  · exact no_gap_85 hm

  · exact no_gap_89 hm

  · exact no_gap_95 hm

  · exact no_gap_97 hm

  · exact no_gap_99 hm


/-- Below 101, only the four displayed odd gaps can give square Lucas differences. -/
theorem square_odd_gap_at_least_one_hundred_one {j d : ℕ} {m : ℤ} (hd : Odd d)
    (hm : m^2=L (j+d)-L j) :
    d=1 ∨ d=3 ∨ (d=5 ∧ (j=0 ∨ j=12)) ∨ (d=9 ∧ j=2) ∨ 101≤d := by
  by_cases hb : d<101
  · have hh := cover_odd_gaps_under_101 ⟨d,hb⟩ (Nat.odd_iff.mp hd)
      (square_odd_gap_classes hd hm)
    rcases hh with hh|hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · have hg := lucas_difference_gap_five.mp hm
        exact Or.inr (Or.inr (Or.inl ⟨rfl,hg.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,(lucas_difference_gap_nine.mp hm).1⟩)))
      · exact (no_gap_eleven hm).elim
      · exact (no_gap_thirteen hm).elim
      · exact (no_gap_twenty_nine hm).elim
    · exact (excluded_gaps_under_101 hx hm).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

private theorem SqProbe.holds_congr {p : SqProbe} {d e j T : ℕ}
    (h : p.valid T=true) (hde : d%T=e%T) :
    p.holds d j = p.holds e j := by
  simp only [SqProbe.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : p.period ∣ T := h.1.1.1.2.2
  have hcongr : d%p.period=e%p.period := by
    calc
      _ = (d%T)%p.period := (Nat.mod_mod_of_dvd d hp).symm
      _ = (e%T)%p.period := by rw [hde]
      _ = _ := Nat.mod_mod_of_dvd e hp
  have hh : (j+d)%p.period=(j+e)%p.period := by
    calc
      _ = (j%p.period+d%p.period)%p.period := Nat.add_mod _ _ _
      _ = _ := by rw [hcongr,← Nat.add_mod]
  simp only [SqProbe.holds,hh]

private theorem verifiedGapFilter_congr {T j d e : ℕ} {m : ℤ} {ps : List SqProbe}
    {conclusion : ℕ→Bool}
    (h : verifyGapFilter e T ps conclusion=true)
    (hde : d%T=e%T) (odd_gap : Odd d) (hm : m^2=L (j+d)-L j) :
    conclusion (j%T)=true := by
  simp only [verifyGapFilter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpos,hT⟩,hprobes⟩,hcheck⟩ := h
  have hd : d%2=1 := Nat.odd_iff.mp odd_gap
  have hs := opposite_square_index_sum (i:=j+d) (j:=j) (by omega) hm
  have hdiv : 4∣T := Nat.dvd_of_mod_eq_zero hT
  have hj4 := Nat.mod_mod_of_dvd j hdiv
  have hde4 : d%4=e%4 := by
    rw [← Nat.mod_mod_of_dvd d hdiv,← Nat.mod_mod_of_dvd e hdiv,hde]
  have hsT : (2*(j%T)+e)%4=1 := by omega
  have hh := all_probes_hold hprobes hm
  have he : ps.all (fun p => p.holds e (j%T))=true := by
    apply List.all_eq_true.mpr
    intro p hp
    rw [← SqProbe.holds_congr (List.all_eq_true.mp hprobes p hp) hde]
    exact List.all_eq_true.mp hh p hp
  have hv := List.all_eq_true.mp hcheck (j%T) (List.mem_range.mpr (Nat.mod_lt _ hpos))
  simpa [hsT,he] using hv


/-- Each pair records a gap representative and its forbidden period. -/
private def forbiddenPeriods : List (ℕ × ℕ) :=
  [(7,24),
   (15,24),
   (19,24),
   (21,24),
   (17,240),
   (23,48),
   (25,240),
   (27,48),
   (33,48),
   (35,80),
   (37,80),
   (41,240),
   (47,240),
   (49,112),
   (51,240),
   (53,240),
   (57,176),
   (59,144),
   (61,240),
   (65,144),
   (71,48),
   (73,84),
   (75,20),
   (77,28),
   (81,48),
   (83,60),
   (85,44),
   (89,108),
   (95,20),
   (97,72),
   (99,36)]

/-- A square difference at an odd gap avoids every certified residue
class, for arbitrarily large indices and gaps. -/
theorem square_gap_avoids_periods {j d : ℕ} {m : ℤ} (hd : Odd d) (hm : m^2=L (j+d)-L j)
    {q : ℕ × ℕ} (hq : q∈forbiddenPeriods) : d%q.2≠q.1%q.2 := by
  intro h
  simp only [forbiddenPeriods,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hh := square_odd_gap_classes hd hm
    change d%24=7 at h
    rw [h] at hh
    exact (by decide : 7 ∉ ([1,3,5,9,11,13,17,23] : List ℕ)) hh
  · have hh := square_odd_gap_classes hd hm
    change d%24=15 at h
    rw [h] at hh
    exact (by decide : 15 ∉ ([1,3,5,9,11,13,17,23] : List ℕ)) hh
  · have hh := square_odd_gap_classes hd hm
    change d%24=19 at h
    rw [h] at hh
    exact (by decide : 19 ∉ ([1,3,5,9,11,13,17,23] : List ℕ)) hh
  · have hh := square_odd_gap_classes hd hm
    change d%24=21 at h
    rw [h] at hh
    exact (by decide : 21 ∉ ([1,3,5,9,11,13,17,23] : List ℕ)) hh
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_17_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_23_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_25_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_27_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_33_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_35_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_37_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_41_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_47_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_49_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_51_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_53_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_57_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_59_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_61_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_65_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_71_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_73_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_75_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_77_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_81_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_83_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_85_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_89_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_95_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_97_check h hd hm)
  · exact Bool.false_ne_true (verifiedGapFilter_congr filter_99_check h hd hm)

theorem square_gap_twenty_nine_class {j d : ℕ} {m : ℤ} (hd : Odd d)
    (hclass : d%144=29) (hm : m^2=L (j+d)-L j) : (j+12)%8=0 := by
  have hc := verifiedGapFilter_congr filter_29_check hclass hd hm
  have h := of_decide_eq_true hc
  omega



private def passesPeriods (ps : List (ℕ×ℕ)) (n : ℕ) : Bool :=
  ps.all (fun q => n%q.2 != q.1%q.2)

private def periodBlock (p : ℕ) : List (ℕ×ℕ) :=
  forbiddenPeriods.filter (fun q => decide (q.2∣432*p ∧ (p=1 ∨ ¬q.2∣432)))

private theorem period_block_cover :
    ∀ q∈forbiddenPeriods,
      q ∈ periodBlock 1 ∨ q ∈ periodBlock 5 ∨ q ∈ periodBlock 7 ∨ q ∈ periodBlock 11 := by
  decide +kernel

private theorem periods_split (n : ℕ) :
    passesPeriods forbiddenPeriods n =
      (passesPeriods (periodBlock 1) n && passesPeriods (periodBlock 5) n &&
        passesPeriods (periodBlock 7) n && passesPeriods (periodBlock 11) n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  constructor
  · intro h
    have H (p : ℕ) : passesPeriods (periodBlock p) n = true := by
      apply List.all_eq_true.mpr
      intro q hq
      exact List.all_eq_true.mp h q (List.mem_filter.mp hq).1
    exact ⟨⟨⟨H 1,H 5⟩,H 7⟩,H 11⟩
  · rintro ⟨⟨⟨h1,h5⟩,h7⟩,h11⟩
    apply List.all_eq_true.mpr
    intro q hq
    rcases period_block_cover q hq with h|h|h|h
    · exact List.all_eq_true.mp h1 q h
    · exact List.all_eq_true.mp h5 q h
    · exact List.all_eq_true.mp h7 q h
    · exact List.all_eq_true.mp h11 q h

private theorem block_period (p r t : ℕ) :
    passesPeriods (periodBlock p) (r+432*t) =
      passesPeriods (periodBlock p) (r+432*(t%p)) := by
  have H (q : ℕ×ℕ) (hq : q∈periodBlock p) :
      (r+432*t)%q.2 = (r+432*(t%p))%q.2 := by
    have hd : q.2 ∣ 432*p := (of_decide_eq_true (List.mem_filter.mp hq).2).1
    have ht : r+432*t = r+432*(t%p)+(432*p)*(t/p) := by
      conv_lhs => rw [← Nat.mod_add_div t p]
      ring
    rw [ht,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _),add_zero,Nat.mod_mod]
  apply Bool.eq_iff_iff.mpr
  unfold passesPeriods
  simp only [List.all_eq_true]
  constructor
  · intro h q hq
    simpa only [H q hq] using h q hq
  · intro h q hq
    simpa only [H q hq] using h q hq

/-- The parity and 31 periodic exclusions tested on a candidate gap. -/
private def residueOdd (d : ℕ) : Bool :=
  decide (d%2=1) && passesPeriods forbiddenPeriods d

private theorem residue_row (r t : ℕ) :
    residueOdd (r+432*t) =
      (decide (r%2=1) && passesPeriods (periodBlock 1) r &&
       passesPeriods (periodBlock 5) (r+432*(t%5)) &&
       passesPeriods (periodBlock 7) (r+432*(t%7)) &&
       passesPeriods (periodBlock 11) (r+432*(t%11))) := by
  unfold residueOdd
  rw [periods_split, block_period 1,block_period 5,block_period 7,block_period 11]
  have h : (r+432*t)%2=r%2 := by omega
  rw [h]
  simp [Nat.mod_one,Bool.and_assoc]

private def coordinates : Fin 432 × Fin 385 ≃ Fin 166320 where
  toFun := fun x => ⟨x.1.val+432*x.2.val,by omega⟩
  invFun := fun x => (⟨x.val%432,by omega⟩,⟨x.val/432,by omega⟩)
  left_inv := by
    intro x
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv := by
    intro x
    apply Fin.ext
    dsimp
    omega

private def coprimeCoordinates : Fin 385 ≃ Fin 5 × Fin 7 × Fin 11 where
  toFun := fun x => (⟨x.val%5,by omega⟩,⟨x.val%7,by omega⟩,⟨x.val%11,by omega⟩)
  invFun := fun x => ⟨(231*x.1.val+330*x.2.1.val+210*x.2.2.val)%385,by omega⟩
  left_inv := by
    intro x
    apply Fin.ext
    dsimp
    omega
  right_inv := by
    intro x
    apply Prod.ext
    · apply Fin.ext
      dsimp
      omega
    · apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

private def indicator (b : Bool) : ℕ := if b then 1 else 0

private theorem indicator_and (a b : Bool) : indicator (a&&b)=indicator a*indicator b := by
  cases a <;> cases b <;> rfl

private def rowCount (r : Fin 432) : ℕ :=
  indicator (decide (r.val%2=1) && passesPeriods (periodBlock 1) r.val) *
  (∑ a : Fin 5, indicator (passesPeriods (periodBlock 5) (r.val+432*a.val))) *
  (∑ a : Fin 7, indicator (passesPeriods (periodBlock 7) (r.val+432*a.val))) *
  (∑ a : Fin 11, indicator (passesPeriods (periodBlock 11) (r.val+432*a.val)))

private theorem count_row (r : Fin 432) :
    (∑ t : Fin 385, indicator (residueOdd (r.val+432*t.val))) = rowCount r := by
  let f (v : Fin 5 × Fin 7 × Fin 11) :=
    indicator (decide (r.val%2=1) && passesPeriods (periodBlock 1) r.val) *
    indicator (passesPeriods (periodBlock 5) (r.val+432*v.1.val)) *
    indicator (passesPeriods (periodBlock 7) (r.val+432*v.2.1.val)) *
    indicator (passesPeriods (periodBlock 11) (r.val+432*v.2.2.val))
  have h : (∑ t : Fin 385, indicator (residueOdd (r.val+432*t.val))) =
      ∑ v : Fin 5 × Fin 7 × Fin 11, f v := Fintype.sum_equiv coprimeCoordinates _ _ (by
        intro t
        rw [residue_row,indicator_and,indicator_and,indicator_and]
        rfl)
  rw [h,Fintype.sum_prod_type]
  simp only [f,rowCount,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]

/-- Exactly 21,615 odd residues survive the periodic gap exclusions. -/
theorem period_residue_count :
    (∑ d : Fin 166320, indicator (residueOdd d.val)) = 21615 := by
  have h : (∑ d : Fin 166320, indicator (residueOdd d.val)) =
      ∑ x : Fin 432 × Fin 385, indicator (residueOdd (x.1.val+432*x.2.val)) :=
    (Fintype.sum_equiv coordinates _ _ (fun _ => rfl)).symm
  rw [h,Fintype.sum_prod_type]
  simp only [count_row]
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 0 in
  decide +kernel



/-- Every odd gap producing a square has an admissible residue modulo 166320. -/
theorem square_gap_residue_necessary {j d : ℕ} {m : ℤ} (hd : Odd d)
    (hm : m^2=L (j+d)-L j) : residueOdd (d%166320) = true := by
  unfold residueOdd passesPeriods
  simp only [Bool.and_eq_true]
  refine ⟨?_,List.all_eq_true.mpr ?_⟩
  · have hh := Nat.odd_iff.mp hd
    exact decide_eq_true (by rw [Nat.mod_mod_of_dvd d (by decide : 2∣166320),hh])
  · intro q hq
    have hh : ∀ q ∈ forbiddenPeriods, q.2∣166320 := by decide +kernel
    rw [bne_iff_ne, Nat.mod_mod_of_dvd d (hh q hq)]
    exact square_gap_avoids_periods hd hm hq

private theorem bool_card_eq_sum {ι : Type*} [Fintype ι] (f : ι → Bool) :
    (Finset.univ.filter (fun x => f x = true)).card = ∑ x, indicator (f x) :=
  (Finset.sum_boole (R := ℕ) (fun x => f x = true) Finset.univ).symm

/-- The finite set of admissible residues has cardinality 21615. -/
theorem gap_residue_card :
    (Finset.univ.filter (fun d : Fin 166320 => residueOdd d.val = true)).card = 21615 :=
  (bool_card_eq_sum fun d : Fin 166320 => residueOdd d.val).trans period_residue_count

end OMA.A221471.SmallGaps

/-! Elementary binomial and quadratic-norm estimates for even-index Lucas square gaps. -/

namespace OMA.LucasEffectiveGap

open scoped BigOperators goldenRatio
open Real OMA.S_oeis_a221471

private noncomputable def magnitude (n : ℕ) : ℝ := |Ring.choose (1/2 : ℝ) n|

@[simp] theorem magnitude_zero : magnitude 0 = 1 := by
  simp [magnitude]

@[simp] theorem magnitude_one : magnitude 1 = 1/2 := by
  norm_num [magnitude]

theorem magnitude_step (n : ℕ) (hn : 1 ≤ n) :
    magnitude (n+1) = ((2*(n:ℝ)-1)/(2*(n:ℝ)+2)) * magnitude n := by
  have hh := Ring.choose_smul_choose (1/2 : ℝ)
    (n := n+1) (k := n) (Nat.le_succ n)
  simp only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel_left, Ring.choose_one_right] at hh
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hr : (1/2:ℝ)-(n:ℝ) ≤ 0 := by linarith
  have ha : |(1/2:ℝ)-(n:ℝ)| = (n:ℝ)-1/2 := by rw [abs_of_nonpos hr]; ring
  have habs : ((n:ℝ)+1)*magnitude (n+1) = magnitude n * ((n:ℝ)-1/2) := by
    simpa only [magnitude,abs_mul,abs_of_pos hz,ha] using congrArg abs hh
  have H : magnitude (n+1) = ((2*(n:ℝ)-1)*magnitude n)/(2*(n:ℝ)+2) := by
    apply (eq_div_iff (show (2*(n:ℝ)+2) ≠ 0 by positivity)).mpr
    linarith only [habs]
  rw [H]
  ring

theorem magnitude_pos (n : ℕ) : 0 < magnitude n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ k =>
      rw [magnitude_step (k+1) (by omega)]
      have hk : (0:ℝ) ≤ k := by positivity
      exact mul_pos (div_pos (by push_cast; linarith) (by positivity)) ih

theorem magnitude_le_one (n : ℕ) : magnitude n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      norm_num
    have HN : 1 ≤ n := by omega
    rw [magnitude_step n HN]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast HN
    calc
      _ ≤ 1 * magnitude n :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by linarith))
          (le_of_lt (magnitude_pos n))
      _ ≤ 1 := by simpa using ih

private theorem catalan_step (n : ℕ) :
    ((n:ℝ)+2)*(catalan (n+1):ℝ) = (4*(n:ℝ)+2)*(catalan n:ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have hp : (n+1)*((n+2)*catalan (n+1)) = (n+1)*(2*(2*n+1)*catalan n) := by
    rw [h]
    ring
  have hq := Nat.eq_of_mul_eq_mul_left (by omega : 0<n+1) hp
  have hr : ((n:ℝ)+2)*(catalan (n+1):ℝ) = 2*(2*(n:ℝ)+1)*(catalan n:ℝ) := by exact_mod_cast hq
  rw [hr]
  ring

theorem magnitude_catalan (n : ℕ) :
    magnitude (n+1) = (catalan n : ℝ)/(2*4^n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [magnitude_step (n+1) (by omega),ih]
    push_cast
    rw [pow_succ]
    have hp := catalan_step n
    have ht : (0:ℝ) < (n:ℝ)+2 := by positivity
    have he := (eq_div_iff (ne_of_gt ht)).mpr (by simpa [mul_comm] using hp)
    rw [he]
    field_simp
    ring

theorem sqrt_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => Ring.choose (1/2:ℝ) n * x^n) (√(1+x)) := by
  have hx' : x ∈ Metric.eball (0:ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Metric.mem_ball, Real.dist_eq] using hx
  have H := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1/2:ℝ))).hasSum_sub hx'
  simp only [sub_zero,binomialSeries_apply,List.ofFn_const,List.prod_replicate,smul_eq_mul] at H
  simpa only [Real.sqrt_eq_rpow] using H

private theorem conj_abs_zpow (e : ℤ) : |ψ ^ e| = φ ^ (-e) := by
  rw [abs_zpow,abs_of_neg goldenConj_neg,← inv_goldenRatio,inv_zpow,zpow_neg]

private theorem ratio_abs_zpow (e : ℤ) : |φ ^ e| = φ ^ e :=
  abs_of_pos (zpow_pos goldenRatio_pos e)

theorem power_abs_bound (e : ℤ) :
    |φ ^ e| ≤ φ ^ |e| ∧ |ψ ^ e| ≤ φ ^ |e| := by
  rw [ratio_abs_zpow,conj_abs_zpow]
  exact ⟨zpow_le_zpow_right₀ (le_of_lt one_lt_goldenRatio) (le_abs_self e),
    zpow_le_zpow_right₀ (le_of_lt one_lt_goldenRatio) (neg_le_abs e)⟩

private theorem inv_ratio (x : ℝ) (hx : x ≠ 0) (hs : x^2=x+1) : x⁻¹=x-1 := by
  symm
  rw [← one_div]
  apply (eq_div_iff hx).mpr
  nlinarith only [hs]

private theorem power_pair (e : ℤ) :
    ∃ a b : ℤ, φ^e=(a:ℝ)+(b:ℝ)*φ ∧ ψ^e=(a:ℝ)+(b:ℝ)*ψ := by
  induction e using Int.induction_on with
  | zero => exact ⟨1,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    refine ⟨b,a+b,?_,?_⟩
    · rw [zpow_add₀ goldenRatio_ne_zero,zpow_one,ha]
      push_cast
      linear_combination (b:ℝ) * goldenRatio_sq
    · rw [zpow_add₀ goldenConj_ne_zero,zpow_one,hb]
      push_cast
      linear_combination (b:ℝ) * goldenConj_sq
  | pred n ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    refine ⟨b-a,a,?_,?_⟩
    · rw [zpow_sub₀ goldenRatio_ne_zero,zpow_one,div_eq_mul_inv,ha,
        inv_ratio _ goldenRatio_ne_zero goldenRatio_sq]
      push_cast
      linear_combination (b:ℝ) * goldenRatio_sq
    · rw [zpow_sub₀ goldenConj_ne_zero,zpow_one,div_eq_mul_inv,hb,
        inv_ratio _ goldenConj_ne_zero goldenConj_sq]
      push_cast
      linear_combination (b:ℝ) * goldenConj_sq

private theorem affine_irrational_ne_zero (x : ℝ) (hx : Irrational x) (a b : ℤ) (hb : b≠0) :
    (a:ℝ)+(b:ℝ)*x ≠ 0 := by
  intro h
  apply (irrational_iff_ne_rational x).mp hx (-a) b hb
  push_cast
  apply (eq_div_iff (by exact_mod_cast hb)).mpr
  linarith

theorem norm_separation (a b e : ℤ) (he : e≠0) (hb : b≠0) :
    1 ≤ |((a:ℝ)-(b:ℝ)*φ^e)*((a:ℝ)-(b:ℝ)*ψ^e)| := by
  obtain ⟨x,y,hx,hy⟩ := power_pair e
  have H : φ^e ≠ ψ^e := by
    intro eq
    have hv := congrArg abs eq
    rw [ratio_abs_zpow,conj_abs_zpow] at hv
    have zz := zpow_right_injective₀ goldenRatio_pos (ne_of_gt one_lt_goldenRatio) hv
    omega
  have hy0 : y≠0 := by
    intro h
    subst y
    simp at hx hy
    exact H (hx.trans hy.symm)
  let A := a-b*x
  let B := -b*y
  have hb' : B≠0 := mul_ne_zero (neg_ne_zero.mpr hb) hy0
  have e1 : (a:ℝ)-(b:ℝ)*φ^e = (A:ℝ)+(B:ℝ)*φ := by
    rw [hx]
    simp only [A,B,Int.cast_sub,Int.cast_mul,Int.cast_neg]
    ring
  have e2 : (a:ℝ)-(b:ℝ)*ψ^e = (A:ℝ)+(B:ℝ)*ψ := by
    rw [hy]
    simp only [A,B,Int.cast_sub,Int.cast_mul,Int.cast_neg]
    ring
  let z : ℤ := A^2+A*B-B^2
  have hz : ((A:ℝ)+(B:ℝ)*φ)*((A:ℝ)+(B:ℝ)*ψ) = (z:ℝ) := by
    simp only [z,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow]
    linear_combination (A:ℝ)*(B:ℝ)*goldenRatio_add_goldenConj +
      (B:ℝ)^2*goldenRatio_mul_goldenConj
  have hn : z≠0 := by
    intro eq
    rw [eq,Int.cast_zero] at hz
    exact (mul_ne_zero
      (affine_irrational_ne_zero _ goldenRatio_irrational _ _ hb')
      (affine_irrational_ne_zero _ goldenConj_irrational _ _ hb')) hz
  have hi : (1:ℤ) ≤ |z| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
  rw [e1,e2,hz]
  exact_mod_cast hi

theorem eq_of_close_lattice {x : ℝ} {a b : ℤ} {D : ℕ} (hD : 0<D)
    (hx : (D:ℝ)*x=(b:ℝ)) (h : |(a:ℝ)-x| < 1/(D:ℝ)) : (a:ℝ)=x := by
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have hh := (lt_div_iff₀ hD').mp h
  have hz : |((D:ℤ)*a-b : ℤ)|<1 := by
    have hr : |((D:ℝ)*(a:ℝ)-(b:ℝ))|<1 := by
      rw [← hx,← mul_sub,abs_mul,abs_of_pos hD']
      simpa only [mul_comm] using hh
    exact_mod_cast hr
  have he : (D:ℤ)*a-b=0 := by
    rw [abs_lt] at hz
    omega
  have hk : (D:ℝ)*(a:ℝ)-(b:ℝ)=0 := by exact_mod_cast he
  rw [← hx,← mul_sub,mul_eq_zero] at hk
  exact sub_eq_zero.mp (hk.resolve_left hD'.ne')

theorem ratio_bounds : 1617/1000 < φ ∧ φ < 13/8 := by
  have hlo : (1117:ℝ)/500 < √(5:ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : √(5:ℝ) < (9:ℝ)/4 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold Real.goldenRatio
  constructor <;> linarith

theorem two_mul_succ_le_four_pow (n : ℕ) : 2*((n:ℝ)+1) ≤ (4:ℝ)^(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have hn : (0:ℝ) ≤ n := by positivity
    linarith

private theorem abs_one_sub_of_far {x D : ℝ} (hD : 1 ≤ D)
    (hx : x ≤ 99/100 ∨ 101/100 ≤ x) : max 1 x/(200*D) ≤ |1-x| := by
  have hp : (0:ℝ)<200*D := by linarith
  rcases hx with hx|hx
  · rw [max_eq_left (by linarith),abs_of_nonneg (by linarith)]
    calc
      _ ≤ (1/100:ℝ) := (div_le_iff₀ hp).mpr (by linarith)
      _ ≤ _ := by linarith
  · rw [max_eq_right (by linarith),abs_of_nonpos (by linarith),neg_sub]
    calc
      _ ≤ x/200 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ _ := by linarith

/-- The two dominant conjugate and analytic tail magnitudes cannot almost cancel. -/
theorem midpoint_separation (n : ℕ) (hn : 1 ≤ n) (h : ℤ) :
    let ρ := φ^h * ((2*(n:ℝ)-1)/(2*(n:ℝ)+2))
    max 1 ρ / (200*(4:ℝ)^(n+1)) ≤ |1-ρ| := by
  let δ := (2*(n:ℝ)-1)/(2*(n:ℝ)+2)
  let ρ := φ^h*δ
  let D := (4:ℝ)^(n+1)
  change max 1 ρ / (200*D) ≤ |1-ρ|
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ)<2*(n:ℝ)+2 := by linarith
  have hd0 : (1:ℝ)/4 ≤ δ := (le_div_iff₀ hp).mpr (by linarith)
  have hd1 : δ < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hD' : 2*((n:ℝ)+1) ≤ D := two_mul_succ_le_four_pow n
  have hD : 1 ≤ D := by linarith
  have ha : (8:ℝ)/5<φ := by linarith [ratio_bounds.1]
  by_cases hz : h=0
  · have hh : ρ=δ := by simp [ρ,hz]
    have hδeq : 1-δ=3/(2*(n:ℝ)+2) := by
      unfold δ
      field_simp
      ring
    rw [hh,max_eq_left (le_of_lt hd1),abs_of_nonneg (by linarith),hδeq]
    apply (div_le_div_iff₀ (by linarith) hp).mpr
    linarith
  apply abs_one_sub_of_far hD
  rcases (show h ≤ -1 ∨ h=1 ∨ h=2 ∨ 3 ≤ h by omega) with hh|rfl|rfl|hh
  · left
    have H := zpow_le_zpow_right₀ (le_of_lt one_lt_goldenRatio) hh
    rw [zpow_neg,zpow_one] at H
    have HI : φ⁻¹ ≤ (5:ℝ)/8 := by
      rw [← one_div]
      exact (div_le_iff₀ goldenRatio_pos).mpr (by linarith)
    calc
      ρ ≤ φ^h := mul_le_of_le_one_right (le_of_lt (zpow_pos goldenRatio_pos _)) hd1.le
      _ ≤ (5:ℝ)/8 := H.trans HI
      _ ≤ _ := by norm_num
  · dsimp [ρ]
    rw [zpow_one]
    by_cases hN : n ≤ 2
    · left
      have hh : (n:ℝ) ≤ 2 := by exact_mod_cast hN
      have hδ : δ ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
      calc
        φ*δ ≤ φ*(1/2) := mul_le_mul_of_nonneg_left hδ goldenRatio_pos.le
        _ ≤ _ := by linarith [ratio_bounds.2]
    · right
      have hh : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      have hδ : 5/8 ≤ δ := (le_div_iff₀ hp).mpr (by linarith)
      calc
        _ ≤ φ*(5/8) := by linarith [ratio_bounds.1]
        _ ≤ φ*δ := mul_le_mul_of_nonneg_left hδ goldenRatio_pos.le
  · dsimp [ρ]
    rw [zpow_ofNat]
    by_cases hN : n=1
    · left
      have H : δ=1/4 := by norm_num [δ,hN]
      have hφ : φ^2<(13/8:ℝ)^2 :=
        pow_lt_pow_left₀ ratio_bounds.2 goldenRatio_pos.le (by decide)
      rw [H]
      linarith
    · right
      have hh : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have hδ : 1/2 ≤ δ := (le_div_iff₀ hp).mpr (by linarith)
      have hφ : (8/5:ℝ)^2<φ^2 := pow_lt_pow_left₀ ha (by norm_num) (by decide)
      calc
        _ ≤ φ^2*(1/2) := by linarith
        _ ≤ φ^2*δ := mul_le_mul_of_nonneg_left hδ (sq_nonneg _)
  · right
    have hφ : (8/5:ℝ)^3<φ^3 := pow_lt_pow_left₀ ha (by norm_num) (by decide)
    have H := zpow_le_zpow_right₀ (le_of_lt one_lt_goldenRatio) hh
    rw [zpow_ofNat] at H
    calc
      _ ≤ φ^3*(1/4) := by linarith
      _ ≤ φ^h*(1/4) := mul_le_mul_of_nonneg_right H (by norm_num)
      _ ≤ ρ := mul_le_mul_of_nonneg_left hd0 (le_of_lt (zpow_pos goldenRatio_pos _))

private noncomputable def coefficient (s : ℝ) (n : ℕ) : ℝ :=
  Ring.choose (1/2:ℝ) n*s^n

theorem abs_coefficient {s : ℝ} (hs : |s|=1) (n : ℕ) :
    |coefficient s n| = magnitude n := by
  simp [coefficient,magnitude,abs_mul,abs_pow,hs]

theorem magnitude_scaled_int {n m : ℕ} (hm : m ≤ n) :
    ∃ b : ℤ, (4:ℝ)^n*magnitude m = (b:ℝ) := by
  cases m with
  | zero =>
    exact ⟨(4:ℤ)^n,by simp⟩
  | succ m =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    refine ⟨2*(catalan m:ℤ)*4^k,?_⟩
    rw [magnitude_catalan m,pow_add,pow_succ]
    push_cast
    field_simp
    ring

theorem coefficient_scaled_int {s : ℝ} (hs : |s|=1) {n m : ℕ} (hm : m ≤ n) :
    ∃ b : ℤ, (4:ℝ)^n*coefficient s m = (b:ℝ) := by
  obtain ⟨b,hb⟩ := magnitude_scaled_int hm
  rcases le_total 0 (coefficient s m) with h|h
  · exact ⟨b,by rwa [← abs_coefficient hs m,abs_of_nonneg h] at hb⟩
  · refine ⟨-b,?_⟩
    rw [← abs_coefficient hs m,abs_of_nonpos h,mul_neg] at hb
    push_cast
    linarith

theorem inv_scale_le_magnitude {m n : ℕ} (hm : m ≤ n) :
    1/(4:ℝ)^n ≤ magnitude m := by
  obtain ⟨b,hb⟩ := magnitude_scaled_int hm
  have hp : (0:ℝ)<(4:ℝ)^n := by positivity
  have hB : 0<(b:ℝ) := hb ▸ mul_pos hp (magnitude_pos m)
  have he : (0:ℤ)<b := by exact_mod_cast hB
  have hi : (1:ℝ) ≤ b := by exact_mod_cast (show (1:ℤ) ≤ b by omega)
  apply (div_le_iff₀ hp).mpr
  rwa [mul_comm, hb]

private noncomputable def ratio (d : ℕ) : ℝ := φ ^ (-(d:ℤ))
private def exponent (u d n : ℕ) : ℤ := (u:ℤ)-(n:ℤ)*(d:ℤ)

private noncomputable def mainTerm (s : ℝ) (u d n : ℕ) : ℝ :=
  coefficient s n * φ ^ (exponent u d n)
private noncomputable def conjTerm (s : ℝ) (u d n : ℕ) : ℝ :=
  coefficient s n * ψ ^ (exponent u d n)

theorem ratio_pos (d : ℕ) : 0 < ratio d := zpow_pos goldenRatio_pos _

theorem ratio_lt_one {d : ℕ} (hd : 0<d) : ratio d < 1 := by
  rw [ratio,← zpow_zero φ]
  exact zpow_lt_zpow_right₀ one_lt_goldenRatio (by exact_mod_cast (show -(d:ℤ)<0 by omega))

theorem split_power (u d n : ℕ) :
    φ ^ (exponent u d n) = φ^(u:ℤ)*(ratio d)^n := by
  unfold exponent
  rw [sub_eq_add_neg,zpow_add₀ goldenRatio_ne_zero,ratio,Int.mul_comm (n:ℤ),← Int.neg_mul,zpow_mul]
  simp only [zpow_natCast]

theorem hasSum_mainTerm {s : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d) :
    HasSum (mainTerm s u d) (φ^(u:ℤ)*√(1+s*ratio d)) := by
  have hx : |s*ratio d|<1 := by
    rw [abs_mul,hs,abs_of_pos (ratio_pos d),one_mul]
    exact ratio_lt_one hd
  have H := (sqrt_hasSum hx).mul_left (φ^(u:ℤ))
  refine H.congr_fun ?_
  intro n
  simp only [mainTerm,coefficient,split_power,mul_pow]
  ring

/-- An absolutely summable geometric majorant also bounds the absolute total. -/
theorem abs_tsum_le_geometric {t A : ℝ} (ht0 : 0 ≤ t) (ht1 : t<1) {g : ℕ→ℝ}
    (h : ∀ i, |g i| ≤ A*t^i) : |∑' i, g i| ≤ A/(1-t) := by
  have hg := (hasSum_geometric_of_lt_one ht0 ht1).mul_left A
  have hsum : Summable (fun i => |g i|) := Summable.of_nonneg_of_le
    (fun _ => abs_nonneg _) h hg.summable
  have h0 := hsum.tsum_le_tsum h hg.summable
  rw [hg.tsum_eq] at h0
  have hn := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsum :
    Summable (fun i => ‖g i‖))
  rw [Real.norm_eq_abs] at hn
  simp only [Real.norm_eq_abs] at hn
  exact hn.trans (by simpa only [div_eq_mul_inv] using h0)

theorem abs_sum_le_geometric {t A : ℝ} (ht0 : 0 ≤ t) (ht1 : t<1) (n : ℕ) {g : ℕ→ℝ}
    (hA : 0 ≤ A) (h : ∀ i<n, |g i| ≤ A*t^i) : |∑ i ∈ Finset.range n,g i| ≤ A/(1-t) := by
  have hg := (hasSum_geometric_of_lt_one ht0 ht1).mul_left A
  have hfin := hg.summable.sum_le_tsum (Finset.range n)
    (fun i _ => mul_nonneg hA (pow_nonneg ht0 _))
  rw [hg.tsum_eq] at hfin
  calc
    _ ≤ ∑ i ∈ Finset.range n, |g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n,A*t^i := Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))
    _ ≤ _ := by simpa only [div_eq_mul_inv] using hfin

theorem magnitude_antitone : Antitone magnitude := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases hn : n=0
  · subst n
    norm_num
  have hn' : 1 ≤ n := by omega
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn'
  rw [magnitude_step n hn']
  exact mul_le_of_le_one_left (magnitude_pos n).le ((div_le_iff₀ (by linarith)).mpr (by linarith))

theorem main_partial_identity {s : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d) (l : ℕ) :
    (∑ i ∈ Finset.range l, mainTerm s u d i) + (∑' i,mainTerm s u d (i+l)) =
      φ^(u:ℤ)*√(1+s*ratio d) := by
  have H := hasSum_mainTerm (u:=u) hs hd
  rw [← H.tsum_eq]
  exact H.summable.sum_add_tsum_nat_add l

theorem main_tail_abs_le {s : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d) (l : ℕ) :
    |∑' i, mainTerm s u d (i+l)| ≤ 
      magnitude l * φ ^ (exponent u d l) / (1-ratio d) := by
  apply abs_tsum_le_geometric (ratio_pos d).le (ratio_lt_one hd)
  intro i
  have e : exponent u d (i+l) = exponent u d l + (-(d:ℤ))*(i:ℤ) := by
    unfold exponent
    push_cast
    ring
  rw [mainTerm,abs_mul,abs_coefficient hs,ratio_abs_zpow,e,zpow_add₀ goldenRatio_ne_zero,
    zpow_mul,zpow_natCast,← ratio,mul_assoc]
  exact mul_le_mul_of_nonneg_right (magnitude_antitone (Nat.le_add_left _ _))
    (mul_nonneg (zpow_pos goldenRatio_pos _).le (pow_nonneg (ratio_pos d).le _))

theorem conj_prefix_abs_le {s : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d) (l : ℕ) :
    |∑ i ∈ Finset.range l, conjTerm s u d i| ≤ 
      φ ^ (-exponent u d l-(d:ℤ)) / (1-ratio d) := by
  rw [← Finset.sum_range_reflect]
  apply abs_sum_le_geometric (ratio_pos d).le (ratio_lt_one hd) _
    (zpow_pos goldenRatio_pos _).le
  intro i hi
  have e : -exponent u d (l-1-i) = -exponent u d l-(d:ℤ)+ (-(d:ℤ))*(i:ℤ) := by
    unfold exponent
    push_cast [Nat.cast_sub (show i ≤ l-1 by omega), Nat.cast_sub (show 1 ≤ l by omega)]
    ring
  rw [conjTerm,abs_mul,abs_coefficient hs,conj_abs_zpow,e,zpow_add₀ goldenRatio_ne_zero,
    zpow_mul,zpow_natCast,← ratio]
  exact mul_le_of_le_one_left
    (mul_nonneg (zpow_pos goldenRatio_pos _).le (pow_nonneg (ratio_pos d).le _))
    (magnitude_le_one _)

private noncomputable def roundSum (s : ℝ) (u d l : ℕ) : ℝ :=
  ∑ i ∈ Finset.range l, coefficient s i *
    (φ^(exponent u d i)+ψ^(exponent u d i))

private theorem trace_is_integer (e : ℤ) :
    ∃ b : ℤ, φ^e+ψ^e=(b:ℝ) := by
  obtain ⟨a,b,ha,hb⟩ := power_pair e
  refine ⟨2*a+b,?_⟩
  rw [ha,hb]
  push_cast
  linear_combination (b:ℝ) * goldenRatio_add_goldenConj

theorem roundSum_scaled_int {s : ℝ} (hs : |s|=1) {u d l n : ℕ} (hl : l ≤ n+1) :
    ∃ a : ℤ, (4:ℝ)^n*roundSum s u d l=(a:ℝ) := by
  induction l with
  | zero => exact ⟨0,by simp [roundSum]⟩
  | succ l ih =>
    obtain ⟨a,ha⟩ := ih (by omega)
    obtain ⟨b,hb⟩ := coefficient_scaled_int hs (show l ≤ n by omega)
    obtain ⟨c,hc⟩ := trace_is_integer (exponent u d l)
    refine ⟨a+b*c,?_⟩
    rw [roundSum,Finset.sum_range_succ,mul_add,← roundSum,ha,← mul_assoc,hb,hc]
    push_cast
    ring

private noncomputable def analyticTail (s : ℝ) (u d l : ℕ) : ℝ :=
  ∑' i, mainTerm s u d (i+l)

private noncomputable def conjugatePrefix (s : ℝ) (u d l : ℕ) : ℝ :=
  ∑ i ∈ Finset.range l, conjTerm s u d i

private noncomputable def model (s : ℝ) (u d : ℕ) : ℝ :=
  φ^(u:ℤ)*√(1+s*ratio d)

theorem tail_split {s : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d) (l : ℕ) :
    analyticTail s u d l = mainTerm s u d l + analyticTail s u d (l+1) := by
  have H := main_partial_identity (u:=u) hs hd l
  have H' := main_partial_identity (u:=u) hs hd (l+1)
  rw [Finset.sum_range_succ] at H'
  unfold analyticTail
  linarith only [H,H']

theorem prefix_split (s : ℝ) (u d l : ℕ) :
    conjugatePrefix s u d (l+1) = conjugatePrefix s u d l + conjTerm s u d l :=
  Finset.sum_range_succ _ _

theorem model_rounding {s : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d) (l : ℕ) :
    model s u d - roundSum s u d l =
      analyticTail s u d l - conjugatePrefix s u d l := by
  unfold model roundSum analyticTail conjugatePrefix
  simp only [mul_add,Finset.sum_add_distrib]
  have H := main_partial_identity (u:=u) hs hd l
  unfold mainTerm at H ⊢
  unfold conjTerm
  linarith only [H]

theorem model_rounding_at_term {s : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d) (l : ℕ) :
    model s u d - roundSum s u d l - mainTerm s u d l =
      analyticTail s u d (l+1) - conjugatePrefix s u d l := by
  rw [model_rounding hs hd l, tail_split hs hd l]
  ring

theorem one_div_le_abs_of_scaled_int {x : ℝ} {b : ℤ} {D : ℕ} (hD : 0<D)
    (hx : (D:ℝ)*x=(b:ℝ)) (h : x≠0) : 1/(D:ℝ) ≤ |x| := by
  by_contra! hclose
  have H : |(0:ℤ)-(x:ℝ)| < 1/(D:ℝ) := by simpa using hclose
  have eq := eq_of_close_lattice (a:=0) hD hx H
  exact h (by simpa using eq.symm)

theorem abs_sub_le_of_difference {m x y ε : ℝ} (h : |m-x| ≤ ε) : |m-y| ≤ ε+|x-y| := by
  rw [show m-y=(m-x)+(x-y) by ring]
  exact (abs_add_le ..).trans (add_le_add h (le_refl _))

theorem triangle_three (a b c : ℝ) : |a-b+c| ≤ |a|+|b|+|c| := by
  calc
    _ ≤ |a-b|+|c| := abs_add_le _ _
    _ ≤ _ := by
      exact add_le_add (by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)) (le_refl _)

theorem exponent_succ (u d l : ℕ) :
    exponent u d (l+1) = exponent u d l-(d:ℤ) := by
  unfold exponent
  push_cast
  ring

theorem phi_ge_one (e : ℤ) (he : 0 ≤ e) : 1 ≤ φ^e := by
  rw [← zpow_zero φ]
  exact zpow_le_zpow_right₀ one_lt_goldenRatio.le he

theorem phi_pos_pow (e : ℤ) : 0<φ^e := zpow_pos goldenRatio_pos _

theorem geometric_majorant_two {d : ℕ} (hd : ratio d ≤ 1/2) {e z : ℤ} (he : e ≤ z) :
    φ^e/(1-ratio d) ≤ 2*φ^z := by
  have H := zpow_le_zpow_right₀ one_lt_goldenRatio.le he
  apply (div_le_iff₀ (by linarith)).mpr
  have hp := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*(1-ratio d) by linarith) (phi_pos_pow z).le
  linarith only [H,hp]

theorem tail_majorant_two {s : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d)
    (ht : ratio d ≤ 1/2) (l : ℕ) {z : ℤ} (he : exponent u d l ≤ z) :
    |analyticTail s u d l| ≤ 2*φ^z := by
  apply (main_tail_abs_le (u:=u) hs hd l).trans
  apply le_trans _ (geometric_majorant_two ht he)
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (phi_pos_pow _).le (magnitude_le_one _))
    (sub_nonneg.mpr (ratio_lt_one hd).le)

theorem prefix_majorant_two {s : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d)
    (ht : ratio d ≤ 1/2) (l : ℕ) {z : ℤ} (he : -exponent u d l-(d:ℤ) ≤ z) :
    |conjugatePrefix s u d l| ≤ 2*φ^z :=
  (conj_prefix_abs_le (u:=u) hs hd l).trans (geometric_majorant_two ht he)

theorem perturbed_majorant {d : ℕ} {E : ℝ} (hE : |E| ≤ 4*(ratio d)^2)
    {z : ℤ} (hz : -2*(d:ℤ) ≤ z) : |E| ≤ 4*φ^z := by
  apply hE.trans
  rw [ratio,pow_two, ← zpow_add₀ goldenRatio_ne_zero]
  have He : (-(d:ℤ))+(-(d:ℤ)) = -2*(d:ℤ) := by ring
  rw [He]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_lt_goldenRatio.le hz) (by norm_num)

theorem isolated_term_error {s M : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d)
    (ht : ratio d ≤ 1/2) (l : ℕ)
    (hE : |M-model s u d| ≤ 4*(ratio d)^2) :
    |M-roundSum s u d l-mainTerm s u d l| ≤ 8*φ^(|exponent u d l|-(d:ℤ)) := by
  have H := model_rounding_at_term (u:=u) hs hd l
  let e := exponent u d l
  let z := |e|-(d:ℤ)
  change |M-roundSum s u d l-mainTerm s u d l| ≤ 8*φ^z
  have hEq : M-roundSum s u d l-mainTerm s u d l =
      analyticTail s u d (l+1)-conjugatePrefix s u d l+(M-model s u d) := by
    linarith only [H]
  have h1 : |analyticTail s u d (l+1)| ≤ 2*φ^z := by
    apply tail_majorant_two hs hd ht
    rw [exponent_succ]
    exact sub_le_sub_right (le_abs_self e) _
  have h2 : |conjugatePrefix s u d l| ≤ 2*φ^z :=
    prefix_majorant_two hs hd ht l (sub_le_sub_right (neg_le_abs e) _)
  have h3 : |M-model s u d| ≤ 4*φ^z := perturbed_majorant hE (by
    have H := abs_nonneg e
    dsimp [z]
    omega)
  rw [hEq]
  exact (triangle_three _ _ _).trans (by linarith only [h1,h2,h3])

theorem approximation_lower_bound {q c : ℝ} {a b m e : ℤ} {D : ℕ}
    (hD : 0<D) (hq : (D:ℝ)*q=(a:ℝ)) (hc : (D:ℝ)*c=(b:ℝ))
    (hC : c≠0) (hca : |c| ≤ 1) (he : e≠0)
    (hclose : |(m:ℝ)-q-c*φ^e|<1) :
    1/(3*(D:ℝ)^2*φ^|e|) ≤ |(m:ℝ)-q-c*φ^e| := by
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have hb : b≠0 := by
    intro h
    rw [h,Int.cast_zero,mul_eq_zero] at hc
    exact hC (hc.resolve_left hD'.ne')
  let A : ℤ := (D:ℤ)*m-a
  have ha : (A:ℝ)=(D:ℝ)*((m:ℝ)-q) := by
    dsimp [A]
    push_cast
    rw [← hq]
    ring
  have h1 : (A:ℝ)-(b:ℝ)*φ^e = (D:ℝ)*((m:ℝ)-q-c*φ^e) := by
    rw [ha,← hc]
    ring
  have h2 : (A:ℝ)-(b:ℝ)*ψ^e = (D:ℝ)*((m:ℝ)-q-c*ψ^e) := by
    rw [ha,← hc]
    ring
  have hnorm := norm_separation A b e he hb
  rw [h1,h2] at hnorm
  simp only [abs_mul,abs_of_pos hD'] at hnorm
  have hp : 1 ≤ φ^|e| := phi_ge_one _ (abs_nonneg _)
  have hphi : |c*φ^e| ≤ φ^|e| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hca).trans (power_abs_bound e).1
  have hpsi : |c*ψ^e| ≤ φ^|e| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hca).trans (power_abs_bound e).2
  have hm : |(m:ℝ)-q| ≤ 1+φ^|e| := by
    rw [show (m:ℝ)-q=((m:ℝ)-q-c*φ^e)+c*φ^e by ring]
    exact (abs_add_le ..).trans (add_le_add hclose.le hphi)
  have hψ : |(m:ℝ)-q-c*ψ^e| ≤ 3*φ^|e| := by
    calc
      _ ≤ |(m:ℝ)-q| + |c*ψ^e| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le ((m:ℝ)-q) (-(c*ψ^e))
      _ ≤ _ := by linarith only [hm,hpsi,hp]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  calc
    _ ≤ _ := hnorm
    _ ≤ ((D:ℝ)*|(m:ℝ)-q-c*φ^e|)*((D:ℝ)*(3*φ^|e|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ hD'.le) (by positivity)
    _ = _ := by ring

/-- The three estimates needed for the near, central, and zero remainder cases. -/
theorem scale_estimates {k d : ℕ} (hk : 1 ≤ k) (hd : 24*(k+1) ≤ d) :
    let D := (4:ℝ)^(k+1)
    let R := 6*(k+1)
    8*φ^(-(R:ℤ)) < 1/D ∧
    1600*D^2*ratio d < 1 ∧
    24*D^2 < φ^((d:ℤ)-2*(R:ℤ)) ∧ ratio d ≤ 1/2 := by
  let D := (4:ℝ)^(k+1)
  let R := 6*(k+1)
  let P := φ^(R:ℤ)
  change 8*φ^(-(R:ℤ)) < 1/D ∧ 1600*D^2*ratio d<1 ∧
    24*D^2<φ^((d:ℤ)-2*(R:ℤ)) ∧ ratio d ≤ 1/2
  have hDP : 0<D := by dsimp [D]; positivity
  have hD : 16 ≤ D := by
    simpa only [D, show (4:ℝ)^2=16 by norm_num] using
      (pow_le_pow_right₀ (a:=(4:ℝ)) (by norm_num) (show 2 ≤ k+1 by omega))
  have hD2 : 256 ≤ D^2 := by nlinarith only [hD,sq_nonneg (D-16)]
  have hP0 : 0<P := phi_pos_pow _
  have hf : (16:ℝ)<φ^6 := by
    have H : (8/5:ℝ)<φ := by linarith [ratio_bounds.1]
    have Hp := pow_lt_pow_left₀ H (by norm_num) (show (6:ℕ)≠0 by decide)
    norm_num at Hp ⊢
    linarith
  have hP : D^2<P := by
    calc
      D^2 = (16:ℝ)^(k+1) := by dsimp [D]; rw [pow_two,← mul_pow]; norm_num
      _ < (φ^6)^(k+1) := pow_lt_pow_left₀ hf (by norm_num) (by omega)
      _ = P := by
        change (φ^6)^(k+1) = φ^((6*(k+1):ℕ):ℤ)
        rw [zpow_natCast,pow_mul]
  have hP40 : 40<P := by linarith only [hP,hD2]
  have he2 : P^2 ≤ φ^((d:ℤ)-2*(R:ℤ)) := by
    have he : (2:ℤ)*(R:ℤ) ≤ (d:ℤ)-2*(R:ℤ) := by dsimp [R]; omega
    have h_eq : P^2=φ^((2:ℤ)*(R:ℤ)) := by
      change (φ^(R:ℤ))^2=φ^((2:ℤ)*(R:ℤ))
      rw [mul_comm (2:ℤ),zpow_mul]
      simp only [zpow_ofNat]
    rw [h_eq]
    exact zpow_le_zpow_right₀ one_lt_goldenRatio.le he
  have he4 : P^4 ≤ φ^(d:ℤ) := by
    have he : (4:ℤ)*(R:ℤ) ≤ d := by dsimp [R]; omega
    have h_eq : P^4=φ^((4:ℤ)*(R:ℤ)) := by
      change (φ^(R:ℤ))^4=φ^((4:ℤ)*(R:ℤ))
      rw [mul_comm (4:ℤ),zpow_mul]
      simp only [zpow_ofNat]
    rw [h_eq]
    exact zpow_le_zpow_right₀ one_lt_goldenRatio.le he
  have hT : 1600*D^2*ratio d<1 := by
    have H : (1600:ℝ)<P^2 := by nlinarith only [hP40,sq_nonneg (P-40)]
    have hpp : P<P^2 := by
      nth_rw 1 [← mul_one P]
      rw [pow_two]
      exact mul_lt_mul_of_pos_left (by linarith only [hP40]) hP0
    rw [ratio,zpow_neg,← div_eq_mul_inv]
    apply (div_lt_one (phi_pos_pow _)).mpr
    calc
      _ < P^2*D^2 := mul_lt_mul_of_pos_right H (by positivity)
      _ < P^2*P^2 := mul_lt_mul_of_pos_left (hP.trans hpp) (by positivity)
      _ = P^4 := by ring
      _ ≤ _ := he4
  refine ⟨?_,hT,?_,?_⟩
  · rw [zpow_neg,← div_eq_mul_inv]
    apply (div_lt_div_iff₀ hP0 hDP).mpr
    rw [one_mul]
    exact (by
      calc
        8*D < D^2 := by rw [pow_two]; exact mul_lt_mul_of_pos_right (by linarith only [hD]) hDP
        _ < P := hP)
  · calc
      _ < P*D^2 := mul_lt_mul_of_pos_right (by linarith only [hP40]) (by positivity)
      _ < P*P := mul_lt_mul_of_pos_left hP hP0
      _ = P^2 := by ring
      _ ≤ _ := he2
  · have H := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 1600*D^2 by linarith only [hD2])
      (ratio_pos d).le
    linarith only [H,hT]

theorem close_exponent_impossible {s : ℝ} (hs : |s|=1) {u d k l : ℕ}
    (hk : 1 ≤ k) (hd : 24*(k+1) ≤ d) (hl : l ≤ k+1)
    (he : exponent u d l ≠ 0) (hnear : |exponent u d l| ≤ (6*(k+1):ℕ))
    (m : ℤ) (hE : |(m:ℝ)-model s u d| ≤ 4*(ratio d)^2) : False := by
  let e := exponent u d l
  let q := roundSum s u d l
  let c := coefficient s l
  let Dn := (4:ℕ)^(k+1)
  let D := (4:ℝ)^(k+1)
  let R := 6*(k+1)
  have hD : 0<Dn := by dsimp [Dn]; positivity
  have hcast : (Dn:ℝ)=D := by simp [Dn,D]
  have hD' : 0<D := hcast ▸ (by exact_mod_cast hD : 0<(Dn:ℝ))
  have hD1 : 1 ≤ D := by
    simpa [D] using (pow_le_pow_right₀ (a:=(4:ℝ)) (by norm_num) (show 0 ≤ k+1 by omega))
  obtain ⟨Hsmall,_,Hnorm,ht⟩ := scale_estimates hk hd
  change 8*φ^(-(R:ℤ)) < 1/D at Hsmall
  change 24*D^2 < φ^((d:ℤ)-2*(R:ℤ)) at Hnorm
  change |e| ≤ (R:ℤ) at hnear
  have hdp : 0<d := by omega
  have hf := isolated_term_error hs hdp ht l hE
  change |(m:ℝ)-q-c*φ^e| ≤ 8*φ^(|e|-(d:ℤ)) at hf
  have hg : φ^(|e|-(d:ℤ)) ≤ φ^(-(R:ℤ)) :=
    zpow_le_zpow_right₀ one_lt_goldenRatio.le (by dsimp [R] at *; omega)
  have hi : |(m:ℝ)-q-c*φ^e|<1 := by
    calc
      _ ≤ _ := hf
      _ ≤ 8*φ^(-(R:ℤ)) := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ < 1/D := Hsmall
      _ ≤ 1 := (div_le_iff₀ hD').mpr (by simpa using hD1)
  obtain ⟨a,ha⟩ := roundSum_scaled_int (u:=u) (d:=d) hs (show l ≤ k+1+1 by omega)
  obtain ⟨b,hb⟩ := coefficient_scaled_int hs hl
  have ha' : (Dn:ℝ)*q = (a:ℝ) := hcast.symm ▸ ha
  have hb' : (Dn:ℝ)*c = (b:ℝ) := hcast.symm ▸ hb
  have hc : |c|=magnitude l := abs_coefficient hs l
  have hc' : c≠0 := by
    intro hz
    rw [hz,abs_zero] at hc
    exact (magnitude_pos l).ne' hc.symm
  have hbound := approximation_lower_bound hD ha' hb' hc' (hc ▸ magnitude_le_one l) he hi
  rw [hcast] at hbound
  have hnorm' : 24*D^2 < φ^((d:ℤ)-2*|e|) :=
    Hnorm.trans_le (zpow_le_zpow_right₀ one_lt_goldenRatio.le (by omega))
  have hp_add : φ^(|e|-(d:ℤ))*φ^|e| = (φ^((d:ℤ)-2*|e|))⁻¹ := by
    rw [← zpow_add₀ goldenRatio_ne_zero,← zpow_neg]
    congr 1
    ring
  have hcontr : 8*φ^(|e|-(d:ℤ)) < 1/(3*D^2*φ^|e|) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    calc
      _ = 24*D^2*(φ^(|e|-(d:ℤ))*φ^|e|) := by ring
      _ = (24*D^2)/φ^((d:ℤ)-2*|e|) := by rw [hp_add,div_eq_mul_inv]
      _ < 1 := (div_lt_one (phi_pos_pow _)).mpr hnorm'
  exact (not_lt_of_ge (hbound.trans hf)) hcontr

theorem magnitude_strictAnti : StrictAnti magnitude := by
  apply strictAnti_nat_of_succ_lt
  intro n
  by_cases hn : n=0
  · subst n
    norm_num
  have hn' : 1 ≤ n := by omega
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn'
  rw [magnitude_step n hn']
  exact mul_lt_of_lt_one_left (magnitude_pos n) ((div_lt_iff₀ (by linarith)).mpr (by linarith))

theorem ratio_sq (d : ℕ) : (ratio d)^2=φ^(-2*(d:ℤ)) := by
  rw [ratio,pow_two,← zpow_add₀ goldenRatio_ne_zero]
  congr 1
  ring

theorem conjugate_positive_power (d : ℕ) : ψ^(d:ℤ)=(-1:ℝ)^d*ratio d := by
  rw [ratio,zpow_neg,zpow_natCast,zpow_natCast]
  rw [show ψ= -φ⁻¹ by rw [inv_goldenRatio,neg_neg],neg_eq_neg_one_mul,mul_pow,inv_pow]

theorem zero_remainder_impossible {s : ℝ} (hs : |s|=1) {u d k : ℕ}
    (hk : 1 ≤ k) (hd : 24*(k+1) ≤ d) (he : exponent u d k=0)
    (m : ℤ) (hE : |(m:ℝ)-model s u d| ≤ 4*(ratio d)^2) : False := by
  let t := ratio d
  let Dn := (4:ℕ)^(k+1)
  let D := (4:ℝ)^(k+1)
  let q := roundSum s u d k + coefficient s k
  let z := coefficient s (k+1) - (-1:ℝ)^d*coefficient s (k-1)
  have ht0 : 0<t := ratio_pos d
  have hd0 : 0<d := by omega
  have hD : 0<Dn := by dsimp [Dn]; positivity
  have hD' : 0<D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by
    simpa [D] using (pow_le_pow_right₀ (a:=(4:ℝ)) (by norm_num) (show 0 ≤ k+1 by omega))
  have hD2 : D ≤ D^2 := by nlinarith only [hD1,sq_nonneg (D-1)]
  have hcast : (Dn:ℝ)=D := by simp [Dn,D]
  obtain ⟨_,hsmall,_,ht⟩ := scale_estimates hk hd
  change 1600*D^2*t<1 at hsmall
  have hts : 8*t<1/D := by
    apply (lt_div_iff₀ hD').mpr
    have H := mul_le_mul_of_nonneg_right (show 8*D ≤ 1600*D^2 by linarith only [hD1,hD2]) ht0.le
    linarith only [H,hsmall]
  have hM : mainTerm s u d k = coefficient s k := by simp [mainTerm,he]
  have hClose := isolated_term_error hs hd0 ht k hE
  rw [he,hM] at hClose
  simp only [abs_zero,zero_sub] at hClose
  change |(m:ℝ)-roundSum s u d k-coefficient s k| ≤ 8*t at hClose
  have hQclose : |(m:ℝ)-q|<1/D := by
    dsimp [q]
    rw [← sub_sub]
    exact hClose.trans_lt hts
  obtain ⟨a,ha⟩ := roundSum_scaled_int (u:=u) (d:=d) hs (show k ≤ k+1+1 by omega)
  obtain ⟨b,hb⟩ := coefficient_scaled_int hs (show k ≤ k+1 by omega)
  have hQ : D*q = ((a+b:ℤ):ℝ) := by
    dsimp [q]
    rw [mul_add,ha,hb,Int.cast_add]
  have hMQ : (m:ℝ)=q :=
    eq_of_close_lattice hD (hcast.symm ▸ hQ) (hcast.symm ▸ hQclose)
  have hprev : k-1+1=k := by omega
  have hprevExp : exponent u d (k-1)=(d:ℤ) := by
    have H := exponent_succ u d (k-1)
    rw [hprev,he] at H
    omega
  have hnextExp : exponent u d (k+1)= -(d:ℤ) := by rw [exponent_succ,he,zero_sub]
  have hlastExp : exponent u d (k+2)= -2*(d:ℤ) := by
    rw [show k+2=k+1+1 by omega,exponent_succ,hnextExp]
    ring
  have haBound : |analyticTail s u d (k+2)| ≤ 2*t^2 := by
    rw [ratio_sq]
    exact tail_majorant_two hs hd0 ht (k+2) hlastExp.le
  have hcBound : |conjugatePrefix s u d (k-1)| ≤ 2*t^2 := by
    rw [ratio_sq]
    exact prefix_majorant_two hs hd0 ht (k-1) (by rw [hprevExp]; omega)
  have hT := tail_split (u:=u) hs hd0 (k+1)
  have hC := prefix_split s u d (k-1)
  rw [hprev] at hC
  have h1 : mainTerm s u d (k+1) = coefficient s (k+1)*t := by
    rw [mainTerm,hnextExp,← ratio]
  have h2 : conjTerm s u d (k-1) = coefficient s (k-1)*((-1:ℝ)^d*t) := by
    rw [conjTerm,hprevExp,conjugate_positive_power]
  have hModel := model_rounding_at_term (u:=u) hs hd0 k
  rw [hM,hT,hC,h1,h2] at hModel
  have heq : (((m:ℝ)-q)-z*t) =
      analyticTail s u d (k+2)-conjugatePrefix s u d (k-1)+((m:ℝ)-model s u d) := by
    dsimp only [q,z]
    linear_combination hModel
  have hRem : |((m:ℝ)-q)-z*t| ≤ 8*t^2 := by
    rw [heq]
    exact (triangle_three _ _ _).trans (by linarith only [haBound,hcBound,hE])
  have hz : z≠0 := by
    intro hz
    have H := congrArg abs (sub_eq_zero.mp hz)
    simp only [abs_coefficient hs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at H
    exact (magnitude_strictAnti (show k-1<k+1 by omega)).ne H
  obtain ⟨c,hc⟩ := coefficient_scaled_int hs (show k+1 ≤ k+1 by omega)
  obtain ⟨e,he'⟩ := coefficient_scaled_int hs (show k-1 ≤ k+1 by omega)
  have hZ : D*z = ((c-(-1:ℤ)^d*e : ℤ):ℝ) := by
    calc
      _ = D*coefficient s (k+1)-(-1:ℝ)^d*(D*coefficient s (k-1)) := by dsimp [z]; ring
      _ = _ := by rw [hc,he']; push_cast; ring
  have hZlarge := one_div_le_abs_of_scaled_int hD (hcast.symm ▸ hZ) hz
  rw [hcast] at hZlarge
  rw [hMQ,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos ht0] at hRem
  have hL := mul_le_mul_of_nonneg_right hZlarge ht0.le
  have hU := mul_lt_mul_of_pos_right hts ht0
  nlinarith only [hRem,hL,hU]

theorem perturbed_rounding {s M : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d) (l : ℕ) :
    M-roundSum s u d l =
      analyticTail s u d l-conjugatePrefix s u d l+(M-model s u d) := by
  linarith only [model_rounding (u:=u) hs hd l]

theorem rounding_error_bound {s M : ℝ} (hs : |s|=1) {u d : ℕ} (hd : 0<d)
    (ht : ratio d ≤ 1/2) (l : ℕ) {z : ℤ}
    (tail : exponent u d l ≤ z) (conj : -exponent u d l-(d:ℤ) ≤ z)
    (e : -2*(d:ℤ) ≤ z) (hE : |M-model s u d| ≤ 4*(ratio d)^2) :
    |M-roundSum s u d l| ≤ 8*φ^z := by
  rw [perturbed_rounding hs hd l]
  exact (triangle_three _ _ _).trans (by
    linarith only [tail_majorant_two hs hd ht l tail,
      prefix_majorant_two hs hd ht l conj, perturbed_majorant hE e])

private theorem abs_difference_le (x y : ℝ) : abs (abs x - abs y) ≤ |x-y| := by
  have H := abs_add_le (x-y) y
  rw [sub_add_cancel] at H
  have H' := abs_add_le (y-x) x
  rw [sub_add_cancel,abs_sub_comm y x] at H'
  rw [abs_le]
  exact ⟨by linarith only [H'],by linarith only [H]⟩

private theorem div_one_sub_le_two {x t : ℝ} (hx : 0 ≤ x) (ht : t ≤ 1/2) :
    x/(1-t) ≤ 2*x := by
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith only [mul_nonneg hx (show 0 ≤ 1-2*t by linarith)]

theorem central_remainder_impossible {s : ℝ} (hs : |s|=1) {u d k r : ℕ}
    (hk : 1 ≤ k) (hd : 24*(k+1) ≤ d) (he : exponent u d k=(r:ℤ))
    (hr : 6*(k+1) ≤ r) (hrd : r+6*(k+1) ≤ d)
    (m : ℤ) (hE : |(m:ℝ)-model s u d| ≤ 4*(ratio d)^2) : False := by
  let t := ratio d
  let Dn := (4:ℕ)^(k+1)
  let D := (4:ℝ)^(k+1)
  let R := 6*(k+1)
  let A := magnitude k*φ^(-(r:ℤ))
  let B := magnitude (k+1)*φ^((r:ℤ)-(d:ℤ))
  let W := max A B
  let q := roundSum s u d (k+1)
  let Z := mainTerm s u d (k+1)-conjTerm s u d k
  have ht0 : 0<t := ratio_pos d
  have hd0 : 0<d := by omega
  have hD : 0<Dn := by dsimp [Dn]; positivity
  have hD' : 0<D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by
    simpa [D] using (pow_le_pow_right₀ (a:=(4:ℝ)) (by norm_num) (show 0 ≤ k+1 by omega))
  have hcast : (Dn:ℝ)=D := by simp [Dn,D]
  obtain ⟨hclose,hscale,_,ht⟩ := scale_estimates hk hd
  change 8*φ^(-(R:ℤ))<1/D at hclose
  change 1600*D^2*t<1 at hscale
  have hA : 0<A := mul_pos (magnitude_pos k) (phi_pos_pow _)
  have hB : 0<B := mul_pos (magnitude_pos (k+1)) (phi_pos_pow _)
  have hW : 0<W := hA.trans_le (le_max_left A B)
  have e1 : exponent u d (k+1)=(r:ℤ)-(d:ℤ) := by rw [exponent_succ,he]
  have e2 : exponent u d (k+2)=(r:ℤ)-2*(d:ℤ) := by
    rw [show k+2=k+1+1 by omega,exponent_succ,e1]
    ring
  have H : |(m:ℝ)-q| ≤ 8*φ^(-(R:ℤ)) := by
    apply rounding_error_bound hs hd0 ht (k+1) _ _ _ hE
    · rw [e1]
      dsimp [R]
      omega
    · rw [e1]
      dsimp [R]
      omega
    · dsimp [R]
      omega
  obtain ⟨a,ha⟩ := roundSum_scaled_int (u:=u) (d:=d) hs (show k+1 ≤ k+1+1 by omega)
  have Hq : D*q = (a:ℝ) := ha
  have hMQ : (m:ℝ)=q :=
    eq_of_close_lattice hD (hcast.symm ▸ Hq) (hcast.symm ▸ H.trans_lt hclose)
  have hlead : W/(200*D) ≤ |Z| := by
    let δ := (2*(k:ℝ)-1)/(2*(k:ℝ)+2)
    let ρ := φ^(2*(r:ℤ)-(d:ℤ))*δ
    have hexp : φ^(-(r:ℤ))*φ^(2*(r:ℤ)-(d:ℤ))=φ^((r:ℤ)-(d:ℤ)) := by
      rw [← zpow_add₀ goldenRatio_ne_zero]
      congr 1
      ring
    have hB_eq : B=A*ρ := by
      calc
        B = magnitude k*δ*φ^((r:ℤ)-(d:ℤ)) := by
          dsimp [B,δ]
          rw [magnitude_step k hk]
          ring
        _ = A*ρ := by dsimp [A,ρ]; rw [← hexp]; ring
    have hm := midpoint_separation k hk (2*(r:ℤ)-(d:ℤ))
    change max 1 ρ/(200*D) ≤ |1-ρ| at hm
    have hprod := mul_le_mul_of_nonneg_left hm hA.le
    rw [← mul_div_assoc,mul_max_of_nonneg _ _ hA.le,mul_one,← hB_eq] at hprod
    have hright : A*|1-ρ|=|A-B| := by
      calc
        _ = |A*(1-ρ)| := by rw [abs_mul,abs_of_pos hA]
        _ = _ := by rw [mul_sub,mul_one,← hB_eq]
    rw [hright] at hprod
    apply hprod.trans
    have hMain : |mainTerm s u d (k+1)|=B := by
      rw [mainTerm,abs_mul,abs_coefficient hs,ratio_abs_zpow,e1]
    have hConj : |conjTerm s u d k|=A := by
      rw [conjTerm,abs_mul,abs_coefficient hs,conj_abs_zpow,he]
    rw [abs_sub_comm A B,← hMain,← hConj]
    exact abs_difference_le _ _
  have hDA : φ^(-(r:ℤ)) ≤ D*A := by
    have hM : 1/D ≤ magnitude k := inv_scale_le_magnitude (by omega : k ≤ k+1)
    have hM' := (div_le_iff₀ hD').mp hM
    have hprod := mul_le_mul_of_nonneg_right hM' (phi_pos_pow (-(r:ℤ))).le
    dsimp [A]
    linarith only [hprod]
  have hTB : |analyticTail s u d (k+2)| ≤ 2*B*t := by
    have H := main_tail_abs_le (u:=u) hs hd0 (k+2)
    have hmul : φ^(exponent u d (k+2)) = φ^((r:ℤ)-(d:ℤ))*t := by
      rw [e2, show (r:ℤ)-2*(d:ℤ)=((r:ℤ)-(d:ℤ))+(-(d:ℤ)) by ring,
        zpow_add₀ goldenRatio_ne_zero,← ratio]
    rw [hmul] at H
    apply H.trans
    have hn := mul_le_mul_of_nonneg_right
      (magnitude_antitone (show k+1 ≤ k+2 by omega))
      (mul_nonneg (phi_pos_pow ((r:ℤ)-(d:ℤ))).le ht0.le)
    have hn' : magnitude (k+2)*(φ^((r:ℤ)-(d:ℤ))*t) ≤ B*t := by
      dsimp [B]
      linarith only [hn]
    have hpart := div_le_div_of_nonneg_right hn' (sub_nonneg.mpr (ratio_lt_one hd0).le)
    exact hpart.trans (by
      have hh := div_one_sub_le_two (mul_nonneg hB.le ht0.le) ht
      linarith only [hh])
  have hCA : |conjugatePrefix s u d k| ≤ 2*D*A*t := by
    have H := prefix_majorant_two (u:=u) hs hd0 ht k (z:=-(r:ℤ)-(d:ℤ)) (by rw [he])
    rw [sub_eq_add_neg,zpow_add₀ goldenRatio_ne_zero] at H
    change |conjugatePrefix s u d k| ≤ 2*(φ^(-(r:ℤ))*t) at H
    have hAT := mul_le_mul_of_nonneg_right hDA ht0.le
    exact H.trans (by linarith only [hAT])
  have hEA : |(m:ℝ)-model s u d| ≤ 4*D*A*t := by
    have htA : t ≤ D*A := (zpow_le_zpow_right₀ one_lt_goldenRatio.le
      (show -(d:ℤ) ≤ -(r:ℤ) by omega)).trans hDA
    have hprod := mul_le_mul_of_nonneg_right htA ht0.le
    exact hE.trans (by linarith only [hprod])
  have Hbase := perturbed_rounding (M:=(m:ℝ)) (u:=u) hs hd0 (k+1)
  rw [tail_split hs hd0 (k+1),prefix_split] at Hbase
  have hEq : (((m:ℝ)-q)-Z) =
      analyticTail s u d (k+2)-conjugatePrefix s u d k+((m:ℝ)-model s u d) := by
    dsimp only [q,Z]
    linarith only [Hbase]
  have hW1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left A B) hD'.le) ht0.le
  have hWB : B ≤ D*W := (le_max_right A B).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hD1 hW.le)
  have hW2 := mul_le_mul_of_nonneg_right hWB ht0.le
  have hRem : |((m:ℝ)-q)-Z| ≤ 8*D*W*t := by
    rw [hEq]
    exact (triangle_three _ _ _).trans (by linarith only [hTB,hCA,hEA,hW1,hW2])
  have hscale' : 8*D*t < 1/(200*D) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [hscale]
  have hlast : 8*D*W*t<W/(200*D) := by
    have H := mul_lt_mul_of_pos_right hscale' hW
    rw [div_mul_eq_mul_div,one_mul] at H
    linarith only [H]
  rw [hMQ,sub_self,zero_sub,abs_neg] at hRem
  exact (not_lt_of_ge hlead) (hRem.trans_lt hlast)

theorem perturbed_integer_gap_lt {s : ℝ} (hs : |s|=1) {u d : ℕ}
    (hd : 0<d) (hdu : d ≤ u) (m : ℤ)
    (hE : |(m:ℝ)-model s u d| ≤ 4*(ratio d)^2) :
    d<24*(u/d+1) := by
  by_contra! hlarge
  let k := u/d
  let r := u%d
  change 24*(k+1) ≤ d at hlarge
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdu)
  have hr : r<d := Nat.mod_lt _ hd
  have hU : (r:ℤ)+(d:ℤ)*(k:ℤ)=u := by exact_mod_cast Nat.mod_add_div u d
  have he : exponent u d k=(r:ℤ) := by
    unfold exponent
    linarith only [hU]
  by_cases hr0 : r=0
  · have hzero : exponent u d k=0 := by simp [he,hr0]
    exact zero_remainder_impossible hs hk hlarge hzero m hE
  by_cases hnear : r ≤ 6*(k+1)
  · apply close_exponent_impossible hs hk hlarge (by omega : k ≤ k+1) _ _ m hE
    · rw [he]
      exact_mod_cast hr0
    · rw [he,abs_of_nonneg (by positivity)]
      exact_mod_cast hnear
  by_cases hnear' : d-r ≤ 6*(k+1)
  · have hstep : exponent u d (k+1)=(r:ℤ)-(d:ℤ) := by rw [exponent_succ,he]
    apply close_exponent_impossible hs hk hlarge (le_refl (k+1)) _ _ m hE
    · rw [hstep]
      omega
    · rw [hstep,abs_of_neg (by omega)]
      omega
  exact central_remainder_impossible hs hk hlarge he (by omega) (by omega) m hE

private theorem lucas_pos (n : ℕ) : 0<L n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [L]; omega

private theorem lucas_binet (n : ℕ) : (L n : ℝ)=φ^n+ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [L]
  | one => simp [L,Real.goldenRatio_add_goldenConj]
  | more n h0 h1 =>
    rw [L,Int.cast_add,h1,h0]
    simp only [pow_add,pow_one,Real.goldenRatio_sq,Real.goldenConj_sq]
    ring

private theorem lucas_double (u : ℕ) : L (2*u)=L u^2-2*(-1:ℤ)^u := by
  have hprod : φ^u*ψ^u=(-1:ℝ)^u := by rw [← mul_pow,goldenRatio_mul_goldenConj]
  apply Int.cast_injective (α:=ℝ)
  push_cast
  rw [lucas_binet,lucas_binet,← hprod]
  rw [show 2*u=u+u by omega,pow_add,pow_add]
  ring

private theorem lucas_mono_from_one {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : L i ≤ L j := by
  have H : Monotone (fun n : ℕ => L (n+1)) := by
    apply monotone_nat_of_le_succ
    intro n
    change L (n+1) ≤ L (n+2)
    rw [L]
    linarith only [lucas_pos n]
  have h := H (show i-1 ≤ j-1 by omega)
  simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel (show 1 ≤ j by omega)] using h

private theorem lucas_ge_three {i : ℕ} (hi : 2 ≤ i) : 3 ≤ L i := by
  have h := lucas_mono_from_one (by decide : 1 ≤ 2) hi
  exact (show 3 ≤ L 2 by decide).trans h

private theorem no_square_near_square {v m e : ℤ} (hv : 1<v)
    (he : e≠0) (hnear : |e|<2*v-1) (hm : m^2=v^2+e) : False := by
  have hroot : |m|≠v := by
    intro h
    have H := sq_abs m
    rw [h] at H
    exact he (by linarith only [hm,H])
  rcases lt_or_gt_of_ne hroot with hlo|hhi
  · have H := pow_le_pow_left₀ (abs_nonneg m) (show |m| ≤ v-1 by omega) 2
    rw [sq_abs] at H
    nlinarith only [H, hm, (abs_lt.mp hnear).1]
  · have H := pow_le_pow_left₀ (show 0 ≤ v+1 by omega) (show v+1 ≤ |m| by omega) 2
    rw [sq_abs] at H
    nlinarith only [H, hm, (abs_lt.mp hnear).2]

private theorem index_le_half_impossible {j u m : ℕ} {s : ℤ}
    (hJ : 0<j) (hj : j<u) (hs : |s|=1) (hm : (m:ℤ)^2=L (2*u)+s*L j) : False := by
  by_cases hu : u<4
  · have hsign : s=1 ∨ s=-1 := by
      rcases le_total 0 s with h|h
      · exact Or.inl (by simpa only [abs_of_nonneg h] using hs)
      · exact Or.inr (by rw [abs_of_nonpos h] at hs; omega)
    rcases hsign with rfl|rfl <;> interval_cases u <;> interval_cases j <;> norm_num [L] at hm
    all_goals
      have hM : m ≤ 4 := by
        by_contra! h
        have hR : (5:ℤ) ≤ m := by exact_mod_cast h
        nlinarith only [hm,hR,sq_nonneg ((m:ℤ)-5)]
      interval_cases m <;> norm_num at hm
  let v := L u
  let e := s*L j-2*(-1:ℤ)^u
  have hV : 3 ≤ v := lucas_ge_three (by omega)
  have hEn : e≠0 := by
    intro H
    have he := congrArg abs (sub_eq_zero.mp H)
    simp only [abs_mul,abs_pow,hs,abs_neg,abs_one, one_pow,abs_of_nonneg (lucas_pos j).le,
      abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2),one_mul,mul_one] at he
    by_cases h : j=1
    · subst j
      norm_num [L] at he
    · have hp := lucas_ge_three (show 2 ≤ j by omega)
      omega
  have hE : |e| ≤ L j+2 := by
    dsimp [e]
    have H := abs_add_le (s*L j) (-(2*(-1:ℤ)^u))
    simpa only [← sub_eq_add_neg,abs_neg,abs_mul,abs_pow,hs,abs_one,one_pow,
      abs_of_nonneg (lucas_pos j).le, abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2),one_mul,mul_one]
      using H
  have hRec : L u=L (u-1)+L (u-2) := by
    have h := show L ((u-2)+2)=L ((u-2)+1)+L (u-2) by rfl
    rwa [show (u-2)+2=u by omega,show (u-2)+1=u-1 by omega] at h
  have hmono := lucas_mono_from_one (show 1 ≤ j by omega) (show j ≤ u-1 by omega)
  have hprev := lucas_ge_three (show 2 ≤ u-2 by omega)
  have hnear : |e|<2*v-1 := by
    dsimp [v]
    omega
  have hm' : (m:ℤ)^2=v^2+e := by rw [hm,lucas_double]; dsimp [v,e]; ring
  exact no_square_near_square (by omega) hEn hnear hm'

private theorem model_error_for_square {u j d m : ℕ} {s : ℤ}
    (hd : 0<d) (hdu : d ≤ u) (hj : j+d=2*u) (hs : |s|=1)
    (hm : (m:ℤ)^2=L (2*u)+s*L j) :
    |(m:ℝ)-model (s:ℝ) u d| ≤ 4*(ratio d)^2 := by
  let t := ratio d
  let Q := φ^(u:ℤ)
  let Y := model (s:ℝ) u d
  have ht0 : 0<t := ratio_pos d
  have hQ : 0<Q := phi_pos_pow _
  have hs' : |(s:ℝ)|=1 := by exact_mod_cast hs
  have hInv : φ⁻¹ ≤ (5:ℝ)/8 := by
    rw [← one_div]
    exact (div_le_iff₀ goldenRatio_pos).mpr (by linarith [ratio_bounds.1])
  have ht5 : t ≤ (5:ℝ)/8 := by
    have H := zpow_le_zpow_right₀ one_lt_goldenRatio.le (show -(d:ℤ) ≤ (-1:ℤ) by omega)
    rw [show φ ^ (-1:ℤ) = φ⁻¹ by simp] at H
    exact H.trans hInv
  have hS0 : (1:ℝ)/4 ≤ 1+(s:ℝ)*t := by
    have h := mul_le_mul_of_nonneg_right ((abs_le.mp hs'.le).1) ht0.le
    linarith only [h,ht5]
  have hY0 : Q/2 ≤ Y := by
    have hSQ : (1:ℝ)/2 ≤ √(1+(s:ℝ)*t) := by
      exact (Real.le_sqrt (by norm_num) (by linarith only [hS0])).mpr (by linarith only [hS0])
    have h := mul_le_mul_of_nonneg_left hSQ hQ.le
    change Q*(1/2) ≤ Y at h
    linarith only [h]
  have hY2 : Y^2=φ^((2*u:ℕ):ℤ)+(s:ℝ)*φ^(j:ℤ) := by
    change (Q*√(1+(s:ℝ)*t))^2=_
    rw [mul_pow,Real.sq_sqrt (by linarith only [hS0])]
    have HQ : Q^2=φ^((2*u:ℕ):ℤ) := by
      change (φ^(u:ℤ))^2=φ^((2*u:ℕ):ℤ)
      rw [zpow_natCast,zpow_natCast,mul_comm 2 u,pow_mul]
    have Ht : φ^((2*u:ℕ):ℤ)*t=φ^(j:ℤ) := by
      change φ^((2*u:ℕ):ℤ)*φ^(-(d:ℤ))=φ^(j:ℤ)
      rw [← zpow_add₀ goldenRatio_ne_zero]
      congr 1
      omega
    rw [HQ,mul_add,mul_one,mul_left_comm,Ht]
  have hm' : (m:ℝ)^2=(L (2*u):ℝ)+(s:ℝ)*(L j:ℝ) := by exact_mod_cast hm
  have hsquares : (m:ℝ)^2-Y^2=ψ^((2*u:ℕ):ℤ)+(s:ℝ)*ψ^(j:ℤ) := by
    rw [hm',hY2,lucas_binet,lucas_binet]
    simp only [zpow_natCast]
    ring
  have hb (v : ℕ) (hv : u ≤ v) : |ψ^(v:ℤ)| ≤ φ^(-(u:ℤ)) := by
    rw [conj_abs_zpow]
    exact zpow_le_zpow_right₀ one_lt_goldenRatio.le (by omega)
  have hDif : |(m:ℝ)^2-Y^2| ≤ 2*φ^(-(u:ℤ)) := by
    rw [hsquares]
    have H := abs_add_le (ψ^((2*u:ℕ):ℤ)) ((s:ℝ)*ψ^(j:ℤ))
    rw [abs_mul,hs',one_mul] at H
    exact H.trans (by linarith only [hb (2*u) (by omega),hb j (by omega)])
  have hM : (0:ℝ) ≤ m := by positivity
  have hMplus : Q/2 ≤ (m:ℝ)+Y := by linarith only [hY0,hM]
  have hP : |(m:ℝ)-Y| *(Q/2) ≤ 2*φ^(-(u:ℤ)) := by
    calc
      _ ≤ |(m:ℝ)-Y| *((m:ℝ)+Y) := mul_le_mul_of_nonneg_left hMplus (abs_nonneg _)
      _ = |(m:ℝ)^2-Y^2| := by
        have hn : 0 ≤ (m:ℝ)+Y := by linarith only [hMplus,hQ]
        rw [sq_sub_sq,abs_mul,abs_of_nonneg hn]
        ring
      _ ≤ _ := hDif
  have hU : (Q/2)*(2*φ^(-(u:ℤ)))=1 := by
    have h : Q*φ^(-(u:ℤ))=1 := by
      dsimp [Q]
      rw [← zpow_add₀ goldenRatio_ne_zero,add_neg_cancel,zpow_zero]
    linarith only [h]
  have htU : φ^(-(u:ℤ)) ≤ t := zpow_le_zpow_right₀ one_lt_goldenRatio.le (by omega)
  change |(m:ℝ)-Y| ≤ 4*t^2
  calc
    _ = (|(m:ℝ)-Y| *(Q/2))*(2*φ^(-(u:ℤ))) := by rw [mul_assoc,hU,mul_one]
    _ ≤ (2*φ^(-(u:ℤ)))*(2*φ^(-(u:ℤ))) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    _ = 4*(φ^(-(u:ℤ)))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (phi_pos_pow _).le htU _) (by norm_num)

/-- A positive lower index in an even-upper-index square sum or difference
forces the explicit binomial gap bound. -/
theorem even_upper_square_gap_arithmetic {u j m : ℕ} {s : ℤ}
    (hj : 0<j) (hji : j<2*u) (hs : |s|=1)
    (hm : (m:ℤ)^2=L (2*u)+s*L j) :
    j≥u ∧ (2*u-j)<24*(u/(2*u-j)+1) := by
  have hjU : u ≤ j := by
    by_contra! h
    exact index_le_half_impossible hj h hs hm
  let d := 2*u-j
  have hd : 0<d := by dsimp [d]; omega
  have hdu : d ≤ u := by dsimp [d]; omega
  have hjd : j+d=2*u := by dsimp [d]; omega
  refine ⟨hjU,?_⟩
  have hs' : |(s:ℝ)|=1 := by exact_mod_cast hs
  have hE := model_error_for_square hd hdu hjd hs hm
  exact perturbed_integer_gap_lt hs' hd hdu (m:ℤ) (by simpa only [Int.cast_natCast] using hE)

/-- The gap of a square sum or difference with even upper Lucas index 2*u
and positive lower index j is less than 12 + √(144 + 12*(2*u)). -/
theorem even_upper_square_gap_bound {u j m : ℕ} {s : ℤ}
    (hj : 0<j) (hji : j<2*u) (hs : |s|=1)
    (hm : (m:ℤ)^2=L (2*u)+s*L j) :
    ((2*u-j:ℕ):ℝ)<12+√(144+12*(2*(u:ℝ))) := by
  let d := 2*u-j
  have hd : 0<d := by dsimp [d]; omega
  have hh : d<24*(u/d+1) := (even_upper_square_gap_arithmetic hj hji hs hm).2
  have he : d*d < 24*(u+d) := by
    calc
      _ < (24*(u/d+1))*d := Nat.mul_lt_mul_of_pos_right hh hd
      _ = 24*(u/d*d+d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 24 (by
        have h := Nat.div_mul_le_self u d
        omega)
  have he' : (d:ℝ)^2 < 24*((u:ℝ)+(d:ℝ)) := by exact_mod_cast (by simpa [pow_two] using he)
  have hquad : ((d:ℝ)-12)^2 < 144+24*(u:ℝ) := by linarith only [he']
  have hb : (d:ℝ)-12 < √(144+24*(u:ℝ)) := by
    by_cases h : 0 ≤ (d:ℝ)-12
    · exact (Real.lt_sqrt h).mpr hquad
    · linarith only [h,Real.sqrt_nonneg (144+24*(u:ℝ))]
  change (d:ℝ)<12+√(144+12*(2*(u:ℝ)))
  rw [show 144+12*(2*(u:ℝ))=144+24*(u:ℝ) by ring]
  linarith only [hb]


/-- The lower index zero contributes precisely the elementary doubling identity. -/
theorem even_upper_zero_class {u m : ℕ} {s : ℤ} (hu : 0<u) (hs : |s|=1) :
    (m:ℤ)^2=L (2*u)+s*L 0 ↔ s=(-1:ℤ)^u ∧ (m:ℤ)^2=L u^2 := by
  have H : (m:ℤ)^2=L (2*u)+s*L 0 ↔
      (m:ℤ)^2=L u^2+2*(s-(-1:ℤ)^u) := by
    rw [lucas_double]
    norm_num [L]
    ring_nf
  rw [H]
  constructor
  · intro hm
    by_cases h : s=(-1:ℤ)^u
    · exact ⟨h,by simpa only [h,sub_self,mul_zero,add_zero] using hm⟩
    exfalso
    by_cases hu1 : u=1
    · subst u
      have hh : s=1 := by
        rcases le_total 0 s with hp|hn
        · rwa [abs_of_nonneg hp] at hs
        · rw [abs_of_nonpos hn] at hs
          norm_num at h
          omega
      rw [hh] at hm
      norm_num [L] at hm
      have hM : m ≤ 2 := by
        by_contra! h
        have hR : (3:ℤ) ≤ m := by exact_mod_cast h
        nlinarith only [hm,hR,sq_nonneg ((m:ℤ)-3)]
      interval_cases m <;> norm_num at hm
    · have hL := lucas_ge_three (show 2 ≤ u by omega)
      have hAbs : |2*(s-(-1:ℤ)^u)| ≤ 4 := by
        rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)]
        have hh := abs_add_le s (-((-1:ℤ)^u))
        simp only [← sub_eq_add_neg,hs,abs_neg,abs_pow,abs_one,one_pow] at hh
        omega
      apply no_square_near_square (v:=L u) (m:=(m:ℤ)) (e:=2*(s-(-1:ℤ)^u))
      · omega
      · intro hh
        apply h
        omega
      · omega
      · exact hm
  · rintro ⟨h,hm⟩
    simpa only [h,sub_self,mul_zero,add_zero] using hm


end OMA.LucasEffectiveGap

namespace OMA.R_oeis_a221471_R2
open OMA.S_oeis_a221471 LucasDifferences

/-
The dyadic exclusion of small odd gaps follows Cohn's argument in
Some quartic Diophantine equations, Pacific J. Math. 26 (1968), 233–243, Section 1.
https://msp.org/pjm/1968/26-2/pjm-v26-n2-p03-p.pdf
-/

/-- Odd upper index, even lower index, and a gap of at least 101. -/
def H1 : Prop := ∀ k j m : ℕ, 9≤k → j%2=0 → j+101≤2*k+1 → (2*k+1+j)%4=1 →
    (∀ q ∈ ([(7,24),
        (15,24),
        (19,24),
        (21,24),
        (17,240),
        (23,48),
        (25,240),
        (27,48),
        (33,48),
        (35,80),
        (37,80),
        (41,240),
        (47,240),
        (49,112),
        (51,240),
        (53,240),
        (57,176),
        (59,144),
        (61,240),
        (65,144),
        (71,48),
        (73,84),
        (75,20),
        (77,28),
        (81,48),
        (83,60),
        (85,44),
        (89,108),
        (95,20),
        (97,72),
        (99,36)] : List (ℕ × ℕ)), (2*k+1-j)%q.2≠q.1%q.2) →
    (m:ℤ)^2=L (2*k+1)-L j →
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)

/-- Even upper and odd lower indices in the residual region with an effective gap bound. -/
def H2 : Prop := ∀ k j m : ℕ, 9≤k → j%2=1 → j+101≤2*k → (2*k+j)%4=1 →
    (∀ q ∈ ([(7,24),
        (15,24),
        (19,24),
        (21,24),
        (17,240),
        (23,48),
        (25,240),
        (27,48),
        (33,48),
        (35,80),
        (37,80),
        (41,240),
        (47,240),
        (49,112),
        (51,240),
        (53,240),
        (57,176),
        (59,144),
        (61,240),
        (65,144),
        (71,48),
        (73,84),
        (75,20),
        (77,28),
        (81,48),
        (83,60),
        (85,44),
        (89,108),
        (95,20),
        (97,72),
        (99,36)] : List (ℕ × ℕ)), (2*k-j)%q.2≠q.1%q.2) → 4*k<3*j+6 →
    2*k-j < 24*(k/(2*k-j)+1) →
    (m:ℤ)^2=L (2*k)-L j →
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221471.main := by
  intro odd even
  apply from_enumeration
  apply enumerate
  rintro m ⟨i,j,eq⟩
  by_cases hi : i<18
  · exact small_initial hi eq
  by_cases m0 : m=0
  · subst m
    exact Or.inl (by simp)
  have hji : j < i := by
    by_contra! h
    have hl := monotone (show 1 ≤ i by omega) h
    have hn : (0:ℤ)<(m:ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero m0)
    have hsq : 0<(m:ℤ)^2 := pow_pos hn 2
    linarith
  by_cases par : i % 2 = j % 2
  · rcases A221471.lucas_difference_same_parity hji par eq with h | h | ⟨t,ht,_,_,hm⟩
    · exact Or.inl (by simp [h.2.2])
    · exact Or.inl (by simp [h.2.2])
    · obtain ⟨u,hu⟩ := ht
      exact Or.inr ⟨u,by simpa only [hu] using hm⟩
  by_cases hg1 : i=j+1
  · rcases A221471.lucas_difference_gap_one (hg1 ▸ eq) with h | h
    · exact Or.inr ⟨0,by rw [h.2]; decide⟩
    · exact Or.inl (by simp [h.2])
  by_cases hg3 : i=j+3
  · have h := A221471.lucas_difference_gap_three (hg3 ▸ eq)
    exact Or.inl (by simp [h.2])
  let d := i-j
  have hd : Odd d := Nat.odd_iff.mpr (by dsimp [d]; omega)
  have he : j+d=i := by dsimp [d]; omega
  have hd_square : (m:ℤ)^2=L (j+d)-L j := he.symm ▸ eq
  have hgap := A221471.SmallGaps.square_odd_gap_at_least_one_hundred_one hd hd_square
  have gap : j+101 ≤ i := by
    rcases hgap with hg|hg|⟨hg,hj|hj⟩|⟨hg,hj⟩|hg
    all_goals omega
  have hsum : (i+j)%4=1 := A221471.opposite_square_index_sum par eq
  have hres : ∀ q ∈ A221471.SmallGaps.forbiddenPeriods, (i-j)%q.2≠q.1%q.2 := by
    intro q hq
    exact A221471.SmallGaps.square_gap_avoids_periods hd hd_square hq
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ⟨k,hk⟩
  · have id : i=2*k := by omega
    by_cases far : 4*k<3*j+6
    · have hJ : 0 < j := by omega
      have hI : j < 2*k := by omega
      have heven : (m:ℤ)^2 = L (2*k) + (-1:ℤ)*L j := by
        simpa only [neg_one_mul, ← sub_eq_add_neg] using id ▸ eq
      have hsize := (LucasEffectiveGap.even_upper_square_gap_arithmetic hJ hI
        (by norm_num) heven).2
      exact even k j m (by omega) (by omega) (by omega) (id ▸ hsum) (id ▸ hres) far hsize (id ▸ eq)
    · exact Or.inr (in_sector id (by omega) (by omega) eq)
  · exact odd k j m (by omega) (by omega) (by omega) (hk ▸ hsum) (hk ▸ hres) (hk ▸ eq)

end OMA.R_oeis_a221471_R2
