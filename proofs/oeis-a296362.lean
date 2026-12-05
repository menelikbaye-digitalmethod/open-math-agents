import OMAStatements.S_oeis_a296362
import Mathlib

/-!
# OEIS A296362: the conjectured generating function holds

`a n = 2 * ∑ i < 11, U i (n * (10 - i))` for `n > 1`, where `U` is the necklace formula of A241926, and
`a 1 = 2`.

* Closed forms (`qcf0` to `qcf10`). The gcd of `i` and `n * (10 - i)` depends only on `n`
  modulo 2, 4, 3, 9, 7, so each divisor sum is explicit: `U i (n * (10 - i))` is a polynomial in `n` plus
  indicator terms. Binomial coefficients become polynomials by `Nat.cast_choose_eq_descPochhammer_div`.
* Hence (`qclosed`), with `M = 362880` and `m ≥ 1`,
  `M * a (m + 1) = 2 * (p m + [3 ∣ m+1] t m + [2 ∣ m+1] d m + [4 ∣ m+1] M/2 + [7 ∣ m+1] 6M/7 + [9 ∣ m+1] 2M/3)`
  with integer polynomials `p` (degree 8), `t` (degree 2), `d` (degree 1); at `m = 0` there is a correction
  because `a 1 = 2` is set by hand (the formula would give 216).
* Series (`qstep`): if `h x - h (x - e) = h' x` then
  `mk ([e ∣ m+1] h m) * (1 - X^e) = mk ([e ∣ m+1] h' m) + h (-1) * X^(e-1)`.
  Iterating until the difference is zero gives each piece times its own factor
  `(1-X)^9`, `(1-X^3)^3`, `(1-X^2)^2`, `1-X^4`, `1-X^7`, `1-X^9` as an explicit polynomial.
* All six factors divide the denominator, so the rest is one polynomial identity (`qfinal`), and
  the denominator has constant coefficient 1, so it can be moved to the other side.

Credit: @minilozio
-/

open PowerSeries
open OMA.S_oeis_a296362

/-! ## Indicators and the one-step series lemma -/

noncomputable def qind (e n : ℕ) : ℚ := if e ∣ n then 1 else 0

lemma qind_add (e n : ℕ) : qind e (n + e) = qind e n := by
  unfold qind
  simp

lemma qstep (e : ℕ) (he : 1 ≤ e) (h h' : ℚ → ℚ) (c : ℤ)
    (hh : ∀ x, h x - h (x - e) = h' x) (hc : h (-1) = c) :
    PowerSeries.mk (fun m : ℕ => qind e (m + 1) * h m) * (1 - (PowerSeries.X : ℚ⟦X⟧) ^ e)
      = PowerSeries.mk (fun m : ℕ => qind e (m + 1) * h' m)
        + (c : ℚ⟦X⟧) * PowerSeries.X ^ (e - 1) := by
  ext m
  rw [mul_sub, mul_one, map_sub, map_add, PowerSeries.coeff_mul_X_pow',
    ← map_intCast (PowerSeries.C (R := ℚ)) c, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_mk]
  by_cases hm : e ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [if_pos hm, if_neg (by omega), Nat.add_sub_cancel_left, ← hh]
    have h1 : qind e (e + k + 1) = qind e (k + 1) := by
      rw [show e + k + 1 = k + 1 + e from by omega, qind_add]
    rw [h1]
    push_cast
    rw [show ((e : ℚ) + k - e) = k from by ring]
    ring
  · rw [if_neg hm]
    by_cases hm1 : m = e - 1
    · rw [if_pos hm1, ← hh, ← hc]
      have h1 : qind e (m + 1) = 1 := by
        unfold qind
        rw [if_pos]
        rw [hm1, Nat.sub_add_cancel he]
      rw [h1]
      have h2 : (m : ℚ) - e = -1 := by
        rw [hm1]
        push_cast [Nat.cast_sub he]
        ring
      rw [h2]
      ring
    · rw [if_neg hm1]
      have h1 : qind e (m + 1) = 0 := by
        unfold qind
        rw [if_neg]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      rw [h1]
      ring

/-! ## Closed forms of `U` -/

lemma qchoose2 (m : ℕ) : (m.choose 2 : ℚ) = m * (m - 1) / 2 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma qchoose3 (m : ℕ) : (m.choose 3 : ℚ) = m * (m - 1) * (m - 2) / 6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma qchoose4 (m : ℕ) : (m.choose 4 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma qchoose5 (m : ℕ) :
    (m.choose 5 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) / 120 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma qchoose6 (m : ℕ) :
    (m.choose 6 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) / 720 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma qchoose7 (m : ℕ) :
    (m.choose 7 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) / 5040 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma qchoose8 (m : ℕ) :
    (m.choose 8 : ℚ)
      = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) * (m - 7) / 40320 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma qchoose9 (m : ℕ) :
    (m.choose 9 : ℚ)
      = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) * (m - 7) * (m - 8)
        / 362880 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma qtot2 : Nat.totient 2 = 1 := by decide
lemma qtot3 : Nat.totient 3 = 2 := by decide
lemma qtot4 : Nat.totient 4 = 2 := by decide
lemma qtot5 : Nat.totient 5 = 4 := by decide
lemma qtot6 : Nat.totient 6 = 2 := by decide
lemma qtot7 : Nat.totient 7 = 6 := by decide
lemma qtot8 : Nat.totient 8 = 4 := by decide
lemma qtot9 : Nat.totient 9 = 6 := by decide
lemma qtot10 : Nat.totient 10 = 4 := by decide

lemma qgcd (i k r : ℕ) (h : k % i = r) : Nat.gcd i k = Nat.gcd r i := by
  rw [Nat.gcd_rec, h]

lemma qU (i k g : ℕ) (hg : Nat.gcd i k = g) :
    U i k = (∑ d ∈ g.divisors, ((Nat.totient d : ℚ) * ((i + k) / d).choose (i / d)))
      / ((i : ℚ) + k) := by
  subst hg; rfl

lemma qdiv1 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 1, f d = f 1 := by
  simp
lemma qdiv2 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 2, f d = f 1 + f 2 := by
  rw [show Nat.divisors 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
lemma qdiv3 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 3, f d = f 1 + f 3 := by
  rw [show Nat.divisors 3 = {1, 3} from by decide, Finset.sum_pair (by decide)]
lemma qdiv5 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 5, f d = f 1 + f 5 := by
  rw [show Nat.divisors 5 = {1, 5} from by decide, Finset.sum_pair (by decide)]
lemma qdiv7 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 7, f d = f 1 + f 7 := by
  rw [show Nat.divisors 7 = {1, 7} from by decide, Finset.sum_pair (by decide)]
lemma qdiv4 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 4, f d = f 1 + (f 2 + f 4) := by
  rw [show Nat.divisors 4 = {1, 2, 4} from by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
lemma qdiv9 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 9, f d = f 1 + (f 3 + f 9) := by
  rw [show Nat.divisors 9 = {1, 3, 9} from by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
lemma qdiv6 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 6, f d = f 1 + (f 2 + (f 3 + f 6)) := by
  rw [show Nat.divisors 6 = {1, 2, 3, 6} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
lemma qdiv8 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 8, f d = f 1 + (f 2 + (f 4 + f 8)) := by
  rw [show Nat.divisors 8 = {1, 2, 4, 8} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
lemma qdiv10 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 10, f d = f 1 + (f 2 + (f 5 + f 10)) := by
  rw [show Nat.divisors 10 = {1, 2, 5, 10} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

lemma qcf9 (n : ℕ) :
    U 9 n = ((n : ℚ) + 8) * (n + 7) * (n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1)
        / 362880
      + qind 3 n * (((n : ℚ) / 3 + 2) * ((n : ℚ) / 3 + 1) / 9)
      + qind 9 n * (2 / 3) := by
  have hd : (9 : ℚ) + n ≠ 0 := by positivity
  by_cases h3 : 3 ∣ n
  · have i3 : qind 3 n = 1 := if_pos h3
    by_cases h9 : 9 ∣ n
    · have i9 : qind 9 n = 1 := if_pos h9
      obtain ⟨s, hs⟩ := h9
      have hg : Nat.gcd 9 n = 9 := (qgcd 9 n 0 (by omega)).trans (by decide)
      have e1 : (9 + n) / 3 = 3 + 3 * s := by omega
      have e2 : (9 + n) / 9 = 1 + s := by omega
      have hc : (n : ℚ) = 9 * s := by exact_mod_cast hs
      rw [qU 9 n 9 hg, qdiv9, i3, i9]
      simp only [Nat.div_one, Nat.reduceDiv, e1, e2, Nat.totient_one, qtot3, qtot9,
        qchoose9, qchoose3, Nat.choose_one_right]
      push_cast
      rw [hc]
      field_simp
      ring
    · have i9 : qind 9 n = 0 := if_neg h9
      obtain ⟨s, hs⟩ := h3
      have hg : Nat.gcd 9 n = 3 := by
        have : n % 9 = 3 ∨ n % 9 = 6 := by omega
        rcases this with h | h <;> exact (qgcd 9 n _ h).trans (by decide)
      have e1 : (9 + n) / 3 = 3 + s := by omega
      have hc : (n : ℚ) = 3 * s := by exact_mod_cast hs
      rw [qU 9 n 3 hg, qdiv3, i3, i9]
      simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, qtot3,
        qchoose9, qchoose3]
      push_cast
      rw [hc]
      field_simp
      ring
  · have i3 : qind 3 n = 0 := if_neg h3
    have i9 : qind 9 n = 0 := if_neg (by omega)
    have hg : Nat.gcd 9 n = 1 := by
      have : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
      rcases this with h | h | h | h | h | h <;> exact (qgcd 9 n _ h).trans (by decide)
    rw [qU 9 n 1 hg, qdiv1, i3, i9]
    simp only [Nat.div_one, Nat.totient_one, qchoose9]
    push_cast
    field_simp
    ring

lemma qcf8 (n : ℕ) :
    U 8 (n * 2) = (2 * (n : ℚ) + 7) * (2 * n + 6) * (2 * n + 5) * (2 * n + 4) * (2 * n + 3)
        * (2 * n + 2) * (2 * n + 1) / 40320
      + ((n : ℚ) + 3) * (n + 2) * (n + 1) / 48
      + qind 2 n * (((n : ℚ) / 2 + 1) / 4)
      + qind 4 n * (1 / 2) := by
  have hd : (8 : ℚ) + (n : ℚ) * 2 ≠ 0 := by positivity
  by_cases h2 : 2 ∣ n
  · have i2 : qind 2 n = 1 := if_pos h2
    by_cases h4 : 4 ∣ n
    · have i4 : qind 4 n = 1 := if_pos h4
      obtain ⟨s, hs⟩ := h4
      have hg : Nat.gcd 8 (n * 2) = 8 := (qgcd 8 (n * 2) 0 (by omega)).trans (by decide)
      have e1 : (8 + n * 2) / 2 = 4 + 4 * s := by omega
      have e2 : (8 + n * 2) / 4 = 2 + 2 * s := by omega
      have e3 : (8 + n * 2) / 8 = 1 + s := by omega
      have hc : (n : ℚ) = 4 * s := by exact_mod_cast hs
      rw [qU 8 (n * 2) 8 hg, qdiv8, i2, i4]
      simp only [Nat.div_one, Nat.reduceDiv, e1, e2, e3, Nat.totient_one, qtot2,
        qtot4, qtot8, qchoose8, qchoose4, qchoose2,
        Nat.choose_one_right]
      push_cast
      rw [hc]
      field_simp
      ring
    · have i4 : qind 4 n = 0 := if_neg h4
      obtain ⟨s, hs⟩ := h2
      have hg : Nat.gcd 8 (n * 2) = 4 := (qgcd 8 (n * 2) 4 (by omega)).trans (by decide)
      have e1 : (8 + n * 2) / 2 = 4 + 2 * s := by omega
      have e2 : (8 + n * 2) / 4 = 2 + s := by omega
      have hc : (n : ℚ) = 2 * s := by exact_mod_cast hs
      rw [qU 8 (n * 2) 4 hg, qdiv4, i2, i4]
      simp only [Nat.div_one, Nat.reduceDiv, e1, e2, Nat.totient_one, qtot2,
        qtot4, qchoose8, qchoose4, qchoose2]
      push_cast
      rw [hc]
      field_simp
      ring
  · have i2 : qind 2 n = 0 := if_neg h2
    have i4 : qind 4 n = 0 := if_neg (by omega)
    have hg : Nat.gcd 8 (n * 2) = 2 := by
      have : n * 2 % 8 = 2 ∨ n * 2 % 8 = 6 := by omega
      rcases this with h | h <;> exact (qgcd 8 (n * 2) _ h).trans (by decide)
    have e1 : (8 + n * 2) / 2 = 4 + n := by omega
    rw [qU 8 (n * 2) 2 hg, qdiv2, i2, i4]
    simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, qtot2,
      qchoose8, qchoose4]
    push_cast
    field_simp
    ring

lemma qcf7 (n : ℕ) :
    U 7 (n * 3) = (3 * (n : ℚ) + 6) * (3 * n + 5) * (3 * n + 4) * (3 * n + 3) * (3 * n + 2)
        * (3 * n + 1) / 5040
      + qind 7 n * (6 / 7) := by
  have hd : (7 : ℚ) + (n : ℚ) * 3 ≠ 0 := by positivity
  by_cases h7 : 7 ∣ n
  · have i7 : qind 7 n = 1 := if_pos h7
    obtain ⟨s, hs⟩ := h7
    have hg : Nat.gcd 7 (n * 3) = 7 := (qgcd 7 (n * 3) 0 (by omega)).trans (by decide)
    have e1 : (7 + n * 3) / 7 = 1 + 3 * s := by omega
    have hc : (n : ℚ) = 7 * s := by exact_mod_cast hs
    rw [qU 7 (n * 3) 7 hg, qdiv7, i7]
    simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, qtot7,
      qchoose7, Nat.choose_one_right]
    push_cast
    rw [hc]
    field_simp
    ring
  · have i7 : qind 7 n = 0 := if_neg h7
    have hg : Nat.gcd 7 (n * 3) = 1 := by
      have : n * 3 % 7 = 1 ∨ n * 3 % 7 = 2 ∨ n * 3 % 7 = 3 ∨ n * 3 % 7 = 4 ∨ n * 3 % 7 = 5
          ∨ n * 3 % 7 = 6 := by omega
      rcases this with h | h | h | h | h | h <;>
        exact (qgcd 7 (n * 3) _ h).trans (by decide)
    rw [qU 7 (n * 3) 1 hg, qdiv1, i7]
    simp only [Nat.div_one, Nat.totient_one, qchoose7]
    push_cast
    field_simp
    ring

lemma qcf6 (n : ℕ) :
    U 6 (n * 4) = (4 * (n : ℚ) + 5) * (4 * n + 4) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) / 720
      + (2 * (n : ℚ) + 2) * (2 * n + 1) / 12
      + qind 3 n * ((4 * (n : ℚ) / 3 + 1) / 3 + 1 / 3) := by
  have hd : (6 : ℚ) + (n : ℚ) * 4 ≠ 0 := by positivity
  by_cases h3 : 3 ∣ n
  · have i3 : qind 3 n = 1 := if_pos h3
    obtain ⟨s, hs⟩ := h3
    have hg : Nat.gcd 6 (n * 4) = 6 := (qgcd 6 (n * 4) 0 (by omega)).trans (by decide)
    have e1 : (6 + n * 4) / 2 = 3 + 6 * s := by omega
    have e2 : (6 + n * 4) / 3 = 2 + 4 * s := by omega
    have e3 : (6 + n * 4) / 6 = 1 + 2 * s := by omega
    have hc : (n : ℚ) = 3 * s := by exact_mod_cast hs
    rw [qU 6 (n * 4) 6 hg, qdiv6, i3]
    simp only [Nat.div_one, Nat.reduceDiv, e1, e2, e3, Nat.totient_one, qtot2,
      qtot3, qtot6, qchoose6, qchoose3, qchoose2,
      Nat.choose_one_right]
    push_cast
    rw [hc]
    field_simp
    ring
  · have i3 : qind 3 n = 0 := if_neg h3
    have hg : Nat.gcd 6 (n * 4) = 2 := by
      have : n * 4 % 6 = 2 ∨ n * 4 % 6 = 4 := by omega
      rcases this with h | h <;> exact (qgcd 6 (n * 4) _ h).trans (by decide)
    have e1 : (6 + n * 4) / 2 = 3 + 2 * n := by omega
    rw [qU 6 (n * 4) 2 hg, qdiv2, i3]
    simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, qtot2,
      qchoose6, qchoose3]
    push_cast
    field_simp
    ring

lemma qcf5 (n : ℕ) :
    U 5 (n * 5) = (5 * (n : ℚ) + 4) * (5 * n + 3) * (5 * n + 2) * (5 * n + 1) / 120 + 4 / 5 := by
  have hd : (5 : ℚ) + (n : ℚ) * 5 ≠ 0 := by positivity
  have hg : Nat.gcd 5 (n * 5) = 5 := (qgcd 5 (n * 5) 0 (by omega)).trans (by decide)
  have e1 : (5 + n * 5) / 5 = 1 + n := by omega
  rw [qU 5 (n * 5) 5 hg, qdiv5]
  simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, qtot5,
    qchoose5, Nat.choose_one_right]
  push_cast
  field_simp
  ring

lemma qcf4 (n : ℕ) :
    U 4 (n * 6) = (6 * (n : ℚ) + 3) * (6 * n + 2) * (6 * n + 1) / 24 + (3 * (n : ℚ) + 1) / 4
      + qind 2 n * (1 / 2) := by
  have hd : (4 : ℚ) + (n : ℚ) * 6 ≠ 0 := by positivity
  by_cases h2 : 2 ∣ n
  · have i2 : qind 2 n = 1 := if_pos h2
    obtain ⟨s, hs⟩ := h2
    have hg : Nat.gcd 4 (n * 6) = 4 := (qgcd 4 (n * 6) 0 (by omega)).trans (by decide)
    have e1 : (4 + n * 6) / 2 = 2 + 6 * s := by omega
    have e2 : (4 + n * 6) / 4 = 1 + 3 * s := by omega
    have hc : (n : ℚ) = 2 * s := by exact_mod_cast hs
    rw [qU 4 (n * 6) 4 hg, qdiv4, i2]
    simp only [Nat.div_one, Nat.reduceDiv, e1, e2, Nat.totient_one, qtot2,
      qtot4, qchoose4, qchoose2, Nat.choose_one_right]
    push_cast
    rw [hc]
    field_simp
    ring
  · have i2 : qind 2 n = 0 := if_neg h2
    have hg : Nat.gcd 4 (n * 6) = 2 := (qgcd 4 (n * 6) 2 (by omega)).trans (by decide)
    have e1 : (4 + n * 6) / 2 = 2 + 3 * n := by omega
    rw [qU 4 (n * 6) 2 hg, qdiv2, i2]
    simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, qtot2,
      qchoose4, qchoose2]
    push_cast
    field_simp
    ring

lemma qcf3 (n : ℕ) :
    U 3 (n * 7) = (7 * (n : ℚ) + 2) * (7 * n + 1) / 6 + qind 3 n * (2 / 3) := by
  have hd : (3 : ℚ) + (n : ℚ) * 7 ≠ 0 := by positivity
  by_cases h3 : 3 ∣ n
  · have i3 : qind 3 n = 1 := if_pos h3
    obtain ⟨s, hs⟩ := h3
    have hg : Nat.gcd 3 (n * 7) = 3 := (qgcd 3 (n * 7) 0 (by omega)).trans (by decide)
    have e1 : (3 + n * 7) / 3 = 1 + 7 * s := by omega
    have hc : (n : ℚ) = 3 * s := by exact_mod_cast hs
    rw [qU 3 (n * 7) 3 hg, qdiv3, i3]
    simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, qtot3,
      qchoose3, Nat.choose_one_right]
    push_cast
    rw [hc]
    field_simp
    ring
  · have i3 : qind 3 n = 0 := if_neg h3
    have hg : Nat.gcd 3 (n * 7) = 1 := by
      have : n * 7 % 3 = 1 ∨ n * 7 % 3 = 2 := by omega
      rcases this with h | h <;> exact (qgcd 3 (n * 7) _ h).trans (by decide)
    rw [qU 3 (n * 7) 1 hg, qdiv1, i3]
    simp only [Nat.div_one, Nat.totient_one, qchoose3]
    push_cast
    field_simp
    ring

lemma qcf2 (n : ℕ) : U 2 (n * 8) = 4 * (n : ℚ) + 1 := by
  have hd : (2 : ℚ) + (n : ℚ) * 8 ≠ 0 := by positivity
  have hg : Nat.gcd 2 (n * 8) = 2 := (qgcd 2 (n * 8) 0 (by omega)).trans (by decide)
  have e1 : (2 + n * 8) / 2 = 1 + 4 * n := by omega
  rw [qU 2 (n * 8) 2 hg, qdiv2]
  simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, qtot2,
    qchoose2, Nat.choose_one_right]
  push_cast
  field_simp
  ring

lemma qcf1 (n : ℕ) : U 1 (n * 9) = 1 := by
  have hd : (1 : ℚ) + (n : ℚ) * 9 ≠ 0 := by positivity
  rw [qU 1 (n * 9) 1 (Nat.gcd_one_left _), qdiv1]
  simp only [Nat.div_one, Nat.totient_one, Nat.choose_one_right]
  push_cast
  field_simp

lemma qcf10 : U 10 0 = 1 := by
  rw [qU 10 0 10 (Nat.gcd_zero_right _), qdiv10]
  simp only [Nat.add_zero, Nat.div_one, Nat.reduceDiv, Nat.totient_one, qtot2,
    qtot5, qtot10, Nat.choose_self]
  norm_num

lemma qcf0 (n : ℕ) (hn : 1 ≤ n) : U 0 (n * 10) = 1 := by
  have hd : ((n * 10 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [qU 0 (n * 10) (n * 10) (Nat.gcd_zero_left _)]
  simp only [Nat.zero_div, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, zero_add]
  rw [← Nat.cast_sum, Nat.sum_totient]
  exact div_self hd

lemma qsum (n : ℕ) :
    ∑ i ∈ Finset.range 11, U i (n * (10 - i))
      = U 0 (n * 10) + U 1 (n * 9) + U 2 (n * 8) + U 3 (n * 7) + U 4 (n * 6) + U 5 (n * 5)
        + U 6 (n * 4) + U 7 (n * 3) + U 8 (n * 2) + U 9 n + U 10 0 := by
  simp [Finset.sum_range_succ]

/-! ## The pieces of the sequence and their series -/

noncomputable def qz (x : ℚ) : ℚ := 0 * x

lemma qzero (e : ℕ) :
    PowerSeries.mk (fun m : ℕ => qind e (m + 1) * qz m) = (0 : ℚ⟦X⟧) := by
  ext m
  simp [qz]

noncomputable def qp0 (x : ℚ) : ℚ :=
  39191040 + 92555280 * x + 89609724 * x ^ 2 + 43614044 * x ^ 3 + 11133649 * x ^ 4 + 1420760 * x ^ 5
    + 77506 * x ^ 6 + 1196 * x ^ 7 + x ^ 8

noncomputable def qp1 (x : ℚ) : ℚ :=
  36770400 + 86264784 * x + 77110336 * x ^ 2 + 31835312 * x ^ 3 + 5983000 * x ^ 4 + 439976 * x ^ 5
    + 8344 * x ^ 6 + 8 * x ^ 7

noncomputable def qp2 (x : ℚ) : ℚ :=
  35438400 + 80496864 * x + 63882704 * x ^ 2 + 19698840 * x ^ 3 + 2075000 * x ^ 4 + 49896 * x ^ 5
    + 56 * x ^ 6

noncomputable def qp3 (x : ℚ) : ℚ :=
  34287840 + 76719744 * x + 47144640 * x ^ 2 + 7802160 * x ^ 3 + 248640 * x ^ 4 + 336 * x ^ 5

noncomputable def qp4 (x : ℚ) : ℚ :=
  37128960 + 71875680 * x + 21918000 * x ^ 2 + 991200 * x ^ 3 + 1680 * x ^ 4

noncomputable def qp5 (x : ℚ) : ℚ :=
  50947200 + 40869120 * x + 2963520 * x ^ 2 + 6720 * x ^ 3

noncomputable def qp6 (x : ℚ) : ℚ :=
  37912320 + 5906880 * x + 20160 * x ^ 2

noncomputable def qp7 (x : ℚ) : ℚ :=
  5886720 + 40320 * x

noncomputable def qp8 (_ : ℚ) : ℚ :=
  40320

lemma qpiece_p :
    PowerSeries.mk (fun m : ℕ => qind 1 (m + 1) * qp0 m) * (1 - (X : ℚ⟦X⟧)) ^ 9
      = 2420640 * (1 - (X : ℚ⟦X⟧)) ^ 8 + 1332000 * (1 - (X : ℚ⟦X⟧)) ^ 7 + 1150560 * (1 - (X : ℚ⟦X⟧)) ^ 6
        + (-2841120) * (1 - (X : ℚ⟦X⟧)) ^ 5 + (-13818240) * (1 - (X : ℚ⟦X⟧)) ^ 4
        + 13034880 * (1 - (X : ℚ⟦X⟧)) ^ 3 + 32025600 * (1 - (X : ℚ⟦X⟧)) ^ 2 + 5846400 * (1 - (X : ℚ⟦X⟧))
        + 40320 := by
  have s0 := qstep 1 (by norm_num) qp0 qp1 2420640
    (by intro x; unfold qp0 qp1; push_cast; ring) (by norm_num [qp0])
  have s1 := qstep 1 (by norm_num) qp1 qp2 1332000
    (by intro x; unfold qp1 qp2; push_cast; ring) (by norm_num [qp1])
  have s2 := qstep 1 (by norm_num) qp2 qp3 1150560
    (by intro x; unfold qp2 qp3; push_cast; ring) (by norm_num [qp2])
  have s3 := qstep 1 (by norm_num) qp3 qp4 (-2841120)
    (by intro x; unfold qp3 qp4; push_cast; ring) (by norm_num [qp3])
  have s4 := qstep 1 (by norm_num) qp4 qp5 (-13818240)
    (by intro x; unfold qp4 qp5; push_cast; ring) (by norm_num [qp4])
  have s5 := qstep 1 (by norm_num) qp5 qp6 13034880
    (by intro x; unfold qp5 qp6; push_cast; ring) (by norm_num [qp5])
  have s6 := qstep 1 (by norm_num) qp6 qp7 32025600
    (by intro x; unfold qp6 qp7; push_cast; ring) (by norm_num [qp6])
  have s7 := qstep 1 (by norm_num) qp7 qp8 5846400
    (by intro x; unfold qp7 qp8; push_cast; ring) (by norm_num [qp7])
  have s8 := qstep 1 (by norm_num) qp8 qz 40320
    (by intro x; unfold qp8 qz; ring) (by norm_num [qp8])
  have s9 := qzero 1
  simp only [pow_one, Nat.sub_self, pow_zero, mul_one, Int.cast_ofNat, Int.cast_neg] at s0 s1 s2 s3 s4 s5 s6 s7 s8
  linear_combination (1 - (X : ℚ⟦X⟧)) ^ 8 * s0 + (1 - (X : ℚ⟦X⟧)) ^ 7 * s1 + (1 - (X : ℚ⟦X⟧)) ^ 6 * s2
      + (1 - (X : ℚ⟦X⟧)) ^ 5 * s3 + (1 - (X : ℚ⟦X⟧)) ^ 4 * s4 + (1 - (X : ℚ⟦X⟧)) ^ 3 * s5
      + (1 - (X : ℚ⟦X⟧)) ^ 2 * s6 + (1 - (X : ℚ⟦X⟧)) * s7 + s8 + s9

noncomputable def qt0 (x : ℚ) : ℚ :=
  770560 + 210560 * x + 4480 * x ^ 2

noncomputable def qt1 (x : ℚ) : ℚ :=
  591360 + 26880 * x

noncomputable def qt2 (_ : ℚ) : ℚ :=
  80640

lemma qpiece_t :
    PowerSeries.mk (fun m : ℕ => qind 3 (m + 1) * qt0 m) * (1 - (X : ℚ⟦X⟧) ^ 3) ^ 3
      = 564480 * X ^ 2 * (1 - (X : ℚ⟦X⟧) ^ 3) ^ 2 + 564480 * X ^ 2 * (1 - (X : ℚ⟦X⟧) ^ 3) + 80640 * X ^ 2 := by
  have s0 := qstep 3 (by norm_num) qt0 qt1 564480
    (by intro x; unfold qt0 qt1; push_cast; ring) (by norm_num [qt0])
  have s1 := qstep 3 (by norm_num) qt1 qt2 564480
    (by intro x; unfold qt1 qt2; push_cast; ring) (by norm_num [qt1])
  have s2 := qstep 3 (by norm_num) qt2 qz 80640
    (by intro x; unfold qt2 qz; ring) (by norm_num [qt2])
  have s3 := qzero 3
  simp only [Nat.reduceSub, Int.cast_ofNat] at s0 s1 s2
  linear_combination (1 - (X : ℚ⟦X⟧) ^ 3) ^ 2 * s0 + (1 - (X : ℚ⟦X⟧) ^ 3) * s1 + s2 + s3

noncomputable def qd0 (x : ℚ) : ℚ :=
  317520 + 45360 * x

noncomputable def qd1 (_ : ℚ) : ℚ :=
  90720

lemma qpiece_d :
    PowerSeries.mk (fun m : ℕ => qind 2 (m + 1) * qd0 m) * (1 - (X : ℚ⟦X⟧) ^ 2) ^ 2
      = 272160 * X * (1 - (X : ℚ⟦X⟧) ^ 2) + 90720 * X := by
  have s0 := qstep 2 (by norm_num) qd0 qd1 272160
    (by intro x; unfold qd0 qd1; push_cast; ring) (by norm_num [qd0])
  have s1 := qstep 2 (by norm_num) qd1 qz 90720
    (by intro x; unfold qd1 qz; ring) (by norm_num [qd1])
  have s2 := qzero 2
  simp only [Nat.reduceSub, pow_one, Int.cast_ofNat] at s0 s1
  linear_combination (1 - (X : ℚ⟦X⟧) ^ 2) * s0 + s1 + s2

noncomputable def qq0 (_ : ℚ) : ℚ :=
  181440

lemma qpiece_q :
    PowerSeries.mk (fun m : ℕ => qind 4 (m + 1) * qq0 m) * (1 - (X : ℚ⟦X⟧) ^ 4)
      = 181440 * X ^ 3 := by
  have s0 := qstep 4 (by norm_num) qq0 qz 181440
    (by intro x; unfold qq0 qz; ring) (by norm_num [qq0])
  have s1 := qzero 4
  simp only [Nat.reduceSub, Int.cast_ofNat] at s0
  linear_combination s0 + s1

noncomputable def qs0 (_ : ℚ) : ℚ :=
  311040

lemma qpiece_s :
    PowerSeries.mk (fun m : ℕ => qind 7 (m + 1) * qs0 m) * (1 - (X : ℚ⟦X⟧) ^ 7)
      = 311040 * X ^ 6 := by
  have s0 := qstep 7 (by norm_num) qs0 qz 311040
    (by intro x; unfold qs0 qz; ring) (by norm_num [qs0])
  have s1 := qzero 7
  simp only [Nat.reduceSub, Int.cast_ofNat] at s0
  linear_combination s0 + s1

noncomputable def qn0 (_ : ℚ) : ℚ :=
  241920

lemma qpiece_n :
    PowerSeries.mk (fun m : ℕ => qind 9 (m + 1) * qn0 m) * (1 - (X : ℚ⟦X⟧) ^ 9)
      = 241920 * X ^ 8 := by
  have s0 := qstep 9 (by norm_num) qn0 qz 241920
    (by intro x; unfold qn0 qz; ring) (by norm_num [qn0])
  have s1 := qzero 9
  simp only [Nat.reduceSub, Int.cast_ofNat] at s0
  linear_combination s0 + s1

/-! ## Assembly -/

lemma qind_one (n : ℕ) : qind 1 n = 1 := by
  simp [qind]

lemma qclosed (m : ℕ) :
    362880 * a (m + 1)
      = 2 * (qind 1 (m + 1) * qp0 m + qind 3 (m + 1) * qt0 m
          + qind 2 (m + 1) * qd0 m + qind 4 (m + 1) * qq0 m
          + qind 7 (m + 1) * qs0 m + qind 9 (m + 1) * qn0 m)
        + (if m = 0 then -77656320 else 0) := by
  rw [qind_one]
  unfold qp0 qt0 qd0 qq0 qs0 qn0
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl]
    have i3 : qind 3 (0 + 1) = 0 := if_neg (by decide)
    have i2 : qind 2 (0 + 1) = 0 := if_neg (by decide)
    have i4 : qind 4 (0 + 1) = 0 := if_neg (by decide)
    have i7 : qind 7 (0 + 1) = 0 := if_neg (by decide)
    have i9 : qind 9 (0 + 1) = 0 := if_neg (by decide)
    have ha : a (0 + 1) = 2 := if_pos rfl
    rw [i3, i2, i4, i7, i9, ha]
    norm_num
  · rw [if_neg hm]
    have ha : a (m + 1) = 2 * ∑ i ∈ Finset.range 11, U i ((m + 1) * (10 - i)) :=
      if_neg (by omega)
    rw [ha, qsum, qcf0 _ (by omega), qcf1, qcf2, qcf3,
      qcf4, qcf5, qcf6, qcf7, qcf8, qcf9, qcf10]
    push_cast
    ring

lemma qmk :
    PowerSeries.C (362880 : ℚ) * PowerSeries.mk (fun m => a (m + 1))
      = PowerSeries.C (2 : ℚ) * (PowerSeries.mk (fun m : ℕ => qind 1 (m + 1) * qp0 m)
          + PowerSeries.mk (fun m : ℕ => qind 3 (m + 1) * qt0 m)
          + PowerSeries.mk (fun m : ℕ => qind 2 (m + 1) * qd0 m)
          + PowerSeries.mk (fun m : ℕ => qind 4 (m + 1) * qq0 m)
          + PowerSeries.mk (fun m : ℕ => qind 7 (m + 1) * qs0 m)
          + PowerSeries.mk (fun m : ℕ => qind 9 (m + 1) * qn0 m))
        + PowerSeries.C (-77656320 : ℚ) := by
  ext m
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  exact qclosed m

lemma qfinal (x F Gp Gt Gd Gq Gs Gn : ℚ⟦X⟧)
    (hmk : 362880 * F = 2 * (Gp + Gt + Gd + Gq + Gs + Gn) + (-77656320))
    (hp : Gp * (1 - x) ^ 9
      = 2420640 * (1 - x) ^ 8 + 1332000 * (1 - x) ^ 7 + 1150560 * (1 - x) ^ 6
        + (-2841120) * (1 - x) ^ 5 + (-13818240) * (1 - x) ^ 4 + 13034880 * (1 - x) ^ 3
        + 32025600 * (1 - x) ^ 2 + 5846400 * (1 - x) + 40320)
    (ht : Gt * (1 - x ^ 3) ^ 3
      = 564480 * x ^ 2 * (1 - x ^ 3) ^ 2 + 564480 * x ^ 2 * (1 - x ^ 3) + 80640 * x ^ 2)
    (hd : Gd * (1 - x ^ 2) ^ 2 = 272160 * x * (1 - x ^ 2) + 90720 * x)
    (hq : Gq * (1 - x ^ 4) = 181440 * x ^ 3)
    (hs : Gs * (1 - x ^ 7) = 311040 * x ^ 6)
    (hn : Gn * (1 - x ^ 9) = 241920 * x ^ 8) :
    362880 * (F * ((1 - x) ^ 9 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 3
        * (1 + x ^ 3 + x ^ 6) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)))
      = 362880 * (2 * (1 + 763 * x + 905 * x ^ 2 + 1871 * x ^ 3 + 2142 * x ^ 4 + 2318 * x ^ 5
        + 2333 * x ^ 6 + 1022 * x ^ 7 + 602 * x ^ 8 - 348 * x ^ 9 - 1422 * x ^ 10
        - 1599 * x ^ 11 - 2949 * x ^ 12 - 3041 * x ^ 13 - 2413 * x ^ 14 - 2329 * x ^ 15
        - 316 * x ^ 16 - 538 * x ^ 17 + 175 * x ^ 18 + 703 * x ^ 19 + 562 * x ^ 20
        + 1446 * x ^ 21 + 852 * x ^ 22 + 147 * x ^ 23 + 48 * x ^ 24 - 646 * x ^ 25
        - 6 * x ^ 26 + 224 * x ^ 27 + 16 * x ^ 28 + 184 * x ^ 29 - 310 * x ^ 30
        + 107 * x ^ 31)) := by
  linear_combination
    ((1 - x) ^ 9 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 3
        * (1 + x ^ 3 + x ^ 6) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * hmk
    + 2 * ((1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 3 * (1 + x ^ 3 + x ^ 6)
        * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * hp
    + 2 * ((1 - x) ^ 6 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x ^ 3 + x ^ 6)
        * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * ht
    + 2 * ((1 - x) ^ 7 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 3 * (1 + x ^ 3 + x ^ 6)
        * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * hd
    + 2 * ((1 - x) ^ 8 * (1 + x) * (1 + x + x ^ 2) ^ 3 * (1 + x ^ 3 + x ^ 6)
        * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * hq
    + 2 * ((1 - x) ^ 8 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 3
        * (1 + x ^ 3 + x ^ 6)) * hs
    + 2 * ((1 - x) ^ 8 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 2
        * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * hn

theorem OMA.solution : type_of% @OMA.S_oeis_a296362.main := by
  have hmk := qmk
  have h2 : PowerSeries.C (2 : ℚ) = (2 : ℚ⟦X⟧) := map_ofNat _ 2
  have hM : PowerSeries.C (362880 : ℚ) = (362880 : ℚ⟦X⟧) := map_ofNat _ 362880
  have hδ : PowerSeries.C (-77656320 : ℚ) = (-77656320 : ℚ⟦X⟧) := by
    rw [map_neg, map_ofNat]
  rw [h2, hM, hδ] at hmk
  have key := qfinal X _ _ _ _ _ _ _ hmk qpiece_p qpiece_t qpiece_d
    qpiece_q qpiece_s qpiece_n
  have hne : (362880 : ℚ⟦X⟧) ≠ 0 := by
    rw [← hM]
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    rw [PowerSeries.coeff_zero_C, map_zero] at h0
    norm_num at h0
  have key2 := mul_left_cancel₀ hne key
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).2 ?_
  · simp
  · linear_combination X * key2
