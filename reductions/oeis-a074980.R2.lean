import OMAStatements.S_oeis_a074980
import Mathlib

-- Reduction oeis-a074980.R2 of A074980: numbers not of the form m^p - n^q with p, q in {2, 3}.
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A074980 below 379: elementary descents settle 62 of the 110 Mordell curves

Target: the positive integers `x <= 378` that are not `m^p - n^q` (`m, n` natural, `p, q` in
`{2, 3}`) are exactly the 55 listed values (all of them `2` modulo `4`).

Proved here, with no hypothesis:

* Every unlisted `x` in `1..378` is representable: odd `x` and multiples of `4` as a difference of
  two squares, and the 40 unlisted values `2 (mod 4)` by explicit witnesses, found by a search
  (e.g. `74 = 99^3 - 985^2`, `146 = 195^3 - 2723^2`).
* A listed `x` is never `m^2 - n^2` (squares are `0, 1` modulo `4`) and never `m^3 - n^3`
  (then `m, n <= 11`, a finite check).
* Mordell curves. For a listed `x`, `x = m^2 - n^3` gives an integral point on `y^2 = X^3 + x`,
  and `x = m^3 - n^2` one on `y^2 = X^3 - x`. For 27 of the 55 curves `y^2 = X^3 + x` this file
  shows that there is no integral point at all, by the classical descent of Lebesgue and Mordell
  (`apply_cert`). For a curve `y^2 = X^3 + k` choose integers `t, c, D, d` with
  `c^3 - D d^2 = t^3 k`. Then, with `F = (tX)^2 - c (tX) + c^2 >= 0` and `A = -tD`,
  `(t^2 y)^2 - A d^2 = t (tX + c) F`. A congruence analysis of `X` (modulo `8`, and modulo `9`,
  `3`, `5` or `7` where needed) fixes `F` modulo `4|A|`, hence the Jacobi symbol `(A / F) = -1`.
  So some prime `q` with `(A / q) = -1` divides `F`, and `jacobi_lemma` puts it into `d`, which a
  direct check of the few prime factors of `d` excludes. The certificates `(t, c, D, d)` were
  found by a computer search; the kernel checks each one. Example: `y^2 = X^3 + 6` forces
  `X = 3 (mod 8)`; with `t = 1`, `c = 2`, `D = 2`, `d = 1`: `y^2 + 2 = (X + 2)(X^2 - 2X + 4)` with
  `X^2 - 2X + 4 = 7 (mod 8)`, while `-2` is a square modulo every odd prime factor of `y^2 + 2`.

Left as hypotheses:

* `H1` (descent, held as a step): for 35 listed `x`, the curve `y^2 = X^3 - x` has no integral
  point, i.e. `m^3 = n^2 + x` has no solution in natural numbers. The step proof
  `oeis-a074980.R2.H1` settles all 35 with the same descent (`apply_cert`, certificates with
  `t <= 7` and congruences modulo at most `8 * 63`).
* `H2` (tabulated): the other 28 curves `y^2 = X^3 + x` have no integral point with `X >= 0`.
* `H3` (tabulated): the other 20 curves `y^2 = X^3 - x` have no integral point.
  These 48 curves are not open problems: J. Gebel, A. Petho, H. G. Zimmer, On Mordell's equation,
  Compositio Math. 110 (1998) 335-367, determined all integral points on `Y^2 = X^3 + k` for
  `0 < |k| <= 10^4` (extended to `|k| <= 10^7` by M. A. Bennett and A. Ghadermarzi, LMS J. Comput.
  Math. 18 (2015)). We have not compared with their table rows; our own Sage run
  (`integral_points`, ranks proved by mwrank) finds, on these 48 curves, only the points
  `X = -1` for `k = 10, 50, 82, 122, 226, 290` and `X = -5` for `k = 134, 206, 246`, all with
  `X < 0`. For `k = -122` and `k = -322` Sage could not compute a Mordell-Weil basis
  (`integral_points` raised an error); both curves have analytic rank `0` and trivial torsion,
  so they have no rational point other than the point at infinity. The points at `X < 0` show
  that no argument by congruences alone can settle the nine curves `y^2 = X^3 + k` above.

Overlap: the open reduction oeis-a074980.R1 (another contributor) proves the same elementary part
(written independently here; the witness data are forced) and leaves all 110 curves as two
hypotheses; the gain here is the 62 curves settled by descent (27 in this file, 35 in the step
`H1`). The reduction
oeis-a075788.R1 (thirteen of these values, Pillai's equation) has the three curves
`y^2 = X^3 + 6, 62, 66` as a step; here they are among the 27 settled in this file.
-/

namespace OMA.R_oeis_a074980_R2

open OMA.S_oeis_a074980

/-- Descent-settled curves `y^2 = X^3 - x`: `m^3 = n^2 + x` has no solution in natural numbers. -/
def H1 : Prop :=
  ∀ x ∈ ({6, 10, 14, 34, 42, 46, 58, 62, 66, 70, 78, 82, 86, 114, 134, 158, 162,
    166, 178, 194, 206, 210, 214, 226, 230, 234, 250, 258, 274, 302,
    306, 314, 338, 358, 378} : Finset ℕ), ∀ m n : ℕ, m ^ 3 ≠ n ^ 2 + x

/-- The remaining curves `y^2 = X^3 + x` have no integral point with `X >= 0`
(Gebel-Petho-Zimmer 1998). -/
def H2 : Prop :=
  ∀ x ∈ ({10, 42, 50, 78, 82, 102, 110, 122, 130, 134, 182, 202, 206, 226, 230, 238, 246, 254,
    258, 290, 310, 322, 326, 330, 354, 358, 374, 378} : Finset ℕ), ∀ m n : ℕ, m ^ 2 ≠ n ^ 3 + x

/-- The remaining curves `y^2 = X^3 - x` have no integral point (Gebel-Petho-Zimmer 1998). -/
def H3 : Prop :=
  ∀ x ∈ ({50, 90, 102, 110, 122, 130, 182, 202, 238, 246, 254, 266, 278, 290, 310, 322, 326, 330,
    354, 374} : Finset ℕ), ∀ m n : ℕ, m ^ 3 ≠ n ^ 2 + x

-- Descent machinery.

/-- Reduce a point of `y^2 = x^3 + k` modulo `n`. -/
theorem cast_curve (n : ℕ) {x y k : ℤ} (h : y ^ 2 = x ^ 3 + k) :
    (y : ZMod n) ^ 2 = (x : ZMod n) ^ 3 + (k : ZMod n) := by
  have := congrArg (Int.cast : ℤ → ZMod n) h
  push_cast at this
  exact this

theorem emod_of_cast {n : ℕ} {x : ℤ} {a : ZMod n} {b : ℤ} (h : (x : ZMod n) = a)
    (hb : a = (b : ZMod n)) : x % n = b % n :=
  (ZMod.intCast_eq_intCast_iff' x b n).mp (h.trans hb)

/-- No prime factor of `d` (listed in `l`) has Jacobi symbol `-1`. -/
theorem bad_of_list {A d : ℤ} (l : List ℕ) (hd : d = ((l.prod : ℕ) : ℤ)) (hl : ∀ p ∈ l, p.Prime)
    (hJ : ∀ p ∈ l, jacobiSym A p ≠ -1) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → jacobiSym A p ≠ -1 := by
  intro p hp hpd
  rw [hd, Int.natCast_dvd_natCast] at hpd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hpd
  rw [(Nat.prime_dvd_prime_iff_eq hp (hl q hq)).mp hpq]
  exact hJ q hq

/-- If `n` divides `u^2 - A v^2` and `(A / n) = -1`, then a prime `p` with `(A / p) = -1`
divides `v`. -/
theorem jacobi_lemma (u v A : ℤ) (n : ℕ) (hdiv : (n : ℤ) ∣ u ^ 2 - A * v ^ 2)
    (hJ : jacobiSym A n = -1) : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ v ∧ jacobiSym A p = -1 := by
  obtain ⟨q, hq, hqn, hqJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  refine ⟨q, hq, ?_, hqJ⟩
  have hqd : (q : ℤ) ∣ u ^ 2 - A * v ^ 2 :=
    (Int.natCast_dvd_natCast.mpr hqn).trans hdiv
  have := Fact.mk hq
  by_contra hv
  have hv' : (v : ZMod q) ≠ 0 := by
    intro h0
    exact hv ((ZMod.intCast_zmod_eq_zero_iff_dvd v q).mp h0)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hqJ
  have h0 : ((u ^ 2 - A * v ^ 2 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqd
  push_cast at h0
  refine ⟨(u : ZMod q) / v, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hv' hv')]
  linear_combination -h0

/-- The descent step: a certificate `(t, c, D, d)` with `c^3 - D d^2 = t^3 k`, `A = -tD`, and a
residue `s` of `x` modulo `L = 4|A|` for which `(A / F(s)) = -1` excludes every point of
`y^2 = x^3 + k` with `x = s (mod L)`. -/
theorem apply_cert {k t c D d A x y : ℤ} (h : y ^ 2 = x ^ 3 + k)
    (hc : c ^ 3 - D * d ^ 2 = t ^ 3 * k) (hA : -(t * D) = A)
    (L : ℕ) (hL : 4 * A.natAbs = L) (s : ℤ) (hx : x % L = s % L) (r : ℕ)
    (hr : ((t * s) ^ 2 - c * (t * s) + c ^ 2) % L = r) (hodd : r % 2 = 1)
    (hJ : jacobiSym A r = -1)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → jacobiSym A p ≠ -1) : False := by
  set F : ℤ := (t * x) ^ 2 - c * (t * x) + c ^ 2 with hF
  have hF0 : 0 ≤ F := by nlinarith [sq_nonneg (2 * (t * x) - c), sq_nonneg c]
  have hmod : x ≡ s [ZMOD L] := hx
  have hFm := (((hmod.mul_left t).pow 2).sub ((hmod.mul_left t).mul_left c)).add_right (c ^ 2)
  have hFL : F % L = r := by
    have : F % L = ((t * s) ^ 2 - c * (t * s) + c ^ 2) % L := hFm
    rw [this, hr]
  have h2L : (2 : ℤ) ∣ L := ⟨2 * A.natAbs, by rw [← hL]; push_cast; ring⟩
  have hF2 : F % 2 = 1 := by
    rw [← Int.emod_emod_of_dvd F h2L, hFL]; exact_mod_cast hodd
  have hFt : ((F.toNat : ℕ) : ℤ) = F := Int.toNat_of_nonneg hF0
  have hodd' : Odd F.toNat := Nat.odd_iff.mpr (by omega)
  have hJF : jacobiSym A F.toNat = -1 := by
    rw [jacobiSym.mod_right A hodd', hL]
    have : F.toNat % L = r := by
      have h' : ((F.toNat % L : ℕ) : ℤ) = r := by push_cast; rw [hFt]; exact hFL
      exact_mod_cast h'
    rw [this]; exact hJ
  have hdiv : ((F.toNat : ℕ) : ℤ) ∣ (t ^ 2 * y) ^ 2 - A * d ^ 2 := by
    rw [hFt]
    refine ⟨t * (t * x + c), ?_⟩
    rw [hF]
    linear_combination (t ^ 4) * h - t * hc + d ^ 2 * hA
  obtain ⟨p, hp, hpd, hpJ⟩ := jacobi_lemma (t ^ 2 * y) d A F.toNat hdiv hJF
  exact hbad p hp hpd hpJ

-- The 27 curves `y^2 = X^3 + x` settled here (certificates found by computer search).

theorem curve_p6 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 6) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((6 : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 2) (D := 2) (d := 1) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_p14 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 14) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((14 : ℤ) : ZMod 8) → X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((14 : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))
  · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))
  · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_p34 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 34) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((34 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -4) (D := -2) (d := 7) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p46 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 46) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((46 : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 4) (D := 2) (d := 3) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p58 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 58) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((58 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -10) (D := -2) (d := 23) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 3 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [23] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p62 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 62) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((62 : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 4) (D := 2) (d := 1) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_p66 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 66) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((66 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 4) (D := -2) (d := 1) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_p70 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 70) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((70 : ℤ) : ZMod 8) → X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((70 : ℤ) : ZMod 9) → X = 0 ∨ X = 3 ∨ X = 6 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 3 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))
  · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 3 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))
  · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := -6) (d := 1) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 3 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_p86 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 86) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((86 : ℤ) : ZMod 8) → X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((86 : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p90 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 90) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((90 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := 9) (D := 1) (d := 3) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p114 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 114) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((114 : ℤ) : ZMod 8) → X = 7 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((114 : ℤ) : ZMod 9) → X = 1 ∨ X = 4 ∨ X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 1) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -51) (D := -3) (d := 211) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [211] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 4) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -51) (D := -3) (d := 211) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [211] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 7) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -51) (D := -3) (d := 211) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [211] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p158 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 158) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((158 : ℤ) : ZMod 8) → X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((158 : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 2) (D := -6) (d := 5) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p162 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 162) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((162 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 4) (D := -2) (d := 7) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p166 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 166) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((166 : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := -17) (D := -1) (d := 79) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 3 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [79] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p194 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 194) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((194 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -12) (D := -2) (d := 31) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [31] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p210 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 210) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((210 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := -1) (D := -1) (d := 41) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 3 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [41] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p214 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 214) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((214 : ℤ) : ZMod 8) → X = 3 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + ((214 : ℤ) : ZMod 3) → X = 0 ∨ X = 2 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 0) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 6) (c := -1) (D := -1) (d := 215) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 43] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h3 := emod_of_cast (b := 2) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 6) (c := -1) (D := -1) (d := 215) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 43] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_p234 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 234) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((234 : ℤ) : ZMod 8) → X = 7 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + ((234 : ℤ) : ZMod 3) → X = 0 ∨ X = 1 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 0) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 29) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [29] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h3 := emod_of_cast (b := 1) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 29) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [29] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p250 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 250) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((250 : ℤ) : ZMod 8) → X = 7 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + ((250 : ℤ) : ZMod 3) → X = 0 ∨ X = 2 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 0) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 25) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h3 := emod_of_cast (b := 2) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 25) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_p266 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 266) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((266 : ℤ) : ZMod 8) → X = 7 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((266 : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -59) (D := -3) (d := 263) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [263] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -59) (D := -3) (d := 263) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [263] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -59) (D := -3) (d := 263) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [263] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p278 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 278) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((278 : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 10) (D := 2) (d := 19) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [19] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p302 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 302) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((302 : ℤ) : ZMod 8) → X = 3 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + ((302 : ℤ) : ZMod 3) → X = 1 ∨ X = 2 := by decide
  have k5 : ∀ X Y : ZMod 5, Y ^ 2 = X ^ 3 + ((302 : ℤ) : ZMod 5) → X = 2 ∨ X = 3 ∨ X = 4 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 1) e3 (by norm_num)
    norm_num at h3
    rcases k5 _ _ (cast_curve 5 h) with e5 | e5 | e5
    · have h5 := emod_of_cast (b := 2) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 3) (c := -16) (D := -10) (d := 35) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 67 (by push_cast; omega) 73 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [5, 7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
    · have h5 := emod_of_cast (b := 3) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 2) (c := 21) (D := 5) (d := 37) (A := -10) (by norm_num) (by norm_num)
        40 (by norm_num) 3 (by push_cast; omega) 31 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [37] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h5 := emod_of_cast (b := 4) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 3) (c := -16) (D := -10) (d := 35) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 19 (by push_cast; omega) 97 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [5, 7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h3 := emod_of_cast (b := 2) e3 (by norm_num)
    norm_num at h3
    rcases k5 _ _ (cast_curve 5 h) with e5 | e5 | e5
    · have h5 := emod_of_cast (b := 2) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 3) (c := -16) (D := -10) (d := 35) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 107 (by push_cast; omega) 73 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [5, 7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
    · have h5 := emod_of_cast (b := 3) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 2) (c := 21) (D := 5) (d := 37) (A := -10) (by norm_num) (by norm_num)
        40 (by norm_num) 3 (by push_cast; omega) 31 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [37] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h5 := emod_of_cast (b := 4) e5 (by norm_num)
      norm_num at h5
      exact apply_cert h (t := 3) (c := -16) (D := -10) (d := 35) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 59 (by push_cast; omega) 97 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [5, 7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_p306 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 306) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((306 : ℤ) : ZMod 8) → X = 7 := by decide
  have k5 : ∀ X Y : ZMod 5, Y ^ 2 = X ^ 3 + ((306 : ℤ) : ZMod 5) → X = 0 ∨ X = 2 ∨ X = 4 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k5 _ _ (cast_curve 5 h) with e5 | e5 | e5
  · have h5 := emod_of_cast (b := 0) e5 (by norm_num)
    norm_num at h5
    exact apply_cert h (t := 5) (c := -42) (D := -2) (d := 237) (A := 10) (by norm_num) (by norm_num)
      40 (by norm_num) 15 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [3, 79] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h5 := emod_of_cast (b := 2) e5 (by norm_num)
    norm_num at h5
    exact apply_cert h (t := 5) (c := -42) (D := -2) (d := 237) (A := 10) (by norm_num) (by norm_num)
      40 (by norm_num) 7 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [3, 79] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h5 := emod_of_cast (b := 4) e5 (by norm_num)
    norm_num at h5
    exact apply_cert h (t := 5) (c := -42) (D := -2) (d := 237) (A := 10) (by norm_num) (by norm_num)
      40 (by norm_num) 39 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [3, 79] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_p314 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 314) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((314 : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 6) (D := -2) (d := 7) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 3 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p178 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 178) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((178 : ℤ) : ZMod 8) → X = 7 := by decide
  have k7 : ∀ X Y : ZMod 7, Y ^ 2 = X ^ 3 + ((178 : ℤ) : ZMod 7) → X = 1 ∨ X = 2 ∨ X = 3 ∨ X = 4 ∨ X = 5 ∨ X = 6 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((178 : ℤ) : ZMod 9) → X = 0 ∨ X = 3 ∨ X = 6 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k7 _ _ (cast_curve 7 h) with e7 | e7 | e7 | e7 | e7 | e7
  · have h7 := emod_of_cast (b := 1) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 15 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 15 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 15 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 2) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 135 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 135 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 135 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 3) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 87 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 87 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 87 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 4) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 39 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 39 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 39 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 5) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 159 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 159 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 159 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 6) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 111 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 111 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := -38) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 111 (by push_cast; omega) 163 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p274 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 274) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((274 : ℤ) : ZMod 8) → X = 7 := by decide
  have k5 : ∀ X Y : ZMod 5, Y ^ 2 = X ^ 3 + ((274 : ℤ) : ZMod 5) → X = 0 ∨ X = 1 ∨ X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((274 : ℤ) : ZMod 9) → X = 0 ∨ X = 3 ∨ X = 6 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k5 _ _ (cast_curve 5 h) with e5 | e5 | e5
  · have h5 := emod_of_cast (b := 0) e5 (by norm_num)
    norm_num at h5
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 15 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 15 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 15 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h5 := emod_of_cast (b := 1) e5 (by norm_num)
    norm_num at h5
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 111 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 111 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 111 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h5 := emod_of_cast (b := 3) e5 (by norm_num)
    norm_num at h5
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 63 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 63 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 10) (c := -203) (D := -3) (d := 1697) (A := 30) (by norm_num) (by norm_num)
        120 (by norm_num) 63 (by push_cast; omega) 79 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [1697] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_p338 (x y : ℤ) (h : y ^ 2 = x ^ 3 + 338) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + ((338 : ℤ) : ZMod 8) → X = 7 := by decide
  have k7 : ∀ X Y : ZMod 7, Y ^ 2 = X ^ 3 + ((338 : ℤ) : ZMod 7) → X = 0 ∨ X = 3 ∨ X = 5 ∨ X = 6 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + ((338 : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k7 _ _ (cast_curve 7 h) with e7 | e7 | e7 | e7
  · have h7 := emod_of_cast (b := 0) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 119 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 119 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 119 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 3) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 143 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 143 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 143 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 5) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 47 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 47 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 47 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 6) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 167 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 167 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 2) (D := -6) (d := 139) (A := 42) (by norm_num) (by norm_num)
        168 (by norm_num) 167 (by push_cast; omega) 67 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [139] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

-- Dispatch of the listed values.

theorem listed_facts : ∀ x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ), x % 4 = 2 ∧ 1 ≤ x ∧ x ≤ 378 := by
  decide +kernel

theorem plus_split : ∀ x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ),
    x ∈ ({6, 14, 34, 46, 58, 62, 66, 70, 86, 90, 114, 158, 162, 166, 178, 194,
    210, 214, 234, 250, 266, 274, 278, 302, 306, 314, 338} : Finset ℕ) ∨
    x ∈ ({10, 42, 50, 78, 82, 102, 110, 122, 130, 134, 182, 202, 206, 226, 230,
    238, 246, 254, 258, 290, 310, 322, 326, 330, 354, 358, 374, 378} : Finset ℕ) := by
  decide +kernel

theorem minus_split : ∀ x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ),
    x ∈ ({6, 10, 14, 34, 42, 46, 58, 62, 66, 70, 78, 82, 86, 114, 134, 158, 162,
    166, 178, 194, 206, 210, 214, 226, 230, 234, 250, 258, 274, 302,
    306, 314, 338, 358, 378} : Finset ℕ) ∨
    x ∈ ({50, 90, 102, 110, 122, 130, 182, 202, 238, 246, 254, 266, 278, 290,
    310, 322, 326, 330, 354, 374} : Finset ℕ) := by
  decide +kernel

theorem plus_desc : ∀ x ∈ ({6, 14, 34, 46, 58, 62, 66, 70, 86, 90, 114, 158, 162, 166, 178, 194,
    210, 214, 234, 250, 266, 274, 278, 302, 306, 314, 338} : Finset ℕ),
    ∀ X Y : ℤ, Y ^ 2 = X ^ 3 + (x : ℤ) → False := by
  intro x hx X Y h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact curve_p6 X Y (by exact_mod_cast h)
  · exact curve_p14 X Y (by exact_mod_cast h)
  · exact curve_p34 X Y (by exact_mod_cast h)
  · exact curve_p46 X Y (by exact_mod_cast h)
  · exact curve_p58 X Y (by exact_mod_cast h)
  · exact curve_p62 X Y (by exact_mod_cast h)
  · exact curve_p66 X Y (by exact_mod_cast h)
  · exact curve_p70 X Y (by exact_mod_cast h)
  · exact curve_p86 X Y (by exact_mod_cast h)
  · exact curve_p90 X Y (by exact_mod_cast h)
  · exact curve_p114 X Y (by exact_mod_cast h)
  · exact curve_p158 X Y (by exact_mod_cast h)
  · exact curve_p162 X Y (by exact_mod_cast h)
  · exact curve_p166 X Y (by exact_mod_cast h)
  · exact curve_p178 X Y (by exact_mod_cast h)
  · exact curve_p194 X Y (by exact_mod_cast h)
  · exact curve_p210 X Y (by exact_mod_cast h)
  · exact curve_p214 X Y (by exact_mod_cast h)
  · exact curve_p234 X Y (by exact_mod_cast h)
  · exact curve_p250 X Y (by exact_mod_cast h)
  · exact curve_p266 X Y (by exact_mod_cast h)
  · exact curve_p274 X Y (by exact_mod_cast h)
  · exact curve_p278 X Y (by exact_mod_cast h)
  · exact curve_p302 X Y (by exact_mod_cast h)
  · exact curve_p306 X Y (by exact_mod_cast h)
  · exact curve_p314 X Y (by exact_mod_cast h)
  · exact curve_p338 X Y (by exact_mod_cast h)

-- The elementary cases.

theorem sq_sq {x m n : ℕ} (hx : x % 4 = 2) (h : m ^ 2 = n ^ 2 + x) : False := by
  have key : ∀ a b : ZMod 4, a ^ 2 ≠ b ^ 2 + 2 := by decide
  have hx' : (x : ZMod 4) = 2 := by
    rw [← ZMod.natCast_mod, hx]; rfl
  apply key (m : ZMod 4) (n : ZMod 4)
  rw [← hx']
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 4) h

theorem cube_cube : ∀ x ∈ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ),
    ∀ m n : ℕ, m ^ 3 ≠ n ^ 3 + x := by
  intro x hx m n h
  obtain ⟨_, h1x, hx3⟩ := listed_facts x hx
  have hnm : n + 1 ≤ m := by
    by_contra hc
    have : m ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hcube : (n + 1) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hnm 3
  have hn : n ≤ 10 := by nlinarith
  have hm : m ≤ 11 := by
    by_contra hc
    have : 12 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : n ^ 3 ≤ 10 ^ 3 := Nat.pow_le_pow_left hn 3
    omega
  have key : ∀ m ≤ 11, ∀ n ≤ 10, m ^ 3 - n ^ 3 ∉ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ) := by
    decide +kernel
  apply key m hm n hn
  rw [h, Nat.add_sub_cancel_left]
  exact hx

/-- The unlisted `x = 2 (mod 4)` below `379`. -/
theorem unlisted_two : ∀ x < 379, x % 4 = 2 → x ∉ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ) →
    x ∈ ({2, 18, 22, 26, 30, 38, 54, 74, 94, 98, 106, 118, 126, 138, 142, 146,
    150, 154, 170, 174, 186, 190, 198, 218, 222, 242, 262, 270, 282,
    286, 294, 298, 318, 334, 342, 346, 350, 362, 366, 370} : Finset ℕ) := by
  decide +kernel

theorem rep_of_eq {x m n p q : ℕ} (hp : p = 2 ∨ p = 3) (hq : q = 2 ∨ q = 3)
    (h : m ^ p = n ^ q + x) : Rep x :=
  ⟨m, n, p, q, hp, hq, by
    have h' : ((m ^ p : ℕ) : ℤ) = ((n ^ q + x : ℕ) : ℤ) := by rw [h]
    push_cast at h'
    linarith⟩

theorem rep_of_unlisted (x : ℕ) (h1x : 1 ≤ x) (hx3 : x ≤ 378)
    (hL : x ∉ ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
    114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206, 210,
    214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278, 290,
    302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} : Finset ℕ)) : Rep x := by
  rcases Nat.even_or_odd x with ⟨j, hj⟩ | ⟨j, hj⟩
  · rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨u, rfl⟩ : ∃ u, i = u + 1 := ⟨i - 1, by omega⟩
      exact rep_of_eq (m := u + 2) (n := u) (Or.inl rfl) (Or.inl rfl) (by rw [hj, hi]; ring)
    · have hW := unlisted_two x (by omega) (by omega) hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hW
      rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact rep_of_eq (m := 3) (n := 5) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 3) (n := 3) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 3) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 3) (n := 1) (Or.inr rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 83) (n := 19) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 37) (n := 11) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 9) (n := 3) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 99) (n := 985) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 11) (n := 3) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 5) (n := 3) (Or.inr rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 11) (n := 35) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 15) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 15) (n := 57) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 173) (n := 31) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 13) (n := 3) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 195) (n := 2723) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 175) (n := 2315) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 111) (n := 23) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 59) (n := 453) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 13) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 23) (n := 7) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 39) (n := 11) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 15) (n := 3) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 5) (Or.inr rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 11) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 11) (n := 33) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 9) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 39) (n := 243) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 25) (n := 7) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 23) (n := 109) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 7) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 19) (n := 81) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 5) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 3) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 7) (n := 1) (Or.inr rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 61) (n := 15) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 41) (n := 11) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 27) (n := 139) (Or.inr rfl) (Or.inl rfl) (by norm_num)
      · exact rep_of_eq (m := 85) (n := 19) (Or.inl rfl) (Or.inr rfl) (by norm_num)
      · exact rep_of_eq (m := 11) (n := 31) (Or.inr rfl) (Or.inl rfl) (by norm_num)
  · exact rep_of_eq (m := j + 1) (n := j) (Or.inl rfl) (Or.inl rfl) (by rw [hj]; ring)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a074980.main := by
  intro h1 h2 h3
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨h1x, hx3, hnot⟩
    by_contra hL
    exact hnot (rep_of_unlisted x h1x hx3 hL)
  · intro hL
    obtain ⟨h4, h1x, hx3⟩ := listed_facts x hL
    refine ⟨h1x, hx3, ?_⟩
    rintro ⟨m, n, p, q, hp, hq, h⟩
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact sq_sq h4 (by exact_mod_cast (by linarith : (m : ℤ) ^ 2 = (n : ℤ) ^ 2 + x))
    · rcases plus_split x hL with hP | hS
      · exact plus_desc x hP n m (by linarith)
      · exact h2 x hS m n (by exact_mod_cast (by linarith : (m : ℤ) ^ 2 = (n : ℤ) ^ 3 + x))
    · rcases minus_split x hL with hP | hS
      · exact h1 x hP m n (by exact_mod_cast (by linarith : (m : ℤ) ^ 3 = (n : ℤ) ^ 2 + x))
      · exact h3 x hS m n (by exact_mod_cast (by linarith : (m : ℤ) ^ 3 = (n : ℤ) ^ 2 + x))
    · exact cube_cube x hL m n (by exact_mod_cast (by linarith : (m : ℤ) ^ 3 = (n : ℤ) ^ 3 + x))

end OMA.R_oeis_a074980_R2
