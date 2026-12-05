import OMAStatements.S_oeis_a396911

/-!
# The quadratic bound on Vogel's nearest-neighbour walk

This formalizes the proof of Irvine's bound for [OEIS A396911](https://oeis.org/A396911).
The mathematical source is https://github.com/kolinhuang0427/open-math-results/tree/main/targets/oeis-A396911.
The finite prefix uses outward-rounded integer intervals. The tail follows the
successive Fibonacci offsets and allows either tie-breaking choice at a transition.
-/

/-!
# The Fibonacci approximation gap for the golden angle

The argument is the integer-basis calculation in Lemma 1 of the published
proof of Sean A. Irvine's bound for OEIS A396911.
-/

open scoped goldenRatio

namespace OMA.A396911

private abbrev fibZ (n : ℕ) : ℤ := Nat.fib n

private theorem fibZ_add_two (n : ℕ) : fibZ (n + 2) = fibZ n + fibZ (n + 1) := by
  exact_mod_cast (Nat.fib_add_two (n := n))

/-- The errors of successive Fibonacci approximants are consecutive powers
of the conjugate of the golden ratio. -/
theorem fibonacci_angle_error (n : ℕ) :
    (Nat.fib (n + 2) : ℝ) * (2 - φ) - Nat.fib n = ψ ^ (n + 2) := by
  have hangle : 2 - φ = ψ ^ 2 := by
    linarith [Real.goldenConj_sq, Real.goldenRatio_add_goldenConj]
  calc
    _ = ((Nat.fib (n + 1) : ℝ) - φ * Nat.fib n) * ψ ^ 2 := by
      rw [hangle, Nat.fib_add_two, Nat.cast_add]
      linear_combination (Nat.fib n : ℝ) * Real.goldenConj_sq +
        (Nat.fib n : ℝ) * ψ * Real.goldenConj_mul_goldenRatio
    _ = ψ ^ (n + 2) := by rw [Real.fib_succ_sub_goldenRatio_mul_fib, pow_add]

private theorem fib_basis_det (n : ℕ) :
    fibZ (n + 3) * fibZ n - fibZ (n + 2) * fibZ (n + 1) = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change fibZ (n + 4) * fibZ (n + 1) - fibZ (n + 3) * fibZ (n + 2) =
      (-1 : ℤ) ^ ((n + 1) + 1)
    rw [pow_succ, ← ih, fibZ_add_two (n + 2), fibZ_add_two n]
    ring

/-- The two consecutive approximants form an integral basis of pairs
of denominators and numerators. -/
private theorem coordinates (n : ℕ) (d q : ℤ) :
    ∃ a b : ℤ, d = a * fibZ (n + 3) + b * fibZ (n + 2) ∧
      q = a * fibZ (n + 1) + b * fibZ n := by
  let det := fibZ (n + 3) * fibZ n - fibZ (n + 2) * fibZ (n + 1)
  have hdet : det * det = 1 := by
    dsimp only [det]
    rw [fib_basis_det, ← mul_pow]
    norm_num
  let a := det * (d * fibZ n - q * fibZ (n + 2))
  let b := det * (q * fibZ (n + 3) - d * fibZ (n + 1))
  refine ⟨a, b, ?_, ?_⟩
  · calc
      d = d * (det * det) := by rw [hdet, mul_one]
      _ = a * fibZ (n + 3) + b * fibZ (n + 2) := by dsimp only [a, b, det]; ring
  · calc
      q = q * (det * det) := by rw [hdet, mul_one]
      _ = a * fibZ (n + 1) + b * fibZ n := by dsimp only [a, b, det]; ring

private theorem coefficient_gap {a b u v d : ℤ}
    (hv : 0 < v) (hvu : v ≤ u) (hd : 0 < d) (hduv : d < u + v)
    (hdu : d ≠ u) (hdv : d ≠ v) (h : d = a * u + b * v) :
    φ ^ 2 ≤ |(a : ℝ) - (b : ℝ) * φ| := by
  have hu : 0 < u := hv.trans_le hvu
  have hφ := Real.goldenRatio_pos
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, zero_add] at h
    have hb : 1 ≤ b := by
      by_contra! hneg
      have hnonpos : b ≤ 0 := by omega
      have hm := mul_nonpos_of_nonpos_of_nonneg hnonpos hv.le
      omega
    have htwo : 2 ≤ b := by
      by_contra! hlt
      have heq : b = 1 := by omega
      subst b
      exact hdv (by simpa using h)
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast htwo
    have hbφ := mul_le_mul_of_nonneg_right hbR hφ.le
    refine le_trans ?_ (neg_le_abs _)
    simp only [Int.cast_zero, zero_sub, neg_neg]
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul, add_zero] at h
    have hamin : 1 ≤ a := by
      by_contra! hneg
      have hnonpos : a ≤ 0 := by omega
      have hm := mul_nonpos_of_nonpos_of_nonneg hnonpos hu.le
      omega
    have hatwo : 2 ≤ a := by
      by_contra! hlt
      have heq : a = 1 := by omega
      subst a
      exact hdu (by simpa using h)
    have hm := mul_le_mul_of_nonneg_right hatwo hu.le
    omega
  have hop : (a ≤ -1 ∧ 1 ≤ b) ∨ (1 ≤ a ∧ b ≤ -1) := by
    by_cases hapos : 1 ≤ a <;> by_cases hbpos : 1 ≤ b
    · have hu' := mul_le_mul_of_nonneg_right hapos hu.le
      have hv' := mul_le_mul_of_nonneg_right hbpos hv.le
      omega
    · exact Or.inr ⟨hapos, by omega⟩
    · exact Or.inl ⟨by omega, hbpos⟩
    · have hanonpos : a ≤ 0 := by omega
      have hbnonpos : b ≤ 0 := by omega
      have hu' := mul_nonpos_of_nonpos_of_nonneg hanonpos hu.le
      have hv' := mul_nonpos_of_nonpos_of_nonneg hbnonpos hv.le
      omega
  obtain ⟨ha', hb'⟩ | ⟨ha', hb'⟩ := hop
  · have haR : (a : ℝ) ≤ -1 := by exact_mod_cast ha'
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb'
    have hbφ := mul_le_mul_of_nonneg_right hbR hφ.le
    refine le_trans ?_ (neg_le_abs _)
    nlinarith [Real.goldenRatio_sq]
  · have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha'
    have hbR : (b : ℝ) ≤ -1 := by exact_mod_cast hb'
    have hbφ := mul_le_mul_of_nonneg_right hbR hφ.le
    refine le_trans ?_ (le_abs_self _)
    nlinarith [Real.goldenRatio_sq]

/-- Below the next Fibonacci denominator, every other positive integer
has approximation error at least the previous power of `|ψ|`, for every
choice of integer numerator. Here the larger exceptional denominator is
`F_(n+3)` and the smaller one is `F_(n+2)`. -/
theorem fibonacci_angle_gap (n : ℕ) (d q : ℤ)
    (hd : 0 < d) (hnext : d < fibZ (n + 4))
    (hlarge : d ≠ fibZ (n + 3)) (hsmall : d ≠ fibZ (n + 2)) :
    |ψ| ^ (n + 1) ≤ |(d : ℝ) * (2 - φ) - q| := by
  obtain ⟨a, b, hab, hq⟩ := coordinates n d q
  have hv : 0 < fibZ (n + 2) := by
    exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < n + 2))
  have hvu : fibZ (n + 2) ≤ fibZ (n + 3) := by
    exact_mod_cast (Nat.fib_le_fib_succ (n := n + 2))
  have hbound : d < fibZ (n + 3) + fibZ (n + 2) := by
    rw [fibZ_add_two (n + 2), add_comm] at hnext
    exact hnext
  have hgap := coefficient_gap hv hvu hd hbound hlarge hsmall hab
  have habR : (d : ℝ) = (a : ℝ) * Nat.fib (n + 3) + (b : ℝ) * Nat.fib (n + 2) := by
    exact_mod_cast hab
  have hqR : (q : ℝ) = (a : ℝ) * Nat.fib (n + 1) + (b : ℝ) * Nat.fib n := by
    exact_mod_cast hq
  have herror : (d : ℝ) * (2 - φ) - q = ψ ^ (n + 3) * ((a : ℝ) - (b : ℝ) * φ) := by
    calc
      _ = (a : ℝ) * ((Nat.fib (n + 3) : ℝ) * (2 - φ) - Nat.fib (n + 1)) +
          (b : ℝ) * ((Nat.fib (n + 2) : ℝ) * (2 - φ) - Nat.fib n) := by
        rw [habR, hqR]
        ring
      _ = (a : ℝ) * ψ ^ (n + 3) + (b : ℝ) * ψ ^ (n + 2) := by
        rw [fibonacci_angle_error (n + 1), fibonacci_angle_error n]
      _ = _ := by
        rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
        linear_combination (b : ℝ) * ψ ^ (n + 2) * Real.goldenConj_mul_goldenRatio
  have hunit : |ψ| * φ = 1 := by
    rw [← abs_of_pos Real.goldenRatio_pos, ← abs_mul, Real.goldenConj_mul_goldenRatio]
    norm_num
  have hunitSq : |ψ| ^ 2 * φ ^ 2 = 1 := by rw [← mul_pow, hunit, one_pow]
  rw [herror, abs_mul, abs_pow]
  calc
    |ψ| ^ (n + 1) = |ψ| ^ (n + 1) * (|ψ| ^ 2 * φ ^ 2) := by rw [hunitSq, mul_one]
    _ = |ψ| ^ (n + 3) * φ ^ 2 := by rw [show n + 3 = (n + 1) + 2 by omega, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)

private theorem abs_sin_pi_of_integer_error (x : ℝ) (q : ℤ)
    (h : |x - q| ≤ 1 / 2) :
    |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x - q|) := by
  have hx : Real.pi * x = Real.pi * (x - q) + (q : ℝ) * Real.pi := by ring
  have herr : |Real.pi * (x - q)| = Real.pi * |x - q| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hπ : |Real.pi * (x - q)| ≤ Real.pi := by
    rw [herr]
    exact mul_le_of_le_one_right Real.pi_pos.le (h.trans (by norm_num))
  rw [hx, Real.sin_add_int_mul_pi, abs_mul, abs_zpow]
  norm_num
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hπ, herr]

/-- The sine of a Fibonacci angle after reducing it about the exact
integer approximant. -/
theorem fibonacci_angle_sin (n : ℕ) :
    |Real.sin (Real.pi * ((Nat.fib (n + 2) : ℝ) * (2 - φ)))| =
      Real.sin (Real.pi * |ψ| ^ (n + 2)) := by
  have hφ : (3 / 2 : ℝ) < φ := by
    have hs : (2 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    unfold Real.goldenRatio
    linarith
  have hsq : |ψ| ^ 2 < 1 / 2 := by
    rw [sq_abs, Real.goldenConj_sq]
    linarith [Real.goldenRatio_add_goldenConj]
  have hunit : |ψ| ≤ 1 := by
    rw [abs_of_neg Real.goldenConj_neg]
    linarith [Real.neg_one_lt_goldenConj]
  have hpow : |ψ| ^ (n + 2) ≤ 1 / 2 := by
    rw [pow_add]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hunit)).trans hsq.le
  let x : ℝ := (Nat.fib (n + 2) : ℝ) * (2 - φ)
  let q : ℤ := Nat.fib n
  have herror : |x - q| = |ψ| ^ (n + 2) := by
    dsimp [x, q]
    rw [Int.cast_natCast, fibonacci_angle_error, abs_pow]
  change |Real.sin (Real.pi * x)| = _
  rw [abs_sin_pi_of_integer_error x q (herror.trans_le hpow), herror]

/-- Sine form of the separation bound, with the angle reduced about the
nearest integer before using monotonicity on `[0, π/2]`. -/
theorem fibonacci_angle_sin_gap (n : ℕ) (d : ℤ)
    (hd : 0 < d) (hnext : d < fibZ (n + 4))
    (hlarge : d ≠ fibZ (n + 3)) (hsmall : d ≠ fibZ (n + 2)) :
    Real.sin (Real.pi * |ψ| ^ (n + 1)) ≤ |Real.sin (Real.pi * ((d : ℝ) * (2 - φ)))| := by
  let x : ℝ := (d : ℝ) * (2 - φ)
  let q := round x
  have hq : |x - q| ≤ 1 / 2 := abs_sub_round x
  have hgap : |ψ| ^ (n + 1) ≤ |x - q| := fibonacci_angle_gap n d q hd hnext hlarge hsmall
  change _ ≤ |Real.sin (Real.pi * x)|
  rw [abs_sin_pi_of_integer_error x q hq]
  have hin (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
      Real.pi * t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨le_trans (by linarith [Real.pi_pos]) (mul_nonneg Real.pi_pos.le ht0),
      by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left ht Real.pi_pos.le⟩
  exact Real.monotoneOn_sin (hin _ (by positivity) (hgap.trans hq))
    (hin _ (abs_nonneg _) hq) (mul_le_mul_of_nonneg_left hgap Real.pi_pos.le)

end OMA.A396911

/-!
# Finite phase-screen tables for A396911

This checks only the integer computation for the phase-filter tables.
The comparison between this fixed-point phase bound and real distances
is separate.
-/

namespace OMA.A396911

open scoped goldenRatio

private def scale : ℕ := 100000000000000
private def angleNumerator : ℕ := 38196601125010

private def phaseLower (d : ℕ) : ℕ :=
  let r := (d * angleNumerator) % scale
  min r (scale - r) - d

private def closeOffsets (b : ℕ) : List ℕ :=
  (List.range' 1 (8 * b + 4)).filter fun d => phaseLower d * b < scale

private theorem angle_interval :
    (angleNumerator : ℝ) / scale ≤ 2 - φ ∧
      2 - φ ≤ ((angleNumerator : ℝ) + 1) / scale := by
  have hlo : (223606797749978 / 100000000000000 : ℝ) ≤ √5 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hhi : √5 ≤ (223606797749980 / 100000000000000 : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  unfold Real.goldenRatio
  constructor <;> norm_num [angleNumerator, scale] <;> linarith

private theorem residue_gap (d : ℕ) (q : ℤ) :
    let r := (d * angleNumerator) % scale
    ((min r (scale - r) : ℕ) : ℝ) ≤ |((d * angleNumerator : ℕ) : ℝ) - (q : ℝ) * scale| := by
  let a := d * angleNumerator
  let m := a / scale
  let r := a % scale
  have htotal : (a : ℝ) = (r : ℝ) + (scale : ℝ) * m := by
    exact_mod_cast (Nat.mod_add_div a scale).symm
  have hscale : 0 ≤ (scale : ℝ) := by positivity
  have hr : r ≤ scale := (Nat.mod_lt _ (by decide : 0 < scale)).le
  change ((min r (scale - r) : ℕ) : ℝ) ≤ |(a : ℝ) - (q : ℝ) * scale|
  by_cases hq : q ≤ (m : ℤ)
  · have hqR : (q : ℝ) ≤ m := by exact_mod_cast hq
    have hprod := mul_le_mul_of_nonneg_left hqR hscale
    have hmin : ((min r (scale - r) : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast min_le_left r (scale - r)
    exact hmin.trans ((show (r : ℝ) ≤ (a : ℝ) - (q : ℝ) * scale by linarith).trans (le_abs_self _))
  · have hm : (m : ℤ) + 1 ≤ q := by omega
    have hmR : (m : ℝ) + 1 ≤ q := by exact_mod_cast hm
    have hprod := mul_le_mul_of_nonneg_left hmR hscale
    have hmin : ((min r (scale - r) : ℕ) : ℝ) ≤ ((scale - r : ℕ) : ℝ) := by
      exact_mod_cast min_le_right r (scale - r)
    rw [Nat.cast_sub hr] at hmin
    exact hmin.trans ((show (scale : ℝ) - r ≤ -((a : ℝ) - (q : ℝ) * scale) by linarith).trans
      (neg_le_abs _))

/-- The fixed-point filter gives a lower bound on the real angular
error for any proposed integer numerator. -/
theorem phase_lower_correct (d : ℕ) (q : ℤ) :
    (phaseLower d : ℝ) / scale ≤ |(d : ℝ) * (2 - φ) - q| := by
  let r := (d * angleNumerator) % scale
  let a : ℝ := ((d * angleNumerator : ℕ) : ℝ) - (q : ℝ) * scale
  let b : ℝ := ((d : ℝ) * (2 - φ) - q) * scale
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have ha : ((min r (scale - r) : ℕ) : ℝ) ≤ |a| := residue_gap d q
  obtain ⟨hlo, hhi⟩ := angle_interval
  have hlow := mul_nonneg (show 0 ≤ (d : ℝ) by positivity) (sub_nonneg.mpr ((div_le_iff₀ hs).mp hlo))
  have hhigh := mul_nonneg (show 0 ≤ (d : ℝ) by positivity) (sub_nonneg.mpr ((le_div_iff₀ hs).mp hhi))
  have herr : |a - b| ≤ (d : ℝ) := by
    dsimp [a, b]
    rw [Nat.cast_mul, abs_le]
    constructor <;> nlinarith
  have hab : |a| ≤ |b| + d := by
    have ht := abs_add_le b (a - b)
    rw [show b + (a - b) = a by ring] at ht
    exact ht.trans (add_le_add_right herr |b|)
  apply (div_le_iff₀ hs).mpr
  rw [← abs_of_pos hs, ← abs_mul]
  change (phaseLower d : ℝ) ≤ |b|
  change ((min r (scale - r) - d : ℕ) : ℝ) ≤ |b|
  by_cases hd : d ≤ min r (scale - r)
  · rw [Nat.cast_sub hd]
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hd), Nat.cast_zero]
    exact abs_nonneg _

private def cachedOffsets (b : ℕ) : List ℕ :=
  if b = 32 then [21, 34, 55, 68, 76, 89, 110, 123, 144, 165, 178, 199, 212, 233, 254]
  else if b = 64 then [34, 55, 89, 144, 178, 199, 233, 267, 288, 322, 343, 377, 411, 432, 466]
  else if b = 128 then [89, 144, 233, 288, 322, 377, 466, 521, 610, 665, 699, 754, 843, 898, 932, 987]
  else if b = 256 then [144, 233, 377, 466, 610, 754, 843, 987, 1131, 1220, 1364, 1453, 1597, 1741, 1830, 1974]
  else if b = 512 then [233, 377, 610, 987, 1220, 1364, 1597, 1974, 2207, 2584, 2817, 2961, 3194, 3571, 3804, 3948]
  else closeOffsets b

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem phase_screen_tables :
    cachedOffsets 32 = closeOffsets 32 ∧ cachedOffsets 64 = closeOffsets 64 ∧
      cachedOffsets 128 = closeOffsets 128 ∧ cachedOffsets 256 = closeOffsets 256 ∧
      cachedOffsets 512 = closeOffsets 512 := by
  decide +kernel

private theorem cachedOffsets_eq (b : ℕ) : cachedOffsets b = closeOffsets b := by
  classical
  by_cases h32 : b = 32
  · subst b; exact phase_screen_tables.1
  by_cases h64 : b = 64
  · subst b; exact phase_screen_tables.2.1
  by_cases h128 : b = 128
  · subst b; exact phase_screen_tables.2.2.1
  by_cases h256 : b = 256
  · subst b; exact phase_screen_tables.2.2.2.1
  by_cases h512 : b = 512
  · subst b; exact phase_screen_tables.2.2.2.2
  simp [cachedOffsets, h32, h64, h128, h256, h512]

end OMA.A396911

/-!
# Forward-step distance differences for A396911

Rationalizing the difference of square roots gives a derivative-free
monotonicity argument for comparing two forward steps.
-/

namespace OMA.A396911

private noncomputable def forwardGap (k d D c C : ℝ) : ℝ :=
  d - D + 2 * (C * √(k * (k + D)) - c * √(k * (k + d)))

private theorem sqrt_product_increment {k l d : ℝ} (hk : 0 ≤ k)
    (hkl : k ≤ l) (hd : 0 ≤ d) :
    √(k * (k + d)) + (l - k) ≤ √(l * (l + d)) := by
  have hl := hk.trans hkl
  have hs := Real.sq_sqrt (mul_nonneg hk (add_nonneg hk hd))
  have ht := Real.sq_sqrt (mul_nonneg hl (add_nonneg hl hd))
  have hn : 0 ≤ √(k * (k + d)) + (l - k) :=
    add_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hkl)
  have ham : 2 * √(k * (k + d)) ≤ 2 * k + d := by
    have hp : 0 ≤ 2 * k + d := by positivity
    nlinarith [sq_nonneg d, mul_nonneg (Real.sqrt_nonneg (k * (k + d))) hp]
  have hsq : (√(k * (k + d)) + (l - k)) ^ 2 ≤ (√(l * (l + d))) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hkl) (sub_nonneg.mpr ham)]
  exact (sq_le_sq₀ hn (Real.sqrt_nonneg _)).mp hsq

private theorem sqrt_product_diff {k d D : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (hD : 0 ≤ D) :
    √(k * (k + D)) - √(k * (k + d)) = (D - d) / (√(1 + D / k) + √(1 + d / k)) := by
  have hscaled (v : ℝ) : √(k * (k + v)) = k * √(1 + v / k) := by
    have hh : k * (k + v) = (k * k) * (1 + v / k) := by field_simp
    rw [hh, Real.sqrt_mul (mul_nonneg hk.le hk.le), Real.sqrt_mul_self hk.le]
  have hpos : 0 < √(1 + D / k) + √(1 + d / k) := by positivity
  have hDs := Real.sq_sqrt (show 0 ≤ 1 + D / k by positivity)
  have hds := Real.sq_sqrt (show 0 ≤ 1 + d / k by positivity)
  rw [hscaled D, hscaled d, eq_div_iff hpos.ne']
  have hDk : k * (D / k) = D := by field_simp
  have hdk : k * (d / k) = d := by field_simp
  linear_combination k * hDs - k * hds + hDk - hdk

/-- A later radius increases the gap between forward squared distances
by at least twice the cosine difference times the radius-index increment. -/
theorem forward_gap_increment {k l d D c C : ℝ} (hk : 0 < k) (hkl : k ≤ l)
    (hd : 0 ≤ d) (hdD : d ≤ D) (hC : 0 ≤ C) (hcC : c ≤ C) :
    forwardGap k d D c C + 2 * (C - c) * (l - k) ≤ forwardGap l d D c C := by
  have hl : 0 < l := hk.trans_le hkl
  have hD := hd.trans hdD
  have hmono (v : ℝ) (hv : 0 ≤ v) : √(1 + v / l) ≤ √(1 + v / k) := by
    exact Real.sqrt_le_sqrt (add_le_add_right (div_le_div_of_nonneg_left hv hk hkl) 1)
  have hsum : √(1 + D / l) + √(1 + d / l) ≤ √(1 + D / k) + √(1 + d / k) :=
    add_le_add (hmono D hD) (hmono d hd)
  have hsumpos : 0 < √(1 + D / l) + √(1 + d / l) := by positivity
  have hrad := div_le_div_of_nonneg_left (sub_nonneg.mpr hdD) hsumpos hsum
  rw [← sqrt_product_diff hk hd hD, ← sqrt_product_diff hl hd hD] at hrad
  have hlinear := sqrt_product_increment hk.le hkl hd
  unfold forwardGap
  nlinarith [mul_nonneg hC (sub_nonneg.mpr hrad),
    mul_nonneg (sub_nonneg.mpr hcC) (sub_nonneg.mpr hlinear)]

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

private theorem golden_inv_le : φ⁻¹ ≤ (619 / 1000 : ℝ) := by
  have hφ : (1618 / 1000 : ℝ) ≤ φ := by
    have hs : (2236 / 1000 : ℝ) ≤ √5 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    unfold Real.goldenRatio
    linarith
  apply (inv_le_iff_one_le_mul₀ Real.goldenRatio_pos).2
  linarith

theorem fib_scaled_error (m : ℕ) :
    |√5 * (Nat.fib m : ℝ) - φ ^ m| = (φ⁻¹) ^ m := by
  rw [Real.coe_fib_eq]
  have h : √5 * ((φ ^ m - ψ ^ m) / √5) - φ ^ m = -(ψ ^ m) := by
    field_simp
    ring
  rw [h, abs_neg, abs_pow, abs_of_neg Real.goldenConj_neg, Real.inv_goldenRatio]

theorem fib_scaled_error_le {m : ℕ} (hm : 16 ≤ m) :
    |√5 * (Nat.fib m : ℝ) - φ ^ m| ≤ φ ^ m / 1000000 := by
  rw [fib_scaled_error]
  have htiny : (φ⁻¹) ^ (2 * m) ≤ (1 / 1000000 : ℝ) := by
    calc
      _ ≤ (619 / 1000 : ℝ) ^ (2 * m) :=
        pow_le_pow_left₀ (inv_nonneg.mpr Real.goldenRatio_pos.le) golden_inv_le _
      _ ≤ (619 / 1000 : ℝ) ^ 32 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := by norm_num
  have heq : (φ⁻¹) ^ (2 * m) * φ ^ m = (φ⁻¹) ^ m := by
    rw [two_mul, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ Real.goldenRatio_ne_zero,
      one_pow, mul_one]
  rw [← heq]
  calc
    _ ≤ (1 / 1000000 : ℝ) * φ ^ m := mul_le_mul_of_nonneg_right htiny (by positivity)
    _ = _ := by ring

private theorem fibonacci_angle_small {m : ℕ} (hm : 16 ≤ m) :
    Real.pi * (φ⁻¹) ^ m ≤ 1 / 500 := by
  have hpow : (φ⁻¹) ^ m ≤ (619 / 1000 : ℝ) ^ 16 :=
    (pow_le_pow_left₀ (inv_nonneg.mpr Real.goldenRatio_pos.le) golden_inv_le m).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
  calc
    _ ≤ (3.15 : ℝ) * (619 / 1000) ^ 16 :=
      mul_le_mul Real.pi_lt_d2.le hpow (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

private theorem sine_square_close_of_small {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 400) :
    (99999 / 100000 : ℝ) * x ^ 2 ≤ Real.sin x ^ 2 ∧ Real.sin x ^ 2 ≤ x ^ 2 := by
  have hs : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_gt_d2])
  have hlinear : (999998 / 1000000 : ℝ) * x ≤ Real.sin x := by
    have hsq := (sq_le_sq₀ hx0 (by norm_num : (0 : ℝ) ≤ 1 / 400)).2 hx
    have hc := mul_le_mul_of_nonneg_right hsq hx0
    nlinarith [Real.sin_ge_sub_cube hx0]
  change (99999 / 100000 : ℝ) * x ^ 2 ≤ Real.sin x ^ 2 ∧ Real.sin x ^ 2 ≤ x ^ 2
  constructor
  · have h := (sq_le_sq₀ (by positivity) hs).2 hlinear
    nlinarith [sq_nonneg x]
  · exact (sq_le_sq₀ hs hx0).2 (Real.sin_le hx0)

private theorem fibonacci_angle_small_from15 {m : ℕ} (hm : 15 ≤ m) : Real.pi * (φ⁻¹) ^ m ≤ 1 / 400 := by
  have hpow : (φ⁻¹) ^ m ≤ (619 / 1000 : ℝ) ^ 15 :=
    (pow_le_pow_left₀ (inv_nonneg.mpr Real.goldenRatio_pos.le) golden_inv_le m).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
  calc
    _ ≤ (3.15 : ℝ) * (619 / 1000) ^ 15 :=
      mul_le_mul Real.pi_lt_d2.le hpow (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

theorem fibonacci_sine_square_close_from15 {m : ℕ} (hm : 15 ≤ m) :
    let x := Real.pi * (φ⁻¹) ^ m
    (99999 / 100000 : ℝ) * x ^ 2 ≤ Real.sin x ^ 2 ∧ Real.sin x ^ 2 ≤ x ^ 2 :=
  sine_square_close_of_small (by positivity) (fibonacci_angle_small_from15 hm)

theorem fibonacci_sine_square_close {m : ℕ} (hm : 16 ≤ m) :
    let x := Real.pi * (φ⁻¹) ^ m
    (99999 / 100000 : ℝ) * x ^ 2 ≤ Real.sin x ^ 2 ∧ Real.sin x ^ 2 ≤ x ^ 2 :=
  fibonacci_sine_square_close_from15 (by omega)

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

theorem golden_angle_eq : goldenAngle = 2 * (Real.pi * (2 - φ)) := by
  unfold goldenAngle Real.goldenRatio
  ring

theorem squared_distance (k j : ℕ) :
    sqDist (pt k) (pt j) = (k : ℝ) + j -
      2 * Real.sqrt k * Real.sqrt j * Real.cos (((j : ℝ) - k) * goldenAngle) := by
  let a : ℝ := k * goldenAngle
  let b : ℝ := j * goldenAngle
  have hθ : ((j : ℝ) - k) * goldenAngle = b - a := by dsimp [a, b]; ring
  change (Real.sqrt k * Real.cos a - Real.sqrt j * Real.cos b) ^ 2 +
    (Real.sqrt k * Real.sin a - Real.sqrt j * Real.sin b) ^ 2 = _
  rw [hθ, Real.cos_sub]
  calc
    _ = (Real.sqrt k) ^ 2 * (Real.sin a ^ 2 + Real.cos a ^ 2) +
        (Real.sqrt j) ^ 2 * (Real.sin b ^ 2 + Real.cos b ^ 2) -
        2 * Real.sqrt k * Real.sqrt j *
          (Real.cos b * Real.cos a + Real.sin b * Real.sin a) := by ring
    _ = _ := by
      rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq,
        Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ)), Real.sq_sqrt (by positivity : 0 ≤ (j : ℝ))]
      ring

theorem squared_distance_radial_angular (k j : ℕ) :
    sqDist (pt k) (pt j) = (Real.sqrt j - Real.sqrt k) ^ 2 +
      4 * Real.sqrt k * Real.sqrt j * Real.sin (Real.pi * (((j : ℝ) - k) * (2 - φ))) ^ 2 := by
  let x := Real.pi * (((j : ℝ) - k) * (2 - φ))
  have hθ : ((j : ℝ) - k) * goldenAngle = 2 * x := by rw [golden_angle_eq]; dsimp [x]; ring
  rw [squared_distance, hθ, Real.cos_two_mul_eq_one_sub]
  change _ = (Real.sqrt j - Real.sqrt k) ^ 2 + 4 * Real.sqrt k * Real.sqrt j * Real.sin x ^ 2
  linear_combination -(Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ))) -
    (Real.sq_sqrt (by positivity : 0 ≤ (j : ℝ)))

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

/-- A filtered offset cannot have squared distance below the prefix cutoff. -/
theorem phase_excludes_offset {k j b : ℕ} (hkj : k ≤ j) (hb : 0 < b)
    (hradial : (b : ℝ) ^ 2 / 2 ≤ Real.sqrt k * Real.sqrt j)
    (hphase : scale ≤ phaseLower (j - k) * b) :
    4 ≤ sqDist (pt k) (pt j) := by
  let d := j - k
  let x := (d : ℝ) * (2 - φ)
  let q := round x
  let t := |x - q|
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ 1 / 2 := abs_sub_round x
  have hscaled : (scale : ℝ) ≤ (phaseLower d : ℝ) * b := by exact_mod_cast hphase
  have hfrac : (1 : ℝ) / b ≤ (phaseLower d : ℝ) / scale := by
    exact (div_le_div_iff₀ hbR hs).mpr (by simpa [mul_comm] using hscaled)
  have hlow : (1 : ℝ) / b ≤ t := hfrac.trans (phase_lower_correct d q)
  have htrig := Real.mul_le_sin (mul_nonneg Real.pi_pos.le ht0)
    (by linarith [mul_le_mul_of_nonneg_left ht1 Real.pi_pos.le] : Real.pi * t ≤ Real.pi / 2)
  have hangle : 2 * t ≤ |Real.sin (Real.pi * x)| := by
    rw [abs_sin_pi_of_integer_error x q ht1]
    calc
      _ = (2 / Real.pi) * (Real.pi * t) := by field_simp
      _ ≤ _ := htrig
  have hsin := (mul_le_mul_of_nonneg_left hlow (by norm_num : 0 ≤ (2 : ℝ))).trans hangle
  have hsin_sq : (2 / (b : ℝ)) ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
    rw [← sq_abs (Real.sin (Real.pi * x))]
    apply (sq_le_sq₀ (by positivity) (abs_nonneg _)).2
    simpa [div_eq_mul_inv] using hsin
  have heq : (4 * ((b : ℝ) ^ 2 / 2)) * (2 / (b : ℝ)) ^ 2 = 8 := by
    field_simp
    norm_num
  have hx : x = ((j : ℝ) - k) * (2 - φ) := by dsimp [x, d]; rw [Nat.cast_sub hkj]
  have hradial' : 4 * ((b : ℝ) ^ 2 / 2) ≤ 4 * Real.sqrt k * Real.sqrt j := by linarith
  rw [squared_distance_radial_angular, ← hx]
  calc
    4 ≤ (4 * ((b : ℝ) ^ 2 / 2)) * (2 / (b : ℝ)) ^ 2 := by rw [heq]; norm_num
    _ ≤ (4 * Real.sqrt k * Real.sqrt j) * Real.sin (Real.pi * x) ^ 2 :=
      mul_le_mul hradial' hsin_sq (by positivity) (by positivity)
    _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)

/-- Squared distance below four bounds the index difference by a radial window. -/
theorem radial_window {k j : ℕ} (h : sqDist (pt k) (pt j) < 4) :
    |(j : ℝ) - k| < 4 * Real.sqrt k + 4 := by
  rw [squared_distance_radial_angular] at h
  have hrad : (Real.sqrt j - Real.sqrt k) ^ 2 < 4 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h
  have ht : |Real.sqrt j - Real.sqrt k| < 2 := by
    rw [← sq_abs (Real.sqrt j - Real.sqrt k)] at hrad
    exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))).mp (by norm_num at hrad ⊢; exact hrad)
  have hsum : Real.sqrt j + Real.sqrt k < 2 * Real.sqrt k + 2 := by
    linarith [(abs_lt.mp ht).2]
  have hfactor : (j : ℝ) - k = (Real.sqrt j - Real.sqrt k) * (Real.sqrt j + Real.sqrt k) := by
    linear_combination -(Real.sq_sqrt (by positivity : 0 ≤ (j : ℝ))) +
      (Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ)))
  rw [hfactor, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt j + Real.sqrt k)]
  calc
    _ ≤ 2 * (Real.sqrt j + Real.sqrt k) := mul_le_mul_of_nonneg_right ht.le (by positivity)
    _ < 2 * (2 * Real.sqrt k + 2) := mul_lt_mul_of_pos_left hsum (by norm_num)
    _ = _ := by ring

end OMA.A396911

namespace OMA.A396911

open OMA.S_oeis_a396911

theorem forward_gap_strict_mono {d D c C : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D)
    (hC : 0 ≤ C) (hcC : c < C) : StrictMonoOn (fun k => forwardGap k d D c C) (Set.Ioi 0) := by
  intro k hk l _ hkl
  have h := forward_gap_increment hk hkl.le hd hdD hC hcC.le
  exact (lt_add_of_pos_right _ (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hcC))
    (sub_pos.mpr hkl))).trans_le h

theorem forward_gap_has_threshold {a b d D c C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hd : 0 ≤ d) (hdD : d ≤ D) (hC : 0 ≤ C) (hcC : c < C)
    (hfa : forwardGap a d D c C < 0) (hfb : 0 < forwardGap b d D c C) :
    ∃! x, x ∈ Set.Ioo a b ∧ forwardGap x d D c C = 0 := by
  have hcont : Continuous (fun k => forwardGap k d D c C) := by
    unfold forwardGap
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (forwardGap a d D c C) (forwardGap b d D c C) :=
    ⟨hfa.le, hfb.le⟩
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc hab hcont.continuousOn hmem
  have hleft : a < x := by
    refine lt_of_le_of_ne hx.1 ?_
    intro hh
    rw [← hh] at hzero
    exact hfa.ne hzero
  have hright : x < b := by
    refine lt_of_le_of_ne hx.2 ?_
    intro hh
    rw [hh] at hzero
    exact hfb.ne' hzero
  have hmono := forward_gap_strict_mono hd hdD hC hcC
  refine ⟨x, ⟨⟨hleft, hright⟩, hzero⟩, ?_⟩
  intro y hy
  apply hmono.injOn (ha.trans hy.1.1) (ha.trans hleft)
  exact hy.2.trans hzero.symm

theorem distance_forward_gap (k d D : ℕ) :
    sqDist (pt k) (pt (k + d)) - sqDist (pt k) (pt (k + D)) =
      forwardGap k d D (Real.cos ((d : ℝ) * goldenAngle)) (Real.cos ((D : ℝ) * goldenAngle)) := by
  rw [squared_distance, squared_distance]
  simp only [Nat.cast_add, add_sub_cancel_left]
  unfold forwardGap
  rw [Real.sqrt_mul (by positivity : 0 ≤ (k : ℝ)), Real.sqrt_mul (by positivity : 0 ≤ (k : ℝ))]
  ring

/-- The square-completion estimate used on a plateau. Here `A` bounds the
starting index, `B` bounds the increment, and `N` bounds the starting step below. -/
theorem plateau_quadratic {A B N j : ℝ} (hpos : 0 < B * N - A)
    (hdisc : B ^ 2 ≤ 6 * (B * N - A)) :
    A + B * j ≤ 3 / 2 * (N + j) ^ 2 := by
  have hidentity : B ^ 2 * (N + j) ^ 2 - 4 * (B * N - A) * (A + B * j) =
      (B * j - (B * N - 2 * A)) ^ 2 := by ring
  have h1 : 4 * (B * N - A) * (A + B * j) ≤ B ^ 2 * (N + j) ^ 2 := by
    rw [← sub_nonneg, hidentity]
    exact sq_nonneg _
  have h2 := mul_le_mul_of_nonneg_right hdisc (sq_nonneg (N + j))
  have h3 : 4 * (B * N - A) * (A + B * j) ≤ 4 * (B * N - A) * (3 / 2 * (N + j) ^ 2) := by
    rw [show 4 * (B * N - A) * (3 / 2 * (N + j) ^ 2) = 6 * (B * N - A) * (N + j) ^ 2 by ring]
    exact h1.trans h2
  exact (mul_le_mul_iff_right₀ (mul_pos (by norm_num) hpos)).mp h3

/-- A uniform relative error of 0.4% in the two normalized distances
still determines both transition signs at 99% and 101% of the reference index. -/
theorem coarse_transition_signs {r s a₁ b₁ a₂ b₂ : ℝ}
    (hd : s - r = 1) (hs : r + s ≤ 9 / 4)
    (ha₁ : a₁ ≤ (251 / 250) * (r / (99 / 100) + s * (99 / 100)))
    (hb₁ : (249 / 250) * (s / (99 / 100) + r * (99 / 100)) ≤ b₁)
    (ha₂ : (249 / 250) * (r / (101 / 100) + s * (101 / 100)) ≤ a₂)
    (hb₂ : b₂ ≤ (251 / 250) * (s / (101 / 100) + r * (101 / 100))) :
    a₁ < b₁ ∧ b₂ < a₂ := by
  constructor
  · refine ha₁.trans_lt (lt_of_lt_of_le ?_ hb₁)
    norm_num
    linarith
  · refine hb₂.trans_lt (lt_of_lt_of_le ?_ ha₂)
    norm_num
    linarith

/-- Radial squared distance differs little from `d² / (4k)` for a short forward step. -/
theorem forward_radial_close {k d : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (hsmall : d ≤ 6 / 1000 * k) :
    997 / 1000 * (d ^ 2 / (4 * k)) ≤ (√(k + d) - √k) ^ 2 ∧
      (√(k + d) - √k) ^ 2 ≤ d ^ 2 / (4 * k) := by
  let a := √(k + d)
  let b := √k
  let z := (a + b) ^ 2
  have ha : a ^ 2 = k + d := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = k := Real.sq_sqrt hk.le
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hlo : 4 * k ≤ z := by
    dsimp [z]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) hb0]
  have hhi : z ≤ (1003 / 1000) * (4 * k) := by
    dsimp [z]
    nlinarith [sq_nonneg (a - b)]
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hlo
  have hrad : (a - b) ^ 2 = d ^ 2 / z := by
    apply (eq_div_iff hz.ne').2
    dsimp [z]
    rw [← mul_pow, show (a - b) * (a + b) = d by nlinarith]
  change _ ≤ (a - b) ^ 2 ∧ (a - b) ^ 2 ≤ _
  rw [hrad]
  constructor
  · apply (le_div_iff₀ hz).2
    calc
      _ ≤ (997 / 1000 * (d ^ 2 / (4 * k))) * (1003 / 1000 * (4 * k)) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = (999991 / 1000000 : ℝ) * d ^ 2 := by field_simp; ring
      _ ≤ _ := by nlinarith [sq_nonneg d]
  · exact div_le_div_of_nonneg_left (sq_nonneg d) (by positivity) hlo

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

private noncomputable def referenceRadius (m : ℕ) : ℝ :=
  φ * (φ ^ m) ^ 2 / (4 * √5 * Real.pi)

private noncomputable def stepModel (k : ℝ) (m : ℕ) : ℝ :=
  (√(k + (Nat.fib m : ℝ)) - √k) ^ 2 +
    4 * √(k * (k + (Nat.fib m : ℝ))) * Real.sin (Real.pi * (φ⁻¹) ^ m) ^ 2

private noncomputable def stepBaseline (k : ℝ) (m : ℕ) : ℝ :=
  (φ ^ m / √5) ^ 2 / (4 * k) + 4 * k * (Real.pi * (φ⁻¹) ^ m) ^ 2

private theorem fib_relative_bounds {m : ℕ} (hm : 16 ≤ m) :
    (999999 / 1000000 : ℝ) * (φ ^ m / √5) ≤ Nat.fib m ∧
      (Nat.fib m : ℝ) ≤ (1000001 / 1000000 : ℝ) * (φ ^ m / √5) := by
  have hs : 0 < √(5 : ℝ) := by positivity
  have hd : (φ ^ m / √5) * √5 = φ ^ m := div_mul_cancel₀ _ hs.ne'
  have h := abs_le.mp (fib_scaled_error_le hm)
  constructor
  · apply (mul_le_mul_iff_left₀ hs).mp
    rw [mul_assoc, hd]
    linarith [h.1, mul_comm (Nat.fib m : ℝ) (√5)]
  · apply (mul_le_mul_iff_left₀ hs).mp
    rw [mul_assoc, hd]
    linarith [h.2, mul_comm (Nat.fib m : ℝ) (√5)]

private theorem fib_square_bounds {m : ℕ} (hm : 16 ≤ m) :
    (999998 / 1000000 : ℝ) * (φ ^ m / √5) ^ 2 ≤ (Nat.fib m : ℝ) ^ 2 ∧
      (Nat.fib m : ℝ) ^ 2 ≤ (1000003 / 1000000 : ℝ) * (φ ^ m / √5) ^ 2 := by
  obtain ⟨hl, hu⟩ := fib_relative_bounds hm
  have hl' := (sq_le_sq₀ (by positivity) (by positivity)).2 hl
  have hu' := (sq_le_sq₀ (by positivity) (by positivity)).2 hu
  exact ⟨by nlinarith [sq_nonneg (φ ^ m / √5)], by nlinarith [sq_nonneg (φ ^ m / √5)]⟩

private theorem root_product_close {k d : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (hsmall : d ≤ 6 / 1000 * k) :
    k ≤ √(k * (k + d)) ∧ √(k * (k + d)) ≤ 1003 / 1000 * k := by
  have hkd : 0 ≤ k * (k + d) := by positivity
  constructor
  · apply (Real.le_sqrt hk.le hkd).2
    nlinarith [mul_nonneg hk.le hd]
  · have h : √(k * (k + d)) ≤ k + d / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg d]⟩
    linarith

theorem forward_model_close {k : ℝ} {m : ℕ} (hk : 0 < k) (hm : 16 ≤ m)
    (hsmall : (Nat.fib m : ℝ) ≤ 6 / 1000 * k) :
    (249 / 250 : ℝ) * stepBaseline k m ≤ stepModel k m ∧
      stepModel k m ≤ (251 / 250 : ℝ) * stepBaseline k m := by
  let d : ℝ := Nat.fib m
  let p := φ ^ m / √5
  let x := Real.pi * (φ⁻¹) ^ m
  let r := √(k * (k + d))
  have hd : 0 ≤ d := by positivity
  have hR : 0 ≤ p ^ 2 / (4 * k) := by positivity
  obtain ⟨hF₁, hF₂⟩ := fib_square_bounds hm
  have hf₁ := div_le_div_of_nonneg_right hF₁ (by positivity : 0 ≤ 4 * k)
  have hf₂ := div_le_div_of_nonneg_right hF₂ (by positivity : 0 ≤ 4 * k)
  change (999998 / 1000000 : ℝ) * p ^ 2 / (4 * k) ≤ d ^ 2 / (4 * k) at hf₁
  change d ^ 2 / (4 * k) ≤ (1000003 / 1000000 : ℝ) * p ^ 2 / (4 * k) at hf₂
  rw [mul_div_assoc] at hf₁ hf₂
  obtain ⟨hr₁, hr₂⟩ := forward_radial_close hk hd hsmall
  have hR₁ : (249 / 250 : ℝ) * (p ^ 2 / (4 * k)) ≤ (√(k + d) - √k) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hf₁ (by norm_num : (0 : ℝ) ≤ 997 / 1000)
    linarith
  have hR₂ : (√(k + d) - √k) ^ 2 ≤ (251 / 250 : ℝ) * (p ^ 2 / (4 * k)) := by
    linarith
  obtain ⟨hP₁, hP₂⟩ := root_product_close hk hd hsmall
  change k ≤ r at hP₁
  change r ≤ 1003 / 1000 * k at hP₂
  have hs : (99999 / 100000 : ℝ) * x ^ 2 ≤ Real.sin x ^ 2 ∧ Real.sin x ^ 2 ≤ x ^ 2 :=
    fibonacci_sine_square_close hm
  have hA₁ : (249 / 250 : ℝ) * (4 * k * x ^ 2) ≤ 4 * r * Real.sin x ^ 2 := by
    have hh := mul_le_mul hP₁ hs.1 (by positivity) (by positivity : 0 ≤ r)
    nlinarith [mul_nonneg hk.le (sq_nonneg x)]
  have hA₂ : 4 * r * Real.sin x ^ 2 ≤ (251 / 250 : ℝ) * (4 * k * x ^ 2) := by
    have hh := mul_le_mul hP₂ hs.2 (sq_nonneg _) (by positivity)
    nlinarith [mul_nonneg hk.le (sq_nonneg x)]
  unfold stepBaseline stepModel
  change (249 / 250 : ℝ) * (p ^ 2 / (4 * k) + 4 * k * x ^ 2) ≤
      (√(k + d) - √k) ^ 2 + 4 * r * Real.sin x ^ 2 ∧
    (√(k + d) - √k) ^ 2 + 4 * r * Real.sin x ^ 2 ≤
      (251 / 250 : ℝ) * (p ^ 2 / (4 * k) + 4 * k * x ^ 2)
  constructor <;> linarith

private theorem reference_pos (m : ℕ) : 0 < referenceRadius m := by
  unfold referenceRadius
  positivity

private theorem baseline_with_multiplier {p u v : ℝ} (hp : 0 < p) (hu : 0 < u) (hv : 0 < v) :
    let k := u * (φ * p ^ 2 / (4 * √5 * Real.pi))
    (p * v / √5) ^ 2 / (4 * k) + 4 * k * (Real.pi / (p * v)) ^ 2 =
      (Real.pi / √5) * ((v ^ 2 / φ) / u + u * (φ / v ^ 2)) := by
  have hs : 0 < √(5 : ℝ) := by positivity
  dsimp only
  field_simp [hp.ne', hu.ne', hv.ne', Real.goldenRatio_ne_zero, Real.pi_pos.ne', hs.ne']

private theorem baseline_at_reference {u : ℝ} (hu : 0 < u) (m : ℕ) :
    stepBaseline (u * referenceRadius m) m = (Real.pi / √5) * (φ⁻¹ / u + φ * u) := by
  have h := baseline_with_multiplier (p := φ ^ m) (v := 1)
    (by positivity) hu (by norm_num)
  simp only [mul_one, one_pow, one_div, div_one] at h
  rw [div_eq_mul_inv Real.pi, ← inv_pow] at h
  simpa only [stepBaseline, referenceRadius, mul_comm u φ] using h

private theorem baseline_next_at_reference {u : ℝ} (hu : 0 < u) (m : ℕ) :
    stepBaseline (u * referenceRadius m) (m + 1) = (Real.pi / √5) * (φ / u + φ⁻¹ * u) := by
  have h := baseline_with_multiplier (p := φ ^ m) (v := φ)
    (by positivity) hu Real.goldenRatio_pos
  have h₁ : φ ^ 2 / φ = φ := by field_simp
  have h₂ : φ / φ ^ 2 = φ⁻¹ := by field_simp
  rw [h₁, h₂, ← pow_succ, div_eq_mul_inv Real.pi, ← inv_pow, mul_comm u φ⁻¹] at h
  exact h

private theorem fibonacci_next_baseline (m : ℕ) :
    φ ^ (m + 1) / √5 = referenceRadius m * (4 * Real.pi * (φ⁻¹) ^ m) := by
  have hp : 0 < φ ^ m := by positivity
  have hs : 0 < √(5 : ℝ) := by positivity
  rw [pow_succ, inv_pow]
  unfold referenceRadius
  field_simp [hp.ne', Real.pi_pos.ne', hs.ne']

private theorem fib_next_small_at_reference {m : ℕ} (hm : 16 ≤ m) {u : ℝ} (hu : 99 / 100 ≤ u) :
    (Nat.fib (m + 1) : ℝ) ≤ 6 / 1000 * (u * referenceRadius m) := by
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hpBound : (φ⁻¹) ^ m ≤ (619 / 1000 : ℝ) ^ 16 :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hφ.le) golden_inv_le m).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
  have hfactor : (1000001 / 1000000 : ℝ) * (4 * Real.pi * (φ⁻¹) ^ m) ≤ 6 / 1000 * u := by
    have hp' : Real.pi ≤ (3.142 : ℝ) := by linarith [Real.pi_lt_d20]
    have hprod := mul_le_mul hp' hpBound (by positivity : 0 ≤ (φ⁻¹) ^ m) (by norm_num)
    have hnum : (1000001 / 1000000 : ℝ) * (4 * 3.142 * (619 / 1000) ^ 16) ≤
        (6 / 1000 : ℝ) * (99 / 100) := by norm_num
    linarith
  have h := (fib_relative_bounds (show 16 ≤ m + 1 by omega)).2
  rw [fibonacci_next_baseline] at h
  calc
    _ ≤ referenceRadius m * ((1000001 / 1000000 : ℝ) * (4 * Real.pi * (φ⁻¹) ^ m)) := by
      simpa only [← mul_assoc, mul_comm (1000001 / 1000000 : ℝ)] using h
    _ ≤ referenceRadius m * (6 / 1000 * u) := mul_le_mul_of_nonneg_left hfactor (reference_pos m).le
    _ = _ := by ring

theorem model_transition_bracket {m : ℕ} (hm : 16 ≤ m) :
    stepModel ((99 / 100) * referenceRadius m) m < stepModel ((99 / 100) * referenceRadius m) (m + 1) ∧
    stepModel ((101 / 100) * referenceRadius m) (m + 1) < stepModel ((101 / 100) * referenceRadius m) m := by
  have hnext : 16 ≤ m + 1 := by omega
  have hmono : (Nat.fib m : ℝ) ≤ (Nat.fib (m + 1) : ℝ) := by exact_mod_cast Nat.fib_le_fib_succ
  let a := (99 / 100 : ℝ) * referenceRadius m
  let b := (101 / 100 : ℝ) * referenceRadius m
  have ha : 0 < a := mul_pos (by norm_num) (reference_pos m)
  have hb : 0 < b := mul_pos (by norm_num) (reference_pos m)
  have ha' : (Nat.fib (m + 1) : ℝ) ≤ 6 / 1000 * a := fib_next_small_at_reference hm le_rfl
  have hb' : (Nat.fib (m + 1) : ℝ) ≤ 6 / 1000 * b := fib_next_small_at_reference hm (by norm_num)
  have hal := (forward_model_close ha hm (hmono.trans ha')).2
  have har := (forward_model_close ha hnext ha').1
  have hbl := (forward_model_close hb hm (hmono.trans hb')).1
  have hbr := (forward_model_close hb hnext hb').2
  dsimp only [a, b] at hal har hbl hbr
  rw [baseline_at_reference (u := 99 / 100) (by norm_num)] at hal
  rw [baseline_at_reference (u := 101 / 100) (by norm_num)] at hbl
  rw [baseline_next_at_reference (u := 99 / 100) (by norm_num)] at har
  rw [baseline_next_at_reference (u := 101 / 100) (by norm_num)] at hbr
  let c := Real.pi / √5
  have hc : 0 < c := by positivity
  have hdiff : φ - φ⁻¹ = 1 := by
    rw [Real.inv_goldenRatio]
    linarith [Real.goldenRatio_add_goldenConj]
  have hsum : φ⁻¹ + φ ≤ 9 / 4 := by
    rw [Real.inv_goldenRatio]
    have hs : √5 ≤ (9 / 4 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith [Real.goldenRatio_sub_goldenConj]
  have divide_upper (x t v : ℝ) (h : x ≤ t * (c * v)) : x / c ≤ t * v :=
    (div_le_iff₀ hc).2 (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h)
  have divide_lower (x t v : ℝ) (h : t * (c * v) ≤ x) : t * v ≤ x / c :=
    (le_div_iff₀ hc).2 (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h)
  have h := coarse_transition_signs hdiff hsum (divide_upper _ _ _ hal) (divide_lower _ _ _ har)
    (divide_lower _ _ _ hbl) (divide_upper _ _ _ hbr)
  exact ⟨(div_lt_div_iff_of_pos_right hc).mp h.1, (div_lt_div_iff_of_pos_right hc).mp h.2⟩

private noncomputable def fibCos (m : ℕ) : ℝ := 1 - 2 * Real.sin (Real.pi * (φ⁻¹) ^ m) ^ 2

private theorem fibCos_eq (m : ℕ) (hm : 2 ≤ m) :
    Real.cos ((Nat.fib m : ℝ) * goldenAngle) = fibCos m := by
  have h := fibonacci_angle_sin (m - 2)
  rw [show m - 2 + 2 = m by omega, abs_of_neg Real.goldenConj_neg, ← Real.inv_goldenRatio] at h
  rw [golden_angle_eq]
  have he : (Nat.fib m : ℝ) * (2 * (Real.pi * (2 - φ))) =
      2 * (Real.pi * ((Nat.fib m : ℝ) * (2 - φ))) := by ring
  rw [he, Real.cos_two_mul_eq_one_sub, fibCos, ← h, sq_abs]

private theorem fibCos_order {m : ℕ} (hm : 16 ≤ m) : 0 ≤ fibCos (m + 1) ∧ fibCos m < fibCos (m + 1) := by
  let x := Real.pi * (φ⁻¹) ^ m
  let y := Real.pi * (φ⁻¹) ^ (m + 1)
  have hx₀ : 0 < x := by positivity
  have hy₀ : 0 < y := by positivity
  have hx₁ : x ≤ 1 / 500 := fibonacci_angle_small hm
  have hyx : y < x := by
    have he : y = x * φ⁻¹ := by simp [y, x, pow_succ, mul_assoc]
    rw [he]
    exact mul_lt_of_lt_one_right hx₀ (golden_inv_le.trans_lt (by norm_num))
  have hsin₀ : 0 ≤ Real.sin y :=
    Real.sin_nonneg_of_nonneg_of_le_pi hy₀.le (by linarith [Real.pi_gt_d2])
  have hin (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 500) :
      t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_gt_d2]
  have hsin := Real.strictMonoOn_sin (hin y hy₀.le (hyx.le.trans hx₁)) (hin x hx₀.le hx₁) hyx
  have hsq := (sq_lt_sq₀ hsin₀ (hsin₀.trans hsin.le)).mpr hsin
  have hsy : Real.sin y ≤ (1 / 500 : ℝ) := (Real.sin_le hy₀.le).trans (hyx.le.trans hx₁)
  have hsq₀ := (sq_le_sq₀ hsin₀ (by norm_num : (0 : ℝ) ≤ 1 / 500)).mpr hsy
  change 0 ≤ 1 - 2 * Real.sin y ^ 2 ∧ 1 - 2 * Real.sin x ^ 2 < 1 - 2 * Real.sin y ^ 2
  constructor <;> linarith

private theorem step_model_as_cosine {k : ℝ} (hk : 0 ≤ k) (m : ℕ) :
    stepModel k m = 2 * k + Nat.fib m - 2 * √(k * (k + (Nat.fib m : ℝ))) * fibCos m := by
  unfold stepModel fibCos
  rw [Real.sqrt_mul hk]
  linear_combination Real.sq_sqrt (add_nonneg hk (Nat.cast_nonneg (Nat.fib m))) + Real.sq_sqrt hk

private theorem model_gap_eq {k : ℝ} (hk : 0 ≤ k) (m : ℕ) :
    stepModel k m - stepModel k (m + 1) =
      forwardGap k (Nat.fib m) (Nat.fib (m + 1)) (fibCos m) (fibCos (m + 1)) := by
  rw [step_model_as_cosine hk, step_model_as_cosine hk]
  unfold forwardGap
  ring

theorem step_model_registered_distance (k m : ℕ) (hm : 2 ≤ m) :
    stepModel k m = sqDist (pt k) (pt (k + Nat.fib m)) := by
  rw [step_model_as_cosine (by positivity), squared_distance]
  simp only [Nat.cast_add, add_sub_cancel_left, fibCos_eq m hm, Real.sqrt_mul (Nat.cast_nonneg k)]
  ring

theorem fibonacci_gap_strict_mono {m : ℕ} (hm : 16 ≤ m) :
    StrictMonoOn (fun k => stepModel k m - stepModel k (m + 1)) (Set.Ioi 0) := by
  have hle : (Nat.fib m : ℝ) ≤ Nat.fib (m + 1) := by exact_mod_cast Nat.fib_le_fib_succ
  obtain ⟨hc, hc'⟩ := fibCos_order hm
  have h := forward_gap_strict_mono (Nat.cast_nonneg (Nat.fib m)) hle hc hc'
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  change stepModel a m - stepModel a (m + 1) < stepModel b m - stepModel b (m + 1)
  rw [model_gap_eq ha.le, model_gap_eq hb.le]
  exact h ha hb hab

theorem fibonacci_transition_threshold {m : ℕ} (hm : 16 ≤ m) :
    ∃! x, x ∈ Set.Ioo ((99 / 100) * referenceRadius m) ((101 / 100) * referenceRadius m) ∧
      stepModel x m = stepModel x (m + 1) := by
  have hr := reference_pos m
  have ha : 0 < (99 / 100 : ℝ) * referenceRadius m := by positivity
  have hb : 0 < (101 / 100 : ℝ) * referenceRadius m := by positivity
  have hab : (99 / 100 : ℝ) * referenceRadius m ≤ (101 / 100 : ℝ) * referenceRadius m := by linarith
  have hd : (0 : ℝ) ≤ Nat.fib m := by positivity
  have hdd : (Nat.fib m : ℝ) ≤ Nat.fib (m + 1) := by exact_mod_cast Nat.fib_le_fib_succ
  obtain ⟨hc, hc'⟩ := fibCos_order hm
  obtain ⟨hα, hβ⟩ := model_transition_bracket hm
  have hl := sub_neg.mpr hα
  have hu := sub_pos.mpr hβ
  rw [model_gap_eq ha.le] at hl
  rw [model_gap_eq hb.le] at hu
  obtain ⟨x, ⟨hx, he⟩, huniq⟩ := forward_gap_has_threshold ha hab hd hdd hc hc' hl hu
  have hx₀ := (ha.trans hx.1).le
  rw [← model_gap_eq hx₀, sub_eq_zero] at he
  refine ⟨x, ⟨hx, he⟩, ?_⟩
  intro y hy
  apply huniq y
  refine ⟨hy.1, ?_⟩
  rw [← model_gap_eq (ha.trans hy.1.1).le, sub_eq_zero]
  exact hy.2

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

/-- For a short enough relative angle, the forward point at a given positive
offset is strictly closer than the backward point at the same offset. -/
theorem backward_beaten_by_forward {k d c : ℝ} (hk : 0 < k) (hd : 0 < d) (hdk : d ≤ k)
    (hc : 1 - d ^ 2 / (8 * k ^ 2) < c) :
    2 * k + d - 2 * √(k * (k + d)) * c < 2 * k - d - 2 * √(k * (k - d)) * c := by
  let P := √(k * (k + d))
  let Q := √(k * (k - d))
  have hP₀ : 0 ≤ P := Real.sqrt_nonneg _
  have hQ₀ : 0 ≤ Q := Real.sqrt_nonneg _
  have hP : P ^ 2 = k * (k + d) := Real.sq_sqrt (by positivity)
  have hQ : Q ^ 2 = k * (k - d) := Real.sq_sqrt (mul_nonneg hk.le (sub_nonneg.mpr hdk))
  have hdSq := (sq_le_sq₀ hd.le hk.le).mpr hdk
  have hPQ : P * Q ≤ k ^ 2 - d ^ 2 / 2 := by
    apply (sq_le_sq₀ (mul_nonneg hP₀ hQ₀) (by nlinarith)).mp
    rw [mul_pow, hP, hQ]
    nlinarith [sq_nonneg (d ^ 2)]
  have ht₀ : 0 ≤ 2 * k - d ^ 2 / (4 * k) := by
    have hl : d ^ 2 / (4 * k) ≤ k / 4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have ht : P + Q ≤ 2 * k - d ^ 2 / (4 * k) := by
    apply (sq_le_sq₀ (add_nonneg hP₀ hQ₀) ht₀).mp
    have hlow : (P + Q) ^ 2 ≤ 4 * k ^ 2 - d ^ 2 := by nlinarith
    refine hlow.trans ?_
    have he : (2 * k - d ^ 2 / (4 * k)) ^ 2 = 4 * k ^ 2 - d ^ 2 + (d ^ 2 / (4 * k)) ^ 2 := by
      field_simp [hk.ne']
      ring
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsum : P + Q < 2 * k * c := by
    refine ht.trans_lt ?_
    have he : 2 * k - d ^ 2 / (4 * k) = (2 * k) * (1 - d ^ 2 / (8 * k ^ 2)) := by
      field_simp [hk.ne']
      ring
    rw [he]
    exact mul_lt_mul_of_pos_left hc (by positivity)
  have hdiff : 0 < P - Q := by
    apply sub_pos.mpr ((sq_lt_sq₀ hQ₀ hP₀).mp ?_)
    nlinarith [mul_pos hk hd]
  have hmul : (P + Q) * (P - Q) = (2 * k) * d := by nlinarith
  have hbound : d < c * (P - Q) := by
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * k)).mp
    calc
      _ = (P + Q) * (P - Q) := hmul.symm
      _ < (2 * k * c) * (P - Q) := mul_lt_mul_of_pos_right hsum hdiff
      _ = _ := by ring
  change 2 * k + d - 2 * P * c < 2 * k - d - 2 * Q * c
  nlinarith

theorem fibonacci_backward_beaten {k : ℝ} {m : ℕ} (hk : 0 < k) (hm : 16 ≤ m)
    (hd : (Nat.fib m : ℝ) ≤ k) (hcap : k ≤ (99 / 100) * (φ⁻¹ * referenceRadius m)) :
    stepModel k m < 2 * k - Nat.fib m - 2 * √(k * (k - (Nat.fib m : ℝ))) * fibCos m := by
  rw [step_model_as_cosine hk.le]
  have hpos : (0 : ℝ) < Nat.fib m := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < m)
  refine backward_beaten_by_forward hk hpos hd ?_
  let x := Real.pi * (φ⁻¹) ^ m
  let d : ℝ := Nat.fib m
  have hx : 0 < x := by positivity
  have hp : 0 < φ ^ m := by positivity
  have hs : 0 < √(5 : ℝ) := by positivity
  have hun : (4 * x) * (φ⁻¹ * referenceRadius m) = φ ^ m / √5 := by
    unfold x referenceRadius
    rw [inv_pow]
    field_simp [hp.ne', hs.ne', Real.goldenRatio_ne_zero, Real.pi_pos.ne']
  have hxk : 4 * x * k ≤ (99 / 100) * (φ ^ m / √5) := by
    calc
      _ ≤ (4 * x) * ((99 / 100 : ℝ) * (φ⁻¹ * referenceRadius m)) :=
        mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = (99 / 100) * ((4 * x) * (φ⁻¹ * referenceRadius m)) := by ring
      _ = _ := by rw [hun]
  have hp' : 0 < φ ^ m / √5 := by positivity
  have hx' : 4 * x < d / k := by
    apply (lt_div_iff₀ hk).mpr
    have h := (fib_relative_bounds hm).1
    linarith
  have hsq := (sq_lt_sq₀ (by positivity) (by positivity)).mpr hx'
  have hsin : Real.sin x ^ 2 ≤ x ^ 2 := (fibonacci_sine_square_close hm).2
  have he : d ^ 2 / (8 * k ^ 2) = (d / k) ^ 2 / 8 := by
    rw [div_pow]
    field_simp [hk.ne']
  change 1 - d ^ 2 / (8 * k ^ 2) < 1 - 2 * Real.sin x ^ 2
  rw [he]
  nlinarith

theorem fibonacci_forward_closer {k m : ℕ} (hk : 0 < k) (hm : 16 ≤ m)
    (hd : Nat.fib m ≤ k) (hcap : (k : ℝ) ≤ (99 / 100) * (φ⁻¹ * referenceRadius m)) :
    sqDist (pt k) (pt (k + Nat.fib m)) < sqDist (pt k) (pt (k - Nat.fib m)) := by
  rw [← step_model_registered_distance k m (by omega), squared_distance, Nat.cast_sub hd]
  have hd' : ((k : ℝ) - Nat.fib m) - k = -(Nat.fib m : ℝ) := by ring
  rw [hd', neg_mul, Real.cos_neg, fibCos_eq m (by omega)]
  have hx := fibonacci_backward_beaten (show (0 : ℝ) < k by exact_mod_cast hk) hm (by exact_mod_cast hd) hcap
  rw [Real.sqrt_mul (Nat.cast_nonneg k)] at hx
  convert hx using 1
  ring

end OMA.A396911

namespace OMA.A396911

private theorem sqrt_ratio_le_three_halves {k v : ℝ} (hk : 0 < k) (hv : v ≤ k) :
    √(1 + v / k) ≤ 3 / 2 := by
  have h : v / k ≤ 1 := (div_le_iff₀ hk).2 (by linarith)
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

private theorem sqrt_ratio_decrease {k l v : ℝ} (hk : 0 < k) (hkl : k ≤ l)
    (hv : 0 ≤ v) (hvk : v ≤ k) :
    v * (l - k) / (3 * k * l) ≤ √(1 + v / k) - √(1 + v / l) := by
  let P := √(1 + v / k)
  let Q := √(1 + v / l)
  have hl := hk.trans_le hkl
  have hP : P ^ 2 = 1 + v / k := Real.sq_sqrt (by positivity)
  have hQ : Q ^ 2 = 1 + v / l := Real.sq_sqrt (by positivity)
  have hPQ : Q ≤ P := Real.sqrt_le_sqrt (add_le_add_right (div_le_div_of_nonneg_left hv hk hkl) 1)
  have hsum : P + Q ≤ 3 := by
    have h₁ := sqrt_ratio_le_three_halves hk hvk
    have h₂ := sqrt_ratio_le_three_halves hl (hvk.trans hkl)
    change P ≤ 3 / 2 at h₁
    change Q ≤ 3 / 2 at h₂
    linarith
  have he : (P - Q) * (P + Q) * (k * l) = v * (l - k) := by
    rw [show (P - Q) * (P + Q) = v / k - v / l by nlinarith only [hP, hQ]]
    field_simp [hk.ne', hl.ne']
  change v * (l - k) / (3 * k * l) ≤ P - Q
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ = (P - Q) * (P + Q) * (k * l) := he.symm
    _ ≤ (P - Q) * 3 * (k * l) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hPQ)) (by positivity)
    _ = _ := by ring

private theorem radial_ratio_gain {k l d D : ℝ} (hk : 0 < k) (hkl : k ≤ l)
    (hd : 0 ≤ d) (hdD : d ≤ D) (hDk : D ≤ k) :
    (D ^ 2 - d ^ 2) * (l - k) / (27 * k * l) ≤
      (D - d) / (√(1 + D / l) + √(1 + d / l)) -
      (D - d) / (√(1 + D / k) + √(1 + d / k)) := by
  have hl := hk.trans_le hkl
  have hdK := hdD.trans hDk
  have hD := hd.trans hdD
  let S := √(1 + D / k) + √(1 + d / k)
  let T := √(1 + D / l) + √(1 + d / l)
  have hS : 0 < S := by dsimp [S]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hS' : S ≤ 3 := by
    dsimp [S]
    linarith [sqrt_ratio_le_three_halves hk hDk, sqrt_ratio_le_three_halves hk hdK]
  have hT' : T ≤ 3 := by
    dsimp [T]
    linarith [sqrt_ratio_le_three_halves hl (hDk.trans hkl), sqrt_ratio_le_three_halves hl (hdK.trans hkl)]
  have hST : S * T ≤ 9 := by
    have h := mul_le_mul hS' hT' hT.le (by norm_num : (0 : ℝ) ≤ 3)
    norm_num at h
    exact h
  have hgap : (D + d) * (l - k) / (3 * k * l) ≤ S - T := by
    have h := add_le_add (sqrt_ratio_decrease hk hkl hD hDk) (sqrt_ratio_decrease hk hkl hd hdK)
    rw [← add_div, ← add_mul] at h
    dsimp [S, T]
    linarith
  have hgap₀ : 0 ≤ (D + d) * (l - k) / (3 * k * l) :=
    div_nonneg (mul_nonneg (add_nonneg hD hd) (sub_nonneg.mpr hkl)) (by positivity)
  have hnum : 0 ≤ (D - d) * (S - T) :=
    mul_nonneg (sub_nonneg.mpr hdD) (hgap₀.trans hgap)
  change _ ≤ (D - d) / T - (D - d) / S
  calc
    _ = (D - d) * ((D + d) * (l - k) / (3 * k * l)) / 9 := by
      field_simp [hk.ne', hl.ne']
      ring
    _ ≤ (D - d) * (S - T) / 9 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hdD)) (by norm_num)
    _ ≤ (D - d) * (S - T) / (S * T) := div_le_div_of_nonneg_left hnum (mul_pos hS hT) hST
    _ = _ := by field_simp [hS.ne', hT.ne']

/-- A quantitative forward-gap increment that retains the radial gain. -/
theorem forward_gap_increment_radial {k l d D c C : ℝ} (hk : 0 < k) (hkl : k ≤ l)
    (hd : 0 ≤ d) (hdD : d ≤ D) (hDk : D ≤ k) (hC : 0 ≤ C) (hcC : c ≤ C) :
    forwardGap k d D c C + 2 * (C - c) * (l - k) +
      2 * C * ((D ^ 2 - d ^ 2) * (l - k) / (27 * k * l)) ≤ forwardGap l d D c C := by
  have hl := hk.trans_le hkl
  have hD := hd.trans hdD
  have h := radial_ratio_gain hk hkl hd hdD hDk
  rw [← sqrt_product_diff hl hd hD, ← sqrt_product_diff hk hd hD] at h
  have hr := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * C)
  have ha := mul_le_mul_of_nonneg_left (sqrt_product_increment hk.le hkl hd)
    (by linarith : 0 ≤ 2 * (C - c))
  unfold forwardGap
  nlinarith only [hr, ha]

private theorem same_offset_loss {k d c : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (hdk : d ≤ k) (hc : 0 ≤ c) :
    (2 * k + d - 2 * √(k * (k + d)) * c) - (2 * k - d - 2 * √(k * (k - d)) * c) ≤
      2 * d * (1 - c) := by
  let P := √(k * (k + d))
  let Q := √(k * (k - d))
  have hP₀ : 0 ≤ P := Real.sqrt_nonneg _
  have hQ₀ : 0 ≤ Q := Real.sqrt_nonneg _
  have hP : P ^ 2 = k * (k + d) := Real.sq_sqrt (by positivity)
  have hQ : Q ^ 2 = k * (k - d) := Real.sq_sqrt (mul_nonneg hk.le (sub_nonneg.mpr hdk))
  have hR : Q ≤ P := by
    apply (sq_le_sq₀ hQ₀ hP₀).mp
    nlinarith [mul_nonneg hk.le hd]
  have hprod : P * Q ≤ k ^ 2 := by
    apply (sq_le_sq₀ (mul_nonneg hP₀ hQ₀) (sq_nonneg k)).mp
    rw [mul_pow, hP, hQ]
    nlinarith [sq_nonneg (k * d)]
  have hsum : P + Q ≤ 2 * k := by
    apply (sq_le_sq₀ (add_nonneg hP₀ hQ₀) (by positivity)).mp
    nlinarith
  have hdiff : d ≤ P - Q := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * k)).mp
    calc
      _ = (P + Q) * (P - Q) := by nlinarith
      _ ≤ (2 * k) * (P - Q) := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hR)
  have h := mul_le_mul_of_nonneg_right hdiff hc
  change (2 * k + d - 2 * P * c) - (2 * k - d - 2 * Q * c) ≤ _
  nlinarith

/-- After one full step of `D`, the retained radial and angular gains exclude
the backward point at the earlier offset `d` if they exceed its possible advantage. -/
theorem previous_backward_beaten {t k d D c C : ℝ} (ht : 0 < t) (hk : t + D ≤ k)
    (hd : 0 ≤ d) (hdD : d ≤ D) (hDt : D ≤ t) (hc : 0 ≤ c) (hcC : c ≤ C)
    (hzero : forwardGap t d D c C = 0)
    (hgain : 2 * d * (1 - c) < 2 * (C - c) * D +
      2 * C * ((D ^ 2 - d ^ 2) * D / (27 * t * (t + D)))) :
    2 * k + D - 2 * √(k * (k + D)) * C < 2 * k - d - 2 * √(k * (k - d)) * c := by
  have hD := hd.trans hdD
  have htD : t ≤ t + D := by linarith
  have hC := hc.trans hcC
  have hl : 0 < t + D := ht.trans_le htD
  have h := forward_gap_increment_radial ht htD hd hdD hDt hC hcC
  rw [hzero, add_sub_cancel_left, zero_add] at h
  have hmono : forwardGap (t + D) d D c C ≤ forwardGap k d D c C := by
    have h := forward_gap_increment hl hk hd hdD hC hcC
    have hnonneg : 0 ≤ 2 * (C - c) * (k - (t + D)) := by
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hcC)) (sub_nonneg.mpr hk)
    linarith
  have hk₀ := hl.trans_le hk
  have hdK := hdD.trans (hDt.trans (htD.trans hk))
  have hloss := same_offset_loss hk₀ hd hdK hc
  have hstrict := (hgain.trans_le h).trans_le hmono
  unfold forwardGap at hstrict
  linarith

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

/-- On the range needed for a plateau, the next Fibonacci point is
at squared distance less than five. -/
theorem plateau_forward_under_five {m : ℕ} (hm : 16 ≤ m) {u : ℝ}
    (hlo : 37 / 100 ≤ u) (hhi : u ≤ 101 / 100)
    (hshort : (Nat.fib m : ℝ) ≤ 6 / 1000 * (u * referenceRadius m)) :
    stepModel (u * referenceRadius m) m < 5 := by
  have hu : 0 < u := by linarith
  have hk : 0 < u * referenceRadius m := mul_pos hu (reference_pos m)
  have h := (forward_model_close hk hm hshort).2
  rw [baseline_at_reference hu] at h
  have hq : φ⁻¹ / u ≤ (619 / 1000 : ℝ) / (37 / 100) :=
    (div_le_div_of_nonneg_right golden_inv_le hu.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlo)
  have hφ : φ ≤ (1619 / 1000 : ℝ) := by
    have hs : √5 ≤ (2238 / 1000 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    unfold Real.goldenRatio
    linarith
  have hφu := mul_le_mul hφ hhi hu.le (by norm_num)
  have hs : (2236 / 1000 : ℝ) ≤ √5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hp : Real.pi / √5 ≤ (1406 / 1000 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    linarith [Real.pi_lt_d20]
  calc
    _ ≤ (251 / 250 : ℝ) * (Real.pi / √5 * (φ⁻¹ / u + φ * u)) := h
    _ ≤ (251 / 250 : ℝ) * ((1406 / 1000) * ((619 / 1000) / (37 / 100) + (1619 / 1000) * (101 / 100))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hp (add_le_add hq hφu) (by positivity) (by norm_num)) (by norm_num)
    _ < _ := by norm_num

theorem forward_radial_lower {k d : ℝ} (hk : 0 < k) (hd : 0 ≤ d) :
    d ^ 2 / (4 * k + 2 * d) ≤ (√(k + d) - √k) ^ 2 := by
  let A := √(k + d)
  let B := √k
  have hA : A ^ 2 = k + d := Real.sq_sqrt (by positivity)
  have hB : B ^ 2 = k := Real.sq_sqrt hk.le
  have hZ : (A + B) ^ 2 ≤ 4 * k + 2 * d := by nlinarith [sq_nonneg (A - B)]
  have hPos : 0 < (A + B) ^ 2 := by
    change 0 < (√(k + d) + √k) ^ 2
    positivity
  have hRadial : (A - B) ^ 2 = d ^ 2 / (A + B) ^ 2 := by
    apply (eq_div_iff hPos.ne').2
    rw [← mul_pow, show (A - B) * (A + B) = d by nlinarith]
  change _ ≤ (A - B) ^ 2
  rw [hRadial]
  exact div_le_div_of_nonneg_left (sq_nonneg d) hPos hZ

/-- A point at any signed index offset of magnitude at least `d` is at
least as far radially as the forward point at offset `d`. -/
theorem radial_distance_at_least {k j d : ℝ} (hk : 0 ≤ k) (hj : 0 ≤ j) (hd : 0 ≤ d)
    (hfar : d ≤ |j - k|) : (√(k + d) - √k) ^ 2 ≤ (√j - √k) ^ 2 := by
  have hfor : 0 ≤ √(k + d) - √k := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  by_cases hkj : k ≤ j
  · rw [abs_of_nonneg (sub_nonneg.mpr hkj)] at hfar
    have h := sub_le_sub_right (Real.sqrt_le_sqrt (by linarith : k + d ≤ j)) (√k)
    exact (sq_le_sq₀ hfor (hfor.trans h)).2 h
  · have hjk : j ≤ k := le_of_not_ge hkj
    rw [abs_of_nonpos (sub_nonpos.mpr hjk)] at hfar
    have hkjd : j ≤ k - d := by linarith
    have hk' : 0 ≤ k - d := hj.trans hkjd
    let P := √(k + d)
    let Q := √(k - d)
    have hP : P ^ 2 = k + d := Real.sq_sqrt (by positivity)
    have hQ : Q ^ 2 = k - d := Real.sq_sqrt hk'
    have hprod : P * Q ≤ k := by
      apply (sq_le_sq₀ (by dsimp [P, Q]; positivity) hk).mp
      rw [mul_pow, hP, hQ]
      nlinarith [sq_nonneg d]
    have hsum : P + Q ≤ 2 * √k := by
      apply (sq_le_sq₀ (by dsimp [P, Q]; positivity) (by positivity)).mp
      nlinarith [Real.sq_sqrt hk]
    have h := Real.sqrt_le_sqrt hkjd
    change √j ≤ Q at h
    have hdiff : P - √k ≤ √k - √j := by linarith
    have hright : 0 ≤ √k - √j := sub_nonneg.mpr (Real.sqrt_le_sqrt hjk)
    rw [show (√j - √k) ^ 2 = (√k - √j) ^ 2 by ring]
    exact (sq_le_sq₀ hfor hright).2 hdiff

theorem far_offset_distance_lower {k j : ℕ} {d : ℝ} (hk : 0 < k) (hd : 0 ≤ d)
    (hfar : d ≤ |(j : ℝ) - k|) : d ^ 2 / (4 * k + 2 * d) ≤ sqDist (pt k) (pt j) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [squared_distance_radial_angular]
  exact (forward_radial_lower hkR hd).trans
    ((radial_distance_at_least hkR.le (by positivity) hd hfar).trans (le_add_of_nonneg_right (by positivity)))

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

private theorem fibCos_half_le {m : ℕ} (hm : 16 ≤ m) : 1 / 2 ≤ fibCos m := by
  let x := Real.pi * (φ⁻¹) ^ m
  have hx : 0 ≤ x := by positivity
  have hs := (fibonacci_sine_square_close hm).2
  have hsq := (sq_le_sq₀ hx (by norm_num : (0 : ℝ) ≤ 1 / 500)).2 (fibonacci_angle_small hm)
  change (1 / 2 : ℝ) ≤ 1 - 2 * Real.sin x ^ 2
  change Real.sin x ^ 2 ≤ x ^ 2 at hs
  linarith

private theorem backward_loss_bound {m : ℕ} (hm : 16 ≤ m) :
    2 * (Nat.fib m : ℝ) * (1 - fibCos m) ≤
      (1000001 / 1000000) * (4 * (Real.pi * (φ⁻¹) ^ m) ^ 2 * (φ ^ m / √5)) := by
  let x := Real.pi * (φ⁻¹) ^ m
  let G := φ ^ m / √5
  have hf : (Nat.fib m : ℝ) ≤ (1000001 / 1000000) * G := (fib_relative_bounds hm).2
  have hs : Real.sin x ^ 2 ≤ x ^ 2 := (fibonacci_sine_square_close hm).2
  have h := mul_le_mul hf hs (sq_nonneg _) (by positivity : 0 ≤ (1000001 / 1000000 : ℝ) * G)
  change 2 * (Nat.fib m : ℝ) * (1 - (1 - 2 * Real.sin x ^ 2)) ≤ (1000001 / 1000000) * (4 * x ^ 2 * G)
  nlinarith only [h]

private theorem previous_step_angular_gain {m : ℕ} (hm : 16 ≤ m) :
    (999 / 1000 : ℝ) * (4 * (Real.pi * (φ⁻¹) ^ m) ^ 2 * (φ ^ m / √5)) ≤
      2 * (fibCos (m + 1) - fibCos m) * (Nat.fib (m + 1) : ℝ) := by
  let x := Real.pi * (φ⁻¹) ^ m
  let q := φ⁻¹
  let G := φ ^ m / √5
  let D : ℝ := Nat.fib (m + 1)
  let e : ℝ := 99999 / 100000 - q ^ 2
  have hq₀ : 0 ≤ q := by positivity
  have hq := (sq_le_sq₀ hq₀ (by norm_num : (0 : ℝ) ≤ 619 / 1000)).2 golden_inv_le
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hφq : φ * q = 1 := mul_inv_cancel₀ Real.goldenRatio_ne_zero
  have hφq₂ : φ * q ^ 2 = q := by rw [pow_two, ← mul_assoc, hφq, one_mul]
  have hdiff : φ - q = 1 := by dsimp [q]; rw [Real.inv_goldenRatio]; linarith [Real.goldenRatio_add_goldenConj]
  have hφ : φ < 2 := Real.goldenRatio_lt_two
  have heφ : e * φ = (99999 / 100000 : ℝ) * φ - q := by dsimp [e]; nlinarith only [hφq₂]
  have hconst : (999 / 1000 : ℝ) ≤ (999999 / 1000000) * (e * φ) := by rw [heφ]; linarith
  have hD : (999999 / 1000000 : ℝ) * (φ * G) ≤ D := by
    have hG : φ ^ (m + 1) / √5 = φ * G := by dsimp [G]; rw [pow_succ]; ring
    rw [← hG]
    exact (fib_relative_bounds (show 16 ≤ m + 1 by omega)).1
  have heD : (999 / 1000 : ℝ) * G ≤ e * D := by
    have hl := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ G)
    have hu := mul_le_mul_of_nonneg_left hD he
    nlinarith only [hl, hu]
  have hsin₁ : (99999 / 100000 : ℝ) * x ^ 2 ≤ Real.sin x ^ 2 := (fibonacci_sine_square_close hm).1
  have hsin₂ : Real.sin (x * q) ^ 2 ≤ (x * q) ^ 2 := by
    simpa only [x, q, pow_succ, mul_assoc] using (fibonacci_sine_square_close (show 16 ≤ m + 1 by omega)).2
  have hs : e * x ^ 2 ≤ Real.sin x ^ 2 - Real.sin (x * q) ^ 2 := by dsimp [e]; nlinarith only [hsin₁, hsin₂]
  have h₁ := mul_le_mul_of_nonneg_right heD (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ D)
  have hc : fibCos (m + 1) = 1 - 2 * Real.sin (x * q) ^ 2 := by simp only [fibCos, x, q, pow_succ, mul_assoc]
  change (999 / 1000 : ℝ) * (4 * x ^ 2 * G) ≤ 2 * (fibCos (m + 1) - (1 - 2 * Real.sin x ^ 2)) * D
  rw [hc]
  nlinarith only [h₁, h₂]

private theorem previous_step_radial_gain {m : ℕ} (hm : 16 ≤ m) {t : ℝ}
    (ht₀ : (99 / 100) * referenceRadius m ≤ t) (ht₁ : t ≤ (101 / 100) * referenceRadius m) :
    (1 / 100 : ℝ) * (4 * (Real.pi * (φ⁻¹) ^ m) ^ 2 * (φ ^ m / √5)) ≤
      2 * fibCos (m + 1) * ((((Nat.fib (m + 1) : ℝ) ^ 2 - (Nat.fib m : ℝ) ^ 2) * Nat.fib (m + 1)) /
        (27 * t * (t + Nat.fib (m + 1)))) := by
  let K := referenceRadius m
  let x := Real.pi * (φ⁻¹) ^ m
  let G := φ ^ m / √5
  let d : ℝ := Nat.fib m
  let D : ℝ := Nat.fib (m + 1)
  have hK : 0 < K := reference_pos m
  have ht : 0 < t := lt_of_lt_of_le (by positivity) ht₀
  have hG : 0 < G := by positivity
  have hx : 0 ≤ x := by positivity
  have hD₀ : 0 ≤ D := by positivity
  have hd₀ : 0 ≤ d := by positivity
  have hd : d ≤ (1000001 / 1000000 : ℝ) * G := (fib_relative_bounds hm).2
  have hD₁ := (fib_relative_bounds (show 16 ≤ m + 1 by omega)).1
  have hD₂ : (999999 / 1000000 : ℝ) * (φ * G) ≤ D := by
    have hG' : φ ^ (m + 1) / √5 = φ * G := by dsimp [G]; rw [pow_succ]; ring
    rw [← hG']
    exact hD₁
  have hφ : (8 / 5 : ℝ) ≤ φ := by
    have hs : (11 / 5 : ℝ) ≤ √5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    unfold Real.goldenRatio
    linarith
  have hG_D : (3 / 2 : ℝ) * G ≤ D := by
    have h := mul_le_mul_of_nonneg_right hφ hG.le
    linarith
  have hdD : d ≤ (3 / 4) * D := by linarith
  have hDpos : G ≤ D := by linarith
  have hDsmall : D ≤ (6 / 1000 : ℝ) * ((99 / 100) * K) := fib_next_small_at_reference hm le_rfl
  have hDfrac : (39 / 10 : ℝ) * x ≤ D / K := by
    rw [fibonacci_next_baseline, mul_assoc 4 Real.pi] at hD₁
    change (999999 / 1000000 : ℝ) * (K * (4 * x)) ≤ D at hD₁
    apply (le_div_iff₀ hK).2
    nlinarith [mul_nonneg hx hK.le]
  have hdSq := (sq_le_sq₀ hd₀ (by positivity)).2 hdD
  have hdiff : D ^ 2 / 3 ≤ D ^ 2 - d ^ 2 := by nlinarith [sq_nonneg D]
  have htD : 0 < t + D := by positivity
  have hden : 27 * t * (t + D) ≤ 108 * K ^ 2 := by
    have hT : t ≤ 2 * K := by linarith
    have hTD : t + D ≤ 2 * K := by linarith
    have h := mul_le_mul hT hTD htD.le (by positivity)
    nlinarith only [h]
  have hDfracSq := (sq_le_sq₀ (by positivity) (div_nonneg hD₀ hK.le)).2 hDfrac
  have hscaled := mul_le_mul hDfracSq hDpos hG.le (sq_nonneg _)
  have hcos := fibCos_half_le (show 16 ≤ m + 1 by omega)
  change (1 / 100 : ℝ) * (4 * x ^ 2 * G) ≤ 2 * fibCos (m + 1) * ((D ^ 2 - d ^ 2) * D / (27 * t * (t + D)))
  calc
    _ ≤ (((39 / 10 : ℝ) * x) ^ 2 * G) / 324 := by nlinarith [mul_nonneg (sq_nonneg x) hG.le]
    _ ≤ ((D / K) ^ 2 * D) / 324 := div_le_div_of_nonneg_right hscaled (by norm_num)
    _ = (D ^ 2 / 3 * D) / (108 * K ^ 2) := by rw [div_pow]; field_simp [hK.ne']; ring
    _ ≤ ((D ^ 2 - d ^ 2) * D) / (108 * K ^ 2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff hD₀) (by positivity)
    _ ≤ ((D ^ 2 - d ^ 2) * D) / (27 * t * (t + D)) := by
      exact div_le_div_of_nonneg_left (mul_nonneg ((by positivity : 0 ≤ D ^ 2 / 3).trans hdiff) hD₀) (by positivity) hden
    _ ≤ _ := le_mul_of_one_le_left (by exact div_nonneg (mul_nonneg ((by positivity : 0 ≤ D ^ 2 / 3).trans hdiff) hD₀) (by positivity)) (by linarith)

/-- A full step beyond the transition excludes the preceding backward offset. -/
theorem fibonacci_previous_backward_excluded {m k : ℕ} {t : ℝ} (hm : 16 ≤ m)
    (ht₀ : (99 / 100) * referenceRadius m ≤ t) (ht₁ : t ≤ (101 / 100) * referenceRadius m)
    (hzero : stepModel t m = stepModel t (m + 1)) (hk : t + (Nat.fib (m + 1) : ℝ) ≤ k) :
    sqDist (pt k) (pt (k + Nat.fib (m + 1))) < sqDist (pt k) (pt (k - Nat.fib m)) := by
  have hK := reference_pos m
  have ht : 0 < t := lt_of_lt_of_le (by positivity) ht₀
  have hdD : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_le_fib_succ
  have hDsmall : (Nat.fib (m + 1) : ℝ) ≤ (6 / 1000 : ℝ) * ((99 / 100) * referenceRadius m) :=
    fib_next_small_at_reference hm le_rfl
  have hDt : (Nat.fib (m + 1) : ℝ) ≤ t := by linarith
  have hdN : Nat.fib m ≤ k := hdD.trans (by exact_mod_cast (show (Nat.fib (m + 1) : ℝ) ≤ k by linarith))
  have hG : 0 < φ ^ m / √5 := by positivity
  have hx : 0 < Real.pi * (φ⁻¹) ^ m := by positivity
  have hA : 0 < 4 * (Real.pi * (φ⁻¹) ^ m) ^ 2 * (φ ^ m / √5) := by positivity
  have hpos : 0 ≤ fibCos m := by linarith [fibCos_half_le hm]
  have hcos : fibCos m ≤ fibCos (m + 1) := (fibCos_order hm).2.le
  have hgap : forwardGap t (Nat.fib m) (Nat.fib (m + 1)) (fibCos m) (fibCos (m + 1)) = 0 := by
    rw [← model_gap_eq ht.le, hzero, sub_self]
  have h := previous_backward_beaten ht hk (Nat.cast_nonneg (Nat.fib m))
    (by exact_mod_cast hdD) hDt hpos hcos hgap (by
      linarith only [backward_loss_bound hm, previous_step_angular_gain hm, previous_step_radial_gain hm ht₀ ht₁, hA])
  rw [← step_model_registered_distance k (m + 1) (by omega), step_model_as_cosine (by positivity),
    squared_distance, Nat.cast_sub hdN]
  have hdiff : ((k : ℝ) - Nat.fib m) - k = -(Nat.fib m : ℝ) := by ring
  rw [hdiff, neg_mul, Real.cos_neg, fibCos_eq m (by omega), Real.sqrt_mul (Nat.cast_nonneg k)]
  rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_mul (Nat.cast_nonneg k)] at h
  convert h using 1
  ring

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

private theorem phi_bounds : (1618 / 1000 : ℝ) ≤ φ ∧ φ ≤ 1619 / 1000 := by
  have hs₁ : (2236 / 1000 : ℝ) ≤ √5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs₂ : √5 ≤ (2238 / 1000 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  unfold Real.goldenRatio
  constructor <;> linarith

private theorem pi_sqrt_five_lower : (7 / 5 : ℝ) ≤ Real.pi / √5 := by
  have hs : √5 ≤ (2238 / 1000 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  apply (le_div_iff₀ (by positivity)).2
  linarith [Real.pi_gt_d20]

private theorem phi_inverse_lower : (617 / 1000 : ℝ) ≤ φ⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ Real.goldenRatio_pos).2
  linarith [phi_bounds.2]

private theorem reference_add (m i : ℕ) :
    referenceRadius (m + i) = (φ ^ i) ^ 2 * referenceRadius m := by
  unfold referenceRadius
  rw [pow_add, mul_pow]
  ring

private theorem reference_prev {m : ℕ} (hm : 1 ≤ m) :
    referenceRadius (m - 1) = (φ⁻¹) ^ 2 * referenceRadius m := by
  conv_rhs => rw [← show m - 1 + 1 = m by omega, reference_add, pow_one, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_pow, one_mul]

private theorem current_step_short {m : ℕ} (hm : 17 ≤ m) {k : ℝ}
    (hk : (99 / 100) * referenceRadius (m - 1) ≤ k) : (Nat.fib m : ℝ) ≤ (6 / 1000) * k := by
  have hh := fib_next_small_at_reference (m := m - 1) (show 16 ≤ m - 1 by omega) (u := 99 / 100) le_rfl
  rw [show m - 1 + 1 = m by omega] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hk (by norm_num))

private theorem two_later_step_short {m : ℕ} (hm : 17 ≤ m) {k : ℝ}
    (hk : (99 / 100) * referenceRadius (m - 1) ≤ k) : (Nat.fib (m + 2) : ℝ) ≤ (2 / 100) * k := by
  let G := φ ^ m / √5
  have hG : 0 ≤ G := by positivity
  have h₁ : (999999 / 1000000 : ℝ) * G ≤ Nat.fib m := (fib_relative_bounds (by omega : 16 ≤ m)).1
  have h₂ := (fib_relative_bounds (by omega : 16 ≤ m + 2)).2
  rw [show φ ^ (m + 2) / √5 = φ ^ 2 * G by dsimp [G]; rw [pow_add]; ring] at h₂
  have hp : φ ^ 2 ≤ (5 / 3 : ℝ) ^ 2 :=
    (sq_le_sq₀ Real.goldenRatio_pos.le (by norm_num)).mpr (by linarith [phi_bounds.2])
  have h := mul_le_mul_of_nonneg_right hp hG
  have h₃ : (Nat.fib (m + 2) : ℝ) ≤ (10 / 3) * Nat.fib m := by nlinarith only [h₁, h₂, h, hG]
  have hs := mul_le_mul_of_nonneg_left (current_step_short hm hk) (by norm_num : (0 : ℝ) ≤ 10 / 3)
  linarith

theorem plateau_next_distance_under_five {m k : ℕ} (hm : 17 ≤ m)
    (hl : (99 / 100) * referenceRadius (m - 1) ≤ (k : ℝ))
    (hu : (k : ℝ) ≤ (101 / 100) * referenceRadius m) : sqDist (pt k) (pt (k + Nat.fib m)) < 5 := by
  let K := referenceRadius m
  let u : ℝ := k / K
  have hK : 0 < K := reference_pos m
  have he : u * K = k := div_mul_cancel₀ _ hK.ne'
  have hq : (38 / 100 : ℝ) ≤ (φ⁻¹) ^ 2 := by
    have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 617 / 1000) (by positivity)).2 phi_inverse_lower
    exact (show (38 / 100 : ℝ) ≤ (617 / 1000 : ℝ) ^ 2 by norm_num).trans h
  have hlo : (37 / 100 : ℝ) ≤ u := by
    apply (le_div_iff₀ hK).2
    rw [reference_prev (by omega : 1 ≤ m)] at hl
    have h := mul_le_mul_of_nonneg_right hq hK.le
    nlinarith only [h, hl, hK.le]
  have hhi : u ≤ (101 / 100 : ℝ) := (div_le_iff₀ hK).2 hu
  have hshort : (Nat.fib m : ℝ) ≤ 6 / 1000 * (u * referenceRadius m) := by
    rw [show u * referenceRadius m = (k : ℝ) from he]
    exact current_step_short hm hl
  have h := plateau_forward_under_five (by omega : 16 ≤ m) hlo hhi hshort
  rw [show u * referenceRadius m = (k : ℝ) from he, step_model_registered_distance k m (by omega)] at h
  exact h

private theorem radial_reference_factor (m i : ℕ) :
    (φ ^ (m + i) / √5) ^ 2 = 4 * referenceRadius m * (Real.pi / √5) * (φ⁻¹ * (φ ^ i) ^ 2) := by
  have hs : 0 < √(5 : ℝ) := by positivity
  unfold referenceRadius
  rw [pow_add]
  field_simp [hs.ne', Real.pi_pos.ne', Real.goldenRatio_ne_zero]

/-- An offset of at least `F_(m+2)` has squared distance above five. -/
theorem long_offset_distance_gt_five {m k j : ℕ} (hm : 17 ≤ m)
    (hl : (99 / 100) * referenceRadius (m - 1) ≤ (k : ℝ))
    (hu : (k : ℝ) ≤ (101 / 100) * referenceRadius m)
    (hfar : (Nat.fib (m + 2) : ℝ) ≤ |(j : ℝ) - k|) : 5 < sqDist (pt k) (pt j) := by
  let K := referenceRadius m
  let D : ℝ := Nat.fib (m + 2)
  have hK : 0 < K := reference_pos m
  have hk : 0 < (k : ℝ) := (mul_pos (by norm_num) (reference_pos (m - 1))).trans_le hl
  have hD : 0 ≤ D := by positivity
  have hsmall : D ≤ (2 / 100 : ℝ) * k := two_later_step_short hm hl
  have hden : 4 * (k : ℝ) + 2 * D ≤ (40804 / 10000 : ℝ) * K := by linarith
  have hphi : (8 / 5 : ℝ) ≤ φ := by linarith [phi_bounds.1]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 5) hphi 3
  have hp := mul_le_mul pi_sqrt_five_lower hpow (by norm_num) (by positivity : 0 ≤ Real.pi / √5)
  have hP := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (999998 / 1000000 : ℝ) * (4 * K))
  have hF := (fib_square_bounds (show 16 ≤ m + 2 by omega)).1
  rw [radial_reference_factor] at hF
  have he : φ⁻¹ * (φ ^ 2) ^ 2 = φ ^ 3 := by field_simp [Real.goldenRatio_ne_zero]
  rw [he] at hF
  have hnum : 5 * (4 * (k : ℝ) + 2 * D) < D ^ 2 := by
    change _ ≤ D ^ 2 at hF
    nlinarith only [hF, hP, hden, hK]
  have hfrac : (5 : ℝ) < D ^ 2 / (4 * (k : ℝ) + 2 * D) := (lt_div_iff₀ (by positivity)).2 hnum
  exact hfrac.trans_le (far_offset_distance_lower (by exact_mod_cast hk) hD hfar)

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

private def indexOffset (k j : ℕ) : ℕ := max k j - min k j

private noncomputable def registeredAngle (k j : ℕ) : ℝ := Real.pi * (((j : ℝ) - k) * (2 - φ))

private theorem indexOffset_cast (k j : ℕ) : (indexOffset k j : ℝ) = |(j : ℝ) - k| := by
  rcases le_total k j with h | h
  · have hh : (k : ℝ) ≤ j := by exact_mod_cast h
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    simp [indexOffset, max_eq_right h, min_eq_left h, Nat.cast_sub h]
  · have hh : (j : ℝ) ≤ k := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    simp [indexOffset, max_eq_left h, min_eq_right h, Nat.cast_sub h]

private theorem angle_gap_squared {k j n : ℕ} (hn : 15 ≤ n + 1) (hd : 0 < indexOffset k j)
    (hnear : indexOffset k j < Nat.fib (n + 4)) (hhigh : indexOffset k j ≠ Nat.fib (n + 3))
    (hlow : indexOffset k j ≠ Nat.fib (n + 2)) :
    (99999 / 100000 : ℝ) * (Real.pi * (φ⁻¹) ^ (n + 1)) ^ 2 ≤ Real.sin (registeredAngle k j) ^ 2 := by
  let d := indexOffset k j
  let x := Real.pi * (φ⁻¹) ^ (n + 1)
  have h := fibonacci_angle_sin_gap n (d : ℤ) (by exact_mod_cast hd)
    (by exact_mod_cast hnear) (by exact_mod_cast hhigh) (by exact_mod_cast hlow)
  rw [abs_of_neg Real.goldenConj_neg, ← Real.inv_goldenRatio, Int.cast_natCast] at h
  have hx : 0 ≤ x := by positivity
  have hsmall : x ≤ 1 / 400 := fibonacci_angle_small_from15 hn
  have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_d2])
  have hsq := (sq_le_sq₀ hsin (abs_nonneg _)).mpr h
  have habs : |Real.sin (registeredAngle k j)| = |Real.sin (Real.pi * ((d : ℝ) * (2 - φ)))| := by
    rcases le_total k j with hkj | hjk
    · simp [registeredAngle, d, indexOffset, max_eq_right hkj, min_eq_left hkj, Nat.cast_sub hkj]
    · have he : registeredAngle k j = -(Real.pi * ((d : ℝ) * (2 - φ))) := by
        simp [registeredAngle, d, indexOffset, max_eq_left hjk, min_eq_right hjk, Nat.cast_sub hjk]
        ring
      rw [he, Real.sin_neg, abs_neg]
  rw [← habs, sq_abs] at hsq
  exact (fibonacci_sine_square_close_from15 hn).1.trans hsq

private theorem root_product_near {k j : ℕ} (h : (indexOffset k j : ℝ) ≤ (2 / 100) * k) :
    (98 / 100 : ℝ) * k ≤ Real.sqrt k * Real.sqrt j := by
  rw [indexOffset_cast] at h
  have hj : (98 / 100 : ℝ) * k ≤ j := by linarith [neg_le_abs ((j : ℝ) - k)]
  rw [← Real.sqrt_mul (Nat.cast_nonneg k)]
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  have h' := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg k)
  nlinarith only [h', sq_nonneg (k : ℝ)]

private theorem angular_contribution_lower {k j : ℕ} {x : ℝ}
    (hclose : (indexOffset k j : ℝ) ≤ (2 / 100) * k)
    (hs : (99999 / 100000 : ℝ) * x ^ 2 ≤ Real.sin (registeredAngle k j) ^ 2) :
    (97 / 100 : ℝ) * (4 * k * x ^ 2) ≤ 4 * Real.sqrt k * Real.sqrt j * Real.sin (registeredAngle k j) ^ 2 := by
  have h := mul_le_mul (root_product_near hclose) hs (by positivity)
    (by positivity : 0 ≤ Real.sqrt k * Real.sqrt j)
  nlinarith only [h, mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]

private theorem angular_reference_factor (n i : ℕ) :
    4 * referenceRadius (n + i) * (Real.pi * (φ⁻¹) ^ n) ^ 2 = (Real.pi / √5) * φ ^ (2 * i + 1) := by
  have hs : 0 < √(5 : ℝ) := by positivity
  have hp : 0 < φ ^ n := by positivity
  have he : φ ^ (2 * i + 1) = φ * (φ ^ i) ^ 2 := by rw [pow_succ, two_mul, pow_add]; ring
  rw [he]
  unfold referenceRadius
  rw [pow_add, inv_pow]
  field_simp [hs.ne', hp.ne', Real.pi_pos.ne']

/-- Short offsets away from the two Fibonacci exceptions are too far. -/
theorem short_nonfib_distance_gt_five {m k j : ℕ} (hm : 17 ≤ m)
    (hl : (99 / 100) * referenceRadius (m - 1) ≤ (k : ℝ))
    (hd : 0 < indexOffset k j) (hnear : indexOffset k j < Nat.fib (m + 1))
    (h₁ : indexOffset k j ≠ Nat.fib m) (h₂ : indexOffset k j ≠ Nat.fib (m - 1)) :
    5 < sqDist (pt k) (pt j) := by
  let K := referenceRadius m
  let x := Real.pi * (φ⁻¹) ^ (m - 2)
  have hdNat : indexOffset k j ≤ Nat.fib (m + 2) := hnear.le.trans Nat.fib_le_fib_succ
  have hclose := (show (indexOffset k j : ℝ) ≤ Nat.fib (m + 2) by exact_mod_cast hdNat).trans
    (two_later_step_short hm hl)
  have hg₁ : m - 3 + 1 = m - 2 := by omega
  have hg₂ : m - 3 + 2 = m - 1 := by omega
  have hg₃ : m - 3 + 3 = m := by omega
  have hg₄ : m - 3 + 4 = m + 1 := by omega
  have hsin : (99999 / 100000 : ℝ) * x ^ 2 ≤ Real.sin (registeredAngle k j) ^ 2 := by
    have h := angle_gap_squared (n := m - 3) (by omega) hd
      (by rwa [hg₄]) (by rwa [hg₃]) (by rwa [hg₂])
    simpa only [hg₁, x] using h
  have hangular := angular_contribution_lower hclose hsin
  rw [reference_prev (by omega : 1 ≤ m)] at hl
  have hx := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 4 * x ^ 2)
  have hR : 4 * K * x ^ 2 = (Real.pi / √5) * φ ^ 5 := by
    have hh := angular_reference_factor (m - 2) 2
    rw [show m - 2 + 2 = m by omega] at hh
    exact hh
  have hqφ : (φ⁻¹) ^ 2 * φ ^ 5 = φ ^ 3 := by field_simp [Real.goldenRatio_ne_zero]
  have hqR : (φ⁻¹) ^ 2 * (4 * K * x ^ 2) = (Real.pi / √5) * φ ^ 3 := by
    rw [hR, mul_comm (Real.pi / √5), ← mul_assoc, hqφ, mul_comm]
  have hk : (99 / 100 : ℝ) * ((Real.pi / √5) * φ ^ 3) ≤ 4 * (k : ℝ) * x ^ 2 := by
    rw [← hqR]
    change (99 / 100 : ℝ) * ((φ⁻¹) ^ 2 * K) * (4 * x ^ 2) ≤ _ at hx
    nlinarith only [hx]
  have hφ : (8 / 5 : ℝ) ≤ φ := by linarith [phi_bounds.1]
  have hP := mul_le_mul pi_sqrt_five_lower (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 5) hφ 3)
    (by norm_num) (by positivity : 0 ≤ Real.pi / √5)
  have hstrict : (5 : ℝ) < (97 / 100) * (4 * (k : ℝ) * x ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 97 / 100)
    linarith only [h, hP]
  apply (hstrict.trans_le hangular).trans_le
  rw [squared_distance_radial_angular]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem moderate_radial_factor {k d : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (hsmall : d ≤ (2 / 100) * k) :
    (99 / 100 : ℝ) * (d ^ 2 / (4 * k)) ≤ d ^ 2 / (4 * k + 2 * d) := by
  apply (le_div_iff₀ (by positivity)).2
  have hden : 4 * k + 2 * d ≤ (101 / 100) * (4 * k) := by linarith
  calc
    _ ≤ (99 / 100 : ℝ) * (d ^ 2 / (4 * k)) * ((101 / 100) * (4 * k)) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = (9999 / 10000 : ℝ) * d ^ 2 := by field_simp [hk.ne']; ring
    _ ≤ _ := by nlinarith [sq_nonneg d]

/-- The radial and angular lower bounds together exclude offsets strictly
between `F_(m+1)` and `F_(m+2)`. -/
theorem intermediate_nonfib_distance_gt_five {m k j : ℕ} (hm : 17 ≤ m)
    (hl : (99 / 100) * referenceRadius (m - 1) ≤ (k : ℝ))
    (hlo : Nat.fib (m + 1) < indexOffset k j) (hhi : indexOffset k j < Nat.fib (m + 2)) :
    5 < sqDist (pt k) (pt j) := by
  let K := referenceRadius m
  let C := Real.pi / √5
  let D : ℝ := Nat.fib (m + 1)
  let u : ℝ := k / K
  let x := Real.pi * (φ⁻¹) ^ (m - 1)
  have hK : 0 < K := reference_pos m
  have hk : 0 < (k : ℝ) := (mul_pos (by norm_num) (reference_pos (m - 1))).trans_le hl
  have hu : 0 < u := div_pos hk hK
  have hD : 0 ≤ D := by positivity
  have hC : 0 < C := by positivity
  have hclose := (show (indexOffset k j : ℝ) ≤ Nat.fib (m + 2) by exact_mod_cast hhi.le).trans
    (two_later_step_short hm hl)
  have hshort := (show (Nat.fib (m + 1) : ℝ) ≤ Nat.fib (m + 2) by exact_mod_cast (Nat.fib_le_fib_succ (n := m + 1))).trans
    (two_later_step_short hm hl)
  have hg₁ : m - 2 + 1 = m - 1 := by omega
  have hg₂ : m - 2 + 2 = m := by omega
  have hg₃ : m - 2 + 3 = m + 1 := by omega
  have hg₄ : m - 2 + 4 = m + 2 := by omega
  have hsin : (99999 / 100000 : ℝ) * x ^ 2 ≤ Real.sin (registeredAngle k j) ^ 2 := by
    have hpos : 0 < indexOffset k j := lt_of_le_of_lt (Nat.zero_le _) hlo
    have hmono : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_le_fib_succ
    have h := angle_gap_squared (n := m - 2) (by omega) hpos (by rwa [hg₄])
      (by rw [hg₃]; exact ne_of_gt hlo) (by rw [hg₂]; exact ne_of_gt (hmono.trans_lt hlo))
    simpa only [hg₁, x] using h
  have hangular := angular_contribution_lower hclose hsin
  have hfar : D ≤ |(j : ℝ) - k| := by rw [← indexOffset_cast]; dsimp [D]; exact_mod_cast hlo.le
  have hradial := (forward_radial_lower hk hD).trans (radial_distance_at_least hk.le (by positivity) hD hfar)
  have heA : 4 * (k : ℝ) * x ^ 2 = C * (φ ^ 3 * u) := by
    have hh := angular_reference_factor (m - 1) 1
    rw [show m - 1 + 1 = m by omega] at hh
    have he : 4 * K * x ^ 2 = C * φ ^ 3 := hh
    have hku : u * K = k := div_mul_cancel₀ _ hK.ne'
    rw [← hku]
    calc
      _ = u * (4 * K * x ^ 2) := by ring
      _ = _ := by rw [he]; ring
  have hN := (fib_square_bounds (show 16 ≤ m + 1 by omega)).1
  rw [radial_reference_factor, pow_one,
    show φ⁻¹ * φ ^ 2 = φ by field_simp [Real.goldenRatio_ne_zero]] at hN
  have hR₁ := div_le_div_of_nonneg_right hN (by positivity : 0 ≤ 4 * (k : ℝ))
  rw [mul_div_assoc] at hR₁
  have heR : (4 * K * C * φ) / (4 * (k : ℝ)) = C * (φ / u) := by
    dsimp [u]
    field_simp [hk.ne', hK.ne']
  change (999998 / 1000000 : ℝ) * ((4 * K * C * φ) / (4 * (k : ℝ))) ≤ D ^ 2 / (4 * (k : ℝ)) at hR₁
  rw [heR] at hR₁
  have hRad : (97 / 100 : ℝ) * (C * (φ / u)) ≤ (Real.sqrt j - Real.sqrt k) ^ 2 := by
    have h₂ := mul_le_mul_of_nonneg_left hR₁ (by norm_num : (0 : ℝ) ≤ 99 / 100)
    refine (show (97 / 100 : ℝ) * (C * (φ / u)) ≤ (99 / 100) * (D ^ 2 / (4 * (k : ℝ))) by
      linarith only [h₂, show 0 ≤ C * (φ / u) by positivity]).trans
      ((moderate_radial_factor hk hD hshort).trans hradial)
  rw [heA] at hangular
  have ham : 2 * φ ^ 2 ≤ φ / u + φ ^ 3 * u := by
    apply (mul_le_mul_iff_left₀ hu).mp
    rw [show (φ / u + φ ^ 3 * u) * u = φ + φ ^ 3 * u ^ 2 by field_simp [hu.ne']]
    nlinarith only [mul_nonneg Real.goldenRatio_pos.le (sq_nonneg (1 - φ * u))]
  have hφ : (8 / 5 : ℝ) ≤ φ := by linarith [phi_bounds.1]
  have hCφ := mul_le_mul pi_sqrt_five_lower (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 5) hφ 2)
    (by norm_num) hC.le
  have hmiddle : (5 : ℝ) < (97 / 100) * (C * (φ / u + φ ^ 3 * u)) := by
    have h := mul_le_mul_of_nonneg_left ham hC.le
    change (7 / 5 : ℝ) * (8 / 5) ^ 2 ≤ C * φ ^ 2 at hCφ
    linarith only [hCφ, h]
  apply hmiddle.trans_le
  rw [squared_distance_radial_angular]
  change _ ≤ (Real.sqrt j - Real.sqrt k) ^ 2 + 4 * Real.sqrt k * Real.sqrt j * Real.sin (registeredAngle k j) ^ 2
  nlinarith only [hRad, hangular]

theorem plateau_nonfib_points_farther {m k j : ℕ} (hm : 17 ≤ m)
    (hl : (99 / 100) * referenceRadius (m - 1) ≤ (k : ℝ))
    (hu : (k : ℝ) ≤ (101 / 100) * referenceRadius m)
    (hd : 0 < indexOffset k j) (hprev : indexOffset k j ≠ Nat.fib (m - 1))
    (hcurr : indexOffset k j ≠ Nat.fib m) (hnext : indexOffset k j ≠ Nat.fib (m + 1)) :
    sqDist (pt k) (pt (k + Nat.fib m)) < sqDist (pt k) (pt j) := by
  refine (plateau_next_distance_under_five hm hl hu).trans ?_
  by_cases hfar : Nat.fib (m + 2) ≤ indexOffset k j
  · apply long_offset_distance_gt_five hm hl hu
    rw [← indexOffset_cast]
    exact_mod_cast hfar
  by_cases hnear : indexOffset k j < Nat.fib (m + 1)
  · exact short_nonfib_distance_gt_five hm hl hd hnear hcurr hprev
  exact intermediate_nonfib_distance_gt_five hm hl ((le_of_not_gt hnear).lt_of_ne hnext.symm) (lt_of_not_ge hfar)

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

private noncomputable def transition (m : ℕ) : ℝ :=
  if hm : 16 ≤ m then Classical.choose (fibonacci_transition_threshold hm).exists else 0

private theorem transition_spec {m : ℕ} (hm : 16 ≤ m) :
    transition m ∈ Set.Ioo ((99 / 100) * referenceRadius m) ((101 / 100) * referenceRadius m) ∧
      stepModel (transition m) m = stepModel (transition m) (m + 1) := by
  unfold transition
  rw [dif_pos hm]
  exact Classical.choose_spec (fibonacci_transition_threshold hm).exists

private theorem transition_pos {m : ℕ} (hm : 16 ≤ m) : 0 < transition m :=
  (mul_pos (by norm_num) (reference_pos m)).trans (transition_spec hm).1.1

private theorem step_before_transition_le {m : ℕ} {k : ℝ} (hm : 16 ≤ m) (hk : 0 < k) (h : k ≤ transition m) :
    stepModel k m ≤ stepModel k (m + 1) := by
  have hh := (fibonacci_gap_strict_mono hm).monotoneOn hk (transition_pos hm) h
  change stepModel k m - stepModel k (m + 1) ≤ stepModel (transition m) m - stepModel (transition m) (m + 1) at hh
  rw [(transition_spec hm).2, sub_self] at hh
  exact sub_nonpos.mp hh

private theorem step_before_transition_lt {m : ℕ} {k : ℝ} (hm : 16 ≤ m) (hk : 0 < k) (h : k < transition m) :
    stepModel k m < stepModel k (m + 1) := by
  have hh := fibonacci_gap_strict_mono hm hk (transition_pos hm) h
  change stepModel k m - stepModel k (m + 1) < stepModel (transition m) m - stepModel (transition m) (m + 1) at hh
  rw [(transition_spec hm).2, sub_self] at hh
  exact sub_neg.mp hh

private theorem step_after_transition_lt {m : ℕ} {k : ℝ} (hm : 16 ≤ m) (h : transition m < k) :
    stepModel k (m + 1) < stepModel k m := by
  have hh := fibonacci_gap_strict_mono hm (transition_pos hm) ((transition_pos hm).trans h) h
  change stepModel (transition m) m - stepModel (transition m) (m + 1) < stepModel k m - stepModel k (m + 1) at hh
  rw [(transition_spec hm).2, sub_self] at hh
  exact sub_pos.mp hh

private theorem plateau_left_reference {m : ℕ} {k : ℝ} (hm : 17 ≤ m) (hl : transition (m - 1) ≤ k) :
    (99 / 100) * referenceRadius (m - 1) ≤ k := (transition_spec (by omega : 16 ≤ m - 1)).1.1.le.trans hl

private theorem plateau_right_reference {m : ℕ} {k : ℝ} (hm : 17 ≤ m) (hr : k ≤ transition m) :
    k ≤ (101 / 100) * referenceRadius m := hr.trans (transition_spec (by omega : 16 ≤ m)).1.2.le

private theorem plateau_fibs_le {m k : ℕ} (hm : 17 ≤ m) (hl : transition (m - 1) ≤ (k : ℝ)) :
    Nat.fib m ≤ k ∧ Nat.fib (m + 1) ≤ k := by
  have hk := (transition_pos (by omega : 16 ≤ m - 1)).trans_le hl
  have hD := two_later_step_short hm (plateau_left_reference hm hl)
  have hk₁ : Nat.fib (m + 2) ≤ k := by exact_mod_cast (show (Nat.fib (m + 2) : ℝ) ≤ k by linarith)
  have hprev : Nat.fib (m + 1) ≤ Nat.fib (m + 2) := Nat.fib_le_fib_succ
  exact ⟨Nat.fib_le_fib_succ.trans (hprev.trans hk₁), hprev.trans hk₁⟩

private theorem entry_upper_cap {m : ℕ} {k : ℝ} (hm : 17 ≤ m)
    (h : k ≤ transition (m - 1) + (Nat.fib (m - 1) : ℝ)) : k ≤ (2 / 5 : ℝ) * referenceRadius m := by
  have hF := fib_next_small_at_reference (m := m - 1) (by omega) (u := 99 / 100) le_rfl
  have hF' : (Nat.fib (m - 1) : ℝ) ≤ (Nat.fib (m - 1 + 1) : ℝ) := by exact_mod_cast Nat.fib_le_fib_succ
  have hk : k ≤ (1016 / 1000 : ℝ) * referenceRadius (m - 1) := by
    linarith [hF'.trans hF, (transition_spec (by omega : 16 ≤ m - 1)).1.2, reference_pos (m - 1)]
  rw [reference_prev (by omega : 1 ≤ m)] at hk
  have hq := (sq_le_sq₀ (by positivity : 0 ≤ φ⁻¹) (by norm_num)).2 golden_inv_le
  have hh := mul_le_mul_of_nonneg_right hq (reference_pos m).le
  nlinarith only [hk, hh, reference_pos m]

theorem transition_successive_separated {m : ℕ} (hm : 17 ≤ m) :
    transition (m - 1) + (Nat.fib (m - 1) : ℝ) < transition m := by
  have h := entry_upper_cap hm (k := transition (m - 1) + Nat.fib (m - 1)) le_rfl
  linarith [h, (transition_spec (by omega : 16 ≤ m)).1.1, reference_pos m]

theorem plateau_entry_backward_curr_far {m k : ℕ} (hm : 17 ≤ m) (hl : transition (m - 1) ≤ (k : ℝ))
    (hu : (k : ℝ) ≤ transition (m - 1) + (Nat.fib (m - 1) : ℝ)) :
    sqDist (pt k) (pt (k + Nat.fib m)) < sqDist (pt k) (pt (k - Nat.fib m)) := by
  have hk : 0 < (k : ℝ) := (transition_pos (by omega : 16 ≤ m - 1)).trans_le hl
  refine fibonacci_forward_closer (by exact_mod_cast hk) (by omega) (plateau_fibs_le hm hl).1 ?_
  have h := entry_upper_cap hm hu
  have hq := mul_le_mul_of_nonneg_right phi_inverse_lower (reference_pos m).le
  nlinarith only [h, hq, reference_pos m]

private theorem plateau_backward_next_far {m k : ℕ} (hm : 17 ≤ m)
    (hl : transition (m - 1) ≤ (k : ℝ)) (hr : (k : ℝ) ≤ transition m) :
    sqDist (pt k) (pt (k + Nat.fib m)) < sqDist (pt k) (pt (k - Nat.fib (m + 1))) := by
  have hk : 0 < (k : ℝ) := (transition_pos (by omega : 16 ≤ m - 1)).trans_le hl
  have hforward := step_before_transition_le (by omega : 16 ≤ m) hk hr
  rw [step_model_registered_distance k m (by omega), step_model_registered_distance k (m + 1) (by omega)] at hforward
  refine hforward.trans_lt (fibonacci_forward_closer (by exact_mod_cast hk) (by omega)
    (plateau_fibs_le hm hl).2 ?_)
  have hcap := plateau_right_reference hm hr
  have he : φ⁻¹ * referenceRadius (m + 1) = φ * referenceRadius m := by
    rw [reference_add, pow_one, ← mul_assoc, show φ⁻¹ * φ ^ 2 = φ by field_simp [Real.goldenRatio_ne_zero]]
  rw [he]
  have hp := mul_le_mul_of_nonneg_right phi_bounds.1 (reference_pos m).le
  nlinarith only [hcap, hp, reference_pos m]

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

private theorem offset_to_steps {k j d : ℕ} (h : indexOffset k j = d) : j = k + d ∨ j = k - d := by
  rcases le_total k j with hkj | hjk
  · have he : j - k = d := by simpa [indexOffset, max_eq_right hkj, min_eq_left hkj] using h
    exact Or.inl (by omega)
  · have he : k - j = d := by simpa [indexOffset, max_eq_left hjk, min_eq_right hjk] using h
    exact Or.inr (by omega)

private theorem plateau_nearest_choices {m k j : ℕ} (hm : 17 ≤ m)
    (hl : transition (m - 1) ≤ (k : ℝ)) (hr : (k : ℝ) ≤ transition m)
    (hjk : j ≠ k) (hne : sqDist (pt k) (pt j) ≤ sqDist (pt k) (pt (k + Nat.fib m)))
    (hprev : j ≠ k - Nat.fib (m - 1)) (hcur : j ≠ k - Nat.fib m) :
    j = k + Nat.fib m ∨
      (j = k + Nat.fib (m - 1) ∧ (k : ℝ) = transition (m - 1)) ∨
      (j = k + Nat.fib (m + 1) ∧ (k : ℝ) = transition m) := by
  have hd : 0 < indexOffset k j := by unfold indexOffset; omega
  have hcases : indexOffset k j = Nat.fib (m - 1) ∨ indexOffset k j = Nat.fib m ∨
      indexOffset k j = Nat.fib (m + 1) := by
    by_contra! h
    exact (not_le_of_gt (plateau_nonfib_points_farther hm (plateau_left_reference hm hl)
      (plateau_right_reference hm hr) hd h.1 h.2.1 h.2.2)) hne
  rcases hcases with he | he | he
  · rcases offset_to_steps he with hj | hj
    · refine Or.inr (Or.inl ⟨hj, le_antisymm ?_ hl⟩)
      by_contra! hlt
      have hh := step_after_transition_lt (m := m - 1) (by omega) hlt
      rw [show m - 1 + 1 = m by omega, step_model_registered_distance k m (by omega),
        step_model_registered_distance k (m - 1) (by omega)] at hh
      exact (not_le_of_gt hh) (hj ▸ hne)
    · exact (hprev hj).elim
  · rcases offset_to_steps he with hj | hj
    · exact Or.inl hj
    · exact (hcur hj).elim
  · rcases offset_to_steps he with hj | hj
    · refine Or.inr (Or.inr ⟨hj, le_antisymm hr ?_⟩)
      by_contra! hlt
      have hk : 0 < (k : ℝ) := (transition_pos (by omega : 16 ≤ m - 1)).trans_le hl
      have hh := step_before_transition_lt (by omega : 16 ≤ m) hk hlt
      rw [step_model_registered_distance k m (by omega), step_model_registered_distance k (m + 1) (by omega)] at hh
      exact (not_le_of_gt hh) (hj ▸ hne)
    · exact (not_le_of_gt (plateau_backward_next_far hm hl hr)) (hj ▸ hne) |>.elim

theorem plateau_entry_choices {m k j : ℕ} (hm : 17 ≤ m)
    (hl : transition (m - 1) ≤ (k : ℝ))
    (hu : (k : ℝ) ≤ transition (m - 1) + (Nat.fib (m - 1) : ℝ))
    (hjk : j ≠ k) (hne : sqDist (pt k) (pt j) ≤ sqDist (pt k) (pt (k + Nat.fib m)))
    (hprev : j ≠ k - Nat.fib (m - 1)) :
    j = k + Nat.fib m ∨ (j = k + Nat.fib (m - 1) ∧ (k : ℝ) = transition (m - 1)) := by
  have hk := hu.trans_lt (transition_successive_separated hm)
  have hcur : j ≠ k - Nat.fib m := by
    intro he
    exact (not_le_of_gt (plateau_entry_backward_curr_far hm hl hu)) (he ▸ hne)
  rcases plateau_nearest_choices hm hl hk.le hjk hne hprev hcur with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (hk.ne h.2).elim

theorem plateau_later_choices {m k j : ℕ} (hm : 17 ≤ m)
    (hl : transition (m - 1) + (Nat.fib m : ℝ) ≤ (k : ℝ)) (hr : (k : ℝ) ≤ transition m)
    (hjk : j ≠ k) (hne : sqDist (pt k) (pt j) ≤ sqDist (pt k) (pt (k + Nat.fib m)))
    (hcur : j ≠ k - Nat.fib m) :
    j = k + Nat.fib m ∨ (j = k + Nat.fib (m + 1) ∧ (k : ℝ) = transition m) := by
  have hprevM : 16 ≤ m - 1 := by omega
  have hP := transition_spec hprevM
  have hA : (0 : ℝ) < Nat.fib m := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < m)
  have hlt : transition (m - 1) < (k : ℝ) := by linarith
  have hprev : j ≠ k - Nat.fib (m - 1) := by
    intro he
    have hld : transition (m - 1) + (Nat.fib (m - 1 + 1) : ℝ) ≤ k := by rwa [show m - 1 + 1 = m by omega]
    have h := fibonacci_previous_backward_excluded hprevM hP.1.1.le hP.1.2.le hP.2 hld
    rw [show m - 1 + 1 = m by omega] at h
    exact (not_le_of_gt h) (he ▸ hne)
  rcases plateau_nearest_choices hm hlt.le hr hjk hne hprev hcur with h | h | h
  · exact Or.inl h
  · exact (hlt.ne h.2.symm).elim
  · exact Or.inr h

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

private structure PlateauEntry (w : ℕ → ℕ) (m n : ℕ) : Prop where
  time_pos : 0 < n
  lower : transition (m - 1) ≤ (w n : ℝ)
  upper : (w n : ℝ) ≤ transition (m - 1) + (Nat.fib (m - 1) : ℝ)
  previous : w (n - 1) + Nat.fib (m - 1) = w n
  visited_le : ∀ i ≤ n, w i ≤ w n
  tie : transition (m - 1) < (w n : ℝ) ∨ w (n + 1) ≠ w n + Nat.fib (m - 1)

private theorem walk_nearest_add {w : ℕ → ℕ} (hw : IsNearestWalk w) {n d : ℕ}
    (hd : 0 < d) (h : ∀ i ≤ n, w i ≤ w n) :
    sqDist (pt (w n)) (pt (w (n + 1))) ≤ sqDist (pt (w n)) (pt (w n + d)) :=
  (hw.2 n).2 _ (fun i hi he => by have hh := h i hi; omega)

private theorem plateau_traverse_to_threshold {w : ℕ → ℕ} (hw : IsNearestWalk w)
    {m n : ℕ} (hm : 17 ≤ m) (hentry : PlateauEntry w m n) :
    ∃ r : ℕ, 0 < r ∧ transition m ≤ (w (n + r) : ℝ) ∧
      (w (n + r) : ℝ) ≤ transition m + (Nat.fib m : ℝ) ∧
      (∀ i ≤ r, w (n + i) = w n + i * Nat.fib m ∧ ∀ j ≤ n + i, w j ≤ w (n + i)) := by
  classical
  let d := Nat.fib m
  have hd : 0 < d := Nat.fib_pos.mpr (by omega)
  have ht0 : (w n : ℝ) < transition m := hentry.upper.trans_lt (transition_successive_separated hm)
  have hExist : ∃ i : ℕ, transition m ≤ ((w n + i * d : ℕ) : ℝ) := by
    obtain ⟨i, hi⟩ := exists_nat_gt (transition m)
    have hmul : i ≤ i * d := by simpa using Nat.mul_le_mul_left i (show 1 ≤ d by omega)
    have hN : i ≤ w n + i * d := by omega
    exact ⟨i, hi.le.trans (by exact_mod_cast hN)⟩
  let r := Nat.find hExist
  have hhit : transition m ≤ ((w n + r * d : ℕ) : ℝ) := Nat.find_spec hExist
  have hbefore (i : ℕ) (hi : i < r) : ((w n + i * d : ℕ) : ℝ) < transition m :=
    lt_of_not_ge (Nat.find_min hExist hi)
  have hr : 0 < r := by
    by_contra! hh
    have he : r = 0 := by omega
    rw [he, zero_mul, add_zero] at hhit
    exact (not_le_of_gt ht0) hhit
  have htravel : ∀ i ≤ r, w (n + i) = w n + i * d ∧ ∀ j ≤ n + i, w j ≤ w (n + i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      cases i with
      | zero => simpa using hentry.visited_le
      | succ i =>
        obtain ⟨hpos, htop⟩ := ih i (by omega) (by omega)
        have hlt : (w (n + i) : ℝ) < transition m := by
          rw [hpos]
          exact hbefore i (by omega)
        have hnear := walk_nearest_add hw hd htop
        have hdifferent := (hw.2 (n + i)).1 (n + i) le_rfl
        have hnext : w (n + i + 1) = w (n + i) + d := by
          by_cases hi0 : i = 0
          · subst i
            simp only [Nat.add_zero] at hnear hdifferent ⊢
            have hprev : w (n + 1) ≠ w n - Nat.fib (m - 1) := by
              have hEqual : w (n - 1) = w n - Nat.fib (m - 1) := by have h := hentry.previous; omega
              rw [← hEqual]
              exact (hw.2 n).1 _ (by omega)
            rcases plateau_entry_choices hm hentry.lower hentry.upper hdifferent hnear hprev with h | h
            · exact h
            · rcases hentry.tie with hlt | hne
              · exact (hlt.ne h.2.symm).elim
              · exact (hne h.1).elim
          · have hip : 0 < i := by omega
            have hpred := (ih (i - 1) (by omega) (by omega)).1
            have hmul : i * d = (i - 1) * d + d := by
              calc
                i * d = (i - 1 + 1) * d := congrArg (· * d) (by omega)
                _ = _ := by rw [Nat.add_mul, one_mul]
            have hOld : w (n + i - 1) = w (n + i) - d := by
              rw [show n + i - 1 = n + (i - 1) by omega, hpred, hpos, hmul]
              omega
            have hcurr : w (n + i + 1) ≠ w (n + i) - d := by
              rw [← hOld]
              exact (hw.2 (n + i)).1 _ (by omega)
            have hl : transition (m - 1) + (d : ℝ) ≤ (w (n + i) : ℝ) := by
              have hN : w n + d ≤ w (n + i) := by rw [hpos, hmul]; omega
              have hR : (w n : ℝ) + d ≤ (w (n + i) : ℝ) := by exact_mod_cast hN
              exact (add_le_add_left hentry.lower (d : ℝ)).trans hR
            rcases plateau_later_choices hm hl hlt.le hdifferent hnear hcurr with h | h
            · exact h
            · exact (hlt.ne h.2).elim
        have hnEq : w (n + (i + 1)) = w n + (i + 1) * d := by
          rw [← Nat.add_assoc, hnext, hpos, Nat.add_mul, one_mul, Nat.add_assoc]
        refine ⟨hnEq, ?_⟩
        intro j hj
        by_cases hJ : j ≤ n + i
        · have hh := htop j hJ
          rw [← Nat.add_assoc, hnext]
          omega
        · have he : j = n + (i + 1) := by omega
          rw [he]
  have hcap : (w (n + r) : ℝ) ≤ transition m + (d : ℝ) := by
    have hlt := hbefore (r - 1) (by omega)
    have he : r * d = (r - 1) * d + d := by
      calc
        r * d = (r - 1 + 1) * d := congrArg (· * d) (by omega)
        _ = _ := by rw [Nat.add_mul, one_mul]
    rw [(htravel r le_rfl).1, he, ← Nat.add_assoc, Nat.cast_add]
    exact add_le_add_left hlt.le (d : ℝ)
  exact ⟨r, hr, by rwa [(htravel r le_rfl).1], hcap, htravel⟩

/-- Finish a plateau and start the next one. At equality, the endpoint is
assigned according to the walk's actual tie-breaking choice. -/
theorem plateau_extend {w : ℕ → ℕ} (hw : IsNearestWalk w) {m n : ℕ} (hm : 17 ≤ m)
    (hentry : PlateauEntry w m n) :
    ∃ length : ℕ, 0 < length ∧ PlateauEntry w (m + 1) (n + length) ∧
      ∀ i ≤ length, w (n + i) = w n + i * Nat.fib m := by
  obtain ⟨r, hr, hlo, hhi, htravel⟩ := plateau_traverse_to_threshold hw hm hentry
  let d := Nat.fib m
  let k := w (n + r)
  have hk : k = w n + r * d := (htravel r le_rfl).1
  have htop : ∀ i ≤ n + r, w i ≤ k := (htravel r le_rfl).2
  have hd : 0 < d := Nat.fib_pos.mpr (by omega)
  have hm' : m + 1 - 1 = m := by omega
  have hprev : w (n + r - 1) + d = k := by
    rw [show n + r - 1 = n + (r - 1) by omega, (htravel (r - 1) (by omega)).1, hk]
    have he : r * d = (r - 1) * d + d := by
      calc
        r * d = (r - 1 + 1) * d := congrArg (· * d) (by omega)
        _ = _ := by rw [Nat.add_mul, one_mul]
    rw [he, ← Nat.add_assoc]
  have hfinishAtHit (h : transition m < (k : ℝ) ∨ w (n + r + 1) ≠ k + d) :
      PlateauEntry w (m + 1) (n + r) := by
    refine ⟨by omega, ?_, ?_, ?_, htop, ?_⟩
    · simpa only [hm'] using hlo
    · simpa only [hm'] using hhi
    · simpa only [hm'] using hprev
    · simpa only [hm'] using h
  by_cases hright : transition m < (k : ℝ)
  · exact ⟨r, hr, hfinishAtHit (Or.inl hright), fun i hi => (htravel i hi).1⟩
  have heq : (k : ℝ) = transition m := le_antisymm (le_of_not_gt hright) hlo
  have hnear := walk_nearest_add hw hd htop
  have hneq := (hw.2 (n + r)).1 (n + r) le_rfl
  have hbefore : w (n + r - 1) = k - d := by omega
  have hcurr : w (n + r + 1) ≠ k - d := by
    rw [← hbefore]
    exact (hw.2 (n + r)).1 _ (by omega)
  have h₀ : transition (m - 1) + (d : ℝ) ≤ (k : ℝ) := by
    have hn : w n + d ≤ k := by
      have h := Nat.mul_le_mul_right d (show 1 ≤ r by omega)
      rw [one_mul] at h
      omega
    have hR : (w n : ℝ) + d ≤ k := by exact_mod_cast hn
    exact (add_le_add_left hentry.lower (d : ℝ)).trans hR
  rcases plateau_later_choices hm h₀ heq.le hneq hnear hcurr with hnear | hfar
  · have hstep : w (n + (r + 1)) = k + d := hnear
    have hcast : (w (n + (r + 1)) : ℝ) = transition m + (d : ℝ) := by rw [hstep, Nat.cast_add, heq]
    have hnewTop : ∀ i ≤ n + (r + 1), w i ≤ w (n + (r + 1)) := by
      intro i hi
      by_cases hi' : i ≤ n + r
      · rw [hstep]
        exact (htop i hi').trans (Nat.le_add_right k d)
      · have he : i = n + (r + 1) := by omega
        rw [he]
    refine ⟨r + 1, by omega, ?_, ?_⟩
    · refine ⟨by omega, ?_, ?_, ?_, hnewTop, ?_⟩
      · rw [hm', hcast]
        linarith [show 0 ≤ (d : ℝ) by positivity]
      · simpa only [hm'] using hcast.le
      · rw [hm', show n + (r + 1) - 1 = n + r by omega, hstep]
      · left
        rw [hm', hcast]
        exact lt_add_of_pos_right _ (by exact_mod_cast hd)
    · intro i hi
      by_cases hi' : i ≤ r
      · exact (htravel i hi').1
      · have he : i = r + 1 := by omega
        rw [he, hstep, hk, Nat.add_mul, one_mul, Nat.add_assoc]
  · have hdiff : w (n + r + 1) ≠ k + d := by
      have h := Nat.fib_lt_fib_succ (show 2 ≤ m by omega)
      rw [hfar.1]
      unfold d
      omega
    exact ⟨r, hr, hfinishAtHit (Or.inr hdiff), fun i hi => (htravel i hi).1⟩

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

private theorem own_step_baseline (m : ℕ) :
    φ ^ m / √5 = referenceRadius m * (4 * Real.pi * (φ⁻¹) ^ (m + 1)) := by
  have hp : 0 < φ ^ m := by positivity
  have hs : 0 < √(5 : ℝ) := by positivity
  rw [pow_succ (φ⁻¹) m, inv_pow]
  unfold referenceRadius
  field_simp [hp.ne', hs.ne', Real.pi_pos.ne', Real.goldenRatio_ne_zero]

private theorem own_fib_short {m : ℕ} (hm : 16 ≤ m) :
    (Nat.fib m : ℝ) ≤ (4 / 1000) * referenceRadius m := by
  have h := (fib_relative_bounds hm).2
  rw [own_step_baseline] at h
  have hpow : (φ⁻¹) ^ (m + 1) ≤ (619 / 1000 : ℝ) ^ 17 :=
    (pow_le_pow_left₀ (by positivity : 0 ≤ φ⁻¹) golden_inv_le _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hpi : Real.pi ≤ (3.142 : ℝ) := by linarith [Real.pi_lt_d20]
  have hprod := mul_le_mul hpi hpow (by positivity : 0 ≤ (φ⁻¹) ^ (m + 1)) (by norm_num)
  have hnum : (1000001 / 1000000 : ℝ) * (4 * Real.pi * (φ⁻¹) ^ (m + 1)) ≤ 4 / 1000 := by
    have hconst : (1000001 / 1000000 : ℝ) * (4 * 3.142 * (619 / 1000) ^ 17) ≤ 4 / 1000 := by norm_num
    linarith only [hprod, hconst]
  have hscale := mul_le_mul_of_nonneg_left hnum (reference_pos m).le
  nlinarith only [h, hscale]

private theorem inverse_square_upper : (φ⁻¹) ^ 2 ≤ (3832 / 10000 : ℝ) := by
  have h := (sq_le_sq₀ (by positivity : 0 ≤ φ⁻¹) (by norm_num)).mpr golden_inv_le
  exact h.trans (by norm_num)

private theorem entry_index_upper {m : ℕ} {k : ℝ} (hm : 17 ≤ m)
    (hk : k ≤ transition (m - 1) + (Nat.fib (m - 1) : ℝ)) :
    k ≤ (1014 / 1000) * referenceRadius (m - 1) := by
  have hm' : 16 ≤ m - 1 := by omega
  linarith [(transition_spec hm').1.2, own_fib_short hm']

theorem plateau_length_lower {m k₀ k₁ L : ℕ} (hm : 17 ≤ m)
    (ha : (k₀ : ℝ) ≤ transition (m - 1) + (Nat.fib (m - 1) : ℝ))
    (hb : transition m ≤ (k₁ : ℝ)) (hd : k₁ = k₀ + L * Nat.fib m) :
    (972 / 1000 : ℝ) * (φ ^ m / (4 * Real.pi)) ≤ L := by
  let K := referenceRadius m
  let P := φ ^ m / (4 * Real.pi)
  let G := φ ^ m / √5
  let e : ℝ := 99 / 100 - (1014 / 1000) * (3832 / 10000)
  let f : ℝ := 1000001 / 1000000
  have hK : 0 < K := reference_pos m
  have hG : 0 < G := by positivity
  have hfG : 0 < f * G := mul_pos (by norm_num [f]) hG
  have hd₁ : (k₁ : ℝ) = (k₀ : ℝ) + (L : ℝ) * Nat.fib m := by exact_mod_cast hd
  have hEntry := entry_index_upper hm ha
  rw [reference_prev (by omega : 1 ≤ m)] at hEntry
  have hEntry' : (k₀ : ℝ) ≤ ((1014 / 1000 : ℝ) * (3832 / 10000)) * K := by
    have h := mul_le_mul_of_nonneg_right inverse_square_upper hK.le
    nlinarith only [hEntry, h]
  have hDistance : e * K ≤ (L : ℝ) * Nat.fib m := by
    dsimp [e]
    linarith only [hEntry', hb, hd₁, (transition_spec (by omega : 16 ≤ m)).1.1]
  have hFib : (Nat.fib m : ℝ) ≤ f * G := (fib_relative_bounds (by omega : 16 ≤ m)).2
  have hDistance' := hDistance.trans (mul_le_mul_of_nonneg_left hFib (Nat.cast_nonneg L))
  have hPG : P * G = φ⁻¹ * K := by
    dsimp [P, G, K, referenceRadius]
    field_simp [Real.goldenRatio_ne_zero, Real.pi_pos.ne', show (√(5 : ℝ)) ≠ 0 by positivity]
  have hq : φ⁻¹ ≤ (6181 / 10000 : ℝ) := by
    apply (inv_le_iff_one_le_mul₀ Real.goldenRatio_pos).2
    linarith [phi_bounds.1]
  have hnum : (972 / 1000 : ℝ) * f * φ⁻¹ ≤ e := by
    dsimp [f, e]
    linarith only [hq]
  have hsmall : ((972 / 1000 : ℝ) * P) * (f * G) ≤ e * K := by
    calc
      _ = ((972 / 1000 : ℝ) * f) * (P * G) := by ring
      _ = ((972 / 1000 : ℝ) * f * φ⁻¹) * K := by rw [hPG]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hnum hK.le
  exact (mul_le_mul_iff_left₀ hfG).mp (hsmall.trans hDistance')

private def plateau_time_bound (m n : ℕ) : Prop :=
    (972 / 1000 : ℝ) * (φ ^ (m + 1) / (4 * Real.pi)) ≤ n

private theorem plateau_time_bound_next {m n L : ℕ} (h : plateau_time_bound m n)
    (hL : (972 / 1000 : ℝ) * (φ ^ m / (4 * Real.pi)) ≤ L) :
    plateau_time_bound (m + 1) (n + L) := by
  unfold plateau_time_bound at h ⊢
  have he : φ ^ (m + 1 + 1) = φ ^ (m + 1) + φ ^ m := by
    linarith [Real.goldenRatio_pow_sub_goldenRatio_pow m]
  rw [he, add_div, mul_add, Nat.cast_add]
  exact add_le_add h hL

private theorem plateau_linear_bound {m n i a : ℕ} (hm : 17 ≤ m)
    (ha : (a : ℝ) ≤ transition (m - 1) + (Nat.fib (m - 1) : ℝ)) (hn : plateau_time_bound m n) :
    ((a + i * Nat.fib m : ℕ) : ℝ) ≤ 3 / 2 * ((n + i : ℕ) : ℝ) ^ 2 := by
  let A := (1014 / 1000 : ℝ) * referenceRadius (m - 1)
  let B := (1001 / 1000 : ℝ) * (φ ^ m / √5)
  let N := (972 / 1000 : ℝ) * (φ ^ (m + 1) / (4 * Real.pi))
  let K := referenceRadius m
  let e : ℝ := (1001 / 1000) * (972 / 1000) - (1014 / 1000) * (3832 / 10000)
  have hK : 0 < K := reference_pos m
  have hP : 0 < φ ^ m / √5 := by positivity
  have hN : 0 ≤ N := by positivity
  have haA : (a : ℝ) ≤ A := entry_index_upper hm ha
  have hdB : (Nat.fib m : ℝ) ≤ B := by
    have h := (fib_relative_bounds (by omega : 16 ≤ m)).2
    dsimp [B]
    linarith
  have hNn : N ≤ (n : ℝ) := hn
  have hBN : B * N = ((1001 / 1000 : ℝ) * (972 / 1000)) * K := by
    dsimp [B, N, K, referenceRadius]
    rw [pow_succ]
    field_simp [Real.pi_pos.ne', show (√(5 : ℝ)) ≠ 0 by positivity]
  have hA : A = (1014 / 1000 : ℝ) * ((φ⁻¹) ^ 2 * K) := by
    dsimp [A, K]
    rw [reference_prev (by omega : 1 ≤ m)]
  have hgain : e * K ≤ B * N - A := by
    rw [hBN, hA]
    dsimp [e]
    have h := mul_le_mul_of_nonneg_right inverse_square_upper hK.le
    nlinarith only [h]
  have hp : 0 < B * N - A := (mul_pos (by norm_num [e]) hK).trans_le hgain
  have hpi : Real.pi / √5 ≤ (1406 / 1000 : ℝ) := by
    have hs : (2236 / 1000 : ℝ) ≤ √5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    apply (div_le_iff₀ (by positivity)).2
    linarith [Real.pi_lt_d20]
  have hB : B ^ 2 = (1001 / 1000 : ℝ) ^ 2 * (4 * (Real.pi / √5) * φ⁻¹) * K := by
    have hs : 0 < √(5 : ℝ) := by positivity
    dsimp [B, K, referenceRadius]
    field_simp [hs.ne', Real.pi_pos.ne', Real.goldenRatio_ne_zero]
  have hdisc : B ^ 2 ≤ 6 * (B * N - A) := by
    rw [hB]
    have h := mul_le_mul hpi golden_inv_le (by positivity : 0 ≤ φ⁻¹) (by norm_num)
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hK.le)
      (by norm_num : (0 : ℝ) ≤ (1001 / 1000) ^ 2 * 4)
    have hconst : (1001 / 1000 : ℝ) ^ 2 * 4 * ((1406 / 1000) * (619 / 1000)) ≤ 6 * e := by norm_num [e]
    have hc := mul_le_mul_of_nonneg_right hconst hK.le
    calc
      _ ≤ ((1001 / 1000 : ℝ) ^ 2 * 4 * ((1406 / 1000) * (619 / 1000))) * K := by
        simpa only [mul_assoc] using hh
      _ ≤ 6 * e * K := hc
      _ = 6 * (e * K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgain (by norm_num)
  have hupper := plateau_quadratic (j := (i : ℝ)) hp hdisc
  have harg : N + (i : ℝ) ≤ (n : ℝ) + i := by linarith
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ N + (i : ℝ)) (by positivity)).2 harg
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add]
  have hmul := mul_le_mul_of_nonneg_left hdB (Nat.cast_nonneg i)
  linarith only [haA, hmul, hupper, hsq]

end OMA.A396911

namespace OMA.A396911

private abbrev Bounds := ℕ × ℕ

private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

private def boundsMul (a b : Bounds) : Bounds :=
  (a.1 * b.1 / scale, ceilDiv (a.2 * b.2) scale)

private def boundsSq (a : Bounds) : Bounds := boundsMul a a

private def rootBounds (j : ℕ) : Bounds :=
  let x := j * scale * scale
  let lo := Nat.sqrt x
  (lo, if lo * lo = x then lo else lo + 1)

private theorem rootBounds_correct (j : ℕ) :
    ((rootBounds j).1 : ℝ) ≤ Real.sqrt j * scale ∧
      Real.sqrt j * scale ≤ ((rootBounds j).2 : ℝ) := by
  let z := j * scale * scale
  have hscaled : (z : ℝ) = (j : ℝ) * ((scale : ℝ) * (scale : ℝ)) := by
    dsimp [z]
    push_cast
    ring
  have hroot : Real.sqrt (z : ℝ) = Real.sqrt j * scale := by
    rw [hscaled, Real.sqrt_mul (by positivity : 0 ≤ (j : ℝ)),
      Real.sqrt_mul_self (by positivity : 0 ≤ (scale : ℝ))]
  have hlo : ((z.sqrt : ℕ) : ℝ) ≤ Real.sqrt (z : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' z)
  have hhi : z ≤ (rootBounds j).2 ^ 2 := by
    change z ≤ (if z.sqrt * z.sqrt = z then z.sqrt else z.sqrt + 1) ^ 2
    split
    · rename_i heq
      simp [pow_two, heq]
    · exact (Nat.lt_succ_sqrt' z).le
  rw [← hroot]
  exact ⟨hlo, Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hhi⟩⟩

private def absDiffBounds (a b : Bounds) : Bounds :=
  (max (a.1 - b.2) (b.1 - a.2), max (a.2 - b.1) (b.2 - a.1))

private def phaseBounds (d : ℕ) : Bounds :=
  let r := (d * angleNumerator) % scale
  (phaseLower d, min (scale / 2) (min r (scale - r) + d))

private def sineBounds (x : Bounds) : Bounds :=
  let cube := boundsMul (boundsSq x) x
  (x.1 - ceilDiv cube.2 6, min scale x.2)

private def distanceBounds (k j : ℕ) : Bounds :=
  let sk := rootBounds k
  let sj := rootBounds j
  let r := boundsSq (absDiffBounds sk sj)
  let factor := boundsMul sk sj
  let theta := boundsMul (314159265358979, 314159265358980) (phaseBounds (max k j - min k j))
  let ang := boundsMul (4 * factor.1, 4 * factor.2) (boundsSq (sineBounds theta))
  (r.1 + ang.1, r.2 + ang.2)

private def smallWindow (k : ℕ) : ℕ := 4 * (k.sqrt + 1) + 4

private def chordLower (k j : ℕ) : ℕ :=
  let gap := max (k.sqrt - (j.sqrt + 1)) (j.sqrt - (k.sqrt + 1))
  let phase := phaseLower (max k j - min k j)
  gap ^ 2 * scale ^ 2 + 16 * k.sqrt * j.sqrt * phase ^ 2

private def rowCandidates (b k : ℕ) : List ℕ :=
  if b = 0 then
    let w := smallWindow k
    List.range' (k - w) (k + w + 1 - (k - w))
  else (cachedOffsets b).flatMap fun d => [k - d, k + d]

private def rowCheck (b : ℕ) (visited : List ℕ) (k winner : ℕ) : Bool :=
  let upper := (distanceBounds k winner).2
  !(visited.contains winner) && decide (upper < 4 * scale) &&
    (rowCandidates b k).all (fun j => visited.contains j || j == winner ||
      decide (upper * scale < chordLower k j) || decide (upper < (distanceBounds k j).1))

private def rowIndex (indices : List ℕ) (n : ℕ) : ℕ := indices[n]?.getD 0

private def firstScalePrefix : List ℕ := [
  0, 1, 4, 9, 17, 30, 43, 64, 85, 106, 127, 161, 195, 229, 263, 297, 331,
  386, 441, 496, 551, 606, 661, 716, 771, 826, 881, 970, 1059, 1148, 1237,
  1326, 1415, 1504, 1593, 1682, 1771, 1860, 1949, 2038, 2127, 2216, 2305,
  2449, 2593, 2737, 2881, 3025, 3169, 3313, 3457, 3601, 3745, 3889, 4033, 4177]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem first_scale_certificate :
    ((List.range' 28 27).all (fun n => rowCheck 32 (firstScalePrefix.take (n + 1))
      (firstScalePrefix[n]?.getD 0) (firstScalePrefix[n + 1]?.getD 0))) = true := by
  decide +kernel

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

private def Encloses (a : Bounds) (x : ℝ) : Prop :=
  (a.1 : ℝ) ≤ x * scale ∧ x * scale ≤ (a.2 : ℝ)

private theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

private theorem le_ceilDiv_mul (n b : ℕ) (hb : 0 < b) : n ≤ ceilDiv n b * b := by
  have hsum := Nat.mod_add_div (n + b - 1) b
  have hmod := Nat.mod_lt (n + b - 1) hb
  unfold ceilDiv
  rw [Nat.mul_comm ((n + b - 1) / b) b]
  omega

private theorem encloses_mul {a b : Bounds} {x y : ℝ}
    (ha : Encloses a x) (hb : Encloses b y) : Encloses (boundsMul a b) (x * y) := by
  obtain ⟨haL, haU⟩ := ha
  obtain ⟨hbL, hbU⟩ := hb
  have hx : 0 ≤ x * scale := (Nat.cast_nonneg _).trans haL
  have hy : 0 ≤ y * scale := (Nat.cast_nonneg _).trans hbL
  have hprodL := mul_le_mul haL hbL (Nat.cast_nonneg _) hx
  have hprodU := mul_le_mul haU hbU hy (Nat.cast_nonneg _)
  have hlo : ((a.1 * b.1 / scale : ℕ) : ℝ) * scale ≤ (a.1 : ℝ) * b.1 := by
    exact_mod_cast Nat.div_mul_le_self (a.1 * b.1) scale
  have hhi : (a.2 : ℝ) * b.2 ≤ ((ceilDiv (a.2 * b.2) scale : ℕ) : ℝ) * scale := by
    exact_mod_cast le_ceilDiv_mul (a.2 * b.2) scale (by decide)
  have hr : (x * y * scale) * scale = (x * scale) * (y * scale) := by ring
  constructor
  · exact (mul_le_mul_iff_left₀ scale_pos).mp (by rw [hr]; exact hlo.trans hprodL)
  · exact (mul_le_mul_iff_left₀ scale_pos).mp (by rw [hr]; exact hprodU.trans hhi)

private theorem cast_trunc_sub_le {a b : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : (a : ℝ) - b ≤ x) : ((a - b : ℕ) : ℝ) ≤ x := by
  by_cases hab : b ≤ a
  · rwa [Nat.cast_sub hab]
  · simpa [Nat.sub_eq_zero_of_le (le_of_not_ge hab)] using hx

private theorem sub_le_cast_trunc_sub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab]
  · have hh : (a : ℝ) ≤ b := by exact_mod_cast le_of_not_ge hab
    exact (sub_nonpos.mpr hh).trans (Nat.cast_nonneg _)

private theorem encloses_abs_diff {a b : Bounds} {x y : ℝ}
    (ha : Encloses a x) (hb : Encloses b y) : Encloses (absDiffBounds a b) |x - y| := by
  obtain ⟨haL, haU⟩ := ha
  obtain ⟨hbL, hbU⟩ := hb
  have hab : |x - y| * scale = |x * scale - y * scale| := by
    rw [← sub_mul, abs_mul, abs_of_pos scale_pos]
  unfold Encloses absDiffBounds
  dsimp only
  rw [hab, Nat.cast_max, Nat.cast_max]
  constructor
  · apply max_le
    · exact cast_trunc_sub_le (abs_nonneg _) ((sub_le_sub haL hbU).trans (le_abs_self _))
    · refine cast_trunc_sub_le (abs_nonneg _) ((sub_le_sub hbL haU).trans ?_)
      simpa [abs_sub_comm] using le_abs_self (y * scale - x * scale)
  · apply abs_le.mpr
    constructor
    · have h := (sub_le_sub hbU haL).trans ((sub_le_cast_trunc_sub _ _).trans
        (le_max_right ((a.2 - b.1 : ℕ) : ℝ) ((b.2 - a.1 : ℕ) : ℝ)))
      linarith
    · exact (sub_le_sub haU hbL).trans ((sub_le_cast_trunc_sub _ _).trans (le_max_left _ _))

private theorem encloses_phase (d : ℕ) :
    let x : ℝ := d * (2 - φ)
    Encloses (phaseBounds d) |x - round x| := by
  let x : ℝ := d * (2 - φ)
  let a := d * angleNumerator
  let m := a / scale
  let r := a % scale
  let ε := (d : ℝ) * ((2 - φ) * scale - angleNumerator)
  have htotal : (a : ℝ) = (r : ℝ) + (scale : ℝ) * m := by
    exact_mod_cast (Nat.mod_add_div a scale).symm
  have hr : r ≤ scale := (Nat.mod_lt _ (by decide : 0 < scale)).le
  have hrR : (r : ℝ) ≤ scale := by exact_mod_cast hr
  obtain ⟨hlo, hhi⟩ := angle_interval
  have hε₀ : 0 ≤ ε := mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀ scale_pos).mp hlo))
  have hε₁ : ε ≤ (d : ℝ) := by
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ scale_pos).mp hhi) (Nat.cast_nonneg d)
    dsimp [ε]
    linarith
  have hab : x * scale = (r : ℝ) + (scale : ℝ) * m + ε := by
    have ht := htotal
    dsimp [a] at ht
    rw [Nat.cast_mul] at ht
    dsimp [x, ε]
    linarith
  have hround (q : ℤ) : |x - round x| * scale ≤ |(x - q) * scale| := by
    rw [abs_mul, abs_of_pos scale_pos]
    exact mul_le_mul_of_nonneg_right (round_le x q) scale_pos.le
  have hr₁ : |x - round x| * scale ≤ (r : ℝ) + d := by
    refine (hround m).trans ?_
    push_cast
    rw [show (x - (m : ℝ)) * scale = (r : ℝ) + ε by linarith]
    rw [abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) hε₀)]
    linarith
  have hr₂ : |x - round x| * scale ≤ (scale : ℝ) - r + d := by
    refine (hround ((m : ℤ) + 1)).trans ?_
    push_cast
    rw [show (x - ((m : ℝ) + 1)) * scale = ((r : ℝ) - scale) + ε by linarith]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hrR), abs_of_nonneg hε₀]
    linarith
  change (phaseLower d : ℝ) ≤ |x - round x| * scale ∧
    |x - round x| * scale ≤ ((min (scale / 2) (min r (scale - r) + d) : ℕ) : ℝ)
  constructor
  · exact (div_le_iff₀ scale_pos).mp (phase_lower_correct d (round x))
  · rw [Nat.cast_min, Nat.cast_add, Nat.cast_min, Nat.cast_sub hr]
    refine le_min ?_ ?_
    · have h := mul_le_mul_of_nonneg_right (abs_sub_round x) scale_pos.le
      norm_num [scale] at h ⊢
      exact h
    · rw [← min_add_add_right]
      exact le_min hr₁ hr₂

private theorem encloses_sine {a : Bounds} {x : ℝ} (hx : Encloses a x)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ Real.pi / 2) : Encloses (sineBounds a) (Real.sin x) := by
  have hp := encloses_mul (encloses_mul hx hx) hx
  have hc : x ^ 3 * scale ≤ ((boundsMul (boundsSq a) a).2 : ℝ) := by
    simpa [pow_succ, boundsSq] using hp.2
  have hh : ((boundsMul (boundsSq a) a).2 : ℝ) ≤
      ((ceilDiv (boundsMul (boundsSq a) a).2 6 : ℕ) : ℝ) * 6 := by
    exact_mod_cast le_ceilDiv_mul (boundsMul (boundsSq a) a).2 6 (by decide)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx₀ (by linarith [Real.pi_pos])
  have hlow := mul_le_mul_of_nonneg_right (Real.sin_ge_sub_cube hx₀) scale_pos.le
  change ((a.1 - ceilDiv (boundsMul (boundsSq a) a).2 6 : ℕ) : ℝ) ≤ Real.sin x * scale ∧
    Real.sin x * scale ≤ ((min scale a.2 : ℕ) : ℝ)
  constructor
  · refine cast_trunc_sub_le (mul_nonneg hs scale_pos.le) ?_
    have hL := hx.1
    linarith
  · rw [Nat.cast_min]
    refine le_min ?_ ((mul_le_mul_of_nonneg_right (Real.sin_le hx₀) scale_pos.le).trans hx.2)
    simpa using mul_le_mul_of_nonneg_right (Real.sin_le_one x) scale_pos.le

private theorem encloses_pi : Encloses (314159265358979, 314159265358980) Real.pi := by
  constructor <;> norm_num [scale] <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private theorem encloses_four {a : Bounds} {x : ℝ} (h : Encloses a x) :
    Encloses (4 * a.1, 4 * a.2) (4 * x) := by
  change ((4 * a.1 : ℕ) : ℝ) ≤ 4 * x * scale ∧ 4 * x * scale ≤ ((4 * a.2 : ℕ) : ℝ)
  push_cast
  constructor <;> linarith [h.1, h.2]

theorem distance_bounds_correct (k j : ℕ) : Encloses (distanceBounds k j) (sqDist (pt k) (pt j)) := by
  let d := max k j - min k j
  let x : ℝ := d * (2 - φ)
  let t := |x - round x|
  have hk : Encloses (rootBounds k) (Real.sqrt k) := rootBounds_correct k
  have hj : Encloses (rootBounds j) (Real.sqrt j) := rootBounds_correct j
  have hrad := encloses_abs_diff hk hj
  have hprod := encloses_mul hk hj
  have ht : Encloses (phaseBounds d) t := encloses_phase d
  have htheta := encloses_mul encloses_pi ht
  have ht0 : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  have ht1 : Real.pi * t ≤ Real.pi / 2 := by
    have hh := mul_le_mul_of_nonneg_left (abs_sub_round x) Real.pi_pos.le
    linarith
  have hsin := encloses_sine htheta ht0 ht1
  have hsin' : Real.sin (Real.pi * t) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
    rw [← abs_sin_pi_of_integer_error x (round x) (abs_sub_round x), sq_abs]
  have hangle : Real.sin (Real.pi * x) ^ 2 =
      Real.sin (Real.pi * (((j : ℝ) - k) * (2 - φ))) ^ 2 := by
    rcases le_total k j with h | h
    · simp [x, d, max_eq_right h, min_eq_left h, Nat.cast_sub h]
    · have he : Real.pi * x = -(Real.pi * (((j : ℝ) - k) * (2 - φ))) := by
        simp [x, d, max_eq_left h, min_eq_right h, Nat.cast_sub h]
        ring
      rw [he, Real.sin_neg, neg_sq]
  have hr : Encloses (boundsSq (absDiffBounds (rootBounds k) (rootBounds j)))
      ((Real.sqrt j - Real.sqrt k) ^ 2) := by
    have h := encloses_mul hrad hrad
    rw [← sq, sq_abs, show (Real.sqrt k - Real.sqrt j) ^ 2 = (Real.sqrt j - Real.sqrt k) ^ 2 by ring] at h
    exact h
  have ha := encloses_mul (encloses_four hprod) (encloses_mul hsin hsin)
  rw [← sq, hsin', hangle, ← mul_assoc (4 : ℝ)] at ha
  rw [squared_distance_radial_angular]
  unfold distanceBounds Encloses
  dsimp only
  rw [Nat.cast_add, Nat.cast_add, add_mul]
  exact ⟨add_le_add hr.1 ha.1, add_le_add hr.2 ha.2⟩

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

private theorem int_root_bounds (n : ℕ) : (n.sqrt : ℝ) ≤ √(n : ℝ) ∧ √(n : ℝ) ≤ (n.sqrt : ℝ) + 1 := by
  constructor
  · apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast Nat.sqrt_le' n
  · apply Real.sqrt_le_iff.2
    exact ⟨by positivity, by exact_mod_cast (show n ≤ (n.sqrt + 1) ^ 2 from (Nat.lt_succ_sqrt' n).le)⟩

private theorem phase_chord_scaled (k j : ℕ) :
    (2 : ℝ) * (phaseLower (max k j - min k j) : ℝ) ≤
      |Real.sin (Real.pi * (((j : ℝ) - k) * (2 - φ)))| * scale := by
  let d := max k j - min k j
  let x := (d : ℝ) * (2 - φ)
  let t := |x - round x|
  have ht₀ : 0 ≤ t := abs_nonneg _
  have ht₁ : t ≤ 1 / 2 := abs_sub_round x
  have hphase := (div_le_iff₀ scale_pos).mp (phase_lower_correct d (round x))
  have hs := Real.mul_le_sin (mul_nonneg Real.pi_pos.le ht₀)
    (by linarith [mul_le_mul_of_nonneg_left ht₁ Real.pi_pos.le] : Real.pi * t ≤ Real.pi / 2)
  have hchord : 2 * t ≤ |Real.sin (Real.pi * x)| := by
    rw [abs_sin_pi_of_integer_error x (round x) ht₁]
    calc
      _ = (2 / Real.pi) * (Real.pi * t) := by field_simp
      _ ≤ _ := hs
  have hangle : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * (((j : ℝ) - k) * (2 - φ)))| := by
    rcases le_total k j with h | h
    · simp [x, d, max_eq_right h, min_eq_left h, Nat.cast_sub h]
    · have he : Real.pi * x = -(Real.pi * (((j : ℝ) - k) * (2 - φ))) := by
        simp [x, d, max_eq_left h, min_eq_right h, Nat.cast_sub h]
        ring
      rw [he, Real.sin_neg, abs_neg]
  rw [← hangle]
  have h := mul_le_mul_of_nonneg_right hchord scale_pos.le
  linarith

/-- Low-precision radial bounds and the sine chord give a cheap lower bound
on squared distance. The result is scaled by the square of the fixed-point denominator. -/
theorem chord_lower_sound (k j : ℕ) : (chordLower k j : ℝ) ≤ sqDist (pt k) (pt j) * (scale : ℝ) ^ 2 := by
  let gap := max (k.sqrt - (j.sqrt + 1)) (j.sqrt - (k.sqrt + 1))
  let phase := phaseLower (max k j - min k j)
  let angle := Real.pi * (((j : ℝ) - k) * (2 - φ))
  obtain ⟨hkL, hkU⟩ := int_root_bounds k
  obtain ⟨hjL, hjU⟩ := int_root_bounds j
  have hg : (gap : ℝ) ≤ |√(j : ℝ) - √(k : ℝ)| := by
    unfold gap
    rw [Nat.cast_max]
    apply max_le
    · apply cast_trunc_sub_le (abs_nonneg _)
      push_cast
      exact (sub_le_sub hkL hjU).trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · apply cast_trunc_sub_le (abs_nonneg _)
      push_cast
      exact (sub_le_sub hjL hkU).trans (le_abs_self _)
  have hradial := (sq_le_sq₀ (Nat.cast_nonneg gap) (abs_nonneg _)).mpr hg
  rw [sq_abs] at hradial
  have hroot := mul_le_mul hkL hjL (Nat.cast_nonneg j.sqrt) (by positivity : 0 ≤ √(k : ℝ))
  have hs : (2 : ℝ) * (phase : ℝ) ≤ |Real.sin angle| * scale := phase_chord_scaled k j
  have hsin := (sq_le_sq₀ (by positivity) (by positivity)).mpr hs
  rw [mul_pow, mul_pow, sq_abs] at hsin
  have ha := mul_le_mul hroot hsin (by positivity : 0 ≤ (2 : ℝ) ^ 2 * (phase : ℝ) ^ 2)
    (by positivity : 0 ≤ √(k : ℝ) * √(j : ℝ))
  have hr := mul_le_mul_of_nonneg_right hradial (sq_nonneg (scale : ℝ))
  rw [squared_distance_radial_angular]
  change ((gap ^ 2 * scale ^ 2 + 16 * k.sqrt * j.sqrt * phase ^ 2 : ℕ) : ℝ) ≤
    ((√(j : ℝ) - √(k : ℝ)) ^ 2 + 4 * √(k : ℝ) * √(j : ℝ) * Real.sin angle ^ 2) * (scale : ℝ) ^ 2
  push_cast
  nlinarith only [ha, hr]

end OMA.A396911

namespace OMA.A396911

open OMA.S_oeis_a396911

private theorem distance_comm (k j : ℕ) : sqDist (pt k) (pt j) = sqDist (pt j) (pt k) := by
  unfold sqDist
  ring

private theorem near_mem_scale {b k j : ℕ} (hb : 32 ≤ b) (hk : b ^ 2 ≤ k)
    (hk' : k < 4 * b ^ 2) (hne : j ≠ k) (hnear : sqDist (pt k) (pt j) < 4) :
    j ∈ (closeOffsets b).flatMap (fun d => [k - d, k + d]) := by
  let d := max k j - min k j
  have hdiff : |(j : ℝ) - k| = d := by
    rcases le_total k j with h | h
    · have h' : (k : ℝ) ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (sub_nonneg.mpr h')]
      simp [d, h, Nat.cast_sub h]
    · have h' : (j : ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonpos (sub_nonpos.mpr h')]
      simp [d, h, Nat.cast_sub h]
  have hbR : (32 : ℝ) ≤ b := by exact_mod_cast hb
  have hkR : (b : ℝ) ^ 2 ≤ k := by exact_mod_cast hk
  have hkR' : (k : ℝ) < 4 * (b : ℝ) ^ 2 := by exact_mod_cast hk'
  have hroot : Real.sqrt k < 2 * (b : ℝ) :=
    (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have hdR : (d : ℝ) ≤ 8 * (b : ℝ) + 4 := by
    have h := radial_window hnear
    rw [hdiff] at h
    linarith
  have hd : d ≤ 8 * b + 4 := by exact_mod_cast hdR
  have hsmall : 8 * (b : ℝ) + 4 ≤ (b : ℝ) ^ 2 / 2 := by
    nlinarith [sq_nonneg ((b : ℝ) - 16)]
  have hjR : (b : ℝ) ^ 2 / 2 ≤ j := by
    have h := neg_le_abs ((j : ℝ) - k)
    rw [hdiff] at h
    linarith
  have hrootk : (b : ℝ) ≤ Real.sqrt k := (Real.le_sqrt (by positivity) (by positivity)).2 hkR
  have hrootj : (b : ℝ) / 2 ≤ Real.sqrt j :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith)
  have hprod : (b : ℝ) ^ 2 / 2 ≤ Real.sqrt k * Real.sqrt j := by
    have h := mul_le_mul hrootk hrootj (by positivity) (by positivity)
    nlinarith
  have hb0 : 0 < b := by omega
  have hd0 : 1 ≤ d := by
    dsimp [d]
    omega
  rcases le_total k j with hkj | hjk
  · have he : d = j - k := by simp [d, hkj]
    have hphase : phaseLower d * b < scale := by
      by_contra! hf
      rw [he] at hf
      exact (not_le_of_gt hnear) (phase_excludes_offset hkj hb0 hprod hf)
    have hmem : d ∈ closeOffsets b := by
      rw [closeOffsets, List.mem_filter]
      exact ⟨List.mem_range'_1.2 (by omega), decide_eq_true_eq.mpr hphase⟩
    apply List.mem_flatMap.mpr
    refine ⟨d, hmem, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (by omega)
  · have he : d = k - j := by simp [d, hjk]
    have hphase : phaseLower d * b < scale := by
      by_contra! hf
      rw [he] at hf
      rw [distance_comm] at hnear
      rw [mul_comm] at hprod
      exact (not_le_of_gt hnear) (phase_excludes_offset hjk hb0 hprod hf)
    have hmem : d ∈ closeOffsets b := by
      rw [closeOffsets, List.mem_filter]
      exact ⟨List.mem_range'_1.2 (by omega), decide_eq_true_eq.mpr hphase⟩
    apply List.mem_flatMap.mpr
    refine ⟨d, hmem, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl (by omega)

private theorem near_mem_small {k j : ℕ} (hnear : sqDist (pt k) (pt j) < 4) :
    j ∈ rowCandidates 0 k := by
  have hroot : Real.sqrt k < (k.sqrt : ℝ) + 1 := by
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    exact_mod_cast (show k < (k.sqrt + 1) ^ 2 from Nat.lt_succ_sqrt' k)
  have hwin : |(j : ℝ) - k| < (smallWindow k : ℝ) := by
    have h := radial_window hnear
    unfold smallWindow
    push_cast
    linarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hwin
  have hmajor : j ≤ k + smallWindow k := by
    have h : (j : ℝ) ≤ k + (smallWindow k : ℝ) := by linarith
    exact_mod_cast h
  have hminor : k ≤ j + smallWindow k := by
    have h : (k : ℝ) ≤ j + (smallWindow k : ℝ) := by linarith
    exact_mod_cast h
  change j ∈ List.range' (k - smallWindow k) (k + smallWindow k + 1 - (k - smallWindow k))
  apply List.mem_range'_1.mpr
  omega

theorem row_unique_nearest {b k winner j : ℕ} {visited : List ℕ}
    (hb : b = 0 ∨ 32 ≤ b ∧ b ^ 2 ≤ k ∧ k < 4 * b ^ 2)
    (hcur : k ∈ visited) (hrow : rowCheck b visited k winner = true)
    (hnew : j ∉ visited) (hnear : sqDist (pt k) (pt j) ≤ sqDist (pt k) (pt winner)) :
    j = winner := by
  let u := (distanceBounds k winner).2
  have hu := (distance_bounds_correct k winner).2
  have hj := (distance_bounds_correct k j).1
  have hle : sqDist (pt k) (pt j) * scale ≤ (u : ℝ) :=
    (mul_le_mul_of_nonneg_right hnear scale_pos.le).trans hu
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hrow
  have hcut : (u : ℝ) < (4 : ℝ) * scale := by exact_mod_cast hrow.1.2
  have hjcut : sqDist (pt k) (pt j) < 4 :=
    (mul_lt_mul_iff_left₀ scale_pos).mp (hle.trans_lt hcut)
  have hne : j ≠ k := fun h => hnew (h ▸ hcur)
  have hmem : j ∈ rowCandidates b k := by
    rcases hb with rfl | ⟨hb, hk, hk'⟩
    · exact near_mem_small hjcut
    · have hb' : b ≠ 0 := by omega
      simpa [rowCandidates, hb', cachedOffsets_eq] using near_mem_scale hb hk hk' hne hjcut
  have hcomp := List.all_eq_true.mp hrow.2 j hmem
  simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq] at hcomp
  rcases hcomp with ((h | h) | h) | h
  · exact (hnew h).elim
  · exact h
  · have hc : (u : ℝ) * scale < (chordLower k j : ℝ) := by exact_mod_cast h
    have hl : sqDist (pt k) (pt j) * (scale : ℝ) ^ 2 ≤ (u : ℝ) * scale := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle scale_pos.le
    exact (not_le_of_gt (hc.trans_le (chord_lower_sound k j)) hl).elim
  · have hcontr : (u : ℝ) < ((distanceBounds k j).1 : ℝ) := by exact_mod_cast h
    exact (not_le_of_gt hcontr (hj.trans hle)).elim

private theorem mem_visited_iff {indices : List ℕ} (w : ℕ → ℕ) {n : ℕ}
    (hn : n < indices.length) (he : ∀ i ≤ n, w i = rowIndex indices i) (j : ℕ) :
    j ∈ indices.take (n + 1) ↔ ∃ i ≤ n, w i = j := by
  rw [List.mem_take_iff_getElem]
  have hv (i : ℕ) (hi : i < min (n + 1) indices.length) :
      w i = indices[i]'(lt_of_lt_of_le hi (min_le_right _ _)) := by
    have hin := lt_of_lt_of_le hi (min_le_left (n + 1) indices.length)
    rw [he i (by omega), rowIndex, List.getElem?_eq_getElem (lt_of_lt_of_le hi (min_le_right _ _))]
    rfl
  constructor
  · rintro ⟨i, hi, hj⟩
    have hin := lt_of_lt_of_le hi (min_le_left (n + 1) indices.length)
    exact ⟨i, by omega, (hv i hi).trans hj⟩
  · rintro ⟨i, hi, hj⟩
    have hlt : i < min (n + 1) indices.length := by omega
    exact ⟨i, hlt, (hv i hlt).symm.trans hj⟩

theorem walk_eq_of_checked_rows (indices : List ℕ) (scales : ℕ → ℕ) (N : ℕ)
    (hN : N < indices.length) (hzero : rowIndex indices 0 = 0)
    (hrows : ∀ n < N,
      let b := scales n
      let k := rowIndex indices n
      (b = 0 ∨ 32 ≤ b ∧ b ^ 2 ≤ k ∧ k < 4 * b ^ 2) ∧
        rowCheck b (indices.take (n + 1)) k (rowIndex indices (n + 1)) = true)
    (w : ℕ → ℕ) (hw : IsNearestWalk w) (n : ℕ) (hn : n ≤ N) :
    w n = rowIndex indices n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hw.1.trans hzero.symm
    | succ n =>
      have hlt : n < N := by omega
      have he (i : ℕ) (hi : i ≤ n) : w i = rowIndex indices i := ih i (by omega) (by omega)
      let v := indices.take (n + 1)
      let k := rowIndex indices n
      let a := rowIndex indices (n + 1)
      let b := scales n
      have hv (j : ℕ) : j ∈ v ↔ ∃ i ≤ n, w i = j := mem_visited_iff w (by omega) he j
      have hs : (b = 0 ∨ 32 ≤ b ∧ b ^ 2 ≤ k ∧ k < 4 * b ^ 2) ∧ rowCheck b v k a = true := hrows n hlt
      have hk : w n = k := he n le_rfl
      have hcur : k ∈ v := (hv k).2 ⟨n, le_rfl, hk⟩
      have hnew : w (n + 1) ∉ v := by
        intro hh
        obtain ⟨i, hi, hiw⟩ := (hv _).1 hh
        exact (hw.2 n).1 i hi hiw.symm
      have ha : a ∉ v := by
        have h := hs.2
        simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
        intro ha
        have hc : v.contains a = true := List.contains_iff_mem.mpr ha
        have hh := h.1.1
        rw [hc] at hh
        contradiction
      have hnearest := (hw.2 n).2 a (fun i hi hh => ha ((hv a).2 ⟨i, hi, hh.symm⟩))
      rw [hk] at hnearest
      exact row_unique_nearest hs.1 hcur hs.2 hnew hnearest

end OMA.A396911

namespace OMA.A396911

/-- The candidate indices for the first 460 steps. -/
private def prefixIndices : List ℕ := [
  0, 1, 4, 9, 17, 30, 43, 64, 85, 106, 127, 161,
  195, 229, 263, 297, 331, 386, 441, 496, 551, 606, 661, 716,
  771, 826, 881, 970, 1059, 1148, 1237, 1326, 1415, 1504, 1593, 1682,
  1771, 1860, 1949, 2038, 2127, 2216, 2305, 2449, 2593, 2737, 2881, 3025,
  3169, 3313, 3457, 3601, 3745, 3889, 4033, 4177, 4321, 4465, 4609, 4753,
  4897, 5041, 5185, 5329, 5473, 5617, 5761, 5905, 6138, 6371, 6604, 6837,
  7070, 7303, 7536, 7769, 8002, 8235, 8468, 8701, 8934, 9167, 9400, 9633,
  9866, 10099, 10332, 10565, 10798, 11031, 11264, 11497, 11730, 11963, 12196, 12429,
  12662, 12895, 13128, 13361, 13594, 13827, 14060, 14293, 14526, 14759, 14992, 15225,
  15458, 15691, 16068, 16445, 16822, 17199, 17576, 17953, 18330, 18707, 19084, 19461,
  19838, 20215, 20592, 20969, 21346, 21723, 22100, 22477, 22854, 23231, 23608, 23985,
  24362, 24739, 25116, 25493, 25870, 26247, 26624, 27001, 27378, 27755, 28132, 28509,
  28886, 29263, 29640, 30017, 30394, 30771, 31148, 31525, 31902, 32279, 32656, 33033,
  33410, 33787, 34164, 34541, 34918, 35295, 35672, 36049, 36426, 36803, 37180, 37557,
  37934, 38311, 38688, 39065, 39442, 39819, 40196, 40573, 40950, 41560, 42170, 42780,
  43390, 44000, 44610, 45220, 45830, 46440, 47050, 47660, 48270, 48880, 49490, 50100,
  50710, 51320, 51930, 52540, 53150, 53760, 54370, 54980, 55590, 56200, 56810, 57420,
  58030, 58640, 59250, 59860, 60470, 61080, 61690, 62300, 62910, 63520, 64130, 64740,
  65350, 65960, 66570, 67180, 67790, 68400, 69010, 69620, 70230, 70840, 71450, 72060,
  72670, 73280, 73890, 74500, 75110, 75720, 76330, 76940, 77550, 78160, 78770, 79380,
  79990, 80600, 81210, 81820, 82430, 83040, 83650, 84260, 84870, 85480, 86090, 86700,
  87310, 87920, 88530, 89140, 89750, 90360, 90970, 91580, 92190, 92800, 93410, 94020,
  94630, 95240, 95850, 96460, 97070, 97680, 98290, 98900, 99510, 100120, 100730, 101340,
  101950, 102560, 103170, 103780, 104390, 105000, 105610, 106220, 106830, 107817, 108804, 109791,
  110778, 111765, 112752, 113739, 114726, 115713, 116700, 117687, 118674, 119661, 120648, 121635,
  122622, 123609, 124596, 125583, 126570, 127557, 128544, 129531, 130518, 131505, 132492, 133479,
  134466, 135453, 136440, 137427, 138414, 139401, 140388, 141375, 142362, 143349, 144336, 145323,
  146310, 147297, 148284, 149271, 150258, 151245, 152232, 153219, 154206, 155193, 156180, 157167,
  158154, 159141, 160128, 161115, 162102, 163089, 164076, 165063, 166050, 167037, 168024, 169011,
  169998, 170985, 171972, 172959, 173946, 174933, 175920, 176907, 177894, 178881, 179868, 180855,
  181842, 182829, 183816, 184803, 185790, 186777, 187764, 188751, 189738, 190725, 191712, 192699,
  193686, 194673, 195660, 196647, 197634, 198621, 199608, 200595, 201582, 202569, 203556, 204543,
  205530, 206517, 207504, 208491, 209478, 210465, 211452, 212439, 213426, 214413, 215400, 216387,
  217374, 218361, 219348, 220335, 221322, 222309, 223296, 224283, 225270, 226257, 227244, 228231,
  229218, 230205, 231192, 232179, 233166, 234153, 235140, 236127, 237114, 238101, 239088, 240075,
  241062, 242049, 243036, 244023, 245010, 245997, 246984, 247971, 248958, 249945, 250932, 251919,
  252906, 253893, 254880, 255867, 256854, 257841, 258828, 259815, 260802, 261789, 262776, 263763,
  264750, 265737, 266724, 267711, 268698, 269685, 270672, 271659, 272646, 273633, 274620, 275607,
  276594, 277581, 278568, 279555, 280542]

private def prefixIndex (n : ℕ) : ℕ := rowIndex prefixIndices n

private def prefixScale (k : ℕ) : ℕ :=
  if k < 1024 then 0
  else if k < 4096 then 32
  else if k < 16384 then 64
  else if k < 65536 then 128
  else if k < 262144 then 256
  else 512

private def prefixRow (n : ℕ) : Bool :=
  let k := prefixIndex n
  let b := prefixScale k
  decide (b = 0 ∨ 32 ≤ b ∧ b ^ 2 ≤ k ∧ k < 4 * b ^ 2) &&
    rowCheck b (prefixIndices.take (n + 1)) k (prefixIndex (n + 1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_0 : (List.range' 0 14).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_14 : (List.range' 14 14).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_28 : (List.range' 28 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_60 : (List.range' 60 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_92 : (List.range' 92 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_124 : (List.range' 124 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_156 : (List.range' 156 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_188 : (List.range' 188 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_220 : (List.range' 220 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_252 : (List.range' 252 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_284 : (List.range' 284 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_316 : (List.range' 316 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_348 : (List.range' 348 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_380 : (List.range' 380 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_412 : (List.range' 412 32).all prefixRow = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_rows_444 : (List.range' 444 16).all prefixRow = true := by
  decide +kernel

private theorem prefix_rows (n : ℕ) (hn : n < 460) : prefixRow n = true := by
  by_cases h0 : n < 14
  · exact List.all_eq_true.mp prefix_rows_0 n (List.mem_range'_1.mpr (by omega))
  by_cases h14 : n < 28
  · exact List.all_eq_true.mp prefix_rows_14 n (List.mem_range'_1.mpr (by omega))
  by_cases h28 : n < 60
  · exact List.all_eq_true.mp prefix_rows_28 n (List.mem_range'_1.mpr (by omega))
  by_cases h60 : n < 92
  · exact List.all_eq_true.mp prefix_rows_60 n (List.mem_range'_1.mpr (by omega))
  by_cases h92 : n < 124
  · exact List.all_eq_true.mp prefix_rows_92 n (List.mem_range'_1.mpr (by omega))
  by_cases h124 : n < 156
  · exact List.all_eq_true.mp prefix_rows_124 n (List.mem_range'_1.mpr (by omega))
  by_cases h156 : n < 188
  · exact List.all_eq_true.mp prefix_rows_156 n (List.mem_range'_1.mpr (by omega))
  by_cases h188 : n < 220
  · exact List.all_eq_true.mp prefix_rows_188 n (List.mem_range'_1.mpr (by omega))
  by_cases h220 : n < 252
  · exact List.all_eq_true.mp prefix_rows_220 n (List.mem_range'_1.mpr (by omega))
  by_cases h252 : n < 284
  · exact List.all_eq_true.mp prefix_rows_252 n (List.mem_range'_1.mpr (by omega))
  by_cases h284 : n < 316
  · exact List.all_eq_true.mp prefix_rows_284 n (List.mem_range'_1.mpr (by omega))
  by_cases h316 : n < 348
  · exact List.all_eq_true.mp prefix_rows_316 n (List.mem_range'_1.mpr (by omega))
  by_cases h348 : n < 380
  · exact List.all_eq_true.mp prefix_rows_348 n (List.mem_range'_1.mpr (by omega))
  by_cases h380 : n < 412
  · exact List.all_eq_true.mp prefix_rows_380 n (List.mem_range'_1.mpr (by omega))
  by_cases h412 : n < 444
  · exact List.all_eq_true.mp prefix_rows_412 n (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp prefix_rows_444 n (List.mem_range'_1.mpr (by omega))

set_option maxRecDepth 20000 in
private theorem prefix_length : prefixIndices.length = 461 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem prefix_values :
    prefixIndex 0 = 0 ∧ prefixIndex 459 = 279555 ∧ prefixIndex 460 = 280542 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_at_most_quadratic :
    (List.range 461).all (fun n => decide (2 * prefixIndex n ≤ 3 * n ^ 2)) = true := by
  decide +kernel

end OMA.A396911

namespace OMA.A396911

open OMA.S_oeis_a396911

/-- Every walk satisfying the registered rule has the checked prefix, including
walks whose tie-breaking is left unspecified. -/
theorem walk_has_prefix (w : ℕ → ℕ) (hw : IsNearestWalk w) (n : ℕ) (hn : n ≤ 460) :
    w n = prefixIndex n := by
  refine walk_eq_of_checked_rows prefixIndices (fun i => prefixScale (prefixIndex i)) 460
    (by rw [prefix_length]; decide) prefix_values.1 ?_ w hw n hn
  intro i hi
  have h := prefix_rows i hi
  unfold prefixRow at h
  obtain ⟨hscale, hrow⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨of_decide_eq_true hscale, hrow⟩

theorem walk_initial_bound (w : ℕ → ℕ) (hw : IsNearestWalk w) (n : ℕ) (hn : n ≤ 460) :
    (w n : ℝ) ≤ 3 / 2 * (n : ℝ) ^ 2 := by
  rw [walk_has_prefix w hw n hn]
  have h := List.all_eq_true.mp prefix_at_most_quadratic n (List.mem_range.mpr (by omega))
  have hr : (2 : ℝ) * (prefixIndex n : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by
    exact_mod_cast decide_eq_true_eq.mp h
  linarith

theorem walk_prefix_end (w : ℕ → ℕ) (hw : IsNearestWalk w) :
    w 459 = 279555 ∧ w 460 = 280542 := by
  exact ⟨(walk_has_prefix w hw 459 (by decide)).trans prefix_values.2.1,
    (walk_has_prefix w hw 460 (by decide)).trans prefix_values.2.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem prefix_le_last : (List.range 461).all (fun i => decide (prefixIndex i ≤ 280542)) = true := by
  decide +kernel

theorem walk_prefix_indices_le (w : ℕ → ℕ) (hw : IsNearestWalk w) (i : ℕ) (hi : i ≤ 460) :
    w i ≤ w 460 := by
  rw [walk_has_prefix w hw i hi, (walk_prefix_end w hw).2]
  exact decide_eq_true_eq.mp (List.all_eq_true.mp prefix_le_last i (List.mem_range.mpr (by omega)))

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

private theorem distance_lt_of_bounds {k a b : ℕ}
    (h : (distanceBounds k a).2 < (distanceBounds k b).1) :
    sqDist (pt k) (pt a) < sqDist (pt k) (pt b) := by
  have ha := (distance_bounds_correct k a).2
  have hb := (distance_bounds_correct k b).1
  have hc : ((distanceBounds k a).2 : ℝ) < ((distanceBounds k b).1 : ℝ) := by exact_mod_cast h
  exact (mul_lt_mul_iff_left₀ scale_pos).mp (ha.trans_lt (hc.trans_le hb))

set_option maxRecDepth 2000 in
theorem prefix_transition_signs :
    sqDist (pt 279555) (pt (279555 + 987)) < sqDist (pt 279555) (pt (279555 + 1597)) ∧
    sqDist (pt 280542) (pt (280542 + 1597)) < sqDist (pt 280542) (pt (280542 + 987)) := by
  constructor <;> apply distance_lt_of_bounds <;> decide +kernel

theorem prefix_step_lower_bound : φ ^ 18 / (4 * Real.pi) < 460 := by
  have hα : φ ≤ (1618034 / 1000000 : ℝ) := by
    have h : √5 ≤ (2236068 / 1000000 : ℝ) :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    unfold Real.goldenRatio
    linarith
  apply (div_lt_iff₀ (by positivity)).mpr
  calc
    φ ^ 18 ≤ (1618034 / 1000000 : ℝ) ^ 18 := pow_le_pow_left₀ Real.goldenRatio_pos.le hα _
    _ < 460 * (4 * (3.14159 : ℝ)) := by norm_num
    _ < _ := by linarith [Real.pi_gt_d20]

end OMA.A396911

open scoped goldenRatio

namespace OMA.A396911

open OMA.S_oeis_a396911

private theorem initial_transition_bracket : (279555 : ℝ) < transition 16 ∧ transition 16 < 280542 := by
  have h16 : 16 ≤ (16 : ℕ) := le_rfl
  have hF : Nat.fib 16 = 987 := by decide
  have hG : Nat.fib 17 = 1597 := by decide
  have hleft : stepModel 279555 16 < stepModel 279555 17 := by
    have h := prefix_transition_signs.1
    rw [← hF, ← hG, ← step_model_registered_distance 279555 16 (by decide),
      ← step_model_registered_distance 279555 17 (by decide)] at h
    simpa only [Nat.cast_ofNat] using h
  have hright : stepModel 280542 17 < stepModel 280542 16 := by
    have h := prefix_transition_signs.2
    rw [← hF, ← hG, ← step_model_registered_distance 280542 16 (by decide),
      ← step_model_registered_distance 280542 17 (by decide)] at h
    simpa only [Nat.cast_ofNat] using h
  constructor
  · by_contra! h
    have hh := (fibonacci_gap_strict_mono h16).monotoneOn (transition_pos h16)
      (show (0 : ℝ) < 279555 by norm_num) h
    change stepModel (transition 16) 16 - stepModel (transition 16) 17 ≤
      stepModel 279555 16 - stepModel 279555 17 at hh
    have he : stepModel (transition 16) 16 = stepModel (transition 16) 17 := (transition_spec h16).2
    linarith only [hleft, hh, he]
  · by_contra! h
    exact (not_le_of_gt hright) (step_before_transition_le h16 (by norm_num) h)

private theorem starting_plateau_entry (w : ℕ → ℕ) (hw : IsNearestWalk w) : PlateauEntry w 17 460 := by
  obtain ⟨ha, hb⟩ := walk_prefix_end w hw
  have hF : Nat.fib 16 = 987 := by decide
  have hIndex : 17 - 1 = (16 : ℕ) := by decide
  have h := initial_transition_bracket
  refine ⟨by decide, ?_, ?_, ?_, walk_prefix_indices_le w hw, ?_⟩
  · rw [hIndex, hb]
    exact h.2.le
  · rw [hIndex, hb, hF]
    push_cast
    linarith only [h.1]
  · norm_num only [hIndex, show 460 - 1 = (459 : ℕ) by decide, ha, hb, hF]
  · left
    rw [hIndex, hb]
    exact h.2

private theorem starting_plateau_time : plateau_time_bound 17 460 := by
  unfold plateau_time_bound
  have hp : 0 < φ ^ 18 / (4 * Real.pi) := by positivity
  have h := prefix_step_lower_bound
  push_cast
  linarith only [hp, h]

private theorem walk_bound_over_plateaux (w : ℕ → ℕ) (hw : IsNearestWalk w) :
    ∀ r : ℕ, ∃ n : ℕ, r ≤ n ∧ PlateauEntry w (17 + r) n ∧ plateau_time_bound (17 + r) n ∧
      ∀ i ≤ n, (w i : ℝ) ≤ 3 / 2 * (i : ℝ) ^ 2 := by
  intro r
  induction r with
  | zero => exact ⟨460, by decide, starting_plateau_entry w hw, starting_plateau_time, fun i hi => walk_initial_bound w hw i hi⟩
  | succ r ih =>
    obtain ⟨n, hrn, hentry, htime, hPast⟩ := ih
    have hm : 17 ≤ 17 + r := by omega
    obtain ⟨L, hL, hNew, hTrav⟩ := plateau_extend hw hm hentry
    have hEnd : transition (17 + r) ≤ (w (n + L) : ℝ) := by
      have hh := hNew.lower
      simpa only [show 17 + r + 1 - 1 = 17 + r by omega] using hh
    have hLower := plateau_length_lower hm hentry.upper hEnd (hTrav L le_rfl)
    refine ⟨n + L, by omega, hNew, plateau_time_bound_next htime hLower, ?_⟩
    intro i hi
    by_cases h : i ≤ n
    · exact hPast i h
    · have he : i = n + (i - n) := by omega
      have hR : i - n ≤ L := by omega
      rw [he, hTrav (i - n) hR]
      exact plateau_linear_bound (i := i - n) hm hentry.upper htime

end OMA.A396911

theorem OMA.solution : type_of% @OMA.S_oeis_a396911.main := by
  intro w hw n
  obtain ⟨k, hn, _, _, h⟩ := OMA.A396911.walk_bound_over_plateaux w hw n
  exact h n hn
