import OMAStatements.S_mo_74679
import Mathlib

/-
Proof of the first estimate of the question, with the constant `C = 2`. It follows the hint in the
answer on the page for the arithmetic part (Möbius inversion), but replaces the Euler-Maclaurin
formula by a summation by parts against the counting function.

Write `c = φ(q)/q`, `τ = τ(q)` and, for `a ≤ t`, let `N(t)` be the number of integers `k` with
`a < k ≤ t` and `(k,q) = 1`.

1. Counting (`count_bound`). `N(t) = ∑_{d ∣ q} μ(d) #{a < k ≤ t : d ∣ k}` because
   `∑_{d ∣ (k,q)} μ(d)` is `1` if `(k,q) = 1` and `0` otherwise (`card_coprime`). The number of
   multiples of `d` in `(a, t]` differs from `(t - a)/d` by at most `2` (`card_dvd_bound`), and
   `c = ∑_{d ∣ q} μ(d)/d` (`totient_div`). Hence `|N(t) - c (t - a)| ≤ 2 τ`.
2. Summation by parts. For an integer `k` in `(a, b]`, `f(k) = f(b) - ∫_k^b f'`, and `∫_k^b f'` is
   the integral over `[a,b]` of `f'` times the indicator of `[k, ∞)`. Summing over `k`
   (`abel`): `∑ f(k) = N(b) f(b) - ∫_a^b N(t) f'(t) dt`. In the same way (`parts`)
   `∫_a^b f = (b - a) f(b) - ∫_a^b (t - a) f'(t) dt`.
3. Therefore (`estimate`)
   `∑ f(k) - c ∫_a^b f = f(b) (N(b) - c (b - a)) - ∫_a^b (N(t) - c (t - a)) f'(t) dt`,
   which is at most `2 τ (|f(b)| + ∫_a^b |f'|)` in absolute value by step 1.
-/

namespace OMA.Aux74679

open Set MeasureTheory

/-! ### Counting integers coprime to `q` in an interval -/

theorem divisors_gcd (q : ℕ) (hq : 0 < q) (k : ℤ) :
    (Int.gcd k q).divisors = q.divisors.filter (fun d : ℕ => (d : ℤ) ∣ k) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Int.gcd, Int.natAbs_natCast, Nat.dvd_gcd_iff,
    Int.natCast_dvd]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨⟨h2, hq.ne'⟩, h1⟩
  · rintro ⟨⟨h2, -⟩, h1⟩
    exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_right hq.ne'⟩

theorem coprime_indicator (q : ℕ) (hq : 0 < q) (k : ℤ) :
    (if Int.gcd k q = 1 then (1 : ℤ) else 0) =
      ∑ d ∈ q.divisors, if (d : ℤ) ∣ k then ArithmeticFunction.moebius d else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F (Int.gcd k q))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h, divisors_gcd q hq k, Finset.sum_filter]

theorem card_coprime (q : ℕ) (hq : 0 < q) (A B : ℤ) :
    (((Finset.Ioc A B).filter (fun k : ℤ => Int.gcd k q = 1)).card : ℤ) =
      ∑ d ∈ q.divisors, ArithmeticFunction.moebius d *
        (((Finset.Ioc A B).filter (fun k : ℤ => (d : ℤ) ∣ k)).card : ℤ) := by
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_congr rfl fun k _ => coprime_indicator q hq k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem totient_div (q : ℕ) (hq : 0 < q) :
    (q.totient : ℝ) / q = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / d := by
  have h1 : ∀ n : ℕ, 0 < n → ∑ i ∈ n.divisors, ((Nat.totient i : ℕ) : ℝ) = (n : ℝ) :=
    fun n _ => by rw [← Nat.cast_sum, Nat.sum_totient]
  have h2 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i : ℕ => ((Nat.totient i : ℕ) : ℝ)) (g := fun n : ℕ => (n : ℝ))).1 h1 q hq
  rw [Nat.sum_divisorsAntidiagonal fun i j => (ArithmeticFunction.moebius i : ℝ) * (j : ℝ)] at h2
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  rw [← h2, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div hd' hd0]
  field_simp

theorem card_dvd_bound (a t : ℝ) (hat : a ≤ t) (d : ℕ) (hd : 0 < d) :
    |((((Finset.Ioc ⌊a⌋ ⌊t⌋).filter (fun k : ℤ => (d : ℤ) ∣ k)).card : ℤ) : ℝ) - (t - a) / d| ≤ 2 := by
  have hdz : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have h := Int.Ioc_filter_dvd_card ⌊a⌋ ⌊t⌋ hdz
  have hfl : ⌊a⌋ ≤ ⌊t⌋ := Int.floor_mono hat
  have hdq : (0 : ℚ) < ((d : ℤ) : ℚ) := by exact_mod_cast hd
  have hmono : ⌊(⌊a⌋ : ℚ) / ((d : ℤ) : ℚ)⌋ ≤ ⌊(⌊t⌋ : ℚ) / ((d : ℤ) : ℚ)⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast hfl) hdq.le)
  rw [max_eq_left (sub_nonneg.2 hmono)] at h
  rw [h]
  simp only [Int.cast_natCast]
  have hdr : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  -- floors of the rational quotients, seen in the reals
  have e1 : ((⌊(⌊t⌋ : ℚ) / (d : ℚ)⌋ : ℤ) : ℝ) = (⌊((⌊t⌋ : ℤ) : ℝ) / (d : ℝ)⌋ : ℤ) := by
    have := Rat.floor_cast (α := ℝ) ((⌊t⌋ : ℚ) / (d : ℚ))
    push_cast at this
    rw [this]
  have e2 : ((⌊(⌊a⌋ : ℚ) / (d : ℚ)⌋ : ℤ) : ℝ) = (⌊((⌊a⌋ : ℤ) : ℝ) / (d : ℝ)⌋ : ℤ) := by
    have := Rat.floor_cast (α := ℝ) ((⌊a⌋ : ℚ) / (d : ℚ))
    push_cast at this
    rw [this]
  push_cast
  rw [e1, e2]
  have t1 := Int.floor_le t
  have t2 := Int.lt_floor_add_one t
  have a1 := Int.floor_le a
  have a2 := Int.lt_floor_add_one a
  have x1 := Int.floor_le (((⌊t⌋ : ℤ) : ℝ) / (d : ℝ))
  have x2 := Int.lt_floor_add_one (((⌊t⌋ : ℤ) : ℝ) / (d : ℝ))
  have y1 := Int.floor_le (((⌊a⌋ : ℤ) : ℝ) / (d : ℝ))
  have y2 := Int.lt_floor_add_one (((⌊a⌋ : ℤ) : ℝ) / (d : ℝ))
  have hinv : (1 : ℝ) / d ≤ 1 := by rw [div_le_one hdpos]; exact hdr
  have k1 : ((⌊t⌋ : ℤ) : ℝ) / d ≤ t / d := div_le_div_of_nonneg_right t1 hdpos.le
  have k2 : (t - 1) / d ≤ ((⌊t⌋ : ℤ) : ℝ) / d :=
    div_le_div_of_nonneg_right (by linarith) hdpos.le
  have k3 : ((⌊a⌋ : ℤ) : ℝ) / d ≤ a / d := div_le_div_of_nonneg_right a1 hdpos.le
  have k4 : (a - 1) / d ≤ ((⌊a⌋ : ℤ) : ℝ) / d :=
    div_le_div_of_nonneg_right (by linarith) hdpos.le
  have s1 : (t - 1) / d = t / d - 1 / d := by ring
  have s2 : (a - 1) / d = a / d - 1 / d := by ring
  have s3 : (t - a) / d = t / d - a / d := by ring
  rw [abs_le]
  constructor <;> linarith

theorem count_bound (q : ℕ) (hq : 0 < q) (a t : ℝ) (hat : a ≤ t) :
    |(((Finset.Ioc ⌊a⌋ ⌊t⌋).filter (fun k : ℤ => Int.gcd k q = 1)).card : ℝ) -
        (q.totient : ℝ) / q * (t - a)| ≤ 2 * (q.divisors.card : ℝ) := by
  have h1 : (((Finset.Ioc ⌊a⌋ ⌊t⌋).filter (fun k : ℤ => Int.gcd k q = 1)).card : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ((((Finset.Ioc ⌊a⌋ ⌊t⌋).filter (fun k : ℤ => (d : ℤ) ∣ k)).card : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (card_coprime q hq ⌊a⌋ ⌊t⌋)
    push_cast at this
    push_cast
    exact this
  rw [h1, totient_div q hq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℝ) *
          ((((Finset.Ioc ⌊a⌋ ⌊t⌋).filter (fun k : ℤ => (d : ℤ) ∣ k)).card : ℤ) : ℝ) -
          (ArithmeticFunction.moebius d : ℝ) / d * (t - a))|
      ≤ ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ) *
          ((((Finset.Ioc ⌊a⌋ ⌊t⌋).filter (fun k : ℤ => (d : ℤ) ∣ k)).card : ℤ) : ℝ) -
          (ArithmeticFunction.moebius d : ℝ) / d * (t - a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ q.divisors, (2 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 := Nat.pos_of_mem_divisors hd
        have hb := card_dvd_bound a t hat d hd0
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := d)
          exact_mod_cast this
        have e : (ArithmeticFunction.moebius d : ℝ) *
            ((((Finset.Ioc ⌊a⌋ ⌊t⌋).filter (fun k : ℤ => (d : ℤ) ∣ k)).card : ℤ) : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) / d * (t - a) =
            (ArithmeticFunction.moebius d : ℝ) *
              (((((Finset.Ioc ⌊a⌋ ⌊t⌋).filter (fun k : ℤ => (d : ℤ) ∣ k)).card : ℤ) : ℝ) -
                (t - a) / d) := by ring
        rw [e, abs_mul]
        calc _ ≤ 1 * 2 := mul_le_mul hmu hb (abs_nonneg _) zero_le_one
          _ = 2 := by norm_num
    _ = 2 * (q.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Summation by parts -/

section analysis

variable {a b : ℝ} {f f' : ℝ → ℝ}

theorem ftc (hfc : ContinuousOn f (Icc a b)) (hf'c : ContinuousOn f' (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v)
    (hv : v ≤ b) : ∫ t in u..v, f' t = f v - f u :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv (hfc.mono (Icc_subset_Icc hu hv))
    (fun x hx => hd x ⟨lt_of_le_of_lt hu hx.1, lt_of_lt_of_le hx.2 hv⟩)
    ((hf'c.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv)

theorem integrable_ind (hab : a ≤ b) (hf'c : ContinuousOn f' (Icc a b)) (k : ℝ) :
    IntervalIntegrable (fun t => (Ici k).indicator f' t) volume a b := by
  have h := hf'c.intervalIntegrable_of_Icc hab (μ := volume)
  exact ⟨h.1.indicator measurableSet_Ici, h.2.indicator measurableSet_Ici⟩

theorem integral_ind (hab : a ≤ b) (hfc : ContinuousOn f (Icc a b))
    (hf'c : ContinuousOn f' (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) {k : ℝ}
    (hk : a < k) (hkb : k ≤ b) : ∫ t in a..b, (Ici k).indicator f' t = f b - f k := by
  have hset : Ioc a b ∩ Ici k = Icc k b := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hk h1, h2⟩, h1⟩
  rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ici, hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hkb]
  exact ftc hfc hf'c hd hk.le hkb le_rfl

theorem abel (hab : a ≤ b) (hfc : ContinuousOn f (Icc a b)) (hf'c : ContinuousOn f' (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (T : Finset ℤ)
    (hT : ∀ k ∈ T, a < (k : ℝ) ∧ (k : ℝ) ≤ b) :
    IntervalIntegrable
        (fun t => ((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) * f' t) volume a b ∧
      ∑ k ∈ T, f (k : ℝ) = (T.card : ℝ) * f b -
        ∫ t in a..b, ((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) * f' t := by
  have hpt : ∀ t : ℝ, ((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) * f' t =
      ∑ k ∈ T, (Ici (k : ℝ)).indicator f' t := by
    intro t
    simp only [indicator_apply, mem_Ici]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hint : ∀ k ∈ T, IntervalIntegrable (fun t => (Ici (k : ℝ)).indicator f' t) volume a b :=
    fun k _ => integrable_ind hab hf'c k
  constructor
  · have h := IntervalIntegrable.sum T hint
    have e : (fun t => ((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) * f' t) =
        ∑ k ∈ T, fun t => (Ici (k : ℝ)).indicator f' t := by
      funext t
      rw [hpt t, Finset.sum_apply]
    rw [e]
    exact h
  · have h1 : ∀ k ∈ T, f (k : ℝ) = f b - ∫ t in a..b, (Ici (k : ℝ)).indicator f' t := by
      intro k hk
      rw [integral_ind hab hfc hf'c hd (hT k hk).1 (hT k hk).2]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← intervalIntegral.integral_finsetSum hint]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => (hpt t).symm

theorem parts (hab : a ≤ b) (hfc : ContinuousOn f (Icc a b)) (hf'c : ContinuousOn f' (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    IntervalIntegrable (fun t => (t - a) * f' t) volume a b ∧
      ∫ t in a..b, f t = (b - a) * f b - ∫ t in a..b, (t - a) * f' t := by
  have hlin : ContinuousOn (fun t : ℝ => t - a) (Icc a b) :=
    (continuous_id.sub continuous_const).continuousOn
  have hi1 : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun t => (t - a) * f' t) volume a b :=
    (hlin.mul hf'c).intervalIntegrable_of_Icc hab
  refine ⟨hi2, ?_⟩
  have key : ∫ t in a..b, (1 * f t + (t - a) * f' t) = (b - a) * f b - (a - a) * f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hlin.mul hfc)
      (fun x hx => ((hasDerivAt_id x).sub_const a).mul (hd x hx))
      (((continuousOn_const.mul hfc).add (hlin.mul hf'c)).intervalIntegrable_of_Icc hab)
  have hi1' : IntervalIntegrable (fun t => 1 * f t) volume a b := by simpa using hi1
  rw [intervalIntegral.integral_add hi1' hi2] at key
  simp only [one_mul, sub_self, zero_mul, sub_zero] at key
  linarith

end analysis

theorem estimate (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Icc a b)) (q : ℕ)
    (hq : 0 < q) :
    |(∑ k ∈ (Finset.Ioc ⌊a⌋ ⌊b⌋).filter (fun k : ℤ => Int.gcd k q = 1), f (k : ℝ)) -
        (Nat.totient q : ℝ) / q * ∫ x in a..b, f x| ≤
      2 * ((Nat.divisors q).card : ℝ) *
        (sSup ((fun x => |f x|) '' Icc a b) + ∫ x in a..b, |derivWithin f (Icc a b) x|) := by
  set f' : ℝ → ℝ := derivWithin f (Icc a b) with hf'
  set c : ℝ := (Nat.totient q : ℝ) / q with hc
  set τ : ℝ := ((Nat.divisors q).card : ℝ) with hτ
  set T : Finset ℤ := (Finset.Ioc ⌊a⌋ ⌊b⌋).filter (fun k : ℤ => Int.gcd k q = 1) with hTdef
  have hab' : a ≤ b := hab.le
  have hfc : ContinuousOn f (Icc a b) := hf.continuousOn
  have hf'c : ContinuousOn f' (Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x := fun x hx =>
    ((hf.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hT : ∀ k ∈ T, a < (k : ℝ) ∧ (k : ℝ) ≤ b := by
    intro k hk
    rw [hTdef, Finset.mem_filter, Finset.mem_Ioc] at hk
    exact ⟨Int.floor_lt.1 hk.1.1, Int.le_floor.1 hk.1.2⟩
  -- the counting function
  have hfilter : ∀ t, t ≤ b → T.filter (fun k : ℤ => (k : ℝ) ≤ t) =
      (Finset.Ioc ⌊a⌋ ⌊t⌋).filter (fun k : ℤ => Int.gcd k q = 1) := by
    intro t htb
    ext k
    simp only [hTdef, Finset.mem_filter, Finset.mem_Ioc, ← Int.le_floor]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, h2.trans (Int.floor_mono htb)⟩, h3⟩, h2⟩
  have hN : ∀ t ∈ Icc a b,
      |((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) - c * (t - a)| ≤ 2 * τ := by
    intro t ht
    rw [hfilter t ht.2]
    exact count_bound q hq a t ht.1
  have hTcard : T.filter (fun k : ℤ => (k : ℝ) ≤ b) = T :=
    Finset.filter_true_of_mem fun k hk => (hT k hk).2
  obtain ⟨hiN, hA⟩ := abel hab' hfc hf'c hd T hT
  obtain ⟨hiL, hB⟩ := parts hab' hfc hf'c hd
  have hτ0 : 0 ≤ τ := Nat.cast_nonneg _
  -- the error term as one integral
  have hE : (∑ k ∈ T, f (k : ℝ)) - c * ∫ x in a..b, f x =
      f b * ((T.card : ℝ) - c * (b - a)) -
        ∫ t in a..b, (((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) - c * (t - a)) * f' t := by
    have hsplit : ∫ t in a..b,
        (((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) - c * (t - a)) * f' t =
        (∫ t in a..b, ((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) * f' t) -
          c * ∫ t in a..b, (t - a) * f' t := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hiN
        (hiL.const_mul c)]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [hsplit, hA, hB]
    ring
  have hfb : |f b| ≤ sSup ((fun x => |f x|) '' Icc a b) :=
    le_csSup (isCompact_Icc.image_of_continuousOn hfc.abs).bddAbove
      (mem_image_of_mem _ (right_mem_Icc.2 hab'))
  have hi3 : IntervalIntegrable
      (fun t => (((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) - c * (t - a)) * f' t)
      volume a b := by
    have h := hiN.sub (hiL.const_mul c)
    refine h.congr fun t _ => ?_
    ring
  have hi4 : IntervalIntegrable (fun t => |f' t|) volume a b :=
    hf'c.abs.intervalIntegrable_of_Icc hab'
  have hint : |∫ t in a..b,
      (((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) - c * (t - a)) * f' t| ≤
      2 * τ * ∫ t in a..b, |f' t| := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t => (((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) - c * (t - a)) * f' t) hab'
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab' hi3.norm (hi4.const_mul (2 * τ)) fun t ht => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hN t ht) (abs_nonneg _)
  have hb1 : |f b * ((T.card : ℝ) - c * (b - a))| ≤ 2 * τ * |f b| := by
    rw [abs_mul, mul_comm]
    have := hN b (right_mem_Icc.2 hab')
    rw [hTcard] at this
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  rw [hE]
  calc |f b * ((T.card : ℝ) - c * (b - a)) -
        ∫ t in a..b, (((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) - c * (t - a)) * f' t|
      ≤ |f b * ((T.card : ℝ) - c * (b - a))| + |∫ t in a..b,
          (((T.filter (fun k : ℤ => (k : ℝ) ≤ t)).card : ℝ) - c * (t - a)) * f' t| := abs_sub _ _
    _ ≤ 2 * τ * |f b| + 2 * τ * ∫ t in a..b, |f' t| := add_le_add hb1 hint
    _ ≤ 2 * τ * (sSup ((fun x => |f x|) '' Icc a b) + ∫ t in a..b, |f' t|) := by
        have := mul_le_mul_of_nonneg_left hfb (by positivity : (0 : ℝ) ≤ 2 * τ)
        linarith

end OMA.Aux74679

theorem OMA.solution : type_of% @OMA.S_mo_74679.main :=
  ⟨2, fun a b hab f hf q hq => OMA.Aux74679.estimate a b hab f hf q hq⟩
