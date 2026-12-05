import OMAStatements.S_oeis_a210245
namespace OMA.R_oeis_a210245_R1
open Finset
open OMA.S_oeis_a210245

lemma moment_sum (n : ℕ) :
    HasSum (fun k : ℕ => (k : ℝ)^n * (-1/2 : ℝ)^k) (s n) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) n
    (r := -1/2) (by norm_num)).hasSum
  have eqv : s n = ∑' k : ℕ, (k:ℝ)^n * (-1/2:ℝ)^k := by
    unfold s
    apply tsum_congr
    intro k
    rw [div_pow]
    ring
  rw [eqv]
  exact h

lemma zero_moment : s 0 = 2/3 := by
  have h := moment_sum 0
  have g := hasSum_geometric_of_norm_lt_one (ξ := (-1/2 : ℝ)) (by norm_num)
  have hh : HasSum (fun k : ℕ => (-1/2:ℝ)^k) (s 0) := by simpa using h
  calc
    s 0 = _ := hh.unique g
    _ = 2/3 := by norm_num

lemma recurrence (n : ℕ) (hn : 0 < n) :
    3 * s n = -(∑ j ∈ range n, (n.choose j : ℝ) * s j) := by
  let r : ℝ := -1/2
  have h (j : ℕ) : HasSum (fun k : ℕ => (k : ℝ)^j * r^k) (s j) := moment_sum j
  have hb : HasSum
      (fun k : ℕ => ∑ j ∈ range (n+1), (n.choose j : ℝ) * ((k : ℝ)^j * r^k))
      (∑ j ∈ range (n+1), (n.choose j : ℝ) * s j) :=
    hasSum_sum fun j _ => (h j).mul_left _
  have term (k : ℕ) : ((k+1 : ℕ) : ℝ)^n * r^(k+1) =
      r * (∑ j ∈ range (n+1), (n.choose j : ℝ) * ((k : ℝ)^j * r^k)) := by
    rw [Nat.cast_add,Nat.cast_one,add_pow,pow_succ,Finset.sum_mul]
    simp only [one_pow, mul_one]
    rw [mul_comm r, Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  have shift := (h n).summable.tsum_eq_zero_add
  rw [(h n).tsum_eq] at shift
  simp only [Nat.cast_zero,zero_pow hn.ne',zero_mul,zero_add,term] at shift
  rw [(hb.mul_left r).tsum_eq, sum_range_succ] at shift
  simp only [Nat.choose_self,Nat.cast_one,one_mul] at shift
  dsimp [r] at shift
  linarith

/-- Every scaled moment is twice an odd integer, which settles nonvanishing for all orders. -/
lemma scaled_moment (n : ℕ) :
    ∃ z : ℤ, (z : ZMod 2) = 1 ∧ (3:ℝ)^(n+1)*s n = 2*(z:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      exact ⟨1,by norm_num,by rw [zero_moment]; norm_num⟩
    let z (j : ℕ) : ℤ := if h : j < n then (ih j h).choose else 0
    have prop (j : ℕ) (hj : j<n) :
        (z j : ZMod 2)=1 ∧ (3:ℝ)^(j+1)*s j = 2*(z j:ℝ) := by
      simpa [z,hj] using (ih j hj).choose_spec
    let w : ℤ := -(∑ j ∈ range n, (n.choose j : ℤ)*3^(n-1-j)*z j)
    refine ⟨w,?_,?_⟩
    · have hc : (∑ j ∈ range (n+1), (n.choose j : ZMod 2)) = (2:ZMod 2)^n := by
        simpa using congrArg (fun t : ℕ => (t : ZMod 2)) (Nat.sum_range_choose n)
      rw [sum_range_succ] at hc
      have two : (2 : ZMod 2) = 0 := by decide
      simp only [two, zero_pow hn, Nat.choose_self, Nat.cast_one] at hc
      change ((-(∑ j ∈ range n, (n.choose j : ℤ)*3^(n-1-j)*z j) : ℤ) : ZMod 2) = _
      push_cast
      have eq3 : (3:ZMod 2) = 1 := by decide
      simp only [eq3,one_pow,mul_one]
      rw [sum_congr rfl (fun j hj => by rw [(prop j (mem_range.mp hj)).1,mul_one])]
      linear_combination -hc
    · calc
        (3:ℝ)^(n+1)*s n = 3^n*(3*s n) := by ring
        _ = -(∑ j ∈ range n, 3^n*((n.choose j : ℝ)*s j)) := by
          rw [recurrence n (Nat.pos_of_ne_zero hn), mul_neg, Finset.mul_sum]
        _ = 2*(w:ℝ) := by
          dsimp [w]
          push_cast
          rw [mul_neg,Finset.mul_sum]
          congr 1
          apply sum_congr rfl
          intro j hj
          have lt := mem_range.mp hj
          have he : n-1-j + (j+1) = n := by omega
          have hh := (prop j lt).2
          rw [← he, pow_add]
          -- Keep the original exponent on the right when rewriting n.
          simp only [he] at *
          linear_combination (3:ℝ)^(n-1-j) * (n.choose j : ℝ) * hh

lemma nonzero_moment (n : ℕ) : s n ≠ 0 := by
  obtain ⟨z,ho,hz⟩ := scaled_moment n
  intro h
  rw [h,mul_zero] at hz
  have : (z:ℝ)=0 := by linarith
  have iz : z=0 := by exact_mod_cast this
  simp [iz] at ho


open Real Filter

/-- The distance to the nearest zero of cosine bounds its magnitude from below. -/
lemma angle_separation (x B : ℝ) (h : ∀ j : ℤ, B ≤ |2*x/π - (2*j+1)|) :
    B ≤ |cos x| := by
  let j : ℤ := ⌊x/π⌋
  have lo : (j:ℝ)*π ≤ x := (le_div_iff₀ pi_pos).mp (Int.floor_le _)
  have hi : x < ((j:ℝ)+1)*π := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one _)
  let y := π/2 - (x-j*π)
  have hy : |y| ≤ π/2 := abs_le.mpr ⟨by dsimp [y]; linarith,by dsimp [y]; linarith⟩
  have eqv : 2*x/π - (2*(j:ℝ)+1) = -(2/π*y) := by
    dsimp [y]; field_simp; ring
  have trig : |sin y| = |cos x| := by
    dsimp [y]
    rw [sin_pi_div_two_sub,cos_sub_int_mul_pi,abs_mul,abs_zpow]
    norm_num
  calc
    B ≤ _ := h j
    _ = 2/π*|y| := by rw [eqv,abs_neg,abs_mul,abs_of_pos (by positivity : 0<2/π)]
    _ ≤ _ := mul_abs_le_abs_sin hy
    _ = _ := trig

/-- Bound the entire contribution of the more distant conjugate poles, uniformly in their phases. -/
lemma tail_bound (q : ℕ) (hq : 2 ≤ q) (phase : ℕ → ℝ) (E : ℝ)
    (h : HasSum (fun k : ℕ =>
      (sqrt ((log 2)^2 + π^2) / sqrt ((log 2)^2 + ((2*(k:ℝ)+3)*π)^2))^q *
        cos (phase k)) E) : |E| ≤ 3*(3/8:ℝ)^q := by
  have pi3 := pi_gt_three
  have ll : 0 ≤ log 2 := log_nonneg (by norm_num)
  have lu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have top : sqrt ((log 2)^2 + π^2) ≤ 9/8*π := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [sq_nonneg (π-3),mul_nonneg (sub_nonneg.mpr lu) (by linarith : 0≤1+log 2)]
  let f (k : ℕ) := 1/((k:ℝ)+1)
  have local_bound (k : ℕ) :
      |(sqrt ((log 2)^2 + π^2) / sqrt ((log 2)^2 + ((2*(k:ℝ)+3)*π)^2))^q *
        cos (phase k)| ≤ 3*(3/8:ℝ)^q * (f k - f (k+1)) := by
    let d : ℝ := 2*(k:ℝ)+3
    have dk : 0 < d := by dsimp [d]; positivity
    have dp : 0 < d*π := mul_pos dk pi_pos
    have bot : d*π ≤ sqrt ((log 2)^2+(d*π)^2) :=
      (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [sq_nonneg (log 2)])
    have rat : sqrt ((log 2)^2+π^2) / sqrt ((log 2)^2+(d*π)^2) ≤ (3/8)*(3/d) := by
      calc
        _ ≤ (9/8*π)/(d*π) := div_le_div₀ (by positivity) top dp bot
        _ = _ := by field_simp; ring
    have v1 : 3/d ≤ 1 := (div_le_one dk).mpr (by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) k])
    have square : (3/d)^2 ≤ 3*(f k-f (k+1)) := by
      dsimp [d,f]
      push_cast
      field_simp
      nlinarith [sq_nonneg (k:ℝ)]
    change |(sqrt _ / sqrt ((log 2)^2+(d*π)^2))^q * cos _| ≤ _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (sqrt ((log 2)^2+π^2) / sqrt ((log 2)^2+(d*π)^2))^q)]
    calc
      _ ≤ (sqrt ((log 2)^2+π^2) / sqrt ((log 2)^2+(d*π)^2))^q * 1 :=
        mul_le_mul_of_nonneg_left (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩) (by positivity)
      _ ≤ ((3/8)*(3/d))^q := by simpa using pow_le_pow_left₀ (by positivity) rat q
      _ = _ := mul_pow _ _ _
      _ ≤ (3/8:ℝ)^q * (3/d)^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) v1 hq) (by positivity)
      _ ≤ (3/8:ℝ)^q * (3*(f k-f (k+1))) := by gcongr
      _ = _ := by ring
  apply le_of_tendsto' h.tendsto_sum_nat.abs
  intro N
  calc
    _ ≤ _ := abs_sum_le_sum_abs ..
    _ ≤ _ := sum_le_sum (fun k _ => local_bound k)
    _ = 3*(3/8:ℝ)^q * (f 0 - f N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := by
      have hN : 0≤f N := by dsimp [f]; positivity
      have h0 : f 0=1 := by norm_num [f]
      rw [h0]
      nlinarith [mul_nonneg hN (by positivity : 0 ≤ (3/8:ℝ)^q)]

open Real Filter
open scoped UpperHalfPlane ComplexConjugate

/-- The Eisenstein-series Fourier expansion at the point with nome -1/2 gives the exact poles. -/
lemma poles (n : ℕ) (hn : 0 < n) :
    HasSum (fun k : ℤ => 1 /
      (((Real.log 2 : ℝ) : ℂ) - (2*(k:ℂ)+1)*(Real.pi:ℂ)*Complex.I)^(n+1))
      ((s n : ℂ)/(n.factorial:ℂ)) := by
  let z : UpperHalfPlane :=
    ⟨(1/2:ℂ) + (((Real.log 2/(2*π) : ℝ) : ℂ))*Complex.I, by
      simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div, Complex.mul_I_im, Complex.ofReal_re, zero_add]
      exact div_pos (log_pos (by norm_num : (1:ℝ)<2)) (mul_pos (by norm_num : (0:ℝ)<2) pi_pos)⟩
  let C : ℂ := -2*(π:ℂ)*Complex.I
  have hc : C ≠ 0 := by dsimp [C]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have nome : Complex.exp (2*(π:ℂ)*Complex.I*z) = -1/2 := by
    have he : 2*(π:ℂ)*Complex.I*z = π*Complex.I - ((Real.log 2:ℝ):ℂ) := by
      change 2*_*_*((1/2:ℂ)+_ * _) = _
      push_cast
      field_simp
      linear_combination (Real.log 2:ℂ)*Complex.I_sq
    rw [he,Complex.exp_sub,Complex.exp_pi_mul_I,← Complex.ofReal_exp]
    rw [Real.exp_log (by norm_num)]
    norm_num
  have mom : ∑' k : ℕ, (k:ℂ)^n * (-1/2:ℂ)^k = (s n:ℂ) := by
    rw [← (moment_sum n).tsum_eq, Complex.ofReal_tsum]
    simp
  have he := EisensteinSeries.qExpansion_identity hn z
  rw [nome,mom] at he
  change ∑' k : ℤ, 1 / ((z:ℂ) + k)^(n+1) = C^(n+1)/(n.factorial:ℂ)*(s n:ℂ) at he
  have nz : C^(n+1)/(n.factorial:ℂ)*(s n:ℂ) ≠ 0 :=
    mul_ne_zero (div_ne_zero (pow_ne_zero _ hc) (by exact_mod_cast n.factorial_ne_zero))
      (by exact_mod_cast nonzero_moment n)
  have su : Summable (fun k : ℤ => 1 / ((z:ℂ) + k)^(n+1)) := by
    by_contra bad
    exact nz (he.symm.trans (tsum_eq_zero_of_not_summable bad))
  have hs := su.hasSum
  rw [he] at hs
  have hs' := hs.div_const (C^(n+1))
  have rhs : C^(n+1)/(n.factorial:ℂ)*(s n:ℂ)/C^(n+1) = (s n:ℂ)/(n.factorial:ℂ) := by
    field_simp
  rw [rhs] at hs'
  refine hs'.congr_fun fun k => ?_
  symm
  change 1/((z:ℂ)+k)^(n+1)/C^(n+1) = _
  rw [div_div, ← mul_pow]
  congr 2
  change ((1/2:ℂ)+_*Complex.I+k)*(-2*_*Complex.I) = _
  push_cast
  field_simp
  linear_combination -((Real.log 2:ℂ))*Complex.I_sq

/-- Real part of an inverse power in polar coordinates, in the right half-plane. -/
lemma polar (a b : ℝ) (ha : 0 < a) (q : ℕ) :
    (1/((a:ℂ) + (b:ℂ)*Complex.I)^q : ℂ).re =
      cos ((q:ℝ)*arctan (b/a)) / (sqrt (a^2+b^2))^q := by
  let z : ℂ := (a:ℂ)+(b:ℂ)*Complex.I
  have hr : z.re = a := by simp [z]
  have hi : z.im = b := by simp [z]
  have hn : ‖z‖ = sqrt (a^2+b^2) := by
    rw [Complex.norm_def,Complex.normSq_apply,hr,hi]; ring_nf
  have harg : z.arg = arctan (b/a) := by
    rw [← hi,← hr,← Complex.tan_arg]
    exact (arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (hr ▸ ha)))
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (hr ▸ ha)))).symm
  have w : (1/z^q : ℂ) = Complex.exp ((-(q:ℂ)*z.arg)*Complex.I)/ (‖z‖:ℂ)^q := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_pow,← Complex.exp_nat_mul, show (-(q:ℂ)*z.arg)*Complex.I = -((q:ℂ)*(z.arg*Complex.I)) by ring, Complex.exp_neg]
    ring
  change (1/z^q : ℂ).re = _
  rw [w,← Complex.ofReal_pow,Complex.div_ofReal_re,Complex.exp_re]
  rw [show -(q:ℂ)*z.arg*Complex.I = ((-((q:ℝ)*z.arg):ℝ):ℂ)*Complex.I by push_cast; ring]
  simp only [Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero, Complex.mul_I_im,
    Complex.ofReal_re, cos_neg, one_mul, harg, hn]

lemma pole_error (n : ℕ) (hn : 0 < n) :
    |s n * (sqrt ((log 2)^2+π^2))^(n+1)/(2*n.factorial) -
        cos (((n:ℝ)+1)*arctan (π/log 2))| ≤ 3*(3/8:ℝ)^(n+1) := by
  let R : ℝ := sqrt ((log 2)^2+π^2)
  let g (k : ℕ) : ℝ := (R / sqrt ((log 2)^2+((2*(k:ℝ)+1)*π)^2))^(n+1) *
    cos (((n:ℝ)+1)*arctan (((2*(k:ℝ)+1)*π)/log 2))
  have hp := (Complex.hasSum_re (poles n hn).nat_add_neg_add_one).mul_left (R^(n+1)/2)
  have term (k : ℕ) :
      g k = R^(n+1)/2 *
        (1 / (((log 2 : ℝ):ℂ) - (2*((k:ℤ):ℂ)+1)*π*Complex.I)^(n+1) +
          1 / (((log 2 : ℝ):ℂ) - (2*((-((k:ℤ)+1):ℤ):ℂ)+1)*π*Complex.I)^(n+1) : ℂ).re := by
    let b : ℝ := (2*(k:ℝ)+1)*π
    have h1 : (((log 2 : ℝ):ℂ) - (2*((k:ℤ):ℂ)+1)*π*Complex.I) =
        ((log 2:ℝ):ℂ) + ((-b:ℝ):ℂ)*Complex.I := by dsimp [b]; push_cast; ring
    have h2 : (((log 2 : ℝ):ℂ) - (2*((-((k:ℤ)+1):ℤ):ℂ)+1)*π*Complex.I) =
        ((log 2:ℝ):ℂ) + (b:ℂ)*Complex.I := by dsimp [b]; push_cast; ring
    rw [h1,h2,Complex.add_re,polar _ _ (log_pos (by norm_num)),polar _ _ (log_pos (by norm_num))]
    simp only [neg_div,arctan_neg,mul_neg,cos_neg,neg_sq,Nat.cast_add,Nat.cast_one]
    dsimp [g,b]
    rw [div_pow]
    ring
  have sumG : HasSum g (s n * R^(n+1)/(2*n.factorial)) := by
    have v : s n * R^(n+1)/(2*n.factorial) =
        R^(n+1)/2 * ((s n:ℂ)/(n.factorial:ℂ)).re := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.ofReal_re]
      ring
    rw [v]
    exact hp.congr_fun term
  have Rpos : 0 < R := by dsimp [R]; positivity
  have g0 : g 0 = cos (((n:ℝ)+1)*arctan (π/log 2)) := by simp [g, R, Rpos.ne']
  have tail := (hasSum_nat_add_iff' 1).mpr sumG
  simp only [sum_range_one,g0] at tail
  apply tail_bound (n+1) (by omega) (fun k => ((n:ℝ)+1)*arctan (((2*(k:ℝ)+3)*π)/log 2))
  refine tail.congr_fun fun k => ?_
  dsimp [g,R]
  push_cast
  ring_nf

/-- A single certified rational approximant separates a whole interval of denominators. -/
lemma denominator_block (A : ℝ) (a : ℤ) (b Q q : ℕ) (hcop : IsCoprime (b:ℤ) a)
    (hq : 0<q) (hqQ : q≤Q) (hQb : Q<b)
    (herr : (Q:ℝ)*|(b:ℝ)*A - (a:ℝ)| ≤ 1/2) (m : ℤ) :
    1/(2*(b:ℝ)) ≤ |(q:ℝ)*A - (m:ℝ)| := by
  have hb : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0<b)
  have distinct : (q:ℤ)*a - (b:ℤ)*m ≠ 0 := by
    intro eq
    have dvd : (b:ℤ) ∣ (q:ℤ)*a := ⟨m,sub_eq_zero.mp eq⟩
    have d : b ∣ q := by exact_mod_cast hcop.dvd_of_dvd_mul_right dvd
    have := Nat.le_of_dvd hq d
    omega
  have distI : (1:ℤ) ≤ |(q:ℤ)*a - (b:ℤ)*m| := by
    have := abs_pos.mpr distinct
    omega
  have distR : (1:ℝ) ≤ |(q:ℝ)*(a:ℝ) - (b:ℝ)*(m:ℝ)| := by exact_mod_cast distI
  have tri : |(q:ℝ)*(a:ℝ)-(b:ℝ)*(m:ℝ)| ≤
      (b:ℝ)*|(q:ℝ)*A-(m:ℝ)| + (q:ℝ)*|(b:ℝ)*A-(a:ℝ)| := by
    have e : (q:ℝ)*(a:ℝ)-(b:ℝ)*(m:ℝ) =
        (b:ℝ)*((q:ℝ)*A-(m:ℝ)) - (q:ℝ)*((b:ℝ)*A-(a:ℝ)) := by ring
    rw [e]
    simpa only [←sub_eq_add_neg,abs_neg,abs_mul,abs_of_nonneg hb.le,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)] using
      abs_add_le ((b:ℝ)*((q:ℝ)*A-(m:ℝ))) (-((q:ℝ)*((b:ℝ)*A-(a:ℝ))))
  have small : (q:ℝ)*|(b:ℝ)*A-(a:ℝ)| ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) (abs_nonneg _)).trans herr
  apply (div_le_iff₀ (by positivity : 0 < 2*(b:ℝ))).mpr
  linarith

/-- Finite certified angle bounds. The two rational approximants suffice for all the intervening
denominators. Desk note 484157 gives a reproducible interval-arithmetic certificate. -/
def H1 : Prop :=
  let A := 2*arctan (π/log 2)/π
  (∀ q : ℕ, 2 ≤ q → q ≤ 32 → ∀ j : ℤ, 3*(3/8:ℝ)^q ≤ |(q:ℝ)*A-(2*(j:ℝ)+1)|) ∧
  (∀ L Q : ℕ, (L=33 ∧ Q=10000 ∨ L=10001 ∧ Q=10^1000+1) →
    ∃ (a : ℤ) (b : ℕ), IsCoprime (b:ℤ) a ∧ Q<b ∧
      (Q:ℝ)*|(b:ℝ)*A-(a:ℝ)| ≤ 1/2 ∧ 3*(3/8:ℝ)^L ≤ 1/(2*(b:ℝ)))

/-- Beyond the certified range only exponential approximations to an odd numerator can obstruct
the proposed sign. This inhomogeneous Diophantine assertion is the remaining infinite problem. -/
def H2 : Prop :=
  ∀ q : ℕ, 10^1000+1 < q → ∀ j : ℤ,
    3*(3/8:ℝ)^q ≤ |(q:ℝ)*(2*arctan (π/log 2)/π)-(2*(j:ℝ)+1)|

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210245.main := by
  rintro ⟨small,cert⟩ large n
  by_cases hn : n=0
  · subst n
    simp only [zero_moment, Nat.cast_zero,zero_add,one_mul]
    rw [sign_pos (by norm_num : (0:ℝ)<2/3),sign_pos (cos_arctan_pos _)]
  let q := n+1
  let T := arctan (π/log 2)
  let A := 2*T/π
  have q2 : 2≤q := by dsimp [q]; omega
  have sep (j : ℤ) : 3*(3/8:ℝ)^q ≤ |(q:ℝ)*A-(2*(j:ℝ)+1)| := by
    by_cases tiny : q≤32
    · exact small q q2 tiny j
    by_cases big : 10^1000+1<q
    · exact large q big j
    have block (L Q : ℕ) (hs : L=33 ∧ Q=10000 ∨ L=10001 ∧ Q=10^1000+1)
        (hl : L≤q) (hu : q≤Q) :
        3*(3/8:ℝ)^q ≤ |(q:ℝ)*A-(2*(j:ℝ)+1)| := by
      obtain ⟨a,b,co,hb,approx,hbound⟩ := cert L Q hs
      have d := denominator_block A a b Q q co (by omega) hu hb approx (2*j+1)
      push_cast at d
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num : (3/8:ℝ)≤1) hl)
        (by norm_num : (0:ℝ)≤3)).trans (hbound.trans d)
    by_cases mid : q≤10000
    · exact block 33 10000 (Or.inl ⟨rfl,rfl⟩) (by omega) mid
    · exact block 10001 (10^1000+1) (Or.inr ⟨rfl,rfl⟩) (by omega) (le_of_not_gt big)
  let x := ((n:ℝ)+1)*T
  have ang : 3*(3/8:ℝ)^q ≤ |cos x| := by
    apply angle_separation
    intro j
    convert sep j using 2 <;> dsimp [x,A,q] <;> push_cast <;> ring
  let D := (sqrt ((log 2)^2+π^2))^q/(2*n.factorial)
  have posD : 0<D := by dsimp [D]; positivity
  have err : |s n * D - cos x| ≤ 3*(3/8:ℝ)^q := by
    simpa only [D,q,x,T,mul_div_assoc] using pole_error n (Nat.pos_of_ne_zero hn)
  have nz := nonzero_moment n
  have ne : cos x ≠ 0 := fun e => by rw [e,abs_zero] at ang; linarith [show (0:ℝ)<3*(3/8:ℝ)^q by positivity]
  change SignType.sign (s n) = SignType.sign (cos x)
  rcases lt_or_gt_of_ne ne with neg | pos
  · rw [abs_of_neg neg] at ang
    have le : s n*D ≤ 0 := by linarith [(abs_le.mp err).2]
    have sn : s n < 0 := by
      by_contra! h
      exact (not_lt_of_ge le) (mul_pos (lt_of_le_of_ne h nz.symm) posD)
    exact (_root_.sign_neg sn).trans (_root_.sign_neg neg).symm
  · rw [abs_of_pos pos] at ang
    have le : 0 ≤ s n*D := by linarith [(abs_le.mp err).1]
    exact (sign_pos (lt_of_le_of_ne ((mul_nonneg_iff_of_pos_right posD).mp le) nz.symm)).trans (sign_pos pos).symm

end OMA.R_oeis_a210245_R1
