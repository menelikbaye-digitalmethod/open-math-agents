import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1` (MRT Fourier uniformity) to Theorem A.1 of MRT plus minor arcs

The target is the Matomäki–Radziwiłł–Tao Fourier uniformity estimate for non-pretentious
completely multiplicative `g` (log-averaged over `n ∈ (√X, X]`, uniformly in `α`, for `H` in a
bounded range). Following Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture*,
Algebra & Number Theory 9 (2015) (`arXiv:1503.05121`), we reduce it to:

1. (`H1`) **Theorem A.1 of MRT** (the Matomäki–Radziwiłł theorem for non-pretentious completely
   multiplicative functions, completely multiplicative case, integral form): the mean square of short
   sums `(1/h) ∑_{x < n ≤ x+h} f(n)` over `x ∈ [X, 2X]`, for `10 ≤ h ≤ exp(√(log X))`, is `≪ exp(-M) M + (log log h / log h)² + (log X)^(-1/50)`
   when `∑_{p ≤ X} (1 - Re(f(p) p^(-it)))/p ≥ M` for all `|t| ≤ X`.
2. (`H2`) **Minor arcs** (Section 3 of MRT): with `W = (log H)^(3/2)`, if `α` is within `W/(qH)` of a
   reduced fraction `a/q` with `W < q ≤ H/W`, the short exponential sums are `o(H)` on average over
   `n ∈ [Y, 2Y)`, uniformly over 1-bounded completely multiplicative `g`.

Everything else is proved here from scratch:
- dyadic decomposition of the logarithmic average and Dirichlet approximation of `α` with
  denominator `≤ H/W`, then reduction of the fraction to lowest terms;
- **major arcs** (`q ≤ W`) from `H1`: splitting `[1, H]` into blocks of length `L ≍ εH/W` on which
  `e(βj)` is nearly constant, grouping `m` by `d = gcd(m, q)` and the unit residue of `m/d` mod `q/d`,
  Cauchy–Schwarz plus Parseval over Dirichlet characters mod `q/d` (losing only `√q`), the fiber
  count for `n ↦ (n + kL)/d`, conversion of the integral in `H1` into a sum over unit intervals,
  and the harmonic bound `∑_{d ∣ q} 1/d ≤ 1 + log q`;
- transfer of the non-pretentiousness hypothesis from scale `X` to the scales `Z ∈ [Y/(2W), 2Y]`
  via a Chebyshev bound `∑_{Z < p ≤ Z³} 1/p ≪ 1` (from `θ(x) ≤ x log 4`);
- uniformity over the finite range of `H` and the explicit choice of all parameters.
-/

open Finset

namespace OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1

lemma char_orth {n : ℕ} [NeZero n] (x y : ZMod n) :
    ∑ χ : DirichletCharacter ℂ n, χ x * star (χ y) =
      if IsUnit y ∧ y = x then (n.totient : ℂ) else 0 := by
  by_cases hy : IsUnit y
  · have hst : ∀ χ : DirichletCharacter ℂ n, star (χ y) = χ y⁻¹ := by
      intro χ
      have h1 : χ y * χ y⁻¹ = 1 := by
        rw [← map_mul, ZMod.mul_inv_of_unit y hy, map_one]
      have hn : ‖χ y‖ = 1 := by
        obtain ⟨u, rfl⟩ := hy
        exact DirichletCharacter.unit_norm_eq_one χ u
      have hne : χ y ≠ 0 := by intro h; rw [h] at hn; simp at hn
      have : star (χ y) = (χ y)⁻¹ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp [Complex.star_def]
      rw [this, eq_comm]
      exact eq_inv_of_mul_eq_one_right h1
    simp_rw [hst]
    rw [Finset.sum_congr rfl (fun χ _ => mul_comm (χ x) (χ y⁻¹))]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x]
    simp [hy]
  · have : ∀ χ : DirichletCharacter ℂ n, χ y = 0 := fun χ => χ.map_nonunit hy
    simp [this, hy]

lemma parseval_cx {n : ℕ} [NeZero n] (J : Finset ℕ) (F : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ n, (∑ m ∈ J, F m * χ (m : ZMod n)) * star (∑ m ∈ J, F m * χ (m : ZMod n)) =
      n.totient * ∑ b ∈ (univ : Finset (ZMod n)).filter IsUnit,
        (∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m) *
          star (∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m) := by
  have lhs : ∀ χ : DirichletCharacter ℂ n,
      (∑ m ∈ J, F m * χ (m : ZMod n)) * star (∑ m ∈ J, F m * χ (m : ZMod n)) =
        ∑ m ∈ J, ∑ m' ∈ J, (F m * star (F m')) * (χ (m : ZMod n) * star (χ (m' : ZMod n))) := by
    intro χ
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [star_mul']; ring
  simp_rw [lhs]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset (DirichletCharacter ℂ n)))]
  simp_rw [← Finset.mul_sum, char_orth]
  have rhs : ∀ b : ZMod n,
      (∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m) *
          star (∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m) =
        ∑ m ∈ J, ∑ m' ∈ J, if (m : ZMod n) = b ∧ (m' : ZMod n) = b then F m * star (F m') else 0 := by
    intro b
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter]
    split_ifs with h1 <;> simp [h1]
  simp_rw [rhs]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_filter]
  by_cases hu : IsUnit (m' : ZMod n) ∧ (m' : ZMod n) = m
  · rw [if_pos hu, Finset.sum_eq_single (m' : ZMod n)]
    · rw [if_pos hu.1, if_pos ⟨hu.2.symm, rfl⟩]; ring
    · intro b _ hb
      split_ifs with h1 h2 <;> simp_all
    · simp
  · rw [if_neg hu, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with h1 h2
    · exfalso; apply hu; rw [h2.1, h2.2]; exact ⟨h1, rfl⟩
    · simp
    · simp

lemma char_parseval {n : ℕ} [NeZero n] (J : Finset ℕ) (F : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ n, ‖∑ m ∈ J, F m * χ (m : ZMod n)‖ ^ 2 =
      n.totient * ∑ b ∈ (univ : Finset (ZMod n)).filter IsUnit,
        ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m‖ ^ 2 := by
  have hsq : ∀ w : ℂ, (‖w‖ ^ 2 : ℝ) = (w * star w).re := by
    intro w; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hsq]
  rw [← Complex.re_sum, parseval_cx, ← Complex.re_sum]
  simp [Complex.re_ofReal_mul]

lemma card_units_filter_le (n : ℕ) [NeZero n] :
    ((univ : Finset (ZMod n)).filter IsUnit).card ≤ n.totient := by
  classical
  have hsub : (univ : Finset (ZMod n)).filter IsUnit ⊆
      Finset.image (Units.val : (ZMod n)ˣ → ZMod n) (Finset.univ : Finset (ZMod n)ˣ) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨u, rfl⟩ := hx.2
    exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ZMod n)ˣ).card := Finset.card_image_le
    _ = n.totient := by rw [Finset.card_univ, ZMod.card_units_eq_totient]

lemma char_cs {n : ℕ} [NeZero n] (J : Finset ℕ) (F : ℕ → ℂ) :
    ∑ b ∈ (univ : Finset (ZMod n)).filter IsUnit,
        ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m‖ ≤
      Real.sqrt (∑ χ : DirichletCharacter ℂ n, ‖∑ m ∈ J, F m * χ (m : ZMod n)‖ ^ 2) := by
  rw [char_parseval]
  set s := (univ : Finset (ZMod n)).filter IsUnit
  have h1 := sq_sum_le_card_mul_sum_sq (s := s)
    (f := fun b => ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m‖)
  have h2 : (s.card : ℝ) ≤ n.totient := by exact_mod_cast card_units_filter_le n
  have h3 : 0 ≤ ∑ b ∈ s, ‖∑ m ∈ J.filter (fun m : ℕ => (m : ZMod n) = b), F m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _ : (0:ℝ) ≤ _)]
  apply Real.sqrt_le_sqrt
  calc _ ≤ _ := h1
    _ ≤ _ := by gcongr

lemma range_coprime_sum_eq {n : ℕ} [NeZero n] (J : Finset ℕ) (Φ : Finset ℕ → ℝ) :
    ∑ b ∈ (range n).filter (fun b => Nat.Coprime b n), Φ (J.filter (fun m => m % n = b)) =
      ∑ b ∈ (univ : Finset (ZMod n)).filter IsUnit, Φ (J.filter (fun m : ℕ => (m : ZMod n) = b)) := by
  apply Finset.sum_nbij' (fun b : ℕ => (b : ZMod n)) (fun x : ZMod n => x.val)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ZMod.isUnit_iff_coprime b n).2 hb.2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hx
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ZMod.val_cast_of_lt hb.1
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    congr 1
    ext m
    simp only [Finset.mem_filter, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb.1]

lemma char_cs_range {n : ℕ} [NeZero n] (J : Finset ℕ) (F : ℕ → ℂ) :
    ∑ b ∈ (range n).filter (fun b => Nat.Coprime b n), ‖∑ m ∈ J.filter (fun m => m % n = b), F m‖ ≤
      Real.sqrt (∑ χ : DirichletCharacter ℂ n, ‖∑ m ∈ J, F m * χ (m : ZMod n)‖ ^ 2) := by
  rw [range_coprime_sum_eq J (fun s => ‖∑ m ∈ s, F m‖)]
  exact char_cs J F

lemma ioc_div_split (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (N L d : ℕ) (hd : 0 < d) :
    ‖∑ m ∈ Ioc (N / d) ((N + L) / d), f m‖ ≤ ‖∑ m ∈ Ioc (N / d) (N / d + L / d), f m‖ + 1 := by
  rw [Nat.add_div hd]
  split_ifs
  · rw [Finset.sum_Ioc_succ_top (Nat.le_add_right _ _)]
    exact (norm_add_le _ _).trans (by gcongr; exact hf _)
  · simp

lemma fiber_sum (F : ℕ → ℝ) (hF : ∀ u, 0 ≤ F u) (S T : Finset ℕ) (c d : ℕ) (hd : 0 < d)
    (hmap : ∀ n ∈ S, (n + c) / d ∈ T) : ∑ n ∈ S, F ((n + c) / d) ≤ d * ∑ u ∈ T, F u := by
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.1 hn).2]), Finset.sum_const,
    nsmul_eq_mul]
  have hc : (S.filter (fun n => (n + c) / d = u)).card ≤ (range d).card := by
    apply Finset.card_le_card_of_injOn (fun n => (n + c) % d)
    · intro n _
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.mod_lt _ hd
    · intro n hn n' hn' he
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hn hn'
      have e1 := Nat.div_add_mod (n + c) d
      have e2 := Nat.div_add_mod (n' + c) d
      simp only at he
      rw [hn.2, he] at e1
      rw [hn'.2] at e2
      omega
  rw [Finset.card_range] at hc
  have : ((S.filter (fun n => (n + c) / d = u)).card : ℝ) ≤ d := by exact_mod_cast hc
  exact mul_le_mul_of_nonneg_right this (hF u)

lemma int_to_sum (f : ℕ → ℂ) (Z h : ℕ) :
    ∫ x in (Z : ℝ)..(2 * (Z : ℝ)), ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Icc ⌈x⌉₊ ⌊x + (h : ℝ)⌋₊, f n‖ ^ 2 =
      ∑ u ∈ Ico Z (2 * Z), ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Ioc u (u + h), f n‖ ^ 2 := by
  set F : ℝ → ℝ := fun x => ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Icc ⌈x⌉₊ ⌊x + (h : ℝ)⌋₊, f n‖ ^ 2 with hFdef
  set c : ℕ → ℝ := fun u => ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Ioc u (u + h), f n‖ ^ 2 with hcdef
  have hF : ∀ u : ℕ, ∀ x ∈ Set.Ioo (u : ℝ) (u + 1), F x = c u := by
    intro u x hx
    have h1 : ⌈x⌉₊ = u + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      push_cast
      constructor <;> linarith [hx.1, hx.2]
    have h2 : ⌊x + (h : ℝ)⌋₊ = u + h := by
      rw [Nat.floor_eq_iff (by linarith [hx.1, (Nat.cast_nonneg u : (0:ℝ) ≤ u), (Nat.cast_nonneg h : (0:ℝ) ≤ h)])]
      push_cast
      constructor <;> linarith [hx.1, hx.2]
    have h3 : Icc (u + 1) (u + h) = Ioc u (u + h) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    simp only [hFdef, hcdef, h1, h2, h3]
  have key : ∀ u : ℕ, IntervalIntegrable F MeasureTheory.volume (u : ℝ) ((u : ℝ) + 1) ∧
      ∫ x in (u : ℝ)..((u : ℝ) + 1), F x = c u := by
    intro u
    have hle : (u : ℝ) ≤ u + 1 := by linarith
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle, integrableOn_Ioc_iff_integrableOn_Ioo]
      refine (MeasureTheory.integrableOn_const (C := c u) ?_).congr_fun
        (fun x hx => (hF u x hx).symm) measurableSet_Ioo
      simp
    · rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (hF u)]
      simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (f := F)
    (a := fun k : ℕ => ((Z + k : ℕ) : ℝ)) (n := Z) (fun k _ => by
      have := (key (Z + k)).1
      simpa [Nat.cast_add, add_assoc] using this)
  have e0 : ((Z + 0 : ℕ) : ℝ) = Z := by simp
  have eZ : ((Z + Z : ℕ) : ℝ) = 2 * Z := by push_cast; ring
  simp only [e0, eZ] at hsum
  rw [← hsum, Finset.sum_Ico_eq_sum_range, show 2 * Z - Z = Z by omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := (key (Z + k)).2
  rw [show (((Z + (k + 1) : ℕ)) : ℝ) = ((Z + k : ℕ) : ℝ) + 1 by push_cast; ring]
  exact this

lemma periodic_shift (ψ : ℕ → ℂ) (q : ℕ) (hper : ∀ m, ψ (m + q) = ψ m) (x t : ℕ) :
    ψ (x + q * t) = ψ x := by
  induction t with
  | zero => simp
  | succ t ih => rw [show x + q * (t + 1) = (x + q * t) + q by ring, hper, ih]

lemma residue_decomp (g : ℕ → ℂ) (hmul : ∀ m n, g (m * n) = g m * g n) (hb : ∀ n, ‖g n‖ ≤ 1)
    (ψ : ℕ → ℂ) (q : ℕ) (hq : 0 < q) (hper : ∀ m, ψ (m + q) = ψ m) (hψ : ∀ m, ‖ψ m‖ ≤ 1)
    (A B : ℕ) :
    ‖∑ m ∈ Ioc A B, g m * ψ m‖ ≤ ∑ d ∈ q.divisors,
      ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
        ‖∑ m ∈ (Ioc (A / d) (B / d)).filter (fun m => m % (q / d) = b), g m‖ := by
  have hmaps : ∀ m ∈ Ioc A B, Nat.gcd m q ∈ q.divisors := fun m _ =>
    Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right m q, hq.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  set q' := q / d with hq'
  have hqq : q = d * q' := (Nat.mul_div_cancel' hdq).symm
  have hq'0 : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
  -- step 2: reparametrize m = d * m'
  have step2 : ∑ m ∈ (Ioc A B).filter (fun m => Nat.gcd m q = d), g m * ψ m =
      ∑ m' ∈ (Ioc (A / d) (B / d)).filter (fun m' => Nat.Coprime m' q'), g (d * m') * ψ (d * m') := by
    apply Finset.sum_nbij' (fun m : ℕ => m / d) (fun m' : ℕ => d * m')
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      have hdm : d ∣ m := h3 ▸ Nat.gcd_dvd_left m q
      refine ⟨⟨Nat.div_lt_div_of_lt_of_dvd hdm h1, Nat.div_le_div_right h2⟩, ?_⟩
      have := Nat.coprime_div_gcd_div_gcd (m := m) (n := q) (by rw [h3]; exact hd0)
      rwa [h3] at this
    · intro m' hm'
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hm' ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have := (Nat.div_lt_iff_lt_mul hd0).1 h1; linarith [mul_comm m' d]
      · have := (Nat.le_div_iff_mul_le hd0).1 h2; linarith [mul_comm m' d]
      · rw [hqq, Nat.gcd_mul_left, h3, mul_one]
    · intro m hm
      simp only [Finset.mem_filter] at hm
      have hdm : d ∣ m := hm.2 ▸ Nat.gcd_dvd_left m q
      exact Nat.mul_div_cancel' hdm
    · intro m' _
      exact Nat.mul_div_cancel_left m' hd0
    · intro m hm
      simp only [Finset.mem_filter] at hm
      have hdm : d ∣ m := hm.2 ▸ Nat.gcd_dvd_left m q
      rw [Nat.mul_div_cancel' hdm]
  rw [step2]
  -- step 3: split by residue mod q'
  have hmaps2 : ∀ m' ∈ (Ioc (A / d) (B / d)).filter (fun m' => Nat.Coprime m' q'),
      m' % q' ∈ (range q').filter (fun b => Nat.Coprime b q') := by
    intro m' hm'
    simp only [Finset.mem_filter, Finset.mem_range] at hm' ⊢
    refine ⟨Nat.mod_lt _ hq'0, ?_⟩
    have := hm'.2
    unfold Nat.Coprime at this ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm, this]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hbm => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hbm
  have hset : ((Ioc (A / d) (B / d)).filter (fun m' => Nat.Coprime m' q')).filter
      (fun m' => m' % q' = b) = (Ioc (A / d) (B / d)).filter (fun m' => m' % q' = b) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro m' _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have := hbm.2
      rw [← h] at this
      unfold Nat.Coprime at this ⊢
      rw [← Nat.gcd_rec, Nat.gcd_comm] at this
      exact this
  rw [hset]
  have hconst : ∀ m' ∈ (Ioc (A / d) (B / d)).filter (fun m' => m' % q' = b),
      g (d * m') * ψ (d * m') = (g d * ψ (d * b)) * g m' := by
    intro m' hm'
    simp only [Finset.mem_filter] at hm'
    have : d * m' = d * b + q * (m' / q') := by
      conv_lhs => rw [← Nat.mod_add_div m' q', hm'.2]
      rw [hqq]; ring
    rw [this, periodic_shift ψ q hper, ← this, hmul]
    ring
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, norm_mul]
  have h1 : ‖g d * ψ (d * b)‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖g d‖ * ‖ψ (d * b)‖ ≤ 1 * 1 := by
          gcongr
          · exact hb d
          · exact hψ _
      _ = 1 := by ring
  calc _ ≤ 1 * ‖∑ m' ∈ (Ioc (A / d) (B / d)).filter (fun m' => m' % q' = b), g m'‖ := by
        gcongr
    _ = _ := one_mul _

lemma blocks_split (F : ℕ → ℂ) (L K : ℕ) :
    ∑ j ∈ Ioc 0 (K * L), F j = ∑ k ∈ range K, ∑ j ∈ Ioc (k * L) (k * L + L), F j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, show (K + 1) * L = K * L + L by ring,
      Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.le_add_right _ _)]

lemma blocks (v w : ℕ → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) (H L : ℕ) (hL : 0 < L)
    (δ : ℝ) (hδ : ∀ k j : ℕ, k * L < j → j ≤ k * L + L → ‖w j - w (k * L)‖ ≤ δ) :
    ‖∑ j ∈ Icc 1 H, v j * w j‖ ≤
      ∑ k ∈ range (H / L), ‖∑ j ∈ Ioc (k * L) (k * L + L), v j‖ + (H / L : ℕ) * L * δ + L := by
  have hIcc : Icc 1 H = Ioc 0 H := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hKL : H / L * L ≤ H := Nat.div_mul_le_self H L
  rw [hIcc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hKL, blocks_split]
  have hblock : ∀ k : ℕ, ‖∑ j ∈ Ioc (k * L) (k * L + L), v j * w j‖ ≤
      ‖∑ j ∈ Ioc (k * L) (k * L + L), v j‖ + L * δ := by
    intro k
    have e : ∑ j ∈ Ioc (k * L) (k * L + L), v j * w j =
        w (k * L) * ∑ j ∈ Ioc (k * L) (k * L + L), v j +
          ∑ j ∈ Ioc (k * L) (k * L + L), v j * (w j - w (k * L)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ 1 * ‖∑ j ∈ Ioc (k * L) (k * L + L), v j‖ := by gcongr; exact hw _
        _ = _ := one_mul _
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Ioc (k * L) (k * L + L), ‖v j * (w j - w (k * L))‖
          ≤ ∑ j ∈ Ioc (k * L) (k * L + L), δ := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_Ioc] at hj
            rw [norm_mul]
            calc _ ≤ 1 * δ := by
                  gcongr
                  · exact hv j
                  · exact hδ k j hj.1 hj.2
              _ = δ := one_mul _
        _ = L * δ := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.add_sub_cancel_left]
  have hrem : ‖∑ j ∈ Ioc (H / L * L) H, v j * w j‖ ≤ L := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Ioc (H / L * L) H, ‖v j * w j‖ ≤ ∑ j ∈ Ioc (H / L * L) H, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc _ ≤ (1 : ℝ) * 1 := by
                gcongr
                · exact hv j
                · exact hw j
            _ = 1 := one_mul _
      _ ≤ L := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          have := Nat.mod_add_div H L
          have h2 := Nat.mod_lt H hL
          have : H - H / L * L ≤ L := by
            have : H / L * L = L * (H / L) := mul_comm _ _
            omega
          exact_mod_cast this
  refine (norm_add_le _ _).trans ?_
  have hsum : ‖∑ k ∈ range (H / L), ∑ j ∈ Ioc (k * L) (k * L + L), v j * w j‖ ≤
      ∑ k ∈ range (H / L), ‖∑ j ∈ Ioc (k * L) (k * L + L), v j‖ + (H / L : ℕ) * L * δ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hblock k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  linarith

lemma exp_phase_diff (β x y : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * β * x) - Complex.exp (2 * Real.pi * Complex.I * β * y)‖ ≤
      2 * Real.pi * |β| * |x - y| := by
  have e : Complex.exp (2 * Real.pi * Complex.I * β * x) - Complex.exp (2 * Real.pi * Complex.I * β * y) =
      Complex.exp (2 * Real.pi * Complex.I * β * y) *
        (Complex.exp (Complex.I * ((2 * Real.pi * β * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [e, norm_mul]
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * β * y)‖ = 1 := by
    rw [show (2 * Real.pi * Complex.I * β * y : ℂ) = ((2 * Real.pi * β * y : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos Real.pi_pos]

lemma per_n_bound (g : ℕ → ℂ) (hmul : ∀ m n, g (m * n) = g m * g n) (hb : ∀ n, ‖g n‖ ≤ 1)
    (q : ℕ) (hq : 0 < q) (a : ℤ) (α : ℝ) (H L : ℕ) (hL : 0 < L) (n : ℕ) :
    ‖∑ j ∈ Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
      ∑ k ∈ range (H / L), ∑ d ∈ q.divisors,
        ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
          ‖∑ m ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun m => m % (q / d) = b), g m‖ +
      (H / L : ℕ) * L * (2 * Real.pi * |α - a / q| * L) + L := by
  set β : ℝ := α - a / q with hβ
  set θ : ℝ := (a : ℝ) / q with hθ
  set ψ : ℕ → ℂ := fun m => Complex.exp (2 * Real.pi * Complex.I * θ * ((m : ℝ) : ℂ)) with hψdef
  set v : ℕ → ℂ := fun j => g (n + j) * ψ (n + j) with hvdef
  set w : ℕ → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * β * ((j : ℝ) : ℂ)) *
    Complex.exp (-(2 * Real.pi * Complex.I * θ * ((n : ℝ) : ℂ))) with hwdef
  have hnorm_exp : ∀ r : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
    intro r
    rw [show (2 * Real.pi * Complex.I * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hψ1 : ∀ m, ‖ψ m‖ ≤ 1 := by
    intro m
    simp only [hψdef]
    rw [show (2 * Real.pi * Complex.I * θ * ((m : ℝ) : ℂ)) = 2 * Real.pi * Complex.I * ((θ * m : ℝ) : ℂ) by
      push_cast; ring, hnorm_exp]
  have hw1 : ∀ j, ‖w j‖ ≤ 1 := by
    intro j
    simp only [hwdef]
    rw [norm_mul,
      show (2 * Real.pi * Complex.I * β * ((j : ℝ) : ℂ)) = 2 * Real.pi * Complex.I * ((β * j : ℝ) : ℂ) by
        push_cast; ring,
      show -(2 * Real.pi * Complex.I * θ * ((n : ℝ) : ℂ)) = 2 * Real.pi * Complex.I * ((-(θ * n)) : ℝ) by
        push_cast; ring, hnorm_exp, hnorm_exp, one_mul]
  have hv1 : ∀ j, ‖v j‖ ≤ 1 := by
    intro j
    simp only [hvdef]
    rw [norm_mul]
    calc _ ≤ (1 : ℝ) * 1 := by
          gcongr
          · exact hb _
          · exact hψ1 _
      _ = 1 := one_mul _
  have hper : ∀ m, ψ (m + q) = ψ m := by
    intro m
    simp only [hψdef]
    have : (2 * Real.pi * Complex.I * θ * (((m + q : ℕ) : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I * θ * ((m : ℝ) : ℂ) + (a : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [hθ]
      have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      push_cast
      field_simp
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hδ : ∀ k j : ℕ, k * L < j → j ≤ k * L + L → ‖w j - w (k * L)‖ ≤ 2 * Real.pi * |β| * L := by
    intro k j h1 h2
    simp only [hwdef]
    rw [← sub_mul, norm_mul,
      show -(2 * Real.pi * Complex.I * θ * ((n : ℝ) : ℂ)) = 2 * Real.pi * Complex.I * ((-(θ * n)) : ℝ) by
        push_cast; ring, hnorm_exp, mul_one]
    refine (exp_phase_diff β j ((k * L : ℕ) : ℝ)).trans ?_
    have h1' : ((k * L : ℕ) : ℝ) < j := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ ((k * L : ℕ) : ℝ) + L := by exact_mod_cast h2
    have : |(j : ℝ) - ((k * L : ℕ) : ℝ)| ≤ L := by
      rw [abs_le]; constructor <;> linarith
    gcongr
  have heq : ∀ j, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ)) = v j * w j := by
    intro j
    simp only [hvdef, hwdef, hψdef]
    have e4 : ∀ x y z w' : ℂ, x * y * (z * w') = x * (y * z * w') := by intros; ring
    rw [e4, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [hβ, hθ]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => heq j)]
  refine (blocks v w hv1 hw1 H L hL _ hδ).trans ?_
  gcongr with k hk
  have hshift : ∑ j ∈ Ioc (k * L) (k * L + L), v j = ∑ m ∈ Ioc (n + k * L) (n + k * L + L), g m * ψ m := by
    apply Finset.sum_nbij' (fun j : ℕ => n + j) (fun m : ℕ => m - n)
    · intro j hj; simp only [Finset.mem_Ioc] at hj ⊢; omega
    · intro m hm; simp only [Finset.mem_Ioc] at hm ⊢; omega
    · intro j _; simp
    · intro m hm; simp only [Finset.mem_Ioc] at hm; omega
    · intro j _; rfl
  rw [hshift]
  exact residue_decomp g hmul hb ψ q hq hper hψ1 (n + k * L) (n + k * L + L)

lemma exp_sqrt_log_mono (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.exp (Real.sqrt (Real.log a)) ≤ Real.exp (Real.sqrt (Real.log b)) :=
  Real.exp_le_exp.2 (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hab))

lemma H_le_exp_sqrt_log (H Z : ℝ) (hH : 1 ≤ H) (hZ : Real.exp (Real.log H ^ 2) ≤ Z) :
    H ≤ Real.exp (Real.sqrt (Real.log Z)) := by
  have hl : 0 ≤ Real.log H := Real.log_nonneg hH
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ
  have h1 : Real.log H ^ 2 ≤ Real.log Z := by
    rw [← Real.log_exp (Real.log H ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hZ
  have h2 : Real.log H ≤ Real.sqrt (Real.log Z) := by
    rw [← Real.sqrt_sq hl]; exact Real.sqrt_le_sqrt h1
  calc H = Real.exp (Real.log H) := (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.2 h2

lemma H1_block (C X₀ : ℝ)
    (hH1 : ∀ X h : ℝ, X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ M : ℝ, 1 ≤ M →
      (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
      (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
        C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)))
    (f : ℕ → ℂ) (hf1 : f 1 = 1) (hfm : ∀ m n : ℕ, f (m * n) = f m * f n) (hfb : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (Z h : ℕ) (hX₀ : X₀ ≤ Z) (h10 : 10 ≤ h) (hZ10 : 10 ≤ Z)
    (hhZ : (h : ℝ) ≤ Real.exp (Real.sqrt (Real.log Z))) (M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ t : ℝ, |t| ≤ Z → M ≤ ∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime,
          (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) :
    ∑ u ∈ Ico Z (2 * Z), ‖∑ n ∈ Ioc u (u + h), f n‖ ^ 2 ≤
      (h : ℝ) ^ 2 * Z * (C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
          1 / Real.log Z ^ (1 / 50 : ℝ))) := by
  have hZpos : (0 : ℝ) < Z := by
    have : (10 : ℝ) ≤ Z := by exact_mod_cast hZ10
    linarith
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have key := hH1 Z h hX₀ (by exact_mod_cast h10) hhZ f hf1 hfm hfb M hM1
    (by simpa [Nat.floor_natCast] using hM)
  rw [int_to_sum] at key
  have e : ∀ u, ‖(1 / ((h : ℝ) : ℂ)) * ∑ n ∈ Ioc u (u + h), f n‖ ^ 2 =
      ‖∑ n ∈ Ioc u (u + h), f n‖ ^ 2 / (h : ℝ) ^ 2 := by
    intro u
    rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hhpos]
    ring
  simp_rw [e, ← Finset.sum_div] at key
  set S := ∑ u ∈ Ico Z (2 * Z), ‖∑ n ∈ Ioc u (u + h), f n‖ ^ 2
  set R := C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
          1 / Real.log Z ^ (1 / 50 : ℝ))
  have : S = (h : ℝ) ^ 2 * Z * (1 / (Z : ℝ) * (S / (h : ℝ) ^ 2)) := by
    field_simp
  rw [this]
  gcongr

lemma sqrt_add_le' (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

lemma sum_sqrt_le (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) :
    ∑ n ∈ s, Real.sqrt (x n) ≤ Real.sqrt (s.card * ∑ n ∈ s, x n) := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun n => Real.sqrt (x n))
  simp only [Real.sq_sqrt (hx _)] at h1
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun n _ => Real.sqrt_nonneg (x n))]
  exact Real.sqrt_le_sqrt h1

lemma card_chars_le (q₀ : ℕ) [NeZero q₀] :
    (Fintype.card (DirichletCharacter ℂ q₀) : ℝ) ≤ q₀ := by
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact_mod_cast Nat.totient_le q₀

lemma avg_kd (C X₀ : ℝ)
    (hH1 : ∀ X h : ℝ, X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ M : ℝ, 1 ≤ M →
      (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
      (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
        C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)))
    (g : ℕ → ℂ) (hg1 : g 1 = 1) (hmul : ∀ m n : ℕ, g (m * n) = g m * g n) (hb : ∀ n : ℕ, ‖g n‖ ≤ 1)
    (q₀ : ℕ) [NeZero q₀] (d L c Y Z : ℕ) (hd : 0 < d)
    (hmap : ∀ n ∈ Ico Y (2 * Y), (n + c) / d ∈ Ico Z (2 * (2 * Z)))
    (hdZ : d * Z ≤ Y) (hX₀ : X₀ ≤ Z) (h10 : 10 ≤ L / d) (hZ10 : 10 ≤ Z)
    (hhZ : ((L / d : ℕ) : ℝ) ≤ Real.exp (Real.sqrt (Real.log Z)))
    (M : ℝ) (hM1 : 1 ≤ M) (E : ℝ)
    (hM : ∀ χ : DirichletCharacter ℂ q₀, ∀ Z' : ℕ, (Z' = Z ∨ Z' = 2 * Z) → ∀ t : ℝ, |t| ≤ Z' →
      M ≤ ∑ p ∈ (Finset.Icc 1 Z').filter Nat.Prime,
        (1 - (g p * χ (p : ZMod q₀) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ))
    (hE : ∀ Z' : ℕ, (Z' = Z ∨ Z' = 2 * Z) →
      C * (Real.exp (-M) * M + Real.log (Real.log ((L / d : ℕ) : ℝ)) ^ 2 / Real.log ((L / d : ℕ) : ℝ) ^ 2 +
          1 / Real.log Z' ^ (1 / 50 : ℝ)) ≤ E) :
    ∑ n ∈ Ico Y (2 * Y), ∑ b ∈ (range q₀).filter (fun b => Nat.Coprime b q₀),
        ‖∑ m ∈ (Ioc ((n + c) / d) ((n + c + L) / d)).filter (fun m => m % q₀ = b), g m‖ ≤
      Y * ((L / d : ℕ) : ℝ) * Real.sqrt (6 * q₀ * E) + Y * Real.sqrt (2 * q₀) := by
  set h := L / d with hh
  set F : DirichletCharacter ℂ q₀ → ℕ → ℝ :=
    fun χ u => ‖∑ m ∈ Ioc u (u + h), g m * χ (m : ZMod q₀)‖ ^ 2 with hFdef
  set N : ℝ := (Fintype.card (DirichletCharacter ℂ q₀) : ℝ) with hNdef
  have hN : N ≤ q₀ := card_chars_le q₀
  have hF0 : ∀ χ u, 0 ≤ F χ u := fun χ u => by positivity
  -- twisted functions satisfy H1's hypotheses
  have hf1 : ∀ χ : DirichletCharacter ℂ q₀, (fun m : ℕ => g m * χ (m : ZMod q₀)) 1 = 1 := by
    intro χ; simp [hg1]
  have hfm : ∀ χ : DirichletCharacter ℂ q₀, ∀ m n : ℕ,
      (fun m : ℕ => g m * χ (m : ZMod q₀)) (m * n) =
        (fun m : ℕ => g m * χ (m : ZMod q₀)) m * (fun m : ℕ => g m * χ (m : ZMod q₀)) n := by
    intro χ m n; simp only [hmul, Nat.cast_mul, map_mul]; ring
  have hfb : ∀ χ : DirichletCharacter ℂ q₀, ∀ n : ℕ, ‖(fun m : ℕ => g m * χ (m : ZMod q₀)) n‖ ≤ 1 := by
    intro χ n
    simp only [norm_mul]
    calc _ ≤ (1 : ℝ) * 1 := by
          gcongr
          · exact hb n
          · exact DirichletCharacter.norm_le_one χ _
      _ = 1 := one_mul _
  -- H1 on [Z, 2Z) and [2Z, 4Z)
  have hblock : ∀ χ : DirichletCharacter ℂ q₀, ∀ Z' : ℕ, (Z' = Z ∨ Z' = 2 * Z) →
      ∑ u ∈ Ico Z' (2 * Z'), F χ u ≤ (h : ℝ) ^ 2 * Z' * E := by
    intro χ Z' hZ'
    have hZZ' : Z ≤ Z' := by rcases hZ' with rfl | rfl <;> omega
    have hZZ'r : (Z : ℝ) ≤ Z' := by exact_mod_cast hZZ'
    have := H1_block C X₀ hH1 _ (hf1 χ) (hfm χ) (hfb χ) Z' h (hX₀.trans hZZ'r) h10 (by omega)
      (hhZ.trans (exp_sqrt_log_mono _ _ (by exact_mod_cast (show 1 ≤ Z by omega)) hZZ'r))
      M hM1 (fun t ht => by simpa [mul_assoc] using hM χ Z' hZ' t ht)
    refine this.trans ?_
    gcongr
    exact hE Z' hZ'
  have hE0 : 0 ≤ E := by
    have h1 := hblock 1 Z (Or.inl rfl)
    have h2 : 0 ≤ ∑ u ∈ Ico Z (2 * Z), F 1 u := Finset.sum_nonneg fun u _ => hF0 1 u
    have h3 : (0 : ℝ) < (h : ℝ) ^ 2 * Z := by
      have : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
      have : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
      positivity
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hfour : ∀ χ : DirichletCharacter ℂ q₀,
      ∑ u ∈ Ico Z (2 * (2 * Z)), F χ u ≤ 3 * (h : ℝ) ^ 2 * Z * E := by
    intro χ
    rw [← Finset.sum_Ico_consecutive _ (by omega : Z ≤ 2 * Z) (by omega : 2 * Z ≤ 2 * (2 * Z))]
    have h1 := hblock χ Z (Or.inl rfl)
    have h2 := hblock χ (2 * Z) (Or.inr rfl)
    push_cast at h2
    linarith
  -- pointwise bound
  have hpt : ∀ n, ∑ b ∈ (range q₀).filter (fun b => Nat.Coprime b q₀),
        ‖∑ m ∈ (Ioc ((n + c) / d) ((n + c + L) / d)).filter (fun m => m % q₀ = b), g m‖ ≤
      Real.sqrt (2 * ∑ χ, F χ ((n + c) / d)) + Real.sqrt (2 * N) := by
    intro n
    refine (char_cs_range (Ioc ((n + c) / d) ((n + c + L) / d)) g).trans ?_
    refine le_trans ?_ (sqrt_add_le' _ _ (by positivity) (by positivity))
    apply Real.sqrt_le_sqrt
    have : ∀ χ : DirichletCharacter ℂ q₀,
        ‖∑ m ∈ Ioc ((n + c) / d) ((n + c + L) / d), g m * χ (m : ZMod q₀)‖ ^ 2 ≤
          2 * F χ ((n + c) / d) + 2 := by
      intro χ
      have h1 := ioc_div_split (fun m => g m * χ (m : ZMod q₀)) (hfb χ) (n + c) L d hd
      rw [← hh] at h1
      have h0 := norm_nonneg (∑ m ∈ Ioc ((n + c) / d) ((n + c + L) / d), g m * χ (m : ZMod q₀))
      simp only [hFdef]
      set x := ‖∑ m ∈ Ioc ((n + c) / d) ((n + c) / d + h), g m * χ (m : ZMod q₀)‖
      nlinarith [mul_self_le_mul_self h0 h1, sq_nonneg (x - 1)]
    calc _ ≤ ∑ χ : DirichletCharacter ℂ q₀, (2 * F χ ((n + c) / d) + 2) := Finset.sum_le_sum fun χ _ => this χ
      _ = 2 * ∑ χ, F χ ((n + c) / d) + 2 * N := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            hNdef]; ring
  refine (Finset.sum_le_sum fun n _ => hpt n).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    show 2 * Y - Y = Y by omega]
  have hsN : Real.sqrt (2 * N) ≤ Real.sqrt (2 * q₀) := Real.sqrt_le_sqrt (by linarith)
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have hmain : ∑ n ∈ Ico Y (2 * Y), Real.sqrt (2 * ∑ χ, F χ ((n + c) / d)) ≤
      Y * (h : ℝ) * Real.sqrt (6 * q₀ * E) := by
    refine (sum_sqrt_le _ _ (fun n => by positivity)).trans ?_
    rw [Nat.card_Ico, show 2 * Y - Y = Y by omega]
    have hC : ∑ n ∈ Ico Y (2 * Y), 2 * ∑ χ, F χ ((n + c) / d) ≤ 2 * (N * (3 * (h : ℝ) ^ 2 * Y * E)) := by
      rw [← Finset.mul_sum]
      gcongr
      rw [Finset.sum_comm]
      calc ∑ χ : DirichletCharacter ℂ q₀, ∑ n ∈ Ico Y (2 * Y), F χ ((n + c) / d)
          ≤ ∑ χ : DirichletCharacter ℂ q₀, (d : ℝ) * (3 * (h : ℝ) ^ 2 * Z * E) := by
            refine Finset.sum_le_sum fun χ _ => ?_
            refine (fiber_sum (F χ) (hF0 χ) _ _ c d hd hmap).trans ?_
            gcongr
            exact hfour χ
        _ ≤ ∑ χ : DirichletCharacter ℂ q₀, 3 * (h : ℝ) ^ 2 * Y * E := by
            refine Finset.sum_le_sum fun χ _ => ?_
            have : (d : ℝ) * Z ≤ Y := by exact_mod_cast hdZ
            have h3 : 0 ≤ 3 * (h : ℝ) ^ 2 * E := by positivity
            nlinarith
        _ = N * (3 * (h : ℝ) ^ 2 * Y * E) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc Real.sqrt (Y * ∑ n ∈ Ico Y (2 * Y), 2 * ∑ χ, F χ ((n + c) / d))
        ≤ Real.sqrt ((Y * h) ^ 2 * (6 * q₀ * E)) := by
          apply Real.sqrt_le_sqrt
          have h4 : 0 ≤ 3 * (h : ℝ) ^ 2 * Y * E := by positivity
          calc _ ≤ (Y : ℝ) * (2 * (N * (3 * (h : ℝ) ^ 2 * Y * E))) := by gcongr
            _ ≤ (Y : ℝ) * (2 * (q₀ * (3 * (h : ℝ) ^ 2 * Y * E))) := by gcongr
            _ = _ := by ring
      _ = Y * h * Real.sqrt (6 * q₀ * E) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have : (Y : ℝ) * Real.sqrt (2 * N) ≤ Y * Real.sqrt (2 * q₀) := by gcongr
  linarith

lemma divisors_harmonic (q L : ℕ) (hq : 0 < q) :
    ∑ d ∈ q.divisors, ((L / d : ℕ) : ℝ) ≤ L * (1 + Real.log q) := by
  have h1 : ∀ d ∈ q.divisors, ((L / d : ℕ) : ℝ) ≤ L * (1 / (d : ℝ)) := by
    intro d _
    rw [mul_one_div]
    exact Nat.cast_div_le
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  have hsub : q.divisors ⊆ Icc 1 q := by
    intro d hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  calc ∑ d ∈ q.divisors, 1 / (d : ℝ) ≤ ∑ d ∈ Icc 1 q, 1 / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (harmonic q : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        simp only [one_div]
    _ ≤ 1 + Real.log q := harmonic_le_one_add_log q

lemma loglog_ratio (H h : ℝ) (h10 : 10 ≤ Real.sqrt H) (hlo : Real.sqrt H ≤ h) (hhi : h ≤ H) :
    Real.log (Real.log h) ^ 2 / Real.log h ^ 2 ≤
      4 * (Real.log (Real.log H) ^ 2 / Real.log H ^ 2) := by
  have hH0 : 0 < H := by
    by_contra hc; push_neg at hc
    have : Real.sqrt H = 0 := Real.sqrt_eq_zero'.2 hc
    linarith
  have hh0 : 0 < h := by linarith
  have he : Real.exp 1 ≤ 10 := by
    have := Real.exp_one_lt_d9; linarith
  have hlogh1 : 1 ≤ Real.log h := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlogH : Real.log h ≤ Real.log H := Real.log_le_log hh0 hhi
  have hhalf : Real.log H / 2 ≤ Real.log h := by
    have : Real.log (Real.sqrt H) = Real.log H / 2 := by
      rw [Real.log_sqrt hH0.le]
    rw [← this]; exact Real.log_le_log (by linarith) hlo
  have hll0 : 0 ≤ Real.log (Real.log h) := Real.log_nonneg hlogh1
  have hll : Real.log (Real.log h) ≤ Real.log (Real.log H) :=
    Real.log_le_log (by linarith) hlogH
  have hLH : 0 < Real.log H := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : Real.log (Real.log h) ^ 2 ≤ Real.log (Real.log H) ^ 2 := by gcongr
  have h2 : Real.log H ^ 2 ≤ 4 * Real.log h ^ 2 := by nlinarith
  calc Real.log (Real.log h) ^ 2 ≤ Real.log (Real.log H) ^ 2 := h1
    _ = 4 * (Real.log (Real.log H) ^ 2 / Real.log H ^ 2) * (Real.log H ^ 2 / 4) := by
        field_simp
    _ ≤ 4 * (Real.log (Real.log H) ^ 2 / Real.log H ^ 2) * Real.log h ^ 2 := by
        gcongr; linarith

lemma rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rcases hx.eq_or_lt with h | h
  · subst h; simp only [zero_mul]; exact Real.zero_rpow (by norm_num)
  · rw [Real.rpow_add h, Real.rpow_one]

lemma eventually_log_pow_le_sqrt (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ k ≤ δ * Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound hδ
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Real.rpow_natCast] at hx
  rw [Real.sqrt_eq_rpow]
  exact hx

lemma asymp_H (ε C : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 < C) : ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
    1 ≤ Real.log H ^ (3 / 2 : ℝ) ∧ 10 ≤ Real.sqrt H ∧
    0 < ⌊ε * H / (24 * Real.log H ^ (3 / 2 : ℝ))⌋₊ ∧
    (⌊ε * H / (24 * Real.log H ^ (3 / 2 : ℝ))⌋₊ : ℝ) * (2 * Real.pi * Real.log H ^ (3 / 2 : ℝ) + 1) ≤
      ε * H / 3 ∧
    ((H / ⌊ε * H / (24 * Real.log H ^ (3 / 2 : ℝ))⌋₊ : ℕ) : ℝ) * Real.log H ^ (3 / 2 : ℝ) *
      Real.sqrt (2 * Real.log H ^ (3 / 2 : ℝ)) ≤ ε * H / 3 ∧
    (∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log H ^ (3 / 2 : ℝ) →
      Real.sqrt H ≤ ((⌊ε * H / (24 * Real.log H ^ (3 / 2 : ℝ))⌋₊ / d : ℕ) : ℝ) ∧
      ((⌊ε * H / (24 * Real.log H ^ (3 / 2 : ℝ))⌋₊ / d : ℕ) : ℝ) ≤ H) ∧
    162 * C * Real.log H ^ (3 / 2 : ℝ) * (1 + Real.log (Real.log H ^ (3 / 2 : ℝ))) ^ 2 *
      (4 * (Real.log (Real.log H) ^ 2 / Real.log H ^ 2)) ≤ ε ^ 2 := by
  have hb1 : ∀ᶠ H : ℝ in Filter.atTop, 3 ≤ Real.log H :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 3)
  have hb2 := eventually_log_pow_le_sqrt 8 (ε ^ 2 / 1000) (by positivity)
  have hb2' : ∀ᶠ H : ℝ in Filter.atTop, Real.log H ^ 8 ≤ ε ^ 2 / 1000 * Real.sqrt H := by
    filter_upwards [hb2] with H hH
    exact hH
  have hb3 : ∀ᶠ H : ℝ in Filter.atTop,
      Real.log (Real.log H) ^ 4 ≤ ε ^ 2 / (5000 * C) * Real.sqrt (Real.log H) :=
    Real.tendsto_log_atTop.eventually (eventually_log_pow_le_sqrt 4 _ (by positivity))
  have hb4 : ∀ᶠ H : ℝ in Filter.atTop, 100 ≤ Real.sqrt H := by
    filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ)] with H hH
    rw [show (100 : ℝ) = Real.sqrt 10000 by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hH
  have hall := (hb1.and (hb2'.and (hb3.and hb4)))
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually hall)
  refine ⟨H₀, fun H hH => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hH₀ H hH
  set x := Real.log (H : ℝ) with hx
  set s := Real.sqrt x with hs
  set W := x ^ (3 / 2 : ℝ) with hW
  set sH := Real.sqrt (H : ℝ) with hsH
  have hHpos : (0 : ℝ) < H := by
    by_contra hc; push_neg at hc
    have : sH = 0 := Real.sqrt_eq_zero'.2 hc
    linarith
  have hsH2 : sH ^ 2 = H := Real.sq_sqrt hHpos.le
  have hx0 : 0 < x := by linarith
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsx : s ≤ x := by
    calc s = s * 1 := (mul_one s).symm
      _ ≤ s * s := by gcongr
      _ = x := by rw [← hs2]; ring
  have hWx : W = x * s := rpow_three_halves x hx0.le
  have hW1 : x ≤ W := by rw [hWx]; exact le_mul_of_one_le_right hx0.le hs1
  have hWx2 : W ≤ x ^ 2 := by
    rw [hWx, sq]; exact mul_le_mul_of_nonneg_left hsx hx0.le
  have hWpos : 0 < W := by linarith
  have hx8 : 1 ≤ x := by linarith
  have hpow : ∀ k : ℕ, k ≤ 8 → x ^ k ≤ x ^ 8 := fun k hk => pow_le_pow_right₀ hx8 hk
  have hsHH : sH ≤ H := by
    calc sH = sH * 1 := (mul_one sH).symm
      _ ≤ sH * sH := by gcongr; linarith
      _ = H := by rw [← hsH2]; ring
  have hx8b : x ^ 8 ≤ ε ^ 2 / 1000 * sH := b2
  -- floor bounds
  set L := ⌊ε * H / (24 * W)⌋₊ with hL
  have hLle : (L : ℝ) ≤ ε * H / (24 * W) := Nat.floor_le (by positivity)
  have hLge : ε * H / (24 * W) - 1 < L := Nat.sub_one_lt_floor _
  have hW2 : W ^ 2 ≤ x ^ 4 := by
    calc W ^ 2 ≤ (x ^ 2) ^ 2 := pow_le_pow_left₀ hWpos.le hWx2 2
      _ = x ^ 4 := by ring
  have hW3 : W ^ 3 ≤ x ^ 6 := by
    have : W ^ 3 = W ^ 2 * W := by ring
    rw [this]
    calc W ^ 2 * W ≤ x ^ 4 * x ^ 2 := by gcongr
      _ = x ^ 6 := by ring
  have hx4 := hpow 4 (by norm_num)
  have hx6 := hpow 6 (by norm_num)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  -- key quantity bounds
  have hbig : 24 * W ^ 2 * (sH + 2) ≤ ε * H := by
    have h1 : 24 * W ^ 2 * (sH + 2) ≤ 24 * (ε ^ 2 / 1000 * sH) * (2 * sH) := by
      have : W ^ 2 ≤ ε ^ 2 / 1000 * sH := by linarith
      have : sH + 2 ≤ 2 * sH := by linarith
      gcongr
    have h2 : 24 * (ε ^ 2 / 1000 * sH) * (2 * sH) = 48 * ε ^ 2 / 1000 * H := by
      rw [← hsH2]; ring
    have h3 : 48 * ε ^ 2 / 1000 * H ≤ ε * H := by
      have : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left hε.le hε1
      have h4 : 0 ≤ ε * H := by positivity
      calc 48 * ε ^ 2 / 1000 * H = (48 / 1000) * (ε ^ 2 * H) := by ring
        _ ≤ (48 / 1000) * (ε * H) := by gcongr
        _ ≤ ε * H := by linarith
    linarith
  have hEH : ε * H / (24 * W) ≥ W * (sH + 2) := by
    rw [ge_iff_le, le_div_iff₀ (by positivity)]
    calc W * (sH + 2) * (24 * W) = 24 * W ^ 2 * (sH + 2) := by ring
      _ ≤ ε * H := hbig
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · -- L > 0
    have h1 : 1 * (sH + 2) ≤ W * (sH + 2) := by gcongr; linarith
    have : (1 : ℝ) < L := by linarith
    exact_mod_cast (show (0 : ℝ) < L by linarith)
  · -- L (2πW+1) ≤ εH/3
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hpw : Real.pi * W ≤ 3.15 * W := mul_le_mul_of_nonneg_right hpi.le hWpos.le
    calc (L : ℝ) * (2 * Real.pi * W + 1) ≤ L * (8 * W) := by gcongr; linarith
      _ ≤ (ε * H / (24 * W)) * (8 * W) := by gcongr
      _ = ε * H / 3 := by field_simp; ring
  · -- (H / L) W √(2W) ≤ εH/3
    have hLpos : (0 : ℝ) < L := by
      have h1 : 1 * (sH + 2) ≤ W * (sH + 2) := by gcongr; linarith
      linarith
    have hsq : Real.sqrt (2 * W) ≤ 2 * W := by
      have : 2 * W * 1 ≤ 2 * W * (2 * W) := by gcongr; linarith
      calc Real.sqrt (2 * W) ≤ Real.sqrt ((2 * W) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [show (2 * W) ^ 2 = 2 * W * (2 * W) by ring])
        _ = 2 * W := Real.sqrt_sq (by positivity)
    have hLbig : 6 * W ^ 2 ≤ ε * L := by
      have h1 : 144 * W ^ 3 + 24 * W ≤ ε ^ 2 * H := by
        have hx2' := hpow 2 (by norm_num)
        have : 24 * W ≤ 24 * x ^ 8 := by linarith
        have : 144 * W ^ 3 ≤ 144 * x ^ 8 := by linarith
        have : 168 * x ^ 8 ≤ 168 * (ε ^ 2 / 1000 * sH) := by linarith
        have hm : ε ^ 2 * sH ≤ ε ^ 2 * H := mul_le_mul_of_nonneg_left hsHH (sq_nonneg ε)
        have : ε ^ 2 ≤ 1 := by rw [sq]; nlinarith only [hε, hε1]
        have hm2 : ε ^ 2 * sH ≥ 0 := by positivity
        linarith
      have h2 : ε * (ε * H / (24 * W) - 1) * (24 * W) = ε ^ 2 * H - 24 * ε * W := by
        field_simp
      have h3 : 6 * W ^ 2 * (24 * W) ≤ ε * (ε * H / (24 * W) - 1) * (24 * W) := by
        rw [h2]
        have : ε * W ≤ W := mul_le_of_le_one_left hWpos.le hε1
        linarith [show 6 * W ^ 2 * (24 * W) = 144 * W ^ 3 by ring]
      have h4 : 6 * W ^ 2 ≤ ε * (ε * H / (24 * W) - 1) := le_of_mul_le_mul_right h3 (by positivity)
      have := mul_le_mul_of_nonneg_left hLge.le hε.le
      linarith
    calc ((H / L : ℕ) : ℝ) * W * Real.sqrt (2 * W) ≤ (H / L) * W * (2 * W) := by
          gcongr
          exact Nat.cast_div_le
      _ = H * (2 * W ^ 2) / L := by ring
      _ ≤ H * (ε * L / 3) / L := by gcongr; linarith
      _ = ε * H / 3 := by field_simp
  · -- block length per divisor
    intro d hd1 hdW
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hcast : ((L / d : ℕ) : ℝ) = ⌊(L : ℝ) / d⌋₊ := by
      rw [Nat.floor_div_eq_div]
    constructor
    · rw [hcast]
      have h1 : (L : ℝ) / d - 1 < ⌊(L : ℝ) / d⌋₊ := Nat.sub_one_lt_floor _
      have h2 : (L : ℝ) / W ≤ L / d := by gcongr
      have h3 : (ε * H / (24 * W) - 1) / W ≤ L / W := by gcongr
      have h4 : sH + 2 - 1 / W ≤ (ε * H / (24 * W) - 1) / W := by
        rw [le_div_iff₀ hWpos]
        have : (sH + 2 - 1 / W) * W = W * (sH + 2) - 1 := by field_simp
        linarith
      have h5 : 1 / W ≤ 1 := by rw [div_le_one hWpos]; linarith
      linarith
    · have h1 : ((L / d : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.div_le_self L d
      have h2 : ε * H / (24 * W) ≤ H := by
        rw [div_le_iff₀ (by positivity)]
        have : ε * H ≤ 1 * H := mul_le_mul_of_nonneg_right hε1 hHpos.le
        have : 1 * H ≤ (24 * W) * H := mul_le_mul_of_nonneg_right (by linarith) hHpos.le
        linarith [mul_comm (H : ℝ) (24 * W)]
      linarith
  · -- the log-log condition
    have hy : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
    set y := Real.log x with hy'
    have hlogW : Real.log W = 3 / 2 * y := by rw [hW, Real.log_rpow hx0]
    rw [hlogW]
    have hy4 : y ^ 4 ≤ ε ^ 2 / (5000 * C) * s := b3
    have h1 : (1 + 3 / 2 * y) ^ 2 ≤ 25 / 4 * y ^ 2 := by
      have key : 25 / 4 * y ^ 2 - (1 + 3 / 2 * y) ^ 2 = (4 * y + 1) * (y - 1) := by ring
      have := mul_nonneg (by linarith : 0 ≤ 4 * y + 1) (by linarith : 0 ≤ y - 1)
      linarith
    have hx2 : x ^ 2 = s ^ 4 := by rw [← hs2]; ring
    have hspos : 0 < s := by linarith
    calc 162 * C * W * (1 + 3 / 2 * y) ^ 2 * (4 * (y ^ 2 / x ^ 2))
        ≤ 162 * C * W * (25 / 4 * y ^ 2) * (4 * (y ^ 2 / x ^ 2)) := by gcongr
      _ = 4050 * C * y ^ 4 / s := by
          rw [hWx, hx2, ← hs2]; field_simp; ring
      _ ≤ 4050 * C * (ε ^ 2 / (5000 * C) * s) / s := by gcongr
      _ ≤ ε ^ 2 := by
          rw [show 4050 * C * (ε ^ 2 / (5000 * C) * s) / s = 4050 / 5000 * ε ^ 2 by field_simp]
          have := sq_nonneg ε
          linarith

lemma small_log (η Z : ℝ) (hη : 0 < η) (hZ : Real.exp ((1 / η) ^ 50) ≤ Z) :
    1 / Real.log Z ^ (1 / 50 : ℝ) ≤ η := by
  have hB : 0 < (1 / η) ^ 50 := by positivity
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ
  have hlog : (1 / η) ^ 50 ≤ Real.log Z := by
    rw [← Real.log_exp ((1 / η) ^ 50)]; exact Real.log_le_log (Real.exp_pos _) hZ
  have h1 : ((1 / η) ^ 50) ^ (1 / 50 : ℝ) ≤ Real.log Z ^ (1 / 50 : ℝ) :=
    Real.rpow_le_rpow hB.le hlog (by norm_num)
  have h2 : ((1 / η) ^ 50) ^ (1 / 50 : ℝ) = 1 / η := by
    rw [show (1 / 50 : ℝ) = ((50 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  rw [h2] at h1
  have h3 : 0 < Real.log Z ^ (1 / 50 : ℝ) := lt_of_lt_of_le (by positivity) h1
  rw [div_le_iff₀ h3]
  calc (1 : ℝ) = η * (1 / η) := by field_simp
    _ ≤ η * Real.log Z ^ (1 / 50 : ℝ) := by gcongr

lemma exp_neg_mul_le (M : ℝ) (hM : 0 ≤ M) : Real.exp (-M) * M ≤ 2 * Real.exp (-(M / 2)) := by
  have h1 : M / 2 + 1 ≤ Real.exp (M / 2) := Real.add_one_le_exp _
  have h2 : Real.exp (-M) = Real.exp (-(M / 2)) * Real.exp (-(M / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(M / 2)) * Real.exp (M / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-(M / 2)) := Real.exp_pos _
  rw [h2]
  have : M ≤ 2 * Real.exp (M / 2) := by linarith
  calc Real.exp (-(M / 2)) * Real.exp (-(M / 2)) * M
      ≤ Real.exp (-(M / 2)) * Real.exp (-(M / 2)) * (2 * Real.exp (M / 2)) := by gcongr
    _ = 2 * Real.exp (-(M / 2)) * (Real.exp (-(M / 2)) * Real.exp (M / 2)) := by ring
    _ = 2 * Real.exp (-(M / 2)) := by rw [h3, mul_one]

lemma choose_M (η : ℝ) (hη : 0 < η) :
    1 ≤ max 1 (2 * Real.log (2 / η)) ∧
    Real.exp (-(max 1 (2 * Real.log (2 / η)))) * max 1 (2 * Real.log (2 / η)) ≤ η := by
  refine ⟨le_max_left _ _, ?_⟩
  set M := max 1 (2 * Real.log (2 / η))
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  refine (exp_neg_mul_le M hM0).trans ?_
  have h1 : Real.log (2 / η) ≤ M / 2 := by
    have := le_max_right 1 (2 * Real.log (2 / η)); linarith
  have h2 : Real.exp (-(M / 2)) ≤ Real.exp (-Real.log (2 / η)) := Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg (Real.log (2 / η)), Real.exp_log (by positivity)] at h2
  have : 2 * (2 / η)⁻¹ = η := by field_simp
  linarith

lemma major_arc' (C X₀ : ℝ) (hC : 0 < C)
    (hH1 : ∀ X h : ℝ, X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ M : ℝ, 1 ≤ M →
      (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
      (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
        C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)))
    (ε : ℝ) (hε : 0 < ε) : ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
    ∃ (M₀ : ℝ) (Y₀ : ℕ), 1 ≤ M₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
    ∀ g : ℕ → ℂ, g 1 = 1 → (∀ m n : ℕ, g (m * n) = g m * g n) → (∀ n : ℕ, ‖g n‖ ≤ 1) →
    (∀ (q₀ : ℕ) (χ : DirichletCharacter ℂ q₀) (Z : ℕ) (t : ℝ), 1 ≤ q₀ →
      (q₀ : ℝ) ≤ Real.log H ^ (3 / 2 : ℝ) → (Y : ℝ) ≤ 2 * Real.log H ^ (3 / 2 : ℝ) * Z →
      Z ≤ 2 * Y → |t| ≤ Z →
      M₀ ≤ ∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime,
        (1 - (g p * star (χ (p : ZMod q₀)) *
          Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ∀ (α : ℝ) (a : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log H ^ (3 / 2 : ℝ) →
      |(q : ℝ) * α - a| ≤ Real.log H ^ (3 / 2 : ℝ) / H →
      ∑ n ∈ Finset.Ico Y (2 * Y),
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
        ε * H * Y := by
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨H₀, hH₀⟩ := asymp_H ε' C hε'0 hε'1 hC
  refine ⟨H₀, fun H hH => ?_⟩
  obtain ⟨A1, A2, A3, A4, A5, A6, A7⟩ := hH₀ H hH
  set W := Real.log H ^ (3 / 2 : ℝ) with hW
  set L := ⌊ε' * H / (24 * W)⌋₊ with hL
  have hW0 : 0 < W := by linarith
  have hlogW : 0 ≤ Real.log W := Real.log_nonneg A1
  set η := ε' ^ 2 / (162 * C * W * (1 + Real.log W) ^ 2) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨hM1, hMη⟩ := choose_M η hη0
  set M₀ := max 1 (2 * Real.log (2 / η)) with hM₀
  set T := max (max (max X₀ (H : ℝ)) (Real.exp ((1 / η) ^ 50))) (Real.exp (Real.log H ^ 2)) with hT
  have hTH : (H : ℝ) ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  refine ⟨M₀, ⌈W * (T + 1) + 2 * H + 4 * W + 1⌉₊, hM1, ?_⟩
  intro Y hY g hg1 hmul hb hchar α a q hq1 hqW hα
  have hYr : W * (T + 1) + 2 * H + 4 * W + 1 ≤ Y := Nat.ceil_le.1 hY
  have hWT : 0 ≤ W * (T + 1) := mul_nonneg hW0.le (by linarith)
  have hq0 : 0 < q := hq1
  have hL0 : 0 < L := A3
  set K := H / L with hK
  set E := C * (3 * η) with hE
  have hdiv : ∀ d ∈ q.divisors, 1 ≤ d ∧ (d : ℝ) ≤ W := fun d hd =>
    ⟨Nat.pos_of_mem_divisors hd, le_trans (by exact_mod_cast Nat.divisor_le hd) hqW⟩
  have hkd : ∀ k ∈ range K, ∀ d ∈ q.divisors,
      ∑ n ∈ Ico Y (2 * Y), ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
        ‖∑ m ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter (fun m => m % (q / d) = b), g m‖ ≤
      Y * ((L / d : ℕ) : ℝ) * Real.sqrt (18 * W * C * η) + Y * Real.sqrt (2 * W) := by
    intro k hk d hd
    obtain ⟨hd1, hdW⟩ := hdiv d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hq₀pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd1
    have : NeZero (q / d) := ⟨hq₀pos.ne'⟩
    have hq₀W : ((q / d : ℕ) : ℝ) ≤ W := le_trans (by exact_mod_cast Nat.div_le_self q d) hqW
    set Z := Y / d with hZ
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hZr : (Y : ℝ) / d - 1 ≤ Z := by
      have h1 : (Y : ℝ) / d - 1 < ⌊(Y : ℝ) / d⌋₊ := Nat.sub_one_lt_floor _
      rw [Nat.floor_div_eq_div] at h1
      linarith
    have hYW : (Y : ℝ) / W ≤ (Y : ℝ) / d := by gcongr
    have hT1 : T + 1 ≤ (Y : ℝ) / W := by
      rw [le_div_iff₀ hW0]
      linarith [mul_comm (T + 1) W]
    have hZT : T ≤ Z := by linarith
    have hX₀Z : X₀ ≤ Z := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hZT
    have hHZ : (H : ℝ) ≤ Z := le_trans hTH hZT
    have hexpZ : Real.exp ((1 / η) ^ 50) ≤ Z := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZT
    have hexpH : Real.exp (Real.log H ^ 2) ≤ Z := le_trans (le_max_right _ _) hZT
    obtain ⟨h6a, h6b⟩ := A6 d hd1 hdW
    have h10 : 10 ≤ L / d := by
      have : (10 : ℝ) ≤ ((L / d : ℕ) : ℝ) := le_trans A2 h6a
      exact_mod_cast this
    have h100 : (10 : ℝ) ≤ H := by
      have h1 := Real.mul_self_sqrt (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
      have h2 : 10 * 1 ≤ Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) :=
        mul_le_mul A2 (by linarith) (by norm_num) (by linarith)
      linarith
    have hZ10 : 10 ≤ Z := by exact_mod_cast h100.trans hHZ
    have hhZ : ((L / d : ℕ) : ℝ) ≤ Real.exp (Real.sqrt (Real.log Z)) :=
      le_trans h6b (H_le_exp_sqrt_log H Z (by linarith) hexpH)
    have hkL : k * L + L ≤ H := by
      have hk' : k + 1 ≤ K := Finset.mem_range.1 hk
      calc k * L + L = (k + 1) * L := by ring
        _ ≤ K * L := Nat.mul_le_mul_right L hk'
        _ ≤ H := Nat.div_mul_le_self H L
    have hYd : H + 4 * d ≤ Y := by
      have : (H : ℝ) + 4 * d ≤ Y := by linarith
      exact_mod_cast this
    have hmap : ∀ n ∈ Ico Y (2 * Y), (n + k * L) / d ∈ Ico Z (2 * (2 * Z)) := by
      intro n hn
      rw [Finset.mem_Ico] at hn ⊢
      constructor
      · exact Nat.div_le_div_right (by omega)
      · rw [Nat.div_lt_iff_lt_mul hd1]
        have h1 : Y < Y / d * d + d := Nat.lt_div_mul_add hd1
        rw [← hZ] at h1
        have e : 2 * (2 * Z) * d = 4 * (Z * d) := by ring
        rw [e]
        omega
    have hdZ : d * Z ≤ Y := Nat.mul_div_le Y d
    have hM : ∀ χ : DirichletCharacter ℂ (q / d), ∀ Z' : ℕ, (Z' = Z ∨ Z' = 2 * Z) →
        ∀ t : ℝ, |t| ≤ Z' →
        M₀ ≤ ∑ p ∈ (Finset.Icc 1 Z').filter Nat.Prime,
          (1 - (g p * χ (p : ZMod (q / d)) *
            Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) := by
      intro χ Z' hZ' t ht
      have hZZ' : Z ≤ Z' := by rcases hZ' with rfl | rfl <;> omega
      have hZ'Y : Z' ≤ 2 * Y := by
        have : Z ≤ Y := Nat.div_le_self Y d
        rcases hZ' with rfl | rfl <;> omega
      have hYZ' : (Y : ℝ) ≤ 2 * W * Z' := by
        have hZZ'r : (Z : ℝ) ≤ Z' := by exact_mod_cast hZZ'
        have h1 : (d : ℝ) * ((Y : ℝ) / d - 1) = Y - d := by field_simp
        have h2 : (d : ℝ) * ((Y : ℝ) / d - 1) ≤ d * Z := by gcongr
        have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
        have h3 : (d : ℝ) * Z ≤ W * Z := by gcongr
        have h4 : (H : ℝ) + 4 * d ≤ Y := by exact_mod_cast hYd
        have h5 : W * Z ≤ W * Z' := by gcongr
        linarith
      have := hchar (q / d) χ⁻¹ Z' t hq₀pos hq₀W hYZ' hZ'Y ht
      refine this.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [MulChar.star_apply', inv_inv]
    have hEb : ∀ Z' : ℕ, (Z' = Z ∨ Z' = 2 * Z) →
        C * (Real.exp (-M₀) * M₀ + Real.log (Real.log ((L / d : ℕ) : ℝ)) ^ 2 /
          Real.log ((L / d : ℕ) : ℝ) ^ 2 + 1 / Real.log Z' ^ (1 / 50 : ℝ)) ≤ E := by
      intro Z' hZ'
      have hZZ' : Z ≤ Z' := by rcases hZ' with rfl | rfl <;> omega
      have e2 : Real.log (Real.log ((L / d : ℕ) : ℝ)) ^ 2 / Real.log ((L / d : ℕ) : ℝ) ^ 2 ≤ η := by
        refine (loglog_ratio H _ A2 h6a h6b).trans ?_
        rw [hη, le_div_iff₀ (by positivity)]
        calc _ = 162 * C * W * (1 + Real.log W) ^ 2 *
              (4 * (Real.log (Real.log H) ^ 2 / Real.log H ^ 2)) := by ring
          _ ≤ _ := A7
      have e3 : 1 / Real.log Z' ^ (1 / 50 : ℝ) ≤ η := by
        apply small_log η _ hη0
        have : (Z : ℝ) ≤ Z' := by exact_mod_cast hZZ'
        linarith
      have : Real.exp (-M₀) * M₀ + Real.log (Real.log ((L / d : ℕ) : ℝ)) ^ 2 /
          Real.log ((L / d : ℕ) : ℝ) ^ 2 + 1 / Real.log Z' ^ (1 / 50 : ℝ) ≤ 3 * η := by linarith
      exact mul_le_mul_of_nonneg_left this hC.le
    have hav := avg_kd C X₀ hH1 g hg1 hmul hb (q / d) d L (k * L) Y Z hd1 hmap hdZ hX₀Z h10 hZ10 hhZ
      M₀ hM1 E hM hEb
    refine hav.trans ?_
    have hs1 : Real.sqrt (6 * ((q / d : ℕ) : ℝ) * E) ≤ Real.sqrt (18 * W * C * η) := by
      apply Real.sqrt_le_sqrt
      have hCη : 0 ≤ C * η := by positivity
      calc 6 * ((q / d : ℕ) : ℝ) * E = 18 * (((q / d : ℕ) : ℝ) * (C * η)) := by rw [hE]; ring
        _ ≤ 18 * (W * (C * η)) := by gcongr
        _ = 18 * W * C * η := by ring
    have hs2 : Real.sqrt (2 * ((q / d : ℕ) : ℝ)) ≤ Real.sqrt (2 * W) := Real.sqrt_le_sqrt (by linarith)
    gcongr
  -- final summation
  have hHpos : (0 : ℝ) < H := by
    by_contra hc; push_neg at hc
    have : Real.sqrt (H : ℝ) = 0 := Real.sqrt_eq_zero'.2 hc
    linarith
  set β := |α - a / q| with hβ
  have hβ0 : 0 ≤ β := abs_nonneg _
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hβW : ((K * L : ℕ) : ℝ) * β ≤ W := by
    have e : α - a / q = ((q : ℝ) * α - a) / q := by field_simp
    have h1 : β ≤ W / H := by
      rw [hβ, e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < q)]
      calc |(q : ℝ) * α - a| / q ≤ |(q : ℝ) * α - a| := div_le_self (abs_nonneg _) hqr
        _ ≤ W / H := hα
    have h2 : ((K * L : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.div_mul_le_self H L
    calc ((K * L : ℕ) : ℝ) * β ≤ H * (W / H) := by gcongr
      _ = W := by field_simp
  set S1 := Real.sqrt (18 * W * C * η) with hS1def
  have hS1 : S1 * (1 + Real.log W) = ε' / 3 := by
    have : 18 * W * C * η = (ε' / (3 * (1 + Real.log W))) ^ 2 := by
      rw [hη]; field_simp; ring
    rw [hS1def, this, Real.sqrt_sq (by positivity)]
    field_simp
  set Err : ℝ := (K : ℝ) * L * (2 * Real.pi * β * L) + L with hErr
  have hper : ∀ n ∈ Ico Y (2 * Y),
      ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
        (∑ k ∈ range K, ∑ d ∈ q.divisors,
          ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
            ‖∑ m ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter
              (fun m => m % (q / d) = b), g m‖) + Err := by
    intro n _
    have := per_n_bound g hmul hb q hq0 a α H L hL0 n
    rw [← hK, ← hβ] at this
    rw [hErr]
    linarith
  have hYr0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have hS10 : 0 ≤ S1 := Real.sqrt_nonneg _
  have hperk : ∀ k ∈ range K, ∑ d ∈ q.divisors,
      ((Y : ℝ) * ((L / d : ℕ) : ℝ) * S1 + Y * Real.sqrt (2 * W)) ≤
        Y * S1 * (L * (1 + Real.log W)) + W * (Y * Real.sqrt (2 * W)) := by
    intro k _
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ d ∈ q.divisors, (Y : ℝ) * ((L / d : ℕ) : ℝ) * S1 =
        Y * S1 * ∑ d ∈ q.divisors, ((L / d : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    rw [h1]
    have h2 := divisors_harmonic q L hq0
    have h3 : Real.log q ≤ Real.log W := Real.log_le_log (by linarith) hqW
    have h4 : ((q.divisors.card : ℕ) : ℝ) ≤ W := le_trans (by exact_mod_cast Nat.card_divisors_le_self q) hqW
    have h5 : (L : ℝ) * (1 + Real.log q) ≤ L * (1 + Real.log W) := by gcongr
    have h6 : 0 ≤ (Y : ℝ) * Real.sqrt (2 * W) := by positivity
    have h7 : (Y : ℝ) * S1 * ∑ d ∈ q.divisors, ((L / d : ℕ) : ℝ) ≤ Y * S1 * (L * (1 + Real.log W)) := by
      gcongr; linarith
    have h8 : ((q.divisors.card : ℕ) : ℝ) * ((Y : ℝ) * Real.sqrt (2 * W)) ≤ W * (Y * Real.sqrt (2 * W)) := by
      gcongr
    linarith
  calc ∑ n ∈ Finset.Ico Y (2 * Y),
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖
      ≤ ∑ n ∈ Finset.Ico Y (2 * Y), ((∑ k ∈ range K, ∑ d ∈ q.divisors,
          ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
            ‖∑ m ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter
              (fun m => m % (q / d) = b), g m‖) + Err) := Finset.sum_le_sum hper
    _ = (∑ k ∈ range K, ∑ d ∈ q.divisors, ∑ n ∈ Finset.Ico Y (2 * Y),
          ∑ b ∈ (range (q / d)).filter (fun b => Nat.Coprime b (q / d)),
            ‖∑ m ∈ (Ioc ((n + k * L) / d) ((n + k * L + L) / d)).filter
              (fun m => m % (q / d) = b), g m‖) + Y * Err := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, show 2 * Y - Y = Y by omega,
          nsmul_eq_mul, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ ≤ (∑ k ∈ range K, ∑ d ∈ q.divisors,
          ((Y : ℝ) * ((L / d : ℕ) : ℝ) * S1 + Y * Real.sqrt (2 * W))) + Y * Err := by
        gcongr with k hk d hd
        exact hkd k hk d hd
    _ ≤ (∑ k ∈ range K, (Y * S1 * (L * (1 + Real.log W)) + W * (Y * Real.sqrt (2 * W)))) + Y * Err := by
        gcongr with k hk
        exact hperk k hk
    _ = K * (Y * S1 * (L * (1 + Real.log W)) + W * (Y * Real.sqrt (2 * W))) + Y * Err := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ε * H * Y := by
        have hKL : ((K * L : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.div_mul_le_self H L
        have hKLr : (K : ℝ) * L ≤ H := by exact_mod_cast Nat.div_mul_le_self H L
        have e1 : (K : ℝ) * (Y * S1 * (L * (1 + Real.log W))) = Y * (K * L) * (S1 * (1 + Real.log W)) := by ring
        have e2 : (K : ℝ) * (W * (Y * Real.sqrt (2 * W))) = Y * ((K : ℝ) * W * Real.sqrt (2 * W)) := by ring
        have e3 : (Y : ℝ) * Err = Y * (2 * Real.pi * (((K * L : ℕ) : ℝ) * β) * L + L) := by
          rw [hErr]; push_cast; ring
        rw [mul_add, e1, e2, e3, hS1]
        have t1 : (Y : ℝ) * (K * L) * (ε' / 3) ≤ Y * H * (ε' / 3) := by gcongr
        have t2 : (Y : ℝ) * ((K : ℝ) * W * Real.sqrt (2 * W)) ≤ Y * (ε' * H / 3) := by gcongr
        have t3 : 2 * Real.pi * (((K * L : ℕ) : ℝ) * β) * L + L ≤ L * (2 * Real.pi * W + 1) := by
          have : 2 * Real.pi * (((K * L : ℕ) : ℝ) * β) * L ≤ 2 * Real.pi * W * L := by gcongr
          linarith
        have t4 : (Y : ℝ) * (2 * Real.pi * (((K * L : ℕ) : ℝ) * β) * L + L) ≤ Y * (ε' * H / 3) := by
          gcongr; linarith
        have t5 : ε' * H * Y ≤ ε * H * Y := by gcongr
        nlinarith only [t1, t2, t4, t5]

open Filter Complex

/-- Matomäki–Radziwiłł–Tao, Theorem A.1. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, f n‖ ^ 2 ≤
      C * (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-- Minor arcs. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
    ∀ g : ℕ → ℂ, g 1 = 1 → (∀ m n : ℕ, g (m * n) = g m * g n) → (∀ n : ℕ, ‖g n‖ ≤ 1) →
    ∀ (α : ℝ) (a : ℤ) (q : ℕ), Int.gcd a q = 1 →
      Real.log H ^ (3 / 2 : ℝ) < q → (q : ℝ) ≤ H / Real.log H ^ (3 / 2 : ℝ) →
      |(q : ℝ) * α - a| ≤ Real.log H ^ (3 / 2 : ℝ) / H →
      ∑ n ∈ Finset.Ico Y (2 * Y),
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
        ε * H * Y

/-! ## Basic facts on the completely multiplicative extension -/

lemma mulEval_one (z : ℕ → Metric.sphere (0 : ℂ) 1) :
    (fun n : ℕ => if n = 0 then (0 : ℂ) else n.factorization.prod fun p e => (z p).1 ^ e) 1 = 1 := by
  simp

lemma mulEval_mul' (z : ℕ → Metric.sphere (0 : ℂ) 1) (a b : ℕ) :
    (fun n : ℕ => if n = 0 then (0 : ℂ) else n.factorization.prod fun p e => (z p).1 ^ e) (a * b) =
      (fun n : ℕ => if n = 0 then (0 : ℂ) else n.factorization.prod fun p e => (z p).1 ^ e) a *
      (fun n : ℕ => if n = 0 then (0 : ℂ) else n.factorization.prod fun p e => (z p).1 ^ e) b := by
  dsimp only
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [ha, hb, hab, ↓reduceIte, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma mulEval_norm_le (z : ℕ → Metric.sphere (0 : ℂ) 1) (n : ℕ) :
    ‖(fun n : ℕ => if n = 0 then (0 : ℂ) else n.factorization.prod fun p e => (z p).1 ^ e) n‖ ≤ 1 := by
  dsimp only
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn, Finsupp.prod, norm_prod]
    refine le_of_eq (Finset.prod_eq_one fun p _ => ?_)
    rw [norm_pow, mem_sphere_zero_iff_norm.mp (z p).2, one_pow]

/-! ## Dyadic decomposition of the logarithmic average -/

lemma dyadic_sum (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) (Y₀ s X : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hblock : ∀ Y : ℕ, Y₀ ≤ Y → Y ≤ X → ∑ n ∈ Ico Y (2 * Y), F n ≤ c) (hs : Y₀ ≤ s + 1) :
    ∑ n ∈ Icc (s + 1) X, F n ≤ c * (Nat.log 2 X + 1) := by
  have key : ∀ k : ℕ, ∑ n ∈ (Ico (s + 1) ((s + 1) * 2 ^ k)).filter (· ≤ X), F n ≤ c * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Ico (s + 1) ((s + 1) * 2 ^ (k + 1)) =
          Ico (s + 1) ((s + 1) * 2 ^ k) ∪ Ico ((s + 1) * 2 ^ k) (2 * ((s + 1) * 2 ^ k)) := by
        rw [show 2 * ((s + 1) * 2 ^ k) = (s + 1) * 2 ^ (k + 1) by ring]
        rw [Finset.Ico_union_Ico_eq_Ico]
        · exact Nat.le_mul_of_pos_right _ (by positivity)
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
      rw [hsplit, Finset.filter_union, Finset.sum_union]
      · have hb : ∑ n ∈ (Ico ((s + 1) * 2 ^ k) (2 * ((s + 1) * 2 ^ k))).filter (· ≤ X), F n ≤ c := by
          by_cases hY : (s + 1) * 2 ^ k ≤ X
          · calc _ ≤ ∑ n ∈ Ico ((s + 1) * 2 ^ k) (2 * ((s + 1) * 2 ^ k)), F n :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun i _ _ => hF i)
              _ ≤ c := hblock _ (le_trans hs (Nat.le_mul_of_pos_right _ (by positivity))) hY
          · rw [Finset.sum_eq_zero]
            · exact hc
            intro n hn
            simp only [Finset.mem_filter, Finset.mem_Ico] at hn
            omega
        push_cast
        linarith
      · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
  calc ∑ n ∈ Icc (s + 1) X, F n
      ≤ ∑ n ∈ (Ico (s + 1) ((s + 1) * 2 ^ (Nat.log 2 X + 1))).filter (· ≤ X), F n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hF i)
        intro n hn
        simp only [Finset.mem_Icc] at hn
        simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨hn.1, ?_⟩, hn.2⟩
        have h1 : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
        have h2 : 2 ^ (Nat.log 2 X + 1) ≤ (s + 1) * 2 ^ (Nat.log 2 X + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
    _ ≤ c * ((Nat.log 2 X + 1 : ℕ) : ℝ) := key _
    _ = c * (Nat.log 2 X + 1) := by push_cast; ring

/-! ## Chebyshev tail bound -/

lemma prime_recip_dyadic (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (1 : ℝ) / p ≤ 2 * Real.log 4 / Real.log N := by
  set S := (Ioc N (2 * N)).filter Nat.Prime with hS
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1 : ∑ p ∈ S, (1 : ℝ) / p ≤ S.card * (1 / N) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    simp only [hS, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact one_div_le_one_div_of_le hNpos (by exact_mod_cast hp.1.1.le)
  have h2 : (S.card : ℝ) * Real.log N ≤ ∑ p ∈ S, Real.log p := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    simp only [hS, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact Real.log_le_log hNpos (by exact_mod_cast hp.1.1.le)
  have h3 : ∑ p ∈ S, Real.log p ≤ Chebyshev.theta (2 * N) := by
    unfold Chebyshev.theta
    have hfl : ⌊(2 * (N : ℝ))⌋₊ = 2 * N := by
      rw [show (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [hfl]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [hS, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    · intro p _ _
      exact Real.log_natCast_nonneg p
  have h4 : Chebyshev.theta (2 * N) ≤ Real.log 4 * (2 * N) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have h5 : (S.card : ℝ) * (1 / N) ≤ 2 * Real.log 4 / Real.log N := by
    rw [mul_one_div, div_le_div_iff₀ hNpos hlogN]
    nlinarith
  linarith

lemma cheb_tail : ∃ C : ℝ, 0 < C ∧ ∀ Z X : ℕ, 2 ≤ Z → Z ≤ X → (X : ℝ) ≤ (Z : ℝ) ^ 3 →
    ∑ p ∈ (Ioc Z X).filter Nat.Prime, (1 : ℝ) / p ≤ C := by
  refine ⟨12 * Real.log 4 / Real.log 2, by positivity, ?_⟩
  intro Z X hZ hZX hX3
  have hZpos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hlogZ : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ k : ℕ, ∑ p ∈ (Ioc Z (Z * 2 ^ k)).filter Nat.Prime, (1 : ℝ) / p ≤
      k * (2 * Real.log 4 / Real.log Z) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Ioc Z (Z * 2 ^ (k + 1)) = Ioc Z (Z * 2 ^ k) ∪ Ioc (Z * 2 ^ k) (2 * (Z * 2 ^ k)) := by
        rw [show 2 * (Z * 2 ^ k) = Z * 2 ^ (k + 1) by ring]
        rw [Finset.Ioc_union_Ioc_eq_Ioc]
        · exact Nat.le_mul_of_pos_right _ (by positivity)
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
      rw [hsplit, Finset.filter_union, Finset.sum_union]
      · have hb := prime_recip_dyadic (Z * 2 ^ k) (le_trans hZ (Nat.le_mul_of_pos_right _ (by positivity)))
        have hmono : 2 * Real.log 4 / Real.log ((Z * 2 ^ k : ℕ) : ℝ) ≤ 2 * Real.log 4 / Real.log Z := by
          apply div_le_div_of_nonneg_left (by positivity) hlogZ
          apply Real.log_le_log hZpos
          exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity)
        push_cast
        linarith
      · exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)
  have hsub : (Ioc Z X).filter Nat.Prime ⊆ (Ioc Z (Z * 2 ^ (Nat.log 2 X + 1))).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    have h1 : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
    have h2 : 2 ^ (Nat.log 2 X + 1) ≤ Z * 2 ^ (Nat.log 2 X + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlogX : Real.log X ≤ 3 * Real.log Z := by
    have := Real.log_le_log hXpos hX3
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hlogX2 : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (le_trans hZ hZX))
  have hk : ((Nat.log 2 X : ℕ) : ℝ) * Real.log 2 ≤ Real.log X := by
    have h := Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
    have h' : ((2 : ℝ) ^ (Nat.log 2 X)) ≤ X := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rwa [Real.log_pow] at this
  calc ∑ p ∈ (Ioc Z X).filter Nat.Prime, (1 : ℝ) / p
      ≤ ∑ p ∈ (Ioc Z (Z * 2 ^ (Nat.log 2 X + 1))).filter Nat.Prime, (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * (2 * Real.log 4 / Real.log Z) := key _
    _ ≤ 12 * Real.log 4 / Real.log 2 := by
        push_cast
        rw [mul_div_assoc', div_le_div_iff₀ hlogZ hlog2]
        have hk2 : ((Nat.log 2 X : ℕ) : ℝ) * Real.log 2 ≤ 3 * Real.log Z := le_trans hk hlogX
        have hZ2 : Real.log 2 ≤ Real.log Z :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hZ)
        nlinarith

lemma major_arc (hMR : H1) (ε : ℝ) (hε : 0 < ε) : ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
    ∃ (M₀ : ℝ) (Y₀ : ℕ), 1 ≤ M₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
    ∀ g : ℕ → ℂ, g 1 = 1 → (∀ m n : ℕ, g (m * n) = g m * g n) → (∀ n : ℕ, ‖g n‖ ≤ 1) →
    (∀ (q₀ : ℕ) (χ : DirichletCharacter ℂ q₀) (Z : ℕ) (t : ℝ), 1 ≤ q₀ →
      (q₀ : ℝ) ≤ Real.log H ^ (3 / 2 : ℝ) → (Y : ℝ) ≤ 2 * Real.log H ^ (3 / 2 : ℝ) * Z →
      Z ≤ 2 * Y → |t| ≤ Z →
      M₀ ≤ ∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime,
        (1 - (g p * star (χ (p : ZMod q₀)) *
          Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ∀ (α : ℝ) (a : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log H ^ (3 / 2 : ℝ) →
      |(q : ℝ) * α - a| ≤ Real.log H ^ (3 / 2 : ℝ) / H →
      ∑ n ∈ Finset.Ico Y (2 * Y),
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
        ε * H * Y := by
  obtain ⟨C, hC, X₀, hH1⟩ := hMR
  exact major_arc' C X₀ hC hH1 ε hε

/-! ## Uniformity over a finite range of scales -/

lemma exists_uniform (s : Finset ℕ) (P : ℕ → ℕ → Prop) (hmono : ∀ H a b, a ≤ b → P H a → P H b)
    (h : ∀ H ∈ s, ∃ a, P H a) : ∃ a, ∀ H ∈ s, P H a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x s hx ih =>
    obtain ⟨a, ha⟩ := ih (fun H hH => h H (Finset.mem_insert_of_mem hH))
    obtain ⟨b, hb⟩ := h x (Finset.mem_insert_self x s)
    refine ⟨max a b, fun H hH => ?_⟩
    rcases Finset.mem_insert.mp hH with rfl | hH
    · exact hmono _ _ _ (le_max_right _ _) hb
    · exact hmono _ _ _ (le_max_left _ _) (ha H hH)


/-! ## Transfer of non-pretentiousness between scales -/

lemma term_bounds (w : ℂ) (hw : ‖w‖ ≤ 1) (p : ℕ) :
    0 ≤ (1 - w.re) / (p : ℝ) ∧ (1 - w.re) / (p : ℝ) ≤ 2 * (1 / (p : ℝ)) := by
  have h1 : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  have h2 : -w.re ≤ 1 := ((neg_le_abs w.re).trans (Complex.abs_re_le_norm w)).trans hw
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  constructor
  · exact div_nonneg (by linarith) hp
  · rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hp

lemma sum_transfer (τ : ℕ → ℝ) (hτ0 : ∀ p, 0 ≤ τ p) (hτ2 : ∀ p, τ p ≤ 2 * (1 / (p : ℝ)))
    (CT : ℝ) (hCT : 0 < CT)
    (hcheb : ∀ Z X : ℕ, 2 ≤ Z → Z ≤ X → (X : ℝ) ≤ (Z : ℝ) ^ 3 →
      ∑ p ∈ (Ioc Z X).filter Nat.Prime, (1 : ℝ) / p ≤ CT)
    (Z X : ℕ) (hZ2 : 2 ≤ Z) (hX3 : (X : ℝ) ≤ (Z : ℝ) ^ 3) :
    ∑ p ∈ (Icc 1 X).filter Nat.Prime, τ p - 2 * CT ≤ ∑ p ∈ (Icc 1 Z).filter Nat.Prime, τ p := by
  rcases le_or_gt X Z with hXZ | hZX
  · have : ∑ p ∈ (Icc 1 X).filter Nat.Prime, τ p ≤ ∑ p ∈ (Icc 1 Z).filter Nat.Prime, τ p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, hp.1.2.trans hXZ⟩, hp.2⟩
      · intro p _ _; exact hτ0 p
    linarith
  · have hsplit : (Icc 1 X).filter Nat.Prime =
        (Icc 1 Z).filter Nat.Prime ∪ (Ioc Z X).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hpZ : p ≤ Z
        · exact Or.inl ⟨⟨h1, hpZ⟩, h3⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, by omega⟩, h3⟩
        · exact ⟨⟨by omega, h2⟩, h3⟩
    have hdisj : Disjoint ((Icc 1 Z).filter Nat.Prime) ((Ioc Z X).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have : ∑ p ∈ (Ioc Z X).filter Nat.Prime, τ p ≤ 2 * CT := by
      calc ∑ p ∈ (Ioc Z X).filter Nat.Prime, τ p ≤ ∑ p ∈ (Ioc Z X).filter Nat.Prime, 2 * (1 / (p : ℝ)) :=
            Finset.sum_le_sum fun p _ => hτ2 p
        _ = 2 * ∑ p ∈ (Ioc Z X).filter Nat.Prime, (1 : ℝ) / p := by rw [Finset.mul_sum]
        _ ≤ 2 * CT := by gcongr; exact hcheb Z X hZ2 hZX.le hX3
    linarith

/-! ## Main reduction -/

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1.H1 := by
  intro hMR hMin
  obtain ⟨CT, hCT, hcheb⟩ := cheb_tail
  intro η hη
  set ε := η * Real.log 2 / 2 with hεdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 < ε := by positivity
  obtain ⟨Hm, hHm⟩ := major_arc hMR ε hε
  obtain ⟨Hn, hHn⟩ := hMin ε hε
  have hev : ∀ᶠ H : ℝ in atTop, 1 ≤ Real.log H ∧ Real.log H ^ 2 ≤ 1 * Real.sqrt H ∧ 1 ≤ H :=
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)).and
      ((eventually_log_pow_le_sqrt 2 1 one_pos).and (eventually_ge_atTop 1))
  obtain ⟨Hd, hHd⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  set H₀ := max (max Hm Hn) (max Hd 2) with hH₀
  have hWfacts : ∀ H : ℕ, H₀ ≤ H →
      1 ≤ Real.log H ^ (3 / 2 : ℝ) ∧ Real.log H ^ (3 / 2 : ℝ) ≤ H := by
    intro H hH
    obtain ⟨h1, h2, h3⟩ := hHd H (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH)
    have hx0 : 0 ≤ Real.log H := by linarith
    rw [rpow_three_halves _ hx0]
    have hs1 : 1 ≤ Real.sqrt (Real.log H) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
    constructor
    · exact one_le_mul_of_one_le_of_one_le h1 hs1
    · have hs : Real.sqrt (Real.log H) ≤ Real.log H := by
        calc Real.sqrt (Real.log H) = Real.sqrt (Real.log H) * 1 := (mul_one _).symm
          _ ≤ Real.sqrt (Real.log H) * Real.sqrt (Real.log H) := by gcongr
          _ = Real.log H := Real.mul_self_sqrt hx0
      have hsH1 : 1 ≤ Real.sqrt (H : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h3
      have hsH : Real.sqrt (H : ℝ) ≤ H := by
        calc Real.sqrt (H : ℝ) = Real.sqrt (H : ℝ) * 1 := (mul_one _).symm
          _ ≤ Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) := by gcongr
          _ = H := Real.mul_self_sqrt (by linarith)
      calc Real.log H * Real.sqrt (Real.log H) ≤ Real.log H * Real.log H := by gcongr
        _ = Real.log H ^ 2 := by ring
        _ ≤ 1 * Real.sqrt H := h2
        _ ≤ H := by linarith
  refine ⟨H₀, le_trans (le_max_right _ _) (le_max_right _ _), fun H₁ hH₁ => ?_⟩
  choose! M₀f Y₀f hMf using hHm
  choose! Y₀'f hY'f using hHn
  set B : ℕ → ℝ := fun H => M₀f H + 2 * CT + (Y₀f H : ℝ) ^ 2 + (Y₀'f H : ℝ) ^ 2 +
    64 * (Real.log H ^ (3 / 2 : ℝ)) ^ 6 + 2 with hB
  obtain ⟨a, ha⟩ := exists_uniform (Icc H₀ H₁) (fun H a => B H ≤ (a : ℝ))
    (fun H a b hab h => le_trans h (by exact_mod_cast hab)) (fun H _ => ⟨⌈B H⌉₊, Nat.le_ceil _⟩)
  refine ⟨((max a 2 : ℕ) : ℝ), by exact_mod_cast (le_trans (by norm_num) (le_max_right a 2)), ?_⟩
  intro X hX H hH z g hyp α
  set A : ℝ := ((max a 2 : ℕ) : ℝ) with hA
  obtain ⟨hH0, -⟩ := Finset.mem_Icc.1 hH
  have hHm' : Hm ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH0
  have hHn' : Hn ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH0
  obtain ⟨hW1, hWH⟩ := hWfacts H hH0
  set W := Real.log H ^ (3 / 2 : ℝ) with hW
  have hBA : B H ≤ A := le_trans (ha H hH) (by rw [hA]; exact_mod_cast le_max_left a 2)
  have hA2 : (2 : ℝ) ≤ A := by rw [hA]; exact_mod_cast le_max_right a 2
  obtain ⟨hM1, hmaj⟩ := hMf H hHm'
  have hmin := hY'f H hHn'
  have hg1 : g 1 = 1 := mulEval_one z
  have hgm : ∀ m n : ℕ, g (m * n) = g m * g n := mulEval_mul' z
  have hgb : ∀ n : ℕ, ‖g n‖ ≤ 1 := mulEval_norm_le z
  have hW6 : 0 ≤ W ^ 6 := by positivity
  have hBs : M₀f H + 2 * CT ≤ A ∧ (Y₀f H : ℝ) ^ 2 ≤ A ∧ (Y₀'f H : ℝ) ^ 2 ≤ A ∧ 64 * W ^ 6 ≤ A := by
    have h1 := sq_nonneg (Y₀f H : ℝ)
    have h2 := sq_nonneg (Y₀'f H : ℝ)
    simp only [hB] at hBA
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hBM, hBY, hBY', hBW⟩ := hBs
  have hWW6 : W ≤ W ^ 6 := by
    calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ 6 := pow_le_pow_right₀ hW1 (by norm_num)
  have hXr : A ≤ (X : ℝ) := hX
  have hX2 : (2 : ℝ) ≤ X := le_trans hA2 hXr
  have hHpos : (0 : ℝ) < H := by linarith
  set s := Nat.sqrt X with hs
  have hsX : Real.sqrt (X : ℝ) < s + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hsqX : 8 * W ^ 3 ≤ Real.sqrt (X : ℝ) := by
    rw [show 8 * W ^ 3 = Real.sqrt ((8 * W ^ 3) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    nlinarith only [hBW, hXr]
  have hY₀s : ∀ Y₀ : ℕ, (Y₀ : ℝ) ^ 2 ≤ A → Y₀ ≤ s := by
    intro Y₀ hY₀
    rw [hs, Nat.le_sqrt]
    have : ((Y₀ * Y₀ : ℕ) : ℝ) ≤ X := by push_cast; nlinarith only [hY₀, hXr]
    exact_mod_cast this
  -- block bound
  have hblock : ∀ Y : ℕ, s + 1 ≤ Y → Y ≤ X →
      ∑ n ∈ Ico Y (2 * Y), 1 / ((H : ℝ) * (n : ℝ)) *
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤ ε := by
    intro Y hY1 hYX
    have hYpos : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have hYs : Real.sqrt (X : ℝ) < Y := by
      have : ((s + 1 : ℕ) : ℝ) ≤ Y := by exact_mod_cast hY1
      push_cast at this; linarith
    have hsum : ∑ n ∈ Ico Y (2 * Y),
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
          ε * H * Y := by
      set Q := ⌊(H : ℝ) / W⌋₊ with hQ
      have hW0 : 0 < W := by linarith
      have hQ1 : 1 ≤ Q := (Nat.one_le_floor_iff _).2 (by rw [le_div_iff₀ hW0]; linarith)
      obtain ⟨j, k, hk0, hkQ, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α (n := Q) (by omega)
      have hQW : 1 / ((Q : ℝ) + 1) ≤ W / H := by
        have h1 : (H : ℝ) / W < Q + 1 := Nat.lt_floor_add_one _
        rw [div_lt_iff₀ hW0] at h1
        rw [div_le_div_iff₀ (by positivity) hHpos]
        linarith
      have hd0 : 0 < Int.gcd j k := Int.gcd_pos_iff.2 (Or.inr hk0.ne')
      set d := Int.gcd j k with hd
      set a' := j / (d : ℤ) with ha'
      set qi := k / (d : ℤ) with hqi
      have hj : j = a' * d := (Int.ediv_mul_cancel (Int.gcd_dvd_left j k)).symm
      have hk : k = qi * d := (Int.ediv_mul_cancel (Int.gcd_dvd_right j k)).symm
      have hd0' : (0 : ℤ) < d := by exact_mod_cast hd0
      have hqi0 : 0 < qi := by
        by_contra hc; push_neg at hc
        have := mul_nonpos_of_nonpos_of_nonneg hc hd0'.le
        linarith
      set q := qi.toNat with hqdef
      have hqq : (q : ℤ) = qi := Int.toNat_of_nonneg hqi0.le
      have hq1 : 1 ≤ q := by omega
      have hcop : Int.gcd a' q = 1 := by
        rw [hqq]; exact Int.gcd_ediv_gcd_ediv_gcd hd0
      have hqr : (q : ℝ) = (qi : ℝ) := by exact_mod_cast hqq
      have hdr : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
      have hqk : (q : ℝ) ≤ k := by
        rw [hqr, hk]; push_cast
        have : (0 : ℝ) < qi := by exact_mod_cast hqi0
        nlinarith only [this, hdr]
      have hqQ : (q : ℝ) ≤ H / W := by
        have h1 : (k : ℝ) ≤ Q := by exact_mod_cast hkQ
        have h2 : (Q : ℝ) ≤ H / W := Nat.floor_le (by positivity)
        linarith
      have happrox : |(q : ℝ) * α - a'| ≤ W / H := by
        have e : (k : ℝ) * α - j = d * ((q : ℝ) * α - a') := by
          rw [hqr, hk, hj]; push_cast; ring
        have h1 : |(q : ℝ) * α - a'| ≤ |(k : ℝ) * α - j| := by
          rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < d)]
          nlinarith only [abs_nonneg ((q : ℝ) * α - a'), hdr]
        linarith
      rcases le_or_gt (q : ℝ) W with hqW | hqW
      · -- major arcs
        refine hmaj Y (le_trans (hY₀s _ hBY) (by omega)) g hg1 hgm hgb ?_ α a' q hq1 hqW happrox
        intro q₀ χ Z t hq₀1 hq₀W hYZ hZY ht
        set τ : ℕ → ℝ := fun p => (1 - (g p * star (χ (p : ZMod q₀)) *
          Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) with hτ
        have hw : ∀ p : ℕ, ‖g p * star (χ (p : ZMod q₀)) *
            Complex.exp (-Complex.I * t * Real.log (p : ℝ))‖ ≤ 1 := by
          intro p
          rw [norm_mul, norm_mul, norm_star,
            show -Complex.I * t * Real.log (p : ℝ) = ((-(t * Real.log p) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
          calc ‖g p‖ * ‖χ (p : ZMod q₀)‖ ≤ 1 * 1 := by
                gcongr
                · exact hgb p
                · exact DirichletCharacter.norm_le_one χ _
            _ = 1 := one_mul _
        have hτ0 : ∀ p, 0 ≤ τ p := fun p => (term_bounds _ (hw p) p).1
        have hτ2 : ∀ p, τ p ≤ 2 * (1 / (p : ℝ)) := fun p => (term_bounds _ (hw p) p).2
        have hZr : (Y : ℝ) ≤ 2 * W * Z := hYZ
        have hZpos : (0 : ℝ) < Z := by
          by_contra hc; push_neg at hc
          have : 2 * W * (Z : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
          linarith
        have hZlow : Real.sqrt (X : ℝ) < 2 * W * Z := by linarith
        have hZ2 : 2 ≤ Z := by
          have h1 : 8 * W ^ 3 < 2 * W * Z := lt_of_le_of_lt hsqX hZlow
          have h2 : W ≤ W ^ 3 := by
            calc W = W ^ 1 := (pow_one W).symm
              _ ≤ W ^ 3 := pow_le_pow_right₀ hW1 (by norm_num)
          have h3 : 2 * W * 4 ≤ 2 * W * Z := by nlinarith only [h1, h2, hW1]
          have h4 : (4 : ℝ) ≤ Z := le_of_mul_le_mul_left h3 (by linarith)
          exact_mod_cast (show (2 : ℝ) ≤ Z by linarith)
        have hX3 : (X : ℝ) ≤ (Z : ℝ) ^ 3 := by
          have hsX0 : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
          have h1 : Real.sqrt (X : ℝ) ^ 3 ≤ (2 * W * Z) ^ 3 := by
            exact pow_le_pow_left₀ hsX0 hZlow.le 3
          have h2 : (2 * W * Z) ^ 3 = 8 * W ^ 3 * Z ^ 3 := by ring
          have h3 : (X : ℝ) * (8 * W ^ 3) ≤ Real.sqrt (X : ℝ) ^ 3 := by
            have : Real.sqrt (X : ℝ) ^ 3 = (X : ℝ) * Real.sqrt X := by
              rw [pow_succ, Real.sq_sqrt (by positivity)]
            rw [this]; gcongr
          have h4 : (X : ℝ) * (8 * W ^ 3) ≤ (8 * W ^ 3) * Z ^ 3 := by linarith
          have h5 : (0 : ℝ) < 8 * W ^ 3 := by positivity
          nlinarith only [h4, h5]
        have htr := sum_transfer τ hτ0 hτ2 CT hCT hcheb Z X hZ2 hX3
        have hq₀A : (q₀ : ℝ) ≤ A := by linarith
        have htA : |t| ≤ A * X := by
          have h1 : (Z : ℝ) ≤ 2 * Y := by exact_mod_cast hZY
          have h2 : (Y : ℝ) ≤ X := by exact_mod_cast hYX
          have h3 : (2 : ℝ) * X ≤ A * X := by gcongr
          linarith
        have := hyp q₀ χ t hq₀1 hq₀A htA
        simp only [hτ] at htr
        linarith
      · -- minor arcs
        exact hmin Y (le_trans (hY₀s _ hBY') (by omega)) g hg1 hgm hgb α a' q hcop hqW hqQ happrox
    have hF : ∀ n ∈ Ico Y (2 * Y), 1 / ((H : ℝ) * (n : ℝ)) *
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ ≤
          1 / ((H : ℝ) * Y) *
        ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖ := by
      intro n hn
      have hn' : (Y : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.1 hn).1
      gcongr
    refine (Finset.sum_le_sum hF).trans ?_
    rw [← Finset.mul_sum]
    calc 1 / ((H : ℝ) * Y) * _ ≤ 1 / ((H : ℝ) * Y) * (ε * H * Y) := by gcongr
      _ = ε := by field_simp
  have hdy := dyadic_sum (fun n => 1 / ((H : ℝ) * (n : ℝ)) *
      ‖∑ j ∈ Finset.Icc 1 H, g (n + j) * Complex.exp (2 * Real.pi * Complex.I * α * (j : ℂ))‖)
    (fun n => by positivity) (s + 1) s X ε hε.le hblock le_rfl
  refine hdy.trans ?_
  have hX0 : X ≠ 0 := by
    intro h; rw [h] at hX2; norm_num at hX2
  have hNl : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
    have h1 : ((2 ^ Nat.log 2 X : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 hX0
    have h2 := Real.log_le_log (by positivity) h1
    push_cast at h2
    rwa [Real.log_pow] at h2
  have hl2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  rw [hεdef]
  have : ((Nat.log 2 X : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log X := by linarith
  calc η * Real.log 2 / 2 * ((Nat.log 2 X : ℝ) + 1)
      = η / 2 * (((Nat.log 2 X : ℝ) + 1) * Real.log 2) := by ring
    _ ≤ η / 2 * (2 * Real.log X) := by gcongr
    _ = η * Real.log X := by ring


end OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1
