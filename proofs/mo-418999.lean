import OMAStatements.S_mo_418999

/-!
# Trigonometric sums and residue representations

Proof of `OMA.S_mo_418999.main`:
1. Reductions of `unweightedSum k g` and `alternatingSum k g` to `cosecEvenSum` via index
   symmetry `n ↦ 2k + 2 - n` and even/odd splitting.
2. Partial-fraction generating-function identities via `X ^ m - 1 = ∏_{n=0}^{m-1} (X - ζ^n)`
   and logarithmic derivative at `w = exp (2 * I * z)`.
3. Explicit closed forms for `g = 1` and `g = 2` via `N'(x) = (m^2 - 1) sin x sin (m x)` and
   elementary polynomial Taylor bounds for `sin` and `cos`.
4. Exact residue representations on `C(0, r)` (`0 < r < 1`) by applying the partial-fraction
   identities at `z = π * t / (2k + 2)`, killing even terms, exact derivatives on `C(0, r)`,
   and the holomorphic remainder via `DiffContOnCl.circleIntegral_eq_zero`, leaving only the
   simple-pole contribution via `Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable`.
-/

namespace OMA.P_mo_418999

open Complex Real Finset Polynomial MeasureTheory

private lemma sin_sub_mul_sin_add (z₁ z₂ : ℂ) :
    Complex.sin (z₁ - z₂) * Complex.sin (z₁ + z₂) =
      Complex.sin z₁ ^ 2 - Complex.sin z₂ ^ 2 := by
  rw [Complex.sin_sub, Complex.sin_add]
  have h1 := Complex.sin_sq_add_cos_sq z₁
  have h2 := Complex.sin_sq_add_cos_sq z₂
  linear_combination (Complex.sin z₁ ^ 2 * h2 - Complex.sin z₂ ^ 2 * h1)

private lemma sin_nat_pi_div_pos {m n : ℕ} (hm : 1 ≤ m) (hn1 : 1 ≤ n) (hn2 : n ≤ m - 1) :
    0 < Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [div_lt_iff₀ hm_pos]
    have hnm : (n : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : n < m)
    nlinarith [Real.pi_pos]

private lemma unweighted_and_alt_reduction (k g : ℕ) :
    OMA.S_mo_418999.unweightedSum k g =
      OMA.S_mo_418999.cosecEvenSum (2 * k + 2) g - 1 ∧
    OMA.S_mo_418999.alternatingSum k g =
      2 * OMA.S_mo_418999.cosecEvenSum (k + 1) g -
        OMA.S_mo_418999.cosecEvenSum (2 * k + 2) g - (-1 : ℝ) ^ (k + 1) := by
  set m : ℕ := 2 * k + 2
  let f : ℕ → ℝ := fun n =>
    (Real.sin ((n : ℝ) * Real.pi / (m : ℝ))) ^ (-(2 * (g : ℤ)))
  have hsym : ∀ n ∈ Finset.Icc 1 k, f (m - n) = f n := by
    intro n hn
    have hnk : n ≤ k := (Finset.mem_Icc.1 hn).2
    have hmn : m - n ≤ m := Nat.sub_le m n
    have harg : ((m - n : ℕ) : ℝ) * Real.pi / (m : ℝ) =
        Real.pi - (n : ℝ) * Real.pi / (m : ℝ) := by
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub (by omega : n ≤ m)]
      field_simp [hm0]
    simp only [f, harg, Real.sin_pi_sub]
  have hmid : f (k + 1) = 1 := by
    have harg : ((k + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ) = Real.pi / 2 := by
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hm_eq : (m : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast [m]; ring
      rw [hm_eq]
      push_cast
      field_simp
    simp only [f, harg, Real.sin_pi_div_two, one_zpow]
  have hsplit : ∀ (w : ℕ → ℝ),
      ∑ n ∈ Finset.Icc 1 (2 * k + 1), w n =
        (∑ n ∈ Finset.Icc 1 k, w n) + w (k + 1) +
          ∑ n ∈ Finset.Icc (k + 2) (2 * k + 1), w n := by
    intro w
    have h1 : Finset.Icc 1 (2 * k + 1) =
        Finset.Icc 1 (k + 1) ∪ Finset.Icc (k + 2) (2 * k + 1) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hd1 : Disjoint (Finset.Icc 1 (k + 1)) (Finset.Icc (k + 2) (2 * k + 1)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2
      omega
    have h2 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [h1, Finset.sum_union hd1, h2, Finset.sum_insert hnot]
    ring
  have hupper : ∀ (w : ℕ → ℝ),
      ∑ n ∈ Finset.Icc (k + 2) (2 * k + 1), w n =
        ∑ n ∈ Finset.Icc 1 k, w (m - n) := by
    intro w
    refine Finset.sum_bij (fun n _ => m - n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_Icc] at ha hb
      omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      refine ⟨m - n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      congr 1
      omega
  have hm_cast : (m : ℝ) = 2 * (k : ℝ) + 2 := by push_cast [m]; rfl
  have hunw_eq : OMA.S_mo_418999.unweightedSum k g = ∑ n ∈ Finset.Icc 1 k, 2 * f n := by
    simp only [OMA.S_mo_418999.unweightedSum, f, hm_cast]
  have halt_eq : OMA.S_mo_418999.alternatingSum k g =
      ∑ n ∈ Finset.Icc 1 k, 2 * (-1 : ℝ) ^ n * f n := by
    simp only [OMA.S_mo_418999.alternatingSum, f, hm_cast]
  have hcosec : OMA.S_mo_418999.cosecEvenSum m g =
      1 + OMA.S_mo_418999.unweightedSum k g := by
    rw [hunw_eq]
    change ∑ n ∈ Finset.Icc 1 (m - 1), f n = 1 + ∑ n ∈ Finset.Icc 1 k, 2 * f n
    have hm1 : m - 1 = 2 * k + 1 := by omega
    rw [hm1, hsplit f, hupper f, hmid]
    have hsum_eq : ∑ n ∈ Finset.Icc 1 k, f (m - n) = ∑ n ∈ Finset.Icc 1 k, f n :=
      Finset.sum_congr rfl hsym
    rw [hsum_eq, ← Finset.mul_sum]
    have h2sum : ∑ n ∈ Finset.Icc 1 k, 2 * f n = 2 * ∑ n ∈ Finset.Icc 1 k, f n :=
      (Finset.mul_sum _ _ _).symm
    linarith
  have halt_left :
      ∑ n ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℝ) ^ n * f n =
        (-1 : ℝ) ^ (k + 1) + OMA.S_mo_418999.alternatingSum k g := by
    rw [halt_eq, hsplit (fun n => (-1 : ℝ) ^ n * f n), hupper (fun n => (-1 : ℝ) ^ n * f n), hmid,
      mul_one]
    have hsym_alt :
        ∑ n ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m - n) * f (m - n) =
          ∑ n ∈ Finset.Icc 1 k, (-1 : ℝ) ^ n * f n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnk : n ≤ k := (Finset.mem_Icc.1 hn).2
      have hpar : (-1 : ℝ) ^ (m - n) = (-1 : ℝ) ^ n := by
        have hm_eq : m - n + 2 * n = m + n := by omega
        have h1 : (-1 : ℝ) ^ (m - n) = (-1 : ℝ) ^ (m - n) * (-1 : ℝ) ^ (2 * n) := by
          simp [pow_mul]
        have h2 : (-1 : ℝ) ^ (m + n) = (-1 : ℝ) ^ n := by
          have : m + n = 2 * (k + 1) + n := by omega
          rw [this, pow_add, pow_mul]
          norm_num
        rw [h1, ← pow_add, hm_eq, h2]
      rw [hpar, hsym n hn]
    rw [hsym_alt]
    have h2 : ∑ n ∈ Finset.Icc 1 k, 2 * (-1 : ℝ) ^ n * f n =
        2 * ∑ n ∈ Finset.Icc 1 k, (-1 : ℝ) ^ n * f n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    linarith
  have halt_right :
      ∑ n ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℝ) ^ n * f n =
        2 * OMA.S_mo_418999.cosecEvenSum (k + 1) g -
          OMA.S_mo_418999.cosecEvenSum m g := by
    have hpt : ∀ n : ℕ,
        (-1 : ℝ) ^ n * f n = 2 * (if Even n then f n else 0) - f n := by
      intro n
      rcases Nat.even_or_odd n with he | ho
      · simp [he, he.neg_one_pow]
        ring
      · have hne : ¬ Even n := Nat.not_even_iff_odd.2 ho
        simp [hne, ho.neg_one_pow]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hm1 : m - 1 = 2 * k + 1 := by omega
    have hfull : ∑ n ∈ Finset.Icc 1 (2 * k + 1), f n = OMA.S_mo_418999.cosecEvenSum m g := by
      change ∑ n ∈ Finset.Icc 1 (2 * k + 1), f n = ∑ n ∈ Finset.Icc 1 (m - 1), f n
      rw [hm1]
    have heven :
        ∑ n ∈ Finset.Icc 1 (2 * k + 1), (if Even n then f n else 0) =
          OMA.S_mo_418999.cosecEvenSum (k + 1) g := by
      rw [← Finset.sum_filter]
      change ∑ n ∈ (Finset.Icc 1 (2 * k + 1)).filter Even, f n =
        ∑ j ∈ Finset.Icc 1 ((k + 1) - 1),
          (Real.sin ((j : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ))) ^ (-(2 * (g : ℤ)))
      rw [Nat.add_sub_cancel]
      refine Finset.sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        rcases hn with ⟨⟨h1, h2⟩, ⟨j, hj⟩⟩
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
        rcases ha.2 with ⟨ja, hja⟩
        rcases hb.2 with ⟨jb, hjb⟩
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨2 * j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ⟨j, by omega⟩⟩,
          by omega⟩
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        rcases hn.2 with ⟨j, hj⟩
        have hndiv : n = 2 * (n / 2) := by omega
        have harg : (n : ℝ) * Real.pi / (m : ℝ) = ((n / 2 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ) := by
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hm_eq : (m : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast [m]; ring
          have hn_eq : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hndiv
          rw [hn_eq, hm_eq]
          field_simp [hk1]
        simp only [f, harg]
    rw [hfull, heven]
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

private lemma partial_fraction_cosec (m : ℕ) (hm : 1 ≤ m) (z : ℂ)
    (hsz : Complex.sin z ≠ 0) (hsmz : Complex.sin ((m : ℂ) * z) ≠ 0)
    (hne : ∀ n ∈ Finset.Icc 1 (m - 1),
      Complex.sin z ^ 2 ≠ Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2) :
    ∑ n ∈ Finset.Icc 1 (m - 1),
      (Complex.sin z * Complex.cos z) /
        (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 - Complex.sin z ^ 2) =
      Complex.cos z / Complex.sin z -
        (m : ℂ) * (Complex.cos ((m : ℂ) * z) / Complex.sin ((m : ℂ) * z)) := by
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
  set w : ℂ := Complex.exp (2 * Complex.I * z)
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : 0 < m := by omega
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm_ne
  have hpoly : X ^ m - C (1 : ℂ) = ∏ n ∈ Finset.range m, (X - C (ζ ^ n)) := by
    rw [map_one, Polynomial.X_pow_sub_one_eq_prod hm_pos hζ]
    symm
    refine Finset.prod_bij (fun n _ => ζ ^ n) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n _
      rw [Polynomial.mem_nthRootsFinset hm_pos]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · intro a ha b hb hab
      exact hζ.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
    · intro ξ hξ
      have : NeZero m := ⟨hm_ne⟩
      obtain ⟨i, hi, rfl⟩ :=
        hζ.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hm_pos 1).1 hξ)
      exact ⟨i, Finset.mem_range.2 hi, rfl⟩
  have hderiv := congrArg Polynomial.derivative hpoly
  rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero,
    derivative_prod_finset] at hderiv
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one] at hderiv
  have heval := congrArg (Polynomial.eval w) hderiv
  simp only [eval_mul, eval_X_pow, eval_finsetSum, eval_prod, eval_sub, eval_X,
    eval_C] at heval
  have hw_ne0 : w ≠ 0 := Complex.exp_ne_zero _
  have hw1 : w - 1 ≠ 0 := by
    intro h0
    have hw_eq : w = 1 := sub_eq_zero.1 h0
    have hsin : 2 * Complex.I * Complex.sin z = Complex.exp (-Complex.I * z) * (w - 1) := by
      rw [Complex.sin]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have h1 : Complex.exp (-Complex.I * z) * w = Complex.exp (Complex.I * z) := by
        simp only [w, ← Complex.exp_add]
        congr 1
        ring
      have ha : Complex.exp (z * Complex.I) = Complex.exp (Complex.I * z) := by congr 1; ring
      have hb : Complex.exp (-z * Complex.I) = Complex.exp (-Complex.I * z) := by congr 1; ring
      rw [ha, hb, ← h1]
      linear_combination (Complex.exp (-Complex.I * z) - Complex.exp (-Complex.I * z) * w) * hI2
    rw [hw_eq, sub_self, mul_zero] at hsin
    apply hsz
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    exact (mul_eq_zero.1 hsin).resolve_left h2i
  have hwm1 : w ^ m - 1 ≠ 0 := by
    intro h0
    have hwm_eq : w ^ m = 1 := sub_eq_zero.1 h0
    have hwm_exp : w ^ m = Complex.exp (2 * Complex.I * ((m : ℂ) * z)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hsin : 2 * Complex.I * Complex.sin ((m : ℂ) * z) =
        Complex.exp (-Complex.I * ((m : ℂ) * z)) * (w ^ m - 1) := by
      rw [Complex.sin, hwm_exp]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have h1 : Complex.exp (-Complex.I * ((m : ℂ) * z)) *
          Complex.exp (2 * Complex.I * ((m : ℂ) * z)) =
          Complex.exp (Complex.I * ((m : ℂ) * z)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      have ha : Complex.exp ((m : ℂ) * z * Complex.I) =
          Complex.exp (Complex.I * ((m : ℂ) * z)) := by congr 1; ring
      have hb : Complex.exp (-((m : ℂ) * z) * Complex.I) =
          Complex.exp (-Complex.I * ((m : ℂ) * z)) := by congr 1; ring
      rw [ha, hb, ← h1]
      linear_combination
        (Complex.exp (-Complex.I * ((m : ℂ) * z)) -
          Complex.exp (-Complex.I * ((m : ℂ) * z)) * Complex.exp (2 * Complex.I * ((m : ℂ) * z))) *
          hI2
    rw [hwm_eq, sub_self, mul_zero] at hsin
    apply hsmz
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    exact (mul_eq_zero.1 hsin).resolve_left h2i
  have hw_prod : ∏ n ∈ Finset.range m, (w - ζ ^ n) = w ^ m - 1 := by
    have he := congrArg (Polynomial.eval w) hpoly
    simpa only [eval_sub, eval_X_pow, eval_C, eval_prod, eval_X] using he.symm
  have hroot_ne : ∀ n ∈ Finset.range m, w - ζ ^ n ≠ 0 := by
    intro n hn h0
    have hmul : w ^ m - 1 = 0 := by
      rw [← hw_prod]
      exact Finset.prod_eq_zero hn h0
    exact hwm1 hmul
  have hlogderiv : (m : ℂ) * w ^ m / (w ^ m - 1) =
      ∑ n ∈ Finset.range m, w / (w - ζ ^ n) := by
    have h1 : (m : ℂ) * w ^ (m - 1) / (w ^ m - 1) =
        ∑ n ∈ Finset.range m, (w - ζ ^ n)⁻¹ := by
      rw [heval, ← hw_prod]
      have hterm : ∀ n ∈ Finset.range m,
          (∏ j ∈ (Finset.range m).erase n, (w - ζ ^ j)) /
            ∏ j ∈ Finset.range m, (w - ζ ^ j) = (w - ζ ^ n)⁻¹ := by
        intro n hn
        rw [← Finset.mul_prod_erase (Finset.range m) (fun j => w - ζ ^ j) hn]
        have hnz : ∏ j ∈ (Finset.range m).erase n, (w - ζ ^ j) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun j hj => hroot_ne j (Finset.mem_of_mem_erase hj)
        field_simp [hnz, hroot_ne n hn]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl hterm
    have hwm_eq : w * w ^ (m - 1) = w ^ m := by
      rw [← pow_succ']
      congr 1
      omega
    calc
      (m : ℂ) * w ^ m / (w ^ m - 1)
      _ = w * ((m : ℂ) * w ^ (m - 1) / (w ^ m - 1)) := by
            rw [← hwm_eq]
            ring
      _ = w * ∑ n ∈ Finset.range m, (w - ζ ^ n)⁻¹ := by rw [h1]
      _ = ∑ n ∈ Finset.range m, w / (w - ζ ^ n) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
  have hsplit_sum : ∑ n ∈ Finset.range m, (w / (w - ζ ^ n) - 1 / 2) =
      (w / (w - 1) - 1 / 2) +
        ∑ n ∈ Finset.Icc 1 (m - 1), (w / (w - ζ ^ n) - 1 / 2) := by
    have hr : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not : 0 ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hr, Finset.sum_insert h0_not, pow_zero]
  have hcot : ∀ u : ℂ, Complex.sin u ≠ 0 →
      Complex.exp (2 * Complex.I * u) / (Complex.exp (2 * Complex.I * u) - 1) - 1 / 2 =
        Complex.cos u / (2 * Complex.I * Complex.sin u) := by
    intro u hsu
    set eu := Complex.exp (2 * Complex.I * u)
    have hsin_eq : 2 * Complex.I * Complex.sin u = Complex.exp (-Complex.I * u) * (eu - 1) := by
      rw [Complex.sin]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have h1 : Complex.exp (-Complex.I * u) * eu = Complex.exp (Complex.I * u) := by
        simp only [eu, ← Complex.exp_add]
        congr 1
        ring
      have ha : Complex.exp (u * Complex.I) = Complex.exp (Complex.I * u) := by congr 1; ring
      have hb : Complex.exp (-u * Complex.I) = Complex.exp (-Complex.I * u) := by congr 1; ring
      rw [ha, hb, ← h1]
      linear_combination (Complex.exp (-Complex.I * u) - Complex.exp (-Complex.I * u) * eu) * hI2
    have hcos_eq : 2 * Complex.cos u = Complex.exp (-Complex.I * u) * (eu + 1) := by
      rw [Complex.cos]
      have h1 : Complex.exp (-Complex.I * u) * eu = Complex.exp (Complex.I * u) := by
        rw [← Complex.exp_add]
        ring_nf
      calc
        2 * ((Complex.exp (u * Complex.I) + Complex.exp (-u * Complex.I)) / 2)
        _ = Complex.exp (Complex.I * u) + Complex.exp (-Complex.I * u) := by ring_nf
        _ = Complex.exp (-Complex.I * u) * (eu + 1) := by
              rw [mul_add, mul_one, h1]
    have heu1 : eu - 1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsin_eq
      have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      exact hsu ((mul_eq_zero.1 hsin_eq).resolve_left h2i)
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    have hexp_ne : Complex.exp (-Complex.I * u) ≠ 0 := Complex.exp_ne_zero _
    calc
      eu / (eu - 1) - 1 / 2 = (eu + 1) / (2 * (eu - 1)) := by field_simp [heu1]; ring
      _ = (Complex.exp (-Complex.I * u) * (eu + 1)) /
            (2 * (Complex.exp (-Complex.I * u) * (eu - 1))) := by
            field_simp [hexp_ne, heu1]
      _ = (2 * Complex.cos u) / (2 * (2 * Complex.I * Complex.sin u)) := by
            rw [← hcos_eq, ← hsin_eq]
      _ = Complex.cos u / (2 * Complex.I * Complex.sin u) := by
            field_simp [h2i, hsu]
  have hpair : ∑ n ∈ Finset.Icc 1 (m - 1), (w / (w - ζ ^ n) - 1 / 2) =
      ∑ n ∈ Finset.Icc 1 (m - 1),
        (Complex.I / 2) * ((Complex.sin z * Complex.cos z) /
          (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 - Complex.sin z ^ 2)) := by
    have hrev : ∑ n ∈ Finset.Icc 1 (m - 1), (w / (w - ζ ^ n) - 1 / 2) =
        ∑ n ∈ Finset.Icc 1 (m - 1), (w / (w - ζ ^ (m - n)) - 1 / 2) := by
      refine Finset.sum_bij (fun n _ => m - n) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        exact ⟨m - n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        rw [show m - (m - n) = n by omega]
    have hdouble :
        2 * ∑ n ∈ Finset.Icc 1 (m - 1), (w / (w - ζ ^ n) - 1 / 2) =
          ∑ n ∈ Finset.Icc 1 (m - 1),
            ((w / (w - ζ ^ n) - 1 / 2) + (w / (w - ζ ^ (m - n)) - 1 / 2)) := by
      rw [Finset.sum_add_distrib, ← hrev]
      ring
    suffices hterm : ∀ n ∈ Finset.Icc 1 (m - 1),
        (w / (w - ζ ^ n) - 1 / 2) + (w / (w - ζ ^ (m - n)) - 1 / 2) =
          Complex.I * ((Complex.sin z * Complex.cos z) /
            (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 - Complex.sin z ^ 2)) by
      rw [Finset.sum_congr rfl hterm] at hdouble
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      calc
        ∑ n ∈ Finset.Icc 1 (m - 1), (w / (w - ζ ^ n) - 1 / 2)
        _ = (1 / 2) * (2 * ∑ n ∈ Finset.Icc 1 (m - 1), (w / (w - ζ ^ n) - 1 / 2)) := by ring
        _ = (1 / 2) * ∑ n ∈ Finset.Icc 1 (m - 1),
              Complex.I * ((Complex.sin z * Complex.cos z) /
                (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 - Complex.sin z ^ 2)) := by
              rw [hdouble]
        _ = ∑ n ∈ Finset.Icc 1 (m - 1),
              (Complex.I / 2) * ((Complex.sin z * Complex.cos z) /
                (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 - Complex.sin z ^ 2)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => by ring
    intro n hn
    have hn_mem : n ∈ Finset.range m := by
      simp only [Finset.mem_Icc] at hn
      exact Finset.mem_range.2 (by omega)
    have hmn_mem : m - n ∈ Finset.range m := by
      simp only [Finset.mem_Icc] at hn
      exact Finset.mem_range.2 (by omega)
    have hne1 : w - ζ ^ n ≠ 0 := hroot_ne n hn_mem
    have hne2 : w - ζ ^ (m - n) ≠ 0 := hroot_ne (m - n) hmn_mem
    have hprod_ζ : ζ ^ n * ζ ^ (m - n) = 1 := by
      rw [← pow_add, show n + (m - n) = m by
        simp only [Finset.mem_Icc] at hn; omega]
      exact hζ.pow_eq_one
    set α : ℂ := (n : ℂ) * (Real.pi : ℂ) / (m : ℂ)
    have hζn_exp : ζ ^ n = Complex.exp (2 * Complex.I * α) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [α]
      ring
    have hζmn_exp : ζ ^ (m - n) = Complex.exp (-2 * Complex.I * α) := by
      have h1 : Complex.exp (2 * Complex.I * α) * Complex.exp (-2 * Complex.I * α) = 1 := by
        rw [← Complex.exp_add]
        simp
      have h2 := hprod_ζ
      rw [hζn_exp] at h2
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h2.trans h1.symm)
    have hden_eq : (w - ζ ^ n) * (w - ζ ^ (m - n)) =
        4 * w * (Complex.sin α ^ 2 - Complex.sin z ^ 2) := by
      have hcos2z : w + Complex.exp (-2 * Complex.I * z) = 2 * (1 - 2 * Complex.sin z ^ 2) := by
        have hc := Complex.cos_two_mul z
        have hcc : 2 * Complex.cos (2 * z) = w + Complex.exp (-2 * Complex.I * z) := by
          rw [Complex.cos]
          have ha : (2 * z) * Complex.I = 2 * Complex.I * z := by ring
          have hb : -(2 * z) * Complex.I = -2 * Complex.I * z := by ring
          rw [ha, hb]
          ring
        rw [← hcc, hc]
        have hsq := Complex.sin_sq_add_cos_sq z
        linear_combination 4 * hsq
      have hcos2α : ζ ^ n + ζ ^ (m - n) = 2 * (1 - 2 * Complex.sin α ^ 2) := by
        have hc := Complex.cos_two_mul α
        have hcc : 2 * Complex.cos (2 * α) = ζ ^ n + ζ ^ (m - n) := by
          rw [hζn_exp, hζmn_exp, Complex.cos]
          have ha : (2 * α) * Complex.I = 2 * Complex.I * α := by ring
          have hb : -(2 * α) * Complex.I = -2 * Complex.I * α := by ring
          rw [ha, hb]
          ring
        rw [← hcc, hc]
        have hsq := Complex.sin_sq_add_cos_sq α
        linear_combination 4 * hsq
      have hwwinv : w * Complex.exp (-2 * Complex.I * z) = 1 := by
        rw [← Complex.exp_add]
        simp
      calc
        (w - ζ ^ n) * (w - ζ ^ (m - n))
        _ = w ^ 2 - (ζ ^ n + ζ ^ (m - n)) * w + ζ ^ n * ζ ^ (m - n) := by ring
        _ = w * (w + Complex.exp (-2 * Complex.I * z) - (ζ ^ n + ζ ^ (m - n))) := by
              rw [show w * (w + Complex.exp (-2 * Complex.I * z) - (ζ ^ n + ζ ^ (m - n))) =
                w ^ 2 - (ζ ^ n + ζ ^ (m - n)) * w + w * Complex.exp (-2 * Complex.I * z) by ring,
                hprod_ζ, hwwinv]
        _ = w * (2 * (1 - 2 * Complex.sin z ^ 2) - 2 * (1 - 2 * Complex.sin α ^ 2)) := by
              rw [hcos2z, hcos2α]
        _ = 4 * w * (Complex.sin α ^ 2 - Complex.sin z ^ 2) := by ring
    have hnum_eq : w ^ 2 - 1 = 4 * Complex.I * w * (Complex.sin z * Complex.cos z) := by
      have hs2 : 2 * Complex.I * Complex.sin (2 * z) = w - Complex.exp (-2 * Complex.I * z) := by
        rw [Complex.sin]
        have ha : Complex.exp ((2 * z) * Complex.I) = w := by simp only [w]; congr 1; ring
        have hb : (-(2 * z)) * Complex.I = -2 * Complex.I * z := by ring
        rw [ha, hb]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (Complex.exp (-2 * Complex.I * z) - w) * hI2
      have hwwinv : w * Complex.exp (-2 * Complex.I * z) = 1 := by
        rw [← Complex.exp_add]
        simp
      have hs2' : Complex.sin (2 * z) = 2 * Complex.sin z * Complex.cos z := Complex.sin_two_mul z
      calc
        w ^ 2 - 1 = w * (w - Complex.exp (-2 * Complex.I * z)) := by
              rw [mul_sub, ← sq, hwwinv]
        _ = w * (2 * Complex.I * Complex.sin (2 * z)) := by rw [← hs2]
        _ = 4 * Complex.I * w * (Complex.sin z * Complex.cos z) := by rw [hs2']; ring
    have hden_ne : Complex.sin α ^ 2 - Complex.sin z ^ 2 ≠ 0 :=
      sub_ne_zero.2 (hne n hn).symm
    calc
      (w / (w - ζ ^ n) - 1 / 2) + (w / (w - ζ ^ (m - n)) - 1 / 2)
      _ = (w ^ 2 - 1) / ((w - ζ ^ n) * (w - ζ ^ (m - n))) := by
            have h1 : w / (w - ζ ^ n) - 1 / 2 = (w + ζ ^ n) / (2 * (w - ζ ^ n)) := by
              field_simp [hne1]; ring
            have h2 : w / (w - ζ ^ (m - n)) - 1 / 2 =
                (w + ζ ^ (m - n)) / (2 * (w - ζ ^ (m - n))) := by
              field_simp [hne2]; ring
            rw [h1, h2]
            field_simp [hne1, hne2]
            calc
              (w + ζ ^ n) * (w - ζ ^ (m - n)) + (w - ζ ^ n) * (w + ζ ^ (m - n))
              _ = 2 * (w ^ 2 - ζ ^ n * ζ ^ (m - n)) := by ring
              _ = 2 * (w ^ 2 - 1) := by rw [hprod_ζ]
      _ = (4 * Complex.I * w * (Complex.sin z * Complex.cos z)) /
            (4 * w * (Complex.sin α ^ 2 - Complex.sin z ^ 2)) := by
            rw [hnum_eq, hden_eq]
      _ = Complex.I * ((Complex.sin z * Complex.cos z) /
            (Complex.sin α ^ 2 - Complex.sin z ^ 2)) := by
            field_simp [hw_ne0, hden_ne]
  have hmain_eq : ∑ n ∈ Finset.range m, (w / (w - ζ ^ n) - 1 / 2) =
      (m : ℂ) * (w ^ m / (w ^ m - 1) - 1 / 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hlogderiv]
    ring
  rw [hsplit_sum, hpair] at hmain_eq
  have hcot_z := hcot z hsz
  have hcot_mz := hcot ((m : ℂ) * z) hsmz
  have hwm_exp : w ^ m = Complex.exp (2 * Complex.I * ((m : ℂ) * z)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hwm_exp] at hmain_eq
  rw [hcot_z, hcot_mz] at hmain_eq
  have hsum_I : (Complex.I / 2) * ∑ n ∈ Finset.Icc 1 (m - 1),
      (Complex.sin z * Complex.cos z) /
        (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 - Complex.sin z ^ 2) =
      (Complex.I / 2) * (Complex.cos z / Complex.sin z -
        (m : ℂ) * (Complex.cos ((m : ℂ) * z) / Complex.sin ((m : ℂ) * z))) := by
    have hL : (Complex.I / 2) * ∑ n ∈ Finset.Icc 1 (m - 1),
        (Complex.sin z * Complex.cos z) /
          (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 - Complex.sin z ^ 2) =
        ∑ n ∈ Finset.Icc 1 (m - 1), (Complex.I / 2) *
          ((Complex.sin z * Complex.cos z) /
            (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 - Complex.sin z ^ 2)) :=
      Finset.mul_sum _ _ _
    rw [hL]
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    have hinv : (2 * Complex.I)⁻¹ = -(Complex.I / 2) := by
      field_simp [h2i]
      ring_nf
      simp [Complex.I_sq]
    have hsub := congrArg (· - Complex.cos z / (2 * Complex.I * Complex.sin z)) hmain_eq
    simp only [add_sub_cancel_left] at hsub
    rw [hsub]
    have h1 : Complex.cos z / (2 * Complex.I * Complex.sin z) =
        -(Complex.I / 2) * (Complex.cos z / Complex.sin z) := by
      rw [← hinv]
      ring
    have h2 : Complex.cos ((m : ℂ) * z) / (2 * Complex.I * Complex.sin ((m : ℂ) * z)) =
        -(Complex.I / 2) * (Complex.cos ((m : ℂ) * z) / Complex.sin ((m : ℂ) * z)) := by
      rw [← hinv]
      ring
    rw [h1, h2]
    ring
  have hI2 : (Complex.I / 2 : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  exact mul_left_cancel₀ hI2 hsum_I

private lemma partial_fraction_alt (k : ℕ) (z : ℂ)
    (hsz : Complex.sin z ≠ 0) (hsmz : Complex.sin ((2 * (k : ℂ) + 2) * z) ≠ 0)
    (hne : ∀ n ∈ Finset.Icc 1 (2 * k + 1),
      Complex.sin z ^ 2 ≠
        Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (2 * (k : ℂ) + 2)) ^ 2) :
    ∑ n ∈ Finset.Icc 1 (2 * k + 1),
      (-1 : ℂ) ^ n * (Complex.sin z * Complex.cos z) /
        (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (2 * (k : ℂ) + 2)) ^ 2 -
          Complex.sin z ^ 2) =
      Complex.cos z / Complex.sin z -
        (2 * (k : ℂ) + 2) / Complex.sin ((2 * (k : ℂ) + 2) * z) := by
  set m : ℕ := 2 * k + 2
  set u : ℂ := ((k + 1 : ℕ) : ℂ) * z
  have h2u : (2 : ℂ) * u = (2 * (k : ℂ) + 2) * z := by
    simp only [u]
    push_cast
    ring
  have hsu : Complex.sin u ≠ 0 := by
    intro h0
    apply hsmz
    rw [← h2u, Complex.sin_two_mul, h0, mul_zero, zero_mul]
  let term : ℕ → ℂ := fun n =>
    (Complex.sin z * Complex.cos z) /
      (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 - Complex.sin z ^ 2)
  have hfull : ∑ n ∈ Finset.Icc 1 (2 * k + 1), term n =
      Complex.cos z / Complex.sin z -
        (2 * (k : ℂ) + 2) *
          (Complex.cos ((2 * (k : ℂ) + 2) * z) / Complex.sin ((2 * (k : ℂ) + 2) * z)) := by
    have hm1 : m - 1 = 2 * k + 1 := by omega
    have hpf := partial_fraction_cosec m (by omega) z hsz (by push_cast [m]; exact hsmz)
      (by intro n hn; rw [hm1] at hn; push_cast [m]; exact hne n hn)
    rw [hm1] at hpf
    simp only [term]
    push_cast [m] at hpf ⊢
    exact hpf
  have heven : ∑ j ∈ Finset.Icc 1 k, term (2 * j) =
      Complex.cos z / Complex.sin z -
        ((k + 1 : ℕ) : ℂ) * (Complex.cos u / Complex.sin u) := by
    have hk1_1 : (k + 1) - 1 = k := by omega
    have hne_sub : ∀ j ∈ Finset.Icc 1 k,
        Complex.sin z ^ 2 ≠
          Complex.sin ((j : ℂ) * (Real.pi : ℂ) / ((k + 1 : ℕ) : ℂ)) ^ 2 := by
      intro j hj
      have hj_mem : 2 * j ∈ Finset.Icc 1 (2 * k + 1) := by
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      have harg : (2 * j : ℂ) * (Real.pi : ℂ) / (2 * (k : ℂ) + 2) =
          (j : ℂ) * (Real.pi : ℂ) / ((k + 1 : ℕ) : ℂ) := by
        have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        push_cast
        field_simp [hk0]
      have h0 := hne (2 * j) hj_mem
      push_cast at h0
      rw [harg] at h0
      exact h0
    have hpf := partial_fraction_cosec (k + 1) (by omega) z hsz hsu
      (by intro j hj; rw [hk1_1] at hj; exact hne_sub j hj)
    rw [hk1_1] at hpf
    convert hpf using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [term]
    have harg : ((2 * j : ℕ) : ℂ) * (Real.pi : ℂ) / (m : ℂ) =
        (j : ℂ) * (Real.pi : ℂ) / ((k + 1 : ℕ) : ℂ) := by
      have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast [m]
      field_simp [hk0]
    rw [harg]
  have hsplit_alt :
      ∑ n ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℂ) ^ n * term n =
        2 * (∑ j ∈ Finset.Icc 1 k, term (2 * j)) -
          ∑ n ∈ Finset.Icc 1 (2 * k + 1), term n := by
    have hpt : ∀ n : ℕ, (-1 : ℝ) ^ n = (-1 : ℂ) ^ n := fun n => by push_cast; rfl
    have h2 : ∑ n ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℂ) ^ n * term n =
        2 * ∑ n ∈ (Finset.Icc 1 (2 * k + 1)).filter Even, term n -
          ∑ n ∈ Finset.Icc 1 (2 * k + 1), term n := by
      have hpt2 : ∀ n : ℕ, (-1 : ℂ) ^ n * term n =
          2 * (if Even n then term n else 0) - term n := by
        intro n
        rcases Nat.even_or_odd n with he | ho
        · simp [he, he.neg_one_pow]
          ring
        · have hne' : ¬ Even n := Nat.not_even_iff_odd.2 ho
          simp [hne', ho.neg_one_pow]
      simp_rw [hpt2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_filter]
    rw [h2]
    congr 2
    symm
    refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨j, by omega⟩⟩
    · intro a _ b _ hab
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨j, hj⟩
      exact ⟨j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      rfl
  have hsum_eq :
      ∑ n ∈ Finset.Icc 1 (2 * k + 1),
        (-1 : ℂ) ^ n * (Complex.sin z * Complex.cos z) /
          (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (2 * (k : ℂ) + 2)) ^ 2 -
            Complex.sin z ^ 2) =
        ∑ n ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℂ) ^ n * term n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [term]
    push_cast [m]
    ring
  rw [hsum_eq, hsplit_alt, heven, hfull, ← h2u]
  have hcot_diff : Complex.cos u / Complex.sin u -
      Complex.cos (2 * u) / Complex.sin (2 * u) = 1 / Complex.sin (2 * u) := by
    have hsm : Complex.sin (2 * u) ≠ 0 := by rw [h2u]; exact hsmz
    rw [Complex.cos_two_mul, Complex.sin_two_mul] at *
    field_simp [hsu, hsm]
    congr 1
    ring
  have hk_cast : (2 * (k : ℂ) + 2) = 2 * ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  calc
    2 * (Complex.cos z / Complex.sin z -
        ((k + 1 : ℕ) : ℂ) * (Complex.cos u / Complex.sin u)) -
      (Complex.cos z / Complex.sin z -
        (2 * (k : ℂ) + 2) * (Complex.cos (2 * u) / Complex.sin (2 * u)))
    _ = Complex.cos z / Complex.sin z -
          (2 * (k : ℂ) + 2) *
            (Complex.cos u / Complex.sin u - Complex.cos (2 * u) / Complex.sin (2 * u)) := by
          rw [hk_cast]
          ring
    _ = Complex.cos z / Complex.sin z - (2 * (k : ℂ) + 2) / Complex.sin (2 * u) := by
          rw [hcot_diff]
          ring

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hnn : ∀ t ≥ 0, 0 ≤ f' t) :
    ∀ t ≥ 0, 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hnn t (interior_subset ht))
  intro t ht
  have hle := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  linarith

private lemma sin_cos_taylor_bounds :
    ∀ t ≥ 0,
      |Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120)| ≤ t ^ 7 / 5040 ∧
      |Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)| ≤ t ^ 6 / 720 := by
  have h1 : ∀ t ≥ 0, 0 ≤ t - Real.sin t := by
    refine nonneg_of_deriv_nonneg (f' := fun t => 1 - Real.cos t)
      (by simp) (fun t _ => ?_) (fun t _ => ?_)
    · exact (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    · linarith [Real.cos_le_one t]
  have h2 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := by
    refine nonneg_of_deriv_nonneg (f' := fun t => t - Real.sin t)
      (by simp) (fun t _ => ?_) (fun t ht => ?_)
    · have hc := Real.hasDerivAt_cos t
      have hp : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2) (-t) t :=
        ((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
      exact (hc.sub hp).congr_deriv (by ring)
    · linarith [h1 t ht]
  have h3 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6) := by
    refine nonneg_of_deriv_nonneg (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
      (by simp) (fun t _ => ?_) (fun t ht => ?_)
    · have hs := Real.hasDerivAt_sin t
      have hp : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - t ^ 2 / 2) t :=
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring)
      exact hs.sub hp
    · exact h2 t ht
  have h4 : ∀ t ≥ 0, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
    refine nonneg_of_deriv_nonneg (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
      (by simp) (fun t _ => ?_) (fun t ht => ?_)
    · have hc := Real.hasDerivAt_cos t
      have hp : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24) (-t + t ^ 3 / 6) t :=
        (((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by ring)
      exact (hp.sub hc).congr_deriv (by ring)
    · linarith [h3 t ht]
  have h5 : ∀ t ≥ 0, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
    refine nonneg_of_deriv_nonneg (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (by simp) (fun t _ => ?_) (fun t ht => ?_)
    · have hs := Real.hasDerivAt_sin t
      have hp : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
        (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by ring)
      exact hp.sub hs
    · exact h4 t ht
  have h6 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
    refine nonneg_of_deriv_nonneg (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (by simp) (fun t _ => ?_) (fun t ht => ?_)
    · have hc := Real.hasDerivAt_cos t
      have hp : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
          (-(t - t ^ 3 / 6 + t ^ 5 / 120)) t :=
        ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 6 t).div_const 720)).congr_deriv (by ring)
      exact (hc.sub hp).congr_deriv (by ring)
    · linarith [h5 t ht]
  have h7 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by
    refine nonneg_of_deriv_nonneg
      (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (by simp) (fun t _ => ?_) (fun t ht => ?_)
    · have hs := Real.hasDerivAt_sin t
      have hp : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t :=
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub
          ((hasDerivAt_pow 7 t).div_const 5040)).congr_deriv (by ring)
      exact hs.sub hp
    · exact h6 t ht
  intro t ht
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [h7 t ht]
  · linarith [h5 t ht, pow_nonneg ht 7]
  · linarith [h6 t ht]
  · linarith [h4 t ht, pow_nonneg ht 6]

private lemma cosec_g1_g2 (m : ℕ) (hm : 1 ≤ m) :
    OMA.S_mo_418999.cosecEvenSum m 1 = ((m : ℝ) ^ 2 - 1) / 3 ∧
    OMA.S_mo_418999.cosecEvenSum m 2 = ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 + 11) / 45 := by
  by_cases hm1 : m = 1
  · subst hm1
    simp [OMA.S_mo_418999.cosecEvenSum]
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let S : ℝ → ℝ := fun x =>
    ∑ n ∈ Finset.Icc 1 (m - 1),
      (Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2 - Real.sin x ^ 2)⁻¹
  let N : ℝ → ℝ := fun x =>
    Real.sin ((m : ℝ) * x) * Real.cos x - (m : ℝ) * Real.sin x * Real.cos ((m : ℝ) * x)
  let D : ℝ → ℝ := fun x =>
    Real.sin x ^ 2 * Real.cos x * Real.sin ((m : ℝ) * x)
  have hS_eq : ∀ x : ℝ, 0 < x → x < Real.pi / (2 * (m : ℝ)) → S x = N x / D x := by
    intro x hx0 hx_lt
    have hmx_pos : 0 < (m : ℝ) * x := mul_pos hm_pos hx0
    have hmx_lt : (m : ℝ) * x < Real.pi / 2 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))] at hx_lt
      linarith
    have hx_lt_pi2 : x < Real.pi / 2 := by
      have : x ≤ (m : ℝ) * x := le_mul_of_one_le_left hx0.le (by exact_mod_cast hm)
      linarith
    have hsx_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
    have hcx_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx_lt_pi2⟩
    have hsmx_pos : 0 < Real.sin ((m : ℝ) * x) :=
      Real.sin_pos_of_pos_of_lt_pi hmx_pos (by linarith [Real.pi_pos])
    have hne : ∀ n ∈ Finset.Icc 1 (m - 1),
        Complex.sin (x : ℂ) ^ 2 ≠
          Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 := by
      intro n hn heq
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hn2 : n ≤ m - 1 := (Finset.mem_Icc.1 hn).2
      have hre := congrArg Complex.re heq
      simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        ← Complex.ofReal_sin, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      have hsin_n_pos : 0 < Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) :=
        sin_nat_pi_div_pos hm hn1 hn2
      have hsin_lt : Real.sin x < Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) := by
        by_cases hhalf : (n : ℝ) * Real.pi / (m : ℝ) ≤ Real.pi / 2
        · apply Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf
          have h1 : Real.pi / (2 * (m : ℝ)) < Real.pi / (m : ℝ) := by
            apply div_lt_div_of_pos_left Real.pi_pos hm_pos
            linarith
          have h2 : Real.pi / (m : ℝ) ≤ (n : ℝ) * Real.pi / (m : ℝ) := by
            apply div_le_div_of_nonneg_right _ hm_pos.le
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            nlinarith [Real.pi_pos]
          linarith
        · push Not at hhalf
          rw [← Real.sin_pi_sub ((n : ℝ) * Real.pi / (m : ℝ))]
          have harg : Real.pi - (n : ℝ) * Real.pi / (m : ℝ) =
              ((m - n : ℕ) : ℝ) * Real.pi / (m : ℝ) := by
            rw [Nat.cast_sub (by omega : n ≤ m)]
            field_simp [hm_pos.ne']
          rw [harg]
          apply Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
          · rw [← harg]; linarith
          · have h1 : Real.pi / (2 * (m : ℝ)) < Real.pi / (m : ℝ) := by
              apply div_lt_div_of_pos_left Real.pi_pos hm_pos; linarith
            have h2 : Real.pi / (m : ℝ) ≤ ((m - n : ℕ) : ℝ) * Real.pi / (m : ℝ) := by
              apply div_le_div_of_nonneg_right _ hm_pos.le
              have : (1 : ℝ) ≤ ((m - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - n)
              nlinarith [Real.pi_pos]
            linarith
      nlinarith
    have hszC : Complex.sin (x : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.2 hsx_pos.ne'
    have hsmzC : Complex.sin ((m : ℂ) * (x : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.2 hsmx_pos.ne'
    have hpf := partial_fraction_cosec m hm (x : ℂ) hszC hsmzC hne
    have hre := congrArg Complex.re hpf
    simp only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.ofReal_re] at hre
    have hsc : Real.sin x * Real.cos x ≠ 0 := mul_ne_zero hsx_pos.ne' hcx_pos.ne'
    have hS_mul : Real.sin x * Real.cos x * S x =
        ∑ n ∈ Finset.Icc 1 (m - 1),
          (Real.sin x * Real.cos x) /
            (Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2 - Real.sin x ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [← hS_mul] at hre
    have hD_ne : D x ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsx_pos.ne') hcx_pos.ne')
      hsmx_pos.ne'
    have hR_mul : Real.sin x * Real.cos x * (N x / D x) =
        Real.cos x / Real.sin x - (m : ℝ) * (Real.cos ((m : ℝ) * x) / Real.sin ((m : ℝ) * x)) := by
      simp only [N, D]
      field_simp [hsx_pos.ne', hcx_pos.ne', hsmx_pos.ne']
    exact mul_left_cancel₀ hsc (hre.trans hR_mul.symm)
  have hS_lim : Filter.Tendsto S (nhdsWithin 0 (Set.Ioi 0))
      (nhds (OMA.S_mo_418999.cosecEvenSum m 1)) := by
    simp only [S, OMA.S_mo_418999.cosecEvenSum]
    refine tendsto_finsetSum _ fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hn2 : n ≤ m - 1 := (Finset.mem_Icc.1 hn).2
    have hsin_pos : 0 < Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) :=
      sin_nat_pi_div_pos hm hn1 hn2
    have hsin0 : Filter.Tendsto (fun x : ℝ => Real.sin x ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((Real.continuous_sin.tendsto 0).pow 2).mono_left nhdsWithin_le_nhds
    have hlim : Filter.Tendsto (fun x : ℝ => Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2 - Real.sin x ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2 - 0)) :=
      tendsto_const_nhds.sub hsin0
    have hlim' := hlim.inv₀ (by rw [sub_zero]; positivity)
    convert hlim' using 2
    simp only [sub_zero]
    rw [show -(2 * ((1 : ℕ) : ℤ)) = (-2 : ℤ) by ring]
    rw [zpow_neg, zpow_ofNat]
  have hsin_div : Filter.Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
    have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have h0 := hd.tendsto_slope_zero_right
    simpa [inv_mul_eq_div] using h0
  have hD_lim : Filter.Tendsto (fun x : ℝ => D x / ((m : ℝ) * x ^ 3))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hsin_m : Filter.Tendsto (fun x : ℝ => Real.sin ((m : ℝ) * x) / ((m : ℝ) * x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      refine hsin_div.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun x : ℝ => (m : ℝ) * x) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Set.mem_Ioi.2 (mul_pos hm_pos hx)
    have hcos_0 : Filter.Tendsto Real.cos (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
    have heq : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun x => D x / ((m : ℝ) * x ^ 3))
        (fun x => (Real.sin x / x) ^ 2 * Real.cos x * (Real.sin ((m : ℝ) * x) / ((m : ℝ) * x))) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := ne_of_gt hx
      simp only [D]
      field_simp [hx0, hm_pos.ne']
    rw [Filter.tendsto_congr' heq]
    simpa using ((hsin_div.pow 2).mul hcos_0).mul hsin_m
  have htaylor_err :
      ∀ (f a b : ℝ → ℝ),
        (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x - a x| ≤ C * x ^ 6) →
        Filter.Tendsto (fun x : ℝ => (f x - a x) / x ^ 5) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro f a _ ⟨C, hC0, hbound⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (div_pos hε (by positivity)), fun x hxI hx0 => ?_⟩
    have hx_pos : 0 < x := Set.mem_Ioi.1 hxI
    have hx_lt1 : x < 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx0
      exact lt_of_lt_of_le hx0 (min_le_left _ _)
    have hx_lt2 : x < ε / (C + 1) := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx0
      exact lt_of_lt_of_le hx0 (min_le_right _ _)
    have hb := hbound x ⟨hx_pos, hx_lt1⟩
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hx_pos 5)]
    have hdiv : |f x - a x| / x ^ 5 ≤ C * x := by
      rw [div_le_iff₀ (pow_pos hx_pos 5)]
      calc
        |f x - a x| ≤ C * x ^ 6 := hb
        _ = (C * x) * x ^ 5 := by ring
    have hCx : C * x < ε := by
      calc
        C * x ≤ (C + 1) * x := by nlinarith
        _ < (C + 1) * (ε / (C + 1)) := by
              exact mul_lt_mul_of_pos_left hx_lt2 (by positivity)
        _ = ε := by field_simp
    exact lt_of_le_of_lt hdiv hCx
  let sx : ℝ → ℝ := fun x => x - x ^ 3 / 6 + x ^ 5 / 120
  let cx : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24
  let smx : ℝ → ℝ := fun x =>
    (m : ℝ) * x - ((m : ℝ) * x) ^ 3 / 6 + ((m : ℝ) * x) ^ 5 / 120
  let cmx : ℝ → ℝ := fun x =>
    1 - ((m : ℝ) * x) ^ 2 / 2 + ((m : ℝ) * x) ^ 4 / 24
  let N0 : ℝ → ℝ := fun x => smx x * cx x - (m : ℝ) * sx x * cmx x
  let D0 : ℝ → ℝ := fun x => sx x ^ 2 * cx x * smx x
  have h_sx5 : Filter.Tendsto (fun x : ℝ => (Real.sin x - sx x) / x ^ 5)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine htaylor_err Real.sin sx (fun _ => 0) ⟨1 / 5040, by norm_num, fun x hx => ?_⟩
    have hb := (sin_cos_taylor_bounds x hx.1.le).1
    have hx76 : x ^ 7 ≤ x ^ 6 := by
      have : x ^ 6 * x ≤ x ^ 6 * 1 := mul_le_mul_of_nonneg_left hx.2.le (pow_nonneg hx.1.le 6)
      simpa [← pow_succ] using this
    linarith
  have h_cx5 : Filter.Tendsto (fun x : ℝ => (Real.cos x - cx x) / x ^ 5)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine htaylor_err Real.cos cx (fun _ => 0) ⟨1 / 720, by norm_num, fun x hx => ?_⟩
    have hb := (sin_cos_taylor_bounds x hx.1.le).2
    linarith
  have h_smx5 : Filter.Tendsto (fun x : ℝ => (Real.sin ((m : ℝ) * x) - smx x) / x ^ 5)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine htaylor_err (fun x => Real.sin ((m : ℝ) * x)) smx (fun _ => 0)
      ⟨(m : ℝ) ^ 7 / 5040, by positivity, fun x hx => ?_⟩
    have hb := (sin_cos_taylor_bounds ((m : ℝ) * x) (mul_nonneg hm_pos.le hx.1.le)).1
    have hx76 : x ^ 7 ≤ x ^ 6 := by
      have : x ^ 6 * x ≤ x ^ 6 * 1 := mul_le_mul_of_nonneg_left hx.2.le (pow_nonneg hx.1.le 6)
      simpa [← pow_succ] using this
    have hpow : ((m : ℝ) * x) ^ 7 / 5040 = (m : ℝ) ^ 7 / 5040 * x ^ 7 := by ring
    rw [hpow] at hb
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ 7 / 5040 by positivity]
  have h_cmx5 : Filter.Tendsto (fun x : ℝ => (Real.cos ((m : ℝ) * x) - cmx x) / x ^ 5)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine htaylor_err (fun x => Real.cos ((m : ℝ) * x)) cmx (fun _ => 0)
      ⟨(m : ℝ) ^ 6 / 720, by positivity, fun x hx => ?_⟩
    have hb := (sin_cos_taylor_bounds ((m : ℝ) * x) (mul_nonneg hm_pos.le hx.1.le)).2
    have hpow : ((m : ℝ) * x) ^ 6 / 720 = (m : ℝ) ^ 6 / 720 * x ^ 6 := by ring
    linarith
  have hcont_tend : ∀ (p : ℝ → ℝ) (v : ℝ), Continuous p → p 0 = v →
      Filter.Tendsto p (nhdsWithin 0 (Set.Ioi 0)) (nhds v) := by
    intro p v hp hv
    rw [← hv]
    exact (hp.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_sx_lim := hcont_tend sx 0 (by fun_prop) (by simp [sx])
  have h_cx_lim := hcont_tend cx 1 (by fun_prop) (by simp [cx])
  have h_smx_lim := hcont_tend smx 0 (by fun_prop) (by simp [smx])
  have h_cmx_lim := hcont_tend cmx 1 (by fun_prop) (by simp [cmx])
  have h_sin_lim := hcont_tend Real.sin 0 Real.continuous_sin Real.sin_zero
  have h_cos_lim := hcont_tend Real.cos 1 Real.continuous_cos Real.cos_zero
  have h_sinmx_lim : Filter.Tendsto (fun x : ℝ => Real.sin ((m : ℝ) * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hcont_tend (fun x => Real.sin ((m : ℝ) * x)) 0 (by fun_prop) (by simp)
  have h_cosmx_lim : Filter.Tendsto (fun x : ℝ => Real.cos ((m : ℝ) * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    hcont_tend (fun x => Real.cos ((m : ℝ) * x)) 1 (by fun_prop) (by simp)
  have hN_diff_lim : Filter.Tendsto (fun x : ℝ => (N x - N0 x) / x ^ 5)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have heq : (fun x : ℝ => (N x - N0 x) / x ^ 5) = fun x =>
        ((Real.sin ((m : ℝ) * x) - smx x) / x ^ 5) * Real.cos x +
          smx x * ((Real.cos x - cx x) / x ^ 5) -
        ((m : ℝ) * ((Real.sin x - sx x) / x ^ 5) * Real.cos ((m : ℝ) * x) +
          (m : ℝ) * sx x * ((Real.cos ((m : ℝ) * x) - cmx x) / x ^ 5)) := by
      ext x
      simp only [N, N0]
      ring
    rw [heq]
    simpa using (((h_smx5.mul h_cos_lim).add (h_smx_lim.mul h_cx5)).sub
      (((tendsto_const_nhds.mul h_sx5).mul h_cosmx_lim).add
        ((tendsto_const_nhds.mul h_sx_lim).mul h_cmx5)))
  have hD_diff_lim : Filter.Tendsto (fun x : ℝ => (D x - D0 x) / x ^ 5)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have heq : (fun x : ℝ => (D x - D0 x) / x ^ 5) = fun x =>
        ((Real.sin x - sx x) / x ^ 5) * (Real.sin x + sx x) * Real.cos x *
            Real.sin ((m : ℝ) * x) +
          sx x ^ 2 * ((Real.cos x - cx x) / x ^ 5) * Real.sin ((m : ℝ) * x) +
          sx x ^ 2 * cx x * ((Real.sin ((m : ℝ) * x) - smx x) / x ^ 5) := by
      ext x
      simp only [D, D0]
      ring
    rw [heq]
    simpa using (((((h_sx5.mul (h_sin_lim.add h_sx_lim)).mul h_cos_lim).mul h_sinmx_lim).add
      (((h_sx_lim.pow 2).mul h_cx5).mul h_sinmx_lim)).add
      (((h_sx_lim.pow 2).mul h_cx_lim).mul h_smx5))
  let c5 : ℝ := (m : ℝ) * ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 + 11) / 45
  let c7 : ℝ := 91 / 1080 * (m : ℝ) - 11 / 270 * (m : ℝ) ^ 3 -
    11 / 270 * (m : ℝ) ^ 5 - 1 / 360 * (m : ℝ) ^ 7
  let c9 : ℝ := -7 / 540 * (m : ℝ) - 7 / 6480 * (m : ℝ) ^ 3 +
    19 / 1620 * (m : ℝ) ^ 5 + 1 / 432 * (m : ℝ) ^ 7
  let c11 : ℝ := 143 / 129600 * (m : ℝ) + 137 / 129600 * (m : ℝ) ^ 3 -
    7 / 4800 * (m : ℝ) ^ 5 - 91 / 129600 * (m : ℝ) ^ 7
  let c13 : ℝ := -13 / 259200 * (m : ℝ) - 13 / 97200 * (m : ℝ) ^ 3 +
    59 / 777600 * (m : ℝ) ^ 5 + 7 / 64800 * (m : ℝ) ^ 7
  let c15 : ℝ := 1 / 1036800 * (m : ℝ) + 23 / 3110400 * (m : ℝ) ^ 3 +
    13 / 15552000 * (m : ℝ) ^ 5 - 143 / 15552000 * (m : ℝ) ^ 7
  let c17 : ℝ := -1 / 6220800 * (m : ℝ) ^ 3 - 1 / 3888000 * (m : ℝ) ^ 5 +
    13 / 31104000 * (m : ℝ) ^ 7
  let c19 : ℝ := 1 / 124416000 * (m : ℝ) ^ 5 - 1 / 124416000 * (m : ℝ) ^ 7
  let tail : ℝ → ℝ := fun x =>
    c7 + c9 * x ^ 2 + c11 * x ^ 4 + c13 * x ^ 6 + c15 * x ^ 8 + c17 * x ^ 10 + c19 * x ^ 12
  have hpoly_id : ∀ x : ℝ,
      N0 x - (((m : ℝ) ^ 2 - 1) / 3) * D0 x = c5 * x ^ 5 + x ^ 7 * tail x := by
    intro x
    simp only [N0, D0, sx, cx, smx, cmx, c5, tail, c7, c9, c11, c13, c15, c17, c19]
    ring
  have hND0_lim :
      Filter.Tendsto (fun x : ℝ => (N0 x - (((m : ℝ) ^ 2 - 1) / 3) * D0 x) / x ^ 5)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds c5) := by
    have heq : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun x => (N0 x - (((m : ℝ) ^ 2 - 1) / 3) * D0 x) / x ^ 5)
        (fun x => c5 + x ^ 2 * tail x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := ne_of_gt hx
      rw [hpoly_id]
      field_simp [hx0]
    rw [Filter.tendsto_congr' heq]
    have htail : Filter.Tendsto tail (nhdsWithin 0 (Set.Ioi 0)) (nhds c7) :=
      hcont_tend tail c7 (by fun_prop) (by simp [tail])
    simpa using tendsto_const_nhds.add (((hcont_tend (fun x => x ^ 2) 0 (by fun_prop)
      (by simp))).mul htail)
  have hND_lim :
      Filter.Tendsto (fun x : ℝ => (N x - (((m : ℝ) ^ 2 - 1) / 3) * D x) / ((m : ℝ) * x ^ 5))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 + 11) / 45)) := by
    have heq : (fun x : ℝ => (N x - (((m : ℝ) ^ 2 - 1) / 3) * D x) / ((m : ℝ) * x ^ 5)) =
        fun x =>
          ((N x - N0 x) / x ^ 5 - (((m : ℝ) ^ 2 - 1) / 3) * ((D x - D0 x) / x ^ 5) +
            (N0 x - (((m : ℝ) ^ 2 - 1) / 3) * D0 x) / x ^ 5) / (m : ℝ) := by
      ext x
      ring
    rw [heq]
    have hnum := (hN_diff_lim.sub (hD_diff_lim.const_mul (((m : ℝ) ^ 2 - 1) / 3))).add hND0_lim
    have hdiv := hnum.div_const (m : ℝ)
    rw [show (0 - (((m : ℝ) ^ 2 - 1) / 3) * 0 + c5) / (m : ℝ) =
        ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 + 11) / 45 by
      simp only [c5]
      field_simp [hm_pos.ne']
      ring] at hdiv
    exact hdiv
  have hR_sub_lim :
      Filter.Tendsto (fun x : ℝ => (N x / D x - ((m : ℝ) ^ 2 - 1) / 3) / Real.sin x ^ 2)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 + 11) / 45)) := by
    have hev : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun x => (N x / D x - ((m : ℝ) ^ 2 - 1) / 3) / Real.sin x ^ 2)
        (fun x =>
          ((N x - (((m : ℝ) ^ 2 - 1) / 3) * D x) / ((m : ℝ) * x ^ 5)) /
            ((D x / ((m : ℝ) * x ^ 3)) * (Real.sin x / x) ^ 2)) := by
      have hio : Set.Ioo (0 : ℝ) (Real.pi / (2 * (m : ℝ))) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (by positivity)
      filter_upwards [hio] with x hx
      have hmx_pos : 0 < (m : ℝ) * x := mul_pos hm_pos hx.1
      have hmx_lt : (m : ℝ) * x < Real.pi / 2 := by
        have h2 := hx.2
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))] at h2
        linarith
      have hx_lt_pi2 : x < Real.pi / 2 := by
        have : x ≤ (m : ℝ) * x := le_mul_of_one_le_left hx.1.le (by exact_mod_cast hm)
        linarith
      have hsx_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos])
      have hcx_pos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx_lt_pi2⟩
      have hsmx_pos : 0 < Real.sin ((m : ℝ) * x) :=
        Real.sin_pos_of_pos_of_lt_pi hmx_pos (by linarith [Real.pi_pos])
      have hD_ne : D x ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsx_pos.ne') hcx_pos.ne')
        hsmx_pos.ne'
      have hx0 : x ≠ 0 := hx.1.ne'
      field_simp [hD_ne, hsx_pos.ne', hm_pos.ne', hx0]
    rw [Filter.tendsto_congr' hev]
    have hden := hD_lim.mul (hsin_div.pow 2)
    simpa [Pi.div_def] using hND_lim.div hden (by norm_num)
  have hS_sub_lim :
      Filter.Tendsto
        (fun x : ℝ => (S x - OMA.S_mo_418999.cosecEvenSum m 1) / Real.sin x ^ 2)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (OMA.S_mo_418999.cosecEvenSum m 2)) := by
    have hev : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun x => (S x - OMA.S_mo_418999.cosecEvenSum m 1) / Real.sin x ^ 2)
        (fun x => ∑ n ∈ Finset.Icc 1 (m - 1),
          ((Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2) *
            (Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2 - Real.sin x ^ 2))⁻¹) := by
      have hio : Set.Ioo (0 : ℝ) (Real.pi / (2 * (m : ℝ))) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (by positivity)
      filter_upwards [hio] with x hx
      have hm1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
      have hsx_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_le (div_le_self Real.pi_pos.le hm1))
      simp only [S, OMA.S_mo_418999.cosecEvenSum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hn2 : n ≤ m - 1 := (Finset.mem_Icc.1 hn).2
      have hsin_n_pos : 0 < Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) :=
        sin_nat_pi_div_pos hm hn1 hn2
      have hsin_lt : Real.sin x ^ 2 < Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2 := by
        have hmx_lt : (m : ℝ) * x < Real.pi / 2 := by
          have h2 := hx.2
          rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))] at h2
          linarith
        have hlt : Real.sin x < Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) := by
          by_cases hhalf : (n : ℝ) * Real.pi / (m : ℝ) ≤ Real.pi / 2
          · apply Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) hhalf
            have h1 : Real.pi / (2 * (m : ℝ)) < Real.pi / (m : ℝ) :=
              div_lt_div_of_pos_left Real.pi_pos hm_pos (by linarith)
            have h2 : Real.pi / (m : ℝ) ≤ (n : ℝ) * Real.pi / (m : ℝ) := by
              apply div_le_div_of_nonneg_right _ hm_pos.le
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
              nlinarith [Real.pi_pos]
            linarith [hx.2]
          · push Not at hhalf
            rw [← Real.sin_pi_sub ((n : ℝ) * Real.pi / (m : ℝ))]
            have harg : Real.pi - (n : ℝ) * Real.pi / (m : ℝ) =
                ((m - n : ℕ) : ℝ) * Real.pi / (m : ℝ) := by
              rw [Nat.cast_sub (by omega : n ≤ m)]
              field_simp [hm_pos.ne']
            rw [harg]
            apply Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos])
            · rw [← harg]; linarith
            · have h1 : Real.pi / (2 * (m : ℝ)) < Real.pi / (m : ℝ) :=
                div_lt_div_of_pos_left Real.pi_pos hm_pos (by linarith)
              have h2 : Real.pi / (m : ℝ) ≤ ((m - n : ℕ) : ℝ) * Real.pi / (m : ℝ) := by
                apply div_le_div_of_nonneg_right _ hm_pos.le
                have : (1 : ℝ) ≤ ((m - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - n)
                nlinarith [Real.pi_pos]
              linarith [hx.2]
        nlinarith
      have hdiff_ne : Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2 - Real.sin x ^ 2 ≠ 0 :=
        sub_ne_zero.2 hsin_lt.ne'
      have hzpow : (Real.sin ((n : ℝ) * Real.pi / (m : ℝ))) ^ (-(2 * ((1 : ℕ) : ℤ))) =
          (Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2)⁻¹ := by
        rw [show -(2 * ((1 : ℕ) : ℤ)) = (-2 : ℤ) by ring, zpow_neg, zpow_ofNat]
      rw [hzpow]
      field_simp [hsin_n_pos.ne', hsx_pos.ne', hdiff_ne]
      ring
    rw [Filter.tendsto_congr' hev]
    simp only [OMA.S_mo_418999.cosecEvenSum]
    refine tendsto_finsetSum _ fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hn2 : n ≤ m - 1 := (Finset.mem_Icc.1 hn).2
    have hsin_pos : 0 < Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) :=
      sin_nat_pi_div_pos hm hn1 hn2
    have hsin0 : Filter.Tendsto (fun x : ℝ => Real.sin x ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((Real.continuous_sin.tendsto 0).pow 2).mono_left nhdsWithin_le_nhds
    have hlim : Filter.Tendsto
        (fun x : ℝ => Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2 *
          (Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2 - Real.sin x ^ 2))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2 *
          (Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) ^ 2 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hsin0)
    have hlim' := hlim.inv₀ (by rw [sub_zero]; positivity)
    convert hlim' using 2
    rw [sub_zero, show -(2 * ((2 : ℕ) : ℤ)) = (-4 : ℤ) by ring, zpow_neg, zpow_ofNat]
    ring
  have hR_lim : Filter.Tendsto (fun x : ℝ => N x / D x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((m : ℝ) ^ 2 - 1) / 3)) := by
    have heq : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun x => N x / D x)
        (fun x => ((m : ℝ) ^ 2 - 1) / 3 +
          ((N x / D x - ((m : ℝ) ^ 2 - 1) / 3) / Real.sin x ^ 2) * Real.sin x ^ 2) := by
      have hio : Set.Ioo (0 : ℝ) (Real.pi / (2 * (m : ℝ))) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (by positivity)
      filter_upwards [hio] with x hx
      have hm1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
      have hsx_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_le (div_le_self Real.pi_pos.le hm1))
      field_simp [hsx_pos.ne']
      ring
    rw [Filter.tendsto_congr' heq]
    simpa using tendsto_const_nhds.add (hR_sub_lim.mul
      (((Real.continuous_sin.pow 2).tendsto 0).mono_left nhdsWithin_le_nhds))
  have hSR_ev : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0)) S (fun x => N x / D x) := by
    have hio : Set.Ioo (0 : ℝ) (Real.pi / (2 * (m : ℝ))) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hio] with x hx
    exact hS_eq x hx.1 hx.2
  have hg1 : OMA.S_mo_418999.cosecEvenSum m 1 = ((m : ℝ) ^ 2 - 1) / 3 :=
    tendsto_nhds_unique hS_lim (hR_lim.congr' hSR_ev.symm)
  have hsub_ev : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun x => (S x - OMA.S_mo_418999.cosecEvenSum m 1) / Real.sin x ^ 2)
      (fun x => (N x / D x - ((m : ℝ) ^ 2 - 1) / 3) / Real.sin x ^ 2) := by
    filter_upwards [hSR_ev] with x hx
    rw [hx, hg1]
  have hg2 : OMA.S_mo_418999.cosecEvenSum m 2 =
      ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 + 11) / 45 :=
    tendsto_nhds_unique hS_sub_lim (hR_sub_lim.congr' hsub_ev.symm)
  exact ⟨hg1, hg2⟩

private lemma sin_pi_t_ne_zero {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr1 : r < 1)
    {t : ℂ} (ht : t ∈ Metric.closedBall (0 : ℂ) r) (ht0 : t ≠ 0) :
    Complex.sin ((Real.pi : ℂ) * t) ≠ 0 ∧
    Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 ∧
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1 ≠ 0 := by
  have htn : ‖t‖ < 1 := lt_of_le_of_lt (by simpa [dist_zero_right] using ht) hr1
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsin_ball : ∀ z : ℂ, z ≠ 0 → ‖z‖ < Real.pi → Complex.sin z ≠ 0 := by
    intro z hz0 hzn h0
    rw [Complex.sin_eq_zero_iff] at h0
    rcases h0 with ⟨j, rfl⟩
    have hj_lt : |(j : ℝ)| < 1 := by
      rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg hpi_pos.le] at hzn
      nlinarith
    have hj0 : j = 0 := by
      have h1 : |j| < 1 := by exact_mod_cast hj_lt
      have := abs_lt.1 h1
      omega
    simp [hj0] at hz0
  refine ⟨hsin_ball _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hpi_pos.ne') ht0) ?_,
    hsin_ball _ ?_ ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
    nlinarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hpi_pos.ne') ht0)
      (Complex.ofReal_ne_zero.2 hm_pos.ne')
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi_pos.le,
      Complex.norm_natCast]
    have hle : Real.pi * ‖t‖ / (m : ℝ) ≤ Real.pi * ‖t‖ := div_le_self (by positivity) h1m
    nlinarith
  · intro h0
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) = 1 := sub_eq_zero.1 h0
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨j, hj⟩
    have ht_eq : t = (j : ℂ) := by
      have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [hpi_pos.ne', Complex.I_ne_zero]
      apply mul_left_cancel₀ h2pi
      linear_combination hj
    rw [ht_eq, Complex.norm_intCast] at htn
    have hj0 : j = 0 := by
      have habs : |j| < 1 := by exact_mod_cast htn
      have := abs_lt.1 habs
      omega
    rw [hj0, Int.cast_zero] at ht_eq
    exact ht0 ht_eq

private lemma sin_sq_ne_of_closedBall {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr1 : r < 1)
    {t : ℂ} (ht : t ∈ Metric.closedBall (0 : ℂ) r) :
    ∀ n ∈ Finset.Icc 1 (m - 1),
      Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2 ≠
        Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 := by
  intro n hn heq
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hn2 : n ≤ m - 1 := (Finset.mem_Icc.1 hn).2
  have hprod : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ) - (n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) *
      Complex.sin ((Real.pi : ℂ) * t / (m : ℂ) + (n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) = 0 := by
    rw [sin_sub_mul_sin_add, heq, sub_self]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have htn : ‖t‖ < 1 := lt_of_le_of_lt (by simpa [dist_zero_right] using ht) hr1
  rcases mul_eq_zero.1 hprod with hminus | hplus
  · rw [Complex.sin_eq_zero_iff] at hminus
    rcases hminus with ⟨j, hj⟩
    have ht_eq : t = (j : ℂ) * (m : ℂ) + (n : ℂ) := by
      field_simp [hm0] at hj
      linear_combination hj
    have hZ : (1 : ℝ) ≤ |(j : ℝ) * (m : ℝ) + (n : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |j * (m : ℤ) + (n : ℤ)| := by
        by_contra hlt
        push Not at hlt
        have hlt' := abs_lt.1 hlt
        have h0 : j * (m : ℤ) + (n : ℤ) = 0 := by omega
        have hdvd : (m : ℤ) ∣ (n : ℤ) := ⟨-j, by linarith⟩
        have hm_dvd : m ∣ n := Int.natCast_dvd_natCast.1 hdvd
        have hle : m ≤ n := Nat.le_of_dvd (by omega) hm_dvd
        omega
      exact_mod_cast h1
    rw [ht_eq] at htn
    have hnorm : ‖(j : ℂ) * (m : ℂ) + (n : ℂ)‖ = |(j : ℝ) * (m : ℝ) + (n : ℝ)| := by
      have : (j : ℂ) * (m : ℂ) + (n : ℂ) = (((j : ℝ) * (m : ℝ) + (n : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · rw [Complex.sin_eq_zero_iff] at hplus
    rcases hplus with ⟨j, hj⟩
    have ht_eq : t = (j : ℂ) * (m : ℂ) - (n : ℂ) := by
      field_simp [hm0] at hj
      linear_combination hj
    have hZ : (1 : ℝ) ≤ |(j : ℝ) * (m : ℝ) - (n : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |j * (m : ℤ) - (n : ℤ)| := by
        by_contra hlt
        push Not at hlt
        have hlt' := abs_lt.1 hlt
        have h0 : j * (m : ℤ) - (n : ℤ) = 0 := by omega
        have hdvd : (m : ℤ) ∣ (n : ℤ) := ⟨j, by linarith⟩
        have hm_dvd : m ∣ n := Int.natCast_dvd_natCast.1 hdvd
        have hle : m ≤ n := Nat.le_of_dvd (by omega) hm_dvd
        omega
      exact_mod_cast h1
    rw [ht_eq] at htn
    have hnorm : ‖(j : ℂ) * (m : ℂ) - (n : ℂ)‖ = |(j : ℝ) * (m : ℝ) - (n : ℝ)| := by
      have : (j : ℂ) * (m : ℂ) - (n : ℂ) = (((j : ℝ) * (m : ℝ) - (n : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    linarith

private lemma circleIntegral_even_eq_zero {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) r))
    (heven : ∀ t ∈ Metric.sphere (0 : ℂ) r, f (-t) = f t) :
    (∮ t in C(0, r), f t) = 0 := by
  rw [circleIntegral]
  have hcont_θ : Continuous (fun θ : ℝ => deriv (circleMap 0 r) θ • f (circleMap 0 r θ)) := by
    simp_rw [deriv_circleMap, smul_eq_mul]
    refine ((continuous_circleMap 0 r).mul continuous_const).mul ?_
    exact hf.comp_continuous (continuous_circleMap 0 r) fun θ => by
      simp [abs_of_pos hr]
  have hint1 : IntervalIntegrable
      (fun θ => deriv (circleMap 0 r) θ • f (circleMap 0 r θ)) volume 0 Real.pi :=
    hcont_θ.intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable
      (fun θ => deriv (circleMap 0 r) θ • f (circleMap 0 r θ)) volume Real.pi (2 * Real.pi) :=
    hcont_θ.intervalIntegrable Real.pi (2 * Real.pi)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hshift :
      (∫ θ in Real.pi..(2 * Real.pi), deriv (circleMap 0 r) θ • f (circleMap 0 r θ)) =
        ∫ θ in (0 : ℝ)..Real.pi,
          deriv (circleMap 0 r) (θ + Real.pi) • f (circleMap 0 r (θ + Real.pi)) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun θ => deriv (circleMap 0 r) θ • f (circleMap 0 r θ)) Real.pi (a := 0) (b := Real.pi)
    simpa [two_mul] using h.symm
  rw [hshift]
  have hneg : ∀ θ : ℝ,
      deriv (circleMap 0 r) (θ + Real.pi) • f (circleMap 0 r (θ + Real.pi)) =
        -(deriv (circleMap 0 r) θ • f (circleMap 0 r θ)) := by
    intro θ
    have hcm : circleMap 0 r (θ + Real.pi) = -circleMap 0 r θ := by
      simp only [circleMap, zero_add]
      rw [show ((θ + Real.pi : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I
        by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have hdc : deriv (circleMap 0 r) (θ + Real.pi) = -deriv (circleMap 0 r) θ := by
      rw [deriv_circleMap, deriv_circleMap, hcm]
      ring
    have hmem : circleMap 0 r θ ∈ Metric.sphere (0 : ℂ) r := by
      simp [abs_of_pos hr]
    rw [hdc, hcm, heven _ hmem]
    simp [smul_eq_mul]
  simp_rw [hneg, intervalIntegral.integral_neg]
  ring

private lemma circleIntegral_sin_pow_odd_eq_zero {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∮ t in C(0, r),
      Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
        Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * p + 1)) = 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let F : ℂ → ℂ := fun t =>
    -((m : ℂ) / (2 * (p : ℂ) * (Real.pi : ℂ))) *
      (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * p))⁻¹
  have hderiv_circle : ∀ θ : ℝ,
      HasDerivAt (fun x => F (circleMap 0 r x))
        (deriv (circleMap 0 r) θ *
          (Complex.cos ((Real.pi : ℂ) * circleMap 0 r θ / (m : ℂ)) /
            Complex.sin ((Real.pi : ℂ) * circleMap 0 r θ / (m : ℂ)) ^ (2 * p + 1))) θ := by
    intro θ
    set t := circleMap 0 r θ
    have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := by
      simp [t, Metric.mem_closedBall, dist_zero_right, abs_of_pos hr0]
    have ht0 : t ≠ 0 := by
      simp [t, circleMap, hr0.ne']
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 :=
      (sin_pi_t_ne_zero hm hr1 ht_mem ht0).2.1
    have hcm : HasDerivAt (circleMap 0 r) (deriv (circleMap 0 r) θ) θ :=
      (hasDerivAt_circleMap 0 r θ).congr_deriv (deriv_circleMap 0 r θ).symm
    have harg : HasDerivAt (fun x : ℝ => (Real.pi : ℂ) * circleMap 0 r x / (m : ℂ))
        ((Real.pi : ℂ) / (m : ℂ) * deriv (circleMap 0 r) θ) θ :=
      ((hcm.const_mul ((Real.pi : ℂ) / (m : ℂ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by ring)).congr_deriv rfl
    have hsin : HasDerivAt (fun x : ℝ => Complex.sin ((Real.pi : ℂ) * circleMap 0 r x / (m : ℂ)))
        (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) *
          ((Real.pi : ℂ) / (m : ℂ) * deriv (circleMap 0 r) θ)) θ :=
      (Complex.hasDerivAt_sin _).comp θ harg
    have hpow : HasDerivAt
        (fun x : ℝ => Complex.sin ((Real.pi : ℂ) * circleMap 0 r x / (m : ℂ)) ^ (2 * p))
        ((2 * p : ℕ) * Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * p - 1) *
          (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) *
            ((Real.pi : ℂ) / (m : ℂ) * deriv (circleMap 0 r) θ))) θ :=
      hsin.pow (2 * p)
    have hinv : HasDerivAt
        (fun x : ℝ => (Complex.sin ((Real.pi : ℂ) * circleMap 0 r x / (m : ℂ)) ^ (2 * p))⁻¹)
        (-((2 * p : ℕ) * Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * p - 1) *
          (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) *
            ((Real.pi : ℂ) / (m : ℂ) * deriv (circleMap 0 r) θ))) /
          (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * p)) ^ 2) θ :=
      hpow.inv (pow_ne_zero (2 * p) hsin_ne)
    refine (hinv.const_mul (-((m : ℂ) / (2 * (p : ℂ) * (Real.pi : ℂ))))).congr_deriv ?_
    have hs_pow : (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * p)) ^ 2 =
        Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * p - 1) *
          Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * p + 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hs_pow]
    push_cast
    have hs1 : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * p - 1) ≠ 0 :=
      pow_ne_zero _ hsin_ne
    have hs2 : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * p + 1) ≠ 0 :=
      pow_ne_zero _ hsin_ne
    field_simp [hm0, hpi0, hp0, hs1, hs2]
  have hcont : Continuous (fun θ : ℝ =>
      deriv (circleMap 0 r) θ *
        (Complex.cos ((Real.pi : ℂ) * circleMap 0 r θ / (m : ℂ)) /
          Complex.sin ((Real.pi : ℂ) * circleMap 0 r θ / (m : ℂ)) ^ (2 * p + 1))) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have ht_mem : circleMap 0 r θ ∈ Metric.closedBall (0 : ℂ) r := by
      simp [Metric.mem_closedBall, dist_zero_right, abs_of_pos hr0]
    have ht0 : circleMap 0 r θ ≠ 0 := by simp [circleMap, hr0.ne']
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * circleMap 0 r θ / (m : ℂ)) ≠ 0 :=
      (sin_pi_t_ne_zero hm hr1 ht_mem ht0).2.1
    have hdc : Continuous (fun x : ℝ => deriv (circleMap 0 r) x) := by
      simp_rw [deriv_circleMap]
      fun_prop
    refine (hdc.continuousAt).mul ?_
    refine ContinuousAt.div ?_ ?_ (pow_ne_zero _ hsin_ne)
    · fun_prop
    · fun_prop
  rw [circleIntegral]
  simp_rw [smul_eq_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv_circle θ)
    (hcont.intervalIntegrable _ _)]
  have hper : circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 := by
    simp [circleMap, Complex.exp_two_pi_mul_I]
  rw [hper, sub_self]

private lemma circleIntegral_cos_div_sin_scale {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∮ t in C(0, r),
      Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
        Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) = 2 * Complex.I * (m : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  let h : ℂ → ℂ := fun t =>
    if t = 0 then (m : ℂ) / (Real.pi : ℂ)
    else t * Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
      Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))
  have hd_off : ∀ t ∈ Metric.ball (0 : ℂ) r \ {0}, DifferentiableAt ℂ h t := by
    intro t ht
    have ht0 : t ≠ 0 := fun h0 => ht.2 (Set.mem_singleton_iff.2 h0)
    have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall ht.1
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 :=
      (sin_pi_t_ne_zero hm hr1 ht_mem ht0).2.1
    have hev : Filter.EventuallyEq (nhds t) h (fun x =>
        x * Complex.cos ((Real.pi : ℂ) * x / (m : ℂ)) /
          Complex.sin ((Real.pi : ℂ) * x / (m : ℂ))) := by
      filter_upwards [isOpen_ne.mem_nhds ht0] with x hx
      simp [h, hx]
    rw [hev.differentiableAt_iff]
    refine DifferentiableAt.div ?_ ?_ hsin_ne
    · exact differentiableAt_id.mul (Complex.differentiable_cos.differentiableAt.comp t (by fun_prop))
    · exact Complex.differentiable_sin.differentiableAt.comp t (by fun_prop)
  have hc_ball : ContinuousOn h (Metric.closedBall (0 : ℂ) r) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      refine ContinuousAt.continuousWithinAt ?_
      rw [continuousAt_iff_punctured_nhds]
      have hlim_sin : Filter.Tendsto
          (fun x : ℂ => Complex.sin ((Real.pi : ℂ) * x / (m : ℂ)) / x)
          (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds ((Real.pi : ℂ) / (m : ℂ))) := by
        have hd : HasDerivAt (fun x : ℂ => Complex.sin ((Real.pi : ℂ) * x / (m : ℂ)))
            ((Real.pi : ℂ) / (m : ℂ)) 0 := by
          have ha : HasDerivAt (fun x : ℂ => (Real.pi : ℂ) * x / (m : ℂ))
              ((Real.pi : ℂ) / (m : ℂ)) 0 :=
            (((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).div_const (m : ℂ)).congr_deriv
              (by ring)
          refine ((Complex.hasDerivAt_sin _).comp 0 ha).congr_deriv ?_
          simp
        simpa [inv_mul_eq_div] using hd.tendsto_slope_zero
      have hlim_cos : Filter.Tendsto
          (fun x : ℂ => Complex.cos ((Real.pi : ℂ) * x / (m : ℂ)))
          (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds 1) := by
        have hc0 : Continuous (fun x : ℂ => Complex.cos ((Real.pi : ℂ) * x / (m : ℂ))) := by fun_prop
        simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
      have hlim_quot : Filter.Tendsto
          (fun x : ℂ => Complex.cos ((Real.pi : ℂ) * x / (m : ℂ)) /
            (Complex.sin ((Real.pi : ℂ) * x / (m : ℂ)) / x))
          (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds ((m : ℂ) / (Real.pi : ℂ))) := by
        simpa [Pi.div_def, one_div_div] using hlim_cos.div hlim_sin (div_ne_zero hpi0 hm0)
      have hev : Filter.EventuallyEq (nhdsWithin (0 : ℂ) {0}ᶜ) h
          (fun x : ℂ => Complex.cos ((Real.pi : ℂ) * x / (m : ℂ)) /
            (Complex.sin ((Real.pi : ℂ) * x / (m : ℂ)) / x)) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.1 hx
        simp only [h, if_neg hx0]
        field_simp [hx0]
      rw [Filter.tendsto_congr' hev]
      simpa [h] using hlim_quot
    · have hsin_ne : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 :=
        (sin_pi_t_ne_zero hm hr1 ht ht0).2.1
      have hev : ∀ᶠ x in nhds t, h x =
          x * Complex.cos ((Real.pi : ℂ) * x / (m : ℂ)) /
            Complex.sin ((Real.pi : ℂ) * x / (m : ℂ)) := by
        filter_upwards [isOpen_ne.mem_nhds ht0] with x hx
        simp [h, hx]
      refine ContinuousAt.continuousWithinAt ((continuousAt_congr hev).2 ?_)
      refine ContinuousAt.div ?_ ?_ hsin_ne
      · fun_prop
      · fun_prop
  have hcif := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    hr0 (Set.countable_singleton 0) hc_ball hd_off
  have hcongr : (∮ t in C(0, r),
      Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
        Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) =
      ∮ t in C(0, r), (t - 0)⁻¹ • h t := by
    refine circleIntegral.integral_congr hr0.le fun t ht => ?_
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_self] at ht
      linarith
    simp only [sub_zero, smul_eq_mul, h, if_neg ht0]
    field_simp [ht0]
  rw [hcongr, hcif]
  simp only [smul_eq_mul, h, if_pos rfl]
  field_simp [hpi0]

private lemma residue_formulas {k g : ℕ} (hg : 1 ≤ g) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ((OMA.S_mo_418999.unweightedSum k g : ℂ) =
      -1 - 2 * (Real.pi : ℂ) * Complex.I *
        OMA.S_mo_418999.resAtZero (fun t =>
          (Complex.sin ((Real.pi : ℂ) * t / (2 * (k : ℂ) + 2))) ^ (-(2 * (g : ℤ))) /
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) r) ∧
    ((OMA.S_mo_418999.alternatingSum k g : ℂ) =
      -(-1 : ℂ) ^ (k + 1) - 2 * (Real.pi : ℂ) * Complex.I *
        OMA.S_mo_418999.resAtZero (fun t =>
          (Complex.sin ((Real.pi : ℂ) * t / (2 * (k : ℂ) + 2))) ^ (-(2 * (g : ℤ))) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * t) /
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) r) := by
  set m : ℕ := 2 * k + 2
  have hm : 1 ≤ m := by omega
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [hpi0, Complex.I_ne_zero]
  have h2I : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
  have h2Im : (2 * Complex.I * (m : ℂ)) ≠ 0 := mul_ne_zero h2I hm0
  have hcancel : ∀ f : ℂ → ℂ,
      2 * (Real.pi : ℂ) * Complex.I * OMA.S_mo_418999.resAtZero f r =
        ∮ t in C(0, r), f t := by
    intro f
    simp only [OMA.S_mo_418999.resAtZero]
    field_simp [h2piI]
  -- Helper for each partial fraction term in the sum:
  have hterm_integral : ∀ n ∈ Finset.Icc 1 (m - 1),
      (∮ t in C(0, r),
        Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
          (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
            (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
              Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))) =
        2 * Complex.I * (m : ℂ) *
          (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ))) ^ (-(2 * (g : ℤ))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hn2 : n ≤ m - 1 := (Finset.mem_Icc.1 hn).2
    have ha_pos : 0 < Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) :=
      sin_nat_pi_div_pos hm hn1 hn2
    set s0 : ℂ := Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ))
    have hs0_ne : s0 ≠ 0 := by
      have : s0 = (Real.sin ((n : ℝ) * Real.pi / (m : ℝ)) : ℂ) := by
        simp [s0, Complex.ofReal_sin]
      rw [this]
      exact Complex.ofReal_ne_zero.2 ha_pos.ne'
    set a : ℂ := s0 ^ 2
    have ha_ne : a ≠ 0 := pow_ne_zero 2 hs0_ne
    have hgeom : ∀ w : ℂ, a - w ≠ 0 →
        1 / (a - w) =
          (∑ j ∈ Finset.range g, a ^ (-((j + 1 : ℕ) : ℤ)) * w ^ j) +
            w ^ g / (a ^ g * (a - w)) := by
      intro w haw
      have hsum : ∀ d : ℕ, a ^ d * ((a - w) * ∑ j ∈ Finset.range d, a ^ (-((j + 1 : ℕ) : ℤ)) * w ^ j) =
          a ^ d - w ^ d := by
        intro d
        induction d with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, mul_add, pow_succ a n,
            show (a ^ n * a) * ((a - w) * ∑ x ∈ Finset.range n, a ^ (-((x + 1 : ℕ) : ℤ)) * w ^ x) =
              a * (a ^ n * ((a - w) * ∑ x ∈ Finset.range n, a ^ (-((x + 1 : ℕ) : ℤ)) * w ^ x)) by
              ring,
            ih]
          have hpow : a ^ (-((n + 1 : ℕ) : ℤ)) = (a ^ (n + 1))⁻¹ := by
            rw [zpow_neg, zpow_natCast]
          rw [hpow, pow_succ a n]
          have han : a ^ n ≠ 0 := pow_ne_zero n ha_ne
          field_simp [ha_ne, han]
          ring
      have hag : a ^ g ≠ 0 := pow_ne_zero g ha_ne
      apply mul_left_cancel₀ (mul_ne_zero hag haw)
      calc
        (a ^ g * (a - w)) * (1 / (a - w))
        _ = a ^ g := by field_simp [haw]
        _ = (a ^ g - w ^ g) + w ^ g := by ring
        _ = a ^ g * ((a - w) * ∑ j ∈ Finset.range g, a ^ (-((j + 1 : ℕ) : ℤ)) * w ^ j) + w ^ g := by
              rw [← hsum g]
        _ = (a ^ g * (a - w)) *
              ((∑ j ∈ Finset.range g, a ^ (-((j + 1 : ℕ) : ℤ)) * w ^ j) +
                w ^ g / (a ^ g * (a - w))) := by
              rw [mul_add, mul_div_cancel₀ _ (mul_ne_zero hag haw)]
              ring
    have hrem_zero :
        (∮ t in C(0, r),
          Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) *
            Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) /
            (a ^ g * (a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))) = 0 := by
      have hd : DifferentiableOn ℂ (fun t =>
          Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) *
            Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) /
            (a ^ g * (a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2)))
          (Metric.closedBall (0 : ℂ) r) := by
        intro t ht
        have hdiff_ne := sin_sq_ne_of_closedBall hm hr1 ht n hn
        have hden : a ^ g * (a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2) ≠ 0 :=
          mul_ne_zero (pow_ne_zero g ha_ne) (sub_ne_zero.2 hdiff_ne.symm)
        refine DifferentiableWithinAt.div ?_ ?_ hden
        · exact (Complex.differentiable_cos.differentiableAt.comp t (by fun_prop)).differentiableWithinAt.mul
            ((Complex.differentiable_sin.differentiableAt.comp t (by fun_prop)).differentiableWithinAt)
        · exact (differentiableWithinAt_const _).mul
            ((differentiableWithinAt_const _).sub
              (((Complex.differentiable_sin.differentiableAt.comp t (by fun_prop)).differentiableWithinAt).pow 2))
      exact (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr0.le
    have hsplit_sum :
        (∮ t in C(0, r),
          Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
            (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
              (a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))) =
          (∑ j ∈ Finset.range g,
            ∮ t in C(0, r),
              a ^ (-((j + 1 : ℕ) : ℤ)) *
                (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
                  Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1 - 2 * j))) +
            ∮ t in C(0, r),
              Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) *
                Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) /
                (a ^ g * (a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2)) := by
      let termFn : ℕ → ℂ → ℂ := fun j t =>
        a ^ (-((j + 1 : ℕ) : ℤ)) *
          (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
            Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1 - 2 * j))
      let remFn : ℂ → ℂ := fun t =>
        Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) *
          Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) /
          (a ^ g * (a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))
      have hint_term : ∀ j ∈ Finset.range g, CircleIntegrable (termFn j) 0 r := by
        intro j _
        refine ContinuousOn.circleIntegrable hr0.le ?_
        intro t ht
        have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall ht
        have ht0 : t ≠ 0 := by
          intro h0; rw [h0, Metric.mem_sphere, dist_self] at ht; linarith
        have hsin_ne : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 :=
          (sin_pi_t_ne_zero hm hr1 ht_mem ht0).2.1
        refine ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const ?_)
        refine ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hsin_ne)
      have hint_rem : CircleIntegrable remFn 0 r := by
        refine ContinuousOn.circleIntegrable hr0.le ?_
        intro t ht
        have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall ht
        have hden : a ^ g * (a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2) ≠ 0 :=
          mul_ne_zero (pow_ne_zero g ha_ne)
            (sub_ne_zero.2 (sin_sq_ne_of_closedBall hm hr1 ht_mem n hn).symm)
        refine ContinuousAt.continuousWithinAt (ContinuousAt.div ?_ ?_ hden)
        · fun_prop
        · fun_prop
      have hint_sum : CircleIntegrable (fun t => ∑ j ∈ Finset.range g, termFn j t) 0 r := by
        rw [show (fun t => ∑ j ∈ Finset.range g, termFn j t) = ∑ j ∈ Finset.range g, termFn j by
          ext t; simp]
        exact CircleIntegrable.sum (Finset.range g) hint_term
      have hcongr :
          (∮ t in C(0, r),
            Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
              (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                (a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))) =
            ∮ t in C(0, r), (∑ j ∈ Finset.range g, termFn j t) + remFn t := by
        refine circleIntegral.integral_congr hr0.le fun t ht => ?_
        have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall ht
        have ht0 : t ≠ 0 := by
          intro h0; rw [h0, Metric.mem_sphere, dist_self] at ht; linarith
        have hsin_ne : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 :=
          (sin_pi_t_ne_zero hm hr1 ht_mem ht0).2.1
        have haw : a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2 ≠ 0 :=
          sub_ne_zero.2 (sin_sq_ne_of_closedBall hm hr1 ht_mem n hn).symm
        have hgw := hgeom (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2) haw
        calc
          Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
              (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                (a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))
          _ = (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
                Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1)) *
                (1 / (a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2)) := by
                field_simp [pow_ne_zero _ hsin_ne, haw]
          _ = (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
                Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1)) *
                ((∑ j ∈ Finset.range g,
                  a ^ (-((j + 1 : ℕ) : ℤ)) * (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2) ^ j) +
                  (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2) ^ g /
                    (a ^ g * (a - Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))) := by
                rw [hgw]
          _ = (∑ j ∈ Finset.range g, termFn j t) + remFn t := by
                rw [mul_add, Finset.mul_sum]
                congr 1
                · refine Finset.sum_congr rfl fun j hj => ?_
                  have hj_lt : j < g := Finset.mem_range.1 hj
                  have hpow1 : (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2) ^ j =
                      Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * j) := by
                    rw [← pow_mul]
                  have hpow2 : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) =
                      Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * j) *
                        Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1 - 2 * j) := by
                    rw [← pow_add]
                    congr 1
                    omega
                  simp only [termFn]
                  rw [hpow1, hpow2]
                  have hs1 : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * j) ≠ 0 :=
                    pow_ne_zero _ hsin_ne
                  have hs2 : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1 - 2 * j) ≠ 0 :=
                    pow_ne_zero _ hsin_ne
                  field_simp [hs1, hs2]
                · simp only [remFn]
                  have hpow1 : (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2) ^ g =
                      Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                        Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) := by
                    rw [← pow_mul, ← pow_succ]
                    congr 1
                    omega
                  rw [hpow1]
                  have hs1 : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) ≠ 0 :=
                    pow_ne_zero _ hsin_ne
                  field_simp [hs1, ha_ne, haw]
      rw [hcongr, circleIntegral.integral_add hint_sum hint_rem,
        circleIntegral.integral_fun_sum hint_term]
    rw [hsplit_sum, hrem_zero, add_zero]
    have hrange : Finset.range g = insert (g - 1) (Finset.range (g - 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    have hnot : g - 1 ∉ Finset.range (g - 1) := Finset.notMem_range_self
    rw [hrange, Finset.sum_insert hnot]
    have hother : ∑ j ∈ Finset.range (g - 1),
        ∮ t in C(0, r), a ^ (-((j + 1 : ℕ) : ℤ)) *
          (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
            Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1 - 2 * j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt : j < g - 1 := Finset.mem_range.1 hj
      have hexp : 2 * g - 1 - 2 * j = 2 * (g - 1 - j) + 1 := by omega
      rw [hexp]
      simp_rw [← smul_eq_mul (a ^ (-((j + 1 : ℕ) : ℤ)))]
      rw [circleIntegral.integral_smul,
        circleIntegral_sin_pow_odd_eq_zero hm (by omega : 1 ≤ g - 1 - j) hr0 hr1, smul_zero]
    rw [hother, add_zero]
    have hlast_exp : 2 * g - 1 - 2 * (g - 1) = 1 := by omega
    simp_rw [hlast_exp, pow_one]
    simp_rw [← smul_eq_mul (a ^ (-(((g - 1) + 1 : ℕ) : ℤ)))]
    rw [circleIntegral.integral_smul, circleIntegral_cos_div_sin_scale hm hr0 hr1, smul_eq_mul]
    have hpow_a : a ^ (-(((g - 1) + 1 : ℕ) : ℤ)) = s0 ^ (-(2 * (g : ℤ))) := by
      rw [show (g - 1) + 1 = g by omega,
        show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by push_cast; rfl]
      simp only [a, zpow_neg, zpow_natCast, ← pow_mul]
    rw [hpow_a]
    ring
  -- Now prove both residue formulas!
  have hcot_exp : ∀ t : ℂ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1 ≠ 0 →
      Complex.sin ((Real.pi : ℂ) * t) ≠ 0 →
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)⁻¹ =
        -(1 / 2) + (1 / (2 * Complex.I)) *
          (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)) := by
    intro t hexp hsin
    set u := (Real.pi : ℂ) * t
    have hsin_eq : 2 * Complex.I * Complex.sin u =
        Complex.exp (-Complex.I * u) * (Complex.exp (2 * Complex.I * u) - 1) := by
      rw [Complex.sin]
      have h1 : Complex.exp (-Complex.I * u) * Complex.exp (2 * Complex.I * u) =
          Complex.exp (Complex.I * u) := by
        rw [← Complex.exp_add]; ring_nf
      calc
        2 * Complex.I *
            ((Complex.exp (-u * Complex.I) - Complex.exp (u * Complex.I)) * Complex.I / 2)
        _ = Complex.exp (Complex.I * u) - Complex.exp (-Complex.I * u) := by
              have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
              rw [show -u * Complex.I = -Complex.I * u by ring,
                show u * Complex.I = Complex.I * u by ring]
              linear_combination
                (Complex.exp (-Complex.I * u) - Complex.exp (Complex.I * u)) * hI2
        _ = Complex.exp (-Complex.I * u) * (Complex.exp (2 * Complex.I * u) - 1) := by
              rw [mul_sub, mul_one, h1]
    have hcos_eq : 2 * Complex.cos u =
        Complex.exp (-Complex.I * u) * (Complex.exp (2 * Complex.I * u) + 1) := by
      rw [Complex.cos]
      have h1 : Complex.exp (-Complex.I * u) * Complex.exp (2 * Complex.I * u) =
          Complex.exp (Complex.I * u) := by
        rw [← Complex.exp_add]; ring_nf
      calc
        2 * ((Complex.exp (u * Complex.I) + Complex.exp (-u * Complex.I)) / 2)
        _ = Complex.exp (Complex.I * u) + Complex.exp (-Complex.I * u) := by ring_nf
        _ = Complex.exp (-Complex.I * u) * (Complex.exp (2 * Complex.I * u) + 1) := by
              rw [mul_add, mul_one, h1]
    have hexp_ne : Complex.exp (-Complex.I * u) ≠ 0 := Complex.exp_ne_zero _
    have h2u : 2 * Complex.I * u = 2 * (Real.pi : ℂ) * Complex.I * t := by simp only [u]; ring
    rw [h2u] at hsin_eq hcos_eq
    have hcot : Complex.cos u / (2 * Complex.I * Complex.sin u) =
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) + 1) /
          (2 * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) := by
      rw [div_eq_div_iff (mul_ne_zero h2I hsin) (mul_ne_zero two_ne_zero hexp)]
      calc
        Complex.cos u * (2 * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1))
        _ = (2 * Complex.cos u) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1) := by ring
        _ = Complex.exp (-Complex.I * u) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) + 1) *
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1) := by rw [hcos_eq]
        _ = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) + 1) *
              (Complex.exp (-Complex.I * u) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) := by
            ring
        _ = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) + 1) * (2 * Complex.I * Complex.sin u) := by
            rw [← hsin_eq]
    have hcot' : (1 / (2 * Complex.I)) * (Complex.cos u / Complex.sin u) =
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) + 1) /
          (2 * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) := by
      rw [← hcot]
      ring
    rw [hcot']
    field_simp [hexp]
    ring
  have halt_exp : ∀ t : ℂ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1 ≠ 0 →
      Complex.sin ((Real.pi : ℂ) * t) ≠ 0 →
      Complex.exp ((Real.pi : ℂ) * Complex.I * t) /
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1) =
        1 / (2 * Complex.I * Complex.sin ((Real.pi : ℂ) * t)) := by
    intro t hexp hsin
    set u := (Real.pi : ℂ) * t
    have hsin_eq : 2 * Complex.I * Complex.sin u =
        Complex.exp (-Complex.I * u) * (Complex.exp (2 * Complex.I * u) - 1) := by
      rw [Complex.sin]
      have h1 : Complex.exp (-Complex.I * u) * Complex.exp (2 * Complex.I * u) =
          Complex.exp (Complex.I * u) := by
        rw [← Complex.exp_add]; ring_nf
      calc
        2 * Complex.I *
            ((Complex.exp (-u * Complex.I) - Complex.exp (u * Complex.I)) * Complex.I / 2)
        _ = Complex.exp (Complex.I * u) - Complex.exp (-Complex.I * u) := by
              have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
              rw [show -u * Complex.I = -Complex.I * u by ring,
                show u * Complex.I = Complex.I * u by ring]
              linear_combination
                (Complex.exp (-Complex.I * u) - Complex.exp (Complex.I * u)) * hI2
        _ = Complex.exp (-Complex.I * u) * (Complex.exp (2 * Complex.I * u) - 1) := by
              rw [mul_sub, mul_one, h1]
    have he1 : Complex.exp (-Complex.I * u) = (Complex.exp ((Real.pi : ℂ) * Complex.I * t))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      simp only [u]
      ring
    have h2u : 2 * Complex.I * u = 2 * (Real.pi : ℂ) * Complex.I * t := by simp only [u]; ring
    rw [h2u, he1] at hsin_eq
    have he_ne : Complex.exp ((Real.pi : ℂ) * Complex.I * t) ≠ 0 := Complex.exp_ne_zero _
    have hmul : 2 * Complex.I * Complex.sin u * Complex.exp ((Real.pi : ℂ) * Complex.I * t) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1 := by
      rw [hsin_eq]
      field_simp [he_ne]
    rw [div_eq_div_iff hexp (mul_ne_zero h2I hsin)]
    linear_combination hmul
  -- Helper: circleIntegrable of the partial-fraction pieces on C(0, r)
  have hpiece_int : ∀ n ∈ Finset.Icc 1 (m - 1),
      CircleIntegrable (fun t =>
        Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
          (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
            (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
              Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))) 0 r := by
    intro n hn
    refine ContinuousOn.circleIntegrable hr0.le ?_
    intro t ht
    have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall ht
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, Metric.mem_sphere, dist_self] at ht; linarith
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 :=
      (sin_pi_t_ne_zero hm hr1 ht_mem ht0).2.1
    have hdiff_ne : Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
        Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2 ≠ 0 :=
      sub_ne_zero.2 (sin_sq_ne_of_closedBall hm hr1 ht_mem n hn).symm
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) (by fun_prop)
      (mul_ne_zero (pow_ne_zero _ hsin_ne) hdiff_ne))
  have heven_int : CircleIntegrable
      (fun t => -(1 / 2 : ℂ) * (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ)))) 0 r := by
    refine ContinuousOn.circleIntegrable hr0.le ?_
    intro t ht
    have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall ht
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, Metric.mem_sphere, dist_self] at ht; linarith
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 :=
      (sin_pi_t_ne_zero hm hr1 ht_mem ht0).2.1
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const ?_)
    have : ∀ x : ℂ, (Complex.sin ((Real.pi : ℂ) * x / (m : ℂ))) ^ (-(2 * (g : ℤ))) =
        (Complex.sin ((Real.pi : ℂ) * x / (m : ℂ)) ^ (2 * g))⁻¹ := by
      intro x
      rw [zpow_neg, show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    simp_rw [this]
    exact ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero _ hsin_ne)
  have heven_zero :
      (∮ t in C(0, r), -(1 / 2 : ℂ) *
        (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ)))) = 0 := by
    refine circleIntegral_even_eq_zero hr0 ?_ ?_
    · intro t ht
      have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall ht
      have ht0 : t ≠ 0 := by
        intro h0; rw [h0, Metric.mem_sphere, dist_self] at ht; linarith
      have hsin_ne : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 :=
        (sin_pi_t_ne_zero hm hr1 ht_mem ht0).2.1
      refine ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const ?_)
      have : ∀ x : ℂ, (Complex.sin ((Real.pi : ℂ) * x / (m : ℂ))) ^ (-(2 * (g : ℤ))) =
          (Complex.sin ((Real.pi : ℂ) * x / (m : ℂ)) ^ (2 * g))⁻¹ := by
        intro x
        rw [zpow_neg, show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      simp_rw [this]
      exact ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero _ hsin_ne)
    · intro t _
      have h1 : (Real.pi : ℂ) * (-t) / (m : ℂ) = -((Real.pi : ℂ) * t / (m : ℂ)) := by ring
      rw [h1, Complex.sin_neg, zpow_neg, zpow_neg,
        show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, zpow_natCast, pow_mul, neg_sq, pow_mul]
  have hcot_int : CircleIntegrable (fun t =>
      (1 / (2 * Complex.I * (m : ℂ))) *
        (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
          Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g + 1))) 0 r := by
    refine ContinuousOn.circleIntegrable hr0.le ?_
    intro t ht
    have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall ht
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, Metric.mem_sphere, dist_self] at ht; linarith
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 :=
      (sin_pi_t_ne_zero hm hr1 ht_mem ht0).2.1
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const ?_)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hsin_ne)
  have hcot_zero :
      (∮ t in C(0, r), (1 / (2 * Complex.I * (m : ℂ))) *
        (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
          Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g + 1))) = 0 := by
    simp_rw [← smul_eq_mul (1 / (2 * Complex.I * (m : ℂ)))]
    rw [circleIntegral.integral_smul, circleIntegral_sin_pow_odd_eq_zero hm hg hr0 hr1, smul_zero]
  have hm_cast : (m : ℂ) = 2 * (k : ℂ) + 2 := by push_cast [m]; ring
  have hred := unweighted_and_alt_reduction k g
  refine ⟨?_, ?_⟩
  · rw [hcancel]
    have hcongr1 :
        (∮ t in C(0, r),
          (Complex.sin ((Real.pi : ℂ) * t / (2 * (k : ℂ) + 2))) ^ (-(2 * (g : ℤ))) /
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) =
          ∮ t in C(0, r),
            (-(1 / 2 : ℂ) * (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ))) +
              (1 / (2 * Complex.I * (m : ℂ))) *
                (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
                  Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g + 1))) -
              (1 / (2 * Complex.I * (m : ℂ))) *
                ∑ n ∈ Finset.Icc 1 (m - 1),
                  Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
                    (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                      (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                        Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2)) := by
      refine circleIntegral.integral_congr hr0.le fun t ht => ?_
      have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall ht
      have ht0 : t ≠ 0 := by
        intro h0; rw [h0, Metric.mem_sphere, dist_self] at ht; linarith
      obtain ⟨hsin1, hsinm, hexp⟩ := sin_pi_t_ne_zero hm hr1 ht_mem ht0
      have hne := sin_sq_ne_of_closedBall hm hr1 ht_mem
      have hpf := partial_fraction_cosec m hm ((Real.pi : ℂ) * t / (m : ℂ)) hsinm
        (by rw [mul_div_cancel₀ _ hm0]; exact hsin1) hne
      rw [mul_div_cancel₀ _ hm0] at hpf
      have hce := hcot_exp t hexp hsin1
      rw [div_eq_mul_inv, hm_cast, hce, ← hm_cast]
      have hcot_sub : (m : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)) =
          Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) / Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) -
            ∑ n ∈ Finset.Icc 1 (m - 1),
              (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) * Complex.cos ((Real.pi : ℂ) * t / (m : ℂ))) /
                (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                  Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2) := by
        rw [hpf]
        ring
      have hpow_z : (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ))) =
          (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g))⁻¹ := by
        rw [zpow_neg, show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      have hpow_split : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g) =
          Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
            Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) := by
        rw [← pow_succ]; congr 1; omega
      have hmul_sum :
          ((Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ)))) *
              ∑ n ∈ Finset.Icc 1 (m - 1),
                (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) * Complex.cos ((Real.pi : ℂ) * t / (m : ℂ))) /
                  (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                    Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2) =
            ∑ n ∈ Finset.Icc 1 (m - 1),
              Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
                (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                  (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                    Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hdiff_ne : Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
            Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2 ≠ 0 := sub_ne_zero.2 (hne n hn).symm
        rw [hpow_z, hpow_split]
        field_simp [hsinm, pow_ne_zero (2 * g - 1) hsinm, hdiff_ne]
      have hmul_cot :
          ((Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ)))) *
              (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) / Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) =
            Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
              Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g + 1) := by
        rw [hpow_z, pow_succ]
        field_simp [pow_ne_zero (2 * g) hsinm, hsinm]
      calc
        ((Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ)))) *
            (-(1 / 2) + (1 / (2 * Complex.I)) *
              (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))
        _ = -(1 / 2 : ℂ) * (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ))) +
              (1 / (2 * Complex.I * (m : ℂ))) *
                (((Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ)))) *
                  ((m : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))) := by
              field_simp [h2I, hm0]
        _ = _ := by
              rw [hcot_sub, mul_sub, hmul_cot, hmul_sum]
              ring
    rw [hcongr1]
    have hsum_int : CircleIntegrable (fun t =>
        (1 / (2 * Complex.I * (m : ℂ))) *
          ∑ n ∈ Finset.Icc 1 (m - 1),
            Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
              (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                  Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))) 0 r := by
      refine ContinuousOn.circleIntegrable hr0.le ?_
      intro t ht
      have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall ht
      have ht0 : t ≠ 0 := by intro h0; rw [h0, Metric.mem_sphere, dist_self] at ht; linarith
      have hsin_ne : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 :=
        (sin_pi_t_ne_zero hm hr1 ht_mem ht0).2.1
      refine ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const ?_)
      refine tendsto_finsetSum _ fun n hn => ?_
      have hdiff_ne : Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
          Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2 ≠ 0 :=
        sub_ne_zero.2 (sin_sq_ne_of_closedBall hm hr1 ht_mem n hn).symm
      exact ContinuousAt.div (by fun_prop) (by fun_prop)
        (mul_ne_zero (pow_ne_zero _ hsin_ne) hdiff_ne)
    have hec_int : CircleIntegrable (fun t =>
        -(1 / 2 : ℂ) * (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ))) +
        (1 / (2 * Complex.I * (m : ℂ))) *
          (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
            Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g + 1))) 0 r :=
      heven_int.add hcot_int
    rw [circleIntegral.integral_sub hec_int hsum_int,
      circleIntegral.integral_add heven_int hcot_int, heven_zero, hcot_zero, add_zero, zero_sub]
    simp_rw [← smul_eq_mul (1 / (2 * Complex.I * (m : ℂ)))]
    rw [circleIntegral.integral_smul, circleIntegral.integral_fun_sum hpiece_int]
    have hsum_val :
        (∑ n ∈ Finset.Icc 1 (m - 1),
          ∮ t in C(0, r),
            Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
              (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                  Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))) =
          2 * Complex.I * (m : ℂ) * (OMA.S_mo_418999.cosecEvenSum m g : ℂ) := by
      rw [Finset.sum_congr rfl hterm_integral, ← Finset.mul_sum]
      congr 1
      simp only [OMA.S_mo_418999.cosecEvenSum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Complex.ofReal_zpow, Complex.ofReal_sin, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [hsum_val, smul_eq_mul]
    have hneg_val : -(1 / (2 * Complex.I * (m : ℂ)) *
        (2 * Complex.I * (m : ℂ) * (OMA.S_mo_418999.cosecEvenSum m g : ℂ))) =
        -(OMA.S_mo_418999.cosecEvenSum m g : ℂ) := by
      field_simp [h2Im]
    rw [hneg_val, sub_neg_eq_add, hred.1]
    push_cast [m]
    ring
  · rw [hcancel]
    have hcongr2 :
        (∮ t in C(0, r),
          (Complex.sin ((Real.pi : ℂ) * t / (2 * (k : ℂ) + 2))) ^ (-(2 * (g : ℤ))) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * t) /
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) =
          ∮ t in C(0, r),
            (1 / (2 * Complex.I * (m : ℂ))) *
              (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
                Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g + 1)) -
              (1 / (2 * Complex.I * (m : ℂ))) *
                ∑ n ∈ Finset.Icc 1 (m - 1),
                  (-1 : ℂ) ^ n *
                    (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
                      (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                        (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                          Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))) := by
      refine circleIntegral.integral_congr hr0.le fun t ht => ?_
      have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall ht
      have ht0 : t ≠ 0 := by
        intro h0; rw [h0, Metric.mem_sphere, dist_self] at ht; linarith
      obtain ⟨hsin1, hsinm, hexp⟩ := sin_pi_t_ne_zero hm hr1 ht_mem ht0
      have hne := sin_sq_ne_of_closedBall hm hr1 ht_mem
      have hm1 : m - 1 = 2 * k + 1 := by omega
      have hpf := partial_fraction_alt k ((Real.pi : ℂ) * t / (m : ℂ)) hsinm
        (by rw [← hm_cast, mul_div_cancel₀ _ hm0]; exact hsin1)
        (by intro n hn; rw [← hm_cast]; exact hne n (by rw [hm1]; exact hn))
      rw [← hm_cast, mul_div_cancel₀ _ hm0, ← hm1] at hpf
      have hsin_sub : (m : ℂ) / Complex.sin ((Real.pi : ℂ) * t) =
          Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) / Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) -
            ∑ n ∈ Finset.Icc 1 (m - 1),
              (-1 : ℂ) ^ n * (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) *
                Complex.cos ((Real.pi : ℂ) * t / (m : ℂ))) /
                (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                  Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2) := by
        rw [hpf]
        ring
      have ha := halt_exp t hexp hsin1
      have hpow_z : (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ))) =
          (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g))⁻¹ := by
        rw [zpow_neg, show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      have hpow_split : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g) =
          Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
            Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) := by
        rw [← pow_succ]; congr 1; omega
      have hmul_sum :
          ((Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ)))) *
              ∑ n ∈ Finset.Icc 1 (m - 1),
                (-1 : ℂ) ^ n * (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) *
                  Complex.cos ((Real.pi : ℂ) * t / (m : ℂ))) /
                  (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                    Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2) =
            ∑ n ∈ Finset.Icc 1 (m - 1),
              (-1 : ℂ) ^ n * (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
                (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                  (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                    Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hdiff_ne : Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
            Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2 ≠ 0 := sub_ne_zero.2 (hne n hn).symm
        rw [hpow_z, hpow_split]
        field_simp [hsinm, pow_ne_zero (2 * g - 1) hsinm, hdiff_ne]
      have hmul_cot :
          ((Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ)))) *
              (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) / Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) =
            Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
              Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g + 1) := by
        rw [hpow_z, pow_succ]
        field_simp [pow_ne_zero (2 * g) hsinm, hsinm]
      calc
        (Complex.sin ((Real.pi : ℂ) * t / (2 * (k : ℂ) + 2))) ^ (-(2 * (g : ℤ))) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * t) /
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)
        _ = (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ))) *
              (Complex.exp ((Real.pi : ℂ) * Complex.I * t) /
                (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) := by
              rw [← hm_cast]; ring
        _ = (1 / (2 * Complex.I * (m : ℂ))) *
              ((Complex.sin ((Real.pi : ℂ) * t / (m : ℂ))) ^ (-(2 * (g : ℤ))) *
                ((m : ℂ) / Complex.sin ((Real.pi : ℂ) * t))) := by
              rw [ha]
              field_simp [h2I, hm0, hsin1]
        _ = _ := by
              rw [hsin_sub, mul_sub, hmul_cot, hmul_sum]
              ring
    rw [hcongr2]
    have hpiece_alt_int : ∀ n ∈ Finset.Icc 1 (m - 1),
        CircleIntegrable (fun t =>
          (-1 : ℂ) ^ n *
            (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
              (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                  Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2)))) 0 r := by
      intro n hn
      exact (hpiece_int n hn).const_smul
    have hsum_alt_int : CircleIntegrable (fun t =>
        (1 / (2 * Complex.I * (m : ℂ))) *
          ∑ n ∈ Finset.Icc 1 (m - 1),
            (-1 : ℂ) ^ n *
              (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
                (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                  (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                    Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2)))) 0 r := by
      refine ContinuousOn.circleIntegrable hr0.le ?_
      intro t ht
      have ht_mem : t ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall ht
      have ht0 : t ≠ 0 := by intro h0; rw [h0, Metric.mem_sphere, dist_self] at ht; linarith
      have hsin_ne : Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ≠ 0 :=
        (sin_pi_t_ne_zero hm hr1 ht_mem ht0).2.1
      refine ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const ?_)
      refine tendsto_finsetSum _ fun n hn => ?_
      have hdiff_ne : Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
          Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2 ≠ 0 :=
        sub_ne_zero.2 (sin_sq_ne_of_closedBall hm hr1 ht_mem n hn).symm
      exact ContinuousAt.mul continuousAt_const (ContinuousAt.div (by fun_prop) (by fun_prop)
        (mul_ne_zero (pow_ne_zero _ hsin_ne) hdiff_ne))
    rw [circleIntegral.integral_sub hcot_int hsum_alt_int, hcot_zero, zero_sub]
    simp_rw [← smul_eq_mul (1 / (2 * Complex.I * (m : ℂ)))]
    rw [circleIntegral.integral_smul, circleIntegral.integral_fun_sum hpiece_alt_int]
    have hterm_alt : ∀ n ∈ Finset.Icc 1 (m - 1),
        (∮ t in C(0, r),
          (-1 : ℂ) ^ n *
            (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
              (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                  Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2)))) =
          2 * Complex.I * (m : ℂ) *
            ((-1 : ℂ) ^ n *
              (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ))) ^ (-(2 * (g : ℤ)))) := by
      intro n hn
      simp_rw [← smul_eq_mul ((-1 : ℂ) ^ n)]
      rw [circleIntegral.integral_smul, hterm_integral n hn, smul_eq_mul]
      ring
    have hsum_alt_val :
        (∑ n ∈ Finset.Icc 1 (m - 1),
          ∮ t in C(0, r),
            (-1 : ℂ) ^ n *
              (Complex.cos ((Real.pi : ℂ) * t / (m : ℂ)) /
                (Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ (2 * g - 1) *
                  (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 -
                    Complex.sin ((Real.pi : ℂ) * t / (m : ℂ)) ^ 2)))) =
          2 * Complex.I * (m : ℂ) *
            ((-1 : ℂ) ^ (k + 1) + (OMA.S_mo_418999.alternatingSum k g : ℂ)) := by
      rw [Finset.sum_congr rfl hterm_alt, ← Finset.mul_sum]
      congr 1
      have h1 : (OMA.S_mo_418999.alternatingSum k g : ℂ) =
          ((2 * OMA.S_mo_418999.cosecEvenSum (k + 1) g -
            OMA.S_mo_418999.cosecEvenSum m g - (-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
        rw [hred.2]
      have h2 : ((-1 : ℂ) ^ (k + 1) + (OMA.S_mo_418999.alternatingSum k g : ℂ)) =
          ((2 * OMA.S_mo_418999.cosecEvenSum (k + 1) g -
            OMA.S_mo_418999.cosecEvenSum m g : ℝ) : ℂ) := by
        rw [h1]
        push_cast
        ring
      -- Even simpler: direct reduction of complex sum to real sum via ofReal
      have hreal_alt :
          ∑ n ∈ Finset.Icc 1 (m - 1),
            (-1 : ℝ) ^ n * (Real.sin ((n : ℝ) * Real.pi / (m : ℝ))) ^ (-(2 * (g : ℤ))) =
          (-1 : ℝ) ^ (k + 1) + OMA.S_mo_418999.alternatingSum k g := by
        have hm1 : m - 1 = 2 * k + 1 := by omega
        rw [hm1]
        have hsplit_r : ∀ (w : ℕ → ℝ),
            ∑ n ∈ Finset.Icc 1 (2 * k + 1), w n =
              (∑ n ∈ Finset.Icc 1 k, w n) + w (k + 1) +
                ∑ n ∈ Finset.Icc (k + 2) (2 * k + 1), w n := by
          intro w
          have ha : Finset.Icc 1 (2 * k + 1) =
              Finset.Icc 1 (k + 1) ∪ Finset.Icc (k + 2) (2 * k + 1) := by
            ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hd : Disjoint (Finset.Icc 1 (k + 1)) (Finset.Icc (k + 2) (2 * k + 1)) := by
            rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          have hb : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
          rw [ha, Finset.sum_union hd, hb, Finset.sum_insert hnot]
          ring
        rw [hsplit_r]
        have hmid : (-1 : ℝ) ^ (k + 1) *
            (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ))) ^ (-(2 * (g : ℤ))) =
            (-1 : ℝ) ^ (k + 1) := by
          have harg : ((k + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ) = Real.pi / 2 := by
            have hm_eq : (m : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast [m]; ring
            rw [hm_eq]; push_cast; field_simp
          rw [harg, Real.sin_pi_div_two, one_zpow, mul_one]
        have hupper :
            ∑ n ∈ Finset.Icc (k + 2) (2 * k + 1),
              (-1 : ℝ) ^ n * (Real.sin ((n : ℝ) * Real.pi / (m : ℝ))) ^ (-(2 * (g : ℤ))) =
            ∑ n ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ n * (Real.sin ((n : ℝ) * Real.pi / (m : ℝ))) ^ (-(2 * (g : ℤ))) := by
          refine Finset.sum_bij (fun n _ => m - n) ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
          · intro n hn; simp only [Finset.mem_Icc] at hn
            exact ⟨m - n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
          · intro n hn
            simp only [Finset.mem_Icc] at hn
            have hpar : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (m - n) := by
              have hm_eq : m - n + 2 * n = m + n := by omega
              have hA : (-1 : ℝ) ^ (m - n) = (-1 : ℝ) ^ (m - n) * (-1 : ℝ) ^ (2 * n) := by
                simp [pow_mul]
              have hB : (-1 : ℝ) ^ (m + n) = (-1 : ℝ) ^ n := by
                have : m + n = 2 * (k + 1) + n := by omega
                rw [this, pow_add, pow_mul]; norm_num
              rw [hA, ← pow_add, hm_eq, hB]
            have harg : (n : ℝ) * Real.pi / (m : ℝ) =
                Real.pi - ((m - n : ℕ) : ℝ) * Real.pi / (m : ℝ) := by
              have hm0r : (m : ℝ) ≠ 0 := by positivity
              rw [Nat.cast_sub (by omega : n ≤ m)]
              field_simp [hm0r]
              ring
            rw [hpar, harg, Real.sin_pi_sub]
        rw [hmid, hupper]
        change (∑ n ∈ Finset.Icc 1 k, _) + (-1 : ℝ) ^ (k + 1) + (∑ n ∈ Finset.Icc 1 k, _) =
          (-1 : ℝ) ^ (k + 1) +
            ∑ n ∈ Finset.Icc 1 k, 2 * (-1 : ℝ) ^ n *
              (Real.sin ((n : ℝ) * Real.pi / (2 * (k : ℝ) + 2))) ^ (-(2 * (g : ℤ)))
        have h2 : ∑ n ∈ Finset.Icc 1 k, 2 * (-1 : ℝ) ^ n *
              (Real.sin ((n : ℝ) * Real.pi / (2 * (k : ℝ) + 2))) ^ (-(2 * (g : ℤ))) =
            2 * ∑ n ∈ Finset.Icc 1 k, (-1 : ℝ) ^ n *
              (Real.sin ((n : ℝ) * Real.pi / (m : ℝ))) ^ (-(2 * (g : ℤ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          have : (2 * (k : ℝ) + 2) = (m : ℝ) := by push_cast [m]; ring
          rw [this]
          ring
        linarith
      have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hreal_alt
      simp only [Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zpow, Complex.ofReal_sin,
        Complex.ofReal_div, Complex.ofReal_natCast] at hcast
      exact hcast
    rw [hsum_alt_val, smul_eq_mul]
    have hneg_val : -(1 / (2 * Complex.I * (m : ℂ)) *
        (2 * Complex.I * (m : ℂ) *
          ((-1 : ℂ) ^ (k + 1) + (OMA.S_mo_418999.alternatingSum k g : ℂ)))) =
        -((-1 : ℂ) ^ (k + 1) + (OMA.S_mo_418999.alternatingSum k g : ℂ)) := by
      field_simp [h2Im]
    rw [hneg_val]
    ring

end OMA.P_mo_418999

theorem OMA.solution : type_of% @OMA.S_mo_418999.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k g hg r hr0 hr1
    exact OMA.P_mo_418999.residue_formulas hg hr0 hr1
  · intro k g
    exact OMA.P_mo_418999.unweighted_and_alt_reduction k g
  · intro m hm
    exact OMA.P_mo_418999.cosec_g1_g2 m hm
  · intro m hm z hsz hsmz hne
    exact OMA.P_mo_418999.partial_fraction_cosec m hm z hsz hsmz hne
  · intro k z hsz hsmz hne
    exact OMA.P_mo_418999.partial_fraction_alt k z hsz hsmz hne
