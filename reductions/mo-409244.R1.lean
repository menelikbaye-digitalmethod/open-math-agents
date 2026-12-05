import OMAStatements.S_mo_409244

/-!
For a base `a` which is not a proper power, consider `x = exp ((log a)^2)`.
A solution of the original equation gives a positive power of `x` equal to
a natural number. Conversely, every such power produces a solution by
raising the base to a suitable power.

For irrational algebraic integers this condition can be read off the
absolute values of the roots of the minimal polynomial. If `x` is an integer,
the base of its primitive-power decomposition must differ from `a`.

Original question by Martin, https://mathoverflow.net/questions/409244.
The exclusion of integral exponentials at positive integers adapts the
published proof of Bugeaud01.waldschmidt.R1.H2 by @jaredwilder, using
Mathlib's Lindemann–Weierstrass polynomial estimate. Reduction by @UlteriorAI.
-/

-- Uses note #584635

namespace OMA.R_mo_409244_R1

open Polynomial Real

/-- The integer-value case, after extracting all proper powers on both sides. -/
def H1 : Prop :=
  ∀ a b : ℕ, 2 < a → (∀ c d : ℕ, 1 < d → a ≠ c ^ d) →
    1 < b → (∀ c d : ℕ, 1 < d → b ≠ c ^ d) → a ≠ b →
    ∀ j : ℕ, 0 < j → Real.log a ^ 2 ≠ (j : ℝ) * Real.log b

/-- An irrational algebraic integer of this form has a conjugate of different
modulus. The explicit bound at base two handles degrees dividing eight. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 < a → (∀ b j : ℕ, 1 < j → a ≠ b ^ j) →
    let x := Real.exp (Real.log a ^ 2)
    Irrational x → IsIntegral ℤ (x : ℂ) →
      (a = 2 → ¬ (minpoly ℤ (x : ℂ)).natDegree ∣ 8) →
      ∃ z ∈ (minpoly ℤ (x : ℂ)).aroots ℂ, ‖z‖ ≠ x

/-- Extract a primitive base by descending through proper powers. -/
theorem exists_primitive_power (a : ℕ) (ha : 1 < a) :
    ∃ b j : ℕ, (1 < b ∧ ∀ c d : ℕ, 1 < d → b ≠ c ^ d) ∧ 0 < j ∧ a = b ^ j := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hp : (1 < a ∧ ∀ c d : ℕ, 1 < d → a ≠ c ^ d)
    · exact ⟨a, 1, hp, by decide, (pow_one a).symm⟩
    obtain ⟨c, d, hd, hcd⟩ : ∃ c d : ℕ, 1 < d ∧ a = c ^ d := by
      simpa [ha] using hp
    have hc : 1 < c := by
      by_contra! h
      have := pow_le_one₀ (Nat.zero_le c) h (n := d)
      omega
    obtain ⟨b, j, hb, hj, hcb⟩ := ih c (hcd ▸ lt_self_pow₀ hc hd) hc
    exact ⟨b, j * d, hb, Nat.mul_pos hj (by omega), by rw [hcd, hcb, pow_mul]⟩

-- Once the bound is smaller than one, the integer discrepancy vanishes.
-- The prime p then divides s * m, although it divides neither factor.
open Filter in
private lemma exp_nat_ne_nat {j m : ℕ} (hj : 0 < j) (hm : 0 < m) :
    exp j ≠ (m : ℝ) := by
  intro he
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx
    (X - C (j : ℤ)) (by simp; omega)
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop 1 c 1).eventually (gt_mem_nhds one_pos))
  obtain ⟨p, _, hp⟩ := Nat.exists_infinite_primes (K + j + m + 1)
  obtain ⟨s, hs, g, -, h⟩ := hc p (by simp; omega) hp
  have e : Complex.exp ((j : ℤ) : ℂ) = m := by
    rw [show ((j : ℤ) : ℂ) = ((j : ℝ) : ℂ) by simp, ← Complex.ofReal_exp, he]; simp
  have h₁ := h (r := ((j : ℤ) : ℂ)) (by rw [aroots_X_sub_C]; simp)
  rw [e, show aeval ((j : ℤ) : ℂ) g = ((g.eval (j : ℤ) : ℤ) : ℂ) by
    simpa using aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (j : ℤ) g] at h₁
  have h₂ : ‖((s * (m : ℤ) - p * g.eval (j : ℤ) : ℤ) : ℂ)‖ < 1 := by
    push_cast
    simp only [zsmul_eq_mul, nsmul_eq_mul] at h₁
    exact h₁.trans_lt (by simpa using hK p (by omega))
  rw [Complex.norm_intCast] at h₂
  have hz := Int.abs_lt_one_iff.1 (by exact_mod_cast h₂)
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd ⟨_, sub_eq_zero.1 hz⟩ with h | h
  · exact hs h
  · have := Nat.le_of_dvd hm (Int.natCast_dvd_natCast.mp h)
    omega

private lemma one_lt_value {a : ℕ} (ha : 1 < a) : 1 < exp (log a ^ 2) := by
  have h := Real.log_pos (show (1 : ℝ) < a by exact_mod_cast ha)
  exact Real.one_lt_exp_iff.mpr (sq_pos_of_pos h)

private lemma value_two_lt_two : exp (log 2 ^ 2) < 2 := by
  have hpos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlt : log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hsq : log 2 ^ 2 < log 2 := by
    simpa [sq] using mul_lt_mul_of_pos_right hlt hpos
  calc
    exp (log 2 ^ 2) < exp (log 2) := Real.exp_lt_exp.mpr hsq
    _ = 2 := Real.exp_log (by norm_num)

/-- The original exponent at `k = 2` is eight. Squaring the endpoints before
comparing logarithms brings both arguments close enough to one for the
first-order upper and lower bounds for `log`. -/
theorem value_two_pow_eight_bounds : 46 < exp (log 2 ^ 2) ^ 8 ∧ exp (log 2 ^ 2) ^ 8 < 47 := by
  have scale (u : ℝ) (hu : 0 < u) :
      2 * log u = 11 * log 2 + log (u ^ 2 / 2 ^ 11) := by
    rw [Real.log_div (pow_ne_zero _ hu.ne') (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have h46 := scale 46 (by norm_num)
  have h47 := scale 47 (by norm_num)
  have upper := Real.log_le_sub_one_of_pos (by norm_num : 0 < (46 : ℝ) ^ 2 / 2 ^ 11)
  have lower := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (47 : ℝ) ^ 2 / 2 ^ 11)
  have lo : (0.6931 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hi : log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have lo₂ := mul_self_lt_mul_self (by norm_num : 0 ≤ (0.6931 : ℝ)) lo
  have hi₂ := mul_self_lt_mul_self (le_trans (by norm_num : (0 : ℝ) ≤ 0.6931) lo.le) hi
  have hlog : log (exp (log 2 ^ 2) ^ 8) = 8 * log 2 ^ 2 := by simp [Real.log_pow]
  have hx : 0 < exp (log 2 ^ 2) ^ 8 := pow_pos (Real.exp_pos _) _
  constructor
  · apply (Real.log_lt_log_iff (by norm_num) hx).mp
    rw [hlog]
    nlinarith only [h46, upper, lo₂, hi]
  · apply (Real.log_lt_log_iff hx (by norm_num)).mp
    rw [hlog]
    nlinarith only [h47, lower, hi₂, lo]

/-- No power of the normalized value can equal a positive power of its base. -/
theorem value_power_ne_base_power {a t j : ℕ} (ha : 1 < a) (hj : 0 < j) :
    exp (log a ^ 2) ^ t ≠ (a : ℝ) ^ j := by
  intro he
  have hpos := Real.log_pos (show (1 : ℝ) < a by exact_mod_cast ha)
  have hl := congrArg log he
  simp only [Real.log_pow, Real.log_exp] at hl
  have hj' : (t : ℝ) * log a = j := by
    apply (mul_right_inj' hpos.ne').mp
    linear_combination hl
  have ha' := Nat.zero_lt_one.trans ha
  apply exp_nat_ne_nat hj (pow_pos ha' t)
  rw [← hj', ← Real.log_pow, Real.exp_log (pow_pos (by exact_mod_cast ha') _), Nat.cast_pow]

/-- Any positive integral power of the normalized value gives an actual
counterexample, by taking `k = a^t`. -/
theorem counterexample_of_power {a t m : ℕ} (ha : 1 < a) (ht : 0 < t)
    (he : exp (log a ^ 2) ^ t = m) : ¬ (type_of% @OMA.S_mo_409244.main) := by
  intro h
  let k := a ^ t
  have hk : 0 < k := pow_pos (by omega) _
  have hm : 1 < m := by
    exact_mod_cast (he ▸ one_lt_pow₀ (one_lt_value ha) ht.ne' : (1 : ℝ) < m)
  have hl := congrArg log he
  simp only [Real.log_pow, Real.log_exp] at hl
  apply h
  refine ⟨m ^ (2 * k ^ 2 * t), k, one_lt_pow₀ hm (by positivity), hk, ?_⟩
  push_cast
  rw [Real.log_pow, ← hl]
  simp only [k, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  ring

private lemma primitive_integer_power
    (ex : ∃ n k : ℕ, 1 < n ∧ 0 < k ∧
      log n = 2 * (k : ℝ) ^ 2 * log k ^ 2) :
    ∃ a t n : ℕ, (1 < a ∧ ∀ c d : ℕ, 1 < d → a ≠ c ^ d) ∧
      0 < t ∧ exp (log a ^ 2) ^ t = n := by
  obtain ⟨n, k, hn, hk, he⟩ := ex
  have hk' : 1 < k := by
    by_contra! h
    have : k = 1 := by omega
    subst k
    have := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
    have he₀ : log n = 0 := by
      simpa only [Nat.cast_one, Real.log_one, zero_pow (by decide : 2 ≠ 0), mul_zero] using he
    linarith
  obtain ⟨a, j, ha, hj, rfl⟩ := exists_primitive_power k hk'
  refine ⟨a, 2 * (a ^ j) ^ 2 * j ^ 2, n, ha, by positivity, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply Real.log_injOn_pos (show 0 < exp (log a ^ 2) ^ _ from pow_pos (Real.exp_pos _) _) hn'
  simp only [Real.log_pow, Real.log_exp, he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma roots_same_norm_of_power {x : ℝ} (hx : 0 < x) {t n : ℕ}
    (ht : 0 < t) (he : x ^ t = n) :
    IsIntegral ℤ (x : ℂ) ∧ ∀ z ∈ (minpoly ℤ (x : ℂ)).aroots ℂ, ‖z‖ = x := by
  have he' : (x : ℂ) ^ t = n := by exact_mod_cast he
  have hi : IsIntegral ℤ (x : ℂ) := .of_pow ht (he' ▸ isIntegral_natCast n)
  refine ⟨hi, fun z hz => ?_⟩
  have hd : minpoly ℤ (x : ℂ) ∣ X ^ t - C (n : ℤ) :=
    minpoly.isIntegrallyClosed_dvd hi (by simp [he'])
  have hz₀ := (mem_aroots.mp hz).2
  obtain ⟨g, hg⟩ := hd
  have hz₁ : aeval z (X ^ t - C (n : ℤ)) = 0 := by rw [hg, map_mul, hz₀, zero_mul]
  have hz₂ : z ^ t = n := sub_eq_zero.mp (by simpa using hz₁ : z ^ t - (n : ℂ) = 0)
  apply (pow_left_inj₀ (norm_nonneg _) hx.le ht.ne').mp
  simpa [he] using congrArg norm hz₂

private lemma integer_case (h : H1) {a m : ℕ} (ha : 1 < a ∧ ∀ c d : ℕ, 1 < d → a ≠ c ^ d)
    (he : exp (log a ^ 2) = m) : False := by
  have hm : 1 < m := by exact_mod_cast (he ▸ one_lt_value ha.1 : (1 : ℝ) < m)
  obtain ⟨b, j, hb, hj, rfl⟩ := exists_primitive_power m hm
  have ha₂ : 2 < a := by
    by_contra! h
    have : a = 2 := le_antisymm h ha.1
    subst a
    have ht := value_two_lt_two
    norm_num only [Nat.cast_ofNat] at he
    rw [he] at ht
    have : b ^ j < 2 := by exact_mod_cast ht
    omega
  have hl := congrArg log he
  simp only [Real.log_exp, Nat.cast_pow, Real.log_pow] at hl
  by_cases hab : a = b
  · subst b
    exact value_power_ne_base_power ha.1 (t := 1) hj (by simpa using he)
  · exact h a b ha₂ ha.2 hb.1 hb.2 hab j hj hl

/-- The absolute value of the constant coefficient is the product of the
moduli of the conjugates, counted with multiplicity. -/
theorem power_of_equal_moduli {x : ℝ} (hi : IsIntegral ℤ (x : ℂ))
    (hall : ∀ z ∈ (minpoly ℤ (x : ℂ)).aroots ℂ, ‖z‖ = x) :
    x ^ (minpoly ℤ (x : ℂ)).natDegree = ((minpoly ℤ (x : ℂ)).coeff 0).natAbs := by
  let f := minpoly ℤ (x : ℂ)
  let q := f.map (algebraMap ℤ ℂ)
  have hm : q.Monic := (minpoly.monic hi).map _
  have hs := IsAlgClosed.splits q
  have hmap : q.roots.map (fun z : ℂ => ‖z‖) = q.roots.map (fun _ => x) := by
    apply Multiset.map_congr rfl
    exact hall
  calc
    x ^ f.natDegree = x ^ q.roots.card := by
      rw [← hs.natDegree_eq_card_roots]
      rw [(minpoly.monic hi).natDegree_map (algebraMap ℤ ℂ)]
    _ = (q.roots.map (fun z : ℂ => ‖z‖)).prod := by rw [hmap]; simp
    _ = ‖q.roots.prod‖ := (map_multiset_prod (normHom : ℂ →*₀ ℝ) q.roots).symm
    _ = ‖q.coeff 0‖ := by rw [hs.coeff_zero_eq_prod_roots_of_monic hm]; simp
    _ = (f.coeff 0).natAbs := by simp [q, Complex.norm_intCast, Nat.cast_natAbs]

/-- An interval between consecutive integers excludes every divisor of the
exponent as a possible degree when all conjugates have equal modulus. -/
theorem degree_not_dvd_of_between {x : ℝ} {t m : ℕ} (hi : IsIntegral ℤ (x : ℂ))
    (hall : ∀ z ∈ (minpoly ℤ (x : ℂ)).aroots ℂ, ‖z‖ = x)
    (bounds : (m : ℝ) < x ^ t ∧ x ^ t < ((m + 1 : ℕ) : ℝ)) :
    ¬ (minpoly ℤ (x : ℂ)).natDegree ∣ t := by
  rintro ⟨r, hr⟩
  let N := ((minpoly ℤ (x : ℂ)).coeff 0).natAbs
  have he : x ^ t = ((N ^ r : ℕ) : ℝ) := by
    rw [hr, pow_mul, power_of_equal_moduli hi hall, Nat.cast_pow]
  rw [he] at bounds
  have hlo : m < N ^ r := by exact_mod_cast bounds.1
  have hhi : N ^ r < m + 1 := by exact_mod_cast bounds.2
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_409244.main := by
  intro integers conjugates ex
  obtain ⟨a, t, n, ha, ht, he⟩ := primitive_integer_power ex
  by_cases hx : Irrational (exp (log a ^ 2))
  · obtain ⟨hi, hall⟩ := roots_same_norm_of_power (Real.exp_pos _) ht he
    obtain ⟨z, hz, hne⟩ := conjugates a ha.1 ha.2 hx hi (by
      rintro rfl
      apply degree_not_dvd_of_between (m := 46) hi hall
      norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
      exact value_two_pow_eight_bounds)
    exact hne (hall z hz)
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, exp (log a ^ 2) = m := by
      by_contra h
      exact hx (irrational_nrt_of_notint_nrt t n (by exact_mod_cast he) h ht)
    have hpos : (0 : ℤ) < m := by exact_mod_cast (hm ▸ Real.exp_pos _ : (0 : ℝ) < m)
    apply integer_case integers ha (m := m.toNat)
    rw [hm]
    exact_mod_cast (Int.toNat_of_nonneg hpos.le).symm

/-- The two conditions are also necessary. Failure of the conjugate condition
yields an integer power with exponent exactly the degree of the minimal
polynomial, and the lifting argument then gives the original witnesses. -/
theorem criteria_of_solution (solved : type_of% @OMA.S_mo_409244.main) : H1 ∧ H2 := by
  constructor
  · intro a b ha _ hb _ _ j hj he
    apply counterexample_of_power (a := a) (m := b ^ j) (t := 1) (by omega) (by decide) ?_ solved
    have hb₀ : (0 : ℝ) < b := by exact_mod_cast Nat.zero_lt_one.trans hb
    rw [pow_one, he, ← Real.log_pow, Real.exp_log (pow_pos hb₀ _), Nat.cast_pow]
  · intro a ha _ x _ hi _
    by_contra! hall
    exact counterexample_of_power ha (minpoly.natDegree_pos hi) (power_of_equal_moduli hi hall) solved

end OMA.R_mo_409244_R1
