import OMAStatements.S_mo_508309

namespace MO508309

open Polynomial OMA.S_mo_508309

noncomputable def poly : ℤ[X] := (X - C 1) * (X ^ 2 - C 3)

theorem poly_monic : poly.Monic :=
  (monic_X_sub_C 1).mul (monic_X_pow_sub_C 3 (by norm_num))

theorem poly_degree : poly.natDegree = 3 := by
  unfold poly
  rw [(monic_X_sub_C 1).natDegree_mul (monic_X_pow_sub_C 3 (by norm_num)),
    natDegree_X_sub_C, natDegree_X_pow_sub_C]

def term : ℕ → ℤ
  | 0 => 1
  | j + 1 => 3 * term j + 1

theorem term_pos (j : ℕ) : 1 ≤ term j := by
  induction j with
  | zero => simp [term]
  | succ j ih => simp only [term]; omega

theorem denom : (↑(denomPoly poly 0) : PowerSeries ℚ) =
    1 - PowerSeries.X ^ 1 - PowerSeries.C 3 * PowerSeries.X ^ 2 +
      PowerSeries.C 3 * PowerSeries.X ^ 3 := by
  have hpoly : poly = X ^ 3 - X ^ 2 - C 3 * X + C 3 := by
    simp only [poly, map_one]
    ring
  rw [denomPoly, poly_degree, hpoly]
  norm_num [Finset.sum_range_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_add,
    Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow]
  have hC : PowerSeries.C (3 : ℚ) = 3 := map_ofNat PowerSeries.C 3
  have hcast : ((3 : ℚ[X]) : PowerSeries ℚ) = 3 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 3
  rw [hC, hcast]
  ring

-- After removing the initial X cubed, the coefficients occur in equal pairs.
noncomputable def series : PowerSeries ℚ := PowerSeries.mk fun n => (term (n / 2) : ℚ)

theorem series_mul : (↑(denomPoly poly 0) : PowerSeries ℚ) * series = 1 := by
  rw [denom]
  simp only [add_mul, sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one, series, PowerSeries.coeff_mk]
  by_cases h : n % 2 = 0
  · by_cases hn : n = 0
    · subst n
      norm_num [term]
    · by_cases hn₂ : n = 2
      · subst n
        norm_num [term]
      · let j := (n - 4) / 2
        have hj : n = 2 * j + 4 := by dsimp [j]; omega
        have h₀ : n / 2 = j + 2 := by omega
        have h₁ : (n - 1) / 2 = j + 1 := by omega
        have h₂ : (n - 2) / 2 = j + 1 := by omega
        have h₃ : (n - 3) / 2 = j := by omega
        simp only [if_neg hn, if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
          if_pos (show 3 ≤ n by omega), h₀, h₁, h₂, h₃, term, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_one]
        ring
  · by_cases hn : n = 1
    · subst n
      norm_num [term]
    · have h₁ : (n - 1) / 2 = n / 2 := by omega
      have h₂ : (n - 3) / 2 = (n - 2) / 2 := by omega
      simp only [if_neg (show n ≠ 0 by omega), if_pos (show 1 ≤ n by omega),
        if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), h₁, h₂]
      ring

theorem series_inv : (↑(denomPoly poly 0) : PowerSeries ℚ)⁻¹ = series := by
  symm
  apply (PowerSeries.eq_inv_iff_mul_eq_one ?_).2
  · simpa only [mul_comm] using series_mul
  · rw [denom]
    norm_num

theorem coeff_pair (j : ℕ) :
    a poly 0 (2 * j + 3) = (term j : ℚ) ∧ a poly 0 (2 * j + 4) = (term j : ℚ) := by
  unfold a
  rw [poly_degree, series_inv, show 2 * j + 4 = (2 * j + 1) + 3 by omega]
  simp only [PowerSeries.coeff_X_pow_mul, series, PowerSeries.coeff_mk,
    show (2 * j) / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, and_self]


def divisor (x : ℤ) : ℤ := (x - 1) * (x ^ 2 - 3)

def oddRem (s x : ℤ) : ℤ := s * x ^ 2 + (2 * s + 1) * x - 3 * s

def evenRem (s x : ℤ) : ℤ := (3 * s + 1) * x ^ 2 - 3 * s

-- These are the remainders after truncating the formal series at the digit in question.
theorem division_pair (x : ℤ) (j : ℕ) :
    (∃ q : ℤ, x ^ (2 * j + 3) = divisor x * (term j + q * x) + oddRem (term j) x) ∧
    (∃ q : ℤ, x ^ (2 * j + 4) = divisor x * (term j + q * x) + evenRem (term j) x) := by
  have advance (j : ℕ) (q : ℤ)
      (h : x ^ (2 * j + 3) = divisor x * (term j + q * x) + oddRem (term j) x) :
      x ^ (2 * j + 4) = divisor x * (term j + (term j + q * x) * x) +
        evenRem (term j) x := by
    rw [show 2 * j + 4 = (2 * j + 3) + 1 by omega, pow_succ, h]
    unfold divisor oddRem evenRem
    ring
  induction j with
  | zero =>
    have h : x ^ (2 * 0 + 3) = divisor x * (term 0 + 0 * x) + oddRem (term 0) x := by
      simp [divisor, oddRem, term]
      ring
    exact ⟨⟨0, h⟩, ⟨_, advance 0 0 h⟩⟩
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih.2
    have h : x ^ (2 * (j + 1) + 3) =
        divisor x * (term (j + 1) + (term j + q * x) * x) + oddRem (term (j + 1)) x := by
      rw [show 2 * (j + 1) + 3 = (2 * j + 4) + 1 by omega, pow_succ, hq]
      simp only [term, divisor, oddRem, evenRem]
      ring
    exact ⟨⟨_, h⟩, ⟨_, advance (j + 1) _ h⟩⟩

theorem digit_of_remainder (n k : ℕ) (s q r t : ℤ)
    (hn : 3 ≤ (n : ℤ))
    (h : (n : ℤ) ^ k = divisor n * (s + q * n) + r)
    (hlo : divisor n * t ≤ r) (hhi : r < divisor n * (t + 1))
    (hs : 0 ≤ s + t) (hst : s + t < (n : ℤ)) :
    digit poly 0 k n = s + t := by
  have hd : 0 < divisor n := by
    unfold divisor
    apply mul_pos (by omega)
    nlinarith [sq_nonneg ((n : ℤ) - 3)]
  have hfloor : ⌊(n : ℚ) ^ k / (divisor n : ℚ)⌋ = s + q * n + t := by
    have hd' : (0 : ℚ) < (divisor n : ℚ) := by exact_mod_cast hd
    apply Int.floor_eq_iff.mpr
    constructor
    · apply (le_div_iff₀ hd').2
      exact_mod_cast (show (s + q * n + t) * divisor n ≤ (n : ℤ) ^ k by
        rw [h]
        linarith only [hlo])
    · apply (div_lt_iff₀ hd').2
      exact_mod_cast (show (n : ℤ) ^ k < (s + q * n + t + 1) * divisor n by
        rw [h]
        linarith only [hhi])
  unfold digit
  simp only [add_zero, poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  change ⌊(n : ℚ) ^ k / (divisor n : ℚ)⌋ % (n : ℤ) = s + t
  rw [hfloor, show s + q * n + t = (s + t) + q * n by ring,
    Int.add_mul_emod_self_right, Int.emod_eq_of_lt hs hst]

theorem odd_good (j n : ℕ) (hn : term j + 3 ≤ (n : ℤ)) :
    digit poly 0 (2 * j + 3) n = term j := by
  obtain ⟨q, hq⟩ := (division_pair n j).1
  have hs := term_pos j
  have hx : 3 ≤ (n : ℤ) := by omega
  have hlo : 0 ≤ oddRem (term j) n := by
    calc
      0 ≤ term j * ((n : ℤ) ^ 2 - 3) + (2 * term j + 1) * n := by
        apply add_nonneg (mul_nonneg (by omega) (by nlinarith [sq_nonneg ((n : ℤ) - 3)]))
        exact mul_nonneg (by omega) (by omega)
      _ = oddRem (term j) n := by unfold oddRem; ring
  have hhi : oddRem (term j) n < divisor n := by
    have hdiff : divisor n - oddRem (term j) n =
        ((n : ℤ) - term j - 3) * n ^ 2 + 2 * ((n : ℤ) - term j - 2) * n +
          3 * (term j + 1) := by unfold divisor oddRem; ring
    have h₁ : 0 ≤ ((n : ℤ) - term j - 3) * n ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
    have h₂ : 0 ≤ 2 * ((n : ℤ) - term j - 2) * n := mul_nonneg (by omega) (by omega)
    omega
  simpa using digit_of_remainder n (2 * j + 3) (term j) q _ 0 hx hq
    (by simpa using hlo) (by simpa using hhi) (by omega) (by omega)

theorem even_good (j n : ℕ) (hn : 3 * term j + 3 ≤ (n : ℤ)) :
    digit poly 0 (2 * j + 4) n = term j := by
  obtain ⟨q, hq⟩ := (division_pair n j).2
  have hs := term_pos j
  have hx : 3 ≤ (n : ℤ) := by omega
  have hlo : 0 ≤ evenRem (term j) n := by
    calc
      0 ≤ 3 * term j * ((n : ℤ) ^ 2 - 1) + (n : ℤ) ^ 2 := by
        exact add_nonneg (mul_nonneg (by omega) (by nlinarith [sq_nonneg ((n : ℤ) - 3)]))
          (sq_nonneg _)
      _ = evenRem (term j) n := by unfold evenRem; ring
  have hhi : evenRem (term j) n < divisor n := by
    have hdiff : divisor n - evenRem (term j) n =
        ((n : ℤ) - 3 * term j - 3) * n ^ 2 + (n : ℤ) * (n - 3) +
          3 * (term j + 1) := by unfold divisor evenRem; ring
    have h₁ : 0 ≤ ((n : ℤ) - 3 * term j - 3) * n ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
    have h₂ : 0 ≤ (n : ℤ) * (n - 3) := mul_nonneg (by omega) (by omega)
    omega
  simpa using digit_of_remainder n (2 * j + 4) (term j) q _ 0 hx hq
    (by simpa using hlo) (by simpa using hhi) (by omega) (by omega)

theorem odd_bad (j n : ℕ) (hn : (n : ℤ) = term j + 2) :
    digit poly 0 (2 * j + 3) n = term j + 1 := by
  obtain ⟨q, hq⟩ := (division_pair n j).1
  have hs := term_pos j
  have hlo : divisor n ≤ oddRem (term j) n := by
    unfold divisor oddRem
    rw [hn]
    nlinarith [sq_nonneg (term j)]
  have hhi : oddRem (term j) n < divisor n * 2 := by
    have hdiff : divisor n * 2 - oddRem (term j) n =
        (term j + 2) * (term j - 1) * (term j + 3) + 6 + 3 * term j := by
      unfold divisor oddRem
      rw [hn]
      ring
    have hp : 0 ≤ (term j + 2) * (term j - 1) * (term j + 3) := by positivity
    omega
  exact digit_of_remainder n (2 * j + 3) (term j) q _ 1 (by omega) hq
    (by simpa using hlo) hhi (by omega) (by omega)

theorem even_bad (j n : ℕ) (hn : (n : ℤ) = 3 * term j + 2) :
    digit poly 0 (2 * j + 4) n = term j + 1 := by
  obtain ⟨q, hq⟩ := (division_pair n j).2
  have hs := term_pos j
  have hlo : divisor n ≤ evenRem (term j) n := by
    have hdiff : evenRem (term j) n - divisor n = 6 * term j + 3 := by
      unfold divisor evenRem
      rw [hn]
      ring
    omega
  have hhi : evenRem (term j) n < divisor n * 2 := by
    have hdiff : divisor n * 2 - evenRem (term j) n =
        (n : ℤ) * (n - 3) * (n + 2) + 6 + 3 * term j := by
      unfold divisor evenRem
      rw [hn]
      ring
    have hp : 0 ≤ (n : ℤ) * (n - 3) * (n + 2) := by
      exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    omega
  exact digit_of_remainder n (2 * j + 4) (term j) q _ 1 (by omega) hq
    (by simpa using hlo) hhi (by omega) (by omega)

theorem least_of_adjacent (A s t : ℤ) (f : ℕ → ℤ)
    (hA : 0 ≤ A + t - 1)
    (good : ∀ n : ℕ, A + t ≤ (n : ℤ) → f n = s)
    (bad : ∀ n : ℕ, (n : ℤ) = A + t - 1 → f n = s + 1) :
    IsLeast {j : ℤ | ∀ n : ℕ, (A : ℚ) + (j : ℚ) ≤ (n : ℚ) → (f n : ℚ) = (s : ℚ)} t := by
  refine ⟨?_, ?_⟩
  · intro n hn
    exact_mod_cast (good n (by exact_mod_cast hn))
  · intro j hj
    change ∀ n : ℕ, (A : ℚ) + (j : ℚ) ≤ (n : ℚ) → (f n : ℚ) = (s : ℚ) at hj
    by_contra! h
    let n := (A + t - 1).toNat
    have hn : (n : ℤ) = A + t - 1 := Int.toNat_of_nonneg hA
    have heq : f n = s := by
      exact_mod_cast (hj n (by exact_mod_cast (show A + j ≤ (n : ℤ) by omega)))
    have hfail := bad n hn
    omega

def offset (k : ℕ) : ℤ := if k % 2 = 1 then 3 else 2

theorem offset_odd (j : ℕ) : offset (2 * j + 3) = 3 := by
  simp [offset, show (2 * j + 3) % 2 = 1 by omega]

theorem offset_even (j : ℕ) : offset (2 * j + 4) = 2 := by
  simp [offset]

theorem index_pair {k : ℕ} (hk : 3 ≤ k) : ∃ j : ℕ, k = 2 * j + 3 ∨ k = 2 * j + 4 := by
  exact ⟨(k - 3) / 2, by omega⟩

end MO508309

open MO508309 OMA.S_mo_508309 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508309.main) := by
  intro h
  have hpos : ∀ᶠ k in atTop, 0 < a poly 0 k := by
    refine Filter.eventually_atTop.mpr ⟨3, ?_⟩
    intro k hk
    obtain ⟨j, rfl | rfl⟩ := index_pair hk
    · rw [(coeff_pair j).1]
      exact_mod_cast (show (0 : ℤ) < term j by have := term_pos j; omega)
    · rw [(coeff_pair j).2]
      exact_mod_cast (show (0 : ℤ) < term j by have := term_pos j; omega)
  have hleast : ∀ᶠ k in atTop,
      IsLeast {j : ℤ | ∀ n : ℕ, a poly 0 (k + 1) + (j : ℚ) ≤ (n : ℚ) →
        (digit poly 0 k n : ℚ) = a poly 0 k} (offset k) := by
    refine Filter.eventually_atTop.mpr ⟨3, ?_⟩
    intro k hk
    obtain ⟨j, rfl | rfl⟩ := index_pair hk
    · rw [show (2 * j + 3) + 1 = 2 * j + 4 by omega, (coeff_pair j).1,
        (coeff_pair j).2, offset_odd]
      apply least_of_adjacent
      · have := term_pos j
        omega
      · exact odd_good j
      · intro n hn
        exact odd_bad j n (by omega)
    · rw [show (2 * j + 4) + 1 = 2 * (j + 1) + 3 by omega, (coeff_pair (j + 1)).1,
        (coeff_pair j).2, offset_even]
      apply least_of_adjacent
      · have := term_pos (j + 1)
        omega
      · intro n hn
        exact even_good j n (by simpa [term, add_assoc] using hn)
      · intro n hn
        exact even_bad j n (by simp only [term] at hn; omega)
  obtain ⟨L, hL⟩ := h poly 0 poly_monic hpos offset hleast
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (1 / 2) (by norm_num)
  have h₁ := hN (2 * N + 3) (by omega)
  have h₂ := hN (2 * N + 4) (by omega)
  rw [offset_odd, Real.dist_eq] at h₁
  rw [offset_even, Real.dist_eq] at h₂
  norm_num at h₁ h₂
  linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₂).1]
