import OMAStatements.S_oeis_a161682

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a161682_R1

open Filter Polynomial

/-- Discriminant of the integral binary cubic form with coefficients `a`, `b`, `c`, `d`. -/
private def discriminant (a b c d : ℤ) : ℤ :=
  b ^ 2 * c ^ 2 + 18 * a * b * c * d - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2

/-- A homogeneous binary cubic form of the given discriminant with no rational linear factor. -/
private def hasForm (p : ℕ) : Prop := ∃ a b c d : ℤ, a ≠ 0 ∧ discriminant a b c d = 12 * (p : ℤ) ∧
  ∀ t : ℚ, (a : ℚ) * t ^ 3 + (b : ℚ) * t ^ 2 + (c : ℚ) * t + (d : ℚ) ≠ 0

private noncomputable def formPrimes (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 36 = 29 ∧ hasForm p)

private def intervalPrimes (N : ℕ) : Finset ℕ :=
  (Finset.Ioc (N / 100) N).filter (fun p => p.Prime ∧ p % 36 = 29)

private theorem congruenceFour {p x y : ℤ} (hp : p % 4 = 1) (h : x ^ 3 - y ^ 2 = p) :
    x % 2 = 1 := by
  have hp' : (p : ZMod 4) = 1 := by
    exact (ZMod.intCast_eq_intCast_iff' p 1 4).2 (by simpa using hp)
  have he : (x : ZMod 4) ^ 3 - (y : ZMod 4) ^ 2 = 1 := by
    simpa only [Int.cast_sub, Int.cast_pow, hp'] using congrArg (fun i : ℤ => (i : ZMod 4)) h
  have facts : ∀ a b : ZMod 4, a ^ 3 - b ^ 2 = 1 → a = 1 ∨ a = 3 := by decide
  rcases facts _ _ he with hx | hx
  · have := (ZMod.intCast_eq_intCast_iff' x 1 4).1 hx
    norm_num at this
    omega
  · have := (ZMod.intCast_eq_intCast_iff' x 3 4).1 hx
    norm_num at this
    omega

private theorem squareModTwo (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  rw [pow_two, Int.mul_emod]
  have hn := Int.emod_nonneg x (by decide : (2 : ℤ) ≠ 0)
  have hl := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 2)
  interval_cases x % 2 <;> norm_num

private theorem squareModFour (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [pow_two, Int.mul_emod]
  have hn := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have hl := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  interval_cases x % 4 <;> norm_num

private theorem intRootImpossible {p : ℕ} {x y r : ℤ} (hp : p.Prime) (hmod : (p : ℤ) % 36 = 29)
    (h : x ^ 3 - y ^ 2 = p) (hr : r ^ 3 - 3 * x * r - 2 * y = 0) : False := by
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hpos : (4 : ℤ) < p := by omega
  have hx := congruenceFour (by omega) h
  let d : ℤ := x - r ^ 2
  have hfactor : 4 * (p : ℤ) = (4 * x - r ^ 2) * d ^ 2 := by
    dsimp [d]
    linear_combination -4 * h + (r ^ 3 - 3 * x * r + 2 * y) * hr
  have hd : d ^ 2 ∣ 4 * (p : ℤ) := ⟨4 * x - r ^ 2, by rw [hfactor, mul_comm]⟩
  have hn : ¬ (p : ℤ) ∣ d := by
    rintro ⟨s, hs⟩
    have hf : (p : ℤ) * (4 - (4 * x - r ^ 2) * p * s ^ 2) = 0 := by
      rw [hs] at hfactor
      linear_combination hfactor
    have hv : (p : ℤ) ∣ 4 := ⟨(4 * x - r ^ 2) * s ^ 2, by
      have hf' := (mul_eq_zero.mp hf).resolve_left (by omega)
      linear_combination hf'⟩
    exact (not_le_of_gt hpos) (Int.le_of_dvd (by decide) hv)
  have hc : IsCoprime (d ^ 2) (p : ℤ) := (hP.coprime_iff_not_dvd.2 hn).pow_right.symm
  have hd4 : d ^ 2 ∣ (4 : ℤ) := hc.dvd_of_dvd_mul_right hd
  have hb := Int.le_of_dvd (by decide : (0 : ℤ) < 4) hd4
  have hd0 : d ≠ 0 := by
    intro hz
    simp [hz] at hfactor
    omega
  have hl : -2 ≤ d := by
    by_contra! hh
    have hh' : d ≤ -3 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -d - 3 by omega) (show 0 ≤ -d + 3 by omega)]
  have hu : d ≤ 2 := by
    by_contra! hh
    have hh' : 3 ≤ d := by omega
    nlinarith [mul_nonneg (show 0 ≤ d - 3 by omega) (show 0 ≤ d + 3 by omega)]
  have hddef : d = x - r ^ 2 := rfl
  have hpar := squareModTwo r
  have hnarrow : d = -2 ∨ d = -1 ∨ d = 1 ∨ d = 2 := by omega
  rcases hnarrow with hd' | hd' | hd' | hd'
  · have hr2 : r % 2 = 1 := by omega
    have hr4 : r ^ 2 % 4 = 1 := by
      rcases squareModFour r with h₀ | h₁
      · omega
      · exact h₁
    have hf := hfactor
    rw [hd'] at hf
    norm_num at hf
    have hlin : (p : ℤ) = 3 * (r ^ 2) + 4 * d := by linarith only [hf, hddef]
    omega
  · have hr2 : r % 2 = 0 := by omega
    let s := r / 2
    have hs : r = 2 * s := by dsimp [s]; omega
    have hf := hfactor
    rw [hd'] at hf
    norm_num at hf
    have hlin : 4 * (p : ℤ) = 3 * r ^ 2 + 4 * d := by linarith only [hf, hddef]
    rw [hs] at hlin
    have heq : (p : ℤ) = 3 * s ^ 2 - 1 := by nlinarith
    rcases squareModFour s with h₀ | h₁ <;> omega
  · have hr2 : r % 2 = 0 := by omega
    let s := r / 2
    have hs : r = 2 * s := by dsimp [s]; omega
    have hf := hfactor
    rw [hd'] at hf
    norm_num at hf
    have hlin : 4 * (p : ℤ) = 3 * r ^ 2 + 4 * d := by linarith only [hf, hddef]
    rw [hs] at hlin
    have heq : (p : ℤ) = 3 * s ^ 2 + 1 := by nlinarith
    omega
  · have hr2 : r % 2 = 1 := by omega
    have hr4 : r ^ 2 % 4 = 1 := by
      rcases squareModFour r with h₀ | h₁
      · omega
      · exact h₁
    have hf := hfactor
    rw [hd'] at hf
    norm_num at hf
    have hlin : (p : ℤ) = 3 * (r ^ 2) + 4 * d := by linarith only [hf, hddef]
    omega

private theorem shift {p x y : ℤ} (hp : p % 9 = 2) (h : x ^ 3 - y ^ 2 = p) :
    ∃ c : ℤ, 9 ∣ c ^ 3 - 3 * x * c - 2 * y := by
  have hp' : (p : ZMod 9) = 2 := by
    exact (ZMod.intCast_eq_intCast_iff' p 2 9).2 (by simpa using hp)
  have he : (x : ZMod 9) ^ 3 - (y : ZMod 9) ^ 2 = 2 := by
    simpa only [Int.cast_sub, Int.cast_pow, hp'] using congrArg (fun i : ℤ => (i : ZMod 9)) h
  have facts : ∀ a b : ZMod 9, a ^ 3 - b ^ 2 = 2 → 3 * a = 0 ∧ (2 * b = 1 ∨ 2 * b = -1) := by decide
  obtain ⟨hx, hy | hy⟩ := facts _ _ he
  · refine ⟨1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).1 ?_⟩
    push_cast
    simp [hx, hy]
  · refine ⟨-1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).1 ?_⟩
    push_cast
    norm_num [hx, hy]

private theorem rationalRootImpossible {p : ℕ} {x y : ℤ} (hp : p.Prime)
    (hmod : (p : ℤ) % 36 = 29) (h : x ^ 3 - y ^ 2 = p) (r : ℚ) :
    r ^ 3 - 3 * (x : ℚ) * r - 2 * (y : ℚ) ≠ 0 := by
  intro hr
  let f : Polynomial ℤ := X ^ 3 - (C (3 * x) * X + C (2 * y))
  have hm : f.Monic := by
    dsimp [f]
    apply monic_X_pow_sub
    exact (degree_add_le _ _).trans_lt (max_lt
      ((degree_C_mul_X_le _).trans_lt (by decide)) ((degree_C_le).trans_lt (by decide)))
  have he : aeval r f = 0 := by
    simp only [f, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
    change r ^ 3 - (((3 : ℤ) : ℚ) * (x : ℚ) * r + ((2 : ℤ) : ℚ) * (y : ℚ)) = 0
    norm_num
    linear_combination hr
  obtain ⟨s, hs, _⟩ := exists_integer_of_is_root_of_monic hm he
  rw [show r = (s : ℚ) from hs] at hr
  exact intRootImpossible hp hmod h (by exact_mod_cast hr)

private theorem form_of_rep {p : ℕ} (hp : p.Prime) (hmod : p % 36 = 29)
    {x y : ℤ} (h : x ^ 3 - y ^ 2 = p) : hasForm p := by
  have hm : (p : ℤ) % 36 = 29 := by exact_mod_cast hmod
  obtain ⟨c, d, hd⟩ := shift (by omega : (p : ℤ) % 9 = 2) h
  refine ⟨3, 3 * c, c ^ 2 - x, d, by decide, ?_, ?_⟩
  · unfold discriminant
    linear_combination 12 * h - 3 * (c ^ 3 - 3 * x * c - 9 * d + 2 * y) * hd
  · intro t ht
    apply rationalRootImpossible hp hm h (3 * t + (c : ℚ))
    have hd' : (c : ℚ) ^ 3 - 3 * (x : ℚ) * (c : ℚ) - 2 * (y : ℚ) = 9 * (d : ℚ) := by exact_mod_cast hd
    push_cast at ht
    linear_combination 9 * ht + hd'

/-- Upper bound by sieving classes of irreducible integral binary cubic forms of discriminant
`348 mod 432`. Apply Belabas–Fouvry (Duke Math. J. 98, 1999), Prop. 3.6 and §6, in fixed
coefficient classes modulo 432. The local coefficient density is `1/324`, and the level is any
fixed `θ < 3/8`. Sieving to `X^θ` gives an upper bound asymptotic to `X/(432θ log X)` for
`12p ≤ X`. Take `θ = 37/100` and `X = 12N`. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop, ((formPrimes N).card : ℝ) ≤ (N : ℝ) / (13 * Real.log N)

/-- A lower bound obtainable from the prime number theorem in the progression `29 mod 36`. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) / (25 * Real.log N) ≤ (intervalPrimes N).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a161682.main := by
  classical
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hupper, hlower, hN⟩ := (h₁.and (h₂.and (eventually_ge_atTop (100 * (B + 2))))).exists
  have hNp : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hNp
  have hcount : (formPrimes N).card < (intervalPrimes N).card := by
    have hratio : (N : ℝ) / (13 * Real.log N) < 2 * (N : ℝ) / (25 * Real.log N) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_pos (zero_lt_one.trans hNp) hlog]
    exact_mod_cast hupper.trans_lt (hratio.trans_le hlower)
  obtain ⟨p, hp, hnot⟩ := Finset.not_subset.mp (fun hs => hcount.not_ge (Finset.card_le_card hs))
  simp only [intervalPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hlo, hhi⟩, hprime, hres⟩ := hp
  refine ⟨p, ⟨hprime, ?_⟩, by omega⟩
  rintro ⟨x, y, hxy⟩
  apply hnot
  simp only [formPrimes, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, hprime, hres, form_of_rep hprime hres hxy.symm⟩

end OMA.R_oeis_a161682_R1
