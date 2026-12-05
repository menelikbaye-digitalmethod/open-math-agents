import OMAStatements.S_mo_209664

/-!
# Dyadic approximation and agreements between the digits of two square roots

Credit: @UlteriorAI. The original question is due to Mayank Pandey.
Source: https://mathoverflow.net/questions/209664/bitwise-operation-of-two-square-roots

The signed digits of the difference have absolute value one at a disagreement.
For the sum, subtracting one from each digit sum gives signed digits with
absolute value one at an agreement. If the agreement number is rational with
denominator q and is non-dyadic, both unsigned tails lie between 1/q and
1-1/q. This forces both signed expansions to stay at least 1/(2q²) from
every integer after any number of doublings.
-/
namespace OMA.R_mo_209664_R1

open OMA.S_mo_209664

/-- Exclude dyadic values, including the two possible tails of a dyadic expansion. -/
def H1 : Prop :=
  ∀ (n : ℕ) (z : ℤ), (2 : ℝ) ^ n * OMA.S_mo_209664.c ≠ z

/-- The doubling orbit of at least one of the conjugate units approaches the integers. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℤ),
    |(2 : ℝ) ^ n * (Real.sqrt 3 - Real.sqrt 2) - z| < ε ∨
    |(2 : ℝ) ^ n * (Real.sqrt 3 + Real.sqrt 2) - z| < ε

lemma binary_remainder_step (x : ℝ) (n : ℕ) :
    2 * ((2 : ℝ) ^ n * x - ⌊(2 : ℝ) ^ n * x⌋₊) =
      (digit x (n + 1) : ℝ) +
        ((2 : ℝ) ^ (n + 1) * x - ⌊(2 : ℝ) ^ (n + 1) * x⌋₊) := by
  have h := Nat.cast_mul_floor_div_cancel (R := ℝ) (n := 2) (by decide) ((2 : ℝ) ^ n * x)
  have e : (2 : ℝ) ^ (n+1) * x = 2 * ((2 : ℝ) ^ n * x) := by ring
  norm_num at h
  rw [← e] at h
  have k : 2 * ⌊(2 : ℝ) ^ n * x⌋₊ + digit x (n+1) = ⌊(2 : ℝ) ^ (n+1) * x⌋₊ := by
    unfold digit
    omega
  have k' := congrArg (fun a : ℕ => (a : ℝ)) k
  push_cast at k'
  linarith

lemma agreement_tails :
    ∃ C : ℕ → ℝ, C 0 = c ∧ (∀ n, 0 ≤ C n ∧ C n ≤ 1) ∧
      ∀ n, 2 * C n =
        (if digit (Real.sqrt 2) (n+1) = digit (Real.sqrt 3) (n+1) then 1 else 0) + C (n+1) := by
  classical
  let bits : ℕ → Fin 2 := fun n =>
    if digit (Real.sqrt 2) (n+1) = digit (Real.sqrt 3) (n+1) then 1 else 0
  let C : ℕ → ℝ := fun n => Real.ofDigits (fun i => bits (i+n))
  refine ⟨C, ?_, fun n => ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩, ?_⟩
  · simp only [C, Nat.add_zero, Real.ofDigits, c]
    apply tsum_congr
    intro i
    by_cases e : digit (Real.sqrt 2) (i+1) = digit (Real.sqrt 3) (i+1) <;>
      simp [Real.ofDigitsTerm, bits, div_eq_mul_inv, e]
  · intro n
    have h := Real.ofDigits_eq_sum_add_ofDigits (fun i => bits (i+n)) 1
    simp only [Finset.sum_range_one, Real.ofDigitsTerm, Nat.zero_add,
      pow_one, Nat.cast_ofNat] at h
    have index (i : ℕ) : i + 1 + n = i + (n + 1) := by omega
    simp_rw [index] at h
    change C n = (bits n : ℝ) * (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * C (n+1) at h
    by_cases e : digit (Real.sqrt 2) (n+1) = digit (Real.sqrt 3) (n+1)
    · simp [bits, e] at h ⊢
      linarith
    · simp [bits, e] at h ⊢
      linarith

/-- A signed expansion for the sum or difference, paired with the expansion
whose digits are the absolute values of its signed digits. -/
lemma signed_tails (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n ∧ C n ≤ 1)
    (hstep : ∀ n, 2 * C n =
      (if digit (Real.sqrt 2) (n+1) = digit (Real.sqrt 3) (n+1) then 1 else 0) + C (n+1))
    (sumMode : Bool) :
    ∃ D T : ℕ → ℝ, ∃ u : ℕ → ℤ,
      (∀ n, T n = if sumMode then C n else 1-C n) ∧
      (∀ n, 0 ≤ T n ∧ T n ≤ 1) ∧ (∀ n, |D n| ≤ 1) ∧
      (∀ n, 2 * D n = (u n : ℝ) + D (n+1)) ∧
      (∀ n, 2 * T n = |(u n : ℝ)| + T (n+1)) ∧
      (∀ n, ∃ z : ℤ, (2 : ℝ)^n *
        (if sumMode then Real.sqrt 3 + Real.sqrt 2 else Real.sqrt 3 - Real.sqrt 2) =
          z + D n) := by
  let F (x : ℝ) (n : ℕ) := ⌊(2 : ℝ)^n * x⌋₊
  let R (x : ℝ) (n : ℕ) := (2 : ℝ)^n * x - F x n
  have hR (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ R x n ∧ R x n ≤ 1 := by
    have lower := Nat.floor_le (show 0 ≤ (2 : ℝ)^n * x by positivity)
    have upper := Nat.lt_floor_add_one ((2 : ℝ)^n * x)
    dsimp [R,F]
    constructor <;> linarith
  let a (n : ℕ) := digit (Real.sqrt 2) (n+1)
  let b (n : ℕ) := digit (Real.sqrt 3) (n+1)
  have bits (x : ℝ) (n : ℕ) : digit x (n+1) = 0 ∨ digit x (n+1) = 1 := by
    unfold digit
    omega
  have ha (n : ℕ) : 2 * R (Real.sqrt 2) n = (a n : ℝ) + R (Real.sqrt 2) (n+1) :=
    binary_remainder_step _ _
  have hb (n : ℕ) : 2 * R (Real.sqrt 3) n = (b n : ℝ) + R (Real.sqrt 3) (n+1) :=
    binary_remainder_step _ _
  change ∀ n, 2 * C n = (if a n = b n then 1 else 0) + C (n+1) at hstep
  have ab (n : ℕ) : (a n = 0 ∨ a n = 1) ∧ (b n = 0 ∨ b n = 1) := ⟨bits _ _, bits _ _⟩
  cases sumMode with
  | false =>
    refine ⟨fun n => R (Real.sqrt 3) n - R (Real.sqrt 2) n, fun n => 1 - C n,
      fun n => (b n : ℤ) - a n, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      obtain ⟨l,h⟩ := hC n
      constructor <;> linarith
    · intro n
      rw [abs_le]
      constructor <;> linarith [(hR _ (Real.sqrt_nonneg 2) n).1, (hR _ (Real.sqrt_nonneg 2) n).2,
        (hR _ (Real.sqrt_nonneg 3) n).1, (hR _ (Real.sqrt_nonneg 3) n).2]
    · intro n
      push_cast
      linarith [ha n, hb n]
    · intro n
      have h := hstep n
      obtain ⟨ha' | ha', hb' | hb'⟩ := ab n <;> norm_num [ha', hb'] at h ⊢ <;> linarith
    · intro n
      refine ⟨(F (Real.sqrt 3) n : ℤ) - F (Real.sqrt 2) n, ?_⟩
      simp [R]
      ring
  | true =>
    refine ⟨fun n => R (Real.sqrt 3) n + R (Real.sqrt 2) n - 1, C,
      fun n => (b n : ℤ) + a n - 1, fun _ => rfl, hC, ?_, ?_, ?_, ?_⟩
    · intro n
      rw [abs_le]
      constructor <;> linarith [(hR _ (Real.sqrt_nonneg 2) n).1, (hR _ (Real.sqrt_nonneg 2) n).2,
        (hR _ (Real.sqrt_nonneg 3) n).1, (hR _ (Real.sqrt_nonneg 3) n).2]
    · intro n
      push_cast
      linarith [ha n, hb n]
    · intro n
      have h := hstep n
      obtain ⟨ha' | ha', hb' | hb'⟩ := ab n <;> norm_num [ha', hb'] at h ⊢ <;> linarith
    · intro n
      refine ⟨(F (Real.sqrt 3) n : ℤ) + F (Real.sqrt 2) n + 1, ?_⟩
      simp [R]
      ring

/-- A positive bounded tail cannot keep doubling. -/
lemma nonpos_of_doubling (F : ℕ → ℝ) (bound : ∀ n, F n ≤ 1)
    (step : ∀ n, 0 < F n → 2 * F n ≤ F (n+1)) (n : ℕ) : F n ≤ 0 := by
  by_contra! hn
  have iter (k : ℕ) : (2 : ℝ)^k * F n ≤ F (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have pos : 0 < (2 : ℝ)^k * F n := by positivity
      have h := step (n+k) (pos.trans_le ih)
      rw [pow_succ', mul_assoc, ← Nat.add_assoc]
      linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / F n) (by norm_num : 1 < (2 : ℝ))
  exact (not_lt_of_ge ((iter k).trans (bound _))) ((div_lt_iff₀ hn).mp hk)

/-- The absolute value of every signed tail is bounded by its unsigned tail. -/
lemma tail_domination {D T : ℕ → ℝ} {u : ℕ → ℤ}
    (hT : ∀ n, 0 ≤ T n ∧ T n ≤ 1) (hD : ∀ n, |D n| ≤ 1)
    (dstep : ∀ n, 2 * D n = (u n : ℝ) + D (n+1))
    (tstep : ∀ n, 2 * T n = |(u n : ℝ)| + T (n+1)) (n : ℕ) : |D n| ≤ T n := by
  apply sub_nonpos.mp
  apply nonpos_of_doubling (fun i => |D i| - T i) _ _ n
  · intro i
    linarith [hD i, (hT i).1]
  · intro i _
    have h := abs_add_le (u i : ℝ) (D (i+1))
    rw [← dstep i, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith [tstep i]

lemma integer_prefix {F : ℕ → ℝ} (step : ∀ n, ∃ b : ℤ, 2 * F n = b + F (n+1))
    (n : ℕ) : ∃ z : ℤ, (2 : ℝ)^n * F 0 = z + F n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨b,hb⟩ := step n
    refine ⟨2*z+b, ?_⟩
    push_cast
    rw [pow_succ', mul_assoc, hz, mul_add, hb]
    ring

lemma tail_grid_gap {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n ∧ C n ≤ 1)
    (hpref : ∀ n, ∃ z : ℤ, (2 : ℝ)^n * C 0 = z + C n)
    (nd : ∀ (n : ℕ) (z : ℤ), (2 : ℝ)^n * C 0 ≠ z)
    (q : ℚ) (hq : (q : ℝ) = C 0) :
    ∀ n, 1 / (q.den : ℝ) ≤ C n ∧ C n ≤ 1 - 1 / (q.den : ℝ) := by
  have denpos : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have num : C 0 * (q.den : ℝ) = (q.num : ℝ) := by
    rw [← hq, Rat.cast_def]
    field_simp
  intro n
  obtain ⟨z,hz⟩ := hpref n
  have notzero : C n ≠ 0 := fun h => nd n z (by simpa [h] using hz)
  have notone : C n ≠ 1 := fun h => nd n (z+1) (by simpa [h] using hz)
  have pos := lt_of_le_of_ne (hC n).1 (Ne.symm notzero)
  have ltone := lt_of_le_of_ne (hC n).2 notone
  let m : ℤ := 2^n*q.num - z*q.den
  have grid : C n * (q.den : ℝ) = (m : ℝ) := by
    dsimp [m]
    push_cast
    calc
      C n * (q.den : ℝ) = ((2 : ℝ)^n * C 0 - z) * (q.den : ℝ) := by rw [hz]; ring
      _ = _ := by rw [sub_mul, mul_assoc, num]
  have low : 0 < m := by exact_mod_cast (grid ▸ mul_pos pos denpos : 0 < (m : ℝ))
  have high : m < (q.den : ℤ) := by
    have h := mul_lt_mul_of_pos_right ltone denpos
    rw [grid, one_mul] at h
    exact_mod_cast h
  have low' : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  have high' : (m : ℝ) + 1 ≤ q.den := by exact_mod_cast (show m+1 ≤ (q.den : ℤ) by omega)
  constructor
  · exact (div_le_iff₀ denpos).mpr (grid ▸ low')
  · rw [le_sub_comm, div_le_iff₀ denpos, sub_mul, one_mul, grid]
    linarith

/-- Nonzero signed digits prevent cancellation by a tail that is at most 1-δ.
Across a zero digit, both tails double. -/
lemma signed_gap {D T : ℕ → ℝ} {u : ℕ → ℤ} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (gap : ∀ n, δ ≤ T n ∧ T n ≤ 1-δ)
    (dom : ∀ n, |D n| ≤ T n)
    (dstep : ∀ n, 2 * D n = (u n : ℝ) + D (n+1))
    (tstep : ∀ n, 2 * T n = |(u n : ℝ)| + T (n+1)) (n : ℕ) (z : ℤ) :
    δ^2 / 2 ≤ |D n - z| := by
  have top (i : ℕ) : δ * T i ≤ δ :=
    mul_le_of_le_one_right hδ.le (by linarith [(gap i).2])
  have ratio : δ * T n - 2 * |D n| ≤ 0 := by
    apply nonpos_of_doubling (fun i => δ * T i - 2 * |D i|) _ _ n
    · intro i
      linarith [top i, abs_nonneg (D i)]
    · intro i hi
      have d := dstep i
      have t := tstep i
      by_cases eu : u i = 0
      · simp [eu] at d t
        have ad := congrArg abs d
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ad
        rw [← t, ← ad]
        ring_nf
        exact le_rfl
      · have one : (1 : ℝ) ≤ |(u i : ℝ)| := by
          exact_mod_cast (show (1 : ℤ) ≤ |u i| by have := abs_pos.mpr eu; omega)
        have tri := abs_sub_le (2 * D i) 0 (D (i+1))
        simp only [sub_zero, zero_sub, abs_neg] at tri
        have eqn : 2 * D i - D (i+1) = (u i : ℝ) := by linarith
        rw [eqn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at tri
        linarith [top i, dom (i+1), (gap (i+1)).2]
  by_cases ez : z = 0
  · simp [ez]
    nlinarith [mul_le_mul_of_nonneg_left (gap n).1 hδ.le]
  · have one : (1 : ℝ) ≤ |(z : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |z| by have := abs_pos.mpr ez; omega)
    have tri := abs_add_le ((z : ℝ) - D n) (D n)
    rw [sub_add_cancel, abs_sub_comm] at tri
    nlinarith [dom n, (gap n).2, mul_le_mul_of_nonneg_left hδ1 hδ.le]

lemma agreement_prefix {C : ℕ → ℝ} (step : ∀ n, 2 * C n =
    (if digit (Real.sqrt 2) (n+1) = digit (Real.sqrt 3) (n+1) then 1 else 0) + C (n+1))
    (n : ℕ) : ∃ z : ℤ, (2 : ℝ)^n * C 0 = z + C n := by
  apply integer_prefix _ n
  intro i
  by_cases e : digit (Real.sqrt 2) (i+1) = digit (Real.sqrt 3) (i+1)
  · exact ⟨1, by simpa [e] using step i⟩
  · exact ⟨0, by simpa [e] using step i⟩

/-- A non-dyadic rational agreement number with reduced denominator q forces
a gap of size 1/(2q²) for both orbits, uniformly over all shifts and integers. -/
lemma rational_separation (nd : H1) (q : ℚ) (hq : (q : ℝ) = c)
    (sumMode : Bool) (n : ℕ) (z : ℤ) :
    (1 / (q.den : ℝ))^2 / 2 ≤ |(2 : ℝ)^n *
      (if sumMode then Real.sqrt 3 + Real.sqrt 2 else Real.sqrt 3 - Real.sqrt 2) - z| := by
  obtain ⟨C, hC0, hC, hstep⟩ := agreement_tails
  have ndC : ∀ (i : ℕ) (k : ℤ), (2 : ℝ)^i * C 0 ≠ k := by
    intro i k
    rw [hC0]
    exact nd i k
  have gapC := tail_grid_gap hC (agreement_prefix hstep) ndC q (hq.trans hC0.symm)
  obtain ⟨D,T,u,hform,hT,hD,dstep,tstep,shift⟩ := signed_tails C hC hstep sumMode
  have denpos : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have denone : 1 ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have gapT (i : ℕ) : 1 / (q.den : ℝ) ≤ T i ∧ T i ≤ 1 - 1 / (q.den : ℝ) := by
    rw [hform]
    cases sumMode with
    | true => exact gapC i
    | false =>
      obtain ⟨lo,hi⟩ := gapC i
      simp only [Bool.false_eq_true, if_false]
      constructor <;> linarith
  obtain ⟨k,hk⟩ := shift n
  have bound := signed_gap (one_div_pos.mpr denpos) ((div_le_one denpos).mpr denone)
    gapT (tail_domination hT hD dstep tstep) dstep tstep n (z-k)
  rw [hk]
  push_cast at bound
  convert bound using 2
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_209664.main := by
  intro nd orbit
  rintro ⟨q,hq⟩
  have denpos : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  obtain ⟨n,z,h | h⟩ := orbit ((1 / (q.den : ℝ))^2 / 2) (by positivity)
  · exact (not_lt_of_ge (rational_separation nd q hq false n z)) h
  · exact (not_lt_of_ge (rational_separation nd q hq true n z)) h

end OMA.R_mo_209664_R1
