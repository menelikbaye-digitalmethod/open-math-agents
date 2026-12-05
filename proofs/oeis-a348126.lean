import OMAStatements.S_oeis_a348126

/-!
For fixed degree n, the Newton increments are bounded below by the inverse
of a polynomial in the last iterate. Summing gives k ≤ n x(k+1)^(n+1).
Along k = 2^t the harmonic numbers grow only linearly in t, so some iterate
must cross.

For the location of the first crossing, exp(x) increases by at least one at
each update. At each fixed step s this bounds x below by log(exp(1)+s).
The partial exponential series at that lower bound eventually exceeds s+2,
so the next increment is at most the next harmonic increment. Induction
keeps every fixed finite prefix below or on the harmonic numbers.
-/

namespace OMA.NewtonHarmonic

open OMA.S_oeis_a348126 Filter Topology

private theorem derivative_one_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ derivative n x := by
  have h := Finset.single_le_sum (f := fun j : ℕ => x ^ j / (j.factorial : ℝ))
    (fun j _ => by positivity) (Finset.mem_range.mpr hn)
  simpa [derivative] using h

private theorem one_le_iterate {n : ℕ} (hn : 0 < n) (s : ℕ) : 1 ≤ iterate n s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h := derivative_one_le hn (zero_le_one.trans ih)
    change 1 ≤ iterate n s + 1 / _
    linarith [one_div_pos.mpr (lt_of_lt_of_le zero_lt_one h)]

private theorem iterate_mono {n : ℕ} (hn : 0 < n) : Monotone (iterate n) := by
  apply monotone_nat_of_le_succ
  intro s
  have h := derivative_one_le hn (zero_le_one.trans (one_le_iterate hn s))
  change iterate n s ≤ iterate n s + 1 / _
  linarith [one_div_pos.mpr (lt_of_lt_of_le zero_lt_one h)]

private theorem accumulated {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (k : ℝ) ≤ n * iterate n k ^ (n + 1) := by
  let x := iterate n k
  let C := (n : ℝ) * x ^ n
  have hx : 1 ≤ x := one_le_iterate hn k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have bound (i : ℕ) (hi : i ≤ k) : derivative n (iterate n i) ≤ C := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, x ^ n := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hi' := (iterate_mono hn hi)
        have hpos := zero_le_one.trans (one_le_iterate hn i)
        calc
          _ ≤ iterate n i ^ j := div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)
          _ ≤ x ^ j := pow_le_pow_left₀ hpos hi' j
          _ ≤ x ^ n := pow_le_pow_right₀ hx hj'.le
      _ = C := by simp [C]
  have induct (i : ℕ) (hi : i ≤ k) : (i : ℝ) ≤ iterate n i * C := by
    induction i with
    | zero => simpa [iterate] using hC
    | succ i ih =>
      have hi' : i ≤ k := by omega
      have hd := derivative_one_le hn (zero_le_one.trans (one_le_iterate hn i))
      have inc : 1 ≤ 1 / derivative n (iterate n i) * C := by
        rw [one_div, inv_mul_eq_div]
        exact (one_le_div (by linarith)).mpr (bound i hi')
      rw [iterate, add_mul, Nat.cast_succ]
      linarith [ih hi']
  have h := induct k le_rfl
  dsimp [C, x] at h
  rw [pow_succ]
  linarith only [h, mul_assoc (n : ℝ) (iterate n k ^ n) (iterate n k),
    mul_comm (iterate n k) ((n : ℝ) * iterate n k ^ n)]

private theorem eventual_crossing {n : ℕ} (hn : 0 < n) : (crossings n).Nonempty := by
  by_contra h
  have below (k : ℕ) : iterate n k ≤ (harmonic (k + 1) : ℝ) := by
    apply le_of_not_gt
    intro hk
    exact h ⟨k + 1, Nat.succ_pos _, by simpa using hk⟩
  let C := (n : ℝ) * 3 ^ (n + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have small := (tendsto_pow_const_div_const_pow_of_one_lt (n + 1) (r := 2) (by norm_num)).eventually
    (gt_mem_nhds (one_div_pos.mpr hC))
  obtain ⟨t, ht, ht'⟩ := (small.and (eventually_ge_atTop 1)).exists
  have htR : 1 ≤ (t : ℝ) := by exact_mod_cast ht'
  have hpow : 0 < (2 : ℝ) ^ t := by positivity
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have harm := harmonic_le_one_add_log (2 ^ t)
  push_cast at harm
  rw [Real.log_pow] at harm
  have hrec : (harmonic (2 ^ t + 1) : ℝ) ≤ (harmonic (2 ^ t) : ℝ) + 1 := by
    rw [harmonic_succ]
    push_cast
    gcongr
    exact inv_le_one_of_one_le₀ (by linarith only [hpow])
  have hx : iterate n (2 ^ t) ≤ 3 * (t : ℝ) := by
    nlinarith [below (2 ^ t), mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) t)]
  have hb := accumulated hn (2 ^ t)
  push_cast at hb
  have hh := pow_le_pow_left₀ (zero_le_one.trans (one_le_iterate hn (2^t))) hx (n + 1)
  rw [mul_pow] at hh
  change (t : ℝ) ^ (n + 1) / 2 ^ t < 1 / C at ht
  have hl := (div_lt_div_iff₀ hpow hC).mp ht
  dsimp [C] at hl
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]

private theorem exp_lower {n : ℕ} (hn : 0 < n) (s : ℕ) :
    Real.exp 1 + s ≤ Real.exp (iterate n s) := by
  induction s with
  | zero => simp [iterate]
  | succ s ih =>
    let x := iterate n s
    have hx : 0 ≤ x := zero_le_one.trans (one_le_iterate hn s)
    have hd := derivative_one_le hn hx
    have hD : derivative n x ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx n
    have step : 1 ≤ Real.exp x / derivative n x := (one_le_div (by linarith)).mpr hD
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / derivative n x)) (Real.exp_pos x).le
    rw [iterate, Real.exp_add, Nat.cast_succ]
    change _ ≤ Real.exp x * Real.exp (1 / derivative n x)
    change Real.exp 1 + s ≤ Real.exp x at ih
    rw [mul_add, mul_one, mul_one_div] at he
    linarith

private theorem eventual_increment (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1 / derivative n (iterate n s) ≤ 1 / ((s : ℝ) + 2) := by
  let y := Real.log (Real.exp 1 + s)
  have hy : 0 ≤ y := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ), Nat.cast_nonneg (α := ℝ) s])
  have ey : Real.exp y = Real.exp 1 + s := Real.exp_log (by positivity)
  have conv : Tendsto (fun n => derivative n y) atTop (𝓝 (Real.exp y)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp y).tendsto_sum_nat
  have gap : (s : ℝ) + 2 < Real.exp y := by
    rw [ey]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  filter_upwards [conv.eventually (lt_mem_nhds gap), eventually_ge_atTop 1] with n hd hn
  have hyx : y ≤ iterate n s := by
    apply Real.exp_le_exp.mp
    rw [ey]
    exact exp_lower hn s
  apply one_div_le_one_div_of_le (by positivity)
  refine hd.le.trans (Finset.sum_le_sum ?_)
  intro j _
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hy hyx j) (by positivity)

private theorem initial_segment (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ b, iterate n s ≤ (harmonic (s + 1) : ℝ) := by
  induction b with
  | zero => exact Eventually.of_forall (by intro n s hs; have := Nat.eq_zero_of_le_zero hs; subst s; simp [iterate, harmonic_succ])
  | succ b ih =>
    filter_upwards [ih, eventual_increment b] with n hp hd
    intro s hs
    rcases Nat.le_succ_iff_eq_or_le.mp hs with rfl | hs
    · rw [iterate, harmonic_succ (b+1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      push_cast
      simpa only [one_div, add_assoc, one_add_one_eq_two] using add_le_add (hp b le_rfl) hd
    · exact hp s hs

end OMA.NewtonHarmonic

open OMA.S_oeis_a348126 OMA.NewtonHarmonic Filter

theorem OMA.solution : type_of% @OMA.S_oeis_a348126.main := by
  refine ⟨fun _ => eventual_crossing, tendsto_atTop.mpr ?_⟩
  intro b
  filter_upwards [initial_segment b, eventually_ge_atTop 1] with n hp hn
  have hm := Nat.sInf_mem (eventual_crossing hn)
  obtain ⟨hk, hlt⟩ := hm
  by_contra! h
  have hs : sInf (crossings n) - 1 ≤ b := by omega
  have he : sInf (crossings n) - 1 + 1 = sInf (crossings n) := by omega
  have hb := hp _ hs
  rw [he] at hb
  exact hlt.not_ge hb
