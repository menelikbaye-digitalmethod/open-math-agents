import OMAStatements.S_mo_207565

/-!
# A binomial variance bound for consecutive prime differences

The signed prime gaps have binomial average `(-1)^k * z k` for
`z k = d (k+1) / 2^k`. Applying the half-difference twice gives the
second difference of these averages. Its square is at most the unsigned gap
variance divided by `choose (k+2) 2`. The proof uses the repeated
identity that the mean of two squares is the sum of the squares of
their average and half-difference.

Two consecutive nonpositive prime differences then predict a positive
third one whenever their weighted magnitudes exceed the variance bound.
The remaining estimates distinguish the size of this pair from the
scale of two ordinary mean prime gaps.
-/

-- uses note #78603
-- uses note #456211

namespace OMA.R_mo_207565_R1
open OMA.S_mo_207565
noncomputable section

/-- For row `k+2`, the square of the normalized signed curvature is at
most the unsigned prime-gap variance divided by `choose (k+2) 2`. -/
theorem curvature (k : ℕ) (hk : 1 ≤ k) :
    let avg (f : ℕ → ℝ) (i : ℕ) := (f i + f (i+1)) / 2
    let mean (n : ℕ) (f : ℕ → ℝ) := (avg^[n] f) 0
    let gap (i : ℕ) := (Nat.nth Nat.Prime (i+1) : ℝ) - (Nat.nth Nat.Prime i : ℝ)
    let z (n : ℕ) := (d (n+1) : ℝ) / 2^n
    let μ := mean (k+2) gap
    ((k+1 : ℝ)*(k+2)/2) * (z (k+2) + 2*z (k+1) + z k)^2
      ≤ mean (k+2) (fun i => (gap i - μ)^2) := by
  intro avg mean gap z μ
  let halfDiff (f : ℕ → ℝ) (i : ℕ) := (f (i+1) - f i) / 2
  let sqFun (f : ℕ → ℝ) (i : ℕ) := f i ^ 2
  let primeZ (i : ℕ) : ℤ := Nat.nth Nat.Prime i
  let alternate (f : ℕ → ℝ) (i : ℕ) := (-1 : ℝ)^i * f i
  have mean_zero (f : ℕ → ℝ) : mean 0 f = f 0 := rfl
  have mean_succ (n : ℕ) (f : ℕ → ℝ) : mean (n+1) f = mean n (avg f) := rfl
  have mean_add (n : ℕ) (f g : ℕ → ℝ) :
      mean n (fun i => f i + g i) = mean n f + mean n g := by
    induction n generalizing f g with
    | zero => rfl
    | succ n ih =>
      have h : avg (fun i => f i + g i) = fun i => avg f i + avg g i := by
        funext i; unfold avg; ring
      simpa only [mean_succ, h] using ih (avg f) (avg g)

  have mean_const_mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
      mean n (fun i => c * f i) = c * mean n f := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih =>
      have h : avg (fun i => c * f i) = fun i => c * avg f i := by
        funext i; unfold avg; ring
      simpa only [mean_succ, h] using ih (avg f)

  have mean_nonneg (n : ℕ) (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i) : 0 ≤ mean n f := by
    induction n generalizing f with
    | zero => exact h 0
    | succ n ih => exact ih (avg f) (fun i => div_nonneg (add_nonneg (h i) (h _)) (by norm_num))

  have split_energy (n : ℕ) (f : ℕ → ℝ) :
      mean (n+1) (sqFun f) = mean n (sqFun (avg f)) + mean n (sqFun (halfDiff f)) := by
    change mean n (avg (sqFun f)) = _
    rw [← mean_add]
    congr 1
    funext i
    unfold avg sqFun halfDiff
    ring

  have commute_steps (f : ℕ → ℝ) : halfDiff (avg f) = avg (halfDiff f) := by
    funext i; unfold avg halfDiff; ring

  have mean_square (n : ℕ) (f : ℕ → ℝ) : (mean n f)^2 ≤ mean n (sqFun f) := by
    induction n generalizing f with
    | zero => exact le_rfl
    | succ n ih =>
      rw [split_energy]
      exact (ih (avg f)).trans (le_add_of_nonneg_right (mean_nonneg _ _ (fun i => sq_nonneg _)))

  have first_energy (n : ℕ) (f : ℕ → ℝ) :
      (n+1 : ℝ) * (mean n (halfDiff f))^2 ≤ mean (n+1) (sqFun f) := by
    induction n generalizing f with
    | zero =>
      rw [split_energy]
      simpa [mean_zero, sqFun] using sq_nonneg (avg f 0)
    | succ n ih =>
      rw [split_energy]
      have h := ih (avg f)
      rw [commute_steps] at h
      have j := mean_square (n+1) (halfDiff f)
      change (n+1 : ℝ) * (mean (n+1) (halfDiff f))^2 ≤ _ at h
      push_cast
      linarith

  have second_energy (n : ℕ) (f : ℕ → ℝ) :
      ((n+1 : ℝ)*(n+2)/2) * (mean n (halfDiff (halfDiff f)))^2 ≤ mean (n+2) (sqFun f) := by
    induction n generalizing f with
    | zero =>
      rw [split_energy]
      have h := first_energy 0 (halfDiff f)
      have j := mean_nonneg 1 (sqFun (avg f)) (fun i => sq_nonneg _)
      norm_num at h ⊢
      linarith
    | succ n ih =>
      rw [split_energy]
      have h := ih (avg f)
      rw [commute_steps, commute_steps] at h
      change ((n+1 : ℝ)*(n+2)/2) * (mean (n+1) (halfDiff (halfDiff f)))^2 ≤ _ at h
      have j := first_energy (n+1) (halfDiff f)
      push_cast at j ⊢
      nlinarith only [h, j]
  have d_eq_forward (k : ℕ) : d k = ((fwdDiff 1)^[k] primeZ) 0 := by
    change (∑ i ∈ Finset.range (k+1), (-1 : ℤ)^i * (k.choose i : ℤ) * primeZ (k-i)) = _
    rw [← Finset.sum_range_reflect (fun i => (-1 : ℤ)^i * (k.choose i : ℤ) * primeZ (k-i))
      (k+1), fwdDiff_iter_eq_sum_shift]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := by simpa using Finset.mem_range.mp hi
    have hsub : k - (k-i) = i := by omega
    simp [Nat.choose_symm hik, hsub]
  have signed_mean (n : ℕ) (f : ℕ → ℤ) :
      mean n (alternate (fun i => (f i : ℝ))) =
        (-1/2 : ℝ)^n * (((fwdDiff 1)^[n] f) 0 : ℤ) := by
    induction n generalizing f with
    | zero => simp [mean_zero, alternate]
    | succ n ih =>
      have h : avg (alternate (fun i => (f i : ℝ))) =
          fun i => (-1/2 : ℝ) * alternate (fun j => (fwdDiff 1 f j : ℤ)) i := by
        funext i
        simp only [avg, alternate, pow_succ, fwdDiff, Int.cast_sub]
        ring
      rw [mean_succ, h, mean_const_mul, ih, Function.iterate_succ_apply, pow_succ]
      ring
  have mean_gap (n : ℕ) :
      mean n (alternate gap) = (-1 : ℝ)^n * z n := by
    dsimp only [z]
    rw [d_eq_forward, Function.iterate_succ_apply]
    have h := signed_mean n (fwdDiff 1 primeZ)
    have hg : gap = fun i => ((fwdDiff 1 primeZ i : ℤ) : ℝ) := by
      funext i
      simp [gap, fwdDiff, primeZ]
    rw [hg]
    simpa [div_pow, div_mul_eq_mul_div, mul_div_assoc] using h

  have center_gap (n : ℕ) (c : ℝ) :
      mean (n+1) (alternate (fun i => gap i - c)) = mean (n+1) (alternate gap) := by
    apply congrArg (mean n)
    funext i
    simp only [avg, alternate, pow_succ]
    ring

  have mean_halfDiff (n : ℕ) (f : ℕ → ℝ) :
      mean n (halfDiff f) = mean (n+1) f - mean n f := by
    have h : (fun i => halfDiff f i + f i) = avg f := by
      funext i; unfold halfDiff avg; ring
    have eqn := mean_add n (halfDiff f) f
    rw [h] at eqn
    change _ = mean n (avg f) - _
    linarith

  have sign_sq (n : ℕ) : ((-1 : ℝ)^n)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  let c := mean (k+2) gap
  let f := alternate (fun i => gap i - c)
  have sq : sqFun f = fun i => (gap i - c)^2 := by
    funext i
    simp [sqFun, f, alternate, mul_pow, sign_sq]
  have modulated (n : ℕ) (hn : 1 ≤ n) : mean n f = (-1 : ℝ)^n * z n := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (center_gap j c).trans (mean_gap (j+1))
  have h := second_energy k f
  rw [sq, mean_halfDiff, mean_halfDiff, mean_halfDiff, modulated (k+1+1) (by omega),
    modulated (k+1) (by omega), modulated k hk] at h
  have he : ((-1 : ℝ)^(k+1+1)*z (k+2) - (-1)^ (k+1)*z (k+1) -
      ((-1)^(k+1)*z (k+1) - (-1)^k*z k))^2 =
      (z (k+2) + 2*z (k+1) + z k)^2 := by
    rw [show (-1 : ℝ)^(k+1+1)*z (k+2) - (-1)^(k+1)*z (k+1) -
      ((-1)^(k+1)*z (k+1) - (-1)^k*z k) =
      (-1)^k * (z (k+2) + 2*z (k+1) + z k) by
        simp only [pow_succ]; ring, mul_pow, sign_sq, one_mul]
  rw [he] at h
  exact h

/-- At a large pair, bound the unsigned gap variance using the two
preceding magnitudes. A variance at most four times the squared mean
gap suffices throughout this regime. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → 0 < d k → d (k+1) ≤ 0 → d (k+2) ≤ 0 →
  let avg (f : ℕ → ℝ) (i : ℕ) := (f i + f (i+1)) / 2
  let mean (n : ℕ) (f : ℕ → ℝ) := (avg^[n] f) 0
  let gap (i : ℕ) := (Nat.nth Nat.Prime (i+1) : ℝ) - (Nat.nth Nat.Prime i : ℝ)
  let z (n : ℕ) := (d (n+1) : ℝ) / 2^n
  let μ := mean (k+2) gap
  let V := mean (k+2) (fun i => (gap i - μ)^2)
  let C := (k+1 : ℝ)*(k+2)/2
  let P := C * (|z k| + 2*|z (k+1)|)^2
  4*μ^2 < P → V < P

/-- At a small pair for which the two terms alone are insufficient,
the magnitude of the third term must supply the remaining margin. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → 0 < d k → d (k+1) ≤ 0 → d (k+2) ≤ 0 →
  let avg (f : ℕ → ℝ) (i : ℕ) := (f i + f (i+1)) / 2
  let mean (n : ℕ) (f : ℕ → ℝ) := (avg^[n] f) 0
  let gap (i : ℕ) := (Nat.nth Nat.Prime (i+1) : ℝ) - (Nat.nth Nat.Prime i : ℝ)
  let z (n : ℕ) := (d (n+1) : ℝ) / 2^n
  let μ := mean (k+2) gap
  let V := mean (k+2) (fun i => (gap i - μ)^2)
  let C := (k+1 : ℝ)*(k+2)/2
  let P := C * (|z k| + 2*|z (k+1)|)^2
  let T := C * (|z k| + 2*|z (k+1)| + |z (k+2)|)^2
  P ≤ 4*μ^2 → P ≤ V → V < T

theorem main : H1 → H2 → type_of% @OMA.S_mo_207565.main := by
  intro large small k hk hkpos
  by_cases h₁ : 0 < d (k+1)
  · exact ⟨1, by simp, h₁⟩
  by_cases h₂ : 0 < d (k+2)
  · exact ⟨2, by simp, h₂⟩
  refine ⟨3, by simp, ?_⟩
  by_contra! h₃
  let avg (f : ℕ → ℝ) (i : ℕ) := (f i + f (i+1)) / 2
  let mean (n : ℕ) (f : ℕ → ℝ) := (avg^[n] f) 0
  let gap (i : ℕ) := (Nat.nth Nat.Prime (i+1) : ℝ) - (Nat.nth Nat.Prime i : ℝ)
  let z (n : ℕ) := (d (n+1) : ℝ) / 2^n
  let μ := mean (k+2) gap
  let V := mean (k+2) (fun i => (gap i - μ)^2)
  let C := (k+1 : ℝ)*(k+2)/2
  let P := C * (|z k| + 2*|z (k+1)|)^2
  let T := C * (|z k| + 2*|z (k+1)| + |z (k+2)|)^2
  have bound : C * (z (k+2) + 2*z (k+1) + z k)^2 ≤ V := curvature k hk
  have h₁' := le_of_not_gt h₁
  have h₂' := le_of_not_gt h₂
  have z_nonpos (n : ℕ) (h : d (n+1) ≤ 0) : z n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)
  have triple_le : T ≤ V := by
    have e : (|z k| + 2*|z (k+1)| + |z (k+2)|)^2 =
        (z (k+2) + 2*z (k+1) + z k)^2 := by
      rw [abs_of_nonpos (z_nonpos k h₁'), abs_of_nonpos (z_nonpos (k+1) h₂'),
        abs_of_nonpos (z_nonpos (k+2) h₃)]
      ring
    simpa only [T, e] using bound
  have pair_le : P ≤ T := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ C by dsimp [C]; positivity)
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (abs_nonneg _)) 2
  have low := pair_le.trans triple_le
  by_cases h : 4*μ^2 < P
  · exact (not_lt_of_ge low) (large k hk hkpos h₁' h₂' h)
  · exact (not_lt_of_ge triple_le) (small k hk hkpos h₁' h₂' (le_of_not_gt h) low)

end
end OMA.R_mo_207565_R1
