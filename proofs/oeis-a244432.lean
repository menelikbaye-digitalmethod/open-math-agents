import OMAStatements.S_oeis_a244432

namespace PellEGF

open OMA.S_oeis_a244432 PowerSeries

private noncomputable abbrev F : PowerSeries ℚ := PowerSeries.subst L (PowerSeries.exp ℚ)

private noncomputable def shift (p : PowerSeries ℚ) : PowerSeries ℚ :=
  p - C 2 * (p * X ^ 1) - p * X ^ 2

private theorem coeff_shift (p : PowerSeries ℚ) (n : ℕ) :
    coeff n (shift p) = coeff n p -
      2 * (if 1 ≤ n then coeff (n - 1) p else 0) -
      (if 2 ≤ n then coeff (n - 2) p else 0) := by
  simp only [shift, map_sub, coeff_C_mul, coeff_mul_X_pow']

private theorem coeff_dL (n : ℕ) :
    coeff n (derivative ℚ L) = (pell (n + 1) : ℚ) := by
  rw [coeff_derivative]
  simp [L, show (n : ℚ) + 1 ≠ 0 by positivity]

private theorem shift_dL : shift (derivative ℚ L) = 1 := by
  ext n
  rw [coeff_shift, coeff_one]
  rcases n with _ | _ | n
  · norm_num [coeff_dL, pell]
  · norm_num [coeff_dL, pell]
  · have h₁ : 1 ≤ n + 2 := by omega
    have h₂ : 2 ≤ n + 2 := by omega
    have h₃ : n + 2 - 1 = n + 1 := by omega
    have h₄ : n + 2 - 2 = n := by omega
    simp only [show n + 2 ≠ 0 by omega, if_false, h₁, h₂, if_true, h₃, h₄, coeff_dL]
    rw [show pell (n + 2 + 1) = 2 * pell (n + 2) + pell (n + 1) from pell.eq_3 (n + 1)]
    push_cast
    ring

private theorem L_zero : constantCoeff L = 0 := by simp [L]

/-- The Pell recurrence gives the first-order differential equation for the e.g.f. -/
private theorem equation : shift (derivative ℚ F) = F := by
  have hs := HasSubst.of_constantCoeff_zero' L_zero
  change shift (derivative ℚ ((PowerSeries.exp ℚ).subst L)) = F
  rw [derivative_subst hs, derivative_exp]
  change shift (F * derivative ℚ L) = F
  calc
    shift (F * derivative ℚ L) = F * shift (derivative ℚ L) := by unfold shift; ring
    _ = F := by rw [shift_dL, mul_one]

private theorem a_zero : a 0 = 1 := by
  change ((0 : ℕ).factorial : ℚ) * coeff 0 F = 1
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
  change coeff 0 ((PowerSeries.exp ℚ).subst L) = 1
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' L_zero)]
  rw [finsum_eq_single _ 0]
  · simp
  · intro n hn
    simp [coeff_zero_eq_constantCoeff, L_zero, zero_pow hn]

private theorem a_one : a 1 = 1 := by
  have h := congrArg (coeff 0) equation
  rw [coeff_shift, coeff_derivative] at h
  norm_num at h
  rw [← coeff_zero_eq_constantCoeff] at h
  have h₀ : coeff 0 F = 1 := by simpa [a, F] using a_zero
  simpa [a, F] using h.trans h₀

private theorem a_rec (n : ℕ) :
    a (n + 2) = (2 * (n + 1 : ℚ) + 1) * a (n + 1) +
      (n + 1 : ℚ) * n * a n := by
  have h := congrArg (coeff (n + 1)) equation
  rw [coeff_shift] at h
  have h₁ : 1 ≤ n + 1 := by omega
  simp only [h₁, if_true, Nat.add_sub_cancel, coeff_derivative] at h
  cases n with
  | zero =>
    norm_num [a, F, Nat.factorial] at *
    linarith
  | succ n =>
    have h₂ : 2 ≤ n + 1 + 1 := by omega
    have h₃ : n + 1 + 1 - 2 = n := by omega
    simp only [h₂, if_true, h₃] at h
    simp only [a, ← show F = subst L (PowerSeries.exp ℚ) from rfl]
    rw [show n + 1 + 2 = (n + 1 + 1) + 1 by omega]
    rw [Nat.factorial_succ (n + 1 + 1), Nat.factorial_succ (n + 1)]
    rw [Nat.factorial_succ n]
    push_cast at h ⊢
    linear_combination ((n + 1 : ℚ) * (n + 2 : ℚ) * (n.factorial : ℚ)) * h


private def run {R : Type*} [Ring R] (b x y : R) : ℕ → R
  | 0 => x
  | 1 => y
  | i + 2 => (2 * (b + i + 1) + 1) * run b x y (i + 1) +
      (b + i + 1) * (b + i) * run b x y i

private abbrev seq := run (0 : ℤ) 1 1

private theorem seq_rec (n : ℕ) :
    seq (n + 2) = (2 * ((n : ℤ) + 1) + 1) * seq (n + 1) +
      ((n : ℤ) + 1) * n * seq n := by
  change (2 * (0 + (n : ℤ) + 1) + 1) * seq (n + 1) +
    (0 + (n : ℤ) + 1) * (0 + (n : ℤ)) * seq n = _
  simp

private theorem a_seq : ∀ n : ℕ, a n = (seq n : ℚ)
  | 0 => a_zero
  | 1 => a_one
  | n + 2 => by
    rw [a_rec, seq_rec, a_seq (n + 1), a_seq n]
    push_cast
    rfl

private theorem seq_shift (b : ℕ) (t x y : ℤ)
    (hx : seq b = t * x) (hy : seq (b + 1) = t * y) :
    ∀ i : ℕ, seq (b + i) = t * run (b : ℤ) x y i
  | 0 => hx
  | 1 => hy
  | i + 2 => by
    rw [← Nat.add_assoc, seq_rec, Nat.add_assoc,
      seq_shift b t x y hx hy (i + 1), seq_shift b t x y hx hy i, run]
    push_cast
    ring

private theorem run_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (b x y : R) :
    ∀ i, f (run b x y i) = run (f b) (f x) (f y) i
  | 0 => rfl
  | 1 => rfl
  | i + 2 => by
    simp only [run, map_add, map_mul, map_one, map_ofNat, map_natCast,
      run_map f b x y (i + 1), run_map f b x y i]

/-- Modulo seven, a block starting at an index divisible by seven has zero
outputs at offsets seven and eight, for any two starting values. -/
private theorem block (k : ℕ) (x y : ℤ) :
    (7 : ℤ) ∣ run ((7 * k : ℕ) : ℤ) x y 7 ∧
    (7 : ℤ) ∣ run ((7 * k : ℕ) : ℤ) x y 8 := by
  have base : ((↑(7 * k : ℕ) : ℤ) : ZMod 7) = 0 := by
    push_cast
    rw [show (7 : ZMod 7) = 0 by decide, zero_mul]
  have shiftCast (i : ℕ) :
      (↑(run ((7 * k : ℕ) : ℤ) x y i) : ZMod 7) =
      (↑(run (0 : ℤ) x y i) : ZMod 7) := by
    change Int.castRingHom (ZMod 7) _ = Int.castRingHom (ZMod 7) _
    rw [run_map, run_map]
    change run ((↑(7 * k : ℕ) : ℤ) : ZMod 7) (↑x) (↑y) i =
      run ((0 : ℤ) : ZMod 7) (↑x) (↑y) i
    rw [base, Int.cast_zero]
  have h₇ : run (0 : ℤ) x y 7 = 7 * (40603 * y) := by
    norm_num [run]
    ring
  have h₈ : run (0 : ℤ) x y 8 = 7 * (720327 * y) := by
    norm_num [run]
    ring
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    rw [shiftCast, h₇, Int.cast_mul]
    push_cast
    rw [show (7 : ZMod 7) = 0 by decide, zero_mul]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    rw [shiftCast, h₈, Int.cast_mul]
    push_cast
    rw [show (7 : ZMod 7) = 0 by decide, zero_mul]

private theorem block_ind (k : ℕ) :
    (7 : ℤ) ^ k ∣ seq (7 * k) ∧ (7 : ℤ) ^ k ∣ seq (7 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ih
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := block k x y
    have step := seq_shift (7 * k) ((7 : ℤ) ^ k) x y hx hy
    have h₇ : 7 * (k + 1) = 7 * k + 7 := by omega
    have h₈ : 7 * (k + 1) + 1 = 7 * k + 8 := by omega
    constructor
    · refine ⟨u, ?_⟩
      rw [h₇, step, hu, pow_succ, mul_assoc]
    · refine ⟨v, ?_⟩
      rw [h₈, step, hv, pow_succ, mul_assoc]

theorem result : type_of% @OMA.S_oeis_a244432.main := by
  intro k _ n hn
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := block_ind k
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨run ((7 * k : ℕ) : ℤ) x y i, ?_⟩
  rw [a_seq, seq_shift _ _ _ _ hx hy]
  push_cast
  rfl

end PellEGF

theorem OMA.solution : type_of% @OMA.S_oeis_a244432.main := PellEGF.result
