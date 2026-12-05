import OMAStatements.S_oeis_a177354
import Mathlib

/-!
Proof of R. J. Mathar's conjecture on OEIS A177354: a(n) = 5*A111532(n+1).

Work with ordinary power series over `ℚ`. Let `R m = Σ T(m,k) x^k` be the g.f. of row m of
A111528 and `F m = Σ (m+k)!/m! x^k`, with `Fp 0 = 1` and `Fp (m+1) = F m`.

* The row recurrence of A111528 says, coefficientwise, that
  `(m+1) x R(m+1) R(m) = R(m) - 1 + m x R(m)` as soon as `T(m,0) = T(m,1) = 1`.
* The factorial series satisfy `(m+1) x F(m+1) = F(m) - Fp(m) + m x F(m)`.
* Together these give, by induction on m, `R(m) Fp(m) = F(m)` (Bala's formula
  R(m) = F(m)/F(m-1)); `T(m,1) = 1` is read off the induction hypothesis.
* The recurrence of A177354 says `F(4) B = G` with `B = Σ a(n) x^n` and
  `G = Σ (n+1)(n+5)!/24 x^n`, while `5 (F(5) - F(4)) = x G`. With `R(5) F(4) = F(5)`
  this gives `x F(4) C = x F(4) B` for `C = Σ 5 T(5,n+1) x^n`, so `B = C`.
-/

namespace OMA.A177354Proof

open OMA.S_oeis_a177354 PowerSeries

/-- The factorial series `Σ (m+k)!/m! x^k`. -/
noncomputable def F (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => ((m + k).factorial : ℚ) / (m.factorial : ℚ)

/-- The previous factorial series: `Fp 0 = 1`, `Fp (m+1) = F m`. -/
noncomputable def Fp : ℕ → PowerSeries ℚ
  | 0 => 1
  | m + 1 => F m

/-- Generating function of row m of A111528. -/
noncomputable def R (m : ℕ) : PowerSeries ℚ := PowerSeries.mk (T m)

theorem T_zero (m : ℕ) : T m 0 = 1 := by
  cases m with
  | zero => simp [T]
  | succ m => show nextRow m (T m) 0 = 1; rw [nextRow]

theorem T_succ_succ (m k : ℕ) : T (m + 1) (k + 1) =
    (T m (k + 2) - T m (k + 1)) / (m + 1) - ∑ j : Fin k, T (m + 1) (j + 1) * T m (k - j) := by
  show nextRow m (T m) (k + 1) = _
  rw [nextRow]
  rfl

theorem key_rec (m : ℕ) (h1 : T m 1 = 1) :
    C ((m : ℚ) + 1) * (X * (R (m + 1) * R m)) = R m - 1 + C (m : ℚ) * (X * R m) := by
  ext k
  rcases k with _ | k
  · simp [R, T_zero]
  · rw [coeff_C_mul, coeff_succ_X_mul, map_add, map_sub, coeff_C_mul, coeff_succ_X_mul,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (R (m + 1)) * coeff j (R m))]
    simp only [R, coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, sub_zero]
    rcases k with _ | k
    · simp [T_zero, h1]; ring
    · rw [Finset.sum_range_succ, Finset.sum_range_succ', T_succ_succ, T_zero]
      simp only [Nat.sub_self, T_zero, Nat.sub_zero, Nat.add_sub_add_right, mul_one, one_mul]
      rw [Fin.sum_univ_eq_sum_range (fun j => T (m + 1) (j + 1) * T m (k - j))]
      field_simp
      ring

theorem hf (j : ℕ) : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity

theorem fac_div (j : ℕ) : ((j + 1).factorial : ℚ) / (j.factorial : ℚ) = j + 1 := by
  rw [Nat.factorial_succ]; push_cast; field_simp [hf j]

theorem F_rec (m : ℕ) :
    C ((m : ℚ) + 1) * (X * F (m + 1)) = F m - Fp m + C (m : ℚ) * (X * F m) := by
  ext k
  rcases k with _ | k
  · cases m <;> simp [F, Fp] <;> rw [div_self (hf _), div_self (hf _)] <;> ring
  · rw [coeff_C_mul, coeff_succ_X_mul, map_add, map_sub, coeff_C_mul, coeff_succ_X_mul]
    cases m with
    | zero => simp [F, Fp, coeff_one, add_comm]
    | succ m =>
      simp only [F, Fp, coeff_mk]
      rw [show m + 1 + 1 + k = (m + k + 1) + 1 by ring, show m + 1 + (k + 1) = (m + k + 1) + 1 by ring,
        show m + (k + 1) = m + k + 1 by ring, show m + 1 + k = m + k + 1 by ring,
        Nat.factorial_succ (m + k + 1), Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      push_cast
      field_simp
      ring

theorem T_one_zero : T 0 1 = 1 := by simp [T]

theorem R_Fp (m : ℕ) : R m * Fp m = F m := by
  induction m with
  | zero => ext k; simp [R, Fp, F, T]
  | succ m ih =>
    have h1 : T m 1 = 1 := by
      cases m with
      | zero => exact T_one_zero
      | succ m =>
        have := congrArg (coeff 1) ih
        simp [R, Fp, F, coeff_mul, Finset.Nat.antidiagonal_succ, T_zero] at this
        rw [fac_div, fac_div, div_self (hf m)] at this
        push_cast at this
        linarith
    have key := key_rec m h1
    have hF := F_rec m
    have hmul : C ((m : ℚ) + 1) * X * (R (m + 1) * F m) = C ((m : ℚ) + 1) * X * F (m + 1) := by
      calc C ((m : ℚ) + 1) * X * (R (m + 1) * F m)
          = (C ((m : ℚ) + 1) * (X * (R (m + 1) * R m))) * Fp m := by rw [← ih]; ring
        _ = (R m - 1 + C (m : ℚ) * (X * R m)) * Fp m := by rw [key]
        _ = R m * Fp m - Fp m + C (m : ℚ) * (X * (R m * Fp m)) := by ring
        _ = C ((m : ℚ) + 1) * (X * F (m + 1)) := by rw [ih, hF]
        _ = C ((m : ℚ) + 1) * X * F (m + 1) := by ring
    have hne : C ((m : ℚ) + 1) * X ≠ 0 := by
      refine mul_ne_zero ?_ X_ne_zero
      intro h
      have := congrArg (constantCoeff) h
      simp at this
      linarith
    exact mul_left_cancel₀ hne hmul

/-- The g.f. `Σ (n+1)(n+5)!/24 x^n`. -/
noncomputable def G : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n : ℚ) + 1) * ((n + 5).factorial : ℚ) / 24

theorem B_eq : F 4 * PowerSeries.mk a = G := by
  ext n
  rw [mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (PowerSeries.mk a) * coeff j (F 4)),
    Finset.sum_range_succ]
  simp only [F, G, coeff_mk, Nat.sub_self, add_zero]
  have ha : a n = (((n + 6).factorial : ℚ) - 5 * (n + 5).factorial
      - ∑ i : Fin n, ((n + 4 - i).factorial : ℚ) * a i) / 24 := by rw [a]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((n + 4 - i).factorial : ℚ) * a i)] at ha
  have hs : ∑ x ∈ Finset.range n, a x * (((4 + (n - x)).factorial : ℚ) / ((4 : ℕ).factorial : ℚ)) =
      (∑ i ∈ Finset.range n, ((n + 4 - i).factorial : ℚ) * a i) / 24 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show 4 + (n - i) = n + 4 - i by omega]
    norm_num [Nat.factorial]
    ring
  rw [hs, ha, show n + 6 = (n + 5) + 1 by ring, Nat.factorial_succ (n + 5)]
  norm_num [Nat.factorial]
  push_cast
  ring

theorem G_rel : C (5 : ℚ) * (F 5 - F 4) = X * G := by
  ext k
  rcases k with _ | k
  · simp [F]
    rw [div_self (hf _), div_self (hf _)]
    ring
  · rw [coeff_C_mul, coeff_succ_X_mul, map_sub]
    simp only [F, G, coeff_mk]
    rw [show 5 + (k + 1) = (k + 5) + 1 by ring, show 4 + (k + 1) = k + 5 by ring,
      Nat.factorial_succ (k + 5)]
    norm_num [Nat.factorial]
    push_cast
    ring

theorem Xc : X * PowerSeries.mk (fun n => 5 * T 5 (n + 1)) = C (5 : ℚ) * (R 5 - 1) := by
  ext k
  rcases k with _ | k
  · simp [R, T_zero]
  · rw [coeff_succ_X_mul, coeff_C_mul, map_sub]
    simp [R, coeff_one]

end OMA.A177354Proof

open OMA.S_oeis_a177354 OMA.A177354Proof PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a177354.main := by
  intro n
  have h3 : R 5 * F 4 = F 5 := OMA.A177354Proof.R_Fp 5
  have hc := OMA.A177354Proof.Xc
  have hg := OMA.A177354Proof.G_rel
  have hb := OMA.A177354Proof.B_eq
  have hmul : X * OMA.A177354Proof.F 4 * PowerSeries.mk (fun n => 5 * T 5 (n + 1)) =
      X * OMA.A177354Proof.F 4 * PowerSeries.mk a := by
    calc X * OMA.A177354Proof.F 4 * PowerSeries.mk (fun n => 5 * T 5 (n + 1))
        = OMA.A177354Proof.F 4 * (X * PowerSeries.mk (fun n => 5 * T 5 (n + 1))) := by ring
      _ = OMA.A177354Proof.F 4 * (C (5 : ℚ) * (OMA.A177354Proof.R 5 - 1)) := by rw [hc]
      _ = C (5 : ℚ) * (OMA.A177354Proof.R 5 * OMA.A177354Proof.F 4 - OMA.A177354Proof.F 4) := by ring
      _ = C (5 : ℚ) * (OMA.A177354Proof.F 5 - OMA.A177354Proof.F 4) := by rw [h3]
      _ = X * OMA.A177354Proof.G := hg
      _ = X * (OMA.A177354Proof.F 4 * PowerSeries.mk a) := by rw [hb]
      _ = X * OMA.A177354Proof.F 4 * PowerSeries.mk a := by ring
  have hne : X * OMA.A177354Proof.F 4 ≠ 0 := by
    refine mul_ne_zero X_ne_zero ?_
    intro h
    have := congrArg (coeff 0) h
    simp [OMA.A177354Proof.F, Nat.factorial_ne_zero] at this
  have h := congrArg (coeff n) (mul_left_cancel₀ hne hmul)
  simp only [coeff_mk] at h
  rw [A111532, ← h]
