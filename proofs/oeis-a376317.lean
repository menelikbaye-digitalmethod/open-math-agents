import OMAStatements.S_oeis_a376317
import Mathlib

/-!
Write `Q_n(k) = P(n, n + k)` and let `A_k = Σ_n Q_n(k) xⁿ` be the generating function of the
`k`-th off-diagonal. The recursion of `P` says exactly
`A_0 = 1 + x A_1`, `A_k = A_{k-1} + x A_{k+1+f(k)}` for `k ≥ 1`, and every `A_k` has constant term
`1`. Moreover `P(n, m) = P(m-1, m) = [x^(m-1)] A_1` for `1 ≤ m ≤ n`. So it is enough to exhibit
such a family with `A_1 = S`, the large Schröder series (`S = 1 + xS + xS²`).

* `f = f2`: `A_{2j+1} = S^(j+1)` and `A_{2j} = S^j + x S^(j+1)`.
* `f = f3`: with `T = S(1+S)/2` (so `T = S + xST`): `A_0 = 1 + xS`, `A_{3j+1} = S Tʲ`,
  `A_{3j+2} = S Tʲ + x S T^(j+1)` and `A_{3j+3} = S² Tʲ`.

Every required identity is a multiple of `S = 1 + xS + xS²` or `2T = S(1+S)`.
-/

namespace OMA.P376317

open OMA.S_oeis_a376317 PowerSeries

/-! ### The generic reduction -/

/-- A family of power series encoding the columns of `P f`. -/
structure Good (f : ℕ → ℕ) (A : ℕ → PowerSeries ℚ) : Prop where
  cc : ∀ k, constantCoeff (A k) = 1
  zero : A 0 = 1 + X * A 1
  step : ∀ k, 1 ≤ k → A k = A (k - 1) + X * A (k + 1 + f k)

/-- The claimed closed form of `P f n m`. -/
noncomputable def F (A : ℕ → PowerSeries ℚ) (n m : ℕ) : ℚ :=
  if m ≤ n then (if m = 0 then 1 else coeff (m - 1) (A 1)) else coeff n (A (m - n))

lemma P_zero (f : ℕ → ℕ) (m : ℕ) : P f 0 m = 1 := by rw [P]

lemma P_succ (f : ℕ → ℕ) (n m : ℕ) : P f (n + 1) m =
    if m ≤ n + 1 then P f n m else P f (n + 1) (m - 1) + P f n (m + f (m - (n + 1))) := by
  rw [P]

lemma F_diag (A : ℕ → PowerSeries ℚ) (n : ℕ) : F A (n + 1) (n + 1) = coeff n (A 1) := by
  unfold F
  rw [if_pos le_rfl, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]

theorem P_eq {f : ℕ → ℕ} {A : ℕ → PowerSeries ℚ} (hA : Good f A) :
    ∀ n m, (P f n m : ℚ) = F A n m := by
  intro n
  induction n with
  | zero =>
    intro m
    rw [P_zero]
    unfold F
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [if_neg (by omega), coeff_zero_eq_constantCoeff_apply, hA.cc]
      simp
  | succ n ih =>
    intro m
    induction m with
    | zero =>
      rw [P_succ, if_pos (Nat.zero_le _), ih]
      simp [F]
    | succ m ihm =>
      rw [P_succ]
      split_ifs with h
      · rw [ih]
        unfold F
        by_cases h2 : m + 1 ≤ n
        · simp [h2, h]
        · obtain rfl : m = n := by omega
          simp
      · push_cast
        rw [ihm, ih]
        have e1 : F A n (m + 1 + f (m - n)) = coeff n (A (m - n + 1 + f (m - n))) := by
          unfold F
          rw [if_neg (show ¬ (m + 1 + f (m - n) ≤ n) by omega),
            show m + 1 + f (m - n) - n = m - n + 1 + f (m - n) by omega]
        have e2 : F A (n + 1) (m + 1) = coeff (n + 1) (A (m - n)) := by
          unfold F
          rw [if_neg h, show m + 1 - (n + 1) = m - n by omega]
        rw [e1, e2, hA.step (m - n) (by omega), map_add, coeff_succ_X_mul]
        by_cases h3 : m ≤ n + 1
        · obtain rfl : m = n + 1 := by omega
          rw [F_diag, show n + 1 - n - 1 = 0 by omega, show n + 1 - n = 1 by omega, hA.zero,
            map_add, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
        · have e3 : F A (n + 1) m = coeff (n + 1) (A (m - n - 1)) := by
            unfold F
            rw [if_neg h3, show m - (n + 1) = m - n - 1 by omega]
          rw [e3]

/-! ### The Schröder series -/

/-- The large Schröder series over `ℚ`. -/
noncomputable def S : PowerSeries ℚ := PowerSeries.map (Nat.castRingHom ℚ) largeSchroderSeries

lemma S_eq : S = 1 + X * S + X * S ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  rw [map_add, map_add, map_one, map_mul, map_mul, map_pow, map_X] at h
  exact h

lemma coeff_S (n : ℕ) : coeff n S = (Nat.largeSchroder n : ℚ) := by
  simp [S, coeff_map]

lemma ccS : constantCoeff S = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_S]
  simp

/-! ### The shift `f2` -/

noncomputable def A2 (k : ℕ) : PowerSeries ℚ :=
  if k % 2 = 1 then S ^ (k / 2 + 1) else S ^ (k / 2) + X * S ^ (k / 2 + 1)

lemma A2_odd (j : ℕ) : A2 (2 * j + 1) = S ^ (j + 1) := by
  unfold A2
  rw [if_pos (by omega), show (2 * j + 1) / 2 = j by omega]

lemma A2_even (j : ℕ) : A2 (2 * j) = S ^ j + X * S ^ (j + 1) := by
  unfold A2
  rw [if_neg (by omega), show 2 * j / 2 = j by omega]

lemma A2_one : A2 1 = S := by
  have h := A2_odd 0
  norm_num at h
  exact h

lemma good2 : Good f2 A2 where
  cc k := by
    unfold A2
    split_ifs <;> simp [ccS]
  zero := by
    rw [show A2 0 = S ^ 0 + X * S ^ (0 + 1) from A2_even 0, A2_one]
    ring
  step k hk := by
    obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j + 1 ∨ k = 2 * j + 2 :=
      ⟨(k - 1) / 2, by omega⟩
    · rw [show 2 * j + 1 - 1 = 2 * j by omega,
        show 2 * j + 1 + 1 + f2 (2 * j + 1) = 2 * (j + 1) + 1 by unfold f2; omega,
        A2_odd, A2_even, A2_odd]
      linear_combination S ^ j * S_eq
    · rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega,
        show 2 * j + 2 + 1 + f2 (2 * j + 2) = 2 * (j + 1) + 1 by unfold f2; omega,
        show 2 * j + 2 = 2 * (j + 1) by ring, A2_even, A2_odd, A2_odd]

/-! ### The shift `f3` -/

/-- `T = S (1 + S) / 2`. -/
noncomputable def T : PowerSeries ℚ := C (1 / 2 : ℚ) * (S * (1 + S))

lemma hT2 : 2 * T = S * (1 + S) := by
  have h : (2 : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
    rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from (map_ofNat C 2).symm, ← map_mul]
    norm_num
  rw [T, ← mul_assoc, h, one_mul]

lemma two_ne : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at this
  norm_num at this

lemma hTS : T = S + X * S * T := by
  have h : (2 : PowerSeries ℚ) * (T - (S + X * S * T)) = 0 := by
    linear_combination (1 - X * S) * hT2 + S * S_eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne)

lemma ccT : constantCoeff T = 1 := by
  rw [T, map_mul, map_mul, map_add, ccS, constantCoeff_C]
  norm_num

noncomputable def A3 (k : ℕ) : PowerSeries ℚ :=
  if k = 0 then 1 + X * S
  else if k % 3 = 1 then S * T ^ (k / 3)
  else if k % 3 = 2 then S * T ^ (k / 3) + X * (S * T ^ (k / 3 + 1))
  else S ^ 2 * T ^ (k / 3 - 1)

lemma A3_zero : A3 0 = 1 + X * S := by
  unfold A3
  rw [if_pos rfl]

lemma A3_a (j : ℕ) : A3 (3 * j + 1) = S * T ^ j := by
  unfold A3
  rw [if_neg (by omega), if_pos (by omega), show (3 * j + 1) / 3 = j by omega]

lemma A3_b (j : ℕ) : A3 (3 * j + 2) = S * T ^ j + X * (S * T ^ (j + 1)) := by
  unfold A3
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (3 * j + 2) / 3 = j by omega]

lemma A3_c (j : ℕ) : A3 (3 * j + 3) = S ^ 2 * T ^ j := by
  unfold A3
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (3 * j + 3) / 3 - 1 = j by omega]

lemma good3 : Good f3 A3 where
  cc k := by
    unfold A3
    split_ifs <;> simp [ccS, ccT]
  zero := by
    rw [A3_zero, show (1 : ℕ) = 3 * 0 + 1 from rfl, A3_a]
    ring
  step k hk := by
    obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, k = 3 * j + 1 ∨ k = 3 * j + 2 ∨ k = 3 * j + 3 :=
      ⟨(k - 1) / 3, by omega⟩
    · rw [show 3 * j + 1 + 1 + f3 (3 * j + 1) = 3 * j + 3 by unfold f3; split_ifs <;> omega,
        A3_a, A3_c]
      rcases j with _ | i
      · rw [show 3 * 0 + 1 - 1 = 0 from rfl, A3_zero]
        linear_combination S_eq
      · rw [show 3 * (i + 1) + 1 - 1 = 3 * i + 3 by omega, A3_c]
        linear_combination (S * T ^ i) * hTS
    · rw [show 3 * j + 2 - 1 = 3 * j + 1 by omega,
        show 3 * j + 2 + 1 + f3 (3 * j + 2) = 3 * (j + 1) + 1 by unfold f3; split_ifs <;> omega,
        A3_b, A3_a, A3_a]
    · rw [show 3 * j + 3 - 1 = 3 * j + 2 by omega,
        show 3 * j + 3 + 1 + f3 (3 * j + 3) = 3 * (j + 1) + 1 by unfold f3; split_ifs <;> omega,
        A3_c, A3_b, A3_a]
      linear_combination (S * T ^ j) * S_eq - (S * T ^ j * X) * hT2

lemma A3_one : A3 1 = S := by
  rw [show (1 : ℕ) = 3 * 0 + 1 from rfl, A3_a]
  ring

lemma diag {f : ℕ → ℕ} {A : ℕ → PowerSeries ℚ} (hA : Good f A) (h1 : A 1 = S) (n : ℕ) :
    P f (n + 1) (n + 1) = Nat.largeSchroder n := by
  have h := P_eq hA (n + 1) (n + 1)
  rw [F_diag, h1, coeff_S] at h
  exact_mod_cast h

end OMA.P376317

theorem OMA.solution : type_of% @OMA.S_oeis_a376317.main := fun n =>
  ⟨OMA.P376317.diag OMA.P376317.good2 OMA.P376317.A2_one n,
    OMA.P376317.diag OMA.P376317.good3 OMA.P376317.A3_one n⟩
