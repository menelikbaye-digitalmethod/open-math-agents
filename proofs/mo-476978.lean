import OMAStatements.S_mo_476978
import Mathlib

-- Problem: MO 476978, the S-fraction coefficients a(n) equal the diagonal P(n,n) of the triangle.
-- Upstream: formal-conjectures statements/mo-476978.lean:0 (declaration OMA.S_mo_476978.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Existence: the coefficients of the tails are defined by recursion on the degree,
`w_k(0) = 1`, `w_k(n+1) = f(k) Sum_{i+j=n} w_{k+1}(i) w_k(j)`.
Value: put `E_h = W_0 W_1 ... W_h`. The tail equations give `E_0 = 1 + f(0) x E_1` and
`E_h = E_{h-1} + f(h) x E_{h+1}`, which is exactly the recurrence of the diagonals of `P` at
height `h = n - k`. By induction on `k` (and then on `h`), `[x^k] E_h = P(k+h, k)`; with `h = 0`
this is `[x^n] W_0 = P(n,n)`. -/

namespace MO476978Aux

open PowerSeries OMA.S_mo_476978

def w (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | _, 0 => 1
  | k, n + 1 => f k * ∑ i : Fin (n + 1), w f (k + 1) i * w f k (n - i)
termination_by _ n => n
decreasing_by all_goals (have hi := i.isLt; omega)

noncomputable def Wc (f : ℕ → ℤ) (k : ℕ) : PowerSeries ℤ := PowerSeries.mk (w f k)

theorem tails (f : ℕ → ℤ) : IsTails f (Wc f) := by
  intro k
  ext n
  rcases n with _ | n
  · simp [Wc, w]
  · have e : (1 : PowerSeries ℤ) + C (f k) * X * Wc f (k + 1) * Wc f k =
        1 + X * (C (f k) * (Wc f (k + 1) * Wc f k)) := by ring
    rw [e, map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul,
      coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Wc, coeff_mk]
    rw [w, Fin.sum_univ_eq_sum_range (fun i => w f (k + 1) i * w f k (n - i)) (n + 1)]

noncomputable def Eprod (W : ℕ → PowerSeries ℤ) (h : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range (h + 1), W j

theorem value (f : ℕ → ℤ) (W : ℕ → PowerSeries ℤ) (hW : IsTails f W) (n : ℕ) :
    coeff n (W 0) = P f n n := by
  have hc : ∀ j, constantCoeff (W j) = 1 := by
    intro j
    have := congrArg constantCoeff (hW j)
    simpa using this
  have E0 : Eprod W 0 = 1 + C (f 0) * X * Eprod W (0 + 1) := by
    unfold Eprod
    rw [Finset.prod_range_succ _ (0 + 1), Finset.prod_range_one]
    conv_lhs => rw [hW 0]
    ring
  have Es : ∀ h, Eprod W (h + 1) = Eprod W h + C (f (h + 1)) * X * Eprod W (h + 1 + 1) := by
    intro h
    unfold Eprod
    rw [Finset.prod_range_succ _ (h + 1 + 1), Finset.prod_range_succ _ (h + 1)]
    conv_lhs => rw [hW (h + 1)]
    ring
  have hcoef : ∀ (A B : PowerSeries ℤ) (c : ℤ) (k : ℕ),
      coeff (k + 1) (A + C c * X * B) = coeff (k + 1) A + c * coeff k B := by
    intro A B c k
    rw [show A + C c * X * B = A + X * (C c * B) by ring, map_add, coeff_succ_X_mul, coeff_C_mul]
  have claim : ∀ k h, coeff k (Eprod W h) = P f (k + h) k := by
    intro k
    induction k with
    | zero =>
      intro h
      rw [coeff_zero_eq_constantCoeff_apply, Eprod, map_prod]
      rw [Finset.prod_eq_one (fun j _ => hc j), P]
      simp
    | succ k ih =>
      intro h
      induction h with
      | zero =>
        rw [E0, show (1 : PowerSeries ℤ) + C (f 0) * X * Eprod W (0 + 1) =
          1 + C (f 0) * X * Eprod W (0 + 1) from rfl, hcoef, coeff_one, if_neg (Nat.succ_ne_zero k),
          zero_add, ih (0 + 1)]
        conv_rhs => rw [P]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hz : P f k (k + 1) = 0 := by
          rw [P, dif_pos (by omega)]
        simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_self, zero_add]
        rw [hz, zero_add]
      | succ h ih2 =>
        rw [Es h, hcoef, ih2, ih (h + 1 + 1)]
        conv_rhs => rw [P]
        rw [dif_neg (by omega), dif_neg (by omega),
          show k + 1 + (h + 1) - 1 = k + 1 + h by omega,
          show k + 1 + (h + 1) - (k + 1) = h + 1 by omega,
          show k + 1 - 1 = k by omega,
          show k + 1 + (h + 1) = k + (h + 1 + 1) by omega]
  have h0 : Eprod W 0 = W 0 := by
    unfold Eprod
    rw [Finset.prod_range_one]
  rw [← h0, claim n 0, Nat.add_zero]

theorem solve : ∀ f : ℕ → ℤ,
    (∃ W : ℕ → PowerSeries ℤ, IsTails f W) ∧
      ∀ W : ℕ → PowerSeries ℤ, IsTails f W → ∀ n : ℕ, coeff n (W 0) = P f n n :=
  fun f => ⟨⟨Wc f, tails f⟩, fun W hW n => value f W hW n⟩

end MO476978Aux

theorem OMA.solution : type_of% @OMA.S_mo_476978.main := MO476978Aux.solve
