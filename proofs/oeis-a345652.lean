import OMAStatements.S_oeis_a345652
import Mathlib

/-!
# OEIS A345652: a(p)^2 = 1 (mod p) for every prime p

The hypothesis says A' = H A with A(0) = 1, where A = sum a(n) X^n / n! and
H = -X e^(-X) = sum g(k) X^k / k!, g(k) = (-1)^k k. Note g(0) = 0.

For an integer t let u_t(n) = n! [X^n] A^t. Then u_t(0) = 1 and
u_t(n+1) = t * sum_k C(n,k) g(k) u_t(n-k), so u_t(n) = P_n(t) for integer
polynomials P_n with P_n(0) = 0 (n >= 1) and deg P_n <= n/2 (because g(0) = 0).

1. A^(s+t) = A^s A^t gives u_(s+t)(p) = sum_k C(p,k) u_s(k) u_t(p-k), which is
   u_s(p) + u_t(p) mod p. Hence P_p(t) = t P_p(1) on all of ZMod p.
2. P_p - P_p(1) X has degree < p over ZMod p and vanishes on all p points, so it
   is zero: P_p(1) = [t^1] P_p = g(p-1) (mod p).
3. a(p) = P_p(1) = g(p-1) = (-1)^(p-1) (p-1) = (-1)^p (mod p), so a(p)^2 = 1.

In fact the proof shows a(p) = -1 (mod p) for odd p, and more generally
a(p) = g(p-1) (mod p) for any integer g with g(0) = 0. All power-series identities
are obtained from uniqueness of solutions of F' = K F (ode_unique).
-/

namespace OMA.A345652Proof

open Finset

/-- Exponential generating function of a sequence. -/
noncomputable def egf (x : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => x i / (i.factorial : ℚ)

theorem coeff_egf (x : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (egf x) = x n / (n.factorial : ℚ) := by
  simp [egf]

theorem coeff_egf_mul (x y : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (egf x * egf y) =
      (∑ k ∈ range (n + 1), (n.choose k : ℚ) * x k * y (n - k)) / (n.factorial : ℚ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_egf, coeff_egf, Nat.cast_choose ℚ hk]
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- Uniqueness for the linear differential equation `F' = K F`. -/
theorem ode_unique {F G K : PowerSeries ℚ} (hF : PowerSeries.derivative ℚ F = K * F)
    (hG : PowerSeries.derivative ℚ G = K * G)
    (h0 : PowerSeries.coeff 0 F = PowerSeries.coeff 0 G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      have e1 := congrArg (PowerSeries.coeff n) hF
      have e2 := congrArg (PowerSeries.coeff n) hG
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at e1 e2
      have hs : ∑ q ∈ antidiagonal n, PowerSeries.coeff q.1 K * PowerSeries.coeff q.2 F =
          ∑ q ∈ antidiagonal n, PowerSeries.coeff q.1 K * PowerSeries.coeff q.2 G := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        rw [ih q.2 (by omega)]
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hn (e1.trans (hs.trans e2.symm))

section General

variable (g : ℕ → ℤ)

/-- `P n` is a polynomial in `t`; its value at `t` is `n!` times the `n`-th
coefficient of `A ^ t`, where `A' = H A`, `H = ∑ g k X^k / k!`, `A(0) = 1`. -/
noncomputable def P : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => Polynomial.X * ∑ k : Fin (n + 1), ((n.choose k : ℤ) * g k) • P (n - k)
decreasing_by omega

theorem P_zero : P g 0 = 1 := by rw [P]

theorem P_succ (n : ℕ) : P g (n + 1) =
    Polynomial.X * ∑ k ∈ range (n + 1), ((n.choose k : ℤ) * g k) • P g (n - k) := by
  rw [P, Finset.sum_range (fun k => ((n.choose k : ℤ) * g k) • P g (n - k))]

noncomputable def u (s : ℤ) (n : ℕ) : ℤ := (P g n).eval s

theorem u_zero (s : ℤ) : u g s 0 = 1 := by simp [u, P_zero]

theorem u_succ (s : ℤ) (n : ℕ) : u g s (n + 1) =
    s * ∑ k ∈ range (n + 1), (n.choose k : ℤ) * g k * u g s (n - k) := by
  simp [u, P_succ, Polynomial.eval_finsetSum, mul_assoc]

noncomputable def H : PowerSeries ℚ := egf fun n => (g n : ℚ)

noncomputable def E (s : ℤ) : PowerSeries ℚ := egf fun n => (u g s n : ℚ)

theorem E_deriv (s : ℤ) :
    PowerSeries.derivative ℚ (E g s) = (s : ℚ) • (H g * E g s) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, H, E, coeff_egf_mul, coeff_egf,
    u_succ, Nat.factorial_succ]
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  simp only [smul_eq_mul]
  field_simp

theorem coeff_zero_E (s : ℤ) : PowerSeries.coeff 0 (E g s) = 1 := by
  simp [E, coeff_egf, u_zero]

theorem E_add (s t : ℤ) : E g (s + t) = E g s * E g t := by
  apply ode_unique (K := ((s + t : ℤ) : ℚ) • H g)
  · rw [E_deriv, smul_mul_assoc]
  · rw [Derivation.leibniz, E_deriv, E_deriv]
    simp only [smul_eq_mul, Algebra.smul_def, Int.cast_add, map_add]
    ring
  · rw [coeff_zero_E, PowerSeries.coeff_mul]
    simp [coeff_zero_E]

theorem u_add (s t : ℤ) (n : ℕ) :
    u g (s + t) n = ∑ k ∈ range (n + 1), (n.choose k : ℤ) * u g s k * u g t (n - k) := by
  have e := congrArg (PowerSeries.coeff n) (E_add g s t)
  rw [E, coeff_egf] at e
  rw [show E g s * E g t = egf (fun n => (u g s n : ℚ)) * egf (fun n => (u g t n : ℚ)) from rfl,
    coeff_egf_mul] at e
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [div_left_inj' h3] at e
  exact_mod_cast e

theorem u_at_zero (n : ℕ) : u g 0 (n + 1) = 0 := by
  simp [u_succ]

variable {p : ℕ} [hp : Fact p.Prime]

theorem u_add_one_mod (s : ℤ) :
    ((u g (s + 1) p : ℤ) : ZMod p) = (u g s p : ZMod p) + (u g 1 p : ZMod p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  rw [u_add]
  push_cast
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [u_zero]
    ring
  · intro k hk
    have hk := Finset.mem_range.mp hk
    have hd : q + 1 ∣ (q + 1).choose (k + 1) := hp.out.dvd_choose_self (by omega) (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]
    ring

theorem u_nat_mod (m : ℕ) : ((u g m p : ℤ) : ZMod p) = (m : ZMod p) * (u g 1 p : ZMod p) := by
  induction m with
  | zero =>
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
    have h0 : u g 0 p = 0 := by rw [hq]; exact u_at_zero g q
    simp [h0]
  | succ m ih =>
    have := u_add_one_mod g (p := p) (m : ℤ)
    push_cast at this ⊢
    rw [this, ih]
    ring

theorem natDegree_P (hg : g 0 = 0) : ∀ n, (P g n).natDegree ≤ n / 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [P_zero]
    | succ n =>
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp [P_succ, hg]
      · rw [P_succ]
        have hS : (∑ k ∈ range (n + 1), ((n.choose k : ℤ) * g k) • P g (n - k)).natDegree
            ≤ (n - 1) / 2 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; simp [hg]
          · refine (Polynomial.natDegree_smul_le _ _).trans ((ih (n - k) (by omega)).trans ?_)
            exact Nat.div_le_div_right (by omega)
        refine (Polynomial.natDegree_mul_le).trans ?_
        have := Polynomial.natDegree_X_le (R := ℤ)
        omega

theorem coeff_P_zero (m : ℕ) : (P g m).coeff 0 = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [P_zero]
  | succ m => simp [P_succ]

theorem coeff_P_one (n : ℕ) : (P g (n + 1)).coeff 1 = g n := by
  rw [P_succ, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_smul, coeff_P_zero, smul_eq_mul]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have := Finset.mem_range.mp hk
    have : n - k ≠ 0 := by omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- The congruence `a p ≡ g (p - 1) (mod p)` when `g 0 = 0`. -/
theorem u_one_mod (hg : g 0 = 0) : ((u g 1 p : ℤ) : ZMod p) = (g (p - 1) : ZMod p) := by
  have hp2 := hp.out.two_le
  set D : Polynomial (ZMod p) :=
    (P g p).map (Int.castRingHom (ZMod p)) - Polynomial.C ((u g 1 p : ℤ) : ZMod p) * Polynomial.X
    with hD
  have hzero : D = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero D Function.injective_id
      (fun r => ?_) ?_
    · have hr : r = (((r.val : ℕ) : ℤ) : ZMod p) := by simp
      dsimp only [id]
      rw [hD, Polynomial.eval_sub, hr, Polynomial.eval_intCast_map, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      have := u_nat_mod g (p := p) r.val
      simp only [u] at this
      simp only [eq_intCast, Int.cast_natCast]
      rw [this]; simp only [u]; ring
    · rw [ZMod.card]
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (Polynomial.natDegree_map_le).trans_lt ?_
        have := natDegree_P g hg p
        omega
      · refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
        have := Polynomial.natDegree_X_le (R := ZMod p)
        omega
  have h1 := congrArg (fun q => Polynomial.coeff q 1) hzero
  have hc : (P g p).coeff 1 = g (p - 1) := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
    rw [hq, coeff_P_one, Nat.add_sub_cancel]
  simp only [hD, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_zero, hc, if_true, eq_intCast] at h1
  rw [sub_eq_zero] at h1
  exact h1.symm

end General

end OMA.A345652Proof

open OMA.A345652Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a345652.main := by
  intro a ha0 hA p hp
  have := Fact.mk hp
  simp only at hA
  set g : ℕ → ℤ := fun k => (-1) ^ k * (k : ℤ) with hg
  have hg0 : g 0 = 0 := by simp [hg]
  have hH : (-PowerSeries.X * PowerSeries.mk (fun n => (-1 : ℚ) ^ n / (Nat.factorial n : ℚ)))
      = H g := by
    ext n
    rw [H, coeff_egf, neg_mul, map_neg]
    cases n with
    | zero => simp [hg]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, Nat.factorial_succ]
      have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
      simp only [hg]
      push_cast
      field_simp
      ring
  have hAE : PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) = E g 1 := by
    refine ode_unique (K := H g) (by rw [hA, hH]) ?_ ?_
    · rw [E_deriv]; simp
    · rw [coeff_zero_E]; simp [ha0]
  have hap : a p = u g 1 p := by
    have e := congrArg (PowerSeries.coeff p) hAE
    rw [E, coeff_egf, PowerSeries.coeff_mk] at e
    have h3 : (p.factorial : ℚ) ≠ 0 := by positivity
    rw [div_left_inj' h3] at e
    exact_mod_cast e
  have key := u_one_mod g (p := p) hg0
  rw [← ZMod.intCast_eq_intCast_iff, hap]
  push_cast
  rw [key]
  simp only [hg]
  push_cast
  rw [Nat.cast_sub hp.one_le, ZMod.natCast_self]
  rw [mul_pow, ← pow_mul, mul_comm (p - 1) 2, pow_mul]
  norm_num
