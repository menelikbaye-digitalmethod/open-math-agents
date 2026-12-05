import OMAStatements.S_oeis_a179508
import Mathlib

/-!
# Proof of OEIS A179508 (Sun-Zagier Theorem)

We define the linear functional `L : Polynomial (ZMod p) → ZMod p` by `L(X^k) = bell k`.
From the Bell recurrence `bell (k + 1) = ∑_{j=0}^k C(k, j) * bell j`, we have
`L(X * P(X)) = L(P(X + 1))` for all polynomials `P`.

For `P_m(X) = ∑_{k=0}^{p-1} (-m)^{p-1-k} X^k`, we have `(X + m) * P_m(X) = X^p + m` in `Polynomial (ZMod p)`,
so `P_m(X + 1) = P_{m+1}(X)`. Applying `L` to `X * P_m(X) = (X^p + m) - m * P_m(X)` gives
`L(P_{m+1}) = bell p + m - m * L(P_m)`.
Since `bell p ≡ 2 (mod p)` (Touchard's congruence, proved via `L((X + 1)^p - X^p - 1) = 0`),
we obtain the recurrence `h(m + 1) = 2 + m - m * h(m)` with `h(1) = 2`!
-/

namespace OeisA179508Proof

open Finset Polynomial

private lemma bell_zero : OMA.S_oeis_a179508.bell 0 = 1 := by
  rw [OMA.S_oeis_a179508.bell]

private lemma bell_succ (n : ℕ) : OMA.S_oeis_a179508.bell (n + 1) =
    ∑ j ∈ range (n + 1), Nat.choose n j * OMA.S_oeis_a179508.bell j := by
  rw [OMA.S_oeis_a179508.bell, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [Nat.add_sub_cancel, Nat.choose_symm (by omega), Nat.sub_sub_self (by omega)]

private lemma bell_one : OMA.S_oeis_a179508.bell 1 = 1 := by
  simp [bell_succ, bell_zero]

/-- The sequence `a(n)` defined by `a(0) = 0`, `a(1) = 2`, `a(n + 1) = 2 + n - n * a(n)`. -/
private def aSeq : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | n + 2 => 2 + (n + 1 : ℤ) - (n + 1 : ℤ) * aSeq (n + 1)

private lemma aSeq_succ (m : ℕ) (hm : 1 ≤ m) :
    aSeq (m + 1) = 2 + (m : ℤ) - (m : ℤ) * aSeq m := by
  cases m with
  | zero => omega
  | succ m' => rfl

/-- Linear functional `L(P) = ∑_k P.coeff k * bell k` over `ZMod p`. -/
private noncomputable def L (p : ℕ) : Polynomial (ZMod p) →ₗ[ZMod p] ZMod p :=
  lsum fun k => (OMA.S_oeis_a179508.bell k : ZMod p) • LinearMap.id

private lemma L_smul (p : ℕ) (c : ZMod p) (P : Polynomial (ZMod p)) :
    L p (C c * P) = c * L p P := by
  rw [C_mul', map_smul, smul_eq_mul]

private lemma L_X_pow (p : ℕ) (k : ℕ) :
    L p (X ^ k) = (OMA.S_oeis_a179508.bell k : ZMod p) := by
  simp [L, ← monomial_one_right_eq_X_pow]

private lemma L_C (p : ℕ) (c : ZMod p) : L p (C c) = c := by
  simp [L, bell_zero]

private lemma L_X_mul_eq_comp_add_one (p : ℕ) (P : Polynomial (ZMod p)) :
    L p (X * P) = L p (P.comp (X + 1)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, add_comp, map_add, map_add, ihP, ihQ]
  | monomial k c =>
    rw [monomial_comp, ← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', L_smul, L_X_pow,
      L_smul, add_pow, map_sum, bell_succ]
    push_cast
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← C_eq_natCast, mul_comm (X ^ j), L_smul, L_X_pow]

/-- Touchard's congruence `bell p ≡ 2 [MOD p]`: the falling factorials `F_m = X (X - 1) ⋯ (X - m + 1)`
satisfy `F_m(X + 1) = F_m + m F_(m-1)` and `X F_m = F_(m+1) + m F_m`, so `L(F_m) = 1` for all `m`;
and `F_p = X^p - X` in `Polynomial (ZMod p)`, so `bell p - bell 1 = 1`. -/
private noncomputable def fallPoly (p : ℕ) : ℕ → Polynomial (ZMod p)
  | 0 => 1
  | m + 1 => fallPoly p m * (X - C (m : ZMod p))

private lemma fallPoly_comp_add_one (p : ℕ) :
    ∀ m : ℕ, (fallPoly p (m + 1)).comp (X + 1) =
      fallPoly p (m + 1) + C ((m + 1 : ℕ) : ZMod p) * fallPoly p m := by
  intro m
  induction m with
  | zero =>
    simp [fallPoly]
  | succ m ih =>
    have h1 : (fallPoly p (m + 2)).comp (X + 1) =
        (fallPoly p (m + 1)).comp (X + 1) *
          (X - C (m : ZMod p)) := by
      simp only [fallPoly, mul_comp, sub_comp, X_comp,
                 C_comp]
      congr 1
      push_cast
      rw [map_add, map_one]
      ring
    rw [h1, ih, add_mul]
    simp only [fallPoly]
    push_cast
    simp only [map_add, map_one]
    ring

private lemma fallPoly_eq_prod (p m : ℕ) :
    fallPoly p m = ∏ i ∈ range m, (X - C (i : ZMod p)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [fallPoly, ih, prod_range_succ]

private lemma L_fallPoly (p : ℕ) : ∀ m : ℕ, L p (fallPoly p m) = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | m
    · simpa [fallPoly] using L_C p 1
    · rw [show fallPoly p 1 = X ^ 1 by simp [fallPoly], L_X_pow, bell_one, Nat.cast_one]
    · have hrel : fallPoly p (m + 2) =
          X * fallPoly p (m + 1) - C ((m + 1 : ℕ) : ZMod p) * fallPoly p (m + 1) := by
        simp only [fallPoly]
        ring
      rw [hrel, map_sub, L_X_mul_eq_comp_add_one, fallPoly_comp_add_one, map_add, L_smul, L_smul,
        ih (m + 1) (by omega), ih m (by omega)]
      ring

private lemma bell_prime_zmod {p : ℕ} (hp : p.Prime) :
    (OMA.S_oeis_a179508.bell p : ZMod p) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hprod : fallPoly p p = X ^ p - X := by
    have hm : (X ^ p - X : Polynomial (ZMod p)).Monic :=
      monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.one_lt)
    have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rw [ZMod.card] at hr
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
      rw [hr, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt]; simp), hr, fallPoly_eq_prod]
    refine prod_bij (fun i _ => (i : ZMod p)) (fun _ _ => mem_univ _) (fun i hi j hj h => ?_)
      (fun a _ => ⟨a.val, mem_range.2 a.val_lt, a.natCast_zmod_val⟩) fun _ _ => rfl
    rw [← ZMod.val_natCast_of_lt (mem_range.1 hi), h, ZMod.val_natCast_of_lt (mem_range.1 hj)]
  have hL := congrArg (L p) hprod
  rw [L_fallPoly, map_sub, L_X_pow, ← pow_one X, L_X_pow, bell_one, Nat.cast_one] at hL
  linear_combination -hL

/-- Helper polynomial `P_m(X) = ∑_{k=0}^{p-1} (-m)^{p-1-k} * X^k`. -/
private noncomputable def Pm (p : ℕ) (m : ZMod p) : Polynomial (ZMod p) :=
  ∑ k ∈ range p, C ((-m) ^ (p - 1 - k)) * X ^ k

private lemma mul_Pm_eq {p : ℕ} (hp : p.Prime) (m : ZMod p) :
    (X + C m) * Pm p m = X ^ p + C m := by
  have : Fact p.Prime := ⟨hp⟩
  have htel : (X - C (-m)) *
      ∑ k ∈ range p, C ((-m) ^ (p - 1 - k)) * X ^ k =
      X ^ p - C ((-m) ^ p) := by
    have h1 := geom_sum₂_mul (X : Polynomial (ZMod p)) (C (-m)) p
    have h2 : ∑ k ∈ range p, X ^ k * C (-m) ^ (p - 1 - k) =
        ∑ k ∈ range p, C ((-m) ^ (p - 1 - k)) * X ^ k := by
      apply sum_congr rfl
      intro k _
      rw [← map_pow, mul_comm]
    rw [h2, mul_comm] at h1
    rw [h1, map_pow]
  have hneg : X + C m = X - C (-m) := by
    rw [map_neg, sub_neg_eq_add]
  have hpow : (-m) ^ p = -m := ZMod.pow_card (-m)
  unfold Pm
  rw [hneg, htel, hpow, map_neg, sub_neg_eq_add]

private lemma Pm_comp_add_one {p : ℕ} (hp : p.Prime) (m : ZMod p) :
    (Pm p m).comp (X + 1) = Pm p (m + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (X + C (m + 1) : Polynomial (ZMod p)) ≠ 0 :=
    X_add_C_ne_zero (m + 1)
  apply mul_left_cancel₀ hne
  have h1 := congrArg (fun q => q.comp (X + 1)) (mul_Pm_eq hp m)
  simp only [mul_comp, add_comp, X_comp, C_comp,
             pow_comp] at h1
  have hxp : (X + 1 : Polynomial (ZMod p)) ^ p = X ^ p + 1 := by
    rw [add_pow_char, one_pow]
  have hlin : (X + 1 : Polynomial (ZMod p)) + C m =
      X + C (m + 1) := by
    rw [map_add, map_one]; ring
  rw [hlin, hxp] at h1
  rw [h1, mul_Pm_eq hp (m + 1), map_add, map_one]
  ring

private lemma L_Pm_succ {p : ℕ} (hp : p.Prime) (m : ZMod p) :
    L p (Pm p (m + 1)) = 2 + m - m * L p (Pm p m) := by
  have hmul : X * Pm p m = X ^ p + C m - C m * Pm p m := by
    linear_combination mul_Pm_eq hp m
  have hL := congrArg (L p) hmul
  rwa [L_X_mul_eq_comp_add_one, Pm_comp_add_one hp m, map_sub, map_add, L_X_pow, L_C, L_smul,
      bell_prime_zmod hp] at hL

private lemma L_Pm_eq_aSeq {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → L p (Pm p (n : ZMod p)) = (aSeq n : ZMod p) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have h0 := L_Pm_succ hp 0
      simp only [zero_add, add_zero, zero_mul, sub_zero] at h0
      simpa [aSeq] using h0
    | succ n' =>
      have hstep := L_Pm_succ hp ((n' + 1 : ℕ) : ZMod p)
      rw [ih (by omega)] at hstep
      rw [aSeq_succ (n' + 1) (by omega)]
      push_cast at hstep ⊢
      exact hstep

private lemma sun_zagier (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a179508.SatisfiesCongruence n (aSeq n) := by
  intro p hp hndvd
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hneg0 : (-(n : ZMod p)) ≠ 0 := neg_ne_zero.mpr hn0
  have hpow_card : (-(n : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hneg0
  have hsum : (∑ k ∈ range p, (OMA.S_oeis_a179508.bell k : ZMod p) * (-(n : ZMod p))⁻¹ ^ k) =
      L p (Pm p (n : ZMod p)) := by
    unfold Pm
    rw [map_sum]
    apply sum_congr rfl
    intro k hk
    have hkp : k ≤ p - 1 := by have := mem_range.mp hk; omega
    rw [L_smul, L_X_pow, mul_comm]
    congr 1
    have hinv : (-(n : ZMod p))⁻¹ ^ k = (-(n : ZMod p)) ^ (p - 1 - k) := by
      apply mul_right_cancel₀ (pow_ne_zero k hneg0)
      rw [← mul_pow, inv_mul_cancel₀ hneg0, one_pow, ← pow_add,
          Nat.sub_add_cancel hkp, hpow_card]
    exact hinv
  rw [hsum, L_Pm_eq_aSeq hp n hn]

private lemma unique_of_congr (n : ℕ) (hn : 1 ≤ n) (x y : ℤ)
    (hx : OMA.S_oeis_a179508.SatisfiesCongruence n x)
    (hy : OMA.S_oeis_a179508.SatisfiesCongruence n y) : x = y := by
  by_contra hne
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max n (x - y).natAbs + 1)
  have hndvd : ¬ p ∣ n := by
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hpx := hx p hp hndvd
  have hpy := hy p hp hndvd
  have hzeq : ((x - y : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, ← hpx, ← hpy, sub_self]
  have hdvdZ : (p : ℤ) ∣ (x - y) := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) p).mp hzeq
  have hdvdN : p ∣ (x - y).natAbs := Int.natCast_dvd.mp hdvdZ
  have hpos : 0 < (x - y).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hle := Nat.le_of_dvd hpos hdvdN
  have : (x - y).natAbs < p := by omega
  omega

private lemma aSeq_sign (n : ℕ) (hn : 3 ≤ n) : 0 < (-1 : ℤ) ^ (n - 1) * aSeq n := by
  suffices h : ∀ k ≥ 5, 2 ≤ (-1 : ℤ) ^ (k - 1) * aSeq k by
    rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | h5
    · decide
    · decide
    · linarith [h n h5]
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [aSeq_succ k (by omega), show k + 1 - 1 = k - 1 + 1 by omega, pow_succ]
    have hk' : (5 : ℤ) ≤ k := by exact_mod_cast hk
    rcases neg_one_pow_eq_or ℤ (k - 1) with h | h <;> rw [h] at ih ⊢ <;> nlinarith

end OeisA179508Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a179508.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact ⟨OeisA179508Proof.aSeq n, OeisA179508Proof.sun_zagier n hn,
      fun y hy => OeisA179508Proof.unique_of_congr n hn y (OeisA179508Proof.aSeq n) hy
        (OeisA179508Proof.sun_zagier n hn)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact OeisA179508Proof.sun_zagier _ (by decide)
  · intro n hn x hx
    rw [OeisA179508Proof.unique_of_congr n (by omega) x (OeisA179508Proof.aSeq n) hx
        (OeisA179508Proof.sun_zagier n (by omega))]
    exact OeisA179508Proof.aSeq_sign n hn
