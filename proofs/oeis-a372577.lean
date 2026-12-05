import OMAStatements.S_oeis_a372577
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a372577

open OMA.S_oeis_a372577

/-! ### Part 1: General properties of `compPS` and `(ZMod 4)⟦X⟧` -/

private lemma four_eq_zero_ps : (4 : PowerSeries (ZMod 4)) = 0 := by
  change PowerSeries.C (4 : ZMod 4) = 0
  rw [show (4 : ZMod 4) = 0 by decide, map_zero]

private lemma mul_cancel_unit_zmod4 {f g : PowerSeries (ZMod 4)}
    (hf : PowerSeries.constantCoeff f = 1) (h : f * g = 0) : g = 0 := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hcoeff : PowerSeries.coeff n (f * g) = 0 := by rw [h, map_zero]
    rw [PowerSeries.coeff_mul] at hcoeff
    have hsingle : ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g =
        PowerSeries.coeff 0 f * PowerSeries.coeff n g := by
      rw [Finset.sum_eq_single (0, n)]
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        have hlt : p.2 < n := by
          rcases p with ⟨a, b⟩
          have hne' : ¬ (a = 0 ∧ b = n) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
          omega
        rw [ih p.2 hlt, map_zero, mul_zero]
      · intro hnot
        exfalso; apply hnot; rw [Finset.mem_antidiagonal]; omega
    rw [hsingle, PowerSeries.coeff_zero_eq_constantCoeff, hf, one_mul] at hcoeff
    rw [map_zero]
    exact hcoeff

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) :
    ∀ k n : ℕ, n < k → PowerSeries.coeff n (g ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases hb : b = 0
    · subst hb
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_zero]
    · rw [ih a (by omega), zero_mul]

private lemma coeff_pow_eq_zero_of_lt2 {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) (hg1 : PowerSeries.coeff 1 g = 0) :
    ∀ k n : ℕ, n < 2 * k → PowerSeries.coeff n (g ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases hb0 : b = 0
    · subst hb0; rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_zero]
    · by_cases hb1 : b = 1
      · subst hb1; rw [hg1, mul_zero]
      · rw [ih a (by omega), zero_mul]

private lemma compPS_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f g : PowerSeries R) :
    PowerSeries.map φ (compPS f g) = compPS (PowerSeries.map φ f) (PowerSeries.map φ g) := by
  ext n
  simp only [compPS, PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => by rw [← map_pow, PowerSeries.coeff_map]

private lemma compPS_one {R : Type*} [CommRing R] (g : PowerSeries R) :
    compPS 1 g = 1 := by
  ext n
  simp only [compPS, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro k _ hk; simp [hk]
  · intro h0; exfalso; apply h0; simp

private lemma compPS_X {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) :
    compPS PowerSeries.X g = g := by
  ext n
  simp only [compPS, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hg0]
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk; simp [hk]
    · intro h1; exfalso; apply h1; simp

private lemma compPS_add {R : Type*} [CommRing R] (f h g : PowerSeries R) :
    compPS (f + h) g = compPS f g + compPS h g := by
  ext n
  simp only [compPS, map_add, PowerSeries.coeff_mk, add_mul, Finset.sum_add_distrib]

private lemma compPS_sub {R : Type*} [CommRing R] (f h g : PowerSeries R) :
    compPS (f - h) g = compPS f g - compPS h g := by
  ext n
  simp only [compPS, map_sub, PowerSeries.coeff_mk, sub_mul, Finset.sum_sub_distrib]

private lemma compPS_C_mul {R : Type*} [CommRing R] (c : R) (f g : PowerSeries R) :
    compPS (PowerSeries.C c * f) g = PowerSeries.C c * compPS f g := by
  ext n
  simp only [compPS, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_assoc, ← Finset.mul_sum]

private lemma compPS_mul {R : Type*} [CommRing R] (f h : PowerSeries R) {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) :
    compPS (f * h) g = compPS f g * compPS h g := by
  ext n
  simp only [compPS, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hrhs : ∑ p ∈ Finset.antidiagonal n,
      (∑ j ∈ Finset.range (p.1 + 1), PowerSeries.coeff j f * PowerSeries.coeff p.1 (g ^ j)) *
      (∑ l ∈ Finset.range (p.2 + 1), PowerSeries.coeff l h * PowerSeries.coeff p.2 (g ^ l)) =
      ∑ p ∈ Finset.antidiagonal n,
      (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j f * PowerSeries.coeff p.1 (g ^ j)) *
      (∑ l ∈ Finset.range (n + 1), PowerSeries.coeff l h * PowerSeries.coeff p.2 (g ^ l)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    congr 1
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
      rw [Finset.mem_range] at hj
      rw [coeff_pow_eq_zero_of_lt hg0 j p.1 (by omega), mul_zero]
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl => ?_
      rw [Finset.mem_range] at hl
      rw [coeff_pow_eq_zero_of_lt hg0 l p.2 (by omega), mul_zero]
  rw [hrhs]
  have hswap : ∑ p ∈ Finset.antidiagonal n,
      (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j f * PowerSeries.coeff p.1 (g ^ j)) *
      (∑ l ∈ Finset.range (n + 1), PowerSeries.coeff l h * PowerSeries.coeff p.2 (g ^ l)) =
      ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        PowerSeries.coeff j f * PowerSeries.coeff l h * PowerSeries.coeff n (g ^ (j + l)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_add, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hswap]
  have hgroup : ∑ k ∈ Finset.range (n + 1),
      (∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 h) *
        PowerSeries.coeff n (g ^ k) =
      ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        PowerSeries.coeff j f * PowerSeries.coeff l h * PowerSeries.coeff n (g ^ (j + l)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    symm
    rw [← Finset.sum_product']
    refine (Finset.sum_subset (s₁ := ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
      (fun p => p.1 + p.2 ≤ n)) (Finset.filter_subset _ _) ?_).symm.trans ?_
    · intro p hp hnot
      simp only [Finset.mem_filter, hp, true_and, not_le] at hnot
      rw [coeff_pow_eq_zero_of_lt hg0 (p.1 + p.2) n hnot, mul_zero]
    · refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
        exact ⟨by omega, trivial⟩
      · intro p1 _ p2 _ h
        exact congrArg Sigma.snd h
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hq
        refine ⟨q.2, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · cases q; simp only [Sigma.mk.inj_iff] at hq ⊢; exact ⟨hq.2, heq_of_eq rfl⟩
      · intro p _; rfl
  exact hgroup

private lemma compPS_X_pow {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) :
    ∀ k : ℕ, compPS (PowerSeries.X ^ k) g = g ^ k := by
  intro k
  induction k with
  | zero => simpa using compPS_one g
  | succ m ih =>
    rw [pow_succ, pow_succ, compPS_mul _ _ hg0, ih, compPS_X hg0]

private lemma two_mul_pow_add_two (G H : PowerSeries (ZMod 4)) :
    ∀ k : ℕ, 2 * (G + 2 * H) ^ k = 2 * G ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    calc 2 * (G + 2 * H) ^ (m + 1)
        = (2 * (G + 2 * H) ^ m) * (G + 2 * H) := by ring
      _ = (2 * G ^ m) * (G + 2 * H) := by rw [ih]
      _ = 2 * G ^ (m + 1) + 4 * (G ^ m * H) := by ring
      _ = 2 * G ^ (m + 1) + 0 * (G ^ m * H) := by rw [four_eq_zero_ps]
      _ = 2 * G ^ (m + 1) := by ring

private lemma two_mul_compPS_add_two (F G H : PowerSeries (ZMod 4)) :
    2 * compPS F (G + 2 * H) = 2 * compPS F G := by
  ext n
  change PowerSeries.coeff n (PowerSeries.C (2 : ZMod 4) * compPS F (G + 2 * H)) =
         PowerSeries.coeff n (PowerSeries.C (2 : ZMod 4) * compPS F G)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, compPS, compPS,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := congrArg (PowerSeries.coeff n) (two_mul_pow_add_two G H k)
  change PowerSeries.coeff n (PowerSeries.C (2 : ZMod 4) * (G + 2 * H) ^ k) =
         PowerSeries.coeff n (PowerSeries.C (2 : ZMod 4) * G ^ k) at hk
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hk
  calc (2 : ZMod 4) * (PowerSeries.coeff k F * PowerSeries.coeff n ((G + 2 * H) ^ k))
      = PowerSeries.coeff k F * ((2 : ZMod 4) * PowerSeries.coeff n ((G + 2 * H) ^ k)) := by ring
    _ = PowerSeries.coeff k F * ((2 : ZMod 4) * PowerSeries.coeff n (G ^ k)) := by rw [hk]
    _ = (2 : ZMod 4) * (PowerSeries.coeff k F * PowerSeries.coeff n (G ^ k)) := by ring

private lemma coeff_X_pow_mul_eq {R : Type*} [CommRing R] (k : ℕ) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) =
      if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  rw [PowerSeries.coeff_mul]
  split_ifs with hk
  · rw [Finset.sum_eq_single (k, n - k)]
    · rw [PowerSeries.coeff_X_pow, if_pos rfl, one_mul]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have hne1 : p.1 ≠ k := fun h => hne (Prod.ext h (by omega))
      rw [PowerSeries.coeff_X_pow, if_neg hne1, zero_mul]
    · intro hnot
      exfalso; apply hnot; rw [Finset.mem_antidiagonal]; omega
  · apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have hne1 : p.1 ≠ k := by omega
    rw [PowerSeries.coeff_X_pow, if_neg hne1, zero_mul]

/-! ### Part 2: Explicit solution `Bseries` in `(ZMod 4)⟦X⟧` -/

private noncomputable def Useries : PowerSeries (ZMod 4) :=
  PowerSeries.mk fun n => if n = 0 then 0 else 1

private noncomputable def Wseries : PowerSeries (ZMod 4) :=
  PowerSeries.mk fun n => if n % 6 = 3 then 1 else 0

private noncomputable def Bseries : PowerSeries (ZMod 4) :=
  Useries + 2 * Wseries

private lemma Useries_eq :
    (1 - (PowerSeries.X : PowerSeries (ZMod 4))) * Useries = PowerSeries.X := by
  ext n
  rw [sub_mul, one_mul, map_sub, show (PowerSeries.X : PowerSeries (ZMod 4)) * Useries =
    PowerSeries.X ^ 1 * Useries by rw [pow_one], coeff_X_pow_mul_eq]
  cases n with
  | zero => simp [Useries]
  | succ m =>
    cases m with
    | zero => simp [Useries]
    | succ r =>
      simp only [Useries, PowerSeries.coeff_mk, PowerSeries.coeff_X]
      simp [show 1 ≤ r + 1 + 1 by omega]

private lemma Wseries_eq :
    (1 - (PowerSeries.X : PowerSeries (ZMod 4)) ^ 6) * Wseries = PowerSeries.X ^ 3 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul_eq, PowerSeries.coeff_X_pow]
  by_cases h6 : 6 ≤ n
  · rw [if_pos h6, if_neg (by omega)]
    simp only [Wseries, PowerSeries.coeff_mk]
    have hmod : (n - 6) % 6 = n % 6 := by omega
    rw [hmod, sub_self]
  · rw [if_neg h6, sub_zero]
    simp only [Wseries, PowerSeries.coeff_mk]
    by_cases h3 : n = 3
    · subst h3; simp
    · rw [if_neg (by omega), if_neg h3]

private lemma Bseries_props :
    PowerSeries.constantCoeff Bseries = 0 ∧
    PowerSeries.coeff 1 Bseries = 1 ∧
    Bseries ^ 2 = compPS Bseries (compPS Bseries (PowerSeries.X * Bseries + PowerSeries.X * Bseries ^ 2)) := by
  have hU0 : PowerSeries.constantCoeff Useries = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [Useries]
  have hW0 : PowerSeries.constantCoeff Wseries = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [Wseries]
  have hU1 : PowerSeries.coeff 1 Useries = 1 := by simp [Useries]
  have hW1 : PowerSeries.coeff 1 Wseries = 0 := by simp [Wseries]
  have hB0 : PowerSeries.constantCoeff Bseries = 0 := by simp [Bseries, hU0, hW0]
  have hB1 : PowerSeries.coeff 1 Bseries = 1 := by
    simp only [Bseries, map_add, hU1,
      show (2 : PowerSeries (ZMod 4)) = PowerSeries.C (2 : ZMod 4) from rfl,
      PowerSeries.coeff_C_mul, hW1, mul_zero, add_zero]
  refine ⟨hB0, hB1, ?_⟩
  let X : PowerSeries (ZMod 4) := PowerSeries.X
  have hXU : (1 - X) * Useries = X := Useries_eq
  have hXW : (1 - X ^ 6) * Wseries = X ^ 3 := Wseries_eq
  have hB2 : Bseries ^ 2 = Useries ^ 2 := by
    calc Bseries ^ 2
        = (Useries + 2 * Wseries) ^ 2 := rfl
      _ = Useries ^ 2 + 4 * (Useries * Wseries + Wseries ^ 2) := by ring
      _ = Useries ^ 2 + 0 * (Useries * Wseries + Wseries ^ 2) := by rw [four_eq_zero_ps]
      _ = Useries ^ 2 := by ring
  have hX1U : X * (1 + Useries) = Useries := by
    have : X + X * Useries = Useries := by linear_combination -hXU
    linear_combination this
  set G : PowerSeries (ZMod 4) := X * Bseries + X * Bseries ^ 2
  have hG_eq : G = Useries ^ 2 + 2 * (X * Wseries) := by
    calc G = X * Bseries + X * Bseries ^ 2 := rfl
      _ = X * (Useries + 2 * Wseries) + X * Useries ^ 2 := by rw [hB2]; rfl
      _ = X * (1 + Useries) * Useries + 2 * (X * Wseries) := by ring
      _ = Useries * Useries + 2 * (X * Wseries) := by rw [hX1U]
      _ = Useries ^ 2 + 2 * (X * Wseries) := by ring
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    simp [G, X, hB0]
  have hU_G : (1 - G) * compPS Useries G = G := by
    have := congrArg (fun f => compPS f G) hXU
    rw [compPS_mul _ _ hG0, compPS_sub, compPS_one, compPS_X hG0] at this
    exact this
  -- Explicit inverse Q of (1 - G)
  let Q : PowerSeries (ZMod 4) :=
    (1 + 2 * X) * (1 - X) ^ 2 * (1 + 2 * X * (1 - X) ^ 2 * Wseries)
  have h1mX2_U2 : (1 - X) ^ 2 * Useries ^ 2 = X ^ 2 := by
    calc (1 - X) ^ 2 * Useries ^ 2 = ((1 - X) * Useries) ^ 2 := by ring
      _ = X ^ 2 := by rw [hXU]
  have h1mX2_G : (1 - X) ^ 2 * G = X ^ 2 + 2 * X * (1 - X) ^ 2 * Wseries := by
    rw [hG_eq]
    calc (1 - X) ^ 2 * (Useries ^ 2 + 2 * (X * Wseries))
        = (1 - X) ^ 2 * Useries ^ 2 + 2 * X * (1 - X) ^ 2 * Wseries := by ring
      _ = X ^ 2 + 2 * X * (1 - X) ^ 2 * Wseries := by rw [h1mX2_U2]
  have hQ_inv : Q * (1 - G) = 1 := by
    have hstep1 : (1 - X) ^ 2 * (1 - G) = 1 - 2 * X - 2 * X * (1 - X) ^ 2 * Wseries := by
      calc (1 - X) ^ 2 * (1 - G) = (1 - X) ^ 2 - (1 - X) ^ 2 * G := by ring
        _ = (1 - X) ^ 2 - (X ^ 2 + 2 * X * (1 - X) ^ 2 * Wseries) := by rw [h1mX2_G]
        _ = 1 - 2 * X - 2 * X * (1 - X) ^ 2 * Wseries := by ring
    have hstep2 : (1 + 2 * X) * (1 - X) ^ 2 * (1 - G) = 1 - 2 * X * (1 - X) ^ 2 * Wseries := by
      calc (1 + 2 * X) * (1 - X) ^ 2 * (1 - G)
          = (1 + 2 * X) * ((1 - X) ^ 2 * (1 - G)) := by ring
        _ = (1 + 2 * X) * (1 - 2 * X - 2 * X * (1 - X) ^ 2 * Wseries) := by rw [hstep1]
        _ = 1 - 2 * X * (1 - X) ^ 2 * Wseries - 4 * (X ^ 2 + X ^ 2 * (1 - X) ^ 2 * Wseries) := by ring
        _ = 1 - 2 * X * (1 - X) ^ 2 * Wseries - 0 * (X ^ 2 + X ^ 2 * (1 - X) ^ 2 * Wseries) := by
              rw [four_eq_zero_ps]
        _ = 1 - 2 * X * (1 - X) ^ 2 * Wseries := by ring
    calc Q * (1 - G)
        = (1 + 2 * X * (1 - X) ^ 2 * Wseries) * ((1 + 2 * X) * (1 - X) ^ 2 * (1 - G)) := by
            dsimp [Q]; ring
      _ = (1 + 2 * X * (1 - X) ^ 2 * Wseries) * (1 - 2 * X * (1 - X) ^ 2 * Wseries) := by
            rw [hstep2]
      _ = 1 - 4 * (X * (1 - X) ^ 2 * Wseries) ^ 2 := by ring
      _ = 1 - 0 * (X * (1 - X) ^ 2 * Wseries) ^ 2 := by rw [four_eq_zero_ps]
      _ = 1 := by ring
  have hcompUG : compPS Useries G =
      X ^ 2 + 2 * X ^ 3 + 2 * X * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries := by
    have h1 : compPS Useries G = Q * G := by
      calc compPS Useries G = 1 * compPS Useries G := by ring
        _ = (Q * (1 - G)) * compPS Useries G := by rw [hQ_inv]
        _ = Q * ((1 - G) * compPS Useries G) := by ring
        _ = Q * G := by rw [hU_G]
    rw [h1]
    calc Q * G
        = (1 + 2 * X) * (1 + 2 * X * (1 - X) ^ 2 * Wseries) * ((1 - X) ^ 2 * G) := by
            dsimp [Q]; ring
      _ = (1 + 2 * X) * (1 + 2 * X * (1 - X) ^ 2 * Wseries) *
            (X ^ 2 + 2 * X * (1 - X) ^ 2 * Wseries) := by rw [h1mX2_G]
      _ = X ^ 2 + 2 * X ^ 3 + 2 * X * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries +
            4 * (X ^ 2 * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries +
                 (1 + 2 * X) * (X * (1 - X) ^ 2 * Wseries) ^ 2) := by ring
      _ = X ^ 2 + 2 * X ^ 3 + 2 * X * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries +
            0 * (X ^ 2 * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries +
                 (1 + 2 * X) * (X * (1 - X) ^ 2 * Wseries) ^ 2) := by rw [four_eq_zero_ps]
      _ = X ^ 2 + 2 * X ^ 3 + 2 * X * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries := by ring
  set H : PowerSeries (ZMod 4) := compPS Bseries G
  let K : PowerSeries (ZMod 4) :=
    X ^ 3 + X * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries + compPS Wseries G
  have hH_eq : H = X ^ 2 + 2 * K := by
    have hcompBG : H = compPS Useries G + 2 * compPS Wseries G := by
      dsimp [H, Bseries]
      rw [compPS_add, show (2 : PowerSeries (ZMod 4)) = PowerSeries.C (2 : ZMod 4) from rfl,
        compPS_C_mul]
    rw [hcompBG, hcompUG]
    dsimp [K]; ring
  have hH0 : PowerSeries.constantCoeff H = 0 := by
    rw [hH_eq]
    have hK0 : PowerSeries.constantCoeff (compPS Wseries G) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, compPS, PowerSeries.coeff_mk]
      simp [Wseries]
    simp [K, X, hW0, hK0]
  have hU_H : (1 - H) * compPS Useries H = H := by
    have := congrArg (fun f => compPS f H) hXU
    rw [compPS_mul _ _ hH0, compPS_sub, compPS_one, compPS_X hH0] at this
    exact this
  have hcompBH : compPS Bseries H = compPS Useries H + 2 * compPS Wseries H := by
    dsimp [Bseries]
    rw [compPS_add, show (2 : PowerSeries (ZMod 4)) = PowerSeries.C (2 : ZMod 4) from rfl,
      compPS_C_mul]
  have h2WH : 2 * compPS Wseries H = 2 * compPS Wseries (X ^ 2) := by
    rw [hH_eq, two_mul_compPS_add_two]
  have h2WG : 2 * compPS Wseries G = 2 * compPS Wseries (Useries ^ 2) := by
    rw [hG_eq, two_mul_compPS_add_two]
  have hWX2 : (1 - X ^ 12) * compPS Wseries (X ^ 2) = X ^ 6 := by
    have hX20 : PowerSeries.constantCoeff (X ^ 2) = 0 := by simp [X]
    have := congrArg (fun f => compPS f (X ^ 2)) hXW
    rw [compPS_mul _ _ hX20, compPS_sub, compPS_one, compPS_X_pow hX20, compPS_X_pow hX20] at this
    have hp1 : (X ^ 2) ^ 6 = X ^ 12 := by ring
    have hp2 : (X ^ 2) ^ 3 = X ^ 6 := by ring
    rw [hp1, hp2] at this
    exact this
  have hWU2 : (1 - Useries ^ 12) * compPS Wseries (Useries ^ 2) = Useries ^ 6 := by
    have hU20 : PowerSeries.constantCoeff (Useries ^ 2) = 0 := by simp [hU0]
    have := congrArg (fun f => compPS f (Useries ^ 2)) hXW
    rw [compPS_mul _ _ hU20, compPS_sub, compPS_one, compPS_X_pow hU20, compPS_X_pow hU20] at this
    have hp1 : (Useries ^ 2) ^ 6 = Useries ^ 12 := by ring
    have hp2 : (Useries ^ 2) ^ 3 = Useries ^ 6 := by ring
    rw [hp1, hp2] at this
    exact this
  have h1mX12_WG :
      2 * ((1 - X) ^ 12 - X ^ 12) * compPS Wseries G = 2 * (1 - X) ^ 6 * X ^ 6 := by
    have h1 : (1 - X) ^ 12 * (1 - Useries ^ 12) = (1 - X) ^ 12 - X ^ 12 := by
      calc (1 - X) ^ 12 * (1 - Useries ^ 12)
          = (1 - X) ^ 12 - ((1 - X) * Useries) ^ 12 := by ring
        _ = (1 - X) ^ 12 - X ^ 12 := by rw [hXU]
    have h2 : (1 - X) ^ 12 * Useries ^ 6 = (1 - X) ^ 6 * X ^ 6 := by
      calc (1 - X) ^ 12 * Useries ^ 6
          = (1 - X) ^ 6 * ((1 - X) * Useries) ^ 6 := by ring
        _ = (1 - X) ^ 6 * X ^ 6 := by rw [hXU]
    calc 2 * ((1 - X) ^ 12 - X ^ 12) * compPS Wseries G
        = ((1 - X) ^ 12 - X ^ 12) * (2 * compPS Wseries G) := by ring
      _ = ((1 - X) ^ 12 - X ^ 12) * (2 * compPS Wseries (Useries ^ 2)) := by rw [h2WG]
      _ = 2 * (1 - X) ^ 12 * ((1 - Useries ^ 12) * compPS Wseries (Useries ^ 2)) := by
            rw [← h1]; ring
      _ = 2 * ((1 - X) ^ 12 * Useries ^ 6) := by rw [hWU2]; ring
      _ = 2 * (1 - X) ^ 6 * X ^ 6 := by rw [h2]; ring
  -- Main identity multiplied by (1 - X)^2 * (1 - H)
  have hmain1 : (1 - X) ^ 2 * (1 - H) * (compPS Bseries H - Useries ^ 2) =
      2 * (X ^ 4 + X * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries + compPS Wseries G +
           (1 - X) ^ 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2)) := by
    have hstepA : (1 - H) * (compPS Bseries H - Useries ^ 2) =
        H * (1 + Useries ^ 2) + 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2) - Useries ^ 2 := by
      rw [hcompBH]
      have h2_1mH : (1 - H) * (2 * compPS Wseries H) = 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2) := by
        rw [h2WH, hH_eq]
        calc (1 - (X ^ 2 + 2 * K)) * (2 * compPS Wseries (X ^ 2))
            = 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2) - 4 * (K * compPS Wseries (X ^ 2)) := by ring
          _ = 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2) - 0 * (K * compPS Wseries (X ^ 2)) := by
                rw [four_eq_zero_ps]
          _ = 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2) := by ring
      calc (1 - H) * (compPS Useries H + 2 * compPS Wseries H - Useries ^ 2)
          = (1 - H) * compPS Useries H + (1 - H) * (2 * compPS Wseries H) - (1 - H) * Useries ^ 2 := by ring
        _ = H + 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2) - (1 - H) * Useries ^ 2 := by
              rw [hU_H, h2_1mH]
        _ = H * (1 + Useries ^ 2) + 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2) - Useries ^ 2 := by ring
    calc (1 - X) ^ 2 * (1 - H) * (compPS Bseries H - Useries ^ 2)
        = (1 - X) ^ 2 * ((1 - H) * (compPS Bseries H - Useries ^ 2)) := by ring
      _ = (1 - X) ^ 2 * (H * (1 + Useries ^ 2) + 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2) - Useries ^ 2) := by
            rw [hstepA]
      _ = H * ((1 - X) ^ 2 + (1 - X) ^ 2 * Useries ^ 2) +
          2 * (1 - X) ^ 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2) - (1 - X) ^ 2 * Useries ^ 2 := by ring
      _ = (X ^ 2 + 2 * K) * ((1 - X) ^ 2 + X ^ 2) +
          2 * (1 - X) ^ 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2) - X ^ 2 := by
            rw [h1mX2_U2, hH_eq]
      _ = 2 * (-X ^ 3 + X ^ 4 + K + (1 - X) ^ 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2)) +
          4 * (K * (-X + X ^ 2)) := by ring
      _ = 2 * (-X ^ 3 + X ^ 4 + K + (1 - X) ^ 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2)) +
          0 * (K * (-X + X ^ 2)) := by rw [four_eq_zero_ps]
      _ = 2 * (X ^ 4 + X * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries + compPS Wseries G +
           (1 - X) ^ 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2)) := by dsimp [K]; ring
  -- Clear denominators with D = (1 - X^6) * (1 - X^12) * ((1 - X)^12 - X^12)
  let D : PowerSeries (ZMod 4) := (1 - X ^ 6) * (1 - X ^ 12) * ((1 - X) ^ 12 - X ^ 12)
  have hD_zero : D * ((1 - X) ^ 2 * (1 - H) * (compPS Bseries H - Useries ^ 2)) = 0 := by
    rw [hmain1]
    have ht1 : D * (2 * (X * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries)) =
        2 * ((1 - X ^ 12) * ((1 - X) ^ 12 - X ^ 12) * X * (1 - X) ^ 2 * (1 + X ^ 2) * X ^ 3) := by
      calc D * (2 * (X * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries))
          = 2 * ((1 - X ^ 12) * ((1 - X) ^ 12 - X ^ 12) * X * (1 - X) ^ 2 * (1 + X ^ 2) *
              ((1 - X ^ 6) * Wseries)) := by dsimp [D]; ring
        _ = 2 * ((1 - X ^ 12) * ((1 - X) ^ 12 - X ^ 12) * X * (1 - X) ^ 2 * (1 + X ^ 2) * X ^ 3) := by
              rw [hXW]
    have ht2 : D * (2 * compPS Wseries G) =
        2 * ((1 - X ^ 6) * (1 - X ^ 12) * (1 - X) ^ 6 * X ^ 6) := by
      calc D * (2 * compPS Wseries G)
          = (1 - X ^ 6) * (1 - X ^ 12) * (2 * ((1 - X) ^ 12 - X ^ 12) * compPS Wseries G) := by
              dsimp [D]; ring
        _ = (1 - X ^ 6) * (1 - X ^ 12) * (2 * (1 - X) ^ 6 * X ^ 6) := by rw [h1mX12_WG]
        _ = 2 * ((1 - X ^ 6) * (1 - X ^ 12) * (1 - X) ^ 6 * X ^ 6) := by ring
    have ht3 : D * (2 * ((1 - X) ^ 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2))) =
        2 * ((1 - X ^ 6) * ((1 - X) ^ 12 - X ^ 12) * (1 - X) ^ 2 * (1 - X ^ 2) * X ^ 6) := by
      calc D * (2 * ((1 - X) ^ 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2)))
          = 2 * ((1 - X ^ 6) * ((1 - X) ^ 12 - X ^ 12) * (1 - X) ^ 2 * (1 - X ^ 2) *
              ((1 - X ^ 12) * compPS Wseries (X ^ 2))) := by dsimp [D]; ring
        _ = 2 * ((1 - X ^ 6) * ((1 - X) ^ 12 - X ^ 12) * (1 - X) ^ 2 * (1 - X ^ 2) * X ^ 6) := by
              rw [hWX2]
    have hpoly :
        2 * ((1 - X ^ 6) * (1 - X ^ 12) * ((1 - X) ^ 12 - X ^ 12) * X ^ 4
           + (1 - X ^ 12) * ((1 - X) ^ 12 - X ^ 12) * X * (1 - X) ^ 2 * (1 + X ^ 2) * X ^ 3
           + (1 - X ^ 6) * (1 - X ^ 12) * (1 - X) ^ 6 * X ^ 6
           + (1 - X ^ 6) * ((1 - X) ^ 12 - X ^ 12) * (1 - X) ^ 2 * (1 - X ^ 2) * X ^ 6) =
        4 * ((-6) * X ^ 33 + 33 * X ^ 32 + (-104) * X ^ 31 + 203 * X ^ 30 + (-211) * X ^ 29 +
             (-76) * X ^ 28 + 777 * X ^ 27 + (-1735) * X ^ 26 + 2538 * X ^ 25 + (-2762) * X ^ 24 +
             2291 * X ^ 23 + (-1470) * X ^ 22 + 886 * X ^ 21 + (-879) * X ^ 20 + 1297 * X ^ 19 +
             (-1739) * X ^ 18 + 1862 * X ^ 17 + (-1381) * X ^ 16 + 107 * X ^ 15 + 1735 * X ^ 14 +
             (-3422) * X ^ 13 + 4218 * X ^ 12 + (-3929) * X ^ 11 + 2926 * X ^ 10 + (-1764) * X ^ 9 +
             846 * X ^ 8 + (-309) * X ^ 7 + 80 * X ^ 6 + (-13) * X ^ 5 + X ^ 4) := by ring
    calc D * (2 * (X ^ 4 + X * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries + compPS Wseries G +
             (1 - X) ^ 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2)))
        = D * (2 * X ^ 4)
          + D * (2 * (X * (1 - X) ^ 2 * (1 + X ^ 2) * Wseries))
          + D * (2 * compPS Wseries G)
          + D * (2 * ((1 - X) ^ 2 * (1 - X ^ 2) * compPS Wseries (X ^ 2))) := by ring
      _ = 2 * ((1 - X ^ 6) * (1 - X ^ 12) * ((1 - X) ^ 12 - X ^ 12) * X ^ 4
           + (1 - X ^ 12) * ((1 - X) ^ 12 - X ^ 12) * X * (1 - X) ^ 2 * (1 + X ^ 2) * X ^ 3
           + (1 - X ^ 6) * (1 - X ^ 12) * (1 - X) ^ 6 * X ^ 6
           + (1 - X ^ 6) * ((1 - X) ^ 12 - X ^ 12) * (1 - X) ^ 2 * (1 - X ^ 2) * X ^ 6) := by
            rw [ht1, ht2, ht3]; dsimp [D]; ring
      _ = 0 := by rw [hpoly, four_eq_zero_ps, zero_mul]
  have hunit : PowerSeries.constantCoeff (D * ((1 - X) ^ 2 * (1 - H))) = 1 := by
    simp [D, X, hH0]
  have hdiff : compPS Bseries H - Useries ^ 2 = 0 :=
    mul_cancel_unit_zmod4 hunit (by linear_combination hD_zero)
  rw [hB2]
  exact (sub_eq_zero.mp hdiff).symm

/-! ### Part 3: Uniqueness in `(ZMod 4)⟦X⟧` -/

private lemma compPS_diff_top {A B F G : PowerSeries (ZMod 4)}
    (hA0 : PowerSeries.constantCoeff A = 0) (hA1 : PowerSeries.coeff 1 A = 1)
    (hB0 : PowerSeries.constantCoeff B = 0) (hB1 : PowerSeries.coeff 1 B = 1)
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : PowerSeries.coeff 1 F = 0)
    (hG0 : PowerSeries.constantCoeff G = 0) (hG1 : PowerSeries.coeff 1 G = 0)
    {k : ℕ} (hk : 2 ≤ k)
    (hAB : ∀ j < k, PowerSeries.coeff j A = PowerSeries.coeff j B)
    (hFG : ∀ m ≤ k, PowerSeries.coeff m F = PowerSeries.coeff m G) :
    (∀ m ≤ k, PowerSeries.coeff m (compPS A F) = PowerSeries.coeff m (compPS B G)) ∧
    PowerSeries.coeff (k + 1) (compPS A F) - PowerSeries.coeff (k + 1) (compPS B G) =
      PowerSeries.coeff (k + 1) F - PowerSeries.coeff (k + 1) G := by
  have hpow : ∀ r n, 2 ≤ r → n ≤ k + 1 →
      PowerSeries.coeff n (F ^ r) = PowerSeries.coeff n (G ^ r) := by
    intro r
    induction r with
    | zero => intro _ hr; omega
    | succ r ihr =>
      intro n hr hn
      by_cases hr1 : r = 1
      · subst hr1
        rw [show F ^ (1 + 1) = F * F by ring, show G ^ (1 + 1) = G * G by ring,
            PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        by_cases hp1 : p.1 < 2
        · interval_cases p.1
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, hF0, hG0, zero_mul, zero_mul]
          · rw [hF1, hG1, zero_mul, zero_mul]
        · by_cases hp2 : p.2 < 2
          · interval_cases p.2
            · rw [PowerSeries.coeff_zero_eq_constantCoeff, hF0, hG0, mul_zero, mul_zero]
            · rw [hF1, hG1, mul_zero, mul_zero]
          · rw [hFG p.1 (by omega), hFG p.2 (by omega)]
      · rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        by_cases hp2 : p.2 < 2
        · interval_cases p.2
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, hF0, hG0, mul_zero, mul_zero]
          · rw [hF1, hG1, mul_zero, mul_zero]
        · by_cases hp1 : p.1 < 2 * r
          · rw [coeff_pow_eq_zero_of_lt2 hF0 hF1 r p.1 hp1,
                coeff_pow_eq_zero_of_lt2 hG0 hG1 r p.1 hp1, zero_mul, zero_mul]
          · rw [ihr p.1 (by omega) (by omega), hFG p.2 (by omega)]
  constructor
  · intro m hm
    simp only [compPS, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun r _ => ?_
    match r with
    | 0 => rw [PowerSeries.coeff_zero_eq_constantCoeff, hA0, hB0, zero_mul, zero_mul]
    | 1 => rw [hA1, hB1, pow_one, pow_one, hFG m hm]
    | r + 2 =>
      by_cases hlt : r + 2 < k
      · rw [hAB (r + 2) hlt, hpow (r + 2) m (by omega) (by omega)]
      · rw [coeff_pow_eq_zero_of_lt2 hF0 hF1 (r + 2) m (by omega),
            coeff_pow_eq_zero_of_lt2 hG0 hG1 (r + 2) m (by omega), mul_zero, mul_zero]
  · have hsplit : ∀ (C D : PowerSeries (ZMod 4)),
        PowerSeries.constantCoeff C = 0 → PowerSeries.coeff 1 C = 1 →
        PowerSeries.coeff (k + 1) (compPS C D) =
          PowerSeries.coeff (k + 1) D +
            ∑ r ∈ (Finset.range (k + 2)).filter (fun r => 2 ≤ r),
              PowerSeries.coeff r C * PowerSeries.coeff (k + 1) (D ^ r) := by
      intro C D hC0 hC1
      simp only [compPS, PowerSeries.coeff_mk]
      have hs : Finset.range (k + 2) = ({0, 1} : Finset ℕ) ∪
          (Finset.range (k + 2)).filter (fun r => 2 ≤ r) := by
        ext r; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_range]; omega
      have hd : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (k + 2)).filter (fun r => 2 ≤ r)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at h1 h2; omega
      conv_lhs => rw [hs]
      rw [Finset.sum_union hd, Finset.sum_pair (by decide),
        PowerSeries.coeff_zero_eq_constantCoeff, hC0, zero_mul, zero_add, hC1, pow_one, one_mul]
    rw [hsplit A F hA0 hA1, hsplit B G hB0 hB1]
    have htail :
        ∑ r ∈ (Finset.range (k + 2)).filter (fun r => 2 ≤ r),
          PowerSeries.coeff r A * PowerSeries.coeff (k + 1) (F ^ r) =
        ∑ r ∈ (Finset.range (k + 2)).filter (fun r => 2 ≤ r),
          PowerSeries.coeff r B * PowerSeries.coeff (k + 1) (G ^ r) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      by_cases hlt : r < k
      · rw [hAB r hlt, hpow r (k + 1) hr.2 (le_refl _)]
      · rw [coeff_pow_eq_zero_of_lt2 hF0 hF1 r (k + 1) (by omega),
            coeff_pow_eq_zero_of_lt2 hG0 hG1 r (k + 1) (by omega), mul_zero, mul_zero]
    rw [htail]; ring

private lemma unique_solution_zmod4 {A B : PowerSeries (ZMod 4)}
    (hA0 : PowerSeries.constantCoeff A = 0) (hA1 : PowerSeries.coeff 1 A = 1)
    (hAeq : A ^ 2 = compPS A (compPS A (PowerSeries.X * A + PowerSeries.X * A ^ 2)))
    (hB0 : PowerSeries.constantCoeff B = 0) (hB1 : PowerSeries.coeff 1 B = 1)
    (hBeq : B ^ 2 = compPS B (compPS B (PowerSeries.X * B + PowerSeries.X * B ^ 2))) :
    A = B := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [PowerSeries.coeff_zero_eq_constantCoeff, hA0, hB0]
    | 1 => rw [hA1, hB1]
    | m + 2 =>
      let k := m + 2
      have hk : 2 ≤ k := by omega
      -- Step 1: Compare G_A and G_B
      let GA := PowerSeries.X * A + PowerSeries.X * A ^ 2
      let GB := PowerSeries.X * B + PowerSeries.X * B ^ 2
      have hG01 : ∀ (C : PowerSeries (ZMod 4)), PowerSeries.constantCoeff C = 0 →
          PowerSeries.constantCoeff (PowerSeries.X * C + PowerSeries.X * C ^ 2) = 0 ∧
          PowerSeries.coeff 1 (PowerSeries.X * C + PowerSeries.X * C ^ 2) = 0 := by
        intro C hC0
        refine ⟨by simp, ?_⟩
        rw [map_add, show PowerSeries.X * C = PowerSeries.X ^ 1 * C by rw [pow_one],
          show PowerSeries.X * C ^ 2 = PowerSeries.X ^ 1 * C ^ 2 by rw [pow_one],
          coeff_X_pow_mul_eq, coeff_X_pow_mul_eq]
        simp [PowerSeries.coeff_zero_eq_constantCoeff, hC0]
      have hGA01 := hG01 A hA0
      have hGB01 := hG01 B hB0
      have hsq_agree : ∀ j ≤ k, PowerSeries.coeff j (A ^ 2) = PowerSeries.coeff j (B ^ 2) := by
        intro j hj
        rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        by_cases hp0 : p.1 = 0 ∨ p.2 = 0
        · rcases hp0 with h | h
          · rw [h, PowerSeries.coeff_zero_eq_constantCoeff, hA0, hB0, zero_mul, zero_mul]
          · rw [h, PowerSeries.coeff_zero_eq_constantCoeff, hA0, hB0, mul_zero, mul_zero]
        · rw [ih p.1 (by omega), ih p.2 (by omega)]
      have hG_agree : ∀ j ≤ k, PowerSeries.coeff j GA = PowerSeries.coeff j GB := by
        intro j hj
        dsimp [GA, GB]
        rw [map_add, map_add,
          show PowerSeries.X * A = PowerSeries.X ^ 1 * A by rw [pow_one],
          show PowerSeries.X * B = PowerSeries.X ^ 1 * B by rw [pow_one],
          show PowerSeries.X * A ^ 2 = PowerSeries.X ^ 1 * A ^ 2 by rw [pow_one],
          show PowerSeries.X * B ^ 2 = PowerSeries.X ^ 1 * B ^ 2 by rw [pow_one],
          coeff_X_pow_mul_eq, coeff_X_pow_mul_eq, coeff_X_pow_mul_eq, coeff_X_pow_mul_eq]
        split_ifs with h1
        · rw [ih (j - 1) (by omega), hsq_agree (j - 1) (by omega)]
        · rfl
      have hG_diff : PowerSeries.coeff (k + 1) GA - PowerSeries.coeff (k + 1) GB =
          PowerSeries.coeff k A - PowerSeries.coeff k B := by
        dsimp [GA, GB]
        rw [map_add, map_add,
          show PowerSeries.X * A = PowerSeries.X ^ 1 * A by rw [pow_one],
          show PowerSeries.X * B = PowerSeries.X ^ 1 * B by rw [pow_one],
          show PowerSeries.X * A ^ 2 = PowerSeries.X ^ 1 * A ^ 2 by rw [pow_one],
          show PowerSeries.X * B ^ 2 = PowerSeries.X ^ 1 * B ^ 2 by rw [pow_one],
          coeff_X_pow_mul_eq, coeff_X_pow_mul_eq, coeff_X_pow_mul_eq, coeff_X_pow_mul_eq]
        simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, show k + 1 - 1 = k by omega]
        rw [hsq_agree k (le_refl _)]; ring
      -- Step 2: Apply compPS_diff_top to H_A = compPS A GA and H_B = compPS B GB
      have hH_pair := compPS_diff_top hA0 hA1 hB0 hB1 hGA01.1 hGA01.2 hGB01.1 hGB01.2 hk ih hG_agree
      have hH01 : ∀ (C D : PowerSeries (ZMod 4)),
          PowerSeries.constantCoeff C = 0 →
          PowerSeries.constantCoeff D = 0 → PowerSeries.coeff 1 D = 0 →
          PowerSeries.constantCoeff (compPS C D) = 0 ∧
          PowerSeries.coeff 1 (compPS C D) = 0 := by
        intro C D hC0 hD0 hD1
        refine ⟨?_, ?_⟩
        · rw [← PowerSeries.coeff_zero_eq_constantCoeff, compPS, PowerSeries.coeff_mk]
          simp [PowerSeries.coeff_zero_eq_constantCoeff, hC0]
        · simp only [compPS, PowerSeries.coeff_mk]
          have h2 : Finset.range 2 = {0, 1} := by decide
          rw [h2, Finset.sum_pair (by decide), PowerSeries.coeff_zero_eq_constantCoeff, hC0,
            zero_mul, zero_add, pow_one, hD1, mul_zero]
      have hHA01 := hH01 A GA hA0 hGA01.1 hGA01.2
      have hHB01 := hH01 B GB hB0 hGB01.1 hGB01.2
      -- Step 3: Apply compPS_diff_top a second time to compPS A HA and compPS B HB
      have hRHS_pair := compPS_diff_top hA0 hA1 hB0 hB1 hHA01.1 hHA01.2 hHB01.1 hHB01.2
        hk ih hH_pair.1
      have hRHS_diff :
          PowerSeries.coeff (k + 1) (compPS A (compPS A GA)) -
          PowerSeries.coeff (k + 1) (compPS B (compPS B GB)) =
          PowerSeries.coeff k A - PowerSeries.coeff k B := by
        rw [hRHS_pair.2, hH_pair.2, hG_diff]
      -- Step 4: Compare LHS (A^2 and B^2) at coeff (k + 1)
      have hsq_split : ∀ (C : PowerSeries (ZMod 4)),
          PowerSeries.constantCoeff C = 0 → PowerSeries.coeff 1 C = 1 →
          PowerSeries.coeff (k + 1) (C ^ 2) =
            2 * PowerSeries.coeff k C +
              ∑ p ∈ (Finset.antidiagonal (k + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2),
                PowerSeries.coeff p.1 C * PowerSeries.coeff p.2 C := by
        intro C hC0 hC1
        rw [sq, PowerSeries.coeff_mul]
        let S := Finset.antidiagonal (k + 1)
        let S0 := S.filter (fun p => p.1 = 0 ∨ p.2 = 0)
        let S1 := S.filter (fun p => (p.1 = 1 ∧ p.2 = k) ∨ (p.1 = k ∧ p.2 = 1))
        let S2 := S.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)
        have hd01 : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]; intro p h0 h1
          simp only [S0, S1, Finset.mem_filter] at h0 h1; omega
        have hd012 : Disjoint (S0 ∪ S1) S2 := by
          rw [Finset.disjoint_left]; intro p h01 h2
          simp only [Finset.mem_union, S0, S1, S2, Finset.mem_filter] at h01 h2
          rcases h01 with h | h <;> omega
        have hun : S = (S0 ∪ S1) ∪ S2 := by
          ext ⟨a, b⟩
          simp only [Finset.mem_union, S, S0, S1, S2, Finset.mem_filter, Finset.mem_antidiagonal]
          omega
        have hS0 : ∑ p ∈ S0, PowerSeries.coeff p.1 C * PowerSeries.coeff p.2 C = 0 := by
          apply Finset.sum_eq_zero; rintro ⟨a, b⟩ hp
          simp only [S0, Finset.mem_filter] at hp
          rcases hp.2 with rfl | rfl
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, hC0, zero_mul]
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, hC0, mul_zero]
        have hS1 : ∑ p ∈ S1, PowerSeries.coeff p.1 C * PowerSeries.coeff p.2 C =
            2 * PowerSeries.coeff k C := by
          have hS1eq : S1 = {(1, k), (k, 1)} := by
            ext ⟨a, b⟩
            simp only [S1, S, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq]; omega
          rw [hS1eq, Finset.sum_pair (by intro h; simp only [Prod.mk.injEq] at h; omega),
            hC1, one_mul, mul_one]; ring
        change ∑ p ∈ S, PowerSeries.coeff p.1 C * PowerSeries.coeff p.2 C = _
        rw [hun, Finset.sum_union hd012, Finset.sum_union hd01, hS0, zero_add, hS1]
      have hLHS_diff :
          PowerSeries.coeff (k + 1) (A ^ 2) - PowerSeries.coeff (k + 1) (B ^ 2) =
          2 * (PowerSeries.coeff k A - PowerSeries.coeff k B) := by
        rw [hsq_split A hA0 hA1, hsq_split B hB0 hB1]
        have htail :
            ∑ p ∈ (Finset.antidiagonal (k + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2),
              PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A =
            ∑ p ∈ (Finset.antidiagonal (k + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2),
              PowerSeries.coeff p.1 B * PowerSeries.coeff p.2 B := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
          rw [ih p.1 (by omega), ih p.2 (by omega)]
        rw [htail]; ring
      have heq : PowerSeries.coeff (k + 1) (A ^ 2) - PowerSeries.coeff (k + 1) (B ^ 2) =
          PowerSeries.coeff (k + 1) (compPS A (compPS A GA)) -
          PowerSeries.coeff (k + 1) (compPS B (compPS B GB)) := by
        rw [← hAeq, ← hBeq]
      rw [hLHS_diff, hRHS_diff] at heq
      linear_combination heq

/-! ### Part 4: Bridge from `ZMod 4` to `ℤ` mod 4 -/

private lemma int_mod4_eq_of_zmod4 {x : ℤ} {r : ℤ} (hr0 : 0 ≤ r) (hr4 : r < 4)
    (h : (x : ZMod 4) = (r : ZMod 4)) : x % 4 = r := by
  have hdvd : ((4 : ℕ) : ℤ) ∣ (x - r) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h
  obtain ⟨q, hq⟩ := hdvd
  push_cast at hq
  have hx : x = 4 * q + r := by linarith
  omega

end OMA.P_oeis_a372577

theorem OMA.solution : type_of% @OMA.S_oeis_a372577.main := by
  intro A hA0 hA1 hAeq n hn
  let φ : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)
  let Am : PowerSeries (ZMod 4) := PowerSeries.map φ A
  have hAm0 : PowerSeries.constantCoeff Am = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hA0, map_zero]
  have hAm1 : PowerSeries.coeff 1 Am = 1 := by
    rw [PowerSeries.coeff_map, hA1, map_one]
  have hAmeq : Am ^ 2 =
      OMA.S_oeis_a372577.compPS Am
        (OMA.S_oeis_a372577.compPS Am (PowerSeries.X * Am + PowerSeries.X * Am ^ 2)) := by
    have hmap := congrArg (PowerSeries.map φ) hAeq
    simp only [map_pow, OMA.P_oeis_a372577.compPS_map, map_add, map_mul, PowerSeries.map_X] at hmap
    exact hmap
  have hB := OMA.P_oeis_a372577.Bseries_props
  have hEq : Am = OMA.P_oeis_a372577.Bseries :=
    OMA.P_oeis_a372577.unique_solution_zmod4 hAm0 hAm1 hAmeq hB.1 hB.2.1 hB.2.2
  have hcoeff : ∀ m : ℕ, 1 ≤ m →
      ((PowerSeries.coeff m A : ℤ) : ZMod 4) =
        if m % 6 = 3 then (3 : ZMod 4) else (1 : ZMod 4) := by
    intro m hm
    have h1 : ((PowerSeries.coeff m A : ℤ) : ZMod 4) = PowerSeries.coeff m Am := by
      rw [PowerSeries.coeff_map]; rfl
    rw [h1, hEq]
    dsimp [OMA.P_oeis_a372577.Bseries, OMA.P_oeis_a372577.Useries, OMA.P_oeis_a372577.Wseries]
    rw [map_add, show (2 : PowerSeries (ZMod 4)) = PowerSeries.C (2 : ZMod 4) from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg (by omega)]
    split_ifs <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply OMA.P_oeis_a372577.int_mod4_eq_of_zmod4 (by omega) (by omega)
    rw [hcoeff (6 * n - 3) (by omega), if_pos (by omega)]; rfl
  · apply OMA.P_oeis_a372577.int_mod4_eq_of_zmod4 (by omega) (by omega)
    rw [hcoeff (6 * n) (by omega), if_neg (by omega)]; rfl
  · apply OMA.P_oeis_a372577.int_mod4_eq_of_zmod4 (by omega) (by omega)
    rw [hcoeff (6 * n - 1) (by omega), if_neg (by omega)]; rfl
  · apply OMA.P_oeis_a372577.int_mod4_eq_of_zmod4 (by omega) (by omega)
    rw [hcoeff (6 * n - 2) (by omega), if_neg (by omega)]; rfl
  · apply OMA.P_oeis_a372577.int_mod4_eq_of_zmod4 (by omega) (by omega)
    rw [hcoeff (6 * n - 4) (by omega), if_neg (by omega)]; rfl
  · apply OMA.P_oeis_a372577.int_mod4_eq_of_zmod4 (by omega) (by omega)
    rw [hcoeff (6 * n - 5) (by omega), if_neg (by omega)]; rfl
