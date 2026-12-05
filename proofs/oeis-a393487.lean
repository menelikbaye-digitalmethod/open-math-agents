import OMAStatements.S_oeis_a393487
import Mathlib

/-!
Proof of OMA.S_oeis_a393487.main.
1. Rewrites prefixCounts (3m) m m m as closed walks of length 3m on
   (u, v) = (a - b, b - c) in N x N with 3-step transfer matrix T3.
2. Uses block Schur complement inversion of rowWordSeries to express
   clusterSeries.coeff s as r (Q - c r)^(s-1) c.
3. Applies incoming potential d_in(u,v) = u^2 + u*v + v^2 - 2*u - 3*v + 2
   and outgoing potential g(u,v) = 2*u + v - 3 to prove min_deg(C_s) >= 3s - 2,
   finite truncation invariance for B >= n + 4 (and B = 4 for n <= 5),
   and det(1 - x M_tilde_B(0)) = 1 - x.
4. Constructs Hensel root mu_B, extracts A_B and lam_B via resolvent factorization,
   stabilizes across B to A, L in Z[[X]], computes A(0)=1, L(0)=1, L(1)=2, L(2)=3
   from B = 4 in Poly3, and derives T, U via HalfInt coefficient clearing.
-/

namespace OMA.OeisA393487Proof

open OMA.S_oeis_a393487
open scoped BigOperators Polynomial PowerSeries Matrix

section SeriesHelpers

lemma coeff_mul_eq_sum {R : Type*} [Semiring R] (n : ℕ) (f g : R⟦X⟧) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_image, Finset.sum_image]
  intro a _ b _ h
  exact (Prod.mk.inj h).1

lemma coeff_X_mul_eq {R : Type*} [CommRing R] (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff (k + 1) (PowerSeries.X * f) = PowerSeries.coeff k f := by
  rw [coeff_mul_eq_sum, Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro i _ hne
    simp [PowerSeries.coeff_X, hne]
  · intro hmem
    simp at hmem

lemma coeff_X_mul_zero {R : Type*} [CommRing R] (f : R⟦X⟧) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [coeff_mul_eq_sum, Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_X]
  simp

lemma coeff_mul_pow_eq_zero {R : Type*} [CommRing R] (f g : R⟦X⟧)
    (hg : PowerSeries.coeff 0 g = 0) : ∀ k n, n < k → PowerSeries.coeff n (f * g ^ k) = 0
  | 0, _, h => by omega
  | k + 1, n, h => by
    rw [pow_succ, ← mul_assoc, coeff_mul_eq_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hni : n - i = 0
    · have : PowerSeries.coeff (n - i) g = 0 := by rw [hni]; exact hg
      simp [this]
    · have hik : i < k := by omega
      simp [coeff_mul_pow_eq_zero f g hg k i hik]

lemma coeff_mul_pow_self {R : Type*} [CommRing R] (f g : R⟦X⟧)
    (hg : PowerSeries.coeff 0 g = 0) :
    ∀ n, PowerSeries.coeff n (f * g ^ n) = PowerSeries.coeff 0 f * (PowerSeries.coeff 1 g) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, ← mul_assoc, coeff_mul_eq_sum, Finset.sum_eq_single n]
    · rw [show n + 1 - n = 1 by omega, coeff_mul_pow_self f g hg n, pow_succ]; ring
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rcases lt_trichotomy i n with hlt | heq | hgt
      · simp [coeff_mul_pow_eq_zero f g hg n i hlt]
      · exact absurd heq hne
      · have hni : n + 1 - i = 0 := by omega
        have : PowerSeries.coeff (n + 1 - i) g = 0 := by rw [hni]; exact hg
        simp [this]
    · intro hmem; simp at hmem

lemma ps_inv_congr {R : Type*} [CommRing R] (f g f' g' : R⟦X⟧)
    (hf0 : PowerSeries.coeff 0 f = 1) (hff : f * f' = 1) (hgg : g * g' = 1) :
    ∀ n, (∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) →
      PowerSeries.coeff n f' = PowerSeries.coeff n g' := by
  intro n hfg
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hg0 : PowerSeries.coeff 0 g = 1 := by rw [← hfg 0 (Nat.zero_le _), hf0]
    have h1 := congr_arg (PowerSeries.coeff n) hff
    have h2 := congr_arg (PowerSeries.coeff n) hgg
    rw [coeff_mul_eq_sum] at h1 h2
    rcases n with _ | n
    · rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
        PowerSeries.coeff_one] at h1 h2
      rw [hf0, one_mul] at h1
      rw [hg0, one_mul] at h2
      simp only [↓reduceIte] at h1 h2
      rw [h1, h2]
    · rw [Finset.sum_range_succ'] at h1 h2
      simp only [Nat.sub_zero, hf0, hg0, one_mul] at h1 h2
      have hsum : ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n + 1 - (k + 1)) f' =
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff (k + 1) g * PowerSeries.coeff (n + 1 - (k + 1)) g' := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [hfg (k + 1) (by omega)]
        congr 1
        apply ih (n + 1 - (k + 1)) (by omega)
        intro m hm
        exact hfg m (by omega)
      linear_combination h1 - h2 - hsum

lemma coeff_pow_congr {R : Type*} [CommRing R] (f g : R⟦X⟧) (N : ℕ)
    (h : ∀ k ≤ N, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    ∀ m k, k ≤ N → PowerSeries.coeff k (f ^ m) = PowerSeries.coeff k (g ^ m)
  | 0, k, _ => rfl
  | m + 1, k, hk => by
    rw [pow_succ, pow_succ, coeff_mul_eq_sum, coeff_mul_eq_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [coeff_pow_congr f g N h m i (by omega), h (k - i) (by omega)]

lemma coeff_eval_congr (p : (ℤ⟦X⟧)[X]) (f g : ℤ⟦X⟧) (N : ℕ)
    (h : ∀ k ≤ N, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    ∀ k ≤ N, PowerSeries.coeff k (p.eval f) = PowerSeries.coeff k (p.eval g) := by
  intro k hk
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_mul_eq_sum, coeff_mul_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [coeff_pow_congr f g N h i (k - j) (by omega)]

lemma mul_coeff_eq_zero_of_lt (p q : ℤ[X]) (a b : ℤ)
    (hp : ∀ k : ℕ, (k : ℤ) < a → p.coeff k = 0)
    (hq : ∀ k : ℕ, (k : ℤ) < b → q.coeff k = 0) :
    ∀ k : ℕ, (k : ℤ) < a + b → (p * q).coeff k = 0 := by
  intro k hk
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_image, Finset.sum_image]
  · apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hia : (i : ℤ) < a
    · simp [hp i hia]
    · have hkb : ((k - i : ℕ) : ℤ) < b := by omega
      simp [hq (k - i) hkb]
  · intro x _ y _ h
    exact (Prod.mk.inj h).1

noncomputable def shiftDownPoly (m : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff (k + m)) * Polynomial.X ^ k

lemma shiftDownPoly_coeff (m : ℕ) (p : ℤ[X]) (k : ℕ) :
    (shiftDownPoly m p).coeff k = p.coeff (k + m) := by
  simp only [shiftDownPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · simp only [Finset.mem_range, not_lt] at hk
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma X_pow_mul_shiftDownPoly (m : ℕ) (p : ℤ[X]) (hp : ∀ k < m, p.coeff k = 0) :
    Polynomial.X ^ m * shiftDownPoly m p = p := by
  ext k
  rw [mul_comm, Polynomial.coeff_mul_X_pow']
  split_ifs with hkm
  · rw [shiftDownPoly_coeff, Nat.sub_add_cancel hkm]
  · symm; exact hp k (by omega)

end SeriesHelpers

section DiagTriangles

def HalfInt (S : ℚ⟦X⟧) : Prop := ∀ k : ℕ, ∃ z : ℤ, (2 : ℚ) ^ k * PowerSeries.coeff k S = z

lemma halfInt_intPS (f : ℤ⟦X⟧) : HalfInt (f.map (Int.castRingHom ℚ)) := fun k =>
  ⟨2 ^ k * PowerSeries.coeff k f, by simp⟩

lemma halfInt_mul {S T : ℚ⟦X⟧} (hS : HalfInt S) (hT : HalfInt T) : HalfInt (S * T) := by
  intro k
  choose zS hzS using hS
  choose zT hzT using hT
  refine ⟨∑ i ∈ Finset.range (k + 1), zS i * zT (k - i), ?_⟩
  rw [coeff_mul_eq_sum, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ i * (2 : ℚ) ^ (k - i) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  calc (2 : ℚ) ^ i * (2 : ℚ) ^ (k - i) * (PowerSeries.coeff i S * PowerSeries.coeff (k - i) T)
      = ((2 : ℚ) ^ i * PowerSeries.coeff i S) * ((2 : ℚ) ^ (k - i) * PowerSeries.coeff (k - i) T) := by ring
    _ = (zS i : ℚ) * (zT (k - i) : ℚ) := by rw [hzS, hzT]

lemma halfInt_pow {S : ℚ⟦X⟧} (hS : HalfInt S) : ∀ m : ℕ, HalfInt (S ^ m)
  | 0 => fun k => by
    by_cases hk : k = 0
    · subst hk; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [PowerSeries.coeff_one, hk]⟩
  | m + 1 => by rw [pow_succ]; exact halfInt_mul (halfInt_pow hS m) hS

lemma halfInt_inv {S : ℚ⟦X⟧} (hS0 : PowerSeries.coeff 0 S = 1) (hS : HalfInt S) :
    HalfInt (S.invOfUnit 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · have hm := PowerSeries.mul_invOfUnit S 1
        (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hS0)
      have hc := congr_arg (PowerSeries.coeff 0) hm
      rw [coeff_mul_eq_sum, Finset.range_one, Finset.sum_singleton] at hc
      rw [hS0, one_mul, PowerSeries.coeff_one] at hc
      exact ⟨1, by simp [hc]⟩
    · have hm := PowerSeries.mul_invOfUnit S 1
        (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hS0)
      have hc := congr_arg (PowerSeries.coeff (k + 1)) hm
      rw [coeff_mul_eq_sum, PowerSeries.coeff_one] at hc
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hc
      rw [Finset.sum_range_succ'] at hc
      simp only [Nat.sub_zero] at hc
      rw [hS0, one_mul] at hc
      have hval : PowerSeries.coeff (k + 1) (S.invOfUnit 1) =
          - ∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff (i + 1) S * PowerSeries.coeff (k - i) (S.invOfUnit 1) := by
        simp_rw [show ∀ i : ℕ, k + 1 - (i + 1) = k - i from fun i => by omega] at hc
        linear_combination hc
      choose zS hzS using hS
      classical
      let fz : ℕ → ℤ := fun i =>
        if _ : i < k + 1 then zS (i + 1) * (ih (k - i) (by omega)).choose else 0
      refine ⟨- ∑ i ∈ Finset.range (k + 1), fz i, ?_⟩
      rw [hval, mul_neg, Finset.mul_sum]
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hspec := (ih (k - i) (by omega)).choose_spec
      have hfz : fz i = zS (i + 1) * (ih (k - i) (by omega)).choose := dif_pos hi
      rw [hfz]
      have hpow : (2 : ℚ) ^ (k + 1) = (2 : ℚ) ^ (i + 1) * (2 : ℚ) ^ (k - i) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      push_cast
      rw [← hzS (i + 1), ← hspec]
      ring

lemma exists_triangles_of_series (A L : ℤ⟦X⟧)
    (hA0 : PowerSeries.coeff 0 A = 1)
    (hL0 : PowerSeries.coeff 0 L = 1)
    (hL1 : PowerSeries.coeff 1 L = 2)
    (hL2 : PowerSeries.coeff 2 L = 3)
    (hTail : ∀ n, ∃ s₀ : ℕ, ∀ s, max 2 s₀ ≤ s →
      excessCount s n = PowerSeries.coeff n (A * L ^ (s - 2))) :
    ∃ T U : ℕ → ℕ → ℤ, IsTailTriangle T ∧ IsDiagonalTriangle T U ∧
      (∀ j, U j j = (3 : ℤ) ^ j) ∧ (∀ n, T n n = (2 : ℤ) ^ n) := by
  let T : ℕ → ℕ → ℤ := fun n k => PowerSeries.coeff n (A * (L - 1) ^ k)
  have hLm1_0 : PowerSeries.coeff 0 (L - 1) = 0 := by
    rw [map_sub, hL0, PowerSeries.coeff_one]; simp
  have hLm1_1 : PowerSeries.coeff 1 (L - 1) = 2 := by
    rw [map_sub, hL1, PowerSeries.coeff_one]; simp
  have hTtail : IsTailTriangle T := by
    intro n
    obtain ⟨s₀, hs₀⟩ := hTail n
    refine ⟨s₀, fun s hs => ?_⟩
    rw [hs₀ s hs]
    have hLsplit : L = (L - 1) + 1 := by ring
    rw [hLsplit, add_pow, Finset.mul_sum, map_sum]
    simp only [one_pow, mul_one]
    have hterm : ∀ k ∈ Finset.range (s - 2 + 1),
        PowerSeries.coeff n (A * ((L - 1) ^ k * ((s - 2).choose k : ℤ⟦X⟧))) =
          T n k * ((s - 2).choose k : ℤ) := by
      intro k _
      rw [← mul_assoc,
        show ((s - 2).choose k : ℤ⟦X⟧) = PowerSeries.C ((s - 2).choose k : ℤ) by simp,
        PowerSeries.coeff_mul_C]
    rw [Finset.sum_congr rfl hterm]
    have hs1 : (∑ k ∈ Finset.range (s - 2 + 1), T n k * ↑((s - 2).choose k)) =
        ∑ k ∈ Finset.range (max (n + 1) (s - 2 + 1)), T n k * ↑((s - 2).choose k) := by
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hs2 : (∑ k ∈ Finset.range (n + 1), T n k * ↑((s - 2).choose k)) =
        ∑ k ∈ Finset.range (max (n + 1) (s - 2 + 1)), T n k * ↑((s - 2).choose k) := by
      apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      simp only [T, coeff_mul_pow_eq_zero A (L - 1) hLm1_0 k n hk, zero_mul]
    rw [hs1, ← hs2]
  have hTnn : ∀ n, T n n = (2 : ℤ) ^ n := by
    intro n
    simp only [T, coeff_mul_pow_self A (L - 1) hLm1_0 n, hA0, hLm1_1, one_mul]
  let H : ℤ⟦X⟧ := PowerSeries.mk fun k => PowerSeries.coeff (k + 2) L
  let W : ℤ⟦X⟧ := PowerSeries.X * H
  have hLdecomp : L - 1 = PowerSeries.X * (2 + W) := by
    ext k
    have hc2 : (2 : ℤ⟦X⟧) = PowerSeries.C 2 := by simp
    rcases k with _ | _ | k
    · rw [hLm1_0, coeff_X_mul_zero]
    · rw [hLm1_1, coeff_X_mul_eq, map_add, hc2, PowerSeries.coeff_C, coeff_X_mul_zero]; norm_num
    · rw [map_sub, PowerSeries.coeff_one, coeff_X_mul_eq, map_add, hc2, PowerSeries.coeff_C,
        coeff_X_mul_eq]
      simp [H]
  have hW0 : PowerSeries.coeff 0 W = 0 := coeff_X_mul_zero H
  have hW1 : PowerSeries.coeff 1 W = 3 := by
    rw [show W = PowerSeries.X * H from rfl, coeff_X_mul_eq]; simp [H, hL2]
  let Aq : ℚ⟦X⟧ := A.map (Int.castRingHom ℚ)
  let Wq : ℚ⟦X⟧ := W.map (Int.castRingHom ℚ)
  let Y : ℚ⟦X⟧ := PowerSeries.C (1 / 2 : ℚ) * Wq
  have hYq0 : PowerSeries.coeff 0 Y = 0 := by simp [Y, Wq, hW0]
  have hYq1 : PowerSeries.coeff 1 Y = 3 / 2 := by simp [Y, Wq, hW1]; ring
  have hHalfY : HalfInt Y := by
    intro k
    rcases k with _ | k
    · exact ⟨0, by simp [hYq0]⟩
    · refine ⟨2 ^ k * PowerSeries.coeff (k + 1) W, ?_⟩
      simp only [Y, PowerSeries.coeff_C_mul, Wq, PowerSeries.coeff_map, eq_intCast]
      push_cast; rw [pow_succ']; ring
  have hHalf1Y : HalfInt (1 + Y) := fun k => by
    rcases k with _ | k
    · exact ⟨1, by rw [map_add, PowerSeries.coeff_one, hYq0]; norm_num⟩
    · obtain ⟨z, hz⟩ := hHalfY (k + 1)
      refine ⟨z, ?_⟩
      rw [map_add, PowerSeries.coeff_one]
      simpa using hz
  have h1Y0 : PowerSeries.coeff 0 (1 + Y) = 1 := by
    rw [map_add, PowerSeries.coeff_one, hYq0]; simp
  let Inv1Y : ℚ⟦X⟧ := (1 + Y).invOfUnit 1
  have hInvMul : (1 + Y) * Inv1Y = 1 :=
    PowerSeries.mul_invOfUnit (1 + Y) 1
      (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h1Y0)
  have hHalfInv : HalfInt Inv1Y := halfInt_inv h1Y0 hHalf1Y
  have hHalfA : HalfInt Aq := halfInt_intPS A
  let F : ℕ → ℕ → ℚ⟦X⟧ := fun j r => Aq * (Inv1Y ^ j * Y ^ r)
  have hHalfF : ∀ j r, HalfInt (F j r) := fun j r =>
    halfInt_mul hHalfA (halfInt_mul (halfInt_pow hHalfInv j) (halfInt_pow hHalfY r))
  classical
  let U' : ℕ → ℕ → ℤ := fun j r => (hHalfF j r j).choose
  have hU'_eq : ∀ j r, (U' j r : ℚ) = (2 : ℚ) ^ j * PowerSeries.coeff j (F j r) :=
    fun j r => ((hHalfF j r j).choose_spec).symm
  refine ⟨T, U', hTtail, ?_, ?_, hTnn⟩
  · intro n j hj
    apply Int.cast_injective (α := ℚ)
    have hTn : (T n (n - j) : ℚ) =
        PowerSeries.coeff n (Aq * (PowerSeries.X ^ (n - j) * (2 + Wq) ^ (n - j))) := by
      have h1 : T n (n - j) =
          PowerSeries.coeff n (A * (PowerSeries.X ^ (n - j) * (2 + W) ^ (n - j))) := by
        simp only [T, hLdecomp, mul_pow]
      rw [h1]
      have hm : (A * (PowerSeries.X ^ (n - j) * (2 + W) ^ (n - j))).map (Int.castRingHom ℚ) =
          Aq * (PowerSeries.X ^ (n - j) * (2 + Wq) ^ (n - j)) := by
        rw [map_mul, map_mul, map_pow, map_pow, map_add, PowerSeries.map_X, map_ofNat]
      have hc : ((PowerSeries.coeff n (A * (PowerSeries.X ^ (n - j) * (2 + W) ^ (n - j))) : ℤ) : ℚ) =
          PowerSeries.coeff n ((A * (PowerSeries.X ^ (n - j) * (2 + W) ^ (n - j))).map (Int.castRingHom ℚ)) := by
        rw [PowerSeries.coeff_map]; rfl
      rw [hc, hm]
    push_cast
    rw [hTn]
    have hshift : PowerSeries.coeff n (Aq * (PowerSeries.X ^ (n - j) * (2 + Wq) ^ (n - j))) =
        PowerSeries.coeff j (Aq * (2 + Wq) ^ (n - j)) := by
      rw [← mul_assoc, mul_comm Aq (PowerSeries.X ^ (n - j)), mul_assoc]
      nth_rw 1 [show n = j + (n - j) by omega]
      rw [PowerSeries.coeff_X_pow_mul]
    rw [hshift]
    have h2W : (2 : ℚ⟦X⟧) + Wq = 2 * (1 + Y) := by
      rw [mul_add, mul_one]
      congr 1
      have h2half : (2 : ℚ⟦X⟧) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
        rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
      dsimp [Y]
      rw [← mul_assoc, h2half, one_mul]
    rw [h2W, mul_pow]
    have hInvPow : (1 + Y) ^ (n - j) = (Y + 1) ^ n * Inv1Y ^ j := by
      calc (1 + Y) ^ (n - j) = (1 + Y) ^ (n - j) * 1 := by ring
        _ = (1 + Y) ^ (n - j) * ((1 + Y) * Inv1Y) ^ j := by rw [hInvMul, one_pow]
        _ = ((1 + Y) ^ (n - j) * (1 + Y) ^ j) * Inv1Y ^ j := by rw [mul_pow]; ring
        _ = (1 + Y) ^ ((n - j) + j) * Inv1Y ^ j := by rw [← pow_add]
        _ = (Y + 1) ^ n * Inv1Y ^ j := by rw [Nat.sub_add_cancel hj, add_comm 1 Y]
    rw [hInvPow, add_pow]
    simp only [one_pow, mul_one]
    rw [← PowerSeries.coeff_C_mul]
    have hpow2 : (2 : ℚ) ^ (2 * j) * (2 : ℚ) ^ (n - j) = (2 : ℚ) ^ n * (2 : ℚ) ^ j := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hlin : PowerSeries.C ((2 : ℚ) ^ (2 * j)) *
        (Aq * ((2 : ℚ⟦X⟧) ^ (n - j) * ((∑ x ∈ Finset.range (n + 1), Y ^ x * ↑(n.choose x)) * Inv1Y ^ j))) =
        PowerSeries.C ((2 : ℚ) ^ n) *
        (∑ r ∈ Finset.range (n + 1),
          PowerSeries.C (n.choose r : ℚ) * (PowerSeries.C ((2 : ℚ) ^ j) * F j r)) := by
      have hc2 : (2 : ℚ⟦X⟧) ^ (n - j) = PowerSeries.C ((2 : ℚ) ^ (n - j)) := by
        rw [map_pow, map_ofNat]
      rw [hc2]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp only [F]
      have hCpow : PowerSeries.C ((2 : ℚ) ^ (2 * j)) * PowerSeries.C ((2 : ℚ) ^ (n - j)) =
          PowerSeries.C ((2 : ℚ) ^ n) * PowerSeries.C ((2 : ℚ) ^ j) := by
        rw [← map_mul, ← map_mul, hpow2]
      have hcn : (n.choose r : ℚ⟦X⟧) = PowerSeries.C (n.choose r : ℚ) := by simp
      rw [hcn]
      calc PowerSeries.C ((2 : ℚ) ^ (2 * j)) * (Aq * (PowerSeries.C ((2 : ℚ) ^ (n - j)) *
            (Y ^ r * PowerSeries.C ↑(n.choose r) * Inv1Y ^ j)))
          = (PowerSeries.C ((2 : ℚ) ^ (2 * j)) * PowerSeries.C ((2 : ℚ) ^ (n - j))) *
              PowerSeries.C ↑(n.choose r) * (Aq * (Inv1Y ^ j * Y ^ r)) := by ring
        _ = PowerSeries.C ((2 : ℚ) ^ n) *
              (PowerSeries.C ↑(n.choose r) * (PowerSeries.C ((2 : ℚ) ^ j) * (Aq * (Inv1Y ^ j * Y ^ r)))) := by
            rw [hCpow]; ring
    rw [hlin, PowerSeries.coeff_C_mul, map_sum]
    congr 1
    simp only [PowerSeries.coeff_C_mul, ← hU'_eq]
    have hcomm : (∑ x ∈ Finset.range (n + 1), (n.choose x : ℚ) * (U' j x : ℚ)) =
        ∑ x ∈ Finset.range (n + 1), (U' j x : ℚ) * (n.choose x : ℚ) := by
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hcomm]
    have hsub : Finset.range (j + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    intro r _ hr
    simp only [Finset.mem_range, not_lt] at hr
    have hz : PowerSeries.coeff j (F j r) = 0 := by
      simp only [F, ← mul_assoc]
      exact coeff_mul_pow_eq_zero (Aq * Inv1Y ^ j) Y hYq0 r j hr
    rw [hU'_eq, hz, mul_zero, zero_mul]
  · intro j
    apply Int.cast_injective (α := ℚ)
    rw [hU'_eq]
    simp only [F, ← mul_assoc]
    have hy0 : PowerSeries.coeff 0 (Aq * Inv1Y ^ j) = 1 := by
      have hAq0 : PowerSeries.coeff 0 Aq = 1 := by simp [Aq, hA0]
      have hInv0 : PowerSeries.coeff 0 Inv1Y = 1 := by
        have hm := congr_arg (PowerSeries.coeff 0) hInvMul
        rw [coeff_mul_eq_sum, Finset.range_one, Finset.sum_singleton, h1Y0, one_mul,
          PowerSeries.coeff_one] at hm
        simpa using hm
      clear hTtail hTnn hLdecomp hInvMul
      induction j with
      | zero => simp [hAq0]
      | succ j ihj =>
        rw [pow_succ, ← mul_assoc, coeff_mul_eq_sum, Finset.range_one, Finset.sum_singleton]
        simp [ihj, hInv0]
    rw [coeff_mul_pow_self (Aq * Inv1Y ^ j) Y hYq0 j, hy0, hYq1, one_mul]
    push_cast
    rw [← mul_pow]; ring_nf

end DiagTriangles

section WalkAutomaton

noncomputable def walkCount : ℕ → ℕ → ℕ → ℤ[X]
  | 0, u, v => if u = 0 ∧ v = 0 then 1 else 0
  | k + 1, u, v =>
    (if 1 ≤ u then Polynomial.X ^ (2 * (u - 1) + v) * walkCount k (u - 1) v else 0) +
    (if 1 ≤ v then Polynomial.X ^ (v - 1) * walkCount k (u + 1) (v - 1) else 0) +
    walkCount k u (v + 1)

lemma walkCount_zero_of_uv_gt : ∀ k u v, u + v > k → walkCount k u v = 0
  | 0, u, v, h => by
    simp only [walkCount]
    split_ifs
    · omega
    · rfl
  | k + 1, u, v, h => by
    simp only [walkCount]
    have h1 : 1 ≤ u → walkCount k (u - 1) v = 0 := fun hu =>
      walkCount_zero_of_uv_gt k (u - 1) v (by omega)
    have h2 : 1 ≤ v → walkCount k (u + 1) (v - 1) = 0 := fun hv =>
      walkCount_zero_of_uv_gt k (u + 1) (v - 1) (by omega)
    have h3 : walkCount k u (v + 1) = 0 :=
      walkCount_zero_of_uv_gt k u (v + 1) (by omega)
    split_ifs <;> simp_all

lemma walkCount_zero_of_u2v_gt : ∀ k u v, u + 2 * v > k → walkCount k u v = 0
  | 0, u, v, h => by
    simp only [walkCount]
    split_ifs
    · omega
    · rfl
  | k + 1, u, v, h => by
    simp only [walkCount]
    have h1 : 1 ≤ u → walkCount k (u - 1) v = 0 := fun hu =>
      walkCount_zero_of_u2v_gt k (u - 1) v (by omega)
    have h2 : 1 ≤ v → walkCount k (u + 1) (v - 1) = 0 := fun hv =>
      walkCount_zero_of_u2v_gt k (u + 1) (v - 1) (by omega)
    have h3 : walkCount k u (v + 1) = 0 :=
      walkCount_zero_of_u2v_gt k u (v + 1) (by omega)
    split_ifs <;> simp_all

lemma walkCount_zero_of_mod3 : ∀ k u v, (u + 2 * v) % 3 ≠ k % 3 → walkCount k u v = 0
  | 0, u, v, h => by
    simp only [walkCount]; split_ifs with huv
    · exfalso; rcases huv with ⟨rfl, rfl⟩; simp at h
    · rfl
  | k + 1, u, v, h => by
    simp only [walkCount]
    have h1 : 1 ≤ u → walkCount k (u - 1) v = 0 := fun hu =>
      walkCount_zero_of_mod3 k (u - 1) v (by omega)
    have h2 : 1 ≤ v → walkCount k (u + 1) (v - 1) = 0 := fun hv =>
      walkCount_zero_of_mod3 k (u + 1) (v - 1) (by omega)
    have h3 : walkCount k u (v + 1) = 0 :=
      walkCount_zero_of_mod3 k u (v + 1) (by omega)
    split_ifs <;> simp_all

lemma prefixCounts_eq_walkCount :
    ∀ k a b c, c ≤ b → b ≤ a → a + b + c = k →
      prefixCounts k a b c = walkCount k (a - b) (b - c)
  | 0, a, b, c, hcb, hba, hsum => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst ha; subst hb; subst hc
    simp [prefixCounts, walkCount]
  | k + 1, a, b, c, hcb, hba, hsum => by
    simp only [prefixCounts, hcb, hba, and_self, ↓reduceIte, walkCount]
    have t1 : (if b < a then Polynomial.X ^ (2 * (a - 1) - b - c) * prefixCounts k (a - 1) b c else 0) =
        (if 1 ≤ a - b then Polynomial.X ^ (2 * (a - b - 1) + (b - c)) * walkCount k (a - b - 1) (b - c) else 0) := by
      split_ifs with h1 h2
      · rw [prefixCounts_eq_walkCount k (a - 1) b c hcb (by omega) (by omega),
          show 2 * (a - 1) - b - c = 2 * (a - b - 1) + (b - c) by omega,
          show a - 1 - b = a - b - 1 by omega]
      · omega
      · omega
      · rfl
    have t2 : (if c < b then Polynomial.X ^ (b - 1 - c) * prefixCounts k a (b - 1) c else 0) =
        (if 1 ≤ b - c then Polynomial.X ^ (b - c - 1) * walkCount k (a - b + 1) (b - c - 1) else 0) := by
      split_ifs with h1 h2
      · rw [prefixCounts_eq_walkCount k a (b - 1) c (by omega) (by omega) (by omega),
          show b - 1 - c = b - c - 1 by omega,
          show a - (b - 1) = a - b + 1 by omega]
      · omega
      · omega
      · rfl
    have t3 : (if 0 < c then prefixCounts k a b (c - 1) else 0) = walkCount k (a - b) (b - c + 1) := by
      split_ifs with hc
      · rw [prefixCounts_eq_walkCount k a b (c - 1) (by omega) hba (by omega)]
        congr 1; omega
      · have hc0 : c = 0 := by omega
        subst hc0
        symm
        apply walkCount_zero_of_u2v_gt
        omega
    rw [t1, t2, t3]

lemma rowWordSeries_coeff_eq_walkCount (s : ℕ) :
    rowWordSeries.coeff s = walkCount (3 * (s + 1)) 0 0 := by
  simp only [rowWordSeries, PowerSeries.coeff_mk]
  have h := prefixCounts_eq_walkCount (3 * (s + 1)) (s + 1) (s + 1) (s + 1)
    le_rfl le_rfl (by omega)
  simpa using h

noncomputable def step1Op (f : ℕ → ℕ → ℤ[X]) (u v : ℕ) : ℤ[X] :=
  (if 1 ≤ u then Polynomial.X ^ (2 * (u - 1) + v) * f (u - 1) v else 0) +
  (if 1 ≤ v then Polynomial.X ^ (v - 1) * f (u + 1) (v - 1) else 0) +
  f u (v + 1)

abbrev Word3 := Fin 3 × Fin 3 × Fin 3

def execStep1 (s : Fin 3) (u v : ℕ) : Option (ℕ × ℕ × ℕ) :=
  match s with
  | 0 => some (u + 1, v, 2 * u + v)
  | 1 => if 1 ≤ u then some (u - 1, v + 1, v) else none
  | 2 => if 1 ≤ v then some (u, v - 1, 0) else none

def backStep1 (s : Fin 3) (u v : ℕ) : Option (ℕ × ℕ × ℕ) :=
  match s with
  | 0 => if 1 ≤ u then some (u - 1, v, 2 * (u - 1) + v) else none
  | 1 => if 1 ≤ v then some (u + 1, v - 1, v - 1) else none
  | 2 => some (u, v + 1, 0)

def execWord3 (w : Word3) (u v : ℕ) : Option (ℕ × ℕ × ℕ) :=
  match execStep1 w.1 u v with
  | some (u1, v1, d1) =>
    match execStep1 w.2.1 u1 v1 with
    | some (u2, v2, d2) =>
      match execStep1 w.2.2 u2 v2 with
      | some (u3, v3, d3) => some (u3, v3, d1 + d2 + d3)
      | none => none
    | none => none
  | none => none

def backWord3 (w : Word3) (u v : ℕ) : Option (ℕ × ℕ × ℕ) :=
  match backStep1 w.2.2 u v with
  | some (u2, v2, d3) =>
    match backStep1 w.2.1 u2 v2 with
    | some (u1, v1, d2) =>
      match backStep1 w.1 u1 v1 with
      | some (q1, q2, d1) => some (q1, q2, d1 + d2 + d3)
      | none => none
    | none => none
  | none => none

lemma execStep1_iff_backStep1 (s : Fin 3) (p q : ℕ × ℕ) (d : ℕ) :
    execStep1 s q.1 q.2 = some (p.1, p.2, d) ↔ backStep1 s p.1 p.2 = some (q.1, q.2, d) := by
  fin_cases s <;> simp [execStep1, backStep1] <;> omega

lemma backStep1_uv_bound (s : Fin 3) (u v u' v' d : ℕ)
    (h : backStep1 s u v = some (u', v', d)) : u' + v' ≤ u + v + 1 := by
  fin_cases s <;> simp [backStep1] at h <;> omega

lemma backWord3_uv_bound (w : Word3) (u v q1 q2 wt : ℕ)
    (h : backWord3 w u v = some (q1, q2, wt)) : q1 + q2 ≤ u + v + 3 := by
  simp only [backWord3] at h
  cases h3 : backStep1 w.2.2 u v with
  | none => simp [h3] at h
  | some st2 =>
    rcases st2 with ⟨u2, v2, d3⟩
    simp only [h3] at h
    cases h2 : backStep1 w.2.1 u2 v2 with
    | none => simp [h2] at h
    | some st1 =>
      rcases st1 with ⟨u1, v1, d2⟩
      simp only [h2] at h
      cases h1 : backStep1 w.1 u1 v1 with
      | none => simp [h1] at h
      | some st0 =>
        rcases st0 with ⟨q1', q2', d1⟩
        simp only [h1] at h
        injection h with hq
        have b3 := backStep1_uv_bound w.2.2 u v u2 v2 d3 h3
        have b2 := backStep1_uv_bound w.2.1 u2 v2 u1 v1 d2 h2
        have b1 := backStep1_uv_bound w.1 u1 v1 q1' q2' d1 h1
        have : q1' = q1 ∧ q2' = q2 := by
          have := Prod.mk.inj hq
          exact ⟨this.1, (Prod.mk.inj this.2).1⟩
        omega

lemma execWord3_iff_backWord3 (w : Word3) (p q : ℕ × ℕ) (wt : ℕ) :
    execWord3 w q.1 q.2 = some (p.1, p.2, wt) ↔ backWord3 w p.1 p.2 = some (q.1, q.2, wt) := by
  constructor
  · intro h
    simp only [execWord3] at h
    cases h1 : execStep1 w.1 q.1 q.2 with
    | none => simp [h1] at h
    | some st1 =>
      rcases st1 with ⟨u1, v1, d1⟩
      simp only [h1] at h
      cases h2 : execStep1 w.2.1 u1 v1 with
      | none => simp [h2] at h
      | some st2 =>
        rcases st2 with ⟨u2, v2, d2⟩
        simp only [h2] at h
        cases h3 : execStep1 w.2.2 u2 v2 with
        | none => simp [h3] at h
        | some st3 =>
          rcases st3 with ⟨u3, v3, d3⟩
          simp only [h3] at h
          injection h with hp
          have hp1 : u3 = p.1 := (Prod.mk.inj hp).1
          have hp2 : v3 = p.2 := (Prod.mk.inj (Prod.mk.inj hp).2).1
          have hwt : d1 + d2 + d3 = wt := (Prod.mk.inj (Prod.mk.inj hp).2).2
          subst hp1; subst hp2; subst hwt
          rw [execStep1_iff_backStep1 w.1 (u1, v1) q d1] at h1
          rw [execStep1_iff_backStep1 w.2.1 (u2, v2) (u1, v1) d2] at h2
          rw [execStep1_iff_backStep1 w.2.2 p (u2, v2) d3] at h3
          simp [backWord3, h3, h2, h1]
  · intro h
    simp only [backWord3] at h
    cases h3 : backStep1 w.2.2 p.1 p.2 with
    | none => simp [h3] at h
    | some st2 =>
      rcases st2 with ⟨u2, v2, d3⟩
      simp only [h3] at h
      cases h2 : backStep1 w.2.1 u2 v2 with
      | none => simp [h2] at h
      | some st1 =>
        rcases st1 with ⟨u1, v1, d2⟩
        simp only [h2] at h
        cases h1 : backStep1 w.1 u1 v1 with
        | none => simp [h1] at h
        | some st0 =>
          rcases st0 with ⟨q1', q2', d1⟩
          simp only [h1] at h
          injection h with hq
          have hq1 : q1' = q.1 := (Prod.mk.inj hq).1
          have hq2 : q2' = q.2 := (Prod.mk.inj (Prod.mk.inj hq).2).1
          have hwt : d1 + d2 + d3 = wt := (Prod.mk.inj (Prod.mk.inj hq).2).2
          subst hq1; subst hq2; subst hwt
          rw [← execStep1_iff_backStep1 w.1 (u1, v1) q d1] at h1
          rw [← execStep1_iff_backStep1 w.2.1 (u2, v2) (u1, v1) d2] at h2
          rw [← execStep1_iff_backStep1 w.2.2 p (u2, v2) d3] at h3
          simp [execWord3, h1, h2, h3]

lemma step1Op_eq_sum (f : ℕ → ℕ → ℤ[X]) (u v : ℕ) :
    step1Op f u v = ∑ s : Fin 3,
      match backStep1 s u v with
      | some (u', v', d) => Polynomial.X ^ d * f u' v'
      | none => 0 := by
  rw [Fin.sum_univ_three]
  simp [step1Op, backStep1, add_assoc]
  split_ifs <;> ring

lemma step1Op3_eq_sum (f : ℕ → ℕ → ℤ[X]) (p : ℕ × ℕ) :
    step1Op (step1Op (step1Op f)) p.1 p.2 = ∑ w : Word3,
      match backWord3 w p.1 p.2 with
      | some (q1, q2, wt) => Polynomial.X ^ wt * f q1 q2
      | none => 0 := by
  simp only [step1Op_eq_sum]
  simp_rw [Fintype.sum_prod_type]
  trans (∑ s3 : Fin 3, ∑ s2 : Fin 3, ∑ s1 : Fin 3,
      match backWord3 (s1, s2, s3) p.1 p.2 with
      | some (q1, q2, wt) => Polynomial.X ^ wt * f q1 q2
      | none => 0)
  · apply Finset.sum_congr rfl
    intro s3 _
    cases h3 : backStep1 s3 p.1 p.2 with
    | none => simp [backWord3, h3]
    | some st2 =>
      rcases st2 with ⟨u2, v2, d3⟩
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s2 _
      cases h2 : backStep1 s2 u2 v2 with
      | none => simp [backWord3, h3, h2]
      | some st1 =>
        rcases st1 with ⟨u1, v1, d2⟩
        dsimp only
        rw [← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s1 _
        cases h1 : backStep1 s1 u1 v1 with
        | none => simp [backWord3, h3, h2, h1]
        | some st0 =>
          rcases st0 with ⟨q1, q2, d1⟩
          simp only [backWord3, h3, h2, h1]
          rw [show d1 + d2 + d3 = d3 + d2 + d1 by omega, pow_add, pow_add]
          ring
  · have hswap1 : (∑ s3 : Fin 3, ∑ s2 : Fin 3, ∑ s1 : Fin 3,
        match backWord3 (s1, s2, s3) p.1 p.2 with
        | some (q1, q2, wt) => Polynomial.X ^ wt * f q1 q2
        | none => 0) =
        ∑ s3 : Fin 3, ∑ s1 : Fin 3, ∑ s2 : Fin 3,
        match backWord3 (s1, s2, s3) p.1 p.2 with
        | some (q1, q2, wt) => Polynomial.X ^ wt * f q1 q2
        | none => 0 := by
      apply Finset.sum_congr rfl; intro s3 _; exact Finset.sum_comm
    have hswap2 : (∑ s3 : Fin 3, ∑ s1 : Fin 3, ∑ s2 : Fin 3,
        match backWord3 (s1, s2, s3) p.1 p.2 with
        | some (q1, q2, wt) => Polynomial.X ^ wt * f q1 q2
        | none => 0) =
        ∑ s1 : Fin 3, ∑ s3 : Fin 3, ∑ s2 : Fin 3,
        match backWord3 (s1, s2, s3) p.1 p.2 with
        | some (q1, q2, wt) => Polynomial.X ^ wt * f q1 q2
        | none => 0 := Finset.sum_comm
    have hswap3 : (∑ s1 : Fin 3, ∑ s3 : Fin 3, ∑ s2 : Fin 3,
        match backWord3 (s1, s2, s3) p.1 p.2 with
        | some (q1, q2, wt) => Polynomial.X ^ wt * f q1 q2
        | none => 0) =
        ∑ s1 : Fin 3, ∑ s2 : Fin 3, ∑ s3 : Fin 3,
        match backWord3 (s1, s2, s3) p.1 p.2 with
        | some (q1, q2, wt) => Polynomial.X ^ wt * f q1 q2
        | none => 0 := by
      apply Finset.sum_congr rfl; intro s1 _; exact Finset.sum_comm
    exact hswap1.trans (hswap2.trans hswap3)

noncomputable def T3 (dst src : ℕ × ℕ) : ℤ[X] :=
  ∑ w : Word3, match execWord3 w src.1 src.2 with
    | some (u', v', wt) => if (u', v') = dst then Polynomial.X ^ wt else 0
    | none => 0

def wordCoeffPoly (dst src : ℕ × ℕ) (k : ℕ) : ℤ :=
  ∑ w : Word3, match execWord3 w src.1 src.2 with
    | some (u', v', wt) => if (u', v') = dst ∧ wt = k then 1 else 0
    | none => 0

lemma T3_coeff_eq (dst src : ℕ × ℕ) (k : ℕ) :
    (T3 dst src).coeff k = wordCoeffPoly dst src k := by
  simp only [T3, wordCoeffPoly, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro w _
  cases hw : execWord3 w src.1 src.2 with
  | none => simp
  | some st =>
    rcases st with ⟨u', v', wt⟩
    dsimp only
    split_ifs with h1 h2 h2
    · simp [Polynomial.coeff_X_pow, h2.2]
    · simp only [h1, true_and] at h2; simp [Polynomial.coeff_X_pow, Ne.symm h2]
    · exfalso; exact h1 h2.1
    · simp

lemma T3_zero_zero : T3 (0, 0) (0, 0) = 1 := by
  ext k
  rw [T3_coeff_eq]
  rcases k with _ | k
  · simp [wordCoeffPoly]; decide
  · simp only [Polynomial.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hk : ∀ w : Word3, (match execWord3 w 0 0 with
        | some (u', v', wt) => if (u', v') = (0, 0) ∧ wt = k + 1 then (1 : ℤ) else 0
        | none => 0) = 0 := by
      intro w
      fin_cases w <;> simp [execWord3, execStep1]
    simp only [wordCoeffPoly]
    apply Finset.sum_eq_zero
    intro w _
    exact hk w

lemma T3_eq_zero_of_not_box (p q : ℕ × ℕ) (h : ¬ (q.1 + q.2 ≤ p.1 + p.2 + 3)) :
    T3 p q = 0 := by
  simp only [T3]
  apply Finset.sum_eq_zero
  intro w _
  cases he : execWord3 w q.1 q.2 with
  | none => rfl
  | some st =>
    rcases st with ⟨u', v', wt⟩
    dsimp only
    split_ifs with hp
    · exfalso
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      rw [execWord3_iff_backWord3] at he
      exact h (backWord3_uv_bound w p.1 p.2 q.1 q.2 wt he)
    · rfl

lemma step1Op3_eq_T3_sum (f : ℕ → ℕ → ℤ[X]) (p : ℕ × ℕ) :
    step1Op (step1Op (step1Op f)) p.1 p.2 =
      ∑ q ∈ (Finset.range (p.1 + p.2 + 4)) ×ˢ (Finset.range (p.1 + p.2 + 4)),
        T3 p q * f q.1 q.2 := by
  rw [step1Op3_eq_sum]
  simp only [T3, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  cases hb : backWord3 w p.1 p.2 with
  | none =>
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro q _
    cases he : execWord3 w q.1 q.2 with
    | none => simp
    | some st =>
      rcases st with ⟨u', v', wt⟩
      dsimp only
      split_ifs with hp
      · exfalso
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        rw [execWord3_iff_backWord3] at he
        rw [hb] at he
        simp at he
      · simp
  | some st =>
    rcases st with ⟨q1, q2, wt⟩
    have hbd := backWord3_uv_bound w p.1 p.2 q1 q2 wt hb
    have hmem : (q1, q2) ∈ Finset.range (p.1 + p.2 + 4) ×ˢ Finset.range (p.1 + p.2 + 4) := by
      simp only [Finset.mem_product, Finset.mem_range]; omega
    rw [Eq.comm, Finset.sum_eq_single (q1, q2)]
    · have he := (execWord3_iff_backWord3 w p (q1, q2) wt).mpr hb
      simp [he]
    · intro q _ hne
      cases he : execWord3 w q.1 q.2 with
      | none => simp
      | some st' =>
        rcases st' with ⟨u', v', wt'⟩
        dsimp only
        split_ifs with hp
        · exfalso
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          rw [execWord3_iff_backWord3] at he
          rw [hb] at he
          injection he with hq
          apply hne; ext <;> [exact (Prod.mk.inj hq).1.symm; exact (Prod.mk.inj (Prod.mk.inj hq).2).1.symm]
        · simp
    · intro hnot; exact absurd hmem hnot

abbrev Vtx (M : ℕ) := {p : ℕ × ℕ // (p.1 + 2 * p.2) % 3 = 0 ∧ p.1 + p.2 ≤ M}
abbrev S_B (B : ℕ) := {p : ℕ × ℕ // (p.1 + 2 * p.2) % 3 = 0 ∧ p.1 + p.2 ≤ B ∧ p ≠ (0, 0)}

instance (M : ℕ) : Fintype (Vtx M) :=
  Fintype.ofFinset
    ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      fun p => (p.1 + 2 * p.2) % 3 = 0 ∧ p.1 + p.2 ≤ M)
    (fun p => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨⟨by have := h.2; omega, by have := h.2; omega⟩, h⟩⟩)

instance (B : ℕ) : Fintype (S_B B) :=
  Fintype.ofFinset
    ((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).filter
      fun p => (p.1 + 2 * p.2) % 3 = 0 ∧ p.1 + p.2 ≤ B ∧ p ≠ (0, 0))
    (fun p => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨⟨by have := h.2.1; omega, by have := h.2.1; omega⟩, h⟩⟩)

def v0 (M : ℕ) : Vtx M := ⟨(0, 0), by simp⟩

noncomputable def T_mat (M : ℕ) : Matrix (Vtx M) (Vtx M) (ℤ[X]) := fun p q => T3 p.1 q.1

lemma walkCount_3m_eq_T_mat (M s : ℕ) (hM : 3 * (s + 1) ≤ M) :
    ∀ m ≤ s + 1, ∀ p : Vtx M,
      walkCount (3 * m) p.1.1 p.1.2 = ((T_mat M) ^ m) p (v0 M)
  | 0, _, p => by
    simp only [walkCount, pow_zero, Matrix.one_apply]
    have hp : (p.1.1 = 0 ∧ p.1.2 = 0) ↔ p = v0 M := by
      constructor
      · intro h; ext <;> [exact h.1; exact h.2]
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
    simp [hp]
  | m + 1, hm, p => by
    have hstep : walkCount (3 * (m + 1)) p.1.1 p.1.2 =
        step1Op (step1Op (step1Op (walkCount (3 * m)))) p.1.1 p.1.2 := rfl
    rw [hstep, step1Op3_eq_T3_sum]
    let K := max (p.1.1 + p.1.2 + 4) (M + 1)
    let box := Finset.range K ×ˢ Finset.range K
    have hbox1 : (∑ q ∈ Finset.range (p.1.1 + p.1.2 + 4) ×ˢ Finset.range (p.1.1 + p.1.2 + 4),
          T3 p.1 q * walkCount (3 * m) q.1 q.2) =
        ∑ q ∈ box, T3 p.1 q * walkCount (3 * m) q.1 q.2 := by
      apply Finset.sum_subset
      · exact Finset.product_subset_product (Finset.range_mono (le_max_left _ _))
          (Finset.range_mono (le_max_left _ _))
      · intro q _ hq
        have hnb : ¬ (q.1 + q.2 ≤ p.1.1 + p.1.2 + 3) := by
          intro hle; apply hq; simp only [Finset.mem_product, Finset.mem_range]; omega
        simp [T3_eq_zero_of_not_box p.1 q hnb]
    have hbox2 : (∑ q ∈ box, T3 p.1 q * walkCount (3 * m) q.1 q.2) =
        ∑ q : Vtx M, T_mat M p q * walkCount (3 * m) q.1.1 q.1.2 := by
      have hsub : ∀ q ∈ box, T3 p.1 q * walkCount (3 * m) q.1 q.2 =
          if (q.1 + 2 * q.2) % 3 = 0 ∧ q.1 + q.2 ≤ M then T3 p.1 q * walkCount (3 * m) q.1 q.2 else 0 := by
        intro q _
        split_ifs with hq
        · rfl
        · by_cases hmod : (q.1 + 2 * q.2) % 3 = 0
          · have hgt : q.1 + q.2 > 3 * m := by omega
            simp [walkCount_zero_of_uv_gt (3 * m) q.1 q.2 hgt]
          · have hmod' : (q.1 + 2 * q.2) % 3 ≠ (3 * m) % 3 := by omega
            simp [walkCount_zero_of_mod3 (3 * m) q.1 q.2 hmod']
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
      refine Finset.sum_bij (fun q hq => ⟨q, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
      · intro q _; exact Finset.mem_univ _
      · intro a _ b _ h; exact congr_arg Subtype.val h
      · intro q _
        refine ⟨q.1, ?_, by ext <;> rfl⟩
        rw [Finset.mem_filter]
        refine ⟨?_, q.2⟩
        simp only [box, Finset.mem_product, Finset.mem_range]
        have hqM := q.2.2
        omega
      · intro q _; rfl
    rw [hbox1, hbox2, pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro q _
    rw [walkCount_3m_eq_T_mat M s hM m (by omega) q]

lemma rowWordSeries_coeff_eq_T_mat (M s : ℕ) (hM : 3 * (s + 1) ≤ M) :
    rowWordSeries.coeff s = ((T_mat M) ^ (s + 1)) (v0 M) (v0 M) := by
  exact (rowWordSeries_coeff_eq_walkCount s).trans
    (walkCount_3m_eq_T_mat M s hM (s + 1) le_rfl (v0 M))

end WalkAutomaton

section SchurComplement

noncomputable def Q_mat (B : ℕ) : Matrix (S_B B) (S_B B) (ℤ[X]) := fun p q => T3 p.1 q.1
noncomputable def r_vec (B : ℕ) : S_B B → ℤ[X] := fun q => T3 (0, 0) q.1
noncomputable def c_vec (B : ℕ) : S_B B → ℤ[X] := fun p => T3 p.1 (0, 0)
noncomputable def Qcr_mat (B : ℕ) : Matrix (S_B B) (S_B B) (ℤ[X]) :=
  Q_mat B - Matrix.vecMulVec (c_vec B) (r_vec B)

lemma sum_vtx_eq_add_sb (M : ℕ) {R : Type*} [AddCommMonoid R] (g : Vtx M → R) :
    (∑ q : Vtx M, g q) = g (v0 M) + ∑ q : S_B M, g ⟨q.1, q.2.1, q.2.2.1⟩ := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (v0 M))]
  congr 1
  refine Finset.sum_bij (fun q hq => ⟨q.1, q.2.1, q.2.2, by
    intro heq
    apply (Finset.mem_erase.mp hq).1
    ext <;> [exact congr_arg Prod.fst heq; exact congr_arg Prod.snd heq]⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h
    ext
    · exact congr_arg (fun z : S_B M => z.1.1) h
    · exact congr_arg (fun z : S_B M => z.1.2) h
  · intro q _
    refine ⟨⟨q.1, q.2.1, q.2.2.1⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by ext <;> rfl⟩
    intro heq
    apply q.2.2.2
    exact congr_arg Subtype.val heq
  · intro _ _; rfl

lemma ps_geom_inv {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommRing R]
    (A : Matrix α α R) :
    let G : Matrix α α (R⟦X⟧) := fun i j => PowerSeries.mk fun m => (A ^ m) i j
    let M : Matrix α α (R⟦X⟧) := 1 - (PowerSeries.X : R⟦X⟧) • A.map (PowerSeries.C : R →+* R⟦X⟧)
    G * M = 1 ∧ M * G = 1 := by
  intro G M
  constructor
  · apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro m
    rw [Matrix.mul_apply]
    simp only [G, M, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply]
    have hmul : (∑ k, (PowerSeries.mk fun m => (A ^ m) i k) *
        ((if k = j then (1 : R⟦X⟧) else 0) - PowerSeries.X * PowerSeries.C (A k j))) =
        (PowerSeries.mk fun m => (A ^ m) i j) -
        PowerSeries.X * (∑ k, (PowerSeries.mk fun m => (A ^ m) i k) * PowerSeries.C (A k j)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    rw [hmul, map_sub, PowerSeries.coeff_mk]
    rcases m with _ | m
    · rw [coeff_X_mul_zero, sub_zero, pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    · rw [coeff_X_mul_eq, map_sum]
      simp_rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
      rw [← Matrix.mul_apply, ← pow_succ]
      simp only [sub_self]
      split_ifs <;> simp [PowerSeries.coeff_one]
  · apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro m
    rw [Matrix.mul_apply]
    simp only [G, M, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply]
    have hmul : (∑ k, ((if i = k then (1 : R⟦X⟧) else 0) - PowerSeries.X * PowerSeries.C (A i k)) *
        (PowerSeries.mk fun m => (A ^ m) k j)) =
        (PowerSeries.mk fun m => (A ^ m) i j) -
        PowerSeries.X * (∑ k, PowerSeries.C (A i k) * (PowerSeries.mk fun m => (A ^ m) k j)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · simp
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    rw [hmul, map_sub, PowerSeries.coeff_mk]
    rcases m with _ | m
    · rw [coeff_X_mul_zero, sub_zero, pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    · rw [coeff_X_mul_eq, map_sum]
      simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      rw [← Matrix.mul_apply, ← pow_succ']
      simp only [sub_self]
      split_ifs <;> simp [PowerSeries.coeff_one]

lemma clusterSeries_coeff_eq_Qcr (M s : ℕ) (hs : 1 ≤ s) (hM : 3 * (s + 1) ≤ M) :
    PowerSeries.coeff s clusterSeries =
      dotProduct (r_vec M) ((Qcr_mat M) ^ (s - 1) *ᵥ c_vec M) := by
  let Tps : Matrix (Vtx M) (Vtx M) (ℤ[X]⟦X⟧) := (T_mat M).map PowerSeries.C
  let Qps : Matrix (S_B M) (S_B M) (ℤ[X]⟦X⟧) := (Q_mat M).map PowerSeries.C
  let Qcrps : Matrix (S_B M) (S_B M) (ℤ[X]⟦X⟧) := (Qcr_mat M).map PowerSeries.C
  let cps : S_B M → ℤ[X]⟦X⟧ := fun p => PowerSeries.C (c_vec M p)
  let rps : S_B M → ℤ[X]⟦X⟧ := fun q => PowerSeries.C (r_vec M q)
  let Pmat : Matrix (Vtx M) (Vtx M) (ℤ[X]⟦X⟧) := fun i j => PowerSeries.mk fun m => ((T_mat M) ^ m) i j
  let Qinv : Matrix (S_B M) (S_B M) (ℤ[X]⟦X⟧) := fun i j => PowerSeries.mk fun m => ((Q_mat M) ^ m) i j
  let Wmat : Matrix (S_B M) (S_B M) (ℤ[X]⟦X⟧) := fun i j => PowerSeries.mk fun m => ((Qcr_mat M) ^ m) i j
  have hP := (ps_geom_inv (T_mat M)).1
  have hQ := (ps_geom_inv (Q_mat M)).2
  have hQ_left := (ps_geom_inv (Q_mat M)).1
  have hW := (ps_geom_inv (Qcr_mat M)).2
  let E_M : ℤ[X]⟦X⟧ := PowerSeries.X * dotProduct rps (Qinv *ᵥ cps)
  let v : Vtx M → ℤ[X]⟦X⟧ := fun p =>
    if h : p = v0 M then 1 else PowerSeries.X * (Qinv *ᵥ cps) ⟨p.1, p.2.1, p.2.2, by
      intro heq; apply h; ext <;> [exact congr_arg Prod.fst heq; exact congr_arg Prod.snd heq]⟩
  have hMv : ((1 - (PowerSeries.X : ℤ[X]⟦X⟧) • Tps) *ᵥ v) = fun p =>
      if p = v0 M then 1 - PowerSeries.X - PowerSeries.X * E_M else 0 := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Tps, Matrix.map_apply]
    rw [sum_vtx_eq_add_sb M]
    by_cases hp : p = v0 M
    · rw [hp]
      have hv0 : v (v0 M) = 1 := dif_pos rfl
      have ht00 : T_mat M (v0 M) (v0 M) = 1 := T3_zero_zero
      rw [if_pos rfl, if_pos rfl, hv0, ht00, map_one, mul_one, mul_one]
      have hsub0 : ∀ q : S_B M,
          ((if v0 M = ⟨q.1, q.2.1, q.2.2.1⟩ then (1 : ℤ[X]⟦X⟧) else 0) -
              PowerSeries.X * PowerSeries.C (T_mat M (v0 M) ⟨q.1, q.2.1, q.2.2.1⟩)) *
            v ⟨q.1, q.2.1, q.2.2.1⟩ =
          - (PowerSeries.X * (rps q * (PowerSeries.X * (Qinv *ᵥ cps) q))) := by
        intro q
        have hne : (⟨q.1, q.2.1, q.2.2.1⟩ : Vtx M) ≠ v0 M := by
          intro h; apply q.2.2.2; exact congr_arg Subtype.val h
        have hne' : v0 M ≠ ⟨q.1, q.2.1, q.2.2.1⟩ := hne.symm
        have hif0 : (if v0 M = ⟨q.1, q.2.1, q.2.2.1⟩ then (1 : ℤ[X]⟦X⟧) else 0) = 0 := if_neg hne'
        have hvq : v ⟨q.1, q.2.1, q.2.2.1⟩ = PowerSeries.X * (Qinv *ᵥ cps) q := by
          dsimp [v]; rw [dif_neg hne]
        rw [hif0, hvq]
        dsimp [rps, T_mat, r_vec, v0]
        ring
      have hsum_eq : (∑ q : S_B M, rps q * (PowerSeries.X * (Qinv *ᵥ cps) q)) = E_M := by
        dsimp only [E_M, dotProduct]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        rw [mul_left_comm]
      simp_rw [hsub0, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum_eq]
      ring
    · simp only [hp, ↓reduceIte]
      let p' : S_B M := ⟨p.1, p.2.1, p.2.2, fun heq => hp (by ext <;> [exact congr_arg Prod.fst heq; exact congr_arg Prod.snd heq])⟩
      have hv0 : v (v0 M) = 1 := dif_pos rfl
      rw [hv0, zero_sub, mul_one]
      have hrest : (∑ q : S_B M,
          ((if p = ⟨q.1, q.2.1, q.2.2.1⟩ then (1 : ℤ[X]⟦X⟧) else 0) -
              PowerSeries.X * PowerSeries.C (T_mat M p ⟨q.1, q.2.1, q.2.2.1⟩)) *
            v ⟨q.1, q.2.1, q.2.2.1⟩) =
          PowerSeries.X * ((1 - (PowerSeries.X : ℤ[X]⟦X⟧) • Qps) *ᵥ (Qinv *ᵥ cps)) p' := by
        have hmul_rhs : PowerSeries.X * ((1 - (PowerSeries.X : ℤ[X]⟦X⟧) • Qps) *ᵥ (Qinv *ᵥ cps)) p' =
            ∑ q : S_B M, PowerSeries.X *
              ((1 - (PowerSeries.X : ℤ[X]⟦X⟧) • Qps) p' q * (Qinv *ᵥ cps) q) := by
          rw [← Finset.mul_sum]; rfl
        rw [hmul_rhs]
        apply Finset.sum_congr rfl
        intro q _
        have hne : (⟨q.1, q.2.1, q.2.2.1⟩ : Vtx M) ≠ v0 M := by
          intro h; apply q.2.2.2; exact congr_arg Subtype.val h
        have hvq : v ⟨q.1, q.2.1, q.2.2.1⟩ = PowerSeries.X * (Qinv *ᵥ cps) q := by
          dsimp [v]; rw [dif_neg hne]
        have heq : (p = ⟨q.1, q.2.1, q.2.2.1⟩) ↔ (p' = q) :=
          ⟨fun h => Subtype.ext (congr_arg (fun z : Vtx M => z.1) h),
           fun h => Subtype.ext (congr_arg (fun z : S_B M => z.1) h)⟩
        rw [hvq]
        simp only [Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, Qps, Matrix.map_apply, Q_mat, T_mat]
        simp only [heq]
        ring
      rw [hrest, Matrix.mulVec_mulVec]
      change -(PowerSeries.X * PowerSeries.C (T3 p.1 (0, 0))) +
        PowerSeries.X * (((1 - (PowerSeries.X : ℤ[X]⟦X⟧) • Qps) * Qinv) *ᵥ cps) p' = 0
      dsimp only [Qps, Qinv]
      rw [hQ, Matrix.one_mulVec]
      change -(PowerSeries.X * PowerSeries.C (T3 p.1 (0, 0))) +
        PowerSeries.X * PowerSeries.C (T3 p.1 (0, 0)) = 0
      ring
  have hPv : (Pmat *ᵥ ((1 - (PowerSeries.X : ℤ[X]⟦X⟧) • Tps) *ᵥ v)) (v0 M) = v (v0 M) := by
    rw [Matrix.mulVec_mulVec]
    dsimp only [Pmat, Tps]
    rw [hP, Matrix.one_mulVec]
  have hPv' : (Pmat *ᵥ ((1 - (PowerSeries.X : ℤ[X]⟦X⟧) • Tps) *ᵥ v)) (v0 M) =
      Pmat (v0 M) (v0 M) * (1 - PowerSeries.X - PowerSeries.X * E_M) := by
    rw [hMv]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (v0 M)]
    · simp
    · intro q _ hq; simp [hq]
    · intro hmem; simp at hmem
  have hv01 : v (v0 M) = 1 := dif_pos rfl
  let Z_M : ℤ[X]⟦X⟧ := PowerSeries.mk fun k => ((T_mat M) ^ (k + 1)) (v0 M) (v0 M)
  have hP00 : Pmat (v0 M) (v0 M) = 1 + PowerSeries.X * Z_M := by
    apply PowerSeries.ext; intro k
    rcases k with _ | k
    · rw [map_add, coeff_X_mul_zero, add_zero]; simp [Pmat]
    · rw [map_add, coeff_X_mul_eq]; simp [Pmat, Z_M]
  have hZM_eq : (1 + PowerSeries.X * Z_M) * (1 - PowerSeries.X - PowerSeries.X * E_M) = 1 := by
    rw [← hP00, ← hPv', hPv, hv01]
  have hZM_mul : PowerSeries.X * (Z_M * (1 - PowerSeries.X - PowerSeries.X * E_M)) =
      PowerSeries.X * (1 + E_M) := by
    linear_combination hZM_eq
  have hZM_div : Z_M * (1 - PowerSeries.X - PowerSeries.X * E_M) = 1 + E_M := by
    apply PowerSeries.ext; intro k
    have h := congr_arg (PowerSeries.coeff (k + 1)) hZM_mul
    simpa [coeff_X_mul_eq] using h
  let w : S_B M → ℤ[X]⟦X⟧ := Wmat *ᵥ cps
  let C_M : ℤ[X]⟦X⟧ := PowerSeries.X * dotProduct rps w
  have hw_eq : (1 - (PowerSeries.X : ℤ[X]⟦X⟧) • Qps) *ᵥ w = (1 - C_M) • cps := by
    have h1 : (1 - (PowerSeries.X : ℤ[X]⟦X⟧) • Qcrps) *ᵥ w = cps := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec]
      dsimp only [Qcrps, Wmat]
      rw [hW, Matrix.one_mulVec]
    have hQcr : Qcrps = Qps - Matrix.vecMulVec cps rps := by
      apply Matrix.ext; intro i j
      simp [Qcrps, Qps, Qcr_mat, Matrix.vecMulVec_apply, cps, rps]
    rw [hQcr] at h1
    have h2 : (1 - (PowerSeries.X : ℤ[X]⟦X⟧) • (Qps - Matrix.vecMulVec cps rps)) *ᵥ w =
        (1 - (PowerSeries.X : ℤ[X]⟦X⟧) • Qps) *ᵥ w + (PowerSeries.X * dotProduct rps w) • cps := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
      have hs1 : ∑ x : S_B M, PowerSeries.X * (cps i * rps x) * w x =
          PowerSeries.X * (∑ x : S_B M, rps x * w x) * cps i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x _; ring
      have h0 : ∑ x : S_B M, ((if i = x then (1 : ℤ[X]⟦X⟧) else 0) -
          PowerSeries.X * (Qps i x - cps i * rps x)) * w x =
          (∑ x : S_B M, ((if i = x then (1 : ℤ[X]⟦X⟧) else 0) - PowerSeries.X * Qps i x) * w x) +
            ∑ x : S_B M, PowerSeries.X * (cps i * rps x) * w x := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [h0, hs1]
    rw [h2] at h1
    funext i
    have hi := congr_fun h1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.smul_apply, smul_eq_mul, C_M]
    linear_combination hi
  have hw_dot : C_M = E_M * (1 - C_M) := by
    have hqw : Qinv *ᵥ ((1 - (PowerSeries.X : ℤ[X]⟦X⟧) • Qps) *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec]
      dsimp only [Qinv, Qps]
      rw [hQ_left, Matrix.one_mulVec]
    rw [hw_eq] at hqw
    have hsm : Qinv *ᵥ ((1 - C_M) • cps) = (1 - C_M) • (Qinv *ᵥ cps) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsm] at hqw
    have hd : dotProduct rps w = dotProduct rps ((1 - C_M) • (Qinv *ᵥ cps)) := by rw [hqw]
    have hd2 : dotProduct rps ((1 - C_M) • (Qinv *ᵥ cps)) = (1 - C_M) * dotProduct rps (Qinv *ᵥ cps) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hd2] at hd
    calc C_M = PowerSeries.X * dotProduct rps w := rfl
      _ = PowerSeries.X * ((1 - C_M) * dotProduct rps (Qinv *ᵥ cps)) := by rw [hd]
      _ = E_M * (1 - C_M) := by dsimp [E_M]; ring
  have h1EC : (1 + E_M) * (1 - C_M) = 1 := by linear_combination -hw_dot
  have hZinv_C : Z_M * (1 - PowerSeries.X - C_M) = 1 := by
    calc Z_M * (1 - PowerSeries.X - C_M)
        = Z_M * ((1 - C_M) - PowerSeries.X * ((1 + E_M) * (1 - C_M))) := by rw [h1EC]; ring
      _ = (Z_M * (1 - PowerSeries.X - PowerSeries.X * E_M)) * (1 - C_M) := by ring
      _ = (1 + E_M) * (1 - C_M) := by rw [hZM_div]
      _ = 1 := h1EC
  have hrow0 : PowerSeries.coeff 0 rowWordSeries = 1 := by
    rw [rowWordSeries_coeff_eq_T_mat M 0 (by omega), pow_one, T_mat, v0, T3_zero_zero]
  have hrow_inv := PowerSeries.mul_invOfUnit rowWordSeries 1
    (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hrow0)
  have hinv_eq : PowerSeries.coeff s (PowerSeries.invOfUnit rowWordSeries 1) =
      PowerSeries.coeff s (1 - PowerSeries.X - C_M) := by
    apply ps_inv_congr rowWordSeries Z_M _ _ hrow0 hrow_inv hZinv_C
    intro k hk
    rw [rowWordSeries_coeff_eq_T_mat M k (by omega)]
    simp [Z_M]
  simp only [clusterSeries, map_sub, hinv_eq]
  have hC_s : PowerSeries.coeff s C_M = dotProduct (r_vec M) ((Qcr_mat M) ^ (s - 1) *ᵥ c_vec M) := by
    rw [show s = (s - 1) + 1 by omega]
    dsimp [C_M]
    rw [coeff_X_mul_eq, dotProduct, map_sum]
    simp only [dotProduct, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_mul_eq_sum, Finset.sum_eq_single 0]
    · simp only [rps, PowerSeries.coeff_C, ↓reduceIte, Nat.sub_zero, w, Matrix.mulVec, dotProduct,
        map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [coeff_mul_eq_sum, Finset.sum_eq_single (s - 1)]
      · simp [Wmat, cps]
      · intro a ha hne
        rw [Finset.mem_range] at ha
        have hne0 : s - 1 - a ≠ 0 := by omega
        simp [cps, PowerSeries.coeff_C, hne0]
      · intro hmem; simp at hmem
    · intro a _ hne
      simp [rps, PowerSeries.coeff_C, hne]
    · intro hmem; simp at hmem
  rw [← hC_s]
  ring

end SchurComplement

section PotentialsAndTruncation

def dInInt (u v : ℕ) : ℤ := (u : ℤ) ^ 2 + u * v + v ^ 2 - 2 * u - 3 * v + 2

lemma dInInt_nonneg (u v : ℕ) : 0 ≤ dInInt u v := by
  dsimp [dInInt]
  rcases v with _ | _ | v
  · have hid : (u : ℤ) ^ 2 + (u : ℤ) * ↑(0 : ℕ) + (↑(0 : ℕ) : ℤ) ^ 2 - 2 * u - 3 * ↑(0 : ℕ) + 2 =
        ((u : ℤ) - 1) ^ 2 + 1 := by
      push_cast; ring
    nlinarith [sq_nonneg ((u : ℤ) - 1)]
  · have hid : (u : ℤ) ^ 2 + (u : ℤ) * ↑(1 : ℕ) + (↑(1 : ℕ) : ℤ) ^ 2 - 2 * u - 3 * ↑(1 : ℕ) + 2 =
        (u : ℤ) * ((u : ℤ) - 1) := by
      push_cast; ring
    have hnn : (0 : ℤ) ≤ (u : ℤ) * ((u : ℤ) - 1) := by
      rcases u with _ | u
      · norm_num
      · exact mul_nonneg (by omega) (by omega)
    rw [show (0 + 1 : ℕ) = 1 from rfl]; linarith
  · have hid : 4 * ((u : ℤ) ^ 2 + (u : ℤ) * ↑(v + 2) + (↑(v + 2) : ℤ) ^ 2 - 2 * u - 3 * ↑(v + 2) + 2) =
        (2 * (u : ℤ) + v) ^ 2 + (3 * (v : ℤ) + 4) * v := by
      push_cast; ring
    have h1 : (2 * (u : ℤ) + v) ^ 2 ≥ 0 := sq_nonneg _
    have h2 : (3 * (v : ℤ) + 4) * v ≥ 0 := mul_nonneg (by omega) (by omega)
    nlinarith

def dIn (u v : ℕ) : ℕ := (dInInt u v).toNat

lemma dIn_coe (u v : ℕ) : (dIn u v : ℤ) = dInInt u v :=
  Int.toNat_of_nonneg (dInInt_nonneg u v)

def gPot (u v : ℕ) : ℤ := 2 * (u : ℤ) + v - 3

lemma gPot_nonneg {u v : ℕ} (hmod : (u + 2 * v) % 3 = 0) (hne : (u, v) ≠ (0, 0)) :
    0 ≤ gPot u v := by
  dsimp [gPot]
  simp only [ne_eq, Prod.mk.injEq, not_and] at hne
  have h1 : u + 2 * v ≥ 3 := by omega
  rcases u with _ | u <;> omega

def fPot (u v : ℕ) : ℤ := (u : ℤ) ^ 2 + u * v + v ^ 2 - 4 * u - 4 * v + 5

lemma dIn_sub_gPot (u v : ℕ) : (dIn u v : ℤ) - gPot u v = fPot u v := by
  rw [dIn_coe]; dsimp [dInInt, gPot, fPot]; ring

lemma fPot_nonneg (u v : ℕ) : 0 ≤ fPot u v := by
  dsimp [fPot]
  rcases Nat.lt_or_ge (u + v) 4 with hlt | hge
  · have hu : u < 4 := by omega
    have hv : v < 4 := by omega
    interval_cases u <;> interval_cases v <;> omega
  · have h1 : (3 * ((u : ℤ) + v) ^ 2 - 16 * ((u : ℤ) + v) + 20) ≥ 4 := by nlinarith
    have h2 : ((u : ℤ) - v) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith

lemma fPot_gt_of_B4 {u v : ℕ} (hmod : (u + 2 * v) % 3 = 0) (huv : 5 ≤ u + v) :
    (5 : ℤ) < fPot u v := by
  dsimp [fPot]
  rcases eq_or_lt_of_le huv with h5 | h6
  · have h5' : u + v = 5 := h5.symm
    have hcases : (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · have h1 : 3 * ((u : ℤ) + v) ^ 2 - 16 * ((u : ℤ) + v) + 20 ≥ 32 := by nlinarith
    have h2 : ((u : ℤ) - v) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith

lemma fPot_gt_of_add {u v n : ℕ} (h : n + 5 ≤ u + v) : (n : ℤ) < fPot u v := by
  dsimp [fPot]
  have h1 : 3 * ((u : ℤ) + v) ^ 2 - 16 * ((u : ℤ) + v) + 20 ≥
      3 * ((n : ℤ) + 5) ^ 2 - 16 * ((n : ℤ) + 5) + 20 := by nlinarith
  have h2 : ((u : ℤ) - v) ^ 2 ≥ 0 := sq_nonneg _
  nlinarith

def rankPot (u v : ℕ) : ℕ := (2 * u + v) ^ 2 + Int.natAbs ((u : ℤ) - v)

lemma rankPot_lt_of_2uv_gt {u v u' v' : ℕ} (hmod : (u + 2 * v) % 3 = 0)
    (hmod' : (u' + 2 * v') % 3 = 0) (hne : (u, v) ≠ (0, 0))
    (hlt : 2 * u + v < 2 * u' + v') : rankPot u v < rankPot u' v' := by
  dsimp [rankPot]
  simp only [ne_eq, Prod.mk.injEq, not_and] at hne
  have hm : (2 * u + v) % 3 = 0 := by omega
  have hm' : (2 * u' + v') % 3 = 0 := by omega
  have h3 : 2 * u' + v' ≥ 2 * u + v + 3 := by omega
  have hpos : 2 * u + v ≥ 3 := by omega
  have habs : Int.natAbs ((u : ℤ) - v) ≤ 2 * u + v := by omega
  have hsq : (2 * u + v + 3) ^ 2 ≤ (2 * u' + v') ^ 2 := Nat.pow_le_pow_left h3 2
  have hexp : (2 * u + v) ^ 2 + Int.natAbs ((u : ℤ) - v) < (2 * u + v + 3) ^ 2 := by
    zify at *; nlinarith
  omega

structure WordAff where
  du : ℤ
  dv : ℤ
  uReq : ℕ
  vReq : ℕ
  wu : ℕ
  wv : ℕ
  wc : ℤ
  deriving DecidableEq

def stepAff (s : Fin 3) (a : WordAff) : WordAff :=
  match s with
  | 0 => { a with du := a.du + 1, wu := a.wu + 2, wv := a.wv + 1, wc := a.wc + 2 * a.du + a.dv }
  | 1 => { a with du := a.du - 1, dv := a.dv + 1, uReq := max a.uReq (Int.toNat (1 - a.du)),
                  wv := a.wv + 1, wc := a.wc + a.dv }
  | 2 => { a with dv := a.dv - 1, vReq := max a.vReq (Int.toNat (1 - a.dv)) }

def wordAff (w : Word3) : WordAff :=
  stepAff w.2.2 (stepAff w.2.1 (stepAff w.1 ⟨0, 0, 0, 0, 0, 0, 0⟩))

private lemma execStep1_stepAff_iff (s : Fin 3) (a : WordAff) (u v u1 v1 u2 v2 d : ℕ)
    (hu1 : (u1 : ℤ) = u + a.du) (hv1 : (v1 : ℤ) = v + a.dv) :
    execStep1 s u1 v1 = some (u2, v2, d) ↔
      (s.val = 1 → Int.toNat (1 - a.du) ≤ u) ∧
      (s.val = 2 → Int.toNat (1 - a.dv) ≤ v) ∧
      (u2 : ℤ) = u + (stepAff s a).du ∧ (v2 : ℤ) = v + (stepAff s a).dv ∧
      (d : ℤ) = ((stepAff s a).wu : ℤ) * u + (stepAff s a).wv * v + (stepAff s a).wc -
        ((a.wu : ℤ) * u + a.wv * v + a.wc) := by
  fin_cases s <;> dsimp only [execStep1, stepAff]
  · have hd_eq : ((a.wu + 2 : ℕ) : ℤ) * u + ((a.wv + 1 : ℕ) : ℤ) * v + (a.wc + 2 * a.du + a.dv) -
        ((a.wu : ℤ) * u + a.wv * v + a.wc) = 2 * u + v + 2 * a.du + a.dv := by
      push_cast; ring
    simp only [Option.some.injEq, Prod.mk.injEq, zero_ne_one, OfNat.zero_ne_ofNat,
      IsEmpty.forall_iff, true_and]
    rw [hd_eq]; omega
  · have hd_eq : (a.wu : ℤ) * u + ((a.wv + 1 : ℕ) : ℤ) * v + (a.wc + a.dv) -
        ((a.wu : ℤ) * u + a.wv * v + a.wc) = v + a.dv := by
      push_cast; ring
    have h12 : (1 : ℕ) ≠ 2 := by decide
    split_ifs with hu
    · simp only [Option.some.injEq, Prod.mk.injEq, forall_true_left,
        h12, IsEmpty.forall_iff, true_and]
      rw [hd_eq]; omega
    · simp only [false_iff, not_and, forall_true_left]
      intro hle; exfalso; omega
  · have hd_eq : (a.wu : ℤ) * u + a.wv * v + a.wc - ((a.wu : ℤ) * u + a.wv * v + a.wc) = 0 := by
      ring
    have h21 : (2 : ℕ) ≠ 1 := by decide
    split_ifs with hv
    · simp only [Option.some.injEq, Prod.mk.injEq,
        h21, IsEmpty.forall_iff, true_and, forall_true_left]
      rw [hd_eq]; omega
    · simp only [false_iff, not_and,
        h21, IsEmpty.forall_iff, true_and, forall_true_left]
      intro hle; exfalso; omega

private lemma stepAff_req_iff (s : Fin 3) (a : WordAff) (u v : ℕ) :
    ((stepAff s a).uReq ≤ u ∧ (stepAff s a).vReq ≤ v) ↔
      (a.uReq ≤ u ∧ a.vReq ≤ v) ∧
      (s.val = 1 → Int.toNat (1 - a.du) ≤ u) ∧
      (s.val = 2 → Int.toNat (1 - a.dv) ≤ v) := by
  fin_cases s <;> simp [stepAff] <;> omega

lemma execWord3_iff_wordAff (w : Word3) (u v u' v' wt : ℕ) :
    execWord3 w u v = some (u', v', wt) ↔
      let a := wordAff w
      a.uReq ≤ u ∧ a.vReq ≤ v ∧ (u' : ℤ) = u + a.du ∧ (v' : ℤ) = v + a.dv ∧
        (wt : ℤ) = a.wu * u + a.wv * v + a.wc := by
  rcases w with ⟨s1, s2, s3⟩
  let a0 : WordAff := ⟨0, 0, 0, 0, 0, 0, 0⟩
  let a1 := stepAff s1 a0
  let a2 := stepAff s2 a1
  let a3 := stepAff s3 a2
  have ha0u : (u : ℤ) = u + a0.du := by ring
  have ha0v : (v : ℤ) = v + a0.dv := by ring
  have hreq0 : a0.uReq ≤ u ∧ a0.vReq ≤ v := ⟨Nat.zero_le _, Nat.zero_le _⟩
  constructor
  · intro h
    simp only [execWord3] at h
    cases h1 : execStep1 s1 u v with
    | none => simp [h1] at h
    | some st1 =>
      rcases st1 with ⟨u1, v1, d1⟩
      simp only [h1] at h
      cases h2 : execStep1 s2 u1 v1 with
      | none => simp [h2] at h
      | some st2 =>
        rcases st2 with ⟨u2, v2, d2⟩
        simp only [h2] at h
        cases h3 : execStep1 s3 u2 v2 with
        | none => simp [h3] at h
        | some st3 =>
          rcases st3 with ⟨u3, v3, d3⟩
          simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          have e1 := (execStep1_stepAff_iff s1 a0 u v u v u1 v1 d1 ha0u ha0v).mp h1
          have e2 := (execStep1_stepAff_iff s2 a1 u v u1 v1 u2 v2 d2 e1.2.2.1 e1.2.2.2.1).mp h2
          have e3 := (execStep1_stepAff_iff s3 a2 u v u2 v2 u3 v3 d3 e2.2.2.1 e2.2.2.2.1).mp h3
          have r1 := (stepAff_req_iff s1 a0 u v).mpr ⟨hreq0, e1.1, e1.2.1⟩
          have r2 := (stepAff_req_iff s2 a1 u v).mpr ⟨r1, e2.1, e2.2.1⟩
          have r3 := (stepAff_req_iff s3 a2 u v).mpr ⟨r2, e3.1, e3.2.1⟩
          change a3.uReq ≤ u ∧ a3.vReq ≤ v ∧ (u3 : ℤ) = u + a3.du ∧ (v3 : ℤ) = v + a3.dv ∧
            ((d1 + d2 + d3 : ℕ) : ℤ) = a3.wu * u + a3.wv * v + a3.wc
          refine ⟨r3.1, r3.2, e3.2.2.1, e3.2.2.2.1, ?_⟩
          have hd1 := e1.2.2.2.2
          have hd2 := e2.2.2.2.2
          have hd3 := e3.2.2.2.2
          have h0w : (a0.wu : ℤ) * u + a0.wv * v + a0.wc = 0 := by simp [a0]
          push_cast; linarith
  · rintro ⟨huR, hvR, hu', hv', hwt⟩
    change a3.uReq ≤ u at huR
    change a3.vReq ≤ v at hvR
    change (u' : ℤ) = u + a3.du at hu'
    change (v' : ℤ) = v + a3.dv at hv'
    change (wt : ℤ) = a3.wu * u + a3.wv * v + a3.wc at hwt
    have r3 := (stepAff_req_iff s3 a2 u v).mp ⟨huR, hvR⟩
    have r2 := (stepAff_req_iff s2 a1 u v).mp r3.1
    have r1 := (stepAff_req_iff s1 a0 u v).mp r2.1
    have hex1 : ∃ u1 v1 d1, execStep1 s1 u v = some (u1, v1, d1) := by
      fin_cases s1
      · exact ⟨_, _, _, rfl⟩
      · have h : 1 ≤ u := by have := r1.2.1; simp at this; omega
        simp [execStep1, h]
      · have h : 1 ≤ v := by have := r1.2.2; simp at this; omega
        simp [execStep1, h]
    rcases hex1 with ⟨u1, v1, d1, h1⟩
    have e1 := (execStep1_stepAff_iff s1 a0 u v u v u1 v1 d1 ha0u ha0v).mp h1
    have hex2 : ∃ u2 v2 d2, execStep1 s2 u1 v1 = some (u2, v2, d2) := by
      fin_cases s2
      · exact ⟨_, _, _, rfl⟩
      · have h : 1 ≤ u1 := by
          have hreq := r2.2.1 (by decide)
          have h1z : 1 - a1.du ≤ (u : ℤ) := le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hreq)
          have hu1z : (u1 : ℤ) = u + a1.du := e1.2.2.1
          omega
        simp [execStep1, h]
      · have h : 1 ≤ v1 := by
          have hreq := r2.2.2 (by decide)
          have h1z : 1 - a1.dv ≤ (v : ℤ) := le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hreq)
          have hv1z : (v1 : ℤ) = v + a1.dv := e1.2.2.2.1
          omega
        simp [execStep1, h]
    rcases hex2 with ⟨u2, v2, d2, h2⟩
    have e2 := (execStep1_stepAff_iff s2 a1 u v u1 v1 u2 v2 d2 e1.2.2.1 e1.2.2.2.1).mp h2
    have hex3 : ∃ u3 v3 d3, execStep1 s3 u2 v2 = some (u3, v3, d3) := by
      fin_cases s3
      · exact ⟨_, _, _, rfl⟩
      · have h : 1 ≤ u2 := by
          have hreq := r3.2.1 (by decide)
          have h1z : 1 - a2.du ≤ (u : ℤ) := le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hreq)
          have hu2z : (u2 : ℤ) = u + a2.du := e2.2.2.1
          omega
        simp [execStep1, h]
      · have h : 1 ≤ v2 := by
          have hreq := r3.2.2 (by decide)
          have h1z : 1 - a2.dv ≤ (v : ℤ) := le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hreq)
          have hv2z : (v2 : ℤ) = v + a2.dv := e2.2.2.2.1
          omega
        simp [execStep1, h]
    rcases hex3 with ⟨u3, v3, d3, h3⟩
    have e3 := (execStep1_stepAff_iff s3 a2 u v u2 v2 u3 v3 d3 e2.2.2.1 e2.2.2.2.1).mp h3
    simp only [execWord3, h1, h2, h3, Option.some.injEq, Prod.mk.injEq]
    have h0w : (a0.wu : ℤ) * u + a0.wv * v + a0.wc = 0 := by simp [a0]
    have hu3z : (u3 : ℤ) = u' := by linarith [e3.2.2.1, hu']
    have hv3z : (v3 : ℤ) = v' := by linarith [e3.2.2.2.1, hv']
    have hu3 : u3 = u' := Int.ofNat.inj hu3z
    have hv3 : v3 = v' := Int.ofNat.inj hv3z
    have hdwz : ((d1 + d2 + d3 : ℕ) : ℤ) = wt := by
      have hd1 := e1.2.2.2.2
      have hd2 := e2.2.2.2.2
      have hd3 := e3.2.2.2.2
      push_cast; linarith
    have hdw : d1 + d2 + d3 = wt := Int.ofNat.inj hdwz
    exact ⟨hu3, hv3, hdw⟩

def slackD (a : WordAff) (u v : ℕ) : ℤ :=
  (a.wu : ℤ) * u + a.wv * v + a.wc - 3 -
    ((2 * a.du + a.dv) * u + (a.du + 2 * a.dv) * v + (a.du ^ 2 + a.du * a.dv + a.dv ^ 2 - 2 * a.du - 3 * a.dv))

def slackG (a : WordAff) (u v : ℕ) : ℤ :=
  (a.wu : ℤ) * u + a.wv * v + a.wc - 3 - (2 * a.du + a.dv)

lemma dIn_diff_eq (u v : ℕ) (du dv : ℤ) (u' v' : ℕ) (hu : (u' : ℤ) = u + du) (hv : (v' : ℤ) = v + dv) :
    (dIn u' v' : ℤ) - dIn u v =
      (2 * du + dv) * u + (du + 2 * dv) * v + (du ^ 2 + du * dv + dv ^ 2 - 2 * du - 3 * dv) := by
  rw [dIn_coe, dIn_coe]; dsimp [dInInt]; rw [hu, hv]; ring

lemma gPot_diff_eq (u v : ℕ) (du dv : ℤ) (u' v' : ℕ) (hu : (u' : ℤ) = u + du) (hv : (v' : ℤ) = v + dv) :
    gPot u' v' - gPot u v = 2 * du + dv := by
  dsimp [gPot]; rw [hu, hv]; ring

def smallWordCond (a : WordAff) (u v : ℕ) : Bool :=
  let u'z : ℤ := (u : ℤ) + a.du
  let v'z : ℤ := (v : ℤ) + a.dv
  let isCorner := (u == 1 && v == 1 || u == 0 && v == 3) &&
    (u'z == 1 && v'z == 1 || u'z == 3 && v'z == 0)
  (u + 2 * v) % 3 == 0 && !(u == 0 && v == 0) && !isCorner &&
    a.uReq ≤ u && a.vReq ≤ v && !(u'z == 0 && v'z == 0)

def checkAllSmallWords : Bool :=
  (List.finRange 3).all fun s1 =>
  (List.finRange 3).all fun s2 =>
  (List.finRange 3).all fun s3 =>
  let a := wordAff (s1, s2, s3)
  (List.range 8).all fun u =>
  (List.range 8).all fun v =>
  if smallWordCond a u v then
    let sd := slackD a u v
    let sg := slackG a u v
    let u' := Int.toNat ((u : ℤ) + a.du)
    let v' := Int.toNat ((v : ℤ) + a.dv)
    (0 ≤ sd) && (0 ≤ sg) && ((0 < sd) || (rankPot u v < rankPot u' v'))
  else true

def checkAllLargeWords : Bool :=
  (List.finRange 3).all fun s1 =>
  (List.finRange 3).all fun s2 =>
  (List.finRange 3).all fun s3 =>
  let w : Word3 := (s1, s2, s3)
  let a := wordAff w
  let suD : ℤ := (a.wu : ℤ) - (2 * a.du + a.dv)
  let svD : ℤ := (a.wv : ℤ) - (a.du + 2 * a.dv)
  (0 ≤ suD) && (0 ≤ svD) &&
  (0 ≤ slackD a 8 a.vReq) && (0 ≤ slackG a 8 a.vReq) &&
  ((0 < slackD a 8 a.vReq) || (1 ≤ 2 * a.du + a.dv)) &&
  (0 ≤ slackD a a.uReq 8) && (0 ≤ slackG a a.uReq 8) &&
  ((0 < slackD a a.uReq 8) || (1 ≤ 2 * a.du + a.dv) ||
    (a.uReq == 1 && a.du == -1 && a.dv == 2 && a.wu == 2 && a.wv == 3 && a.wc == 0))

lemma checkAllSmallWords_true : checkAllSmallWords = true := by decide
lemma checkAllLargeWords_true : checkAllLargeWords = true := by decide

lemma wordAff_bounds_outside_corner (w : Word3) (u v u' v' wt : ℕ)
    (hmod : (u + 2 * v) % 3 = 0) (hne0 : (u, v) ≠ (0, 0))
    (hnc : ¬ ((u, v) = (1, 1) ∨ (u, v) = (0, 3)) ∨ ¬ ((u', v') = (1, 1) ∨ (u', v') = (3, 0)))
    (hneDst : (u', v') ≠ (0, 0))
    (hw : execWord3 w u v = some (u', v', wt)) :
    (3 + dIn u' v' - dIn u v ≤ (wt : ℤ)) ∧
    (3 + gPot u' v' - gPot u v ≤ (wt : ℤ)) ∧
    ((wt : ℤ) = 3 + dIn u' v' - dIn u v → rankPot u v < rankPot u' v') := by
  rcases w with ⟨s1, s2, s3⟩
  rw [execWord3_iff_wordAff] at hw
  rcases hw with ⟨huR, hvR, hu', hv', hwt⟩
  set a := wordAff (s1, s2, s3)
  have hd : (dIn u' v' : ℤ) - dIn u v =
      (2 * a.du + a.dv) * u + (a.du + 2 * a.dv) * v + (a.du ^ 2 + a.du * a.dv + a.dv ^ 2 - 2 * a.du - 3 * a.dv) :=
    dIn_diff_eq u v a.du a.dv u' v' hu' hv'
  have hg : gPot u' v' - gPot u v = 2 * a.du + a.dv :=
    gPot_diff_eq u v a.du a.dv u' v' hu' hv'
  have hgoalD : (wt : ℤ) - 3 - ((dIn u' v' : ℤ) - dIn u v) = slackD a u v := by
    rw [hwt, hd]; rfl
  have hgoalG : (wt : ℤ) - 3 - (gPot u' v' - gPot u v) = slackG a u v := by
    rw [hwt, hg]; rfl
  suffices h : 0 ≤ slackD a u v ∧ 0 ≤ slackG a u v ∧ (slackD a u v = 0 → rankPot u v < rankPot u' v') by
    refine ⟨by omega, by omega, fun h0 => h.2.2 (by omega)⟩
  by_cases hsm : u < 8 ∧ v < 8
  · have hb := checkAllSmallWords_true
    simp only [checkAllSmallWords, List.all_eq_true] at hb
    have h1 := hb s1 (by simp) s2 (by simp) s3 (by simp) u (by simp [hsm.1]) v (by simp [hsm.2])
    have ha_eq : wordAff (s1, s2, s3) = a := rfl
    rw [ha_eq] at h1
    have hb1 : ((u + 2 * v) % 3 == 0) = true := beq_iff_eq.mpr hmod
    have hb2 : (!(u == 0 && v == 0)) = true := by
      cases hc : (u == 0 && v == 0)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hne0 (Prod.ext hc.1 hc.2)
    have hb3 : (!(((u == 1 && v == 1 || u == 0 && v == 3) &&
        ((u : ℤ) + a.du == 1 && (v : ℤ) + a.dv == 1 ||
         (u : ℤ) + a.du == 3 && (v : ℤ) + a.dv == 0)))) = true := by
      cases hc : (((u == 1 && v == 1 || u == 0 && v == 3) &&
          ((u : ℤ) + a.du == 1 && (v : ℤ) + a.dv == 1 ||
           (u : ℤ) + a.du == 3 && (v : ℤ) + a.dv == 0)))
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨hc1, hc2⟩
        rcases hnc with hnc1 | hnc2
        · apply hnc1
          rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> rfl
        · apply hnc2
          rcases hc2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · left; ext <;> omega
          · right; ext <;> omega
    have hb4 : decide (a.uReq ≤ u) = true := decide_eq_true huR
    have hb5 : decide (a.vReq ≤ v) = true := decide_eq_true hvR
    have hb6 : (!((u : ℤ) + a.du == 0 && (v : ℤ) + a.dv == 0)) = true := by
      cases hc : ((u : ℤ) + a.du == 0 && (v : ℤ) + a.dv == 0)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hneDst (by ext <;> omega)
    have hcond : smallWordCond a u v = true := by
      simp only [smallWordCond, hb1, hb2, hb3, hb4, hb5, hb6, Bool.and_true]
    rw [if_pos hcond] at h1
    have hu'eq : Int.toNat ((u : ℤ) + a.du) = u' := by omega
    have hv'eq : Int.toNat ((v : ℤ) + a.dv) = v' := by omega
    simp only [hu'eq, hv'eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1.1, h1.1.2, fun h0 => ?_⟩
    rcases h1.2 with hpos | hr
    · omega
    · exact hr
  · have hb := checkAllLargeWords_true
    simp only [checkAllLargeWords, List.all_eq_true] at hb
    have h1 := hb s1 (by simp) s2 (by simp) s3 (by simp)
    have ha_eq : wordAff (s1, s2, s3) = a := rfl
    rw [ha_eq] at h1
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with ⟨⟨⟨⟨⟨⟨⟨hsu, hsv⟩, h8d⟩, h8g⟩, h8r⟩, hu8d⟩, hu8g⟩, hu8r⟩
    have hD_mono : ∀ u1 v1 u2 v2 : ℕ, u1 ≤ u2 → v1 ≤ v2 → slackD a u1 v1 ≤ slackD a u2 v2 := by
      intro u1 v1 u2 v2 hle1 hle2
      dsimp [slackD] at *
      have hu_nn : ((u2 : ℤ) - u1) * ((a.wu : ℤ) - (2 * a.du + a.dv)) ≥ 0 := mul_nonneg (by omega) hsu
      have hv_nn : ((v2 : ℤ) - v1) * ((a.wv : ℤ) - (a.du + 2 * a.dv)) ≥ 0 := mul_nonneg (by omega) hsv
      linarith
    have hG_mono : ∀ u1 v1 u2 v2 : ℕ, u1 ≤ u2 → v1 ≤ v2 → slackG a u1 v1 ≤ slackG a u2 v2 := by
      intro u1 v1 u2 v2 hle1 hle2
      dsimp [slackG]
      have hgu : ((u2 : ℤ) - u1) * (a.wu : ℤ) ≥ 0 := mul_nonneg (by omega) (Int.natCast_nonneg _)
      have hgv : ((v2 : ℤ) - v1) * (a.wv : ℤ) ≥ 0 := mul_nonneg (by omega) (Int.natCast_nonneg _)
      linarith
    have hmod' : (u' + 2 * v') % 3 = 0 := by
      have : (u' : ℤ) + 2 * v' = (u + 2 * v) + (a.du + 2 * a.dv) := by omega
      have ha_mod : (a.du + 2 * a.dv) % 3 = 0 := by
        fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;> decide
      omega
    rcases not_and_or.mp hsm with hu8 | hv8
    · have hu_ge : 8 ≤ u := by omega
      have hsd : 0 ≤ slackD a u v := le_trans h8d (hD_mono 8 a.vReq u v hu_ge hvR)
      have hsg : 0 ≤ slackG a u v := le_trans h8g (hG_mono 8 a.vReq u v hu_ge hvR)
      refine ⟨hsd, hsg, fun h0 => ?_⟩
      apply rankPot_lt_of_2uv_gt hmod hmod' hne0
      have : 1 ≤ 2 * a.du + a.dv := by
        rcases h8r with hpos | hduv
        · have := hD_mono 8 a.vReq u v hu_ge hvR; omega
        · exact hduv
      omega
    · have hv_ge : 8 ≤ v := by omega
      have hsd : 0 ≤ slackD a u v := le_trans hu8d (hD_mono a.uReq 8 u v huR hv_ge)
      have hsg : 0 ≤ slackG a u v := le_trans hu8g (hG_mono a.uReq 8 u v huR hv_ge)
      refine ⟨hsd, hsg, fun h0 => ?_⟩
      rcases hu8r with (hpos | hduv) | ⟨⟨⟨⟨⟨huR1, hdu1⟩, hdv2⟩, hwu2⟩, hwv3⟩, hwc0⟩
      · exfalso
        have := hD_mono a.uReq 8 u v huR hv_ge; omega
      · apply rankPot_lt_of_2uv_gt hmod hmod' hne0
        omega
      · have hu1 : u = 1 := by
          have : slackD a u v ≥ 2 * ((u : ℤ) - 1) := by
            dsimp [slackD]; rw [hdu1, hdv2, hwu2, hwv3, hwc0]; ring_nf; omega
          omega
        subst hu1
        have hu'0 : u' = 0 := by omega
        have hv'2 : v' = v + 2 := by omega
        rw [hu'0, hv'2]
        dsimp [rankPot]
        have h2eq : 2 * 0 + (v + 2) = 2 * 1 + v := by omega
        rw [h2eq]
        have h1 : Int.natAbs ((1 : ℤ) - v) = v - 1 := by omega
        have h2 : Int.natAbs ((0 : ℤ) - ((v : ℤ) + 2)) = v + 2 := by omega
        rw [h1, h2]
        have hsq : (2 + v) ^ 2 = (2 * 1 + v) ^ 2 := by ring
        omega

lemma c_vec_coeff_eq_zero_of_lt (M : ℕ) (p : S_B M) (k : ℕ)
    (hk : (k : ℤ) < 1 + dIn p.1.1 p.1.2) : (c_vec M p).coeff k = 0 := by
  simp only [c_vec, T3_coeff_eq, wordCoeffPoly]
  apply Finset.sum_eq_zero
  intro w _
  cases hw : execWord3 w 0 0 with
  | none => simp
  | some st =>
    rcases st with ⟨u', v', wt⟩
    dsimp only
    split_ifs with hp
    · exfalso
      have hd : (u', v') = (1, 1) ∧ (wt = 1 ∨ wt = 2) ∨ (u', v') = (3, 0) ∧ wt = 6 := by
        rcases w with ⟨s1, s2, s3⟩
        fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;>
          simp [execWord3, execStep1] at hw <;>
          (try (rcases hw with ⟨rfl, rfl, rfl⟩; simp at *; try exact absurd hp.1.symm p.2.2.2))
      rcases hd with ⟨h11, hwt⟩ | ⟨h30, rfl⟩
      · have hp1 : p.1 = (1, 1) := hp.1.symm.trans h11
        have hd0 : dIn p.1.1 p.1.2 = 0 := by rw [hp1]; decide
        rcases hwt with rfl | rfl <;> omega
      · have hp1 : p.1 = (3, 0) := hp.1.symm.trans h30
        have hd5 : dIn p.1.1 p.1.2 = 5 := by rw [hp1]; decide
        omega
    · rfl

lemma r_vec_coeff_eq_zero_of_lt (M : ℕ) (q : S_B M) (k : ℕ)
    (hk : (k : ℤ) < - gPot q.1.1 q.1.2) : (r_vec M q).coeff k = 0 := by
  have hge : 0 ≤ gPot q.1.1 q.1.2 := gPot_nonneg q.2.1 q.2.2.2
  omega

def checkCornerQcr : Bool :=
  [(1, 1), (0, 3)].all fun q =>
  [(1, 1), (3, 0)].all fun p =>
  (List.range 10).all fun k =>
    let qcr := wordCoeffPoly p q k -
      ∑ m ∈ Finset.range 7, if m ≤ k then wordCoeffPoly p (0, 0) m * wordCoeffPoly (0, 0) q (k - m) else 0
    let needD := 3 + (dIn p.1 p.2 : ℤ) - dIn q.1 q.2
    let needG := 3 + gPot p.1 p.2 - gPot q.1 q.2
    (if (k : ℤ) < needD then qcr == 0 else true) &&
    (if (k : ℤ) < needG then qcr == 0 else true) &&
    (if (k : ℤ) == needD then
      if p == (1, 1) && q == (1, 1) then qcr == 1
      else (qcr == 0) || (rankPot q.1 q.2 < rankPot p.1 p.2)
    else true)

lemma checkCornerQcr_true : checkCornerQcr = true := by decide

lemma c_vec_eq_zero_unless (M : ℕ) (p : S_B M) (hp11 : p.1 ≠ (1, 1)) (hp30 : p.1 ≠ (3, 0)) :
    c_vec M p = 0 := by
  simp only [c_vec, T3]
  apply Finset.sum_eq_zero
  intro w _
  cases hw : execWord3 w 0 0 with
  | none => simp
  | some st =>
    rcases st with ⟨u', v', wt⟩
    dsimp only
    split_ifs with hp
    · exfalso
      have hcases : (u', v') = (1, 1) ∨ (u', v') = (3, 0) ∨ (u', v') = (0, 0) := by
        rcases w with ⟨s1, s2, s3⟩
        fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;>
          simp [execWord3, execStep1] at hw <;>
          (try (rcases hw with ⟨rfl, rfl, rfl⟩; simp))
      rcases hcases with h | h | h
      · exact hp11 (hp.symm.trans h)
      · exact hp30 (hp.symm.trans h)
      · exact p.2.2.2 (hp.symm.trans h)
    · simp

lemma r_vec_eq_zero_unless (M : ℕ) (q : S_B M) (hq11 : q.1 ≠ (1, 1)) (hq03 : q.1 ≠ (0, 3)) :
    r_vec M q = 0 := by
  simp only [r_vec, T3]
  apply Finset.sum_eq_zero
  intro w _
  cases hw : execWord3 w q.1.1 q.1.2 with
  | none => simp
  | some st =>
    rcases st with ⟨u', v', wt⟩
    dsimp only
    split_ifs with hp
    · exfalso
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hbd : q.1.1 + q.1.2 ≤ 3 := by
        have hw' := (execWord3_iff_backWord3 w (0, 0) q.1 wt).mp hw
        exact backWord3_uv_bound w 0 0 q.1.1 q.1.2 wt hw'
      have hqcases : q.1 = (1, 1) ∨ q.1 = (0, 3) ∨ q.1 = (0, 0) := by
        have hm := q.2.1
        have hlist : q.1 = (0, 0) ∨ q.1 = (1, 1) ∨ q.1 = (3, 0) ∨ q.1 = (0, 3) := by
          rcases q with ⟨⟨qu, qv⟩, hmod, _, _⟩
          have hbd' : qu + qv ≤ 3 := hbd
          clear hbd
          have hmod' : (qu + 2 * qv) % 3 = 0 := hmod
          change (qu, qv) = (0, 0) ∨ (qu, qv) = (1, 1) ∨ (qu, qv) = (3, 0) ∨ (qu, qv) = (0, 3)
          rcases (show qu = 0 ∨ qu = 1 ∨ qu = 2 ∨ qu = 3 by omega) with rfl | rfl | rfl | rfl <;>
            rcases (show qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 by omega) with rfl | rfl | rfl | rfl <;>
            (simp only [Prod.mk.injEq]; first | decide | (exfalso; simp at hbd' hmod'))
        rcases hlist with h00 | h11 | h30 | h03
        · exact Or.inr (Or.inr h00)
        · exact Or.inl h11
        · exfalso
          rw [h30] at hw
          rcases w with ⟨s1, s2, s3⟩
          fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;> simp [execWord3, execStep1] at hw
        · exact Or.inr (Or.inl h03)
      rcases hqcases with h | h | h
      · exact hq11 h
      · exact hq03 h
      · exact q.2.2.2 h
    · simp

private lemma execWord3_00_wt_le_6 (w : Word3) (u' v' wt : ℕ)
    (hw : execWord3 w 0 0 = some (u', v', wt)) : wt ≤ 6 := by
  rcases w with ⟨s1, s2, s3⟩
  fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;>
    simp [execWord3, execStep1] at hw <;>
    (try (rcases hw with ⟨h1, h2, h3⟩; omega))

lemma Qcr_mat_bounds (M : ℕ) (p q : S_B M) :
    (∀ k : ℕ, (k : ℤ) < 3 + dIn p.1.1 p.1.2 - dIn q.1.1 q.1.2 → (Qcr_mat M p q).coeff k = 0) ∧
    (∀ k : ℕ, (k : ℤ) < 3 + gPot p.1.1 p.1.2 - gPot q.1.1 q.1.2 → (Qcr_mat M p q).coeff k = 0) ∧
    (∀ k : ℕ, (k : ℤ) = 3 + dIn p.1.1 p.1.2 - dIn q.1.1 q.1.2 →
      (p.1 = (1, 1) ∧ q.1 = (1, 1) → (Qcr_mat M p q).coeff k = 1) ∧
      (¬ (p.1 = (1, 1) ∧ q.1 = (1, 1)) → (Qcr_mat M p q).coeff k ≠ 0 → rankPot q.1.1 q.1.2 < rankPot p.1.1 p.1.2)) := by
  by_cases hcorner : (q.1 = (1, 1) ∨ q.1 = (0, 3)) ∧ (p.1 = (1, 1) ∨ p.1 = (3, 0))
  · have hqcr_coeff : ∀ k, (Qcr_mat M p q).coeff k = wordCoeffPoly p.1 q.1 k -
        ∑ m ∈ Finset.range 7, if m ≤ k then wordCoeffPoly p.1 (0, 0) m * wordCoeffPoly (0, 0) q.1 (k - m) else 0 := by
      intro k
      simp only [Qcr_mat, Matrix.sub_apply, Polynomial.coeff_sub, Q_mat, T3_coeff_eq,
        Matrix.vecMulVec_apply, c_vec, r_vec, Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_image]
      rw [Finset.sum_image]
      · congr 1
        rw [← Finset.sum_filter]
        have hsub1 : Finset.filter (fun x => x ≤ k) (Finset.range 7) ⊆ Finset.range (k + 1) := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
        have hs_sub : (∑ m ∈ Finset.filter (fun x => x ≤ k) (Finset.range 7),
              wordCoeffPoly p.1 (0, 0) m * wordCoeffPoly (0, 0) q.1 (k - m)) =
            ∑ m ∈ Finset.range (k + 1),
              wordCoeffPoly p.1 (0, 0) m * wordCoeffPoly (0, 0) q.1 (k - m) := by
          apply Finset.sum_subset hsub1
          intro m hm hnot
          simp only [Finset.mem_range, Finset.mem_filter, not_and] at hm hnot
          have hm7 : m ≥ 7 := by
            by_contra hlt; exact absurd (by omega) (hnot (by omega))
          have hcz : wordCoeffPoly p.1 (0, 0) m = 0 := by
            simp only [wordCoeffPoly]
            apply Finset.sum_eq_zero; intro w _
            cases hw : execWord3 w 0 0 with
            | none => rfl
            | some st =>
              rcases st with ⟨u', v', wt⟩
              dsimp only
              split_ifs with h1
              · exfalso
                have : wt ≤ 6 := execWord3_00_wt_le_6 w u' v' wt hw
                omega
              · rfl
          simp [hcz]
        rw [← hs_sub]
      · intro x _ y _ h; exact (Prod.mk.inj h).1
    have hneed_lt : (3 + (dIn p.1.1 p.1.2 : ℤ) - dIn q.1.1 q.1.2 < 10) ∧
        (3 + gPot p.1.1 p.1.2 - gPot q.1.1 q.1.2 < 10) := by
      rcases hcorner with ⟨hq | hq, hp | hp⟩ <;> rw [hq, hp] <;> decide
    have hchk := checkCornerQcr_true
    simp only [checkCornerQcr, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
    have hpMem : p.1 ∈ [(1, 1), (3, 0)] := by rcases hcorner.2 with h | h <;> simp [h]
    have hqMem : q.1 ∈ [(1, 1), (0, 3)] := by rcases hcorner.1 with h | h <;> simp [h]
    have hcell := fun k (hk : k < 10) => hchk q.1 hqMem p.1 hpMem k (by simp [hk])
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · have hk10 : k < 10 := by omega
      rw [hqcr_coeff k]
      have h0 := (hcell k hk10).1.1
      rw [if_pos hk] at h0; exact beq_iff_eq.mp h0
    · have hk10 : k < 10 := by omega
      rw [hqcr_coeff k]
      have h0 := (hcell k hk10).1.2
      rw [if_pos hk] at h0; exact beq_iff_eq.mp h0
    · have hk10 : k < 10 := by omega
      have hres := (hcell k hk10).2
      rw [if_pos hk] at hres
      constructor
      · intro h11
        rw [hqcr_coeff k, h11.1, h11.2]
        simp only [h11.1, h11.2, and_self, ↓reduceIte, beq_iff_eq] at hres
        exact hres
      · intro hnot hnz
        rw [hqcr_coeff k] at hnz
        by_cases h11 : p.1 = (1, 1) ∧ q.1 = (1, 1)
        · exfalso; exact hnot h11
        · simp only [if_neg h11, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hres
          exact hres.resolve_left hnz
  · have hcr0 : Matrix.vecMulVec (c_vec M) (r_vec M) p q = 0 := by
      rw [Matrix.vecMulVec_apply]
      by_cases hp : p.1 = (1, 1) ∨ p.1 = (3, 0)
      · have hq : q.1 ≠ (1, 1) ∧ q.1 ≠ (0, 3) := by
          constructor <;> intro heq <;> apply hcorner <;> exact ⟨by tauto, hp⟩
        rw [r_vec_eq_zero_unless M q hq.1 hq.2, mul_zero]
      · push Not at hp
        rw [c_vec_eq_zero_unless M p hp.1 hp.2, zero_mul]
    have hqcr_eq : Qcr_mat M p q = T3 p.1 q.1 := by simp [Qcr_mat, Q_mat, hcr0]
    have hnc : ¬ ((q.1 = (1, 1) ∨ q.1 = (0, 3))) ∨ ¬ ((p.1 = (1, 1) ∨ p.1 = (3, 0))) :=
      not_and_or.mp hcorner
    have hnot11 : ¬ (p.1 = (1, 1) ∧ q.1 = (1, 1)) := by
      intro h11; apply hcorner; exact ⟨Or.inl h11.2, Or.inl h11.1⟩
    have hword : ∀ k : ℕ, (Qcr_mat M p q).coeff k ≠ 0 →
        (3 + dIn p.1.1 p.1.2 - dIn q.1.1 q.1.2 ≤ (k : ℤ)) ∧
        (3 + gPot p.1.1 p.1.2 - gPot q.1.1 q.1.2 ≤ (k : ℤ)) ∧
        ((k : ℤ) = 3 + dIn p.1.1 p.1.2 - dIn q.1.1 q.1.2 → rankPot q.1.1 q.1.2 < rankPot p.1.1 p.1.2) := by
      intro k hnz
      rw [hqcr_eq, T3_coeff_eq, wordCoeffPoly] at hnz
      have hex : ∃ w : Word3, (match execWord3 w q.1.1 q.1.2 with
          | some (u', v', wt) => if (u', v') = p.1 ∧ wt = k then (1 : ℤ) else 0
          | none => 0) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hnz
        exact Finset.sum_eq_zero (fun w _ => hall w)
      obtain ⟨w, hw⟩ := hex
      cases he : execWord3 w q.1.1 q.1.2 with
      | none => simp [he] at hw
      | some st =>
        rcases st with ⟨u', v', wt⟩
        simp only [he] at hw
        split_ifs at hw with hpwt
        · have hp' : (u', v') = p.1 := hpwt.1
          have hkwt : wt = k := hpwt.2
          rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
          subst hkwt
          exact wordAff_bounds_outside_corner w q.1.1 q.1.2 p.1.1 p.1.2 wt
            q.2.1 q.2.2.2 hnc p.2.2.2 he
        · exact absurd rfl hw
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · by_contra hnz; have := (hword k hnz).1; omega
    · by_contra hnz; have := (hword k hnz).2.1; omega
    · refine ⟨fun h11 => absurd h11 hnot11, fun _ hnz => (hword k hnz).2.2 hk⟩

noncomputable def c_tilde (B : ℕ) : S_B B → ℤ[X] := fun p =>
  shiftDownPoly (1 + dIn p.1.1 p.1.2) (c_vec B p)

noncomputable def r_tilde (B : ℕ) : S_B B → ℤ[X] := fun q =>
  Polynomial.X ^ dIn q.1.1 q.1.2 * r_vec B q

noncomputable def M_tilde (B : ℕ) : Matrix (S_B B) (S_B B) ℤ[X] := fun p q =>
  shiftDownPoly (3 + dIn p.1.1 p.1.2) (Polynomial.X ^ dIn q.1.1 q.1.2 * Qcr_mat B p q)

lemma c_tilde_spec (B : ℕ) (p : S_B B) :
    Polynomial.X ^ (1 + dIn p.1.1 p.1.2) * c_tilde B p = c_vec B p := by
  apply X_pow_mul_shiftDownPoly
  intro k hk
  exact c_vec_coeff_eq_zero_of_lt B p k (by omega)

lemma M_tilde_spec (B : ℕ) (p q : S_B B) :
    Polynomial.X ^ (3 + dIn p.1.1 p.1.2) * M_tilde B p q =
      Polynomial.X ^ dIn q.1.1 q.1.2 * Qcr_mat B p q := by
  apply X_pow_mul_shiftDownPoly
  intro k hk
  rw [mul_comm, Polynomial.coeff_mul_X_pow']
  split_ifs with hq
  · exact (Qcr_mat_bounds B p q).1 (k - dIn q.1.1 q.1.2) (by omega)
  · rfl

lemma M_tilde_pow_mul_c_tilde (B : ℕ) : ∀ t : ℕ, ∀ p : S_B B,
    Polynomial.X ^ (3 * t + 1 + dIn p.1.1 p.1.2) * ((M_tilde B ^ t) *ᵥ c_tilde B) p =
      ((Qcr_mat B ^ t) *ᵥ c_vec B) p
  | 0, p => by
    simp only [Nat.mul_zero, zero_add, pow_zero, Matrix.one_mulVec]
    exact c_tilde_spec B p
  | t + 1, p => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
    change Polynomial.X ^ (3 * (t + 1) + 1 + dIn p.1.1 p.1.2) *
        (∑ q : S_B B, M_tilde B p q * ((M_tilde B ^ t) *ᵥ c_tilde B) q) =
      ∑ q : S_B B, Qcr_mat B p q * ((Qcr_mat B ^ t) *ᵥ c_vec B) q
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    have hpow : Polynomial.X ^ (3 * (t + 1) + 1 + dIn p.1.1 p.1.2) * (M_tilde B p q * ((M_tilde B ^ t) *ᵥ c_tilde B) q) =
        (Polynomial.X ^ (3 + dIn p.1.1 p.1.2) * M_tilde B p q) *
          (Polynomial.X ^ (3 * t + 1) * ((M_tilde B ^ t) *ᵥ c_tilde B) q) := by
      have hexp : 3 * (t + 1) + 1 + dIn p.1.1 p.1.2 = (3 + dIn p.1.1 p.1.2) + (3 * t + 1) := by omega
      rw [hexp, pow_add]; ring
    rw [hpow, M_tilde_spec, ← M_tilde_pow_mul_c_tilde B t q]
    have hexp2 : 3 * t + 1 + dIn q.1.1 q.1.2 = dIn q.1.1 q.1.2 + (3 * t + 1) := by omega
    rw [hexp2, pow_add]; ring

lemma dotProduct_r_tilde_eq (B s : ℕ) (hs : 1 ≤ s) :
    Polynomial.X ^ (3 * s - 2) * dotProduct (r_tilde B) ((M_tilde B ^ (s - 1)) *ᵥ c_tilde B) =
      dotProduct (r_vec B) ((Qcr_mat B ^ (s - 1)) *ᵥ c_vec B) := by
  simp only [dotProduct, r_tilde, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← M_tilde_pow_mul_c_tilde B (s - 1) q]
  have hexp : 3 * (s - 1) + 1 + dIn q.1.1 q.1.2 = (3 * s - 2) + dIn q.1.1 q.1.2 := by omega
  rw [hexp, pow_add]; ring

lemma M_tilde_eval_zero (B : ℕ) (p q : S_B B) :
    (M_tilde B p q).coeff 0 =
      if 0 ≤ (3 + (dIn p.1.1 p.1.2 : ℤ) - dIn q.1.1 q.1.2) then
        (Qcr_mat B p q).coeff (Int.toNat (3 + dIn p.1.1 p.1.2 - dIn q.1.1 q.1.2))
      else 0 := by
  by_cases hnonneg : 0 ≤ (3 + (dIn p.1.1 p.1.2 : ℤ) - dIn q.1.1 q.1.2)
  · rw [if_pos hnonneg]
    simp only [M_tilde, shiftDownPoly_coeff, zero_add]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hnonneg]
    simp only [M_tilde, shiftDownPoly_coeff, zero_add]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_neg (by omega)]

lemma det_one_sub_M0 (B : ℕ) (hB : 2 ≤ B) :
    (1 - (Polynomial.X : ℤ[X]) • (M_tilde B).map (fun p => Polynomial.C (p.coeff 0))).det =
      1 - Polynomial.X := by
  let M0 : Matrix (S_B B) (S_B B) ℤ := fun p q => (M_tilde B p q).coeff 0
  let A : Matrix (S_B B) (S_B B) (ℤ[X]) := 1 - (Polynomial.X : ℤ[X]) • M0.map (Polynomial.C : ℤ →+* ℤ[X])
  change A.det = 1 - Polynomial.X
  let p11 : S_B B := ⟨(1, 1), by omega, hB, by decide⟩
  have hm0_11 : M0 p11 p11 = 1 := by
    dsimp [M0]
    rw [M_tilde_eval_zero, if_pos (by omega)]
    have hd : Int.toNat (3 + (dIn p11.1.1 p11.1.2 : ℤ) - dIn p11.1.1 p11.1.2) = 3 := by omega
    rw [hd]
    exact ((Qcr_mat_bounds B p11 p11).2.2 3 (by omega)).1 ⟨rfl, rfl⟩
  have hm0_rank : ∀ p q : S_B B, (p ≠ p11 ∨ q ≠ p11) → M0 p q ≠ 0 → rankPot q.1.1 q.1.2 < rankPot p.1.1 p.1.2 := by
    intro p q hpq hnz
    dsimp [M0] at hnz
    rw [M_tilde_eval_zero] at hnz
    by_cases hneg : 0 ≤ (3 + (dIn p.1.1 p.1.2 : ℤ) - dIn q.1.1 q.1.2)
    · rw [if_pos hneg] at hnz
      have heq : (Int.toNat (3 + (dIn p.1.1 p.1.2 : ℤ) - dIn q.1.1 q.1.2) : ℤ) =
          3 + dIn p.1.1 p.1.2 - dIn q.1.1 q.1.2 := Int.toNat_of_nonneg hneg
      have hnot : ¬ (p.1 = (1, 1) ∧ q.1 = (1, 1)) := by
        intro h11; rcases hpq with hp | hq
        · apply hp; exact Subtype.ext h11.1
        · apply hq; exact Subtype.ext h11.2
      exact ((Qcr_mat_bounds B p q).2.2 _ heq).2 hnot hnz
    · rw [if_neg hneg] at hnz; exact absurd rfl hnz
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (S_B B))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p11)]
    have ha11 : A p11 p11 = 1 - Polynomial.X := by
      dsimp only [A]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, hm0_11, map_one, mul_one]
    have hrest : ∏ p ∈ Finset.univ.erase p11, A p p = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have hne : p ≠ p11 := (Finset.mem_erase.mp hp).1
      have hdiag0 : M0 p p = 0 := by
        by_contra hnz
        have hlt := hm0_rank p p (Or.inl hne) hnz
        omega
      dsimp only [A]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, hdiag0, map_zero, mul_zero, sub_zero]
    rw [ha11, hrest, mul_one]
  · intro σ _ hσ
    by_contra hnz
    have hprod_nz : ∏ i : S_B B, A (σ i) i ≠ 0 := by
      intro h0; apply hnz; simp [h0]
    have hterm : ∀ i : S_B B, A (σ i) i ≠ 0 := by
      intro i hi; apply hprod_nz; exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hle : ∀ i : S_B B, rankPot i.1.1 i.1.2 ≤ rankPot (σ i).1.1 (σ i).1.2 := by
      intro i
      by_cases heq : σ i = i
      · rw [heq]
      · have hAi := hterm i
        have hMi0 : M0 (σ i) i ≠ 0 := by
          intro h0; apply hAi
          dsimp only [A]
          simp only [Matrix.sub_apply, Matrix.one_apply_ne heq, Matrix.smul_apply, Matrix.map_apply,
            smul_eq_mul, h0, map_zero, mul_zero, sub_zero]
        have hlt := hm0_rank (σ i) i (by
          by_contra hboth; push Not at hboth; exact heq (hboth.1.trans hboth.2.symm)) hMi0
        exact le_of_lt hlt
    have hsum_eq : ∑ i : S_B B, rankPot (σ i).1.1 (σ i).1.2 = ∑ i : S_B B, rankPot i.1.1 i.1.2 :=
      Equiv.sum_comp σ (fun i : S_B B => rankPot i.1.1 i.1.2)
    have h_eq : ∀ i : S_B B, rankPot (σ i).1.1 (σ i).1.2 = rankPot i.1.1 i.1.2 := by
      intro i
      by_contra hne
      have hlt : rankPot i.1.1 i.1.2 < rankPot (σ i).1.1 (σ i).1.2 := lt_of_le_of_ne (hle i) (Ne.symm hne)
      have hsum_lt : ∑ j : S_B B, rankPot j.1.1 j.1.2 < ∑ j : S_B B, rankPot (σ j).1.1 (σ j).1.2 :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      omega
    apply hσ
    apply Equiv.ext
    intro i
    by_contra hne
    have hne' : σ i ≠ i := by simpa using hne
    have hAi := hterm i
    have hMi0 : M0 (σ i) i ≠ 0 := by
      intro h0; apply hAi
      dsimp only [A]
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hne', Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, h0, map_zero, mul_zero, sub_zero]
    have hlt := hm0_rank (σ i) i (by
        by_contra hboth; push Not at hboth; exact hne' (hboth.1.trans hboth.2.symm)) hMi0
    have := h_eq i
    omega
  · intro hmem; simp at hmem

lemma Qcr_pow_mul_c_coeff_eq_zero (M : ℕ) : ∀ t : ℕ, ∀ p : S_B M, ∀ k : ℕ,
    (k : ℤ) < (3 * t + 1 : ℤ) + dIn p.1.1 p.1.2 → ((Qcr_mat M ^ t *ᵥ c_vec M) p).coeff k = 0
  | 0, p, k, hk => by
    simp only [pow_zero, Matrix.one_mulVec]
    exact c_vec_coeff_eq_zero_of_lt M p k (by simpa using hk)
  | t + 1, p, k, hk => by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro q _
    apply mul_coeff_eq_zero_of_lt _ _ (3 + dIn p.1.1 p.1.2 - dIn q.1.1 q.1.2) ((3 * t + 1 : ℤ) + dIn q.1.1 q.1.2)
    · exact (Qcr_mat_bounds M p q).1
    · exact Qcr_pow_mul_c_coeff_eq_zero M t q
    · omega

lemma r_vec_mul_Qcr_pow_coeff_eq_zero (M : ℕ) : ∀ u : ℕ, ∀ q : S_B M, ∀ k : ℕ,
    (k : ℤ) < (3 * u : ℤ) - gPot q.1.1 q.1.2 → ((r_vec M ᵥ* Qcr_mat M ^ u) q).coeff k = 0
  | 0, q, k, hk => by
    simp only [pow_zero, Matrix.vecMul_one]
    exact r_vec_coeff_eq_zero_of_lt M q k (by simpa using hk)
  | u + 1, q, k, hk => by
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    simp only [Matrix.vecMul, dotProduct, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro p _
    apply mul_coeff_eq_zero_of_lt _ _ ((3 * u : ℤ) - gPot p.1.1 p.1.2) (3 + gPot p.1.1 p.1.2 - gPot q.1.1 q.1.2)
    · exact r_vec_mul_Qcr_pow_coeff_eq_zero M u p
    · exact (Qcr_mat_bounds M p q).2.1
    · omega

lemma truncation_invariance (B M s n : ℕ) (hs : 1 ≤ s) (hB3 : 3 ≤ B) (hBM : B ≤ M)
    (hf : ∀ p : S_B M, ¬ (p.1.1 + p.1.2 ≤ B) → (n : ℤ) < fPot p.1.1 p.1.2) :
    (dotProduct (r_vec M) ((Qcr_mat M ^ (s - 1)) *ᵥ c_vec M)).coeff (3 * s - 2 + n) =
      (dotProduct (r_vec B) ((Qcr_mat B ^ (s - 1)) *ᵥ c_vec B)).coeff (3 * s - 2 + n) := by
  let incl : S_B B → S_B M := fun p => ⟨p.1, p.2.1, le_trans p.2.2.1 hBM, p.2.2.2⟩
  let extB : (S_B B → ℤ[X]) → (S_B M → ℤ[X]) := fun v p =>
    if h : p.1.1 + p.1.2 ≤ B then v ⟨p.1, p.2.1, h, p.2.2.2⟩ else 0
  have hincl_inj : Function.Injective incl := fun a b h => by
    ext <;> [exact congr_arg (fun z : S_B M => z.1.1) h; exact congr_arg (fun z : S_B M => z.1.2) h]
  have hQ_sub : ∀ p q : S_B B, Qcr_mat M (incl p) (incl q) = Qcr_mat B p q := fun _ _ => rfl
  have hc_ext : extB (c_vec B) = c_vec M := by
    funext p
    dsimp [extB]
    split_ifs with hp
    · rfl
    · symm
      apply c_vec_eq_zero_unless
      · intro h11; apply hp; rw [h11]; omega
      · intro h30; apply hp; rw [h30]; omega
  have hr_ext : ∀ v : S_B B → ℤ[X], dotProduct (r_vec M) (extB v) = dotProduct (r_vec B) v := by
    intro v
    simp only [dotProduct]
    have hsum : (∑ x : S_B M, r_vec M x * extB v x) =
        ∑ x ∈ Finset.univ.image incl, r_vec M x * extB v x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
      have hnot : ¬ (x.1.1 + x.1.2 ≤ B) := by
        intro hle; apply hx ⟨x.1, x.2.1, hle, x.2.2.2⟩; ext <;> rfl
      simp [extB, hnot]
    rw [hsum, Finset.sum_image (fun a _ b _ h => hincl_inj h)]
    apply Finset.sum_congr rfl
    intro q _
    have hq : (incl q).1.1 + (incl q).1.2 ≤ B := q.2.2.1
    have hqq : (⟨(incl q).1, (incl q).2.1, hq, (incl q).2.2.2⟩ : S_B B) = q := by ext <;> rfl
    simp [extB, hq, hqq, incl, r_vec]
  have hQv_in : ∀ (v : S_B B → ℤ[X]) (p : S_B B),
      (Qcr_mat M *ᵥ extB v) (incl p) = (Qcr_mat B *ᵥ v) p := by
    intro v p
    simp only [Matrix.mulVec, dotProduct]
    have hsum : (∑ q : S_B M, Qcr_mat M (incl p) q * extB v q) =
        ∑ q ∈ Finset.univ.image incl, Qcr_mat M (incl p) q * extB v q := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
      have hnot : ¬ (x.1.1 + x.1.2 ≤ B) := by
        intro hle; apply hx ⟨x.1, x.2.1, hle, x.2.2.2⟩; ext <;> rfl
      simp [extB, hnot]
    rw [hsum, Finset.sum_image (fun a _ b _ h => hincl_inj h)]
    apply Finset.sum_congr rfl
    intro q _
    have hq : (incl q).1.1 + (incl q).1.2 ≤ B := q.2.2.1
    have hqq : (⟨(incl q).1, (incl q).2.1, hq, (incl q).2.2.2⟩ : S_B B) = q := by ext <;> rfl
    simp [extB, hq, hqq, hQ_sub]
  let diffStep : ℕ → S_B M → ℤ[X] := fun t p =>
    if p.1.1 + p.1.2 ≤ B then 0 else (Qcr_mat M *ᵥ extB ((Qcr_mat B ^ t) *ᵥ c_vec B)) p
  have hdiff_eq : ∀ t : ℕ,
      Qcr_mat M *ᵥ extB ((Qcr_mat B ^ t) *ᵥ c_vec B) - extB ((Qcr_mat B ^ (t + 1)) *ᵥ c_vec B) =
        diffStep t := by
    intro t
    funext p
    simp only [Pi.sub_apply, diffStep]
    by_cases hp : p.1.1 + p.1.2 ≤ B
    · have hp_eq : p = incl ⟨p.1, p.2.1, hp, p.2.2.2⟩ := by ext <;> rfl
      rw [if_pos hp]
      conv_lhs => rw [hp_eq]
      rw [hQv_in, Matrix.mulVec_mulVec, ← pow_succ']
      have hpp : (⟨(incl ⟨p.1, p.2.1, hp, p.2.2.2⟩).1, (incl ⟨p.1, p.2.1, hp, p.2.2.2⟩).2.1,
          hp, (incl ⟨p.1, p.2.1, hp, p.2.2.2⟩).2.2.2⟩ : S_B B) = ⟨p.1, p.2.1, hp, p.2.2.2⟩ := by
        ext <;> rfl
      simp [extB, hp, hpp, incl]
    · simp [extB, hp]
  have htele : ∀ m : ℕ,
      (Qcr_mat M ^ m) *ᵥ c_vec M - extB ((Qcr_mat B ^ m) *ᵥ c_vec B) =
        ∑ t ∈ Finset.range m, (Qcr_mat M ^ (m - 1 - t)) *ᵥ diffStep t := by
    intro m
    induction m with
    | zero => simp [hc_ext]
    | succ m ih =>
      have hm1 : (Qcr_mat M ^ (m + 1)) *ᵥ c_vec M - extB ((Qcr_mat B ^ (m + 1)) *ᵥ c_vec B) =
          Qcr_mat M *ᵥ ((Qcr_mat M ^ m) *ᵥ c_vec M - extB ((Qcr_mat B ^ m) *ᵥ c_vec B)) +
          (Qcr_mat M *ᵥ extB ((Qcr_mat B ^ m) *ᵥ c_vec B) - extB ((Qcr_mat B ^ (m + 1)) *ᵥ c_vec B)) := by
        rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]; ring
      rw [hm1, ih, hdiff_eq m, Matrix.mulVec_sum, Finset.sum_range_succ]
      rw [show m + 1 - 1 - m = 0 by omega, pow_zero, Matrix.one_mulVec]
      refine congrArg (· + diffStep m) ?_
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [Matrix.mulVec_mulVec, ← pow_succ', show (m - 1 - t) + 1 = m + 1 - 1 - t by omega]
  have hsub_zero : (dotProduct (r_vec M) ((Qcr_mat M ^ (s - 1)) *ᵥ c_vec M) -
      dotProduct (r_vec B) ((Qcr_mat B ^ (s - 1)) *ᵥ c_vec B)).coeff (3 * s - 2 + n) = 0 := by
    rw [← hr_ext ((Qcr_mat B ^ (s - 1)) *ᵥ c_vec B), ← dotProduct_sub, htele (s - 1),
      dotProduct_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Matrix.dotProduct_mulVec, dotProduct, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p.1.1 + p.1.2 ≤ B
    · simp [diffStep, hp]
    · have hleft : ∀ k : ℕ, (k : ℤ) < (3 * ((s - 1 - 1 - t : ℕ) : ℤ)) - gPot p.1.1 p.1.2 →
          ((r_vec M ᵥ* Qcr_mat M ^ (s - 1 - 1 - t)) p).coeff k = 0 :=
        r_vec_mul_Qcr_pow_coeff_eq_zero M (s - 1 - 1 - t) p
      have hright : ∀ k : ℕ, (k : ℤ) < (3 * (t + 1) + 1 : ℤ) + dIn p.1.1 p.1.2 →
          (diffStep t p).coeff k = 0 := by
        intro k hk
        simp only [diffStep, if_neg hp, Matrix.mulVec, dotProduct, Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro q _
        by_cases hq : q.1.1 + q.1.2 ≤ B
        · have hq1 : extB ((Qcr_mat B ^ t) *ᵥ c_vec B) q =
              ((Qcr_mat B ^ t) *ᵥ c_vec B) ⟨q.1, q.2.1, hq, q.2.2.2⟩ := by
            simp [extB, hq]
          rw [hq1]
          apply mul_coeff_eq_zero_of_lt _ _ (3 + dIn p.1.1 p.1.2 - dIn q.1.1 q.1.2)
            ((3 * t + 1 : ℤ) + dIn q.1.1 q.1.2)
          · exact (Qcr_mat_bounds M p q).1
          · exact Qcr_pow_mul_c_coeff_eq_zero B t ⟨q.1, q.2.1, hq, q.2.2.2⟩
          · omega
        · simp [extB, hq]
      apply mul_coeff_eq_zero_of_lt _ _ ((3 * ((s - 1 - 1 - t : ℕ) : ℤ)) - gPot p.1.1 p.1.2)
        ((3 * (t + 1) + 1 : ℤ) + dIn p.1.1 p.1.2) hleft hright
      have hfp := hf p hp
      have hds := dIn_sub_gPot p.1.1 p.1.2
      have hst_sub : ((s - 1 - 1 - t : ℕ) : ℤ) = (s : ℤ) - 2 - t := by omega
      rw [hst_sub]
      omega
  have hsub := Polynomial.coeff_sub (dotProduct (r_vec M) ((Qcr_mat M ^ (s - 1)) *ᵥ c_vec M))
    (dotProduct (r_vec B) ((Qcr_mat B ^ (s - 1)) *ᵥ c_vec B)) (3 * s - 2 + n)
  rw [hsub_zero] at hsub
  omega

end PotentialsAndTruncation

section ResolventAndSolution

noncomputable def polyToPS : ℤ[X] →+* ℤ⟦X⟧ :=
  Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X

lemma polyToPS_coeff (p : ℤ[X]) (k : ℕ) :
    PowerSeries.coeff k (polyToPS p) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp only [polyToPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.coeff_monomial, PowerSeries.coeff_C_mul_X_pow]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

lemma polyToPS_constantCoeff (p : ℤ[X]) :
    PowerSeries.constantCoeff (polyToPS p) = p.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, polyToPS_coeff]

private noncomputable def hensMuCoeff (E : (ℤ⟦X⟧)[X]) : ℕ → ℤ
  | 0 => 1
  | k + 1 =>
    let prev : ℤ⟦X⟧ := PowerSeries.mk fun j => if j ≤ k then hensMuCoeff E j else 0
    PowerSeries.coeff k (Polynomial.eval prev E)

lemma exists_root_of_mod_X (D : (ℤ⟦X⟧)[X])
    (hD : D.map PowerSeries.constantCoeff = 1 - Polynomial.X) :
    ∃ μ : ℤ⟦X⟧, PowerSeries.coeff 0 μ = 1 ∧ Polynomial.eval μ D = 0 := by
  have hD0 : PowerSeries.coeff 0 (D.coeff 0) = 1 := by
    have h := congr_arg (fun p => p.coeff 0) hD
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_one_zero,
      Polynomial.coeff_X_zero, sub_zero] at h
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h
  have hD1 : PowerSeries.coeff 0 (D.coeff 1) = -1 := by
    have h := congr_arg (fun p => p.coeff 1) hD
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X] at h
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h
  have hDi : ∀ i ≥ 2, PowerSeries.coeff 0 (D.coeff i) = 0 := by
    intro i hi
    have h := congr_arg (fun p => p.coeff i) hD
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X] at h
    have hi0 : i ≠ 0 := by omega
    have hi1 : 1 ≠ i := by omega
    simp only [hi0, hi1, ↓reduceIte] at h
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h
  let shift1 : ℤ⟦X⟧ → ℤ⟦X⟧ := fun f => PowerSeries.mk fun k => PowerSeries.coeff (k + 1) f
  have hshift1 : ∀ f : ℤ⟦X⟧, PowerSeries.coeff 0 f = 0 → PowerSeries.X * shift1 f = f := by
    intro f hf0
    apply PowerSeries.ext; intro k
    rcases k with _ | k
    · rw [hf0, coeff_X_mul_zero]
    · rw [coeff_X_mul_eq]; simp [shift1]
  let E : (ℤ⟦X⟧)[X] := ∑ i ∈ Finset.range (D.natDegree + 1),
    Polynomial.C (shift1 (D.coeff i - (1 - Polynomial.X : (ℤ⟦X⟧)[X]).coeff i)) * Polynomial.X ^ i
  have hDE : D = (1 - Polynomial.X) + Polynomial.C (PowerSeries.X : ℤ⟦X⟧) * E := by
    apply Polynomial.ext
    intro i
    simp only [E, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases him : i ∈ Finset.range (D.natDegree + 1)
    · rw [if_pos him]
      have h0 : PowerSeries.coeff 0 (D.coeff i - ((if i = 0 then (1 : ℤ⟦X⟧) else 0) -
          if 1 = i then 1 else 0)) = 0 := by
        rw [map_sub, map_sub]
        rcases i with _ | _ | i
        · simp [-PowerSeries.coeff_zero_eq_constantCoeff, hD0]
        · simp [-PowerSeries.coeff_zero_eq_constantCoeff, hD1]
        · simp [-PowerSeries.coeff_zero_eq_constantCoeff, hDi (i + 2) (by omega)]
      rw [hshift1 _ h0]
      ring
    · rw [if_neg him]
      simp only [Finset.mem_range, not_lt] at him
      have hDc : D.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hi2 : i ≥ 2 := by
        by_contra hlt
        have hd1 : D.natDegree ≥ 1 := by
          by_contra hd0
          have : D.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [this] at hD1
          simp at hD1
        omega
      have hi0 : i ≠ 0 := by omega
      have hi1 : 1 ≠ i := by omega
      simp [hDc, hi0, hi1]
  let μ : ℤ⟦X⟧ := PowerSeries.mk (hensMuCoeff E)
  have hμ0 : PowerSeries.coeff 0 μ = 1 := by simp [μ, hensMuCoeff]
  refine ⟨μ, hμ0, ?_⟩
  rw [hDE, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C]
  apply PowerSeries.ext; intro k
  rw [map_zero]
  rcases k with _ | k
  · rw [map_add, map_sub, PowerSeries.coeff_one, coeff_X_mul_zero, add_zero, hμ0]
    simp
  · rw [map_add, map_sub, PowerSeries.coeff_one, coeff_X_mul_eq]
    have hcongr : PowerSeries.coeff k (Polynomial.eval μ E) =
        PowerSeries.coeff k (Polynomial.eval
          (PowerSeries.mk fun j => if j ≤ k then hensMuCoeff E j else 0) E) := by
      refine coeff_eval_congr E _ _ k ?_ k le_rfl
      intro j hj
      simp [μ, hj]
    have hμk : PowerSeries.coeff (k + 1) μ =
        PowerSeries.coeff k (Polynomial.eval
          (PowerSeries.mk fun j => if j ≤ k then hensMuCoeff E j else 0) E) := by
      simp [μ, hensMuCoeff]
    rw [if_neg (Nat.succ_ne_zero k), hμk, ← hcongr]; ring

lemma natDegree_det_one_sub_le {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommRing R]
    (M : Matrix α α R) :
    (1 - (Polynomial.X : R[X]) • M.map (Polynomial.C : R →+* R[X])).det.natDegree ≤ Fintype.card α := by
  let A : Matrix α α (R[X]) := 1 - (Polynomial.X : R[X]) • M.map (Polynomial.C : R →+* R[X])
  have hA : ∀ i j, (A i j).natDegree ≤ 1 := by
    intro i j
    simp only [A, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply]
    apply le_trans (Polynomial.natDegree_sub_le _ _)
    apply max_le
    · split_ifs <;> simp
    · apply le_trans Polynomial.natDegree_mul_le
      simp only [Polynomial.natDegree_C]
      exact Polynomial.natDegree_X_le
  rw [Matrix.det_apply]
  apply le_trans (Polynomial.natDegree_sum_le _ _)
  rw [Finset.fold_max_le]
  constructor
  · exact Nat.zero_le _
  · intro σ _
    apply le_trans (Polynomial.natDegree_smul_le _ _)
    apply le_trans (Polynomial.natDegree_prod_le _ _)
    calc ∑ i : α, (A (σ i) i).natDegree
        ≤ ∑ _i : α, 1 := Finset.sum_le_sum (fun i _ => hA (σ i) i)
      _ = Fintype.card α := by simp

lemma natDegree_adjugate_one_sub_le {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommRing R]
    (M : Matrix α α R) (i j : α) :
    ((1 - (Polynomial.X : R[X]) • M.map (Polynomial.C : R →+* R[X])).adjugate i j).natDegree ≤
      Fintype.card α := by
  let A : Matrix α α (R[X]) := 1 - (Polynomial.X : R[X]) • M.map (Polynomial.C : R →+* R[X])
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  apply le_trans (Polynomial.natDegree_sum_le _ _)
  rw [Finset.fold_max_le]
  constructor
  · exact Nat.zero_le _
  · intro σ _
    apply le_trans (Polynomial.natDegree_smul_le _ _)
    apply le_trans (Polynomial.natDegree_prod_le _ _)
    have hrow : ∀ k : α, (A.updateRow j (Pi.single i 1) (σ k) k).natDegree ≤ 1 := by
      intro k
      by_cases hkj : σ k = j
      · simp only [Matrix.updateRow_apply, hkj, ↓reduceIte, Pi.single_apply]
        split_ifs <;> simp
      · simp only [Matrix.updateRow_apply, hkj, ↓reduceIte]
        simp only [A, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.map_apply]
        apply le_trans (Polynomial.natDegree_sub_le _ _)
        apply max_le
        · split_ifs <;> simp
        · apply le_trans Polynomial.natDegree_mul_le
          simp only [Polynomial.natDegree_C]
          exact Polynomial.natDegree_X_le
    calc ∑ k : α, (A.updateRow j (Pi.single i 1) (σ k) k).natDegree
        ≤ ∑ _k : α, 1 := Finset.sum_le_sum (fun k _ => hrow k)
      _ = Fintype.card α := by simp

lemma resolvent_matrix_stabilizes {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ[X]) (r c : α → ℤ[X])
    (hM0 : (1 - (Polynomial.X : ℤ[X]) • M.map (fun p => Polynomial.C (p.coeff 0))).det =
      1 - Polynomial.X) :
    ∃ A L : ℤ⟦X⟧, PowerSeries.coeff 0 L = 1 ∧
      ∀ n s : ℕ, (n + 1) * (Fintype.card α + 1) + 1 ≤ s →
        (dotProduct r (M ^ (s - 1) *ᵥ c)).coeff n = PowerSeries.coeff n (A * L ^ (s - 1)) := by
  let Rps := ℤ⟦X⟧
  let Mps : Matrix α α Rps := M.map polyToPS
  let rps : α → Rps := fun i => polyToPS (r i)
  let cps : α → Rps := fun i => polyToPS (c i)
  let Amat : Matrix α α (Rps[X]) :=
    1 - (Polynomial.X : Rps[X]) • Mps.map (Polynomial.C : Rps →+* Rps[X])
  let D_B : Rps[X] := Amat.det
  let N_B : Rps[X] := dotProduct (fun j => Polynomial.C (rps j))
    (Amat.adjugate *ᵥ (fun i => Polynomial.C (cps i)))
  have hDmap : D_B.map PowerSeries.constantCoeff = 1 - Polynomial.X := by
    have hmat : (Polynomial.mapRingHom (PowerSeries.constantCoeff : Rps →+* ℤ)).mapMatrix Amat =
        1 - (Polynomial.X : ℤ[X]) • M.map (fun p => Polynomial.C (p.coeff 0)) := by
      apply Matrix.ext; intro i j
      simp only [RingHom.mapMatrix_apply, Amat, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, Mps, Polynomial.coe_mapRingHom, Polynomial.map_sub,
        apply_ite (Polynomial.map (PowerSeries.constantCoeff : Rps →+* ℤ)),
        Polynomial.map_one, Polynomial.map_zero, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, polyToPS_constantCoeff]
    dsimp [D_B]
    change (Polynomial.mapRingHom (PowerSeries.constantCoeff : Rps →+* ℤ)) Amat.det = 1 - Polynomial.X
    rw [RingHom.map_det, hmat, hM0]
  obtain ⟨μ, hμ0, hDμ⟩ := exists_root_of_mod_X D_B hDmap
  let lam : Rps := μ.invOfUnit 1
  have hμlam : μ * lam = 1 :=
    PowerSeries.mul_invOfUnit μ 1 (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hμ0)
  have hlam0 : PowerSeries.coeff 0 lam = 1 := by
    have hm := congr_arg (PowerSeries.coeff 0) hμlam
    rw [coeff_mul_eq_sum, Finset.range_one, Finset.sum_singleton, hμ0, one_mul, PowerSeries.coeff_one] at hm
    simpa using hm
  have hlin_dvd : ∀ P : Rps[X], P.eval μ = 0 → (1 - Polynomial.C lam * Polynomial.X) ∣ P := by
    intro P hP
    have hd := Polynomial.dvd_iff_isRoot.mpr hP
    have heq : Polynomial.X - Polynomial.C μ = - Polynomial.C μ * (1 - Polynomial.C lam * Polynomial.X) := by
      calc Polynomial.X - Polynomial.C μ
          = Polynomial.C (μ * lam) * Polynomial.X - Polynomial.C μ := by rw [hμlam, map_one, one_mul]
        _ = - Polynomial.C μ * (1 - Polynomial.C lam * Polynomial.X) := by rw [map_mul]; ring
    rcases hd with ⟨Q, hQ⟩
    refine ⟨- Polynomial.C μ * Q, ?_⟩
    rw [hQ, heq]; ring
  obtain ⟨R_B, hDR⟩ := hlin_dvd D_B hDμ
  have hRmap : R_B.map PowerSeries.constantCoeff = 1 := by
    have h := congr_arg (Polynomial.map PowerSeries.constantCoeff) hDR
    rw [hDmap, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X] at h
    have hc_lam : PowerSeries.constantCoeff lam = 1 := by
      simpa [← PowerSeries.coeff_zero_eq_constantCoeff] using hlam0
    rw [hc_lam, map_one, one_mul] at h
    have hne : (1 - Polynomial.X : ℤ[X]) ≠ 0 := by
      intro h0
      have := congr_arg (fun p : ℤ[X] => p.coeff 0) h0
      simp at this
    exact (mul_left_cancel₀ hne (by simpa [mul_one] using h)).symm
  let k := Fintype.card α
  have hDdeg : D_B.natDegree ≤ k := natDegree_det_one_sub_le Mps
  have hNdeg : N_B.natDegree ≤ k := by
    dsimp [N_B, dotProduct, Matrix.mulVec]
    apply le_trans (Polynomial.natDegree_sum_le _ _)
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    apply le_trans (Polynomial.natDegree_C_mul_le _ _)
    apply le_trans (Polynomial.natDegree_sum_le _ _)
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    apply le_trans Polynomial.natDegree_mul_le
    simp only [Polynomial.natDegree_C]
    exact natDegree_adjugate_one_sub_le Mps j i
  have hlin_deg : (1 - Polynomial.C lam * Polynomial.X).natDegree = 1 := by
    have hne : (-lam : Rps) ≠ 0 := by
      intro h0; have := congr_arg (PowerSeries.coeff 0) h0
      simp [-PowerSeries.coeff_zero_eq_constantCoeff, hlam0] at this
    apply le_antisymm
    · apply le_trans (Polynomial.natDegree_sub_le _ _)
      apply max_le
      · simp
      · apply le_trans Polynomial.natDegree_mul_le
        simp
    · exact Nat.le_of_not_lt fun hlt => hne (by
        have hc := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        simp [Polynomial.coeff_one] at hc
        exact neg_eq_zero.mpr hc)
  have hlead : (1 - Polynomial.C lam * Polynomial.X).leadingCoeff = -lam := by
    rw [Polynomial.leadingCoeff, hlin_deg]; simp [Polynomial.coeff_one]
  have hRdeg : R_B.natDegree ≤ k := by
    by_cases hR0 : R_B = 0
    · simp [hR0]
    · have hmul : (1 - Polynomial.C lam * Polynomial.X).natDegree + R_B.natDegree = D_B.natDegree := by
        rw [← Polynomial.natDegree_mul' (by
          rw [hlead]
          intro h0
          have h1 : lam * R_B.leadingCoeff = 0 := by linear_combination -h0
          have h2 := congr_arg (fun z => μ * z) h1
          rw [← mul_assoc, hμlam, one_mul, mul_zero] at h2
          exact hR0 (Polynomial.leadingCoeff_eq_zero.mp h2))]
        rw [← hDR]
      rw [hlin_deg] at hmul
      omega
  have heval_cc : ∀ P : Rps[X],
      PowerSeries.constantCoeff (P.eval μ) =
        (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff μ) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.eval_add, map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
    | monomial j a =>
      rw [Polynomial.eval_monomial, Polynomial.map_monomial, Polynomial.eval_monomial,
        map_mul, map_pow]
  have hRμ0 : PowerSeries.coeff 0 (R_B.eval μ) = 1 := by
    have hc := heval_cc R_B
    rw [hRmap, Polynomial.eval_one] at hc
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff] using hc
  let invR : Rps := (R_B.eval μ).invOfUnit 1
  have hRinv : R_B.eval μ * invR = 1 :=
    PowerSeries.mul_invOfUnit (R_B.eval μ) 1 (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hRμ0)
  let A_B : Rps := N_B.eval μ * invR
  have hNA_eval : (N_B - Polynomial.C A_B * R_B).eval μ = 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    calc N_B.eval μ - A_B * R_B.eval μ
        = N_B.eval μ - N_B.eval μ * (R_B.eval μ * invR) := by dsimp [A_B]; ring
      _ = 0 := by rw [hRinv]; ring
  obtain ⟨Q_B, hNQ⟩ := hlin_dvd (N_B - Polynomial.C A_B * R_B) hNA_eval
  have hQdeg : Q_B.natDegree ≤ k := by
    by_cases hQ0 : Q_B = 0
    · simp [hQ0]
    · have hmul : (1 - Polynomial.C lam * Polynomial.X).natDegree + Q_B.natDegree =
          (N_B - Polynomial.C A_B * R_B).natDegree := by
        rw [← Polynomial.natDegree_mul' (by
          rw [hlead]
          intro h0
          have h1 : lam * Q_B.leadingCoeff = 0 := by linear_combination -h0
          have h2 := congr_arg (fun z => μ * z) h1
          rw [← mul_assoc, hμlam, one_mul, mul_zero] at h2
          exact hQ0 (Polynomial.leadingCoeff_eq_zero.mp h2))]
        rw [← hNQ]
      rw [hlin_deg] at hmul
      have hle : (N_B - Polynomial.C A_B * R_B).natDegree ≤ k := by
        apply le_trans (Polynomial.natDegree_sub_le _ _)
        exact max_le hNdeg (le_trans (Polynomial.natDegree_C_mul_le _ _) hRdeg)
      omega
  -- Map D_B, N_B, R_B, Q_B to Rps[[x]] using polyToPS_Rps : Rps[X] ->+* Rps[[X]]
  let toPS : Rps[X] →+* Rps⟦X⟧ := Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X
  have htoPS_coeff : ∀ P : Rps[X], ∀ m : ℕ, PowerSeries.coeff m (toPS P) = P.coeff m := by
    intro P m
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial j a =>
      simp only [toPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        Polynomial.coeff_monomial, PowerSeries.coeff_C_mul_X_pow]
      by_cases h : m = j
      · subst h; simp
      · simp [h, Ne.symm h]
  let G_mat : Matrix α α (Rps⟦X⟧) := fun i j => PowerSeries.mk fun m => (Mps ^ m) i j
  have hGinv : G_mat * (1 - PowerSeries.X • Mps.map PowerSeries.C) = 1 := (ps_geom_inv Mps).1
  have hadj := Matrix.mul_adjugate Amat
  have hadj_ps : (Amat.map toPS) * (Amat.adjugate.map toPS) = (toPS D_B) • 1 := by
    apply Matrix.ext; intro i j
    have hij := congr_fun (congr_fun hadj i) j
    have hmap := congr_arg toPS hij
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.map_apply, map_sum, map_mul, apply_ite, map_one, map_zero] at hmap ⊢
    exact hmap
  have hAmat_map : Amat.map toPS =
      1 - (PowerSeries.X : Rps⟦X⟧) • Mps.map (PowerSeries.C : Rps →+* Rps⟦X⟧) := by
    apply Matrix.ext; intro i j
    simp only [Amat, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, apply_ite (toPS : Rps[X] →+* Rps⟦X⟧), map_one, map_zero, map_mul]
    simp only [toPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [hAmat_map] at hadj_ps
  have hadj_eq : Amat.adjugate.map toPS = (toPS D_B) • G_mat := by
    calc Amat.adjugate.map toPS
        = (G_mat * (1 - PowerSeries.X • Mps.map PowerSeries.C)) * (Amat.adjugate.map toPS) := by
          rw [hGinv, one_mul]
      _ = G_mat * ((1 - PowerSeries.X • Mps.map PowerSeries.C) * (Amat.adjugate.map toPS)) :=
          Matrix.mul_assoc _ _ _
      _ = G_mat * ((toPS D_B) • 1) := by rw [hadj_ps]
      _ = (toPS D_B) • G_mat := by rw [Matrix.mul_smul, Matrix.mul_one]
  let G_B : Rps⟦X⟧ := PowerSeries.mk fun m => dotProduct rps (Mps ^ m *ᵥ cps)
  have hNG_eq : toPS N_B = toPS D_B * G_B := by
    have hN1 : toPS N_B = dotProduct (fun j => PowerSeries.C (rps j))
        ((Amat.adjugate.map toPS) *ᵥ (fun i => PowerSeries.C (cps i))) := by
      dsimp [N_B, dotProduct, Matrix.mulVec]
      simp only [map_sum, map_mul, toPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [hN1, hadj_eq]
    have hsm : ((toPS D_B) • G_mat) *ᵥ (fun i => PowerSeries.C (cps i)) =
        (toPS D_B) • (G_mat *ᵥ (fun i => PowerSeries.C (cps i))) := by
      funext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hsm, dotProduct_smul, smul_eq_mul]
    congr 1
    apply PowerSeries.ext; intro m
    simp only [G_B, PowerSeries.coeff_mk, dotProduct, Matrix.mulVec, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_mul_eq_sum, Finset.sum_eq_single 0]
    · simp only [PowerSeries.coeff_C, ↓reduceIte, Nat.sub_zero, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [coeff_mul_eq_sum, Finset.sum_eq_single m]
      · simp [G_mat]
      · intro a ha hne
        rw [Finset.mem_range] at ha
        have hne0 : m - a ≠ 0 := by omega
        simp [PowerSeries.coeff_C, hne0]
      · intro hm; simp at hm
    · intro a _ hne; simp [PowerSeries.coeff_C, hne]
    · intro hm; simp at hm
  let Lpow : Rps⟦X⟧ := PowerSeries.mk fun m => lam ^ m
  have hLpow : (1 - PowerSeries.C lam * PowerSeries.X : Rps⟦X⟧) * Lpow = 1 := by
    apply PowerSeries.ext; intro m
    rw [sub_mul, one_mul, map_sub]
    rcases m with _ | m
    · rw [mul_assoc, coeff_mul_eq_sum, Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_C,
        coeff_X_mul_zero, mul_zero, sub_zero]
      simp [Lpow]
    · rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq, PowerSeries.coeff_one]
      simp [Lpow, pow_succ']
  let H_B : Rps⟦X⟧ := G_B - PowerSeries.C A_B * Lpow
  have hRH : toPS R_B * H_B = toPS Q_B := by
    have hmul : toPS (1 - Polynomial.C lam * Polynomial.X) * (toPS R_B * H_B) =
        toPS (1 - Polynomial.C lam * Polynomial.X) * toPS Q_B := by
      have hlin_ps : toPS (1 - Polynomial.C lam * Polynomial.X) = 1 - PowerSeries.C lam * PowerSeries.X := by
        simp [toPS]
      have hD_ps : toPS D_B = toPS (1 - Polynomial.C lam * Polynomial.X) * toPS R_B := by
        rw [← map_mul, hDR]
      calc toPS (1 - Polynomial.C lam * Polynomial.X) * (toPS R_B * H_B)
          = toPS D_B * H_B := by rw [hD_ps]; ring
        _ = toPS D_B * G_B - toPS D_B * (PowerSeries.C A_B * Lpow) := by dsimp [H_B]; ring
        _ = toPS N_B - PowerSeries.C A_B * toPS R_B * ((1 - PowerSeries.C lam * PowerSeries.X) * Lpow) := by
            rw [hNG_eq, hD_ps, hlin_ps]; ring
        _ = toPS N_B - toPS (Polynomial.C A_B * R_B) := by rw [hLpow, mul_one]; simp [toPS]
        _ = toPS (N_B - Polynomial.C A_B * R_B) := by rw [map_sub]
        _ = toPS (1 - Polynomial.C lam * Polynomial.X) * toPS Q_B := by rw [hNQ, map_mul]
    have hlin_ps : toPS (1 - Polynomial.C lam * Polynomial.X) = 1 - PowerSeries.C lam * PowerSeries.X := by
      simp [toPS]
    have hmul2 : Lpow * ((1 - PowerSeries.C lam * PowerSeries.X) * (toPS R_B * H_B)) =
        Lpow * ((1 - PowerSeries.C lam * PowerSeries.X) * toPS Q_B) := by
      have h := congr_arg (fun z => Lpow * z) hmul
      simpa only [hlin_ps] using h
    rw [← mul_assoc Lpow, ← mul_assoc Lpow, mul_comm Lpow (1 - PowerSeries.C lam * PowerSeries.X),
      hLpow, one_mul, one_mul] at hmul2
    exact hmul2
  -- Write R_B = 1 - C X * S_B where S_B.natDegree <= k
  let shift1 : Rps → Rps := fun f => PowerSeries.mk fun m => PowerSeries.coeff (m + 1) f
  have hshift1 : ∀ f : Rps, PowerSeries.coeff 0 f = 0 → PowerSeries.X * shift1 f = f := by
    intro f hf0; apply PowerSeries.ext; intro m; rcases m with _ | m
    · rw [hf0, coeff_X_mul_zero]
    · rw [coeff_X_mul_eq]; simp [shift1]
  let S_B_poly : Rps[X] := ∑ i ∈ Finset.range (k + 1),
    Polynomial.C (shift1 ((1 : Rps[X]).coeff i - R_B.coeff i)) * Polynomial.X ^ i
  have hRS_eq : R_B = 1 - Polynomial.C (PowerSeries.X : Rps) * S_B_poly := by
    apply Polynomial.ext; intro i
    simp only [S_B_poly, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hik : i ∈ Finset.range (k + 1)
    · rw [if_pos hik]
      have hc0 : PowerSeries.coeff 0 ((if i = 0 then (1 : Rps) else 0) - R_B.coeff i) = 0 := by
        have hm := congr_arg (fun p : ℤ[X] => p.coeff i) hRmap
        simp only [Polynomial.coeff_map, Polynomial.coeff_one] at hm
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub,
          apply_ite PowerSeries.constantCoeff, map_one, map_zero, hm, sub_self]
      rw [hshift1 _ hc0]; ring
    · rw [if_neg hik]
      simp only [Finset.mem_range, not_lt] at hik
      have hi0 : i ≠ 0 := by omega
      have hRi : R_B.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hi0, hRi]
  have hH_rec : H_B = toPS Q_B + PowerSeries.C (PowerSeries.X : Rps) * (toPS S_B_poly * H_B) := by
    have hRps : toPS R_B = 1 - PowerSeries.C (PowerSeries.X : Rps) * toPS S_B_poly := by
      have := congr_arg toPS hRS_eq
      simpa [toPS] using this
    rw [← hRH, hRps]; ring
  have hH_vanish : ∀ n : ℕ, ∀ t ≥ (n + 1) * (k + 1), ∀ m ≤ n,
      PowerSeries.coeff m (PowerSeries.coeff t H_B) = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht m hm
      have hm0 : m = 0 := by omega
      subst hm0
      rw [hH_rec, map_add]
      have hQ0 : (toPS Q_B).coeff t = 0 := by
        rw [htoPS_coeff]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hX0 : PowerSeries.coeff 0 (PowerSeries.coeff t (PowerSeries.C (PowerSeries.X : Rps) * (toPS S_B_poly * H_B))) = 0 := by
        rw [PowerSeries.coeff_C_mul, coeff_X_mul_zero]
      rw [hQ0, zero_add, hX0]
    | succ n ih =>
      intro t ht m hm
      rw [hH_rec, map_add, PowerSeries.coeff_C_mul]
      have hQ0 : (toPS Q_B).coeff t = 0 := by
        rw [htoPS_coeff]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
          have : k + 1 ≤ (n + 1 + 1) * (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
          omega)
      rw [hQ0, zero_add]
      rcases m with _ | m
      · rw [coeff_X_mul_zero]
      · rw [coeff_X_mul_eq, coeff_mul_eq_sum, map_sum]
        have hS0 : ∀ i : ℕ, i ≥ k + 1 → (toPS S_B_poly).coeff i = 0 := by
          intro i hi
          rw [htoPS_coeff]
          simp only [S_B_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_range, not_lt.mpr hi, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        by_cases hjk : j ≥ k + 1
        · simp [hS0 j hjk]
        · have ht_sub : t - j ≥ (n + 1) * (k + 1) := by
            have : (n + 1 + 1) * (k + 1) = (n + 1) * (k + 1) + (k + 1) := by ring
            omega
          rw [coeff_mul_eq_sum]
          apply Finset.sum_eq_zero
          intro a ha
          rw [Finset.mem_range] at ha
          rw [ih (t - j) ht_sub (m - a) (by omega), mul_zero]
  refine ⟨A_B, lam, hlam0, fun n s hs => ?_⟩
  have hMpow : ∀ t : ℕ, ∀ i j : α, (Mps ^ t) i j = polyToPS ((M ^ t) i j) := by
    intro t
    induction t with
    | zero => intro i j; simp [Matrix.one_apply, apply_ite]
    | succ t iht =>
      intro i j
      simp only [pow_succ, Matrix.mul_apply, map_sum, map_mul, Mps, Matrix.map_apply]
      apply Finset.sum_congr rfl; intro x _; rw [iht]
  have hm_eq : (dotProduct r (M ^ (s - 1) *ᵥ c)).coeff n = PowerSeries.coeff n (PowerSeries.coeff (s - 1) G_B) := by
    simp only [G_B, PowerSeries.coeff_mk]
    have hmap_dot : polyToPS (dotProduct r (M ^ (s - 1) *ᵥ c)) = dotProduct rps (Mps ^ (s - 1) *ᵥ cps) := by
      simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, rps, cps]
      apply Finset.sum_congr rfl; intro i _; congr 1
      apply Finset.sum_congr rfl; intro j _; congr 1
      exact (hMpow (s - 1) i j).symm
    rw [← polyToPS_coeff, hmap_dot]
  rw [hm_eq]
  have hs' : s - 1 ≥ (n + 1) * (k + 1) := by dsimp only [k]; omega
  have hHv : PowerSeries.coeff n (PowerSeries.coeff (s - 1) H_B) = 0 :=
    hH_vanish n (s - 1) hs' n le_rfl
  have hHG : PowerSeries.coeff (s - 1) H_B =
      PowerSeries.coeff (s - 1) G_B - A_B * lam ^ (s - 1) := by
    dsimp [H_B]
    rw [map_sub, PowerSeries.coeff_C_mul]
    simp [Lpow]
  rw [hHG, map_sub] at hHv
  omega

def checkS4Equiv : Bool :=
  (List.range 5).all fun u =>
  (List.range 5).all fun v =>
    if (u + 2 * v) % 3 == 0 && u + v ≤ 4 && !(u == 0 && v == 0) then
      (u == 1 && v == 1) || (u == 0 && v == 3) || (u == 2 && v == 2) || (u == 3 && v == 0)
    else true

lemma checkS4Equiv_true : checkS4Equiv = true := by decide

def s4List : Fin 4 → ℕ × ℕ
  | 0 => (1, 1)
  | 1 => (0, 3)
  | 2 => (2, 2)
  | 3 => (3, 0)

def s4Equiv : Fin 4 ≃ S_B 4 where
  toFun i := ⟨s4List i, by fin_cases i <;> decide⟩
  invFun p := if p.1 = (1, 1) then 0 else if p.1 = (0, 3) then 1 else if p.1 = (2, 2) then 2 else 3
  left_inv i := by fin_cases i <;> decide
  right_inv p := by
    rcases p with ⟨⟨u, v⟩, hmod, huv, hne⟩
    have hu : u < 5 := by omega
    have hv : v < 5 := by omega
    have hc := checkS4Equiv_true
    simp only [checkS4Equiv, List.all_eq_true, List.mem_range] at hc
    have hc' := hc u hu v hv
    have hb1 : ((u + 2 * v) % 3 == 0) = true := beq_iff_eq.mpr hmod
    have hb2 : decide (u + v ≤ 4) = true := decide_eq_true huv
    have hb3 : (!(u == 0 && v == 0)) = true := by
      cases hc0 : (u == 0 && v == 0)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hc0
        exact hne (Prod.ext hc0.1 hc0.2)
    have hif : ((u + 2 * v) % 3 == 0 && decide (u + v ≤ 4) && !(u == 0 && v == 0)) = true := by
      simp only [hb1, hb2, hb3, Bool.and_true]
    change (if ((u + 2 * v) % 3 == 0 && decide (u + v ≤ 4) && !(u == 0 && v == 0)) then
      (u == 1 && v == 1) || (u == 0 && v == 3) || (u == 2 && v == 2) || (u == 3 && v == 0)
      else true) = true at hc'
    rw [if_pos hif] at hc'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc'
    rcases hc' with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;>
      ext <;> simp [s4List]

structure Poly3 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  deriving DecidableEq

namespace Poly3

instance : Zero Poly3 := ⟨⟨0, 0, 0⟩⟩
instance : One Poly3 := ⟨⟨1, 0, 0⟩⟩
instance : Add Poly3 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg Poly3 := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Sub Poly3 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : Mul Poly3 :=
  ⟨fun a b => ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩⟩
instance : NatCast Poly3 := ⟨fun n => ⟨n, 0, 0⟩⟩
instance : IntCast Poly3 := ⟨fun n => ⟨n, 0, 0⟩⟩

lemma ext {a b : Poly3} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) :
    a = b := by cases a; cases b; simp_all

lemma add_def (a b : Poly3) : a + b = ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩ := rfl
lemma neg_def (a : Poly3) : -a = ⟨-a.c0, -a.c1, -a.c2⟩ := rfl
lemma sub_def (a b : Poly3) : a - b = ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩ := rfl
lemma mul_def (a b : Poly3) :
    a * b = ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩ := rfl
lemma zero_def : (0 : Poly3) = ⟨0, 0, 0⟩ := rfl
lemma one_def : (1 : Poly3) = ⟨1, 0, 0⟩ := rfl
lemma natCast_def (n : ℕ) : (n : Poly3) = ⟨n, 0, 0⟩ := rfl
lemma intCast_def (n : ℤ) : (n : Poly3) = ⟨n, 0, 0⟩ := rfl

instance : CommRing Poly3 where
  add_assoc a b c := by apply Poly3.ext <;> simp [add_def] <;> ring
  zero_add a := by apply Poly3.ext <;> simp [zero_def, add_def]
  add_zero a := by apply Poly3.ext <;> simp [zero_def, add_def]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Poly3.ext <;> simp [neg_def, zero_def, add_def]
  add_comm a b := by apply Poly3.ext <;> simp [add_def] <;> ring
  sub_eq_add_neg a b := by apply Poly3.ext <;> simp [sub_def, add_def, neg_def, sub_eq_add_neg]
  mul_assoc a b c := by apply Poly3.ext <;> simp [mul_def] <;> ring
  one_mul a := by apply Poly3.ext <;> simp [one_def, mul_def]
  mul_one a := by apply Poly3.ext <;> simp [one_def, mul_def]
  zero_mul a := by apply Poly3.ext <;> simp [zero_def, mul_def]
  mul_zero a := by apply Poly3.ext <;> simp [zero_def, mul_def]
  left_distrib a b c := by apply Poly3.ext <;> simp [add_def, mul_def] <;> ring
  right_distrib a b c := by apply Poly3.ext <;> simp [add_def, mul_def] <;> ring
  mul_comm a b := by apply Poly3.ext <;> simp [mul_def] <;> ring
  natCast_zero := by apply Poly3.ext <;> simp [natCast_def, zero_def]
  natCast_succ n := by apply Poly3.ext <;> simp [natCast_def, one_def, add_def]
  intCast_ofNat n := by apply Poly3.ext <;> simp [intCast_def, natCast_def]
  intCast_negSucc n := by (apply Poly3.ext <;> simp [intCast_def, natCast_def, neg_def]; try omega)

end Poly3

noncomputable def toPoly3Hom : ℤ[X] →+* Poly3 where
  toFun p := ⟨p.coeff 0, p.coeff 1, p.coeff 2⟩
  map_one' := by apply Poly3.ext <;> simp [Poly3.one_def, Polynomial.coeff_one]
  map_mul' a b := by
    apply Poly3.ext
    · simp [Poly3.mul_def, Polynomial.coeff_mul]
    · simp [Poly3.mul_def, Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_image, Finset.sum_range_succ]
    · simp [Poly3.mul_def, Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_image, Finset.sum_range_succ]
  map_zero' := by apply Poly3.ext <;> simp [Poly3.zero_def]
  map_add' a b := by apply Poly3.ext <;> simp [Poly3.add_def]

def c4p : Fin 4 → Poly3 := fun i =>
  let p := s4List i
  let sh := 1 + dIn p.1 p.2
  ⟨wordCoeffPoly p (0, 0) sh, wordCoeffPoly p (0, 0) (sh + 1), wordCoeffPoly p (0, 0) (sh + 2)⟩

def r4p : Fin 4 → Poly3 := fun j =>
  let q := s4List j
  let d := dIn q.1 q.2
  let coeffShift : ℕ → ℤ := fun k => if d ≤ k then wordCoeffPoly (0, 0) q (k - d) else 0
  ⟨coeffShift 0, coeffShift 1, coeffShift 2⟩

def qcrCoeffComp (p q : ℕ × ℕ) (k : ℕ) : ℤ :=
  wordCoeffPoly p q k -
    ∑ m ∈ Finset.range 7, if m ≤ k then wordCoeffPoly p (0, 0) m * wordCoeffPoly (0, 0) q (k - m) else 0

def M4p : Matrix (Fin 4) (Fin 4) Poly3 := fun i j =>
  let p := s4List i
  let q := s4List j
  let dp := 3 + dIn p.1 p.2
  let dq := dIn q.1 q.2
  let entry : ℕ → ℤ := fun k => if dq ≤ k + dp then qcrCoeffComp p q (k + dp - dq) else 0
  ⟨entry 0, entry 1, entry 2⟩

lemma toPoly3_c_tilde (i : Fin 4) : toPoly3Hom (c_tilde 4 (s4Equiv i)) = c4p i := by
  apply Poly3.ext <;>
    simp [toPoly3Hom, c_tilde, shiftDownPoly_coeff, c_vec, T3_coeff_eq, c4p, s4Equiv, add_comm]

lemma toPoly3_r_tilde (j : Fin 4) : toPoly3Hom (r_tilde 4 (s4Equiv j)) = r4p j := by
  fin_cases j <;> apply Poly3.ext <;>
    (simp only [toPoly3Hom, r_tilde, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      r4p, r_vec, s4Equiv, s4List];
     rw [mul_comm, Polynomial.coeff_mul_X_pow'];
     simp only [T3_coeff_eq]; rfl)

lemma toPoly3_M_tilde (i j : Fin 4) : toPoly3Hom (M_tilde 4 (s4Equiv i) (s4Equiv j)) = M4p i j := by
  have hqcr : ∀ p q : S_B 4, ∀ k, (Qcr_mat 4 p q).coeff k = qcrCoeffComp p.1 q.1 k := by
    intro p q k
    simp only [Qcr_mat, Matrix.sub_apply, Polynomial.coeff_sub, Q_mat, T3_coeff_eq,
      Matrix.vecMulVec_apply, c_vec, r_vec, Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_image,
      qcrCoeffComp]
    rw [Finset.sum_image]
    · congr 1
      rw [← Finset.sum_filter]
      have hsub1 : Finset.filter (fun x => x ≤ k) (Finset.range 7) ⊆ Finset.range (k + 1) := by
        intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
      have hs_sub : (∑ m ∈ Finset.filter (fun x => x ≤ k) (Finset.range 7),
            wordCoeffPoly p.1 (0, 0) m * wordCoeffPoly (0, 0) q.1 (k - m)) =
          ∑ m ∈ Finset.range (k + 1),
            wordCoeffPoly p.1 (0, 0) m * wordCoeffPoly (0, 0) q.1 (k - m) := by
        apply Finset.sum_subset hsub1
        intro m hm hnot
        simp only [Finset.mem_range, Finset.mem_filter, not_and] at hm hnot
        have hm7 : m ≥ 7 := by
          by_contra hlt; exact absurd (by omega) (hnot (by omega))
        have hcz : wordCoeffPoly p.1 (0, 0) m = 0 := by
          simp only [wordCoeffPoly]
          apply Finset.sum_eq_zero; intro w _
          cases hw : execWord3 w 0 0 with
          | none => rfl
          | some st =>
            rcases st with ⟨u', v', wt⟩
            dsimp only
            split_ifs with h1
            · exfalso
              have : wt ≤ 6 := execWord3_00_wt_le_6 w u' v' wt hw
              omega
            · rfl
        simp [hcz]
      rw [← hs_sub]
    · intro x _ y _ h; exact (Prod.mk.inj h).1
  fin_cases i <;> fin_cases j <;> apply Poly3.ext <;>
    (simp only [toPoly3Hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      M_tilde, shiftDownPoly_coeff];
     rw [mul_comm, Polynomial.coeff_mul_X_pow'];
     simp only [hqcr];
     dsimp [M4p, s4Equiv, s4List];
     try rfl)

def c4Lit : Fin 4 → Poly3
  | 0 => ⟨1, 1, 0⟩
  | 1 => ⟨0, 0, 0⟩
  | 2 => ⟨0, 0, 0⟩
  | 3 => ⟨1, 0, 0⟩

def r4Lit : Fin 4 → Poly3
  | 0 => ⟨1, 1, 0⟩
  | 1 => ⟨0, 0, 1⟩
  | 2 => ⟨0, 0, 0⟩
  | 3 => ⟨0, 0, 0⟩

def M4Lit : Matrix (Fin 4) (Fin 4) Poly3 := fun i j =>
  match i, j with
  | 0, 0 => ⟨1, 1, 0⟩
  | 0, 1 => ⟨0, 0, 1⟩
  | 0, 2 => ⟨0, 1, 1⟩
  | 0, 3 => ⟨0, 0, 1⟩
  | 1, 0 => ⟨1, 1, 0⟩
  | 1, 1 => ⟨0, 1, 1⟩
  | 1, 2 => ⟨0, 0, 1⟩
  | 1, 3 => ⟨0, 0, 0⟩
  | 2, 0 => ⟨1, 1, 1⟩
  | 2, 1 => ⟨0, 1, 1⟩
  | 2, 2 => ⟨0, 0, 1⟩
  | 2, 3 => ⟨0, 0, 0⟩
  | 3, 0 => ⟨1, 0, 0⟩
  | 3, 1 => ⟨-1, 0, 0⟩
  | 3, 2 => ⟨1, 1, 1⟩
  | 3, 3 => ⟨0, 1, 1⟩

lemma c4p_eq_lit : c4p = c4Lit := by
  funext i; fin_cases i <;> decide

lemma r4p_eq_lit : r4p = r4Lit := by
  funext i; fin_cases i <;> decide

lemma M4p_eq_lit : M4p = M4Lit := by
  funext i j; fin_cases i <;> fin_cases j <;> decide

def step4Lit (v : Poly3 × Poly3 × Poly3 × Poly3) : Poly3 × Poly3 × Poly3 × Poly3 :=
  ( ⟨1, 1, 0⟩ * v.1 + ⟨0, 0, 1⟩ * v.2.1 + ⟨0, 1, 1⟩ * v.2.2.1 + ⟨0, 0, 1⟩ * v.2.2.2,
    ⟨1, 1, 0⟩ * v.1 + ⟨0, 1, 1⟩ * v.2.1 + ⟨0, 0, 1⟩ * v.2.2.1,
    ⟨1, 1, 1⟩ * v.1 + ⟨0, 1, 1⟩ * v.2.1 + ⟨0, 0, 1⟩ * v.2.2.1,
    ⟨1, 0, 0⟩ * v.1 + ⟨-1, 0, 0⟩ * v.2.1 + ⟨1, 1, 1⟩ * v.2.2.1 + ⟨0, 1, 1⟩ * v.2.2.2 )

def iter4Lit : ℕ → Poly3 × Poly3 × Poly3 × Poly3 → Poly3 × Poly3 × Poly3 × Poly3
  | 0, v => v
  | t + 1, v => step4Lit (iter4Lit t v)

def dot4Lit (v : Poly3 × Poly3 × Poly3 × Poly3) : Poly3 :=
  ⟨1, 1, 0⟩ * v.1 + ⟨0, 0, 1⟩ * v.2.1

lemma mul_vec_M4Lit_eq (t : ℕ) :
    let v := (M4Lit ^ t) *ᵥ c4Lit
    (v 0, v 1, v 2, v 3) = iter4Lit t (c4Lit 0, c4Lit 1, c4Lit 2, c4Lit 3) := by
  induction t with
  | zero => simp [iter4Lit, Matrix.one_mulVec]
  | succ t ih =>
    dsimp only at ih ⊢
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hzero : (⟨0, 0, 0⟩ : Poly3) = 0 := rfl
    have h0 : (M4Lit *ᵥ ((M4Lit ^ t) *ᵥ c4Lit)) 0 =
        ⟨1, 1, 0⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 0 + ⟨0, 0, 1⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 1 +
        ⟨0, 1, 1⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 2 + ⟨0, 0, 1⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 3 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M4Lit, hzero]
    have h1 : (M4Lit *ᵥ ((M4Lit ^ t) *ᵥ c4Lit)) 1 =
        ⟨1, 1, 0⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 0 + ⟨0, 1, 1⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 1 +
        ⟨0, 0, 1⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M4Lit, hzero]
    have h2 : (M4Lit *ᵥ ((M4Lit ^ t) *ᵥ c4Lit)) 2 =
        ⟨1, 1, 1⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 0 + ⟨0, 1, 1⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 1 +
        ⟨0, 0, 1⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M4Lit, hzero]
    have h3 : (M4Lit *ᵥ ((M4Lit ^ t) *ᵥ c4Lit)) 3 =
        ⟨1, 0, 0⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 0 + ⟨-1, 0, 0⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 1 +
        ⟨1, 1, 1⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 2 + ⟨0, 1, 1⟩ * ((M4Lit ^ t) *ᵥ c4Lit) 3 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M4Lit, hzero]
    rw [h0, h1, h2, h3, iter4Lit, ← ih]
    rfl

lemma dot_M4p_eq_dot4Lit (t : ℕ) :
    dotProduct r4p (M4p ^ t *ᵥ c4p) = dot4Lit (iter4Lit t (c4Lit 0, c4Lit 1, c4Lit 2, c4Lit 3)) := by
  rw [r4p_eq_lit, M4p_eq_lit, c4p_eq_lit]
  rw [← mul_vec_M4Lit_eq t]
  have hzero : (⟨0, 0, 0⟩ : Poly3) = 0 := rfl
  simp [dotProduct, Fin.sum_univ_four, r4Lit, dot4Lit, hzero]

lemma toPoly3_dot_B4 (t : ℕ) :
    toPoly3Hom (dotProduct (r_tilde 4) ((M_tilde 4 ^ t) *ᵥ c_tilde 4)) =
      dotProduct r4p (M4p ^ t *ᵥ c4p) := by
  have hpow : ∀ m : ℕ, ∀ j : Fin 4,
      toPoly3Hom (((M_tilde 4 ^ m) *ᵥ c_tilde 4) (s4Equiv j)) = ((M4p ^ m) *ᵥ c4p) j := by
    intro m
    induction m with
    | zero => intro j; simp [toPoly3_c_tilde]
    | succ m ihm =>
      intro j
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
      change toPoly3Hom (∑ x : S_B 4, M_tilde 4 (s4Equiv j) x * ((M_tilde 4 ^ m) *ᵥ c_tilde 4) x) =
        ∑ x : Fin 4, M4p j x * ((M4p ^ m) *ᵥ c4p) x
      rw [map_sum]
      simp_rw [map_mul]
      exact (Fintype.sum_equiv s4Equiv (fun q : Fin 4 => M4p j q * ((M4p ^ m) *ᵥ c4p) q)
        (fun p : S_B 4 => toPoly3Hom (M_tilde 4 (s4Equiv j) p) *
          toPoly3Hom (((M_tilde 4 ^ m) *ᵥ c_tilde 4) p))
        (fun q => by rw [toPoly3_M_tilde, ihm])).symm
  change toPoly3Hom (∑ x : S_B 4, r_tilde 4 x * ((M_tilde 4 ^ t) *ᵥ c_tilde 4) x) =
    ∑ x : Fin 4, r4p x * (M4p ^ t *ᵥ c4p) x
  rw [map_sum]
  simp_rw [map_mul]
  exact (Fintype.sum_equiv s4Equiv (fun i : Fin 4 => r4p i * (M4p ^ t *ᵥ c4p) i)
    (fun p : S_B 4 => toPoly3Hom (r_tilde 4 p) * toPoly3Hom (((M_tilde 4 ^ t) *ᵥ c_tilde 4) p))
    (fun i => by rw [toPoly3_r_tilde, hpow t i])).symm

def vec4Closed (t : ℕ) : Poly3 × Poly3 × Poly3 × Poly3 :=
  if t = 0 then (⟨1, 1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩)
  else if t = 1 then (⟨1, 2, 2⟩, ⟨1, 2, 1⟩, ⟨1, 2, 2⟩, ⟨1, 2, 1⟩)
  else (⟨1, 2 * t, 2 * t * t + t - 1⟩, ⟨1, 2 * t, 2 * t * t + t - 2⟩,
    ⟨1, 2 * t, 2 * t * t + t - 1⟩, ⟨1, 2 * t, 2 * t * t + t - 1⟩)

lemma iter4Lit_eq_vec4Closed (t : ℕ) :
    iter4Lit t (c4Lit 0, c4Lit 1, c4Lit 2, c4Lit 3) = vec4Closed t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter4Lit, ih]
    rcases t with _ | _ | t
    · simp only [vec4Closed, step4Lit]; decide
    · simp only [vec4Closed, step4Lit]; decide
    · have h0 : t + 2 ≠ 0 := by omega
      have h1 : t + 2 ≠ 1 := by omega
      have h2 : t + 3 ≠ 0 := by omega
      have h3 : t + 3 ≠ 1 := by omega
      simp only [vec4Closed, step4Lit, h0, h1, h2, h3, ↓reduceIte]
      ext <;> simp only [Poly3.add_def, Poly3.mul_def] <;> push_cast <;> ring

lemma B4_vals_dec :
    dotProduct r4p (M4p ^ 15 *ᵥ c4p) = ⟨1, 31, 495⟩ ∧
    dotProduct r4p (M4p ^ 16 *ᵥ c4p) = ⟨1, 33, 560⟩ ∧
    dotProduct r4p (M4p ^ 17 *ᵥ c4p) = ⟨1, 35, 629⟩ := by
  rw [dot_M4p_eq_dot4Lit 15, dot_M4p_eq_dot4Lit 16, dot_M4p_eq_dot4Lit 17]
  rw [iter4Lit_eq_vec4Closed 15, iter4Lit_eq_vec4Closed 16, iter4Lit_eq_vec4Closed 17]
  refine ⟨by decide, by decide, by decide⟩

lemma poly_choose_eq_zero_of_eventually (n : ℕ) (c : ℕ → ℤ) (S₀ : ℕ)
    (hvan : ∀ s, S₀ ≤ s → ∑ j ∈ Finset.range (n + 1), c j * ((s - 2).choose j : ℤ) = 0)
    (hS2 : 2 ≤ S₀) :
    ∀ j ≤ n, c j = 0 := by
  let P : ℚ[X] := ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((c j : ℚ) / (Nat.factorial j : ℚ)) *
      ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (2 + i : ℚ))
  have hPeval : ∀ s : ℕ, 2 ≤ s →
      P.eval (s : ℚ) = ∑ j ∈ Finset.range (n + 1), (c j : ℚ) * ((s - 2).choose j : ℚ) := by
    intro s hs
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    have hprod_desc : ∀ j : ℕ,
        (∏ i ∈ Finset.range j, ((s : ℚ) - (2 + i : ℚ))) = ((Nat.descFactorial (s - 2) j : ℕ) : ℚ) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
        push_cast
        rcases le_or_gt j (s - 2) with hle | hgt
        · rw [Nat.cast_sub (by omega), Nat.cast_sub hs]; ring
        · have hdf : Nat.descFactorial (s - 2) j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
          rw [hdf]
          simp
    apply Finset.sum_congr rfl
    intro j _
    rw [hprod_desc j, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have hfac : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp
  have hPdeg : P.natDegree ≤ n := by
    dsimp [P]
    apply le_trans (Polynomial.natDegree_sum_le _ _)
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj => ?_⟩
    simp only [Function.comp_apply]
    rw [Finset.mem_range] at hj
    apply le_trans Polynomial.natDegree_mul_le
    simp only [Polynomial.natDegree_C, zero_add]
    apply le_trans (Polynomial.natDegree_prod_le _ _)
    have hsum : (∑ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (2 + (i : ℚ))).natDegree) ≤
        ∑ _i ∈ Finset.range j, 1 :=
      Finset.sum_le_sum fun i _ => le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
    exact le_trans hsum (by simp; omega)
  have hProots : ∀ s : ℕ, S₀ ≤ s → P.IsRoot (s : ℚ) := by
    intro s hs
    rw [Polynomial.IsRoot.def, hPeval s (le_trans hS2 hs)]
    have h0 := hvan s hs
    have hq := congr_arg (Int.cast (R := ℚ)) h0
    simpa using hq
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
      ((Finset.range (n + 1)).image (fun i : ℕ => ((S₀ + i : ℕ) : ℚ)))
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact hProots (S₀ + i) (by omega)
    · rw [Finset.card_image_of_injective]
      · simp; omega
      · intro a b h
        have h' : (S₀ + a : ℕ) = S₀ + b := Nat.cast_injective h
        omega
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hev := congr_arg (Polynomial.eval (2 + j : ℚ)) hP0
    rw [Polynomial.eval_zero, show (2 + j : ℚ) = ((2 + j : ℕ) : ℚ) from by push_cast; simp,
      hPeval (2 + j) (by omega)] at hev
    rw [Finset.sum_eq_single j] at hev
    · simp only [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, mul_one] at hev
      exact Int.cast_injective (α := ℚ) hev
    · intro r hr hne
      rw [Finset.mem_range] at hr
      rcases lt_trichotomy r j with hlt | heq | hgt
      · simp [ih r hlt (by omega)]
      · exact absurd heq hne
      · have hch : j.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
    · intro hmem; exfalso; apply hmem; exact Finset.mem_range.mpr (by omega)

theorem main_proof : ∃ T U : ℕ → ℕ → ℤ, IsTailTriangle T ∧ IsDiagonalTriangle T U ∧
    (∀ j, U j j = (3 : ℤ) ^ j) ∧ (∀ n, T n n = (2 : ℤ) ^ n) := by
  have hRes : ∀ B : ℕ, 2 ≤ B → ∃ A_B L_B : ℤ⟦X⟧, PowerSeries.coeff 0 L_B = 1 ∧
      ∀ n s : ℕ, (n + 1) * (Fintype.card (S_B B) + 1) + 1 ≤ s →
        (dotProduct (r_tilde B) ((M_tilde B ^ (s - 1)) *ᵥ c_tilde B)).coeff n =
          PowerSeries.coeff n (A_B * L_B ^ (s - 1)) := by
    intro B hB
    exact resolvent_matrix_stabilizes (M_tilde B) (r_tilde B) (c_tilde B) (det_one_sub_M0 B hB)
  have hEx_eq : ∀ B n s : ℕ, 1 ≤ s →
      (B = 4 ∧ n ≤ 5 ∨ n + 4 ≤ B) →
      excessCount s n =
        (dotProduct (r_tilde B) ((M_tilde B ^ (s - 1)) *ᵥ c_tilde B)).coeff n := by
    intro B n s hs hBn
    let M := max B (3 * (s + 1))
    have hBM : B ≤ M := le_max_left _ _
    have hM3 : 3 * (s + 1) ≤ M := le_max_right _ _
    have hB3 : 3 ≤ B := by rcases hBn with ⟨rfl, _⟩ | h <;> omega
    have htrunc : (dotProduct (r_vec M) ((Qcr_mat M ^ (s - 1)) *ᵥ c_vec M)).coeff (3 * s - 2 + n) =
        (dotProduct (r_vec B) ((Qcr_mat B ^ (s - 1)) *ᵥ c_vec B)).coeff (3 * s - 2 + n) := by
      apply truncation_invariance B M s n hs hB3 hBM
      intro p hp
      rcases hBn with ⟨rfl, hn⟩ | hn
      · have h5 : 5 ≤ p.1.1 + p.1.2 := by omega
        have hf := fPot_gt_of_B4 p.2.1 h5
        omega
      · exact fPot_gt_of_add (by omega)
    have h1 : excessCount s n =
        (dotProduct (r_vec M) ((Qcr_mat M ^ (s - 1)) *ᵥ c_vec M)).coeff (3 * s - 2 + n) := by
      simp only [excessCount, clusterSeries_coeff_eq_Qcr M s hs hM3]
    have h2 : (dotProduct (r_vec B) ((Qcr_mat B ^ (s - 1)) *ᵥ c_vec B)).coeff (3 * s - 2 + n) =
        (dotProduct (r_tilde B) ((M_tilde B ^ (s - 1)) *ᵥ c_tilde B)).coeff n := by
      rw [← dotProduct_r_tilde_eq B s hs, mul_comm (Polynomial.X ^ (3 * s - 2)),
        Polynomial.coeff_mul_X_pow']
      simp
    rw [h1, htrunc, h2]
  choose A_B L_B hL0_B hStab_B using fun B (hB : 2 ≤ B) => hRes B hB
  -- Define shifted A'_B := A_B * L_B so exponent is s - 2 for s >= 2
  let Ap : ∀ B, 2 ≤ B → ℤ⟦X⟧ := fun B hB => A_B B hB * L_B B hB
  have hStab_Ap : ∀ (B : ℕ) (hB : 2 ≤ B) (n s : ℕ),
      max 2 ((n + 1) * (Fintype.card (S_B B) + 1) + 1) ≤ s →
      (dotProduct (r_tilde B) ((M_tilde B ^ (s - 1)) *ᵥ c_tilde B)).coeff n =
        PowerSeries.coeff n (Ap B hB * L_B B hB ^ (s - 2)) := by
    intro B hB n s hs
    rw [hStab_B B hB n s (le_trans (le_max_right _ _) hs)]
    have hs2 : 2 ≤ s := le_trans (le_max_left _ _) hs
    rw [show s - 1 = (s - 2) + 1 by omega, pow_succ', ← mul_assoc]
  -- First evaluate B = 4 at n = 0, 1, 2 to get Ap(4) coeff 0 = 1, L(4) coeff 0 = 1, coeff 1 = 2, coeff 2 = 3
  have hB4_card : Fintype.card (S_B 4) = 4 := Fintype.card_congr s4Equiv.symm
  have hB4_bound : ∀ n ≤ 2, ∀ s : ℕ, s = 16 ∨ s = 17 ∨ s = 18 →
      max 2 ((n + 1) * (Fintype.card (S_B 4) + 1) + 1) ≤ s := by
    intro n hn s hs
    rw [hB4_card]
    rcases hs with rfl | rfl | rfl <;> omega
  let A4 := Ap 4 (by omega)
  let L4 := L_B 4 (by omega)
  have hL4_0 : PowerSeries.coeff 0 L4 = 1 := hL0_B 4 (by omega)
  have hB4_eval : ∀ s : ℕ, (s = 16 ∨ s = 17 ∨ s = 18) →
      PowerSeries.coeff 0 (A4 * L4 ^ (s - 2)) = (dotProduct r4p (M4p ^ (s - 1) *ᵥ c4p)).c0 ∧
      PowerSeries.coeff 1 (A4 * L4 ^ (s - 2)) = (dotProduct r4p (M4p ^ (s - 1) *ᵥ c4p)).c1 ∧
      PowerSeries.coeff 2 (A4 * L4 ^ (s - 2)) = (dotProduct r4p (M4p ^ (s - 1) *ᵥ c4p)).c2 := by
    intro s hs
    have h0 := (hStab_Ap 4 (by omega) 0 s (hB4_bound 0 (by omega) s hs)).symm
    have h1 := (hStab_Ap 4 (by omega) 1 s (hB4_bound 1 (by omega) s hs)).symm
    have h2 := (hStab_Ap 4 (by omega) 2 s (hB4_bound 2 (by omega) s hs)).symm
    have hp3 := toPoly3_dot_B4 (s - 1)
    have hp0 := congr_arg Poly3.c0 hp3
    have hp1 := congr_arg Poly3.c1 hp3
    have hp2 := congr_arg Poly3.c2 hp3
    simp only [toPoly3Hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hp0 hp1 hp2
    exact ⟨h0.trans hp0, h1.trans hp1, h2.trans hp2⟩
  have h16 := hB4_eval 16 (Or.inl rfl)
  have h17 := hB4_eval 17 (Or.inr (Or.inl rfl))
  have h18 := hB4_eval 18 (Or.inr (Or.inr rfl))
  rcases B4_vals_dec with ⟨hv15, hv16, hv17⟩
  rw [hv15] at h16
  rw [hv16] at h17
  rw [hv17] at h18
  have hpow0 : ∀ (g : ℤ⟦X⟧), PowerSeries.coeff 0 g = 1 → ∀ m : ℕ, PowerSeries.coeff 0 (g ^ m) = 1 := by
    intro g hg m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, coeff_mul_eq_sum, Finset.range_one, Finset.sum_singleton, hg, ih, mul_one]
  have hA4_0 : PowerSeries.coeff 0 A4 = 1 := by
    have h := h16.1
    rw [coeff_mul_eq_sum, Finset.range_one, Finset.sum_singleton, hpow0 L4 hL4_0 14, mul_one] at h
    exact h
  have hL4_expand : ∀ (f g : ℤ⟦X⟧) (hg0 : PowerSeries.coeff 0 g = 1) (n m : ℕ),
      PowerSeries.coeff n (f * g ^ m) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (f * (g - 1) ^ k) * (m.choose k : ℤ) := by
    intro f g hg0 n m
    have hgm1 : PowerSeries.coeff 0 (g - 1) = 0 := by rw [map_sub, hg0, PowerSeries.coeff_one]; simp
    have hsplit : g = (g - 1) + 1 := by ring
    conv_lhs =>
      rw [hsplit, add_pow, Finset.mul_sum, map_sum]
      simp only [one_pow, mul_one]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        PowerSeries.coeff n (f * ((g - 1) ^ k * (m.choose k : ℤ⟦X⟧))) =
          PowerSeries.coeff n (f * (g - 1) ^ k) * (m.choose k : ℤ) := by
      intro k _
      rw [← mul_assoc,
        show (m.choose k : ℤ⟦X⟧) = PowerSeries.C (m.choose k : ℤ) by simp,
        PowerSeries.coeff_mul_C]
    rw [Finset.sum_congr rfl hterm]
    have hs1 : (∑ k ∈ Finset.range (m + 1), PowerSeries.coeff n (f * (g - 1) ^ k) * (m.choose k : ℤ)) =
        ∑ k ∈ Finset.range (max (n + 1) (m + 1)), PowerSeries.coeff n (f * (g - 1) ^ k) * (m.choose k : ℤ) := by
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hs2 : (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (f * (g - 1) ^ k) * (m.choose k : ℤ)) =
        ∑ k ∈ Finset.range (max (n + 1) (m + 1)), PowerSeries.coeff n (f * (g - 1) ^ k) * (m.choose k : ℤ) := by
      apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [coeff_mul_pow_eq_zero f (g - 1) hgm1 k n hk]
    rw [hs1, ← hs2]
  have hT1_16 := h16.2.1
  have hT1_17 := h17.2.1
  rw [hL4_expand A4 L4 hL4_0 1 14, Finset.sum_range_succ, Finset.sum_range_one] at hT1_16
  rw [hL4_expand A4 L4 hL4_0 1 15, Finset.sum_range_succ, Finset.sum_range_one] at hT1_17
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.choose_one_right] at hT1_16 hT1_17
  have hT4_11 : PowerSeries.coeff 1 (A4 * (L4 - 1) ^ 1) = 2 := by omega
  have hT4_10 : PowerSeries.coeff 1 (A4 * (L4 - 1) ^ 0) = 3 := by omega
  have hA4_1 : PowerSeries.coeff 1 A4 = 3 := by simpa using hT4_10
  have hL4_1 : PowerSeries.coeff 1 L4 = 2 := by
    have hm := hT4_11
    rw [pow_one, coeff_mul_eq_sum, Finset.sum_range_succ, Finset.sum_range_one] at hm
    have hLm0 : PowerSeries.coeff 0 (L4 - 1) = 0 := by rw [map_sub, hL4_0, PowerSeries.coeff_one]; simp
    have hLm1 : PowerSeries.coeff 1 (L4 - 1) = PowerSeries.coeff 1 L4 := by
      rw [map_sub, PowerSeries.coeff_one]; simp
    rw [Nat.sub_self, hA4_0, hLm0, hLm1] at hm
    omega
  have hT2_16 := h16.2.2
  have hT2_17 := h17.2.2
  have hT2_18 := h18.2.2
  rw [hL4_expand A4 L4 hL4_0 2 14, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hT2_16
  rw [hL4_expand A4 L4 hL4_0 2 15, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hT2_17
  rw [hL4_expand A4 L4 hL4_0 2 16, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hT2_18
  have hc14 : Nat.choose 14 2 = 91 := by decide
  have hc15 : Nat.choose 15 2 = 105 := by decide
  have hc16 : Nat.choose 16 2 = 120 := by decide
  rw [hc14] at hT2_16
  rw [hc15] at hT2_17
  rw [hc16] at hT2_18
  norm_num at hT2_16 hT2_17 hT2_18
  have hT4_21 : PowerSeries.coeff 2 (A4 * (L4 - 1)) = 9 := by omega
  have hL4_2 : PowerSeries.coeff 2 L4 = 3 := by
    have hm := hT4_21
    rw [coeff_mul_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hm
    have hLm0 : PowerSeries.coeff 0 (L4 - 1) = 0 := by rw [map_sub, hL4_0, PowerSeries.coeff_one]; simp
    have hLm1 : PowerSeries.coeff 1 (L4 - 1) = 2 := by rw [map_sub, hL4_1, PowerSeries.coeff_one]; simp
    have hLm2 : PowerSeries.coeff 2 (L4 - 1) = PowerSeries.coeff 2 L4 := by
      rw [map_sub, PowerSeries.coeff_one]; simp
    rw [hA4_0, hA4_1, hLm0, hLm1, hLm2] at hm
    omega
  -- Stabilization helper between two pairs (A1, L1) and (A2, L2)
  have hAgree_of_ex : ∀ (A1 L1 A2 L2 : ℤ⟦X⟧) (n S₀ : ℕ),
      PowerSeries.coeff 0 L1 = 1 → PowerSeries.coeff 0 L2 = 1 → 2 ≤ S₀ →
      (∀ k ≤ n, ∀ s, S₀ ≤ s →
        PowerSeries.coeff k (A1 * L1 ^ (s - 2)) = PowerSeries.coeff k (A2 * L2 ^ (s - 2))) →
      (∀ k ≤ n, PowerSeries.coeff k A1 = PowerSeries.coeff k A2) ∧
      (∀ k ≤ n, PowerSeries.coeff k (A1 * (L1 - 1)) = PowerSeries.coeff k (A2 * (L2 - 1))) := by
    intro A1 L1 A2 L2 n S₀ hL10 hL20 hS2 heq
    have hk_pair : ∀ k ≤ n,
        PowerSeries.coeff k A1 = PowerSeries.coeff k A2 ∧
        PowerSeries.coeff k (A1 * (L1 - 1)) = PowerSeries.coeff k (A2 * (L2 - 1)) := by
      intro k hk
      let c : ℕ → ℤ := fun j =>
        PowerSeries.coeff k (A1 * (L1 - 1) ^ j) - PowerSeries.coeff k (A2 * (L2 - 1) ^ j)
      have hvan : ∀ s, S₀ ≤ s → ∑ j ∈ Finset.range (k + 1), c j * ((s - 2).choose j : ℤ) = 0 := by
        intro s hs
        have h1 := hL4_expand A1 L1 hL10 k (s - 2)
        have h2 := hL4_expand A2 L2 hL20 k (s - 2)
        have h3 := heq k hk s hs
        rw [h1, h2] at h3
        simp_rw [c, sub_mul, Finset.sum_sub_distrib]
        omega
      have hc0 := poly_choose_eq_zero_of_eventually k c S₀ hvan hS2
      constructor
      · have := hc0 0 (Nat.zero_le k)
        simpa [c] using sub_eq_zero.mp this
      · by_cases hk1 : 1 ≤ k
        · have := hc0 1 hk1
          simpa [c] using sub_eq_zero.mp this
        · have hk0 : k = 0 := by omega
          subst hk0
          have h10 : PowerSeries.coeff 0 (L1 - 1) = 0 := by rw [map_sub, hL10, PowerSeries.coeff_one]; simp
          have h20 : PowerSeries.coeff 0 (L2 - 1) = 0 := by rw [map_sub, hL20, PowerSeries.coeff_one]; simp
          rw [coeff_mul_eq_sum, coeff_mul_eq_sum, Finset.range_one, Finset.sum_singleton,
            Finset.sum_singleton, h10, h20, mul_zero, mul_zero]
    exact ⟨fun k hk => (hk_pair k hk).1, fun k hk => (hk_pair k hk).2⟩
  have hL_of_pair : ∀ (A1 L1 A2 L2 : ℤ⟦X⟧) (n : ℕ),
      PowerSeries.coeff 0 A1 = 1 → PowerSeries.coeff 0 L1 = 1 → PowerSeries.coeff 0 L2 = 1 →
      (∀ k ≤ n, PowerSeries.coeff k A1 = PowerSeries.coeff k A2) →
      (∀ k ≤ n, PowerSeries.coeff k (A1 * (L1 - 1)) = PowerSeries.coeff k (A2 * (L2 - 1))) →
      ∀ k ≤ n, PowerSeries.coeff k L1 = PowerSeries.coeff k L2 := by
    intro A1 L1 A2 L2 n hA10 hL10 hL20 hA hAL k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | k
      · rw [hL10, hL20]
      · have hmul := hAL (k + 1) hk
        have hpeel : ∀ (f g : ℕ → ℤ) (m : ℕ),
            ∑ i ∈ Finset.range (m + 1), f i * g (m - i) =
              (∑ i ∈ Finset.range m, f (i + 1) * g (m - (i + 1))) + f 0 * g m :=
          fun f g m => Finset.sum_range_succ' (fun i => f i * g (m - i)) m
        rw [coeff_mul_eq_sum, coeff_mul_eq_sum] at hmul
        rw [hpeel (fun i => PowerSeries.coeff i A1) (fun i => PowerSeries.coeff i (L1 - 1)) (k + 1),
          hpeel (fun i => PowerSeries.coeff i A2) (fun i => PowerSeries.coeff i (L2 - 1)) (k + 1)] at hmul
        have hA20 : PowerSeries.coeff 0 A2 = 1 := by rw [← hA 0 (Nat.zero_le _), hA10]
        rw [hA10, hA20, one_mul, one_mul] at hmul
        have hsum : ∑ i ∈ Finset.range (k + 1),
              PowerSeries.coeff (i + 1) A1 * PowerSeries.coeff (k + 1 - (i + 1)) (L1 - 1) =
            ∑ i ∈ Finset.range (k + 1),
              PowerSeries.coeff (i + 1) A2 * PowerSeries.coeff (k + 1 - (i + 1)) (L2 - 1) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [hA (i + 1) (by omega)]
          congr 1
          have hLih := ih (k + 1 - (i + 1)) (by omega) (by omega)
          rw [map_sub, map_sub, hLih]
        have hLm : PowerSeries.coeff (k + 1) (L1 - 1) = PowerSeries.coeff (k + 1) (L2 - 1) := by
          linear_combination hmul - hsum
        rw [map_sub, map_sub, PowerSeries.coeff_one] at hLm
        have hk0 : k + 1 ≠ 0 := by omega
        simp only [hk0, ↓reduceIte, sub_zero] at hLm
        exact hLm
  -- Now compare any B >= 4 with B = 4 at n = 0 to deduce (Ap B).coeff 0 = 1
  have hAp0 : ∀ (B : ℕ) (hB : 4 ≤ B), PowerSeries.coeff 0 (Ap B (by omega)) = 1 := by
    intro B hB
    let S₀ := max 2 (max ((0 + 1) * (Fintype.card (S_B B) + 1) + 1)
      ((0 + 1) * (Fintype.card (S_B 4) + 1) + 1))
    have h1 := (hAgree_of_ex (Ap B (by omega)) (L_B B (by omega)) A4 L4 0 S₀
      (hL0_B B (by omega)) hL4_0 (le_max_left _ _) ?_).1 0 le_rfl
    · rw [h1, hA4_0]
    · intro k hk s hs
      have hk0 : k = 0 := by omega
      subst hk0
      have hsB : max 2 ((0 + 1) * (Fintype.card (S_B B) + 1) + 1) ≤ s := by
        exact max_le (le_trans (le_max_left _ _) hs) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs))
      have hs4 : max 2 ((0 + 1) * (Fintype.card (S_B 4) + 1) + 1) ≤ s := by
        exact max_le (le_trans (le_max_left _ _) hs) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs))
      rw [← hStab_Ap B (by omega) 0 s hsB, ← hStab_Ap 4 (by omega) 0 s hs4]
      have hs1 : 1 ≤ s := by omega
      rw [← hEx_eq B 0 s hs1 (Or.inr (by omega)), ← hEx_eq 4 0 s hs1 (Or.inl ⟨rfl, by omega⟩)]
  -- Compare any B1, B2 >= n + 4
  have hStab_pair : ∀ (B1 B2 n : ℕ) (h1 : n + 4 ≤ B1) (h2 : n + 4 ≤ B2),
      (∀ k ≤ n, PowerSeries.coeff k (Ap B1 (by omega)) = PowerSeries.coeff k (Ap B2 (by omega))) ∧
      (∀ k ≤ n, PowerSeries.coeff k (L_B B1 (by omega)) = PowerSeries.coeff k (L_B B2 (by omega))) := by
    intro B1 B2 n h1 h2
    let S₀ := max 2 (max ((n + 1) * (Fintype.card (S_B B1) + 1) + 1)
      ((n + 1) * (Fintype.card (S_B B2) + 1) + 1))
    have hag := hAgree_of_ex (Ap B1 (by omega)) (L_B B1 (by omega))
      (Ap B2 (by omega)) (L_B B2 (by omega)) n S₀
      (hL0_B B1 (by omega)) (hL0_B B2 (by omega)) (le_max_left _ _) (by
        intro k hk s hs
        have hs1 : max 2 ((k + 1) * (Fintype.card (S_B B1) + 1) + 1) ≤ s := by
          have hm : k + 1 ≤ n + 1 := by omega
          have hm2 : (k + 1) * (Fintype.card (S_B B1) + 1) + 1 ≤
              (n + 1) * (Fintype.card (S_B B1) + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1
          exact max_le (le_trans (le_max_left _ _) hs) (le_trans hm2 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs)))
        have hs2 : max 2 ((k + 1) * (Fintype.card (S_B B2) + 1) + 1) ≤ s := by
          have hm : k + 1 ≤ n + 1 := by omega
          have hm2 : (k + 1) * (Fintype.card (S_B B2) + 1) + 1 ≤
              (n + 1) * (Fintype.card (S_B B2) + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1
          exact max_le (le_trans (le_max_left _ _) hs) (le_trans hm2 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs)))
        rw [← hStab_Ap B1 (by omega) k s hs1, ← hStab_Ap B2 (by omega) k s hs2]
        have hs_pos : 1 ≤ s := by omega
        rw [← hEx_eq B1 k s hs_pos (Or.inr (by omega)), ← hEx_eq B2 k s hs_pos (Or.inr (by omega))])
    exact ⟨hag.1, hL_of_pair (Ap B1 (by omega)) (L_B B1 (by omega))
      (Ap B2 (by omega)) (L_B B2 (by omega)) n (hAp0 B1 (by omega))
      (hL0_B B1 (by omega)) (hL0_B B2 (by omega)) hag.1 hag.2⟩
  -- Also B = 4 agrees with n + 4 for n <= 2
  have hB4_pair : ∀ n ≤ 2,
      (∀ k ≤ n, PowerSeries.coeff k (Ap (n + 4) (by omega)) = PowerSeries.coeff k A4) ∧
      (∀ k ≤ n, PowerSeries.coeff k (L_B (n + 4) (by omega)) = PowerSeries.coeff k L4) := by
    intro n hn
    let S₀ := max 2 (max ((n + 1) * (Fintype.card (S_B (n + 4)) + 1) + 1)
      ((n + 1) * (Fintype.card (S_B 4) + 1) + 1))
    have hag := hAgree_of_ex (Ap (n + 4) (by omega)) (L_B (n + 4) (by omega)) A4 L4 n S₀
      (hL0_B (n + 4) (by omega)) hL4_0 (le_max_left _ _) (by
        intro k hk s hs
        have hs1 : max 2 ((k + 1) * (Fintype.card (S_B (n + 4)) + 1) + 1) ≤ s := by
          have hm : k + 1 ≤ n + 1 := by omega
          have hm2 : (k + 1) * (Fintype.card (S_B (n + 4)) + 1) + 1 ≤
              (n + 1) * (Fintype.card (S_B (n + 4)) + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1
          exact max_le (le_trans (le_max_left _ _) hs) (le_trans hm2 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs)))
        have hs2 : max 2 ((k + 1) * (Fintype.card (S_B 4) + 1) + 1) ≤ s := by
          have hm : k + 1 ≤ n + 1 := by omega
          have hm2 : (k + 1) * (Fintype.card (S_B 4) + 1) + 1 ≤
              (n + 1) * (Fintype.card (S_B 4) + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1
          exact max_le (le_trans (le_max_left _ _) hs) (le_trans hm2 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs)))
        rw [← hStab_Ap (n + 4) (by omega) k s hs1, ← hStab_Ap 4 (by omega) k s hs2]
        have hs_pos : 1 ≤ s := by omega
        rw [← hEx_eq (n + 4) k s hs_pos (Or.inr (by omega)), ← hEx_eq 4 k s hs_pos (Or.inl ⟨rfl, by omega⟩)])
    exact ⟨hag.1, hL_of_pair (Ap (n + 4) (by omega)) (L_B (n + 4) (by omega)) A4 L4 n
      (hAp0 (n + 4) (by omega)) (hL0_B (n + 4) (by omega)) hL4_0 hag.1 hag.2⟩
  -- Define global A and L
  let A : ℤ⟦X⟧ := PowerSeries.mk fun n => PowerSeries.coeff n (Ap (n + 4) (by omega))
  let L : ℤ⟦X⟧ := PowerSeries.mk fun n => PowerSeries.coeff n (L_B (n + 4) (by omega))
  have hA_eq : ∀ n k, k ≤ n → PowerSeries.coeff k A = PowerSeries.coeff k (Ap (n + 4) (by omega)) := by
    intro n k hk
    simp only [A, PowerSeries.coeff_mk]
    exact (hStab_pair (k + 4) (n + 4) k le_rfl (by omega)).1 k le_rfl
  have hL_eq : ∀ n k, k ≤ n → PowerSeries.coeff k L = PowerSeries.coeff k (L_B (n + 4) (by omega)) := by
    intro n k hk
    simp only [L, PowerSeries.coeff_mk]
    exact (hStab_pair (k + 4) (n + 4) k le_rfl (by omega)).2 k le_rfl
  have hA0_g : PowerSeries.coeff 0 A = 1 := by
    rw [hA_eq 0 0 le_rfl, (hB4_pair 0 (by omega)).1 0 le_rfl, hA4_0]
  have hL0_g : PowerSeries.coeff 0 L = 1 := by
    rw [hL_eq 0 0 le_rfl, (hB4_pair 0 (by omega)).2 0 le_rfl, hL4_0]
  have hL1_g : PowerSeries.coeff 1 L = 2 := by
    rw [hL_eq 1 1 le_rfl, (hB4_pair 1 (by omega)).2 1 le_rfl, hL4_1]
  have hL2_g : PowerSeries.coeff 2 L = 3 := by
    rw [hL_eq 2 2 le_rfl, (hB4_pair 2 (by omega)).2 2 le_rfl, hL4_2]
  have hTail_g : ∀ n, ∃ s₀ : ℕ, ∀ s, max 2 s₀ ≤ s →
      excessCount s n = PowerSeries.coeff n (A * L ^ (s - 2)) := by
    intro n
    refine ⟨(n + 1) * (Fintype.card (S_B (n + 4)) + 1) + 1, fun s hs => ?_⟩
    have hs1 : 1 ≤ s := by omega
    rw [hEx_eq (n + 4) n s hs1 (Or.inr le_rfl), hStab_Ap (n + 4) (by omega) n s hs]
    rw [coeff_mul_eq_sum, coeff_mul_eq_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hA_eq n i (by omega)]
    congr 1
    exact (coeff_pow_congr L (L_B (n + 4) (by omega)) n (hL_eq n) (s - 2) (n - i) (by omega)).symm
  exact exists_triangles_of_series A L hA0_g hL0_g hL1_g hL2_g hTail_g

end ResolventAndSolution

end OMA.OeisA393487Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a393487.main :=
  OMA.OeisA393487Proof.main_proof


