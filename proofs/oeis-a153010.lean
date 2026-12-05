import OMAStatements.S_oeis_a153010
import Mathlib

/-! Proof. Write `φ K = (1 + X)(1 - X)⁻¹ ∏_{k=1}^K (1 + X^(2^k-1) + 2X^(2^k))`, so that
`toothpickGF K = X * φ K`. Multiplying by the next factor only changes coefficients from
`2^(K+1) - 1` on, and from there on `coeff m (φ K) = 2·4^K`. So `av m := coeff m (φ m)` is the
stable coefficient and `A153006 (m + 1) = av m`. For `n = 2^K + r` with `K ≥ 1`:
* `r = 0`: `A153006 n = 2·4^(K-1) + 1`, so `A153007 n = 2^(K-1) - 1`;
* `1 ≤ r ≤ 2^K - 2`: `A153006 n = 2·4^(K-1) + A153006 (r+1) + 2·A153006 r`, which gives
  `A153007 n = t(2r+1) - (r+1)² + A153007 (r+1) + 2·A153007 r > 0` with `t = 2^(K-1)`;
* `r = 2^K - 1`: `A153006 n = 4^K + 2·A153006 (2^K - 1)`, so `A153007 n = 0`.
Hence `A153007 n = 0` iff `n ≤ 2` or `n = 2^j - 1`, whose enumeration is `0, 1, 2, 2^(n-1) - 1`. -/

namespace OMA.P_a153010
open OMA.S_oeis_a153010 PowerSeries

noncomputable def fac (k : ℕ) : PowerSeries ℚ := 1 + X ^ (2 ^ k - 1) + 2 * X ^ (2 ^ k)

noncomputable def φ (K : ℕ) : PowerSeries ℚ :=
  (1 + X) * (1 - X)⁻¹ * ∏ k ∈ Finset.Icc 1 K, fac k

lemma tgf_eq (K : ℕ) : toothpickGF K = X * φ K := by
  unfold toothpickGF φ fac; ring

lemma φ_succ (K : ℕ) : φ (K + 1) = φ K * fac (K + 1) := by
  unfold φ
  rw [Finset.prod_Icc_succ_top (by omega)]
  ring

lemma coeff_two_mul (m : ℕ) (F : PowerSeries ℚ) : coeff m (2 * F) = 2 * coeff m F := by
  rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from (map_ofNat C 2).symm, coeff_C_mul]

lemma coeff_three_mul (m : ℕ) (F : PowerSeries ℚ) : coeff m (3 * F) = 3 * coeff m F := by
  rw [show (3 : PowerSeries ℚ) = C (3 : ℚ) from (map_ofNat C 3).symm, coeff_C_mul]

lemma coeff_φ_succ (K m : ℕ) : coeff m (φ (K + 1)) =
    coeff m (φ K) + (if 2 ^ (K + 1) - 1 ≤ m then coeff (m - (2 ^ (K + 1) - 1)) (φ K) else 0) +
      2 * (if 2 ^ (K + 1) ≤ m then coeff (m - 2 ^ (K + 1)) (φ K) else 0) := by
  rw [φ_succ, fac, show φ K * (1 + X ^ (2 ^ (K + 1) - 1) + 2 * X ^ (2 ^ (K + 1))) =
      φ K + X ^ (2 ^ (K + 1) - 1) * φ K + 2 * (X ^ (2 ^ (K + 1)) * φ K) by ring,
    map_add, map_add, coeff_two_mul, coeff_X_pow_mul', coeff_X_pow_mul']

lemma inv_one_sub : (1 - X : PowerSeries ℚ)⁻¹ = mk 1 :=
  ((eq_inv_iff_mul_eq_one (by simp)).mpr (mk_one_mul_one_sub_eq_one ℚ)).symm

lemma coeff_φ_zero (m : ℕ) : coeff m (φ 0) = if m = 0 then 1 else 2 := by
  have h : φ 0 = mk 1 + X * mk 1 := by
    unfold φ; rw [inv_one_sub]; simp; ring
  rw [h, map_add]
  rcases m with _ | m
  · simp
  · rw [coeff_succ_X_mul]; simp; norm_num

lemma coeff_φ_top : ∀ K m, 2 ^ (K + 1) - 1 ≤ m → coeff m (φ K) = 2 * 4 ^ K
  | 0, m, h => by rw [coeff_φ_zero, if_neg (by omega)]; norm_num
  | K + 1, m, h => by
    have e : 2 ^ (K + 1 + 1) = 2 * 2 ^ (K + 1) := by ring
    have p : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
    rw [coeff_φ_succ, if_pos (by omega), if_pos (by omega), coeff_φ_top K m (by omega),
      coeff_φ_top K _ (by omega), coeff_φ_top K _ (by omega)]
    ring

lemma coeff_φ_stab (K m : ℕ) (hm : m < 2 ^ (K + 1) - 1) :
    ∀ j, coeff m (φ (K + j)) = coeff m (φ K)
  | 0 => rfl
  | j + 1 => by
    have hp : 2 ^ (K + 1) ≤ 2 ^ (K + j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← add_assoc, coeff_φ_succ, if_neg (by omega), if_neg (by omega), coeff_φ_stab K m hm j]
    ring

noncomputable def av (m : ℕ) : ℚ := coeff m (φ m)

lemma lt_pow (m : ℕ) : m < 2 ^ (m + 1) - 1 := by
  have : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
  omega

lemma coeff_φ_eq (K m : ℕ) (hm : m < 2 ^ (K + 1) - 1) : coeff m (φ K) = av m := by
  unfold av
  rcases le_total K m with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (coeff_φ_stab K (K + j) hm j).symm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact coeff_φ_stab m m (lt_pow m) j

lemma b_zero : A153006 0 = 0 := by simp [A153006, tgf_eq]

lemma b_succ (n : ℕ) : A153006 (n + 1) = av n := by
  have h1 := lt_pow n
  have h2 : 2 ^ (n + 1) ≤ 2 ^ (n + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [A153006, tgf_eq, coeff_succ_X_mul, coeff_φ_eq _ _ (by omega)]

lemma av_zero : av 0 = 1 := by
  rw [av, coeff_φ_zero, if_pos rfl]

/-- The block recursion, at level `J + 1`. -/
lemma block (J r : ℕ) (hr : r < 2 ^ (J + 1)) :
    av (2 ^ (J + 1) - 1 + r) = 2 * 4 ^ J + (if r < 2 ^ (J + 1) - 1 then av r else 2 * 4 ^ J) +
      2 * (if 1 ≤ r then av (r - 1) else 0) := by
  have hp : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
  have e2 : 2 ^ (J + 1 + 1) = 2 * 2 ^ (J + 1) := by ring
  rw [← coeff_φ_eq (J + 1) _ (by omega), coeff_φ_succ, coeff_φ_top J _ (by omega),
    if_pos (by omega)]
  have hmid : coeff (2 ^ (J + 1) - 1 + r - (2 ^ (J + 1) - 1)) (φ J) =
      (if r < 2 ^ (J + 1) - 1 then av r else 2 * 4 ^ J) := by
    rw [show 2 ^ (J + 1) - 1 + r - (2 ^ (J + 1) - 1) = r by omega]
    split_ifs with h
    · exact coeff_φ_eq J r h
    · exact coeff_φ_top J r (by omega)
  have hlast : (if 2 ^ (J + 1) ≤ 2 ^ (J + 1) - 1 + r then
        coeff (2 ^ (J + 1) - 1 + r - 2 ^ (J + 1)) (φ J) else 0) =
      (if 1 ≤ r then av (r - 1) else 0) := by
    by_cases h1 : 1 ≤ r
    · rw [if_pos (by omega), if_pos h1, show 2 ^ (J + 1) - 1 + r - 2 ^ (J + 1) = r - 1 by omega]
      exact coeff_φ_eq J (r - 1) (by omega)
    · rw [if_neg (by omega), if_neg h1]
  rw [hmid, hlast]

/-! ### The zero set -/

def InZ (n : ℕ) : Prop := n ≤ 2 ∨ ∃ j, n = 2 ^ j - 1

lemma E_eq (n : ℕ) : A153007 n = (n : ℚ) * (n + 1) / 2 - A153006 n := rfl

lemma not_InZ_pow (J : ℕ) (hJ : 1 ≤ J) : ¬ InZ (2 ^ (J + 1)) := by
  have e : 2 ^ (J + 1) = 2 * 2 ^ J := by ring
  have hJ2 : 2 ≤ 2 ^ J := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ
  rintro (h | ⟨j, hj⟩)
  · omega
  · rcases j with _ | j
    · simp at hj
    · have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega

lemma not_InZ_mid (J n : ℕ) (h1 : 2 ^ (J + 1) < n) (h2 : n < 2 ^ (J + 2) - 1) : ¬ InZ n := by
  have hp : 2 ≤ 2 ^ (J + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rintro (h | ⟨j, rfl⟩)
  · omega
  · have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have a1 : 2 ^ (J + 1) < 2 ^ j := by omega
    have a2 : 2 ^ j < 2 ^ (J + 2) := by omega
    have b1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a1
    have b2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a2
    omega

theorem key : ∀ K n, n < 2 ^ K → 0 ≤ A153007 n ∧ (A153007 n = 0 ↔ InZ n)
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this
    rw [E_eq, b_zero]
    simp [InZ]
  | K + 1, n, h => by
    by_cases hlt : n < 2 ^ K
    · exact key K n hlt
    rcases K with _ | J
    · -- n = 1
      have : n = 1 := by simp at h hlt; omega
      subst this
      rw [E_eq, show (1 : ℕ) = 0 + 1 from rfl, b_succ, av_zero]
      refine ⟨by norm_num, ⟨fun _ => Or.inl (by norm_num), fun _ => by norm_num⟩⟩
    · obtain ⟨r, rfl⟩ : ∃ r, n = 2 ^ (J + 1) + r := ⟨n - 2 ^ (J + 1), by omega⟩
      have e2 : 2 ^ (J + 1 + 1) = 2 * 2 ^ (J + 1) := by ring
      have e4 : 2 ^ (J + 2) = 4 * 2 ^ J := by ring
      have e1 : 2 ^ (J + 1) = 2 * 2 ^ J := by ring
      have hp : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
      have hr : r < 2 ^ (J + 1) := by omega
      have hb : A153006 (2 ^ (J + 1) + r) = av (2 ^ (J + 1) - 1 + r) := by
        rw [show 2 ^ (J + 1) + r = (2 ^ (J + 1) - 1 + r) + 1 by omega, b_succ]
      have hB := block J r hr
      set t : ℚ := (2 : ℚ) ^ J with ht
      have ht1 : (1 : ℚ) ≤ t := one_le_pow₀ (by norm_num)
      have hcast : ((2 ^ (J + 1) + r : ℕ) : ℚ) = 2 * t + r := by push_cast; ring
      have h4 : (4 : ℚ) ^ J = t ^ 2 := by rw [ht, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [E_eq, hb, hB, hcast, h4]
      rcases Nat.eq_zero_or_pos r with rfl | hr1
      · -- r = 0
        rw [if_pos (by omega), if_neg (by omega), av_zero]
        simp only [Nat.cast_zero, add_zero, mul_zero]
        rcases Nat.eq_zero_or_pos J with rfl | hJ
        · simp only [pow_zero] at ht
          rw [ht]
          refine ⟨by norm_num, ⟨fun _ => Or.inl (by norm_num), fun _ => by norm_num⟩⟩
        · have ht2 : (2 : ℚ) ≤ t := by
            rw [ht]
            calc (2 : ℚ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hJ
          refine ⟨by nlinarith, ⟨fun h0 => absurd h0 (by nlinarith), fun hz => ?_⟩⟩
          exact absurd (by simpa using hz) (not_InZ_pow J hJ)
      · by_cases htop : r = 2 ^ (J + 1) - 1
        · -- r = 2^(J+1) - 1
          rw [if_neg (by omega), if_pos (show 1 ≤ r by omega)]
          have hrm : r - 1 + 1 = 2 ^ (J + 1) - 1 := by omega
          have hk := key (J + 1) (2 ^ (J + 1) - 1) (by omega)
          have hz : A153007 (2 ^ (J + 1) - 1) = 0 := hk.2.mpr (Or.inr ⟨J + 1, rfl⟩)
          rw [E_eq, ← hrm, b_succ] at hz
          have hcr : ((r - 1 + 1 : ℕ) : ℚ) = 2 * t - 1 := by
            rw [hrm]; push_cast [Nat.cast_sub hp]; rw [ht]; ring
          have hcr' : (r : ℚ) = 2 * t - 1 := by
            have : r = r - 1 + 1 := by omega
            rw [this]; exact hcr
          rw [hcr] at hz
          rw [hcr']
          have hav : av (r - 1) = (2 * t - 1) * (2 * t - 1 + 1) / 2 := by linarith
          rw [hav]
          refine ⟨by nlinarith, ⟨fun _ => Or.inr ⟨J + 2, by omega⟩, fun _ => by ring⟩⟩
        · -- the middle of the block
          have hr2 : r ≤ 2 ^ (J + 1) - 2 := by omega
          rw [if_pos (by omega), if_pos (show 1 ≤ r by omega)]
          have k1 := key (J + 1) r hr
          have k2 := key (J + 1) (r + 1) (by omega)
          rw [E_eq, b_succ] at k2
          have hr' : r = (r - 1) + 1 := by omega
          have k1' := k1.1
          rw [E_eq, hr', b_succ] at k1'
          rw [← hr'] at k1'
          have hrq : (1 : ℚ) ≤ r := by exact_mod_cast hr1
          have hrt : (r : ℚ) ≤ 2 * t - 2 := by
            have : ((2 ^ (J + 1) - 2 : ℕ) : ℚ) = 2 * t - 2 := by
              push_cast [Nat.cast_sub (show 2 ≤ 2 ^ (J + 1) by omega)]; rw [ht]; ring
            rw [← this]; exact_mod_cast hr2
          push_cast at k2
          have hpos : 0 < (2 * t + r) * (2 * t + r + 1) / 2 -
              (2 * t ^ 2 + av r + 2 * av (r - 1)) := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hrq) (sub_nonneg.mpr hrt)]
          refine ⟨hpos.le, ⟨fun h0 => absurd h0 hpos.ne', fun hz => absurd hz ?_⟩⟩
          exact not_InZ_mid J _ (by omega) (by omega)

/-! ### The enumeration -/

def f (n : ℕ) : ℕ := if n ≤ 2 then n else 2 ^ (n - 1) - 1

lemma f_mono : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold f
  by_cases h : n + 1 ≤ 2
  · rw [if_pos (by omega), if_pos h]; omega
  · rw [if_neg h]
    by_cases h' : n ≤ 2
    · rw [if_pos h']
      have : n = 2 := by omega
      subst this; norm_num
    · rw [if_neg h']
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [show k + 3 + 1 - 1 = k + 3 by omega, show k + 3 - 1 = k + 2 by omega]
      have : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
      have : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
      omega

lemma range_f : Set.range f = {m | InZ m} := by
  ext m
  simp only [Set.mem_range, Set.mem_ofPred_eq, InZ, f]
  constructor
  · rintro ⟨n, rfl⟩
    split_ifs with h
    · exact Or.inl h
    · exact Or.inr ⟨n - 1, rfl⟩
  · rintro (h | ⟨j, rfl⟩)
    · exact ⟨m, if_pos h⟩
    · rcases j with _ | _ | j
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨j + 3, ?_⟩
        rw [if_neg (by omega), show j + 3 - 1 = j + 2 by omega]

lemma zero_iff (m : ℕ) : A153007 m = 0 ↔ InZ m := (key m m Nat.lt_two_pow_self).2

lemma nth_eq : Nat.nth (fun m => A153007 m = 0) = f := by
  have hp : (fun m => A153007 m = 0) = InZ := funext fun m => propext (zero_iff m)
  rw [hp]
  have hR : Set.range f = Set.ofPred InZ := by rw [range_f]
  have hinf : (Set.ofPred InZ).Infinite := by
    rw [← hR]; exact Set.infinite_range_of_injective f_mono.injective
  exact (StrictMono.range_inj (Nat.nth_strictMono hinf) f_mono).mp
    (by rw [Nat.range_nth_of_infinite hinf, hR])

lemma a_eq (n : ℕ) : a n = f n := by
  unfold a; rw [nth_eq]

lemma f_big (k : ℕ) : f (k + 3) = 2 ^ (k + 2) - 1 := by
  unfold f; rw [if_neg (by omega), show k + 3 - 1 = k + 2 by omega]

lemma f_cast (k : ℕ) : (f (k + 3) : ℚ) = 2 ^ (k + 2) - 1 := by
  rw [f_big]; push_cast [Nat.cast_sub (Nat.one_le_two_pow)]; ring

theorem result : type_of% @OMA.S_oeis_a153010.main := by
  refine ⟨?_, ?_, ?_⟩
  · have expand : (PowerSeries.mk fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X)) =
        PowerSeries.mk (fun n => (a n : ℚ)) - 3 * (X ^ 1 * PowerSeries.mk fun n => (a n : ℚ)) +
          2 * (X ^ 2 * PowerSeries.mk fun n => (a n : ℚ)) := by ring
    have rhs : (X : PowerSeries ℚ) * (1 - X - X ^ 2 + 2 * X ^ 3) =
        X ^ 1 - X ^ 2 - X ^ 3 + 2 * X ^ 4 := by ring
    rw [expand, rhs]
    ext m
    rw [map_add, map_sub, coeff_three_mul, coeff_two_mul, coeff_X_pow_mul', coeff_X_pow_mul',
      map_add, map_sub, map_sub, coeff_two_mul, coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_X_pow,
      coeff_mk]
    simp only [coeff_mk, a_eq]
    rcases m with _ | _ | _ | _ | _ | k
    · simp [f]
    · simp [f]
    · simp [f]; norm_num
    · simp [f]; norm_num
    · simp [f]; norm_num
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
      rw [show k + 1 + 1 + 1 + 1 + 1 = (k + 2) + 3 by ring,
        show (k + 2) + 3 - 1 = (k + 1) + 3 by omega, show (k + 2) + 3 - 2 = k + 3 by omega,
        f_cast, f_cast, f_cast]
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    rw [a_eq, a_eq, a_eq, show k + 5 - 1 = (k + 1) + 3 by omega,
      show k + 5 - 2 = k + 3 by omega, show k + 5 = (k + 2) + 3 by ring, f_big, f_big, f_big]
    have h1 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (k + 1 + 2) := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ (k + 2 + 2) := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
    ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [a_eq, f_big, show k + 3 - 1 = k + 2 by omega]

end OMA.P_a153010

theorem OMA.solution : type_of% @OMA.S_oeis_a153010.main := OMA.P_a153010.result
