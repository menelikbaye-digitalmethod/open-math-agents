import OMAStatements.S_oeis_a304177
import Mathlib

namespace OEISA304177Proof

open OMA.S_oeis_a304177

private lemma two_pow_ge_four {m : ℕ} (hm : 2 ≤ m) : 4 ≤ 2 ^ m :=
  calc 4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm

private lemma fermat_ge_17 {m : ℕ} (hm : 2 ≤ m) : 17 ≤ 2 ^ 2 ^ m + 1 := by
  have h4 : 4 ≤ 2 ^ m := two_pow_ge_four hm
  have h16 : 16 ≤ 2 ^ 2 ^ m :=
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right (by decide) h4
  omega

private lemma two_pow_two_pow_mod_three : ∀ k : ℕ, 1 ≤ k → (2 ^ 2 ^ k) % 3 = 1
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := two_pow_two_pow_mod_three (k + 1) (by omega)
    have hsq : 2 ^ 2 ^ (k + 2) = (2 ^ 2 ^ (k + 1)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hsq, Nat.pow_mod, ih]

private lemma two_pow_two_pow_mod_five : ∀ k : ℕ, 2 ≤ k → (2 ^ 2 ^ k) % 5 = 1
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := two_pow_two_pow_mod_five (k + 2) (by omega)
    have hsq : 2 ^ 2 ^ (k + 3) = (2 ^ 2 ^ (k + 2)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hsq, Nat.pow_mod, ih]

private lemma fermat_int_mod_three {m : ℕ} (hm : 2 ≤ m) :
    ((2 ^ 2 ^ m + 1 : ℕ) : ℤ) % 3 = 2 := by
  have h := two_pow_two_pow_mod_three m (by omega)
  omega

private lemma fermat_int_mod_five {m : ℕ} (hm : 2 ≤ m) :
    ((2 ^ 2 ^ m + 1 : ℕ) : ℤ) % 5 = 2 := by
  have h := two_pow_two_pow_mod_five m hm
  omega

private lemma leg_three_two : @legendreSym 3 ⟨by decide⟩ 2 = -1 := by decide

private lemma leg_five_two : @legendreSym 5 ⟨by decide⟩ 2 = -1 := by decide

private lemma exists_sq {K : Type*} [Field K] [IsAlgClosed K] (a : K) :
    ∃ s : K, s ^ 2 = a := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C a).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2) a]
    decide
  rcases IsAlgClosed.exists_root _ hdeg with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hs
  exact hs

private lemma vSeq_eq_add_pow {R : Type*} [CommRing R] (x : ℤ) (a b : R)
    (hab : a * b = 1) (hsum : a + b = (x : R)) (i : ℕ) :
    (vSeq x i : R) = a ^ (2 ^ i) + b ^ (2 ^ i) := by
  induction i with
  | zero => simpa [vSeq] using hsum.symm
  | succ i ih =>
    have hprod : a ^ (2 ^ i) * b ^ (2 ^ i) = 1 := by rw [← mul_pow, hab, one_pow]
    rw [vSeq]
    push_cast
    rw [ih, pow_succ 2 i, pow_mul, pow_mul]
    linear_combination 2 * hprod

private lemma bSeq_eq_add_pow {R : Type*} [CommRing R] (a b : R)
    (hab : a * b = 1) (hsum : a + b = 8) :
    ∀ n : ℕ, (bSeq n : R) = a ^ (2 * n + 1) + b ^ (2 * n + 1)
  | 0 => by simpa [bSeq] using hsum.symm
  | 1 => by
    simp only [bSeq, Int.cast_ofNat]
    calc (488 : R) = 8 ^ 3 - 3 * 1 * 8 := by norm_num
      _ = (a + b) ^ 3 - 3 * (a * b) * (a + b) := by rw [hsum, hab]
      _ = a ^ 3 + b ^ 3 := by ring
  | n + 2 => by
    have ih1 := bSeq_eq_add_pow a b hab hsum (n + 1)
    have ih0 := bSeq_eq_add_pow a b hab hsum n
    have h2 : a ^ 2 + b ^ 2 = 62 := by
      linear_combination (a + b + 8) * hsum - 2 * hab
    have hab2 : (a * b) ^ 2 = 1 := by rw [hab, one_pow]
    have hc1 : a ^ 2 * b ^ (2 * (n + 1) + 1) = b ^ (2 * n + 1) := by
      have hb : b ^ (2 * (n + 1) + 1) = b ^ 2 * b ^ (2 * n + 1) := by ring
      rw [hb]
      calc a ^ 2 * (b ^ 2 * b ^ (2 * n + 1)) = (a * b) ^ 2 * b ^ (2 * n + 1) := by ring
        _ = b ^ (2 * n + 1) := by rw [hab2, one_mul]
    have hc2 : b ^ 2 * a ^ (2 * (n + 1) + 1) = a ^ (2 * n + 1) := by
      have ha : a ^ (2 * (n + 1) + 1) = a ^ 2 * a ^ (2 * n + 1) := by ring
      rw [ha]
      calc b ^ 2 * (a ^ 2 * a ^ (2 * n + 1)) = (a * b) ^ 2 * a ^ (2 * n + 1) := by ring
        _ = a ^ (2 * n + 1) := by rw [hab2, one_mul]
    have he1 : a ^ 2 * a ^ (2 * (n + 1) + 1) = a ^ (2 * (n + 2) + 1) := by ring
    have he2 : b ^ 2 * b ^ (2 * (n + 1) + 1) = b ^ (2 * (n + 2) + 1) := by ring
    simp only [bSeq, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ih1, ih0]
    linear_combination -(a ^ (2 * (n + 1) + 1) + b ^ (2 * (n + 1) + 1)) * h2 + hc1 + hc2 + he1 + he2

private lemma cSeq_eq_add_pow {R : Type*} [CommRing R] (a b : R)
    (hab : a * b = 1) (hsum : a + b = 22) :
    ∀ n : ℕ, (cSeq n : R) = a ^ (2 * n + 1) + b ^ (2 * n + 1)
  | 0 => by simpa [cSeq] using hsum.symm
  | 1 => by
    simp only [cSeq, Int.cast_ofNat]
    calc (10582 : R) = 22 ^ 3 - 3 * 1 * 22 := by norm_num
      _ = (a + b) ^ 3 - 3 * (a * b) * (a + b) := by rw [hsum, hab]
      _ = a ^ 3 + b ^ 3 := by ring
  | n + 2 => by
    have ih1 := cSeq_eq_add_pow a b hab hsum (n + 1)
    have ih0 := cSeq_eq_add_pow a b hab hsum n
    have h2 : a ^ 2 + b ^ 2 = 482 := by
      linear_combination (a + b + 22) * hsum - 2 * hab
    have hab2 : (a * b) ^ 2 = 1 := by rw [hab, one_pow]
    have hc1 : a ^ 2 * b ^ (2 * (n + 1) + 1) = b ^ (2 * n + 1) := by
      have hb : b ^ (2 * (n + 1) + 1) = b ^ 2 * b ^ (2 * n + 1) := by ring
      rw [hb]
      calc a ^ 2 * (b ^ 2 * b ^ (2 * n + 1)) = (a * b) ^ 2 * b ^ (2 * n + 1) := by ring
        _ = b ^ (2 * n + 1) := by rw [hab2, one_mul]
    have hc2 : b ^ 2 * a ^ (2 * (n + 1) + 1) = a ^ (2 * n + 1) := by
      have ha : a ^ (2 * (n + 1) + 1) = a ^ 2 * a ^ (2 * n + 1) := by ring
      rw [ha]
      calc b ^ 2 * (a ^ 2 * a ^ (2 * n + 1)) = (a * b) ^ 2 * a ^ (2 * n + 1) := by ring
        _ = a ^ (2 * n + 1) := by rw [hab2, one_mul]
    have he1 : a ^ 2 * a ^ (2 * (n + 1) + 1) = a ^ (2 * (n + 2) + 1) := by ring
    have he2 : b ^ 2 * b ^ (2 * (n + 1) + 1) = b ^ (2 * (n + 2) + 1) := by ring
    simp only [cSeq, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ih1, ih0]
    linear_combination -(a ^ (2 * (n + 1) + 1) + b ^ (2 * (n + 1) + 1)) * h2 + hc1 + hc2 + he1 + he2

private lemma two_ne_zero_of_char_odd {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : Nat.Prime p) (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h2
  have hcast : ((2 : ℕ) : K) = 0 := by exact_mod_cast h2
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp hcast
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := hp.two_le
  omega

private lemma inkeri_backward (x : ℤ) {m : ℕ} (hm : 2 ≤ m)
    (hdvd : ((2 ^ 2 ^ m + 1 : ℕ) : ℤ) ∣ vSeq x (2 ^ m - 2)) :
    Nat.Prime (2 ^ 2 ^ m + 1) := by
  set F : ℕ := 2 ^ 2 ^ m + 1
  have hF17 : 17 ≤ F := fermat_ge_17 hm
  have h4 : 4 ≤ 2 ^ m := two_pow_ge_four hm
  set p : ℕ := F.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ F := Nat.minFac_dvd F
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    have hF_odd : F % 2 = 1 := by
      have hpow : (2 ^ 2 ^ m) % 2 = 0 := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ m ≠ 0) with ⟨t, ht⟩
        rw [ht, pow_succ]
        omega
      dsimp [F]
      omega
    omega
  have : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have h2_ne : (2 : K) ≠ 0 := two_ne_zero_of_char_odd p hp hp2
  let x0 : ZMod p := (x : ZMod p)
  let delta0 : ZMod p := x0 ^ 2 - 4
  rcases exists_sq (algebraMap (ZMod p) K delta0) with ⟨d, hd⟩
  have hd_x : d ^ 2 = (algebraMap (ZMod p) K x0) ^ 2 - 4 := by
    rw [hd, map_sub, map_pow, map_ofNat]
  let a : K := (algebraMap (ZMod p) K x0 + d) / 2
  let b : K := (algebraMap (ZMod p) K x0 - d) / 2
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h2_ne h2_ne)]
    linear_combination -hd_x
  have hba : b * a = 1 := by rw [mul_comm, hab]
  have hsum : a + b = (x : K) := by
    have hx_eq : algebraMap (ZMod p) K x0 = (x : K) := map_intCast (algebraMap (ZMod p) K) x
    dsimp [a, b]
    rw [← add_div, hx_eq, div_eq_iff h2_ne]
    ring
  let u : Kˣ := ⟨a, b, hab, hba⟩
  have hv_dvd_p : (p : ℤ) ∣ vSeq x (2 ^ m - 2) :=
    Int.dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) hdvd
  have hv_zmod : (vSeq x (2 ^ m - 2) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hv_dvd_p
  have hv_K : (vSeq x (2 ^ m - 2) : K) = 0 := by
    have hmap : algebraMap (ZMod p) K (vSeq x (2 ^ m - 2) : ZMod p) = (vSeq x (2 ^ m - 2) : K) :=
      map_intCast (algebraMap (ZMod p) K) (vSeq x (2 ^ m - 2))
    rw [← hmap, hv_zmod, map_zero]
  have hv_pow : a ^ (2 ^ (2 ^ m - 2)) + b ^ (2 ^ (2 ^ m - 2)) = 0 := by
    rw [← vSeq_eq_add_pow x a b hab hsum (2 ^ m - 2), hv_K]
  have hexp1 : 2 ^ (2 ^ m - 2) * 2 = 2 ^ (2 ^ m - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  have hexp2 : 2 ^ (2 ^ m - 1) * 2 = 2 ^ 2 ^ m := by
    rw [← pow_succ]
    congr 1
    omega
  have ha_half : a ^ (2 ^ (2 ^ m - 1)) = -1 := by
    have hprod : a ^ (2 ^ (2 ^ m - 2)) * b ^ (2 ^ (2 ^ m - 2)) = 1 := by
      rw [← mul_pow, hab, one_pow]
    have hsq : (a ^ (2 ^ (2 ^ m - 2))) ^ 2 = a ^ (2 ^ (2 ^ m - 1)) := by
      rw [← pow_mul, hexp1]
    linear_combination -hsq + a ^ (2 ^ (2 ^ m - 2)) * hv_pow - hprod
  have hu_half : u ^ (2 ^ (2 ^ m - 1)) = -1 := by
    ext
    simpa [u] using ha_half
  have hu_full : u ^ (2 ^ 2 ^ m) = 1 := by
    have hsq : u ^ (2 ^ 2 ^ m) = (u ^ (2 ^ (2 ^ m - 1))) ^ 2 := by
      rw [← pow_mul, hexp2]
    rw [hsq, hu_half, neg_one_sq]
  have hneg_ne_one : (-1 : Kˣ) ≠ 1 := by
    intro h
    have hK : (-1 : K) = 1 := congrArg Units.val h
    exact h2_ne (by linear_combination -hK)
  have hord_dvd : orderOf u ∣ 2 ^ 2 ^ m := orderOf_dvd_iff_pow_eq_one.mpr hu_full
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd with ⟨k, hk_le, hk_eq⟩
  have hk_full : k = 2 ^ m := by
    by_contra hne
    have hk_lt : k ≤ 2 ^ m - 1 := by omega
    have hdvd_half : orderOf u ∣ 2 ^ (2 ^ m - 1) := by
      rw [hk_eq]
      exact Nat.pow_dvd_pow 2 hk_lt
    have hpow_one : u ^ (2 ^ (2 ^ m - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_half
    rw [hu_half] at hpow_one
    exact hneg_ne_one hpow_one
  have hord_eq : orderOf u = 2 ^ 2 ^ m := by rw [hk_eq, hk_full]
  have hd_pow_sq : (d ^ p) ^ 2 = d ^ 2 := by
    calc (d ^ p) ^ 2 = (d ^ 2) ^ p := by ring
      _ = (algebraMap (ZMod p) K delta0) ^ p := by rw [hd]
      _ = algebraMap (ZMod p) K (delta0 ^ p) := (map_pow _ _ _).symm
      _ = algebraMap (ZMod p) K delta0 := by rw [ZMod.pow_card]
      _ = d ^ 2 := hd.symm
  have hd_cases : d ^ p = d ∨ d ^ p = -d := sq_eq_sq_iff_eq_or_eq_neg.mp hd_pow_sq
  have ha_pow : a ^ p = (algebraMap (ZMod p) K x0 + d ^ p) / 2 := by
    dsimp [a]
    rw [div_pow, add_pow_char]
    have hx_pow : (algebraMap (ZMod p) K x0) ^ p = algebraMap (ZMod p) K x0 := by
      rw [← map_pow, ZMod.pow_card]
    have h2_pow : (2 : K) ^ p = 2 := by
      have h2_map : (2 : K) = algebraMap (ZMod p) K 2 := (map_ofNat (algebraMap (ZMod p) K) 2).symm
      rw [h2_map, ← map_pow, ZMod.pow_card]
    rw [hx_pow, h2_pow]
  have h_le_p1 : 2 ^ 2 ^ m ≤ p + 1 := by
    rcases hd_cases with hdp | hdp
    · have hap : a ^ p = a := by rw [ha_pow, hdp]
      have hup : u ^ p = u := by
        ext
        simpa [u] using hap
      have hup1 : u ^ (p - 1) = 1 := by
        have hp_pos : 1 ≤ p := hp.one_le
        apply mul_right_cancel (b := u)
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp_pos, hup]
      have hdvd_pm1 : 2 ^ 2 ^ m ∣ p - 1 := by
        rw [← hord_eq]
        exact orderOf_dvd_iff_pow_eq_one.mpr hup1
      have hge3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have hle : 2 ^ 2 ^ m ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd_pm1
      omega
    · have hap : a ^ p = b := by
        rw [ha_pow, hdp]
        dsimp [b]
        ring
      have hup : u ^ p = u⁻¹ := by
        ext
        simpa [u] using hap
      have hup1 : u ^ (p + 1) = 1 := by
        rw [pow_succ, hup, inv_mul_cancel]
      have hdvd_pp1 : 2 ^ 2 ^ m ∣ p + 1 := by
        rw [← hord_eq]
        exact orderOf_dvd_iff_pow_eq_one.mpr hup1
      exact Nat.le_of_dvd (by omega) hdvd_pp1
  rcases hp_dvd with ⟨q, hq⟩
  have hq_ne_zero : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    omega
  have hq_eq_one : q = 1 := by
    by_contra hq1
    have hq2 : 2 ≤ q := by omega
    have hmul : p * 2 ≤ F := by
      rw [hq]
      exact Nat.mul_le_mul_left p hq2
    dsimp [F] at hF17 hmul
    omega
  rw [hq, hq_eq_one, mul_one]
  exact hp

private lemma fermat_roots {m : ℕ} (hm : 2 ≤ m) {p : ℕ}
    (hp_eq : p = 2 ^ 2 ^ m + 1) [Fact p.Prime] :
    ∃ s2 s3 s5 : AlgebraicClosure (ZMod p),
      s2 ≠ 0 ∧ s2 ^ 2 = 2 ∧ s3 ^ 2 = 3 ∧ s5 ^ 2 = 5 ∧
      s2 ^ p = s2 ∧ s3 ^ p = -s3 ∧ s5 ^ p = -s5 := by
  let K := AlgebraicClosure (ZMod p)
  have hp : Nat.Prime p := Fact.out
  have hp17 : 17 ≤ p := by rw [hp_eq]; exact fermat_ge_17 hm
  have h4 : 4 ≤ 2 ^ m := two_pow_ge_four hm
  let y : ZMod p := (2 : ZMod p) ^ (2 ^ (m - 2))
  have hy4 : y ^ 4 + 1 = 0 := by
    have hy4_eq : y ^ 4 = (2 : ZMod p) ^ (2 ^ m) := by
      dsimp [y]
      rw [← pow_mul]
      have h4_eq : 2 ^ (m - 2) * 4 = 2 ^ m := by
        calc 2 ^ (m - 2) * 4 = 2 ^ (m - 2) * 2 ^ 2 := rfl
          _ = 2 ^ (m - 2 + 2) := (pow_add 2 (m - 2) 2).symm
          _ = 2 ^ m := by congr 1; omega
      rw [h4_eq]
    have hp0 : ((2 ^ 2 ^ m + 1 : ℕ) : ZMod p) = 0 := by
      rw [← hp_eq]
      exact ZMod.natCast_self p
    push_cast at hp0
    rw [hy4_eq]
    exact hp0
  let r2 : ZMod p := y * (y ^ 2 - 1)
  have hr2_sq : r2 ^ 2 = 2 := by
    dsimp [r2]
    linear_combination (y ^ 2 - 2) * hy4
  let s2 : K := algebraMap (ZMod p) K r2
  have hs2_sq : s2 ^ 2 = 2 := by
    dsimp [s2]
    rw [← map_pow, hr2_sq, map_ofNat]
  have hs2_pow : s2 ^ p = s2 := by
    dsimp [s2]
    rw [← map_pow, ZMod.pow_card]
  have h2_ne : (2 : K) ≠ 0 := two_ne_zero_of_char_odd p hp (by omega)
  have hs2_ne : s2 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hs2_sq
    exact h2_ne hs2_sq.symm
  have hp_div2_even : Even (p / 2) := by
    have hdiv : p / 2 = 2 ^ (2 ^ m - 1) := by
      have hpow : 2 ^ 2 ^ m = 2 * 2 ^ (2 ^ m - 1) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ m ≠ 0) with ⟨t, ht⟩
        rw [ht]
        exact pow_succ' 2 t
      rw [hp_eq, hpow]
      omega
    rw [hdiv]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ m - 1 ≠ 0) with ⟨t, ht⟩
    rw [ht, pow_succ']
    exact ⟨2 ^ t, by ring⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h3_pow_zmod : (3 : ZMod p) ^ (p / 2) = -1 := by
    have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 3) (by omega) (by decide) (by omega)
    have hsign : (-1 : ℤ) ^ (p / 2 * (3 / 2)) = 1 :=
      (hp_div2_even.mul_right (3 / 2)).neg_one_pow
    rw [hsign] at hqr
    have hmod3 : legendreSym 3 (p : ℤ) = -1 := by
      rw [legendreSym.mod 3 (p : ℤ), hp_eq]
      simp only [Nat.cast_ofNat, fermat_int_mod_three hm]
      exact leg_three_two
    rw [hmod3] at hqr
    simp only [Nat.cast_ofNat] at hqr
    have hleg : legendreSym p 3 = -1 := by omega
    have heq := legendreSym.eq_pow p 3
    rw [hleg] at heq
    simpa using heq.symm
  have h5_pow_zmod : (5 : ZMod p) ^ (p / 2) = -1 := by
    have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 5) (by omega) (by decide) (by omega)
    have hsign : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 :=
      (hp_div2_even.mul_right (5 / 2)).neg_one_pow
    rw [hsign] at hqr
    have hmod5 : legendreSym 5 (p : ℤ) = -1 := by
      rw [legendreSym.mod 5 (p : ℤ), hp_eq]
      simp only [Nat.cast_ofNat, fermat_int_mod_five hm]
      exact leg_five_two
    rw [hmod5] at hqr
    simp only [Nat.cast_ofNat] at hqr
    have hleg : legendreSym p 5 = -1 := by omega
    have heq := legendreSym.eq_pow p 5
    rw [hleg] at heq
    simpa using heq.symm
  rcases exists_sq (3 : K) with ⟨s3, hs3_sq⟩
  rcases exists_sq (5 : K) with ⟨s5, hs5_sq⟩
  have hp_odd : p = 2 * (p / 2) + 1 := by
    have hp_mod2 : p % 2 = 1 := by
      have hpow : (2 ^ 2 ^ m) % 2 = 0 := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ m ≠ 0) with ⟨t, ht⟩
        rw [ht, pow_succ]
        omega
      omega
    omega
  have hs3_pow : s3 ^ p = -s3 := by
    have h3K : (3 : K) ^ (p / 2) = -1 := by
      have hmap : (3 : K) = algebraMap (ZMod p) K 3 := (map_ofNat (algebraMap (ZMod p) K) 3).symm
      rw [hmap, ← map_pow, h3_pow_zmod, map_neg, map_one]
    calc s3 ^ p = s3 ^ (2 * (p / 2) + 1) := by rw [← hp_odd]
      _ = (s3 ^ 2) ^ (p / 2) * s3 := by rw [pow_succ, pow_mul]
      _ = (3 : K) ^ (p / 2) * s3 := by rw [hs3_sq]
      _ = -s3 := by rw [h3K, neg_one_mul]
  have hs5_pow : s5 ^ p = -s5 := by
    have h5K : (5 : K) ^ (p / 2) = -1 := by
      have hmap : (5 : K) = algebraMap (ZMod p) K 5 := (map_ofNat (algebraMap (ZMod p) K) 5).symm
      rw [hmap, ← map_pow, h5_pow_zmod, map_neg, map_one]
    calc s5 ^ p = s5 ^ (2 * (p / 2) + 1) := by rw [← hp_odd]
      _ = (s5 ^ 2) ^ (p / 2) * s5 := by rw [pow_succ, pow_mul]
      _ = (5 : K) ^ (p / 2) * s5 := by rw [hs5_sq]
      _ = -s5 := by rw [h5K, neg_one_mul]
  exact ⟨s2, s3, s5, hs2_ne, hs2_sq, hs3_sq, hs5_sq, hs2_pow, hs3_pow, hs5_pow⟩

private lemma forward_from_eta {m n : ℕ} (hm : 2 ≤ m) {p : ℕ}
    (hp_eq : p = 2 ^ 2 ^ m + 1) [Fact p.Prime] (x : ℤ)
    (eta eta_inv : AlgebraicClosure (ZMod p))
    (heta_mul : eta * eta_inv = 1)
    (heta_pow : eta ^ p = -eta)
    (hx_eq : (x : AlgebraicClosure (ZMod p)) =
      (eta ^ 2) ^ (2 * n + 1) + (eta_inv ^ 2) ^ (2 * n + 1)) :
    (p : ℤ) ∣ vSeq x (2 ^ m - 2) := by
  let K := AlgebraicClosure (ZMod p)
  have h4 : 4 ≤ 2 ^ m := two_pow_ge_four hm
  have heta_ne : eta ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at heta_mul
    exact zero_ne_one heta_mul
  have heta_fermat : eta ^ (2 ^ 2 ^ m) = -1 := by
    have h1 : eta ^ (2 ^ 2 ^ m) * eta = -eta := by
      rw [← pow_succ, ← hp_eq, heta_pow]
    apply mul_right_cancel₀ heta_ne
    linear_combination h1
  let z : K := eta ^ (2 ^ (2 ^ m - 1))
  let z_inv : K := eta_inv ^ (2 ^ (2 ^ m - 1))
  have hz_mul : z * z_inv = 1 := by
    dsimp [z, z_inv]
    rw [← mul_pow, heta_mul, one_pow]
  have hexp2 : 2 ^ (2 ^ m - 1) * 2 = 2 ^ 2 ^ m := by
    rw [← pow_succ]
    congr 1
    omega
  have hz_sq : z ^ 2 + 1 = 0 := by
    have hsq : z ^ 2 = eta ^ (2 ^ 2 ^ m) := by
      dsimp [z]
      rw [← pow_mul, hexp2]
    rw [hsq, heta_fermat]
    ring
  have hz_inv_eq : z_inv = -z := by
    linear_combination -z * hz_mul + z_inv * hz_sq
  let a : K := (eta ^ 2) ^ (2 * n + 1)
  let b : K := (eta_inv ^ 2) ^ (2 * n + 1)
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [← mul_pow, ← mul_pow, heta_mul, one_pow, one_pow]
  have hv : (vSeq x (2 ^ m - 2) : K) = a ^ (2 ^ (2 ^ m - 2)) + b ^ (2 ^ (2 ^ m - 2)) :=
    vSeq_eq_add_pow x a b hab hx_eq.symm (2 ^ m - 2)
  have hexp1 : 2 * 2 ^ (2 ^ m - 2) = 2 ^ (2 ^ m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hexp_all : 2 * ((2 * n + 1) * 2 ^ (2 ^ m - 2)) = 2 ^ (2 ^ m - 1) * (2 * n + 1) := by
    linear_combination (2 * n + 1) * hexp1
  have ha_z : a ^ (2 ^ (2 ^ m - 2)) = z ^ (2 * n + 1) := by
    dsimp [a, z]
    rw [← pow_mul, ← pow_mul, ← pow_mul, hexp_all]
  have hb_z : b ^ (2 ^ (2 ^ m - 2)) = z_inv ^ (2 * n + 1) := by
    dsimp [b, z_inv]
    rw [← pow_mul, ← pow_mul, ← pow_mul, hexp_all]
  have hneg_odd : (-z) ^ (2 * n + 1) = -(z ^ (2 * n + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
  have hv0 : (vSeq x (2 ^ m - 2) : K) = 0 := by
    rw [hv, ha_z, hb_z, hz_inv_eq, hneg_odd, add_neg_cancel]
  have hv_zmod : (vSeq x (2 ^ m - 2) : ZMod p) = 0 := by
    apply (algebraMap (ZMod p) K).injective
    simp [hv0]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hv_zmod

private lemma inkeri_bSeq (n : ℕ) : InkeriOK (bSeq n) := by
  intro m hm
  constructor
  · intro hp
    set p : ℕ := 2 ^ 2 ^ m + 1
    have : Fact p.Prime := ⟨hp⟩
    let K := AlgebraicClosure (ZMod p)
    rcases fermat_roots hm rfl (p := p) with
      ⟨s2, s3, s5, hs2_ne, hs2_sq, hs3_sq, hs5_sq, hs2_pow, hs3_pow, hs5_pow⟩
    let eta : K := (s5 + s3) / s2
    let eta_inv : K := (s5 - s3) / s2
    have heta_mul : eta * eta_inv = 1 := by
      dsimp [eta, eta_inv]
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hs2_ne hs2_ne)]
      linear_combination hs5_sq - hs3_sq - hs2_sq
    have heta_sq_sum : eta ^ 2 + eta_inv ^ 2 = 8 := by
      have hs2_sq_ne : s2 ^ 2 ≠ 0 := pow_ne_zero 2 hs2_ne
      dsimp [eta, eta_inv]
      rw [div_pow, div_pow, ← add_div, div_eq_iff hs2_sq_ne]
      linear_combination 2 * hs5_sq + 2 * hs3_sq - 8 * hs2_sq
    have heta_pow : eta ^ p = -eta := by
      dsimp [eta]
      rw [div_pow, add_pow_char, hs5_pow, hs3_pow, hs2_pow]
      ring
    have heta_sq_mul : eta ^ 2 * eta_inv ^ 2 = 1 := by
      rw [← mul_pow, heta_mul, one_pow]
    have hb_eq : (bSeq n : K) = (eta ^ 2) ^ (2 * n + 1) + (eta_inv ^ 2) ^ (2 * n + 1) :=
      bSeq_eq_add_pow (eta ^ 2) (eta_inv ^ 2) heta_sq_mul heta_sq_sum n
    have hdvd := forward_from_eta hm (p := p) rfl (bSeq n) eta eta_inv heta_mul heta_pow hb_eq
    simpa [p] using hdvd
  · intro hdvd
    exact inkeri_backward (bSeq n) hm (by simpa using hdvd)

private lemma inkeri_cSeq (n : ℕ) : InkeriOK (cSeq n) := by
  intro m hm
  constructor
  · intro hp
    set p : ℕ := 2 ^ 2 ^ m + 1
    have : Fact p.Prime := ⟨hp⟩
    let K := AlgebraicClosure (ZMod p)
    rcases fermat_roots hm rfl (p := p) with
      ⟨s2, s3, s5, _, hs2_sq, hs3_sq, hs5_sq, hs2_pow, hs3_pow, hs5_pow⟩
    let eta : K := s2 * s3 + s5
    let eta_inv : K := s2 * s3 - s5
    have heta_mul : eta * eta_inv = 1 := by
      dsimp [eta, eta_inv]
      linear_combination s3 ^ 2 * hs2_sq + 2 * hs3_sq - hs5_sq
    have heta_sq_sum : eta ^ 2 + eta_inv ^ 2 = 22 := by
      dsimp [eta, eta_inv]
      linear_combination 2 * s3 ^ 2 * hs2_sq + 4 * hs3_sq + 2 * hs5_sq
    have heta_pow : eta ^ p = -eta := by
      dsimp [eta]
      rw [add_pow_char, mul_pow, hs2_pow, hs3_pow, hs5_pow]
      ring
    have heta_sq_mul : eta ^ 2 * eta_inv ^ 2 = 1 := by
      rw [← mul_pow, heta_mul, one_pow]
    have hc_eq : (cSeq n : K) = (eta ^ 2) ^ (2 * n + 1) + (eta_inv ^ 2) ^ (2 * n + 1) :=
      cSeq_eq_add_pow (eta ^ 2) (eta_inv ^ 2) heta_sq_mul heta_sq_sum n
    have hdvd := forward_from_eta hm (p := p) rfl (cSeq n) eta eta_inv heta_mul heta_pow hc_eq
    simpa [p] using hdvd
  · intro hdvd
    exact inkeri_backward (cSeq n) hm (by simpa using hdvd)

end OEISA304177Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a304177.main := by
  intro n
  exact ⟨OEISA304177Proof.inkeri_bSeq n, OEISA304177Proof.inkeri_cSeq n⟩
