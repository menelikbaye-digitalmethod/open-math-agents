import OMAStatements.S_mo_509849
import Mathlib

open OMA.S_mo_509849

namespace MO509849Proof

/-! ### Symmetry in p and q -/

private lemma inS_comm (p q : ℕ) : InS p q = InS q p := by
  funext x
  apply propext
  constructor
  · rintro ⟨n, m, h⟩
    exact ⟨m, n, by simpa [mul_comm] using h⟩
  · rintro ⟨n, m, h⟩
    exact ⟨m, n, by simpa [mul_comm] using h⟩

private lemma s_comm (p q : ℕ) : s p q = s q p := by
  funext k
  simp [s, inS_comm p q]

private lemma r_comm (p q : ℕ) : r p q = r q p := by
  funext k
  simp [r, s_comm p q]

private lemma firstOcc_comm (p q : ℕ) : FirstOcc p q = FirstOcc q p := by
  funext i
  simp [FirstOcc, r_comm p q]

private lemma a_comm (p q : ℕ) : a p q = a q p := by
  funext k
  simp [a, r_comm p q, firstOcc_comm p q]

private lemma bl_comm (p q : ℕ) (n : ℕ) : bl p q n = bl q p n := by
  induction n with
  | zero => simp [bl, a_comm p q]
  | succ n ih => simp [bl, ih]

private lemma b_comm (p q : ℕ) (k : ℕ) : b p q k = b q p k := by
  simp [b, bl_comm p q]

/-! ### Basic properties of S = {p^n q^m} and its enumeration s -/

private lemma pow_eq_one_iff {p n : ℕ} (hp : 1 < p) : p ^ n = 1 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hge : p ≤ p ^ n := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hn)
    omega
  · rintro rfl
    simp

private lemma pow_mul_pow_inj_le {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0)
    {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ ≤ n₂)
    (heq : p ^ n₁ * q ^ m₁ = p ^ n₂ * q ^ m₂) : n₁ = n₂ ∧ m₁ = m₂ := by
  have hp0 : 0 < p ^ n₁ := Nat.pow_pos (by omega)
  have h1 : p ^ n₁ * q ^ m₁ = p ^ n₁ * (p ^ (n₂ - n₁) * q ^ m₂) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hn, heq]
  have hqeq : q ^ m₁ = p ^ (n₂ - n₁) * q ^ m₂ := Nat.mul_left_cancel hp0 h1
  rcases le_total m₁ m₂ with hm | hm
  · have hq0 : 0 < q ^ m₁ := Nat.pow_pos (by omega)
    have h2 : q ^ m₁ * 1 = q ^ m₁ * (p ^ (n₂ - n₁) * q ^ (m₂ - m₁)) := by
      calc q ^ m₁ * 1 = q ^ m₁ := mul_one _
        _ = p ^ (n₂ - n₁) * q ^ m₂ := hqeq
        _ = p ^ (n₂ - n₁) * (q ^ m₁ * q ^ (m₂ - m₁)) := by
            rw [← pow_add, Nat.add_sub_of_le hm]
        _ = q ^ m₁ * (p ^ (n₂ - n₁) * q ^ (m₂ - m₁)) := by ring
    have h3 : p ^ (n₂ - n₁) * q ^ (m₂ - m₁) = 1 := (Nat.mul_left_cancel hq0 h2).symm
    have hp1 : p ^ (n₂ - n₁) = 1 := Nat.eq_one_of_mul_eq_one_right h3
    have hq1 : q ^ (m₂ - m₁) = 1 := Nat.eq_one_of_mul_eq_one_left h3
    rw [pow_eq_one_iff hp] at hp1
    rw [pow_eq_one_iff hq] at hq1
    omega
  · have hq0 : 0 < q ^ m₂ := Nat.pow_pos (by omega)
    have h2 : q ^ m₂ * q ^ (m₁ - m₂) = q ^ m₂ * p ^ (n₂ - n₁) := by
      calc q ^ m₂ * q ^ (m₁ - m₂) = q ^ m₁ := by rw [← pow_add, Nat.add_sub_of_le hm]
        _ = p ^ (n₂ - n₁) * q ^ m₂ := hqeq
        _ = q ^ m₂ * p ^ (n₂ - n₁) := mul_comm _ _
    have h3 : p ^ (n₂ - n₁) = q ^ (m₁ - m₂) := (Nat.mul_left_cancel hq0 h2).symm
    have h4 := hind (n₂ - n₁) (m₁ - m₂) h3
    omega

private lemma pow_mul_pow_inj {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0)
    {n₁ m₁ n₂ m₂ : ℕ}
    (heq : p ^ n₁ * q ^ m₁ = p ^ n₂ * q ^ m₂) : n₁ = n₂ ∧ m₁ = m₂ := by
  rcases le_total n₁ n₂ with hn | hn
  · exact pow_mul_pow_inj_le hp hq hind hn heq
  · have h := pow_mul_pow_inj_le hp hq hind hn heq.symm
    exact ⟨h.1.symm, h.2.symm⟩

private lemma inS_infinite {p q : ℕ} (hp : 1 < p) : {x : ℕ | InS p q x}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n => p ^ n)
    (strictMono_nat_of_lt_succ fun n => Nat.pow_lt_pow_right hp (Nat.lt_succ_self n)).injective
    (fun n => ⟨n, 0, by simp⟩)

private lemma s_strictMono {p q : ℕ} (hp : 1 < p) : StrictMono (s p q) :=
  Nat.nth_strictMono (inS_infinite hp)

private lemma s_mem {p q : ℕ} (hp : 1 < p) (k : ℕ) : InS p q (s p q k) :=
  Nat.nth_mem_of_infinite (inS_infinite hp) k

private lemma s_pos {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (k : ℕ) : 0 < s p q k := by
  rcases s_mem hp k with ⟨n, m, h⟩
  rw [h]
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))

private noncomputable def countInS (p q x : ℕ) : ℕ := by
  classical
  exact Nat.count (InS p q) x

private lemma s_count {p q x : ℕ} (hx : InS p q x) :
    s p q (countInS p q x) = x := by
  classical
  simpa [countInS, s] using Nat.nth_count hx

private lemma s_succ_eq {p q i x y : ℕ} (hp : 1 < p)
    (hsi : s p q i = x) (hy : InS p q y) (hxy : x < y)
    (hmin : ∀ w, InS p q w → x < w → y ≤ w) : s p q (i + 1) = y := by
  have hle1 : y ≤ s p q (i + 1) :=
    hmin (s p q (i + 1)) (s_mem hp (i + 1)) (hsi ▸ s_strictMono hp (Nat.lt_succ_self i))
  have hle2 : s p q (i + 1) ≤ y := by
    let j := countInS p q y
    have hsj : s p q j = y := s_count hy
    have hij : i < j := (s_strictMono (q := q) hp).lt_iff_lt.mp (by rw [hsi, hsj]; exact hxy)
    have hle : s p q (i + 1) ≤ s p q j := (s_strictMono (q := q) hp).monotone (Nat.succ_le_of_lt hij)
    simpa [hsj] using hle
  exact le_antisymm hle2 hle1

/-! ### Real log valuation and unimodular successor lemma -/

private noncomputable def tau (p q : ℕ) (du dv : ℤ) : ℝ :=
  (du : ℝ) * Real.log (p : ℝ) + (dv : ℝ) * Real.log (q : ℝ)

private lemma log_nat_pos {n : ℕ} (hn : 1 < n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast hn)

private lemma log_pow_mul_pow {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (u v : ℕ) :
    Real.log ((p ^ u * q ^ v : ℕ) : ℝ) =
      (u : ℝ) * Real.log (p : ℝ) + (v : ℝ) * Real.log (q : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  push_cast
  rw [Real.log_mul (pow_ne_zero u hp0) (pow_ne_zero v hq0), Real.log_pow, Real.log_pow]

private lemma pow_mul_pow_lt_iff_tau {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (u v u' v' : ℕ) :
    p ^ u * q ^ v < p ^ u' * q ^ v' ↔
      0 < tau p q ((u' : ℤ) - u) ((v' : ℤ) - v) := by
  have h1 : (0 : ℝ) < ((p ^ u * q ^ v : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have h2 : (0 : ℝ) < ((p ^ u' * q ^ v' : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  rw [← Nat.cast_lt (α := ℝ), ← Real.log_lt_log_iff h1 h2,
      log_pow_mul_pow hp hq u v, log_pow_mul_pow hp hq u' v', tau]
  push_cast
  constructor <;> intro h <;> linarith

private lemma pow_lt_pow_iff_tauA {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (a b : ℕ) :
    q ^ b < p ^ a ↔ 0 < tau p q (a : ℤ) (-(b : ℤ)) := by
  have h := pow_mul_pow_lt_iff_tau hp hq 0 b a 0
  simpa [tau] using h

private lemma pow_lt_pow_iff_tauB {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (c d : ℕ) :
    p ^ c < q ^ d ↔ 0 < tau p q (-(c : ℤ)) (d : ℤ) := by
  have h := pow_mul_pow_lt_iff_tau hp hq c 0 0 d
  simpa [tau] using h

private lemma tauB_lt_tauA_iff {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (a b c d : ℕ) :
    tau p q (-(c : ℤ)) (d : ℤ) < tau p q (a : ℤ) (-(b : ℤ)) ↔
      q ^ (b + d) < p ^ (a + c) := by
  rw [pow_lt_pow_iff_tauA hp hq (a + c) (b + d)]
  simp only [tau]
  push_cast
  constructor <;> intro h <;> linarith

private lemma unimodular_decomp {p q a b c d : ℕ} (hdet : a * d = b * c + 1)
    (du dv : ℤ) :
    let lam : ℤ := (d : ℤ) * du + (c : ℤ) * dv
    let mu : ℤ := (b : ℤ) * du + (a : ℤ) * dv
    du = lam * (a : ℤ) - mu * (c : ℤ) ∧
    dv = -(lam * (b : ℤ)) + mu * (d : ℤ) ∧
    tau p q du dv =
      (lam : ℝ) * tau p q (a : ℤ) (-(b : ℤ)) +
      (mu : ℝ) * tau p q (-(c : ℤ)) (d : ℤ) := by
  have hdetZ : (a : ℤ) * (d : ℤ) - (b : ℤ) * (c : ℤ) = 1 := by
    have h : (a : ℤ) * (d : ℤ) = (b : ℤ) * (c : ℤ) + 1 := by exact_mod_cast hdet
    linarith
  have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by
    exact_mod_cast hdetZ
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · calc du = du * ((a : ℤ) * d - b * c) := by rw [hdetZ, mul_one]
      _ = ((d : ℤ) * du + c * dv) * a - (b * du + a * dv) * c := by ring
  · calc dv = dv * ((a : ℤ) * d - b * c) := by rw [hdetZ, mul_one]
      _ = -(((d : ℤ) * du + c * dv) * b) + (b * du + a * dv) * d := by ring
  · simp only [tau]
    push_cast
    calc (du : ℝ) * Real.log (p : ℝ) + (dv : ℝ) * Real.log (q : ℝ)
        = ((du : ℝ) * Real.log (p : ℝ) + (dv : ℝ) * Real.log (q : ℝ)) *
            ((a : ℝ) * d - b * c) := by rw [hdetR, mul_one]
      _ = ((d : ℝ) * du + c * dv) * (a * Real.log (p : ℝ) + -(b : ℝ) * Real.log (q : ℝ)) +
          ((b : ℝ) * du + a * dv) * (-(c : ℝ) * Real.log (p : ℝ) + d * Real.log (q : ℝ)) := by
            ring

private lemma no_between_A {p q a b c d u v : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hdet : a * d = b * c + 1) (hA : q ^ b < p ^ a) (hB : p ^ c < q ^ d)
    (hbv : b ≤ v) (huc : u < c) (hvbd : v < b + d) :
    ∀ u' v' : ℕ, ¬ (p ^ u * q ^ v < p ^ u' * q ^ v' ∧
      p ^ u' * q ^ v' < p ^ (u + a) * q ^ (v - b)) := by
  intro u' v' ⟨hlt1, hlt2⟩
  have htA : 0 < tau p q (a : ℤ) (-(b : ℤ)) := (pow_lt_pow_iff_tauA hp hq a b).mp hA
  have htB : 0 < tau p q (-(c : ℤ)) (d : ℤ) := (pow_lt_pow_iff_tauB hp hq c d).mp hB
  set du : ℤ := (u' : ℤ) - (u : ℤ)
  set dv : ℤ := (v' : ℤ) - (v : ℤ)
  have htau1 : 0 < tau p q du dv := (pow_mul_pow_lt_iff_tau hp hq u v u' v').mp hlt1
  have htau2 : tau p q du dv < tau p q (a : ℤ) (-(b : ℤ)) := by
    have h := (pow_mul_pow_lt_iff_tau hp hq u' v' (u + a) (v - b)).mp hlt2
    have hvsub : ((v - b : ℕ) : ℝ) = (v : ℝ) - (b : ℝ) := Nat.cast_sub hbv
    simp only [tau, du, dv] at h ⊢
    push_cast at h ⊢
    rw [hvsub] at h
    linarith
  obtain ⟨hdu, hdv, htau⟩ := unimodular_decomp (p := p) (q := q) hdet du dv
  set lam : ℤ := (d : ℤ) * du + (c : ℤ) * dv
  set mu : ℤ := (b : ℤ) * du + (a : ℤ) * dv
  have hu_nonneg : 0 ≤ (u : ℤ) + du := by dsimp [du]; omega
  have hv_nonneg : 0 ≤ (v : ℤ) + dv := by dsimp [dv]; omega
  have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg b
  have hc0 : (0 : ℤ) ≤ c := Int.natCast_nonneg c
  have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  by_cases hlam : lam ≤ 0
  · by_cases hmu : mu ≤ 0
    · have hlamR : (lam : ℝ) ≤ 0 := by exact_mod_cast hlam
      have hmuR : (mu : ℝ) ≤ 0 := by exact_mod_cast hmu
      nlinarith only [htau, htau1, htA, htB, hlamR, hmuR]
    · have hmu1 : 1 ≤ mu := by omega
      have hdu_le : du ≤ -(c : ℤ) := by nlinarith only [hdu, hlam, hmu1, ha0, hc0]
      have hucZ : (u : ℤ) < (c : ℤ) := by exact_mod_cast huc
      omega
  · have hlam1 : 1 ≤ lam := by omega
    by_cases hmu : mu ≤ 0
    · by_cases hmu0 : mu = 0
      · have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam1
        rw [hmu0] at htau
        simp only [Int.cast_zero, zero_mul, add_zero] at htau
        nlinarith only [htau, htau2, htA, hlamR]
      · have hmu_le : mu ≤ -1 := by omega
        have hdv_le : dv ≤ -((b : ℤ) + (d : ℤ)) := by nlinarith only [hdv, hlam1, hmu_le, hb0, hd0]
        have hvbdZ : (v : ℤ) < (b : ℤ) + (d : ℤ) := by exact_mod_cast hvbd
        omega
    · have hmu1 : 1 ≤ mu := by omega
      have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam1
      have hmuR : (1 : ℝ) ≤ (mu : ℝ) := by exact_mod_cast hmu1
      nlinarith only [htau, htau2, htA, htB, hlamR, hmuR]

private lemma no_between_B {p q a b c d u v : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hdet : a * d = b * c + 1) (hA : q ^ b < p ^ a) (hB : p ^ c < q ^ d)
    (hcu : c ≤ u) (huac : u < a + c)
    (hvb : v < b ∨ (v = 0 ∧ q ^ (b + d) < p ^ (a + c))) :
    ∀ u' v' : ℕ, ¬ (p ^ u * q ^ v < p ^ u' * q ^ v' ∧
      p ^ u' * q ^ v' < p ^ (u - c) * q ^ (v + d)) := by
  intro u' v' ⟨hlt1, hlt2⟩
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    rw [hd_eq, mul_zero] at hdet
    omega
  have htA : 0 < tau p q (a : ℤ) (-(b : ℤ)) := (pow_lt_pow_iff_tauA hp hq a b).mp hA
  have htB : 0 < tau p q (-(c : ℤ)) (d : ℤ) := (pow_lt_pow_iff_tauB hp hq c d).mp hB
  set du : ℤ := (u' : ℤ) - (u : ℤ)
  set dv : ℤ := (v' : ℤ) - (v : ℤ)
  have htau1 : 0 < tau p q du dv := (pow_mul_pow_lt_iff_tau hp hq u v u' v').mp hlt1
  have htau2 : tau p q du dv < tau p q (-(c : ℤ)) (d : ℤ) := by
    have h := (pow_mul_pow_lt_iff_tau hp hq u' v' (u - c) (v + d)).mp hlt2
    have husub : ((u - c : ℕ) : ℝ) = (u : ℝ) - (c : ℝ) := Nat.cast_sub hcu
    simp only [tau, du, dv] at h ⊢
    push_cast at h ⊢
    rw [husub] at h
    linarith
  obtain ⟨hdu, hdv, htau⟩ := unimodular_decomp (p := p) (q := q) hdet du dv
  set lam : ℤ := (d : ℤ) * du + (c : ℤ) * dv
  set mu : ℤ := (b : ℤ) * du + (a : ℤ) * dv
  have hu_nonneg : 0 ≤ (u : ℤ) + du := by dsimp [du]; omega
  have hv_nonneg : 0 ≤ (v : ℤ) + dv := by dsimp [dv]; omega
  have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg b
  have hc0 : (0 : ℤ) ≤ c := Int.natCast_nonneg c
  have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  by_cases hlam : lam ≤ 0
  · by_cases hmu : mu ≤ 0
    · have hlamR : (lam : ℝ) ≤ 0 := by exact_mod_cast hlam
      have hmuR : (mu : ℝ) ≤ 0 := by exact_mod_cast hmu
      nlinarith only [htau, htau1, htA, htB, hlamR, hmuR]
    · have hmu1 : 1 ≤ mu := by omega
      by_cases hlam0 : lam = 0
      · have hmuR : (1 : ℝ) ≤ (mu : ℝ) := by exact_mod_cast hmu1
        rw [hlam0] at htau
        simp only [Int.cast_zero, zero_mul, zero_add] at htau
        nlinarith only [htau, htau2, htB, hmuR]
      · have hlam_le : lam ≤ -1 := by omega
        have hdu_le : du ≤ -((a : ℤ) + (c : ℤ)) := by nlinarith only [hdu, hlam_le, hmu1, ha0, hc0]
        have huacZ : (u : ℤ) < (a : ℤ) + (c : ℤ) := by exact_mod_cast huac
        omega
  · have hlam1 : 1 ≤ lam := by omega
    by_cases hmu : mu ≤ 0
    · by_cases hmu0 : mu = 0
      · rcases hvb with hv_lt | ⟨hv0, hBA⟩
        · have hdv_le : dv ≤ -(b : ℤ) := by nlinarith only [hdv, hlam1, hmu0, hb0]
          have hvZ : (v : ℤ) < (b : ℤ) := by exact_mod_cast hv_lt
          omega
        · have htBA : tau p q (-(c : ℤ)) (d : ℤ) < tau p q (a : ℤ) (-(b : ℤ)) :=
            (tauB_lt_tauA_iff hp hq a b c d).mpr hBA
          have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam1
          rw [hmu0] at htau
          simp only [Int.cast_zero, zero_mul, add_zero] at htau
          nlinarith only [htau, htau2, htBA, htA, hlamR]
      · have hmu_le : mu ≤ -1 := by omega
        have hdv_le : dv ≤ -((b : ℤ) + (d : ℤ)) := by nlinarith only [hdv, hlam1, hmu_le, hb0, hd0]
        have hvbdZ : (v : ℤ) < (b : ℤ) + (d : ℤ) := by
          rcases hvb with hv_lt | ⟨hv0, _⟩ <;> omega
        omega
    · have hmu1 : 1 ≤ mu := by omega
      have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam1
      have hmuR : (1 : ℝ) ≤ (mu : ℝ) := by exact_mod_cast hmu1
      nlinarith only [htau, htau2, htA, htB, hlamR, hmuR]

private lemma r_eq_ratA_of_A {p q a b c d u v i : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hdet : a * d = b * c + 1) (hA : q ^ b < p ^ a) (hB : p ^ c < q ^ d)
    (hbv : b ≤ v) (huc : u < c) (hvbd : v < b + d)
    (hsi : s p q i = p ^ u * q ^ v) :
    r p q i = (p : ℚ) ^ a / (q : ℚ) ^ b := by
  have hxy : p ^ u * q ^ v < p ^ (u + a) * q ^ (v - b) := by
    have hqpos : 0 < p ^ u * q ^ (v - b) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    calc p ^ u * q ^ v
        = (p ^ u * q ^ (v - b)) * q ^ b := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hbv]
      _ < (p ^ u * q ^ (v - b)) * p ^ a := Nat.mul_lt_mul_of_pos_left hA hqpos
      _ = p ^ (u + a) * q ^ (v - b) := by rw [pow_add]; ring
  have hsucc : s p q (i + 1) = p ^ (u + a) * q ^ (v - b) := by
    apply s_succ_eq hp hsi ⟨u + a, v - b, rfl⟩ hxy
    rintro w ⟨u', v', rfl⟩ hxw
    by_contra hlt
    exact no_between_A hp hq hdet hA hB hbv huc hvbd u' v' ⟨hxw, Nat.lt_of_not_ge hlt⟩
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  simp only [r, hsucc, hsi]
  push_cast
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero u hp0) (pow_ne_zero v hq0)) (pow_ne_zero b hq0)]
  calc (p : ℚ) ^ (u + a) * (q : ℚ) ^ (v - b) * (q : ℚ) ^ b
      = (p : ℚ) ^ (u + a) * ((q : ℚ) ^ (v - b) * (q : ℚ) ^ b) := by ring
    _ = (p : ℚ) ^ (u + a) * (q : ℚ) ^ v := by rw [← pow_add, Nat.sub_add_cancel hbv]
    _ = (p : ℚ) ^ a * ((p : ℚ) ^ u * (q : ℚ) ^ v) := by rw [pow_add]; ring

private lemma r_eq_ratB_of_B {p q a b c d u v i : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hdet : a * d = b * c + 1) (hA : q ^ b < p ^ a) (hB : p ^ c < q ^ d)
    (hcu : c ≤ u) (huac : u < a + c)
    (hvb : v < b ∨ (v = 0 ∧ q ^ (b + d) < p ^ (a + c)))
    (hsi : s p q i = p ^ u * q ^ v) :
    r p q i = (q : ℚ) ^ d / (p : ℚ) ^ c := by
  have hxy : p ^ u * q ^ v < p ^ (u - c) * q ^ (v + d) := by
    have hpos : 0 < p ^ (u - c) * q ^ v :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    calc p ^ u * q ^ v
        = (p ^ (u - c) * q ^ v) * p ^ c := by
            rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hcu]
      _ < (p ^ (u - c) * q ^ v) * q ^ d := Nat.mul_lt_mul_of_pos_left hB hpos
      _ = p ^ (u - c) * q ^ (v + d) := by rw [pow_add]; ring
  have hsucc : s p q (i + 1) = p ^ (u - c) * q ^ (v + d) := by
    apply s_succ_eq hp hsi ⟨u - c, v + d, rfl⟩ hxy
    rintro w ⟨u', v', rfl⟩ hxw
    by_contra hlt
    exact no_between_B hp hq hdet hA hB hcu huac hvb u' v' ⟨hxw, Nat.lt_of_not_ge hlt⟩
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  simp only [r, hsucc, hsi]
  push_cast
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero u hp0) (pow_ne_zero v hq0)) (pow_ne_zero c hp0)]
  calc (p : ℚ) ^ (u - c) * (q : ℚ) ^ (v + d) * (p : ℚ) ^ c
      = ((p : ℚ) ^ (u - c) * (p : ℚ) ^ c) * (q : ℚ) ^ (v + d) := by ring
    _ = (p : ℚ) ^ u * (q : ℚ) ^ (v + d) := by rw [← pow_add, Nat.sub_add_cancel hcu]
    _ = (q : ℚ) ^ d * ((p : ℚ) ^ u * (q : ℚ) ^ v) := by rw [pow_add]; ring

/-! ### Subtractive Euclidean state sequence -/

private structure St where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

private def st0 (p q : ℕ) : St := ⟨1, 0, Nat.log p q, 1⟩

private def step (p q : ℕ) (st : St) : St :=
  if q ^ (st.b + st.d) < p ^ (st.a + st.c) then
    ⟨st.a + st.c, st.b + st.d, st.c, st.d⟩
  else
    ⟨st.a, st.b, st.a + st.c, st.b + st.d⟩

private def stSeq (p q : ℕ) : ℕ → St
  | 0 => st0 p q
  | n + 1 => step p q (stSeq p q n)

private def ratA (p q : ℕ) (st : St) : ℚ := (p : ℚ) ^ st.a / (q : ℚ) ^ st.b

private def ratB (p q : ℕ) (st : St) : ℚ := (q : ℚ) ^ st.d / (p : ℚ) ^ st.c

private def val (p q : ℕ) : ℕ → ℚ
  | 0 => ratA p q (stSeq p q 0)
  | 1 => ratB p q (stSeq p q 0)
  | n + 2 =>
    let st := stSeq p q n
    if q ^ (st.b + st.d) < p ^ (st.a + st.c) then
      ratA p q (stSeq p q (n + 1))
    else
      ratB p q (stSeq p q (n + 1))

private def anchor (p q : ℕ) : ℕ → ℕ
  | 0 => q ^ (stSeq p q 0).b
  | 1 => p ^ (stSeq p q 0).c
  | n + 2 =>
    let st := stSeq p q n
    if q ^ (st.b + st.d) < p ^ (st.a + st.c) then
      q ^ (stSeq p q (n + 1)).b
    else
      p ^ (stSeq p q (n + 1)).c

private lemma stSeq_inv {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (n : ℕ) :
    let st := stSeq p q n
    st.a * st.d = st.b * st.c + 1 ∧
    1 ≤ st.c ∧
    q ^ st.b < p ^ st.a ∧
    p ^ st.c < q ^ st.d := by
  induction n with
  | zero =>
    dsimp [stSeq, st0]
    refine ⟨by omega, ?_, by simpa using hp, ?_⟩
    · exact Nat.le_log_of_pow_le hp (by simpa using le_of_lt hpq)
    · have hle : p ^ Nat.log p q ≤ q := Nat.pow_log_le_self p (by omega)
      have hne : p ^ Nat.log p q ≠ q := by
        intro heq
        have h := hind (Nat.log p q) 1 (by simpa using heq)
        omega
      simpa using lt_of_le_of_ne hle hne
  | succ n ih =>
    rcases ih with ⟨hdet, hc, hA, hB⟩
    have ha : 1 ≤ (stSeq p q n).a := by
      by_contra h0
      have ha0 : (stSeq p q n).a = 0 := by omega
      rw [ha0, zero_mul] at hdet
      omega
    dsimp only [stSeq, step]
    split_ifs with hlt
    · refine ⟨by nlinarith, hc, hlt, hB⟩
    · have hne : p ^ ((stSeq p q n).a + (stSeq p q n).c) ≠
          q ^ ((stSeq p q n).b + (stSeq p q n).d) := by
        intro heq
        have h := hind _ _ heq
        omega
      have hltB : p ^ ((stSeq p q n).a + (stSeq p q n).c) <
          q ^ ((stSeq p q n).b + (stSeq p q n).d) :=
        lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne
      dsimp only
      refine ⟨by nlinarith, by omega, hA, hltB⟩

private lemma stSeq_a_pos {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (n : ℕ) :
    1 ≤ (stSeq p q n).a := by
  have hdet := (stSeq_inv hp hpq hind n).1
  by_contra h0
  have : (stSeq p q n).a = 0 := by omega
  rw [this, zero_mul] at hdet
  omega

private lemma stSeq_d_pos {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (n : ℕ) :
    1 ≤ (stSeq p q n).d := by
  have hdet := (stSeq_inv hp hpq hind n).1
  by_contra h0
  have : (stSeq p q n).d = 0 := by omega
  rw [this, mul_zero] at hdet
  omega

private lemma stSeq_b_mono (p q : ℕ) : Monotone (fun n => (stSeq p q n).b) := by
  refine monotone_nat_of_le_succ fun n => ?_
  dsimp [stSeq, step]
  split_ifs <;> dsimp only <;> omega

private lemma stSeq_c_mono (p q : ℕ) : Monotone (fun n => (stSeq p q n).c) := by
  refine monotone_nat_of_le_succ fun n => ?_
  dsimp [stSeq, step]
  split_ifs <;> dsimp only <;> omega

private lemma st0_branch {p q : ℕ} (hp : 1 < p) :
    q ^ ((stSeq p q 0).b + (stSeq p q 0).d) <
      p ^ ((stSeq p q 0).a + (stSeq p q 0).c) := by
  dsimp [stSeq, st0]
  rw [pow_one, add_comm]
  exact Nat.lt_pow_succ_log_self hp q

private lemma stSeq_b_pos {p q : ℕ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (stSeq p q n).b := by
  have h1 : (stSeq p q 1).b = 1 := by
    change (step p q (stSeq p q 0)).b = 1
    dsimp [step]
    rw [if_pos (st0_branch hp)]
    dsimp [stSeq, st0]
  calc 1 = (stSeq p q 1).b := h1.symm
    _ ≤ (stSeq p q n).b := stSeq_b_mono p q hn

private lemma ratA_gt_one {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (n : ℕ) :
    1 < ratA p q (stSeq p q n) := by
  have hq : 1 < q := by omega
  have hA := (stSeq_inv hp hpq hind n).2.2.1
  have hqpos : (0 : ℚ) < (q : ℚ) ^ (stSeq p q n).b := by positivity
  rw [ratA, one_lt_div hqpos]
  exact_mod_cast hA

private lemma ratB_gt_one {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (n : ℕ) :
    1 < ratB p q (stSeq p q n) := by
  have hB := (stSeq_inv hp hpq hind n).2.2.2
  have hppos : (0 : ℚ) < (p : ℚ) ^ (stSeq p q n).c := by positivity
  rw [ratB, one_lt_div hppos]
  exact_mod_cast hB

private lemma ratB_lt_ratA_iff {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (st : St) :
    ratB p q st < ratA p q st ↔ q ^ (st.b + st.d) < p ^ (st.a + st.c) := by
  have hppos : (0 : ℚ) < (p : ℚ) ^ st.c := by positivity
  have hqpos : (0 : ℚ) < (q : ℚ) ^ st.b := by positivity
  rw [ratA, ratB, div_lt_div_iff₀ hppos hqpos]
  have h1 : (q : ℚ) ^ st.d * (q : ℚ) ^ st.b = ((q ^ (st.b + st.d) : ℕ) : ℚ) := by
    rw [← pow_add, add_comm]; push_cast; rfl
  have h2 : (p : ℚ) ^ st.a * (p : ℚ) ^ st.c = ((p ^ (st.a + st.c) : ℕ) : ℚ) := by
    rw [← pow_add]; push_cast; rfl
  rw [h1, h2, Nat.cast_lt]

private lemma ratA_ne_ratB {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (n : ℕ) :
    ratA p q (stSeq p q n) ≠ ratB p q (stSeq p q n) := by
  intro heq
  have hq : 1 < q := by omega
  have hp0 : (p : ℚ) ^ (stSeq p q n).c ≠ 0 := by positivity
  have hq0 : (q : ℚ) ^ (stSeq p q n).b ≠ 0 := by positivity
  rw [ratA, ratB, div_eq_div_iff hq0 hp0] at heq
  have hN : p ^ ((stSeq p q n).a + (stSeq p q n).c) =
      q ^ ((stSeq p q n).b + (stSeq p q n).d) := by
    have h1 : ((p ^ ((stSeq p q n).a + (stSeq p q n).c) : ℕ) : ℚ) =
        ((q ^ ((stSeq p q n).b + (stSeq p q n).d) : ℕ) : ℚ) := by
      push_cast
      rw [pow_add, pow_add, mul_comm ((q : ℚ) ^ _)]
      exact heq
    exact_mod_cast h1
  have h := hind _ _ hN
  have ha := stSeq_a_pos hp hpq hind n
  omega

private lemma exists_val_eq_ratA_ratB (p q : ℕ) (n : ℕ) :
    (∃ k, val p q k = ratA p q (stSeq p q n)) ∧
    (∃ k, val p q k = ratB p q (stSeq p q n)) := by
  induction n with
  | zero => exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  | succ n ih =>
    rcases ih with ⟨⟨kA, hkA⟩, ⟨kB, hkB⟩⟩
    by_cases hlt : q ^ ((stSeq p q n).b + (stSeq p q n).d) <
        p ^ ((stSeq p q n).a + (stSeq p q n).c)
    · constructor
      · refine ⟨n + 2, ?_⟩
        dsimp [val]
        rw [if_pos hlt]
      · refine ⟨kB, ?_⟩
        rw [hkB]
        dsimp [stSeq, step, ratB]
        rw [if_pos hlt]
    · constructor
      · refine ⟨kA, ?_⟩
        rw [hkA]
        dsimp [stSeq, step, ratA]
        rw [if_neg hlt]
      · refine ⟨n + 2, ?_⟩
        dsimp [val]
        rw [if_neg hlt]

/-! ### Unboundedness of b_n and c_n -/

private lemma exists_b_strict_gt {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (n : ℕ) :
    ∃ m, (stSeq p q n).b < (stSeq p q m).b := by
  by_contra hall
  push Not at hall
  have hconst : ∀ t : ℕ,
      (stSeq p q (n + t)).a = (stSeq p q n).a ∧
      (stSeq p q (n + t)).b = (stSeq p q n).b ∧
      (stSeq p q (n + t)).c = (stSeq p q n).c + t * (stSeq p q n).a ∧
      (stSeq p q (n + t)).d = (stSeq p q n).d + t * (stSeq p q n).b := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rcases ih with ⟨ha, hb, hc, hd⟩
      have hnb : ¬ q ^ ((stSeq p q (n + t)).b + (stSeq p q (n + t)).d) <
          p ^ ((stSeq p q (n + t)).a + (stSeq p q (n + t)).c) := by
        intro hlt
        have hb_le := hall (n + t + 1)
        have hstep : (stSeq p q (n + t + 1)).b =
            (stSeq p q (n + t)).b + (stSeq p q (n + t)).d := by
          change (step p q (stSeq p q (n + t))).b = _
          dsimp [step]
          rw [if_pos hlt]
        have hdpos := stSeq_d_pos hp hpq hind (n + t)
        omega
      have hst : stSeq p q (n + (t + 1)) =
          ⟨(stSeq p q (n + t)).a, (stSeq p q (n + t)).b,
           (stSeq p q (n + t)).a + (stSeq p q (n + t)).c,
           (stSeq p q (n + t)).b + (stSeq p q (n + t)).d⟩ := by
        rw [show n + (t + 1) = (n + t) + 1 by omega]
        change step p q (stSeq p q (n + t)) = _
        dsimp [step]
        rw [if_neg hnb]
      rw [hst]
      refine ⟨ha, hb, ?_, ?_⟩
      · dsimp only; rw [ha, hc]; ring
      · dsimp only; rw [hb, hd]; ring
  have hq : 1 < q := by omega
  have htA : 0 < tau p q ((stSeq p q n).a : ℤ) (-((stSeq p q n).b : ℤ)) :=
    (pow_lt_pow_iff_tauA hp hq _ _).mp (stSeq_inv hp hpq hind n).2.2.1
  obtain ⟨t, ht⟩ := exists_nat_gt
    (tau p q (-((stSeq p q n).c : ℤ)) ((stSeq p q n).d : ℤ) /
      tau p q ((stSeq p q n).a : ℤ) (-((stSeq p q n).b : ℤ)))
  have hBnt := (stSeq_inv hp hpq hind (n + t)).2.2.2
  have htauB : 0 < tau p q (-((stSeq p q (n + t)).c : ℤ)) ((stSeq p q (n + t)).d : ℤ) :=
    (pow_lt_pow_iff_tauB hp hq _ _).mp hBnt
  rcases hconst t with ⟨_, _, hc, hd⟩
  rw [hc, hd] at htauB
  have hmul : tau p q (-((stSeq p q n).c : ℤ)) ((stSeq p q n).d : ℤ) <
      (t : ℝ) * tau p q ((stSeq p q n).a : ℤ) (-((stSeq p q n).b : ℤ)) :=
    (div_lt_iff₀ htA).mp ht
  simp only [tau] at htauB hmul
  push_cast at htauB hmul
  linarith

private lemma exists_c_strict_gt {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (n : ℕ) :
    ∃ m, (stSeq p q n).c < (stSeq p q m).c := by
  by_contra hall
  push Not at hall
  have hconst : ∀ t : ℕ,
      (stSeq p q (n + t)).a = (stSeq p q n).a + t * (stSeq p q n).c ∧
      (stSeq p q (n + t)).b = (stSeq p q n).b + t * (stSeq p q n).d ∧
      (stSeq p q (n + t)).c = (stSeq p q n).c ∧
      (stSeq p q (n + t)).d = (stSeq p q n).d := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rcases ih with ⟨ha, hb, hc, hd⟩
      have hbr : q ^ ((stSeq p q (n + t)).b + (stSeq p q (n + t)).d) <
          p ^ ((stSeq p q (n + t)).a + (stSeq p q (n + t)).c) := by
        by_contra hlt
        have hc_le := hall (n + t + 1)
        have hstep : (stSeq p q (n + t + 1)).c =
            (stSeq p q (n + t)).a + (stSeq p q (n + t)).c := by
          change (step p q (stSeq p q (n + t))).c = _
          dsimp [step]
          rw [if_neg hlt]
        have hapos := stSeq_a_pos hp hpq hind (n + t)
        omega
      have hst : stSeq p q (n + (t + 1)) =
          ⟨(stSeq p q (n + t)).a + (stSeq p q (n + t)).c,
           (stSeq p q (n + t)).b + (stSeq p q (n + t)).d,
           (stSeq p q (n + t)).c, (stSeq p q (n + t)).d⟩ := by
        rw [show n + (t + 1) = (n + t) + 1 by omega]
        change step p q (stSeq p q (n + t)) = _
        dsimp [step]
        rw [if_pos hbr]
      rw [hst]
      refine ⟨?_, ?_, hc, hd⟩
      · dsimp only; rw [ha, hc]; ring
      · dsimp only; rw [hb, hd]; ring
  have hq : 1 < q := by omega
  have htB : 0 < tau p q (-((stSeq p q n).c : ℤ)) ((stSeq p q n).d : ℤ) :=
    (pow_lt_pow_iff_tauB hp hq _ _).mp (stSeq_inv hp hpq hind n).2.2.2
  obtain ⟨t, ht⟩ := exists_nat_gt
    (tau p q ((stSeq p q n).a : ℤ) (-((stSeq p q n).b : ℤ)) /
      tau p q (-((stSeq p q n).c : ℤ)) ((stSeq p q n).d : ℤ))
  have hAnt := (stSeq_inv hp hpq hind (n + t)).2.2.1
  have htauA : 0 < tau p q ((stSeq p q (n + t)).a : ℤ) (-((stSeq p q (n + t)).b : ℤ)) :=
    (pow_lt_pow_iff_tauA hp hq _ _).mp hAnt
  rcases hconst t with ⟨ha, hb, _, _⟩
  rw [ha, hb] at htauA
  have hmul : tau p q ((stSeq p q n).a : ℤ) (-((stSeq p q n).b : ℤ)) <
      (t : ℝ) * tau p q (-((stSeq p q n).c : ℤ)) ((stSeq p q n).d : ℤ) :=
    (div_lt_iff₀ htB).mp ht
  simp only [tau] at htauA hmul
  push_cast at htauA hmul
  linarith

private lemma exists_unbounded {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (u v : ℕ) :
    ∃ n : ℕ, v < (stSeq p q n).b ∧ u < (stSeq p q n).c := by
  have hb_unb : ∀ N : ℕ, ∃ n : ℕ, N < (stSeq p q n).b := by
    intro N
    induction N with
    | zero => exact ⟨1, stSeq_b_pos hp (le_refl 1)⟩
    | succ N ih =>
      rcases ih with ⟨n, hn⟩
      rcases exists_b_strict_gt hp hpq hind n with ⟨m, hm⟩
      exact ⟨m, by omega⟩
  have hc_unb : ∀ N : ℕ, ∃ n : ℕ, N < (stSeq p q n).c := by
    intro N
    induction N with
    | zero => exact ⟨0, (stSeq_inv hp hpq hind 0).2.1⟩
    | succ N ih =>
      rcases ih with ⟨n, hn⟩
      rcases exists_c_strict_gt hp hpq hind n with ⟨m, hm⟩
      exact ⟨m, by omega⟩
  rcases hb_unb v with ⟨nb, hnb⟩
  rcases hc_unb u with ⟨nc, hnc⟩
  refine ⟨max nb nc, ?_, ?_⟩
  · exact lt_of_lt_of_le hnb (stSeq_b_mono p q (le_max_left nb nc))
  · exact lt_of_lt_of_le hnc (stSeq_c_mono p q (le_max_right nb nc))

/-! ### Anchors, first occurrences, and identification of a -/

private lemma anchor_mem (p q k : ℕ) : InS p q (anchor p q k) := by
  match k with
  | 0 => exact ⟨0, (stSeq p q 0).b, by simp [anchor]⟩
  | 1 => exact ⟨(stSeq p q 0).c, 0, by simp [anchor]⟩
  | n + 2 =>
    dsimp [anchor]
    split_ifs
    · exact ⟨0, (stSeq p q (n + 1)).b, by simp⟩
    · exact ⟨(stSeq p q (n + 1)).c, 0, by simp⟩

private lemma anchor_le_max (p q n : ℕ) :
    anchor p q (n + 1) ≤ max (q ^ (stSeq p q n).b) (p ^ (stSeq p q n).c) := by
  cases n with
  | zero => exact le_max_right _ _
  | succ n =>
    dsimp [anchor]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _

private lemma max_lt_anchor_add_two {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (n : ℕ) :
    max (q ^ (stSeq p q n).b) (p ^ (stSeq p q n).c) < anchor p q (n + 2) := by
  have hq : 1 < q := by omega
  rcases stSeq_inv hp hpq hind n with ⟨_, _, hA, hB⟩
  have ha := stSeq_a_pos hp hpq hind n
  have hd := stSeq_d_pos hp hpq hind n
  dsimp [anchor]
  split_ifs with hlt
  · have hbstep : (stSeq p q (n + 1)).b = (stSeq p q n).b + (stSeq p q n).d := by
      change (step p q (stSeq p q n)).b = _
      dsimp [step]
      rw [if_pos hlt]
    rw [hbstep]
    apply max_lt
    · exact Nat.pow_lt_pow_right hq (by omega)
    · calc p ^ (stSeq p q n).c < q ^ (stSeq p q n).d := hB
        _ ≤ q ^ ((stSeq p q n).b + (stSeq p q n).d) :=
            Nat.pow_le_pow_right (by omega) (by omega)
  · have hcstep : (stSeq p q (n + 1)).c = (stSeq p q n).a + (stSeq p q n).c := by
      change (step p q (stSeq p q n)).c = _
      dsimp [step]
      rw [if_neg hlt]
    rw [hcstep]
    apply max_lt
    · calc q ^ (stSeq p q n).b < p ^ (stSeq p q n).a := hA
        _ ≤ p ^ ((stSeq p q n).a + (stSeq p q n).c) :=
            Nat.pow_le_pow_right (by omega) (by omega)
    · exact Nat.pow_lt_pow_right hp (by omega)

private lemma anchor_strictMono {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) :
    StrictMono (anchor p q) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  cases k with
  | zero =>
    dsimp [anchor, stSeq, st0]
    have hc := (stSeq_inv hp hpq hind 0).2.1
    dsimp [stSeq, st0] at hc
    simpa using Nat.one_lt_pow (by omega : Nat.log p q ≠ 0) hp
  | succ n =>
    exact lt_of_le_of_lt (anchor_le_max p q n) (max_lt_anchor_add_two hp hpq hind n)

private noncomputable def idx (p q k : ℕ) : ℕ :=
  countInS p q (anchor p q k)

private lemma s_idx (p q k : ℕ) : s p q (idx p q k) = anchor p q k :=
  s_count (anchor_mem p q k)

private lemma idx_strictMono {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) :
    StrictMono (idx p q) := by
  intro j k hjk
  apply (s_strictMono hp).lt_iff_lt.mp
  rw [s_idx, s_idx]
  exact anchor_strictMono hp hpq hind hjk

private lemma r_idx {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (k : ℕ) :
    r p q (idx p q k) = val p q k := by
  have hq : 1 < q := by omega
  match k with
  | 0 =>
    rcases stSeq_inv hp hpq hind 0 with ⟨hdet, hc, hA, hB⟩
    have hd := stSeq_d_pos hp hpq hind 0
    have hsi : s p q (idx p q 0) = p ^ 0 * q ^ (stSeq p q 0).b := by
      rw [s_idx]; simp [anchor]
    exact r_eq_ratA_of_A hp hq hdet hA hB le_rfl (by omega) (by omega) hsi
  | 1 =>
    rcases stSeq_inv hp hpq hind 0 with ⟨hdet, hc, hA, hB⟩
    have ha := stSeq_a_pos hp hpq hind 0
    have hsi : s p q (idx p q 1) = p ^ (stSeq p q 0).c * q ^ 0 := by
      rw [s_idx]; simp [anchor]
    exact r_eq_ratB_of_B hp hq hdet hA hB le_rfl (by omega)
      (Or.inr ⟨rfl, st0_branch hp⟩) hsi
  | n + 2 =>
    rcases stSeq_inv hp hpq hind (n + 1) with ⟨hdet, hc, hA, hB⟩
    have ha := stSeq_a_pos hp hpq hind (n + 1)
    have hd := stSeq_d_pos hp hpq hind (n + 1)
    have hb1 : 1 ≤ (stSeq p q (n + 1)).b := stSeq_b_pos hp (Nat.succ_pos n)
    dsimp only [val]
    split_ifs with hlt
    · have hsi : s p q (idx p q (n + 2)) = p ^ 0 * q ^ (stSeq p q (n + 1)).b := by
        rw [s_idx]; dsimp [anchor]; rw [if_pos hlt, one_mul]
      exact r_eq_ratA_of_A hp hq hdet hA hB le_rfl (by omega) (by omega) hsi
    · have hsi : s p q (idx p q (n + 2)) = p ^ (stSeq p q (n + 1)).c * q ^ 0 := by
        rw [s_idx]; dsimp [anchor]; rw [if_neg hlt, mul_one]
      exact r_eq_ratB_of_B hp hq hdet hA hB le_rfl (by omega) (Or.inl (by omega)) hsi

private lemma qpow_le_of_r_eq_ratA {p q i : ℕ} {st : St} (hp : 1 < p) (hq : 1 < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0)
    (hr : r p q i = ratA p q st) : q ^ st.b ≤ s p q i := by
  rcases s_mem (q := q) hp i with ⟨u, v, hsi⟩
  rcases s_mem (q := q) hp (i + 1) with ⟨u', v', hs1⟩
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  simp only [r, ratA, hsi, hs1] at hr
  push_cast at hr
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero u hp0) (pow_ne_zero v hq0))
      (pow_ne_zero st.b hq0)] at hr
  have hN : p ^ u' * q ^ (v' + st.b) = p ^ (u + st.a) * q ^ v := by
    have hQ : ((p ^ u' * q ^ (v' + st.b) : ℕ) : ℚ) =
        ((p ^ (u + st.a) * q ^ v : ℕ) : ℚ) := by
      push_cast
      rw [pow_add, pow_add]
      linarith
    exact_mod_cast hQ
  have hv := (pow_mul_pow_inj hp hq hind hN).2
  rw [hsi]
  calc q ^ st.b ≤ q ^ v := Nat.pow_le_pow_right (by omega) (by omega)
    _ = 1 * q ^ v := (one_mul _).symm
    _ ≤ p ^ u * q ^ v := Nat.mul_le_mul_right _ (Nat.pow_pos (by omega))

private lemma ppow_le_of_r_eq_ratB {p q i : ℕ} {st : St} (hp : 1 < p) (hq : 1 < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0)
    (hr : r p q i = ratB p q st) : p ^ st.c ≤ s p q i := by
  rcases s_mem (q := q) hp i with ⟨u, v, hsi⟩
  rcases s_mem (q := q) hp (i + 1) with ⟨u', v', hs1⟩
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  simp only [r, ratB, hsi, hs1] at hr
  push_cast at hr
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero u hp0) (pow_ne_zero v hq0))
      (pow_ne_zero st.c hp0)] at hr
  have hN : p ^ (u' + st.c) * q ^ v' = p ^ u * q ^ (v + st.d) := by
    have hQ : ((p ^ (u' + st.c) * q ^ v' : ℕ) : ℚ) =
        ((p ^ u * q ^ (v + st.d) : ℕ) : ℚ) := by
      push_cast
      rw [pow_add, pow_add]
      linarith
    exact_mod_cast hQ
  have hu := (pow_mul_pow_inj hp hq hind hN).1
  rw [hsi]
  calc p ^ st.c ≤ p ^ u := Nat.pow_le_pow_right (by omega) (by omega)
    _ = p ^ u * 1 := (mul_one _).symm
    _ ≤ p ^ u * q ^ v := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))

private lemma anchor_le_of_r_eq_val {p q i k : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0)
    (hr : r p q i = val p q k) : anchor p q k ≤ s p q i := by
  match k with
  | 0 => exact qpow_le_of_r_eq_ratA hp hq hind hr
  | 1 => exact ppow_le_of_r_eq_ratB hp hq hind hr
  | n + 2 =>
    dsimp only [val, anchor] at hr ⊢
    split_ifs at hr ⊢
    · exact qpow_le_of_r_eq_ratA hp hq hind hr
    · exact ppow_le_of_r_eq_ratB hp hq hind hr

private lemma firstOcc_idx {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (k : ℕ) :
    FirstOcc p q (idx p q k) := by
  have hq : 1 < q := by omega
  intro j hj heq
  rw [r_idx hp hpq hind k] at heq
  have hle : anchor p q k ≤ s p q j := anchor_le_of_r_eq_val hp hq hind heq
  have hlt : s p q j < anchor p q k := by
    rw [← s_idx p q k]
    exact s_strictMono hp hj
  omega

private lemma exists_val_eq_r {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (i : ℕ) :
    ∃ k : ℕ, r p q i = val p q k := by
  have hq : 1 < q := by omega
  rcases s_mem (q := q) hp i with ⟨u, v, hsi⟩
  classical
  have hex : ∃ n : ℕ, v < (stSeq p q n).b ∧ u < (stSeq p q n).c :=
    exists_unbounded hp hpq hind u v
  let m := Nat.find hex
  have hm : v < (stSeq p q m).b ∧ u < (stSeq p q m).c := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    have hb0 : (stSeq p q m).b = 0 := by rw [h0]; rfl
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hnot : ¬ (v < (stSeq p q n).b ∧ u < (stSeq p q n).c) :=
    Nat.find_min hex (by omega : n < m)
  rw [hn] at hm
  rcases stSeq_inv hp hpq hind n with ⟨hdet, hc, hA, hB⟩
  by_cases hlt : q ^ ((stSeq p q n).b + (stSeq p q n).d) <
      p ^ ((stSeq p q n).a + (stSeq p q n).c)
  · have hb1 : (stSeq p q (n + 1)).b = (stSeq p q n).b + (stSeq p q n).d := by
      change (step p q (stSeq p q n)).b = _; dsimp [step]; rw [if_pos hlt]
    have hc1 : (stSeq p q (n + 1)).c = (stSeq p q n).c := by
      change (step p q (stSeq p q n)).c = _; dsimp [step]; rw [if_pos hlt]
    rw [hb1, hc1] at hm
    have hbv : (stSeq p q n).b ≤ v := by omega
    have hr := r_eq_ratA_of_A hp hq hdet hA hB hbv hm.2 hm.1 hsi
    rcases (exists_val_eq_ratA_ratB p q n).1 with ⟨k, hk⟩
    exact ⟨k, hr.trans hk.symm⟩
  · have hb1 : (stSeq p q (n + 1)).b = (stSeq p q n).b := by
      change (step p q (stSeq p q n)).b = _; dsimp [step]; rw [if_neg hlt]
    have hc1 : (stSeq p q (n + 1)).c = (stSeq p q n).a + (stSeq p q n).c := by
      change (step p q (stSeq p q n)).c = _; dsimp [step]; rw [if_neg hlt]
    rw [hb1, hc1] at hm
    have hcu : (stSeq p q n).c ≤ u := by omega
    have hr := r_eq_ratB_of_B hp hq hdet hA hB hcu hm.2 (Or.inl hm.1) hsi
    rcases (exists_val_eq_ratA_ratB p q n).2 with ⟨k, hk⟩
    exact ⟨k, hr.trans hk.symm⟩

private lemma firstOcc_iff {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (i : ℕ) :
    FirstOcc p q i ↔ ∃ k : ℕ, idx p q k = i := by
  have hq : 1 < q := by omega
  constructor
  · intro hi
    rcases exists_val_eq_r hp hpq hind i with ⟨k, hk⟩
    have hle_s : s p q (idx p q k) ≤ s p q i := by
      rw [s_idx]
      exact anchor_le_of_r_eq_val hp hq hind hk
    have hle : idx p q k ≤ i := (s_strictMono hp).le_iff_le.mp hle_s
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ⟨k, heq⟩
    · exfalso
      exact hi (idx p q k) hlt ((r_idx hp hpq hind k).trans hk.symm)
  · rintro ⟨k, rfl⟩
    exact firstOcc_idx hp hpq hind k

private lemma strictMono_eq_of_same_range {f g : ℕ → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (hrange : ∀ i : ℕ, (∃ k, f k = i) ↔ (∃ k, g k = i)) :
    ∀ k : ℕ, f k = g k := by
  intro k
  induction k with
  | zero =>
    obtain ⟨j₁, hj₁⟩ := (hrange (f 0)).mp ⟨0, rfl⟩
    obtain ⟨j₂, hj₂⟩ := (hrange (g 0)).mpr ⟨0, rfl⟩
    have h1 : g 0 ≤ f 0 := hj₁ ▸ hg.monotone (Nat.zero_le j₁)
    have h2 : f 0 ≤ g 0 := hj₂ ▸ hf.monotone (Nat.zero_le j₂)
    exact le_antisymm h2 h1
  | succ k ih =>
    obtain ⟨j₁, hj₁⟩ := (hrange (f (k + 1))).mp ⟨k + 1, rfl⟩
    obtain ⟨j₂, hj₂⟩ := (hrange (g (k + 1))).mpr ⟨k + 1, rfl⟩
    have hkj₁ : k < j₁ := hg.lt_iff_lt.mp (by rw [hj₁, ← ih]; exact hf (Nat.lt_succ_self k))
    have hkj₂ : k < j₂ := hf.lt_iff_lt.mp (by rw [hj₂, ih]; exact hg (Nat.lt_succ_self k))
    have h1 : g (k + 1) ≤ f (k + 1) := hj₁ ▸ hg.monotone (Nat.succ_le_of_lt hkj₁)
    have h2 : f (k + 1) ≤ g (k + 1) := hj₂ ▸ hf.monotone (Nat.succ_le_of_lt hkj₂)
    exact le_antisymm h2 h1

private lemma a_eq_val {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (k : ℕ) :
    a p q k = val p q k := by
  classical
  have hinf : {i : ℕ | FirstOcc p q i}.Infinite :=
    Set.infinite_of_injective_forall_mem (idx_strictMono hp hpq hind).injective
      (fun m => firstOcc_idx hp hpq hind m)
  have hnth : Nat.nth (FirstOcc p q) k = idx p q k := by
    refine strictMono_eq_of_same_range (Nat.nth_strictMono hinf)
      (idx_strictMono hp hpq hind) (fun i => ?_) k
    rw [← firstOcc_iff hp hpq hind i]
    constructor
    · rintro ⟨m, rfl⟩
      exact Nat.nth_mem_of_infinite hinf m
    · intro hi
      exact ⟨Nat.count (FirstOcc p q) i, Nat.nth_count hi⟩
  rw [a, hnth, r_idx hp hpq hind k]

/-! ### Identification of b via lmin and the two smallest elements invariant -/

private lemma le_foldr_min {L : List ℚ} {z m : ℚ}
    (hL : ∀ t ∈ L, m ≤ t) (hz : m ≤ z) : m ≤ L.foldr min z := by
  induction L with
  | nil => exact hz
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact le_min (hL x List.mem_cons_self) (ih fun t ht => hL t (List.mem_cons_of_mem x ht))

private lemma foldr_min_le_of_mem {L : List ℚ} {z t : ℚ} (ht : t ∈ L) :
    L.foldr min z ≤ t := by
  induction L with
  | nil => cases ht
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih ht')

private lemma lmin_eq_of_mem_of_le {L : List ℚ} {m : ℚ}
    (hm : m ∈ L) (hle : ∀ t ∈ L, m ≤ t) : lmin L = m := by
  cases L with
  | nil => cases hm
  | cons x xs =>
    apply le_antisymm
    · exact foldr_min_le_of_mem hm
    · exact le_foldr_min hle (hle x List.mem_cons_self)

private lemma val_succ_succ_eq_div {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (n : ℕ) :
    let st := stSeq p q n
    let st' := stSeq p q (n + 1)
    let m1 := min (ratA p q st) (ratB p q st)
    let m2 := max (ratA p q st) (ratB p q st)
    val p q (n + 2) = m2 / m1 ∧
    ((ratA p q st' = m1 ∧ ratB p q st' = m2 / m1) ∨
     (ratA p q st' = m2 / m1 ∧ ratB p q st' = m1)) := by
  have hq : 1 < q := by omega
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  dsimp only
  by_cases hlt : q ^ ((stSeq p q n).b + (stSeq p q n).d) <
      p ^ ((stSeq p q n).a + (stSeq p q n).c)
  · have hBA : ratB p q (stSeq p q n) < ratA p q (stSeq p q n) :=
      (ratB_lt_ratA_iff hp hq _).mpr hlt
    have hmin : min (ratA p q (stSeq p q n)) (ratB p q (stSeq p q n)) =
        ratB p q (stSeq p q n) := min_eq_right (le_of_lt hBA)
    have hmax : max (ratA p q (stSeq p q n)) (ratB p q (stSeq p q n)) =
        ratA p q (stSeq p q n) := max_eq_left (le_of_lt hBA)
    have hst' : stSeq p q (n + 1) =
        ⟨(stSeq p q n).a + (stSeq p q n).c, (stSeq p q n).b + (stSeq p q n).d,
         (stSeq p q n).c, (stSeq p q n).d⟩ := by
      change step p q (stSeq p q n) = _; dsimp [step]; rw [if_pos hlt]
    have hdiv : ratA p q (stSeq p q (n + 1)) =
        ratA p q (stSeq p q n) / ratB p q (stSeq p q n) := by
      rw [hst']
      simp only [ratA, ratB, pow_add]
      field_simp
    have hval : val p q (n + 2) = ratA p q (stSeq p q (n + 1)) := by
      dsimp [val]; rw [if_pos hlt]
    rw [hmin, hmax, hval, hdiv]
    refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
    rw [hst']; rfl
  · have hne := ratA_ne_ratB hp hpq hind n
    have hAB : ratA p q (stSeq p q n) < ratB p q (stSeq p q n) := by
      have hle : ¬ ratB p q (stSeq p q n) < ratA p q (stSeq p q n) := by
        rwa [ratB_lt_ratA_iff hp hq]
      exact lt_of_le_of_ne (le_of_not_gt hle) hne
    have hmin : min (ratA p q (stSeq p q n)) (ratB p q (stSeq p q n)) =
        ratA p q (stSeq p q n) := min_eq_left (le_of_lt hAB)
    have hmax : max (ratA p q (stSeq p q n)) (ratB p q (stSeq p q n)) =
        ratB p q (stSeq p q n) := max_eq_right (le_of_lt hAB)
    have hst' : stSeq p q (n + 1) =
        ⟨(stSeq p q n).a, (stSeq p q n).b,
         (stSeq p q n).a + (stSeq p q n).c, (stSeq p q n).b + (stSeq p q n).d⟩ := by
      change step p q (stSeq p q n) = _; dsimp [step]; rw [if_neg hlt]
    have hdiv : ratB p q (stSeq p q (n + 1)) =
        ratB p q (stSeq p q n) / ratA p q (stSeq p q n) := by
      rw [hst']
      simp only [ratA, ratB, pow_add]
      field_simp
    have hval : val p q (n + 2) = ratB p q (stSeq p q (n + 1)) := by
      dsimp [val]; rw [if_neg hlt]
    rw [hmin, hmax, hval, hdiv]
    refine ⟨rfl, Or.inl ⟨?_, rfl⟩⟩
    rw [hst']; rfl

private lemma bl_inv {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (n : ℕ) :
    bl p q n = (List.range (n + 2)).map (val p q) ∧
    ratA p q (stSeq p q n) ∈ bl p q n ∧
    ratB p q (stSeq p q n) ∈ bl p q n ∧
    ∀ t ∈ bl p q n,
      t = ratA p q (stSeq p q n) ∨
      t = ratB p q (stSeq p q n) ∨
      max (ratA p q (stSeq p q n)) (ratB p q (stSeq p q n)) < t := by
  induction n with
  | zero =>
    have ha0 := a_eq_val hp hpq hind 0
    have ha1 := a_eq_val hp hpq hind 1
    have hbl0 : bl p q 0 = [val p q 0, val p q 1] := by
      simp [bl, ha0, ha1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hbl0]; simp [List.range_succ]
    · rw [hbl0]; exact List.mem_cons_self
    · rw [hbl0]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · intro t ht
      rw [hbl0] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  | succ n ih =>
    rcases ih with ⟨hmap, hAmem, hBmem, hall⟩
    set L := bl p q n
    set A := ratA p q (stSeq p q n)
    set B := ratB p q (stSeq p q n)
    set m1 := min A B
    set m2 := max A B
    have hne : A ≠ B := ratA_ne_ratB hp hpq hind n
    have hm1_lt_m2 : m1 < m2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · simp [m1, m2, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
      · simp [m1, m2, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
    have hm1_mem : m1 ∈ L := by
      dsimp only [m1]
      rcases min_choice A B with h | h <;> rw [h] <;> assumption
    have hm2_mem : m2 ∈ L := by
      dsimp only [m2]
      rcases max_choice A B with h | h <;> rw [h] <;> assumption
    have hm1_le : ∀ t ∈ L, m1 ≤ t := by
      intro t ht
      rcases hall t ht with rfl | rfl | hgt
      · exact min_le_left _ _
      · exact min_le_right _ _
      · exact le_of_lt (lt_trans hm1_lt_m2 hgt)
    have hlmin1 : lmin L = m1 := lmin_eq_of_mem_of_le hm1_mem hm1_le
    set Lf := L.filter (fun t => decide (m1 < t))
    have hm2_mem_f : m2 ∈ Lf := by
      simp [Lf, hm2_mem, hm1_lt_m2]
    have hm2_le_f : ∀ t ∈ Lf, m2 ≤ t := by
      intro t ht
      simp only [Lf, List.mem_filter, decide_eq_true_eq] at ht
      rcases hall t ht.1 with rfl | rfl | hgt
      · rcases le_total A B with h | h
        · simp [m1, min_eq_left h] at ht
        · simp [m2, max_eq_left h]
      · rcases le_total A B with h | h
        · simp [m2, max_eq_right h]
        · simp [m1, min_eq_right h] at ht
      · exact le_of_lt hgt
    have hlmin2 : lmin Lf = m2 := lmin_eq_of_mem_of_le hm2_mem_f hm2_le_f
    obtain ⟨hval, hpair⟩ := val_succ_succ_eq_div hp hpq hind n
    have hbl_succ : bl p q (n + 1) = L ++ [val p q (n + 2)] := by
      change L ++ [lmin (L.filter (fun t => decide (lmin L < t))) / lmin L] = _
      rw [hlmin1, hlmin2, hval]
    have hm1_gt_one : 1 < m1 :=
      lt_min (ratA_gt_one hp hpq hind n) (ratB_gt_one hp hpq hind n)
    have hdiv_lt_m2 : m2 / m1 < m2 := by
      have hm1_pos : (0 : ℚ) < m1 := by linarith
      have hm2_pos : (0 : ℚ) < m2 := by linarith
      rw [div_lt_iff₀ hm1_pos]
      nlinarith
    have hmax'_lt : max (ratA p q (stSeq p q (n + 1))) (ratB p q (stSeq p q (n + 1))) < m2 := by
      rcases hpair with ⟨hA', hB'⟩ | ⟨hA', hB'⟩ <;> rw [hA', hB']
      · exact max_lt hm1_lt_m2 hdiv_lt_m2
      · exact max_lt hdiv_lt_m2 hm1_lt_m2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hbl_succ, hmap, show n + 1 + 2 = (n + 2) + 1 by omega]
      symm
      rw [List.range_succ, List.map_append, List.map_singleton]
    · rw [hbl_succ, List.mem_append, List.mem_singleton]
      rcases hpair with ⟨hA', _⟩ | ⟨hA', _⟩
      · exact Or.inl (hA' ▸ hm1_mem)
      · exact Or.inr (hA'.trans hval.symm)
    · rw [hbl_succ, List.mem_append, List.mem_singleton]
      rcases hpair with ⟨_, hB'⟩ | ⟨_, hB'⟩
      · exact Or.inr (hB'.trans hval.symm)
      · exact Or.inl (hB' ▸ hm1_mem)
    · intro t ht
      rw [hbl_succ, List.mem_append, List.mem_singleton] at ht
      rcases ht with htL | rfl
      · by_cases htm1 : t = m1
        · rcases hpair with ⟨hA', _⟩ | ⟨_, hB'⟩
          · exact Or.inl (htm1.trans hA'.symm)
          · exact Or.inr (Or.inl (htm1.trans hB'.symm))
        · have hm2_le_t : m2 ≤ t := by
            rcases hall t htL with rfl | rfl | hgt
            · rcases le_total A B with h | h
              · exact absurd (min_eq_left h).symm htm1
              · rw [show m2 = A from max_eq_left h]
            · rcases le_total A B with h | h
              · rw [show m2 = B from max_eq_right h]
              · exact absurd (min_eq_right h).symm htm1
            · exact le_of_lt hgt
          exact Or.inr (Or.inr (lt_of_lt_of_le hmax'_lt hm2_le_t))
      · rcases hpair with ⟨_, hB'⟩ | ⟨hA', _⟩
        · exact Or.inr (Or.inl (hval.trans hB'.symm))
        · exact Or.inl (hval.trans hA'.symm)

private lemma b_eq_val {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (k : ℕ) :
    b p q k = val p q k := by
  rw [b, (bl_inv hp hpq hind k).1]
  have hlt : k < ((List.range (k + 2)).map (val p q)).length := by simp
  rw [List.getD_eq_getElem _ _ hlt]
  simp

private lemma main_lt {p q : ℕ} (hp : 1 < p) (hpq : p < q)
    (hind : ∀ n m : ℕ, p ^ n = q ^ m → n = 0 ∧ m = 0) (k : ℕ) :
    a p q k = b p q k := by
  rw [a_eq_val hp hpq hind k, b_eq_val hp hpq hind k]

end MO509849Proof

theorem OMA.solution : type_of% @OMA.S_mo_509849.main := by
  intro p q hp hq hind k
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact MO509849Proof.main_lt hp hpq hind k
  · exfalso
    have h := hind 1 1 (by simp)
    omega
  · rw [MO509849Proof.a_comm p q, MO509849Proof.b_comm p q]
    exact MO509849Proof.main_lt hq hqp (fun n m h => (hind m n h.symm).symm) k
