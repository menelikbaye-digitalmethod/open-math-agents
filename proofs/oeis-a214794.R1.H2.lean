import OMAReductions.R_oeis_a214794_R1

-- Step oeis-a214794.R1.H2: hypothesis H2 of reduction oeis-a214794.R1.
-- Reduction credit: @AlexZander-666.
-- Source of the reduction: open-math-agents main@2847f93af8be343820614d91ac735b79b6d65442.
-- This proof and its auxiliary lemmas were constructed for this submission.
-- SPDX-License-Identifier: Apache-2.0

namespace PisanoSupport
abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)
open Matrix

def Q (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1, 1; 1, 0]

def U (R : Type*) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Q R
  inv := !![0, 1; 1, -1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]

lemma map_Q {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f.mapMatrix (Q R) = Q S := by
  ext i j
  change f ((Q R) i j) = (Q S) i j
  fin_cases i <;> fin_cases j <;> simp [Q]

lemma Q_sq (R : Type*) [CommRing R] : Q R ^ 2 = Q R + 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]

lemma C_sq (R : Type*) [CommRing R] : (2 * Q R - 1)^2 = 5 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]

lemma prime_alternative (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Q (ZMod p) ^ p = Q (ZMod p) ∨ Q (ZMod p) ^ p = 1 - Q (ZMod p) := by
  let A : Mat p := Q (ZMod p)
  let C : Mat p := 2 * A - 1
  have hodd : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  have hC2 : C ^ 2 = (5 : Mat p) := C_sq _
  have hCp : C ^ p = 2 * A ^ p - 1 := by
    dsimp [C]
    rw [sub_pow_char_of_commute p (Commute.one_right _)]
    rw [(Commute.ofNat_left 2 A).mul_pow]
    have htwo : (2 : Mat p) ^ p = 2 := by
      have h := congrArg (algebraMap (ZMod p) (Mat p)) (ZMod.pow_card (2 : ZMod p))
      simpa only [map_pow, map_ofNat] using h
    rw [htwo, one_pow]
  have hCp' : C ^ p = (5 : Mat p) ^ k * C := by
    calc
      C ^ p = C ^ (2*k+1) := congrArg (C ^ ·) hk
      _ = (5 : Mat p) ^ k * C := by rw [pow_add, pow_one, pow_mul, hC2]
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 5 p).mp h
    have hp := (Fact.out : Nat.Prime p)
    have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd
    exact hp5 this
  have hs : ((5 : ZMod p)^k)^2 = 1 := by
    rw [← pow_mul, show k*2 = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h5
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p)
      (by decide : Nat.Prime 2)).mp hd)
  have htwoU : IsUnit (2 : Mat p) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr htwo).map (algebraMap (ZMod p) (Mat p))
  rcases (sq_eq_one_iff).mp hs with h | h
  · have hscalar : (5 : Mat p)^k = 1 := by
      have h' := congrArg (algebraMap (ZMod p) (Mat p)) h
      simpa only [map_pow, map_ofNat, map_one] using h'
    have heq : 2*A^p-1 = 2*A-1 := by rw [← hCp, hCp', hscalar, one_mul]
    left
    exact htwoU.mul_left_cancel (sub_left_inj.mp heq)
  · have hscalar : (5 : Mat p)^k = -1 := by
      have h' := congrArg (algebraMap (ZMod p) (Mat p)) h
      simpa only [map_pow, map_ofNat, map_one, map_neg] using h'
    have heq : 2*A^p-1 = -(2*A-1) := by rw [← hCp, hCp', hscalar, neg_one_mul]
    right
    apply htwoU.mul_left_cancel
    change 2*A^p = 2*(1-A)
    calc
      2*A^p = -(2*A-1)+1 := sub_eq_iff_eq_add.mp heq
      _ = 2*(1-A) := by noncomm_ring

lemma prime_return (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Q (ZMod p) ^ (p-1) = 1 ∨ Q (ZMod p) ^ (p+1) = -1 := by
  rcases prime_alternative p hp2 hp5 with h | h
  · left
    have hu : IsUnit (Q (ZMod p)) := ⟨U _, rfl⟩
    apply hu.mul_right_cancel
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : Nat.Prime p).one_le, h, one_mul]
  · right
    rw [pow_succ, h, sub_mul, one_mul, ← pow_two, Q_sq]
    noncomm_ring

lemma prime_period (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Q (ZMod p) ^ (p-1) = 1 ∨ Q (ZMod p) ^ (2*(p+1)) = 1 := by
  rcases prime_return p hp2 hp5 with h | h
  · exact Or.inl h
  · right
    rw [Nat.mul_comm 2 (p+1), pow_mul, h]
    simp

lemma fib_matrix_nat (R : Type*) [CommRing R] (r : ℕ) :
    Q R ^ (r+1) = !![(Nat.fib (r+2) : R), (Nat.fib (r+1) : R);
      (Nat.fib (r+1) : R), (Nat.fib r : R)] := by
  induction r with
  | zero => simp [Q]
  | succ r ih =>
    rw [show r+1+1 = (r+1)+1 by omega, pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two, Nat.cast_add] <;> ring

end PisanoSupport

namespace MatrixLift

lemma one_add_pow_step {R : Type*} [Ring R] (p k : ℕ) (hp : p.Prime)
    (hk : 0 < k) (B : R) :
    ∃ C : R, (1 + (p : R)^k * B)^p = 1 + (p : R)^(k+1) * C := by
  obtain ⟨C,hC⟩ := (Commute.one_left ((p : R)^k * B)).exists_add_pow_prime_eq hp
  have hkp : k+1 ≤ k*p := by nlinarith [hp.two_le]
  have hpB : ((p : R)^k * B)^p = (p : R)^(k+1) * ((p : R)^(k*p-(k+1)) * B^p) := by
    rw [((Nat.cast_commute p B).pow_left k).mul_pow]
    rw [← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hkp]
  refine ⟨(p : R)^(k*p-(k+1)) * B^p + B*C, ?_⟩
  rw [hC, one_pow, hpB]
  simp only [mul_one, pow_succ' (p : R) k]
  noncomm_ring

lemma one_add_pow_lift {R : Type*} [Ring R] (p : ℕ) (hp : p.Prime)
    (B : R) (k : ℕ) :
    ∃ C : R, (1 + (p : R) * B)^(p^k) = 1 + (p : R)^(k+1)*C := by
  induction k with
  | zero => exact ⟨B, by simp⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    rw [pow_succ, pow_mul, hC]
    exact one_add_pow_step p (k+1) hp (by omega) C

abbrev MatZ := Matrix (Fin 2) (Fin 2) ℤ

lemma exists_one_add_of_mod_eq (p : ℕ) (A : MatZ)
    (h : (Int.castRingHom (ZMod p)).mapMatrix A = 1) :
    ∃ B : MatZ, A = 1 + (p : MatZ)*B := by
  have hd (i j : Fin 2) : (p : ℤ) ∣ A i j - (1 : MatZ) i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hh := congrFun (congrFun h i) j
    change (A i j : ZMod p) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j at hh
    simpa [Matrix.one_apply] using sub_eq_zero.mpr hh
  choose b hb using hd
  let B : MatZ := Matrix.of b
  refine ⟨B, ?_⟩
  ext i j
  have hh : A i j - (1 : MatZ) i j = (p : ℤ) * B i j := hb i j
  simp only [Matrix.add_apply]
  have hm : ((p : MatZ) * B) i j = (p : ℤ) * B i j := by
    rw [← Matrix.diagonal_natCast, Matrix.diagonal_mul]
  rw [hm]
  linarith

lemma lift_period (p T k : ℕ) (hp : p.Prime) (A : MatZ)
    (h : ((Int.castRingHom (ZMod p)).mapMatrix A)^T = 1) :
    ((Int.castRingHom (ZMod (p^(k+1)))).mapMatrix A)^(T*p^k) = 1 := by
  have hA : (Int.castRingHom (ZMod p)).mapMatrix (A^T) = 1 := by
    simpa only [map_pow] using h
  obtain ⟨B,hB⟩ := exists_one_add_of_mod_eq p (A^T) hA
  obtain ⟨C,hC⟩ := one_add_pow_lift p hp B k
  rw [← hB] at hC
  have hm := congrArg ((Int.castRingHom (ZMod (p^(k+1)))).mapMatrix) hC
  simp only [map_pow, map_add, map_one, map_mul, map_natCast] at hm
  have hz : (p : Matrix (Fin 2) (Fin 2) (ZMod (p^(k+1))))^(k+1) = 0 := by
    rw [← Nat.cast_pow]
    ext i j
    simp [Matrix.natCast_apply]
  simpa only [hz, zero_mul, add_zero, pow_mul] using hm

end MatrixLift

/-!
CRT support for integer matrix return times. These are auxiliary lemmas,
not a proof of either Left to Solve Fibonacci hypothesis.
-/

namespace PisanoSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma matrix_return_iff_entry_dvd (A : Matrix ι ι ℤ) (n T : ℕ) :
    ((Int.castRingHom (ZMod n)).mapMatrix A) ^ T = 1 ↔
      ∀ i j, (n : ℤ) ∣ (A ^ T - 1) i j := by
  let f : Matrix ι ι ℤ →+* Matrix ι ι (ZMod n) :=
    (Int.castRingHom (ZMod n)).mapMatrix
  change f A ^ T = 1 ↔ _
  rw [← map_pow]
  constructor
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hz : f (A ^ T - 1) = 0 := by
      rw [map_sub, h, map_one, sub_self]
    exact congrArg (fun B : Matrix ι ι (ZMod n) => B i j) hz
  · intro h
    have hz : f (A ^ T - 1) = 0 := by
      ext i j
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i j)
    rw [map_sub, map_one, sub_eq_zero] at hz
    exact hz

lemma matrix_return_of_dvd (A : Matrix ι ι ℤ) (n : ℕ) {T U : ℕ}
    (hTU : T ∣ U)
    (hT : ((Int.castRingHom (ZMod n)).mapMatrix A) ^ T = 1) :
    ((Int.castRingHom (ZMod n)).mapMatrix A) ^ U = 1 := by
  obtain ⟨v, rfl⟩ := hTU
  rw [pow_mul, hT, one_pow]

lemma matrix_return_coprime (A : Matrix ι ι ℤ) {m n T : ℕ}
    (hmn : Nat.Coprime m n)
    (hm : ((Int.castRingHom (ZMod m)).mapMatrix A) ^ T = 1)
    (hn : ((Int.castRingHom (ZMod n)).mapMatrix A) ^ T = 1) :
    ((Int.castRingHom (ZMod (m*n))).mapMatrix A) ^ T = 1 := by
  apply (matrix_return_iff_entry_dvd A (m*n) T).mpr
  intro i j
  apply Int.natCast_dvd.mpr
  exact hmn.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp ((matrix_return_iff_entry_dvd A m T).mp hm i j))
    (Int.natCast_dvd.mp ((matrix_return_iff_entry_dvd A n T).mp hn i j))

lemma matrix_return_coprime_lcm (A : Matrix ι ι ℤ) {m n T U : ℕ}
    (hmn : Nat.Coprime m n)
    (hm : ((Int.castRingHom (ZMod m)).mapMatrix A) ^ T = 1)
    (hn : ((Int.castRingHom (ZMod n)).mapMatrix A) ^ U = 1) :
    ((Int.castRingHom (ZMod (m*n))).mapMatrix A) ^ Nat.lcm T U = 1 := by
  apply matrix_return_coprime A hmn
  · exact matrix_return_of_dvd A m (Nat.dvd_lcm_left T U) hm
  · exact matrix_return_of_dvd A n (Nat.dvd_lcm_right T U) hn

lemma common_dvd_mul_lcm_le {d T U : ℕ} (hT : 0 < T)
    (hdT : d ∣ T) (hdU : d ∣ U) :
    d * Nat.lcm T U ≤ T * U := by
  calc
    d * Nat.lcm T U ≤ Nat.gcd T U * Nat.lcm T U :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left U hT)
        (Nat.dvd_gcd hdT hdU))
    _ = T * U := Nat.gcd_mul_lcm T U

end PisanoSupport

namespace PisanoBounds

def GoodSize (n P : ℕ) : Prop :=
  0 < P ∧ Even P ∧ (P ≤ n ∨ (4 ∣ P ∧ 3*P ≤ 8*n))

end PisanoBounds

namespace PisanoBounds

lemma primepower_split_size (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) : GoodSize (p^e) (p^(e-1) * (p-1)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpow : p^(e-1) * p = p^e := by
    rw [← pow_succ, show e-1+1=e by omega]
  refine ⟨Nat.mul_pos (pow_pos hp.pos _) (by omega), ?_, Or.inl ?_⟩
  · obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    refine ⟨p^(e-1)*k, ?_⟩
    have hk' : p-1 = k+k := by omega
    rw [hk', Nat.mul_add]
  · calc
      p^(e-1)*(p-1) ≤ p^(e-1)*p := Nat.mul_le_mul_left _ (Nat.sub_le p 1)
      _ = p^e := hpow

lemma primepower_nonsplit_size (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) : GoodSize (p^e) (p^(e-1) * (2*(p+1))) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpow : p^(e-1) * p = p^e := by
    rw [← pow_succ, show e-1+1=e by omega]
  have h4 : 4 ∣ p^(e-1) * (2*(p+1)) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    refine ⟨p^(e-1)*(k+1), ?_⟩
    rw [hk]
    ring
  refine ⟨Nat.mul_pos (pow_pos hp.pos _) (by omega), ?_, Or.inr ⟨h4, ?_⟩⟩
  · exact even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  · calc
      3 * (p^(e-1) * (2*(p+1))) = p^(e-1) * (6*(p+1)) := by ring
      _ ≤ p^(e-1) * (8*p) := Nat.mul_le_mul_left _ (by omega)
      _ = 8*p^e := by rw [← hpow]; ring

end PisanoBounds

namespace PisanoBoundsSeven

def GoodSize7 (n P : ℕ) : Prop :=
  0 < P ∧ Even P ∧ (P ≤ n ∨ (4 ∣ P ∧ 7*P ≤ 16*n))

def StrongSize7 (n P : ℕ) : Prop :=
  2*P ≤ n ∨ (4 ∣ P ∧ 49*P ≤ 64*n)

lemma merge_strong7 {a b P T : ℕ} (hP : GoodSize7 a P) (hT : GoodSize7 b T) :
    StrongSize7 (a*b) (Nat.lcm P T) := by
  have hPe : 2 ∣ P := even_iff_two_dvd.mp hP.2.1
  have hTe : 2 ∣ T := even_iff_two_dvd.mp hT.2.1
  rcases hP.2.2 with hp | ⟨hP4, hp⟩ <;> rcases hT.2.2 with ht | ⟨hT4, ht⟩
  · left
    exact (PisanoSupport.common_dvd_mul_lcm_le hP.1 hPe hTe).trans (Nat.mul_le_mul hp ht)
  · right
    refine ⟨hT4.trans (Nat.dvd_lcm_right P T), ?_⟩
    have hL := PisanoSupport.common_dvd_mul_lcm_le hP.1 hPe hTe
    have hm := Nat.mul_le_mul hp ht
    nlinarith
  · right
    refine ⟨hP4.trans (Nat.dvd_lcm_left P T), ?_⟩
    have hL := PisanoSupport.common_dvd_mul_lcm_le hP.1 hPe hTe
    have hm := Nat.mul_le_mul hp ht
    nlinarith
  · right
    refine ⟨hP4.trans (Nat.dvd_lcm_left P T), ?_⟩
    have hL := PisanoSupport.common_dvd_mul_lcm_le hP.1 hP4 hT4
    have hm := Nat.mul_le_mul hp ht
    nlinarith

lemma merge_size7 {a b P T : ℕ} (hP : GoodSize7 a P) (hT : GoodSize7 b T) :
    GoodSize7 (a*b) (Nat.lcm P T) := by
  refine ⟨Nat.lcm_pos hP.1 hT.1, ?_, ?_⟩
  · exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hP.2.1).trans (Nat.dvd_lcm_left P T))
  · rcases merge_strong7 hP hT with h | ⟨h4, h⟩
    · left; omega
    · exact Or.inr ⟨h4, by omega⟩

lemma strong_size7_weak {n P : ℕ} (h : StrongSize7 n P) : 49*P ≤ 64*n := by
  rcases h with h | ⟨_, h⟩ <;> omega

lemma primepower_split_size7 (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) : GoodSize7 (p^e) (p^(e-1)*(p-1)) := by
  have h := PisanoBounds.primepower_split_size p e hp hp2 he
  have hpow : p^(e-1)*p = p^e := by
    rw [← pow_succ, show e-1+1=e by omega]
  refine ⟨h.1, h.2.1, Or.inl ?_⟩
  exact (Nat.mul_le_mul_left _ (Nat.sub_le p 1)).trans_eq hpow

lemma primepower_nonsplit_size7 (p e : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (he : 0 < e) : GoodSize7 (p^e) (p^(e-1)*(2*(p+1))) := by
  have hp2 : p ≠ 2 := by omega
  have h := PisanoBounds.primepower_nonsplit_size p e hp hp2 he
  have h4 : 4 ∣ p^(e-1)*(2*(p+1)) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    refine ⟨p^(e-1)*(k+1), ?_⟩
    rw [hk]
    ring
  have hpow : p^(e-1)*p = p^e := by
    rw [← pow_succ, show e-1+1=e by omega]
  refine ⟨h.1, h.2.1, Or.inr ⟨h4, ?_⟩⟩
  calc
    7*(p^(e-1)*(2*(p+1))) = p^(e-1)*(14*(p+1)) := by ring
    _ ≤ p^(e-1)*(16*p) := Nat.mul_le_mul_left _ (by omega)
    _ = 16*p^e := by rw [← hpow]; ring

lemma primepower_goodsize7 (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hp5 : p ≠ 5) (he : 0 < e) :
    ∃ P, PisanoSupport.Q (ZMod (p^e))^P = 1 ∧ GoodSize7 (p^e) P := by
  have hp7 : 7 ≤ p := by
    have h2 := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    have h6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  letI : Fact p.Prime := ⟨hp⟩
  rcases PisanoSupport.prime_period p hp2 hp5 with h | h
  · refine ⟨p^k*(p-1), ?_, primepower_split_size7 p (k+1) hp hp2 (Nat.succ_pos k)⟩
    have hbase : ((Int.castRingHom (ZMod p)).mapMatrix (PisanoSupport.Q ℤ))^(p-1) = 1 := by
      simpa only [PisanoSupport.map_Q] using h
    have ht := MatrixLift.lift_period p (p-1) k hp (PisanoSupport.Q ℤ) hbase
    simpa only [PisanoSupport.map_Q, Nat.mul_comm] using ht
  · refine ⟨p^k*(2*(p+1)), ?_, primepower_nonsplit_size7 p (k+1) hp hp7 (Nat.succ_pos k)⟩
    have hbase : ((Int.castRingHom (ZMod p)).mapMatrix (PisanoSupport.Q ℤ))^(2*(p+1)) = 1 := by
      simpa only [PisanoSupport.map_Q] using h
    have ht := MatrixLift.lift_period p (2*(p+1)) k hp (PisanoSupport.Q ℤ) hbase
    simpa only [PisanoSupport.map_Q, Nat.mul_comm] using ht

theorem construct7 (F : ℕ → ℕ → Prop)
    (hpows : ∀ p e : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 → 0 < e →
      ∃ P, F (p^e) P ∧ GoodSize7 (p^e) P)
    (hcrt : ∀ a b P T : ℕ, Nat.Coprime a b → F a P → F b T →
      F (a*b) (Nat.lcm P T)) :
    ∀ n : ℕ, Odd n → ¬ 3 ∣ n → ¬ 5 ∣ n → 1 < n →
      (∃ P, F n P ∧ GoodSize7 n P) ∧
      ((∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p^e) ∨
        ∃ P, F n P ∧ 0 < P ∧ Even P ∧ StrongSize7 n P) := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p e hp he hn h3 h5 hbig
    have hpo : Odd p := (Nat.odd_pow_iff he.ne').mp hn
    have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hpo
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 (dvd_pow_self 3 he.ne')
    have hp5 : p ≠ 5 := by rintro rfl; exact h5 (dvd_pow_self 5 he.ne')
    exact ⟨hpows p e hp hp2 hp3 hp5 he, Or.inl ⟨p,e,hp,he,rfl⟩⟩
  · intro hn
    exact False.elim (Nat.not_odd_zero hn)
  · intro hn h3 h5 hbig
    omega
  · intro a b ha hb hcop iha ihb hn h3 h5 hbig
    have h3a : ¬ 3 ∣ a := fun h => h3 (dvd_mul_of_dvd_left h b)
    have h3b : ¬ 3 ∣ b := fun h => h3 (dvd_mul_of_dvd_right h a)
    have h5a : ¬ 5 ∣ a := fun h => h5 (dvd_mul_of_dvd_left h b)
    have h5b : ¬ 5 ∣ b := fun h => h5 (dvd_mul_of_dvd_right h a)
    obtain ⟨P, hPF, hP⟩ := (iha (Nat.odd_mul.mp hn).1 h3a h5a ha).1
    obtain ⟨T, hTF, hT⟩ := (ihb (Nat.odd_mul.mp hn).2 h3b h5b hb).1
    have hret := hcrt a b P T hcop hPF hTF
    have hs := merge_size7 hP hT
    exact ⟨⟨Nat.lcm P T, hret, hs⟩,
      Or.inr ⟨Nat.lcm P T, hret, hs.1, hs.2.1, merge_strong7 hP hT⟩⟩

lemma global_alternative7 (n : ℕ) (ho : Odd n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (hn : 1 < n) :
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p^e) ∨
      ∃ P, PisanoSupport.Q (ZMod n)^P = 1 ∧ 0 < P ∧ Even P ∧ StrongSize7 n P := by
  apply (construct7 (fun n P => PisanoSupport.Q (ZMod n)^P=1)
    primepower_goodsize7 ?_ n ho h3 h5 hn).2
  intro a b P T hab ha hb
  have ha' : ((Int.castRingHom (ZMod a)).mapMatrix (PisanoSupport.Q ℤ))^P=1 := by
    simpa only [PisanoSupport.map_Q] using ha
  have hb' : ((Int.castRingHom (ZMod b)).mapMatrix (PisanoSupport.Q ℤ))^T=1 := by
    simpa only [PisanoSupport.map_Q] using hb
  simpa only [PisanoSupport.map_Q] using
    PisanoSupport.matrix_return_coprime_lcm (PisanoSupport.Q ℤ) hab ha' hb'

lemma lcm_six_short {n P : ℕ} (hn : 74 ≤ n) (hPe : Even P)
    (hP : StrongSize7 n P) : Nat.lcm 6 P < 4*n-6 := by
  have hL := PisanoSupport.common_dvd_mul_lcm_le (by decide : 0 < 6)
    (by decide : 2 ∣ 6) (even_iff_two_dvd.mp hPe)
  have hW := strong_size7_weak hP
  have hbound : 49 * Nat.lcm 6 P ≤ 192*n := by nlinarith
  omega

lemma lcm_sixty_short {n P : ℕ} (hn : 15 ≤ n) (hPe : Even P)
    (hP : StrongSize7 n P) : Nat.lcm 60 P < 20*n-6 := by
  rcases hP with hP | ⟨h4, hP⟩
  · have hL := PisanoSupport.common_dvd_mul_lcm_le (by decide : 0 < 60)
      (by decide : 2 ∣ 60) (even_iff_two_dvd.mp hPe)
    have hbound : Nat.lcm 60 P ≤ 15*n := by nlinarith
    omega
  · have hL := PisanoSupport.common_dvd_mul_lcm_le (by decide : 0 < 60)
      (by decide : 4 ∣ 60) h4
    have hbound : 49 * Nat.lcm 60 P ≤ 960*n := by nlinarith
    omega

end PisanoBoundsSeven

namespace H2Local
open PisanoSupport

lemma fib_eq_entry (m r : ℕ) : (Nat.fib r : ZMod m) = (Q (ZMod m)^r) 0 1 := by
  cases r with
  | zero => simp
  | succ r => rw [fib_matrix_nat]; rfl

lemma fib_mod_period (m P r : ℕ) (hP : Q (ZMod m)^P = 1) :
    (Nat.fib (r % P) : ZMod m) = (Nat.fib r : ZMod m) := by
  have hper : Function.Periodic (fun t : ℕ => (Nat.fib t : ZMod m)) P := by
    intro t
    dsimp
    rw [fib_eq_entry, fib_eq_entry, pow_add, hP, mul_one]
  exact hper.map_mod_nat r

lemma fib_mod_three (r : ℕ) :
    (Nat.fib (r%3) : ZMod 2) = (Nat.fib r : ZMod 2) := by
  apply fib_mod_period
  rw [show 3=2+1 by decide, fib_matrix_nat]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Nat.fib] <;> decide

lemma hit_not_dvd_three {n : ℕ} (hn : 13<n) (he : Even n)
    (hd : n ∣ Nat.fib (n-6)+13) : ¬ 3 ∣ n := by
  intro h3
  have h2 : 2 ∣ n := even_iff_two_dvd.mp he
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib (n-6)+13) 2).mpr (h2.trans hd)
  push_cast at hz
  rw [← fib_mod_three (n-6)] at hz
  have hm : n%3=0 := Nat.mod_eq_zero_of_dvd h3
  have hr : (n-6)%3=0 := by omega
  norm_num [hr] at hz
  exact (by decide : (13 : ZMod 2) ≠ 0) hz

lemma fib_odd_of_mod_three {r : ℕ} (hr : r%3≠0) : Odd (Nat.fib r) := by
  have hh := fib_mod_three r
  have hb : r%3<3 := Nat.mod_lt _ (by decide)
  have hcast : (Nat.fib r : ZMod 2)=1 := by
    rcases (by omega : r%3=1 ∨ r%3=2) with h|h
    · simpa [h] using hh.symm
    · simpa [h] using hh.symm
  exact ZMod.natCast_eq_one_iff_odd.mp hcast

lemma return_8 : Q (ZMod 8)^12=1 := by
  rw [show 12=11+1 by decide, fib_matrix_nat]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Nat.fib] <;> decide

lemma return_4 : Q (ZMod 4)^6=1 := by
  rw [show 6=5+1 by decide, fib_matrix_nat]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Nat.fib] <;> decide

lemma return_25 : Q (ZMod 25)^100=1 := by
  rw [show 100=99+1 by decide, fib_matrix_nat]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Nat.fib] <;> decide

lemma return_5 : Q (ZMod 5)^20=1 := by
  rw [show 20=19+1 by decide, fib_matrix_nat]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Nat.fib] <;> decide

lemma hit_not_dvd_eight {n : ℕ} (hn : 13<n)
    (hd : n ∣ Nat.fib (n-6)+13) : ¬ 8 ∣ n := by
  intro h8
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib (n-6)+13) 8).mpr (h8.trans hd)
  push_cast at hz
  rw [← fib_mod_period 8 12 (n-6) return_8] at hz
  have hm : n%8=0 := Nat.mod_eq_zero_of_dvd h8
  have hr : (n-6)%12=2 ∨ (n-6)%12=6 ∨ (n-6)%12=10 := by omega
  rcases hr with h|h|h
  · rw [h] at hz
    exact (by decide : (Nat.fib 2 : ZMod 8)+13≠0) hz
  · rw [h] at hz
    exact (by decide : (Nat.fib 6 : ZMod 8)+13≠0) hz
  · rw [h] at hz
    exact (by decide : (Nat.fib 10 : ZMod 8)+13≠0) hz

lemma hit_not_dvd_twentyfive {n : ℕ} (hn : 13<n) (he : Even n)
    (hd : n ∣ Nat.fib (n-6)+13) : ¬ 25 ∣ n := by
  intro h25
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib (n-6)+13) 25).mpr (h25.trans hd)
  push_cast at hz
  rw [← fib_mod_period 25 100 (n-6) return_25] at hz
  have hm : n%25=0 := Nat.mod_eq_zero_of_dvd h25
  have h2 : n%2=0 := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp he)
  have hr : (n-6)%100=44 ∨ (n-6)%100=94 := by omega
  rcases hr with h|h
  · rw [h] at hz
    exact (by decide : (Nat.fib 44 : ZMod 25)+13≠0) hz
  · rw [h] at hz
    exact (by decide : (Nat.fib 94 : ZMod 25)+13≠0) hz

lemma hit_mod_three_of_four {n : ℕ} (hn : 13<n) (h4 : 4∣n)
    (hd : n ∣ Nat.fib (n-6)+13) : n%3=1 := by
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib (n-6)+13) 4).mpr (h4.trans hd)
  push_cast at hz
  rw [← fib_mod_period 4 6 (n-6) return_4] at hz
  have hm : n%4=0 := Nat.mod_eq_zero_of_dvd h4
  by_contra hb
  have hr : (n-6)%6=0 ∨ (n-6)%6=2 := by omega
  rcases hr with h|h
  · rw [h] at hz
    exact (by decide : (Nat.fib 0 : ZMod 4)+13≠0) hz
  · rw [h] at hz
    exact (by decide : (Nat.fib 2 : ZMod 4)+13≠0) hz

lemma hit_not_dvd_five_of_two_mod_four {n : ℕ} (hn : 13<n) (h4 : n%4=2)
    (hd : n ∣ Nat.fib (n-6)+13) : ¬ 5∣n := by
  intro h5
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib (n-6)+13) 5).mpr (h5.trans hd)
  push_cast at hz
  rw [← fib_mod_period 5 20 (n-6) return_5] at hz
  have hm : n%5=0 := Nat.mod_eq_zero_of_dvd h5
  have hr : (n-6)%20=4 := by omega
  rw [hr] at hz
  exact (by decide : (Nat.fib 4 : ZMod 5)+13≠0) hz

lemma hit_sub_period {m P r : ℕ} (hP : Q (ZMod m)^P=1) (hb : P≤r)
    (hd : m∣Nat.fib r+13) : m∣Nat.fib (r-P)+13 := by
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib r+13) m).mpr hd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast at hz ⊢
  have hf : (Nat.fib (r-P) : ZMod m) = (Nat.fib r : ZMod m) := by
    rw [fib_eq_entry, fib_eq_entry]
    conv_rhs => rw [show r=(r-P)+P by omega, pow_add, hP, mul_one]
  rwa [hf]

lemma earlier_of_period {n P : ℕ} (hp : 0<P) (hb : P<n-6)
    (hP : Q (ZMod n)^P=1) (hd : n∣Nat.fib (n-6)+13) :
    ∃ i : ℕ, 0 < i ∧ i < n - 6 ∧ n ∣ Nat.fib i + 13 := by
  exact ⟨n-6-P, by omega, by omega, hit_sub_period hP hb.le hd⟩

lemma earlier_of_odd_part_period {m P : ℕ} (hm : Odd m) (hp : 0<P)
    (hb : P<2*m-6) (hP : Q (ZMod m)^P=1)
    (h3 : (2*m-6-P)%3≠0) (hd : 2*m∣Nat.fib (2*m-6)+13) :
    ∃ i : ℕ, 0 < i ∧ i < 2 * m - 6 ∧ 2 * m ∣ Nat.fib i + 13 := by
  refine ⟨2*m-6-P, by omega, by omega, ?_⟩
  apply hm.coprime_two_left.mul_dvd_of_dvd_of_dvd
  · apply even_iff_two_dvd.mp
    exact (fib_odd_of_mod_three h3).add_odd (by decide : Odd 13)
  · apply hit_sub_period hP hb.le
    exact (dvd_mul_left m 2).trans hd

lemma seven_pow_mod28 (e : ℕ) (he : 0<e) : 7^e%28=7 ∨ 7^e%28=21 := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases hz : e=0
    · subst e; norm_num
    · have hi := ih (by omega)
      rw [pow_succ, Nat.mul_mod]
      rcases hi with hi|hi <;> rw [hi] <;> norm_num

lemma return_49 : Q (ZMod 49)^112=1 := by
  rw [show 112=111+1 by decide, fib_matrix_nat]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Nat.fib] <;> decide

lemma no_hit_four_seven_pow {e : ℕ} (he : 2≤e) :
    ¬ 4*7^e∣Nat.fib (4*7^e-6)+13 := by
  intro hd
  have hpow : 49∣7^e := by
    change 7^2∣7^e
    exact pow_dvd_pow 7 he
  have h49 : 49∣4*7^e := dvd_mul_of_dvd_right hpow 4
  have hlow : 49≤7^e := Nat.le_of_dvd (pow_pos (by decide) _) hpow
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib (4*7^e-6)+13) 49).mpr (h49.trans hd)
  push_cast at hz
  rw [← fib_mod_period 49 112 (4*7^e-6) return_49] at hz
  have hr : (4*7^e-6)%112=22 ∨ (4*7^e-6)%112=78 := by
    have hmod := seven_pow_mod28 e (by omega)
    omega
  rcases hr with h|h
  · rw [h] at hz
    exact (by decide : (Nat.fib 22 : ZMod 49)+13≠0) hz
  · rw [h] at hz
    exact (by decide : (Nat.fib 78 : ZMod 49)+13≠0) hz

lemma earlier_of_two_period_choices {m P : ℕ} (hm : Odd m) (hp : 0<P)
    (hb : P < m - 3) (hP : Q (ZMod m)^P=1) (h3 : ¬ 3∣m)
    (hd : 2*m∣Nat.fib (2*m-6)+13) :
    ∃ i : ℕ, 0 < i ∧ i < 2*m-6 ∧ 2*m ∣ Nat.fib i+13 := by
  have hm3 : m%3≠0 := mt Nat.dvd_of_mod_eq_zero h3
  by_cases hi : (2*m-6-P)%3=0
  · have hP2 : Q (ZMod m)^(2*P)=1 := by
      rw [Nat.mul_comm 2 P, pow_mul, hP, one_pow]
    apply earlier_of_odd_part_period hm (P:=2*P) (by omega) (by omega) hP2 _ hd
    omega
  · exact earlier_of_odd_part_period hm hp (by omega) hP hi hd

end H2Local

namespace EvenPrimePower
open PisanoSupport

lemma primepower_alternative (p e : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    Q (ZMod p)^(p^e) = Q (ZMod p) ∨
    Q (ZMod p)^(p^e) = 1-Q (ZMod p) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, pow_mul]
    rcases ih with h | h
    · rw [h]
      exact prime_alternative p hp2 hp5
    · rw [h, sub_pow_char_of_commute p (Commute.one_left _), one_pow]
      rcases prime_alternative p hp2 hp5 with h | h
      · exact Or.inr (by rw [h])
      · left
        rw [h]
        noncomm_ring

def K (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![5, -8; -8, 13]

lemma Q_six_K (R : Type*) [CommRing R] : Q R^6 * K R = 1 := by
  change Q R^(5+1) * K R = 1
  rw [fib_matrix_nat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [K, Nat.fib, Matrix.mul_apply, Fin.sum_univ_two]

lemma Q_shift_six (R : Type*) [CommRing R] (n : ℕ) (hn : 6 ≤ n) :
    Q R^(n-6) = Q R^n * K R := by
  calc
    Q R^(n-6) = Q R^(n-6) * (Q R^6 * K R) := by rw [Q_six_K, mul_one]
    _ = (Q R^(n-6) * Q R^6) * K R := by rw [mul_assoc]
    _ = Q R^n * K R := by rw [← pow_add, Nat.sub_add_cancel hn]

lemma fib_entry (R : Type*) [CommRing R] (n : ℕ) :
    (Q R^n) 0 1 = (Nat.fib n : R) := by
  cases n with
  | zero => simp
  | succ n => rw [fib_matrix_nat]; simp

lemma one_sub_Q_power (R : Type*) [CommRing R] (r : ℕ) :
    (1-Q R)^(r+1) = !![(Nat.fib r : R), -(Nat.fib (r+1) : R);
      -(Nat.fib (r+1) : R), (Nat.fib (r+2) : R)] := by
  induction r with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  | succ r ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two, Nat.cast_add] <;> ring

lemma scaled_endpoint (a p e : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hn : 6 ≤ a*p^e) (hd : p ∣ Nat.fib (a*p^e-6)+13) :
    ((Q (ZMod p)^a * K (ZMod p)) 0 1) + 13 = 0 ∨
    (((1-Q (ZMod p))^a * K (ZMod p)) 0 1) + 13 = 0 := by
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib (a*p^e-6)+13) p).mpr hd
  push_cast at hz
  rw [← fib_entry (ZMod p), Q_shift_six _ _ hn] at hz
  rw [Nat.mul_comm a (p^e), pow_mul] at hz
  rcases primepower_alternative p e hp2 hp5 with h | h
  · exact Or.inl (by simpa only [h] using hz)
  · exact Or.inr (by simpa only [h] using hz)

lemma divisors_two (p e : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hn : 6 ≤ 2*p^e) (hd : p ∣ Nat.fib (2*p^e-6)+13) : p ∣ 10 ∨ p ∣ 8 := by
  rcases scaled_endpoint 2 p e hp2 hp5 hn hd with h | h
  · left
    rw [fib_matrix_nat (ZMod p) 1] at h
    norm_num [K, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib] at h
    exact (ZMod.natCast_eq_zero_iff 10 p).mp h
  · right
    rw [one_sub_Q_power (ZMod p) 1] at h
    norm_num [K, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib] at h
    exact (ZMod.natCast_eq_zero_iff 8 p).mp h

lemma divisors_four (p e : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hn : 6 ≤ 4*p^e) (hd : p ∣ Nat.fib (4*p^e-6)+13) : p ∣ 12 ∨ p ∣ 42 := by
  rcases scaled_endpoint 4 p e hp2 hp5 hn hd with h | h
  · left
    rw [show 4=3+1 by decide, fib_matrix_nat] at h
    norm_num [K, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib] at h
    exact (ZMod.natCast_eq_zero_iff 12 p).mp h
  · right
    rw [show 4=3+1 by decide, one_sub_Q_power] at h
    norm_num [K, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib] at h
    exact (ZMod.natCast_eq_zero_iff 42 p).mp h

lemma divisors_twenty (p e : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hn : 6 ≤ 20*p^e) (hd : p ∣ Nat.fib (20*p^e-6)+13) : p ∣ 390 ∨ p ∣ 121380 := by
  rcases scaled_endpoint 20 p e hp2 hp5 hn hd with h | h
  · left
    rw [show 20=19+1 by decide, fib_matrix_nat] at h
    norm_num [K, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib] at h
    exact (ZMod.natCast_eq_zero_iff 390 p).mp h
  · right
    rw [show 20=19+1 by decide, one_sub_Q_power] at h
    norm_num [K, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib] at h
    exact (ZMod.natCast_eq_zero_iff 121380 p).mp h

lemma no_hit_two_primepower (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (he : 0 < e) (hn : 13 < 2*p^e) : ¬ 2*p^e ∣ Nat.fib (2*p^e-6)+13 := by
  intro hd
  haveI : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ 2*p^e := dvd_mul_of_dvd_right (dvd_pow_self p he.ne') 2
  have hh := divisors_two p e hp2 hp5 (by omega) (hpn.trans hd)
  change p ∣ 2*5 ∨ p ∣ 2*(2*2) at hh
  simp only [hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)] at hh
  tauto

lemma prime_ne_three_of_hit (a p e : ℕ) (he : 0 < e) (ha : Even a)
    (hn : 13 < a*p^e) (hd : a*p^e ∣ Nat.fib (a*p^e-6)+13) : p ≠ 3 := by
  intro h
  subst p
  exact H2Local.hit_not_dvd_three hn (ha.mul_right _) hd
    (dvd_mul_of_dvd_right (dvd_pow_self 3 he.ne') a)

lemma four_primepower_eq28 (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (he : 0 < e) (hn : 13 < 4*p^e) (hd : 4*p^e ∣ Nat.fib (4*p^e-6)+13) :
    4*p^e = 28 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp3 : p ≠ 3 := prime_ne_three_of_hit 4 p e he (by decide) hn hd
  have hpn : p ∣ 4*p^e := dvd_mul_of_dvd_right (dvd_pow_self p he.ne') 4
  have hh := divisors_four p e hp2 hp5 (by omega) (hpn.trans hd)
  change p ∣ 2*(2*3) ∨ p ∣ 2*(3*7) at hh
  simp only [hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)] at hh
  have hp7 : p=7 := by tauto
  subst p
  have he1 : e=1 := by
    by_contra h
    exact H2Local.no_hit_four_seven_pow (by omega) hd
  norm_num [he1]

lemma twenty_primepower_eq17 (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (he : 0 < e) (hn : 13 < 20*p^e) (hd : 20*p^e ∣ Nat.fib (20*p^e-6)+13) :
    p = 17 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp3 : p ≠ 3 := prime_ne_three_of_hit 20 p e he (by decide) hn hd
  have hpn : p ∣ 20*p^e := dvd_mul_of_dvd_right (dvd_pow_self p he.ne') 20
  have hh := divisors_twenty p e hp2 hp5 (by omega) (hpn.trans hd)
  change p ∣ 2*(3*(5*13)) ∨ p ∣ 2*(2*(3*(5*(7*(17*17))))) at hh
  simp only [hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)] at hh
  have hh' : p=7 ∨ p=13 ∨ p=17 := by tauto
  have hmod := H2Local.hit_mod_three_of_four hn
    (show 4 ∣ 20*p^e from ⟨5*p^e, by ring⟩) hd
  rcases hh' with h | h | h
  · subst p
    norm_num [Nat.mul_mod, Nat.pow_mod] at hmod
  · subst p
    norm_num [Nat.mul_mod, Nat.pow_mod] at hmod
  · exact h

lemma period_twenty : Q (ZMod 20)^60=1 := by
  change Q (ZMod 20)^(59+1)=1
  rw [fib_matrix_nat]
  decide

lemma period_seventeen : Q (ZMod 17)^36=1 := by
  change Q (ZMod 17)^(35+1)=1
  rw [fib_matrix_nat]
  decide

lemma twenty_seventeen_earlier (e : ℕ) (he : 0 < e)
    (hd : 20*17^e ∣ Nat.fib (20*17^e-6)+13) :
    ∃ i : ℕ, 0 < i ∧ i < 20*17^e-6 ∧ 20*17^e ∣ Nat.fib i+13 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let P := 180*17^k
  have hpos : 0 < P := by dsimp [P]; positivity
  have hlt : P < 20*17^(k+1)-6 := by
    have hx : 0 < 17^k := by positivity
    dsimp [P]
    rw [pow_succ]
    omega
  have hb : ((Int.castRingHom (ZMod 17)).mapMatrix (Q ℤ))^36=1 := by
    simpa only [map_Q] using period_seventeen
  have hl := MatrixLift.lift_period 17 36 k (by decide) (Q ℤ) hb
  have hleft : ((Int.castRingHom (ZMod 20)).mapMatrix (Q ℤ))^P=1 := by
    apply matrix_return_of_dvd (Q ℤ) 20 (T := 60)
    · exact ⟨3*17^k, by dsimp [P]; ring⟩
    · simpa only [map_Q] using period_twenty
  have hright : ((Int.castRingHom (ZMod (17^(k+1)))).mapMatrix (Q ℤ))^P=1 := by
    apply matrix_return_of_dvd (Q ℤ) (17^(k+1)) (T := 36*17^k)
    · exact ⟨5, by dsimp [P]; ring⟩
    · exact hl
  have hcop : Nat.Coprime 20 (17^(k+1)) := (by decide : Nat.Coprime 20 17).pow_right (k+1)
  have hret : Q (ZMod (20*17^(k+1)))^P=1 := by
    simpa only [map_Q] using matrix_return_coprime (Q ℤ) hcop hleft hright
  exact H2Local.earlier_of_period hpos hlt hret hd

lemma twenty_primepower_earlier (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (he : 0 < e) (hn : 13 < 20*p^e) (hd : 20*p^e ∣ Nat.fib (20*p^e-6)+13) :
    ∃ i : ℕ, 0 < i ∧ i < 20*p^e-6 ∧ 20*p^e ∣ Nat.fib i+13 := by
  have h := twenty_primepower_eq17 p e hp hp2 hp5 he hn hd
  subst p
  exact twenty_seventeen_earlier e he hd

end EvenPrimePower

namespace H2TwoPrimes
open PisanoSupport H2Local

lemma mod_three_pow_product {p q k l : ℕ} (hp : ¬ 3 ∣ p) (hq : ¬ 3 ∣ q) :
    (p^k*q^l)%3≠0 := by
  intro h
  have hd : 3∣p^k*q^l := Nat.dvd_of_mod_eq_zero h
  rcases Nat.prime_three.dvd_mul.mp hd with h|h
  · exact hp (Nat.prime_three.dvd_of_dvd_pow h)
  · exact hq (Nat.prime_three.dvd_of_dvd_pow h)

lemma nonzero_sub_nonsplit {p q A : ℕ} (hp : p%3≠0) (hq : q%3≠0) (hA : A%3≠0)
    (hb : (p+1)*(q+1)*A<2*p*q*A-6) :
    (2*p*q*A-6-(p+1)*(q+1)*A)%3≠0 := by
  have hpv : p%3=1 ∨ p%3=2 := by omega
  have hqv : q%3=1 ∨ q%3=2 := by omega
  have hAv : A%3=1 ∨ A%3=2 := by omega
  rcases hpv with hp|hp <;> rcases hqv with hq|hq <;> rcases hAv with hA|hA
  all_goals
    have hN : (2*p*q*A)%3=(((2*(p%3))*(q%3))*(A%3))%3 := by simp [Nat.mul_mod]
    have hT : ((p+1)*(q+1)*A)%3=((((p%3+1)%3)*((q%3+1)%3))*(A%3))%3 := by simp [Nat.mul_mod, Nat.add_mod]
    norm_num [hp,hq,hA] at hN hT
    omega

lemma nonzero_sub_mixed {p q A : ℕ} (hp : p%3≠0) (hq : q%3≠0) (hA : A%3≠0)
    (hqlow : 1≤q) (hb : (p+1)*(q-1)*A<2*p*q*A-6) :
    (2*p*q*A-6-(p+1)*(q-1)*A)%3≠0 := by
  have hpv : p%3=1 ∨ p%3=2 := by omega
  have hqv : q%3=1 ∨ q%3=2 := by omega
  have hAv : A%3=1 ∨ A%3=2 := by omega
  rcases hpv with hp|hp <;> rcases hqv with hq|hq <;> rcases hAv with hA|hA
  all_goals
    have hN : (2*p*q*A)%3=(((2*(p%3))*(q%3))*(A%3))%3 := by simp [Nat.mul_mod]
    have hqm : (q-1)%3=(q%3+2)%3 := by omega
    have hT : ((p+1)*(q-1)*A)%3=((((p%3+1)%3)*((q-1)%3))*(A%3))%3 := by simp [Nat.mul_mod, Nat.add_mod]
    norm_num [hp,hq,hA,hqm] at hN hT
    omega

lemma combine_period {a b P T V : ℕ} (hab : Nat.Coprime a b) (hPV : P∣V) (hTV : T∣V)
    (hP : Q (ZMod a)^P=1) (hT : Q (ZMod b)^T=1) : Q (ZMod (a*b))^V=1 := by
  have hPa : ((Int.castRingHom (ZMod a)).mapMatrix (Q ℤ))^P=1 := by
    simpa only [map_Q] using hP
  have hTb : ((Int.castRingHom (ZMod b)).mapMatrix (Q ℤ))^T=1 := by
    simpa only [map_Q] using hT
  simpa only [map_Q] using matrix_return_coprime (Q ℤ) hab
    (matrix_return_of_dvd (Q ℤ) a hPV hPa) (matrix_return_of_dvd (Q ℤ) b hTV hTb)

lemma lift_prime_period {p P : ℕ} (hp : p.Prime) (hP : Q (ZMod p)^P=1) (k : ℕ) :
    Q (ZMod (p^(k+1)))^(P*p^k)=1 := by
  have hh : ((Int.castRingHom (ZMod p)).mapMatrix (Q ℤ))^P=1 := by
    simpa only [map_Q] using hP
  simpa only [map_Q] using MatrixLift.lift_period p P k hp (Q ℤ) hh

lemma bound_nonsplit {p q A : ℕ} (hp : 7≤p) (hq : 7≤q) (hA : 0<A) :
    (p+1)*(q+1)*A < 2*p*q*A-6 := by
  have hpa := Nat.mul_le_mul_right A (Nat.mul_le_mul_left p hq)
  have hqa := Nat.mul_le_mul_right A (Nat.mul_le_mul_right q hp)
  have hpqa := Nat.mul_le_mul_right A (Nat.mul_le_mul hp hq)
  have hh : (p+1)*(q+1)*A+6 < 2*p*q*A := by nlinarith
  omega

lemma bound_mixed {p q A : ℕ} (hp : 7≤p) (hq : 7≤q) (hA : 0<A) :
    (p+1)*(q-1)*A < 2*p*q*A-6 := by
  apply lt_of_le_of_lt _ (bound_nonsplit hp hq hA)
  exact Nat.mul_le_mul_right A (Nat.mul_le_mul_left (p+1) (by omega))

lemma bound_split {u v A : ℕ} (hu : 3≤u) (hv : 3≤v) (hA : 0<A) :
    6*u*v*A < 2*(2*u+1)*(2*v+1)*A-6 := by
  have huv := Nat.mul_le_mul_right A (Nat.mul_le_mul hu hv)
  have hh : 6*u*v*A+6 < 2*(2*u+1)*(2*v+1)*A := by nlinarith
  omega

lemma prime_not_dvd_three {p : ℕ} (hp : p.Prime) (hp7 : 7≤p) : ¬ 3∣p := by
  intro hd
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  omega

end H2TwoPrimes

namespace H2TwoPrimes
open PisanoSupport H2Local

lemma earlier_two_nonsplit (p q k l : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp7 : 7≤p) (hq7 : 7≤q) (hpq : p≠q)
    (hP : Q (ZMod p)^(2*(p+1))=1) (hQ : Q (ZMod q)^(2*(q+1))=1)
    (hd : 2*(p^(k+1)*q^(l+1)) ∣ Nat.fib (2*(p^(k+1)*q^(l+1))-6)+13) :
    ∃ i : ℕ, 0 < i ∧ i < 2*(p^(k+1)*q^(l+1))-6 ∧
      2*(p^(k+1)*q^(l+1)) ∣ Nat.fib i+13 := by
  let A := p^k*q^l
  let T := (p+1)*(q+1)*A
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hqOdd : Odd q := hq.odd_of_ne_two (by omega)
  have hmOdd : Odd (p^(k+1)*q^(l+1)) := (hpOdd.pow : Odd (p^(k+1))).mul (hqOdd.pow : Odd (q^(l+1)))
  have hp3 := prime_not_dvd_three hp hp7
  have hq3 := prime_not_dvd_three hq hq7
  have hA3 : A%3≠0 := mod_three_pow_product hp3 hq3
  have hApos : 0<A := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hN : 2*(p^(k+1)*q^(l+1))=2*p*q*A := by dsimp [A]; simp only [pow_succ]; ring
  have hb0 : T<2*p*q*A-6 := bound_nonsplit hp7 hq7 hApos
  have hb : T<2*(p^(k+1)*q^(l+1))-6 := by simpa only [hN] using hb0
  have hret : Q (ZMod (p^(k+1)*q^(l+1)))^T=1 := by
    apply combine_period (Nat.coprime_pow_primes (k+1) (l+1) hp hq hpq)
      (P:=2*(p+1)*p^k) (T:=2*(q+1)*q^l)
    · obtain ⟨v,hv⟩ := even_iff_two_dvd.mp (hqOdd.add_odd (by decide : Odd 1))
      refine ⟨v*q^l, ?_⟩
      dsimp [T,A]; rw [hv]; ring
    · obtain ⟨u,hu⟩ := even_iff_two_dvd.mp (hpOdd.add_odd (by decide : Odd 1))
      refine ⟨u*p^k, ?_⟩
      dsimp [T,A]; rw [hu]; ring
    · exact lift_prime_period hp hP k
    · exact lift_prime_period hq hQ l
  apply earlier_of_odd_part_period hmOdd (P:=T) (by dsimp [T]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hApos) hb hret _ hd
  simpa only [hN] using nonzero_sub_nonsplit
    (mt Nat.dvd_of_mod_eq_zero hp3) (mt Nat.dvd_of_mod_eq_zero hq3) hA3 hb0

end H2TwoPrimes

namespace H2TwoPrimes
open PisanoSupport H2Local

lemma earlier_two_mixed (p q k l : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp7 : 7≤p) (hq7 : 7≤q) (hpq : p≠q)
    (hP : Q (ZMod p)^(2*(p+1))=1) (hQ : Q (ZMod q)^(q-1)=1)
    (hd : 2*(p^(k+1)*q^(l+1)) ∣ Nat.fib (2*(p^(k+1)*q^(l+1))-6)+13) :
    ∃ i : ℕ, 0 < i ∧ i < 2*(p^(k+1)*q^(l+1))-6 ∧
      2*(p^(k+1)*q^(l+1)) ∣ Nat.fib i+13 := by
  let A := p^k*q^l
  let T := (p+1)*(q-1)*A
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hqOdd : Odd q := hq.odd_of_ne_two (by omega)
  have hmOdd : Odd (p^(k+1)*q^(l+1)) := (hpOdd.pow : Odd (p^(k+1))).mul (hqOdd.pow : Odd (q^(l+1)))
  have hp3 := prime_not_dvd_three hp hp7
  have hq3 := prime_not_dvd_three hq hq7
  have hA3 : A%3≠0 := mod_three_pow_product hp3 hq3
  have hApos : 0<A := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hN : 2*(p^(k+1)*q^(l+1))=2*p*q*A := by dsimp [A]; simp only [pow_succ]; ring
  have hb0 : T<2*p*q*A-6 := bound_mixed hp7 hq7 hApos
  have hb : T<2*(p^(k+1)*q^(l+1))-6 := by simpa only [hN] using hb0
  have hret : Q (ZMod (p^(k+1)*q^(l+1)))^T=1 := by
    apply combine_period (Nat.coprime_pow_primes (k+1) (l+1) hp hq hpq)
      (P:=2*(p+1)*p^k) (T:=(q-1)*q^l)
    · obtain ⟨v,hv⟩ := hqOdd
      have hv' : q-1=2*v := by omega
      refine ⟨v*q^l, ?_⟩
      dsimp [T,A]; rw [hv']; ring
    · refine ⟨(p+1)*p^k, ?_⟩
      dsimp [T,A]; ring
    · exact lift_prime_period hp hP k
    · exact lift_prime_period hq hQ l
  apply earlier_of_odd_part_period hmOdd (P:=T) (by dsimp [T]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hApos) hb hret _ hd
  simpa only [hN] using nonzero_sub_mixed
    (mt Nat.dvd_of_mod_eq_zero hp3) (mt Nat.dvd_of_mod_eq_zero hq3) hA3 (by omega) hb0

end H2TwoPrimes

namespace H2TwoPrimes
open PisanoSupport H2Local

lemma earlier_two_split (p q k l : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp7 : 7≤p) (hq7 : 7≤q) (hpq : p≠q)
    (hP : Q (ZMod p)^(p-1)=1) (hQ : Q (ZMod q)^(q-1)=1)
    (hd : 2*(p^(k+1)*q^(l+1)) ∣ Nat.fib (2*(p^(k+1)*q^(l+1))-6)+13) :
    ∃ i : ℕ, 0 < i ∧ i < 2*(p^(k+1)*q^(l+1))-6 ∧
      2*(p^(k+1)*q^(l+1)) ∣ Nat.fib i+13 := by
  let A := p^k*q^l
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hqOdd : Odd q := hq.odd_of_ne_two (by omega)
  have hmOdd : Odd (p^(k+1)*q^(l+1)) := (hpOdd.pow : Odd (p^(k+1))).mul (hqOdd.pow : Odd (q^(l+1)))
  obtain ⟨u,hu⟩ := hpOdd
  obtain ⟨v,hv⟩ := hqOdd
  have hpSub : p-1=2*u := by omega
  have hqSub : q-1=2*v := by omega
  have hpEq : p=2*u+1 := by omega
  have hqEq : q=2*v+1 := by omega
  have hu3 : 3≤u := by omega
  have hv3 : 3≤v := by omega
  let T := 6*u*v*A
  have hApos : 0<A := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hN : 2*(p^(k+1)*q^(l+1))=2*(2*u+1)*(2*v+1)*A := by
    calc
      _ = 2*p*q*A := by dsimp [A]; simp only [pow_succ]; ring
      _ = _ := by rw [hpEq,hqEq]
  have hb : T<2*(p^(k+1)*q^(l+1))-6 := by
    simpa only [hN] using bound_split hu3 hv3 hApos
  have hret : Q (ZMod (p^(k+1)*q^(l+1)))^T=1 := by
    apply combine_period (Nat.coprime_pow_primes (k+1) (l+1) hp hq hpq)
      (P:=(p-1)*p^k) (T:=(q-1)*q^l)
    · refine ⟨3*v*q^l, ?_⟩
      dsimp [T,A]; rw [hpSub]; ring
    · refine ⟨3*u*p^k, ?_⟩
      dsimp [T,A]; rw [hqSub]; ring
    · exact lift_prime_period hp hP k
    · exact lift_prime_period hq hQ l
  have hT3 : T%3=0 := by simp [T, Nat.mul_mod]
  have hm3 : (p^(k+1)*q^(l+1))%3≠0 :=
    mod_three_pow_product (prime_not_dvd_three hp hp7) (prime_not_dvd_three hq hq7)
  apply earlier_of_odd_part_period hmOdd (P:=T) (by dsimp [T]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hApos) hb hret _ hd
  omega

end H2TwoPrimes

namespace PisanoSupport

lemma q_crt (a b P T : ℕ) (hab : Nat.Coprime a b)
    (ha : Q (ZMod a)^P=1) (hb : Q (ZMod b)^T=1) :
    Q (ZMod (a*b))^(Nat.lcm P T)=1 := by
  have ha' : ((Int.castRingHom (ZMod a)).mapMatrix (Q ℤ))^P=1 := by
    simpa only [map_Q] using ha
  have hb' : ((Int.castRingHom (ZMod b)).mapMatrix (Q ℤ))^T=1 := by
    simpa only [map_Q] using hb
  simpa only [map_Q] using matrix_return_coprime_lcm (Q ℤ) hab ha' hb'

end PisanoSupport

namespace PisanoBoundsSeven

lemma global_goodsize7 (n : ℕ) (ho : Odd n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (hn : 1 < n) :
    ∃ P, PisanoSupport.Q (ZMod n)^P=1 ∧ GoodSize7 n P :=
  (construct7 (fun n P => PisanoSupport.Q (ZMod n)^P=1)
    primepower_goodsize7 PisanoSupport.q_crt n ho h3 h5 hn).1

end PisanoBoundsSeven

namespace PisanoTripleBounds

lemma merge_seven_strong_seven {a b P T : ℕ}
    (hP : PisanoBoundsSeven.GoodSize7 a P) (hTeven : Even T)
    (hT : PisanoBoundsSeven.StrongSize7 b T) :
    343 * Nat.lcm P T ≤ 256*(a*b) := by
  have hPe : 2 ∣ P := even_iff_two_dvd.mp hP.2.1
  have hTe : 2 ∣ T := even_iff_two_dvd.mp hTeven
  rcases hP.2.2 with hp | ⟨hP4, hp⟩ <;> rcases hT with ht | ⟨hT4, ht⟩
  · have hL := PisanoSupport.common_dvd_mul_lcm_le hP.1 hPe hTe
    have hm := Nat.mul_le_mul hp ht
    nlinarith
  · have hL := PisanoSupport.common_dvd_mul_lcm_le hP.1 hPe hTe
    have hm := Nat.mul_le_mul hp ht
    nlinarith
  · have hL := PisanoSupport.common_dvd_mul_lcm_le hP.1 hPe hTe
    have hm := Nat.mul_le_mul hp ht
    nlinarith
  · have hL := PisanoSupport.common_dvd_mul_lcm_le hP.1 hP4 hT4
    have hm := Nat.mul_le_mul hp ht
    nlinarith

lemma triple_lcm_bound {a b c P T U : ℕ}
    (hP : PisanoBoundsSeven.GoodSize7 a P)
    (hT : PisanoBoundsSeven.GoodSize7 b T)
    (hU : PisanoBoundsSeven.GoodSize7 c U) :
    343 * Nat.lcm P (Nat.lcm T U) ≤ 256*(a*b*c) := by
  have hTU := PisanoBoundsSeven.merge_size7 hT hU
  have hS := PisanoBoundsSeven.merge_strong7 hT hU
  simpa only [Nat.mul_assoc] using
    merge_seven_strong_seven hP hTU.2.1 hS

lemma triple_lcm_pos {a b c P T U : ℕ}
    (hP : PisanoBoundsSeven.GoodSize7 a P)
    (hT : PisanoBoundsSeven.GoodSize7 b T)
    (hU : PisanoBoundsSeven.GoodSize7 c U) :
    0 < Nat.lcm P (Nat.lcm T U) := Nat.lcm_pos hP.1 (Nat.lcm_pos hT.1 hU.1)

lemma triple_lcm_short {a b c P T U : ℕ} (hn : 12 ≤ a*b*c)
    (hP : PisanoBoundsSeven.GoodSize7 a P)
    (hT : PisanoBoundsSeven.GoodSize7 b T)
    (hU : PisanoBoundsSeven.GoodSize7 c U) :
    Nat.lcm P (Nat.lcm T U) < a*b*c-3 := by
  have hB := triple_lcm_bound hP hT hU
  omega

end PisanoTripleBounds

namespace PisanoSupport

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
lemma even_endpoint_le_1014 :
    ∀ n : Fin 1015, 13 < n.val → Even n.val →
      n.val ∣ Nat.fib (n.val-6)+13 → n.val = 28 ∨ n.val = 340 := by
  decide

lemma h2_small {n : ℕ} (hn : 13 < n) (hbound : n ≤ 1014)
    (he : Even n) (h28 : n ≠ 28) (hd : n ∣ Nat.fib (n-6)+13) :
    ∃ i : ℕ, 0 < i ∧ i < n-6 ∧ n ∣ Nat.fib i + 13 := by
  have h := even_endpoint_le_1014 ⟨n, by omega⟩ hn he hd
  change n = 28 ∨ n = 340 at h
  rcases h with h | h
  · exact False.elim (h28 h)
  · subst n
    exact ⟨154, by decide, by decide, by decide⟩


end PisanoSupport

namespace FibonacciFactors

def PP (n : ℕ) : Prop := ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p^e

def Two (n : ℕ) : Prop :=
  ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ PP a ∧ PP b ∧ Nat.Coprime a b ∧ n = a*b

def Three (n : ℕ) : Prop :=
  ∃ a b c : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧
    Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧ n = a*b*c

lemma two_mul {a b : ℕ} (ha : Two a) (hb : 1 < b) (hcop : Nat.Coprime a b) :
    Three (a*b) := by
  obtain ⟨u,v,hu,hv,hpu,hpv,huv,rfl⟩ := ha
  obtain ⟨hub,hvb⟩ := Nat.coprime_mul_iff_left.mp hcop
  exact ⟨u,v,b,hu,hv,hb,huv,hub,hvb,rfl⟩

lemma three_mul {a b : ℕ} (ha : Three a) (hb : 1 < b) (hcop : Nat.Coprime a b) :
    Three (a*b) := by
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw,rfl⟩ := ha
  obtain ⟨huvb,hwb⟩ := Nat.coprime_mul_iff_left.mp hcop
  obtain ⟨hub,hvb⟩ := Nat.coprime_mul_iff_left.mp huvb
  refine ⟨u,v,w*b,hu,hv,by nlinarith,huv,
    huw.mul_right hub,hvw.mul_right hvb,?_⟩
  ring

lemma classify : ∀ n : ℕ, 1 < n → PP n ∨ Two n ∨ Three n := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p e hp he _
    exact Or.inl ⟨p,e,hp,he,rfl⟩
  · intro h
    omega
  · intro h
    omega
  · intro a b ha hb hab iha ihb _
    rcases iha ha with hpa | hta | h3a
    · rcases ihb hb with hpb | htb | h3b
      · exact Or.inr (Or.inl ⟨a,b,ha,hb,hpa,hpb,hab,rfl⟩)
      · right; right
        simpa only [Nat.mul_comm b a] using two_mul htb ha hab.symm
      · right; right
        simpa only [Nat.mul_comm b a] using three_mul h3b ha hab.symm
    · exact Or.inr (Or.inr (two_mul hta hb hab))
    · exact Or.inr (Or.inr (three_mul h3a hb hab))

lemma no_common_prime {p a b : ℕ} (hp : p.Prime) (hab : Nat.Coprime a b)
    (hpa : p ∣ a) : ¬ p ∣ b := by
  intro hpb
  have h : p ∣ 1 := by
    simpa only [hab.gcd_eq_one] using Nat.dvd_gcd hpa hpb
  exact hp.not_dvd_one h

end FibonacciFactors

namespace H2PrimeFactors

lemma prime_ge_seven_of_pow {m p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hm : Odd m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m) (hmpe : m = p^e) :
    7 ≤ p := by
  have hpm : p ∣ m := by rw [hmpe]; exact dvd_pow_self p he.ne'
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hm.not_two_dvd_nat hpm
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact h3 hpm
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact h5 hpm
  by_contra h
  have hp6 : p ≤ 6 := by omega
  interval_cases p <;> norm_num at *

end H2PrimeFactors

namespace PisanoSupport

open H2Local

def Earlier (n : ℕ) : Prop := ∃ i : ℕ, 0 < i ∧ i < n-6 ∧ n ∣ Nat.fib i+13

lemma crt_Q {m n P T : ℕ} (hcop : Nat.Coprime m n)
    (hP : Q (ZMod m)^P = 1) (hT : Q (ZMod n)^T = 1) :
    Q (ZMod (m*n)) ^ Nat.lcm P T = 1 := by
  have hm : ((Int.castRingHom (ZMod m)).mapMatrix (Q ℤ))^P = 1 := by
    simpa only [map_Q] using hP
  have hn : ((Int.castRingHom (ZMod n)).mapMatrix (Q ℤ))^T = 1 := by
    simpa only [map_Q] using hT
  simpa only [map_Q] using matrix_return_coprime_lcm (Q ℤ) hcop hm hn

lemma return_twenty : Q (ZMod 20)^60 = 1 := by
  rw [show (60 : ℕ) = 59+1 by decide, fib_matrix_nat]
  decide

lemma coprime_four_of_odd {m : ℕ} (hm : Odd m) : Nat.Coprime 4 m := by
  simpa only [show (2 : ℕ)^2 = 4 by decide] using hm.coprime_two_left.pow_left 2

lemma earlier_four_from_strong {m P : ℕ} (hm : Odd m) (hmb : 74 ≤ m)
    (hp : 0 < P) (he : Even P) (hret : Q (ZMod m)^P=1)
    (hbound : PisanoBoundsSeven.StrongSize7 m P)
    (hd : 4*m ∣ Nat.fib (4*m-6)+13) : Earlier (4*m) := by
  apply earlier_of_period (P := Nat.lcm 6 P)
  · exact Nat.lcm_pos (by decide) hp
  · exact PisanoBoundsSeven.lcm_six_short hmb he hbound
  · exact crt_Q (coprime_four_of_odd hm) return_4 hret
  · exact hd

lemma earlier_twenty_from_strong {m P : ℕ} (hm : Odd m) (h5 : ¬ 5 ∣ m)
    (hmb : 15 ≤ m) (hp : 0 < P) (he : Even P) (hret : Q (ZMod m)^P=1)
    (hbound : PisanoBoundsSeven.StrongSize7 m P)
    (hd : 20*m ∣ Nat.fib (20*m-6)+13) : Earlier (20*m) := by
  have hc5 : Nat.Coprime 5 m := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5
  have hc20 : Nat.Coprime 20 m := by
    simpa only [show (4 : ℕ)*5=20 by decide] using (coprime_four_of_odd hm).mul_left hc5
  apply earlier_of_period (P := Nat.lcm 60 P)
  · exact Nat.lcm_pos (by decide) hp
  · exact PisanoBoundsSeven.lcm_sixty_short hmb he hbound
  · exact crt_Q hc20 return_twenty hret
  · exact hd


end PisanoSupport

namespace H2TwoPrimes
open PisanoSupport H2Local

lemma earlier_two_prime_powers (p q k l : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp7 : 7≤p) (hq7 : 7≤q) (hpq : p≠q)
    (hd : 2*(p^(k+1)*q^(l+1)) ∣ Nat.fib (2*(p^(k+1)*q^(l+1))-6)+13) :
    ∃ i : ℕ, 0 < i ∧ i < 2*(p^(k+1)*q^(l+1))-6 ∧
      2*(p^(k+1)*q^(l+1)) ∣ Nat.fib i+13 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  rcases prime_period p (by omega) (by omega) with hP|hP <;>
    rcases prime_period q (by omega) (by omega) with hQ|hQ
  · exact earlier_two_split p q k l hp hq hp7 hq7 hpq hP hQ hd
  · have hd' : 2*(q^(l+1)*p^(k+1)) ∣ Nat.fib (2*(q^(l+1)*p^(k+1))-6)+13 := by
      simpa only [Nat.mul_comm] using hd
    simpa only [Nat.mul_comm] using
      earlier_two_mixed q p l k hq hp hq7 hp7 hpq.symm hQ hP hd'
  · exact earlier_two_mixed p q k l hp hq hp7 hq7 hpq hP hQ hd
  · exact earlier_two_nonsplit p q k l hp hq hp7 hq7 hpq hP hQ hd


end H2TwoPrimes

namespace FibonacciEven
open PisanoSupport H2Local

lemma odd_of_dvd {a n : ℕ} (hn : Odd n) (ha : a ∣ n) : Odd a := by
  obtain ⟨b,rfl⟩ := ha
  exact Nat.Odd.of_mul_left hn

lemma triple_earlier {m : ℕ} (hm : Odd m) (hmb : 507 < m)
    (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m) (ht : FibonacciFactors.Three m)
    (hd : 2*m ∣ Nat.fib (2*m-6)+13) : Earlier (2*m) := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,rfl⟩ := ht
  have hda : a ∣ a*b*c := ⟨b*c, by ring⟩
  have hdb : b ∣ a*b*c := ⟨a*c, by ring⟩
  have hdc : c ∣ a*b*c := ⟨a*b, by ring⟩
  obtain ⟨P,hP,hPs⟩ := PisanoBoundsSeven.global_goodsize7 a
    (odd_of_dvd hm hda) (fun h => h3 (h.trans hda)) (fun h => h5 (h.trans hda)) ha
  obtain ⟨T,hT,hTs⟩ := PisanoBoundsSeven.global_goodsize7 b
    (odd_of_dvd hm hdb) (fun h => h3 (h.trans hdb)) (fun h => h5 (h.trans hdb)) hb
  obtain ⟨U,hU,hUs⟩ := PisanoBoundsSeven.global_goodsize7 c
    (odd_of_dvd hm hdc) (fun h => h3 (h.trans hdc)) (fun h => h5 (h.trans hdc)) hc
  have hret : Q (ZMod (a*b*c))^(Nat.lcm P (Nat.lcm T U))=1 := by
    rw [Nat.mul_assoc]
    exact q_crt a (b*c) P (Nat.lcm T U) (hab.mul_right hac) hP
      (q_crt b c T U hbc hT hU)
  exact earlier_of_two_period_choices hm
    (PisanoTripleBounds.triple_lcm_pos hPs hTs hUs)
    (PisanoTripleBounds.triple_lcm_short (by omega) hPs hTs hUs) hret h3 hd

lemma twice_odd_earlier {m : ℕ} (hm : Odd m) (hmb : 507 < m)
    (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m)
    (hd : 2*m ∣ Nat.fib (2*m-6)+13) : Earlier (2*m) := by
  rcases FibonacciFactors.classify m (by omega) with hpp | htwo | hthree
  · obtain ⟨p,e,hp,he,hmpe⟩ := hpp
    have hp7 := H2PrimeFactors.prime_ge_seven_of_pow hp he hm h3 h5 hmpe
    subst m
    exact False.elim (EvenPrimePower.no_hit_two_primepower p e hp
      (by omega) (by omega) he (by omega) hd)
  · obtain ⟨a,b,ha,hb,⟨p,e,hp,he,hape⟩,⟨q,f,hq,hf,hbqf⟩,hab,hmab⟩ := htwo
    have hda : a ∣ m := ⟨b,hmab⟩
    have hdb : b ∣ m := ⟨a,by rw [hmab]; ring⟩
    have hp7 := H2PrimeFactors.prime_ge_seven_of_pow hp he
      (odd_of_dvd hm hda) (fun h => h3 (h.trans hda)) (fun h => h5 (h.trans hda)) hape
    have hq7 := H2PrimeFactors.prime_ge_seven_of_pow hq hf
      (odd_of_dvd hm hdb) (fun h => h3 (h.trans hdb)) (fun h => h5 (h.trans hdb)) hbqf
    have hpq : p ≠ q := by
      intro heq
      have hpa : p ∣ a := by rw [hape]; exact dvd_pow_self p he.ne'
      have hpb : p ∣ b := by rw [hbqf,heq]; exact dvd_pow_self q hf.ne'
      exact FibonacciFactors.no_common_prime hp hab hpa hpb
    subst a
    subst b
    subst m
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    exact H2TwoPrimes.earlier_two_prime_powers p q k l hp hq hp7 hq7 hpq hd
  · exact triple_earlier hm hmb h3 h5 hthree hd

lemma four_odd_earlier {m : ℕ} (hm : Odd m) (hmb : 253 < m)
    (h3 : ¬ 3 ∣ m) (h25 : ¬ 25 ∣ 4*m) (h28 : 4*m ≠ 28)
    (hd : 4*m ∣ Nat.fib (4*m-6)+13) : Earlier (4*m) := by
  by_cases h5 : 5 ∣ m
  · obtain ⟨s,rfl⟩ := h5
    have heq : 4*(5*s)=20*s := by ring
    have hs : Odd s := Nat.Odd.of_mul_right hm
    have hs3 : ¬ 3 ∣ s := fun h => h3 (dvd_mul_of_dvd_right h 5)
    have hs5 : ¬ 5 ∣ s := by
      intro h
      obtain ⟨t,ht⟩ := h
      apply h25
      exact ⟨4*t,by rw [ht]; ring⟩
    have hds : 20*s ∣ Nat.fib (20*s-6)+13 := by simpa only [heq] using hd
    rw [heq]
    rcases PisanoBoundsSeven.global_alternative7 s hs hs3 hs5 (by omega)
      with ⟨p,e,hp,he,hsp⟩ | ⟨P,hP,hpos,hEven,hStrong⟩
    · have hp7 := H2PrimeFactors.prime_ge_seven_of_pow hp he hs hs3 hs5 hsp
      subst s
      exact EvenPrimePower.twenty_primepower_earlier p e hp
        (by omega) (by omega) he (by omega) hds
    · exact earlier_twenty_from_strong hs hs5 (by omega) hpos hEven hP hStrong hds
  · rcases PisanoBoundsSeven.global_alternative7 m hm h3 h5 (by omega)
      with ⟨p,e,hp,he,hmp⟩ | ⟨P,hP,hpos,hEven,hStrong⟩
    · have hp7 := H2PrimeFactors.prime_ge_seven_of_pow hp he hm h3 h5 hmp
      subst m
      exact False.elim (h28 (EvenPrimePower.four_primepower_eq28 p e hp
        (by omega) (by omega) he (by omega) hd))
    · exact earlier_four_from_strong hm (by omega) hpos hEven hP hStrong hd

theorem even_target : ∀ n : ℕ, 13 < n → Even n → n ≠ 28 →
    (∃ b : ZMod n, b^2 = 849) → n ∣ Nat.fib (n-6)+13 → Earlier n := by
  intro n hn he h28 _hs hd
  by_cases hsmall : n ≤ 1014
  · exact h2_small hn hsmall he h28 hd
  have h3 := hit_not_dvd_three hn he hd
  have h8 := hit_not_dvd_eight hn hd
  have h25 := hit_not_dvd_twentyfive hn he hd
  obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
  have hm3 : ¬ 3 ∣ m := fun h => h3 (dvd_mul_of_dvd_right h 2)
  rcases Nat.even_or_odd m with hme | hmo
  · obtain ⟨s,rfl⟩ := even_iff_two_dvd.mp hme
    have heq : 2*(2*s)=4*s := by ring
    have hs : Odd s := by
      rcases Nat.even_or_odd s with hse | hso
      · obtain ⟨t,ht⟩ := even_iff_two_dvd.mp hse
        exact False.elim (h8 ⟨t,by rw [ht]; ring⟩)
      · exact hso
    rw [heq]
    apply four_odd_earlier hs (by omega)
    · exact fun h => hm3 (dvd_mul_of_dvd_right h 2)
    · simpa only [heq] using h25
    · simpa only [heq] using h28
    · simpa only [heq] using hd
  · have hnmod : (2*m)%4=2 := by
      obtain ⟨t,ht⟩ := hmo
      omega
    have hn5 := hit_not_dvd_five_of_two_mod_four hn hnmod hd
    exact twice_odd_earlier hmo (by omega) hm3
      (fun h => hn5 (dvd_mul_of_dvd_right h 2)) hd

end FibonacciEven

theorem OMA.solution : OMA.R_oeis_a214794_R1.H2 := FibonacciEven.even_target
