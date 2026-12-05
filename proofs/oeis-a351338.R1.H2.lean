import OMAReductions.R_oeis_a351338_R1
import Mathlib

/-!
For integers congruent to `2` modulo `18`, we use Dem'yanenko's quadratic and linear
identities and Watkins's Pell construction modulo `83`. Taking large Pell solutions
allows all four bases of the difference of two sums to have the same sign.

The Pell orbit argument also appears in the proof of the class `38` modulo `108` in
`proofs/wp-can-every-integer-be-written-as-a-sum-of-four-perfect-cubes.R1.H1.lean`.
-/

namespace OMA

private def CubeDifference (n : ℤ) : Prop :=
  ∃ m x y z : ℕ, z ≤ m ∧ n = (x : ℤ) ^ 3 + (y : ℤ) ^ 3 - ((z : ℤ) ^ 3 + (m : ℤ) ^ 3)

private theorem cubeDifference_of_nonneg {n x y z w : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h : n = x ^ 3 + y ^ 3 - (z ^ 3 + w ^ 3)) : CubeDifference n := by
  rcases le_total z.toNat w.toNat with hzw | hwz
  · refine ⟨w.toNat, x.toNat, y.toNat, z.toNat, hzw, ?_⟩
    simpa only [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz,
      Int.toNat_of_nonneg hw] using h
  · refine ⟨z.toNat, x.toNat, y.toNat, w.toNat, hwz, ?_⟩
    simpa only [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz,
      Int.toNat_of_nonneg hw, add_comm (w ^ 3) (z ^ 3)] using h

private theorem cubeDifference_of_nonpos {n x y z w : ℤ}
    (hx : x ≤ 0) (hy : y ≤ 0) (hz : z ≤ 0) (hw : w ≤ 0)
    (h : n = x ^ 3 + y ^ 3 - (z ^ 3 + w ^ 3)) : CubeDifference n :=
  cubeDifference_of_nonneg (neg_nonneg.mpr hz) (neg_nonneg.mpr hw)
    (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) (by rw [h]; ring)

private theorem cubeDifference_neg {n : ℤ} (h : CubeDifference n) : CubeDifference (-n) := by
  obtain ⟨m, x, y, z, _, h⟩ := h
  exact cubeDifference_of_nonneg (Int.natCast_nonneg z) (Int.natCast_nonneg m)
    (Int.natCast_nonneg x) (Int.natCast_nonneg y) (by rw [h]; ring)

set_option maxHeartbeats 1000000 in
private theorem cubeDifference_of_dvd (n : ℤ) (hn : n % 18 = 2) (hdvd : (83 : ℤ) ∣ n) :
    CubeDifference n := by
  have hcases : n % 54 = 2 ∨ n % 54 = 20 ∨ n % 108 = 38 ∨
      n % 216 = 92 ∨ n % 216 = 200 := by
    clear hdvd
    rcases (show n % 54 = 2 ∨ n % 54 = 20 ∨ n % 54 = 38 by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right
      right
      rcases (show n % 108 = 38 ∨ n % 108 = 92 by clear hn; omega) with h' | h'
      · exact Or.inl h'
      · right
        clear hn h
        omega
  rcases hcases with h | h | h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t : ℤ, n = 54 * t + 2 := ⟨n / 54, by omega⟩
    apply cubeDifference_of_nonneg
      (x := 29484 * t ^ 2 + 2211 * t + 43) (y := 9828 * t ^ 2 + 485 * t + 4)
      (z := 29484 * t ^ 2 + 2157 * t + 41) (w := 9828 * t ^ 2 + 971 * t + 22)
    case h => ring
    all_goals nlinarith only [Int.le_self_sq t, Int.le_self_sq (-t), sq_nonneg t]
  · obtain ⟨t, rfl⟩ : ∃ t : ℤ, n = 54 * t + 20 := ⟨n / 54, by omega⟩
    have hmod : (15 : ℤ) ≡ t [ZMOD 83] := by
      obtain ⟨q, hq⟩ := hdvd
      exact Int.modEq_iff_add_fac.mpr ⟨20 * q - 13 * t - 5, by linarith only [hq]⟩
    have hsign : t ≤ -2 ∨ 7 ≤ t := by
      have : t % 83 = 15 := hmod.symm.eq
      omega
    have hid : 54 * t + 20 = (3 * t - 11) ^ 3 + (t + 2) ^ 3 -
        ((3 * t - 10) ^ 3 + (t - 7) ^ 3) := by ring
    rcases hsign with ht | ht
    · exact cubeDifference_of_nonpos (by omega) (by omega) (by omega) (by omega) hid
    · exact cubeDifference_of_nonneg (by omega) (by omega) (by omega) (by omega) hid
  · obtain ⟨q, rfl⟩ := hdvd
    obtain ⟨j, hj⟩ : ∃ j : ℤ, 83 * q = 108 * j + 38 := ⟨83 * q / 108, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℤ, q = 108 * t + 46 :=
      ⟨95 * j + 33 - 73 * q, by linarith only [hj]⟩
    apply cubeDifference_of_nonneg
      (x := 29484 * t ^ 2 + 25143 * t + 5371) (y := 9828 * t ^ 2 + 8129 * t + 1682)
      (z := 29484 * t ^ 2 + 25089 * t + 5348) (w := 9828 * t ^ 2 + 8615 * t + 1889)
    case h => ring
    all_goals nlinarith only [Int.le_self_sq t, Int.le_self_sq (-t), sq_nonneg t]
  · obtain ⟨t, rfl⟩ : ∃ t : ℤ, n = 216 * t + 92 := ⟨n / 216, by omega⟩
    have hmod : (38 : ℤ) ≡ t [ZMOD 83] := by
      obtain ⟨q, hq⟩ := hdvd
      exact Int.modEq_iff_add_fac.mpr ⟨5 * q - 13 * t - 6, by linarith only [hq]⟩
    have hsign : t ≤ 35 ∨ 71 ≤ t ∨ t = 38 := by
      have : t % 83 = 38 := hmod.symm.eq
      omega
    have hid : 216 * t + 92 = (3 * t - 164) ^ 3 + (t - 35) ^ 3 -
        ((3 * t - 160) ^ 3 + (t - 71) ^ 3) := by ring
    rcases hsign with ht | ht | rfl
    · exact cubeDifference_of_nonpos (by omega) (by omega) (by omega) (by omega) hid
    · exact cubeDifference_of_nonneg (by omega) (by omega) (by omega) (by omega) hid
    · exact ⟨9, 13, 19, 3, by norm_num, by norm_num⟩
  · obtain ⟨t, rfl⟩ : ∃ t : ℤ, n = 216 * t - 16 := ⟨n / 216 + 1, by omega⟩
    apply cubeDifference_of_nonneg
      (x := 14742 * t ^ 2 - 2157 * t + 82) (y := 4914 * t ^ 2 - 971 * t + 44)
      (z := 14742 * t ^ 2 - 2211 * t + 86) (w := 4914 * t ^ 2 - 485 * t + 8)
    case h => ring
    all_goals nlinarith only [Int.le_self_sq t, Int.le_self_sq (-t), sq_nonneg t]

/-- The constant term in Watkins's linear four-cube identity with conjugate Pell coordinates. -/
private def pellConstant (a b : ℤ) : ℤ :=
  (25 * a + 2937 * b) ^ 3 + (-19 * a - 2746 * b) ^ 3 +
    (-9 * a + 602 * b) ^ 3 + (27 * a + 928 * b) ^ 3

private theorem pellConstant_expand (a b : ℤ) :
    pellConstant a b =
      27720 * a ^ 3 + 4708779 * a ^ 2 * b + 277109259 * a * b ^ 2 + 5645559977 * b ^ 3 := by
  unfold pellConstant
  ring

private theorem pellConstant_sign (a b s : ℤ) (hs : s = 1 ∨ s = -1) :
    pellConstant (s * a) (s * b) = s * pellConstant a b := by
  rcases hs with rfl | rfl <;> unfold pellConstant <;> ring

private theorem cube_mod18_of_mod6 {a b : ℤ} (h : a ≡ b [ZMOD 6]) :
    a ^ 3 ≡ b ^ 3 [ZMOD 18] := by
  obtain ⟨t, rfl⟩ := Int.modEq_iff_add_fac.mp h.symm
  exact Int.modEq_iff_dvd.mpr ⟨-(b ^ 2 * t + 6 * b * t ^ 2 + 12 * t ^ 3), by ring⟩

private theorem pellConstant_mod18 {a b : ℤ} (ha : a ≡ 1 [ZMOD 6]) (hb : b ≡ 4 [ZMOD 6]) :
    pellConstant a b ≡ 2 [ZMOD 18] := by
  have h1 := cube_mod18_of_mod6 ((ha.mul_left 25).add (hb.mul_left 2937))
  have h2 := cube_mod18_of_mod6 ((ha.mul_left (-19)).sub (hb.mul_left 2746))
  have h3 := cube_mod18_of_mod6 ((ha.mul_left (-9)).add (hb.mul_left 602))
  have h4 := cube_mod18_of_mod6 ((ha.mul_left 27).add (hb.mul_left 928))
  exact (((h1.add h2).add h3).add h4).trans (by decide)

private theorem pellConstant_cast83 (a b : ℤ) :
    (pellConstant a b : ZMod 83) = -2 * ((a : ZMod 83) + 10 * b) ^ 3 := by
  rw [pellConstant_expand]
  push_cast
  rw [show (27720 : ZMod 83) = -2 by decide, show (4708779 : ZMod 83) = -60 by decide,
    show (277109259 : ZMod 83) = -600 by decide, show (5645559977 : ZMod 83) = -2000 by decide]
  ring

/-- Start with `(3041 + 52√3420)²` and multiply by `(3041 + 52√3420)³` at each step.
The sign alternates so that the signed coordinates are constant modulo `6`.
Their linear form `a + 10b` is multiplied by `14` modulo `83`. -/
private theorem pell_solutions (j : ℕ) :
    ∃ a b s : ℤ, (j : ℤ) + 1 ≤ a ∧ 0 ≤ b ∧ b ≤ a ∧ a ^ 2 - 3420 * b ^ 2 = 1 ∧
      (s = 1 ∨ s = -1) ∧ (s * a ≡ 1 [ZMOD 6]) ∧ (s * b ≡ 4 [ZMOD 6]) ∧
      ((s * (a + 10 * b) : ℤ) : ZMod 83) = 64 * 14 ^ j := by
  induction j with
  | zero =>
    exact ⟨18495361, 316264, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      Or.inl rfl, by decide, by decide, by decide⟩
  | succ j ih =>
    obtain ⟨a, b, s, ha, hb, hba, hnorm, hs, hma, hmb, hmod⟩ := ih
    let a' : ℤ := 112488782561 * a + 6578430178320 * b
    let b' : ℤ := 1923517596 * a + 112488782561 * b
    have ha0 : 0 ≤ a := by omega
    refine ⟨a', b', -s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [a']
      omega
    · dsimp [b']
      omega
    · dsimp [a', b']
      omega
    · dsimp [a', b']
      linear_combination hnorm
    · rcases hs with rfl | rfl <;> norm_num
    · rw [show -s * a' = -112488782561 * (s * a) - 6578430178320 * (s * b) by dsimp [a']; ring]
      exact ((hma.mul_left (-112488782561)).sub (hmb.mul_left 6578430178320)).trans (by decide)
    · rw [show -s * b' = -1923517596 * (s * a) - 112488782561 * (s * b) by dsimp [b']; ring]
      exact ((hma.mul_left (-1923517596)).sub (hmb.mul_left 112488782561)).trans (by decide)
    · rw [show -s * (a' + 10 * b') = -131723958521 * (s * (a + 10 * b)) -
          6386078418720 * (s * b) by dsimp [a', b']; ring]
      rw [Int.cast_sub, Int.cast_mul, hmod, Int.cast_mul]
      rw [show ((-131723958521 : ℤ) : ZMod 83) = 14 by decide,
        show ((6386078418720 : ℤ) : ZMod 83) = 0 by decide, pow_succ]
      ring

/-- The cubic constant dominates the linear offsets when `a` is large. -/
private theorem pell_cubeDifference {n a b : ℤ} (ha : 3 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hna : n ≤ a) (hnorm : a ^ 2 - 3420 * b ^ 2 = 1)
    (hmod : pellConstant a b ≡ n [ZMOD 1494]) : CubeDifference n := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hmod
  have ha0 : 0 ≤ a := by omega
  have hP : 27720 * a ^ 3 ≤ pellConstant a b := by
    rw [pellConstant_expand]
    have h1 : 0 ≤ a ^ 2 * b := by positivity
    have h2 : 0 ≤ a * b ^ 2 := by positivity
    have h3 : 0 ≤ b ^ 3 := by positivity
    linarith only [h1, h2, h3]
  have hsq : 9 ≤ a ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ a - 3 by omega) (show 0 ≤ a + 3 by omega)]
  have hcube : 9 * a ≤ a ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hsq ha0]
  have hk_bound : k ≤ -100 * a := by
    linarith only [hk, hP, hcube, hna, ha0]
  apply cubeDifference_of_nonpos
    (x := 27 * k - 19 * a - 2746 * b) (y := 10 * k + 27 * a + 928 * b)
    (z := 24 * k - 25 * a - 2937 * b) (w := 19 * k + 9 * a - 602 * b)
  · omega
  · omega
  · omega
  · omega
  · rw [hk]
    unfold pellConstant
    linear_combination (-1494 * k) * hnorm

/-- The first `82` powers of `5`, multiplied by `23`, give all nonzero residues modulo `83`. -/
private theorem residue83_range :
    ∀ r : Fin 83, r = 0 ∨ ∃ j : Fin 82, (23 * 5 ^ j.val) % 83 = r.val := by
  decide +kernel

private theorem residue83_unbounded (r : ZMod 83) (hr : r ≠ 0) (lower : ℕ) :
    ∃ j : ℕ, lower ≤ j ∧ (23 : ZMod 83) * 5 ^ j = r := by
  let t : Fin 83 := ⟨r.val, ZMod.val_lt r⟩
  have ht : t ≠ 0 := fun h => hr ((ZMod.val_eq_zero r).mp (congrArg Fin.val h))
  obtain ⟨j, hj⟩ := (residue83_range t).resolve_left ht
  have hjz : ((23 * 5 ^ j.val : ℕ) : ZMod 83) = (r.val : ZMod 83) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [Nat.mod_eq_of_lt (ZMod.val_lt r)]; exact hj)
  have hj' : (23 : ZMod 83) * 5 ^ j.val = r := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hjz
  have hperiod : (5 : ZMod 83) ^ 82 = 1 := by
    have h : (5 ^ 82 : ℕ) % 83 = 1 % 83 := by decide +kernel
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ 83).mpr h
    exact_mod_cast h'
  refine ⟨j.val + 82 * lower, by omega, ?_⟩
  rw [pow_add, pow_mul, hperiod, one_pow, mul_one, hj']

private theorem cubeDifference_of_not_dvd (n : ℤ) (hn : n % 18 = 2) (hdvd : ¬ (83 : ℤ) ∣ n) :
    CubeDifference n := by
  have hn83 : (n : ZMod 83) ≠ 0 := fun h => hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n 83).mp h)
  obtain ⟨j, hjlo, hj⟩ := residue83_unbounded (n : ZMod 83) hn83 (n.natAbs + 3)
  obtain ⟨a, b, s, ha, hb, hba, hnorm, hs, hma, hmb, hlin⟩ := pell_solutions j
  have h18 : pellConstant (s * a) (s * b) ≡ n [ZMOD 18] :=
    (pellConstant_mod18 hma hmb).trans (show (2 : ℤ) ≡ n [ZMOD 18] from hn.symm)
  have h83 : (pellConstant (s * a) (s * b) : ZMod 83) = (n : ZMod 83) := by
    rw [pellConstant_cast83]
    have hlin' : (↑(s * a) : ZMod 83) + 10 * (↑(s * b) : ZMod 83) = 64 * 14 ^ j := by
      push_cast at hlin ⊢
      linear_combination hlin
    rw [hlin', mul_pow, ← pow_mul, Nat.mul_comm j 3, pow_mul, ← mul_assoc,
      show (14 : ZMod 83) ^ 3 = 5 by decide, show -2 * (64 : ZMod 83) ^ 3 = 23 by decide]
    exact hj
  have h83' := (ZMod.intCast_eq_intCast_iff _ _ 83).mp h83
  have hcop : IsCoprime (18 : ℤ) 83 := ⟨-23, 5, by norm_num⟩
  have hmod : pellConstant (s * a) (s * b) ≡ n [ZMOD 1494] :=
    Int.modEq_iff_dvd.mpr (hcop.mul_dvd h18.dvd h83'.dvd)
  rw [pellConstant_sign a b s hs] at hmod
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hunsigned : pellConstant a b ≡ s * n [ZMOD 1494] := by
    simpa only [← mul_assoc, hss, one_mul] using hmod.mul_left s
  have habs : s * n ≤ (n.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases hs with rfl | rfl
    · simpa only [one_mul] using le_abs_self n
    · simpa only [neg_one_mul] using neg_le_abs n
  have hrep := pell_cubeDifference (by omega) hb hba (by omega) hnorm hunsigned
  rcases hs with rfl | rfl
  · simpa only [one_mul] using hrep
  · simpa only [neg_one_mul, neg_neg] using cubeDifference_neg hrep

private theorem cubeDifference_of_mod18_eq_two (n : ℤ) (hn : n % 18 = 2) : CubeDifference n := by
  by_cases hdvd : (83 : ℤ) ∣ n
  · exact cubeDifference_of_dvd n hn hdvd
  · exact cubeDifference_of_not_dvd n hn hdvd

end OMA

theorem OMA.solution : OMA.R_oeis_a351338_R1.H2 := by
  intro n hn
  change OMA.CubeDifference (n : ℤ)
  rcases hn with h | h
  · exact OMA.cubeDifference_of_mod18_eq_two n (by omega)
  · have hneg : (- (n : ℤ)) % 18 = 2 := by omega
    simpa only [neg_neg] using OMA.cubeDifference_neg (OMA.cubeDifference_of_mod18_eq_two _ hneg)
