import OMAStatements.S_oeis_a389302

namespace Proof_S_oeis_a389302

open OMA.S_oeis_a389302

private theorem ds_divMod (x : ℕ) : ds x = x % 10 + ds (x / 10) := by
  by_cases h : x = 0
  · subst x
    simp [ds]
  · simp only [ds, Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) h,
      List.sum_cons]

private theorem ds_pos {x : ℕ} (hx : 0 < x) : 0 < ds x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [ds_divMod]
    have h := Nat.mod_add_div x 10
    by_cases hq : x / 10 = 0
    · omega
    · have hp := ih (x / 10) (Nat.div_lt_self hx (by decide)) (by omega)
      omega

private theorem ds_shift (x e : ℕ) : ds (x * 10 ^ e) = ds x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [mul_comm, ds, Nat.digits_base_pow_mul (by decide : 1 < (10 : ℕ)) (by omega)]
    simp [ds]

private theorem ds_digit (y d : ℕ) (hd : d < 10) :
    ds (10 * y + d) = d + ds y := by
  rw [ds_divMod]
  have hm : (10 * y + d) % 10 = d := by omega
  have hq : (10 * y + d) / 10 = y := by omega
  rw [hm, hq]

private theorem carry_step (y d c : ℕ) (hd : d < 10) (hc : c < 10) :
    ds (9 * (10 * y + d) + c) =
      if c < d then (10 + c - d) + ds (9 * y + (d - 1))
      else (c - d) + ds (9 * y + d) := by
  split_ifs with h
  · have he : 9 * (10 * y + d) + c =
        10 * (9 * y + (d - 1)) + (10 + c - d) := by omega
    rw [he, ds_digit _ _ (by omega)]
  · have he : 9 * (10 * y + d) + c = 10 * (9 * y + d) + (c - d) := by omega
    rw [he, ds_digit _ _ (by omega)]

private theorem carry_lower (x c : ℕ) (hc : c < 10) : c ≤ ds (9 * x + c) := by
  induction x using Nat.strong_induction_on generalizing c with
  | h x ih =>
    by_cases hx : x = 0
    · have hh := ds_digit 0 c hc
      simp only [Nat.mul_zero, Nat.zero_add] at hh
      rw [hx, mul_zero, zero_add, hh]
      exact Nat.le_add_right _ _
    · have hy : x / 10 < x := Nat.div_lt_self (by omega) (by decide)
      have hd : x % 10 < 10 := Nat.mod_lt _ (by decide)
      have hh : 9 * x + c = 9 * (10 * (x / 10) + x % 10) + c := by omega
      rw [hh, carry_step _ _ _ hd hc]
      split_ifs
      · have := ih (x / 10) hy (x % 10 - 1) (by omega)
        omega
      · have := ih (x / 10) hy (x % 10) hd
        omega

/-- Read the nonzero digits from least significant to most significant. -/
private def descending : ℕ → ℕ → ℕ → List ℕ
  | 0, s, _ => if s = 0 then [0] else []
  | f + 1, s, c =>
      if s = 0 then [0]
      else (List.range c).flatMap fun j =>
        (descending f (s - (j + 1)) (j + 1)).map fun y => 10 * y + (j + 1)

private theorem carry_equal_mem (f x c : ℕ) (hc : c < 10) (hf : ds x ≤ f)
    (he : ds (9 * x + c) = c) : x ∈ descending f (ds x) c := by
  induction f generalizing x c with
  | zero =>
    have hx : x = 0 := by
      by_contra h
      have := ds_pos (x := x) (by omega)
      omega
    simp [hx, descending, ds]
  | succ f ih =>
    by_cases hx : x = 0
    · simp [hx, descending, ds]
    · let d := x % 10
      let y := x / 10
      have hd : d < 10 := Nat.mod_lt _ (by decide)
      have hx' : x = 10 * y + d := by
        dsimp [y, d]
        omega
      have hs : ds x = d + ds y := by rw [hx', ds_digit _ _ hd]
      rw [hx', carry_step _ _ _ hd hc] at he
      have hdc : d ≤ c := by
        by_contra h
        have hl := carry_lower y (d - 1) (by omega)
        rw [if_pos (by omega : c < d)] at he
        omega
      rw [if_neg (by omega : ¬ c < d)] at he
      have hey : ds (9 * y + d) = d := by omega
      have hdp : 0 < d := by
        by_contra h
        have hd0 : d = 0 := by omega
        have hy : 0 < 9 * y := by omega
        have hpos := ds_pos hy
        simp [hd0] at hey
        omega
      have hm := ih y d hd (by omega) hey
      have hp := ds_pos (x := x) (by omega)
      rw [descending, if_neg hp.ne', List.mem_flatMap]
      refine ⟨d - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨y, ?_, ?_⟩⟩
      · rwa [Nat.sub_add_cancel hdp, show ds x - d = ds y by omega]
      · rw [Nat.sub_add_cancel hdp, ← hx']

private theorem strip_zeroes {x : ℕ} (hx : 0 < x) :
    ∃ u e : ℕ, x = u * 10 ^ e ∧ 0 < u % 10 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x % 10 = 0
    · obtain ⟨u, e, hu, hpos⟩ := ih (x / 10) (Nat.div_lt_self hx (by decide)) (by omega)
      refine ⟨u, e + 1, ?_, hpos⟩
      have hh : x = (x / 10) * 10 := by omega
      nth_rw 1 [hh]
      rw [hu, pow_succ, mul_assoc]
    · exact ⟨x, 0, by simp, by omega⟩

private def singleCarry : List ℕ :=
  (List.range 9).flatMap fun d =>
    (descending 9 (8 - d) d).map fun y => 10 * y + (d + 1)

private theorem singleCarry_mem {x : ℕ} (hd : 0 < x % 10) (hs : ds x = 9)
    (h9 : ds (9 * x) = 9) : x ∈ singleCarry := by
  let d := x % 10
  let y := x / 10
  have hd' : d < 10 := Nat.mod_lt _ (by decide)
  have hx : x = 10 * y + d := by
    dsimp [y, d]
    omega
  have hsum : ds y = 9 - d := by
    rw [hx, ds_digit _ _ hd'] at hs
    omega
  have he : ds (9 * y + (d - 1)) = d - 1 := by
    rw [hx, ← Nat.add_zero (9 * (10 * y + d)), carry_step _ _ 0 hd' (by decide),
      if_pos hd] at h9
    omega
  have hm := carry_equal_mem 9 y (d - 1) (by omega) (by omega) he
  rw [singleCarry, List.mem_flatMap]
  refine ⟨d - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨y, ?_, ?_⟩⟩
  · rwa [show 8 - (d - 1) = ds y by omega]
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ d), ← hx]

private theorem singleCarry_check : singleCarry.all (fun x => x % 729 != 0) = true := by
  decide +kernel

private theorem no_four_nines {x : ℕ} (h : 729 ∣ x) (hs : ds x = 9)
    (h9 : ds (9 * x) = 9) : False := by
  have hx : 0 < x := by
    by_contra h
    have hx : x = 0 := by omega
    simp [hx, ds] at hs
  obtain ⟨u, e, rfl, hu⟩ := strip_zeroes hx
  rw [ds_shift] at hs
  rw [← mul_assoc, ds_shift] at h9
  have hc : Nat.Coprime 729 (10 ^ e) := (by decide : Nat.Coprime 729 10).pow_right e
  have hm := singleCarry_mem hu hs h9
  have hz := List.all_eq_true.mp singleCarry_check u hm
  have hdu : 729 ∣ u := hc.dvd_of_dvd_mul_right h
  have hmod := Nat.mod_eq_zero_of_dvd hdu
  simp [hmod] at hz

private inductive Chain : ℕ → ℕ → Prop
  | zero (x : ℕ) : Chain 0 x
  | step {k q d : ℕ} (hd : 2 ≤ d) (hs : ds (d * q) = d) (tail : Chain k q) :
      Chain (k + 1) (d * q)

private theorem chain_of_steps {f k x : ℕ} (hx : 0 < x) (h : k ≤ steps f x) :
    Chain k x := by
  induction f generalizing k x with
  | zero =>
    have : k = 0 := by simpa [steps] using h
    subst k
    exact Chain.zero x
  | succ f ih =>
    cases k with
    | zero => exact Chain.zero x
    | succ k =>
      rw [steps] at h
      split_ifs at h with hs hd
      · omega
      · have he := Nat.mul_div_cancel' hd
        have hq : 0 < x / ds x := by
          apply Nat.pos_of_ne_zero
          intro hq
          rw [hq, mul_zero] at he
          omega
        have hc : Chain (k + 1) (ds x * (x / ds x)) :=
          Chain.step (by have := ds_pos hx; omega) (by rw [he]) (ih hq (by omega))
        simpa only [he] using hc
      · omega

private theorem steps_of_chain {k x : ℕ} (h : Chain k x) {f : ℕ} (hf : k ≤ f) :
    k ≤ steps f x := by
  induction h generalizing f with
  | zero => exact Nat.zero_le _
  | @step k q d hd hs tail ih =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
    have hp : 0 < d := by omega
    rw [steps, hs, if_neg (by omega : d ≠ 1), if_pos (dvd_mul_right d q),
      Nat.mul_div_cancel_left _ hp]
    have := ih (by omega : k ≤ f)
    omega

/-- Bounds, in hundredths, on the ratio of a number to ten raised to the walk length. -/
private def weight (x : ℕ) : ℕ :=
  match x % 9 with
  | 0 => 1008
  | 1 => 12000
  | 4 | 7 => 4700
  | _ => 1400

private theorem weight_bounds (x : ℕ) : 1008 ≤ weight x ∧ weight x ≤ 12000 := by
  have hx := Nat.mod_lt x (by decide : 0 < (9 : ℕ))
  unfold weight
  interval_cases x % 9 <;> decide

private theorem ds_mod (x : ℕ) : ds x % 9 = x % 9 :=
  (Nat.modEq_digits_sum 9 10 (by decide) x).symm

private theorem mod_shift (x e : ℕ) : (x * 10 ^ e) % 9 = x % 9 := by
  have h := (show (10 : ℕ) ≡ 1 [MOD 9] by decide).pow e
  exact (show x * 10 ^ e ≡ x [MOD 9] by simpa using (Nat.ModEq.refl x).mul h)

private theorem weight_shift (x e : ℕ) : weight (x * 10 ^ e) = weight x := by
  unfold weight
  rw [mod_shift]

private abbrev bounded (k x : ℕ) : Prop := 100 * x ≤ weight x * 10 ^ k

private theorem cancel_scale {k x e : ℕ} (h : bounded (k + e) (x * 10 ^ e)) :
    bounded k x := by
  unfold bounded at *
  rw [weight_shift, pow_add, ← mul_assoc, ← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

private theorem ds_le_of_lt_pow {x n : ℕ} (h : x < 10 ^ n) : ds x ≤ 9 * n := by
  induction n generalizing x with
  | zero =>
    have hx : x = 0 := by simpa using h
    simp [hx, ds]
  | succ n ih =>
    rw [pow_succ] at h
    have hq : x / 10 < 10 ^ n := by omega
    have hsum := ih hq
    rw [ds_divMod]
    omega

private def digitFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, x => x % 10 + digitFuel f (x / 10)

private theorem digitFuel_eq {f x : ℕ} (h : x < 10 ^ f) : digitFuel f x = ds x := by
  induction f generalizing x with
  | zero =>
    have hx : x = 0 := by simpa using h
    simp [hx, ds, digitFuel]
  | succ f ih =>
    rw [pow_succ] at h
    rw [digitFuel, ds_divMod, ih (by omega : x / 10 < 10 ^ f)]

private structure Entry where
  depth : ℕ
  core : ℕ
  scalable : Bool
  deriving DecidableEq

/-- Finite representatives of the bounded walks. A scalable entry also allows
simultaneously appending a zero to the number and increasing the length by one. -/
private def entriesAt : ℕ → List Entry
  | 0 => [
      ⟨0, 1, false⟩, ⟨0, 2, false⟩, ⟨0, 3, false⟩, ⟨0, 4, false⟩,
      ⟨0, 5, false⟩, ⟨0, 6, false⟩, ⟨0, 7, false⟩, ⟨0, 8, false⟩,
      ⟨0, 9, false⟩, ⟨0, 10, false⟩, ⟨0, 11, false⟩, ⟨0, 12, false⟩,
      ⟨0, 13, false⟩, ⟨0, 14, false⟩, ⟨0, 16, false⟩, ⟨0, 19, false⟩,
      ⟨0, 19, true⟩, ⟨0, 22, false⟩, ⟨0, 25, false⟩, ⟨0, 28, false⟩,
      ⟨0, 28, true⟩, ⟨0, 31, false⟩, ⟨0, 34, false⟩, ⟨0, 37, false⟩,
      ⟨0, 37, true⟩, ⟨0, 40, false⟩, ⟨0, 43, false⟩, ⟨0, 46, false⟩,
      ⟨0, 46, true⟩, ⟨0, 55, false⟩, ⟨0, 55, true⟩, ⟨0, 64, false⟩,
      ⟨0, 64, true⟩, ⟨0, 73, false⟩, ⟨0, 73, true⟩, ⟨0, 82, false⟩,
      ⟨0, 82, true⟩, ⟨0, 91, false⟩, ⟨0, 91, true⟩, ⟨0, 100, false⟩,
      ⟨0, 109, false⟩, ⟨0, 109, true⟩, ⟨0, 118, false⟩, ⟨0, 118, true⟩]
  | 1 => [
      ⟨1, 2, false⟩, ⟨1, 3, false⟩, ⟨1, 4, false⟩, ⟨1, 5, false⟩,
      ⟨1, 6, false⟩, ⟨1, 7, false⟩, ⟨1, 8, false⟩, ⟨1, 9, false⟩,
      ⟨1, 12, false⟩, ⟨1, 18, false⟩, ⟨1, 20, false⟩, ⟨1, 21, false⟩,
      ⟨1, 24, false⟩, ⟨1, 27, false⟩, ⟨1, 30, false⟩, ⟨1, 36, false⟩,
      ⟨1, 40, false⟩, ⟨1, 42, false⟩, ⟨1, 45, false⟩, ⟨1, 48, false⟩,
      ⟨1, 50, false⟩, ⟨1, 54, false⟩, ⟨1, 60, false⟩, ⟨1, 63, false⟩,
      ⟨1, 70, false⟩, ⟨1, 72, false⟩, ⟨1, 80, false⟩, ⟨1, 81, false⟩,
      ⟨1, 84, false⟩, ⟨1, 90, false⟩, ⟨1, 102, false⟩, ⟨1, 110, false⟩,
      ⟨1, 110, true⟩, ⟨1, 111, false⟩, ⟨1, 111, true⟩, ⟨1, 112, false⟩,
      ⟨1, 112, true⟩, ⟨1, 114, false⟩, ⟨1, 114, true⟩, ⟨1, 120, false⟩,
      ⟨1, 132, false⟩, ⟨1, 133, false⟩, ⟨1, 133, true⟩, ⟨1, 140, false⟩,
      ⟨1, 140, true⟩, ⟨1, 220, false⟩, ⟨1, 220, true⟩, ⟨1, 247, false⟩,
      ⟨1, 247, true⟩, ⟨1, 322, false⟩, ⟨1, 322, true⟩, ⟨1, 364, false⟩,
      ⟨1, 364, true⟩, ⟨1, 400, false⟩, ⟨1, 448, false⟩, ⟨1, 448, true⟩,
      ⟨1, 874, false⟩, ⟨1, 874, true⟩]
  | 2 => [
      ⟨2, 12, false⟩, ⟨2, 18, false⟩, ⟨2, 21, false⟩, ⟨2, 24, false⟩,
      ⟨2, 27, false⟩, ⟨2, 36, false⟩, ⟨2, 42, false⟩, ⟨2, 45, false⟩,
      ⟨2, 48, false⟩, ⟨2, 54, false⟩, ⟨2, 63, false⟩, ⟨2, 72, false⟩,
      ⟨2, 81, false⟩, ⟨2, 84, false⟩, ⟨2, 108, false⟩, ⟨2, 120, false⟩,
      ⟨2, 162, false⟩, ⟨2, 180, false⟩, ⟨2, 210, false⟩, ⟨2, 216, false⟩,
      ⟨2, 240, false⟩, ⟨2, 243, false⟩, ⟨2, 270, false⟩, ⟨2, 324, false⟩,
      ⟨2, 360, false⟩, ⟨2, 378, false⟩, ⟨2, 405, false⟩, ⟨2, 420, false⟩,
      ⟨2, 432, false⟩, ⟨2, 450, false⟩, ⟨2, 480, false⟩, ⟨2, 486, false⟩,
      ⟨2, 540, false⟩, ⟨2, 630, false⟩, ⟨2, 648, false⟩, ⟨2, 720, false⟩,
      ⟨2, 756, false⟩, ⟨2, 810, false⟩, ⟨2, 840, false⟩, ⟨2, 864, false⟩,
      ⟨2, 972, false⟩, ⟨2, 1008, false⟩, ⟨2, 1008, true⟩, ⟨2, 1200, false⟩,
      ⟨2, 1320, false⟩, ⟨2, 1320, true⟩, ⟨2, 1344, false⟩, ⟨2, 1344, true⟩]
  | 3 => [
      ⟨3, 108, false⟩, ⟨3, 162, false⟩, ⟨3, 216, false⟩, ⟨3, 243, false⟩,
      ⟨3, 324, false⟩, ⟨3, 378, false⟩, ⟨3, 405, false⟩, ⟨3, 432, false⟩,
      ⟨3, 486, false⟩, ⟨3, 648, false⟩, ⟨3, 756, false⟩, ⟨3, 864, false⟩,
      ⟨3, 972, false⟩, ⟨3, 1080, false⟩, ⟨3, 1296, false⟩, ⟨3, 1458, false⟩,
      ⟨3, 1620, false⟩, ⟨3, 1944, false⟩, ⟨3, 2160, false⟩, ⟨3, 2430, false⟩,
      ⟨3, 2916, false⟩, ⟨3, 3240, false⟩, ⟨3, 3402, false⟩, ⟨3, 3780, false⟩,
      ⟨3, 4050, false⟩, ⟨3, 4320, false⟩, ⟨3, 4374, false⟩, ⟨3, 4860, false⟩,
      ⟨3, 5832, false⟩, ⟨3, 6480, false⟩, ⟨3, 6804, false⟩, ⟨3, 7290, false⟩,
      ⟨3, 7560, false⟩, ⟨3, 8640, false⟩, ⟨3, 8748, false⟩, ⟨3, 9720, false⟩]
  | 4 => [
      ⟨4, 1944, false⟩, ⟨4, 2916, false⟩, ⟨4, 3402, false⟩, ⟨4, 4374, false⟩,
      ⟨4, 5832, false⟩, ⟨4, 6804, false⟩, ⟨4, 7290, false⟩, ⟨4, 8748, false⟩,
      ⟨4, 11664, false⟩, ⟨4, 13122, false⟩, ⟨4, 13608, false⟩, ⟨4, 15552, false⟩,
      ⟨4, 17496, false⟩, ⟨4, 19440, false⟩, ⟨4, 23328, false⟩, ⟨4, 26244, false⟩,
      ⟨4, 29160, false⟩, ⟨4, 34020, false⟩, ⟨4, 34992, false⟩, ⟨4, 39366, false⟩,
      ⟨4, 43740, false⟩, ⟨4, 52488, false⟩, ⟨4, 58320, false⟩, ⟨4, 61236, false⟩,
      ⟨4, 68040, false⟩, ⟨4, 69984, false⟩, ⟨4, 72900, false⟩, ⟨4, 78732, false⟩,
      ⟨4, 87480, false⟩, ⟨4, 91854, false⟩]
  | 5 => [
      ⟨5, 52488, false⟩, ⟨5, 61236, false⟩, ⟨5, 69984, false⟩, ⟨5, 78732, false⟩,
      ⟨5, 91854, false⟩, ⟨5, 118098, false⟩, ⟨5, 122472, false⟩, ⟨5, 157464, false⟩,
      ⟨5, 183708, false⟩, ⟨5, 196830, false⟩, ⟨5, 236196, false⟩, ⟨5, 314928, false⟩,
      ⟨5, 354294, false⟩, ⟨5, 367416, false⟩, ⟨5, 419904, false⟩, ⟨5, 472392, false⟩,
      ⟨5, 524880, false⟩, ⟨5, 559872, false⟩, ⟨5, 612360, false⟩, ⟨5, 629856, false⟩,
      ⟨5, 699840, false⟩, ⟨5, 787320, false⟩, ⟨5, 839808, false⟩, ⟨5, 918540, false⟩,
      ⟨5, 944784, false⟩]
  | 6 => [
      ⟨6, 1102248, false⟩, ⟨6, 1417176, false⟩, ⟨6, 1653372, false⟩, ⟨6, 2125764, false⟩,
      ⟨6, 2480058, false⟩, ⟨6, 3306744, false⟩, ⟨6, 4251528, false⟩, ⟨6, 4408992, false⟩,
      ⟨6, 4960116, false⟩, ⟨6, 5668704, false⟩, ⟨6, 6613488, false⟩, ⟨6, 7085880, false⟩,
      ⟨6, 8503056, false⟩, ⟨6, 9920232, false⟩]
  | 7 => [
      ⟨7, 44641044, false⟩, ⟨7, 59521392, false⟩, ⟨7, 76527504, false⟩, ⟨7, 95659380, false⟩]
  | _ => []

private def entries : List Entry := (List.range 8).flatMap entriesAt

private def seen (k x : ℕ) (scalable : Bool) : Bool :=
  if k < 8 then decide (⟨k, x, scalable⟩ ∈ entriesAt k) else false

private theorem seen_mem {s : Entry} (h : seen s.depth s.core s.scalable = true) :
    s ∈ entries := by
  unfold seen at h
  split_ifs at h with hk
  · rcases s with ⟨k, x, b⟩
    exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, of_decide_eq_true h⟩

private def nineTest (i x : ℕ) : Bool :=
  (List.range i).all fun j => ds (9 ^ (j + 1) * x) == 9

private def Nines (i x : ℕ) : Prop := ∀ j < i, ds (9 ^ (j + 1) * x) = 9

private theorem nineTest_eq {i x : ℕ} (h : Nines i x) : nineTest i x = true :=
  List.all_eq_true.mpr fun j hj => beq_iff_eq.mpr (h j (List.mem_range.mp hj))

private theorem nines_shift {i x e : ℕ} (h : Nines i (x * 10 ^ e)) : Nines i x := by
  intro j hj
  simpa only [← mul_assoc, ds_shift] using h j hj

private def startCheck (x : ℕ) : Bool :=
  if 0 < x ∧ 100 * x ≤ weight x then seen 0 x false else true

private def tenCheck (s : Entry) : Bool :=
  if ds s.core = 10 then seen s.depth s.core true else true

private def smallCheck (s : Entry) (d : ℕ) : Bool :=
  let x := d * s.core
  let k := s.depth + 1
  if 2 ≤ d ∧ d % 9 ≠ 0 ∧ d ≠ 10 ∧ x % 9 = d % 9 ∧ bounded k x ∧ digitFuel 14 x = d then
    seen k x s.scalable
  else true

private def exitCheck (s : Entry) (i : ℕ) : Bool :=
  let x := 9 ^ i * s.core
  let k := s.depth + i
  if 0 < i ∧ (s.core % 9 ≠ 0 ∨ s.depth = 0) ∧ bounded k x ∧ nineTest i s.core = true then
    seen k x s.scalable
  else true

private def blockCheck (s : Entry) (i j : ℕ) : Bool :=
  let d := 9 * j
  let y := d * s.core
  let x := 9 ^ i * y
  let k := s.depth + (i + 1)
  if 2 ≤ j ∧ bounded k x ∧ digitFuel 14 y = d ∧ nineTest i y = true then
    seen k x s.scalable
  else true

private inductive Covered (k x : ℕ) : Prop
  | intro (s : Entry) (e : ℕ) (hs : s ∈ entries) (he : s.scalable = false → e = 0)
      (hk : k = s.depth + e) (hx : x = s.core * 10 ^ e) : Covered k x

set_option maxHeartbeats 0 in
private theorem start_checked : (List.range 121).all startCheck = true := by
  decide +kernel

private def checkEntry (s : Entry) : Bool :=
  decide (0 < s.core ∧ s.depth ≤ 7) &&
  tenCheck s &&
  (List.range 118).all (smallCheck s) &&
  (List.range 4).all (exitCheck s) &&
  (List.range 4).all (fun i => (List.range 16).all (blockCheck s i))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem entries_checked (k : ℕ) (hk : k < 8) :
    (entriesAt k).all checkEntry = true := by
  interval_cases k <;>
    simp only [entriesAt, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] <;>
    repeat' apply And.intro <;> decide +kernel

private theorem entry_checked {s : Entry} (hs : s ∈ entries) :
    (0 < s.core ∧ s.depth ≤ 7) ∧ tenCheck s = true ∧
    (List.range 118).all (smallCheck s) = true ∧
    (List.range 4).all (exitCheck s) = true ∧
    (List.range 4).all (fun i => (List.range 16).all (blockCheck s i)) = true := by
  obtain ⟨k, hk, hks⟩ := List.mem_flatMap.mp hs
  have hh := List.all_eq_true.mp (entries_checked k (List.mem_range.mp hk)) s hks
  simpa [checkEntry, Bool.and_eq_true, and_assoc] using hh

private theorem bounded_start {x : ℕ} (hx : 0 < x) (hb : bounded 0 x) : Covered 0 x := by
  have hmax := (weight_bounds x).2
  have hb' : 100 * x ≤ weight x := by
    unfold bounded at hb
    simpa using hb
  have h := List.all_eq_true.mp start_checked x (List.mem_range.mpr (by omega))
  rw [startCheck, if_pos ⟨hx, hb'⟩] at h
  exact Covered.intro ⟨0,x,false⟩ 0 (seen_mem h) (fun _ => rfl) rfl (by simp)

private theorem bounded_core {k e i m x : ℕ}
    (h : bounded (k + e + i) (m * (x * 10 ^ e))) : bounded (k + i) (m * x) := by
  rw [show k + e + i = k + i + e by omega, ← mul_assoc] at h
  exact cancel_scale h

private theorem cover_extend {s : Entry} {e i m : ℕ} (he : s.scalable = false → e = 0)
    (h : seen (s.depth + i) (m * s.core) s.scalable = true) :
    Covered (s.depth + e + i) (m * (s.core * 10 ^ e)) := by
  exact Covered.intro ⟨s.depth+i,m*s.core,s.scalable⟩ e (seen_mem h) he
    (by dsimp; omega) (by simp [mul_assoc])

private theorem cover_ten {k q : ℕ} (hc : Covered k q) (hd : ds (10 * q) = 10) :
    Covered (k + 1) (10 * q) := by
  obtain ⟨s, e, hs, _, rfl, rfl⟩ := hc
  have hh := (entry_checked hs).2.1
  have hds : ds s.core = 10 := by
    have hshift : ds (10 * (s.core * 10 ^ e)) = ds (s.core * 10 ^ e) := by
      rw [mul_comm 10]
      exact ds_shift _ 1
    rw [hshift, ds_shift] at hd
    exact hd
  rw [tenCheck, if_pos hds] at hh
  exact Covered.intro ⟨s.depth,s.core,true⟩ (e+1) (seen_mem hh) (by simp)
    (by dsimp; omega) (by simp [pow_succ]; ac_rfl)

private theorem cover_small {k q d : ℕ} (hc : Covered k q) (hd : 2 ≤ d)
    (hm : d % 9 ≠ 0) (ht : d ≠ 10) (hds : ds (d * q) = d)
    (hb : bounded (k + 1) (d * q)) : Covered (k + 1) (d * q) := by
  obtain ⟨s, e, hs, he, rfl, rfl⟩ := hc
  have checks := entry_checked hs
  have hbc := bounded_core hb
  have hdsc : ds (d * s.core) = d := by
    simpa only [← mul_assoc, ds_shift] using hds
  have hp : 10 ^ (s.depth + 1) ≤ 10 ^ 8 :=
    Nat.pow_le_pow_right (by decide) (by have := checks.1.2; omega)
  have hsize := hbc.trans (Nat.mul_le_mul (weight_bounds _).2 hp)
  have hsmall : d * s.core < 10 ^ 14 := by norm_num at hsize ⊢; omega
  have hsum := ds_le_of_lt_pow (x := d * s.core) (n := 11) (by norm_num at hsize ⊢; omega)
  have hr : d < 118 := by rw [hdsc] at hsum; omega
  have hh := List.all_eq_true.mp checks.2.2.1 d (List.mem_range.mpr hr)
  unfold smallCheck at hh
  have hmod : (d * s.core) % 9 = d % 9 := by rw [← ds_mod, hdsc]
  rw [if_pos ⟨hd, hm, ht, hmod, hbc, (digitFuel_eq hsmall).trans hdsc⟩] at hh
  exact cover_extend he hh

private theorem cover_exit {k q i : ℕ} (hc : Covered k q) (hi : i < 4) (hip : 0 < i)
    (hm : q % 9 ≠ 0 ∨ k = 0) (hn : Nines i q)
    (hb : bounded (k + i) (9 ^ i * q)) : Covered (k + i) (9 ^ i * q) := by
  obtain ⟨s, e, hs, he, rfl, rfl⟩ := hc
  have hbc := bounded_core hb
  have hmc : s.core % 9 ≠ 0 ∨ s.depth = 0 := by
    rw [mod_shift] at hm
    exact hm.imp id (by omega)
  have hh := List.all_eq_true.mp (entry_checked hs).2.2.2.1 i (List.mem_range.mpr hi)
  unfold exitCheck at hh
  rw [if_pos ⟨hip, hmc, hbc, nineTest_eq (nines_shift hn)⟩] at hh
  exact cover_extend he hh

private theorem cover_block {k q i j : ℕ} (hc : Covered k q) (hi : i < 4) (hj : 2 ≤ j)
    (hds : ds (9 * j * q) = 9 * j) (hn : Nines i (9 * j * q))
    (hb : bounded (k + (i + 1)) (9 ^ i * (9 * j * q))) :
    Covered (k + (i + 1)) (9 ^ i * (9 * j * q)) := by
  obtain ⟨s, e, hs, he, rfl, rfl⟩ := hc
  have checks := entry_checked hs
  rw [← mul_assoc (9 ^ i)] at hb ⊢
  have hbc := bounded_core hb
  rw [mul_assoc] at hbc
  have hdsc : ds (9 * j * s.core) = 9 * j := by
    simpa only [← mul_assoc, ds_shift] using hds
  have hnc : Nines i (9 * j * s.core) :=
    nines_shift (by simpa only [← mul_assoc] using hn)
  have hp : 10 ^ (s.depth + (i + 1)) ≤ 10 ^ 11 :=
    Nat.pow_le_pow_right (by decide) (by have := checks.1.2; omega)
  have hsize := hbc.trans (Nat.mul_le_mul (weight_bounds _).2 hp)
  have hle : 9 * j * s.core ≤ 9 ^ i * (9 * j * s.core) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hsmall : 9 * j * s.core < 10 ^ 14 := by
    norm_num at hsize ⊢
    omega
  have hsum := ds_le_of_lt_pow hsmall
  have hr : j < 16 := by rw [hdsc] at hsum; omega
  have hh := List.all_eq_true.mp checks.2.2.2.2 i (List.mem_range.mpr hi)
  have hhh := List.all_eq_true.mp hh j (List.mem_range.mpr hr)
  unfold blockCheck at hhh
  rw [if_pos ⟨hj, hbc, (digitFuel_eq hsmall).trans hdsc, nineTest_eq hnc⟩, ← mul_assoc] at hhh
  exact cover_extend he hhh

private theorem bounded_tail {k i m q : ℕ} (hb : bounded (k + i) (m * q))
    (hm : weight (m * q) * 10 ^ i ≤ m * weight q) (hp : 0 < m) :
    bounded k q := by
  refine Nat.le_of_mul_le_mul_left (c := m) ?_ hp
  calc
    m * (100 * q) = 100 * (m * q) := by ac_rfl
    _ ≤ weight (m * q) * 10 ^ (k + i) := hb
    _ = (weight (m * q) * 10 ^ i) * 10 ^ k := by rw [pow_add]; ac_rfl
    _ ≤ (m * weight q) * 10 ^ k := Nat.mul_le_mul_right _ hm
    _ = m * (weight q * 10 ^ k) := by rw [mul_assoc]

private def leastDivisor (r : ℕ) : ℕ := if r = 1 then 10 else r

private theorem small_weight_table :
    ∀ r q : Fin 9, 0 < r.val → r.val * q.val % 9 = r.val →
      weight r.val * 10 ≤ leastDivisor r.val * weight q.val := by
  decide +kernel

private theorem small_weight {d q : ℕ} (hd : 2 ≤ d) (hm : d % 9 ≠ 0)
    (hds : ds (d * q) = d) : weight (d * q) * 10 ^ 1 ≤ d * weight q := by
  have hh : (d * q) % 9 = d % 9 := by rw [← ds_mod, hds]
  have hcong : (d % 9 * (q % 9)) % 9 = d % 9 := by rw [← Nat.mul_mod, hh]
  have hw := small_weight_table ⟨d % 9, Nat.mod_lt _ (by decide)⟩
    ⟨q % 9, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) hcong
  have hle : leastDivisor (d % 9) ≤ d := by
    unfold leastDivisor
    split_ifs <;> omega
  have hwd : weight (d * q) = weight (d % 9) := by
    unfold weight
    rw [hh, Nat.mod_mod]
  have hwq : weight q = weight (q % 9) := by simp [weight]
  rw [hwd, hwq, pow_one]
  exact hw.trans (Nat.mul_le_mul_right _ hle)

private theorem weight_of_mod_zero {x : ℕ} (h : x % 9 = 0) : weight x = 1008 := by
  simp [weight, h]

private theorem nine_mul_mod (q i : ℕ) (hi : 0 < i) : (9 ^ i * q) % 9 = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [pow_succ', mul_assoc]
  simp

private theorem exit_weight_table :
    ∀ i : Fin 4, ∀ r : Fin 9, (0 < i.val → 0 < r.val →
      1008 * 10 ^ i.val ≤ 9 ^ i.val * weight r.val) := by
  decide +kernel

private theorem exit_bound {k q i : ℕ} (hq : 0 < q) (hi : i < 4) (hip : 0 < i)
    (hm : q % 9 ≠ 0 ∨ k = 0) (hb : bounded (k+i) (9^i*q)) : bounded k q := by
  have hw := weight_of_mod_zero (nine_mul_mod q i hip)
  by_cases hz : q % 9 = 0
  · have hk := hm.resolve_left (by simp [hz])
    subst k
    change 100 * (9 ^ i * q) ≤ weight (9 ^ i * q) * 10 ^ (0+i) at hb
    rw [Nat.zero_add, hw] at hb
    have hnum : 1008 * 10 ^ i < 100 * (9 ^ i * 18) := by
      interval_cases i <;> decide
    have hlt : q < 18 := by
      by_contra h
      have hh := Nat.mul_le_mul_left (9 ^ i) (show 18 ≤ q by omega)
      have hhh := Nat.mul_le_mul_left 100 hh
      omega
    have hq9 : q = 9 := by omega
    subst q
    decide
  · apply bounded_tail hb _ (by positivity)
    rw [hw, show weight q = weight (q % 9) by simp [weight]]
    exact exit_weight_table ⟨i, hi⟩ ⟨q % 9, Nat.mod_lt _ (by decide)⟩ hip (by dsimp; omega)

private theorem block_bound {k q i j : ℕ} (hi : i < 4) (hj : 2 ≤ j)
    (hb : bounded (k+(i+1)) (9^i*(9*j*q))) : bounded k q := by
  rw [← mul_assoc (9 ^ i)] at hb
  apply bounded_tail hb _ (by positivity)
  have hz : ((9 ^ i * (9 * j)) * q) % 9 = 0 := by
    have ht : (9 ^ i * (9 * j)) * q = 9 * (9 ^ i * j * q) := by ac_rfl
    rw [ht]
    simp
  rw [weight_of_mod_zero hz]
  calc
    1008 * 10 ^ (i + 1) ≤ 9 ^ i * (18 * 1008) := by interval_cases i <;> decide
    _ ≤ 9 ^ i * ((9 * j) * weight q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (weight_bounds _).1)
    _ = (9 ^ i * (9 * j)) * weight q := by ac_rfl

private def AfterNines (k x : ℕ) : Prop :=
  k = 0 ∨ ∃ l d q : ℕ,
    k = l + 1 ∧ x = d * q ∧ 2 ≤ d ∧ d ≠ 9 ∧ ds x = d ∧ Chain l q

private theorem split_nines {k x : ℕ} (h : Chain k x) :
    ∃ i l y : ℕ, k = l + i ∧ x = 9 ^ i * y ∧
      Nines i y ∧ Chain l y ∧ AfterNines l y := by
  induction h with
  | zero x =>
    exact ⟨0, 0, x, rfl, by simp, fun _ hj => by omega, Chain.zero x, Or.inl rfl⟩
  | @step k q d hd hds tail ih =>
    by_cases he : d = 9
    · subst d
      obtain ⟨i, l, y, hk, hq, hn, ht, ha⟩ := ih
      refine ⟨i+1, l, y, by omega, by rw [pow_succ', mul_assoc, ← hq], ?_, ht, ha⟩
      intro j hj
      by_cases hji : j < i
      · exact hn j hji
      · have : j = i := by omega
        subst j
        rw [pow_succ', mul_assoc, ← hq]
        exact hds
    · refine ⟨0, k+1, d*q, by simp, by simp, fun _ hj => by omega,
        Chain.step hd hds tail, Or.inr ?_⟩
      exact ⟨k, d, q, rfl, rfl, hd, he, hds, tail⟩

private theorem nines_lt_four {i x : ℕ} (hn : Nines i x) : i < 4 := by
  by_contra hi
  apply no_four_nines (x := 9 ^ 3 * x) (dvd_mul_right _ _)
  · exact hn 2 (by omega)
  · rw [← mul_assoc]
    exact hn 3 (by omega)

/-- Every walk below its residue-dependent bound admits a representative in the table.
A run of nines is processed together with the next divisor if that divisor is a
multiple of nine. This keeps the bound valid when passing to the shorter walk. -/
private theorem classify {k x : ℕ} (hx : 0 < x) (h : Chain k x)
    (hb : bounded k x) : Covered k x := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      exact bounded_start hx hb
    obtain ⟨i, l, y, rfl, rfl, hn, hy, ha⟩ := split_nines h
    have hi := nines_lt_four hn
    have hyp : 0 < y := by
      apply Nat.pos_of_ne_zero
      intro he
      simp [he] at hx
    by_cases hexit : 0 < i ∧ (y % 9 ≠ 0 ∨ l = 0)
    · exact cover_exit (ih l (by omega) hyp hy (exit_bound hyp hi hexit.1 hexit.2 hb))
        hi hexit.1 hexit.2 hn hb
    · have hl : l ≠ 0 := by
        intro hzero
        exact hexit ⟨by omega, Or.inr hzero⟩
      obtain ⟨t, d, q, rfl, rfl, hd, hd9, hds, hq⟩ := ha.resolve_left hl
      have hqp : 0 < q := by
        apply Nat.pos_of_ne_zero
        intro he
        simp [he] at hyp
      by_cases hm : d % 9 = 0
      · let j := d / 9
        have he : d = 9 * j := by dsimp [j]; omega
        have hj : 2 ≤ j := by omega
        have hb' : bounded (t + (i + 1)) (9 ^ i * (9 * j * q)) := by
          rw [← he, show t + (i + 1) = t + 1 + i by omega]
          exact hb
        have hs : Covered t q :=
          ih t (by omega) hqp hq (block_bound hi hj hb')
        rw [show t + 1 + i = t + (i + 1) by omega, he]
        apply cover_block hs hi hj _ _ hb'
        · simpa only [← he] using hds
        · simpa only [← he] using hn
      · have hz : i = 0 := by
          by_contra hh
          apply hexit
          refine ⟨by omega, Or.inl ?_⟩
          rwa [← ds_mod, hds]
        subst i
        simp only [Nat.add_zero, pow_zero, one_mul] at hb ⊢
        have ht := bounded_tail hb (small_weight hd hm hds) (by omega)
        have hs := ih t (by omega) hqp hq ht
        by_cases hten : d = 10
        · subst d
          exact cover_ten hs hds
        · exact cover_small hs hd hm hten hds hb

private def position : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 12
  | 3 => 108
  | 4 => 1944
  | 5 => 52488
  | 6 => 1102248
  | 7 => 44641044
  | k => 1008 * 10 ^ (k - 2)

private theorem position_large {k : ℕ} (hk : 8 ≤ k) :
    position k = 1008 * 10 ^ (k - 2) := by
  unfold position
  split <;> first | rfl | omega

private theorem position_upper (k : ℕ) : 100 * position k ≤ 1008 * 10 ^ k := by
  by_cases h : 8 ≤ k
  · rw [position_large h, show 10 ^ k = 10 ^ (k - 2) * 10 ^ 2 by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k)]]
    ring_nf
    exact le_rfl
  · interval_cases k <;> decide

private theorem position_strict : StrictMono position := by
  apply strictMono_nat_of_lt_succ
  intro k
  by_cases h : 8 ≤ k
  · rw [position_large h, position_large (by omega : 8 ≤ k+1),
      show k+1-2 = (k-2)+1 by omega, pow_succ]
    have hp : 0 < 10 ^ (k - 2) := by positivity
    omega
  · interval_cases k <;> decide

private def minimumCheck (s : Entry) : Bool :=
  if s.scalable then decide (1008 * 10 ^ s.depth ≤ 100 * s.core)
  else decide (position s.depth ≤ s.core)

set_option maxHeartbeats 0 in
private theorem minimum_checked : entries.all minimumCheck = true := by
  decide +kernel

private theorem minimum {k x : ℕ} (hx : 0 < x) (h : Chain k x) : position k ≤ x := by
  by_contra hh
  have hw := Nat.mul_le_mul_right (10 ^ k) (weight_bounds x).1
  have hle := position_upper k
  have hb : bounded k x := by omega
  obtain ⟨s, e, hs, he, rfl, rfl⟩ := classify hx h hb
  have hcheck := List.all_eq_true.mp minimum_checked s hs
  cases hsc : s.scalable with
  | false =>
    have hzero := he hsc
    subst e
    simp [minimumCheck, hsc] at hcheck
    simp at hh
    omega
  | true =>
    simp [minimumCheck, hsc] at hcheck
    have hscaled := Nat.mul_le_mul_right (10 ^ e) hcheck
    rw [mul_assoc, ← pow_add, mul_assoc] at hscaled
    exact hh (by omega)

private theorem chain_28 (e : ℕ) : Chain e (28 * 10 ^ e) := by
  induction e with
  | zero => exact Chain.zero _
  | succ e ih =>
    have he : 28 * 10 ^ (e+1) = 10 * (28 * 10 ^ e) := by rw [pow_succ]; ac_rfl
    rw [he]
    apply Chain.step (by decide) _ ih
    rw [← he, ds_shift]
    decide

private theorem position_chain (k : ℕ) : Chain k (position k) := by
  by_cases hk : 8 ≤ k
  · let e := k - 2
    have he : k = e + 2 := by dsimp [e]; omega
    have h4 : Chain (e+1) (4 * (28 * 10 ^ e)) := by
      apply Chain.step (by decide) _ (chain_28 e)
      rw [← mul_assoc, ds_shift]
      decide
    have h9 : Chain (e+1+1) (9 * (4 * (28 * 10 ^ e))) := by
      apply Chain.step (by decide) _ h4
      rw [← mul_assoc 4, ← mul_assoc, ds_shift]
      decide
    rw [position_large hk]
    change Chain k (1008 * 10 ^ e)
    rw [he]
    simpa only [← mul_assoc, show (9 : ℕ) * 4 * 28 = 1008 by decide] using h9
  · apply chain_of_steps (f := k)
    · interval_cases k <;> decide +kernel
    · interval_cases k <;> decide +kernel

private theorem position_steps (k : ℕ) : H (position k) = k := by
  have hp : 0 < position k := by
    cases k with
    | zero => decide
    | succ k =>
      have := position_strict (Nat.zero_lt_succ k)
      change 1 < position (k+1) at this
      omega
  have hle : k ≤ position k := by
    clear hp
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hs := position_strict (Nat.lt_succ_self k)
      change position k < position (k + 1) at hs
      omega
  have hlow : k ≤ H (position k) := steps_of_chain (position_chain k) hle
  apply le_antisymm _ hlow
  by_contra hh
  have hge : k + 1 ≤ H (position k) := by omega
  have hmin : position (k+1) ≤ position k :=
    minimum hp (chain_of_steps (f := position k) hp hge)
  exact (Nat.not_le_of_lt (position_strict (show k < k+1 by omega))) hmin

private theorem position_record {k : ℕ} (hk : 0 < k) : isRecord (position k) := by
  refine ⟨?_, ?_⟩
  · have hh := position_strict hk
    change 1 < position k at hh
    omega
  · intro m hm hlt
    rw [position_steps]
    by_contra hh
    have h := minimum (x := m) (by omega)
      (chain_of_steps (f := m) (by omega) (by change k ≤ H m; omega))
    omega

private theorem record_is_position {x : ℕ} (h : isRecord x) :
    ∃ k : ℕ, 0 < k ∧ x = position k := by
  have hx : 0 < x := by have := h.1; omega
  have h1 := h.2 1 (by decide) (by have := h.1; omega)
  have hk : 0 < H x := by
    have hzero : H 1 = 0 := by decide
    rwa [hzero] at h1
  refine ⟨H x, hk, ?_⟩
  have hm := minimum hx (chain_of_steps (f := x) hx (le_refl (H x)))
  by_contra hne
  have hlt := h.2 (position (H x)) ((position_record hk).1.trans' (by decide))
    (by omega)
  rw [position_steps] at hlt
  omega

private theorem nth_position (n : ℕ) : Nat.nth isRecord n = position (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Nat.nth_eq_sInf]
    apply IsLeast.csInf_eq
    refine ⟨⟨position_record (by omega), ?_⟩, ?_⟩
    · intro j hj
      rw [ih j hj]
      exact position_strict (by omega)
    · intro x hx
      obtain ⟨hr, hprev⟩ := hx
      obtain ⟨k, hk, rfl⟩ := record_is_position hr
      apply position_strict.monotone
      by_contra hh
      have hn : k - 1 < n := by omega
      have hf := hprev (k-1) hn
      rw [ih (k-1) hn, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hf
      exact (lt_irrefl _) hf

theorem formula (n : ℕ) (hn : 7 < n) : a n = 1008 * 10 ^ (n - 2) := by
  unfold a
  rw [nth_position, Nat.sub_add_cancel (by omega : 1 ≤ n), position_large (by omega)]

end Proof_S_oeis_a389302

theorem OMA.solution : type_of% @OMA.S_oeis_a389302.main := by
  exact Proof_S_oeis_a389302.formula
