import OMAStatements.S_oeis_a187054
import Mathlib

-- Reduction oeis-a187054.R1 of A187054: Numbers that are not the sum of three powerful numbers (A001694).
-- Credit: @perturbedmuffin
-- Each H becomes a separate step.
-- The residue and square-factor arguments build on @mikkolaaks0's desk notes
-- #450474 and #459590. The finite witnesses are checked as products of a
-- positive square and a positive cube.


namespace OMA.R_oeis_a187054_R1

open OMA.S_oeis_a187054



private theorem powerful_sq_mul_cube (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    IsPowerful (a ^ 2 * b ^ 3) := by
  refine ⟨by positivity, fun p hp h ↦ ?_⟩
  rcases hp.dvd_mul.mp h with h | h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) _) _
  · have hp3 : p ^ 3 ∣ b ^ 3 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) _
    exact dvd_mul_of_dvd_right ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans hp3) _

private theorem powerful_sq {a : ℕ} (ha : 0 < a) : IsPowerful (a ^ 2) := by
  simpa using powerful_sq_mul_cube a 1 ha (by decide)

private theorem powerful_eight_sq {a : ℕ} (ha : 0 < a) : IsPowerful (8 * a ^ 2) := by
  simpa [mul_comm] using powerful_sq_mul_cube a 2 ha (by decide)

private theorem represented_of_positiveSquares {m : ℕ}
    (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ m = a + b + c := by
  obtain ⟨x, y, z, hx, hy, hz, h⟩ := h
  exact ⟨x ^ 2, y ^ 2, z ^ 2, powerful_sq hx, powerful_sq hy, powerful_sq hz, h⟩

private theorem square_mod_four (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  have hr := Nat.mod_lt n (by decide : 0 < 4)
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)]
  interval_cases n % 4 <;> decide

private theorem square_mod_eight (n : ℕ) :
    (n % 4 = 0 ∧ n ^ 2 % 8 = 0) ∨
    (n % 4 = 2 ∧ n ^ 2 % 8 = 4) ∨
    (n % 2 = 1 ∧ n ^ 2 % 8 = 1) := by
  have hr := Nat.mod_lt n (by decide : 0 < 8)
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd n (by decide : 4 ∣ 8),
    ← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8)]
  interval_cases n % 8 <;> decide

private theorem double_of_one_odd {m x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hxo : x % 2 = 1) (hye : y % 2 = 0) (hze : z % 2 = 0)
    (hm : m = x ^ 2 + y ^ 2 + z ^ 2) : (∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ (2 * m) = a + b + c) := by
  let d := ((x : ℤ) - (y : ℤ)).natAbs
  have hxy : (x : ℤ) ≠ (y : ℤ) := by omega
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    simpa [d, sub_eq_zero] using hxy
  have hd_sq : (d : ℤ) ^ 2 = ((x : ℤ) - (y : ℤ)) ^ 2 := by
    rw [show (d : ℤ) = |(x : ℤ) - (y : ℤ)| by simp [d], sq_abs]
  refine ⟨(x + y) ^ 2, d ^ 2, 8 * (z / 2) ^ 2,
    powerful_sq (by omega), powerful_sq hd, powerful_eight_sq (by omega), ?_⟩
  have hz2 : (z : ℤ) = 2 * ((z / 2 : ℕ) : ℤ) := by
    exact_mod_cast (show z = 2 * (z / 2) by omega)
  have hm' : (m : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by exact_mod_cast hm
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [hd_sq]
  rw [hz2] at hm'
  linear_combination 2 * hm'

private theorem half_of_two_odd {m x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hxo : x % 2 = 1) (hyo : y % 2 = 1) (hze : z % 4 = 0)
    (hm : 2 * m = x ^ 2 + y ^ 2 + z ^ 2) : (∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ m = a + b + c) := by
  have hm' : 2 * (m : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by exact_mod_cast hm
  have hz4 : (z : ℤ) = 4 * ((z / 4 : ℕ) : ℤ) := by
    exact_mod_cast (show z = 4 * (z / 4) by omega)
  by_cases hxy : x = y
  · refine ⟨x ^ 2, (z / 2) ^ 2, (z / 2) ^ 2, powerful_sq hx,
      powerful_sq (by omega), powerful_sq (by omega), ?_⟩
    have hz2 : (z : ℤ) = 2 * ((z / 2 : ℕ) : ℤ) := by
      exact_mod_cast (show z = 2 * (z / 2) by omega)
    rw [← hxy, hz2] at hm'
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add, Nat.cast_pow]
    nlinarith only [hm']
  · let d := ((x : ℤ) - (y : ℤ)).natAbs
    have hd_ne : d ≠ 0 := by
      simpa [d, sub_eq_zero] using (show (x : ℤ) ≠ (y : ℤ) by exact_mod_cast hxy)
    have hd_sq : (d : ℤ) ^ 2 = ((x : ℤ) - (y : ℤ)) ^ 2 := by
      rw [show (d : ℤ) = |(x : ℤ) - (y : ℤ)| by simp [d], sq_abs]
    have hd_even : d % 2 = 0 := by
      have habs : (d : ℤ) = |(x : ℤ) - (y : ℤ)| := by simp [d]
      rw [abs_eq_max_neg] at habs
      have hEvenZ : (d : ℤ) % 2 = 0 := by omega
      exact_mod_cast hEvenZ
    have hd2 : (d : ℤ) = 2 * ((d / 2 : ℕ) : ℤ) := by
      exact_mod_cast (show d = 2 * (d / 2) by omega)
    have hsum2 : (x : ℤ) + (y : ℤ) = 2 * (((x + y) / 2 : ℕ) : ℤ) := by
      exact_mod_cast (show x + y = 2 * ((x + y) / 2) by omega)
    refine ⟨((x + y) / 2) ^ 2, (d / 2) ^ 2, 8 * (z / 4) ^ 2, powerful_sq (by omega),
      powerful_sq (by omega), powerful_eight_sq (by omega), ?_⟩
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    rw [hz4] at hm'
    rw [hd2] at hd_sq
    have hsum_sq := congrArg (fun a : ℤ ↦ a ^ 2) hsum2
    nlinarith only [hm', hd_sq, hsum_sq]

private theorem paired_representations {m : ℕ} (hm : m % 4 = 1)
    (h : (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m = x ^ 2 + y ^ 2 + z ^ 2) ∨ (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (2 * m) = x ^ 2 + y ^ 2 + z ^ 2)) :
    (∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ m = a + b + c) ∧ (∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ (2 * m) = a + b + c) := by
  rcases h with h | h
  · refine ⟨represented_of_positiveSquares h, ?_⟩
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := h
    have hsx := square_mod_four x
    have hsy := square_mod_four y
    have hsz := square_mod_four z
    have hcases : (x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 0) ∨
        (y % 2 = 1 ∧ z % 2 = 0 ∧ x % 2 = 0) ∨
        (z % 2 = 1 ∧ x % 2 = 0 ∧ y % 2 = 0) := by omega
    rcases hcases with ⟨hx', hy', hz'⟩ | ⟨hy', hz', hx'⟩ | ⟨hz', hx', hy'⟩
    · exact double_of_one_odd hx hy hz hx' hy' hz' h
    · exact double_of_one_odd hy hz hx hy' hz' hx' (by linarith only [h])
    · exact double_of_one_odd hz hx hy hz' hx' hy' (by linarith only [h])
  · refine ⟨?_, represented_of_positiveSquares h⟩
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := h
    have hmod : (2 * m) % 8 = 2 := by omega
    have hcases : (x % 2 = 1 ∧ y % 2 = 1 ∧ z % 4 = 0) ∨
        (y % 2 = 1 ∧ z % 2 = 1 ∧ x % 4 = 0) ∨
        (z % 2 = 1 ∧ x % 2 = 1 ∧ y % 4 = 0) := by
      rcases square_mod_eight x with h | h | h <;>
        rcases square_mod_eight y with h | h | h <;>
        rcases square_mod_eight z with h | h | h <;> omega
    rcases hcases with ⟨hx', hy', hz'⟩ | ⟨hy', hz', hx'⟩ | ⟨hz', hx', hy'⟩
    · exact half_of_two_odd hx hy hz hx' hy' hz' h
    · exact half_of_two_odd hy hz hx hy' hz' hx' (by linarith only [h])
    · exact half_of_two_odd hz hx hy hz' hx' hy' (by linarith only [h])

private theorem square_residues8 (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases x % 8 <;> decide

private theorem square_residues16 (x : ℕ) :
    x ^ 2 % 16 = 0 ∨ x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 4 ∨
      x ^ 2 % 16 = 9 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 16)
  interval_cases x % 16 <;> decide

private theorem two_squares_ne_three_or_six (x y : ℕ) :
    (x ^ 2 + y ^ 2) % 8 ≠ 3 ∧ (x ^ 2 + y ^ 2) % 8 ≠ 6 := by
  rw [Nat.add_mod (x ^ 2) (y ^ 2) 8]
  rcases square_residues8 x with hx | hx | hx <;>
    rcases square_residues8 y with hy | hy | hy <;> rw [hx, hy] <;> decide

private theorem pos_first {n a b c : ℕ} (hn : n % 8 = 3 ∨ n % 8 = 6)
    (heq : n = a ^ 2 + b ^ 2 + c ^ 2) : 0 < a := by
  by_contra! ha
  have ha0 : a = 0 := by omega
  have he : n = b ^ 2 + c ^ 2 := by simpa [ha0] using heq
  rw [he] at hn
  rcases hn with h | h
  · exact (two_squares_ne_three_or_six b c).1 h
  · exact (two_squares_ne_three_or_six b c).2 h

private theorem three_or_six
    (hform : ∀ n : ℕ, n % 8 = 3 ∨ n % 8 = 6 → ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2)
    {n : ℕ} (hn : n % 8 = 3 ∨ n % 8 = 6) :
    ∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ n = a + b + c := by
  obtain ⟨x, y, z, he⟩ := hform n hn
  have hx := pos_first hn he
  have hy : 0 < y := pos_first hn (by rw [he]; ac_rfl : n = y ^ 2 + x ^ 2 + z ^ 2)
  have hz : 0 < z := pos_first hn (by rw [he]; ac_rfl : n = z ^ 2 + y ^ 2 + x ^ 2)
  exact ⟨x ^ 2, y ^ 2, z ^ 2, powerful_sq hx, powerful_sq hy, powerful_sq hz, he⟩

private theorem permute_mod16 {a b c n : ℕ} (hn : n % 16 = 14)
    (hnabc : n = a ^ 2 + b ^ 2 + c ^ 2) :
    ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 ∧
      x ^ 2 % 16 = 1 ∧ y ^ 2 % 16 = 9 ∧ z ^ 2 % 16 = 4 := by
  have hsum : ((a ^ 2 % 16 + b ^ 2 % 16) + c ^ 2 % 16) % 16 = 14 := by
    have hres (v : ℕ) : v % 16 ≡ v [MOD 16] := by simp [Nat.ModEq]
    have hsumEq := ((hres (a ^ 2)).add (hres (b ^ 2))).add (hres (c ^ 2))
    change (_ % 16 = (a ^ 2 + b ^ 2 + c ^ 2) % 16) at hsumEq
    rw [hsumEq, ← hnabc]
    exact hn
  rcases square_residues16 a with ha | ha | ha | ha <;>
    rcases square_residues16 b with hb | hb | hb | hb <;>
    rcases square_residues16 c with hc | hc | hc | hc <;>
    norm_num [ha, hb, hc] at hsum
  all_goals
    first
    | exact ⟨a, b, c, hnabc, ha, hb, hc⟩
    | exact ⟨a, c, b, by rw [hnabc]; ac_rfl, ha, hc, hb⟩
    | exact ⟨b, a, c, by rw [hnabc]; ac_rfl, hb, ha, hc⟩
    | exact ⟨b, c, a, by rw [hnabc]; ac_rfl, hb, hc, ha⟩
    | exact ⟨c, a, b, by rw [hnabc]; ac_rfl, hc, ha, hb⟩
    | exact ⟨c, b, a, by rw [hnabc]; ac_rfl, hc, hb, ha⟩

private theorem two_dvd_of_square_mod16 {z : ℕ} (hz : z ^ 2 % 16 = 4) : 2 ∣ z := by
  have hz2 : (z ^ 2) % 2 = 0 := by omega
  by_contra h
  have hzodd : z % 2 = 1 := by omega
  rw [Nat.pow_mod z 2 2, hzodd] at hz2
  contradiction

private theorem four_times_seven
    (hform : ∀ n : ℕ, n % 8 = 3 ∨ n % 8 = 6 → ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2)
    {m : ℕ} (hm : m % 8 = 7) :
    ∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ 4 * m = a + b + c := by
  have hm16 : (2 * m) % 16 = 14 := by omega
  obtain ⟨a, b, c, h⟩ := hform (2 * m) (Or.inr (by omega))
  obtain ⟨x, y, z, he, hx, hy, hz⟩ := permute_mod16 hm16 h
  obtain ⟨t, ht⟩ := two_dvd_of_square_mod16 hz
  have hxy : x ≠ y := by
    intro e
    rw [e, hy] at hx
    contradiction
  let d : ℤ := (x : ℤ) - (y : ℤ)
  have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy)
  have hsum : 0 < x + y := by
    by_contra! hsum
    exact hxy (by omega)
  have htpos : 0 < t := by
    by_contra! htpos
    have hz0 : z = 0 := by omega
    simp [hz0] at hz
  have hpowerfulD : IsPowerful (d.natAbs ^ 2) :=
    powerful_sq (Int.natAbs_pos.mpr hd)
  refine ⟨(x + y) ^ 2, d.natAbs ^ 2, 8 * t ^ 2,
    powerful_sq hsum, hpowerfulD, powerful_eight_sq htpos, ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [sq_abs]
  have hInt : (2 : ℤ) * m = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by
    exact_mod_cast he
  have hzInt : (z : ℤ) = 2 * (t : ℤ) := by exact_mod_cast ht
  rw [hzInt] at hInt
  dsimp [d]
  linear_combination 2 * hInt

private theorem verified_certificate_table (ns : List ℕ)
    (certs : Array ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))
    (h : ∀ i : Fin ns.length,
      let (a, b, c) := certs[i.val]!
      0 < a.1 ∧ 0 < a.2 ∧ 0 < b.1 ∧ 0 < b.2 ∧ 0 < c.1 ∧ 0 < c.2 ∧
      ns.get i = a.1 ^ 2 * a.2 ^ 3 + b.1 ^ 2 * b.2 ^ 3 + c.1 ^ 2 * c.2 ^ 3)
    (n : ℕ) (hn : n ∈ ns) :
    ∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ n = a + b + c := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hn
  have hc := h i
  generalize hcert : certs[i.val]! = abc at hc
  obtain ⟨a, b, c⟩ := abc
  obtain ⟨ha₁, ha₂, hb₁, hb₂, hc₁, hc₂, hncert⟩ := hc
  exact ⟨_, _, _, powerful_sq_mul_cube _ _ ha₁ ha₂, powerful_sq_mul_cube _ _ hb₁ hb₂,
    powerful_sq_mul_cube _ _ hc₁ hc₂, hi.symm.trans hncert⟩

set_option maxRecDepth 8192 in
private theorem small_range {n : ℕ} (hn : 119 < n) (htop : n ≤ 520) :
    ∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ n = a + b + c := by
  let ns : List ℕ := (List.range 401).map (120 + ·)
  let certs : Array ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) := #[
    ((2, 1), (1, 2), (2, 3)), ((2, 1), (3, 1), (2, 3)), ((1, 1), (7, 1), (3, 2)),
    ((1, 1), (1, 1), (11, 1)), ((1, 2), (1, 2), (2, 3)), ((1, 1), (4, 1), (2, 3)),
    ((1, 1), (2, 1), (11, 1)), ((1, 1), (1, 1), (1, 5)), ((1, 1), (1, 3), (10, 1)),
    ((1, 1), (8, 1), (8, 1)), ((1, 1), (1, 1), (4, 2)), ((1, 1), (3, 1), (11, 1)),
    ((2, 1), (8, 1), (8, 1)), ((1, 1), (2, 1), (4, 2)), ((1, 1), (1, 2), (1, 5)),
    ((1, 1), (3, 1), (1, 5)), ((1, 1), (1, 3), (2, 3)), ((1, 1), (1, 2), (4, 2)),
    ((1, 1), (3, 1), (4, 2)), ((2, 1), (1, 3), (2, 3)), ((2, 1), (1, 2), (4, 2)),
    ((1, 1), (2, 2), (2, 3)), ((1, 1), (4, 1), (1, 5)), ((1, 2), (1, 3), (2, 3)),
    ((2, 1), (2, 2), (2, 3)), ((1, 1), (4, 1), (4, 2)), ((1, 1), (1, 1), (12, 1)),
    ((1, 1), (5, 1), (11, 1)), ((2, 1), (4, 1), (4, 2)), ((1, 1), (2, 1), (12, 1)),
    ((1, 1), (7, 1), (10, 1)), ((1, 1), (5, 1), (1, 5)), ((2, 1), (2, 1), (12, 1)),
    ((1, 1), (1, 2), (12, 1)), ((1, 1), (3, 1), (12, 1)), ((3, 1), (5, 1), (11, 1)),
    ((1, 1), (1, 3), (4, 2)), ((2, 1), (3, 1), (12, 1)), ((1, 1), (2, 2), (1, 5)),
    ((2, 1), (1, 3), (4, 2)), ((1, 2), (1, 2), (12, 1)), ((1, 1), (4, 1), (12, 1)),
    ((1, 1), (6, 1), (1, 5)), ((1, 1), (9, 1), (9, 1)), ((2, 1), (4, 1), (12, 1)),
    ((1, 1), (6, 1), (4, 2)), ((2, 1), (9, 1), (9, 1)), ((1, 3), (2, 2), (2, 3)),
    ((2, 1), (6, 1), (4, 2)), ((1, 2), (6, 1), (1, 5)), ((1, 1), (5, 1), (12, 1)),
    ((1, 1), (1, 1), (13, 1)), ((1, 1), (1, 3), (12, 1)), ((1, 1), (8, 1), (2, 3)),
    ((1, 1), (2, 1), (13, 1)), ((1, 1), (7, 1), (1, 5)), ((2, 1), (8, 1), (2, 3)),
    ((1, 1), (2, 2), (12, 1)), ((1, 1), (1, 2), (13, 1)), ((1, 1), (3, 1), (13, 1)),
    ((2, 1), (2, 2), (12, 1)), ((1, 1), (6, 1), (12, 1)), ((1, 1), (9, 1), (10, 1)),
    ((3, 1), (7, 1), (1, 5)), ((2, 1), (6, 1), (12, 1)), ((2, 1), (9, 1), (10, 1)),
    ((1, 1), (4, 1), (13, 1)), ((3, 1), (3, 1), (13, 1)), ((1, 2), (6, 1), (12, 1)),
    ((2, 1), (4, 1), (13, 1)), ((1, 1), (8, 1), (1, 5)), ((1, 3), (6, 1), (4, 2)),
    ((4, 1), (2, 2), (12, 1)), ((1, 1), (8, 1), (4, 2)), ((1, 1), (7, 1), (12, 1)),
    ((1, 1), (5, 1), (13, 1)), ((2, 1), (8, 1), (4, 2)), ((1, 1), (1, 3), (13, 1)),
    ((1, 1), (1, 1), (14, 1)), ((5, 1), (7, 1), (1, 5)), ((2, 1), (1, 3), (13, 1)),
    ((1, 1), (2, 1), (14, 1)), ((1, 1), (1, 1), (5, 2)), ((1, 1), (9, 1), (11, 1)),
    ((2, 1), (2, 1), (14, 1)), ((1, 1), (2, 1), (5, 2)), ((1, 1), (3, 1), (14, 1)),
    ((1, 1), (9, 1), (1, 5)), ((2, 1), (2, 1), (5, 2)), ((1, 1), (1, 2), (5, 2)),
    ((1, 1), (3, 1), (5, 2)), ((3, 1), (9, 1), (11, 1)), ((2, 1), (1, 2), (5, 2)),
    ((1, 1), (4, 1), (14, 1)), ((1, 2), (9, 1), (1, 5)), ((3, 1), (9, 1), (1, 5)),
    ((2, 1), (4, 1), (14, 1)), ((1, 1), (4, 1), (5, 2)), ((1, 1), (1, 1), (1, 6)),
    ((1, 1), (7, 1), (13, 1)), ((2, 1), (4, 1), (5, 2)), ((1, 1), (2, 1), (1, 6)),
    ((1, 1), (5, 1), (14, 1)), ((1, 3), (1, 3), (13, 1)), ((1, 1), (1, 3), (14, 1)),
    ((1, 1), (1, 2), (1, 6)), ((1, 1), (3, 1), (1, 6)), ((1, 1), (1, 1), (15, 1)),
    ((1, 1), (1, 3), (5, 2)), ((1, 1), (2, 2), (14, 1)), ((1, 1), (2, 1), (15, 1)),
    ((2, 1), (1, 3), (5, 2)), ((2, 1), (2, 2), (14, 1)), ((1, 1), (4, 1), (1, 6)),
    ((1, 1), (1, 2), (15, 1)), ((1, 1), (3, 1), (15, 1)), ((2, 1), (4, 1), (1, 6)),
    ((1, 1), (6, 1), (5, 2)), ((2, 1), (3, 1), (15, 1)), ((4, 1), (1, 3), (14, 1)),
    ((2, 1), (6, 1), (5, 2)), ((1, 2), (1, 2), (15, 1)), ((1, 1), (4, 1), (15, 1)),
    ((1, 1), (11, 1), (11, 1)), ((1, 1), (1, 3), (1, 6)), ((1, 1), (1, 1), (3, 3)),
    ((1, 1), (7, 1), (14, 1)), ((1, 1), (11, 1), (1, 5)), ((1, 1), (2, 1), (3, 3)),
    ((1, 1), (2, 2), (1, 6)), ((1, 1), (7, 1), (5, 2)), ((1, 1), (5, 1), (15, 1)),
    ((1, 1), (1, 2), (3, 3)), ((1, 1), (3, 1), (3, 3)), ((1, 1), (1, 5), (4, 2)),
    ((2, 1), (1, 2), (3, 3)), ((2, 1), (3, 1), (3, 3)), ((1, 1), (4, 2), (4, 2)),
    ((1, 1), (1, 1), (16, 1)), ((1, 2), (1, 2), (3, 3)), ((1, 1), (4, 1), (3, 3)),
    ((1, 1), (2, 1), (16, 1)), ((1, 1), (6, 1), (15, 1)), ((2, 1), (4, 1), (3, 3)),
    ((2, 1), (2, 1), (16, 1)), ((1, 1), (1, 2), (16, 1)), ((1, 1), (3, 1), (16, 1)),
    ((1, 2), (4, 1), (3, 3)), ((2, 1), (1, 2), (16, 1)), ((1, 1), (5, 1), (3, 3)),
    ((1, 1), (10, 1), (13, 1)), ((1, 1), (1, 3), (3, 3)), ((2, 1), (5, 1), (3, 3)),
    ((1, 1), (4, 1), (16, 1)), ((2, 1), (1, 3), (3, 3)), ((1, 1), (7, 1), (15, 1)),
    ((1, 1), (2, 2), (3, 3)), ((1, 2), (10, 1), (13, 1)), ((1, 1), (9, 1), (14, 1)),
    ((2, 1), (2, 2), (3, 3)), ((1, 1), (6, 1), (3, 3)), ((1, 1), (8, 1), (1, 6)),
    ((1, 1), (5, 1), (16, 1)), ((2, 1), (6, 1), (3, 3)), ((1, 1), (1, 3), (16, 1)),
    ((2, 1), (5, 1), (16, 1)), ((3, 1), (9, 1), (14, 1)), ((2, 1), (1, 3), (16, 1)),
    ((1, 2), (8, 1), (1, 6)), ((1, 1), (2, 2), (16, 1)), ((1, 1), (1, 1), (6, 2)),
    ((1, 1), (1, 1), (17, 1)), ((2, 1), (2, 2), (16, 1)), ((1, 1), (2, 1), (6, 2)),
    ((1, 1), (2, 1), (17, 1)), ((1, 1), (1, 5), (13, 1)), ((2, 1), (2, 1), (6, 2)),
    ((1, 1), (1, 2), (6, 2)), ((1, 1), (1, 2), (17, 1)), ((1, 1), (3, 1), (17, 1)),
    ((2, 1), (1, 2), (6, 2)), ((1, 1), (10, 1), (5, 2)), ((2, 1), (3, 1), (17, 1)),
    ((3, 1), (1, 5), (13, 1)), ((2, 1), (10, 1), (5, 2)), ((1, 1), (4, 1), (6, 2)),
    ((1, 1), (4, 1), (17, 1)), ((1, 1), (9, 1), (15, 1)), ((1, 1), (8, 1), (3, 3)),
    ((1, 1), (2, 3), (5, 2)), ((2, 1), (9, 1), (15, 1)), ((2, 1), (8, 1), (3, 3)),
    ((2, 1), (2, 3), (5, 2)), ((1, 2), (4, 1), (17, 1)), ((1, 1), (5, 1), (6, 2)),
    ((1, 1), (5, 1), (17, 1)), ((1, 1), (1, 3), (6, 2)), ((1, 1), (1, 3), (17, 1)),
    ((1, 1), (11, 1), (14, 1)), ((2, 1), (1, 3), (6, 2)), ((2, 1), (1, 3), (17, 1)),
    ((1, 1), (2, 2), (6, 2)), ((1, 1), (2, 2), (17, 1)), ((1, 2), (1, 3), (6, 2)),
    ((2, 1), (2, 2), (6, 2)), ((1, 1), (6, 1), (6, 2)), ((1, 1), (1, 1), (18, 1)),
    ((1, 3), (10, 1), (5, 2)), ((2, 1), (6, 1), (6, 2)), ((1, 1), (2, 1), (18, 1)),
    ((3, 1), (2, 2), (17, 1)), ((4, 1), (1, 3), (6, 2)), ((2, 1), (2, 1), (18, 1)),
    ((1, 1), (1, 2), (18, 1)), ((1, 1), (3, 1), (18, 1)), ((1, 3), (2, 3), (5, 2)),
    ((2, 1), (1, 2), (18, 1)), ((2, 1), (3, 1), (18, 1)), ((1, 1), (7, 1), (6, 2)),
    ((1, 1), (7, 1), (17, 1)), ((1, 2), (1, 2), (18, 1)), ((1, 1), (4, 1), (18, 1)),
    ((1, 1), (1, 5), (1, 6)), ((1, 3), (1, 3), (17, 1)), ((1, 1), (10, 1), (3, 3)),
    ((1, 1), (1, 1), (1, 7)), ((1, 2), (7, 1), (17, 1)), ((1, 1), (11, 1), (15, 1)),
    ((1, 1), (2, 1), (1, 7)), ((1, 2), (1, 5), (1, 6)), ((1, 1), (5, 1), (18, 1)),
    ((1, 1), (1, 5), (15, 1)), ((1, 1), (1, 2), (1, 7)), ((1, 1), (3, 1), (1, 7)),
    ((1, 1), (8, 1), (17, 1)), ((2, 1), (1, 2), (1, 7)), ((2, 1), (3, 1), (1, 7)),
    ((1, 1), (2, 2), (18, 1)), ((1, 2), (1, 5), (15, 1)), ((1, 2), (1, 2), (1, 7)),
    ((1, 1), (4, 1), (1, 7)), ((1, 1), (6, 1), (18, 1)), ((1, 1), (3, 2), (17, 1)),
    ((1, 1), (1, 1), (19, 1)), ((2, 1), (6, 1), (18, 1)), ((1, 1), (2, 3), (16, 1)),
    ((1, 1), (2, 1), (19, 1)), ((1, 2), (4, 1), (1, 7)), ((2, 1), (2, 3), (16, 1)),
    ((1, 1), (5, 1), (1, 7)), ((1, 1), (1, 2), (19, 1)), ((1, 1), (3, 1), (19, 1)),
    ((1, 1), (4, 2), (3, 3)), ((2, 1), (1, 2), (19, 1)), ((1, 1), (7, 1), (18, 1)),
    ((2, 1), (4, 2), (3, 3)), ((1, 1), (2, 2), (1, 7)), ((2, 1), (7, 1), (18, 1)),
    ((1, 1), (4, 1), (19, 1)), ((2, 1), (2, 2), (1, 7)), ((1, 1), (6, 1), (1, 7)),
    ((2, 1), (4, 1), (19, 1)), ((1, 1), (1, 5), (16, 1)), ((2, 1), (6, 1), (1, 7)),
    ((3, 1), (2, 2), (1, 7)), ((1, 1), (4, 2), (16, 1)), ((1, 1), (13, 1), (1, 6)),
    ((1, 1), (5, 1), (19, 1)), ((1, 1), (12, 1), (3, 3)), ((1, 1), (1, 3), (19, 1)),
    ((1, 1), (10, 1), (17, 1)), ((2, 1), (12, 1), (3, 3)), ((2, 1), (1, 3), (19, 1)),
    ((1, 1), (7, 1), (1, 7)), ((1, 1), (1, 1), (7, 2)), ((1, 1), (13, 1), (15, 1)),
    ((2, 1), (7, 1), (1, 7)), ((1, 1), (2, 1), (7, 2)), ((1, 1), (6, 1), (19, 1)),
    ((7, 1), (1, 5), (15, 1)), ((2, 1), (2, 1), (7, 2)), ((1, 1), (1, 2), (7, 2)),
    ((1, 1), (1, 1), (20, 1)), ((3, 1), (13, 1), (15, 1)), ((2, 1), (1, 2), (7, 2)),
    ((1, 1), (2, 1), (20, 1)), ((1, 1), (9, 1), (18, 1)), ((2, 2), (2, 2), (1, 7)),
    ((1, 1), (8, 1), (1, 7)), ((1, 1), (1, 2), (20, 1)), ((1, 1), (3, 1), (20, 1)),
    ((1, 1), (7, 1), (19, 1)), ((2, 1), (1, 2), (20, 1)), ((1, 1), (13, 1), (3, 3)),
    ((1, 1), (1, 5), (6, 2)), ((1, 1), (1, 5), (17, 1)), ((1, 1), (3, 2), (1, 7)),
    ((1, 1), (4, 1), (20, 1)), ((1, 1), (5, 1), (7, 2)), ((2, 1), (3, 2), (1, 7)),
    ((1, 1), (1, 3), (7, 2)), ((2, 1), (5, 1), (7, 2)), ((1, 1), (14, 1), (15, 1)),
    ((2, 1), (1, 3), (7, 2)), ((1, 2), (4, 1), (20, 1)), ((1, 1), (2, 2), (7, 2)),
    ((1, 1), (5, 1), (20, 1)), ((1, 2), (1, 3), (7, 2)), ((1, 1), (1, 3), (20, 1)),
    ((1, 1), (6, 1), (7, 2)), ((3, 1), (14, 1), (15, 1)), ((2, 1), (1, 3), (20, 1)),
    ((2, 1), (6, 1), (7, 2)), ((1, 1), (2, 2), (20, 1)), ((1, 1), (1, 1), (4, 3)),
    ((1, 2), (1, 3), (20, 1)), ((2, 1), (2, 2), (20, 1)), ((1, 1), (2, 1), (4, 3)),
    ((5, 1), (1, 5), (6, 2)), ((5, 1), (1, 5), (17, 1)), ((1, 1), (14, 1), (3, 3)),
    ((1, 1), (1, 2), (4, 3)), ((1, 1), (3, 1), (4, 3)), ((1, 1), (1, 1), (21, 1)),
    ((1, 1), (10, 1), (1, 7)), ((2, 1), (3, 1), (4, 3)), ((1, 1), (2, 1), (21, 1)),
    ((2, 1), (10, 1), (1, 7)), ((1, 2), (1, 2), (4, 3)), ((1, 1), (4, 1), (4, 3)),
    ((1, 1), (1, 2), (21, 1)), ((1, 1), (3, 1), (21, 1)), ((1, 1), (2, 3), (1, 7)),
    ((1, 1), (4, 2), (18, 1)), ((2, 1), (3, 1), (21, 1)), ((2, 1), (2, 3), (1, 7)),
    ((2, 1), (4, 2), (18, 1)), ((1, 1), (8, 1), (7, 2)), ((1, 1), (4, 1), (21, 1)),
    ((1, 1), (13, 1), (17, 1)), ((1, 1), (1, 3), (4, 3)), ((2, 1), (4, 1), (21, 1)),
    ((1, 1), (10, 1), (19, 1)), ((2, 1), (1, 3), (4, 3)), ((1, 2), (8, 1), (7, 2)),
    ((1, 1), (2, 2), (4, 3)), ((1, 2), (13, 1), (17, 1)), ((1, 1), (5, 1), (21, 1)),
    ((2, 1), (2, 2), (4, 3)), ((1, 1), (1, 3), (21, 1)), ((1, 1), (2, 3), (19, 1)),
    ((2, 2), (14, 1), (3, 3)), ((1, 1), (4, 2), (1, 7)), ((1, 1), (3, 2), (20, 1)),
    ((1, 1), (2, 2), (21, 1)), ((2, 1), (4, 2), (1, 7)), ((2, 1), (3, 2), (20, 1)),
    ((2, 1), (2, 2), (21, 1)), ((1, 1), (6, 1), (21, 1)), ((1, 2), (4, 2), (1, 7)),
    ((1, 2), (3, 2), (20, 1)), ((2, 1), (6, 1), (21, 1)), ((1, 1), (7, 1), (4, 3)),
    ((1, 1), (11, 1), (19, 1)), ((4, 1), (1, 3), (21, 1)), ((1, 1), (14, 1), (6, 2)),
    ((1, 1), (1, 1), (22, 1)), ((1, 1), (1, 5), (19, 1)), ((1, 1), (12, 1), (1, 7)),
    ((1, 1), (2, 1), (22, 1)), ((1, 1), (4, 2), (19, 1)), ((1, 1), (7, 1), (21, 1)),
    ((2, 1), (2, 1), (22, 1)), ((1, 1), (1, 2), (22, 1)), ((1, 1), (3, 1), (22, 1)),
    ((1, 2), (12, 1), (1, 7)), ((2, 1), (1, 2), (22, 1)), ((1, 1), (8, 1), (4, 3)),
    ((1, 2), (7, 1), (21, 1)), ((3, 1), (7, 1), (21, 1)), ((1, 1), (3, 3), (16, 1)),
    ((1, 1), (4, 1), (22, 1)), ((1, 1), (1, 1), (2, 5)), ((2, 1), (3, 3), (16, 1)),
    ((2, 1), (4, 1), (22, 1)), ((1, 1), (2, 1), (2, 5)), ((1, 1), (8, 1), (21, 1)),
    ((1, 2), (3, 3), (16, 1)), ((2, 1), (2, 1), (2, 5)), ((1, 1), (1, 2), (2, 5)),
    ((1, 1), (3, 1), (2, 5)), ((5, 1), (1, 5), (19, 1)), ((1, 1), (1, 3), (22, 1)),
    ((1, 1), (13, 1), (1, 7)), ((1, 1), (1, 1), (8, 2)), ((1, 1), (15, 1), (17, 1)),
    ((2, 1), (13, 1), (1, 7)), ((1, 1), (2, 1), (8, 2)), ((1, 1), (1, 5), (7, 2)),
    ((1, 2), (1, 3), (22, 1)), ((2, 1), (2, 1), (8, 2))]
  apply verified_certificate_table ns certs (by decide) n
  have h : n - 120 < 401 := by omega
  exact List.mem_map.mpr ⟨n - 120, List.mem_range.mpr h, by omega⟩

set_option maxRecDepth 8192 in
private theorem small_prime_exception_cases {n : ℕ}
    (hn : n ∈ ([135, 175, 207, 279, 343, 351, 375, 423, 495, 567, 575, 639, 711, 735,
    775, 783, 855, 927, 975, 999, 1071, 1127, 1175, 1375, 1519, 1575, 1775, 1911,
    1975, 2175, 2303, 2375, 2575, 2695, 2775, 2975, 3087, 3479, 3871, 4263, 4655, 5047,
    5439, 5831] : List ℕ)) :
    ∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ n = a + b + c := by
  let ns : List ℕ := [135, 175, 207, 279, 343, 351, 375, 423, 495, 567, 575, 639, 711, 735,
    775, 783, 855, 927, 975, 999, 1071, 1127, 1175, 1375, 1519, 1575, 1775, 1911,
    1975, 2175, 2303, 2375, 2575, 2695, 2775, 2975, 3087, 3479, 3871, 4263, 4655, 5047,
    5439, 5831]
  let certs : Array ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) := #[
    ((1, 1), (3, 1), (1, 5)), ((1, 1), (7, 1), (1, 5)), ((1, 1), (9, 1), (1, 5)),
    ((2, 1), (2, 2), (3, 3)), ((1, 3), (1, 3), (17, 1)), ((1, 1), (1, 5), (15, 1)),
    ((2, 1), (4, 2), (3, 3)), ((2, 1), (1, 3), (7, 2)), ((1, 2), (12, 1), (1, 7)),
    ((1, 1), (1, 5), (21, 1)), ((1, 2), (3, 3), (18, 1)), ((2, 1), (3, 3), (7, 2)),
    ((2, 1), (2, 2), (5, 3)), ((1, 2), (3, 3), (22, 1)), ((5, 1), (1, 5), (25, 1)),
    ((1, 2), (10, 1), (5, 3)), ((1, 1), (1, 5), (27, 1)), ((1, 2), (3, 3), (26, 1)),
    ((3, 1), (1, 5), (29, 1)), ((2, 1), (1, 3), (11, 2)), ((2, 1), (7, 2), (5, 3)),
    ((1, 1), (1, 1), (3, 5)), ((1, 1), (7, 1), (3, 5)), ((1, 2), (6, 1), (1, 11)),
    ((5, 1), (1, 5), (37, 1)), ((1, 1), (3, 3), (1, 11)), ((5, 1), (25, 1), (3, 5)),
    ((2, 1), (24, 1), (1, 11)), ((1, 1), (1, 5), (43, 1)), ((5, 1), (1, 5), (45, 1)),
    ((2, 1), (11, 2), (1, 11)), ((3, 1), (13, 1), (1, 13)), ((1, 3), (19, 1), (9, 3)),
    ((1, 2), (2, 5), (9, 3)), ((2, 1), (1, 3), (1, 14)), ((1, 1), (3, 5), (43, 1)),
    ((1, 3), (12, 1), (54, 1)), ((2, 1), (10, 1), (1, 15)), ((5, 1), (1, 5), (61, 1)),
    ((2, 1), (1, 3), (23, 2)), ((2, 1), (1, 3), (68, 1)), ((3, 1), (1, 5), (1, 17)),
    ((2, 1), (1, 3), (26, 2)), ((1, 2), (7, 3), (6, 5))]
  exact verified_certificate_table ns certs (by decide) n hn

set_option maxRecDepth 8192 in
private theorem q125_exception_cases {n : ℕ}
    (hn : n ∈ ([167, 191, 239, 263, 311, 335, 383, 391, 407, 447, 455, 479, 503, 527,
    543, 551, 559, 599, 623, 631, 671, 695, 719, 727, 743, 767, 807, 815,
    839, 887, 895, 911, 951, 959, 983, 1031, 1055, 1063, 1103, 1119, 1391, 1455,
    1551, 1559, 1599, 1623, 1631, 1895, 1951, 1959, 2063, 2071, 2103, 2127, 2287, 2391,
    2423, 2463, 2567, 2631, 2687, 2759, 2823, 2903, 2911, 2919, 3039, 3071, 3279, 3391,
    3407, 3743, 3783, 3839, 3911, 4127, 4391, 4415, 4759, 4799, 4863, 4919, 5039, 5063,
    5255, 5279, 5295, 5423, 5495, 5655, 5855, 6023, 6047, 6095, 6263, 6887, 7151, 7511,
    7607, 7759, 7799, 8255, 8295, 8447, 8495, 8687, 8927, 9023, 9143, 9551, 9743, 9791,
    9959, 9983, 10055, 11031, 11119, 11303, 11567, 12791, 13079, 14327, 14495, 15095, 17927, 17999,
    18143, 19055, 19295, 20303, 20639, 21455, 22751, 23663, 25583, 26855, 32871, 33647, 34831, 35495,
    40655, 43895, 45743, 47103, 79847, 85655, 211055] : List ℕ)) :
    ∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ n = a + b + c := by
  let ns : List ℕ := [167, 191, 239, 263, 311, 335, 383, 391, 407, 447, 455, 479, 503, 527,
    543, 551, 559, 599, 623, 631, 671, 695, 719, 727, 743, 767, 807, 815,
    839, 887, 895, 911, 951, 959, 983, 1031, 1055, 1063, 1103, 1119, 1391, 1455,
    1551, 1559, 1599, 1623, 1631, 1895, 1951, 1959, 2063, 2071, 2103, 2127, 2287, 2391,
    2423, 2463, 2567, 2631, 2687, 2759, 2823, 2903, 2911, 2919, 3039, 3071, 3279, 3391,
    3407, 3743, 3783, 3839, 3911, 4127, 4391, 4415, 4759, 4799, 4863, 4919, 5039, 5063,
    5255, 5279, 5295, 5423, 5495, 5655, 5855, 6023, 6047, 6095, 6263, 6887, 7151, 7511,
    7607, 7759, 7799, 8255, 8295, 8447, 8495, 8687, 8927, 9023, 9143, 9551, 9743, 9791,
    9959, 9983, 10055, 11031, 11119, 11303, 11567, 12791, 13079, 14327, 14495, 15095, 17927, 17999,
    18143, 19055, 19295, 20303, 20639, 21455, 22751, 23663, 25583, 26855, 32871, 33647, 34831, 35495,
    40655, 43895, 45743, 47103, 79847, 85655, 211055]
  let certs : Array ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) := #[
    ((1, 3), (2, 2), (2, 3)), ((1, 3), (6, 1), (4, 2)), ((4, 1), (1, 3), (14, 1)),
    ((2, 1), (4, 1), (3, 3)), ((2, 1), (8, 1), (3, 3)), ((1, 3), (2, 3), (5, 2)),
    ((2, 1), (6, 1), (1, 7)), ((2, 1), (12, 1), (3, 3)), ((2, 2), (2, 2), (1, 7)),
    ((2, 1), (10, 1), (1, 7)), ((2, 1), (2, 3), (1, 7)), ((1, 2), (4, 2), (1, 7)),
    ((2, 1), (3, 3), (16, 1)), ((4, 1), (1, 3), (22, 1)), ((2, 1), (1, 3), (8, 2)),
    ((1, 2), (5, 2), (1, 7)), ((4, 1), (5, 2), (1, 7)), ((1, 3), (3, 2), (2, 5)),
    ((1, 3), (14, 1), (20, 1)), ((1, 3), (3, 3), (19, 1)), ((2, 1), (18, 1), (1, 7)),
    ((2, 1), (4, 1), (5, 3)), ((1, 2), (6, 1), (5, 3)), ((4, 1), (6, 1), (5, 3)),
    ((2, 1), (8, 1), (5, 3)), ((1, 3), (8, 1), (26, 1)), ((2, 1), (4, 2), (5, 3)),
    ((2, 1), (1, 3), (28, 1)), ((6, 1), (4, 2), (5, 3)), ((4, 1), (14, 1), (5, 3)),
    ((2, 1), (1, 3), (2, 6)), ((1, 3), (10, 1), (28, 1)), ((2, 2), (3, 3), (26, 1)),
    ((1, 3), (2, 2), (30, 1)), ((8, 1), (3, 3), (26, 1)), ((2, 1), (1, 3), (1, 10)),
    ((2, 1), (1, 3), (32, 1)), ((1, 3), (6, 1), (1, 10)), ((1, 3), (2, 3), (11, 2)),
    ((10, 1), (1, 7), (26, 1)), ((2, 1), (8, 1), (7, 3)), ((2, 1), (4, 2), (7, 3)),
    ((2, 1), (1, 6), (1, 11)), ((2, 2), (14, 1), (1, 11)), ((2, 1), (1, 3), (14, 2)),
    ((2, 1), (6, 2), (1, 11)), ((2, 1), (1, 3), (40, 1)), ((1, 3), (30, 1), (11, 2)),
    ((1, 2), (1, 7), (40, 1)), ((4, 1), (1, 7), (40, 1)), ((4, 1), (5, 3), (2, 7)),
    ((1, 3), (10, 1), (3, 6)), ((2, 2), (1, 7), (8, 3)), ((2, 1), (10, 2), (7, 3)),
    ((1, 2), (1, 7), (44, 1)), ((2, 1), (5, 2), (9, 3)), ((1, 1), (15, 1), (1, 13)),
    ((2, 1), (1, 7), (46, 1)), ((3, 1), (19, 1), (1, 13)), ((2, 1), (36, 1), (1, 11)),
    ((2, 1), (1, 11), (13, 2)), ((4, 1), (3, 3), (50, 1)), ((1, 1), (25, 1), (1, 13)),
    ((2, 1), (1, 11), (14, 2)), ((1, 3), (5, 3), (47, 1)), ((2, 1), (1, 3), (19, 2)),
    ((1, 1), (29, 1), (1, 13)), ((1, 3), (4, 2), (54, 1)), ((2, 1), (1, 2), (11, 3)),
    ((1, 2), (1, 2), (1, 15)), ((4, 1), (4, 1), (1, 15)), ((1, 2), (9, 2), (3, 7)),
    ((2, 1), (8, 2), (11, 3)), ((1, 2), (1, 11), (50, 1)), ((1, 3), (11, 2), (54, 1)),
    ((2, 1), (1, 3), (64, 1)), ((1, 2), (1, 3), (66, 1)), ((3, 1), (1, 13), (47, 1)),
    ((4, 1), (3, 3), (6, 5)), ((1, 1), (1, 13), (51, 1)), ((2, 1), (1, 11), (21, 2)),
    ((1, 3), (7, 2), (6, 5)), ((1, 1), (1, 5), (1, 17)), ((4, 1), (22, 1), (13, 3)),
    ((4, 1), (26, 1), (13, 3)), ((1, 3), (34, 1), (64, 1)), ((10, 1), (7, 3), (22, 2)),
    ((2, 1), (7, 3), (64, 1)), ((2, 1), (46, 1), (1, 15)), ((2, 1), (3, 3), (26, 2)),
    ((2, 2), (7, 3), (6, 5)), ((2, 1), (3, 3), (76, 1)), ((3, 1), (3, 5), (1, 17)),
    ((2, 1), (4, 1), (15, 3)), ((1, 3), (7, 3), (1, 17)), ((1, 1), (1, 3), (1, 19)),
    ((2, 1), (6, 2), (1, 19)), ((2, 1), (9, 2), (1, 19)), ((2, 1), (1, 11), (28, 2)),
    ((1, 3), (26, 1), (84, 1)), ((1, 3), (2, 7), (80, 1)), ((1, 3), (6, 1), (32, 2)),
    ((1, 2), (22, 1), (17, 3)), ((2, 1), (1, 7), (90, 1)), ((2, 1), (1, 3), (92, 1)),
    ((2, 1), (2, 3), (5, 7)), ((1, 2), (3, 7), (27, 2)), ((2, 1), (1, 11), (31, 2)),
    ((2, 1), (5, 3), (92, 1)), ((1, 1), (17, 1), (1, 21)), ((2, 1), (44, 1), (17, 3)),
    ((1, 1), (23, 1), (1, 21)), ((4, 1), (14, 1), (19, 3)), ((1, 3), (42, 1), (32, 2)),
    ((2, 1), (13, 3), (4, 7)), ((1, 2), (9, 3), (94, 1)), ((3, 1), (43, 1), (1, 21)),
    ((1, 2), (1, 7), (37, 2)), ((2, 1), (4, 7), (15, 3)), ((2, 1), (3, 3), (112, 1)),
    ((2, 1), (6, 5), (5, 7)), ((2, 1), (3, 7), (106, 1)), ((4, 1), (14, 1), (23, 3)),
    ((1, 3), (14, 2), (2, 15)), ((1, 2), (1, 7), (1, 26)), ((1, 2), (78, 1), (21, 3)),
    ((4, 1), (62, 1), (23, 3)), ((4, 1), (17, 3), (106, 1)), ((1, 2), (3, 3), (138, 1)),
    ((1, 1), (23, 1), (3, 13)), ((1, 2), (92, 1), (1, 23)), ((1, 1), (41, 1), (3, 13)),
    ((2, 1), (92, 1), (23, 3)), ((8, 1), (82, 1), (25, 3)), ((1, 3), (110, 1), (116, 1)),
    ((1, 2), (30, 1), (31, 3)), ((4, 1), (3, 7), (61, 2)), ((4, 1), (15, 3), (166, 1)),
    ((10, 1), (66, 1), (3, 15)), ((1, 2), (3, 7), (180, 1)), ((4, 1), (106, 1), (33, 3)),
    ((2, 1), (3, 7), (202, 1)), ((1, 1), (1, 21), (191, 1)), ((2, 1), (8, 6), (5, 11)),
    ((2, 1), (2, 10), (53, 3)), ((2, 1), (176, 1), (45, 3)), ((2, 1), (20, 5), (11, 11))]
  exact verified_certificate_table ns certs (by decide) n hn

private theorem powerful_square_mul {p a : ℕ} (hp : 0 < p) (ha : IsPowerful a) :
    IsPowerful (p ^ 2 * a) := by
  obtain ⟨hpos, h⟩ := ha
  refine ⟨by positivity, fun q hq hd => ?_⟩
  rcases hq.dvd_mul.mp hd with hqp | hqa
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hqp) 2) _
  · exact dvd_mul_of_dvd_right (h q hq hqa) _

private theorem scale_representation {p n : ℕ} (hp : 0 < p)
    (hn : ∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ n = a + b + c) :
    (∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ (p ^ 2 * n) = a + b + c) := by
  obtain ⟨a, b, c, ha, hb, hc, hn⟩ := hn
  refine ⟨p ^ 2 * a, p ^ 2 * b, p ^ 2 * c, powerful_square_mul hp ha,
    powerful_square_mul hp hb, powerful_square_mul hp hc, ?_⟩
  rw [hn]
  ring

private theorem q125_representation {n x y z : ℕ} (hmod : n % 8 = 7)
    (hn : n = x ^ 2 + y ^ 2 + 125 * z ^ 2) : (∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ n = a + b + c) := by
  have hres (v : ℕ) : v % 8 ≡ v [MOD 8] := by simp [Nat.ModEq]
  have hsumEq := ((hres (x ^ 2)).add (hres (y ^ 2))).add ((hres (z ^ 2)).mul_left 125)
  change ((x ^ 2 % 8) + (y ^ 2 % 8) + 125 * (z ^ 2 % 8)) % 8 =
    (x ^ 2 + y ^ 2 + 125 * z ^ 2) % 8 at hsumEq
  have hsum : ((x ^ 2 % 8) + (y ^ 2 % 8) + 125 * (z ^ 2 % 8)) % 8 = 7 := by
    rwa [hsumEq, ← hn]
  have hpos {t : ℕ} (ht : t ^ 2 % 8 = 1) : 0 < t := by
    by_contra! h
    have ht0 : t = 0 := by omega
    simp [ht0] at ht
  rcases square_residues8 x with hx | hx | hx <;>
    rcases square_residues8 y with hy | hy | hy <;>
    rcases square_residues8 z with hz | hz | hz <;>
    norm_num [hx, hy, hz] at hsum
  refine ⟨x ^ 2, y ^ 2, 125 * z ^ 2, powerful_sq (hpos hx), powerful_sq (hpos hy), ?_, hn⟩
  simpa [mul_comm] using powerful_sq_mul_cube z 5 (hpos hz) (by decide)

private theorem exceptional_small_prime {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp11 : p < 11) (he8 : e % 8 = 7) (hemax : e ≤ 119) (hge : 119 < p ^ 2 * e) :
    (∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ (p ^ 2 * e) = a + b + c) := by
  have hcases : p = 3 ∨ p = 5 ∨ p = 7 := by
    have hlo := hp.two_le
    interval_cases p <;> first | omega | exact False.elim ((by decide : ¬ Nat.Prime _) hp)
  let q := e / 8
  have hq : q ≤ 14 := by dsimp [q]; omega
  have he : e = 8 * q + 7 := by dsimp [q]; omega
  apply small_prime_exception_cases
  rw [he] at hge ⊢
  rcases hcases with rfl | rfl | rfl <;>
    interval_cases q <;> first | decide | norm_num at hge

/-- Gauss–Legendre's three-square theorem in its two automatically positive
residue classes. These also suffice to handle four times any 7 mod 8 input. -/
def H1 : Prop := ∀ n : ℕ, n % 8 = 3 ∨ n % 8 = 6 →
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2

/-- The paired consequence of Halter-Koch (Acta Arith. 42 (1982), Corollary 1(b)).
Two distinct eligible integers above 130 cannot both be exceptional. -/
def H2 : Prop := ∀ m : ℕ, 130 < m → m % 4 = 1 →
  (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m = x ^ 2 + y ^ 2 + z ^ 2) ∨
  (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 * m = x ^ 2 + y ^ 2 + z ^ 2)

/-- The squarefree part of Moroz's ternary representation problem, with the
finite exceptions handled by explicit square-times-cube triples. -/
def H3 : Prop := ∀ n : ℕ, 119 < n → Squarefree n → n % 8 = 7 →
  n ∉ ([167, 191, 239, 263, 311, 335, 383, 391, 407, 447, 455, 479, 503, 527,
    543, 551, 559, 599, 623, 631, 671, 695, 719, 727, 743, 767, 807, 815,
    839, 887, 895, 911, 951, 959, 983, 1031, 1055, 1063, 1103, 1119, 1391, 1455,
    1551, 1559, 1599, 1623, 1631, 1895, 1951, 1959, 2063, 2071, 2103, 2127, 2287, 2391,
    2423, 2463, 2567, 2631, 2687, 2759, 2823, 2903, 2911, 2919, 3039, 3071, 3279, 3391,
    3407, 3743, 3783, 3839, 3911, 4127, 4391, 4415, 4759, 4799, 4863, 4919, 5039, 5063,
    5255, 5279, 5295, 5423, 5495, 5655, 5855, 6023, 6047, 6095, 6263, 6887, 7151, 7511,
    7607, 7759, 7799, 8255, 8295, 8447, 8495, 8687, 8927, 9023, 9143, 9551, 9743, 9791,
    9959, 9983, 10055, 11031, 11119, 11303, 11567, 12791, 13079, 14327, 14495, 15095, 17927, 17999,
    18143, 19055, 19295, 20303, 20639, 21455, 22751, 23663, 25583, 26855, 32871, 33647, 34831, 35495,
    40655, 43895, 45743, 47103, 79847, 85655, 211055] : List ℕ) →
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + 125 * z ^ 2

/-- The prime-square lift is needed only for small cofactors. The 25 index-five
sublattices and their neighbor bounds give a mathematical route to this step. -/
def H4 : Prop := ∀ p e : ℕ, p.Prime → 11 ≤ p → e ≤ 119 → e % 8 = 7 →
  ∃ x y z : ℕ, p ^ 2 * e = x ^ 2 + y ^ 2 + 125 * z ^ 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a187054.main := by
  intro h1 h2 h3 h4 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 520
    · exact small_range hn hsmall
    by_cases hfour : 4 ∣ n
    · obtain ⟨m, he⟩ := hfour
      rw [he]
      by_cases hm : m % 8 = 7
      · exact four_times_seven h1 hm
      · have hmlt : m < n := by omega
        have hm119 : 119 < m := by omega
        exact scale_representation (p := 2) (by decide) (ih m hmlt hm119)
    have hseven (hn7 : n % 8 = 7) : (∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ n = a + b + c) := by
      by_cases hsf : Squarefree n
      · by_cases hex : n ∈ ([167, 191, 239, 263, 311, 335, 383, 391, 407, 447, 455, 479, 503, 527,
    543, 551, 559, 599, 623, 631, 671, 695, 719, 727, 743, 767, 807, 815,
    839, 887, 895, 911, 951, 959, 983, 1031, 1055, 1063, 1103, 1119, 1391, 1455,
    1551, 1559, 1599, 1623, 1631, 1895, 1951, 1959, 2063, 2071, 2103, 2127, 2287, 2391,
    2423, 2463, 2567, 2631, 2687, 2759, 2823, 2903, 2911, 2919, 3039, 3071, 3279, 3391,
    3407, 3743, 3783, 3839, 3911, 4127, 4391, 4415, 4759, 4799, 4863, 4919, 5039, 5063,
    5255, 5279, 5295, 5423, 5495, 5655, 5855, 6023, 6047, 6095, 6263, 6887, 7151, 7511,
    7607, 7759, 7799, 8255, 8295, 8447, 8495, 8687, 8927, 9023, 9143, 9551, 9743, 9791,
    9959, 9983, 10055, 11031, 11119, 11303, 11567, 12791, 13079, 14327, 14495, 15095, 17927, 17999,
    18143, 19055, 19295, 20303, 20639, 21455, 22751, 23663, 25583, 26855, 32871, 33647, 34831, 35495,
    40655, 43895, 45743, 47103, 79847, 85655, 211055] : List ℕ)
        · exact q125_exception_cases hex
        · obtain ⟨x, y, z, heq⟩ := h3 n hn hsf hn7 hex
          exact q125_representation hn7 heq
      · rw [Nat.squarefree_iff_prime_squarefree] at hsf
        push Not at hsf
        obtain ⟨p, hp, hd⟩ := hsf
        rw [← sq] at hd
        obtain ⟨e, he⟩ := hd
        have hp2 : p ≠ 2 := by
          rintro rfl
          exact hfour ⟨e, he⟩
        have hep : 0 < e := by
          by_contra! h
          simp [show e = 0 by omega] at he
          omega
        have helt : e < n := by
          rw [he]
          exact lt_mul_of_one_lt_left hep (by nlinarith [hp.two_le])
        by_cases he119 : 119 < e
        · rw [he]
          exact scale_representation hp.pos (ih e helt he119)
        have hodd := hp.eq_two_or_odd.resolve_left hp2
        have hp_sq_mod : p ^ 2 % 8 = 1 := by
          rcases square_mod_eight p with hp' | hp' | hp' <;> omega
        have he8 : e % 8 = 7 := by
          rw [he, Nat.mul_mod, hp_sq_mod, one_mul, Nat.mod_mod] at hn7
          exact hn7
        by_cases hp11 : p < 11
        · rw [he]
          exact exceptional_small_prime hp hp2 hp11 he8 (by omega) (he ▸ hn)
        · obtain ⟨x, y, z, hrepr⟩ := h4 p e hp (by omega) (by omega) he8
          exact q125_representation hn7 (he.trans hrepr)
    have hne : n % 4 ≠ 0 := by omega
    have hmod : n % 8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases h : n % 8
    · omega
    · exact (paired_representations (by omega) (h2 n (by omega) (by omega))).1
    · let m := n / 2
      have he : n = 2 * m := by dsimp [m]; omega
      have hm : m % 4 = 1 := by dsimp [m]; omega
      have hm130 : 130 < m := by dsimp [m]; omega
      rw [he]
      exact (paired_representations hm (h2 m hm130 hm)).2
    · exact three_or_six h1 (Or.inl h)
    · omega
    · exact (paired_representations (by omega) (h2 n (by omega) (by omega))).1
    · exact three_or_six h1 (Or.inr h)
    · exact hseven rfl

end OMA.R_oeis_a187054_R1
