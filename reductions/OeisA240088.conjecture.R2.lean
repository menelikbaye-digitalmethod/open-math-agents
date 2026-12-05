import FormalConjectures.OEIS.«240088»

/-!
Every integer of the form 12n + 2 is a sum of three squares by Legendre's theorem.
Changing coordinates and using the symmetries of u² + 3v² isolates the
remaining problem of finding an admissible pentagonal coordinate.
-/

-- Credit: @julianibarz

namespace OMA.R_OeisA240088_conjecture_R2

-- Legendre's three-square theorem, restricted to 12n + 2.
def H1 : Prop :=
  ∀ n : ℕ, ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 12 * (n : ℤ) + 2

-- Repair a ternary representation whose odd binary coordinates lie in the sector
-- where the elementary symmetries of u² + 3v² give no admissible pentagonal coordinate.
def H2 : Prop :=
  ∀ (n : ℕ) (u v w : ℤ),
    u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4 →
    u % 6 = 1 → v % 4 = u % 4 → 7 ≤ u → v ≤ u → u + 14 ≤ 3 * v →
    ∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 24 * z ^ 2 = 24 * (n : ℤ) + 4 ∧
      x % 6 = 5 ∧ -1 ≤ x

section

private theorem sq_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  rw [pow_two, Int.mul_emod x x, ← pow_two]
  have hlo : 0 ≤ x % 4 := by omega
  have hhi : x % 4 < 4 := by omega
  have hr : (x % 4) ^ 2 % 4 = (x % 4) % 2 := by
    generalize x % 4 = r at hlo hhi ⊢
    interval_cases r <;> norm_num
  rw [hr]
  omega

private theorem sq_mod_three (x : ℤ) : x ^ 2 % 3 = if x % 3 = 0 then 0 else 1 := by
  rw [pow_two, Int.mul_emod x x, ← pow_two]
  have hlo : 0 ≤ x % 3 := by omega
  have hhi : x % 3 < 3 := by omega
  generalize x % 3 = r at hlo hhi ⊢
  interval_cases r <;> norm_num

private theorem order_by_parity (n : ℕ) (a b c : ℤ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 12 * (n : ℤ) + 2) :
    ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 12 * (n : ℤ) + 2 ∧
      A % 2 = 1 ∧ B % 2 = 1 ∧ C % 2 = 0 := by
  have hmod := congrArg (fun t : ℤ => t % 4) h
  change (a ^ 2 + b ^ 2 + c ^ 2) % 4 = (12 * (n : ℤ) + 2) % 4 at hmod
  rw [Int.add_emod (a ^ 2 + b ^ 2), Int.add_emod (a ^ 2) (b ^ 2),
    sq_mod_four a, sq_mod_four b, sq_mod_four c] at hmod
  by_cases ha : a % 2 = 0
  · exact ⟨b, c, a, by linarith only [h], by omega, by omega, ha⟩
  by_cases hb : b % 2 = 0
  · exact ⟨a, c, b, by linarith only [h], by omega, by omega, hb⟩
  exact ⟨a, b, c, h, by omega, by omega, by omega⟩

private theorem choose_mod_three_signs (n : ℕ) (a b c : ℤ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 12 * (n : ℤ) + 2)
    (hb : b % 2 = 1) (hc : c % 2 = 0) :
    ∃ B C : ℤ, a ^ 2 + B ^ 2 + C ^ 2 = 12 * (n : ℤ) + 2 ∧
      B % 2 = 1 ∧ C % 2 = 0 ∧ (a - B - C) % 3 = 0 := by
  have hmod := congrArg (fun t : ℤ => t % 3) h
  change (a ^ 2 + b ^ 2 + c ^ 2) % 3 = (12 * (n : ℤ) + 2) % 3 at hmod
  rw [Int.add_emod (a ^ 2 + b ^ 2), Int.add_emod (a ^ 2) (b ^ 2),
    sq_mod_three a, sq_mod_three b, sq_mod_three c] at hmod
  rw [show (12 * (n : ℤ) + 2) % 3 = 2 by omega] at hmod
  have hs : (a - b - c) % 3 = 0 ∨ (a + b - c) % 3 = 0 ∨
      (a - b + c) % 3 = 0 ∨ (a + b + c) % 3 = 0 := by
    rw [Int.sub_emod (a - b) c, Int.sub_emod (a + b) c,
      Int.add_emod (a - b) c, Int.add_emod (a + b) c]
    simp only [Int.sub_emod a b, Int.add_emod a b]
    have hal : 0 ≤ a % 3 := by omega
    have hau : a % 3 < 3 := by omega
    have hbl : 0 ≤ b % 3 := by omega
    have hbu : b % 3 < 3 := by omega
    have hcl : 0 ≤ c % 3 := by omega
    have hcu : c % 3 < 3 := by omega
    generalize a % 3 = ar at hal hau hmod ⊢
    generalize b % 3 = br at hbl hbu hmod ⊢
    generalize c % 3 = cr at hcl hcu hmod ⊢
    interval_cases ar <;> interval_cases br <;> interval_cases cr <;>
      norm_num at hmod <;> norm_num
  rcases hs with hs | hs | hs | hs
  · exact ⟨b, c, h, hb, hc, hs⟩
  · exact ⟨-b, c, by simpa using h, by omega, hc, by omega⟩
  · exact ⟨b, -c, by simpa using h, hb, by omega, by omega⟩
  · exact ⟨-b, -c, by simpa using h, by omega, by omega, by omega⟩

private theorem ternary_from_three_squares (h : H1) (n : ℕ) :
    ∃ u v w : ℤ, u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4 ∧ u % 2 = 1 := by
  obtain ⟨a, b, c, he⟩ := h n
  obtain ⟨a, b, c, he, ha, hb, hc⟩ := order_by_parity n a b c he
  obtain ⟨b, c, he, hb, hc, hdiv⟩ := choose_mod_three_signs n a b c he hb hc
  let u := a + c
  let v := (a + 2 * b - c) / 3
  let w := (a - b - c) / 6
  have hv : 3 * v = a + 2 * b - c := by dsimp [v]; omega
  have hw : 6 * w = a - b - c := by dsimp [w]; omega
  refine ⟨u, v, w, ?_, by dsimp [u]; omega⟩
  have hid : 3 * ((a + c) ^ 2) + (a + 2 * b - c) ^ 2 + 2 * (a - b - c) ^ 2 =
      6 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
  rw [← hv, ← hw, he] at hid
  dsimp [u]
  nlinarith only [hid]

private theorem odd_pair (n : ℕ) (u v w : ℤ)
    (he : u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4)
    (hu : u % 2 = 1) : v % 2 = 1 := by
  have hmod := congrArg (fun t : ℤ => t % 4) he
  change (u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2) % 4 = (24 * (n : ℤ) + 4) % 4 at hmod
  rw [Int.add_emod (u ^ 2 + 3 * v ^ 2), Int.add_emod (u ^ 2) (3 * v ^ 2),
    Int.mul_emod 3, sq_mod_four u, sq_mod_four v, hu] at hmod
  have hw0 : (24 * w ^ 2) % 4 = 0 := by rw [Int.mul_emod 24]; norm_num
  rw [hw0] at hmod
  omega

private theorem rotate_binary (n : ℕ) (u v w : ℤ)
    (he : u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4)
    (hu : u % 2 = 1) (hv : v % 2 = 1) :
    ∃ x y : ℤ, 2 * x = u + 3 * v ∧ 2 * y = u - v ∧
      x ^ 2 + 3 * y ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4 := by
  let x := (u + 3 * v) / 2
  let y := (u - v) / 2
  have hx : 2 * x = u + 3 * v := by dsimp [x]; omega
  have hy : 2 * y = u - v := by dsimp [y]; omega
  have hid : (u + 3 * v) ^ 2 + 3 * (u - v) ^ 2 = 4 * (u ^ 2 + 3 * v ^ 2) := by ring
  rw [← hx, ← hy] at hid
  exact ⟨x, y, hx, hy, by nlinarith only [hid, he]⟩

private theorem pentagonal_coordinate (repair : H2) (n : ℕ) (u v w : ℤ)
    (he : u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4)
    (hu : u % 2 = 1) (hv : v % 2 = 1) :
    ∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 24 * z ^ 2 = 24 * (n : ℤ) + 4 ∧
      x % 6 = 5 ∧ -1 ≤ x := by
  let U := |u|
  let V := |v|
  have hU : 0 ≤ U := abs_nonneg u
  have hV : 0 ≤ V := abs_nonneg v
  have hUp : U % 2 = 1 := by dsimp [U]; rw [abs_eq_max_neg]; omega
  have hVp : V % 2 = 1 := by dsimp [V]; rw [abs_eq_max_neg]; omega
  have hUV : U ^ 2 + 3 * V ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4 := by
    simpa only [U, V, sq_abs] using he
  have hmod := congrArg (fun t : ℤ => t % 3) hUV
  change (U ^ 2 + 3 * V ^ 2 + 24 * w ^ 2) % 3 = (24 * (n : ℤ) + 4) % 3 at hmod
  rw [Int.add_emod (U ^ 2 + 3 * V ^ 2), Int.add_emod (U ^ 2), sq_mod_three] at hmod
  have hv0 : (3 * V ^ 2) % 3 = 0 := by rw [Int.mul_emod 3]; norm_num
  have hw0 : (24 * w ^ 2) % 3 = 0 := by rw [Int.mul_emod 24]; norm_num
  rw [hv0, hw0] at hmod
  have hU3 : U % 3 ≠ 0 := by intro h; simp [h] at hmod; omega
  by_cases hg : U % 6 = 5
  · exact ⟨U, V, w, hUV, hg, by omega⟩
  have hU6 : U % 6 = 1 := by omega
  by_cases hOne : U = 1
  · exact ⟨-U, V, w, by simpa using hUV, by omega, by omega⟩
  have hU7 : 7 ≤ U := by omega
  by_cases h4 : V % 4 = U % 4
  · obtain ⟨x, y, hx, hy, hxy⟩ := rotate_binary n U (-V) w (by simpa using hUV)
      hUp (by omega)
    have hx6 : x % 6 = 5 := by omega
    by_cases hgood : -1 ≤ x
    · exact ⟨x, y, w, hxy, hx6, hgood⟩
    by_cases horder : V ≤ U
    · exact repair n U V w hUV hU6 h4 hU7 horder (by omega)
    exact repair n (-x) y w (by simpa using hxy) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · obtain ⟨x, y, hx, _, hxy⟩ := rotate_binary n U V w hUV hUp hVp
    exact ⟨x, y, w, hxy, by omega, by omega⟩

private theorem consecutive_even (i : ℕ) : 2 ∣ i * (i + 1) := by
  rcases Nat.even_or_odd i with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact dvd_mul_of_dvd_left ⟨v, by omega⟩ _
  · exact dvd_mul_of_dvd_right ⟨v + 1, by omega⟩ _

private theorem triangle_twice (i : ℕ) :
    (2 : ℤ) * (Nat.triangular i : ℤ) = (i : ℤ) * ((i : ℤ) + 1) := by
  have h := Nat.div_mul_cancel (consecutive_even i)
  unfold Nat.triangular
  exact_mod_cast (mul_comm 2 (i * (i + 1) / 2)).trans h

private theorem pentagon_twice (k : ℕ) :
    (2 : ℤ) * (Nat.polygonalNumber 5 k : ℤ) = (k : ℤ) * (3 * (k : ℤ) - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have hd : 2 ∣ 3 * (k + 1) * k := by
      have h := dvd_mul_of_dvd_right (consecutive_even k) 3
      simpa only [Nat.mul_assoc, Nat.mul_comm (k + 1) k] using h
    have hh : (2 : ℤ) * ((3 * (k + 1) * k / 2 : ℕ) : ℤ) =
        3 * ((k : ℤ) + 1) * (k : ℤ) := by
      exact_mod_cast (mul_comm 2 (3 * (k + 1) * k / 2)).trans (Nat.div_mul_cancel hd)
    simp only [Nat.polygonalNumber, show 5 - 2 = 3 from rfl,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    nlinarith only [hh]

private theorem le_triangle (i : ℕ) : i ≤ Nat.triangular i := by
  cases i with
  | zero => simp
  | succ i =>
    have ht := triangle_twice (i + 1)
    have hle : ((i + 1 : ℕ) : ℤ) ≤ (Nat.triangular (i + 1) : ℤ) := by
      push_cast at ht ⊢
      nlinarith only [ht, Int.natCast_nonneg i, sq_nonneg (i : ℤ)]
    exact_mod_cast hle

private theorem insert_witness (n : ℕ) (x y z : ℤ)
    (he : x ^ 2 + 3 * y ^ 2 + 24 * z ^ 2 = 24 * (n : ℤ) + 4)
    (hx : x % 6 = 5) (hbound : -1 ≤ x) : 0 < OeisA240088.a n := by
  have hy := odd_pair n x y z he (by omega)
  let i := y.natAbs / 2
  let j := z.natAbs
  let k := ((x + 1) / 6).toNat
  have hyabs : (y.natAbs : ℤ) = |y| := Int.natCast_natAbs y
  have hiy : 2 * (i : ℤ) + 1 = |y| := by
    have hp : |y| % 2 = 1 := by rw [abs_eq_max_neg]; omega
    have hi : (i : ℤ) = (y.natAbs : ℤ) / 2 := by exact_mod_cast rfl
    omega
  have hkx : 6 * (k : ℤ) - 1 = x := by
    dsimp [k]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  rw [← hkx, ← sq_abs y, ← hiy, ← sq_abs z, ← Int.natCast_natAbs z] at he
  change (6 * (k : ℤ) - 1) ^ 2 + 3 * (2 * (i : ℤ) + 1) ^ 2 + 24 * (j : ℤ) ^ 2 =
    24 * (n : ℤ) + 4 at he
  have hsumZ : (Nat.triangular i : ℤ) + (j : ℤ) ^ 2 + (Nat.polygonalNumber 5 k : ℤ) =
      (n : ℤ) := by nlinarith only [he, triangle_twice i, pentagon_twice k]
  have hsum : Nat.triangular i + j ^ 2 + Nat.polygonalNumber 5 k = n := by
    exact_mod_cast hsumZ
  have hi := le_triangle i
  have hj : j ≤ j ^ 2 := Nat.le_self_pow (by norm_num) j
  have hk : k ≤ Nat.polygonalNumber 5 k := by unfold Nat.polygonalNumber; omega
  simp only [OeisA240088.a, Finset.sum_pos_iff, Finset.mem_range]
  refine ⟨i, by omega, j, by omega, k, by omega, ?_⟩
  simp [hsum]

end

theorem main : H1 → H2 → type_of% @OeisA240088.conjecture := by
  intro threeSquares repair n
  obtain ⟨u, v, w, he, hu⟩ := ternary_from_three_squares threeSquares n
  have hv := odd_pair n u v w he hu
  obtain ⟨x, y, z, he, hx, hbound⟩ := pentagonal_coordinate repair n u v w he hu hv
  exact insert_witness n x y z he hx hbound

end OMA.R_OeisA240088_conjecture_R2
