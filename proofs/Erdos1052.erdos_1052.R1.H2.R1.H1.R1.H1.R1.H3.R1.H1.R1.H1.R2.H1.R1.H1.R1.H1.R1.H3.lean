import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

/-!
Credit: @UlteriorAI. The Aurifeuillean factorization for base three is classical.
We use @intellicoins1's `split_seed` and `complementary` and the defect estimate
in the parent reduction. All factor and size identities are proved below.
-/

namespace Erdos1052.SevenDyadic

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1 (split_seed complementary)

/-- For odd s ≥ 9, removing 7 from the two Aurifeuillean factors gives
a factorization F = x*y with y/x between 5 and 36/5. -/
private lemma seed_factors {s F : ℕ} (large : 9 ≤ s) (odd : Odd s)
    (seed : 7 * F + 3 ^ s = 3 ^ (2 * s) + 1) :
    ∃ x y : ℕ, F = x * y ∧ 0 < x ∧ 5 * x ≤ y ∧ 5 * y < 36 * x := by
  obtain ⟨k, hk⟩ := odd
  let t := 3 ^ k
  have size : 81 ≤ t :=
    Nat.pow_le_pow_right (n := 3) (by decide) (show 4 ≤ k by omega)
  have square : 81 * t ≤ t ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_right t size
  have base : 3 ^ s = 3 * t ^ 2 := by
    rw [show s = k * 2 + 1 by omega, pow_succ, pow_mul]
    exact Nat.mul_comm _ _
  have twice : 3 ^ (2 * s) = (3 ^ s) ^ 2 := by rw [Nat.mul_comm 2 s, pow_mul]
  rw [twice, base] at seed
  let L := 3 * t ^ 2 + 1 - 3 * t
  let R := 3 * t ^ 2 + 1 + 3 * t
  have sub : L + 3 * t = 3 * t ^ 2 + 1 := by dsimp [L]; omega
  have pos : 0 < L := by omega
  have order : L ≤ R := by dsimp [R]; omega
  have close : 35 * R < 36 * L := by dsimp [R]; omega
  have product : 7 * F = L * R := by
    have e := congrArg (fun z : ℕ => z * R) sub
    dsimp only [R] at e ⊢
    nlinarith only [e, seed]
  have divides : 7 ∣ L * R := by rw [← product]; exact dvd_mul_right _ _
  rcases (by decide : Nat.Prime 7).dvd_mul.mp divides with left | right
  · obtain ⟨x, hx⟩ := left
    refine ⟨x, R, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) ?_, ?_, ?_, ?_⟩
    · rw [product, hx, Nat.mul_assoc]
    all_goals omega
  · obtain ⟨x, hx⟩ := right
    refine ⟨x, L, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) ?_, ?_, ?_, ?_⟩
    · rw [product, hx]
      ring
    all_goals omega

/-- The product of the successors dominates the product of the primes. -/
private lemma seed_le_power {S : Finset ℕ} {d P : ℕ} (pos : ∀ r ∈ S, 0 < r)
    (eq : d * (∏ r ∈ S, (r + 1)) = P * (∏ r ∈ S, r)) : d ≤ P := by
  have mono : (∏ r ∈ S, r) ≤ ∏ r ∈ S, (r + 1) :=
    Finset.prod_le_prod' (fun r _ => Nat.le_succ r)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left d mono).trans_eq eq)
    (Finset.prod_pos pos)

/-- A pair of powers of two cannot enclose factors in this ratio with the
specified bound on their combined excess. -/
private lemma dyadic_gap {x y j k : ℕ} (pos : 0 < x)
    (lower : 5 * x ≤ y) (upper : 5 * y < 36 * x)
    (left : x ≤ 2 ^ j) (right : y ≤ 2 ^ k)
    (price : 9 * (2 ^ j * 2 ^ k) ≤ 10 * (x * y)) : False := by
  have lp : 9 * 2 ^ j ≤ 10 * x := by
    apply Nat.le_of_mul_le_mul_right (c := y) _ (by omega)
    calc
      (9 * 2 ^ j) * y ≤ (9 * 2 ^ j) * 2 ^ k := Nat.mul_le_mul_left _ right
      _ ≤ (10 * x) * y := by simpa only [Nat.mul_assoc] using price
  have rp : 9 * 2 ^ k ≤ 10 * y := by
    apply Nat.le_of_mul_le_mul_right (c := x) _ pos
    calc
      (9 * 2 ^ k) * x ≤ (9 * 2 ^ k) * 2 ^ j := Nat.mul_le_mul_left _ left
      _ ≤ (10 * y) * x := by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using price
  have low : 2 ^ (j+2) < 2 ^ k := by rw [pow_add]; norm_num; omega
  have high : 2 ^ k < 2 ^ (j+3) := by rw [pow_add]; norm_num; omega
  have h₁ := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp low
  have h₂ := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp high
  omega

/-- A pure binary completion of this ternary seed has F strictly below
nine tenths of its completing power of two. -/
theorem binary_seed_gap {s F i : ℕ} {U : Finset ℕ} (large : 9 ≤ s) (odd : Odd s)
    (seed : 7 * F + 3 ^ s = 3 ^ (2 * s) + 1)
    (pr : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (bal : F * (∏ r ∈ U, (r + 1)) = 2 ^ i * (∏ r ∈ U, r)) :
    10 * F < 9 * 2 ^ i := by
  by_contra! price
  obtain ⟨x, y, factor, xpos, lower, upper⟩ := seed_factors large odd seed
  have total : x*y*(∏ r ∈ U, (r+1)) = 2^i*3^0*(∏ r ∈ U, r) := by
    simpa only [← factor, pow_zero, mul_one] using bal
  obtain ⟨S, sub, j, hj, b, hb, part⟩ := split_seed U pr x y i 0 total
  obtain rfl : b = 0 := by omega
  have positive (r : ℕ) (hr : r ∈ U) : 0 < r := (pr r hr).1.pos
  have rest := complementary sub positive hj (by decide : 0 ≤ 0) part total
  have left : x ≤ 2 ^ j := seed_le_power (fun r h => positive r (sub h))
    (by simpa using part)
  have right : y ≤ 2 ^ (i-j) := seed_le_power (fun r h => positive r (Finset.mem_sdiff.mp h).1)
    (by simpa using rest)
  apply dyadic_gap xpos lower upper left right
  rwa [← pow_add, show j + (i-j) = i by omega, ← factor]

end Erdos1052.SevenDyadic

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro a s F G ha hs odd s3 s5 s7 se ae ge seed
  dsimp only
  intro cap low window U V dis five all forces high count pack mod3 bal bv m hm large
    prime mersenne leastMem least minor major
  let i := F.log2 + 1
  change F < 2^i at low
  change 3*(2^m-2)*(2^i-F) ≤ 8*2^i at major
  have pr (r : ℕ) (hr : r ∈ U) : r.Prime ∧ 3 < r := by
    obtain ⟨hp, gt, _, _⟩ := all r (Finset.mem_union_left V hr)
    exact ⟨hp, gt⟩
  have gap : 10 * F < 9 * 2^i :=
    Erdos1052.SevenDyadic.binary_seed_gap (by omega) odd seed pr bal
  have power : 32 ≤ 2^m :=
    Nat.pow_le_pow_right (n := 2) (by decide) (show 5 ≤ m by omega)
  have coef : 80 ≤ 3*(2^m-2) := by omega
  have small := (Nat.mul_le_mul_right (2^i-F) coef).trans major
  omega
