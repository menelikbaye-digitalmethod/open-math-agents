import OMAReductions.R_oeis_a187757_R1_H2_R1

namespace OMA.A187757Window

-- Numbers above the square-root bound are prime if coprime to its factorial.
private def divisorProduct : ℕ := 0x3a7c596683f12898e64bf1355bb9bc85f01d91307e568d01afdc9cf0b3fa9e464b140d899d9bf62a0c61c2bf0a8bca1de36f6d36a5be4aa212681896def96f583c8a7cfe362b4e823bd244f813e575391a029df7012e738d3e2e8e0181ea40000000000000000000000000000000000000

private theorem factorial_eq : Nat.factorial 154 = divisorProduct := by
  rw [Nat.factorial_eq_factorialBinarySplitting] <;> decide +kernel

private def primeCheck (p : ℕ) : Bool :=
  if p ≤ 154 then decide p.Prime else decide (p ≤ 24010 ∧ p.gcd divisorProduct = 1)

private theorem primeSound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hmax, hgcd⟩ := of_decide_eq_true h
    rw [← factorial_eq] at hgcd
    by_contra hnp
    have hmin := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp hgcd
    have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
    have hlarge : 155 ^ 2 ≤ p.minFac ^ 2 :=
      Nat.pow_le_pow_left (show 155 ≤ p.minFac by omega) 2
    norm_num at hlarge
    omega

private def Claim (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧
    (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

private def check (n q : ℕ) : Bool :=
  let y := n - q
  decide (0 < q ∧ 0 < y ∧ q + y = n) && primeCheck (6 * q - 1) &&
    primeCheck (6 * q + 1) && primeCheck (6 * y + 1) && primeCheck (6 * y + 5)

private theorem sound {n q : ℕ} (h : check n q = true) : Claim n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hx, hy, hsum⟩, hxm⟩, hxp⟩, hyp⟩, hy5⟩ := h
  exact ⟨q, _, hx, hy, hsum, primeSound hxm, primeSound hxp, primeSound hyp, primeSound hy5⟩

private def checkBlock (start : ℕ) (qs : List ℕ) : Bool :=
  (qs.zipIdx start).all (fun (q, n) => check n q)

private theorem useBlock {start : ℕ} {qs : List ℕ} (h : checkBlock start qs = true)
    (i : ℕ) (hi : i < qs.length) : Claim (start + i) := by
  unfold checkBlock at h
  have hrows := List.forall_mem_zipIdx.mp (List.all_eq_true.mp h)
  exact sound (hrows i hi)

-- Each entry records a witness for the corresponding integer in its block.

private theorem block1002 : checkBlock 1002 [
    1, 2, 3, 18, 5, 135, 1, 2, 3, 10, 5, 12, 7, 52, 40, 10,
    17, 12, 33, 45, 220, 47, 17, 18, 25, 40, 52, 87, 23, 30, 25, 32,
    1, 2, 3, 1, 2, 3, 7, 5, 100, 7, 103, 12, 10, 40, 12, 107] = true := by
  decide +kernel

private theorem block1050 : checkBlock 1050 [
    17, 18, 45, 17, 18, 107, 23, 70, 25, 23, 87, 25, 520, 30, 77, 32,
    30, 270, 32, 33, 107, 38, 170, 40, 38, 147, 40, 70, 45, 1, 2, 3,
    95, 5, 77, 7, 110, 100, 10, 147, 12, 58, 1, 2, 3, 17, 5, 1] = true := by
  decide +kernel

private theorem block1098 : checkBlock 1098 [
    2, 3, 137, 5, 95, 7, 103, 72, 10, 100, 12, 18, 32, 33, 170, 17,
    18, 213, 25, 110, 40, 23, 87, 25, 135, 1, 2, 3, 30, 5, 32, 7,
    52, 40, 10, 100, 12, 172, 40, 220, 1, 1, 2, 3, 5, 5, 7, 7] = true := by
  decide +kernel

private theorem block1146 : checkBlock 1146 [
    110, 10, 10, 12, 12, 175, 1, 2, 3, 17, 5, 170, 7, 172, 23, 10,
    1, 2, 3, 87, 5, 1, 2, 3, 32, 5, 270, 7, 1, 2, 3, 40,
    5, 18, 7, 30, 45, 10, 18, 12, 25, 270, 110, 23, 17, 18, 70, 32] = true := by
  decide +kernel

private theorem block1194 : checkBlock 1194 [
    33, 58, 23, 325, 25, 33, 213, 40, 1, 2, 3, 32, 5, 70, 1, 2,
    3, 10, 5, 12, 7, 77, 138, 10, 17, 12, 47, 70, 100, 72, 17, 18,
    25, 220, 77, 107, 23, 30, 25, 32, 33, 248, 70, 30, 72, 32, 33, 40] = true := by
  decide +kernel

private theorem block1242 : checkBlock 1242 [
    325, 70, 107, 38, 45, 1, 2, 3, 77, 5, 45, 7, 47, 177, 10, 1,
    2, 3, 87, 5, 390, 1, 2, 3, 10, 5, 1, 2, 3, 25, 5, 17,
    1, 2, 3, 10, 5, 1, 2, 3, 1, 2, 1, 2, 3, 25, 1, 2] = true := by
  decide +kernel

private theorem block1290 : checkBlock 1290 [
    3, 10, 5, 1, 2, 3, 18, 5, 17, 1, 2, 3, 10, 5, 12, 7,
    23, 40, 10, 17, 12, 30, 25, 1, 1, 2, 3, 5, 5, 7, 7, 23,
    10, 1, 2, 3, 45, 5, 30, 7, 17, 18, 10, 52, 12, 23, 23, 25] = true := by
  decide +kernel

private theorem block1338 : checkBlock 1338 [
    25, 17, 18, 58, 30, 30, 32, 23, 33, 25, 70, 1, 2, 3, 30, 5,
    32, 7, 58, 45, 10, 47, 12, 270, 1, 2, 3, 17, 5, 45, 7, 47,
    58, 10, 110, 1, 2, 3, 95, 5, 17, 1, 2, 3, 1, 1, 2, 3] = true := by
  decide +kernel

private theorem block1386 : checkBlock 1386 [
    5, 5, 7, 7, 12, 10, 10, 12, 12, 17, 18, 25, 17, 17, 18, 23,
    30, 25, 1, 2, 3, 25, 1, 2, 3, 30, 5, 10, 7, 12, 38, 10,
    40, 12, 17, 18, 40, 45, 1, 2, 3, 45, 5, 47, 7, 70, 25, 10] = true := by
  decide +kernel

private theorem block1434 : checkBlock 1434 [
    52, 12, 33, 30, 1, 2, 3, 18, 5, 40, 7, 38, 23, 1, 2, 1,
    2, 3, 45, 5, 17, 7, 10, 1, 2, 3, 12, 5, 25, 7, 1, 2,
    3, 30, 1, 2, 3, 23, 5, 10, 7, 12, 30, 10, 1, 2, 3, 18] = true := by
  decide +kernel

private theorem block1482 : checkBlock 1482 [
    5, 135, 7, 18, 23, 10, 25, 1, 2, 3, 25, 5, 17, 7, 33, 30,
    10, 32, 12, 38, 1, 2, 3, 17, 5, 30, 7, 32, 33, 10, 45, 12,
    47, 38, 70, 40, 17, 18, 32, 33, 45, 1, 2, 3, 25, 1, 2, 3] = true := by
  decide +kernel

private theorem block1530 : checkBlock 1530 [
    107, 5, 10, 7, 1, 2, 3, 70, 5, 17, 7, 40, 135, 10, 18, 12,
    45, 1, 2, 3, 17, 5, 30, 7, 1, 2, 3, 1, 2, 3, 7, 5,
    40, 7, 18, 12, 10, 45, 12, 23, 17, 18, 95, 1, 2, 3, 23, 5] = true := by
  decide +kernel

private theorem block1578 : checkBlock 1578 [
    1, 2, 3, 25, 5, 30, 7, 32, 30, 10, 32, 12, 18, 38, 1, 2,
    3, 18, 5, 25, 7, 77, 23, 10, 25, 12, 1, 2, 3, 30, 5, 18,
    7, 58, 40, 10, 23, 12, 25, 40, 72, 47, 17, 18, 45, 32, 1, 2] = true := by
  decide +kernel

private theorem block1626 : checkBlock 1626 [
    3, 220, 5, 38, 7, 40, 1, 2, 3, 12, 5, 170, 7, 1, 2, 3,
    70, 5, 72, 7, 23, 70, 1, 2, 3, 95, 5, 30, 7, 17, 18, 10,
    170, 12, 107, 23, 455, 25, 17, 18, 110, 95, 30, 38, 23, 33, 25, 70] = true := by
  decide +kernel

private theorem block1674 : checkBlock 1674 [
    313, 52, 38, 30, 40, 32, 33, 58, 110, 45, 1, 2, 3, 40, 5, 58,
    7, 100, 45, 10, 1, 2, 3, 1, 2, 3, 7, 5, 390, 7, 182, 12,
    10, 135, 1, 2, 3, 18, 1, 2, 3, 32, 5, 10, 7, 12, 143, 10] = true := by
  decide +kernel

private theorem block1722 : checkBlock 1722 [
    455, 1, 2, 3, 30, 5, 17, 7, 23, 38, 10, 40, 12, 52, 25, 30,
    45, 1, 2, 3, 95, 1, 1, 2, 3, 5, 5, 7, 7, 40, 10, 10,
    12, 12, 18, 110, 47, 17, 17, 18, 40, 25, 192, 23, 23, 1, 2, 3] = true := by
  decide +kernel

private theorem block1770 : checkBlock 1770 [
    32, 5, 1, 2, 3, 32, 5, 70, 1, 2, 3, 10, 1, 2, 3, 47,
    5, 10, 7, 1, 2, 3, 70, 5, 17, 7, 25, 220, 10, 18, 12, 30,
    25, 32, 23, 17, 18, 30, 70, 32, 33, 23, 70, 25, 33, 38, 45, 40] = true := by
  decide +kernel

private theorem block1818 : checkBlock 1818 [
    30, 38, 32, 33, 45, 52, 47, 87, 38, 390, 40, 52, 87, 135, 110, 45,
    138, 47, 70, 95, 72, 58, 52, 70, 100, 72, 137, 103, 58, 70, 1, 2,
    3, 70, 5, 1, 2, 3, 355, 5, 70, 7, 72, 95, 10, 1, 2, 3] = true := by
  decide +kernel

private theorem block1866 : checkBlock 1866 [
    95, 5, 87, 7, 18, 100, 10, 107, 1, 2, 3, 1, 2, 3, 7, 5,
    30, 7, 32, 12, 10, 1, 2, 3, 17, 5, 30, 7, 18, 33, 10, 45,
    12, 23, 38, 25, 40, 17, 18, 32, 30, 45, 1, 2, 3, 25, 1, 2] = true := by
  decide +kernel

private theorem block1914 : checkBlock 1914 [
    3, 138, 5, 10, 7, 12, 47, 10, 70, 12, 17, 18, 40, 205, 17, 18,
    23, 45, 25, 1, 2, 3, 25, 1, 2, 3, 33, 5, 10, 7, 12, 38,
    10, 1, 2, 3, 18, 5, 45, 7, 18, 23, 10, 25, 12, 23, 87, 25] = true := by
  decide +kernel

private theorem block1962 : checkBlock 1962 [
    30, 17, 1, 2, 3, 390, 5, 23, 7, 25, 1, 2, 3, 12, 5, 45,
    1, 2, 3, 10, 5, 12, 7, 138, 23, 10, 1, 2, 3, 45, 5, 30,
    7, 18, 25, 10, 52, 12, 23, 30, 1, 2, 3, 18, 5, 1, 2, 3] = true := by
  decide +kernel

private theorem block2010 : checkBlock 2010 [
    23, 5, 25, 7, 103, 38, 10, 1, 2, 1, 2, 3, 45, 5, 18, 7,
    10, 1, 2, 3, 12, 5, 45, 7, 18, 17, 10, 175, 12, 23, 77, 23,
    110, 17, 18, 58, 30, 1, 2, 3, 32, 5, 205, 7, 38, 182, 10, 70] = true := by
  decide +kernel

private theorem block2058 : checkBlock 2058 [
    1, 2, 3, 45, 5, 1, 2, 3, 40, 5, 52, 1, 2, 3, 10, 1,
    2, 3, 30, 5, 10, 7, 12, 110, 1, 2, 3, 17, 5, 25, 7, 17,
    18, 10, 30, 12, 32, 23, 70, 25, 17, 18, 32, 33, 30, 77, 23, 33] = true := by
  decide +kernel

private theorem block2106 : checkBlock 2106 [
    25, 1, 2, 3, 38, 5, 40, 7, 33, 47, 10, 45, 12, 38, 52, 40,
    135, 17, 1, 2, 3, 70, 5, 23, 7, 25, 70, 10, 72, 12, 30, 205,
    32, 33, 17, 18, 70, 137, 38, 77, 23, 170, 25, 1, 2, 3, 1, 2] = true := by
  decide +kernel

private theorem block2154 : checkBlock 2154 [
    1, 2, 3, 95, 5, 87, 7, 10, 100, 10, 1, 2, 3, 95, 1, 2,
    3, 18, 5, 1, 2, 3, 23, 5, 25, 7, 17, 18, 10, 30, 1, 2,
    3, 325, 5, 17, 7, 38, 1, 2, 1, 2, 3, 25, 1, 2, 3, 10] = true := by
  decide +kernel

private theorem block2202 : checkBlock 2202 [
    5, 10, 7, 12, 23, 10, 17, 12, 17, 18, 40, 30, 17, 18, 23, 45,
    25, 1, 2, 3, 1, 2, 3, 7, 5, 30, 7, 32, 12, 10, 170, 12,
    172, 17, 18, 1, 2, 3, 47, 5, 45, 7, 23, 52, 10, 175, 12, 52] = true := by
  decide +kernel

private theorem block2250 : checkBlock 2250 [
    32, 30, 390, 17, 18, 58, 38, 270, 40, 23, 77, 25, 95, 45, 192, 47,
    30, 70, 32, 33, 52, 270, 100, 52, 38, 103, 40, 110, 87, 58, 87, 45,
    1, 1, 2, 3, 5, 5, 7, 7, 72, 10, 10, 12, 1, 2, 3, 100] = true := by
  decide +kernel

private theorem block2298 : checkBlock 2298 [
    5, 17, 7, 110, 135, 10, 23, 12, 25, 25, 72, 137, 17, 18, 30, 1,
    1, 2, 3, 5, 1, 2, 3, 40, 5, 10, 7, 12, 33, 10, 1, 2,
    3, 18, 5, 40, 7, 18, 23, 10, 25, 1, 2, 3, 25, 5, 17, 7] = true := by
  decide +kernel

private theorem block2346 : checkBlock 2346 [
    33, 30, 1, 2, 3, 38, 5, 40, 7, 17, 18, 10, 45, 1, 2, 3,
    45, 1, 2, 3, 175, 5, 10, 7, 12, 33, 10, 137, 12, 17, 18, 30,
    40, 17, 18, 23, 70, 25, 72, 23, 238, 25, 1, 2, 3, 33, 5, 100] = true := by
  decide +kernel

private theorem block2394 : checkBlock 2394 [
    7, 33, 38, 10, 40, 12, 38, 238, 1, 2, 1, 2, 3, 45, 5, 47,
    7, 10, 25, 10, 52, 12, 58, 30, 17, 18, 17, 18, 95, 1, 2, 3,
    23, 1, 2, 3, 72, 5, 10, 7, 12, 32, 10, 110, 12, 1, 2, 3] = true := by
  decide +kernel

private theorem block2442 : checkBlock 2442 [
    95, 1, 2, 3, 45, 5, 10, 7, 12, 25, 10, 1, 2, 3, 18, 1,
    2, 3, 18, 5, 1, 2, 1, 2, 3, 25, 5, 17, 7, 10, 1, 2,
    3, 12, 5, 25, 7, 18, 17, 10, 1, 2, 3, 33, 5, 45, 7, 18] = true := by
  decide +kernel

private theorem block2490 : checkBlock 2490 [
    38, 10, 1, 2, 3, 32, 5, 45, 7, 18, 58, 10, 175, 1, 2, 3,
    25, 5, 17, 7, 47, 30, 10, 1, 2, 3, 25, 5, 47, 7, 18, 30,
    10, 32, 12, 23, 45, 25, 47, 17, 18, 40, 30, 52, 32, 23, 45, 25] = true := by
  decide +kernel

private theorem block2538 : checkBlock 2538 [
    47, 58, 38, 70, 30, 52, 1, 2, 3, 45, 5, 47, 7, 70, 40, 10,
    52, 12, 95, 45, 77, 47, 17, 18, 110, 1, 2, 3, 23, 5, 25, 7,
    58, 100, 10, 30, 1, 2, 3, 135, 5, 17, 7, 38, 70, 1, 2, 3] = true := by
  decide +kernel

private theorem block2586 : checkBlock 2586 [
    95, 5, 45, 7, 17, 18, 10, 137, 12, 33, 23, 95, 25, 17, 18, 58,
    40, 30, 143, 23, 33, 25, 1, 2, 3, 38, 1, 2, 1, 2, 3, 10,
    5, 12, 7, 10, 1, 1, 2, 3, 5, 5, 7, 7, 17, 10, 1, 2] = true := by
  decide +kernel

private theorem block2634 : checkBlock 2634 [
    3, 172, 5, 30, 7, 17, 18, 10, 220, 12, 23, 23, 25, 1, 2, 3,
    77, 5, 30, 7, 1, 2, 3, 95, 5, 38, 7, 30, 40, 10, 18, 12,
    45, 45, 47, 23, 17, 18, 110, 52, 52, 313, 23, 1, 1, 1, 2, 3] = true := by
  decide +kernel

private theorem block2682 : checkBlock 2682 [
    1, 2, 3, 7, 5, 10, 7, 12, 12, 10, 70, 12, 17, 17, 18, 135,
    1, 1, 2, 3, 5, 5, 7, 7, 25, 10, 10, 1, 2, 3, 270, 5,
    17, 7, 18, 40, 10, 38, 12, 23, 25, 25, 47, 17, 18, 30, 30, 32] = true := by
  decide +kernel

private theorem block2730 : checkBlock 2730 [
    32, 23, 110, 25, 58, 38, 38, 1, 2, 3, 32, 5, 1, 2, 3, 47,
    5, 1, 2, 3, 52, 5, 170, 7, 18, 47, 10, 135, 12, 18, 52, 25,
    565, 17, 18, 87, 25, 70, 1, 2, 3, 25, 5, 32, 7, 77, 30, 1] = true := by
  decide +kernel

private theorem block2778 : checkBlock 2778 [
    2, 3, 72, 5, 175, 7, 1, 2, 3, 110, 5, 143, 7, 45, 25, 10,
    1, 2, 3, 30, 5, 23, 7, 18, 220, 10, 58, 12, 23, 40, 25, 33,
    17, 18, 45, 30, 1, 2, 3, 455, 5, 52, 7, 38, 1, 2, 3, 12] = true := by
  decide +kernel

private theorem block2826 : checkBlock 2826 [
    5, 205, 7, 247, 17, 10, 135, 12, 58, 52, 23, 70, 17, 1, 2, 3,
    220, 5, 23, 7, 25, 170, 10, 103, 12, 30, 175, 32, 33, 17, 18, 355,
    45, 38, 47, 23, 95, 25, 242, 52, 45, 100, 1, 2, 3, 33, 5, 52] = true := by
  decide +kernel

private theorem block2874 : checkBlock 2874 [
    7, 177, 38, 10, 40, 12, 87, 135, 205, 45, 17, 18, 103, 1, 2, 3,
    23, 5, 25, 7, 213, 217, 10, 30, 1, 1, 2, 3, 5, 5, 7, 7,
    170, 10, 10, 12, 12, 25, 1, 2, 3, 17, 5, 220, 7, 33, 23, 10] = true := by
  decide +kernel

private theorem block2922 : checkBlock 2922 [
    25, 12, 38, 58, 40, 30, 17, 1, 2, 3, 325, 5, 23, 7, 25, 40,
    1, 2, 3, 30, 5, 32, 7, 17, 18, 10, 110, 12, 52, 23, 390, 25,
    17, 18, 45, 455, 30, 138, 23, 33, 25, 52, 143, 172, 38, 30, 40, 32] = true := by
  decide +kernel

private theorem block2970 : checkBlock 2970 [
    33, 325, 205, 45, 77, 38, 138, 40, 242, 238, 52, 70, 45, 72, 47, 87,
    58, 220, 77, 52, 177, 170, 95, 95, 248, 58, 110, 1, 2, 3, 72, 5,
    135, 7, 107, 77, 10, 70, 1, 2, 3, 100, 5, 17, 7, 87, 270, 10] = true := by
  decide +kernel

private theorem block3018 : checkBlock 3018 [
    107, 12, 182, 25, 1, 2, 3, 18, 5, 465, 7, 33, 23, 10, 25, 12,
    38, 107, 40, 30, 17, 1, 2, 3, 175, 1, 2, 3, 25, 5, 10, 7,
    12, 30, 1, 2, 3, 17, 5, 495, 7, 17, 18, 10, 1, 2, 3, 23] = true := by
  decide +kernel

private theorem block3066 : checkBlock 3066 [
    5, 1, 2, 3, 32, 5, 30, 7, 1, 2, 3, 1, 2, 3, 7, 5,
    40, 7, 18, 12, 10, 1, 2, 3, 17, 5, 325, 7, 18, 312, 10, 655,
    1, 2, 3, 25, 5, 17, 7, 32, 30, 10, 32, 12, 72, 25, 70, 40] = true := by
  decide +kernel

private theorem block3114 : checkBlock 3114 [
    17, 18, 30, 110, 32, 33, 23, 45, 25, 47, 38, 52, 40, 30, 52, 32,
    33, 45, 455, 1, 2, 3, 70, 5, 52, 7, 242, 103, 10, 70, 12, 72,
    70, 565, 72, 17, 18, 100, 110, 1, 2, 3, 70, 5, 72, 7, 87, 95] = true := by
  decide +kernel

private theorem block3162 : checkBlock 3162 [
    10, 77, 12, 33, 100, 70, 95, 1, 2, 3, 40, 5, 77, 7, 100, 25,
    10, 1, 2, 3, 30, 5, 32, 7, 18, 565, 10, 103, 12, 23, 40, 25,
    143, 17, 18, 45, 30, 47, 32, 23, 1, 2, 3, 268, 5, 110, 7, 77] = true := by
  decide +kernel

private theorem block3210 : checkBlock 3210 [
    32, 10, 170, 12, 138, 47, 38, 175, 17, 18, 52, 135, 70, 45, 23, 47,
    25, 95, 177, 77, 52, 30, 1, 2, 3, 103, 5, 1, 1, 1, 2, 3,
    5, 5, 7, 7, 10, 10, 10, 12, 12, 175, 100, 17, 17, 17, 18, 215] = true := by
  decide +kernel

private theorem block3258 : checkBlock 3258 [
    172, 23, 23, 23, 25, 25, 33, 87, 30, 30, 30, 32, 32, 33, 175, 72,
    38, 38, 38, 40, 40, 147, 238, 45, 45, 45, 47, 47, 213, 135, 52, 52,
    52, 205, 355, 217, 1, 2, 3, 675, 5, 147, 7, 70, 170, 10, 103, 12] = true := by
  decide +kernel

private theorem block3306 : checkBlock 3306 [
    70, 70, 70, 72, 17, 18, 215, 77, 77, 77, 23, 220, 25, 268, 247, 143,
    170, 30, 87, 32, 33, 175, 242, 177, 432, 38, 95, 1, 2, 3, 100, 5,
    45, 7, 47, 103, 1, 2, 3, 52, 5, 110, 7, 17, 18, 10, 220, 1] = true := by
  decide +kernel

private theorem block3354 : checkBlock 3354 [
    2, 3, 270, 5, 1, 2, 3, 578, 5, 1, 2, 3, 25, 5, 137, 7,
    18, 30, 10, 32, 12, 18, 138, 25, 147, 17, 18, 40, 25, 147, 32, 23,
    45, 25, 1, 2, 3, 213, 5, 1, 2, 3, 103, 5, 220, 1, 2, 3] = true := by
  decide +kernel

private theorem block3402 : checkBlock 3402 [
    1, 2, 3, 7, 5, 45, 7, 17, 12, 10, 25, 12, 1, 2, 3, 25,
    5, 18, 7, 23, 30, 10, 23, 12, 25, 40, 30, 72, 17, 18, 40, 32,
    33, 103, 23, 45, 25, 38, 147, 40, 110, 30, 52, 32, 33, 95, 47, 87] = true := by
  decide +kernel

private theorem block3450 : checkBlock 3450 [
    52, 38, 95, 40, 217, 103, 58, 70, 1, 1, 2, 3, 5, 5, 7, 7,
    298, 10, 10, 12, 12, 58, 110, 72, 17, 17, 18, 325, 77, 87, 23, 23,
    25, 25, 1, 2, 3, 30, 5, 32, 7, 33, 100, 10, 1, 2, 3, 40] = true := by
  decide +kernel

private theorem block3498 : checkBlock 3498 [
    5, 107, 7, 18, 45, 1, 1, 2, 3, 5, 5, 7, 7, 18, 10, 10,
    12, 12, 23, 385, 25, 17, 17, 18, 135, 30, 1, 2, 3, 25, 5, 72,
    7, 38, 1, 2, 3, 12, 5, 175, 7, 138, 17, 10, 40, 12, 87, 52] = true := by
  decide +kernel

private theorem block3546 : checkBlock 3546 [
    23, 45, 17, 18, 47, 58, 95, 1, 1, 2, 3, 5, 5, 7, 7, 30,
    10, 10, 1, 2, 3, 1, 2, 3, 7, 5, 70, 7, 72, 12, 10, 25,
    12, 77, 17, 18, 1, 2, 1, 2, 3, 1, 2, 3, 7, 5, 40, 7] = true := by
  decide +kernel

private theorem block3594 : checkBlock 3594 [
    1, 2, 3, 45, 5, 18, 7, 18, 100, 1, 2, 3, 23, 5, 25, 7,
    17, 18, 10, 30, 12, 32, 23, 465, 25, 17, 18, 38, 70, 30, 38, 23,
    33, 25, 45, 77, 47, 38, 30, 40, 1, 2, 3, 1, 2, 3, 7, 5] = true := by
  decide +kernel

private theorem block3642 : checkBlock 3642 [
    40, 7, 1, 2, 3, 45, 5, 47, 7, 18, 100, 10, 18, 12, 23, 270,
    25, 23, 17, 18, 110, 30, 312, 32, 23, 800, 25, 33, 77, 38, 1, 2,
    3, 32, 5, 175, 1, 2, 3, 10, 5, 12, 7, 52, 100, 10, 17, 1] = true := by
  decide +kernel

private theorem block3690 : checkBlock 3690 [
    2, 3, 455, 1, 2, 3, 25, 5, 10, 1, 2, 3, 10, 5, 12, 7,
    18, 30, 10, 17, 12, 23, 110, 1, 1, 2, 3, 5, 1, 2, 3, 23,
    5, 10, 7, 12, 38, 10, 30, 12, 17, 18, 40, 45, 17, 18, 23, 25] = true := by
  decide +kernel

private theorem block3738 : checkBlock 3738 [
    25, 47, 23, 70, 25, 30, 32, 32, 33, 30, 77, 32, 33, 38, 40, 40,
    77, 38, 58, 40, 45, 47, 47, 175, 1, 2, 3, 52, 5, 215, 7, 52,
    58, 10, 95, 12, 1, 2, 3, 100, 5, 18, 7, 110, 70, 10, 23, 12] = true := by
  decide +kernel

private theorem block3786 : checkBlock 3786 [
    25, 1, 2, 3, 17, 5, 100, 7, 33, 103, 10, 465, 1, 2, 3, 40,
    1, 2, 3, 32, 5, 10, 7, 12, 177, 10, 95, 12, 17, 18, 30, 100,
    17, 18, 23, 238, 25, 110, 23, 52, 25, 30, 192, 32, 33, 30, 500, 32] = true := by
  decide +kernel

private theorem block3834 : checkBlock 3834 [
    33, 38, 138, 1, 2, 3, 238, 5, 45, 1, 1, 2, 3, 5, 5, 7,
    7, 138, 10, 10, 12, 12, 70, 355, 72, 17, 17, 18, 170, 77, 103, 23,
    23, 1, 2, 3, 172, 5, 30, 7, 32, 32, 10, 325, 12, 298, 38, 38] = true := by
  decide +kernel

private theorem block3882 : checkBlock 3882 [
    40, 1, 2, 3, 100, 5, 45, 7, 47, 25, 10, 107, 12, 52, 30, 100,
    32, 17, 18, 58, 550, 205, 38, 23, 40, 25, 72, 192, 137, 45, 30, 47,
    32, 33, 143, 205, 52, 77, 38, 135, 40, 87, 58, 213, 213, 1, 1, 2] = true := by
  decide +kernel

private theorem block3930 : checkBlock 3930 [
    3, 5, 5, 7, 1, 2, 3, 10, 1, 1, 2, 3, 5, 5, 7, 7,
    103, 10, 10, 12, 12, 18, 25, 87, 17, 17, 18, 30, 1, 2, 3, 23,
    5, 25, 7, 32, 33, 10, 30, 12, 32, 33, 1, 2, 3, 18, 5, 40] = true := by
  decide +kernel

private theorem block3978 : checkBlock 3978 [
    7, 1, 2, 3, 25, 5, 47, 7, 143, 30, 10, 18, 12, 58, 110, 192,
    23, 17, 18, 1, 2, 3, 283] = true := by
  decide +kernel

theorem solve : OMA.R_oeis_a187757_R1_H2_R1.H1 := by
  intro n _ hlo hhi
  by_cases h2490 : n < 2490
  ·
    by_cases h1722 : n < 1722
    ·
      by_cases h1338 : n < 1338
      ·
        by_cases h1146 : n < 1146
        ·
          by_cases h1050 : n < 1050
          ·
            have hc := useBlock block1002 (n - 1002) (by change n - 1002 < 48; omega)
            rwa [show 1002 + (n - 1002) = n by omega] at hc
          ·
            by_cases h1098 : n < 1098
            ·
              have hc := useBlock block1050 (n - 1050) (by change n - 1050 < 48; omega)
              rwa [show 1050 + (n - 1050) = n by omega] at hc
            ·
              have hc := useBlock block1098 (n - 1098) (by change n - 1098 < 48; omega)
              rwa [show 1098 + (n - 1098) = n by omega] at hc
        ·
          by_cases h1242 : n < 1242
          ·
            by_cases h1194 : n < 1194
            ·
              have hc := useBlock block1146 (n - 1146) (by change n - 1146 < 48; omega)
              rwa [show 1146 + (n - 1146) = n by omega] at hc
            ·
              have hc := useBlock block1194 (n - 1194) (by change n - 1194 < 48; omega)
              rwa [show 1194 + (n - 1194) = n by omega] at hc
          ·
            by_cases h1290 : n < 1290
            ·
              have hc := useBlock block1242 (n - 1242) (by change n - 1242 < 48; omega)
              rwa [show 1242 + (n - 1242) = n by omega] at hc
            ·
              have hc := useBlock block1290 (n - 1290) (by change n - 1290 < 48; omega)
              rwa [show 1290 + (n - 1290) = n by omega] at hc
      ·
        by_cases h1530 : n < 1530
        ·
          by_cases h1434 : n < 1434
          ·
            by_cases h1386 : n < 1386
            ·
              have hc := useBlock block1338 (n - 1338) (by change n - 1338 < 48; omega)
              rwa [show 1338 + (n - 1338) = n by omega] at hc
            ·
              have hc := useBlock block1386 (n - 1386) (by change n - 1386 < 48; omega)
              rwa [show 1386 + (n - 1386) = n by omega] at hc
          ·
            by_cases h1482 : n < 1482
            ·
              have hc := useBlock block1434 (n - 1434) (by change n - 1434 < 48; omega)
              rwa [show 1434 + (n - 1434) = n by omega] at hc
            ·
              have hc := useBlock block1482 (n - 1482) (by change n - 1482 < 48; omega)
              rwa [show 1482 + (n - 1482) = n by omega] at hc
        ·
          by_cases h1626 : n < 1626
          ·
            by_cases h1578 : n < 1578
            ·
              have hc := useBlock block1530 (n - 1530) (by change n - 1530 < 48; omega)
              rwa [show 1530 + (n - 1530) = n by omega] at hc
            ·
              have hc := useBlock block1578 (n - 1578) (by change n - 1578 < 48; omega)
              rwa [show 1578 + (n - 1578) = n by omega] at hc
          ·
            by_cases h1674 : n < 1674
            ·
              have hc := useBlock block1626 (n - 1626) (by change n - 1626 < 48; omega)
              rwa [show 1626 + (n - 1626) = n by omega] at hc
            ·
              have hc := useBlock block1674 (n - 1674) (by change n - 1674 < 48; omega)
              rwa [show 1674 + (n - 1674) = n by omega] at hc
    ·
      by_cases h2106 : n < 2106
      ·
        by_cases h1914 : n < 1914
        ·
          by_cases h1818 : n < 1818
          ·
            by_cases h1770 : n < 1770
            ·
              have hc := useBlock block1722 (n - 1722) (by change n - 1722 < 48; omega)
              rwa [show 1722 + (n - 1722) = n by omega] at hc
            ·
              have hc := useBlock block1770 (n - 1770) (by change n - 1770 < 48; omega)
              rwa [show 1770 + (n - 1770) = n by omega] at hc
          ·
            by_cases h1866 : n < 1866
            ·
              have hc := useBlock block1818 (n - 1818) (by change n - 1818 < 48; omega)
              rwa [show 1818 + (n - 1818) = n by omega] at hc
            ·
              have hc := useBlock block1866 (n - 1866) (by change n - 1866 < 48; omega)
              rwa [show 1866 + (n - 1866) = n by omega] at hc
        ·
          by_cases h2010 : n < 2010
          ·
            by_cases h1962 : n < 1962
            ·
              have hc := useBlock block1914 (n - 1914) (by change n - 1914 < 48; omega)
              rwa [show 1914 + (n - 1914) = n by omega] at hc
            ·
              have hc := useBlock block1962 (n - 1962) (by change n - 1962 < 48; omega)
              rwa [show 1962 + (n - 1962) = n by omega] at hc
          ·
            by_cases h2058 : n < 2058
            ·
              have hc := useBlock block2010 (n - 2010) (by change n - 2010 < 48; omega)
              rwa [show 2010 + (n - 2010) = n by omega] at hc
            ·
              have hc := useBlock block2058 (n - 2058) (by change n - 2058 < 48; omega)
              rwa [show 2058 + (n - 2058) = n by omega] at hc
      ·
        by_cases h2298 : n < 2298
        ·
          by_cases h2202 : n < 2202
          ·
            by_cases h2154 : n < 2154
            ·
              have hc := useBlock block2106 (n - 2106) (by change n - 2106 < 48; omega)
              rwa [show 2106 + (n - 2106) = n by omega] at hc
            ·
              have hc := useBlock block2154 (n - 2154) (by change n - 2154 < 48; omega)
              rwa [show 2154 + (n - 2154) = n by omega] at hc
          ·
            by_cases h2250 : n < 2250
            ·
              have hc := useBlock block2202 (n - 2202) (by change n - 2202 < 48; omega)
              rwa [show 2202 + (n - 2202) = n by omega] at hc
            ·
              have hc := useBlock block2250 (n - 2250) (by change n - 2250 < 48; omega)
              rwa [show 2250 + (n - 2250) = n by omega] at hc
        ·
          by_cases h2394 : n < 2394
          ·
            by_cases h2346 : n < 2346
            ·
              have hc := useBlock block2298 (n - 2298) (by change n - 2298 < 48; omega)
              rwa [show 2298 + (n - 2298) = n by omega] at hc
            ·
              have hc := useBlock block2346 (n - 2346) (by change n - 2346 < 48; omega)
              rwa [show 2346 + (n - 2346) = n by omega] at hc
          ·
            by_cases h2442 : n < 2442
            ·
              have hc := useBlock block2394 (n - 2394) (by change n - 2394 < 48; omega)
              rwa [show 2394 + (n - 2394) = n by omega] at hc
            ·
              have hc := useBlock block2442 (n - 2442) (by change n - 2442 < 48; omega)
              rwa [show 2442 + (n - 2442) = n by omega] at hc
  ·
    by_cases h3258 : n < 3258
    ·
      by_cases h2874 : n < 2874
      ·
        by_cases h2682 : n < 2682
        ·
          by_cases h2586 : n < 2586
          ·
            by_cases h2538 : n < 2538
            ·
              have hc := useBlock block2490 (n - 2490) (by change n - 2490 < 48; omega)
              rwa [show 2490 + (n - 2490) = n by omega] at hc
            ·
              have hc := useBlock block2538 (n - 2538) (by change n - 2538 < 48; omega)
              rwa [show 2538 + (n - 2538) = n by omega] at hc
          ·
            by_cases h2634 : n < 2634
            ·
              have hc := useBlock block2586 (n - 2586) (by change n - 2586 < 48; omega)
              rwa [show 2586 + (n - 2586) = n by omega] at hc
            ·
              have hc := useBlock block2634 (n - 2634) (by change n - 2634 < 48; omega)
              rwa [show 2634 + (n - 2634) = n by omega] at hc
        ·
          by_cases h2778 : n < 2778
          ·
            by_cases h2730 : n < 2730
            ·
              have hc := useBlock block2682 (n - 2682) (by change n - 2682 < 48; omega)
              rwa [show 2682 + (n - 2682) = n by omega] at hc
            ·
              have hc := useBlock block2730 (n - 2730) (by change n - 2730 < 48; omega)
              rwa [show 2730 + (n - 2730) = n by omega] at hc
          ·
            by_cases h2826 : n < 2826
            ·
              have hc := useBlock block2778 (n - 2778) (by change n - 2778 < 48; omega)
              rwa [show 2778 + (n - 2778) = n by omega] at hc
            ·
              have hc := useBlock block2826 (n - 2826) (by change n - 2826 < 48; omega)
              rwa [show 2826 + (n - 2826) = n by omega] at hc
      ·
        by_cases h3066 : n < 3066
        ·
          by_cases h2970 : n < 2970
          ·
            by_cases h2922 : n < 2922
            ·
              have hc := useBlock block2874 (n - 2874) (by change n - 2874 < 48; omega)
              rwa [show 2874 + (n - 2874) = n by omega] at hc
            ·
              have hc := useBlock block2922 (n - 2922) (by change n - 2922 < 48; omega)
              rwa [show 2922 + (n - 2922) = n by omega] at hc
          ·
            by_cases h3018 : n < 3018
            ·
              have hc := useBlock block2970 (n - 2970) (by change n - 2970 < 48; omega)
              rwa [show 2970 + (n - 2970) = n by omega] at hc
            ·
              have hc := useBlock block3018 (n - 3018) (by change n - 3018 < 48; omega)
              rwa [show 3018 + (n - 3018) = n by omega] at hc
        ·
          by_cases h3162 : n < 3162
          ·
            by_cases h3114 : n < 3114
            ·
              have hc := useBlock block3066 (n - 3066) (by change n - 3066 < 48; omega)
              rwa [show 3066 + (n - 3066) = n by omega] at hc
            ·
              have hc := useBlock block3114 (n - 3114) (by change n - 3114 < 48; omega)
              rwa [show 3114 + (n - 3114) = n by omega] at hc
          ·
            by_cases h3210 : n < 3210
            ·
              have hc := useBlock block3162 (n - 3162) (by change n - 3162 < 48; omega)
              rwa [show 3162 + (n - 3162) = n by omega] at hc
            ·
              have hc := useBlock block3210 (n - 3210) (by change n - 3210 < 48; omega)
              rwa [show 3210 + (n - 3210) = n by omega] at hc
    ·
      by_cases h3642 : n < 3642
      ·
        by_cases h3450 : n < 3450
        ·
          by_cases h3354 : n < 3354
          ·
            by_cases h3306 : n < 3306
            ·
              have hc := useBlock block3258 (n - 3258) (by change n - 3258 < 48; omega)
              rwa [show 3258 + (n - 3258) = n by omega] at hc
            ·
              have hc := useBlock block3306 (n - 3306) (by change n - 3306 < 48; omega)
              rwa [show 3306 + (n - 3306) = n by omega] at hc
          ·
            by_cases h3402 : n < 3402
            ·
              have hc := useBlock block3354 (n - 3354) (by change n - 3354 < 48; omega)
              rwa [show 3354 + (n - 3354) = n by omega] at hc
            ·
              have hc := useBlock block3402 (n - 3402) (by change n - 3402 < 48; omega)
              rwa [show 3402 + (n - 3402) = n by omega] at hc
        ·
          by_cases h3546 : n < 3546
          ·
            by_cases h3498 : n < 3498
            ·
              have hc := useBlock block3450 (n - 3450) (by change n - 3450 < 48; omega)
              rwa [show 3450 + (n - 3450) = n by omega] at hc
            ·
              have hc := useBlock block3498 (n - 3498) (by change n - 3498 < 48; omega)
              rwa [show 3498 + (n - 3498) = n by omega] at hc
          ·
            by_cases h3594 : n < 3594
            ·
              have hc := useBlock block3546 (n - 3546) (by change n - 3546 < 48; omega)
              rwa [show 3546 + (n - 3546) = n by omega] at hc
            ·
              have hc := useBlock block3594 (n - 3594) (by change n - 3594 < 48; omega)
              rwa [show 3594 + (n - 3594) = n by omega] at hc
      ·
        by_cases h3834 : n < 3834
        ·
          by_cases h3738 : n < 3738
          ·
            by_cases h3690 : n < 3690
            ·
              have hc := useBlock block3642 (n - 3642) (by change n - 3642 < 48; omega)
              rwa [show 3642 + (n - 3642) = n by omega] at hc
            ·
              have hc := useBlock block3690 (n - 3690) (by change n - 3690 < 48; omega)
              rwa [show 3690 + (n - 3690) = n by omega] at hc
          ·
            by_cases h3786 : n < 3786
            ·
              have hc := useBlock block3738 (n - 3738) (by change n - 3738 < 48; omega)
              rwa [show 3738 + (n - 3738) = n by omega] at hc
            ·
              have hc := useBlock block3786 (n - 3786) (by change n - 3786 < 48; omega)
              rwa [show 3786 + (n - 3786) = n by omega] at hc
        ·
          by_cases h3930 : n < 3930
          ·
            by_cases h3882 : n < 3882
            ·
              have hc := useBlock block3834 (n - 3834) (by change n - 3834 < 48; omega)
              rwa [show 3834 + (n - 3834) = n by omega] at hc
            ·
              have hc := useBlock block3882 (n - 3882) (by change n - 3882 < 48; omega)
              rwa [show 3882 + (n - 3882) = n by omega] at hc
          ·
            by_cases h3978 : n < 3978
            ·
              have hc := useBlock block3930 (n - 3930) (by change n - 3930 < 48; omega)
              rwa [show 3930 + (n - 3930) = n by omega] at hc
            ·
              have hc := useBlock block3978 (n - 3978) (by change n - 3978 < 23; omega)
              rwa [show 3978 + (n - 3978) = n by omega] at hc

end OMA.A187757Window

theorem OMA.solution : OMA.R_oeis_a187757_R1_H2_R1.H1 :=
  OMA.A187757Window.solve
