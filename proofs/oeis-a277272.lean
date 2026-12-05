import OMAStatements.S_oeis_a277272

-- Problem: A277272, the conjecture fails: a(95) = 23, and 19 is not among a(1..95).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The first 95 terms are computed step by step, as in the definition: at each step the chosen
k is good and no smaller number is good. sopfr is computed below 160 by trial division
(`facB`), certified against `Nat.primeFactorsList` by the uniqueness of prime factorization.
a(95) = 23 and 19 does not occur among a(1..95). If the sequence were a permutation of the
numbers > 1, then 19 = a(m) for some m > 95, and the primes would not arise in their natural
order (19 < 23 but m > 95). -/

namespace OMA_A277272_Proof

open OMA.S_oeis_a277272

/-- Trial division with fuel. -/
def facAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, n, d =>
    if n < 2 then [] else if n < d * d then [n]
    else if n % d = 0 then d :: facAux fuel (n / d) d else facAux fuel n (d + 1)

def facB (n : ℕ) : List ℕ := facAux (n + 2) n 2

set_option maxRecDepth 100000 in
theorem facB_ok : ∀ k, 2 ≤ k → k < 160 → (facB k).prod = k ∧ ∀ p ∈ facB k, p.Prime := by
  decide +kernel

theorem sopfr_eq (k : ℕ) (h2 : 2 ≤ k) (h : k < 160) : sopfr k = (facB k).sum := by
  have hk := facB_ok k h2 h
  unfold sopfr
  exact ((Nat.primeFactorsList_unique hk.1 hk.2).sum_eq).symm

/-- A decidable form of `Good`, valid below 160. -/
def GoodD (x : ℕ) (used : List ℕ) (k : ℕ) : Prop :=
  2 ≤ k ∧ k ∉ used ∧ 1 < Nat.gcd (facB k).sum (facB x).sum

instance instDecGoodD (x : ℕ) (used : List ℕ) (k : ℕ) : Decidable (GoodD x used k) :=
  inferInstanceAs (Decidable (2 ≤ k ∧ k ∉ used ∧ 1 < Nat.gcd (facB k).sum (facB x).sum))

theorem good_iff (x : ℕ) (used : List ℕ) (k : ℕ) (hx : 2 ≤ x ∧ x < 160) (hk : k < 160) :
    Good x used k ↔ GoodD x used k := by
  unfold Good GoodD
  constructor
  · rintro ⟨h2, hu, hg⟩
    exact ⟨h2, hu, by rwa [sopfr_eq k h2 hk, sopfr_eq x hx.1 hx.2] at hg⟩
  · rintro ⟨h2, hu, hg⟩
    exact ⟨h2, hu, by rwa [sopfr_eq k h2 hk, sopfr_eq x hx.1 hx.2]⟩

open Classical in
theorem step_eq (s : ℕ × List ℕ) (k : ℕ) (hs : 2 ≤ s.1 ∧ s.1 < 160) (hk : k < 160)
    (hp : GoodD s.1 s.2 k) (hlt : ∀ q < k, ¬ GoodD s.1 s.2 q) :
    step s = (k, k :: s.2) := by
  have h : ∃ q, Good s.1 s.2 q := ⟨k, (good_iff _ _ k hs hk).2 hp⟩
  have hf : Nat.find h = k := (Nat.find_eq_iff h).2
    ⟨(good_iff _ _ k hs hk).2 hp,
      fun q hq hg => hlt q hq ((good_iff _ _ q hs (by omega)).1 hg)⟩
  unfold step
  rw [dif_pos h, hf]

theorem st0 : st 0 = (2, [2]) := rfl

/-- The values a(1), ..., a(95) of the sequence. -/
def vals : List ℕ :=
  [2, 4, 8, 3, 9, 14, 20, 24, 26, 5, 6, 21, 15, 16, 18, 25, 30, 32, 33, 7, 10, 12, 38, 27, 35, 36, 39, 42, 44, 46, 51, 49, 50, 55, 57, 11, 28, 40, 45, 48, 54, 62, 60, 64, 65, 66, 69, 13, 22, 56, 63, 74, 68, 70, 72, 77, 78, 81, 84, 85, 87, 91, 86, 92, 95, 93, 17, 52, 88, 99, 145, 98, 100, 94, 115, 102, 106, 105, 110, 111, 112, 114, 116, 119, 120, 121, 123, 128, 122, 124, 125, 126, 130, 129, 23]
/-- The list of earlier terms `[a n, ..., a 1]` before step `n`. -/
def seen (n : ℕ) : List ℕ := (vals.take n).reverse
set_option maxRecDepth 100000 in
@[simp] theorem st1 : st 1 = (4, 4 :: seen 1) := by
  rw [show st 1 = step (st 0) from rfl, st0]
  exact step_eq _ 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st2 : st 2 = (8, 8 :: seen 2) := by
  rw [show st 2 = step (st 1) from rfl, st1]
  exact step_eq _ 8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st3 : st 3 = (3, 3 :: seen 3) := by
  rw [show st 3 = step (st 2) from rfl, st2]
  exact step_eq _ 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st4 : st 4 = (9, 9 :: seen 4) := by
  rw [show st 4 = step (st 3) from rfl, st3]
  exact step_eq _ 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st5 : st 5 = (14, 14 :: seen 5) := by
  rw [show st 5 = step (st 4) from rfl, st4]
  exact step_eq _ 14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st6 : st 6 = (20, 20 :: seen 6) := by
  rw [show st 6 = step (st 5) from rfl, st5]
  exact step_eq _ 20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st7 : st 7 = (24, 24 :: seen 7) := by
  rw [show st 7 = step (st 6) from rfl, st6]
  exact step_eq _ 24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st8 : st 8 = (26, 26 :: seen 8) := by
  rw [show st 8 = step (st 7) from rfl, st7]
  exact step_eq _ 26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st9 : st 9 = (5, 5 :: seen 9) := by
  rw [show st 9 = step (st 8) from rfl, st8]
  exact step_eq _ 5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st10 : st 10 = (6, 6 :: seen 10) := by
  rw [show st 10 = step (st 9) from rfl, st9]
  exact step_eq _ 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st11 : st 11 = (21, 21 :: seen 11) := by
  rw [show st 11 = step (st 10) from rfl, st10]
  exact step_eq _ 21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st12 : st 12 = (15, 15 :: seen 12) := by
  rw [show st 12 = step (st 11) from rfl, st11]
  exact step_eq _ 15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st13 : st 13 = (16, 16 :: seen 13) := by
  rw [show st 13 = step (st 12) from rfl, st12]
  exact step_eq _ 16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st14 : st 14 = (18, 18 :: seen 14) := by
  rw [show st 14 = step (st 13) from rfl, st13]
  exact step_eq _ 18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st15 : st 15 = (25, 25 :: seen 15) := by
  rw [show st 15 = step (st 14) from rfl, st14]
  exact step_eq _ 25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st16 : st 16 = (30, 30 :: seen 16) := by
  rw [show st 16 = step (st 15) from rfl, st15]
  exact step_eq _ 30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st17 : st 17 = (32, 32 :: seen 17) := by
  rw [show st 17 = step (st 16) from rfl, st16]
  exact step_eq _ 32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st18 : st 18 = (33, 33 :: seen 18) := by
  rw [show st 18 = step (st 17) from rfl, st17]
  exact step_eq _ 33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st19 : st 19 = (7, 7 :: seen 19) := by
  rw [show st 19 = step (st 18) from rfl, st18]
  exact step_eq _ 7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st20 : st 20 = (10, 10 :: seen 20) := by
  rw [show st 20 = step (st 19) from rfl, st19]
  exact step_eq _ 10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st21 : st 21 = (12, 12 :: seen 21) := by
  rw [show st 21 = step (st 20) from rfl, st20]
  exact step_eq _ 12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st22 : st 22 = (38, 38 :: seen 22) := by
  rw [show st 22 = step (st 21) from rfl, st21]
  exact step_eq _ 38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st23 : st 23 = (27, 27 :: seen 23) := by
  rw [show st 23 = step (st 22) from rfl, st22]
  exact step_eq _ 27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st24 : st 24 = (35, 35 :: seen 24) := by
  rw [show st 24 = step (st 23) from rfl, st23]
  exact step_eq _ 35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st25 : st 25 = (36, 36 :: seen 25) := by
  rw [show st 25 = step (st 24) from rfl, st24]
  exact step_eq _ 36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st26 : st 26 = (39, 39 :: seen 26) := by
  rw [show st 26 = step (st 25) from rfl, st25]
  exact step_eq _ 39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st27 : st 27 = (42, 42 :: seen 27) := by
  rw [show st 27 = step (st 26) from rfl, st26]
  exact step_eq _ 42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st28 : st 28 = (44, 44 :: seen 28) := by
  rw [show st 28 = step (st 27) from rfl, st27]
  exact step_eq _ 44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st29 : st 29 = (46, 46 :: seen 29) := by
  rw [show st 29 = step (st 28) from rfl, st28]
  exact step_eq _ 46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st30 : st 30 = (51, 51 :: seen 30) := by
  rw [show st 30 = step (st 29) from rfl, st29]
  exact step_eq _ 51 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st31 : st 31 = (49, 49 :: seen 31) := by
  rw [show st 31 = step (st 30) from rfl, st30]
  exact step_eq _ 49 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st32 : st 32 = (50, 50 :: seen 32) := by
  rw [show st 32 = step (st 31) from rfl, st31]
  exact step_eq _ 50 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st33 : st 33 = (55, 55 :: seen 33) := by
  rw [show st 33 = step (st 32) from rfl, st32]
  exact step_eq _ 55 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st34 : st 34 = (57, 57 :: seen 34) := by
  rw [show st 34 = step (st 33) from rfl, st33]
  exact step_eq _ 57 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st35 : st 35 = (11, 11 :: seen 35) := by
  rw [show st 35 = step (st 34) from rfl, st34]
  exact step_eq _ 11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st36 : st 36 = (28, 28 :: seen 36) := by
  rw [show st 36 = step (st 35) from rfl, st35]
  exact step_eq _ 28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st37 : st 37 = (40, 40 :: seen 37) := by
  rw [show st 37 = step (st 36) from rfl, st36]
  exact step_eq _ 40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st38 : st 38 = (45, 45 :: seen 38) := by
  rw [show st 38 = step (st 37) from rfl, st37]
  exact step_eq _ 45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st39 : st 39 = (48, 48 :: seen 39) := by
  rw [show st 39 = step (st 38) from rfl, st38]
  exact step_eq _ 48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st40 : st 40 = (54, 54 :: seen 40) := by
  rw [show st 40 = step (st 39) from rfl, st39]
  exact step_eq _ 54 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st41 : st 41 = (62, 62 :: seen 41) := by
  rw [show st 41 = step (st 40) from rfl, st40]
  exact step_eq _ 62 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st42 : st 42 = (60, 60 :: seen 42) := by
  rw [show st 42 = step (st 41) from rfl, st41]
  exact step_eq _ 60 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st43 : st 43 = (64, 64 :: seen 43) := by
  rw [show st 43 = step (st 42) from rfl, st42]
  exact step_eq _ 64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st44 : st 44 = (65, 65 :: seen 44) := by
  rw [show st 44 = step (st 43) from rfl, st43]
  exact step_eq _ 65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st45 : st 45 = (66, 66 :: seen 45) := by
  rw [show st 45 = step (st 44) from rfl, st44]
  exact step_eq _ 66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st46 : st 46 = (69, 69 :: seen 46) := by
  rw [show st 46 = step (st 45) from rfl, st45]
  exact step_eq _ 69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st47 : st 47 = (13, 13 :: seen 47) := by
  rw [show st 47 = step (st 46) from rfl, st46]
  exact step_eq _ 13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st48 : st 48 = (22, 22 :: seen 48) := by
  rw [show st 48 = step (st 47) from rfl, st47]
  exact step_eq _ 22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st49 : st 49 = (56, 56 :: seen 49) := by
  rw [show st 49 = step (st 48) from rfl, st48]
  exact step_eq _ 56 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st50 : st 50 = (63, 63 :: seen 50) := by
  rw [show st 50 = step (st 49) from rfl, st49]
  exact step_eq _ 63 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st51 : st 51 = (74, 74 :: seen 51) := by
  rw [show st 51 = step (st 50) from rfl, st50]
  exact step_eq _ 74 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st52 : st 52 = (68, 68 :: seen 52) := by
  rw [show st 52 = step (st 51) from rfl, st51]
  exact step_eq _ 68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st53 : st 53 = (70, 70 :: seen 53) := by
  rw [show st 53 = step (st 52) from rfl, st52]
  exact step_eq _ 70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st54 : st 54 = (72, 72 :: seen 54) := by
  rw [show st 54 = step (st 53) from rfl, st53]
  exact step_eq _ 72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st55 : st 55 = (77, 77 :: seen 55) := by
  rw [show st 55 = step (st 54) from rfl, st54]
  exact step_eq _ 77 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st56 : st 56 = (78, 78 :: seen 56) := by
  rw [show st 56 = step (st 55) from rfl, st55]
  exact step_eq _ 78 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st57 : st 57 = (81, 81 :: seen 57) := by
  rw [show st 57 = step (st 56) from rfl, st56]
  exact step_eq _ 81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st58 : st 58 = (84, 84 :: seen 58) := by
  rw [show st 58 = step (st 57) from rfl, st57]
  exact step_eq _ 84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st59 : st 59 = (85, 85 :: seen 59) := by
  rw [show st 59 = step (st 58) from rfl, st58]
  exact step_eq _ 85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st60 : st 60 = (87, 87 :: seen 60) := by
  rw [show st 60 = step (st 59) from rfl, st59]
  exact step_eq _ 87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st61 : st 61 = (91, 91 :: seen 61) := by
  rw [show st 61 = step (st 60) from rfl, st60]
  exact step_eq _ 91 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st62 : st 62 = (86, 86 :: seen 62) := by
  rw [show st 62 = step (st 61) from rfl, st61]
  exact step_eq _ 86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st63 : st 63 = (92, 92 :: seen 63) := by
  rw [show st 63 = step (st 62) from rfl, st62]
  exact step_eq _ 92 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st64 : st 64 = (95, 95 :: seen 64) := by
  rw [show st 64 = step (st 63) from rfl, st63]
  exact step_eq _ 95 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st65 : st 65 = (93, 93 :: seen 65) := by
  rw [show st 65 = step (st 64) from rfl, st64]
  exact step_eq _ 93 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st66 : st 66 = (17, 17 :: seen 66) := by
  rw [show st 66 = step (st 65) from rfl, st65]
  exact step_eq _ 17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st67 : st 67 = (52, 52 :: seen 67) := by
  rw [show st 67 = step (st 66) from rfl, st66]
  exact step_eq _ 52 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st68 : st 68 = (88, 88 :: seen 68) := by
  rw [show st 68 = step (st 67) from rfl, st67]
  exact step_eq _ 88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st69 : st 69 = (99, 99 :: seen 69) := by
  rw [show st 69 = step (st 68) from rfl, st68]
  exact step_eq _ 99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st70 : st 70 = (145, 145 :: seen 70) := by
  rw [show st 70 = step (st 69) from rfl, st69]
  exact step_eq _ 145 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st71 : st 71 = (98, 98 :: seen 71) := by
  rw [show st 71 = step (st 70) from rfl, st70]
  exact step_eq _ 98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st72 : st 72 = (100, 100 :: seen 72) := by
  rw [show st 72 = step (st 71) from rfl, st71]
  exact step_eq _ 100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st73 : st 73 = (94, 94 :: seen 73) := by
  rw [show st 73 = step (st 72) from rfl, st72]
  exact step_eq _ 94 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st74 : st 74 = (115, 115 :: seen 74) := by
  rw [show st 74 = step (st 73) from rfl, st73]
  exact step_eq _ 115 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st75 : st 75 = (102, 102 :: seen 75) := by
  rw [show st 75 = step (st 74) from rfl, st74]
  exact step_eq _ 102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st76 : st 76 = (106, 106 :: seen 76) := by
  rw [show st 76 = step (st 75) from rfl, st75]
  exact step_eq _ 106 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st77 : st 77 = (105, 105 :: seen 77) := by
  rw [show st 77 = step (st 76) from rfl, st76]
  exact step_eq _ 105 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st78 : st 78 = (110, 110 :: seen 78) := by
  rw [show st 78 = step (st 77) from rfl, st77]
  exact step_eq _ 110 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st79 : st 79 = (111, 111 :: seen 79) := by
  rw [show st 79 = step (st 78) from rfl, st78]
  exact step_eq _ 111 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st80 : st 80 = (112, 112 :: seen 80) := by
  rw [show st 80 = step (st 79) from rfl, st79]
  exact step_eq _ 112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st81 : st 81 = (114, 114 :: seen 81) := by
  rw [show st 81 = step (st 80) from rfl, st80]
  exact step_eq _ 114 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st82 : st 82 = (116, 116 :: seen 82) := by
  rw [show st 82 = step (st 81) from rfl, st81]
  exact step_eq _ 116 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st83 : st 83 = (119, 119 :: seen 83) := by
  rw [show st 83 = step (st 82) from rfl, st82]
  exact step_eq _ 119 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st84 : st 84 = (120, 120 :: seen 84) := by
  rw [show st 84 = step (st 83) from rfl, st83]
  exact step_eq _ 120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st85 : st 85 = (121, 121 :: seen 85) := by
  rw [show st 85 = step (st 84) from rfl, st84]
  exact step_eq _ 121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st86 : st 86 = (123, 123 :: seen 86) := by
  rw [show st 86 = step (st 85) from rfl, st85]
  exact step_eq _ 123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st87 : st 87 = (128, 128 :: seen 87) := by
  rw [show st 87 = step (st 86) from rfl, st86]
  exact step_eq _ 128 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st88 : st 88 = (122, 122 :: seen 88) := by
  rw [show st 88 = step (st 87) from rfl, st87]
  exact step_eq _ 122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st89 : st 89 = (124, 124 :: seen 89) := by
  rw [show st 89 = step (st 88) from rfl, st88]
  exact step_eq _ 124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st90 : st 90 = (125, 125 :: seen 90) := by
  rw [show st 90 = step (st 89) from rfl, st89]
  exact step_eq _ 125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st91 : st 91 = (126, 126 :: seen 91) := by
  rw [show st 91 = step (st 90) from rfl, st90]
  exact step_eq _ 126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st92 : st 92 = (130, 130 :: seen 92) := by
  rw [show st 92 = step (st 91) from rfl, st91]
  exact step_eq _ 130 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st93 : st 93 = (129, 129 :: seen 93) := by
  rw [show st 93 = step (st 92) from rfl, st92]
  exact step_eq _ 129 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
@[simp] theorem st94 : st 94 = (23, 23 :: seen 94) := by
  rw [show st 94 = step (st 93) from rfl, st93]
  exact step_eq _ 23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem not19 : ∀ n, 1 ≤ n → n ≤ 95 → a n ≠ 19 := by
  intro n h1 h2
  have key : ∀ j ≤ 94, (st j).1 ≠ 19 := by
    intro j hj
    interval_cases j
    all_goals simp
    all_goals decide
  exact key (n - 1) (by omega)

theorem a95 : a 95 = 23 := by
  show (st 94).1 = 23
  rw [st94]

end OMA_A277272_Proof

open OMA.S_oeis_a277272 OMA_A277272_Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277272.main) := by
  rintro ⟨⟨-, -, hsurj⟩, hord, -⟩
  obtain ⟨m, hm1, hm⟩ := hsurj 19 (by norm_num)
  by_cases hle : m ≤ 95
  · exact not19 m hm1 hle hm
  · have h := hord m 95 hm1 (by norm_num) (by rw [hm]; norm_num) (by rw [a95]; norm_num)
      (by rw [hm, a95]; norm_num)
    omega
