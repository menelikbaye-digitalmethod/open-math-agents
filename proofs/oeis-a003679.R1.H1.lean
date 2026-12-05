import OMAReductions.R_oeis_a003679_R1

/-!
# A003679, the finite part: exactly 210 exceptions up to 33066

With `v` the pentagonal numbers `pent k` for `k ≤ 181` (all those at most `33066`), the sumset
`v + v + v` is encoded as a bit mask: `P1` has the bits of `v`, and `P2`, `P3` are unions of
copies of `P1`, `P2` shifted by every `pent k`, so bit `n` of `P3` is set exactly when
`n ∈ v + v + v` (`mem_vvv`). Two kernel evaluations of big natural number operations then show
that the 210 listed values `ex` together with `P3` cover every `1 ≤ n ≤ 33066` (`chk1`) and that
no listed value is a bit of `P3` (`chk2`). Hence `Icc 1 33066 \ (v + v + v)` is the list `ex`,
which has 210 distinct elements and contains `33066`.
-/

namespace OMA.A003679H1
open OMA.S_oeis_a003679
open scoped Pointwise

def ex : List ℕ := [4, 8, 9, 16, 19, 20, 21, 26, 30, 31, 33, 38, 42, 43, 50, 54, 55, 60, 65, 67, 77, 81, 84, 88, 89, 90, 96, 99, 100, 101, 111, 112, 113, 120, 125, 131, 135, 138, 142, 154, 159, 160, 166, 170, 171, 183, 195, 204, 205, 207, 217, 224, 225, 226, 229, 230, 236, 240, 241, 243, 255, 265, 275, 277, 286, 306, 308, 345, 346, 348, 359, 371, 375, 383, 395, 396, 402, 417, 418, 429, 436, 440, 441, 450, 453, 486, 491, 520, 523, 525, 536, 551, 558, 561, 573, 597, 615, 619, 631, 643, 648, 655, 680, 681, 690, 696, 701, 761, 810, 840, 843, 846, 890, 894, 905, 906, 951, 975, 985, 987, 1056, 1059, 1095, 1110, 1125, 1165, 1200, 1222, 1251, 1265, 1321, 1381, 1395, 1413, 1416, 1425, 1441, 1463, 1536, 1551, 1563, 1600, 1621, 1676, 1686, 1698, 1737, 1749, 1771, 1776, 1836, 1840, 1866, 1911, 1935, 1975, 2025, 2033, 2073, 2126, 2130, 2221, 2310, 2361, 2398, 2448, 2487, 2505, 2580, 2706, 2736, 2841, 2861, 2910, 2985, 2991, 3010, 3171, 3201, 3210, 3480, 3618, 3801, 3831, 3861, 3948, 4061, 4191, 4300, 4380, 4601, 4776, 4876, 5118, 5341, 5346, 5715, 5829, 6075, 6096, 6225, 6430, 6600, 8055, 8691, 10911, 15216, 18750, 20250, 33066]

def bmask (L : List ℕ) (f : ℕ → ℕ) : ℕ := L.foldr (fun k acc => acc ||| 2 ^ f k) 0

def smask (L : List ℕ) (f : ℕ → ℕ) (M : ℕ) : ℕ := L.foldr (fun k acc => acc ||| M <<< f k) 0

def P1 : ℕ := bmask (List.range 182) pent
def P2 : ℕ := smask (List.range 182) pent P1
def P3 : ℕ := smask (List.range 182) pent P2
def EM : ℕ := bmask ex id

set_option maxRecDepth 100000 in
theorem chk1 : ((P3 ||| EM) >>> 1) % 2 ^ 33066 = 2 ^ 33066 - 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk2 : P3 &&& EM = 0 := by decide +kernel

theorem card_ex : ex.toFinset.card = 210 := by decide +kernel

theorem ex_range : ∀ k ∈ ex, 1 ≤ k ∧ k ≤ 33066 := by decide +kernel

theorem sq : (33066:ℕ).sqrt = 181 := by decide +kernel

theorem bmask_bit (f : ℕ → ℕ) (n : ℕ) : ∀ L : List ℕ,
    (bmask L f).testBit n = true ↔ ∃ k ∈ L, f k = n
  | [] => by simp [bmask]
  | a :: L => by
    have e : bmask (a :: L) f = bmask L f ||| 2 ^ f a := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, bmask_bit f n L]
    simp only [List.mem_cons, decide_eq_true_eq]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, Or.inr hk, h⟩
      · exact ⟨a, Or.inl rfl, h⟩
    · rintro ⟨k, rfl | hk, h⟩
      · exact Or.inr h
      · exact Or.inl ⟨k, hk, h⟩

theorem smask_bit (f : ℕ → ℕ) (M n : ℕ) : ∀ L : List ℕ,
    (smask L f M).testBit n = true ↔ ∃ k ∈ L, f k ≤ n ∧ M.testBit (n - f k) = true
  | [] => by simp [smask]
  | a :: L => by
    have e : smask (a :: L) f M = smask L f M ||| M <<< f a := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, smask_bit f M n L]
    simp only [List.mem_cons]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, Or.inr hk, h⟩
      · exact ⟨a, Or.inl rfl, h⟩
    · rintro ⟨k, rfl | hk, h⟩
      · exact Or.inr h
      · exact Or.inl ⟨k, hk, h⟩

theorem mem_v (x : ℕ) : x ∈ (Finset.range 182).image pent ↔ ∃ k ∈ List.range 182, pent k = x := by
  simp [List.mem_range]

theorem mem_vvv (n : ℕ) :
    n ∈ (Finset.range 182).image pent + (Finset.range 182).image pent +
      (Finset.range 182).image pent ↔ P3.testBit n = true := by
  rw [P3, smask_bit, Finset.mem_add]
  simp only [P2, smask_bit, P1, bmask_bit, Finset.mem_add, mem_v]
  constructor
  · rintro ⟨u, ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩, w, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, by omega, b, hb, by omega, a, ha, by omega⟩
  · rintro ⟨c, hc, h1, b, hb, h2, a, ha, h3⟩
    exact ⟨pent a + pent b, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, pent c, ⟨c, hc, rfl⟩, by omega⟩

theorem bits_of_eq {X lo n : ℕ} (h : (X >>> lo) % 2 ^ n = 2 ^ n - 1) {j : ℕ} (hj : j < n) :
    X.testBit (lo + j) = true := by
  have h' : ((X >>> lo) % 2 ^ n).testBit j = (2 ^ n - 1).testBit j := by rw [h]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at h'
  simpa [hj] using h'

theorem key : Finset.Icc 1 33066 \ ((Finset.range 182).image pent + (Finset.range 182).image pent +
      (Finset.range 182).image pent) = ex.toFinset := by
  ext n
  rw [Finset.mem_sdiff, Finset.mem_Icc, mem_vvv, List.mem_toFinset]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = 1 + j := ⟨n - 1, by omega⟩
    have hb := bits_of_eq chk1 (show j < 33066 by omega)
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact absurd hb h3
    · obtain ⟨k, hk, he⟩ := (bmask_bit id _ ex).mp hb
      simpa [← he] using hk
  · intro hn
    refine ⟨ex_range n hn, ?_⟩
    have hE : EM.testBit n = true := (bmask_bit id n ex).mpr ⟨n, hn, rfl⟩
    have h0 : (P3 &&& EM).testBit n = false := by rw [chk2]; exact Nat.zero_testBit n
    rw [Nat.testBit_and, hE, Bool.and_true] at h0
    simp [h0]

end OMA.A003679H1

theorem OMA.solution : OMA.R_oeis_a003679_R1.H1 := by
  unfold OMA.R_oeis_a003679_R1.H1
  simp only [OMA.A003679H1.sq]
  rw [OMA.A003679H1.key]
  refine ⟨OMA.A003679H1.card_ex, ?_⟩
  rw [List.mem_toFinset]
  decide +kernel
