import OMAStatements.S_oeis_a069360

-- Reduction oeis-a069360.R1 of A069360: Number of prime pairs (p,q), p <= q, such that (p+q)/2 = 2*n.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A069360: the verified initial range, and the Goldbach tail split by parity

`a n` counts the prime pairs `p <= q` with `p + q = 4 * n`. The claim `a n > 0` for every `n >= 1`
is the binary Goldbach conjecture restricted to multiples of 4: no unconditional proof is known.

This reduction:

* proves the whole claim for `1 <= n <= 2000` inside the Lean kernel. For each `n` a witness pair
  `(p, q)` with `p <= q` prime and `p + q = 4 * n` is checked by `norm_num`, and the pair is placed
  in the filtered product with the lemma `a_pos_of`. The largest witness used is `q = 7993`.
* leaves `H1`: the claim for even `n > 2000`, and `H2`: the claim for odd `n > 2000`. Together with the
  verified range these cover every `n >= 1` by `Nat.mod_two_eq_zero_or_one`.
-/

namespace OMA.R_oeis_a069360_R1

open Finset

/-- A prime pair with `p + q = 4 * n` makes `a n` positive. -/
lemma a_pos_of {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hsum : p + q = 4 * n) : 0 < OMA.S_oeis_a069360.a n := by
  rw [OMA.S_oeis_a069360.a]
  refine Finset.card_pos.mpr ⟨(p, q), ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
  exact ⟨hp, hq, hpq, hsum⟩

lemma a_pos_1 : 0 < OMA.S_oeis_a069360.a 1 := by
  refine a_pos_of (p := 2) (q := 2) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_2 : 0 < OMA.S_oeis_a069360.a 2 := by
  refine a_pos_of (p := 3) (q := 5) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_3 : 0 < OMA.S_oeis_a069360.a 3 := by
  refine a_pos_of (p := 5) (q := 7) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_4 : 0 < OMA.S_oeis_a069360.a 4 := by
  refine a_pos_of (p := 3) (q := 13) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_5 : 0 < OMA.S_oeis_a069360.a 5 := by
  refine a_pos_of (p := 3) (q := 17) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_6 : 0 < OMA.S_oeis_a069360.a 6 := by
  refine a_pos_of (p := 5) (q := 19) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_7 : 0 < OMA.S_oeis_a069360.a 7 := by
  refine a_pos_of (p := 5) (q := 23) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_8 : 0 < OMA.S_oeis_a069360.a 8 := by
  refine a_pos_of (p := 3) (q := 29) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_9 : 0 < OMA.S_oeis_a069360.a 9 := by
  refine a_pos_of (p := 5) (q := 31) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_10 : 0 < OMA.S_oeis_a069360.a 10 := by
  refine a_pos_of (p := 3) (q := 37) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_11 : 0 < OMA.S_oeis_a069360.a 11 := by
  refine a_pos_of (p := 3) (q := 41) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_12 : 0 < OMA.S_oeis_a069360.a 12 := by
  refine a_pos_of (p := 5) (q := 43) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_13 : 0 < OMA.S_oeis_a069360.a 13 := by
  refine a_pos_of (p := 5) (q := 47) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_14 : 0 < OMA.S_oeis_a069360.a 14 := by
  refine a_pos_of (p := 3) (q := 53) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_15 : 0 < OMA.S_oeis_a069360.a 15 := by
  refine a_pos_of (p := 7) (q := 53) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_16 : 0 < OMA.S_oeis_a069360.a 16 := by
  refine a_pos_of (p := 3) (q := 61) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_17 : 0 < OMA.S_oeis_a069360.a 17 := by
  refine a_pos_of (p := 7) (q := 61) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_18 : 0 < OMA.S_oeis_a069360.a 18 := by
  refine a_pos_of (p := 5) (q := 67) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_19 : 0 < OMA.S_oeis_a069360.a 19 := by
  refine a_pos_of (p := 3) (q := 73) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_20 : 0 < OMA.S_oeis_a069360.a 20 := by
  refine a_pos_of (p := 7) (q := 73) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_21 : 0 < OMA.S_oeis_a069360.a 21 := by
  refine a_pos_of (p := 5) (q := 79) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_22 : 0 < OMA.S_oeis_a069360.a 22 := by
  refine a_pos_of (p := 5) (q := 83) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_23 : 0 < OMA.S_oeis_a069360.a 23 := by
  refine a_pos_of (p := 3) (q := 89) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_24 : 0 < OMA.S_oeis_a069360.a 24 := by
  refine a_pos_of (p := 7) (q := 89) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_25 : 0 < OMA.S_oeis_a069360.a 25 := by
  refine a_pos_of (p := 3) (q := 97) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_26 : 0 < OMA.S_oeis_a069360.a 26 := by
  refine a_pos_of (p := 3) (q := 101) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_27 : 0 < OMA.S_oeis_a069360.a 27 := by
  refine a_pos_of (p := 5) (q := 103) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_28 : 0 < OMA.S_oeis_a069360.a 28 := by
  refine a_pos_of (p := 3) (q := 109) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_29 : 0 < OMA.S_oeis_a069360.a 29 := by
  refine a_pos_of (p := 3) (q := 113) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_30 : 0 < OMA.S_oeis_a069360.a 30 := by
  refine a_pos_of (p := 7) (q := 113) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_31 : 0 < OMA.S_oeis_a069360.a 31 := by
  refine a_pos_of (p := 11) (q := 113) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_32 : 0 < OMA.S_oeis_a069360.a 32 := by
  refine a_pos_of (p := 19) (q := 109) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_33 : 0 < OMA.S_oeis_a069360.a 33 := by
  refine a_pos_of (p := 5) (q := 127) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_34 : 0 < OMA.S_oeis_a069360.a 34 := by
  refine a_pos_of (p := 5) (q := 131) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_35 : 0 < OMA.S_oeis_a069360.a 35 := by
  refine a_pos_of (p := 3) (q := 137) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_36 : 0 < OMA.S_oeis_a069360.a 36 := by
  refine a_pos_of (p := 5) (q := 139) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_37 : 0 < OMA.S_oeis_a069360.a 37 := by
  refine a_pos_of (p := 11) (q := 137) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_38 : 0 < OMA.S_oeis_a069360.a 38 := by
  refine a_pos_of (p := 3) (q := 149) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_39 : 0 < OMA.S_oeis_a069360.a 39 := by
  refine a_pos_of (p := 5) (q := 151) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_40 : 0 < OMA.S_oeis_a069360.a 40 := by
  refine a_pos_of (p := 3) (q := 157) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_41 : 0 < OMA.S_oeis_a069360.a 41 := by
  refine a_pos_of (p := 7) (q := 157) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_42 : 0 < OMA.S_oeis_a069360.a 42 := by
  refine a_pos_of (p := 5) (q := 163) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_43 : 0 < OMA.S_oeis_a069360.a 43 := by
  refine a_pos_of (p := 5) (q := 167) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_44 : 0 < OMA.S_oeis_a069360.a 44 := by
  refine a_pos_of (p := 3) (q := 173) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_45 : 0 < OMA.S_oeis_a069360.a 45 := by
  refine a_pos_of (p := 7) (q := 173) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_46 : 0 < OMA.S_oeis_a069360.a 46 := by
  refine a_pos_of (p := 3) (q := 181) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_47 : 0 < OMA.S_oeis_a069360.a 47 := by
  refine a_pos_of (p := 7) (q := 181) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_48 : 0 < OMA.S_oeis_a069360.a 48 := by
  refine a_pos_of (p := 11) (q := 181) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_49 : 0 < OMA.S_oeis_a069360.a 49 := by
  refine a_pos_of (p := 3) (q := 193) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_50 : 0 < OMA.S_oeis_a069360.a 50 := by
  refine a_pos_of (p := 3) (q := 197) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_51 : 0 < OMA.S_oeis_a069360.a 51 := by
  refine a_pos_of (p := 5) (q := 199) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_52 : 0 < OMA.S_oeis_a069360.a 52 := by
  refine a_pos_of (p := 11) (q := 197) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_53 : 0 < OMA.S_oeis_a069360.a 53 := by
  refine a_pos_of (p := 13) (q := 199) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_54 : 0 < OMA.S_oeis_a069360.a 54 := by
  refine a_pos_of (p := 5) (q := 211) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_55 : 0 < OMA.S_oeis_a069360.a 55 := by
  refine a_pos_of (p := 23) (q := 197) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_56 : 0 < OMA.S_oeis_a069360.a 56 := by
  refine a_pos_of (p := 13) (q := 211) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_57 : 0 < OMA.S_oeis_a069360.a 57 := by
  refine a_pos_of (p := 5) (q := 223) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_58 : 0 < OMA.S_oeis_a069360.a 58 := by
  refine a_pos_of (p := 3) (q := 229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_59 : 0 < OMA.S_oeis_a069360.a 59 := by
  refine a_pos_of (p := 3) (q := 233) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_60 : 0 < OMA.S_oeis_a069360.a 60 := by
  refine a_pos_of (p := 7) (q := 233) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_61 : 0 < OMA.S_oeis_a069360.a 61 := by
  refine a_pos_of (p := 3) (q := 241) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_62 : 0 < OMA.S_oeis_a069360.a 62 := by
  refine a_pos_of (p := 7) (q := 241) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_63 : 0 < OMA.S_oeis_a069360.a 63 := by
  refine a_pos_of (p := 11) (q := 241) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_64 : 0 < OMA.S_oeis_a069360.a 64 := by
  refine a_pos_of (p := 5) (q := 251) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_65 : 0 < OMA.S_oeis_a069360.a 65 := by
  refine a_pos_of (p := 3) (q := 257) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_66 : 0 < OMA.S_oeis_a069360.a 66 := by
  refine a_pos_of (p := 7) (q := 257) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_67 : 0 < OMA.S_oeis_a069360.a 67 := by
  refine a_pos_of (p := 5) (q := 263) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_68 : 0 < OMA.S_oeis_a069360.a 68 := by
  refine a_pos_of (p := 3) (q := 269) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_69 : 0 < OMA.S_oeis_a069360.a 69 := by
  refine a_pos_of (p := 5) (q := 271) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_70 : 0 < OMA.S_oeis_a069360.a 70 := by
  refine a_pos_of (p := 3) (q := 277) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_71 : 0 < OMA.S_oeis_a069360.a 71 := by
  refine a_pos_of (p := 3) (q := 281) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_72 : 0 < OMA.S_oeis_a069360.a 72 := by
  refine a_pos_of (p := 5) (q := 283) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_73 : 0 < OMA.S_oeis_a069360.a 73 := by
  refine a_pos_of (p := 11) (q := 281) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_74 : 0 < OMA.S_oeis_a069360.a 74 := by
  refine a_pos_of (p := 3) (q := 293) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_75 : 0 < OMA.S_oeis_a069360.a 75 := by
  refine a_pos_of (p := 7) (q := 293) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_76 : 0 < OMA.S_oeis_a069360.a 76 := by
  refine a_pos_of (p := 11) (q := 293) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_77 : 0 < OMA.S_oeis_a069360.a 77 := by
  refine a_pos_of (p := 31) (q := 277) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_78 : 0 < OMA.S_oeis_a069360.a 78 := by
  refine a_pos_of (p := 5) (q := 307) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_79 : 0 < OMA.S_oeis_a069360.a 79 := by
  refine a_pos_of (p := 3) (q := 313) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_80 : 0 < OMA.S_oeis_a069360.a 80 := by
  refine a_pos_of (p := 3) (q := 317) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_81 : 0 < OMA.S_oeis_a069360.a 81 := by
  refine a_pos_of (p := 7) (q := 317) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_82 : 0 < OMA.S_oeis_a069360.a 82 := by
  refine a_pos_of (p := 11) (q := 317) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_83 : 0 < OMA.S_oeis_a069360.a 83 := by
  refine a_pos_of (p := 19) (q := 313) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_84 : 0 < OMA.S_oeis_a069360.a 84 := by
  refine a_pos_of (p := 5) (q := 331) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_85 : 0 < OMA.S_oeis_a069360.a 85 := by
  refine a_pos_of (p := 3) (q := 337) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_86 : 0 < OMA.S_oeis_a069360.a 86 := by
  refine a_pos_of (p := 7) (q := 337) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_87 : 0 < OMA.S_oeis_a069360.a 87 := by
  refine a_pos_of (p := 11) (q := 337) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_88 : 0 < OMA.S_oeis_a069360.a 88 := by
  refine a_pos_of (p := 3) (q := 349) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_89 : 0 < OMA.S_oeis_a069360.a 89 := by
  refine a_pos_of (p := 3) (q := 353) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_90 : 0 < OMA.S_oeis_a069360.a 90 := by
  refine a_pos_of (p := 7) (q := 353) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_91 : 0 < OMA.S_oeis_a069360.a 91 := by
  refine a_pos_of (p := 5) (q := 359) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_92 : 0 < OMA.S_oeis_a069360.a 92 := by
  refine a_pos_of (p := 19) (q := 349) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_93 : 0 < OMA.S_oeis_a069360.a 93 := by
  refine a_pos_of (p := 5) (q := 367) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_94 : 0 < OMA.S_oeis_a069360.a 94 := by
  refine a_pos_of (p := 3) (q := 373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_95 : 0 < OMA.S_oeis_a069360.a 95 := by
  refine a_pos_of (p := 7) (q := 373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_96 : 0 < OMA.S_oeis_a069360.a 96 := by
  refine a_pos_of (p := 5) (q := 379) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_97 : 0 < OMA.S_oeis_a069360.a 97 := by
  refine a_pos_of (p := 5) (q := 383) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_98 : 0 < OMA.S_oeis_a069360.a 98 := by
  refine a_pos_of (p := 3) (q := 389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_99 : 0 < OMA.S_oeis_a069360.a 99 := by
  refine a_pos_of (p := 7) (q := 389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_100 : 0 < OMA.S_oeis_a069360.a 100 := by
  refine a_pos_of (p := 3) (q := 397) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_101 : 0 < OMA.S_oeis_a069360.a 101 := by
  refine a_pos_of (p := 3) (q := 401) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_102 : 0 < OMA.S_oeis_a069360.a 102 := by
  refine a_pos_of (p := 7) (q := 401) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_103 : 0 < OMA.S_oeis_a069360.a 103 := by
  refine a_pos_of (p := 3) (q := 409) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_104 : 0 < OMA.S_oeis_a069360.a 104 := by
  refine a_pos_of (p := 7) (q := 409) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_105 : 0 < OMA.S_oeis_a069360.a 105 := by
  refine a_pos_of (p := 11) (q := 409) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_106 : 0 < OMA.S_oeis_a069360.a 106 := by
  refine a_pos_of (p := 3) (q := 421) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_107 : 0 < OMA.S_oeis_a069360.a 107 := by
  refine a_pos_of (p := 7) (q := 421) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_108 : 0 < OMA.S_oeis_a069360.a 108 := by
  refine a_pos_of (p := 11) (q := 421) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_109 : 0 < OMA.S_oeis_a069360.a 109 := by
  refine a_pos_of (p := 3) (q := 433) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_110 : 0 < OMA.S_oeis_a069360.a 110 := by
  refine a_pos_of (p := 7) (q := 433) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_111 : 0 < OMA.S_oeis_a069360.a 111 := by
  refine a_pos_of (p := 5) (q := 439) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_112 : 0 < OMA.S_oeis_a069360.a 112 := by
  refine a_pos_of (p := 5) (q := 443) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_113 : 0 < OMA.S_oeis_a069360.a 113 := by
  refine a_pos_of (p := 3) (q := 449) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_114 : 0 < OMA.S_oeis_a069360.a 114 := by
  refine a_pos_of (p := 7) (q := 449) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_115 : 0 < OMA.S_oeis_a069360.a 115 := by
  refine a_pos_of (p := 3) (q := 457) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_116 : 0 < OMA.S_oeis_a069360.a 116 := by
  refine a_pos_of (p := 3) (q := 461) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_117 : 0 < OMA.S_oeis_a069360.a 117 := by
  refine a_pos_of (p := 5) (q := 463) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_118 : 0 < OMA.S_oeis_a069360.a 118 := by
  refine a_pos_of (p := 5) (q := 467) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_119 : 0 < OMA.S_oeis_a069360.a 119 := by
  refine a_pos_of (p := 13) (q := 463) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_120 : 0 < OMA.S_oeis_a069360.a 120 := by
  refine a_pos_of (p := 13) (q := 467) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_121 : 0 < OMA.S_oeis_a069360.a 121 := by
  refine a_pos_of (p := 5) (q := 479) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_122 : 0 < OMA.S_oeis_a069360.a 122 := by
  refine a_pos_of (p := 31) (q := 457) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_123 : 0 < OMA.S_oeis_a069360.a 123 := by
  refine a_pos_of (p := 5) (q := 487) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_124 : 0 < OMA.S_oeis_a069360.a 124 := by
  refine a_pos_of (p := 5) (q := 491) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_125 : 0 < OMA.S_oeis_a069360.a 125 := by
  refine a_pos_of (p := 13) (q := 487) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_126 : 0 < OMA.S_oeis_a069360.a 126 := by
  refine a_pos_of (p := 5) (q := 499) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_127 : 0 < OMA.S_oeis_a069360.a 127 := by
  refine a_pos_of (p := 5) (q := 503) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_128 : 0 < OMA.S_oeis_a069360.a 128 := by
  refine a_pos_of (p := 3) (q := 509) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_129 : 0 < OMA.S_oeis_a069360.a 129 := by
  refine a_pos_of (p := 7) (q := 509) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_130 : 0 < OMA.S_oeis_a069360.a 130 := by
  refine a_pos_of (p := 11) (q := 509) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_131 : 0 < OMA.S_oeis_a069360.a 131 := by
  refine a_pos_of (p := 3) (q := 521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_132 : 0 < OMA.S_oeis_a069360.a 132 := by
  refine a_pos_of (p := 5) (q := 523) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_133 : 0 < OMA.S_oeis_a069360.a 133 := by
  refine a_pos_of (p := 11) (q := 521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_134 : 0 < OMA.S_oeis_a069360.a 134 := by
  refine a_pos_of (p := 13) (q := 523) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_135 : 0 < OMA.S_oeis_a069360.a 135 := by
  refine a_pos_of (p := 17) (q := 523) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_136 : 0 < OMA.S_oeis_a069360.a 136 := by
  refine a_pos_of (p := 3) (q := 541) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_137 : 0 < OMA.S_oeis_a069360.a 137 := by
  refine a_pos_of (p := 7) (q := 541) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_138 : 0 < OMA.S_oeis_a069360.a 138 := by
  refine a_pos_of (p := 5) (q := 547) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_139 : 0 < OMA.S_oeis_a069360.a 139 := by
  refine a_pos_of (p := 47) (q := 509) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_140 : 0 < OMA.S_oeis_a069360.a 140 := by
  refine a_pos_of (p := 3) (q := 557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_141 : 0 < OMA.S_oeis_a069360.a 141 := by
  refine a_pos_of (p := 7) (q := 557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_142 : 0 < OMA.S_oeis_a069360.a 142 := by
  refine a_pos_of (p := 5) (q := 563) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_143 : 0 < OMA.S_oeis_a069360.a 143 := by
  refine a_pos_of (p := 3) (q := 569) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_144 : 0 < OMA.S_oeis_a069360.a 144 := by
  refine a_pos_of (p := 5) (q := 571) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_145 : 0 < OMA.S_oeis_a069360.a 145 := by
  refine a_pos_of (p := 3) (q := 577) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_146 : 0 < OMA.S_oeis_a069360.a 146 := by
  refine a_pos_of (p := 7) (q := 577) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_147 : 0 < OMA.S_oeis_a069360.a 147 := by
  refine a_pos_of (p := 11) (q := 577) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_148 : 0 < OMA.S_oeis_a069360.a 148 := by
  refine a_pos_of (p := 5) (q := 587) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_149 : 0 < OMA.S_oeis_a069360.a 149 := by
  refine a_pos_of (p := 3) (q := 593) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_150 : 0 < OMA.S_oeis_a069360.a 150 := by
  refine a_pos_of (p := 7) (q := 593) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_151 : 0 < OMA.S_oeis_a069360.a 151 := by
  refine a_pos_of (p := 3) (q := 601) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_152 : 0 < OMA.S_oeis_a069360.a 152 := by
  refine a_pos_of (p := 7) (q := 601) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_153 : 0 < OMA.S_oeis_a069360.a 153 := by
  refine a_pos_of (p := 5) (q := 607) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_154 : 0 < OMA.S_oeis_a069360.a 154 := by
  refine a_pos_of (p := 3) (q := 613) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_155 : 0 < OMA.S_oeis_a069360.a 155 := by
  refine a_pos_of (p := 3) (q := 617) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_156 : 0 < OMA.S_oeis_a069360.a 156 := by
  refine a_pos_of (p := 5) (q := 619) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_157 : 0 < OMA.S_oeis_a069360.a 157 := by
  refine a_pos_of (p := 11) (q := 617) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_158 : 0 < OMA.S_oeis_a069360.a 158 := by
  refine a_pos_of (p := 13) (q := 619) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_159 : 0 < OMA.S_oeis_a069360.a 159 := by
  refine a_pos_of (p := 5) (q := 631) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_160 : 0 < OMA.S_oeis_a069360.a 160 := by
  refine a_pos_of (p := 23) (q := 617) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_161 : 0 < OMA.S_oeis_a069360.a 161 := by
  refine a_pos_of (p := 3) (q := 641) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_162 : 0 < OMA.S_oeis_a069360.a 162 := by
  refine a_pos_of (p := 5) (q := 643) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_163 : 0 < OMA.S_oeis_a069360.a 163 := by
  refine a_pos_of (p := 5) (q := 647) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_164 : 0 < OMA.S_oeis_a069360.a 164 := by
  refine a_pos_of (p := 3) (q := 653) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_165 : 0 < OMA.S_oeis_a069360.a 165 := by
  refine a_pos_of (p := 7) (q := 653) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_166 : 0 < OMA.S_oeis_a069360.a 166 := by
  refine a_pos_of (p := 3) (q := 661) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_167 : 0 < OMA.S_oeis_a069360.a 167 := by
  refine a_pos_of (p := 7) (q := 661) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_168 : 0 < OMA.S_oeis_a069360.a 168 := by
  refine a_pos_of (p := 11) (q := 661) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_169 : 0 < OMA.S_oeis_a069360.a 169 := by
  refine a_pos_of (p := 3) (q := 673) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_170 : 0 < OMA.S_oeis_a069360.a 170 := by
  refine a_pos_of (p := 3) (q := 677) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_171 : 0 < OMA.S_oeis_a069360.a 171 := by
  refine a_pos_of (p := 7) (q := 677) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_172 : 0 < OMA.S_oeis_a069360.a 172 := by
  refine a_pos_of (p := 5) (q := 683) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_173 : 0 < OMA.S_oeis_a069360.a 173 := by
  refine a_pos_of (p := 19) (q := 673) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_174 : 0 < OMA.S_oeis_a069360.a 174 := by
  refine a_pos_of (p := 5) (q := 691) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_175 : 0 < OMA.S_oeis_a069360.a 175 := by
  refine a_pos_of (p := 17) (q := 683) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_176 : 0 < OMA.S_oeis_a069360.a 176 := by
  refine a_pos_of (p := 3) (q := 701) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_177 : 0 < OMA.S_oeis_a069360.a 177 := by
  refine a_pos_of (p := 7) (q := 701) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_178 : 0 < OMA.S_oeis_a069360.a 178 := by
  refine a_pos_of (p := 3) (q := 709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_179 : 0 < OMA.S_oeis_a069360.a 179 := by
  refine a_pos_of (p := 7) (q := 709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_180 : 0 < OMA.S_oeis_a069360.a 180 := by
  refine a_pos_of (p := 11) (q := 709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_181 : 0 < OMA.S_oeis_a069360.a 181 := by
  refine a_pos_of (p := 5) (q := 719) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_182 : 0 < OMA.S_oeis_a069360.a 182 := by
  refine a_pos_of (p := 19) (q := 709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_183 : 0 < OMA.S_oeis_a069360.a 183 := by
  refine a_pos_of (p := 5) (q := 727) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_184 : 0 < OMA.S_oeis_a069360.a 184 := by
  refine a_pos_of (p := 3) (q := 733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_185 : 0 < OMA.S_oeis_a069360.a 185 := by
  refine a_pos_of (p := 7) (q := 733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_186 : 0 < OMA.S_oeis_a069360.a 186 := by
  refine a_pos_of (p := 5) (q := 739) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_187 : 0 < OMA.S_oeis_a069360.a 187 := by
  refine a_pos_of (p := 5) (q := 743) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_188 : 0 < OMA.S_oeis_a069360.a 188 := by
  refine a_pos_of (p := 13) (q := 739) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_189 : 0 < OMA.S_oeis_a069360.a 189 := by
  refine a_pos_of (p := 5) (q := 751) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_190 : 0 < OMA.S_oeis_a069360.a 190 := by
  refine a_pos_of (p := 3) (q := 757) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_191 : 0 < OMA.S_oeis_a069360.a 191 := by
  refine a_pos_of (p := 3) (q := 761) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_192 : 0 < OMA.S_oeis_a069360.a 192 := by
  refine a_pos_of (p := 7) (q := 761) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_193 : 0 < OMA.S_oeis_a069360.a 193 := by
  refine a_pos_of (p := 3) (q := 769) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_194 : 0 < OMA.S_oeis_a069360.a 194 := by
  refine a_pos_of (p := 3) (q := 773) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_195 : 0 < OMA.S_oeis_a069360.a 195 := by
  refine a_pos_of (p := 7) (q := 773) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_196 : 0 < OMA.S_oeis_a069360.a 196 := by
  refine a_pos_of (p := 11) (q := 773) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_197 : 0 < OMA.S_oeis_a069360.a 197 := by
  refine a_pos_of (p := 19) (q := 769) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_198 : 0 < OMA.S_oeis_a069360.a 198 := by
  refine a_pos_of (p := 5) (q := 787) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_199 : 0 < OMA.S_oeis_a069360.a 199 := by
  refine a_pos_of (p := 23) (q := 773) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_200 : 0 < OMA.S_oeis_a069360.a 200 := by
  refine a_pos_of (p := 3) (q := 797) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_201 : 0 < OMA.S_oeis_a069360.a 201 := by
  refine a_pos_of (p := 7) (q := 797) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_202 : 0 < OMA.S_oeis_a069360.a 202 := by
  refine a_pos_of (p := 11) (q := 797) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_203 : 0 < OMA.S_oeis_a069360.a 203 := by
  refine a_pos_of (p := 3) (q := 809) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_204 : 0 < OMA.S_oeis_a069360.a 204 := by
  refine a_pos_of (p := 5) (q := 811) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_205 : 0 < OMA.S_oeis_a069360.a 205 := by
  refine a_pos_of (p := 11) (q := 809) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_206 : 0 < OMA.S_oeis_a069360.a 206 := by
  refine a_pos_of (p := 3) (q := 821) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_207 : 0 < OMA.S_oeis_a069360.a 207 := by
  refine a_pos_of (p := 5) (q := 823) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_208 : 0 < OMA.S_oeis_a069360.a 208 := by
  refine a_pos_of (p := 3) (q := 829) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_209 : 0 < OMA.S_oeis_a069360.a 209 := by
  refine a_pos_of (p := 7) (q := 829) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_210 : 0 < OMA.S_oeis_a069360.a 210 := by
  refine a_pos_of (p := 11) (q := 829) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_211 : 0 < OMA.S_oeis_a069360.a 211 := by
  refine a_pos_of (p := 5) (q := 839) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_212 : 0 < OMA.S_oeis_a069360.a 212 := by
  refine a_pos_of (p := 19) (q := 829) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_213 : 0 < OMA.S_oeis_a069360.a 213 := by
  refine a_pos_of (p := 13) (q := 839) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_214 : 0 < OMA.S_oeis_a069360.a 214 := by
  refine a_pos_of (p := 3) (q := 853) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_215 : 0 < OMA.S_oeis_a069360.a 215 := by
  refine a_pos_of (p := 3) (q := 857) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_216 : 0 < OMA.S_oeis_a069360.a 216 := by
  refine a_pos_of (p := 5) (q := 859) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_217 : 0 < OMA.S_oeis_a069360.a 217 := by
  refine a_pos_of (p := 5) (q := 863) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_218 : 0 < OMA.S_oeis_a069360.a 218 := by
  refine a_pos_of (p := 13) (q := 859) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_219 : 0 < OMA.S_oeis_a069360.a 219 := by
  refine a_pos_of (p := 13) (q := 863) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_220 : 0 < OMA.S_oeis_a069360.a 220 := by
  refine a_pos_of (p := 3) (q := 877) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_221 : 0 < OMA.S_oeis_a069360.a 221 := by
  refine a_pos_of (p := 3) (q := 881) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_222 : 0 < OMA.S_oeis_a069360.a 222 := by
  refine a_pos_of (p := 5) (q := 883) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_223 : 0 < OMA.S_oeis_a069360.a 223 := by
  refine a_pos_of (p := 5) (q := 887) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_224 : 0 < OMA.S_oeis_a069360.a 224 := by
  refine a_pos_of (p := 13) (q := 883) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_225 : 0 < OMA.S_oeis_a069360.a 225 := by
  refine a_pos_of (p := 13) (q := 887) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_226 : 0 < OMA.S_oeis_a069360.a 226 := by
  refine a_pos_of (p := 17) (q := 887) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_227 : 0 < OMA.S_oeis_a069360.a 227 := by
  refine a_pos_of (p := 31) (q := 877) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_228 : 0 < OMA.S_oeis_a069360.a 228 := by
  refine a_pos_of (p := 5) (q := 907) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_229 : 0 < OMA.S_oeis_a069360.a 229 := by
  refine a_pos_of (p := 5) (q := 911) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_230 : 0 < OMA.S_oeis_a069360.a 230 := by
  refine a_pos_of (p := 13) (q := 907) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_231 : 0 < OMA.S_oeis_a069360.a 231 := by
  refine a_pos_of (p := 5) (q := 919) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_232 : 0 < OMA.S_oeis_a069360.a 232 := by
  refine a_pos_of (p := 17) (q := 911) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_233 : 0 < OMA.S_oeis_a069360.a 233 := by
  refine a_pos_of (p := 3) (q := 929) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_234 : 0 < OMA.S_oeis_a069360.a 234 := by
  refine a_pos_of (p := 7) (q := 929) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_235 : 0 < OMA.S_oeis_a069360.a 235 := by
  refine a_pos_of (p := 3) (q := 937) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_236 : 0 < OMA.S_oeis_a069360.a 236 := by
  refine a_pos_of (p := 3) (q := 941) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_237 : 0 < OMA.S_oeis_a069360.a 237 := by
  refine a_pos_of (p := 7) (q := 941) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_238 : 0 < OMA.S_oeis_a069360.a 238 := by
  refine a_pos_of (p := 5) (q := 947) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_239 : 0 < OMA.S_oeis_a069360.a 239 := by
  refine a_pos_of (p := 3) (q := 953) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_240 : 0 < OMA.S_oeis_a069360.a 240 := by
  refine a_pos_of (p := 7) (q := 953) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_241 : 0 < OMA.S_oeis_a069360.a 241 := by
  refine a_pos_of (p := 11) (q := 953) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_242 : 0 < OMA.S_oeis_a069360.a 242 := by
  refine a_pos_of (p := 31) (q := 937) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_243 : 0 < OMA.S_oeis_a069360.a 243 := by
  refine a_pos_of (p := 5) (q := 967) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_244 : 0 < OMA.S_oeis_a069360.a 244 := by
  refine a_pos_of (p := 5) (q := 971) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_245 : 0 < OMA.S_oeis_a069360.a 245 := by
  refine a_pos_of (p := 3) (q := 977) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_246 : 0 < OMA.S_oeis_a069360.a 246 := by
  refine a_pos_of (p := 7) (q := 977) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_247 : 0 < OMA.S_oeis_a069360.a 247 := by
  refine a_pos_of (p := 5) (q := 983) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_248 : 0 < OMA.S_oeis_a069360.a 248 := by
  refine a_pos_of (p := 73) (q := 919) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_249 : 0 < OMA.S_oeis_a069360.a 249 := by
  refine a_pos_of (p := 5) (q := 991) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_250 : 0 < OMA.S_oeis_a069360.a 250 := by
  refine a_pos_of (p := 3) (q := 997) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_251 : 0 < OMA.S_oeis_a069360.a 251 := by
  refine a_pos_of (p := 7) (q := 997) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_252 : 0 < OMA.S_oeis_a069360.a 252 := by
  refine a_pos_of (p := 11) (q := 997) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_253 : 0 < OMA.S_oeis_a069360.a 253 := by
  refine a_pos_of (p := 3) (q := 1009) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_254 : 0 < OMA.S_oeis_a069360.a 254 := by
  refine a_pos_of (p := 3) (q := 1013) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_255 : 0 < OMA.S_oeis_a069360.a 255 := by
  refine a_pos_of (p := 7) (q := 1013) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_256 : 0 < OMA.S_oeis_a069360.a 256 := by
  refine a_pos_of (p := 3) (q := 1021) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_257 : 0 < OMA.S_oeis_a069360.a 257 := by
  refine a_pos_of (p := 7) (q := 1021) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_258 : 0 < OMA.S_oeis_a069360.a 258 := by
  refine a_pos_of (p := 11) (q := 1021) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_259 : 0 < OMA.S_oeis_a069360.a 259 := by
  refine a_pos_of (p := 3) (q := 1033) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_260 : 0 < OMA.S_oeis_a069360.a 260 := by
  refine a_pos_of (p := 7) (q := 1033) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_261 : 0 < OMA.S_oeis_a069360.a 261 := by
  refine a_pos_of (p := 5) (q := 1039) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_262 : 0 < OMA.S_oeis_a069360.a 262 := by
  refine a_pos_of (p := 17) (q := 1031) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_263 : 0 < OMA.S_oeis_a069360.a 263 := by
  refine a_pos_of (p := 3) (q := 1049) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_264 : 0 < OMA.S_oeis_a069360.a 264 := by
  refine a_pos_of (p := 5) (q := 1051) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_265 : 0 < OMA.S_oeis_a069360.a 265 := by
  refine a_pos_of (p := 11) (q := 1049) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_266 : 0 < OMA.S_oeis_a069360.a 266 := by
  refine a_pos_of (p := 3) (q := 1061) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_267 : 0 < OMA.S_oeis_a069360.a 267 := by
  refine a_pos_of (p := 5) (q := 1063) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_268 : 0 < OMA.S_oeis_a069360.a 268 := by
  refine a_pos_of (p := 3) (q := 1069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_269 : 0 < OMA.S_oeis_a069360.a 269 := by
  refine a_pos_of (p := 7) (q := 1069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_270 : 0 < OMA.S_oeis_a069360.a 270 := by
  refine a_pos_of (p := 11) (q := 1069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_271 : 0 < OMA.S_oeis_a069360.a 271 := by
  refine a_pos_of (p := 23) (q := 1061) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_272 : 0 < OMA.S_oeis_a069360.a 272 := by
  refine a_pos_of (p := 19) (q := 1069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_273 : 0 < OMA.S_oeis_a069360.a 273 := by
  refine a_pos_of (p := 5) (q := 1087) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_274 : 0 < OMA.S_oeis_a069360.a 274 := by
  refine a_pos_of (p := 3) (q := 1093) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_275 : 0 < OMA.S_oeis_a069360.a 275 := by
  refine a_pos_of (p := 3) (q := 1097) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_276 : 0 < OMA.S_oeis_a069360.a 276 := by
  refine a_pos_of (p := 7) (q := 1097) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_277 : 0 < OMA.S_oeis_a069360.a 277 := by
  refine a_pos_of (p := 5) (q := 1103) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_278 : 0 < OMA.S_oeis_a069360.a 278 := by
  refine a_pos_of (p := 3) (q := 1109) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_279 : 0 < OMA.S_oeis_a069360.a 279 := by
  refine a_pos_of (p := 7) (q := 1109) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_280 : 0 < OMA.S_oeis_a069360.a 280 := by
  refine a_pos_of (p := 3) (q := 1117) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_281 : 0 < OMA.S_oeis_a069360.a 281 := by
  refine a_pos_of (p := 7) (q := 1117) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_282 : 0 < OMA.S_oeis_a069360.a 282 := by
  refine a_pos_of (p := 5) (q := 1123) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_283 : 0 < OMA.S_oeis_a069360.a 283 := by
  refine a_pos_of (p := 3) (q := 1129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_284 : 0 < OMA.S_oeis_a069360.a 284 := by
  refine a_pos_of (p := 7) (q := 1129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_285 : 0 < OMA.S_oeis_a069360.a 285 := by
  refine a_pos_of (p := 11) (q := 1129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_286 : 0 < OMA.S_oeis_a069360.a 286 := by
  refine a_pos_of (p := 41) (q := 1103) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_287 : 0 < OMA.S_oeis_a069360.a 287 := by
  refine a_pos_of (p := 19) (q := 1129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_288 : 0 < OMA.S_oeis_a069360.a 288 := by
  refine a_pos_of (p := 23) (q := 1129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_289 : 0 < OMA.S_oeis_a069360.a 289 := by
  refine a_pos_of (p := 3) (q := 1153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_290 : 0 < OMA.S_oeis_a069360.a 290 := by
  refine a_pos_of (p := 7) (q := 1153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_291 : 0 < OMA.S_oeis_a069360.a 291 := by
  refine a_pos_of (p := 11) (q := 1153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_292 : 0 < OMA.S_oeis_a069360.a 292 := by
  refine a_pos_of (p := 5) (q := 1163) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_293 : 0 < OMA.S_oeis_a069360.a 293 := by
  refine a_pos_of (p := 19) (q := 1153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_294 : 0 < OMA.S_oeis_a069360.a 294 := by
  refine a_pos_of (p := 5) (q := 1171) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_295 : 0 < OMA.S_oeis_a069360.a 295 := by
  refine a_pos_of (p := 17) (q := 1163) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_296 : 0 < OMA.S_oeis_a069360.a 296 := by
  refine a_pos_of (p := 3) (q := 1181) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_297 : 0 < OMA.S_oeis_a069360.a 297 := by
  refine a_pos_of (p := 7) (q := 1181) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_298 : 0 < OMA.S_oeis_a069360.a 298 := by
  refine a_pos_of (p := 5) (q := 1187) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_299 : 0 < OMA.S_oeis_a069360.a 299 := by
  refine a_pos_of (p := 3) (q := 1193) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_300 : 0 < OMA.S_oeis_a069360.a 300 := by
  refine a_pos_of (p := 7) (q := 1193) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_301 : 0 < OMA.S_oeis_a069360.a 301 := by
  refine a_pos_of (p := 3) (q := 1201) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_302 : 0 < OMA.S_oeis_a069360.a 302 := by
  refine a_pos_of (p := 7) (q := 1201) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_303 : 0 < OMA.S_oeis_a069360.a 303 := by
  refine a_pos_of (p := 11) (q := 1201) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_304 : 0 < OMA.S_oeis_a069360.a 304 := by
  refine a_pos_of (p := 3) (q := 1213) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_305 : 0 < OMA.S_oeis_a069360.a 305 := by
  refine a_pos_of (p := 3) (q := 1217) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_306 : 0 < OMA.S_oeis_a069360.a 306 := by
  refine a_pos_of (p := 7) (q := 1217) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_307 : 0 < OMA.S_oeis_a069360.a 307 := by
  refine a_pos_of (p := 5) (q := 1223) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_308 : 0 < OMA.S_oeis_a069360.a 308 := by
  refine a_pos_of (p := 3) (q := 1229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_309 : 0 < OMA.S_oeis_a069360.a 309 := by
  refine a_pos_of (p := 5) (q := 1231) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_310 : 0 < OMA.S_oeis_a069360.a 310 := by
  refine a_pos_of (p := 3) (q := 1237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_311 : 0 < OMA.S_oeis_a069360.a 311 := by
  refine a_pos_of (p := 7) (q := 1237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_312 : 0 < OMA.S_oeis_a069360.a 312 := by
  refine a_pos_of (p := 11) (q := 1237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_313 : 0 < OMA.S_oeis_a069360.a 313 := by
  refine a_pos_of (p := 3) (q := 1249) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_314 : 0 < OMA.S_oeis_a069360.a 314 := by
  refine a_pos_of (p := 7) (q := 1249) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_315 : 0 < OMA.S_oeis_a069360.a 315 := by
  refine a_pos_of (p := 11) (q := 1249) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_316 : 0 < OMA.S_oeis_a069360.a 316 := by
  refine a_pos_of (p := 5) (q := 1259) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_317 : 0 < OMA.S_oeis_a069360.a 317 := by
  refine a_pos_of (p := 19) (q := 1249) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_318 : 0 < OMA.S_oeis_a069360.a 318 := by
  refine a_pos_of (p := 13) (q := 1259) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_319 : 0 < OMA.S_oeis_a069360.a 319 := by
  refine a_pos_of (p := 17) (q := 1259) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_320 : 0 < OMA.S_oeis_a069360.a 320 := by
  refine a_pos_of (p := 3) (q := 1277) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_321 : 0 < OMA.S_oeis_a069360.a 321 := by
  refine a_pos_of (p := 5) (q := 1279) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_322 : 0 < OMA.S_oeis_a069360.a 322 := by
  refine a_pos_of (p := 5) (q := 1283) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_323 : 0 < OMA.S_oeis_a069360.a 323 := by
  refine a_pos_of (p := 3) (q := 1289) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_324 : 0 < OMA.S_oeis_a069360.a 324 := by
  refine a_pos_of (p := 5) (q := 1291) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_325 : 0 < OMA.S_oeis_a069360.a 325 := by
  refine a_pos_of (p := 3) (q := 1297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_326 : 0 < OMA.S_oeis_a069360.a 326 := by
  refine a_pos_of (p := 3) (q := 1301) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_327 : 0 < OMA.S_oeis_a069360.a 327 := by
  refine a_pos_of (p := 5) (q := 1303) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_328 : 0 < OMA.S_oeis_a069360.a 328 := by
  refine a_pos_of (p := 5) (q := 1307) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_329 : 0 < OMA.S_oeis_a069360.a 329 := by
  refine a_pos_of (p := 13) (q := 1303) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_330 : 0 < OMA.S_oeis_a069360.a 330 := by
  refine a_pos_of (p := 13) (q := 1307) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_331 : 0 < OMA.S_oeis_a069360.a 331 := by
  refine a_pos_of (p := 3) (q := 1321) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_332 : 0 < OMA.S_oeis_a069360.a 332 := by
  refine a_pos_of (p := 7) (q := 1321) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_333 : 0 < OMA.S_oeis_a069360.a 333 := by
  refine a_pos_of (p := 5) (q := 1327) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_334 : 0 < OMA.S_oeis_a069360.a 334 := by
  refine a_pos_of (p := 17) (q := 1319) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_335 : 0 < OMA.S_oeis_a069360.a 335 := by
  refine a_pos_of (p := 13) (q := 1327) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_336 : 0 < OMA.S_oeis_a069360.a 336 := by
  refine a_pos_of (p := 17) (q := 1327) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_337 : 0 < OMA.S_oeis_a069360.a 337 := by
  refine a_pos_of (p := 29) (q := 1319) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_338 : 0 < OMA.S_oeis_a069360.a 338 := by
  refine a_pos_of (p := 31) (q := 1321) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_339 : 0 < OMA.S_oeis_a069360.a 339 := by
  refine a_pos_of (p := 29) (q := 1327) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_340 : 0 < OMA.S_oeis_a069360.a 340 := by
  refine a_pos_of (p := 41) (q := 1319) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_341 : 0 < OMA.S_oeis_a069360.a 341 := by
  refine a_pos_of (p := 3) (q := 1361) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_342 : 0 < OMA.S_oeis_a069360.a 342 := by
  refine a_pos_of (p := 7) (q := 1361) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_343 : 0 < OMA.S_oeis_a069360.a 343 := by
  refine a_pos_of (p := 5) (q := 1367) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_344 : 0 < OMA.S_oeis_a069360.a 344 := by
  refine a_pos_of (p := 3) (q := 1373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_345 : 0 < OMA.S_oeis_a069360.a 345 := by
  refine a_pos_of (p := 7) (q := 1373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_346 : 0 < OMA.S_oeis_a069360.a 346 := by
  refine a_pos_of (p := 3) (q := 1381) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_347 : 0 < OMA.S_oeis_a069360.a 347 := by
  refine a_pos_of (p := 7) (q := 1381) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_348 : 0 < OMA.S_oeis_a069360.a 348 := by
  refine a_pos_of (p := 11) (q := 1381) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_349 : 0 < OMA.S_oeis_a069360.a 349 := by
  refine a_pos_of (p := 23) (q := 1373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_350 : 0 < OMA.S_oeis_a069360.a 350 := by
  refine a_pos_of (p := 19) (q := 1381) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_351 : 0 < OMA.S_oeis_a069360.a 351 := by
  refine a_pos_of (p := 5) (q := 1399) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_352 : 0 < OMA.S_oeis_a069360.a 352 := by
  refine a_pos_of (p := 41) (q := 1367) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_353 : 0 < OMA.S_oeis_a069360.a 353 := by
  refine a_pos_of (p := 3) (q := 1409) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_354 : 0 < OMA.S_oeis_a069360.a 354 := by
  refine a_pos_of (p := 7) (q := 1409) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_355 : 0 < OMA.S_oeis_a069360.a 355 := by
  refine a_pos_of (p := 11) (q := 1409) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_356 : 0 < OMA.S_oeis_a069360.a 356 := by
  refine a_pos_of (p := 43) (q := 1381) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_357 : 0 < OMA.S_oeis_a069360.a 357 := by
  refine a_pos_of (p := 5) (q := 1423) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_358 : 0 < OMA.S_oeis_a069360.a 358 := by
  refine a_pos_of (p := 3) (q := 1429) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_359 : 0 < OMA.S_oeis_a069360.a 359 := by
  refine a_pos_of (p := 3) (q := 1433) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_360 : 0 < OMA.S_oeis_a069360.a 360 := by
  refine a_pos_of (p := 7) (q := 1433) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_361 : 0 < OMA.S_oeis_a069360.a 361 := by
  refine a_pos_of (p := 5) (q := 1439) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_362 : 0 < OMA.S_oeis_a069360.a 362 := by
  refine a_pos_of (p := 19) (q := 1429) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_363 : 0 < OMA.S_oeis_a069360.a 363 := by
  refine a_pos_of (p := 5) (q := 1447) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_364 : 0 < OMA.S_oeis_a069360.a 364 := by
  refine a_pos_of (p := 3) (q := 1453) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_365 : 0 < OMA.S_oeis_a069360.a 365 := by
  refine a_pos_of (p := 7) (q := 1453) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_366 : 0 < OMA.S_oeis_a069360.a 366 := by
  refine a_pos_of (p := 5) (q := 1459) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_367 : 0 < OMA.S_oeis_a069360.a 367 := by
  refine a_pos_of (p := 17) (q := 1451) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_368 : 0 < OMA.S_oeis_a069360.a 368 := by
  refine a_pos_of (p := 13) (q := 1459) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_369 : 0 < OMA.S_oeis_a069360.a 369 := by
  refine a_pos_of (p := 5) (q := 1471) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_370 : 0 < OMA.S_oeis_a069360.a 370 := by
  refine a_pos_of (p := 29) (q := 1451) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_371 : 0 < OMA.S_oeis_a069360.a 371 := by
  refine a_pos_of (p := 3) (q := 1481) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_372 : 0 < OMA.S_oeis_a069360.a 372 := by
  refine a_pos_of (p := 5) (q := 1483) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_373 : 0 < OMA.S_oeis_a069360.a 373 := by
  refine a_pos_of (p := 3) (q := 1489) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_374 : 0 < OMA.S_oeis_a069360.a 374 := by
  refine a_pos_of (p := 3) (q := 1493) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_375 : 0 < OMA.S_oeis_a069360.a 375 := by
  refine a_pos_of (p := 7) (q := 1493) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_376 : 0 < OMA.S_oeis_a069360.a 376 := by
  refine a_pos_of (p := 5) (q := 1499) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_377 : 0 < OMA.S_oeis_a069360.a 377 := by
  refine a_pos_of (p := 19) (q := 1489) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_378 : 0 < OMA.S_oeis_a069360.a 378 := by
  refine a_pos_of (p := 13) (q := 1499) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_379 : 0 < OMA.S_oeis_a069360.a 379 := by
  refine a_pos_of (p := 5) (q := 1511) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_380 : 0 < OMA.S_oeis_a069360.a 380 := by
  refine a_pos_of (p := 31) (q := 1489) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_381 : 0 < OMA.S_oeis_a069360.a 381 := by
  refine a_pos_of (p := 13) (q := 1511) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_382 : 0 < OMA.S_oeis_a069360.a 382 := by
  refine a_pos_of (p := 5) (q := 1523) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_383 : 0 < OMA.S_oeis_a069360.a 383 := by
  refine a_pos_of (p := 43) (q := 1489) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_384 : 0 < OMA.S_oeis_a069360.a 384 := by
  refine a_pos_of (p := 5) (q := 1531) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_385 : 0 < OMA.S_oeis_a069360.a 385 := by
  refine a_pos_of (p := 17) (q := 1523) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_386 : 0 < OMA.S_oeis_a069360.a 386 := by
  refine a_pos_of (p := 13) (q := 1531) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_387 : 0 < OMA.S_oeis_a069360.a 387 := by
  refine a_pos_of (p := 5) (q := 1543) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_388 : 0 < OMA.S_oeis_a069360.a 388 := by
  refine a_pos_of (p := 3) (q := 1549) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_389 : 0 < OMA.S_oeis_a069360.a 389 := by
  refine a_pos_of (p := 3) (q := 1553) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_390 : 0 < OMA.S_oeis_a069360.a 390 := by
  refine a_pos_of (p := 7) (q := 1553) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_391 : 0 < OMA.S_oeis_a069360.a 391 := by
  refine a_pos_of (p := 5) (q := 1559) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_392 : 0 < OMA.S_oeis_a069360.a 392 := by
  refine a_pos_of (p := 19) (q := 1549) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_393 : 0 < OMA.S_oeis_a069360.a 393 := by
  refine a_pos_of (p := 5) (q := 1567) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_394 : 0 < OMA.S_oeis_a069360.a 394 := by
  refine a_pos_of (p := 5) (q := 1571) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_395 : 0 < OMA.S_oeis_a069360.a 395 := by
  refine a_pos_of (p := 13) (q := 1567) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_396 : 0 < OMA.S_oeis_a069360.a 396 := by
  refine a_pos_of (p := 5) (q := 1579) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_397 : 0 < OMA.S_oeis_a069360.a 397 := by
  refine a_pos_of (p := 5) (q := 1583) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_398 : 0 < OMA.S_oeis_a069360.a 398 := by
  refine a_pos_of (p := 13) (q := 1579) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_399 : 0 < OMA.S_oeis_a069360.a 399 := by
  refine a_pos_of (p := 13) (q := 1583) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_400 : 0 < OMA.S_oeis_a069360.a 400 := by
  refine a_pos_of (p := 3) (q := 1597) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_401 : 0 < OMA.S_oeis_a069360.a 401 := by
  refine a_pos_of (p := 3) (q := 1601) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_402 : 0 < OMA.S_oeis_a069360.a 402 := by
  refine a_pos_of (p := 7) (q := 1601) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_403 : 0 < OMA.S_oeis_a069360.a 403 := by
  refine a_pos_of (p := 3) (q := 1609) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_404 : 0 < OMA.S_oeis_a069360.a 404 := by
  refine a_pos_of (p := 3) (q := 1613) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_405 : 0 < OMA.S_oeis_a069360.a 405 := by
  refine a_pos_of (p := 7) (q := 1613) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_406 : 0 < OMA.S_oeis_a069360.a 406 := by
  refine a_pos_of (p := 3) (q := 1621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_407 : 0 < OMA.S_oeis_a069360.a 407 := by
  refine a_pos_of (p := 7) (q := 1621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_408 : 0 < OMA.S_oeis_a069360.a 408 := by
  refine a_pos_of (p := 5) (q := 1627) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_409 : 0 < OMA.S_oeis_a069360.a 409 := by
  refine a_pos_of (p := 17) (q := 1619) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_410 : 0 < OMA.S_oeis_a069360.a 410 := by
  refine a_pos_of (p := 3) (q := 1637) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_411 : 0 < OMA.S_oeis_a069360.a 411 := by
  refine a_pos_of (p := 7) (q := 1637) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_412 : 0 < OMA.S_oeis_a069360.a 412 := by
  refine a_pos_of (p := 11) (q := 1637) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_413 : 0 < OMA.S_oeis_a069360.a 413 := by
  refine a_pos_of (p := 31) (q := 1621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_414 : 0 < OMA.S_oeis_a069360.a 414 := by
  refine a_pos_of (p := 19) (q := 1637) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_415 : 0 < OMA.S_oeis_a069360.a 415 := by
  refine a_pos_of (p := 3) (q := 1657) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_416 : 0 < OMA.S_oeis_a069360.a 416 := by
  refine a_pos_of (p := 7) (q := 1657) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_417 : 0 < OMA.S_oeis_a069360.a 417 := by
  refine a_pos_of (p := 5) (q := 1663) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_418 : 0 < OMA.S_oeis_a069360.a 418 := by
  refine a_pos_of (p := 3) (q := 1669) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_419 : 0 < OMA.S_oeis_a069360.a 419 := by
  refine a_pos_of (p := 7) (q := 1669) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_420 : 0 < OMA.S_oeis_a069360.a 420 := by
  refine a_pos_of (p := 11) (q := 1669) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_421 : 0 < OMA.S_oeis_a069360.a 421 := by
  refine a_pos_of (p := 17) (q := 1667) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_422 : 0 < OMA.S_oeis_a069360.a 422 := by
  refine a_pos_of (p := 19) (q := 1669) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_423 : 0 < OMA.S_oeis_a069360.a 423 := by
  refine a_pos_of (p := 23) (q := 1669) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_424 : 0 < OMA.S_oeis_a069360.a 424 := by
  refine a_pos_of (p := 3) (q := 1693) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_425 : 0 < OMA.S_oeis_a069360.a 425 := by
  refine a_pos_of (p := 3) (q := 1697) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_426 : 0 < OMA.S_oeis_a069360.a 426 := by
  refine a_pos_of (p := 5) (q := 1699) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_427 : 0 < OMA.S_oeis_a069360.a 427 := by
  refine a_pos_of (p := 11) (q := 1697) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_428 : 0 < OMA.S_oeis_a069360.a 428 := by
  refine a_pos_of (p := 3) (q := 1709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_429 : 0 < OMA.S_oeis_a069360.a 429 := by
  refine a_pos_of (p := 7) (q := 1709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_430 : 0 < OMA.S_oeis_a069360.a 430 := by
  refine a_pos_of (p := 11) (q := 1709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_431 : 0 < OMA.S_oeis_a069360.a 431 := by
  refine a_pos_of (p := 3) (q := 1721) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_432 : 0 < OMA.S_oeis_a069360.a 432 := by
  refine a_pos_of (p := 5) (q := 1723) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_433 : 0 < OMA.S_oeis_a069360.a 433 := by
  refine a_pos_of (p := 11) (q := 1721) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_434 : 0 < OMA.S_oeis_a069360.a 434 := by
  refine a_pos_of (p := 3) (q := 1733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_435 : 0 < OMA.S_oeis_a069360.a 435 := by
  refine a_pos_of (p := 7) (q := 1733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_436 : 0 < OMA.S_oeis_a069360.a 436 := by
  refine a_pos_of (p := 3) (q := 1741) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_437 : 0 < OMA.S_oeis_a069360.a 437 := by
  refine a_pos_of (p := 7) (q := 1741) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_438 : 0 < OMA.S_oeis_a069360.a 438 := by
  refine a_pos_of (p := 5) (q := 1747) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_439 : 0 < OMA.S_oeis_a069360.a 439 := by
  refine a_pos_of (p := 3) (q := 1753) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_440 : 0 < OMA.S_oeis_a069360.a 440 := by
  refine a_pos_of (p := 7) (q := 1753) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_441 : 0 < OMA.S_oeis_a069360.a 441 := by
  refine a_pos_of (p := 5) (q := 1759) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_442 : 0 < OMA.S_oeis_a069360.a 442 := by
  refine a_pos_of (p := 47) (q := 1721) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_443 : 0 < OMA.S_oeis_a069360.a 443 := by
  refine a_pos_of (p := 13) (q := 1759) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_444 : 0 < OMA.S_oeis_a069360.a 444 := by
  refine a_pos_of (p := 17) (q := 1759) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_445 : 0 < OMA.S_oeis_a069360.a 445 := by
  refine a_pos_of (p := 3) (q := 1777) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_446 : 0 < OMA.S_oeis_a069360.a 446 := by
  refine a_pos_of (p := 7) (q := 1777) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_447 : 0 < OMA.S_oeis_a069360.a 447 := by
  refine a_pos_of (p := 5) (q := 1783) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_448 : 0 < OMA.S_oeis_a069360.a 448 := by
  refine a_pos_of (p := 3) (q := 1789) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_449 : 0 < OMA.S_oeis_a069360.a 449 := by
  refine a_pos_of (p := 7) (q := 1789) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_450 : 0 < OMA.S_oeis_a069360.a 450 := by
  refine a_pos_of (p := 11) (q := 1789) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_451 : 0 < OMA.S_oeis_a069360.a 451 := by
  refine a_pos_of (p := 3) (q := 1801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_452 : 0 < OMA.S_oeis_a069360.a 452 := by
  refine a_pos_of (p := 7) (q := 1801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_453 : 0 < OMA.S_oeis_a069360.a 453 := by
  refine a_pos_of (p := 11) (q := 1801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_454 : 0 < OMA.S_oeis_a069360.a 454 := by
  refine a_pos_of (p := 5) (q := 1811) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_455 : 0 < OMA.S_oeis_a069360.a 455 := by
  refine a_pos_of (p := 19) (q := 1801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_456 : 0 < OMA.S_oeis_a069360.a 456 := by
  refine a_pos_of (p := 13) (q := 1811) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_457 : 0 < OMA.S_oeis_a069360.a 457 := by
  refine a_pos_of (p := 5) (q := 1823) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_458 : 0 < OMA.S_oeis_a069360.a 458 := by
  refine a_pos_of (p := 31) (q := 1801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_459 : 0 < OMA.S_oeis_a069360.a 459 := by
  refine a_pos_of (p := 5) (q := 1831) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_460 : 0 < OMA.S_oeis_a069360.a 460 := by
  refine a_pos_of (p := 17) (q := 1823) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_461 : 0 < OMA.S_oeis_a069360.a 461 := by
  refine a_pos_of (p := 13) (q := 1831) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_462 : 0 < OMA.S_oeis_a069360.a 462 := by
  refine a_pos_of (p := 17) (q := 1831) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_463 : 0 < OMA.S_oeis_a069360.a 463 := by
  refine a_pos_of (p := 5) (q := 1847) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_464 : 0 < OMA.S_oeis_a069360.a 464 := by
  refine a_pos_of (p := 67) (q := 1789) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_465 : 0 < OMA.S_oeis_a069360.a 465 := by
  refine a_pos_of (p := 13) (q := 1847) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_466 : 0 < OMA.S_oeis_a069360.a 466 := by
  refine a_pos_of (p := 3) (q := 1861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_467 : 0 < OMA.S_oeis_a069360.a 467 := by
  refine a_pos_of (p := 7) (q := 1861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_468 : 0 < OMA.S_oeis_a069360.a 468 := by
  refine a_pos_of (p := 5) (q := 1867) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_469 : 0 < OMA.S_oeis_a069360.a 469 := by
  refine a_pos_of (p := 3) (q := 1873) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_470 : 0 < OMA.S_oeis_a069360.a 470 := by
  refine a_pos_of (p := 3) (q := 1877) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_471 : 0 < OMA.S_oeis_a069360.a 471 := by
  refine a_pos_of (p := 5) (q := 1879) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_472 : 0 < OMA.S_oeis_a069360.a 472 := by
  refine a_pos_of (p := 11) (q := 1877) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_473 : 0 < OMA.S_oeis_a069360.a 473 := by
  refine a_pos_of (p := 3) (q := 1889) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_474 : 0 < OMA.S_oeis_a069360.a 474 := by
  refine a_pos_of (p := 7) (q := 1889) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_475 : 0 < OMA.S_oeis_a069360.a 475 := by
  refine a_pos_of (p := 11) (q := 1889) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_476 : 0 < OMA.S_oeis_a069360.a 476 := by
  refine a_pos_of (p := 3) (q := 1901) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_477 : 0 < OMA.S_oeis_a069360.a 477 := by
  refine a_pos_of (p := 7) (q := 1901) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_478 : 0 < OMA.S_oeis_a069360.a 478 := by
  refine a_pos_of (p := 5) (q := 1907) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_479 : 0 < OMA.S_oeis_a069360.a 479 := by
  refine a_pos_of (p := 3) (q := 1913) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_480 : 0 < OMA.S_oeis_a069360.a 480 := by
  refine a_pos_of (p := 7) (q := 1913) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_481 : 0 < OMA.S_oeis_a069360.a 481 := by
  refine a_pos_of (p := 11) (q := 1913) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_482 : 0 < OMA.S_oeis_a069360.a 482 := by
  refine a_pos_of (p := 61) (q := 1867) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_483 : 0 < OMA.S_oeis_a069360.a 483 := by
  refine a_pos_of (p := 19) (q := 1913) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_484 : 0 < OMA.S_oeis_a069360.a 484 := by
  refine a_pos_of (p := 3) (q := 1933) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_485 : 0 < OMA.S_oeis_a069360.a 485 := by
  refine a_pos_of (p := 7) (q := 1933) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_486 : 0 < OMA.S_oeis_a069360.a 486 := by
  refine a_pos_of (p := 11) (q := 1933) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_487 : 0 < OMA.S_oeis_a069360.a 487 := by
  refine a_pos_of (p := 17) (q := 1931) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_488 : 0 < OMA.S_oeis_a069360.a 488 := by
  refine a_pos_of (p := 3) (q := 1949) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_489 : 0 < OMA.S_oeis_a069360.a 489 := by
  refine a_pos_of (p := 5) (q := 1951) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_490 : 0 < OMA.S_oeis_a069360.a 490 := by
  refine a_pos_of (p := 11) (q := 1949) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_491 : 0 < OMA.S_oeis_a069360.a 491 := by
  refine a_pos_of (p := 13) (q := 1951) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_492 : 0 < OMA.S_oeis_a069360.a 492 := by
  refine a_pos_of (p := 17) (q := 1951) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_493 : 0 < OMA.S_oeis_a069360.a 493 := by
  refine a_pos_of (p := 23) (q := 1949) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_494 : 0 < OMA.S_oeis_a069360.a 494 := by
  refine a_pos_of (p := 3) (q := 1973) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_495 : 0 < OMA.S_oeis_a069360.a 495 := by
  refine a_pos_of (p := 7) (q := 1973) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_496 : 0 < OMA.S_oeis_a069360.a 496 := by
  refine a_pos_of (p := 5) (q := 1979) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_497 : 0 < OMA.S_oeis_a069360.a 497 := by
  refine a_pos_of (p := 37) (q := 1951) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_498 : 0 < OMA.S_oeis_a069360.a 498 := by
  refine a_pos_of (p := 5) (q := 1987) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_499 : 0 < OMA.S_oeis_a069360.a 499 := by
  refine a_pos_of (p := 3) (q := 1993) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_500 : 0 < OMA.S_oeis_a069360.a 500 := by
  refine a_pos_of (p := 3) (q := 1997) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_501 : 0 < OMA.S_oeis_a069360.a 501 := by
  refine a_pos_of (p := 5) (q := 1999) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_502 : 0 < OMA.S_oeis_a069360.a 502 := by
  refine a_pos_of (p := 5) (q := 2003) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_503 : 0 < OMA.S_oeis_a069360.a 503 := by
  refine a_pos_of (p := 13) (q := 1999) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_504 : 0 < OMA.S_oeis_a069360.a 504 := by
  refine a_pos_of (p := 5) (q := 2011) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_505 : 0 < OMA.S_oeis_a069360.a 505 := by
  refine a_pos_of (p := 3) (q := 2017) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_506 : 0 < OMA.S_oeis_a069360.a 506 := by
  refine a_pos_of (p := 7) (q := 2017) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_507 : 0 < OMA.S_oeis_a069360.a 507 := by
  refine a_pos_of (p := 11) (q := 2017) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_508 : 0 < OMA.S_oeis_a069360.a 508 := by
  refine a_pos_of (p := 3) (q := 2029) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_509 : 0 < OMA.S_oeis_a069360.a 509 := by
  refine a_pos_of (p := 7) (q := 2029) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_510 : 0 < OMA.S_oeis_a069360.a 510 := by
  refine a_pos_of (p := 11) (q := 2029) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_511 : 0 < OMA.S_oeis_a069360.a 511 := by
  refine a_pos_of (p := 5) (q := 2039) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_512 : 0 < OMA.S_oeis_a069360.a 512 := by
  refine a_pos_of (p := 19) (q := 2029) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_513 : 0 < OMA.S_oeis_a069360.a 513 := by
  refine a_pos_of (p := 13) (q := 2039) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_514 : 0 < OMA.S_oeis_a069360.a 514 := by
  refine a_pos_of (p := 3) (q := 2053) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_515 : 0 < OMA.S_oeis_a069360.a 515 := by
  refine a_pos_of (p := 7) (q := 2053) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_516 : 0 < OMA.S_oeis_a069360.a 516 := by
  refine a_pos_of (p := 11) (q := 2053) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_517 : 0 < OMA.S_oeis_a069360.a 517 := by
  refine a_pos_of (p := 5) (q := 2063) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_518 : 0 < OMA.S_oeis_a069360.a 518 := by
  refine a_pos_of (p := 3) (q := 2069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_519 : 0 < OMA.S_oeis_a069360.a 519 := by
  refine a_pos_of (p := 7) (q := 2069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_520 : 0 < OMA.S_oeis_a069360.a 520 := by
  refine a_pos_of (p := 11) (q := 2069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_521 : 0 < OMA.S_oeis_a069360.a 521 := by
  refine a_pos_of (p := 3) (q := 2081) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_522 : 0 < OMA.S_oeis_a069360.a 522 := by
  refine a_pos_of (p := 5) (q := 2083) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_523 : 0 < OMA.S_oeis_a069360.a 523 := by
  refine a_pos_of (p := 3) (q := 2089) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_524 : 0 < OMA.S_oeis_a069360.a 524 := by
  refine a_pos_of (p := 7) (q := 2089) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_525 : 0 < OMA.S_oeis_a069360.a 525 := by
  refine a_pos_of (p := 11) (q := 2089) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_526 : 0 < OMA.S_oeis_a069360.a 526 := by
  refine a_pos_of (p := 5) (q := 2099) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_527 : 0 < OMA.S_oeis_a069360.a 527 := by
  refine a_pos_of (p := 19) (q := 2089) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_528 : 0 < OMA.S_oeis_a069360.a 528 := by
  refine a_pos_of (p := 13) (q := 2099) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_529 : 0 < OMA.S_oeis_a069360.a 529 := by
  refine a_pos_of (p := 3) (q := 2113) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_530 : 0 < OMA.S_oeis_a069360.a 530 := by
  refine a_pos_of (p := 7) (q := 2113) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_531 : 0 < OMA.S_oeis_a069360.a 531 := by
  refine a_pos_of (p := 11) (q := 2113) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_532 : 0 < OMA.S_oeis_a069360.a 532 := by
  refine a_pos_of (p := 17) (q := 2111) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_533 : 0 < OMA.S_oeis_a069360.a 533 := by
  refine a_pos_of (p := 3) (q := 2129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_534 : 0 < OMA.S_oeis_a069360.a 534 := by
  refine a_pos_of (p := 5) (q := 2131) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_535 : 0 < OMA.S_oeis_a069360.a 535 := by
  refine a_pos_of (p := 3) (q := 2137) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_536 : 0 < OMA.S_oeis_a069360.a 536 := by
  refine a_pos_of (p := 3) (q := 2141) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_537 : 0 < OMA.S_oeis_a069360.a 537 := by
  refine a_pos_of (p := 5) (q := 2143) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_538 : 0 < OMA.S_oeis_a069360.a 538 := by
  refine a_pos_of (p := 11) (q := 2141) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_539 : 0 < OMA.S_oeis_a069360.a 539 := by
  refine a_pos_of (p := 3) (q := 2153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_540 : 0 < OMA.S_oeis_a069360.a 540 := by
  refine a_pos_of (p := 7) (q := 2153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_541 : 0 < OMA.S_oeis_a069360.a 541 := by
  refine a_pos_of (p := 3) (q := 2161) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_542 : 0 < OMA.S_oeis_a069360.a 542 := by
  refine a_pos_of (p := 7) (q := 2161) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_543 : 0 < OMA.S_oeis_a069360.a 543 := by
  refine a_pos_of (p := 11) (q := 2161) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_544 : 0 < OMA.S_oeis_a069360.a 544 := by
  refine a_pos_of (p := 23) (q := 2153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_545 : 0 < OMA.S_oeis_a069360.a 545 := by
  refine a_pos_of (p := 19) (q := 2161) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_546 : 0 < OMA.S_oeis_a069360.a 546 := by
  refine a_pos_of (p := 5) (q := 2179) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_547 : 0 < OMA.S_oeis_a069360.a 547 := by
  refine a_pos_of (p := 47) (q := 2141) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_548 : 0 < OMA.S_oeis_a069360.a 548 := by
  refine a_pos_of (p := 13) (q := 2179) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_549 : 0 < OMA.S_oeis_a069360.a 549 := by
  refine a_pos_of (p := 17) (q := 2179) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_550 : 0 < OMA.S_oeis_a069360.a 550 := by
  refine a_pos_of (p := 47) (q := 2153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_551 : 0 < OMA.S_oeis_a069360.a 551 := by
  refine a_pos_of (p := 43) (q := 2161) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_552 : 0 < OMA.S_oeis_a069360.a 552 := by
  refine a_pos_of (p := 5) (q := 2203) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_553 : 0 < OMA.S_oeis_a069360.a 553 := by
  refine a_pos_of (p := 5) (q := 2207) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_554 : 0 < OMA.S_oeis_a069360.a 554 := by
  refine a_pos_of (p := 3) (q := 2213) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_555 : 0 < OMA.S_oeis_a069360.a 555 := by
  refine a_pos_of (p := 7) (q := 2213) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_556 : 0 < OMA.S_oeis_a069360.a 556 := by
  refine a_pos_of (p := 3) (q := 2221) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_557 : 0 < OMA.S_oeis_a069360.a 557 := by
  refine a_pos_of (p := 7) (q := 2221) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_558 : 0 < OMA.S_oeis_a069360.a 558 := by
  refine a_pos_of (p := 11) (q := 2221) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_559 : 0 < OMA.S_oeis_a069360.a 559 := by
  refine a_pos_of (p := 23) (q := 2213) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_560 : 0 < OMA.S_oeis_a069360.a 560 := by
  refine a_pos_of (p := 3) (q := 2237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_561 : 0 < OMA.S_oeis_a069360.a 561 := by
  refine a_pos_of (p := 5) (q := 2239) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_562 : 0 < OMA.S_oeis_a069360.a 562 := by
  refine a_pos_of (p := 5) (q := 2243) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_563 : 0 < OMA.S_oeis_a069360.a 563 := by
  refine a_pos_of (p := 13) (q := 2239) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_564 : 0 < OMA.S_oeis_a069360.a 564 := by
  refine a_pos_of (p := 5) (q := 2251) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_565 : 0 < OMA.S_oeis_a069360.a 565 := by
  refine a_pos_of (p := 17) (q := 2243) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_566 : 0 < OMA.S_oeis_a069360.a 566 := by
  refine a_pos_of (p := 13) (q := 2251) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_567 : 0 < OMA.S_oeis_a069360.a 567 := by
  refine a_pos_of (p := 17) (q := 2251) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_568 : 0 < OMA.S_oeis_a069360.a 568 := by
  refine a_pos_of (p := 3) (q := 2269) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_569 : 0 < OMA.S_oeis_a069360.a 569 := by
  refine a_pos_of (p := 3) (q := 2273) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_570 : 0 < OMA.S_oeis_a069360.a 570 := by
  refine a_pos_of (p := 7) (q := 2273) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_571 : 0 < OMA.S_oeis_a069360.a 571 := by
  refine a_pos_of (p := 3) (q := 2281) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_572 : 0 < OMA.S_oeis_a069360.a 572 := by
  refine a_pos_of (p := 7) (q := 2281) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_573 : 0 < OMA.S_oeis_a069360.a 573 := by
  refine a_pos_of (p := 5) (q := 2287) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_574 : 0 < OMA.S_oeis_a069360.a 574 := by
  refine a_pos_of (p := 3) (q := 2293) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_575 : 0 < OMA.S_oeis_a069360.a 575 := by
  refine a_pos_of (p := 3) (q := 2297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_576 : 0 < OMA.S_oeis_a069360.a 576 := by
  refine a_pos_of (p := 7) (q := 2297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_577 : 0 < OMA.S_oeis_a069360.a 577 := by
  refine a_pos_of (p := 11) (q := 2297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_578 : 0 < OMA.S_oeis_a069360.a 578 := by
  refine a_pos_of (p := 3) (q := 2309) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_579 : 0 < OMA.S_oeis_a069360.a 579 := by
  refine a_pos_of (p := 5) (q := 2311) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_580 : 0 < OMA.S_oeis_a069360.a 580 := by
  refine a_pos_of (p := 11) (q := 2309) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_581 : 0 < OMA.S_oeis_a069360.a 581 := by
  refine a_pos_of (p := 13) (q := 2311) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_582 : 0 < OMA.S_oeis_a069360.a 582 := by
  refine a_pos_of (p := 17) (q := 2311) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_583 : 0 < OMA.S_oeis_a069360.a 583 := by
  refine a_pos_of (p := 23) (q := 2309) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_584 : 0 < OMA.S_oeis_a069360.a 584 := by
  refine a_pos_of (p := 3) (q := 2333) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_585 : 0 < OMA.S_oeis_a069360.a 585 := by
  refine a_pos_of (p := 7) (q := 2333) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_586 : 0 < OMA.S_oeis_a069360.a 586 := by
  refine a_pos_of (p := 3) (q := 2341) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_587 : 0 < OMA.S_oeis_a069360.a 587 := by
  refine a_pos_of (p := 7) (q := 2341) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_588 : 0 < OMA.S_oeis_a069360.a 588 := by
  refine a_pos_of (p := 5) (q := 2347) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_589 : 0 < OMA.S_oeis_a069360.a 589 := by
  refine a_pos_of (p := 5) (q := 2351) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_590 : 0 < OMA.S_oeis_a069360.a 590 := by
  refine a_pos_of (p := 3) (q := 2357) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_591 : 0 < OMA.S_oeis_a069360.a 591 := by
  refine a_pos_of (p := 7) (q := 2357) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_592 : 0 < OMA.S_oeis_a069360.a 592 := by
  refine a_pos_of (p := 11) (q := 2357) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_593 : 0 < OMA.S_oeis_a069360.a 593 := by
  refine a_pos_of (p := 31) (q := 2341) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_594 : 0 < OMA.S_oeis_a069360.a 594 := by
  refine a_pos_of (p := 5) (q := 2371) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_595 : 0 < OMA.S_oeis_a069360.a 595 := by
  refine a_pos_of (p := 3) (q := 2377) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_596 : 0 < OMA.S_oeis_a069360.a 596 := by
  refine a_pos_of (p := 3) (q := 2381) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_597 : 0 < OMA.S_oeis_a069360.a 597 := by
  refine a_pos_of (p := 5) (q := 2383) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_598 : 0 < OMA.S_oeis_a069360.a 598 := by
  refine a_pos_of (p := 3) (q := 2389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_599 : 0 < OMA.S_oeis_a069360.a 599 := by
  refine a_pos_of (p := 3) (q := 2393) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_600 : 0 < OMA.S_oeis_a069360.a 600 := by
  refine a_pos_of (p := 7) (q := 2393) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_601 : 0 < OMA.S_oeis_a069360.a 601 := by
  refine a_pos_of (p := 5) (q := 2399) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_602 : 0 < OMA.S_oeis_a069360.a 602 := by
  refine a_pos_of (p := 19) (q := 2389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_603 : 0 < OMA.S_oeis_a069360.a 603 := by
  refine a_pos_of (p := 13) (q := 2399) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_604 : 0 < OMA.S_oeis_a069360.a 604 := by
  refine a_pos_of (p := 5) (q := 2411) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_605 : 0 < OMA.S_oeis_a069360.a 605 := by
  refine a_pos_of (p := 3) (q := 2417) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_606 : 0 < OMA.S_oeis_a069360.a 606 := by
  refine a_pos_of (p := 7) (q := 2417) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_607 : 0 < OMA.S_oeis_a069360.a 607 := by
  refine a_pos_of (p := 5) (q := 2423) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_608 : 0 < OMA.S_oeis_a069360.a 608 := by
  refine a_pos_of (p := 43) (q := 2389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_609 : 0 < OMA.S_oeis_a069360.a 609 := by
  refine a_pos_of (p := 13) (q := 2423) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_610 : 0 < OMA.S_oeis_a069360.a 610 := by
  refine a_pos_of (p := 3) (q := 2437) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_611 : 0 < OMA.S_oeis_a069360.a 611 := by
  refine a_pos_of (p := 3) (q := 2441) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_612 : 0 < OMA.S_oeis_a069360.a 612 := by
  refine a_pos_of (p := 7) (q := 2441) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_613 : 0 < OMA.S_oeis_a069360.a 613 := by
  refine a_pos_of (p := 5) (q := 2447) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_614 : 0 < OMA.S_oeis_a069360.a 614 := by
  refine a_pos_of (p := 19) (q := 2437) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_615 : 0 < OMA.S_oeis_a069360.a 615 := by
  refine a_pos_of (p := 13) (q := 2447) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_616 : 0 < OMA.S_oeis_a069360.a 616 := by
  refine a_pos_of (p := 5) (q := 2459) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_617 : 0 < OMA.S_oeis_a069360.a 617 := by
  refine a_pos_of (p := 31) (q := 2437) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_618 : 0 < OMA.S_oeis_a069360.a 618 := by
  refine a_pos_of (p := 5) (q := 2467) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_619 : 0 < OMA.S_oeis_a069360.a 619 := by
  refine a_pos_of (p := 3) (q := 2473) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_620 : 0 < OMA.S_oeis_a069360.a 620 := by
  refine a_pos_of (p := 3) (q := 2477) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_621 : 0 < OMA.S_oeis_a069360.a 621 := by
  refine a_pos_of (p := 7) (q := 2477) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_622 : 0 < OMA.S_oeis_a069360.a 622 := by
  refine a_pos_of (p := 11) (q := 2477) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_623 : 0 < OMA.S_oeis_a069360.a 623 := by
  refine a_pos_of (p := 19) (q := 2473) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_624 : 0 < OMA.S_oeis_a069360.a 624 := by
  refine a_pos_of (p := 19) (q := 2477) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_625 : 0 < OMA.S_oeis_a069360.a 625 := by
  refine a_pos_of (p := 23) (q := 2477) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_626 : 0 < OMA.S_oeis_a069360.a 626 := by
  refine a_pos_of (p := 31) (q := 2473) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_627 : 0 < OMA.S_oeis_a069360.a 627 := by
  refine a_pos_of (p := 5) (q := 2503) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_628 : 0 < OMA.S_oeis_a069360.a 628 := by
  refine a_pos_of (p := 53) (q := 2459) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_629 : 0 < OMA.S_oeis_a069360.a 629 := by
  refine a_pos_of (p := 13) (q := 2503) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_630 : 0 < OMA.S_oeis_a069360.a 630 := by
  refine a_pos_of (p := 17) (q := 2503) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_631 : 0 < OMA.S_oeis_a069360.a 631 := by
  refine a_pos_of (p := 3) (q := 2521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_632 : 0 < OMA.S_oeis_a069360.a 632 := by
  refine a_pos_of (p := 7) (q := 2521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_633 : 0 < OMA.S_oeis_a069360.a 633 := by
  refine a_pos_of (p := 11) (q := 2521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_634 : 0 < OMA.S_oeis_a069360.a 634 := by
  refine a_pos_of (p := 5) (q := 2531) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_635 : 0 < OMA.S_oeis_a069360.a 635 := by
  refine a_pos_of (p := 19) (q := 2521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_636 : 0 < OMA.S_oeis_a069360.a 636 := by
  refine a_pos_of (p := 5) (q := 2539) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_637 : 0 < OMA.S_oeis_a069360.a 637 := by
  refine a_pos_of (p := 5) (q := 2543) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_638 : 0 < OMA.S_oeis_a069360.a 638 := by
  refine a_pos_of (p := 3) (q := 2549) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_639 : 0 < OMA.S_oeis_a069360.a 639 := by
  refine a_pos_of (p := 5) (q := 2551) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_640 : 0 < OMA.S_oeis_a069360.a 640 := by
  refine a_pos_of (p := 3) (q := 2557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_641 : 0 < OMA.S_oeis_a069360.a 641 := by
  refine a_pos_of (p := 7) (q := 2557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_642 : 0 < OMA.S_oeis_a069360.a 642 := by
  refine a_pos_of (p := 11) (q := 2557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_643 : 0 < OMA.S_oeis_a069360.a 643 := by
  refine a_pos_of (p := 23) (q := 2549) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_644 : 0 < OMA.S_oeis_a069360.a 644 := by
  refine a_pos_of (p := 19) (q := 2557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_645 : 0 < OMA.S_oeis_a069360.a 645 := by
  refine a_pos_of (p := 23) (q := 2557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_646 : 0 < OMA.S_oeis_a069360.a 646 := by
  refine a_pos_of (p := 5) (q := 2579) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_647 : 0 < OMA.S_oeis_a069360.a 647 := by
  refine a_pos_of (p := 31) (q := 2557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_648 : 0 < OMA.S_oeis_a069360.a 648 := by
  refine a_pos_of (p := 13) (q := 2579) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_649 : 0 < OMA.S_oeis_a069360.a 649 := by
  refine a_pos_of (p := 3) (q := 2593) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_650 : 0 < OMA.S_oeis_a069360.a 650 := by
  refine a_pos_of (p := 7) (q := 2593) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_651 : 0 < OMA.S_oeis_a069360.a 651 := by
  refine a_pos_of (p := 11) (q := 2593) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_652 : 0 < OMA.S_oeis_a069360.a 652 := by
  refine a_pos_of (p := 17) (q := 2591) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_653 : 0 < OMA.S_oeis_a069360.a 653 := by
  refine a_pos_of (p := 3) (q := 2609) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_654 : 0 < OMA.S_oeis_a069360.a 654 := by
  refine a_pos_of (p := 7) (q := 2609) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_655 : 0 < OMA.S_oeis_a069360.a 655 := by
  refine a_pos_of (p := 3) (q := 2617) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_656 : 0 < OMA.S_oeis_a069360.a 656 := by
  refine a_pos_of (p := 3) (q := 2621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_657 : 0 < OMA.S_oeis_a069360.a 657 := by
  refine a_pos_of (p := 7) (q := 2621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_658 : 0 < OMA.S_oeis_a069360.a 658 := by
  refine a_pos_of (p := 11) (q := 2621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_659 : 0 < OMA.S_oeis_a069360.a 659 := by
  refine a_pos_of (p := 3) (q := 2633) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_660 : 0 < OMA.S_oeis_a069360.a 660 := by
  refine a_pos_of (p := 7) (q := 2633) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_661 : 0 < OMA.S_oeis_a069360.a 661 := by
  refine a_pos_of (p := 11) (q := 2633) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_662 : 0 < OMA.S_oeis_a069360.a 662 := by
  refine a_pos_of (p := 31) (q := 2617) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_663 : 0 < OMA.S_oeis_a069360.a 663 := by
  refine a_pos_of (p := 5) (q := 2647) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_664 : 0 < OMA.S_oeis_a069360.a 664 := by
  refine a_pos_of (p := 23) (q := 2633) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_665 : 0 < OMA.S_oeis_a069360.a 665 := by
  refine a_pos_of (p := 3) (q := 2657) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_666 : 0 < OMA.S_oeis_a069360.a 666 := by
  refine a_pos_of (p := 5) (q := 2659) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_667 : 0 < OMA.S_oeis_a069360.a 667 := by
  refine a_pos_of (p := 5) (q := 2663) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_668 : 0 < OMA.S_oeis_a069360.a 668 := by
  refine a_pos_of (p := 13) (q := 2659) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_669 : 0 < OMA.S_oeis_a069360.a 669 := by
  refine a_pos_of (p := 5) (q := 2671) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_670 : 0 < OMA.S_oeis_a069360.a 670 := by
  refine a_pos_of (p := 3) (q := 2677) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_671 : 0 < OMA.S_oeis_a069360.a 671 := by
  refine a_pos_of (p := 7) (q := 2677) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_672 : 0 < OMA.S_oeis_a069360.a 672 := by
  refine a_pos_of (p := 5) (q := 2683) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_673 : 0 < OMA.S_oeis_a069360.a 673 := by
  refine a_pos_of (p := 3) (q := 2689) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_674 : 0 < OMA.S_oeis_a069360.a 674 := by
  refine a_pos_of (p := 3) (q := 2693) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_675 : 0 < OMA.S_oeis_a069360.a 675 := by
  refine a_pos_of (p := 7) (q := 2693) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_676 : 0 < OMA.S_oeis_a069360.a 676 := by
  refine a_pos_of (p := 5) (q := 2699) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_677 : 0 < OMA.S_oeis_a069360.a 677 := by
  refine a_pos_of (p := 19) (q := 2689) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_678 : 0 < OMA.S_oeis_a069360.a 678 := by
  refine a_pos_of (p := 5) (q := 2707) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_679 : 0 < OMA.S_oeis_a069360.a 679 := by
  refine a_pos_of (p := 3) (q := 2713) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_680 : 0 < OMA.S_oeis_a069360.a 680 := by
  refine a_pos_of (p := 7) (q := 2713) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_681 : 0 < OMA.S_oeis_a069360.a 681 := by
  refine a_pos_of (p := 5) (q := 2719) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_682 : 0 < OMA.S_oeis_a069360.a 682 := by
  refine a_pos_of (p := 17) (q := 2711) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_683 : 0 < OMA.S_oeis_a069360.a 683 := by
  refine a_pos_of (p := 3) (q := 2729) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_684 : 0 < OMA.S_oeis_a069360.a 684 := by
  refine a_pos_of (p := 5) (q := 2731) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_685 : 0 < OMA.S_oeis_a069360.a 685 := by
  refine a_pos_of (p := 11) (q := 2729) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_686 : 0 < OMA.S_oeis_a069360.a 686 := by
  refine a_pos_of (p := 3) (q := 2741) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_687 : 0 < OMA.S_oeis_a069360.a 687 := by
  refine a_pos_of (p := 7) (q := 2741) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_688 : 0 < OMA.S_oeis_a069360.a 688 := by
  refine a_pos_of (p := 3) (q := 2749) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_689 : 0 < OMA.S_oeis_a069360.a 689 := by
  refine a_pos_of (p := 3) (q := 2753) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_690 : 0 < OMA.S_oeis_a069360.a 690 := by
  refine a_pos_of (p := 7) (q := 2753) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_691 : 0 < OMA.S_oeis_a069360.a 691 := by
  refine a_pos_of (p := 11) (q := 2753) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_692 : 0 < OMA.S_oeis_a069360.a 692 := by
  refine a_pos_of (p := 19) (q := 2749) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_693 : 0 < OMA.S_oeis_a069360.a 693 := by
  refine a_pos_of (p := 5) (q := 2767) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_694 : 0 < OMA.S_oeis_a069360.a 694 := by
  refine a_pos_of (p := 23) (q := 2753) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_695 : 0 < OMA.S_oeis_a069360.a 695 := by
  refine a_pos_of (p := 3) (q := 2777) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_696 : 0 < OMA.S_oeis_a069360.a 696 := by
  refine a_pos_of (p := 7) (q := 2777) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_697 : 0 < OMA.S_oeis_a069360.a 697 := by
  refine a_pos_of (p := 11) (q := 2777) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_698 : 0 < OMA.S_oeis_a069360.a 698 := by
  refine a_pos_of (p := 3) (q := 2789) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_699 : 0 < OMA.S_oeis_a069360.a 699 := by
  refine a_pos_of (p := 5) (q := 2791) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_700 : 0 < OMA.S_oeis_a069360.a 700 := by
  refine a_pos_of (p := 3) (q := 2797) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_701 : 0 < OMA.S_oeis_a069360.a 701 := by
  refine a_pos_of (p := 3) (q := 2801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_702 : 0 < OMA.S_oeis_a069360.a 702 := by
  refine a_pos_of (p := 5) (q := 2803) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_703 : 0 < OMA.S_oeis_a069360.a 703 := by
  refine a_pos_of (p := 11) (q := 2801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_704 : 0 < OMA.S_oeis_a069360.a 704 := by
  refine a_pos_of (p := 13) (q := 2803) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_705 : 0 < OMA.S_oeis_a069360.a 705 := by
  refine a_pos_of (p := 17) (q := 2803) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_706 : 0 < OMA.S_oeis_a069360.a 706 := by
  refine a_pos_of (p := 5) (q := 2819) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_707 : 0 < OMA.S_oeis_a069360.a 707 := by
  refine a_pos_of (p := 31) (q := 2797) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_708 : 0 < OMA.S_oeis_a069360.a 708 := by
  refine a_pos_of (p := 13) (q := 2819) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_709 : 0 < OMA.S_oeis_a069360.a 709 := by
  refine a_pos_of (p := 3) (q := 2833) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_710 : 0 < OMA.S_oeis_a069360.a 710 := by
  refine a_pos_of (p := 3) (q := 2837) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_711 : 0 < OMA.S_oeis_a069360.a 711 := by
  refine a_pos_of (p := 7) (q := 2837) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_712 : 0 < OMA.S_oeis_a069360.a 712 := by
  refine a_pos_of (p := 5) (q := 2843) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_713 : 0 < OMA.S_oeis_a069360.a 713 := by
  refine a_pos_of (p := 19) (q := 2833) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_714 : 0 < OMA.S_oeis_a069360.a 714 := by
  refine a_pos_of (p := 5) (q := 2851) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_715 : 0 < OMA.S_oeis_a069360.a 715 := by
  refine a_pos_of (p := 3) (q := 2857) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_716 : 0 < OMA.S_oeis_a069360.a 716 := by
  refine a_pos_of (p := 3) (q := 2861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_717 : 0 < OMA.S_oeis_a069360.a 717 := by
  refine a_pos_of (p := 7) (q := 2861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_718 : 0 < OMA.S_oeis_a069360.a 718 := by
  refine a_pos_of (p := 11) (q := 2861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_719 : 0 < OMA.S_oeis_a069360.a 719 := by
  refine a_pos_of (p := 19) (q := 2857) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_720 : 0 < OMA.S_oeis_a069360.a 720 := by
  refine a_pos_of (p := 19) (q := 2861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_721 : 0 < OMA.S_oeis_a069360.a 721 := by
  refine a_pos_of (p := 5) (q := 2879) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_722 : 0 < OMA.S_oeis_a069360.a 722 := by
  refine a_pos_of (p := 31) (q := 2857) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_723 : 0 < OMA.S_oeis_a069360.a 723 := by
  refine a_pos_of (p := 5) (q := 2887) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_724 : 0 < OMA.S_oeis_a069360.a 724 := by
  refine a_pos_of (p := 17) (q := 2879) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_725 : 0 < OMA.S_oeis_a069360.a 725 := by
  refine a_pos_of (p := 3) (q := 2897) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_726 : 0 < OMA.S_oeis_a069360.a 726 := by
  refine a_pos_of (p := 7) (q := 2897) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_727 : 0 < OMA.S_oeis_a069360.a 727 := by
  refine a_pos_of (p := 5) (q := 2903) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_728 : 0 < OMA.S_oeis_a069360.a 728 := by
  refine a_pos_of (p := 3) (q := 2909) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_729 : 0 < OMA.S_oeis_a069360.a 729 := by
  refine a_pos_of (p := 7) (q := 2909) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_730 : 0 < OMA.S_oeis_a069360.a 730 := by
  refine a_pos_of (p := 3) (q := 2917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_731 : 0 < OMA.S_oeis_a069360.a 731 := by
  refine a_pos_of (p := 7) (q := 2917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_732 : 0 < OMA.S_oeis_a069360.a 732 := by
  refine a_pos_of (p := 11) (q := 2917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_733 : 0 < OMA.S_oeis_a069360.a 733 := by
  refine a_pos_of (p := 5) (q := 2927) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_734 : 0 < OMA.S_oeis_a069360.a 734 := by
  refine a_pos_of (p := 19) (q := 2917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_735 : 0 < OMA.S_oeis_a069360.a 735 := by
  refine a_pos_of (p := 13) (q := 2927) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_736 : 0 < OMA.S_oeis_a069360.a 736 := by
  refine a_pos_of (p := 5) (q := 2939) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_737 : 0 < OMA.S_oeis_a069360.a 737 := by
  refine a_pos_of (p := 31) (q := 2917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_738 : 0 < OMA.S_oeis_a069360.a 738 := by
  refine a_pos_of (p := 13) (q := 2939) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_739 : 0 < OMA.S_oeis_a069360.a 739 := by
  refine a_pos_of (p := 3) (q := 2953) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_740 : 0 < OMA.S_oeis_a069360.a 740 := by
  refine a_pos_of (p := 3) (q := 2957) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_741 : 0 < OMA.S_oeis_a069360.a 741 := by
  refine a_pos_of (p := 7) (q := 2957) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_742 : 0 < OMA.S_oeis_a069360.a 742 := by
  refine a_pos_of (p := 5) (q := 2963) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_743 : 0 < OMA.S_oeis_a069360.a 743 := by
  refine a_pos_of (p := 3) (q := 2969) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_744 : 0 < OMA.S_oeis_a069360.a 744 := by
  refine a_pos_of (p := 5) (q := 2971) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_745 : 0 < OMA.S_oeis_a069360.a 745 := by
  refine a_pos_of (p := 11) (q := 2969) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_746 : 0 < OMA.S_oeis_a069360.a 746 := by
  refine a_pos_of (p := 13) (q := 2971) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_747 : 0 < OMA.S_oeis_a069360.a 747 := by
  refine a_pos_of (p := 17) (q := 2971) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_748 : 0 < OMA.S_oeis_a069360.a 748 := by
  refine a_pos_of (p := 23) (q := 2969) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_749 : 0 < OMA.S_oeis_a069360.a 749 := by
  refine a_pos_of (p := 43) (q := 2953) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_750 : 0 < OMA.S_oeis_a069360.a 750 := by
  refine a_pos_of (p := 29) (q := 2971) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_751 : 0 < OMA.S_oeis_a069360.a 751 := by
  refine a_pos_of (p := 3) (q := 3001) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_752 : 0 < OMA.S_oeis_a069360.a 752 := by
  refine a_pos_of (p := 7) (q := 3001) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_753 : 0 < OMA.S_oeis_a069360.a 753 := by
  refine a_pos_of (p := 11) (q := 3001) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_754 : 0 < OMA.S_oeis_a069360.a 754 := by
  refine a_pos_of (p := 5) (q := 3011) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_755 : 0 < OMA.S_oeis_a069360.a 755 := by
  refine a_pos_of (p := 19) (q := 3001) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_756 : 0 < OMA.S_oeis_a069360.a 756 := by
  refine a_pos_of (p := 5) (q := 3019) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_757 : 0 < OMA.S_oeis_a069360.a 757 := by
  refine a_pos_of (p := 5) (q := 3023) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_758 : 0 < OMA.S_oeis_a069360.a 758 := by
  refine a_pos_of (p := 13) (q := 3019) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_759 : 0 < OMA.S_oeis_a069360.a 759 := by
  refine a_pos_of (p := 13) (q := 3023) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_760 : 0 < OMA.S_oeis_a069360.a 760 := by
  refine a_pos_of (p := 3) (q := 3037) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_761 : 0 < OMA.S_oeis_a069360.a 761 := by
  refine a_pos_of (p := 3) (q := 3041) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_762 : 0 < OMA.S_oeis_a069360.a 762 := by
  refine a_pos_of (p := 7) (q := 3041) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_763 : 0 < OMA.S_oeis_a069360.a 763 := by
  refine a_pos_of (p := 3) (q := 3049) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_764 : 0 < OMA.S_oeis_a069360.a 764 := by
  refine a_pos_of (p := 7) (q := 3049) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_765 : 0 < OMA.S_oeis_a069360.a 765 := by
  refine a_pos_of (p := 11) (q := 3049) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_766 : 0 < OMA.S_oeis_a069360.a 766 := by
  refine a_pos_of (p := 3) (q := 3061) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_767 : 0 < OMA.S_oeis_a069360.a 767 := by
  refine a_pos_of (p := 7) (q := 3061) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_768 : 0 < OMA.S_oeis_a069360.a 768 := by
  refine a_pos_of (p := 5) (q := 3067) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_769 : 0 < OMA.S_oeis_a069360.a 769 := by
  refine a_pos_of (p := 53) (q := 3023) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_770 : 0 < OMA.S_oeis_a069360.a 770 := by
  refine a_pos_of (p := 13) (q := 3067) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_771 : 0 < OMA.S_oeis_a069360.a 771 := by
  refine a_pos_of (p := 5) (q := 3079) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_772 : 0 < OMA.S_oeis_a069360.a 772 := by
  refine a_pos_of (p := 5) (q := 3083) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_773 : 0 < OMA.S_oeis_a069360.a 773 := by
  refine a_pos_of (p := 3) (q := 3089) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_774 : 0 < OMA.S_oeis_a069360.a 774 := by
  refine a_pos_of (p := 7) (q := 3089) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_775 : 0 < OMA.S_oeis_a069360.a 775 := by
  refine a_pos_of (p := 11) (q := 3089) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_776 : 0 < OMA.S_oeis_a069360.a 776 := by
  refine a_pos_of (p := 37) (q := 3067) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_777 : 0 < OMA.S_oeis_a069360.a 777 := by
  refine a_pos_of (p := 19) (q := 3089) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_778 : 0 < OMA.S_oeis_a069360.a 778 := by
  refine a_pos_of (p := 3) (q := 3109) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_779 : 0 < OMA.S_oeis_a069360.a 779 := by
  refine a_pos_of (p := 7) (q := 3109) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_780 : 0 < OMA.S_oeis_a069360.a 780 := by
  refine a_pos_of (p := 11) (q := 3109) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_781 : 0 < OMA.S_oeis_a069360.a 781 := by
  refine a_pos_of (p := 3) (q := 3121) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_782 : 0 < OMA.S_oeis_a069360.a 782 := by
  refine a_pos_of (p := 7) (q := 3121) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_783 : 0 < OMA.S_oeis_a069360.a 783 := by
  refine a_pos_of (p := 11) (q := 3121) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_784 : 0 < OMA.S_oeis_a069360.a 784 := by
  refine a_pos_of (p := 17) (q := 3119) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_785 : 0 < OMA.S_oeis_a069360.a 785 := by
  refine a_pos_of (p := 3) (q := 3137) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_786 : 0 < OMA.S_oeis_a069360.a 786 := by
  refine a_pos_of (p := 7) (q := 3137) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_787 : 0 < OMA.S_oeis_a069360.a 787 := by
  refine a_pos_of (p := 11) (q := 3137) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_788 : 0 < OMA.S_oeis_a069360.a 788 := by
  refine a_pos_of (p := 31) (q := 3121) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_789 : 0 < OMA.S_oeis_a069360.a 789 := by
  refine a_pos_of (p := 19) (q := 3137) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_790 : 0 < OMA.S_oeis_a069360.a 790 := by
  refine a_pos_of (p := 23) (q := 3137) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_791 : 0 < OMA.S_oeis_a069360.a 791 := by
  refine a_pos_of (p := 43) (q := 3121) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_792 : 0 < OMA.S_oeis_a069360.a 792 := by
  refine a_pos_of (p := 5) (q := 3163) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_793 : 0 < OMA.S_oeis_a069360.a 793 := by
  refine a_pos_of (p := 3) (q := 3169) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_794 : 0 < OMA.S_oeis_a069360.a 794 := by
  refine a_pos_of (p := 7) (q := 3169) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_795 : 0 < OMA.S_oeis_a069360.a 795 := by
  refine a_pos_of (p := 11) (q := 3169) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_796 : 0 < OMA.S_oeis_a069360.a 796 := by
  refine a_pos_of (p := 3) (q := 3181) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_797 : 0 < OMA.S_oeis_a069360.a 797 := by
  refine a_pos_of (p := 7) (q := 3181) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_798 : 0 < OMA.S_oeis_a069360.a 798 := by
  refine a_pos_of (p := 5) (q := 3187) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_799 : 0 < OMA.S_oeis_a069360.a 799 := by
  refine a_pos_of (p := 5) (q := 3191) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_800 : 0 < OMA.S_oeis_a069360.a 800 := by
  refine a_pos_of (p := 13) (q := 3187) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_801 : 0 < OMA.S_oeis_a069360.a 801 := by
  refine a_pos_of (p := 13) (q := 3191) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_802 : 0 < OMA.S_oeis_a069360.a 802 := by
  refine a_pos_of (p := 5) (q := 3203) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_803 : 0 < OMA.S_oeis_a069360.a 803 := by
  refine a_pos_of (p := 3) (q := 3209) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_804 : 0 < OMA.S_oeis_a069360.a 804 := by
  refine a_pos_of (p := 7) (q := 3209) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_805 : 0 < OMA.S_oeis_a069360.a 805 := by
  refine a_pos_of (p := 3) (q := 3217) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_806 : 0 < OMA.S_oeis_a069360.a 806 := by
  refine a_pos_of (p := 3) (q := 3221) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_807 : 0 < OMA.S_oeis_a069360.a 807 := by
  refine a_pos_of (p := 7) (q := 3221) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_808 : 0 < OMA.S_oeis_a069360.a 808 := by
  refine a_pos_of (p := 3) (q := 3229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_809 : 0 < OMA.S_oeis_a069360.a 809 := by
  refine a_pos_of (p := 7) (q := 3229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_810 : 0 < OMA.S_oeis_a069360.a 810 := by
  refine a_pos_of (p := 11) (q := 3229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_811 : 0 < OMA.S_oeis_a069360.a 811 := by
  refine a_pos_of (p := 23) (q := 3221) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_812 : 0 < OMA.S_oeis_a069360.a 812 := by
  refine a_pos_of (p := 19) (q := 3229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_813 : 0 < OMA.S_oeis_a069360.a 813 := by
  refine a_pos_of (p := 23) (q := 3229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_814 : 0 < OMA.S_oeis_a069360.a 814 := by
  refine a_pos_of (p := 3) (q := 3253) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_815 : 0 < OMA.S_oeis_a069360.a 815 := by
  refine a_pos_of (p := 3) (q := 3257) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_816 : 0 < OMA.S_oeis_a069360.a 816 := by
  refine a_pos_of (p := 5) (q := 3259) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_817 : 0 < OMA.S_oeis_a069360.a 817 := by
  refine a_pos_of (p := 11) (q := 3257) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_818 : 0 < OMA.S_oeis_a069360.a 818 := by
  refine a_pos_of (p := 13) (q := 3259) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_819 : 0 < OMA.S_oeis_a069360.a 819 := by
  refine a_pos_of (p := 5) (q := 3271) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_820 : 0 < OMA.S_oeis_a069360.a 820 := by
  refine a_pos_of (p := 23) (q := 3257) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_821 : 0 < OMA.S_oeis_a069360.a 821 := by
  refine a_pos_of (p := 13) (q := 3271) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_822 : 0 < OMA.S_oeis_a069360.a 822 := by
  refine a_pos_of (p := 17) (q := 3271) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_823 : 0 < OMA.S_oeis_a069360.a 823 := by
  refine a_pos_of (p := 41) (q := 3251) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_824 : 0 < OMA.S_oeis_a069360.a 824 := by
  refine a_pos_of (p := 37) (q := 3259) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_825 : 0 < OMA.S_oeis_a069360.a 825 := by
  refine a_pos_of (p := 29) (q := 3271) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_826 : 0 < OMA.S_oeis_a069360.a 826 := by
  refine a_pos_of (p := 3) (q := 3301) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_827 : 0 < OMA.S_oeis_a069360.a 827 := by
  refine a_pos_of (p := 7) (q := 3301) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_828 : 0 < OMA.S_oeis_a069360.a 828 := by
  refine a_pos_of (p := 5) (q := 3307) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_829 : 0 < OMA.S_oeis_a069360.a 829 := by
  refine a_pos_of (p := 3) (q := 3313) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_830 : 0 < OMA.S_oeis_a069360.a 830 := by
  refine a_pos_of (p := 7) (q := 3313) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_831 : 0 < OMA.S_oeis_a069360.a 831 := by
  refine a_pos_of (p := 5) (q := 3319) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_832 : 0 < OMA.S_oeis_a069360.a 832 := by
  refine a_pos_of (p := 5) (q := 3323) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_833 : 0 < OMA.S_oeis_a069360.a 833 := by
  refine a_pos_of (p := 3) (q := 3329) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_834 : 0 < OMA.S_oeis_a069360.a 834 := by
  refine a_pos_of (p := 5) (q := 3331) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_835 : 0 < OMA.S_oeis_a069360.a 835 := by
  refine a_pos_of (p := 11) (q := 3329) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_836 : 0 < OMA.S_oeis_a069360.a 836 := by
  refine a_pos_of (p := 13) (q := 3331) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_837 : 0 < OMA.S_oeis_a069360.a 837 := by
  refine a_pos_of (p := 5) (q := 3343) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_838 : 0 < OMA.S_oeis_a069360.a 838 := by
  refine a_pos_of (p := 5) (q := 3347) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_839 : 0 < OMA.S_oeis_a069360.a 839 := by
  refine a_pos_of (p := 13) (q := 3343) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_840 : 0 < OMA.S_oeis_a069360.a 840 := by
  refine a_pos_of (p := 13) (q := 3347) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_841 : 0 < OMA.S_oeis_a069360.a 841 := by
  refine a_pos_of (p := 3) (q := 3361) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_842 : 0 < OMA.S_oeis_a069360.a 842 := by
  refine a_pos_of (p := 7) (q := 3361) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_843 : 0 < OMA.S_oeis_a069360.a 843 := by
  refine a_pos_of (p := 11) (q := 3361) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_844 : 0 < OMA.S_oeis_a069360.a 844 := by
  refine a_pos_of (p := 3) (q := 3373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_845 : 0 < OMA.S_oeis_a069360.a 845 := by
  refine a_pos_of (p := 7) (q := 3373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_846 : 0 < OMA.S_oeis_a069360.a 846 := by
  refine a_pos_of (p := 11) (q := 3373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_847 : 0 < OMA.S_oeis_a069360.a 847 := by
  refine a_pos_of (p := 17) (q := 3371) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_848 : 0 < OMA.S_oeis_a069360.a 848 := by
  refine a_pos_of (p := 3) (q := 3389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_849 : 0 < OMA.S_oeis_a069360.a 849 := by
  refine a_pos_of (p := 5) (q := 3391) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_850 : 0 < OMA.S_oeis_a069360.a 850 := by
  refine a_pos_of (p := 11) (q := 3389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_851 : 0 < OMA.S_oeis_a069360.a 851 := by
  refine a_pos_of (p := 13) (q := 3391) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_852 : 0 < OMA.S_oeis_a069360.a 852 := by
  refine a_pos_of (p := 17) (q := 3391) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_853 : 0 < OMA.S_oeis_a069360.a 853 := by
  refine a_pos_of (p := 5) (q := 3407) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_854 : 0 < OMA.S_oeis_a069360.a 854 := by
  refine a_pos_of (p := 3) (q := 3413) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_855 : 0 < OMA.S_oeis_a069360.a 855 := by
  refine a_pos_of (p := 7) (q := 3413) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_856 : 0 < OMA.S_oeis_a069360.a 856 := by
  refine a_pos_of (p := 11) (q := 3413) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_857 : 0 < OMA.S_oeis_a069360.a 857 := by
  refine a_pos_of (p := 37) (q := 3391) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_858 : 0 < OMA.S_oeis_a069360.a 858 := by
  refine a_pos_of (p := 19) (q := 3413) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_859 : 0 < OMA.S_oeis_a069360.a 859 := by
  refine a_pos_of (p := 3) (q := 3433) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_860 : 0 < OMA.S_oeis_a069360.a 860 := by
  refine a_pos_of (p := 7) (q := 3433) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_861 : 0 < OMA.S_oeis_a069360.a 861 := by
  refine a_pos_of (p := 11) (q := 3433) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_862 : 0 < OMA.S_oeis_a069360.a 862 := by
  refine a_pos_of (p := 41) (q := 3407) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_863 : 0 < OMA.S_oeis_a069360.a 863 := by
  refine a_pos_of (p := 3) (q := 3449) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_864 : 0 < OMA.S_oeis_a069360.a 864 := by
  refine a_pos_of (p := 7) (q := 3449) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_865 : 0 < OMA.S_oeis_a069360.a 865 := by
  refine a_pos_of (p := 3) (q := 3457) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_866 : 0 < OMA.S_oeis_a069360.a 866 := by
  refine a_pos_of (p := 3) (q := 3461) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_867 : 0 < OMA.S_oeis_a069360.a 867 := by
  refine a_pos_of (p := 5) (q := 3463) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_868 : 0 < OMA.S_oeis_a069360.a 868 := by
  refine a_pos_of (p := 3) (q := 3469) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_869 : 0 < OMA.S_oeis_a069360.a 869 := by
  refine a_pos_of (p := 7) (q := 3469) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_870 : 0 < OMA.S_oeis_a069360.a 870 := by
  refine a_pos_of (p := 11) (q := 3469) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_871 : 0 < OMA.S_oeis_a069360.a 871 := by
  refine a_pos_of (p := 17) (q := 3467) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_872 : 0 < OMA.S_oeis_a069360.a 872 := by
  refine a_pos_of (p := 19) (q := 3469) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_873 : 0 < OMA.S_oeis_a069360.a 873 := by
  refine a_pos_of (p := 23) (q := 3469) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_874 : 0 < OMA.S_oeis_a069360.a 874 := by
  refine a_pos_of (p := 5) (q := 3491) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_875 : 0 < OMA.S_oeis_a069360.a 875 := by
  refine a_pos_of (p := 31) (q := 3469) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_876 : 0 < OMA.S_oeis_a069360.a 876 := by
  refine a_pos_of (p := 5) (q := 3499) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_877 : 0 < OMA.S_oeis_a069360.a 877 := by
  refine a_pos_of (p := 17) (q := 3491) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_878 : 0 < OMA.S_oeis_a069360.a 878 := by
  refine a_pos_of (p := 13) (q := 3499) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_879 : 0 < OMA.S_oeis_a069360.a 879 := by
  refine a_pos_of (p := 5) (q := 3511) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_880 : 0 < OMA.S_oeis_a069360.a 880 := by
  refine a_pos_of (p := 3) (q := 3517) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_881 : 0 < OMA.S_oeis_a069360.a 881 := by
  refine a_pos_of (p := 7) (q := 3517) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_882 : 0 < OMA.S_oeis_a069360.a 882 := by
  refine a_pos_of (p := 11) (q := 3517) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_883 : 0 < OMA.S_oeis_a069360.a 883 := by
  refine a_pos_of (p := 3) (q := 3529) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_884 : 0 < OMA.S_oeis_a069360.a 884 := by
  refine a_pos_of (p := 3) (q := 3533) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_885 : 0 < OMA.S_oeis_a069360.a 885 := by
  refine a_pos_of (p := 7) (q := 3533) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_886 : 0 < OMA.S_oeis_a069360.a 886 := by
  refine a_pos_of (p := 3) (q := 3541) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_887 : 0 < OMA.S_oeis_a069360.a 887 := by
  refine a_pos_of (p := 7) (q := 3541) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_888 : 0 < OMA.S_oeis_a069360.a 888 := by
  refine a_pos_of (p := 5) (q := 3547) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_889 : 0 < OMA.S_oeis_a069360.a 889 := by
  refine a_pos_of (p := 17) (q := 3539) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_890 : 0 < OMA.S_oeis_a069360.a 890 := by
  refine a_pos_of (p := 3) (q := 3557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_891 : 0 < OMA.S_oeis_a069360.a 891 := by
  refine a_pos_of (p := 5) (q := 3559) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_892 : 0 < OMA.S_oeis_a069360.a 892 := by
  refine a_pos_of (p := 11) (q := 3557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_893 : 0 < OMA.S_oeis_a069360.a 893 := by
  refine a_pos_of (p := 13) (q := 3559) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_894 : 0 < OMA.S_oeis_a069360.a 894 := by
  refine a_pos_of (p := 5) (q := 3571) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_895 : 0 < OMA.S_oeis_a069360.a 895 := by
  refine a_pos_of (p := 23) (q := 3557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_896 : 0 < OMA.S_oeis_a069360.a 896 := by
  refine a_pos_of (p := 3) (q := 3581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_897 : 0 < OMA.S_oeis_a069360.a 897 := by
  refine a_pos_of (p := 5) (q := 3583) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_898 : 0 < OMA.S_oeis_a069360.a 898 := by
  refine a_pos_of (p := 11) (q := 3581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_899 : 0 < OMA.S_oeis_a069360.a 899 := by
  refine a_pos_of (p := 3) (q := 3593) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_900 : 0 < OMA.S_oeis_a069360.a 900 := by
  refine a_pos_of (p := 7) (q := 3593) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_901 : 0 < OMA.S_oeis_a069360.a 901 := by
  refine a_pos_of (p := 11) (q := 3593) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_902 : 0 < OMA.S_oeis_a069360.a 902 := by
  refine a_pos_of (p := 37) (q := 3571) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_903 : 0 < OMA.S_oeis_a069360.a 903 := by
  refine a_pos_of (p := 5) (q := 3607) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_904 : 0 < OMA.S_oeis_a069360.a 904 := by
  refine a_pos_of (p := 3) (q := 3613) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_905 : 0 < OMA.S_oeis_a069360.a 905 := by
  refine a_pos_of (p := 3) (q := 3617) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_906 : 0 < OMA.S_oeis_a069360.a 906 := by
  refine a_pos_of (p := 7) (q := 3617) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_907 : 0 < OMA.S_oeis_a069360.a 907 := by
  refine a_pos_of (p := 5) (q := 3623) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_908 : 0 < OMA.S_oeis_a069360.a 908 := by
  refine a_pos_of (p := 19) (q := 3613) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_909 : 0 < OMA.S_oeis_a069360.a 909 := by
  refine a_pos_of (p := 5) (q := 3631) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_910 : 0 < OMA.S_oeis_a069360.a 910 := by
  refine a_pos_of (p := 3) (q := 3637) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_911 : 0 < OMA.S_oeis_a069360.a 911 := by
  refine a_pos_of (p := 7) (q := 3637) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_912 : 0 < OMA.S_oeis_a069360.a 912 := by
  refine a_pos_of (p := 5) (q := 3643) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_913 : 0 < OMA.S_oeis_a069360.a 913 := by
  refine a_pos_of (p := 29) (q := 3623) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_914 : 0 < OMA.S_oeis_a069360.a 914 := by
  refine a_pos_of (p := 13) (q := 3643) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_915 : 0 < OMA.S_oeis_a069360.a 915 := by
  refine a_pos_of (p := 17) (q := 3643) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_916 : 0 < OMA.S_oeis_a069360.a 916 := by
  refine a_pos_of (p := 5) (q := 3659) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_917 : 0 < OMA.S_oeis_a069360.a 917 := by
  refine a_pos_of (p := 31) (q := 3637) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_918 : 0 < OMA.S_oeis_a069360.a 918 := by
  refine a_pos_of (p := 13) (q := 3659) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_919 : 0 < OMA.S_oeis_a069360.a 919 := by
  refine a_pos_of (p := 3) (q := 3673) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_920 : 0 < OMA.S_oeis_a069360.a 920 := by
  refine a_pos_of (p := 3) (q := 3677) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_921 : 0 < OMA.S_oeis_a069360.a 921 := by
  refine a_pos_of (p := 7) (q := 3677) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_922 : 0 < OMA.S_oeis_a069360.a 922 := by
  refine a_pos_of (p := 11) (q := 3677) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_923 : 0 < OMA.S_oeis_a069360.a 923 := by
  refine a_pos_of (p := 19) (q := 3673) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_924 : 0 < OMA.S_oeis_a069360.a 924 := by
  refine a_pos_of (p := 5) (q := 3691) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_925 : 0 < OMA.S_oeis_a069360.a 925 := by
  refine a_pos_of (p := 3) (q := 3697) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_926 : 0 < OMA.S_oeis_a069360.a 926 := by
  refine a_pos_of (p := 3) (q := 3701) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_927 : 0 < OMA.S_oeis_a069360.a 927 := by
  refine a_pos_of (p := 7) (q := 3701) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_928 : 0 < OMA.S_oeis_a069360.a 928 := by
  refine a_pos_of (p := 3) (q := 3709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_929 : 0 < OMA.S_oeis_a069360.a 929 := by
  refine a_pos_of (p := 7) (q := 3709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_930 : 0 < OMA.S_oeis_a069360.a 930 := by
  refine a_pos_of (p := 11) (q := 3709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_931 : 0 < OMA.S_oeis_a069360.a 931 := by
  refine a_pos_of (p := 5) (q := 3719) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_932 : 0 < OMA.S_oeis_a069360.a 932 := by
  refine a_pos_of (p := 19) (q := 3709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_933 : 0 < OMA.S_oeis_a069360.a 933 := by
  refine a_pos_of (p := 5) (q := 3727) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_934 : 0 < OMA.S_oeis_a069360.a 934 := by
  refine a_pos_of (p := 3) (q := 3733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_935 : 0 < OMA.S_oeis_a069360.a 935 := by
  refine a_pos_of (p := 7) (q := 3733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_936 : 0 < OMA.S_oeis_a069360.a 936 := by
  refine a_pos_of (p := 5) (q := 3739) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_937 : 0 < OMA.S_oeis_a069360.a 937 := by
  refine a_pos_of (p := 29) (q := 3719) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_938 : 0 < OMA.S_oeis_a069360.a 938 := by
  refine a_pos_of (p := 13) (q := 3739) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_939 : 0 < OMA.S_oeis_a069360.a 939 := by
  refine a_pos_of (p := 17) (q := 3739) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_940 : 0 < OMA.S_oeis_a069360.a 940 := by
  refine a_pos_of (p := 41) (q := 3719) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_941 : 0 < OMA.S_oeis_a069360.a 941 := by
  refine a_pos_of (p := 3) (q := 3761) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_942 : 0 < OMA.S_oeis_a069360.a 942 := by
  refine a_pos_of (p := 7) (q := 3761) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_943 : 0 < OMA.S_oeis_a069360.a 943 := by
  refine a_pos_of (p := 3) (q := 3769) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_944 : 0 < OMA.S_oeis_a069360.a 944 := by
  refine a_pos_of (p := 7) (q := 3769) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_945 : 0 < OMA.S_oeis_a069360.a 945 := by
  refine a_pos_of (p := 11) (q := 3769) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_946 : 0 < OMA.S_oeis_a069360.a 946 := by
  refine a_pos_of (p := 5) (q := 3779) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_947 : 0 < OMA.S_oeis_a069360.a 947 := by
  refine a_pos_of (p := 19) (q := 3769) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_948 : 0 < OMA.S_oeis_a069360.a 948 := by
  refine a_pos_of (p := 13) (q := 3779) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_949 : 0 < OMA.S_oeis_a069360.a 949 := by
  refine a_pos_of (p := 3) (q := 3793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_950 : 0 < OMA.S_oeis_a069360.a 950 := by
  refine a_pos_of (p := 3) (q := 3797) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_951 : 0 < OMA.S_oeis_a069360.a 951 := by
  refine a_pos_of (p := 7) (q := 3797) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_952 : 0 < OMA.S_oeis_a069360.a 952 := by
  refine a_pos_of (p := 5) (q := 3803) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_953 : 0 < OMA.S_oeis_a069360.a 953 := by
  refine a_pos_of (p := 19) (q := 3793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_954 : 0 < OMA.S_oeis_a069360.a 954 := by
  refine a_pos_of (p := 13) (q := 3803) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_955 : 0 < OMA.S_oeis_a069360.a 955 := by
  refine a_pos_of (p := 17) (q := 3803) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_956 : 0 < OMA.S_oeis_a069360.a 956 := by
  refine a_pos_of (p := 3) (q := 3821) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_957 : 0 < OMA.S_oeis_a069360.a 957 := by
  refine a_pos_of (p := 5) (q := 3823) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_958 : 0 < OMA.S_oeis_a069360.a 958 := by
  refine a_pos_of (p := 11) (q := 3821) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_959 : 0 < OMA.S_oeis_a069360.a 959 := by
  refine a_pos_of (p := 3) (q := 3833) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_960 : 0 < OMA.S_oeis_a069360.a 960 := by
  refine a_pos_of (p := 7) (q := 3833) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_961 : 0 < OMA.S_oeis_a069360.a 961 := by
  refine a_pos_of (p := 11) (q := 3833) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_962 : 0 < OMA.S_oeis_a069360.a 962 := by
  refine a_pos_of (p := 79) (q := 3769) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_963 : 0 < OMA.S_oeis_a069360.a 963 := by
  refine a_pos_of (p := 5) (q := 3847) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_964 : 0 < OMA.S_oeis_a069360.a 964 := by
  refine a_pos_of (p := 3) (q := 3853) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_965 : 0 < OMA.S_oeis_a069360.a 965 := by
  refine a_pos_of (p := 7) (q := 3853) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_966 : 0 < OMA.S_oeis_a069360.a 966 := by
  refine a_pos_of (p := 11) (q := 3853) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_967 : 0 < OMA.S_oeis_a069360.a 967 := by
  refine a_pos_of (p := 5) (q := 3863) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_968 : 0 < OMA.S_oeis_a069360.a 968 := by
  refine a_pos_of (p := 19) (q := 3853) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_969 : 0 < OMA.S_oeis_a069360.a 969 := by
  refine a_pos_of (p := 13) (q := 3863) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_970 : 0 < OMA.S_oeis_a069360.a 970 := by
  refine a_pos_of (p := 3) (q := 3877) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_971 : 0 < OMA.S_oeis_a069360.a 971 := by
  refine a_pos_of (p := 3) (q := 3881) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_972 : 0 < OMA.S_oeis_a069360.a 972 := by
  refine a_pos_of (p := 7) (q := 3881) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_973 : 0 < OMA.S_oeis_a069360.a 973 := by
  refine a_pos_of (p := 3) (q := 3889) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_974 : 0 < OMA.S_oeis_a069360.a 974 := by
  refine a_pos_of (p := 7) (q := 3889) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_975 : 0 < OMA.S_oeis_a069360.a 975 := by
  refine a_pos_of (p := 11) (q := 3889) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_976 : 0 < OMA.S_oeis_a069360.a 976 := by
  refine a_pos_of (p := 23) (q := 3881) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_977 : 0 < OMA.S_oeis_a069360.a 977 := by
  refine a_pos_of (p := 19) (q := 3889) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_978 : 0 < OMA.S_oeis_a069360.a 978 := by
  refine a_pos_of (p := 5) (q := 3907) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_979 : 0 < OMA.S_oeis_a069360.a 979 := by
  refine a_pos_of (p := 5) (q := 3911) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_980 : 0 < OMA.S_oeis_a069360.a 980 := by
  refine a_pos_of (p := 3) (q := 3917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_981 : 0 < OMA.S_oeis_a069360.a 981 := by
  refine a_pos_of (p := 5) (q := 3919) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_982 : 0 < OMA.S_oeis_a069360.a 982 := by
  refine a_pos_of (p := 5) (q := 3923) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_983 : 0 < OMA.S_oeis_a069360.a 983 := by
  refine a_pos_of (p := 3) (q := 3929) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_984 : 0 < OMA.S_oeis_a069360.a 984 := by
  refine a_pos_of (p := 5) (q := 3931) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_985 : 0 < OMA.S_oeis_a069360.a 985 := by
  refine a_pos_of (p := 11) (q := 3929) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_986 : 0 < OMA.S_oeis_a069360.a 986 := by
  refine a_pos_of (p := 13) (q := 3931) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_987 : 0 < OMA.S_oeis_a069360.a 987 := by
  refine a_pos_of (p := 5) (q := 3943) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_988 : 0 < OMA.S_oeis_a069360.a 988 := by
  refine a_pos_of (p := 5) (q := 3947) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_989 : 0 < OMA.S_oeis_a069360.a 989 := by
  refine a_pos_of (p := 13) (q := 3943) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_990 : 0 < OMA.S_oeis_a069360.a 990 := by
  refine a_pos_of (p := 13) (q := 3947) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_991 : 0 < OMA.S_oeis_a069360.a 991 := by
  refine a_pos_of (p := 17) (q := 3947) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_992 : 0 < OMA.S_oeis_a069360.a 992 := by
  refine a_pos_of (p := 37) (q := 3931) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_993 : 0 < OMA.S_oeis_a069360.a 993 := by
  refine a_pos_of (p := 5) (q := 3967) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_994 : 0 < OMA.S_oeis_a069360.a 994 := by
  refine a_pos_of (p := 29) (q := 3947) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_995 : 0 < OMA.S_oeis_a069360.a 995 := by
  refine a_pos_of (p := 13) (q := 3967) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_996 : 0 < OMA.S_oeis_a069360.a 996 := by
  refine a_pos_of (p := 17) (q := 3967) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_997 : 0 < OMA.S_oeis_a069360.a 997 := by
  refine a_pos_of (p := 41) (q := 3947) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_998 : 0 < OMA.S_oeis_a069360.a 998 := by
  refine a_pos_of (p := 3) (q := 3989) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_999 : 0 < OMA.S_oeis_a069360.a 999 := by
  refine a_pos_of (p := 7) (q := 3989) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1000 : 0 < OMA.S_oeis_a069360.a 1000 := by
  refine a_pos_of (p := 11) (q := 3989) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1001 : 0 < OMA.S_oeis_a069360.a 1001 := by
  refine a_pos_of (p := 3) (q := 4001) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1002 : 0 < OMA.S_oeis_a069360.a 1002 := by
  refine a_pos_of (p := 5) (q := 4003) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1003 : 0 < OMA.S_oeis_a069360.a 1003 := by
  refine a_pos_of (p := 5) (q := 4007) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1004 : 0 < OMA.S_oeis_a069360.a 1004 := by
  refine a_pos_of (p := 3) (q := 4013) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1005 : 0 < OMA.S_oeis_a069360.a 1005 := by
  refine a_pos_of (p := 7) (q := 4013) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1006 : 0 < OMA.S_oeis_a069360.a 1006 := by
  refine a_pos_of (p := 3) (q := 4021) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1007 : 0 < OMA.S_oeis_a069360.a 1007 := by
  refine a_pos_of (p := 7) (q := 4021) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1008 : 0 < OMA.S_oeis_a069360.a 1008 := by
  refine a_pos_of (p := 5) (q := 4027) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1009 : 0 < OMA.S_oeis_a069360.a 1009 := by
  refine a_pos_of (p := 17) (q := 4019) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1010 : 0 < OMA.S_oeis_a069360.a 1010 := by
  refine a_pos_of (p := 13) (q := 4027) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1011 : 0 < OMA.S_oeis_a069360.a 1011 := by
  refine a_pos_of (p := 17) (q := 4027) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1012 : 0 < OMA.S_oeis_a069360.a 1012 := by
  refine a_pos_of (p := 29) (q := 4019) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1013 : 0 < OMA.S_oeis_a069360.a 1013 := by
  refine a_pos_of (p := 3) (q := 4049) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1014 : 0 < OMA.S_oeis_a069360.a 1014 := by
  refine a_pos_of (p := 5) (q := 4051) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1015 : 0 < OMA.S_oeis_a069360.a 1015 := by
  refine a_pos_of (p := 3) (q := 4057) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1016 : 0 < OMA.S_oeis_a069360.a 1016 := by
  refine a_pos_of (p := 7) (q := 4057) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1017 : 0 < OMA.S_oeis_a069360.a 1017 := by
  refine a_pos_of (p := 11) (q := 4057) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1018 : 0 < OMA.S_oeis_a069360.a 1018 := by
  refine a_pos_of (p := 23) (q := 4049) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1019 : 0 < OMA.S_oeis_a069360.a 1019 := by
  refine a_pos_of (p := 3) (q := 4073) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1020 : 0 < OMA.S_oeis_a069360.a 1020 := by
  refine a_pos_of (p := 7) (q := 4073) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1021 : 0 < OMA.S_oeis_a069360.a 1021 := by
  refine a_pos_of (p := 5) (q := 4079) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1022 : 0 < OMA.S_oeis_a069360.a 1022 := by
  refine a_pos_of (p := 31) (q := 4057) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1023 : 0 < OMA.S_oeis_a069360.a 1023 := by
  refine a_pos_of (p := 13) (q := 4079) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1024 : 0 < OMA.S_oeis_a069360.a 1024 := by
  refine a_pos_of (p := 3) (q := 4093) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1025 : 0 < OMA.S_oeis_a069360.a 1025 := by
  refine a_pos_of (p := 7) (q := 4093) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1026 : 0 < OMA.S_oeis_a069360.a 1026 := by
  refine a_pos_of (p := 5) (q := 4099) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1027 : 0 < OMA.S_oeis_a069360.a 1027 := by
  refine a_pos_of (p := 17) (q := 4091) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1028 : 0 < OMA.S_oeis_a069360.a 1028 := by
  refine a_pos_of (p := 13) (q := 4099) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1029 : 0 < OMA.S_oeis_a069360.a 1029 := by
  refine a_pos_of (p := 5) (q := 4111) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1030 : 0 < OMA.S_oeis_a069360.a 1030 := by
  refine a_pos_of (p := 29) (q := 4091) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1031 : 0 < OMA.S_oeis_a069360.a 1031 := by
  refine a_pos_of (p := 13) (q := 4111) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1032 : 0 < OMA.S_oeis_a069360.a 1032 := by
  refine a_pos_of (p := 17) (q := 4111) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1033 : 0 < OMA.S_oeis_a069360.a 1033 := by
  refine a_pos_of (p := 3) (q := 4129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1034 : 0 < OMA.S_oeis_a069360.a 1034 := by
  refine a_pos_of (p := 3) (q := 4133) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1035 : 0 < OMA.S_oeis_a069360.a 1035 := by
  refine a_pos_of (p := 7) (q := 4133) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1036 : 0 < OMA.S_oeis_a069360.a 1036 := by
  refine a_pos_of (p := 5) (q := 4139) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1037 : 0 < OMA.S_oeis_a069360.a 1037 := by
  refine a_pos_of (p := 19) (q := 4129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1038 : 0 < OMA.S_oeis_a069360.a 1038 := by
  refine a_pos_of (p := 13) (q := 4139) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1039 : 0 < OMA.S_oeis_a069360.a 1039 := by
  refine a_pos_of (p := 3) (q := 4153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1040 : 0 < OMA.S_oeis_a069360.a 1040 := by
  refine a_pos_of (p := 3) (q := 4157) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1041 : 0 < OMA.S_oeis_a069360.a 1041 := by
  refine a_pos_of (p := 5) (q := 4159) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1042 : 0 < OMA.S_oeis_a069360.a 1042 := by
  refine a_pos_of (p := 11) (q := 4157) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1043 : 0 < OMA.S_oeis_a069360.a 1043 := by
  refine a_pos_of (p := 13) (q := 4159) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1044 : 0 < OMA.S_oeis_a069360.a 1044 := by
  refine a_pos_of (p := 17) (q := 4159) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1045 : 0 < OMA.S_oeis_a069360.a 1045 := by
  refine a_pos_of (p := 3) (q := 4177) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1046 : 0 < OMA.S_oeis_a069360.a 1046 := by
  refine a_pos_of (p := 7) (q := 4177) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1047 : 0 < OMA.S_oeis_a069360.a 1047 := by
  refine a_pos_of (p := 11) (q := 4177) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1048 : 0 < OMA.S_oeis_a069360.a 1048 := by
  refine a_pos_of (p := 53) (q := 4139) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1049 : 0 < OMA.S_oeis_a069360.a 1049 := by
  refine a_pos_of (p := 19) (q := 4177) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1050 : 0 < OMA.S_oeis_a069360.a 1050 := by
  refine a_pos_of (p := 23) (q := 4177) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1051 : 0 < OMA.S_oeis_a069360.a 1051 := by
  refine a_pos_of (p := 3) (q := 4201) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1052 : 0 < OMA.S_oeis_a069360.a 1052 := by
  refine a_pos_of (p := 7) (q := 4201) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1053 : 0 < OMA.S_oeis_a069360.a 1053 := by
  refine a_pos_of (p := 11) (q := 4201) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1054 : 0 < OMA.S_oeis_a069360.a 1054 := by
  refine a_pos_of (p := 5) (q := 4211) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1055 : 0 < OMA.S_oeis_a069360.a 1055 := by
  refine a_pos_of (p := 3) (q := 4217) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1056 : 0 < OMA.S_oeis_a069360.a 1056 := by
  refine a_pos_of (p := 5) (q := 4219) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1057 : 0 < OMA.S_oeis_a069360.a 1057 := by
  refine a_pos_of (p := 11) (q := 4217) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1058 : 0 < OMA.S_oeis_a069360.a 1058 := by
  refine a_pos_of (p := 3) (q := 4229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1059 : 0 < OMA.S_oeis_a069360.a 1059 := by
  refine a_pos_of (p := 5) (q := 4231) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1060 : 0 < OMA.S_oeis_a069360.a 1060 := by
  refine a_pos_of (p := 11) (q := 4229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1061 : 0 < OMA.S_oeis_a069360.a 1061 := by
  refine a_pos_of (p := 3) (q := 4241) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1062 : 0 < OMA.S_oeis_a069360.a 1062 := by
  refine a_pos_of (p := 5) (q := 4243) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1063 : 0 < OMA.S_oeis_a069360.a 1063 := by
  refine a_pos_of (p := 11) (q := 4241) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1064 : 0 < OMA.S_oeis_a069360.a 1064 := by
  refine a_pos_of (p := 3) (q := 4253) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1065 : 0 < OMA.S_oeis_a069360.a 1065 := by
  refine a_pos_of (p := 7) (q := 4253) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1066 : 0 < OMA.S_oeis_a069360.a 1066 := by
  refine a_pos_of (p := 3) (q := 4261) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1067 : 0 < OMA.S_oeis_a069360.a 1067 := by
  refine a_pos_of (p := 7) (q := 4261) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1068 : 0 < OMA.S_oeis_a069360.a 1068 := by
  refine a_pos_of (p := 11) (q := 4261) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1069 : 0 < OMA.S_oeis_a069360.a 1069 := by
  refine a_pos_of (p := 3) (q := 4273) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1070 : 0 < OMA.S_oeis_a069360.a 1070 := by
  refine a_pos_of (p := 7) (q := 4273) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1071 : 0 < OMA.S_oeis_a069360.a 1071 := by
  refine a_pos_of (p := 11) (q := 4273) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1072 : 0 < OMA.S_oeis_a069360.a 1072 := by
  refine a_pos_of (p := 5) (q := 4283) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1073 : 0 < OMA.S_oeis_a069360.a 1073 := by
  refine a_pos_of (p := 3) (q := 4289) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1074 : 0 < OMA.S_oeis_a069360.a 1074 := by
  refine a_pos_of (p := 7) (q := 4289) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1075 : 0 < OMA.S_oeis_a069360.a 1075 := by
  refine a_pos_of (p := 3) (q := 4297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1076 : 0 < OMA.S_oeis_a069360.a 1076 := by
  refine a_pos_of (p := 7) (q := 4297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1077 : 0 < OMA.S_oeis_a069360.a 1077 := by
  refine a_pos_of (p := 11) (q := 4297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1078 : 0 < OMA.S_oeis_a069360.a 1078 := by
  refine a_pos_of (p := 23) (q := 4289) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1079 : 0 < OMA.S_oeis_a069360.a 1079 := by
  refine a_pos_of (p := 19) (q := 4297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1080 : 0 < OMA.S_oeis_a069360.a 1080 := by
  refine a_pos_of (p := 23) (q := 4297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1081 : 0 < OMA.S_oeis_a069360.a 1081 := by
  refine a_pos_of (p := 41) (q := 4283) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1082 : 0 < OMA.S_oeis_a069360.a 1082 := by
  refine a_pos_of (p := 31) (q := 4297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1083 : 0 < OMA.S_oeis_a069360.a 1083 := by
  refine a_pos_of (p := 5) (q := 4327) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1084 : 0 < OMA.S_oeis_a069360.a 1084 := by
  refine a_pos_of (p := 47) (q := 4289) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1085 : 0 < OMA.S_oeis_a069360.a 1085 := by
  refine a_pos_of (p := 3) (q := 4337) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1086 : 0 < OMA.S_oeis_a069360.a 1086 := by
  refine a_pos_of (p := 5) (q := 4339) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1087 : 0 < OMA.S_oeis_a069360.a 1087 := by
  refine a_pos_of (p := 11) (q := 4337) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1088 : 0 < OMA.S_oeis_a069360.a 1088 := by
  refine a_pos_of (p := 3) (q := 4349) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1089 : 0 < OMA.S_oeis_a069360.a 1089 := by
  refine a_pos_of (p := 7) (q := 4349) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1090 : 0 < OMA.S_oeis_a069360.a 1090 := by
  refine a_pos_of (p := 3) (q := 4357) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1091 : 0 < OMA.S_oeis_a069360.a 1091 := by
  refine a_pos_of (p := 7) (q := 4357) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1092 : 0 < OMA.S_oeis_a069360.a 1092 := by
  refine a_pos_of (p := 5) (q := 4363) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1093 : 0 < OMA.S_oeis_a069360.a 1093 := by
  refine a_pos_of (p := 23) (q := 4349) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1094 : 0 < OMA.S_oeis_a069360.a 1094 := by
  refine a_pos_of (p := 3) (q := 4373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1095 : 0 < OMA.S_oeis_a069360.a 1095 := by
  refine a_pos_of (p := 7) (q := 4373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1096 : 0 < OMA.S_oeis_a069360.a 1096 := by
  refine a_pos_of (p := 11) (q := 4373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1097 : 0 < OMA.S_oeis_a069360.a 1097 := by
  refine a_pos_of (p := 31) (q := 4357) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1098 : 0 < OMA.S_oeis_a069360.a 1098 := by
  refine a_pos_of (p := 19) (q := 4373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1099 : 0 < OMA.S_oeis_a069360.a 1099 := by
  refine a_pos_of (p := 5) (q := 4391) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1100 : 0 < OMA.S_oeis_a069360.a 1100 := by
  refine a_pos_of (p := 3) (q := 4397) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1101 : 0 < OMA.S_oeis_a069360.a 1101 := by
  refine a_pos_of (p := 7) (q := 4397) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1102 : 0 < OMA.S_oeis_a069360.a 1102 := by
  refine a_pos_of (p := 11) (q := 4397) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1103 : 0 < OMA.S_oeis_a069360.a 1103 := by
  refine a_pos_of (p := 3) (q := 4409) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1104 : 0 < OMA.S_oeis_a069360.a 1104 := by
  refine a_pos_of (p := 7) (q := 4409) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1105 : 0 < OMA.S_oeis_a069360.a 1105 := by
  refine a_pos_of (p := 11) (q := 4409) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1106 : 0 < OMA.S_oeis_a069360.a 1106 := by
  refine a_pos_of (p := 3) (q := 4421) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1107 : 0 < OMA.S_oeis_a069360.a 1107 := by
  refine a_pos_of (p := 5) (q := 4423) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1108 : 0 < OMA.S_oeis_a069360.a 1108 := by
  refine a_pos_of (p := 11) (q := 4421) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1109 : 0 < OMA.S_oeis_a069360.a 1109 := by
  refine a_pos_of (p := 13) (q := 4423) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1110 : 0 < OMA.S_oeis_a069360.a 1110 := by
  refine a_pos_of (p := 17) (q := 4423) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1111 : 0 < OMA.S_oeis_a069360.a 1111 := by
  refine a_pos_of (p := 3) (q := 4441) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1112 : 0 < OMA.S_oeis_a069360.a 1112 := by
  refine a_pos_of (p := 7) (q := 4441) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1113 : 0 < OMA.S_oeis_a069360.a 1113 := by
  refine a_pos_of (p := 5) (q := 4447) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1114 : 0 < OMA.S_oeis_a069360.a 1114 := by
  refine a_pos_of (p := 5) (q := 4451) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1115 : 0 < OMA.S_oeis_a069360.a 1115 := by
  refine a_pos_of (p := 3) (q := 4457) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1116 : 0 < OMA.S_oeis_a069360.a 1116 := by
  refine a_pos_of (p := 7) (q := 4457) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1117 : 0 < OMA.S_oeis_a069360.a 1117 := by
  refine a_pos_of (p := 5) (q := 4463) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1118 : 0 < OMA.S_oeis_a069360.a 1118 := by
  refine a_pos_of (p := 31) (q := 4441) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1119 : 0 < OMA.S_oeis_a069360.a 1119 := by
  refine a_pos_of (p := 13) (q := 4463) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1120 : 0 < OMA.S_oeis_a069360.a 1120 := by
  refine a_pos_of (p := 17) (q := 4463) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1121 : 0 < OMA.S_oeis_a069360.a 1121 := by
  refine a_pos_of (p := 3) (q := 4481) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1122 : 0 < OMA.S_oeis_a069360.a 1122 := by
  refine a_pos_of (p := 5) (q := 4483) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1123 : 0 < OMA.S_oeis_a069360.a 1123 := by
  refine a_pos_of (p := 11) (q := 4481) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1124 : 0 < OMA.S_oeis_a069360.a 1124 := by
  refine a_pos_of (p := 3) (q := 4493) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1125 : 0 < OMA.S_oeis_a069360.a 1125 := by
  refine a_pos_of (p := 7) (q := 4493) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1126 : 0 < OMA.S_oeis_a069360.a 1126 := by
  refine a_pos_of (p := 11) (q := 4493) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1127 : 0 < OMA.S_oeis_a069360.a 1127 := by
  refine a_pos_of (p := 61) (q := 4447) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1128 : 0 < OMA.S_oeis_a069360.a 1128 := by
  refine a_pos_of (p := 5) (q := 4507) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1129 : 0 < OMA.S_oeis_a069360.a 1129 := by
  refine a_pos_of (p := 3) (q := 4513) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1130 : 0 < OMA.S_oeis_a069360.a 1130 := by
  refine a_pos_of (p := 3) (q := 4517) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1131 : 0 < OMA.S_oeis_a069360.a 1131 := by
  refine a_pos_of (p := 5) (q := 4519) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1132 : 0 < OMA.S_oeis_a069360.a 1132 := by
  refine a_pos_of (p := 5) (q := 4523) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1133 : 0 < OMA.S_oeis_a069360.a 1133 := by
  refine a_pos_of (p := 13) (q := 4519) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1134 : 0 < OMA.S_oeis_a069360.a 1134 := by
  refine a_pos_of (p := 13) (q := 4523) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1135 : 0 < OMA.S_oeis_a069360.a 1135 := by
  refine a_pos_of (p := 17) (q := 4523) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1136 : 0 < OMA.S_oeis_a069360.a 1136 := by
  refine a_pos_of (p := 31) (q := 4513) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1137 : 0 < OMA.S_oeis_a069360.a 1137 := by
  refine a_pos_of (p := 29) (q := 4519) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1138 : 0 < OMA.S_oeis_a069360.a 1138 := by
  refine a_pos_of (p := 3) (q := 4549) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1139 : 0 < OMA.S_oeis_a069360.a 1139 := by
  refine a_pos_of (p := 7) (q := 4549) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1140 : 0 < OMA.S_oeis_a069360.a 1140 := by
  refine a_pos_of (p := 11) (q := 4549) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1141 : 0 < OMA.S_oeis_a069360.a 1141 := by
  refine a_pos_of (p := 3) (q := 4561) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1142 : 0 < OMA.S_oeis_a069360.a 1142 := by
  refine a_pos_of (p := 7) (q := 4561) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1143 : 0 < OMA.S_oeis_a069360.a 1143 := by
  refine a_pos_of (p := 5) (q := 4567) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1144 : 0 < OMA.S_oeis_a069360.a 1144 := by
  refine a_pos_of (p := 29) (q := 4547) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1145 : 0 < OMA.S_oeis_a069360.a 1145 := by
  refine a_pos_of (p := 13) (q := 4567) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1146 : 0 < OMA.S_oeis_a069360.a 1146 := by
  refine a_pos_of (p := 17) (q := 4567) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1147 : 0 < OMA.S_oeis_a069360.a 1147 := by
  refine a_pos_of (p := 5) (q := 4583) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1148 : 0 < OMA.S_oeis_a069360.a 1148 := by
  refine a_pos_of (p := 31) (q := 4561) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1149 : 0 < OMA.S_oeis_a069360.a 1149 := by
  refine a_pos_of (p := 5) (q := 4591) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1150 : 0 < OMA.S_oeis_a069360.a 1150 := by
  refine a_pos_of (p := 3) (q := 4597) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1151 : 0 < OMA.S_oeis_a069360.a 1151 := by
  refine a_pos_of (p := 7) (q := 4597) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1152 : 0 < OMA.S_oeis_a069360.a 1152 := by
  refine a_pos_of (p := 5) (q := 4603) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1153 : 0 < OMA.S_oeis_a069360.a 1153 := by
  refine a_pos_of (p := 29) (q := 4583) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1154 : 0 < OMA.S_oeis_a069360.a 1154 := by
  refine a_pos_of (p := 13) (q := 4603) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1155 : 0 < OMA.S_oeis_a069360.a 1155 := by
  refine a_pos_of (p := 17) (q := 4603) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1156 : 0 < OMA.S_oeis_a069360.a 1156 := by
  refine a_pos_of (p := 3) (q := 4621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1157 : 0 < OMA.S_oeis_a069360.a 1157 := by
  refine a_pos_of (p := 7) (q := 4621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1158 : 0 < OMA.S_oeis_a069360.a 1158 := by
  refine a_pos_of (p := 11) (q := 4621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1159 : 0 < OMA.S_oeis_a069360.a 1159 := by
  refine a_pos_of (p := 53) (q := 4583) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1160 : 0 < OMA.S_oeis_a069360.a 1160 := by
  refine a_pos_of (p := 3) (q := 4637) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1161 : 0 < OMA.S_oeis_a069360.a 1161 := by
  refine a_pos_of (p := 5) (q := 4639) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1162 : 0 < OMA.S_oeis_a069360.a 1162 := by
  refine a_pos_of (p := 5) (q := 4643) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1163 : 0 < OMA.S_oeis_a069360.a 1163 := by
  refine a_pos_of (p := 3) (q := 4649) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1164 : 0 < OMA.S_oeis_a069360.a 1164 := by
  refine a_pos_of (p := 5) (q := 4651) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1165 : 0 < OMA.S_oeis_a069360.a 1165 := by
  refine a_pos_of (p := 3) (q := 4657) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1166 : 0 < OMA.S_oeis_a069360.a 1166 := by
  refine a_pos_of (p := 7) (q := 4657) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1167 : 0 < OMA.S_oeis_a069360.a 1167 := by
  refine a_pos_of (p := 5) (q := 4663) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1168 : 0 < OMA.S_oeis_a069360.a 1168 := by
  refine a_pos_of (p := 23) (q := 4649) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1169 : 0 < OMA.S_oeis_a069360.a 1169 := by
  refine a_pos_of (p := 3) (q := 4673) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1170 : 0 < OMA.S_oeis_a069360.a 1170 := by
  refine a_pos_of (p := 7) (q := 4673) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1171 : 0 < OMA.S_oeis_a069360.a 1171 := by
  refine a_pos_of (p := 5) (q := 4679) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1172 : 0 < OMA.S_oeis_a069360.a 1172 := by
  refine a_pos_of (p := 31) (q := 4657) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1173 : 0 < OMA.S_oeis_a069360.a 1173 := by
  refine a_pos_of (p := 13) (q := 4679) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1174 : 0 < OMA.S_oeis_a069360.a 1174 := by
  refine a_pos_of (p := 5) (q := 4691) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1175 : 0 < OMA.S_oeis_a069360.a 1175 := by
  refine a_pos_of (p := 37) (q := 4663) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1176 : 0 < OMA.S_oeis_a069360.a 1176 := by
  refine a_pos_of (p := 13) (q := 4691) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1177 : 0 < OMA.S_oeis_a069360.a 1177 := by
  refine a_pos_of (p := 5) (q := 4703) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1178 : 0 < OMA.S_oeis_a069360.a 1178 := by
  refine a_pos_of (p := 61) (q := 4651) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1179 : 0 < OMA.S_oeis_a069360.a 1179 := by
  refine a_pos_of (p := 13) (q := 4703) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1180 : 0 < OMA.S_oeis_a069360.a 1180 := by
  refine a_pos_of (p := 17) (q := 4703) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1181 : 0 < OMA.S_oeis_a069360.a 1181 := by
  refine a_pos_of (p := 3) (q := 4721) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1182 : 0 < OMA.S_oeis_a069360.a 1182 := by
  refine a_pos_of (p := 5) (q := 4723) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1183 : 0 < OMA.S_oeis_a069360.a 1183 := by
  refine a_pos_of (p := 3) (q := 4729) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1184 : 0 < OMA.S_oeis_a069360.a 1184 := by
  refine a_pos_of (p := 3) (q := 4733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1185 : 0 < OMA.S_oeis_a069360.a 1185 := by
  refine a_pos_of (p := 7) (q := 4733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1186 : 0 < OMA.S_oeis_a069360.a 1186 := by
  refine a_pos_of (p := 11) (q := 4733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1187 : 0 < OMA.S_oeis_a069360.a 1187 := by
  refine a_pos_of (p := 19) (q := 4729) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1188 : 0 < OMA.S_oeis_a069360.a 1188 := by
  refine a_pos_of (p := 19) (q := 4733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1189 : 0 < OMA.S_oeis_a069360.a 1189 := by
  refine a_pos_of (p := 5) (q := 4751) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1190 : 0 < OMA.S_oeis_a069360.a 1190 := by
  refine a_pos_of (p := 31) (q := 4729) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1191 : 0 < OMA.S_oeis_a069360.a 1191 := by
  refine a_pos_of (p := 5) (q := 4759) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1192 : 0 < OMA.S_oeis_a069360.a 1192 := by
  refine a_pos_of (p := 17) (q := 4751) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1193 : 0 < OMA.S_oeis_a069360.a 1193 := by
  refine a_pos_of (p := 13) (q := 4759) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1194 : 0 < OMA.S_oeis_a069360.a 1194 := by
  refine a_pos_of (p := 17) (q := 4759) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1195 : 0 < OMA.S_oeis_a069360.a 1195 := by
  refine a_pos_of (p := 29) (q := 4751) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1196 : 0 < OMA.S_oeis_a069360.a 1196 := by
  refine a_pos_of (p := 61) (q := 4723) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1197 : 0 < OMA.S_oeis_a069360.a 1197 := by
  refine a_pos_of (p := 5) (q := 4783) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1198 : 0 < OMA.S_oeis_a069360.a 1198 := by
  refine a_pos_of (p := 3) (q := 4789) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1199 : 0 < OMA.S_oeis_a069360.a 1199 := by
  refine a_pos_of (p := 3) (q := 4793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1200 : 0 < OMA.S_oeis_a069360.a 1200 := by
  refine a_pos_of (p := 7) (q := 4793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1201 : 0 < OMA.S_oeis_a069360.a 1201 := by
  refine a_pos_of (p := 3) (q := 4801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1202 : 0 < OMA.S_oeis_a069360.a 1202 := by
  refine a_pos_of (p := 7) (q := 4801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1203 : 0 < OMA.S_oeis_a069360.a 1203 := by
  refine a_pos_of (p := 11) (q := 4801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1204 : 0 < OMA.S_oeis_a069360.a 1204 := by
  refine a_pos_of (p := 3) (q := 4813) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1205 : 0 < OMA.S_oeis_a069360.a 1205 := by
  refine a_pos_of (p := 3) (q := 4817) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1206 : 0 < OMA.S_oeis_a069360.a 1206 := by
  refine a_pos_of (p := 7) (q := 4817) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1207 : 0 < OMA.S_oeis_a069360.a 1207 := by
  refine a_pos_of (p := 11) (q := 4817) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1208 : 0 < OMA.S_oeis_a069360.a 1208 := by
  refine a_pos_of (p := 19) (q := 4813) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1209 : 0 < OMA.S_oeis_a069360.a 1209 := by
  refine a_pos_of (p := 5) (q := 4831) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1210 : 0 < OMA.S_oeis_a069360.a 1210 := by
  refine a_pos_of (p := 23) (q := 4817) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1211 : 0 < OMA.S_oeis_a069360.a 1211 := by
  refine a_pos_of (p := 13) (q := 4831) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1212 : 0 < OMA.S_oeis_a069360.a 1212 := by
  refine a_pos_of (p := 17) (q := 4831) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1213 : 0 < OMA.S_oeis_a069360.a 1213 := by
  refine a_pos_of (p := 53) (q := 4799) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1214 : 0 < OMA.S_oeis_a069360.a 1214 := by
  refine a_pos_of (p := 43) (q := 4813) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1215 : 0 < OMA.S_oeis_a069360.a 1215 := by
  refine a_pos_of (p := 29) (q := 4831) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1216 : 0 < OMA.S_oeis_a069360.a 1216 := by
  refine a_pos_of (p := 3) (q := 4861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1217 : 0 < OMA.S_oeis_a069360.a 1217 := by
  refine a_pos_of (p := 7) (q := 4861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1218 : 0 < OMA.S_oeis_a069360.a 1218 := by
  refine a_pos_of (p := 11) (q := 4861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1219 : 0 < OMA.S_oeis_a069360.a 1219 := by
  refine a_pos_of (p := 5) (q := 4871) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1220 : 0 < OMA.S_oeis_a069360.a 1220 := by
  refine a_pos_of (p := 3) (q := 4877) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1221 : 0 < OMA.S_oeis_a069360.a 1221 := by
  refine a_pos_of (p := 7) (q := 4877) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1222 : 0 < OMA.S_oeis_a069360.a 1222 := by
  refine a_pos_of (p := 11) (q := 4877) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1223 : 0 < OMA.S_oeis_a069360.a 1223 := by
  refine a_pos_of (p := 3) (q := 4889) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1224 : 0 < OMA.S_oeis_a069360.a 1224 := by
  refine a_pos_of (p := 7) (q := 4889) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1225 : 0 < OMA.S_oeis_a069360.a 1225 := by
  refine a_pos_of (p := 11) (q := 4889) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1226 : 0 < OMA.S_oeis_a069360.a 1226 := by
  refine a_pos_of (p := 43) (q := 4861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1227 : 0 < OMA.S_oeis_a069360.a 1227 := by
  refine a_pos_of (p := 5) (q := 4903) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1228 : 0 < OMA.S_oeis_a069360.a 1228 := by
  refine a_pos_of (p := 3) (q := 4909) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1229 : 0 < OMA.S_oeis_a069360.a 1229 := by
  refine a_pos_of (p := 7) (q := 4909) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1230 : 0 < OMA.S_oeis_a069360.a 1230 := by
  refine a_pos_of (p := 11) (q := 4909) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1231 : 0 < OMA.S_oeis_a069360.a 1231 := by
  refine a_pos_of (p := 5) (q := 4919) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1232 : 0 < OMA.S_oeis_a069360.a 1232 := by
  refine a_pos_of (p := 19) (q := 4909) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1233 : 0 < OMA.S_oeis_a069360.a 1233 := by
  refine a_pos_of (p := 13) (q := 4919) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1234 : 0 < OMA.S_oeis_a069360.a 1234 := by
  refine a_pos_of (p := 3) (q := 4933) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1235 : 0 < OMA.S_oeis_a069360.a 1235 := by
  refine a_pos_of (p := 3) (q := 4937) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1236 : 0 < OMA.S_oeis_a069360.a 1236 := by
  refine a_pos_of (p := 7) (q := 4937) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1237 : 0 < OMA.S_oeis_a069360.a 1237 := by
  refine a_pos_of (p := 5) (q := 4943) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1238 : 0 < OMA.S_oeis_a069360.a 1238 := by
  refine a_pos_of (p := 19) (q := 4933) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1239 : 0 < OMA.S_oeis_a069360.a 1239 := by
  refine a_pos_of (p := 5) (q := 4951) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1240 : 0 < OMA.S_oeis_a069360.a 1240 := by
  refine a_pos_of (p := 3) (q := 4957) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1241 : 0 < OMA.S_oeis_a069360.a 1241 := by
  refine a_pos_of (p := 7) (q := 4957) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1242 : 0 < OMA.S_oeis_a069360.a 1242 := by
  refine a_pos_of (p := 11) (q := 4957) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1243 : 0 < OMA.S_oeis_a069360.a 1243 := by
  refine a_pos_of (p := 3) (q := 4969) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1244 : 0 < OMA.S_oeis_a069360.a 1244 := by
  refine a_pos_of (p := 3) (q := 4973) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1245 : 0 < OMA.S_oeis_a069360.a 1245 := by
  refine a_pos_of (p := 7) (q := 4973) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1246 : 0 < OMA.S_oeis_a069360.a 1246 := by
  refine a_pos_of (p := 11) (q := 4973) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1247 : 0 < OMA.S_oeis_a069360.a 1247 := by
  refine a_pos_of (p := 19) (q := 4969) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1248 : 0 < OMA.S_oeis_a069360.a 1248 := by
  refine a_pos_of (p := 5) (q := 4987) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1249 : 0 < OMA.S_oeis_a069360.a 1249 := by
  refine a_pos_of (p := 3) (q := 4993) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1250 : 0 < OMA.S_oeis_a069360.a 1250 := by
  refine a_pos_of (p := 7) (q := 4993) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1251 : 0 < OMA.S_oeis_a069360.a 1251 := by
  refine a_pos_of (p := 5) (q := 4999) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1252 : 0 < OMA.S_oeis_a069360.a 1252 := by
  refine a_pos_of (p := 5) (q := 5003) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1253 : 0 < OMA.S_oeis_a069360.a 1253 := by
  refine a_pos_of (p := 3) (q := 5009) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1254 : 0 < OMA.S_oeis_a069360.a 1254 := by
  refine a_pos_of (p := 5) (q := 5011) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1255 : 0 < OMA.S_oeis_a069360.a 1255 := by
  refine a_pos_of (p := 11) (q := 5009) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1256 : 0 < OMA.S_oeis_a069360.a 1256 := by
  refine a_pos_of (p := 3) (q := 5021) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1257 : 0 < OMA.S_oeis_a069360.a 1257 := by
  refine a_pos_of (p := 5) (q := 5023) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1258 : 0 < OMA.S_oeis_a069360.a 1258 := by
  refine a_pos_of (p := 11) (q := 5021) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1259 : 0 < OMA.S_oeis_a069360.a 1259 := by
  refine a_pos_of (p := 13) (q := 5023) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1260 : 0 < OMA.S_oeis_a069360.a 1260 := by
  refine a_pos_of (p := 17) (q := 5023) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1261 : 0 < OMA.S_oeis_a069360.a 1261 := by
  refine a_pos_of (p := 5) (q := 5039) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1262 : 0 < OMA.S_oeis_a069360.a 1262 := by
  refine a_pos_of (p := 37) (q := 5011) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1263 : 0 < OMA.S_oeis_a069360.a 1263 := by
  refine a_pos_of (p := 13) (q := 5039) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1264 : 0 < OMA.S_oeis_a069360.a 1264 := by
  refine a_pos_of (p := 5) (q := 5051) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1265 : 0 < OMA.S_oeis_a069360.a 1265 := by
  refine a_pos_of (p := 37) (q := 5023) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1266 : 0 < OMA.S_oeis_a069360.a 1266 := by
  refine a_pos_of (p := 5) (q := 5059) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1267 : 0 < OMA.S_oeis_a069360.a 1267 := by
  refine a_pos_of (p := 17) (q := 5051) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1268 : 0 < OMA.S_oeis_a069360.a 1268 := by
  refine a_pos_of (p := 13) (q := 5059) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1269 : 0 < OMA.S_oeis_a069360.a 1269 := by
  refine a_pos_of (p := 17) (q := 5059) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1270 : 0 < OMA.S_oeis_a069360.a 1270 := by
  refine a_pos_of (p := 3) (q := 5077) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1271 : 0 < OMA.S_oeis_a069360.a 1271 := by
  refine a_pos_of (p := 3) (q := 5081) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1272 : 0 < OMA.S_oeis_a069360.a 1272 := by
  refine a_pos_of (p := 7) (q := 5081) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1273 : 0 < OMA.S_oeis_a069360.a 1273 := by
  refine a_pos_of (p := 5) (q := 5087) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1274 : 0 < OMA.S_oeis_a069360.a 1274 := by
  refine a_pos_of (p := 19) (q := 5077) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1275 : 0 < OMA.S_oeis_a069360.a 1275 := by
  refine a_pos_of (p := 13) (q := 5087) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1276 : 0 < OMA.S_oeis_a069360.a 1276 := by
  refine a_pos_of (p := 3) (q := 5101) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1277 : 0 < OMA.S_oeis_a069360.a 1277 := by
  refine a_pos_of (p := 7) (q := 5101) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1278 : 0 < OMA.S_oeis_a069360.a 1278 := by
  refine a_pos_of (p := 5) (q := 5107) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1279 : 0 < OMA.S_oeis_a069360.a 1279 := by
  refine a_pos_of (p := 3) (q := 5113) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1280 : 0 < OMA.S_oeis_a069360.a 1280 := by
  refine a_pos_of (p := 7) (q := 5113) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1281 : 0 < OMA.S_oeis_a069360.a 1281 := by
  refine a_pos_of (p := 5) (q := 5119) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1282 : 0 < OMA.S_oeis_a069360.a 1282 := by
  refine a_pos_of (p := 29) (q := 5099) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1283 : 0 < OMA.S_oeis_a069360.a 1283 := by
  refine a_pos_of (p := 13) (q := 5119) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1284 : 0 < OMA.S_oeis_a069360.a 1284 := by
  refine a_pos_of (p := 17) (q := 5119) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1285 : 0 < OMA.S_oeis_a069360.a 1285 := by
  refine a_pos_of (p := 41) (q := 5099) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1286 : 0 < OMA.S_oeis_a069360.a 1286 := by
  refine a_pos_of (p := 31) (q := 5113) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1287 : 0 < OMA.S_oeis_a069360.a 1287 := by
  refine a_pos_of (p := 29) (q := 5119) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1288 : 0 < OMA.S_oeis_a069360.a 1288 := by
  refine a_pos_of (p := 5) (q := 5147) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1289 : 0 < OMA.S_oeis_a069360.a 1289 := by
  refine a_pos_of (p := 3) (q := 5153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1290 : 0 < OMA.S_oeis_a069360.a 1290 := by
  refine a_pos_of (p := 7) (q := 5153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1291 : 0 < OMA.S_oeis_a069360.a 1291 := by
  refine a_pos_of (p := 11) (q := 5153) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1292 : 0 < OMA.S_oeis_a069360.a 1292 := by
  refine a_pos_of (p := 61) (q := 5107) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1293 : 0 < OMA.S_oeis_a069360.a 1293 := by
  refine a_pos_of (p := 5) (q := 5167) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1294 : 0 < OMA.S_oeis_a069360.a 1294 := by
  refine a_pos_of (p := 5) (q := 5171) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1295 : 0 < OMA.S_oeis_a069360.a 1295 := by
  refine a_pos_of (p := 13) (q := 5167) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1296 : 0 < OMA.S_oeis_a069360.a 1296 := by
  refine a_pos_of (p := 5) (q := 5179) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1297 : 0 < OMA.S_oeis_a069360.a 1297 := by
  refine a_pos_of (p := 17) (q := 5171) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1298 : 0 < OMA.S_oeis_a069360.a 1298 := by
  refine a_pos_of (p := 3) (q := 5189) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1299 : 0 < OMA.S_oeis_a069360.a 1299 := by
  refine a_pos_of (p := 7) (q := 5189) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1300 : 0 < OMA.S_oeis_a069360.a 1300 := by
  refine a_pos_of (p := 3) (q := 5197) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1301 : 0 < OMA.S_oeis_a069360.a 1301 := by
  refine a_pos_of (p := 7) (q := 5197) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1302 : 0 < OMA.S_oeis_a069360.a 1302 := by
  refine a_pos_of (p := 11) (q := 5197) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1303 : 0 < OMA.S_oeis_a069360.a 1303 := by
  refine a_pos_of (p := 3) (q := 5209) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1304 : 0 < OMA.S_oeis_a069360.a 1304 := by
  refine a_pos_of (p := 7) (q := 5209) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1305 : 0 < OMA.S_oeis_a069360.a 1305 := by
  refine a_pos_of (p := 11) (q := 5209) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1306 : 0 < OMA.S_oeis_a069360.a 1306 := by
  refine a_pos_of (p := 53) (q := 5171) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1307 : 0 < OMA.S_oeis_a069360.a 1307 := by
  refine a_pos_of (p := 19) (q := 5209) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1308 : 0 < OMA.S_oeis_a069360.a 1308 := by
  refine a_pos_of (p := 5) (q := 5227) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1309 : 0 < OMA.S_oeis_a069360.a 1309 := by
  refine a_pos_of (p := 3) (q := 5233) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1310 : 0 < OMA.S_oeis_a069360.a 1310 := by
  refine a_pos_of (p := 3) (q := 5237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1311 : 0 < OMA.S_oeis_a069360.a 1311 := by
  refine a_pos_of (p := 7) (q := 5237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1312 : 0 < OMA.S_oeis_a069360.a 1312 := by
  refine a_pos_of (p := 11) (q := 5237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1313 : 0 < OMA.S_oeis_a069360.a 1313 := by
  refine a_pos_of (p := 19) (q := 5233) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1314 : 0 < OMA.S_oeis_a069360.a 1314 := by
  refine a_pos_of (p := 19) (q := 5237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1315 : 0 < OMA.S_oeis_a069360.a 1315 := by
  refine a_pos_of (p := 23) (q := 5237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1316 : 0 < OMA.S_oeis_a069360.a 1316 := by
  refine a_pos_of (p := 3) (q := 5261) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1317 : 0 < OMA.S_oeis_a069360.a 1317 := by
  refine a_pos_of (p := 7) (q := 5261) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1318 : 0 < OMA.S_oeis_a069360.a 1318 := by
  refine a_pos_of (p := 11) (q := 5261) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1319 : 0 < OMA.S_oeis_a069360.a 1319 := by
  refine a_pos_of (p := 3) (q := 5273) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1320 : 0 < OMA.S_oeis_a069360.a 1320 := by
  refine a_pos_of (p := 7) (q := 5273) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1321 : 0 < OMA.S_oeis_a069360.a 1321 := by
  refine a_pos_of (p := 3) (q := 5281) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1322 : 0 < OMA.S_oeis_a069360.a 1322 := by
  refine a_pos_of (p := 7) (q := 5281) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1323 : 0 < OMA.S_oeis_a069360.a 1323 := by
  refine a_pos_of (p := 11) (q := 5281) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1324 : 0 < OMA.S_oeis_a069360.a 1324 := by
  refine a_pos_of (p := 17) (q := 5279) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1325 : 0 < OMA.S_oeis_a069360.a 1325 := by
  refine a_pos_of (p := 3) (q := 5297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1326 : 0 < OMA.S_oeis_a069360.a 1326 := by
  refine a_pos_of (p := 7) (q := 5297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1327 : 0 < OMA.S_oeis_a069360.a 1327 := by
  refine a_pos_of (p := 5) (q := 5303) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1328 : 0 < OMA.S_oeis_a069360.a 1328 := by
  refine a_pos_of (p := 3) (q := 5309) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1329 : 0 < OMA.S_oeis_a069360.a 1329 := by
  refine a_pos_of (p := 7) (q := 5309) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1330 : 0 < OMA.S_oeis_a069360.a 1330 := by
  refine a_pos_of (p := 11) (q := 5309) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1331 : 0 < OMA.S_oeis_a069360.a 1331 := by
  refine a_pos_of (p := 43) (q := 5281) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1332 : 0 < OMA.S_oeis_a069360.a 1332 := by
  refine a_pos_of (p := 5) (q := 5323) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1333 : 0 < OMA.S_oeis_a069360.a 1333 := by
  refine a_pos_of (p := 23) (q := 5309) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1334 : 0 < OMA.S_oeis_a069360.a 1334 := by
  refine a_pos_of (p := 3) (q := 5333) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1335 : 0 < OMA.S_oeis_a069360.a 1335 := by
  refine a_pos_of (p := 7) (q := 5333) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1336 : 0 < OMA.S_oeis_a069360.a 1336 := by
  refine a_pos_of (p := 11) (q := 5333) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1337 : 0 < OMA.S_oeis_a069360.a 1337 := by
  refine a_pos_of (p := 67) (q := 5281) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1338 : 0 < OMA.S_oeis_a069360.a 1338 := by
  refine a_pos_of (p := 5) (q := 5347) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1339 : 0 < OMA.S_oeis_a069360.a 1339 := by
  refine a_pos_of (p := 5) (q := 5351) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1340 : 0 < OMA.S_oeis_a069360.a 1340 := by
  refine a_pos_of (p := 13) (q := 5347) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1341 : 0 < OMA.S_oeis_a069360.a 1341 := by
  refine a_pos_of (p := 13) (q := 5351) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1342 : 0 < OMA.S_oeis_a069360.a 1342 := by
  refine a_pos_of (p := 17) (q := 5351) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1343 : 0 < OMA.S_oeis_a069360.a 1343 := by
  refine a_pos_of (p := 139) (q := 5233) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1344 : 0 < OMA.S_oeis_a069360.a 1344 := by
  refine a_pos_of (p := 29) (q := 5347) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1345 : 0 < OMA.S_oeis_a069360.a 1345 := by
  refine a_pos_of (p := 29) (q := 5351) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1346 : 0 < OMA.S_oeis_a069360.a 1346 := by
  refine a_pos_of (p := 3) (q := 5381) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1347 : 0 < OMA.S_oeis_a069360.a 1347 := by
  refine a_pos_of (p := 7) (q := 5381) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1348 : 0 < OMA.S_oeis_a069360.a 1348 := by
  refine a_pos_of (p := 5) (q := 5387) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1349 : 0 < OMA.S_oeis_a069360.a 1349 := by
  refine a_pos_of (p := 3) (q := 5393) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1350 : 0 < OMA.S_oeis_a069360.a 1350 := by
  refine a_pos_of (p := 7) (q := 5393) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1351 : 0 < OMA.S_oeis_a069360.a 1351 := by
  refine a_pos_of (p := 5) (q := 5399) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1352 : 0 < OMA.S_oeis_a069360.a 1352 := by
  refine a_pos_of (p := 61) (q := 5347) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1353 : 0 < OMA.S_oeis_a069360.a 1353 := by
  refine a_pos_of (p := 5) (q := 5407) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1354 : 0 < OMA.S_oeis_a069360.a 1354 := by
  refine a_pos_of (p := 3) (q := 5413) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1355 : 0 < OMA.S_oeis_a069360.a 1355 := by
  refine a_pos_of (p := 3) (q := 5417) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1356 : 0 < OMA.S_oeis_a069360.a 1356 := by
  refine a_pos_of (p := 5) (q := 5419) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1357 : 0 < OMA.S_oeis_a069360.a 1357 := by
  refine a_pos_of (p := 11) (q := 5417) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1358 : 0 < OMA.S_oeis_a069360.a 1358 := by
  refine a_pos_of (p := 13) (q := 5419) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1359 : 0 < OMA.S_oeis_a069360.a 1359 := by
  refine a_pos_of (p := 5) (q := 5431) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1360 : 0 < OMA.S_oeis_a069360.a 1360 := by
  refine a_pos_of (p := 3) (q := 5437) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1361 : 0 < OMA.S_oeis_a069360.a 1361 := by
  refine a_pos_of (p := 3) (q := 5441) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1362 : 0 < OMA.S_oeis_a069360.a 1362 := by
  refine a_pos_of (p := 5) (q := 5443) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1363 : 0 < OMA.S_oeis_a069360.a 1363 := by
  refine a_pos_of (p := 3) (q := 5449) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1364 : 0 < OMA.S_oeis_a069360.a 1364 := by
  refine a_pos_of (p := 7) (q := 5449) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1365 : 0 < OMA.S_oeis_a069360.a 1365 := by
  refine a_pos_of (p := 11) (q := 5449) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1366 : 0 < OMA.S_oeis_a069360.a 1366 := by
  refine a_pos_of (p := 23) (q := 5441) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1367 : 0 < OMA.S_oeis_a069360.a 1367 := by
  refine a_pos_of (p := 19) (q := 5449) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1368 : 0 < OMA.S_oeis_a069360.a 1368 := by
  refine a_pos_of (p := 23) (q := 5449) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1369 : 0 < OMA.S_oeis_a069360.a 1369 := by
  refine a_pos_of (p := 5) (q := 5471) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1370 : 0 < OMA.S_oeis_a069360.a 1370 := by
  refine a_pos_of (p := 3) (q := 5477) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1371 : 0 < OMA.S_oeis_a069360.a 1371 := by
  refine a_pos_of (p := 5) (q := 5479) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1372 : 0 < OMA.S_oeis_a069360.a 1372 := by
  refine a_pos_of (p := 5) (q := 5483) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1373 : 0 < OMA.S_oeis_a069360.a 1373 := by
  refine a_pos_of (p := 13) (q := 5479) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1374 : 0 < OMA.S_oeis_a069360.a 1374 := by
  refine a_pos_of (p := 13) (q := 5483) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1375 : 0 < OMA.S_oeis_a069360.a 1375 := by
  refine a_pos_of (p := 17) (q := 5483) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1376 : 0 < OMA.S_oeis_a069360.a 1376 := by
  refine a_pos_of (p := 3) (q := 5501) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1377 : 0 < OMA.S_oeis_a069360.a 1377 := by
  refine a_pos_of (p := 5) (q := 5503) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1378 : 0 < OMA.S_oeis_a069360.a 1378 := by
  refine a_pos_of (p := 5) (q := 5507) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1379 : 0 < OMA.S_oeis_a069360.a 1379 := by
  refine a_pos_of (p := 13) (q := 5503) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1380 : 0 < OMA.S_oeis_a069360.a 1380 := by
  refine a_pos_of (p := 13) (q := 5507) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1381 : 0 < OMA.S_oeis_a069360.a 1381 := by
  refine a_pos_of (p := 3) (q := 5521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1382 : 0 < OMA.S_oeis_a069360.a 1382 := by
  refine a_pos_of (p := 7) (q := 5521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1383 : 0 < OMA.S_oeis_a069360.a 1383 := by
  refine a_pos_of (p := 5) (q := 5527) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1384 : 0 < OMA.S_oeis_a069360.a 1384 := by
  refine a_pos_of (p := 5) (q := 5531) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1385 : 0 < OMA.S_oeis_a069360.a 1385 := by
  refine a_pos_of (p := 13) (q := 5527) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1386 : 0 < OMA.S_oeis_a069360.a 1386 := by
  refine a_pos_of (p := 13) (q := 5531) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1387 : 0 < OMA.S_oeis_a069360.a 1387 := by
  refine a_pos_of (p := 17) (q := 5531) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1388 : 0 < OMA.S_oeis_a069360.a 1388 := by
  refine a_pos_of (p := 31) (q := 5521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1389 : 0 < OMA.S_oeis_a069360.a 1389 := by
  refine a_pos_of (p := 29) (q := 5527) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1390 : 0 < OMA.S_oeis_a069360.a 1390 := by
  refine a_pos_of (p := 3) (q := 5557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1391 : 0 < OMA.S_oeis_a069360.a 1391 := by
  refine a_pos_of (p := 7) (q := 5557) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1392 : 0 < OMA.S_oeis_a069360.a 1392 := by
  refine a_pos_of (p := 5) (q := 5563) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1393 : 0 < OMA.S_oeis_a069360.a 1393 := by
  refine a_pos_of (p := 3) (q := 5569) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1394 : 0 < OMA.S_oeis_a069360.a 1394 := by
  refine a_pos_of (p := 3) (q := 5573) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1395 : 0 < OMA.S_oeis_a069360.a 1395 := by
  refine a_pos_of (p := 7) (q := 5573) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1396 : 0 < OMA.S_oeis_a069360.a 1396 := by
  refine a_pos_of (p := 3) (q := 5581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1397 : 0 < OMA.S_oeis_a069360.a 1397 := by
  refine a_pos_of (p := 7) (q := 5581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1398 : 0 < OMA.S_oeis_a069360.a 1398 := by
  refine a_pos_of (p := 11) (q := 5581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1399 : 0 < OMA.S_oeis_a069360.a 1399 := by
  refine a_pos_of (p := 5) (q := 5591) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1400 : 0 < OMA.S_oeis_a069360.a 1400 := by
  refine a_pos_of (p := 19) (q := 5581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1401 : 0 < OMA.S_oeis_a069360.a 1401 := by
  refine a_pos_of (p := 13) (q := 5591) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1402 : 0 < OMA.S_oeis_a069360.a 1402 := by
  refine a_pos_of (p := 17) (q := 5591) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1403 : 0 < OMA.S_oeis_a069360.a 1403 := by
  refine a_pos_of (p := 31) (q := 5581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1404 : 0 < OMA.S_oeis_a069360.a 1404 := by
  refine a_pos_of (p := 43) (q := 5573) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1405 : 0 < OMA.S_oeis_a069360.a 1405 := by
  refine a_pos_of (p := 29) (q := 5591) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1406 : 0 < OMA.S_oeis_a069360.a 1406 := by
  refine a_pos_of (p := 43) (q := 5581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1407 : 0 < OMA.S_oeis_a069360.a 1407 := by
  refine a_pos_of (p := 5) (q := 5623) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1408 : 0 < OMA.S_oeis_a069360.a 1408 := by
  refine a_pos_of (p := 41) (q := 5591) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1409 : 0 < OMA.S_oeis_a069360.a 1409 := by
  refine a_pos_of (p := 13) (q := 5623) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1410 : 0 < OMA.S_oeis_a069360.a 1410 := by
  refine a_pos_of (p := 17) (q := 5623) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1411 : 0 < OMA.S_oeis_a069360.a 1411 := by
  refine a_pos_of (p := 3) (q := 5641) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1412 : 0 < OMA.S_oeis_a069360.a 1412 := by
  refine a_pos_of (p := 7) (q := 5641) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1413 : 0 < OMA.S_oeis_a069360.a 1413 := by
  refine a_pos_of (p := 5) (q := 5647) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1414 : 0 < OMA.S_oeis_a069360.a 1414 := by
  refine a_pos_of (p := 3) (q := 5653) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1415 : 0 < OMA.S_oeis_a069360.a 1415 := by
  refine a_pos_of (p := 3) (q := 5657) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1416 : 0 < OMA.S_oeis_a069360.a 1416 := by
  refine a_pos_of (p := 5) (q := 5659) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1417 : 0 < OMA.S_oeis_a069360.a 1417 := by
  refine a_pos_of (p := 11) (q := 5657) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1418 : 0 < OMA.S_oeis_a069360.a 1418 := by
  refine a_pos_of (p := 3) (q := 5669) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1419 : 0 < OMA.S_oeis_a069360.a 1419 := by
  refine a_pos_of (p := 7) (q := 5669) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1420 : 0 < OMA.S_oeis_a069360.a 1420 := by
  refine a_pos_of (p := 11) (q := 5669) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1421 : 0 < OMA.S_oeis_a069360.a 1421 := by
  refine a_pos_of (p := 31) (q := 5653) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1422 : 0 < OMA.S_oeis_a069360.a 1422 := by
  refine a_pos_of (p := 5) (q := 5683) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1423 : 0 < OMA.S_oeis_a069360.a 1423 := by
  refine a_pos_of (p := 3) (q := 5689) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1424 : 0 < OMA.S_oeis_a069360.a 1424 := by
  refine a_pos_of (p := 3) (q := 5693) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1425 : 0 < OMA.S_oeis_a069360.a 1425 := by
  refine a_pos_of (p := 7) (q := 5693) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1426 : 0 < OMA.S_oeis_a069360.a 1426 := by
  refine a_pos_of (p := 3) (q := 5701) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1427 : 0 < OMA.S_oeis_a069360.a 1427 := by
  refine a_pos_of (p := 7) (q := 5701) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1428 : 0 < OMA.S_oeis_a069360.a 1428 := by
  refine a_pos_of (p := 11) (q := 5701) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1429 : 0 < OMA.S_oeis_a069360.a 1429 := by
  refine a_pos_of (p := 5) (q := 5711) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1430 : 0 < OMA.S_oeis_a069360.a 1430 := by
  refine a_pos_of (p := 3) (q := 5717) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1431 : 0 < OMA.S_oeis_a069360.a 1431 := by
  refine a_pos_of (p := 7) (q := 5717) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1432 : 0 < OMA.S_oeis_a069360.a 1432 := by
  refine a_pos_of (p := 11) (q := 5717) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1433 : 0 < OMA.S_oeis_a069360.a 1433 := by
  refine a_pos_of (p := 31) (q := 5701) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1434 : 0 < OMA.S_oeis_a069360.a 1434 := by
  refine a_pos_of (p := 19) (q := 5717) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1435 : 0 < OMA.S_oeis_a069360.a 1435 := by
  refine a_pos_of (p := 3) (q := 5737) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1436 : 0 < OMA.S_oeis_a069360.a 1436 := by
  refine a_pos_of (p := 3) (q := 5741) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1437 : 0 < OMA.S_oeis_a069360.a 1437 := by
  refine a_pos_of (p := 5) (q := 5743) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1438 : 0 < OMA.S_oeis_a069360.a 1438 := by
  refine a_pos_of (p := 3) (q := 5749) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1439 : 0 < OMA.S_oeis_a069360.a 1439 := by
  refine a_pos_of (p := 7) (q := 5749) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1440 : 0 < OMA.S_oeis_a069360.a 1440 := by
  refine a_pos_of (p := 11) (q := 5749) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1441 : 0 < OMA.S_oeis_a069360.a 1441 := by
  refine a_pos_of (p := 23) (q := 5741) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1442 : 0 < OMA.S_oeis_a069360.a 1442 := by
  refine a_pos_of (p := 19) (q := 5749) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1443 : 0 < OMA.S_oeis_a069360.a 1443 := by
  refine a_pos_of (p := 23) (q := 5749) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1444 : 0 < OMA.S_oeis_a069360.a 1444 := by
  refine a_pos_of (p := 59) (q := 5717) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1445 : 0 < OMA.S_oeis_a069360.a 1445 := by
  refine a_pos_of (p := 31) (q := 5749) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1446 : 0 < OMA.S_oeis_a069360.a 1446 := by
  refine a_pos_of (p := 5) (q := 5779) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1447 : 0 < OMA.S_oeis_a069360.a 1447 := by
  refine a_pos_of (p := 5) (q := 5783) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1448 : 0 < OMA.S_oeis_a069360.a 1448 := by
  refine a_pos_of (p := 13) (q := 5779) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1449 : 0 < OMA.S_oeis_a069360.a 1449 := by
  refine a_pos_of (p := 5) (q := 5791) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1450 : 0 < OMA.S_oeis_a069360.a 1450 := by
  refine a_pos_of (p := 17) (q := 5783) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1451 : 0 < OMA.S_oeis_a069360.a 1451 := by
  refine a_pos_of (p := 3) (q := 5801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1452 : 0 < OMA.S_oeis_a069360.a 1452 := by
  refine a_pos_of (p := 7) (q := 5801) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1453 : 0 < OMA.S_oeis_a069360.a 1453 := by
  refine a_pos_of (p := 5) (q := 5807) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1454 : 0 < OMA.S_oeis_a069360.a 1454 := by
  refine a_pos_of (p := 3) (q := 5813) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1455 : 0 < OMA.S_oeis_a069360.a 1455 := by
  refine a_pos_of (p := 7) (q := 5813) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1456 : 0 < OMA.S_oeis_a069360.a 1456 := by
  refine a_pos_of (p := 3) (q := 5821) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1457 : 0 < OMA.S_oeis_a069360.a 1457 := by
  refine a_pos_of (p := 7) (q := 5821) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1458 : 0 < OMA.S_oeis_a069360.a 1458 := by
  refine a_pos_of (p := 5) (q := 5827) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1459 : 0 < OMA.S_oeis_a069360.a 1459 := by
  refine a_pos_of (p := 23) (q := 5813) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1460 : 0 < OMA.S_oeis_a069360.a 1460 := by
  refine a_pos_of (p := 13) (q := 5827) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1461 : 0 < OMA.S_oeis_a069360.a 1461 := by
  refine a_pos_of (p := 5) (q := 5839) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1462 : 0 < OMA.S_oeis_a069360.a 1462 := by
  refine a_pos_of (p := 5) (q := 5843) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1463 : 0 < OMA.S_oeis_a069360.a 1463 := by
  refine a_pos_of (p := 3) (q := 5849) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1464 : 0 < OMA.S_oeis_a069360.a 1464 := by
  refine a_pos_of (p := 5) (q := 5851) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1465 : 0 < OMA.S_oeis_a069360.a 1465 := by
  refine a_pos_of (p := 3) (q := 5857) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1466 : 0 < OMA.S_oeis_a069360.a 1466 := by
  refine a_pos_of (p := 3) (q := 5861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1467 : 0 < OMA.S_oeis_a069360.a 1467 := by
  refine a_pos_of (p := 7) (q := 5861) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1468 : 0 < OMA.S_oeis_a069360.a 1468 := by
  refine a_pos_of (p := 3) (q := 5869) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1469 : 0 < OMA.S_oeis_a069360.a 1469 := by
  refine a_pos_of (p := 7) (q := 5869) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1470 : 0 < OMA.S_oeis_a069360.a 1470 := by
  refine a_pos_of (p := 11) (q := 5869) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1471 : 0 < OMA.S_oeis_a069360.a 1471 := by
  refine a_pos_of (p := 3) (q := 5881) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1472 : 0 < OMA.S_oeis_a069360.a 1472 := by
  refine a_pos_of (p := 7) (q := 5881) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1473 : 0 < OMA.S_oeis_a069360.a 1473 := by
  refine a_pos_of (p := 11) (q := 5881) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1474 : 0 < OMA.S_oeis_a069360.a 1474 := by
  refine a_pos_of (p := 17) (q := 5879) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1475 : 0 < OMA.S_oeis_a069360.a 1475 := by
  refine a_pos_of (p := 3) (q := 5897) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1476 : 0 < OMA.S_oeis_a069360.a 1476 := by
  refine a_pos_of (p := 7) (q := 5897) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1477 : 0 < OMA.S_oeis_a069360.a 1477 := by
  refine a_pos_of (p := 5) (q := 5903) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1478 : 0 < OMA.S_oeis_a069360.a 1478 := by
  refine a_pos_of (p := 31) (q := 5881) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1479 : 0 < OMA.S_oeis_a069360.a 1479 := by
  refine a_pos_of (p := 13) (q := 5903) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1480 : 0 < OMA.S_oeis_a069360.a 1480 := by
  refine a_pos_of (p := 17) (q := 5903) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1481 : 0 < OMA.S_oeis_a069360.a 1481 := by
  refine a_pos_of (p := 43) (q := 5881) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1482 : 0 < OMA.S_oeis_a069360.a 1482 := by
  refine a_pos_of (p := 5) (q := 5923) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1483 : 0 < OMA.S_oeis_a069360.a 1483 := by
  refine a_pos_of (p := 5) (q := 5927) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1484 : 0 < OMA.S_oeis_a069360.a 1484 := by
  refine a_pos_of (p := 13) (q := 5923) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1485 : 0 < OMA.S_oeis_a069360.a 1485 := by
  refine a_pos_of (p := 13) (q := 5927) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1486 : 0 < OMA.S_oeis_a069360.a 1486 := by
  refine a_pos_of (p := 5) (q := 5939) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1487 : 0 < OMA.S_oeis_a069360.a 1487 := by
  refine a_pos_of (p := 67) (q := 5881) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1488 : 0 < OMA.S_oeis_a069360.a 1488 := by
  refine a_pos_of (p := 13) (q := 5939) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1489 : 0 < OMA.S_oeis_a069360.a 1489 := by
  refine a_pos_of (p := 3) (q := 5953) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1490 : 0 < OMA.S_oeis_a069360.a 1490 := by
  refine a_pos_of (p := 7) (q := 5953) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1491 : 0 < OMA.S_oeis_a069360.a 1491 := by
  refine a_pos_of (p := 11) (q := 5953) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1492 : 0 < OMA.S_oeis_a069360.a 1492 := by
  refine a_pos_of (p := 29) (q := 5939) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1493 : 0 < OMA.S_oeis_a069360.a 1493 := by
  refine a_pos_of (p := 19) (q := 5953) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1494 : 0 < OMA.S_oeis_a069360.a 1494 := by
  refine a_pos_of (p := 23) (q := 5953) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1495 : 0 < OMA.S_oeis_a069360.a 1495 := by
  refine a_pos_of (p := 41) (q := 5939) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1496 : 0 < OMA.S_oeis_a069360.a 1496 := by
  refine a_pos_of (p := 3) (q := 5981) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1497 : 0 < OMA.S_oeis_a069360.a 1497 := by
  refine a_pos_of (p := 7) (q := 5981) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1498 : 0 < OMA.S_oeis_a069360.a 1498 := by
  refine a_pos_of (p := 5) (q := 5987) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1499 : 0 < OMA.S_oeis_a069360.a 1499 := by
  refine a_pos_of (p := 43) (q := 5953) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1500 : 0 < OMA.S_oeis_a069360.a 1500 := by
  refine a_pos_of (p := 13) (q := 5987) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1501 : 0 < OMA.S_oeis_a069360.a 1501 := by
  refine a_pos_of (p := 17) (q := 5987) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1502 : 0 < OMA.S_oeis_a069360.a 1502 := by
  refine a_pos_of (p := 127) (q := 5881) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1503 : 0 < OMA.S_oeis_a069360.a 1503 := by
  refine a_pos_of (p := 5) (q := 6007) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1504 : 0 < OMA.S_oeis_a069360.a 1504 := by
  refine a_pos_of (p := 5) (q := 6011) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1505 : 0 < OMA.S_oeis_a069360.a 1505 := by
  refine a_pos_of (p := 13) (q := 6007) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1506 : 0 < OMA.S_oeis_a069360.a 1506 := by
  refine a_pos_of (p := 13) (q := 6011) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1507 : 0 < OMA.S_oeis_a069360.a 1507 := by
  refine a_pos_of (p := 17) (q := 6011) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1508 : 0 < OMA.S_oeis_a069360.a 1508 := by
  refine a_pos_of (p := 3) (q := 6029) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1509 : 0 < OMA.S_oeis_a069360.a 1509 := by
  refine a_pos_of (p := 7) (q := 6029) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1510 : 0 < OMA.S_oeis_a069360.a 1510 := by
  refine a_pos_of (p := 3) (q := 6037) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1511 : 0 < OMA.S_oeis_a069360.a 1511 := by
  refine a_pos_of (p := 7) (q := 6037) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1512 : 0 < OMA.S_oeis_a069360.a 1512 := by
  refine a_pos_of (p := 5) (q := 6043) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1513 : 0 < OMA.S_oeis_a069360.a 1513 := by
  refine a_pos_of (p := 5) (q := 6047) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1514 : 0 < OMA.S_oeis_a069360.a 1514 := by
  refine a_pos_of (p := 3) (q := 6053) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1515 : 0 < OMA.S_oeis_a069360.a 1515 := by
  refine a_pos_of (p := 7) (q := 6053) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1516 : 0 < OMA.S_oeis_a069360.a 1516 := by
  refine a_pos_of (p := 11) (q := 6053) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1517 : 0 < OMA.S_oeis_a069360.a 1517 := by
  refine a_pos_of (p := 31) (q := 6037) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1518 : 0 < OMA.S_oeis_a069360.a 1518 := by
  refine a_pos_of (p := 5) (q := 6067) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1519 : 0 < OMA.S_oeis_a069360.a 1519 := by
  refine a_pos_of (p := 3) (q := 6073) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1520 : 0 < OMA.S_oeis_a069360.a 1520 := by
  refine a_pos_of (p := 7) (q := 6073) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1521 : 0 < OMA.S_oeis_a069360.a 1521 := by
  refine a_pos_of (p := 5) (q := 6079) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1522 : 0 < OMA.S_oeis_a069360.a 1522 := by
  refine a_pos_of (p := 41) (q := 6047) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1523 : 0 < OMA.S_oeis_a069360.a 1523 := by
  refine a_pos_of (p := 3) (q := 6089) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1524 : 0 < OMA.S_oeis_a069360.a 1524 := by
  refine a_pos_of (p := 5) (q := 6091) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1525 : 0 < OMA.S_oeis_a069360.a 1525 := by
  refine a_pos_of (p := 11) (q := 6089) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1526 : 0 < OMA.S_oeis_a069360.a 1526 := by
  refine a_pos_of (p := 3) (q := 6101) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1527 : 0 < OMA.S_oeis_a069360.a 1527 := by
  refine a_pos_of (p := 7) (q := 6101) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1528 : 0 < OMA.S_oeis_a069360.a 1528 := by
  refine a_pos_of (p := 11) (q := 6101) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1529 : 0 < OMA.S_oeis_a069360.a 1529 := by
  refine a_pos_of (p := 3) (q := 6113) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1530 : 0 < OMA.S_oeis_a069360.a 1530 := by
  refine a_pos_of (p := 7) (q := 6113) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1531 : 0 < OMA.S_oeis_a069360.a 1531 := by
  refine a_pos_of (p := 3) (q := 6121) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1532 : 0 < OMA.S_oeis_a069360.a 1532 := by
  refine a_pos_of (p := 7) (q := 6121) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1533 : 0 < OMA.S_oeis_a069360.a 1533 := by
  refine a_pos_of (p := 11) (q := 6121) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1534 : 0 < OMA.S_oeis_a069360.a 1534 := by
  refine a_pos_of (p := 3) (q := 6133) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1535 : 0 < OMA.S_oeis_a069360.a 1535 := by
  refine a_pos_of (p := 7) (q := 6133) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1536 : 0 < OMA.S_oeis_a069360.a 1536 := by
  refine a_pos_of (p := 11) (q := 6133) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1537 : 0 < OMA.S_oeis_a069360.a 1537 := by
  refine a_pos_of (p := 5) (q := 6143) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1538 : 0 < OMA.S_oeis_a069360.a 1538 := by
  refine a_pos_of (p := 19) (q := 6133) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1539 : 0 < OMA.S_oeis_a069360.a 1539 := by
  refine a_pos_of (p := 5) (q := 6151) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1540 : 0 < OMA.S_oeis_a069360.a 1540 := by
  refine a_pos_of (p := 17) (q := 6143) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1541 : 0 < OMA.S_oeis_a069360.a 1541 := by
  refine a_pos_of (p := 13) (q := 6151) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1542 : 0 < OMA.S_oeis_a069360.a 1542 := by
  refine a_pos_of (p := 5) (q := 6163) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1543 : 0 < OMA.S_oeis_a069360.a 1543 := by
  refine a_pos_of (p := 29) (q := 6143) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1544 : 0 < OMA.S_oeis_a069360.a 1544 := by
  refine a_pos_of (p := 3) (q := 6173) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1545 : 0 < OMA.S_oeis_a069360.a 1545 := by
  refine a_pos_of (p := 7) (q := 6173) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1546 : 0 < OMA.S_oeis_a069360.a 1546 := by
  refine a_pos_of (p := 11) (q := 6173) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1547 : 0 < OMA.S_oeis_a069360.a 1547 := by
  refine a_pos_of (p := 37) (q := 6151) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1548 : 0 < OMA.S_oeis_a069360.a 1548 := by
  refine a_pos_of (p := 19) (q := 6173) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1549 : 0 < OMA.S_oeis_a069360.a 1549 := by
  refine a_pos_of (p := 23) (q := 6173) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1550 : 0 < OMA.S_oeis_a069360.a 1550 := by
  refine a_pos_of (p := 3) (q := 6197) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1551 : 0 < OMA.S_oeis_a069360.a 1551 := by
  refine a_pos_of (p := 5) (q := 6199) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1552 : 0 < OMA.S_oeis_a069360.a 1552 := by
  refine a_pos_of (p := 5) (q := 6203) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1553 : 0 < OMA.S_oeis_a069360.a 1553 := by
  refine a_pos_of (p := 13) (q := 6199) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1554 : 0 < OMA.S_oeis_a069360.a 1554 := by
  refine a_pos_of (p := 5) (q := 6211) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1555 : 0 < OMA.S_oeis_a069360.a 1555 := by
  refine a_pos_of (p := 3) (q := 6217) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1556 : 0 < OMA.S_oeis_a069360.a 1556 := by
  refine a_pos_of (p := 3) (q := 6221) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1557 : 0 < OMA.S_oeis_a069360.a 1557 := by
  refine a_pos_of (p := 7) (q := 6221) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1558 : 0 < OMA.S_oeis_a069360.a 1558 := by
  refine a_pos_of (p := 3) (q := 6229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1559 : 0 < OMA.S_oeis_a069360.a 1559 := by
  refine a_pos_of (p := 7) (q := 6229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1560 : 0 < OMA.S_oeis_a069360.a 1560 := by
  refine a_pos_of (p := 11) (q := 6229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1561 : 0 < OMA.S_oeis_a069360.a 1561 := by
  refine a_pos_of (p := 23) (q := 6221) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1562 : 0 < OMA.S_oeis_a069360.a 1562 := by
  refine a_pos_of (p := 19) (q := 6229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1563 : 0 < OMA.S_oeis_a069360.a 1563 := by
  refine a_pos_of (p := 5) (q := 6247) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1564 : 0 < OMA.S_oeis_a069360.a 1564 := by
  refine a_pos_of (p := 53) (q := 6203) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1565 : 0 < OMA.S_oeis_a069360.a 1565 := by
  refine a_pos_of (p := 3) (q := 6257) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1566 : 0 < OMA.S_oeis_a069360.a 1566 := by
  refine a_pos_of (p := 7) (q := 6257) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1567 : 0 < OMA.S_oeis_a069360.a 1567 := by
  refine a_pos_of (p := 5) (q := 6263) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1568 : 0 < OMA.S_oeis_a069360.a 1568 := by
  refine a_pos_of (p := 3) (q := 6269) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1569 : 0 < OMA.S_oeis_a069360.a 1569 := by
  refine a_pos_of (p := 5) (q := 6271) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1570 : 0 < OMA.S_oeis_a069360.a 1570 := by
  refine a_pos_of (p := 3) (q := 6277) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1571 : 0 < OMA.S_oeis_a069360.a 1571 := by
  refine a_pos_of (p := 7) (q := 6277) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1572 : 0 < OMA.S_oeis_a069360.a 1572 := by
  refine a_pos_of (p := 11) (q := 6277) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1573 : 0 < OMA.S_oeis_a069360.a 1573 := by
  refine a_pos_of (p := 5) (q := 6287) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1574 : 0 < OMA.S_oeis_a069360.a 1574 := by
  refine a_pos_of (p := 19) (q := 6277) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1575 : 0 < OMA.S_oeis_a069360.a 1575 := by
  refine a_pos_of (p := 13) (q := 6287) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1576 : 0 < OMA.S_oeis_a069360.a 1576 := by
  refine a_pos_of (p := 3) (q := 6301) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1577 : 0 < OMA.S_oeis_a069360.a 1577 := by
  refine a_pos_of (p := 7) (q := 6301) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1578 : 0 < OMA.S_oeis_a069360.a 1578 := by
  refine a_pos_of (p := 11) (q := 6301) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1579 : 0 < OMA.S_oeis_a069360.a 1579 := by
  refine a_pos_of (p := 5) (q := 6311) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1580 : 0 < OMA.S_oeis_a069360.a 1580 := by
  refine a_pos_of (p := 3) (q := 6317) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1581 : 0 < OMA.S_oeis_a069360.a 1581 := by
  refine a_pos_of (p := 7) (q := 6317) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1582 : 0 < OMA.S_oeis_a069360.a 1582 := by
  refine a_pos_of (p := 5) (q := 6323) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1583 : 0 < OMA.S_oeis_a069360.a 1583 := by
  refine a_pos_of (p := 3) (q := 6329) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1584 : 0 < OMA.S_oeis_a069360.a 1584 := by
  refine a_pos_of (p := 7) (q := 6329) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1585 : 0 < OMA.S_oeis_a069360.a 1585 := by
  refine a_pos_of (p := 3) (q := 6337) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1586 : 0 < OMA.S_oeis_a069360.a 1586 := by
  refine a_pos_of (p := 7) (q := 6337) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1587 : 0 < OMA.S_oeis_a069360.a 1587 := by
  refine a_pos_of (p := 5) (q := 6343) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1588 : 0 < OMA.S_oeis_a069360.a 1588 := by
  refine a_pos_of (p := 23) (q := 6329) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1589 : 0 < OMA.S_oeis_a069360.a 1589 := by
  refine a_pos_of (p := 3) (q := 6353) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1590 : 0 < OMA.S_oeis_a069360.a 1590 := by
  refine a_pos_of (p := 7) (q := 6353) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1591 : 0 < OMA.S_oeis_a069360.a 1591 := by
  refine a_pos_of (p := 3) (q := 6361) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1592 : 0 < OMA.S_oeis_a069360.a 1592 := by
  refine a_pos_of (p := 7) (q := 6361) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1593 : 0 < OMA.S_oeis_a069360.a 1593 := by
  refine a_pos_of (p := 5) (q := 6367) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1594 : 0 < OMA.S_oeis_a069360.a 1594 := by
  refine a_pos_of (p := 3) (q := 6373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1595 : 0 < OMA.S_oeis_a069360.a 1595 := by
  refine a_pos_of (p := 7) (q := 6373) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1596 : 0 < OMA.S_oeis_a069360.a 1596 := by
  refine a_pos_of (p := 5) (q := 6379) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1597 : 0 < OMA.S_oeis_a069360.a 1597 := by
  refine a_pos_of (p := 29) (q := 6359) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1598 : 0 < OMA.S_oeis_a069360.a 1598 := by
  refine a_pos_of (p := 3) (q := 6389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1599 : 0 < OMA.S_oeis_a069360.a 1599 := by
  refine a_pos_of (p := 7) (q := 6389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1600 : 0 < OMA.S_oeis_a069360.a 1600 := by
  refine a_pos_of (p := 3) (q := 6397) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1601 : 0 < OMA.S_oeis_a069360.a 1601 := by
  refine a_pos_of (p := 7) (q := 6397) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1602 : 0 < OMA.S_oeis_a069360.a 1602 := by
  refine a_pos_of (p := 11) (q := 6397) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1603 : 0 < OMA.S_oeis_a069360.a 1603 := by
  refine a_pos_of (p := 23) (q := 6389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1604 : 0 < OMA.S_oeis_a069360.a 1604 := by
  refine a_pos_of (p := 19) (q := 6397) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1605 : 0 < OMA.S_oeis_a069360.a 1605 := by
  refine a_pos_of (p := 23) (q := 6397) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1606 : 0 < OMA.S_oeis_a069360.a 1606 := by
  refine a_pos_of (p := 3) (q := 6421) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1607 : 0 < OMA.S_oeis_a069360.a 1607 := by
  refine a_pos_of (p := 7) (q := 6421) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1608 : 0 < OMA.S_oeis_a069360.a 1608 := by
  refine a_pos_of (p := 5) (q := 6427) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1609 : 0 < OMA.S_oeis_a069360.a 1609 := by
  refine a_pos_of (p := 47) (q := 6389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1610 : 0 < OMA.S_oeis_a069360.a 1610 := by
  refine a_pos_of (p := 13) (q := 6427) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1611 : 0 < OMA.S_oeis_a069360.a 1611 := by
  refine a_pos_of (p := 17) (q := 6427) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1612 : 0 < OMA.S_oeis_a069360.a 1612 := by
  refine a_pos_of (p := 59) (q := 6389) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1613 : 0 < OMA.S_oeis_a069360.a 1613 := by
  refine a_pos_of (p := 3) (q := 6449) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1614 : 0 < OMA.S_oeis_a069360.a 1614 := by
  refine a_pos_of (p := 5) (q := 6451) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1615 : 0 < OMA.S_oeis_a069360.a 1615 := by
  refine a_pos_of (p := 11) (q := 6449) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1616 : 0 < OMA.S_oeis_a069360.a 1616 := by
  refine a_pos_of (p := 13) (q := 6451) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1617 : 0 < OMA.S_oeis_a069360.a 1617 := by
  refine a_pos_of (p := 17) (q := 6451) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1618 : 0 < OMA.S_oeis_a069360.a 1618 := by
  refine a_pos_of (p := 3) (q := 6469) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1619 : 0 < OMA.S_oeis_a069360.a 1619 := by
  refine a_pos_of (p := 3) (q := 6473) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1620 : 0 < OMA.S_oeis_a069360.a 1620 := by
  refine a_pos_of (p := 7) (q := 6473) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1621 : 0 < OMA.S_oeis_a069360.a 1621 := by
  refine a_pos_of (p := 3) (q := 6481) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1622 : 0 < OMA.S_oeis_a069360.a 1622 := by
  refine a_pos_of (p := 7) (q := 6481) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1623 : 0 < OMA.S_oeis_a069360.a 1623 := by
  refine a_pos_of (p := 11) (q := 6481) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1624 : 0 < OMA.S_oeis_a069360.a 1624 := by
  refine a_pos_of (p := 5) (q := 6491) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1625 : 0 < OMA.S_oeis_a069360.a 1625 := by
  refine a_pos_of (p := 19) (q := 6481) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1626 : 0 < OMA.S_oeis_a069360.a 1626 := by
  refine a_pos_of (p := 13) (q := 6491) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1627 : 0 < OMA.S_oeis_a069360.a 1627 := by
  refine a_pos_of (p := 17) (q := 6491) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1628 : 0 < OMA.S_oeis_a069360.a 1628 := by
  refine a_pos_of (p := 31) (q := 6481) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1629 : 0 < OMA.S_oeis_a069360.a 1629 := by
  refine a_pos_of (p := 43) (q := 6473) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1630 : 0 < OMA.S_oeis_a069360.a 1630 := by
  refine a_pos_of (p := 29) (q := 6491) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1631 : 0 < OMA.S_oeis_a069360.a 1631 := by
  refine a_pos_of (p := 3) (q := 6521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1632 : 0 < OMA.S_oeis_a069360.a 1632 := by
  refine a_pos_of (p := 7) (q := 6521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1633 : 0 < OMA.S_oeis_a069360.a 1633 := by
  refine a_pos_of (p := 3) (q := 6529) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1634 : 0 < OMA.S_oeis_a069360.a 1634 := by
  refine a_pos_of (p := 7) (q := 6529) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1635 : 0 < OMA.S_oeis_a069360.a 1635 := by
  refine a_pos_of (p := 11) (q := 6529) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1636 : 0 < OMA.S_oeis_a069360.a 1636 := by
  refine a_pos_of (p := 23) (q := 6521) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1637 : 0 < OMA.S_oeis_a069360.a 1637 := by
  refine a_pos_of (p := 19) (q := 6529) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1638 : 0 < OMA.S_oeis_a069360.a 1638 := by
  refine a_pos_of (p := 5) (q := 6547) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1639 : 0 < OMA.S_oeis_a069360.a 1639 := by
  refine a_pos_of (p := 3) (q := 6553) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1640 : 0 < OMA.S_oeis_a069360.a 1640 := by
  refine a_pos_of (p := 7) (q := 6553) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1641 : 0 < OMA.S_oeis_a069360.a 1641 := by
  refine a_pos_of (p := 11) (q := 6553) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1642 : 0 < OMA.S_oeis_a069360.a 1642 := by
  refine a_pos_of (p := 5) (q := 6563) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1643 : 0 < OMA.S_oeis_a069360.a 1643 := by
  refine a_pos_of (p := 3) (q := 6569) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1644 : 0 < OMA.S_oeis_a069360.a 1644 := by
  refine a_pos_of (p := 5) (q := 6571) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1645 : 0 < OMA.S_oeis_a069360.a 1645 := by
  refine a_pos_of (p := 3) (q := 6577) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1646 : 0 < OMA.S_oeis_a069360.a 1646 := by
  refine a_pos_of (p := 3) (q := 6581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1647 : 0 < OMA.S_oeis_a069360.a 1647 := by
  refine a_pos_of (p := 7) (q := 6581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1648 : 0 < OMA.S_oeis_a069360.a 1648 := by
  refine a_pos_of (p := 11) (q := 6581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1649 : 0 < OMA.S_oeis_a069360.a 1649 := by
  refine a_pos_of (p := 19) (q := 6577) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1650 : 0 < OMA.S_oeis_a069360.a 1650 := by
  refine a_pos_of (p := 19) (q := 6581) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1651 : 0 < OMA.S_oeis_a069360.a 1651 := by
  refine a_pos_of (p := 5) (q := 6599) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1652 : 0 < OMA.S_oeis_a069360.a 1652 := by
  refine a_pos_of (p := 31) (q := 6577) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1653 : 0 < OMA.S_oeis_a069360.a 1653 := by
  refine a_pos_of (p := 5) (q := 6607) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1654 : 0 < OMA.S_oeis_a069360.a 1654 := by
  refine a_pos_of (p := 17) (q := 6599) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1655 : 0 < OMA.S_oeis_a069360.a 1655 := by
  refine a_pos_of (p := 13) (q := 6607) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1656 : 0 < OMA.S_oeis_a069360.a 1656 := by
  refine a_pos_of (p := 5) (q := 6619) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1657 : 0 < OMA.S_oeis_a069360.a 1657 := by
  refine a_pos_of (p := 29) (q := 6599) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1658 : 0 < OMA.S_oeis_a069360.a 1658 := by
  refine a_pos_of (p := 13) (q := 6619) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1659 : 0 < OMA.S_oeis_a069360.a 1659 := by
  refine a_pos_of (p := 17) (q := 6619) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1660 : 0 < OMA.S_oeis_a069360.a 1660 := by
  refine a_pos_of (p := 3) (q := 6637) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1661 : 0 < OMA.S_oeis_a069360.a 1661 := by
  refine a_pos_of (p := 7) (q := 6637) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1662 : 0 < OMA.S_oeis_a069360.a 1662 := by
  refine a_pos_of (p := 11) (q := 6637) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1663 : 0 < OMA.S_oeis_a069360.a 1663 := by
  refine a_pos_of (p := 53) (q := 6599) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1664 : 0 < OMA.S_oeis_a069360.a 1664 := by
  refine a_pos_of (p := 3) (q := 6653) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1665 : 0 < OMA.S_oeis_a069360.a 1665 := by
  refine a_pos_of (p := 7) (q := 6653) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1666 : 0 < OMA.S_oeis_a069360.a 1666 := by
  refine a_pos_of (p := 3) (q := 6661) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1667 : 0 < OMA.S_oeis_a069360.a 1667 := by
  refine a_pos_of (p := 7) (q := 6661) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1668 : 0 < OMA.S_oeis_a069360.a 1668 := by
  refine a_pos_of (p := 11) (q := 6661) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1669 : 0 < OMA.S_oeis_a069360.a 1669 := by
  refine a_pos_of (p := 3) (q := 6673) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1670 : 0 < OMA.S_oeis_a069360.a 1670 := by
  refine a_pos_of (p := 7) (q := 6673) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1671 : 0 < OMA.S_oeis_a069360.a 1671 := by
  refine a_pos_of (p := 5) (q := 6679) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1672 : 0 < OMA.S_oeis_a069360.a 1672 := by
  refine a_pos_of (p := 29) (q := 6659) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1673 : 0 < OMA.S_oeis_a069360.a 1673 := by
  refine a_pos_of (p := 3) (q := 6689) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1674 : 0 < OMA.S_oeis_a069360.a 1674 := by
  refine a_pos_of (p := 5) (q := 6691) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1675 : 0 < OMA.S_oeis_a069360.a 1675 := by
  refine a_pos_of (p := 11) (q := 6689) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1676 : 0 < OMA.S_oeis_a069360.a 1676 := by
  refine a_pos_of (p := 3) (q := 6701) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1677 : 0 < OMA.S_oeis_a069360.a 1677 := by
  refine a_pos_of (p := 5) (q := 6703) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1678 : 0 < OMA.S_oeis_a069360.a 1678 := by
  refine a_pos_of (p := 3) (q := 6709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1679 : 0 < OMA.S_oeis_a069360.a 1679 := by
  refine a_pos_of (p := 7) (q := 6709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1680 : 0 < OMA.S_oeis_a069360.a 1680 := by
  refine a_pos_of (p := 11) (q := 6709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1681 : 0 < OMA.S_oeis_a069360.a 1681 := by
  refine a_pos_of (p := 5) (q := 6719) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1682 : 0 < OMA.S_oeis_a069360.a 1682 := by
  refine a_pos_of (p := 19) (q := 6709) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1683 : 0 < OMA.S_oeis_a069360.a 1683 := by
  refine a_pos_of (p := 13) (q := 6719) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1684 : 0 < OMA.S_oeis_a069360.a 1684 := by
  refine a_pos_of (p := 3) (q := 6733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1685 : 0 < OMA.S_oeis_a069360.a 1685 := by
  refine a_pos_of (p := 3) (q := 6737) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1686 : 0 < OMA.S_oeis_a069360.a 1686 := by
  refine a_pos_of (p := 7) (q := 6737) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1687 : 0 < OMA.S_oeis_a069360.a 1687 := by
  refine a_pos_of (p := 11) (q := 6737) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1688 : 0 < OMA.S_oeis_a069360.a 1688 := by
  refine a_pos_of (p := 19) (q := 6733) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1689 : 0 < OMA.S_oeis_a069360.a 1689 := by
  refine a_pos_of (p := 19) (q := 6737) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1690 : 0 < OMA.S_oeis_a069360.a 1690 := by
  refine a_pos_of (p := 23) (q := 6737) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1691 : 0 < OMA.S_oeis_a069360.a 1691 := by
  refine a_pos_of (p := 3) (q := 6761) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1692 : 0 < OMA.S_oeis_a069360.a 1692 := by
  refine a_pos_of (p := 5) (q := 6763) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1693 : 0 < OMA.S_oeis_a069360.a 1693 := by
  refine a_pos_of (p := 11) (q := 6761) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1694 : 0 < OMA.S_oeis_a069360.a 1694 := by
  refine a_pos_of (p := 13) (q := 6763) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1695 : 0 < OMA.S_oeis_a069360.a 1695 := by
  refine a_pos_of (p := 17) (q := 6763) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1696 : 0 < OMA.S_oeis_a069360.a 1696 := by
  refine a_pos_of (p := 3) (q := 6781) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1697 : 0 < OMA.S_oeis_a069360.a 1697 := by
  refine a_pos_of (p := 7) (q := 6781) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1698 : 0 < OMA.S_oeis_a069360.a 1698 := by
  refine a_pos_of (p := 11) (q := 6781) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1699 : 0 < OMA.S_oeis_a069360.a 1699 := by
  refine a_pos_of (p := 3) (q := 6793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1700 : 0 < OMA.S_oeis_a069360.a 1700 := by
  refine a_pos_of (p := 7) (q := 6793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1701 : 0 < OMA.S_oeis_a069360.a 1701 := by
  refine a_pos_of (p := 11) (q := 6793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1702 : 0 < OMA.S_oeis_a069360.a 1702 := by
  refine a_pos_of (p := 5) (q := 6803) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1703 : 0 < OMA.S_oeis_a069360.a 1703 := by
  refine a_pos_of (p := 19) (q := 6793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1704 : 0 < OMA.S_oeis_a069360.a 1704 := by
  refine a_pos_of (p := 13) (q := 6803) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1705 : 0 < OMA.S_oeis_a069360.a 1705 := by
  refine a_pos_of (p := 17) (q := 6803) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1706 : 0 < OMA.S_oeis_a069360.a 1706 := by
  refine a_pos_of (p := 31) (q := 6793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1707 : 0 < OMA.S_oeis_a069360.a 1707 := by
  refine a_pos_of (p := 5) (q := 6823) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1708 : 0 < OMA.S_oeis_a069360.a 1708 := by
  refine a_pos_of (p := 3) (q := 6829) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1709 : 0 < OMA.S_oeis_a069360.a 1709 := by
  refine a_pos_of (p := 3) (q := 6833) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1710 : 0 < OMA.S_oeis_a069360.a 1710 := by
  refine a_pos_of (p := 7) (q := 6833) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1711 : 0 < OMA.S_oeis_a069360.a 1711 := by
  refine a_pos_of (p := 3) (q := 6841) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1712 : 0 < OMA.S_oeis_a069360.a 1712 := by
  refine a_pos_of (p := 7) (q := 6841) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1713 : 0 < OMA.S_oeis_a069360.a 1713 := by
  refine a_pos_of (p := 11) (q := 6841) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1714 : 0 < OMA.S_oeis_a069360.a 1714 := by
  refine a_pos_of (p := 23) (q := 6833) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1715 : 0 < OMA.S_oeis_a069360.a 1715 := by
  refine a_pos_of (p := 3) (q := 6857) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1716 : 0 < OMA.S_oeis_a069360.a 1716 := by
  refine a_pos_of (p := 7) (q := 6857) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1717 : 0 < OMA.S_oeis_a069360.a 1717 := by
  refine a_pos_of (p := 5) (q := 6863) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1718 : 0 < OMA.S_oeis_a069360.a 1718 := by
  refine a_pos_of (p := 3) (q := 6869) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1719 : 0 < OMA.S_oeis_a069360.a 1719 := by
  refine a_pos_of (p := 5) (q := 6871) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1720 : 0 < OMA.S_oeis_a069360.a 1720 := by
  refine a_pos_of (p := 11) (q := 6869) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1721 : 0 < OMA.S_oeis_a069360.a 1721 := by
  refine a_pos_of (p := 13) (q := 6871) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1722 : 0 < OMA.S_oeis_a069360.a 1722 := by
  refine a_pos_of (p := 5) (q := 6883) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1723 : 0 < OMA.S_oeis_a069360.a 1723 := by
  refine a_pos_of (p := 23) (q := 6869) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1724 : 0 < OMA.S_oeis_a069360.a 1724 := by
  refine a_pos_of (p := 13) (q := 6883) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1725 : 0 < OMA.S_oeis_a069360.a 1725 := by
  refine a_pos_of (p := 17) (q := 6883) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1726 : 0 < OMA.S_oeis_a069360.a 1726 := by
  refine a_pos_of (p := 5) (q := 6899) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1727 : 0 < OMA.S_oeis_a069360.a 1727 := by
  refine a_pos_of (p := 37) (q := 6871) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1728 : 0 < OMA.S_oeis_a069360.a 1728 := by
  refine a_pos_of (p := 5) (q := 6907) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1729 : 0 < OMA.S_oeis_a069360.a 1729 := by
  refine a_pos_of (p := 5) (q := 6911) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1730 : 0 < OMA.S_oeis_a069360.a 1730 := by
  refine a_pos_of (p := 3) (q := 6917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1731 : 0 < OMA.S_oeis_a069360.a 1731 := by
  refine a_pos_of (p := 7) (q := 6917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1732 : 0 < OMA.S_oeis_a069360.a 1732 := by
  refine a_pos_of (p := 11) (q := 6917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1733 : 0 < OMA.S_oeis_a069360.a 1733 := by
  refine a_pos_of (p := 61) (q := 6871) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1734 : 0 < OMA.S_oeis_a069360.a 1734 := by
  refine a_pos_of (p := 19) (q := 6917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1735 : 0 < OMA.S_oeis_a069360.a 1735 := by
  refine a_pos_of (p := 23) (q := 6917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1736 : 0 < OMA.S_oeis_a069360.a 1736 := by
  refine a_pos_of (p := 37) (q := 6907) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1737 : 0 < OMA.S_oeis_a069360.a 1737 := by
  refine a_pos_of (p := 31) (q := 6917) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1738 : 0 < OMA.S_oeis_a069360.a 1738 := by
  refine a_pos_of (p := 3) (q := 6949) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1739 : 0 < OMA.S_oeis_a069360.a 1739 := by
  refine a_pos_of (p := 7) (q := 6949) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1740 : 0 < OMA.S_oeis_a069360.a 1740 := by
  refine a_pos_of (p := 11) (q := 6949) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1741 : 0 < OMA.S_oeis_a069360.a 1741 := by
  refine a_pos_of (p := 3) (q := 6961) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1742 : 0 < OMA.S_oeis_a069360.a 1742 := by
  refine a_pos_of (p := 7) (q := 6961) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1743 : 0 < OMA.S_oeis_a069360.a 1743 := by
  refine a_pos_of (p := 5) (q := 6967) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1744 : 0 < OMA.S_oeis_a069360.a 1744 := by
  refine a_pos_of (p := 5) (q := 6971) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1745 : 0 < OMA.S_oeis_a069360.a 1745 := by
  refine a_pos_of (p := 3) (q := 6977) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1746 : 0 < OMA.S_oeis_a069360.a 1746 := by
  refine a_pos_of (p := 7) (q := 6977) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1747 : 0 < OMA.S_oeis_a069360.a 1747 := by
  refine a_pos_of (p := 5) (q := 6983) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1748 : 0 < OMA.S_oeis_a069360.a 1748 := by
  refine a_pos_of (p := 31) (q := 6961) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1749 : 0 < OMA.S_oeis_a069360.a 1749 := by
  refine a_pos_of (p := 5) (q := 6991) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1750 : 0 < OMA.S_oeis_a069360.a 1750 := by
  refine a_pos_of (p := 3) (q := 6997) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1751 : 0 < OMA.S_oeis_a069360.a 1751 := by
  refine a_pos_of (p := 3) (q := 7001) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1752 : 0 < OMA.S_oeis_a069360.a 1752 := by
  refine a_pos_of (p := 7) (q := 7001) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1753 : 0 < OMA.S_oeis_a069360.a 1753 := by
  refine a_pos_of (p := 11) (q := 7001) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1754 : 0 < OMA.S_oeis_a069360.a 1754 := by
  refine a_pos_of (p := 3) (q := 7013) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1755 : 0 < OMA.S_oeis_a069360.a 1755 := by
  refine a_pos_of (p := 7) (q := 7013) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1756 : 0 < OMA.S_oeis_a069360.a 1756 := by
  refine a_pos_of (p := 5) (q := 7019) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1757 : 0 < OMA.S_oeis_a069360.a 1757 := by
  refine a_pos_of (p := 31) (q := 6997) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1758 : 0 < OMA.S_oeis_a069360.a 1758 := by
  refine a_pos_of (p := 5) (q := 7027) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1759 : 0 < OMA.S_oeis_a069360.a 1759 := by
  refine a_pos_of (p := 17) (q := 7019) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1760 : 0 < OMA.S_oeis_a069360.a 1760 := by
  refine a_pos_of (p := 13) (q := 7027) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1761 : 0 < OMA.S_oeis_a069360.a 1761 := by
  refine a_pos_of (p := 5) (q := 7039) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1762 : 0 < OMA.S_oeis_a069360.a 1762 := by
  refine a_pos_of (p := 5) (q := 7043) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1763 : 0 < OMA.S_oeis_a069360.a 1763 := by
  refine a_pos_of (p := 13) (q := 7039) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1764 : 0 < OMA.S_oeis_a069360.a 1764 := by
  refine a_pos_of (p := 13) (q := 7043) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1765 : 0 < OMA.S_oeis_a069360.a 1765 := by
  refine a_pos_of (p := 3) (q := 7057) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1766 : 0 < OMA.S_oeis_a069360.a 1766 := by
  refine a_pos_of (p := 7) (q := 7057) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1767 : 0 < OMA.S_oeis_a069360.a 1767 := by
  refine a_pos_of (p := 11) (q := 7057) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1768 : 0 < OMA.S_oeis_a069360.a 1768 := by
  refine a_pos_of (p := 3) (q := 7069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1769 : 0 < OMA.S_oeis_a069360.a 1769 := by
  refine a_pos_of (p := 7) (q := 7069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1770 : 0 < OMA.S_oeis_a069360.a 1770 := by
  refine a_pos_of (p := 11) (q := 7069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1771 : 0 < OMA.S_oeis_a069360.a 1771 := by
  refine a_pos_of (p := 5) (q := 7079) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1772 : 0 < OMA.S_oeis_a069360.a 1772 := by
  refine a_pos_of (p := 19) (q := 7069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1773 : 0 < OMA.S_oeis_a069360.a 1773 := by
  refine a_pos_of (p := 13) (q := 7079) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1774 : 0 < OMA.S_oeis_a069360.a 1774 := by
  refine a_pos_of (p := 17) (q := 7079) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1775 : 0 < OMA.S_oeis_a069360.a 1775 := by
  refine a_pos_of (p := 31) (q := 7069) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1776 : 0 < OMA.S_oeis_a069360.a 1776 := by
  refine a_pos_of (p := 47) (q := 7057) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1777 : 0 < OMA.S_oeis_a069360.a 1777 := by
  refine a_pos_of (p := 5) (q := 7103) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1778 : 0 < OMA.S_oeis_a069360.a 1778 := by
  refine a_pos_of (p := 3) (q := 7109) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1779 : 0 < OMA.S_oeis_a069360.a 1779 := by
  refine a_pos_of (p := 7) (q := 7109) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1780 : 0 < OMA.S_oeis_a069360.a 1780 := by
  refine a_pos_of (p := 11) (q := 7109) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1781 : 0 < OMA.S_oeis_a069360.a 1781 := by
  refine a_pos_of (p := 3) (q := 7121) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1782 : 0 < OMA.S_oeis_a069360.a 1782 := by
  refine a_pos_of (p := 7) (q := 7121) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1783 : 0 < OMA.S_oeis_a069360.a 1783 := by
  refine a_pos_of (p := 3) (q := 7129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1784 : 0 < OMA.S_oeis_a069360.a 1784 := by
  refine a_pos_of (p := 7) (q := 7129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1785 : 0 < OMA.S_oeis_a069360.a 1785 := by
  refine a_pos_of (p := 11) (q := 7129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1786 : 0 < OMA.S_oeis_a069360.a 1786 := by
  refine a_pos_of (p := 17) (q := 7127) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1787 : 0 < OMA.S_oeis_a069360.a 1787 := by
  refine a_pos_of (p := 19) (q := 7129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1788 : 0 < OMA.S_oeis_a069360.a 1788 := by
  refine a_pos_of (p := 23) (q := 7129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1789 : 0 < OMA.S_oeis_a069360.a 1789 := by
  refine a_pos_of (p := 5) (q := 7151) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1790 : 0 < OMA.S_oeis_a069360.a 1790 := by
  refine a_pos_of (p := 31) (q := 7129) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1791 : 0 < OMA.S_oeis_a069360.a 1791 := by
  refine a_pos_of (p := 5) (q := 7159) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1792 : 0 < OMA.S_oeis_a069360.a 1792 := by
  refine a_pos_of (p := 17) (q := 7151) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1793 : 0 < OMA.S_oeis_a069360.a 1793 := by
  refine a_pos_of (p := 13) (q := 7159) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1794 : 0 < OMA.S_oeis_a069360.a 1794 := by
  refine a_pos_of (p := 17) (q := 7159) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1795 : 0 < OMA.S_oeis_a069360.a 1795 := by
  refine a_pos_of (p := 3) (q := 7177) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1796 : 0 < OMA.S_oeis_a069360.a 1796 := by
  refine a_pos_of (p := 7) (q := 7177) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1797 : 0 < OMA.S_oeis_a069360.a 1797 := by
  refine a_pos_of (p := 11) (q := 7177) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1798 : 0 < OMA.S_oeis_a069360.a 1798 := by
  refine a_pos_of (p := 5) (q := 7187) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1799 : 0 < OMA.S_oeis_a069360.a 1799 := by
  refine a_pos_of (p := 3) (q := 7193) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1800 : 0 < OMA.S_oeis_a069360.a 1800 := by
  refine a_pos_of (p := 7) (q := 7193) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1801 : 0 < OMA.S_oeis_a069360.a 1801 := by
  refine a_pos_of (p := 11) (q := 7193) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1802 : 0 < OMA.S_oeis_a069360.a 1802 := by
  refine a_pos_of (p := 31) (q := 7177) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1803 : 0 < OMA.S_oeis_a069360.a 1803 := by
  refine a_pos_of (p := 5) (q := 7207) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1804 : 0 < OMA.S_oeis_a069360.a 1804 := by
  refine a_pos_of (p := 3) (q := 7213) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1805 : 0 < OMA.S_oeis_a069360.a 1805 := by
  refine a_pos_of (p := 7) (q := 7213) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1806 : 0 < OMA.S_oeis_a069360.a 1806 := by
  refine a_pos_of (p := 5) (q := 7219) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1807 : 0 < OMA.S_oeis_a069360.a 1807 := by
  refine a_pos_of (p := 17) (q := 7211) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1808 : 0 < OMA.S_oeis_a069360.a 1808 := by
  refine a_pos_of (p := 3) (q := 7229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1809 : 0 < OMA.S_oeis_a069360.a 1809 := by
  refine a_pos_of (p := 7) (q := 7229) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1810 : 0 < OMA.S_oeis_a069360.a 1810 := by
  refine a_pos_of (p := 3) (q := 7237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1811 : 0 < OMA.S_oeis_a069360.a 1811 := by
  refine a_pos_of (p := 7) (q := 7237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1812 : 0 < OMA.S_oeis_a069360.a 1812 := by
  refine a_pos_of (p := 5) (q := 7243) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1813 : 0 < OMA.S_oeis_a069360.a 1813 := by
  refine a_pos_of (p := 5) (q := 7247) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1814 : 0 < OMA.S_oeis_a069360.a 1814 := by
  refine a_pos_of (p := 3) (q := 7253) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1815 : 0 < OMA.S_oeis_a069360.a 1815 := by
  refine a_pos_of (p := 7) (q := 7253) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1816 : 0 < OMA.S_oeis_a069360.a 1816 := by
  refine a_pos_of (p := 11) (q := 7253) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1817 : 0 < OMA.S_oeis_a069360.a 1817 := by
  refine a_pos_of (p := 31) (q := 7237) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1818 : 0 < OMA.S_oeis_a069360.a 1818 := by
  refine a_pos_of (p := 19) (q := 7253) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1819 : 0 < OMA.S_oeis_a069360.a 1819 := by
  refine a_pos_of (p := 23) (q := 7253) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1820 : 0 < OMA.S_oeis_a069360.a 1820 := by
  refine a_pos_of (p := 37) (q := 7243) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1821 : 0 < OMA.S_oeis_a069360.a 1821 := by
  refine a_pos_of (p := 31) (q := 7253) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1822 : 0 < OMA.S_oeis_a069360.a 1822 := by
  refine a_pos_of (p := 5) (q := 7283) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1823 : 0 < OMA.S_oeis_a069360.a 1823 := by
  refine a_pos_of (p := 73) (q := 7219) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1824 : 0 < OMA.S_oeis_a069360.a 1824 := by
  refine a_pos_of (p := 13) (q := 7283) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1825 : 0 < OMA.S_oeis_a069360.a 1825 := by
  refine a_pos_of (p := 3) (q := 7297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1826 : 0 < OMA.S_oeis_a069360.a 1826 := by
  refine a_pos_of (p := 7) (q := 7297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1827 : 0 < OMA.S_oeis_a069360.a 1827 := by
  refine a_pos_of (p := 11) (q := 7297) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1828 : 0 < OMA.S_oeis_a069360.a 1828 := by
  refine a_pos_of (p := 3) (q := 7309) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1829 : 0 < OMA.S_oeis_a069360.a 1829 := by
  refine a_pos_of (p := 7) (q := 7309) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1830 : 0 < OMA.S_oeis_a069360.a 1830 := by
  refine a_pos_of (p := 11) (q := 7309) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1831 : 0 < OMA.S_oeis_a069360.a 1831 := by
  refine a_pos_of (p := 3) (q := 7321) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1832 : 0 < OMA.S_oeis_a069360.a 1832 := by
  refine a_pos_of (p := 7) (q := 7321) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1833 : 0 < OMA.S_oeis_a069360.a 1833 := by
  refine a_pos_of (p := 11) (q := 7321) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1834 : 0 < OMA.S_oeis_a069360.a 1834 := by
  refine a_pos_of (p := 3) (q := 7333) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1835 : 0 < OMA.S_oeis_a069360.a 1835 := by
  refine a_pos_of (p := 7) (q := 7333) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1836 : 0 < OMA.S_oeis_a069360.a 1836 := by
  refine a_pos_of (p := 11) (q := 7333) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1837 : 0 < OMA.S_oeis_a069360.a 1837 := by
  refine a_pos_of (p := 17) (q := 7331) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1838 : 0 < OMA.S_oeis_a069360.a 1838 := by
  refine a_pos_of (p := 3) (q := 7349) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1839 : 0 < OMA.S_oeis_a069360.a 1839 := by
  refine a_pos_of (p := 5) (q := 7351) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1840 : 0 < OMA.S_oeis_a069360.a 1840 := by
  refine a_pos_of (p := 11) (q := 7349) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1841 : 0 < OMA.S_oeis_a069360.a 1841 := by
  refine a_pos_of (p := 13) (q := 7351) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1842 : 0 < OMA.S_oeis_a069360.a 1842 := by
  refine a_pos_of (p := 17) (q := 7351) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1843 : 0 < OMA.S_oeis_a069360.a 1843 := by
  refine a_pos_of (p := 3) (q := 7369) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1844 : 0 < OMA.S_oeis_a069360.a 1844 := by
  refine a_pos_of (p := 7) (q := 7369) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1845 : 0 < OMA.S_oeis_a069360.a 1845 := by
  refine a_pos_of (p := 11) (q := 7369) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1846 : 0 < OMA.S_oeis_a069360.a 1846 := by
  refine a_pos_of (p := 53) (q := 7331) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1847 : 0 < OMA.S_oeis_a069360.a 1847 := by
  refine a_pos_of (p := 19) (q := 7369) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1848 : 0 < OMA.S_oeis_a069360.a 1848 := by
  refine a_pos_of (p := 23) (q := 7369) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1849 : 0 < OMA.S_oeis_a069360.a 1849 := by
  refine a_pos_of (p := 3) (q := 7393) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1850 : 0 < OMA.S_oeis_a069360.a 1850 := by
  refine a_pos_of (p := 7) (q := 7393) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1851 : 0 < OMA.S_oeis_a069360.a 1851 := by
  refine a_pos_of (p := 11) (q := 7393) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1852 : 0 < OMA.S_oeis_a069360.a 1852 := by
  refine a_pos_of (p := 59) (q := 7349) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1853 : 0 < OMA.S_oeis_a069360.a 1853 := by
  refine a_pos_of (p := 19) (q := 7393) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1854 : 0 < OMA.S_oeis_a069360.a 1854 := by
  refine a_pos_of (p := 5) (q := 7411) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1855 : 0 < OMA.S_oeis_a069360.a 1855 := by
  refine a_pos_of (p := 3) (q := 7417) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1856 : 0 < OMA.S_oeis_a069360.a 1856 := by
  refine a_pos_of (p := 7) (q := 7417) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1857 : 0 < OMA.S_oeis_a069360.a 1857 := by
  refine a_pos_of (p := 11) (q := 7417) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1858 : 0 < OMA.S_oeis_a069360.a 1858 := by
  refine a_pos_of (p := 83) (q := 7349) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1859 : 0 < OMA.S_oeis_a069360.a 1859 := by
  refine a_pos_of (p := 3) (q := 7433) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1860 : 0 < OMA.S_oeis_a069360.a 1860 := by
  refine a_pos_of (p := 7) (q := 7433) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1861 : 0 < OMA.S_oeis_a069360.a 1861 := by
  refine a_pos_of (p := 11) (q := 7433) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1862 : 0 < OMA.S_oeis_a069360.a 1862 := by
  refine a_pos_of (p := 31) (q := 7417) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1863 : 0 < OMA.S_oeis_a069360.a 1863 := by
  refine a_pos_of (p := 19) (q := 7433) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1864 : 0 < OMA.S_oeis_a069360.a 1864 := by
  refine a_pos_of (p := 5) (q := 7451) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1865 : 0 < OMA.S_oeis_a069360.a 1865 := by
  refine a_pos_of (p := 3) (q := 7457) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1866 : 0 < OMA.S_oeis_a069360.a 1866 := by
  refine a_pos_of (p := 5) (q := 7459) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1867 : 0 < OMA.S_oeis_a069360.a 1867 := by
  refine a_pos_of (p := 11) (q := 7457) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1868 : 0 < OMA.S_oeis_a069360.a 1868 := by
  refine a_pos_of (p := 13) (q := 7459) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1869 : 0 < OMA.S_oeis_a069360.a 1869 := by
  refine a_pos_of (p := 17) (q := 7459) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1870 : 0 < OMA.S_oeis_a069360.a 1870 := by
  refine a_pos_of (p := 3) (q := 7477) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1871 : 0 < OMA.S_oeis_a069360.a 1871 := by
  refine a_pos_of (p := 3) (q := 7481) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1872 : 0 < OMA.S_oeis_a069360.a 1872 := by
  refine a_pos_of (p := 7) (q := 7481) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1873 : 0 < OMA.S_oeis_a069360.a 1873 := by
  refine a_pos_of (p := 3) (q := 7489) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1874 : 0 < OMA.S_oeis_a069360.a 1874 := by
  refine a_pos_of (p := 7) (q := 7489) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1875 : 0 < OMA.S_oeis_a069360.a 1875 := by
  refine a_pos_of (p := 11) (q := 7489) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1876 : 0 < OMA.S_oeis_a069360.a 1876 := by
  refine a_pos_of (p := 5) (q := 7499) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1877 : 0 < OMA.S_oeis_a069360.a 1877 := by
  refine a_pos_of (p := 19) (q := 7489) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1878 : 0 < OMA.S_oeis_a069360.a 1878 := by
  refine a_pos_of (p := 5) (q := 7507) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1879 : 0 < OMA.S_oeis_a069360.a 1879 := by
  refine a_pos_of (p := 17) (q := 7499) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1880 : 0 < OMA.S_oeis_a069360.a 1880 := by
  refine a_pos_of (p := 3) (q := 7517) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1881 : 0 < OMA.S_oeis_a069360.a 1881 := by
  refine a_pos_of (p := 7) (q := 7517) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1882 : 0 < OMA.S_oeis_a069360.a 1882 := by
  refine a_pos_of (p := 5) (q := 7523) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1883 : 0 < OMA.S_oeis_a069360.a 1883 := by
  refine a_pos_of (p := 3) (q := 7529) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1884 : 0 < OMA.S_oeis_a069360.a 1884 := by
  refine a_pos_of (p := 7) (q := 7529) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1885 : 0 < OMA.S_oeis_a069360.a 1885 := by
  refine a_pos_of (p := 3) (q := 7537) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1886 : 0 < OMA.S_oeis_a069360.a 1886 := by
  refine a_pos_of (p := 3) (q := 7541) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1887 : 0 < OMA.S_oeis_a069360.a 1887 := by
  refine a_pos_of (p := 7) (q := 7541) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1888 : 0 < OMA.S_oeis_a069360.a 1888 := by
  refine a_pos_of (p := 3) (q := 7549) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1889 : 0 < OMA.S_oeis_a069360.a 1889 := by
  refine a_pos_of (p := 7) (q := 7549) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1890 : 0 < OMA.S_oeis_a069360.a 1890 := by
  refine a_pos_of (p := 11) (q := 7549) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1891 : 0 < OMA.S_oeis_a069360.a 1891 := by
  refine a_pos_of (p := 3) (q := 7561) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1892 : 0 < OMA.S_oeis_a069360.a 1892 := by
  refine a_pos_of (p := 7) (q := 7561) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1893 : 0 < OMA.S_oeis_a069360.a 1893 := by
  refine a_pos_of (p := 11) (q := 7561) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1894 : 0 < OMA.S_oeis_a069360.a 1894 := by
  refine a_pos_of (p := 3) (q := 7573) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1895 : 0 < OMA.S_oeis_a069360.a 1895 := by
  refine a_pos_of (p := 3) (q := 7577) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1896 : 0 < OMA.S_oeis_a069360.a 1896 := by
  refine a_pos_of (p := 7) (q := 7577) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1897 : 0 < OMA.S_oeis_a069360.a 1897 := by
  refine a_pos_of (p := 5) (q := 7583) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1898 : 0 < OMA.S_oeis_a069360.a 1898 := by
  refine a_pos_of (p := 3) (q := 7589) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1899 : 0 < OMA.S_oeis_a069360.a 1899 := by
  refine a_pos_of (p := 5) (q := 7591) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1900 : 0 < OMA.S_oeis_a069360.a 1900 := by
  refine a_pos_of (p := 11) (q := 7589) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1901 : 0 < OMA.S_oeis_a069360.a 1901 := by
  refine a_pos_of (p := 13) (q := 7591) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1902 : 0 < OMA.S_oeis_a069360.a 1902 := by
  refine a_pos_of (p := 5) (q := 7603) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1903 : 0 < OMA.S_oeis_a069360.a 1903 := by
  refine a_pos_of (p := 5) (q := 7607) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1904 : 0 < OMA.S_oeis_a069360.a 1904 := by
  refine a_pos_of (p := 13) (q := 7603) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1905 : 0 < OMA.S_oeis_a069360.a 1905 := by
  refine a_pos_of (p := 13) (q := 7607) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1906 : 0 < OMA.S_oeis_a069360.a 1906 := by
  refine a_pos_of (p := 3) (q := 7621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1907 : 0 < OMA.S_oeis_a069360.a 1907 := by
  refine a_pos_of (p := 7) (q := 7621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1908 : 0 < OMA.S_oeis_a069360.a 1908 := by
  refine a_pos_of (p := 11) (q := 7621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1909 : 0 < OMA.S_oeis_a069360.a 1909 := by
  refine a_pos_of (p := 29) (q := 7607) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1910 : 0 < OMA.S_oeis_a069360.a 1910 := by
  refine a_pos_of (p := 19) (q := 7621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1911 : 0 < OMA.S_oeis_a069360.a 1911 := by
  refine a_pos_of (p := 5) (q := 7639) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1912 : 0 < OMA.S_oeis_a069360.a 1912 := by
  refine a_pos_of (p := 5) (q := 7643) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1913 : 0 < OMA.S_oeis_a069360.a 1913 := by
  refine a_pos_of (p := 3) (q := 7649) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1914 : 0 < OMA.S_oeis_a069360.a 1914 := by
  refine a_pos_of (p := 7) (q := 7649) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1915 : 0 < OMA.S_oeis_a069360.a 1915 := by
  refine a_pos_of (p := 11) (q := 7649) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1916 : 0 < OMA.S_oeis_a069360.a 1916 := by
  refine a_pos_of (p := 43) (q := 7621) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1917 : 0 < OMA.S_oeis_a069360.a 1917 := by
  refine a_pos_of (p := 19) (q := 7649) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1918 : 0 < OMA.S_oeis_a069360.a 1918 := by
  refine a_pos_of (p := 3) (q := 7669) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1919 : 0 < OMA.S_oeis_a069360.a 1919 := by
  refine a_pos_of (p := 3) (q := 7673) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1920 : 0 < OMA.S_oeis_a069360.a 1920 := by
  refine a_pos_of (p := 7) (q := 7673) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1921 : 0 < OMA.S_oeis_a069360.a 1921 := by
  refine a_pos_of (p := 3) (q := 7681) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1922 : 0 < OMA.S_oeis_a069360.a 1922 := by
  refine a_pos_of (p := 7) (q := 7681) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1923 : 0 < OMA.S_oeis_a069360.a 1923 := by
  refine a_pos_of (p := 5) (q := 7687) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1924 : 0 < OMA.S_oeis_a069360.a 1924 := by
  refine a_pos_of (p := 5) (q := 7691) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1925 : 0 < OMA.S_oeis_a069360.a 1925 := by
  refine a_pos_of (p := 13) (q := 7687) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1926 : 0 < OMA.S_oeis_a069360.a 1926 := by
  refine a_pos_of (p := 5) (q := 7699) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1927 : 0 < OMA.S_oeis_a069360.a 1927 := by
  refine a_pos_of (p := 5) (q := 7703) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1928 : 0 < OMA.S_oeis_a069360.a 1928 := by
  refine a_pos_of (p := 13) (q := 7699) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1929 : 0 < OMA.S_oeis_a069360.a 1929 := by
  refine a_pos_of (p := 13) (q := 7703) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1930 : 0 < OMA.S_oeis_a069360.a 1930 := by
  refine a_pos_of (p := 3) (q := 7717) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1931 : 0 < OMA.S_oeis_a069360.a 1931 := by
  refine a_pos_of (p := 7) (q := 7717) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1932 : 0 < OMA.S_oeis_a069360.a 1932 := by
  refine a_pos_of (p := 5) (q := 7723) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1933 : 0 < OMA.S_oeis_a069360.a 1933 := by
  refine a_pos_of (p := 5) (q := 7727) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1934 : 0 < OMA.S_oeis_a069360.a 1934 := by
  refine a_pos_of (p := 13) (q := 7723) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1935 : 0 < OMA.S_oeis_a069360.a 1935 := by
  refine a_pos_of (p := 13) (q := 7727) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1936 : 0 < OMA.S_oeis_a069360.a 1936 := by
  refine a_pos_of (p := 3) (q := 7741) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1937 : 0 < OMA.S_oeis_a069360.a 1937 := by
  refine a_pos_of (p := 7) (q := 7741) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1938 : 0 < OMA.S_oeis_a069360.a 1938 := by
  refine a_pos_of (p := 11) (q := 7741) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1939 : 0 < OMA.S_oeis_a069360.a 1939 := by
  refine a_pos_of (p := 3) (q := 7753) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1940 : 0 < OMA.S_oeis_a069360.a 1940 := by
  refine a_pos_of (p := 3) (q := 7757) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1941 : 0 < OMA.S_oeis_a069360.a 1941 := by
  refine a_pos_of (p := 5) (q := 7759) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1942 : 0 < OMA.S_oeis_a069360.a 1942 := by
  refine a_pos_of (p := 11) (q := 7757) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1943 : 0 < OMA.S_oeis_a069360.a 1943 := by
  refine a_pos_of (p := 13) (q := 7759) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1944 : 0 < OMA.S_oeis_a069360.a 1944 := by
  refine a_pos_of (p := 17) (q := 7759) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1945 : 0 < OMA.S_oeis_a069360.a 1945 := by
  refine a_pos_of (p := 23) (q := 7757) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1946 : 0 < OMA.S_oeis_a069360.a 1946 := by
  refine a_pos_of (p := 31) (q := 7753) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1947 : 0 < OMA.S_oeis_a069360.a 1947 := by
  refine a_pos_of (p := 29) (q := 7759) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1948 : 0 < OMA.S_oeis_a069360.a 1948 := by
  refine a_pos_of (p := 3) (q := 7789) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1949 : 0 < OMA.S_oeis_a069360.a 1949 := by
  refine a_pos_of (p := 3) (q := 7793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1950 : 0 < OMA.S_oeis_a069360.a 1950 := by
  refine a_pos_of (p := 7) (q := 7793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1951 : 0 < OMA.S_oeis_a069360.a 1951 := by
  refine a_pos_of (p := 11) (q := 7793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1952 : 0 < OMA.S_oeis_a069360.a 1952 := by
  refine a_pos_of (p := 19) (q := 7789) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1953 : 0 < OMA.S_oeis_a069360.a 1953 := by
  refine a_pos_of (p := 19) (q := 7793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1954 : 0 < OMA.S_oeis_a069360.a 1954 := by
  refine a_pos_of (p := 23) (q := 7793) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1955 : 0 < OMA.S_oeis_a069360.a 1955 := by
  refine a_pos_of (p := 3) (q := 7817) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1956 : 0 < OMA.S_oeis_a069360.a 1956 := by
  refine a_pos_of (p := 7) (q := 7817) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1957 : 0 < OMA.S_oeis_a069360.a 1957 := by
  refine a_pos_of (p := 5) (q := 7823) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1958 : 0 < OMA.S_oeis_a069360.a 1958 := by
  refine a_pos_of (p := 3) (q := 7829) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1959 : 0 < OMA.S_oeis_a069360.a 1959 := by
  refine a_pos_of (p := 7) (q := 7829) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1960 : 0 < OMA.S_oeis_a069360.a 1960 := by
  refine a_pos_of (p := 11) (q := 7829) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1961 : 0 < OMA.S_oeis_a069360.a 1961 := by
  refine a_pos_of (p := 3) (q := 7841) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1962 : 0 < OMA.S_oeis_a069360.a 1962 := by
  refine a_pos_of (p := 7) (q := 7841) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1963 : 0 < OMA.S_oeis_a069360.a 1963 := by
  refine a_pos_of (p := 11) (q := 7841) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1964 : 0 < OMA.S_oeis_a069360.a 1964 := by
  refine a_pos_of (p := 3) (q := 7853) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1965 : 0 < OMA.S_oeis_a069360.a 1965 := by
  refine a_pos_of (p := 7) (q := 7853) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1966 : 0 < OMA.S_oeis_a069360.a 1966 := by
  refine a_pos_of (p := 11) (q := 7853) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1967 : 0 < OMA.S_oeis_a069360.a 1967 := by
  refine a_pos_of (p := 79) (q := 7789) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1968 : 0 < OMA.S_oeis_a069360.a 1968 := by
  refine a_pos_of (p := 5) (q := 7867) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1969 : 0 < OMA.S_oeis_a069360.a 1969 := by
  refine a_pos_of (p := 3) (q := 7873) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1970 : 0 < OMA.S_oeis_a069360.a 1970 := by
  refine a_pos_of (p := 3) (q := 7877) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1971 : 0 < OMA.S_oeis_a069360.a 1971 := by
  refine a_pos_of (p := 5) (q := 7879) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1972 : 0 < OMA.S_oeis_a069360.a 1972 := by
  refine a_pos_of (p := 5) (q := 7883) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1973 : 0 < OMA.S_oeis_a069360.a 1973 := by
  refine a_pos_of (p := 13) (q := 7879) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1974 : 0 < OMA.S_oeis_a069360.a 1974 := by
  refine a_pos_of (p := 13) (q := 7883) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1975 : 0 < OMA.S_oeis_a069360.a 1975 := by
  refine a_pos_of (p := 17) (q := 7883) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1976 : 0 < OMA.S_oeis_a069360.a 1976 := by
  refine a_pos_of (p := 3) (q := 7901) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1977 : 0 < OMA.S_oeis_a069360.a 1977 := by
  refine a_pos_of (p := 7) (q := 7901) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1978 : 0 < OMA.S_oeis_a069360.a 1978 := by
  refine a_pos_of (p := 5) (q := 7907) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1979 : 0 < OMA.S_oeis_a069360.a 1979 := by
  refine a_pos_of (p := 37) (q := 7879) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1980 : 0 < OMA.S_oeis_a069360.a 1980 := by
  refine a_pos_of (p := 13) (q := 7907) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1981 : 0 < OMA.S_oeis_a069360.a 1981 := by
  refine a_pos_of (p := 5) (q := 7919) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1982 : 0 < OMA.S_oeis_a069360.a 1982 := by
  refine a_pos_of (p := 61) (q := 7867) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1983 : 0 < OMA.S_oeis_a069360.a 1983 := by
  refine a_pos_of (p := 5) (q := 7927) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1984 : 0 < OMA.S_oeis_a069360.a 1984 := by
  refine a_pos_of (p := 3) (q := 7933) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1985 : 0 < OMA.S_oeis_a069360.a 1985 := by
  refine a_pos_of (p := 3) (q := 7937) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1986 : 0 < OMA.S_oeis_a069360.a 1986 := by
  refine a_pos_of (p := 7) (q := 7937) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1987 : 0 < OMA.S_oeis_a069360.a 1987 := by
  refine a_pos_of (p := 11) (q := 7937) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1988 : 0 < OMA.S_oeis_a069360.a 1988 := by
  refine a_pos_of (p := 3) (q := 7949) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1989 : 0 < OMA.S_oeis_a069360.a 1989 := by
  refine a_pos_of (p := 5) (q := 7951) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1990 : 0 < OMA.S_oeis_a069360.a 1990 := by
  refine a_pos_of (p := 11) (q := 7949) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1991 : 0 < OMA.S_oeis_a069360.a 1991 := by
  refine a_pos_of (p := 13) (q := 7951) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1992 : 0 < OMA.S_oeis_a069360.a 1992 := by
  refine a_pos_of (p := 5) (q := 7963) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1993 : 0 < OMA.S_oeis_a069360.a 1993 := by
  refine a_pos_of (p := 23) (q := 7949) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1994 : 0 < OMA.S_oeis_a069360.a 1994 := by
  refine a_pos_of (p := 13) (q := 7963) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1995 : 0 < OMA.S_oeis_a069360.a 1995 := by
  refine a_pos_of (p := 17) (q := 7963) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1996 : 0 < OMA.S_oeis_a069360.a 1996 := by
  refine a_pos_of (p := 47) (q := 7937) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1997 : 0 < OMA.S_oeis_a069360.a 1997 := by
  refine a_pos_of (p := 37) (q := 7951) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1998 : 0 < OMA.S_oeis_a069360.a 1998 := by
  refine a_pos_of (p := 29) (q := 7963) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_1999 : 0 < OMA.S_oeis_a069360.a 1999 := by
  refine a_pos_of (p := 3) (q := 7993) ?_ ?_ ?_ ?_ <;> norm_num

lemma a_pos_2000 : 0 < OMA.S_oeis_a069360.a 2000 := by
  refine a_pos_of (p := 7) (q := 7993) ?_ ?_ ?_ ?_ <;> norm_num

/-- The verified range `1 <= n <= 2000`. -/
lemma a_pos_le : ∀ n : ℕ, 1 ≤ n → n ≤ 2000 → 0 < OMA.S_oeis_a069360.a n := by
  intro n h1 h2
  interval_cases n
  · exact a_pos_1
  · exact a_pos_2
  · exact a_pos_3
  · exact a_pos_4
  · exact a_pos_5
  · exact a_pos_6
  · exact a_pos_7
  · exact a_pos_8
  · exact a_pos_9
  · exact a_pos_10
  · exact a_pos_11
  · exact a_pos_12
  · exact a_pos_13
  · exact a_pos_14
  · exact a_pos_15
  · exact a_pos_16
  · exact a_pos_17
  · exact a_pos_18
  · exact a_pos_19
  · exact a_pos_20
  · exact a_pos_21
  · exact a_pos_22
  · exact a_pos_23
  · exact a_pos_24
  · exact a_pos_25
  · exact a_pos_26
  · exact a_pos_27
  · exact a_pos_28
  · exact a_pos_29
  · exact a_pos_30
  · exact a_pos_31
  · exact a_pos_32
  · exact a_pos_33
  · exact a_pos_34
  · exact a_pos_35
  · exact a_pos_36
  · exact a_pos_37
  · exact a_pos_38
  · exact a_pos_39
  · exact a_pos_40
  · exact a_pos_41
  · exact a_pos_42
  · exact a_pos_43
  · exact a_pos_44
  · exact a_pos_45
  · exact a_pos_46
  · exact a_pos_47
  · exact a_pos_48
  · exact a_pos_49
  · exact a_pos_50
  · exact a_pos_51
  · exact a_pos_52
  · exact a_pos_53
  · exact a_pos_54
  · exact a_pos_55
  · exact a_pos_56
  · exact a_pos_57
  · exact a_pos_58
  · exact a_pos_59
  · exact a_pos_60
  · exact a_pos_61
  · exact a_pos_62
  · exact a_pos_63
  · exact a_pos_64
  · exact a_pos_65
  · exact a_pos_66
  · exact a_pos_67
  · exact a_pos_68
  · exact a_pos_69
  · exact a_pos_70
  · exact a_pos_71
  · exact a_pos_72
  · exact a_pos_73
  · exact a_pos_74
  · exact a_pos_75
  · exact a_pos_76
  · exact a_pos_77
  · exact a_pos_78
  · exact a_pos_79
  · exact a_pos_80
  · exact a_pos_81
  · exact a_pos_82
  · exact a_pos_83
  · exact a_pos_84
  · exact a_pos_85
  · exact a_pos_86
  · exact a_pos_87
  · exact a_pos_88
  · exact a_pos_89
  · exact a_pos_90
  · exact a_pos_91
  · exact a_pos_92
  · exact a_pos_93
  · exact a_pos_94
  · exact a_pos_95
  · exact a_pos_96
  · exact a_pos_97
  · exact a_pos_98
  · exact a_pos_99
  · exact a_pos_100
  · exact a_pos_101
  · exact a_pos_102
  · exact a_pos_103
  · exact a_pos_104
  · exact a_pos_105
  · exact a_pos_106
  · exact a_pos_107
  · exact a_pos_108
  · exact a_pos_109
  · exact a_pos_110
  · exact a_pos_111
  · exact a_pos_112
  · exact a_pos_113
  · exact a_pos_114
  · exact a_pos_115
  · exact a_pos_116
  · exact a_pos_117
  · exact a_pos_118
  · exact a_pos_119
  · exact a_pos_120
  · exact a_pos_121
  · exact a_pos_122
  · exact a_pos_123
  · exact a_pos_124
  · exact a_pos_125
  · exact a_pos_126
  · exact a_pos_127
  · exact a_pos_128
  · exact a_pos_129
  · exact a_pos_130
  · exact a_pos_131
  · exact a_pos_132
  · exact a_pos_133
  · exact a_pos_134
  · exact a_pos_135
  · exact a_pos_136
  · exact a_pos_137
  · exact a_pos_138
  · exact a_pos_139
  · exact a_pos_140
  · exact a_pos_141
  · exact a_pos_142
  · exact a_pos_143
  · exact a_pos_144
  · exact a_pos_145
  · exact a_pos_146
  · exact a_pos_147
  · exact a_pos_148
  · exact a_pos_149
  · exact a_pos_150
  · exact a_pos_151
  · exact a_pos_152
  · exact a_pos_153
  · exact a_pos_154
  · exact a_pos_155
  · exact a_pos_156
  · exact a_pos_157
  · exact a_pos_158
  · exact a_pos_159
  · exact a_pos_160
  · exact a_pos_161
  · exact a_pos_162
  · exact a_pos_163
  · exact a_pos_164
  · exact a_pos_165
  · exact a_pos_166
  · exact a_pos_167
  · exact a_pos_168
  · exact a_pos_169
  · exact a_pos_170
  · exact a_pos_171
  · exact a_pos_172
  · exact a_pos_173
  · exact a_pos_174
  · exact a_pos_175
  · exact a_pos_176
  · exact a_pos_177
  · exact a_pos_178
  · exact a_pos_179
  · exact a_pos_180
  · exact a_pos_181
  · exact a_pos_182
  · exact a_pos_183
  · exact a_pos_184
  · exact a_pos_185
  · exact a_pos_186
  · exact a_pos_187
  · exact a_pos_188
  · exact a_pos_189
  · exact a_pos_190
  · exact a_pos_191
  · exact a_pos_192
  · exact a_pos_193
  · exact a_pos_194
  · exact a_pos_195
  · exact a_pos_196
  · exact a_pos_197
  · exact a_pos_198
  · exact a_pos_199
  · exact a_pos_200
  · exact a_pos_201
  · exact a_pos_202
  · exact a_pos_203
  · exact a_pos_204
  · exact a_pos_205
  · exact a_pos_206
  · exact a_pos_207
  · exact a_pos_208
  · exact a_pos_209
  · exact a_pos_210
  · exact a_pos_211
  · exact a_pos_212
  · exact a_pos_213
  · exact a_pos_214
  · exact a_pos_215
  · exact a_pos_216
  · exact a_pos_217
  · exact a_pos_218
  · exact a_pos_219
  · exact a_pos_220
  · exact a_pos_221
  · exact a_pos_222
  · exact a_pos_223
  · exact a_pos_224
  · exact a_pos_225
  · exact a_pos_226
  · exact a_pos_227
  · exact a_pos_228
  · exact a_pos_229
  · exact a_pos_230
  · exact a_pos_231
  · exact a_pos_232
  · exact a_pos_233
  · exact a_pos_234
  · exact a_pos_235
  · exact a_pos_236
  · exact a_pos_237
  · exact a_pos_238
  · exact a_pos_239
  · exact a_pos_240
  · exact a_pos_241
  · exact a_pos_242
  · exact a_pos_243
  · exact a_pos_244
  · exact a_pos_245
  · exact a_pos_246
  · exact a_pos_247
  · exact a_pos_248
  · exact a_pos_249
  · exact a_pos_250
  · exact a_pos_251
  · exact a_pos_252
  · exact a_pos_253
  · exact a_pos_254
  · exact a_pos_255
  · exact a_pos_256
  · exact a_pos_257
  · exact a_pos_258
  · exact a_pos_259
  · exact a_pos_260
  · exact a_pos_261
  · exact a_pos_262
  · exact a_pos_263
  · exact a_pos_264
  · exact a_pos_265
  · exact a_pos_266
  · exact a_pos_267
  · exact a_pos_268
  · exact a_pos_269
  · exact a_pos_270
  · exact a_pos_271
  · exact a_pos_272
  · exact a_pos_273
  · exact a_pos_274
  · exact a_pos_275
  · exact a_pos_276
  · exact a_pos_277
  · exact a_pos_278
  · exact a_pos_279
  · exact a_pos_280
  · exact a_pos_281
  · exact a_pos_282
  · exact a_pos_283
  · exact a_pos_284
  · exact a_pos_285
  · exact a_pos_286
  · exact a_pos_287
  · exact a_pos_288
  · exact a_pos_289
  · exact a_pos_290
  · exact a_pos_291
  · exact a_pos_292
  · exact a_pos_293
  · exact a_pos_294
  · exact a_pos_295
  · exact a_pos_296
  · exact a_pos_297
  · exact a_pos_298
  · exact a_pos_299
  · exact a_pos_300
  · exact a_pos_301
  · exact a_pos_302
  · exact a_pos_303
  · exact a_pos_304
  · exact a_pos_305
  · exact a_pos_306
  · exact a_pos_307
  · exact a_pos_308
  · exact a_pos_309
  · exact a_pos_310
  · exact a_pos_311
  · exact a_pos_312
  · exact a_pos_313
  · exact a_pos_314
  · exact a_pos_315
  · exact a_pos_316
  · exact a_pos_317
  · exact a_pos_318
  · exact a_pos_319
  · exact a_pos_320
  · exact a_pos_321
  · exact a_pos_322
  · exact a_pos_323
  · exact a_pos_324
  · exact a_pos_325
  · exact a_pos_326
  · exact a_pos_327
  · exact a_pos_328
  · exact a_pos_329
  · exact a_pos_330
  · exact a_pos_331
  · exact a_pos_332
  · exact a_pos_333
  · exact a_pos_334
  · exact a_pos_335
  · exact a_pos_336
  · exact a_pos_337
  · exact a_pos_338
  · exact a_pos_339
  · exact a_pos_340
  · exact a_pos_341
  · exact a_pos_342
  · exact a_pos_343
  · exact a_pos_344
  · exact a_pos_345
  · exact a_pos_346
  · exact a_pos_347
  · exact a_pos_348
  · exact a_pos_349
  · exact a_pos_350
  · exact a_pos_351
  · exact a_pos_352
  · exact a_pos_353
  · exact a_pos_354
  · exact a_pos_355
  · exact a_pos_356
  · exact a_pos_357
  · exact a_pos_358
  · exact a_pos_359
  · exact a_pos_360
  · exact a_pos_361
  · exact a_pos_362
  · exact a_pos_363
  · exact a_pos_364
  · exact a_pos_365
  · exact a_pos_366
  · exact a_pos_367
  · exact a_pos_368
  · exact a_pos_369
  · exact a_pos_370
  · exact a_pos_371
  · exact a_pos_372
  · exact a_pos_373
  · exact a_pos_374
  · exact a_pos_375
  · exact a_pos_376
  · exact a_pos_377
  · exact a_pos_378
  · exact a_pos_379
  · exact a_pos_380
  · exact a_pos_381
  · exact a_pos_382
  · exact a_pos_383
  · exact a_pos_384
  · exact a_pos_385
  · exact a_pos_386
  · exact a_pos_387
  · exact a_pos_388
  · exact a_pos_389
  · exact a_pos_390
  · exact a_pos_391
  · exact a_pos_392
  · exact a_pos_393
  · exact a_pos_394
  · exact a_pos_395
  · exact a_pos_396
  · exact a_pos_397
  · exact a_pos_398
  · exact a_pos_399
  · exact a_pos_400
  · exact a_pos_401
  · exact a_pos_402
  · exact a_pos_403
  · exact a_pos_404
  · exact a_pos_405
  · exact a_pos_406
  · exact a_pos_407
  · exact a_pos_408
  · exact a_pos_409
  · exact a_pos_410
  · exact a_pos_411
  · exact a_pos_412
  · exact a_pos_413
  · exact a_pos_414
  · exact a_pos_415
  · exact a_pos_416
  · exact a_pos_417
  · exact a_pos_418
  · exact a_pos_419
  · exact a_pos_420
  · exact a_pos_421
  · exact a_pos_422
  · exact a_pos_423
  · exact a_pos_424
  · exact a_pos_425
  · exact a_pos_426
  · exact a_pos_427
  · exact a_pos_428
  · exact a_pos_429
  · exact a_pos_430
  · exact a_pos_431
  · exact a_pos_432
  · exact a_pos_433
  · exact a_pos_434
  · exact a_pos_435
  · exact a_pos_436
  · exact a_pos_437
  · exact a_pos_438
  · exact a_pos_439
  · exact a_pos_440
  · exact a_pos_441
  · exact a_pos_442
  · exact a_pos_443
  · exact a_pos_444
  · exact a_pos_445
  · exact a_pos_446
  · exact a_pos_447
  · exact a_pos_448
  · exact a_pos_449
  · exact a_pos_450
  · exact a_pos_451
  · exact a_pos_452
  · exact a_pos_453
  · exact a_pos_454
  · exact a_pos_455
  · exact a_pos_456
  · exact a_pos_457
  · exact a_pos_458
  · exact a_pos_459
  · exact a_pos_460
  · exact a_pos_461
  · exact a_pos_462
  · exact a_pos_463
  · exact a_pos_464
  · exact a_pos_465
  · exact a_pos_466
  · exact a_pos_467
  · exact a_pos_468
  · exact a_pos_469
  · exact a_pos_470
  · exact a_pos_471
  · exact a_pos_472
  · exact a_pos_473
  · exact a_pos_474
  · exact a_pos_475
  · exact a_pos_476
  · exact a_pos_477
  · exact a_pos_478
  · exact a_pos_479
  · exact a_pos_480
  · exact a_pos_481
  · exact a_pos_482
  · exact a_pos_483
  · exact a_pos_484
  · exact a_pos_485
  · exact a_pos_486
  · exact a_pos_487
  · exact a_pos_488
  · exact a_pos_489
  · exact a_pos_490
  · exact a_pos_491
  · exact a_pos_492
  · exact a_pos_493
  · exact a_pos_494
  · exact a_pos_495
  · exact a_pos_496
  · exact a_pos_497
  · exact a_pos_498
  · exact a_pos_499
  · exact a_pos_500
  · exact a_pos_501
  · exact a_pos_502
  · exact a_pos_503
  · exact a_pos_504
  · exact a_pos_505
  · exact a_pos_506
  · exact a_pos_507
  · exact a_pos_508
  · exact a_pos_509
  · exact a_pos_510
  · exact a_pos_511
  · exact a_pos_512
  · exact a_pos_513
  · exact a_pos_514
  · exact a_pos_515
  · exact a_pos_516
  · exact a_pos_517
  · exact a_pos_518
  · exact a_pos_519
  · exact a_pos_520
  · exact a_pos_521
  · exact a_pos_522
  · exact a_pos_523
  · exact a_pos_524
  · exact a_pos_525
  · exact a_pos_526
  · exact a_pos_527
  · exact a_pos_528
  · exact a_pos_529
  · exact a_pos_530
  · exact a_pos_531
  · exact a_pos_532
  · exact a_pos_533
  · exact a_pos_534
  · exact a_pos_535
  · exact a_pos_536
  · exact a_pos_537
  · exact a_pos_538
  · exact a_pos_539
  · exact a_pos_540
  · exact a_pos_541
  · exact a_pos_542
  · exact a_pos_543
  · exact a_pos_544
  · exact a_pos_545
  · exact a_pos_546
  · exact a_pos_547
  · exact a_pos_548
  · exact a_pos_549
  · exact a_pos_550
  · exact a_pos_551
  · exact a_pos_552
  · exact a_pos_553
  · exact a_pos_554
  · exact a_pos_555
  · exact a_pos_556
  · exact a_pos_557
  · exact a_pos_558
  · exact a_pos_559
  · exact a_pos_560
  · exact a_pos_561
  · exact a_pos_562
  · exact a_pos_563
  · exact a_pos_564
  · exact a_pos_565
  · exact a_pos_566
  · exact a_pos_567
  · exact a_pos_568
  · exact a_pos_569
  · exact a_pos_570
  · exact a_pos_571
  · exact a_pos_572
  · exact a_pos_573
  · exact a_pos_574
  · exact a_pos_575
  · exact a_pos_576
  · exact a_pos_577
  · exact a_pos_578
  · exact a_pos_579
  · exact a_pos_580
  · exact a_pos_581
  · exact a_pos_582
  · exact a_pos_583
  · exact a_pos_584
  · exact a_pos_585
  · exact a_pos_586
  · exact a_pos_587
  · exact a_pos_588
  · exact a_pos_589
  · exact a_pos_590
  · exact a_pos_591
  · exact a_pos_592
  · exact a_pos_593
  · exact a_pos_594
  · exact a_pos_595
  · exact a_pos_596
  · exact a_pos_597
  · exact a_pos_598
  · exact a_pos_599
  · exact a_pos_600
  · exact a_pos_601
  · exact a_pos_602
  · exact a_pos_603
  · exact a_pos_604
  · exact a_pos_605
  · exact a_pos_606
  · exact a_pos_607
  · exact a_pos_608
  · exact a_pos_609
  · exact a_pos_610
  · exact a_pos_611
  · exact a_pos_612
  · exact a_pos_613
  · exact a_pos_614
  · exact a_pos_615
  · exact a_pos_616
  · exact a_pos_617
  · exact a_pos_618
  · exact a_pos_619
  · exact a_pos_620
  · exact a_pos_621
  · exact a_pos_622
  · exact a_pos_623
  · exact a_pos_624
  · exact a_pos_625
  · exact a_pos_626
  · exact a_pos_627
  · exact a_pos_628
  · exact a_pos_629
  · exact a_pos_630
  · exact a_pos_631
  · exact a_pos_632
  · exact a_pos_633
  · exact a_pos_634
  · exact a_pos_635
  · exact a_pos_636
  · exact a_pos_637
  · exact a_pos_638
  · exact a_pos_639
  · exact a_pos_640
  · exact a_pos_641
  · exact a_pos_642
  · exact a_pos_643
  · exact a_pos_644
  · exact a_pos_645
  · exact a_pos_646
  · exact a_pos_647
  · exact a_pos_648
  · exact a_pos_649
  · exact a_pos_650
  · exact a_pos_651
  · exact a_pos_652
  · exact a_pos_653
  · exact a_pos_654
  · exact a_pos_655
  · exact a_pos_656
  · exact a_pos_657
  · exact a_pos_658
  · exact a_pos_659
  · exact a_pos_660
  · exact a_pos_661
  · exact a_pos_662
  · exact a_pos_663
  · exact a_pos_664
  · exact a_pos_665
  · exact a_pos_666
  · exact a_pos_667
  · exact a_pos_668
  · exact a_pos_669
  · exact a_pos_670
  · exact a_pos_671
  · exact a_pos_672
  · exact a_pos_673
  · exact a_pos_674
  · exact a_pos_675
  · exact a_pos_676
  · exact a_pos_677
  · exact a_pos_678
  · exact a_pos_679
  · exact a_pos_680
  · exact a_pos_681
  · exact a_pos_682
  · exact a_pos_683
  · exact a_pos_684
  · exact a_pos_685
  · exact a_pos_686
  · exact a_pos_687
  · exact a_pos_688
  · exact a_pos_689
  · exact a_pos_690
  · exact a_pos_691
  · exact a_pos_692
  · exact a_pos_693
  · exact a_pos_694
  · exact a_pos_695
  · exact a_pos_696
  · exact a_pos_697
  · exact a_pos_698
  · exact a_pos_699
  · exact a_pos_700
  · exact a_pos_701
  · exact a_pos_702
  · exact a_pos_703
  · exact a_pos_704
  · exact a_pos_705
  · exact a_pos_706
  · exact a_pos_707
  · exact a_pos_708
  · exact a_pos_709
  · exact a_pos_710
  · exact a_pos_711
  · exact a_pos_712
  · exact a_pos_713
  · exact a_pos_714
  · exact a_pos_715
  · exact a_pos_716
  · exact a_pos_717
  · exact a_pos_718
  · exact a_pos_719
  · exact a_pos_720
  · exact a_pos_721
  · exact a_pos_722
  · exact a_pos_723
  · exact a_pos_724
  · exact a_pos_725
  · exact a_pos_726
  · exact a_pos_727
  · exact a_pos_728
  · exact a_pos_729
  · exact a_pos_730
  · exact a_pos_731
  · exact a_pos_732
  · exact a_pos_733
  · exact a_pos_734
  · exact a_pos_735
  · exact a_pos_736
  · exact a_pos_737
  · exact a_pos_738
  · exact a_pos_739
  · exact a_pos_740
  · exact a_pos_741
  · exact a_pos_742
  · exact a_pos_743
  · exact a_pos_744
  · exact a_pos_745
  · exact a_pos_746
  · exact a_pos_747
  · exact a_pos_748
  · exact a_pos_749
  · exact a_pos_750
  · exact a_pos_751
  · exact a_pos_752
  · exact a_pos_753
  · exact a_pos_754
  · exact a_pos_755
  · exact a_pos_756
  · exact a_pos_757
  · exact a_pos_758
  · exact a_pos_759
  · exact a_pos_760
  · exact a_pos_761
  · exact a_pos_762
  · exact a_pos_763
  · exact a_pos_764
  · exact a_pos_765
  · exact a_pos_766
  · exact a_pos_767
  · exact a_pos_768
  · exact a_pos_769
  · exact a_pos_770
  · exact a_pos_771
  · exact a_pos_772
  · exact a_pos_773
  · exact a_pos_774
  · exact a_pos_775
  · exact a_pos_776
  · exact a_pos_777
  · exact a_pos_778
  · exact a_pos_779
  · exact a_pos_780
  · exact a_pos_781
  · exact a_pos_782
  · exact a_pos_783
  · exact a_pos_784
  · exact a_pos_785
  · exact a_pos_786
  · exact a_pos_787
  · exact a_pos_788
  · exact a_pos_789
  · exact a_pos_790
  · exact a_pos_791
  · exact a_pos_792
  · exact a_pos_793
  · exact a_pos_794
  · exact a_pos_795
  · exact a_pos_796
  · exact a_pos_797
  · exact a_pos_798
  · exact a_pos_799
  · exact a_pos_800
  · exact a_pos_801
  · exact a_pos_802
  · exact a_pos_803
  · exact a_pos_804
  · exact a_pos_805
  · exact a_pos_806
  · exact a_pos_807
  · exact a_pos_808
  · exact a_pos_809
  · exact a_pos_810
  · exact a_pos_811
  · exact a_pos_812
  · exact a_pos_813
  · exact a_pos_814
  · exact a_pos_815
  · exact a_pos_816
  · exact a_pos_817
  · exact a_pos_818
  · exact a_pos_819
  · exact a_pos_820
  · exact a_pos_821
  · exact a_pos_822
  · exact a_pos_823
  · exact a_pos_824
  · exact a_pos_825
  · exact a_pos_826
  · exact a_pos_827
  · exact a_pos_828
  · exact a_pos_829
  · exact a_pos_830
  · exact a_pos_831
  · exact a_pos_832
  · exact a_pos_833
  · exact a_pos_834
  · exact a_pos_835
  · exact a_pos_836
  · exact a_pos_837
  · exact a_pos_838
  · exact a_pos_839
  · exact a_pos_840
  · exact a_pos_841
  · exact a_pos_842
  · exact a_pos_843
  · exact a_pos_844
  · exact a_pos_845
  · exact a_pos_846
  · exact a_pos_847
  · exact a_pos_848
  · exact a_pos_849
  · exact a_pos_850
  · exact a_pos_851
  · exact a_pos_852
  · exact a_pos_853
  · exact a_pos_854
  · exact a_pos_855
  · exact a_pos_856
  · exact a_pos_857
  · exact a_pos_858
  · exact a_pos_859
  · exact a_pos_860
  · exact a_pos_861
  · exact a_pos_862
  · exact a_pos_863
  · exact a_pos_864
  · exact a_pos_865
  · exact a_pos_866
  · exact a_pos_867
  · exact a_pos_868
  · exact a_pos_869
  · exact a_pos_870
  · exact a_pos_871
  · exact a_pos_872
  · exact a_pos_873
  · exact a_pos_874
  · exact a_pos_875
  · exact a_pos_876
  · exact a_pos_877
  · exact a_pos_878
  · exact a_pos_879
  · exact a_pos_880
  · exact a_pos_881
  · exact a_pos_882
  · exact a_pos_883
  · exact a_pos_884
  · exact a_pos_885
  · exact a_pos_886
  · exact a_pos_887
  · exact a_pos_888
  · exact a_pos_889
  · exact a_pos_890
  · exact a_pos_891
  · exact a_pos_892
  · exact a_pos_893
  · exact a_pos_894
  · exact a_pos_895
  · exact a_pos_896
  · exact a_pos_897
  · exact a_pos_898
  · exact a_pos_899
  · exact a_pos_900
  · exact a_pos_901
  · exact a_pos_902
  · exact a_pos_903
  · exact a_pos_904
  · exact a_pos_905
  · exact a_pos_906
  · exact a_pos_907
  · exact a_pos_908
  · exact a_pos_909
  · exact a_pos_910
  · exact a_pos_911
  · exact a_pos_912
  · exact a_pos_913
  · exact a_pos_914
  · exact a_pos_915
  · exact a_pos_916
  · exact a_pos_917
  · exact a_pos_918
  · exact a_pos_919
  · exact a_pos_920
  · exact a_pos_921
  · exact a_pos_922
  · exact a_pos_923
  · exact a_pos_924
  · exact a_pos_925
  · exact a_pos_926
  · exact a_pos_927
  · exact a_pos_928
  · exact a_pos_929
  · exact a_pos_930
  · exact a_pos_931
  · exact a_pos_932
  · exact a_pos_933
  · exact a_pos_934
  · exact a_pos_935
  · exact a_pos_936
  · exact a_pos_937
  · exact a_pos_938
  · exact a_pos_939
  · exact a_pos_940
  · exact a_pos_941
  · exact a_pos_942
  · exact a_pos_943
  · exact a_pos_944
  · exact a_pos_945
  · exact a_pos_946
  · exact a_pos_947
  · exact a_pos_948
  · exact a_pos_949
  · exact a_pos_950
  · exact a_pos_951
  · exact a_pos_952
  · exact a_pos_953
  · exact a_pos_954
  · exact a_pos_955
  · exact a_pos_956
  · exact a_pos_957
  · exact a_pos_958
  · exact a_pos_959
  · exact a_pos_960
  · exact a_pos_961
  · exact a_pos_962
  · exact a_pos_963
  · exact a_pos_964
  · exact a_pos_965
  · exact a_pos_966
  · exact a_pos_967
  · exact a_pos_968
  · exact a_pos_969
  · exact a_pos_970
  · exact a_pos_971
  · exact a_pos_972
  · exact a_pos_973
  · exact a_pos_974
  · exact a_pos_975
  · exact a_pos_976
  · exact a_pos_977
  · exact a_pos_978
  · exact a_pos_979
  · exact a_pos_980
  · exact a_pos_981
  · exact a_pos_982
  · exact a_pos_983
  · exact a_pos_984
  · exact a_pos_985
  · exact a_pos_986
  · exact a_pos_987
  · exact a_pos_988
  · exact a_pos_989
  · exact a_pos_990
  · exact a_pos_991
  · exact a_pos_992
  · exact a_pos_993
  · exact a_pos_994
  · exact a_pos_995
  · exact a_pos_996
  · exact a_pos_997
  · exact a_pos_998
  · exact a_pos_999
  · exact a_pos_1000
  · exact a_pos_1001
  · exact a_pos_1002
  · exact a_pos_1003
  · exact a_pos_1004
  · exact a_pos_1005
  · exact a_pos_1006
  · exact a_pos_1007
  · exact a_pos_1008
  · exact a_pos_1009
  · exact a_pos_1010
  · exact a_pos_1011
  · exact a_pos_1012
  · exact a_pos_1013
  · exact a_pos_1014
  · exact a_pos_1015
  · exact a_pos_1016
  · exact a_pos_1017
  · exact a_pos_1018
  · exact a_pos_1019
  · exact a_pos_1020
  · exact a_pos_1021
  · exact a_pos_1022
  · exact a_pos_1023
  · exact a_pos_1024
  · exact a_pos_1025
  · exact a_pos_1026
  · exact a_pos_1027
  · exact a_pos_1028
  · exact a_pos_1029
  · exact a_pos_1030
  · exact a_pos_1031
  · exact a_pos_1032
  · exact a_pos_1033
  · exact a_pos_1034
  · exact a_pos_1035
  · exact a_pos_1036
  · exact a_pos_1037
  · exact a_pos_1038
  · exact a_pos_1039
  · exact a_pos_1040
  · exact a_pos_1041
  · exact a_pos_1042
  · exact a_pos_1043
  · exact a_pos_1044
  · exact a_pos_1045
  · exact a_pos_1046
  · exact a_pos_1047
  · exact a_pos_1048
  · exact a_pos_1049
  · exact a_pos_1050
  · exact a_pos_1051
  · exact a_pos_1052
  · exact a_pos_1053
  · exact a_pos_1054
  · exact a_pos_1055
  · exact a_pos_1056
  · exact a_pos_1057
  · exact a_pos_1058
  · exact a_pos_1059
  · exact a_pos_1060
  · exact a_pos_1061
  · exact a_pos_1062
  · exact a_pos_1063
  · exact a_pos_1064
  · exact a_pos_1065
  · exact a_pos_1066
  · exact a_pos_1067
  · exact a_pos_1068
  · exact a_pos_1069
  · exact a_pos_1070
  · exact a_pos_1071
  · exact a_pos_1072
  · exact a_pos_1073
  · exact a_pos_1074
  · exact a_pos_1075
  · exact a_pos_1076
  · exact a_pos_1077
  · exact a_pos_1078
  · exact a_pos_1079
  · exact a_pos_1080
  · exact a_pos_1081
  · exact a_pos_1082
  · exact a_pos_1083
  · exact a_pos_1084
  · exact a_pos_1085
  · exact a_pos_1086
  · exact a_pos_1087
  · exact a_pos_1088
  · exact a_pos_1089
  · exact a_pos_1090
  · exact a_pos_1091
  · exact a_pos_1092
  · exact a_pos_1093
  · exact a_pos_1094
  · exact a_pos_1095
  · exact a_pos_1096
  · exact a_pos_1097
  · exact a_pos_1098
  · exact a_pos_1099
  · exact a_pos_1100
  · exact a_pos_1101
  · exact a_pos_1102
  · exact a_pos_1103
  · exact a_pos_1104
  · exact a_pos_1105
  · exact a_pos_1106
  · exact a_pos_1107
  · exact a_pos_1108
  · exact a_pos_1109
  · exact a_pos_1110
  · exact a_pos_1111
  · exact a_pos_1112
  · exact a_pos_1113
  · exact a_pos_1114
  · exact a_pos_1115
  · exact a_pos_1116
  · exact a_pos_1117
  · exact a_pos_1118
  · exact a_pos_1119
  · exact a_pos_1120
  · exact a_pos_1121
  · exact a_pos_1122
  · exact a_pos_1123
  · exact a_pos_1124
  · exact a_pos_1125
  · exact a_pos_1126
  · exact a_pos_1127
  · exact a_pos_1128
  · exact a_pos_1129
  · exact a_pos_1130
  · exact a_pos_1131
  · exact a_pos_1132
  · exact a_pos_1133
  · exact a_pos_1134
  · exact a_pos_1135
  · exact a_pos_1136
  · exact a_pos_1137
  · exact a_pos_1138
  · exact a_pos_1139
  · exact a_pos_1140
  · exact a_pos_1141
  · exact a_pos_1142
  · exact a_pos_1143
  · exact a_pos_1144
  · exact a_pos_1145
  · exact a_pos_1146
  · exact a_pos_1147
  · exact a_pos_1148
  · exact a_pos_1149
  · exact a_pos_1150
  · exact a_pos_1151
  · exact a_pos_1152
  · exact a_pos_1153
  · exact a_pos_1154
  · exact a_pos_1155
  · exact a_pos_1156
  · exact a_pos_1157
  · exact a_pos_1158
  · exact a_pos_1159
  · exact a_pos_1160
  · exact a_pos_1161
  · exact a_pos_1162
  · exact a_pos_1163
  · exact a_pos_1164
  · exact a_pos_1165
  · exact a_pos_1166
  · exact a_pos_1167
  · exact a_pos_1168
  · exact a_pos_1169
  · exact a_pos_1170
  · exact a_pos_1171
  · exact a_pos_1172
  · exact a_pos_1173
  · exact a_pos_1174
  · exact a_pos_1175
  · exact a_pos_1176
  · exact a_pos_1177
  · exact a_pos_1178
  · exact a_pos_1179
  · exact a_pos_1180
  · exact a_pos_1181
  · exact a_pos_1182
  · exact a_pos_1183
  · exact a_pos_1184
  · exact a_pos_1185
  · exact a_pos_1186
  · exact a_pos_1187
  · exact a_pos_1188
  · exact a_pos_1189
  · exact a_pos_1190
  · exact a_pos_1191
  · exact a_pos_1192
  · exact a_pos_1193
  · exact a_pos_1194
  · exact a_pos_1195
  · exact a_pos_1196
  · exact a_pos_1197
  · exact a_pos_1198
  · exact a_pos_1199
  · exact a_pos_1200
  · exact a_pos_1201
  · exact a_pos_1202
  · exact a_pos_1203
  · exact a_pos_1204
  · exact a_pos_1205
  · exact a_pos_1206
  · exact a_pos_1207
  · exact a_pos_1208
  · exact a_pos_1209
  · exact a_pos_1210
  · exact a_pos_1211
  · exact a_pos_1212
  · exact a_pos_1213
  · exact a_pos_1214
  · exact a_pos_1215
  · exact a_pos_1216
  · exact a_pos_1217
  · exact a_pos_1218
  · exact a_pos_1219
  · exact a_pos_1220
  · exact a_pos_1221
  · exact a_pos_1222
  · exact a_pos_1223
  · exact a_pos_1224
  · exact a_pos_1225
  · exact a_pos_1226
  · exact a_pos_1227
  · exact a_pos_1228
  · exact a_pos_1229
  · exact a_pos_1230
  · exact a_pos_1231
  · exact a_pos_1232
  · exact a_pos_1233
  · exact a_pos_1234
  · exact a_pos_1235
  · exact a_pos_1236
  · exact a_pos_1237
  · exact a_pos_1238
  · exact a_pos_1239
  · exact a_pos_1240
  · exact a_pos_1241
  · exact a_pos_1242
  · exact a_pos_1243
  · exact a_pos_1244
  · exact a_pos_1245
  · exact a_pos_1246
  · exact a_pos_1247
  · exact a_pos_1248
  · exact a_pos_1249
  · exact a_pos_1250
  · exact a_pos_1251
  · exact a_pos_1252
  · exact a_pos_1253
  · exact a_pos_1254
  · exact a_pos_1255
  · exact a_pos_1256
  · exact a_pos_1257
  · exact a_pos_1258
  · exact a_pos_1259
  · exact a_pos_1260
  · exact a_pos_1261
  · exact a_pos_1262
  · exact a_pos_1263
  · exact a_pos_1264
  · exact a_pos_1265
  · exact a_pos_1266
  · exact a_pos_1267
  · exact a_pos_1268
  · exact a_pos_1269
  · exact a_pos_1270
  · exact a_pos_1271
  · exact a_pos_1272
  · exact a_pos_1273
  · exact a_pos_1274
  · exact a_pos_1275
  · exact a_pos_1276
  · exact a_pos_1277
  · exact a_pos_1278
  · exact a_pos_1279
  · exact a_pos_1280
  · exact a_pos_1281
  · exact a_pos_1282
  · exact a_pos_1283
  · exact a_pos_1284
  · exact a_pos_1285
  · exact a_pos_1286
  · exact a_pos_1287
  · exact a_pos_1288
  · exact a_pos_1289
  · exact a_pos_1290
  · exact a_pos_1291
  · exact a_pos_1292
  · exact a_pos_1293
  · exact a_pos_1294
  · exact a_pos_1295
  · exact a_pos_1296
  · exact a_pos_1297
  · exact a_pos_1298
  · exact a_pos_1299
  · exact a_pos_1300
  · exact a_pos_1301
  · exact a_pos_1302
  · exact a_pos_1303
  · exact a_pos_1304
  · exact a_pos_1305
  · exact a_pos_1306
  · exact a_pos_1307
  · exact a_pos_1308
  · exact a_pos_1309
  · exact a_pos_1310
  · exact a_pos_1311
  · exact a_pos_1312
  · exact a_pos_1313
  · exact a_pos_1314
  · exact a_pos_1315
  · exact a_pos_1316
  · exact a_pos_1317
  · exact a_pos_1318
  · exact a_pos_1319
  · exact a_pos_1320
  · exact a_pos_1321
  · exact a_pos_1322
  · exact a_pos_1323
  · exact a_pos_1324
  · exact a_pos_1325
  · exact a_pos_1326
  · exact a_pos_1327
  · exact a_pos_1328
  · exact a_pos_1329
  · exact a_pos_1330
  · exact a_pos_1331
  · exact a_pos_1332
  · exact a_pos_1333
  · exact a_pos_1334
  · exact a_pos_1335
  · exact a_pos_1336
  · exact a_pos_1337
  · exact a_pos_1338
  · exact a_pos_1339
  · exact a_pos_1340
  · exact a_pos_1341
  · exact a_pos_1342
  · exact a_pos_1343
  · exact a_pos_1344
  · exact a_pos_1345
  · exact a_pos_1346
  · exact a_pos_1347
  · exact a_pos_1348
  · exact a_pos_1349
  · exact a_pos_1350
  · exact a_pos_1351
  · exact a_pos_1352
  · exact a_pos_1353
  · exact a_pos_1354
  · exact a_pos_1355
  · exact a_pos_1356
  · exact a_pos_1357
  · exact a_pos_1358
  · exact a_pos_1359
  · exact a_pos_1360
  · exact a_pos_1361
  · exact a_pos_1362
  · exact a_pos_1363
  · exact a_pos_1364
  · exact a_pos_1365
  · exact a_pos_1366
  · exact a_pos_1367
  · exact a_pos_1368
  · exact a_pos_1369
  · exact a_pos_1370
  · exact a_pos_1371
  · exact a_pos_1372
  · exact a_pos_1373
  · exact a_pos_1374
  · exact a_pos_1375
  · exact a_pos_1376
  · exact a_pos_1377
  · exact a_pos_1378
  · exact a_pos_1379
  · exact a_pos_1380
  · exact a_pos_1381
  · exact a_pos_1382
  · exact a_pos_1383
  · exact a_pos_1384
  · exact a_pos_1385
  · exact a_pos_1386
  · exact a_pos_1387
  · exact a_pos_1388
  · exact a_pos_1389
  · exact a_pos_1390
  · exact a_pos_1391
  · exact a_pos_1392
  · exact a_pos_1393
  · exact a_pos_1394
  · exact a_pos_1395
  · exact a_pos_1396
  · exact a_pos_1397
  · exact a_pos_1398
  · exact a_pos_1399
  · exact a_pos_1400
  · exact a_pos_1401
  · exact a_pos_1402
  · exact a_pos_1403
  · exact a_pos_1404
  · exact a_pos_1405
  · exact a_pos_1406
  · exact a_pos_1407
  · exact a_pos_1408
  · exact a_pos_1409
  · exact a_pos_1410
  · exact a_pos_1411
  · exact a_pos_1412
  · exact a_pos_1413
  · exact a_pos_1414
  · exact a_pos_1415
  · exact a_pos_1416
  · exact a_pos_1417
  · exact a_pos_1418
  · exact a_pos_1419
  · exact a_pos_1420
  · exact a_pos_1421
  · exact a_pos_1422
  · exact a_pos_1423
  · exact a_pos_1424
  · exact a_pos_1425
  · exact a_pos_1426
  · exact a_pos_1427
  · exact a_pos_1428
  · exact a_pos_1429
  · exact a_pos_1430
  · exact a_pos_1431
  · exact a_pos_1432
  · exact a_pos_1433
  · exact a_pos_1434
  · exact a_pos_1435
  · exact a_pos_1436
  · exact a_pos_1437
  · exact a_pos_1438
  · exact a_pos_1439
  · exact a_pos_1440
  · exact a_pos_1441
  · exact a_pos_1442
  · exact a_pos_1443
  · exact a_pos_1444
  · exact a_pos_1445
  · exact a_pos_1446
  · exact a_pos_1447
  · exact a_pos_1448
  · exact a_pos_1449
  · exact a_pos_1450
  · exact a_pos_1451
  · exact a_pos_1452
  · exact a_pos_1453
  · exact a_pos_1454
  · exact a_pos_1455
  · exact a_pos_1456
  · exact a_pos_1457
  · exact a_pos_1458
  · exact a_pos_1459
  · exact a_pos_1460
  · exact a_pos_1461
  · exact a_pos_1462
  · exact a_pos_1463
  · exact a_pos_1464
  · exact a_pos_1465
  · exact a_pos_1466
  · exact a_pos_1467
  · exact a_pos_1468
  · exact a_pos_1469
  · exact a_pos_1470
  · exact a_pos_1471
  · exact a_pos_1472
  · exact a_pos_1473
  · exact a_pos_1474
  · exact a_pos_1475
  · exact a_pos_1476
  · exact a_pos_1477
  · exact a_pos_1478
  · exact a_pos_1479
  · exact a_pos_1480
  · exact a_pos_1481
  · exact a_pos_1482
  · exact a_pos_1483
  · exact a_pos_1484
  · exact a_pos_1485
  · exact a_pos_1486
  · exact a_pos_1487
  · exact a_pos_1488
  · exact a_pos_1489
  · exact a_pos_1490
  · exact a_pos_1491
  · exact a_pos_1492
  · exact a_pos_1493
  · exact a_pos_1494
  · exact a_pos_1495
  · exact a_pos_1496
  · exact a_pos_1497
  · exact a_pos_1498
  · exact a_pos_1499
  · exact a_pos_1500
  · exact a_pos_1501
  · exact a_pos_1502
  · exact a_pos_1503
  · exact a_pos_1504
  · exact a_pos_1505
  · exact a_pos_1506
  · exact a_pos_1507
  · exact a_pos_1508
  · exact a_pos_1509
  · exact a_pos_1510
  · exact a_pos_1511
  · exact a_pos_1512
  · exact a_pos_1513
  · exact a_pos_1514
  · exact a_pos_1515
  · exact a_pos_1516
  · exact a_pos_1517
  · exact a_pos_1518
  · exact a_pos_1519
  · exact a_pos_1520
  · exact a_pos_1521
  · exact a_pos_1522
  · exact a_pos_1523
  · exact a_pos_1524
  · exact a_pos_1525
  · exact a_pos_1526
  · exact a_pos_1527
  · exact a_pos_1528
  · exact a_pos_1529
  · exact a_pos_1530
  · exact a_pos_1531
  · exact a_pos_1532
  · exact a_pos_1533
  · exact a_pos_1534
  · exact a_pos_1535
  · exact a_pos_1536
  · exact a_pos_1537
  · exact a_pos_1538
  · exact a_pos_1539
  · exact a_pos_1540
  · exact a_pos_1541
  · exact a_pos_1542
  · exact a_pos_1543
  · exact a_pos_1544
  · exact a_pos_1545
  · exact a_pos_1546
  · exact a_pos_1547
  · exact a_pos_1548
  · exact a_pos_1549
  · exact a_pos_1550
  · exact a_pos_1551
  · exact a_pos_1552
  · exact a_pos_1553
  · exact a_pos_1554
  · exact a_pos_1555
  · exact a_pos_1556
  · exact a_pos_1557
  · exact a_pos_1558
  · exact a_pos_1559
  · exact a_pos_1560
  · exact a_pos_1561
  · exact a_pos_1562
  · exact a_pos_1563
  · exact a_pos_1564
  · exact a_pos_1565
  · exact a_pos_1566
  · exact a_pos_1567
  · exact a_pos_1568
  · exact a_pos_1569
  · exact a_pos_1570
  · exact a_pos_1571
  · exact a_pos_1572
  · exact a_pos_1573
  · exact a_pos_1574
  · exact a_pos_1575
  · exact a_pos_1576
  · exact a_pos_1577
  · exact a_pos_1578
  · exact a_pos_1579
  · exact a_pos_1580
  · exact a_pos_1581
  · exact a_pos_1582
  · exact a_pos_1583
  · exact a_pos_1584
  · exact a_pos_1585
  · exact a_pos_1586
  · exact a_pos_1587
  · exact a_pos_1588
  · exact a_pos_1589
  · exact a_pos_1590
  · exact a_pos_1591
  · exact a_pos_1592
  · exact a_pos_1593
  · exact a_pos_1594
  · exact a_pos_1595
  · exact a_pos_1596
  · exact a_pos_1597
  · exact a_pos_1598
  · exact a_pos_1599
  · exact a_pos_1600
  · exact a_pos_1601
  · exact a_pos_1602
  · exact a_pos_1603
  · exact a_pos_1604
  · exact a_pos_1605
  · exact a_pos_1606
  · exact a_pos_1607
  · exact a_pos_1608
  · exact a_pos_1609
  · exact a_pos_1610
  · exact a_pos_1611
  · exact a_pos_1612
  · exact a_pos_1613
  · exact a_pos_1614
  · exact a_pos_1615
  · exact a_pos_1616
  · exact a_pos_1617
  · exact a_pos_1618
  · exact a_pos_1619
  · exact a_pos_1620
  · exact a_pos_1621
  · exact a_pos_1622
  · exact a_pos_1623
  · exact a_pos_1624
  · exact a_pos_1625
  · exact a_pos_1626
  · exact a_pos_1627
  · exact a_pos_1628
  · exact a_pos_1629
  · exact a_pos_1630
  · exact a_pos_1631
  · exact a_pos_1632
  · exact a_pos_1633
  · exact a_pos_1634
  · exact a_pos_1635
  · exact a_pos_1636
  · exact a_pos_1637
  · exact a_pos_1638
  · exact a_pos_1639
  · exact a_pos_1640
  · exact a_pos_1641
  · exact a_pos_1642
  · exact a_pos_1643
  · exact a_pos_1644
  · exact a_pos_1645
  · exact a_pos_1646
  · exact a_pos_1647
  · exact a_pos_1648
  · exact a_pos_1649
  · exact a_pos_1650
  · exact a_pos_1651
  · exact a_pos_1652
  · exact a_pos_1653
  · exact a_pos_1654
  · exact a_pos_1655
  · exact a_pos_1656
  · exact a_pos_1657
  · exact a_pos_1658
  · exact a_pos_1659
  · exact a_pos_1660
  · exact a_pos_1661
  · exact a_pos_1662
  · exact a_pos_1663
  · exact a_pos_1664
  · exact a_pos_1665
  · exact a_pos_1666
  · exact a_pos_1667
  · exact a_pos_1668
  · exact a_pos_1669
  · exact a_pos_1670
  · exact a_pos_1671
  · exact a_pos_1672
  · exact a_pos_1673
  · exact a_pos_1674
  · exact a_pos_1675
  · exact a_pos_1676
  · exact a_pos_1677
  · exact a_pos_1678
  · exact a_pos_1679
  · exact a_pos_1680
  · exact a_pos_1681
  · exact a_pos_1682
  · exact a_pos_1683
  · exact a_pos_1684
  · exact a_pos_1685
  · exact a_pos_1686
  · exact a_pos_1687
  · exact a_pos_1688
  · exact a_pos_1689
  · exact a_pos_1690
  · exact a_pos_1691
  · exact a_pos_1692
  · exact a_pos_1693
  · exact a_pos_1694
  · exact a_pos_1695
  · exact a_pos_1696
  · exact a_pos_1697
  · exact a_pos_1698
  · exact a_pos_1699
  · exact a_pos_1700
  · exact a_pos_1701
  · exact a_pos_1702
  · exact a_pos_1703
  · exact a_pos_1704
  · exact a_pos_1705
  · exact a_pos_1706
  · exact a_pos_1707
  · exact a_pos_1708
  · exact a_pos_1709
  · exact a_pos_1710
  · exact a_pos_1711
  · exact a_pos_1712
  · exact a_pos_1713
  · exact a_pos_1714
  · exact a_pos_1715
  · exact a_pos_1716
  · exact a_pos_1717
  · exact a_pos_1718
  · exact a_pos_1719
  · exact a_pos_1720
  · exact a_pos_1721
  · exact a_pos_1722
  · exact a_pos_1723
  · exact a_pos_1724
  · exact a_pos_1725
  · exact a_pos_1726
  · exact a_pos_1727
  · exact a_pos_1728
  · exact a_pos_1729
  · exact a_pos_1730
  · exact a_pos_1731
  · exact a_pos_1732
  · exact a_pos_1733
  · exact a_pos_1734
  · exact a_pos_1735
  · exact a_pos_1736
  · exact a_pos_1737
  · exact a_pos_1738
  · exact a_pos_1739
  · exact a_pos_1740
  · exact a_pos_1741
  · exact a_pos_1742
  · exact a_pos_1743
  · exact a_pos_1744
  · exact a_pos_1745
  · exact a_pos_1746
  · exact a_pos_1747
  · exact a_pos_1748
  · exact a_pos_1749
  · exact a_pos_1750
  · exact a_pos_1751
  · exact a_pos_1752
  · exact a_pos_1753
  · exact a_pos_1754
  · exact a_pos_1755
  · exact a_pos_1756
  · exact a_pos_1757
  · exact a_pos_1758
  · exact a_pos_1759
  · exact a_pos_1760
  · exact a_pos_1761
  · exact a_pos_1762
  · exact a_pos_1763
  · exact a_pos_1764
  · exact a_pos_1765
  · exact a_pos_1766
  · exact a_pos_1767
  · exact a_pos_1768
  · exact a_pos_1769
  · exact a_pos_1770
  · exact a_pos_1771
  · exact a_pos_1772
  · exact a_pos_1773
  · exact a_pos_1774
  · exact a_pos_1775
  · exact a_pos_1776
  · exact a_pos_1777
  · exact a_pos_1778
  · exact a_pos_1779
  · exact a_pos_1780
  · exact a_pos_1781
  · exact a_pos_1782
  · exact a_pos_1783
  · exact a_pos_1784
  · exact a_pos_1785
  · exact a_pos_1786
  · exact a_pos_1787
  · exact a_pos_1788
  · exact a_pos_1789
  · exact a_pos_1790
  · exact a_pos_1791
  · exact a_pos_1792
  · exact a_pos_1793
  · exact a_pos_1794
  · exact a_pos_1795
  · exact a_pos_1796
  · exact a_pos_1797
  · exact a_pos_1798
  · exact a_pos_1799
  · exact a_pos_1800
  · exact a_pos_1801
  · exact a_pos_1802
  · exact a_pos_1803
  · exact a_pos_1804
  · exact a_pos_1805
  · exact a_pos_1806
  · exact a_pos_1807
  · exact a_pos_1808
  · exact a_pos_1809
  · exact a_pos_1810
  · exact a_pos_1811
  · exact a_pos_1812
  · exact a_pos_1813
  · exact a_pos_1814
  · exact a_pos_1815
  · exact a_pos_1816
  · exact a_pos_1817
  · exact a_pos_1818
  · exact a_pos_1819
  · exact a_pos_1820
  · exact a_pos_1821
  · exact a_pos_1822
  · exact a_pos_1823
  · exact a_pos_1824
  · exact a_pos_1825
  · exact a_pos_1826
  · exact a_pos_1827
  · exact a_pos_1828
  · exact a_pos_1829
  · exact a_pos_1830
  · exact a_pos_1831
  · exact a_pos_1832
  · exact a_pos_1833
  · exact a_pos_1834
  · exact a_pos_1835
  · exact a_pos_1836
  · exact a_pos_1837
  · exact a_pos_1838
  · exact a_pos_1839
  · exact a_pos_1840
  · exact a_pos_1841
  · exact a_pos_1842
  · exact a_pos_1843
  · exact a_pos_1844
  · exact a_pos_1845
  · exact a_pos_1846
  · exact a_pos_1847
  · exact a_pos_1848
  · exact a_pos_1849
  · exact a_pos_1850
  · exact a_pos_1851
  · exact a_pos_1852
  · exact a_pos_1853
  · exact a_pos_1854
  · exact a_pos_1855
  · exact a_pos_1856
  · exact a_pos_1857
  · exact a_pos_1858
  · exact a_pos_1859
  · exact a_pos_1860
  · exact a_pos_1861
  · exact a_pos_1862
  · exact a_pos_1863
  · exact a_pos_1864
  · exact a_pos_1865
  · exact a_pos_1866
  · exact a_pos_1867
  · exact a_pos_1868
  · exact a_pos_1869
  · exact a_pos_1870
  · exact a_pos_1871
  · exact a_pos_1872
  · exact a_pos_1873
  · exact a_pos_1874
  · exact a_pos_1875
  · exact a_pos_1876
  · exact a_pos_1877
  · exact a_pos_1878
  · exact a_pos_1879
  · exact a_pos_1880
  · exact a_pos_1881
  · exact a_pos_1882
  · exact a_pos_1883
  · exact a_pos_1884
  · exact a_pos_1885
  · exact a_pos_1886
  · exact a_pos_1887
  · exact a_pos_1888
  · exact a_pos_1889
  · exact a_pos_1890
  · exact a_pos_1891
  · exact a_pos_1892
  · exact a_pos_1893
  · exact a_pos_1894
  · exact a_pos_1895
  · exact a_pos_1896
  · exact a_pos_1897
  · exact a_pos_1898
  · exact a_pos_1899
  · exact a_pos_1900
  · exact a_pos_1901
  · exact a_pos_1902
  · exact a_pos_1903
  · exact a_pos_1904
  · exact a_pos_1905
  · exact a_pos_1906
  · exact a_pos_1907
  · exact a_pos_1908
  · exact a_pos_1909
  · exact a_pos_1910
  · exact a_pos_1911
  · exact a_pos_1912
  · exact a_pos_1913
  · exact a_pos_1914
  · exact a_pos_1915
  · exact a_pos_1916
  · exact a_pos_1917
  · exact a_pos_1918
  · exact a_pos_1919
  · exact a_pos_1920
  · exact a_pos_1921
  · exact a_pos_1922
  · exact a_pos_1923
  · exact a_pos_1924
  · exact a_pos_1925
  · exact a_pos_1926
  · exact a_pos_1927
  · exact a_pos_1928
  · exact a_pos_1929
  · exact a_pos_1930
  · exact a_pos_1931
  · exact a_pos_1932
  · exact a_pos_1933
  · exact a_pos_1934
  · exact a_pos_1935
  · exact a_pos_1936
  · exact a_pos_1937
  · exact a_pos_1938
  · exact a_pos_1939
  · exact a_pos_1940
  · exact a_pos_1941
  · exact a_pos_1942
  · exact a_pos_1943
  · exact a_pos_1944
  · exact a_pos_1945
  · exact a_pos_1946
  · exact a_pos_1947
  · exact a_pos_1948
  · exact a_pos_1949
  · exact a_pos_1950
  · exact a_pos_1951
  · exact a_pos_1952
  · exact a_pos_1953
  · exact a_pos_1954
  · exact a_pos_1955
  · exact a_pos_1956
  · exact a_pos_1957
  · exact a_pos_1958
  · exact a_pos_1959
  · exact a_pos_1960
  · exact a_pos_1961
  · exact a_pos_1962
  · exact a_pos_1963
  · exact a_pos_1964
  · exact a_pos_1965
  · exact a_pos_1966
  · exact a_pos_1967
  · exact a_pos_1968
  · exact a_pos_1969
  · exact a_pos_1970
  · exact a_pos_1971
  · exact a_pos_1972
  · exact a_pos_1973
  · exact a_pos_1974
  · exact a_pos_1975
  · exact a_pos_1976
  · exact a_pos_1977
  · exact a_pos_1978
  · exact a_pos_1979
  · exact a_pos_1980
  · exact a_pos_1981
  · exact a_pos_1982
  · exact a_pos_1983
  · exact a_pos_1984
  · exact a_pos_1985
  · exact a_pos_1986
  · exact a_pos_1987
  · exact a_pos_1988
  · exact a_pos_1989
  · exact a_pos_1990
  · exact a_pos_1991
  · exact a_pos_1992
  · exact a_pos_1993
  · exact a_pos_1994
  · exact a_pos_1995
  · exact a_pos_1996
  · exact a_pos_1997
  · exact a_pos_1998
  · exact a_pos_1999
  · exact a_pos_2000

/-- The claim for even `n` above the verified range. -/
def H1 : Prop := ∀ n : ℕ, 2000 < n → n % 2 = 0 → 0 < OMA.S_oeis_a069360.a n

/-- The claim for odd `n` above the verified range. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n → n % 2 = 1 → 0 < OMA.S_oeis_a069360.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069360.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2000
  · exact a_pos_le n hn hle
  · have hgt : 2000 < n := by omega
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact h1 n hgt h
    · exact h2 n hgt h

end OMA.R_oeis_a069360_R1