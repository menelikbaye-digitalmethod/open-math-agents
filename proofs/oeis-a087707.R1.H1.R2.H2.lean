import OMAReductions.R_oeis_a087707_R1_H1_R2
import Mathlib

/-! `f (5/3 · c) = 5/3 · ⌈5c/3⌉` with `⌈5(3w+1)/3⌉ = 5w + 2`, `⌈5(3w+2)/3⌉ = 5w + 4`; on the class
`n = 3^j q + r` every `c_i` is linear in `q` until the first one divisible by `3`. -/

lemma OMA.A087707.base (n : ℕ) : OMA.S_oeis_a087707.f (n : ℚ) = 5 / 3 * (n : ℚ) := by
  unfold OMA.S_oeis_a087707.f; rw [Int.ceil_natCast]; push_cast; ring

lemma OMA.A087707.st1 {x : ℚ} {w : ℕ} (h : x = 5 / 3 * ((3 * w + 1 : ℕ) : ℚ)) :
    OMA.S_oeis_a087707.f x = 5 / 3 * ((5 * w + 2 : ℕ) : ℚ) := by
  have hc : ⌈x⌉ = ((5 * w + 2 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff, h]; push_cast; constructor <;> linarith
  unfold OMA.S_oeis_a087707.f; rw [hc]; push_cast; ring

lemma OMA.A087707.st2 {x : ℚ} {w : ℕ} (h : x = 5 / 3 * ((3 * w + 2 : ℕ) : ℚ)) :
    OMA.S_oeis_a087707.f x = 5 / 3 * ((5 * w + 4 : ℕ) : ℚ) := by
  have hc : ⌈x⌉ = ((5 * w + 4 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff, h]; push_cast; constructor <;> linarith
  unfold OMA.S_oeis_a087707.f; rw [hc]; push_cast; ring


lemma OMA.A087707.c8_388 (n : ℕ) (h : n % 6561 = 388) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 388 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 388 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 647 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 129) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 1079 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 215) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 1799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 359) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 2999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 599) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 4999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 999) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 8332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 1666) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 13887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 2777) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 23145 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 23145 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 23145)

lemma OMA.A087707.c8_550 (n : ℕ) (h : n % 6561 = 550) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 550 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 550 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 917 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 183) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 1529 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 305) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 2549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 509) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 4249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 849) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 7082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 1416) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 11804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 2360) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 19674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 3934) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 32790 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 32790 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 32790)

lemma OMA.A087707.c8_577 (n : ℕ) (h : n % 6561 = 577) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 577 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 577 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 962 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 192) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 1604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 320) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 2674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 534) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 4457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 891) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 7429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 1485) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 12382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 2476) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 20637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 4127) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 34395 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 34395 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 34395)

lemma OMA.A087707.c8_703 (n : ℕ) (h : n % 6561 = 703) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 703 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 703 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 1172 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 234) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 1954 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 390) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 3257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 651) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 5429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 1085) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 9049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 1809) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 15082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 3016) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 25137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 5027) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 41895 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 41895 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 41895)

lemma OMA.A087707.c8_739 (n : ℕ) (h : n % 6561 = 739) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 739 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 739 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 1232 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 246) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 2054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 410) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 3424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 684) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 5707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 1141) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 9512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 1902) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 15854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 3170) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 26424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 5284) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 44040 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 44040 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 44040)

lemma OMA.A087707.c8_865 (n : ℕ) (h : n % 6561 = 865) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 865 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 865 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 1442 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 288) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 2404 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 480) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 4007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 801) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 6679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 1335) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 11132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 2226) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 18554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 3710) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 30924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 6184) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 51540 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 51540 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 51540)

lemma OMA.A087707.c8_892 (n : ℕ) (h : n % 6561 = 892) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 892 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 892 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 1487 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 297) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 2479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 495) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 4132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 826) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 6887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 1377) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 11479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 2295) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 19132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 3826) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 31887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 6377) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 53145 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 53145 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 53145)

lemma OMA.A087707.c8_913 (n : ℕ) (h : n % 6561 = 913) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 913 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 913 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 1522 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 304) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 2537 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 507) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 4229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 845) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 7049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 1409) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 11749 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 2349) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 19582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 3916) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 32637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 6527) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 54395 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 54395 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 54395)

lemma OMA.A087707.c8_1054 (n : ℕ) (h : n % 6561 = 1054) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 1054 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 1054 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 1757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 351) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 2929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 585) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 4882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 976) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 8137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 1627) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 13562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 2712) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 22604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 4520) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 37674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 7534) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 62790 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 62790 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 62790)

lemma OMA.A087707.c8_1075 (n : ℕ) (h : n % 6561 = 1075) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 1075 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 1075 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 1792 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 358) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 2987 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 597) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 4979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 995) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 8299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 1659) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 13832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 2766) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 23054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 4610) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 38424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 7684) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 64040 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 64040 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 64040)

lemma OMA.A087707.c8_1102 (n : ℕ) (h : n % 6561 = 1102) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 1102 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 1102 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 1837 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 367) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 3062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 612) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 5104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 1020) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 8507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 1701) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 14179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 2835) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 23632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 4726) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 39387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 7877) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 65645 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 65645 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 65645)

lemma OMA.A087707.c8_1228 (n : ℕ) (h : n % 6561 = 1228) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 1228 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 1228 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 2047 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 409) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 3412 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 682) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 5687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 1137) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 9479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 1895) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 15799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 3159) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 26332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 5266) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 43887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 8777) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 73145 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 73145 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 73145)

lemma OMA.A087707.c8_1264 (n : ℕ) (h : n % 6561 = 1264) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 1264 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 1264 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 2107 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 421) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 3512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 702) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 5854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 1170) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 9757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 1951) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 16262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 3252) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 27104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 5420) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 45174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 9034) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 75290 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 75290 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 75290)

lemma OMA.A087707.c8_1390 (n : ℕ) (h : n % 6561 = 1390) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 1390 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 1390 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 2317 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 463) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 3862 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 772) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 6437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 1287) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 10729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 2145) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 17882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 3576) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 29804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 5960) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 49674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 9934) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 82790 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 82790 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 82790)

lemma OMA.A087707.c8_1417 (n : ℕ) (h : n % 6561 = 1417) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 1417 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 1417 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 2362 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 472) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 3937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 787) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 6562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 1312) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 10937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 2187) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 18229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 3645) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 30382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 6076) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 50637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 10127) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 84395 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 84395 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 84395)

lemma OMA.A087707.c8_1579 (n : ℕ) (h : n % 6561 = 1579) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 1579 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 1579 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 2632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 526) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 4387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 877) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 7312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 1462) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 12187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 2437) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 20312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 4062) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 33854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 6770) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 56424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 11284) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 94040 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 94040 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 94040)

lemma OMA.A087707.c8_2008 (n : ℕ) (h : n % 6561 = 2008) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 2008 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 2008 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 3347 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 669) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 5579 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1115) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 9299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 1859) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 15499 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 3099) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 25832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 5166) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 43054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 8610) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 71757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 14351) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 119595 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 119595 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 119595)

lemma OMA.A087707.c8_2197 (n : ℕ) (h : n % 6561 = 2197) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 2197 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 2197 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 3662 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 732) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 6104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1220) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 10174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 2034) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 16957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 3391) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 28262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 5652) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 47104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 9420) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 78507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 15701) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 130845 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 130845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 130845)

lemma OMA.A087707.c8_2323 (n : ℕ) (h : n % 6561 = 2323) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 2323 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 2323 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 3872 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 774) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 6454 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1290) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 10757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 2151) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 17929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 3585) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 29882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 5976) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 49804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 9960) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 83007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 16601) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 138345 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 138345 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 138345)

lemma OMA.A087707.c8_2512 (n : ℕ) (h : n % 6561 = 2512) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 2512 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 2512 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 4187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 837) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 6979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1395) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 11632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 2326) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 19387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 3877) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 32312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 6462) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 53854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 10770) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 89757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 17951) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 149595 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 149595 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 149595)

lemma OMA.A087707.c8_2533 (n : ℕ) (h : n % 6561 = 2533) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 2533 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 2533 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 4222 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 844) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 7037 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 1407) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 11729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 2345) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 19549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 3909) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 32582 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 6516) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 54304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 10860) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 90507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 18101) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 150845 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 150845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 150845)

lemma OMA.A087707.c8_2722 (n : ℕ) (h : n % 6561 = 2722) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 2722 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 2722 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 4537 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 907) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 7562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 1512) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 12604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 2520) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 21007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 4201) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 35012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 7002) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 58354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 11670) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 97257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 19451) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 162095 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 162095 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 162095)

lemma OMA.A087707.c8_2848 (n : ℕ) (h : n % 6561 = 2848) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 2848 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 2848 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 4747 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 949) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 7912 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 1582) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 13187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 2637) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 21979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 4395) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 36632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 7326) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 61054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 12210) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 101757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 20351) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 169595 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 169595 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 169595)

lemma OMA.A087707.c8_2980 (n : ℕ) (h : n % 6561 = 2980) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 2980 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 2980 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 4967 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 993) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 8279 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1655) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 13799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 2759) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 22999 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 4599) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 38332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 7666) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 63887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 12777) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 106479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 21295) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 177465 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 177465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 177465)

lemma OMA.A087707.c8_3037 (n : ℕ) (h : n % 6561 = 3037) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3037 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3037 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 5062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1012) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 8437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 1687) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 14062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 2812) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 23437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 4687) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 39062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 7812) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 65104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 13020) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 108507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 21701) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 180845 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 180845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 180845)

lemma OMA.A087707.c8_3061 (n : ℕ) (h : n % 6561 = 3061) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3061 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3061 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 5102 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1020) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 8504 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1700) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 14174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 2834) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 23624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 4724) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 39374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 7874) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 65624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 13124) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 109374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 21874) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 182290 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 182290 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 182290)

lemma OMA.A087707.c8_3169 (n : ℕ) (h : n % 6561 = 3169) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3169 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3169 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 5282 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1056) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 8804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1760) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 14674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 2934) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 24457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 4891) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 40762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 8152) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 67937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 13587) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 113229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 22645) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 188715 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 188715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 188715)

lemma OMA.A087707.c8_3250 (n : ℕ) (h : n % 6561 = 3250) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3250 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3250 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 5417 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1083) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 9029 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1805) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 15049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 3009) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 25082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 5016) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 41804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 8360) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 69674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 13934) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 116124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 23224) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 193540 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 193540 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 193540)

lemma OMA.A087707.c8_3295 (n : ℕ) (h : n % 6561 = 3295) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3295 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3295 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 5492 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1098) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 9154 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1830) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 15257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 3051) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 25429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 5085) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 42382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 8476) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 70637 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 14127) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 117729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 23545) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 196215 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 196215 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 196215)

lemma OMA.A087707.c8_3376 (n : ℕ) (h : n % 6561 = 3376) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3376 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3376 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 5627 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1125) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 9379 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1875) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 15632 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 3126) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 26054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 5210) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 43424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 8684) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 72374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 14474) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 120624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 24124) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 201040 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 201040 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 201040)

lemma OMA.A087707.c8_3484 (n : ℕ) (h : n % 6561 = 3484) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3484 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3484 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 5807 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1161) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 9679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1935) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 16132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 3226) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 26887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 5377) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 44812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 8962) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 74687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 14937) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 124479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 24895) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 207465 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 207465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 207465)

lemma OMA.A087707.c8_3505 (n : ℕ) (h : n % 6561 = 3505) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3505 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3505 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 5842 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1168) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 9737 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 1947) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 16229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 3245) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 27049 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 5409) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 45082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 9016) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 75137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 15027) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 125229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 25045) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 208715 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 208715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 208715)

lemma OMA.A087707.c8_3565 (n : ℕ) (h : n % 6561 = 3565) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3565 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3565 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 5942 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1188) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 9904 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 1980) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 16507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 3301) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 27512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 5502) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 45854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 9170) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 76424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 15284) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 127374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 25474) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 212290 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 212290 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 212290)

lemma OMA.A087707.c8_3586 (n : ℕ) (h : n % 6561 = 3586) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3586 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3586 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 5977 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1195) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 9962 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 1992) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 16604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 3320) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 27674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 5534) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 46124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 9224) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 76874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 15374) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 128124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 25624) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 213540 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 213540 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 213540)

lemma OMA.A087707.c8_3694 (n : ℕ) (h : n % 6561 = 3694) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3694 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3694 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 6157 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1231) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 10262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2052) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 17104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 3420) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 28507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 5701) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 47512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 9502) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 79187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 15837) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 131979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 26395) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 219965 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 219965 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 219965)

lemma OMA.A087707.c8_3775 (n : ℕ) (h : n % 6561 = 3775) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3775 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3775 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 6292 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1258) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 10487 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2097) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 17479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 3495) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 29132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 5826) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 48554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 9710) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 80924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 16184) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 134874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 26974) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 224790 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 224790 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 224790)

lemma OMA.A087707.c8_3820 (n : ℕ) (h : n % 6561 = 3820) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3820 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3820 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 6367 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1273) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 10612 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2122) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 17687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 3537) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 29479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 5895) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 49132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 9826) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 81887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 16377) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 136479 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 27295) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 227465 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 227465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 227465)

lemma OMA.A087707.c8_3901 (n : ℕ) (h : n % 6561 = 3901) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 3901 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 3901 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 6502 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1300) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 10837 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2167) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 18062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 3612) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 30104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 6020) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 50174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 10034) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 83624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 16724) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 139374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 27874) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 232290 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 232290 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 232290)

lemma OMA.A087707.c8_4009 (n : ℕ) (h : n % 6561 = 4009) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 4009 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 4009 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 6682 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1336) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 11137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2227) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 18562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 3712) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 30937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 6187) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 51562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 10312) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 85937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 17187) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 143229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 28645) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 238715 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 238715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 238715)

lemma OMA.A087707.c8_4090 (n : ℕ) (h : n % 6561 = 4090) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 4090 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 4090 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 6817 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1363) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 11362 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2272) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 18937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 3787) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 31562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 6312) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 52604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 10520) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 87674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 17534) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 146124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 29224) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 243540 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 243540 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 243540)

lemma OMA.A087707.c8_4438 (n : ℕ) (h : n % 6561 = 4438) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 4438 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 4438 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 7397 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1479) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 12329 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 2465) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 20549 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 4109) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 34249 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 6849) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 57082 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 11416) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 95137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 19027) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 158562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 31712) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 264270 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 264270 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 264270)

lemma OMA.A087707.c8_4519 (n : ℕ) (h : n % 6561 = 4519) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 4519 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 4519 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 7532 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1506) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 12554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 2510) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 20924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 4184) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 34874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 6974) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 58124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 11624) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 96874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 19374) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 161457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 32291) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 269095 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 269095 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 269095)

lemma OMA.A087707.c8_4627 (n : ℕ) (h : n % 6561 = 4627) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 4627 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 4627 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 7712 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1542) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 12854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 2570) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 21424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 4284) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 35707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 7141) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 59512 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 11902) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 99187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 19837) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 165312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 33062) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 275520 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 275520 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 275520)

lemma OMA.A087707.c8_4708 (n : ℕ) (h : n % 6561 = 4708) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 4708 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 4708 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 7847 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1569) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 13079 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 2615) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 21799 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 4359) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 36332 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 7266) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 60554 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 12110) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 100924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 20184) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 168207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 33641) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 280345 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 280345 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 280345)

lemma OMA.A087707.c8_4753 (n : ℕ) (h : n % 6561 = 4753) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 4753 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 4753 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 7922 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1584) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 13204 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 2640) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 22007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 4401) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 36679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 7335) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 61132 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 12226) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 101887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 20377) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 169812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 33962) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 283020 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 283020 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 283020)

lemma OMA.A087707.c8_4834 (n : ℕ) (h : n % 6561 = 4834) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 4834 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 4834 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 8057 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1611) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 13429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 2685) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 22382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 4476) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 37304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 7460) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 62174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 12434) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 103624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 20724) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 172707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 34541) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 287845 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 287845 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 287845)

lemma OMA.A087707.c8_4942 (n : ℕ) (h : n % 6561 = 4942) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 4942 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 4942 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 8237 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1647) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 13729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 2745) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 22882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 4576) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 38137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 7627) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 63562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 12712) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 105937 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 21187) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 176562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 35312) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 294270 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 294270 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 294270)

lemma OMA.A087707.c8_4963 (n : ℕ) (h : n % 6561 = 4963) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 4963 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 4963 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 8272 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1654) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 13787 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2757) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 22979 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 4595) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 38299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 7659) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 63832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 12766) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 106387 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 21277) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 177312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 35462) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 295520 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 295520 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 295520)

lemma OMA.A087707.c8_5023 (n : ℕ) (h : n % 6561 = 5023) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5023 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5023 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 8372 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1674) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 13954 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 2790) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 23257 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 4651) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 38762 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 7752) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 64604 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 12920) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 107674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 21534) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 179457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 35891) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 299095 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 299095 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 299095)

lemma OMA.A087707.c8_5044 (n : ℕ) (h : n % 6561 = 5044) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5044 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5044 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 8407 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1681) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 14012 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2802) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 23354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 4670) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 38924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 7784) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 64874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 12974) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 108124 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 21624) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 180207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 36041) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 300345 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 300345 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 300345)

lemma OMA.A087707.c8_5152 (n : ℕ) (h : n % 6561 = 5152) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5152 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5152 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 8587 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1717) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 14312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2862) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 23854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 4770) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 39757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 7951) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 66262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 13252) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 110437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 22087) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 184062 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 36812) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 306770 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 306770 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 306770)

lemma OMA.A087707.c8_5233 (n : ℕ) (h : n % 6561 = 5233) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5233 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5233 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 8722 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1744) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 14537 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2907) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 24229 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 4845) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 40382 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 8076) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 67304 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 13460) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 112174 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 22434) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 186957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 37391) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 311595 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 311595 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 311595)

lemma OMA.A087707.c8_5278 (n : ℕ) (h : n % 6561 = 5278) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5278 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5278 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 8797 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1759) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 14662 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2932) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 24437 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 4887) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 40729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 8145) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 67882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 13576) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 113137 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 22627) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 188562 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 37712) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 314270 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 314270 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 314270)

lemma OMA.A087707.c8_5359 (n : ℕ) (h : n % 6561 = 5359) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5359 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5359 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 8932 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1786) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 14887 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 2977) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 24812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 4962) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 41354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 8270) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 68924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 13784) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 114874 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 22974) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 191457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 38291) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 319095 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 319095 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 319095)

lemma OMA.A087707.c8_5467 (n : ℕ) (h : n % 6561 = 5467) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5467 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5467 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 9112 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1822) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 15187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 3037) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 25312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 5062) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 42187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 8437) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 70312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st1 (w := 16875 * q + 14062) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 117187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 23437) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 195312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 39062) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 325520 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 325520 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 325520)

lemma OMA.A087707.c8_5491 (n : ℕ) (h : n % 6561 = 5491) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5491 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5491 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 9152 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1830) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 15254 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 3050) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 25424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 5084) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 42374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 8474) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 70624 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 14124) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 117707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 23541) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 196179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 39235) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 326965 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 326965 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 326965)

lemma OMA.A087707.c8_5548 (n : ℕ) (h : n % 6561 = 5548) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5548 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5548 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 9247 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1849) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 15412 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 3082) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 25687 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 5137) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 42812 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 8562) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 71354 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 14270) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 118924 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st2 (w := 28125 * q + 23784) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 198207 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st1 (w := 46875 * q + 39641) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 330345 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 330345 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 330345)

lemma OMA.A087707.c8_5680 (n : ℕ) (h : n % 6561 = 5680) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5680 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5680 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 9467 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1893) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 15779 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 3155) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 26299 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 5259) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 43832 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 8766) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 73054 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 14610) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 121757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 24351) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 202929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 40585) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 338215 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 338215 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 338215)

lemma OMA.A087707.c8_5806 (n : ℕ) (h : n % 6561 = 5806) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5806 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5806 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 9677 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1935) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 16129 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 3225) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 26882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 5376) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 44804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 8960) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 74674 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 14934) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 124457 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 24891) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 207429 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 41485) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 345715 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 345715 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 345715)

lemma OMA.A087707.c8_5995 (n : ℕ) (h : n % 6561 = 5995) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 5995 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 5995 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 9992 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 1998) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 16654 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st2 (w := 3645 * q + 3330) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 27757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 5551) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 46262 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 9252) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 77104 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 15420) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 128507 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 25701) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 214179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 42835) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 356965 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 356965 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 356965)

lemma OMA.A087707.c8_6016 (n : ℕ) (h : n % 6561 = 6016) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 6016 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 6016 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 10027 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 2005) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 16712 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 3342) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 27854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 5570) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 46424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 9284) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 77374 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 15474) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 128957 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 25791) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 214929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 42985) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 358215 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 358215 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 358215)

lemma OMA.A087707.c8_6205 (n : ℕ) (h : n % 6561 = 6205) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 6205 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 6205 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 10342 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 2068) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 17237 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 3447) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 28729 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st2 (w := 6075 * q + 5745) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 47882 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 9576) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 79804 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 15960) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 133007 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 26601) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 221679 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 44335) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 369465 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 369465 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 369465)

lemma OMA.A087707.c8_6331 (n : ℕ) (h : n % 6561 = 6331) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 6331 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 6331 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 10552 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 2110) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 17587 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 3517) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 29312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 5862) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 48854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st2 (w := 10125 * q + 9770) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 81424 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 16284) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 135707 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 27141) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 226179 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 45235) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 376965 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 376965 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 376965)

lemma OMA.A087707.c8_6520 (n : ℕ) (h : n % 6561 = 6520) :
    ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] n).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087707.f^[m] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6561 * q + 6520 := ⟨n / 6561, by omega⟩
  have e1 : OMA.S_oeis_a087707.f^[1] (n : ℚ) = 5 / 3 * ((6561 * q + 6520 : ℕ) : ℚ) := by
    rw [Function.iterate_one, OMA.A087707.base, hq]
  have e2 : OMA.S_oeis_a087707.f^[2] (n : ℚ) = 5 / 3 * ((10935 * q + 10867 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e1, OMA.A087707.st1 (w := 2187 * q + 2173) (by push_cast; ring)]; push_cast; ring
  have e3 : OMA.S_oeis_a087707.f^[3] (n : ℚ) = 5 / 3 * ((18225 * q + 18112 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e2, OMA.A087707.st1 (w := 3645 * q + 3622) (by push_cast; ring)]; push_cast; ring
  have e4 : OMA.S_oeis_a087707.f^[4] (n : ℚ) = 5 / 3 * ((30375 * q + 30187 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e3, OMA.A087707.st1 (w := 6075 * q + 6037) (by push_cast; ring)]; push_cast; ring
  have e5 : OMA.S_oeis_a087707.f^[5] (n : ℚ) = 5 / 3 * ((50625 * q + 50312 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e4, OMA.A087707.st1 (w := 10125 * q + 10062) (by push_cast; ring)]; push_cast; ring
  have e6 : OMA.S_oeis_a087707.f^[6] (n : ℚ) = 5 / 3 * ((84375 * q + 83854 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e5, OMA.A087707.st2 (w := 16875 * q + 16770) (by push_cast; ring)]; push_cast; ring
  have e7 : OMA.S_oeis_a087707.f^[7] (n : ℚ) = 5 / 3 * ((140625 * q + 139757 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e6, OMA.A087707.st1 (w := 28125 * q + 27951) (by push_cast; ring)]; push_cast; ring
  have e8 : OMA.S_oeis_a087707.f^[8] (n : ℚ) = 5 / 3 * ((234375 * q + 232929 : ℕ) : ℚ) := by
    rw [Function.iterate_succ_apply', e7, OMA.A087707.st2 (w := 46875 * q + 46585) (by push_cast; ring)]; push_cast; ring
  have ef : OMA.S_oeis_a087707.f^[8] (n : ℚ) = ((390625 * q + 388215 : ℕ) : ℚ) := by rw [e8]; push_cast; ring
  refine ⟨8, by rw [ef]; generalize (390625 * q + 388215 : ℕ) = N; simp, ?_⟩
  rw [ef]
  exact_mod_cast (by omega : n < 390625 * q + 388215)

theorem OMA.solution : OMA.R_oeis_a087707_R1_H1_R2.H2 := by
  intro n _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.A087707.c8_388 n h
  · exact OMA.A087707.c8_550 n h
  · exact OMA.A087707.c8_577 n h
  · exact OMA.A087707.c8_703 n h
  · exact OMA.A087707.c8_739 n h
  · exact OMA.A087707.c8_865 n h
  · exact OMA.A087707.c8_892 n h
  · exact OMA.A087707.c8_913 n h
  · exact OMA.A087707.c8_1054 n h
  · exact OMA.A087707.c8_1075 n h
  · exact OMA.A087707.c8_1102 n h
  · exact OMA.A087707.c8_1228 n h
  · exact OMA.A087707.c8_1264 n h
  · exact OMA.A087707.c8_1390 n h
  · exact OMA.A087707.c8_1417 n h
  · exact OMA.A087707.c8_1579 n h
  · exact OMA.A087707.c8_2008 n h
  · exact OMA.A087707.c8_2197 n h
  · exact OMA.A087707.c8_2323 n h
  · exact OMA.A087707.c8_2512 n h
  · exact OMA.A087707.c8_2533 n h
  · exact OMA.A087707.c8_2722 n h
  · exact OMA.A087707.c8_2848 n h
  · exact OMA.A087707.c8_2980 n h
  · exact OMA.A087707.c8_3037 n h
  · exact OMA.A087707.c8_3061 n h
  · exact OMA.A087707.c8_3169 n h
  · exact OMA.A087707.c8_3250 n h
  · exact OMA.A087707.c8_3295 n h
  · exact OMA.A087707.c8_3376 n h
  · exact OMA.A087707.c8_3484 n h
  · exact OMA.A087707.c8_3505 n h
  · exact OMA.A087707.c8_3565 n h
  · exact OMA.A087707.c8_3586 n h
  · exact OMA.A087707.c8_3694 n h
  · exact OMA.A087707.c8_3775 n h
  · exact OMA.A087707.c8_3820 n h
  · exact OMA.A087707.c8_3901 n h
  · exact OMA.A087707.c8_4009 n h
  · exact OMA.A087707.c8_4090 n h
  · exact OMA.A087707.c8_4438 n h
  · exact OMA.A087707.c8_4519 n h
  · exact OMA.A087707.c8_4627 n h
  · exact OMA.A087707.c8_4708 n h
  · exact OMA.A087707.c8_4753 n h
  · exact OMA.A087707.c8_4834 n h
  · exact OMA.A087707.c8_4942 n h
  · exact OMA.A087707.c8_4963 n h
  · exact OMA.A087707.c8_5023 n h
  · exact OMA.A087707.c8_5044 n h
  · exact OMA.A087707.c8_5152 n h
  · exact OMA.A087707.c8_5233 n h
  · exact OMA.A087707.c8_5278 n h
  · exact OMA.A087707.c8_5359 n h
  · exact OMA.A087707.c8_5467 n h
  · exact OMA.A087707.c8_5491 n h
  · exact OMA.A087707.c8_5548 n h
  · exact OMA.A087707.c8_5680 n h
  · exact OMA.A087707.c8_5806 n h
  · exact OMA.A087707.c8_5995 n h
  · exact OMA.A087707.c8_6016 n h
  · exact OMA.A087707.c8_6205 n h
  · exact OMA.A087707.c8_6331 n h
  · exact OMA.A087707.c8_6520 n h
