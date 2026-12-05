import OMAStatements.S_oeis_a376562
import Mathlib

-- Reduction oeis-a376562.R1 of A376562: Second differences of consecutive non-perfect-powers.
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A376562: two consecutive 2's among the gaps of the non-perfect-powers

Target (Robert Israel's conjecture in the entry): the first differences `d i = c (i+1) - c i` of
the non-perfect-powers `c 1 = 2, c 2 = 3, c 3 = 5, ...` take the value `2` twice in a row only at
`i = 19` (`24, 26, 28`, around the perfect powers `25 = 5^2` and `27 = 3^3`).

Proved here, with no hypothesis:

* Translation (`two_perfect_powers`). If `d i = d (i+1) = 2`, then `c i + 1` and `c i + 3` are
  perfect powers and `c i + 1 >= 3`: consecutive values of `Nat.nth` have no member of the set
  between them, and the set of non-perfect-powers is infinite (it contains every prime).
* Prime exponents (`pow_eq_pow_prime`): `m ^ k` with `k >= 2` equals `b ^ r` with `r = minFac k`.
* The equal exponent cases: `b^2 + 2 = c^2` is impossible (`sq_add_two_ne_sq`), and so is
  `b^r + 2 = c^r` for `r >= 3` (`pow_add_two_ne_pow`, since `(b+1)^r >= b^r + 3` for `b >= 1`).
* The case analysis on the two prime exponents (`diophantine_core`): the lower power is a square
  and the upper one a cube (H1, giving `25`), the lower power is a square and the upper exponent
  is a prime `>= 5` (H2), or the lower exponent is an odd prime and the upper exponent is a
  different prime (H3).
* The endgame (`nth_npp_eighteen`): there are exactly 18 non-perfect-powers below 24, so
  `c 19 = 24`, and `c` is injective.

So the target follows from the statement that the only two perfect powers that differ by 2 are
25 and 27 (Pillai's equation `x^p - y^q = 2`; by Mihailescu's theorem the two are equivalent, a
converse not used or proved here). This file splits that equation by the two exponents. Related:
open PR oeis-a076438.R1 normalizes perfect powers to prime exponents in the same way, for the
other gaps listed in A076438.

Left as hypotheses:

* `H1` (Fermat's theorem on 26): `x^2 + 2 = y^3` only for `x = 5, y = 3`. Classical, proved by
  unique factorisation in `Z[sqrt(-2)]`; a proof is held as the step `oeis-a376562.R1.H1`.
* `H2`: `x^2 + 2 = y^p` has no solution for a prime `p >= 5`. Published: B. Sury, On the
  Diophantine equation `x^2 + 2 = y^n`, Arch. Math. 74 (2000), 350-355, gives an elementary proof
  that the only solutions with `n > 1` are `(x, y, n) = (5, 3, 3)` (up to the sign of `x`).
* `H3` (the open part): for an odd prime `q`, a prime `a != q` and `y >= 2`, `y^q + 2` is never an
  `a`-th power. For `a = 2` this is the Lebesgue-Nagell equation `x^2 - 2 = y^q`, open in general;
  the preprint of E. Katz and K. Pratt (arXiv:2507.12397, v2) settles it for `q <= 13` and for
  `q > 911` and shows that a solution needs `y > 10^1000`. For odd `a` it is Pillai's conjecture for the difference 2 with
  both exponents odd (the abc conjecture would give finitely many solutions). A direct search
  finds no solution with `y <= 20000` for `q = 3, 5`, `y <= 2000` for `q <= 13`, `y <= 200` for
  `q <= 31`.

With H1 proved, the file reduces the conjecture to H2 (a published elementary theorem) and H3.
-/

namespace OMA.R_oeis_a376562_R1

open OMA.S_oeis_a376562

/-- Fermat's theorem on 26: `x^2 + 2 = y^3` forces `x = 5` and `y = 3`. -/
def H1 : Prop :=
  ∀ x y : ℕ, x ^ 2 + 2 = y ^ 3 → x = 5 ∧ y = 3

/-- Sury (2000): `x^2 + 2` is never a `p`-th power for a prime `p >= 5`. -/
def H2 : Prop :=
  ∀ x y p : ℕ, p.Prime → 5 ≤ p → x ^ 2 + 2 ≠ y ^ p

/-- Open part: for an odd prime `q`, a prime `a != q` and `y >= 2`, `y^q + 2` is not an `a`-th
power (`a = 2`: the equation `x^2 - 2 = y^q`; `a` odd: Pillai's equation with difference 2). -/
def H3 : Prop :=
  ∀ y x q a : ℕ, q.Prime → q ≠ 2 → a.Prime → a ≠ q → 2 ≤ y → y ^ q + 2 ≠ x ^ a

-- Elementary lemmas used by the reduction.

/-- Every prime is a non-perfect-power, so there are infinitely many. -/
theorem npp_infinite : (Set.ofPred NPP).Infinite := by
  apply Set.Infinite.mono _ Nat.infinite_setOfPred_prime
  intro p hp
  refine ⟨hp.two_le, ?_⟩
  rintro ⟨m, k, hk, rfl⟩
  have := (prime_pow_iff.mp (Nat.prime_iff.mp hp)).2
  omega

/-- A number `>= 2` that is not a non-perfect-power is a perfect power. -/
theorem perfect_power_of_not_npp {n : ℕ} (h2 : 2 ≤ n) (h : ¬ NPP n) :
    ∃ m k : ℕ, 2 ≤ k ∧ n = m ^ k := by
  by_contra hne
  exact h ⟨h2, hne⟩

/-- If two consecutive gaps are 2, then `c i + 1` and `c i + 3` are perfect powers. -/
theorem two_perfect_powers (i : ℕ) (hi : 1 ≤ i) (h1 : d i = 2) (h2 : d (i + 1) = 2) :
    3 ≤ c i + 1 ∧ (∃ m k : ℕ, 2 ≤ k ∧ c i + 1 = m ^ k) ∧
      (∃ m k : ℕ, 2 ≤ k ∧ c i + 1 + 2 = m ^ k) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hc0 : c (j + 1) = Nat.nth NPP j := by simp [c]
  have hc1 : c (j + 1 + 1) = Nat.nth NPP (j + 1) := by simp [c]
  have hc2 : c (j + 1 + 1 + 1) = Nat.nth NPP (j + 2) := by simp only [c]; rfl
  have hmono := Nat.nth_strictMono npp_infinite
  have hlt1 : Nat.nth NPP j < Nat.nth NPP (j + 1) := hmono (by omega)
  have hlt2 : Nat.nth NPP (j + 1) < Nat.nth NPP (j + 2) := hmono (by omega)
  have e1 : Nat.nth NPP (j + 1) = Nat.nth NPP j + 2 := by
    simp only [d, hc0, hc1] at h1; omega
  have e2 : Nat.nth NPP (j + 2) = Nat.nth NPP (j + 1) + 2 := by
    simp only [d, hc1, hc2] at h2; omega
  have hmem : NPP (Nat.nth NPP j) := Nat.nth_mem_of_infinite npp_infinite j
  have hge : 2 ≤ Nat.nth NPP j := hmem.1
  have hn1 : ¬ NPP (Nat.nth NPP j + 1) := by
    intro hp
    have := Nat.le_nth_of_lt_nth_succ (p := NPP) (k := j) (by omega) hp
    omega
  have hn3 : ¬ NPP (Nat.nth NPP j + 3) := by
    intro hp
    have := Nat.le_nth_of_lt_nth_succ (p := NPP) (k := j + 1)
      (show Nat.nth NPP j + 3 < Nat.nth NPP (j + 2) by omega) hp
    omega
  rw [hc0]
  refine ⟨by omega, perfect_power_of_not_npp (by omega) hn1, ?_⟩
  exact perfect_power_of_not_npp (by omega) hn3

/-- `m ^ k` with `k >= 2` is a prime power `b ^ r` (`r = minFac k`). -/
theorem pow_eq_pow_prime (m k : ℕ) (hk : 2 ≤ k) : ∃ b r : ℕ, r.Prime ∧ m ^ k = b ^ r := by
  have hr : k.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, ht⟩ := Nat.minFac_dvd k
  refine ⟨m ^ t, k.minFac, hr, ?_⟩
  calc m ^ k = m ^ (k.minFac * t) := by rw [← ht]
    _ = (m ^ t) ^ k.minFac := by rw [← pow_mul, mul_comm]

/-- Two squares never differ by 2. -/
theorem sq_add_two_ne_sq (b c : ℕ) : b ^ 2 + 2 ≠ c ^ 2 := by
  intro h
  have hbc : b < c := by
    by_contra hle
    have : c ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  rcases (show c = b + 1 ∨ b + 2 ≤ c by omega) with rfl | hc
  · ring_nf at h; omega
  · nlinarith

/-- `(b + 1)^r >= b^r + 3` for `r >= 3` and `b >= 1`. -/
theorem succ_pow_ge (b : ℕ) (hb : 1 ≤ b) : ∀ r : ℕ, 3 ≤ r → b ^ r + 3 ≤ (b + 1) ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => nlinarith [pow_pos (show 0 < b by omega) 2]
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    nlinarith [pow_pos (show 0 < b by omega) n]

/-- Two `r`-th powers never differ by 2 when `r >= 3`. -/
theorem pow_add_two_ne_pow (b c r : ℕ) (hr : 3 ≤ r) : b ^ r + 2 ≠ c ^ r := by
  intro h
  rcases Nat.lt_or_ge b c with hbc | hbc
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [zero_pow (by omega), zero_add] at h
      rcases (show c = 1 ∨ 2 ≤ c by omega) with rfl | hc
      · simp at h
      · have : 2 ^ r ≤ c ^ r := Nat.pow_le_pow_left hc r
        have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
        omega
    · have h1 := succ_pow_ge b hb r hr
      have h2 : (b + 1) ^ r ≤ c ^ r := Nat.pow_le_pow_left hbc r
      omega
  · have : c ^ r ≤ b ^ r := Nat.pow_le_pow_left hbc r
    omega

/-- The case analysis on the exponents: if `P >= 3` and `P`, `P + 2` are perfect powers, then
`P = 25`, given H1-H3. -/
theorem diophantine_core (h1 : H1) (h2 : H2) (h3 : H3) (P : ℕ) (hP : 3 ≤ P)
    (hl : ∃ m k : ℕ, 2 ≤ k ∧ P = m ^ k) (hu : ∃ m k : ℕ, 2 ≤ k ∧ P + 2 = m ^ k) : P = 25 := by
  obtain ⟨m, k, hk, hPm⟩ := hl
  obtain ⟨m', k', hk', hPm'⟩ := hu
  obtain ⟨b, r, hr, hb⟩ := pow_eq_pow_prime m k hk
  obtain ⟨b', r', hr', hb'⟩ := pow_eq_pow_prime m' k' hk'
  rw [hb] at hPm
  rw [hb'] at hPm'
  have hb2 : 2 ≤ b := by
    by_contra hlt
    interval_cases b
    · rw [zero_pow hr.ne_zero] at hPm; omega
    · rw [one_pow] at hPm; omega
  by_cases hr2 : r = 2
  · subst hr2
    by_cases hr'2 : r' = 2
    · subst hr'2
      exact absurd (hPm ▸ hPm') (sq_add_two_ne_sq b b')
    by_cases hr'3 : r' = 3
    · subst hr'3
      obtain ⟨hb5, -⟩ := h1 b b' (hPm ▸ hPm')
      rw [hPm, hb5]; norm_num
    · have h5 : 5 ≤ r' := by
        have := hr'.two_le
        rcases (show r' = 4 ∨ 5 ≤ r' by omega) with h4 | h4
        · subst h4; norm_num at hr'
        · exact h4
      exact absurd (hPm ▸ hPm') (h2 b b' r' hr' h5)
  · by_cases hrr : r' = r
    · subst hrr
      have h3r : 3 ≤ r' := by have := hr.two_le; omega
      exact absurd (hPm ▸ hPm') (pow_add_two_ne_pow b b' r' h3r)
    · exact absurd (hPm ▸ hPm') (h3 b b' r r' hr hr2 hr' hrr hb2)

/-- Below 25, the non-perfect-powers are the numbers `>= 2` other than 4, 8, 9 and 16. -/
theorem npp_small (x : ℕ) (hx : x < 25) :
    NPP x ↔ (2 ≤ x ∧ x ≠ 4 ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 16) := by
  constructor
  · rintro ⟨h2, hne⟩
    refine ⟨h2, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> apply hne
    · exact ⟨2, 2, le_refl _, by norm_num⟩
    · exact ⟨2, 3, by norm_num, by norm_num⟩
    · exact ⟨3, 2, le_refl _, by norm_num⟩
    · exact ⟨2, 4, by norm_num, by norm_num⟩
  · rintro ⟨h2, h4, h8, h9, h16⟩
    refine ⟨h2, ?_⟩
    rintro ⟨m, k, hk, rfl⟩
    have hm2 : 2 ≤ m := by
      by_contra hlt
      interval_cases m
      · rw [zero_pow (by omega)] at h2; omega
      · rw [one_pow] at h2; omega
    have hm4 : m ≤ 4 := by
      by_contra hlt
      have e1 : 5 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have e2 : m ^ 2 ≤ m ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    have hk4 : k ≤ 4 := by
      by_contra hlt
      have e1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : 2 ^ k ≤ m ^ k := Nat.pow_le_pow_left hm2 k
      omega
    interval_cases m <;> interval_cases k <;> (revert hx h4 h8 h9 h16; norm_num)

/-- `c 19 = 24`: there are exactly 18 non-perfect-powers below 24. -/
theorem nth_npp_eighteen : Nat.nth NPP 18 = 24 := by
  classical
  have h24 : NPP 24 := (npp_small 24 (by norm_num)).2 (by norm_num)
  have hcount : Nat.count NPP 24 = 18 := by
    rw [Nat.count_eq_card_filter_range]
    rw [Finset.filter_congr (q := fun x => 2 ≤ x ∧ x ≠ 4 ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 16)
      (fun x hx => npp_small x (by simp at hx; omega))]
    decide
  have := Nat.nth_count (p := NPP) h24
  rwa [hcount] at this

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a376562.main := by
  intro h1 h2 h3 i hi hd1 hd2
  obtain ⟨hP3, hl, hu⟩ := two_perfect_powers i hi hd1 hd2
  have hP := diophantine_core h1 h2 h3 (c i + 1) hP3 hl hu
  have hci : Nat.nth NPP (i - 1) = Nat.nth NPP 18 := by
    rw [nth_npp_eighteen]
    have : c i = 24 := by omega
    simpa [c] using this
  have := Nat.nth_injective npp_infinite hci
  omega

end OMA.R_oeis_a376562_R1
