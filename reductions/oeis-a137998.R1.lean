import OMAStatements.S_oeis_a137998

-- Reduction oeis-a137998.R1 of A137998: Least k such that floor(16^n / 10^k) = 1, 2, 4 or 8 (mod 10), or zero if no such k exists.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The last five decimal digits of `16 ^ n` only depend on `n` modulo `625` once `n ≥ 2`:
`16 ^ 2 = 256` is divisible by `2 ^ 5`, and `16 ^ 625 ≡ 1 (mod 5 ^ 5)`, so
`256 * 16 ^ 625 ≡ 256 (mod 10 ^ 5)`.

Checking the `625` residue classes once shows that for `517` of them one of the last five
digits of `16 ^ n` is `1`, `2`, `4` or `8`. All `n` in those classes (and `n = 1`) are proved
below. The `108` classes left over are the hypotheses:

* `H1`: the class `n ≡ 4 (mod 625)`, which holds the exception `16 ^ 4 = 65536`; there the
  last five digits are always `65536`.
* `H2`: the other `107` classes.
-/

namespace OMA.R_oeis_a137998_R1

/-- The class of the exception: `n ≡ 4 (mod 625)`, `n ≠ 4` (last five digits `65536`). -/
def H1 : Prop := ∀ n : ℕ, n % 625 = 4 → n ≠ 4 →
    ∃ k : ℕ, (16 ^ n / 10 ^ k) % 10 = 1 ∨ (16 ^ n / 10 ^ k) % 10 = 2 ∨
      (16 ^ n / 10 ^ k) % 10 = 4 ∨ (16 ^ n / 10 ^ k) % 10 = 8

/-- The other `107` classes modulo `625` whose last five digits avoid `1, 2, 4, 8`. -/
def H2 : Prop := ∀ n : ℕ, n % 625 ∈ ([0, 9, 24, 25, 47, 49, 53, 54, 64, 72, 75, 79, 80, 89,
    97, 100, 109, 115, 118, 134, 135, 137, 139, 143, 149, 153, 160, 162, 164, 168, 172, 179,
    185, 200, 210, 214, 225, 229, 243, 247, 250, 259, 262, 265, 268, 275, 299, 303, 304, 305,
    310, 314, 318, 322, 325, 329, 330, 335, 339, 347, 350, 359, 365, 368, 379, 385, 387, 389,
    393, 399, 403, 410, 418, 422, 428, 435, 439, 447, 450, 454, 455, 460, 464, 475, 490, 509,
    512, 515, 518, 524, 537, 539, 547, 553, 554, 555, 560, 564, 568, 572, 579, 580, 585, 604,
    615, 618, 622] : List ℕ) →
    ∃ k : ℕ, (16 ^ n / 10 ^ k) % 10 = 1 ∨ (16 ^ n / 10 ^ k) % 10 = 2 ∨
      (16 ^ n / 10 ^ k) % 10 = 4 ∨ (16 ^ n / 10 ^ k) % 10 = 8

/-- One period step for the last five digits. -/
lemma per (m : ℕ) : 16 ^ (m + 625 + 2) % 100000 = 16 ^ (m + 2) % 100000 := by
  have h : 16 ^ 625 * 256 % 100000 = 256 := by decide +kernel
  have e1 : 16 ^ (m + 625 + 2) = 16 ^ m * (16 ^ 625 * 256) := by
    rw [pow_add, pow_add, mul_assoc, show (16 : ℕ) ^ 2 = 256 by norm_num]
  have e2 : 16 ^ (m + 2) = 16 ^ m * 256 := by
    rw [pow_add, show (16 : ℕ) ^ 2 = 256 by norm_num]
  rw [e1, e2, Nat.mul_mod, h]
  conv_rhs => rw [Nat.mul_mod]

/-- The last five digits of `16 ^ (m + 2)` depend only on `m % 625`. -/
lemma per_all (m : ℕ) : 16 ^ (m + 2) % 100000 = 16 ^ (m % 625 + 2) % 100000 := by
  have key : ∀ q r : ℕ, 16 ^ (r + 625 * q + 2) % 100000 = 16 ^ (r + 2) % 100000 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + 625 * (q + 1) + 2 = r + 625 * q + 625 + 2 by ring, per, ih]
  have h := key (m / 625) (m % 625)
  rw [Nat.mod_add_div] at h
  exact h

/-- A digit at position `k < 5` is read off the last five digits. -/
lemma digit_low (a k : ℕ) (hk : k < 5) : a / 10 ^ k % 10 = a % 100000 / 10 ^ k % 10 := by
  have hd : 10 ^ k * 10 ∣ 100000 := by interval_cases k <;> norm_num
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (a % 100000),
    Nat.mod_mod_of_dvd _ hd]

/-- The finite check over one period. -/
lemma check : ∀ r < 625, (r + 2) % 625 ∈ ([4, 0, 9, 24, 25, 47, 49, 53, 54, 64, 72, 75, 79,
    80, 89, 97, 100, 109, 115, 118, 134, 135, 137, 139, 143, 149, 153, 160, 162, 164, 168, 172,
    179, 185, 200, 210, 214, 225, 229, 243, 247, 250, 259, 262, 265, 268, 275, 299, 303, 304,
    305, 310, 314, 318, 322, 325, 329, 330, 335, 339, 347, 350, 359, 365, 368, 379, 385, 387,
    389, 393, 399, 403, 410, 418, 422, 428, 435, 439, 447, 450, 454, 455, 460, 464, 475, 490,
    509, 512, 515, 518, 524, 537, 539, 547, 553, 554, 555, 560, 564, 568, 572, 579, 580, 585,
    604, 615, 618, 622] : List ℕ) ∨
    ∃ k < 5, (16 ^ (r + 2) % 100000 / 10 ^ k % 10 = 1 ∨ 16 ^ (r + 2) % 100000 / 10 ^ k % 10 = 2 ∨
      16 ^ (r + 2) % 100000 / 10 ^ k % 10 = 4 ∨ 16 ^ (r + 2) % 100000 / 10 ^ k % 10 = 8) := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137998.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · interval_cases n
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  by_cases h4 : n % 625 = 4
  · exact h1 n h4 hn
  by_cases hL : n % 625 ∈ ([0, 9, 24, 25, 47, 49, 53, 54, 64, 72, 75, 79, 80, 89,
    97, 100, 109, 115, 118, 134, 135, 137, 139, 143, 149, 153, 160, 162, 164, 168, 172, 179,
    185, 200, 210, 214, 225, 229, 243, 247, 250, 259, 262, 265, 268, 275, 299, 303, 304, 305,
    310, 314, 318, 322, 325, 329, 330, 335, 339, 347, 350, 359, 365, 368, 379, 385, 387, 389,
    393, 399, 403, 410, 418, 422, 428, 435, 439, 447, 450, 454, 455, 460, 464, 475, 490, 509,
    512, 515, 518, 524, 537, 539, 547, 553, 554, 555, 560, 564, 568, 572, 579, 580, 585, 604,
    615, 618, 622] : List ℕ)
  · exact h2 n hL
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hr := check (m % 625) (Nat.mod_lt _ (by norm_num))
  have hmod : (m % 625 + 2) % 625 = (m + 2) % 625 := by omega
  rw [hmod] at hr
  rcases hr with hb | ⟨k, hk, hd⟩
  · rcases List.mem_cons.mp hb with hb | hb
    · exact absurd hb h4
    · exact absurd hb hL
  · refine ⟨k, ?_⟩
    rw [digit_low (16 ^ (m + 2)) k hk, per_all m]
    exact hd

end OMA.R_oeis_a137998_R1
