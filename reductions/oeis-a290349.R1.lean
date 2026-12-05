import OMAStatements.S_oeis_a290349

-- Reduction oeis-a290349.R1 of OEIS A290349: least multiplier making n times it a congruent number
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A290349: values in `{1, 2, 3, 5}` from congruent numbers in the classes `5, 6, 7 (mod 8)`

* `H1`: every squarefree `n ≡ 5 (mod 8)` is a congruent number.
* `H2`: every squarefree `n ≡ 6 (mod 8)` is a congruent number.
* `H3`: every squarefree `n ≡ 7 (mod 8)` is a congruent number.

These are the three residue classes in which every squarefree number is expected to be congruent
(the statement file notes that the claim is conditional on the Birch and Swinnerton-Dyer
conjecture); they say nothing about multipliers or about `sInf`.

The reduction proves the rest:
* scaling: if `m` is congruent then so is `m d²` (`cong_up`), and if `4 n` is congruent then so
  is `n` (`cong_four`);
* for squarefree `s` one of `s, 2 s, 3 s, 5 s` is congruent (`sqfree_case`): `s` is not divisible
  by `4`; if `s ≡ 5, 6, 7` use `s`; if `s ≡ 3` then `2 s ≡ 6` is squarefree; if `s ≡ 2` then
  `3 s ≡ 6` is squarefree, or `s = 3 t` with `t ≡ 6` and `3 s = t · 3²`; if `s ≡ 1` then `5 s ≡ 5`
  is squarefree, or `s = 5 t` with `t ≡ 5` and `5 s = t · 5²`;
* a general `n = b² s` inherits the multiplier of its squarefree part `s`;
* the least multiplier is then at most `5`, at least `1`, and it is not `4`, because `4 n`
  congruent forces `n` congruent.
-/

namespace OMA.R_oeis_a290349_R1

open OMA.S_oeis_a290349

/-- Squarefree numbers `≡ 5 (mod 8)` are congruent. -/
def H1 : Prop := ∀ n : ℕ, Squarefree n → n % 8 = 5 → IsCongruent n

/-- Squarefree numbers `≡ 6 (mod 8)` are congruent. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → n % 8 = 6 → IsCongruent n

/-- Squarefree numbers `≡ 7 (mod 8)` are congruent. -/
def H3 : Prop := ∀ n : ℕ, Squarefree n → n % 8 = 7 → IsCongruent n

/-- Scaling a right triangle by `d` multiplies its area by `d²`. -/
lemma cong_up {m d : ℕ} (hd : 0 < d) (h : IsCongruent m) : IsCongruent (m * d ^ 2) := by
  obtain ⟨hm, x, y, z, hx, hy, hxyz, harea⟩ := h
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  refine ⟨Nat.mul_pos hm (pow_pos hd 2), x * d, y * d, z * d, mul_pos hx hd', mul_pos hy hd',
    ?_, ?_⟩
  · have e : (x * d) ^ 2 + (y * d) ^ 2 = (x ^ 2 + y ^ 2) * (d : ℚ) ^ 2 := by ring
    rw [e, hxyz]
    ring
  · push_cast
    rw [← harea]
    ring

/-- Halving a right triangle divides its area by `4`. -/
lemma cong_four {n : ℕ} (h : IsCongruent (4 * n)) : IsCongruent n := by
  obtain ⟨hm, x, y, z, hx, hy, hxyz, harea⟩ := h
  refine ⟨by omega, x / 2, y / 2, z / 2, div_pos hx (by norm_num), div_pos hy (by norm_num),
    ?_, ?_⟩
  · have e : (x / 2) ^ 2 + (y / 2) ^ 2 = (x ^ 2 + y ^ 2) / 4 := by ring
    rw [e, hxyz]
    ring
  · have e : x / 2 * (y / 2) / 2 = (x * y / 2) / 4 := by ring
    rw [e, harea]
    push_cast
    ring

/-- For squarefree `s`, one of `s, 2 s, 3 s, 5 s` is congruent. -/
lemma sqfree_case (h1 : H1) (h2 : H2) (h3 : H3) (s : ℕ) (hs : Squarefree s) :
    IsCongruent (1 * s) ∨ IsCongruent (2 * s) ∨ IsCongruent (3 * s) ∨ IsCongruent (5 * s) := by
  have h4 : ¬ 4 ∣ s := by
    intro h
    have h22 : 2 * 2 ∣ s := h
    have hu := hs 2 h22
    rw [Nat.isUnit_iff] at hu
    omega
  have hcases : s % 8 = 1 ∨ s % 8 = 2 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 6 ∨ s % 8 = 7 := by
    omega
  rcases hcases with c | c | c | c | c | c
  · -- `s ≡ 1`: use `5 s`
    right; right; right
    by_cases h5 : 5 ∣ s
    · obtain ⟨t, rfl⟩ := h5
      have ht : Squarefree t := hs.of_mul_right
      have hc := cong_up (d := 5) (by norm_num) (h1 t ht (by omega))
      have e : 5 * (5 * t) = t * 5 ^ 2 := by ring
      rw [e]
      exact hc
    · have hc : Nat.Coprime 5 s := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5
      have hsq : Squarefree (5 * s) :=
        (Nat.squarefree_mul hc).mpr ⟨Nat.prime_five.prime.squarefree, hs⟩
      exact h1 _ hsq (by omega)
  · -- `s ≡ 2`: use `3 s`
    right; right; left
    by_cases h3' : 3 ∣ s
    · obtain ⟨t, rfl⟩ := h3'
      have ht : Squarefree t := hs.of_mul_right
      have hc := cong_up (d := 3) (by norm_num) (h2 t ht (by omega))
      have e : 3 * (3 * t) = t * 3 ^ 2 := by ring
      rw [e]
      exact hc
    · have hc : Nat.Coprime 3 s := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3'
      have hsq : Squarefree (3 * s) :=
        (Nat.squarefree_mul hc).mpr ⟨Nat.prime_three.prime.squarefree, hs⟩
      exact h2 _ hsq (by omega)
  · -- `s ≡ 3`: use `2 s`
    right; left
    have h2' : ¬ 2 ∣ s := by omega
    have hc : Nat.Coprime 2 s := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2'
    have hsq : Squarefree (2 * s) :=
      (Nat.squarefree_mul hc).mpr ⟨Nat.prime_two.prime.squarefree, hs⟩
    exact h2 _ hsq (by omega)
  · left
    rw [one_mul]
    exact h1 s hs c
  · left
    rw [one_mul]
    exact h2 s hs c
  · left
    rw [one_mul]
    exact h3 s hs c

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a290349.main := by
  intro h1 h2 h3 n hn
  -- a multiplier in `{1, 2, 3, 5}` exists
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ IsCongruent (k * n) := by
    obtain ⟨s, b, hbs, hs⟩ := Nat.sq_mul_squarefree n
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0
        simp at hbs
        omega
      · exact h0
    have key : ∀ k : ℕ, IsCongruent (k * s) → IsCongruent (k * n) := by
      intro k hk
      have := cong_up hb hk
      have e : k * n = k * s * b ^ 2 := by
        rw [← hbs]
        ring
      rw [e]
      exact this
    rcases sqfree_case h1 h2 h3 s hs with c | c | c | c
    · exact ⟨1, by norm_num, by norm_num, key 1 c⟩
    · exact ⟨2, by norm_num, by norm_num, key 2 c⟩
    · exact ⟨3, by norm_num, by norm_num, key 3 c⟩
    · exact ⟨5, by norm_num, by norm_num, key 5 c⟩
  obtain ⟨k, hk1, hk5, hk⟩ := hex
  have hmem : k ∈ {k : ℕ | 1 ≤ k ∧ IsCongruent (k * n)} := ⟨hk1, hk⟩
  have hle : a n ≤ k := Nat.sInf_le hmem
  obtain ⟨ha1, hac⟩ : a n ∈ {k : ℕ | 1 ≤ k ∧ IsCongruent (k * n)} := Nat.sInf_mem ⟨k, hmem⟩
  have hne4 : a n ≠ 4 := by
    intro h4
    rw [h4] at hac
    have h1n : IsCongruent (1 * n) := by
      rw [one_mul]
      exact cong_four hac
    have : a n ≤ 1 := Nat.sInf_le ⟨le_refl 1, h1n⟩
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end OMA.R_oeis_a290349_R1
