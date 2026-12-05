import OMAStatements.S_oeis_a275471

/-!
# Reduction of A275471 (the exception `449`, and scaling by `4`)

The set of representations is finite (every coordinate is at most `n`), so `0 < a n` is the
existence of one representation. A finite check (`k < 5`, `x, y, z < 22`) shows that `449` has
none. A representation `(k, x, y, z)` of `m` gives `(k + 1, x, y, 2z)` of `4m`, and
`1796 = 4 · 449` is `1 + 7^2 + 15^2 + 39^2`. So by induction only `4 ∤ n` is left, split into
odd `n` and `n ≡ 2 (mod 4)`.
-/

namespace OMA.R_oeis_a275471_R1

open OMA.S_oeis_a275471

/-- Odd `n ≠ 449` have a representation. -/
def H1 : Prop := ∀ n : ℕ, n % 2 = 1 → n ≠ 449 → ∃ k x y z : ℕ, P n k x y z

/-- `n ≡ 2 (mod 4)` have a representation. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 2 → ∃ k x y z : ℕ, P n k x y z

theorem chk449 : ∀ k < 5, ∀ x < 22, ∀ y < 22, ∀ z < 22, x % 2 = y % 2 →
    4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 ≠ 449 := by decide +kernel

theorem lt_of_sq (n B v : ℕ) (hB : n < B ^ 2) (hv : v ^ 2 ≤ n) : v < B := by
  by_contra h; push Not at h
  have : B ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left h 2
  omega

theorem none_449 (k x y z : ℕ) (hP : P 449 k x y z) : False := by
  obtain ⟨-, hxy, he⟩ := hP
  have h1 : 1 + x ^ 2 + y ^ 2 ≤ 4 ^ k * (1 + x ^ 2 + y ^ 2) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have h2 : 4 ^ k ≤ 4 ^ k * (1 + x ^ 2 + y ^ 2) := Nat.le_mul_of_pos_right _ (by positivity)
  have hk : k < 5 := by
    by_contra h; push Not at h
    have : 4 ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) h
    omega
  exact chk449 k hk x (lt_of_sq 449 22 x (by norm_num) (by omega))
    y (lt_of_sq 449 22 y (by norm_num) (by omega)) z (lt_of_sq 449 22 z (by norm_num) (by omega))
    hxy he

theorem up (m k x y z : ℕ) (hP : P m k x y z) : P (4 * m) (k + 1) x y (2 * z) := by
  obtain ⟨h1, h2, he⟩ := hP
  exact ⟨h1, h2, by rw [← he]; ring⟩

theorem pos_iff (n : ℕ) : 0 < a n ↔ ∃ k x y z : ℕ, P n k x y z := by
  have hfin : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    refine Set.Finite.subset (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
      Finset.range (n + 1) ×ˢ Finset.range (n + 1) : Finset (ℕ × ℕ × ℕ × ℕ)).finite_toSet ?_
    rintro ⟨k, x, y, z⟩ ⟨-, -, he⟩
    dsimp only at he
    have h1 : 1 + x ^ 2 + y ^ 2 ≤ 4 ^ k * (1 + x ^ 2 + y ^ 2) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : 4 ^ k ≤ 4 ^ k * (1 + x ^ 2 + y ^ 2) := Nat.le_mul_of_pos_right _ (by positivity)
    have hk : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
    have hx := Nat.le_self_pow two_ne_zero x
    have hy := Nat.le_self_pow two_ne_zero y
    have hz := Nat.le_self_pow two_ne_zero z
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  unfold a
  rw [Set.ncard_pos hfin]
  constructor
  · rintro ⟨⟨k, x, y, z⟩, h⟩; exact ⟨k, x, y, z, h⟩
  · rintro ⟨k, x, y, z, h⟩; exact ⟨⟨k, x, y, z⟩, h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275471.main := by
  intro h1 h2 n hn
  rw [pos_iff]
  constructor
  · rintro ⟨k, x, y, z, hP⟩ rfl
    exact none_449 k x y z hP
  · intro h449
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h4 : n % 4 = 0
      · obtain ⟨m, rfl⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero h4
        by_cases hm : m = 449
        · subst hm
          exact ⟨0, 7, 15, 39, by norm_num, by norm_num, by norm_num⟩
        · obtain ⟨k, x, y, z, hP⟩ := ih m (by omega) (by omega) hm
          exact ⟨_, _, _, _, up m k x y z hP⟩
      · rcases (by omega : n % 2 = 1 ∨ n % 4 = 2) with h | h
        · exact h1 n h h449
        · exact h2 n h

end OMA.R_oeis_a275471_R1
