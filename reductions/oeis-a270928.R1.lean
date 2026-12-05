import OMAStatements.S_oeis_a270928

/-!
# Reduction of A270928 (the exception `225`)

If `x (x - 1)/2 + y (y - 1)/2 + z (z - 1)/2 = 225` then `x, y, z < 23`. A finite check over these
ranges, with primality below `23` replaced by membership in `{2, 3, 5, 7, 11, 13, 17, 19}`, shows
that no such triple (in any order) has a prime entry. So `225` is not representable.
What is left is that every other `n ≥ 1` is representable, split by parity.
-/

namespace OMA.R_oeis_a270928_R1

open OMA.S_oeis_a270928

/-- Odd `n ≠ 225` are representable. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → n ≠ 225 → IsRepresentable n

/-- Even `n ≥ 2` are representable. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → IsRepresentable n

theorem chk225 : ∀ x < 23, ∀ y < 23, ∀ z < 23,
    x * (x - 1) / 2 + y * (y - 1) / 2 + z * (z - 1) / 2 = 225 →
    x ∉ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by decide +kernel

theorem small_prime (x : ℕ) (hx : x < 23) (hp : x.Prime) :
    x ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
  interval_cases x <;> first | (simp; done) | (exfalso; norm_num at hp)

theorem lt23 (v s : ℕ) (h : v * (v - 1) / 2 ≤ s) (hs : s = 225) : v < 23 := by
  by_contra hv; push Not at hv
  have : 22 ≤ v - 1 := by omega
  have : 23 * 22 ≤ v * (v - 1) := Nat.mul_le_mul hv this
  omega

theorem not_225 : ¬ IsRepresentable 225 := by
  rintro ⟨x, y, z, hx0, hxy, hyz, hp, he⟩
  have hx := lt23 x 225 (by omega) rfl
  have hy := lt23 y 225 (by omega) rfl
  have hz := lt23 z 225 (by omega) rfl
  rcases hp with h | h | h
  · exact chk225 x hx y hy z hz he (small_prime x hx h)
  · exact chk225 y hy x hx z hz (by omega) (small_prime y hy h)
  · exact chk225 z hz x hx y hy (by omega) (small_prime z hz h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270928.main := by
  intro h1 h2 n hn
  constructor
  · rintro h rfl; exact not_225 h
  · intro h
    rcases Nat.even_or_odd n with he | ho
    · exact h2 n (by obtain ⟨j, hj⟩ := he; omega) he
    · exact h1 n hn ho h

end OMA.R_oeis_a270928_R1
