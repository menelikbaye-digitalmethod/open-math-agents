import OMAReductions.R_Erdos940_erdos_940_variants_three_powerful_R2

-- Reduction Erdos940.erdos_940.variants.three_powerful.R2.H3.R1 of step Erdos940.erdos_940.variants.three_powerful.R2.H3
-- Credit: @kfrancis
--
-- Squares and numbers q^3 * x^2 are 2-full. If s * p^2 is not a sum of three squares then, by
-- Legendre's three-square theorem (H1), it is 4^a * (8b+7); squarefreeness of s forces s = 7 mod 8.
-- For p = 2 the number 8s is a sum of three squares, and for odd p with p not 1 mod 8 the number
-- s * p^3 is; multiplying by p^3 gives three 2-full summands of s * (p^3)^2.
-- Only the tower of a prime p = 1 mod 8 over a kernel s = 7 mod 8 is left (H2): there every
-- s * p^k is 7 mod 8, so no sum of squares and multiples of 8 can reach it.

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1

/-- Legendre's three-square theorem, the existence direction. -/
def H1 : Prop := ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2

/-- The residual tower: a prime `p ≡ 1 (mod 8)` over a squarefree kernel `s ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  let R (x : ℕ) := ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ x = S.sum
  ∀ s p : ℕ, Squarefree s → p.Prime → s % 8 = 7 → p % 8 = 1 → ¬ R (s*p^2) →
    ∃ e : ℕ, R (s*(p^e)^2)

lemma full_cube_sq (q x : ℕ) : Nat.Full 2 (q ^ 3 * x ^ 2) := by
  intro r hr
  obtain ⟨hrp, hd, _⟩ := Nat.mem_primeFactors.mp hr
  rcases hrp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left
      ((pow_dvd_pow_of_dvd (hrp.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow q (by norm_num))) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hrp.dvd_of_dvd_pow h) 2) _

lemma rep3 (c n x y z : ℕ) (h : n = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ c ^ 3 * n = S.sum := by
  refine ⟨c ^ 3 * x ^ 2 ::ₘ c ^ 3 * y ^ 2 ::ₘ c ^ 3 * z ^ 2 ::ₘ 0, by simp, ?_, ?_⟩
  · intro t ht
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact full_cube_sq _ _
  · subst h
    simp only [Multiset.sum_cons, Multiset.sum_zero]
    ring

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H3
  dsimp only at h2 ⊢
  intro s p hs hp hR
  have e2 : (2 : ℕ) ^ 2 = 4 := by norm_num
  -- s * p^2 is of the excluded form
  have key : ∃ a b : ℕ, s * p ^ 2 = 4 ^ a * (8 * b + 7) := by
    by_contra hne
    push_neg at hne
    obtain ⟨x, y, z, h⟩ := h1 _ hne
    obtain ⟨S, hS1, hS2, hS3⟩ := rep3 1 _ x y z h
    exact hR ⟨S, hS1, hS2, by rw [← hS3]; ring⟩
  obtain ⟨a, b, hab⟩ := key
  have hs4 : ¬ 4 ∣ s := by
    rintro ⟨k, hk⟩
    have := hs 2 ⟨k, by omega⟩
    simp at this
  rcases hp.eq_two_or_odd with rfl | hodd
  · -- p = 2
    rw [e2] at hab
    have hs7 : s % 8 = 7 := by
      rcases a with _ | a
      · rw [pow_zero, one_mul] at hab; omega
      · have hs' : s = 4 ^ a * (8 * b + 7) :=
          Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4) (by rw [hab, pow_succ]; ring)
        rcases a with _ | a
        · rw [pow_zero, one_mul] at hs'; omega
        · exact absurd ⟨4 ^ a * (8 * b + 7), by rw [hs', pow_succ]; ring⟩ hs4
    have hne : ∀ a' b' : ℕ, 8 * s ≠ 4 ^ a' * (8 * b' + 7) := by
      intro a' b' h
      rcases a' with _ | _ | a'
      · rw [pow_zero, one_mul] at h; omega
      · rw [zero_add, pow_one] at h; omega
      · obtain ⟨k, hk⟩ : ∃ k, 4 ^ (a' + 1 + 1) * (8 * b' + 7) = 16 * k :=
          ⟨4 ^ a' * (8 * b' + 7), by ring⟩
        rw [hk] at h; omega
    obtain ⟨x, y, z, h⟩ := h1 _ hne
    obtain ⟨S, hS1, hS2, hS3⟩ := rep3 2 _ x y z h
    exact ⟨3, S, hS1, hS2, by rw [← hS3]; ring⟩
  · -- p odd
    have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    have hp2 : p ^ 2 % 8 = 1 := by
      rcases hp8 with h | h | h | h <;> simp [Nat.pow_mod, h]
    have hmod8 : (s * p ^ 2) % 8 = s % 8 := by
      rw [Nat.mul_mod, hp2, mul_one, Nat.mod_mod]
    have hs7 : s % 8 = 7 := by
      rcases a with _ | a
      · rw [pow_zero, one_mul] at hab; omega
      · have h4 : 4 ∣ s * p ^ 2 := ⟨4 ^ a * (8 * b + 7), by rw [hab, pow_succ]; ring⟩
        omega
    by_cases h1p : p % 8 = 1
    · exact h2 s p hs hp hs7 h1p hR
    · have hc : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      have hm : (s * p ^ 3) % 8 = 5 ∨ (s * p ^ 3) % 8 = 3 ∨ (s * p ^ 3) % 8 = 1 := by
        rcases hc with h | h | h
        · left; simp [Nat.mul_mod, Nat.pow_mod, hs7, h]
        · right; left; simp [Nat.mul_mod, Nat.pow_mod, hs7, h]
        · right; right; simp [Nat.mul_mod, Nat.pow_mod, hs7, h]
      have hne : ∀ a' b' : ℕ, s * p ^ 3 ≠ 4 ^ a' * (8 * b' + 7) := by
        intro a' b' h
        rcases a' with _ | a'
        · rw [pow_zero, one_mul] at h; omega
        · have h4 : 4 ∣ s * p ^ 3 := ⟨4 ^ a' * (8 * b' + 7), by rw [h, pow_succ]; ring⟩
          omega
      obtain ⟨x, y, z, h⟩ := h1 _ hne
      obtain ⟨S, hS1, hS2, hS3⟩ := rep3 p _ x y z h
      exact ⟨3, S, hS1, hS2, by rw [← hS3]; ring⟩

end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1
