import OMAStatements.S_oeis_a338263
import Mathlib

-- Reduction oeis-a338263.R1 of A338263: 2w^2 + x^2 + y^2 + z^2 with w(3x + 7y + 10z) a square, and the pair variants.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A338263 to `m` and `4 m` with `m ≡ 7 (mod 8)`
Credit: @loopstudioapp

Taking `w = 0` makes every product `0` and `w` a square, so every sum of three squares works,
in both parts. Multiplying all four variables by 4 multiplies each product by 16 and `w` by 16,
so a representation of `m` gives one of `16 m`. Writing `n = 16^a m` with `16 ∤ m`, the numbers
left are `m ≡ 7 (mod 8)` and `4 m` with `m ≡ 7 (mod 8)` (for `4 m` with `m % 8 ≠ 7`, double a
three-square representation).
H1 is the needed part of Legendre's three-square theorem (true, but not in Mathlib).
H2 and H3 are the open cores of the two parts.
-/

namespace OMA.R_oeis_a338263_R1

/-- Legendre's three-square theorem for `n` with `4 ∤ n` and `n % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- Part 1 for `m` and `4 m` with `m ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 8 = 7 → ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ w x y z : ℕ, t = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

/-- Part 2 for `m` and `4 m` with `m ≡ 7 (mod 8)`. -/
def H3 : Prop :=
  ∀ ab ∈ OMA.S_oeis_a338263.pairs, ∀ m : ℕ, m % 8 = 7 → ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ w x y z : ℕ, t = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (ab.1 * x + ab.2 * y))

theorem reduce16 (P : ℕ → Prop) (h1 : H1) (h0 : P 0) (hs : ∀ n, P n → P (16 * n))
    (h3 : ∀ a b c : ℕ, P (a ^ 2 + b ^ 2 + c ^ 2)) (h7 : ∀ m, m % 8 = 7 → P m ∧ P (4 * m)) :
    ∀ n, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h16 : 16 ∣ n
    · obtain ⟨k, rfl⟩ := h16
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simpa using h0
      · exact hs k (ih k (by omega))
    · by_cases h4 : 4 ∣ n
      · obtain ⟨k, rfl⟩ := h4
        have hk4 : ¬ 4 ∣ k := by omega
        by_cases h7k : k % 8 = 7
        · exact (h7 k h7k).2
        · obtain ⟨a, b, c, h⟩ := h1 k hk4 h7k
          have e : 4 * k = (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 := by rw [h]; ring
          rw [e]; exact h3 _ _ _
      · by_cases h7n : n % 8 = 7
        · exact (h7 n h7n).1
        · obtain ⟨a, b, c, h⟩ := h1 n h4 h7n
          rw [h]; exact h3 a b c

theorem sq4 {w : ℕ} (h : IsSquare w) : IsSquare (4 * w) := by
  obtain ⟨r, rfl⟩ := h; exact ⟨2 * r, by ring⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a338263.main := by
  intro h1 h2 h3
  refine ⟨reduce16 _ h1 ⟨0, 0, 0, 0, by simp, ⟨0, by simp⟩, Or.inl ⟨0, by simp⟩⟩ ?_ ?_ ?_,
    fun ab hab => reduce16 _ h1 ⟨0, 0, 0, 0, by simp, ⟨0, by simp⟩⟩ ?_ ?_ ?_⟩
  · rintro n ⟨w, x, y, z, hn, ⟨r, hr⟩, hsq⟩
    refine ⟨4 * w, 4 * x, 4 * y, 4 * z, by rw [hn]; ring, ⟨4 * r, ?_⟩, ?_⟩
    · have e : 4 * w * (3 * (4 * x) + 7 * (4 * y) + 10 * (4 * z)) =
          16 * (w * (3 * x + 7 * y + 10 * z)) := by ring
      rw [e, hr]; ring
    · rcases hsq with h | h | h | h
      · exact Or.inl (sq4 h)
      · exact Or.inr (Or.inl (sq4 h))
      · exact Or.inr (Or.inr (Or.inl (sq4 h)))
      · exact Or.inr (Or.inr (Or.inr (sq4 h)))
  · intro a b c
    exact ⟨0, a, b, c, by ring, ⟨0, by simp⟩, Or.inl ⟨0, by simp⟩⟩
  · intro m hm
    exact ⟨h2 m hm m (by simp), h2 m hm (4 * m) (by simp)⟩
  · rintro n ⟨w, x, y, z, hn, ⟨r, hr⟩⟩
    refine ⟨4 * w, 4 * x, 4 * y, 4 * z, by rw [hn]; ring, ⟨4 * r, ?_⟩⟩
    have e : 4 * w * (ab.1 * (4 * x) + ab.2 * (4 * y)) = 16 * (w * (ab.1 * x + ab.2 * y)) := by ring
    rw [e, hr]; ring
  · intro a b c
    exact ⟨0, a, b, c, by ring, ⟨0, by simp⟩⟩
  · intro m hm
    exact ⟨h3 ab hab m hm m (by simp), h3 ab hab m hm (4 * m) (by simp)⟩

end OMA.R_oeis_a338263_R1
