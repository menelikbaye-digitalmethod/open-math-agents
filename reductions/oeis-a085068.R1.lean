import OMAStatements.S_oeis_a085068
import Mathlib

/-!
Reduction oeis-a085068.R1 of A085068: iterating `x -> (4/3) * ceiling(x)` from a positive
integer `n` always reaches an integer.

Proved here: the residue classes `n ≡ 0, 3, 6 (mod 9)` (one step) and `n ≡ 2, 4 (mod 9)`
(two steps).  What is left are the four classes `n ≡ 1, 5, 7, 8 (mod 9)`, one hypothesis each.
-/

namespace OMA.R_oeis_a085068_R1

/-- The class `n ≡ 1 (mod 9)`. -/
def H1 : Prop := ∀ a : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((9 * a + 1 : ℕ) : ℚ) = (m : ℚ)

/-- The class `n ≡ 5 (mod 9)`. -/
def H2 : Prop := ∀ a : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((9 * a + 5 : ℕ) : ℚ) = (m : ℚ)

/-- The class `n ≡ 7 (mod 9)`. -/
def H3 : Prop := ∀ a : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((9 * a + 7 : ℕ) : ℚ) = (m : ℚ)

/-- The class `n ≡ 8 (mod 9)`. -/
def H4 : Prop := ∀ a : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((9 * a + 8 : ℕ) : ℚ) = (m : ℚ)

lemma step_natCast (n : ℕ) : OMA.S_oeis_a085068.step (n : ℚ) = 4 / 3 * (n : ℚ) := by
  unfold OMA.S_oeis_a085068.step
  rw [Int.ceil_natCast, Int.cast_natCast]

lemma one_step (n : ℕ) : (OMA.S_oeis_a085068.step^[1]) (n : ℚ) = 4 / 3 * (n : ℚ) := by
  rw [Function.iterate_one, step_natCast]

lemma two_steps (n : ℕ) (c : ℤ) (h1 : (c : ℚ) - 1 < 4 / 3 * (n : ℚ))
    (h2 : 4 / 3 * (n : ℚ) ≤ (c : ℚ)) :
    (OMA.S_oeis_a085068.step^[2]) (n : ℚ) = 4 / 3 * (c : ℚ) := by
  have hc : ⌈(4 / 3 * (n : ℚ))⌉ = c := Int.ceil_eq_iff.mpr ⟨h1, h2⟩
  have h : (OMA.S_oeis_a085068.step^[2]) (n : ℚ)
      = OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step (n : ℚ)) := rfl
  rw [h, step_natCast]
  unfold OMA.S_oeis_a085068.step
  rw [hc]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a085068.main := by
  intro h1 h2 h3 h4 n hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 9 ∧ n = 9 * q + r :=
    ⟨n / 9, n % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 9).symm⟩
  interval_cases r
  · refine ⟨1, le_refl _, 12 * q, ?_⟩
    rw [one_step]; push_cast; ring
  · exact h1 q
  · refine ⟨2, by norm_num, 16 * q + 4, ?_⟩
    rw [two_steps _ (12 * q + 3) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, le_refl _, 12 * q + 4, ?_⟩
    rw [one_step]; push_cast; ring
  · refine ⟨2, by norm_num, 16 * q + 8, ?_⟩
    rw [two_steps _ (12 * q + 6) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · exact h2 q
  · refine ⟨1, le_refl _, 12 * q + 8, ?_⟩
    rw [one_step]; push_cast; ring
  · exact h3 q
  · exact h4 q

end OMA.R_oeis_a085068_R1
