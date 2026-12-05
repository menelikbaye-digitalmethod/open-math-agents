import OMAStatements.S_oeis_a268507
import Mathlib

-- Reduction oeis-a268507.R1 of A268507: taking x = 0 makes the square condition automatic,
-- so the problem reduces to three squares (Legendre, H1) plus the residue class 7 mod 8 (H2);
-- multiples of 4 are handled by scaling a solution for n / 4.
-- Credit: @PieLord757
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a268507_R1

/-- Legendre three-square theorem, the part needed here. -/
def H1 : Prop := ∀ n : ℕ, n % 4 ≠ 0 → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- The conjecture for `n` congruent to 7 mod 8. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 7 → ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)

lemma zero_rep (w y z : ℕ) (hw : 0 < w) (hyz : y ≤ z) :
    ∃ w' x y' z' : ℕ, 0 < w' ∧ x ≤ w' ∧ x ≤ y' ∧ y' ≤ z' ∧
      w ^ 2 + y ^ 2 + z ^ 2 = w' ^ 2 + x ^ 2 + y' ^ 2 + z' ^ 2 ∧
      IsSquare (x ^ 2 * y' ^ 2 + y' ^ 2 * z' ^ 2 + z' ^ 2 * x ^ 2) :=
  ⟨w, 0, y, z, hw, Nat.zero_le _, Nat.zero_le _, hyz, by ring, ⟨y * z, by ring⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268507.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_cases h4 : n % 4 = 0
  · obtain ⟨m, rfl⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero h4
    have hm : 0 < m := by omega
    obtain ⟨w, x, y, z, hw, hxw, hxy, hyz, he, r, hr⟩ := ih m (by omega) hm
    refine ⟨2 * w, 2 * x, 2 * y, 2 * z, by omega, by omega, by omega, by omega, ?_, ⟨4 * r, ?_⟩⟩
    · rw [he]; ring
    · have : (2 * x) ^ 2 * (2 * y) ^ 2 + (2 * y) ^ 2 * (2 * z) ^ 2 + (2 * z) ^ 2 * (2 * x) ^ 2
          = 16 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) := by ring
      rw [this, hr]; ring
  by_cases h7 : n % 8 = 7
  · exact h2 n h7
  obtain ⟨a, b, c, rfl⟩ := h1 n h4 h7
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have hc : 0 < c := by
        rcases Nat.eq_zero_or_pos c with hc | hc
        · subst hc; simp at hn
        · exact hc
      obtain ⟨w', x, y', z', h⟩ := zero_rep c 0 0 hc le_rfl
      exact ⟨w', x, y', z', h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [← h.2.2.2.2.1]; ring,
        h.2.2.2.2.2⟩
    · obtain ⟨w', x, y', z', h⟩ := zero_rep b 0 c hb (Nat.zero_le _)
      exact ⟨w', x, y', z', h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [← h.2.2.2.2.1]; ring,
        h.2.2.2.2.2⟩
  · rcases le_total b c with hbc | hbc
    · exact zero_rep a b c ha hbc
    · obtain ⟨w', x, y', z', h⟩ := zero_rep a c b ha hbc
      exact ⟨w', x, y', z', h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [← h.2.2.2.2.1]; ring,
        h.2.2.2.2.2⟩

end OMA.R_oeis_a268507_R1
