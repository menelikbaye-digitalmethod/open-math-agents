import OMAReductions.R_oeis_a223733_R1

-- Reduction oeis-a223733.R1.H3.R1 of step oeis-a223733.R1.H3
-- Credit: @loopstudioapp

/-!
# No term above 4000 with `n ≡ 0, 4, 7 (mod 8)`

Squares are `0, 1, 4 (mod 8)`, and an odd square is `1 (mod 8)`. So a sum of three squares is
never `7 (mod 8)`, and if it is `0` or `4 (mod 8)` all three numbers are even, so they share
the factor 2. Hence `reps n` is empty for `n % 8 ∈ {0, 4, 7}` and such `n` are not terms.
This file proves that and leaves the other residues mod 8 (where a term needs exactly two representations) as three hypotheses:

* `H1`: `n ≡ 3 (mod 8)`.
* `H2`: `n ≡ 1 or 5 (mod 8)`.
* `H3`: `n ≡ 2 or 6 (mod 8)`.
-/

namespace OMA.R_oeis_a223733_R1_H3_R1

open OMA.S_oeis_a223733

/-- Terms above 4000 that are `3 (mod 8)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n % 8 = 3 → ¬ IsTerm n

/-- Terms above 4000 that are `1 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → n % 4 = 1 → ¬ IsTerm n

/-- Terms above 4000 that are `2 (mod 4)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 4000 < n → n % 4 = 2 → ¬ IsTerm n

lemma sq8 (x : ℕ) : (x % 2 = 0 ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) ∨ (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  have e : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
  have e2 : x % 2 = (x % 8) % 2 := (Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 8)).symm
  rw [e, e2]
  have h : x % 8 < 8 := Nat.mod_lt x (by norm_num)
  generalize x % 8 = r at h ⊢
  interval_cases r <;> simp

lemma not_term (n : ℕ) (h : n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = 7) : ¬ IsTerm n := by
  intro hT
  have he : reps n = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun t hm => ?_
    obtain ⟨-, -, -, hsum, hg⟩ := hm
    rcases sq8 t.1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases sq8 t.2.1 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases sq8 t.2.2 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> try omega
    have d : 2 ∣ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero a1) (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero b1)
        (Nat.dvd_of_mod_eq_zero c1))
    rw [hg] at d
    omega
  have h2 := hT.2
  rw [he, Set.encard_empty] at h2
  exact absurd h2 (by decide)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a223733_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a223733_R1.H3
  intro n hn
  have : n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = 7 ∨ n % 8 = 3 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
  rcases this with h | h | h | h | h | h
  · exact not_term n (Or.inl h)
  · exact not_term n (Or.inr (Or.inl h))
  · exact not_term n (Or.inr (Or.inr h))
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h

end OMA.R_oeis_a223733_R1_H3_R1
