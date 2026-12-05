import OMAStatements.S_oeis_a339247

/-!
# Bitwise complement of primes (OEIS A339247)

Reduces `OMA.S_oeis_a339247.main` (`∀ q, q.Prime → ∃ p, p.Prime ∧ inv p = 2 * q`) by:
1. Proving the exact complement identity `Nat.ofDigits 2 l + Nat.ofDigits 2 (l.map (1 - ·)) = 2 ^ l.length - 1`
   for any binary digit list `l`, yielding `inv p = 2 ^ (Nat.digits 2 p).length - 1 - p`.
2. Unconditionally resolving `q = 2` (`p = 11`), `q = 5` (`p = 53`), `q = 7` (`p = 17`),
   and `q = 11` (`p = 41`).
3. Splitting the remaining primes into `q % 3 = 1` with `13 ≤ q` (`H1`) and `q % 3 ≠ 1` with
   `q = 3 ∨ 13 ≤ q` (`H2`).
-/

namespace OMA.R_oeis_a339247_R1

open OMA.S_oeis_a339247

private lemma ofDigits_add_complement (l : List ℕ) (hl : ∀ d ∈ l, d < 2) :
    Nat.ofDigits 2 l + Nat.ofDigits 2 (l.map fun d => 1 - d) = 2 ^ l.length - 1 := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d l ih =>
    have hd : d < 2 := hl d (by simp)
    have hl' : ∀ x ∈ l, x < 2 := fun x hx => hl x (by simp [hx])
    have ih' := ih hl'
    have hpow : 1 ≤ 2 ^ l.length := Nat.pow_pos (by decide)
    simp only [List.map_cons, Nat.ofDigits, Nat.cast_id, List.length_cons, pow_succ']
    omega

private lemma inv_eq_sub (p : ℕ) :
    inv p = 2 ^ (Nat.digits 2 p).length - 1 - p := by
  have h := ofDigits_add_complement (Nat.digits 2 p) (fun d hd => Nat.digits_lt_base (by decide) hd)
  rw [Nat.ofDigits_digits 2 p] at h
  rw [inv]
  omega

/-- Primes `q ≡ 1 (mod 3)` with `13 ≤ q`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 3 = 1 → 13 ≤ q → ∃ p : ℕ, p.Prime ∧ inv p = 2 * q

/-- Primes `q ≢ 1 (mod 3)` with `q = 3 ∨ 13 ≤ q`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q % 3 ≠ 1 → (q = 3 ∨ 13 ≤ q) → ∃ p : ℕ, p.Prime ∧ inv p = 2 * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339247.main := by
  intro h1 h2 q hq
  by_cases hq2 : q = 2
  · subst hq2
    refine ⟨11, by decide, ?_⟩
    rw [inv_eq_sub]
    decide
  · by_cases hq5 : q = 5
    · subst hq5
      refine ⟨53, by decide, ?_⟩
      rw [inv_eq_sub]
      decide
    · by_cases hq7 : q = 7
      · subst hq7
        refine ⟨17, by decide, ?_⟩
        rw [inv_eq_sub]
        decide
      · by_cases hq11 : q = 11
        · subst hq11
          refine ⟨41, by decide, ?_⟩
          rw [inv_eq_sub]
          decide
        · by_cases hq3 : q = 3
          · exact h2 q hq (by omega) (Or.inl hq3)
          · have h13 : 13 ≤ q := by
              by_contra hlt; have hlt13 : q < 13 := by omega
              interval_cases q <;> first | omega | (norm_num at hq)
            by_cases hm : q % 3 = 1
            · exact h1 q hq hm h13
            · exact h2 q hq hm (Or.inr h13)

end OMA.R_oeis_a339247_R1
