import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1
import Mathlib
/-!
# Beal, step `BealConjecture.beal_conjecture.R1.H2.R1.H1`: `A^4 + B^4 = C^p` modulo `16`, `5`, `13`
If `gcd(A, B) > 1`, its least prime factor divides `C^p`, hence `C`. For coprime `A, B` the sum
`A^4 + B^4` lies in `{1, 2}` modulo `16` and modulo `5`, and avoids `{0, 7, 8, 11}` modulo `13`.
* `H1`: `C ≢ 1 (mod 16)`: even `C` gives `8 ∣ C^p`; for odd `C`, `C^p ≡ C` or `C^3 (mod 16)`,
  and cubing permutes the odd residues, so `C^p ≡ 1` forces `C ≡ 1`.
* `H2`: `C^p ≡ 0, 3, 4 (mod 5)`.
* `H3`: `C^p ≡ 0, 7, 8, 11 (mod 13)`.
* `H4`: the remaining coprime cases (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1

/-- `C ≢ 1 (mod 16)`, excluded modulo `16`. -/
def H1 : Prop := ∀ A B C p : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime → A.Coprime B →
    C % 16 ≠ 1 → A ^ 4 + B ^ 4 ≠ C ^ p

/-- `C^p ≡ 0, 3, 4 (mod 5)`, excluded modulo `5`. -/
def H2 : Prop := ∀ A B C p : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime → A.Coprime B →
    (C ^ p % 5 = 0 ∨ C ^ p % 5 = 3 ∨ C ^ p % 5 = 4) → A ^ 4 + B ^ 4 ≠ C ^ p

/-- `C^p ≡ 0, 7, 8, 11 (mod 13)`, excluded modulo `13`. -/
def H3 : Prop := ∀ A B C p : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime → A.Coprime B →
    (C ^ p % 13 = 0 ∨ C ^ p % 13 = 7 ∨ C ^ p % 13 = 8 ∨ C ^ p % 13 = 11) → A ^ 4 + B ^ 4 ≠ C ^ p

/-- The remaining coprime cases. -/
def H4 : Prop := ∀ A B C p : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime → A.Coprime B →
    C % 16 = 1 → ¬ (C ^ p % 5 = 0 ∨ C ^ p % 5 = 3 ∨ C ^ p % 5 = 4) →
    ¬ (C ^ p % 13 = 0 ∨ C ^ p % 13 = 7 ∨ C ^ p % 13 = 8 ∨ C ^ p % 13 = 11) →
    A ^ 4 + B ^ 4 ≠ C ^ p

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 A B C p hA hB hC hp hpp heq
  by_cases hab : A.Coprime B
  · exfalso
    by_cases d1 : C % 16 = 1
    · by_cases d2 : C ^ p % 5 = 0 ∨ C ^ p % 5 = 3 ∨ C ^ p % 5 = 4
      · exact h2 A B C p hA hB hC hp hpp hab d2 heq
      by_cases d3 : C ^ p % 13 = 0 ∨ C ^ p % 13 = 7 ∨ C ^ p % 13 = 8 ∨ C ^ p % 13 = 11
      · exact h3 A B C p hA hB hC hp hpp hab d3 heq
      exact h4 A B C p hA hB hC hp hpp hab d1 d2 d3 heq
    · exact h1 A B C p hA hB hC hp hpp hab d1 heq
  · have hg : Nat.gcd A B ≠ 1 := hab
    refine ⟨(Nat.gcd A B).minFac, Nat.minFac_prime hg,
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left A B),
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right A B), ?_⟩
    have hr := Nat.minFac_prime hg
    apply hr.dvd_of_dvd_pow (n := p)
    rw [← heq]
    exact dvd_add (dvd_pow ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left A B)) (by norm_num))
      (dvd_pow ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right A B)) (by norm_num))

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1
