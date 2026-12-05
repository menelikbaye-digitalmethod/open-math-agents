import OMAReductions.R_oeis_a282290_R1

-- Credit: @csjune
namespace OMA.R_oeis_a282290_R1_H3_R1

open OMA.S_oeis_a282290

private theorem square_obstruction {v : ℕ} (hv : 1 < v) :
    ¬Squarefree v ↔ ∃ r : ℕ, r.Prime ∧ r ≤ v.sqrt ∧ r ^ 2 ∣ v := by
  constructor
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨r, hr, hd⟩ := h
    exact ⟨r, hr, Nat.le_sqrt.mpr (Nat.le_of_dvd (by omega) hd), by simpa only [sq] using hd⟩
  · rintro ⟨r, hr, _, hd⟩ hs
    exact (Nat.squarefree_iff_prime_squarefree.mp hs r hr) (by simpa only [sq] using hd)

/-- All proper prime powers outside the residue class 1 modulo 4. -/
def H1 : Prop :=
  ∀ u : ℕ, (IsProperPrimePow u ∧ u % 4 ≠ 1) ↔
    (∃ k : ℕ, u = 2 ^ (k + 2)) ∨
    ∃ p j : ℕ, p.Prime ∧ p % 4 = 3 ∧ u = p ^ (2 * j + 3)

/-- At least one admissible shift escapes all prime-square obstructions.
For each shift only primes up to the square root of its complement need testing. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n % 4 = 1 →
    ¬(∀ u : ℕ, u + 2 ≤ n →
      ((∃ k : ℕ, u = 2 ^ (k + 2)) ∨
        ∃ p j : ℕ, p.Prime ∧ p % 4 = 3 ∧ u = p ^ (2 * j + 3)) →
      ∃ r : ℕ, r.Prime ∧ r ≤ (n - u).sqrt ∧ r ^ 2 ∣ n - u)

theorem main : H1 → H2 → OMA.R_oeis_a282290_R1.H3 := by
  intro shape noCover n hn hfour
  by_contra missing
  apply noCover n hn hfour
  intro u hsize hshape
  obtain ⟨hp, hmod⟩ := (shape u).mpr hshape
  apply (square_obstruction (by omega : 1 < n - u)).mp
  exact fun hs => missing ⟨u, by omega, hmod, hp, by omega, hs⟩

theorem no_cover_of_representation (shape : H1) (represent : OMA.R_oeis_a282290_R1.H3) : H2 := by
  intro n hn hfour cover
  obtain ⟨u, hu, hmod, hp, hsize, hs⟩ := represent n hn hfour
  exact (square_obstruction hsize).mpr (cover u (by omega) ((shape u).mp ⟨hp, hmod⟩)) hs

end OMA.R_oeis_a282290_R1_H3_R1
