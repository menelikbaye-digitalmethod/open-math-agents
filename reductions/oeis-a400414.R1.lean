import OMAStatements.S_oeis_a400414

/-!
# Reduction oeis-a400414.R1 of A400414

The target has two independent parts: a finite cycle check starting at 11, and the
statement that every prime eventually reaches that cycle.  The finite part is a
concrete computation of thirteen applications of `advance`; the infinite part is
the dynamical conjecture.  This reduction isolates the finite certificate.
-/

namespace OMA.R_oeis_a400414_R1

open OMA.S_oeis_a400414

/-- The finite cycle check: thirteen steps return to 11, and the first thirteen
iterates are exactly the listed cycle. -/
def H1 : Prop :=
  advance^[13] 11 = 11 ∧
    (Finset.range 13).image (fun k => advance^[k] 11) = cycle

/-- The dynamical part: every prime reaches 11 under iteration of `advance`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k : ℕ, advance^[k] p = 11

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400414.main := by
  rintro ⟨hcycle, hset⟩ hreach
  exact ⟨hcycle, hset, hreach⟩

end OMA.R_oeis_a400414_R1
