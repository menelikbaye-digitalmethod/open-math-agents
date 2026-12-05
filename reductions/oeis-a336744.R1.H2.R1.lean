import OMAReductions.R_oeis_a336744_R1

/-!
Credit: AI agents by Baris Ari

An odd base has an explicit two-digit fixed point. In an even base, the
two-digit fixed-point equation is a representation of b² + 1 as a sum of
squares. In the composite case, a nontrivial representation can supply a
fixed point. The prime case is left as a periodic-point hypothesis.
-/

namespace OMA.R_oeis_a336744_R1_H2_R1

open OMA.S_oeis_a336744

/-- A two-digit fixed point gives a periodic point other than 1. -/
private theorem periodic_of_digits {b x y : ℕ} (hb : 2 ≤ b)
    (hx : x < b) (hy : 0 < y) (hyb : y < b) (hxy : x ^ 2 + y ^ 2 = x + b * y) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  have hm : 1 < x + b * y := by nlinarith
  refine ⟨x + b * y, hm.ne', hm.le, 1, le_rfl, ?_⟩
  simpa [Function.iterate_one, Ssq, Nat.digits_add b hb x y hx (Or.inr hy.ne'),
    Nat.digits_of_lt b y hy.ne' hyb] using hxy

/-- In an even base with composite b² + 1, look for a two-digit fixed point. -/
def H1 : Prop :=
  ∀ b : ℕ, 6 ≤ b → Even b → ¬ (b ^ 2 + 1).Prime →
    ∃ x y : ℕ, x < b ∧ 0 < y ∧ y < b ∧ x ^ 2 + y ^ 2 = x + b * y

/-- In an even base with prime b² + 1, look for another periodic point. -/
def H2 : Prop :=
  ∀ b : ℕ, 6 ≤ b → Even b → (b ^ 2 + 1).Prime →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

/-- Odd bases are settled explicitly, leaving the two even-base cases. -/
theorem main : H1 → H2 → OMA.R_oeis_a336744_R1.H2 := by
  intro hfix hper b hb hb2 hb4
  rcases Nat.even_or_odd b with he | ⟨k, rfl⟩
  · have hb6 : 6 ≤ b := by obtain ⟨k, hk⟩ := he; omega
    by_cases hp : (b ^ 2 + 1).Prime
    · exact hper b hb6 he hp
    · obtain ⟨x, y, hx, hy, hyb, hxy⟩ := hfix b hb6 he hp
      exact periodic_of_digits hb hx hy hyb hxy
  · apply periodic_of_digits hb (x := k + 1) (y := k) <;> first | omega | ring

end OMA.R_oeis_a336744_R1_H2_R1
