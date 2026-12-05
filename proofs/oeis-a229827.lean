import OMAStatements.S_oeis_a229827

/-!
# A229827 (ii) as stated is false

The exclusion `P ≠ C c - X` is on polynomials, not on the function `P` defines on `A`. Over `ℚ`
take `A = {0, 1, 2}` and `P = -X + X (X - 1) (X - 2)`. It has degree 3, so it is not of the form
`c - X`, and the characteristic hypothesis is empty because `ℚ` has characteristic zero. On `A`
the polynomial agrees with `-x`, so the three sums are the cyclic differences
`a₂ - a₁, a₃ - a₂, a₁ - a₃` of an ordering of `{0, 1, 2}`. These are `1, 1, -2` or `2, -1, -1`
up to rotation, never pairwise distinct.
-/

namespace A229827Disproof

open Polynomial

/-- The cubic `-x + x (x - 1) (x - 2)`, which agrees with `-x` on `{0, 1, 2}`. -/
noncomputable def P0 : ℚ[X] := -X + X * (X - 1) * (X - 2)

lemma P0_eval (x : ℚ) (hx : x ∈ ({0, 1, 2} : Finset ℚ)) : P0.eval x = -x := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num [P0]

/-- `P0` is not `c - X`: evaluating at `0` forces `c = 0`, evaluating at `3` forces `c = 6`. -/
lemma P0_ne (c : ℚ) : P0 ≠ C c - X := by
  intro hc
  have h0 := congrArg (eval 0) hc
  have h3 := congrArg (eval 3) hc
  norm_num [P0] at h0 h3
  linarith

/-- The degree hypothesis holds vacuously: `ℚ` has no prime characteristic. -/
lemma P0_deg (p : ℕ) (hp : p.Prime) (hc : CharP ℚ p) : P0.natDegree < p - 1 :=
  absurd (Nat.cast_eq_zero.mp (CharP.cast_eq_zero ℚ p)) hp.ne_zero

/-- No ordering `a, b, c` of `{0, 1, 2}` has pairwise distinct cyclic differences. -/
lemma no_three (a b c : ℚ) (ha : a ∈ ({0, 1, 2} : Finset ℚ)) (hb : b ∈ ({0, 1, 2} : Finset ℚ))
    (hc : c ∈ ({0, 1, 2} : Finset ℚ)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : -a + b ≠ -b + c) (h2 : -b + c ≠ -c + a) (h3 : -a + b ≠ -c + a) : False := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> norm_num at *

end A229827Disproof

open Polynomial A229827Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a229827.main) := by
  intro h
  obtain ⟨f, hf⟩ := h ℚ (Or.inl inferInstance) 3 (by norm_num) ({0, 1, 2} : Finset ℚ)
    (by simp) P0 P0_deg P0_ne
  have e01 : P0.eval (f 0).val + (f 1).val ≠ P0.eval (f 1).val + (f 2).val :=
    fun e => absurd (hf (a₁ := 0) (a₂ := 1) e) (by decide)
  have e12 : P0.eval (f 1).val + (f 2).val ≠ P0.eval (f 2).val + (f 0).val :=
    fun e => absurd (hf (a₁ := 1) (a₂ := 2) e) (by decide)
  have e02 : P0.eval (f 0).val + (f 1).val ≠ P0.eval (f 2).val + (f 0).val :=
    fun e => absurd (hf (a₁ := 0) (a₂ := 2) e) (by decide)
  have n01 : (f 0).val ≠ (f 1).val := fun e => absurd (f.injective (Subtype.ext e)) (by decide)
  have n12 : (f 1).val ≠ (f 2).val := fun e => absurd (f.injective (Subtype.ext e)) (by decide)
  have n02 : (f 0).val ≠ (f 2).val := fun e => absurd (f.injective (Subtype.ext e)) (by decide)
  simp only [P0_eval _ (f 0).property, P0_eval _ (f 1).property, P0_eval _ (f 2).property]
    at e01 e12 e02
  exact no_three _ _ _ (f 0).property (f 1).property (f 2).property n01 n12 n02 e01 e12 e02
