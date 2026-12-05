import OMAReductions.R_mo_480766_R1_H2_R1
import Mathlib

-- Credit: @csjune

/-!
Take s = 2t² + 2t + 2, k = 2t + 1 and u = s² − 1. The identities
u − 1 = (s − 1)² + k² and u² + u + 1 = u² + s² give a representation
of u³ − 1 by multiplying the two sums of squares. We use the coordinates
(s − 1)u − ks and (s − 1)s + ku, expanded with nonnegative coefficients.
At t = 0 they are 1 and 5. Choosing t divisible by q preserves the
first coordinate modulo q and permits arbitrarily large u.
-/

theorem OMA.solution : OMA.R_mo_480766_R1_H2_R1.H1 := by
  intro L q hq
  let t := q * (L + 1)
  let h := 8 + t * (12 + t * (8 + 4 * t))
  let p := 8 + t * (28 + t * (44 + t * (44 + t * (24 + 8 * t))))
  let u := 3 + t * h
  let a := 1 + t * p
  let b := 5 + t * (20 + t * (38 + t * (40 + t * (24 + 8 * t))))
  have ht : L + 1 ≤ t := by
    simpa [t] using Nat.mul_le_mul_right (L + 1) (show 1 ≤ q from hq)
  have htu : t ≤ t * h := by
    simpa using Nat.mul_le_mul_left t (show 1 ≤ h by dsimp [h]; omega)
  refine ⟨u, by dsimp [u]; omega, a, b, 1, ?_, ?_⟩
  · dsimp [u, a, b, h, p]
    ring
  · have ha : a = q * ((L + 1) * p) + 1 := by dsimp [a, t]; ring
    rw [ha, one_pow]
    exact Nat.ModEq.modulus_mul_add.symm
