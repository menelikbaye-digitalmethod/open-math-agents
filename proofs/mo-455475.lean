import OMAStatements.S_mo_455475
import Mathlib

/-
Idea of the proof.

The statement asks for a prime `p` that is `8` mod `9` such that `p * u` is a sum of two cubes
in `ℚ(u)`, for each non-real cube root of unity `u`. We take `p = 53` and exhibit the two cubes.

How the witness was found (not needed for the verification). Put `w = u`. A point on
`x ^ 3 + y ^ 3 = 53 * w` comes from a solution of the auxiliary cubic
`r ^ 3 + w * s ^ 3 + 53 * t ^ 3 = 0` in `ℤ[w]`: with `ξ = r ^ 3`, `η = w * s ^ 3`,
`ζ = 53 * t ^ 3` (so `ξ + η + ζ = 0`) and `U = ξ + w * η + w ^ 2 * ζ`,
`V = ξ + w ^ 2 * η + w * ζ` one has `U ^ 3 + V ^ 3 = 27 * ξ * η * ζ = 53 * w * (3 * r * s * t) ^ 3`.
A computer search gives the small solution `r = 12 + 23 w`, `s = 42 + 30 w`, `t = -5 + 7 w`, and
then `x = U / (3 r s t)`, `y = V / (3 r s t)` are

  `x = (44163111 + 43400767 * u) / 10125882`,
  `y = (-35245697 - 45721232 * u) / 10125882`.

Verification, step by step.
1. `53` is prime and `53 % 9 = 8` (`norm_num`).
2. From `u ^ 3 = 1` and `u ≠ 1` we get `u ^ 2 + u + 1 = 0`, because
   `u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1)`.
3. Every `a + b * u` with `a b : ℚ` lies in `ℚ⟮u⟯`, so `x` and `y` do.
4. `x ^ 3 + y ^ 3 - 53 * u` is a polynomial in `u` of degree `3` with rational coefficients; it
   equals `(A * u + B) * (u ^ 2 + u + 1)` for the explicit rational numbers `A` (the coefficient
   of `u ^ 3`) and `B` (the coefficient of `u ^ 2` minus `A`), which `linear_combination`
   checks by `ring` arithmetic. Hence `x ^ 3 + y ^ 3 = 53 * u`.
-/

open IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_455475.main := by
  refine ⟨53, by norm_num, by norm_num, ?_⟩
  intro u hu hu1
  -- step 2: the minimal relation of `u`
  have h : u ^ 2 + u + 1 = 0 := by
    have h1 : (u - 1) * (u ^ 2 + u + 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (sub_eq_zero.mp h2) hu1
    · exact h2
  -- step 3: elements `a + b * u` with rational `a`, `b` lie in `ℚ(u)`
  have hmem : ∀ a b : ℚ, (a : ℂ) + (b : ℂ) * u ∈ ℚ⟮u⟯ := by
    intro a b
    have ha : (a : ℂ) ∈ ℚ⟮u⟯ := by
      have := IntermediateField.algebraMap_mem ℚ⟮u⟯ a
      simpa using this
    have hb : (b : ℂ) ∈ ℚ⟮u⟯ := by
      have := IntermediateField.algebraMap_mem ℚ⟮u⟯ b
      simpa using this
    exact add_mem ha (mul_mem hb (mem_adjoin_simple_self ℚ u))
  -- the two cubes
  refine ⟨_, hmem (44163111 / 10125882) (43400767 / 10125882), _,
    hmem (-35245697 / 10125882) (-45721232 / 10125882), ?_⟩
  -- step 4: the identity, modulo `u ^ 2 + u + 1 = 0`
  push_cast
  linear_combination
    (((43400767 / 10125882 : ℂ) ^ 3 + (-45721232 / 10125882 : ℂ) ^ 3) * u
      + (3 * ((44163111 / 10125882 : ℂ) * (43400767 / 10125882) ^ 2
          + (-35245697 / 10125882 : ℂ) * (-45721232 / 10125882) ^ 2)
        - ((43400767 / 10125882 : ℂ) ^ 3 + (-45721232 / 10125882 : ℂ) ^ 3))) * h
