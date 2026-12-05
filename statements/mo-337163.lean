import Mathlib

/-!
# Half-integral weight slash operator

Source: https://mathoverflow.net/questions/337163
Credit: @pankajarm

What is stated: question 2 of the page. For a half-integer k and gamma = (a b; c d) in
SL_2(Z) the naive slash operator is f|_k gamma (tau) = (c tau + d)^(-k) f(gamma tau), with
(c tau + d)^(1/2) the principal square root and (c tau + d)^(-k) = ((c tau + d)^(1/2))^(-2k);
it is an action only up to a sign epsilon. The asker asks whether one can instead set
f|_k gamma (tau) = v(gamma) (c tau + d)^(-k) f(gamma tau) for a suitable v(gamma) so that
one gets a genuine action of the whole of SL_2(Z) (always epsilon = 1), in other words
whether epsilon is a coboundary. `main` has two parts.
(1) Yes: for every integer m = 2k there is a function v on SL_2(Z), with values in the 24th
roots of unity, such that the modified operator `hslash m v` satisfies
(f | gamma) | gamma' = f | (gamma gamma') for all functions f on the upper half-plane and all
gamma, gamma' in SL_2(Z).
(2) But for odd m (k a genuine half-integer) no such v takes only the values 1 and -1; so the
sign cocycle epsilon is a coboundary of a function to the roots of unity, not of a
sign-valued function.

Reading choices: the weight is k = m / 2 and the statement is written with the integer
m = 2k (m odd is the half-integral case; part (1) holds for all m). The principal square
root is the complex power `z ^ (1 / 2 : ℂ)` of Mathlib, which is exp((log z) / 2) with the
argument of z in (-pi, pi], so that the root has argument in (-pi/2, pi/2] as in the
question, and (c tau + d)^(-k) is its integer power with exponent -m. `hslash m v f gamma`
is the function tau -> v(gamma) * ((c tau + d)^(1/2))^(-m) * f(gamma tau), where c, d are
the entries `gamma 1 0`, `gamma 1 1` and gamma acts by the Moebius action. The operator is
applied to arbitrary functions f : H -> C, as in the question. The asker does not restrict
the values of v; part (1) gives v with v(gamma)^24 = 1 (in particular nonzero).

Asks left out: question 1 (a literature reference for the explicit sign cocycle) and the
extension from SL_2(Z) to GL_2^+(Q) mentioned in parentheses.

How it is settled: proved in the proof file. For (1), v(gamma) is the (-m)-th power of the
multiplier of the Dedekind eta function: eta(gamma tau) / ((c tau + d)^(1/2) eta(tau)) is a
continuous function of tau on the connected upper half-plane whose 24th power is 1 by the
modularity of the discriminant eta^24, hence a constant w(gamma), and the resulting identity
eta(gamma tau) = w(gamma) (c tau + d)^(1/2) eta(tau) gives the cocycle relation. For (2),
evaluate the action property at gamma = gamma' = -1 and at gamma = gamma' = 1.
-/

namespace OMA.S_mo_337163

open UpperHalfPlane MatrixGroups

noncomputable def hslash (m : ℤ) (v : SL(2, ℤ) → ℂ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) : ℍ → ℂ :=
  fun τ => v γ *
    ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ)) ^ (-m) * f (γ • τ)

theorem main :
    (∀ m : ℤ, ∃ v : SL(2, ℤ) → ℂ, (∀ γ, v γ ^ 24 = 1) ∧
      ∀ (f : ℍ → ℂ) (γ γ' : SL(2, ℤ)),
        hslash m v (hslash m v f γ) γ' = hslash m v f (γ * γ')) ∧
    (∀ m : ℤ, Odd m → ¬ ∃ v : SL(2, ℤ) → ℂ, (∀ γ, v γ = 1 ∨ v γ = -1) ∧
      ∀ (f : ℍ → ℂ) (γ γ' : SL(2, ℤ)),
        hslash m v (hslash m v f γ) γ' = hslash m v f (γ * γ')) := by sorry

end OMA.S_mo_337163
