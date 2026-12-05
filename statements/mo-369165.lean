import Mathlib

/-!
# Riesz Representation Theorem for $L^2(\mathbb{R}) \oplus L^2(\mathbb{T})$?

Source: https://mathoverflow.net/questions/369165
Credit: @pankajarm

What is stated: the second question (can every continuous linear functional on the direct sum
L^2(R) + L^2(T) be reached as f1 + f2 |-> integral over R of g (f1 + f2) for a single function g?)
has a negative answer. Concretely, the functional f1 + f2 |-> integral over one period of f2
(the pair (g1, g2) = (0, 1) in the description of the dual given in the question, so a continuous
linear functional on the direct sum) is not of that form: there is no g : R -> R such that, for
every f1 in L^2(R) and every 1-periodic f2 that is square integrable on a period, the product
g (f1 + f2) is integrable on R and its integral over R equals the integral of f2 over (0, 1].
Reading choices: real-valued functions; L^2(R) is `MemLp f₁ 2 volume`; a member of L^2(T) is a
function f2 : R -> R with `Function.Periodic f₂ 1` that is `MemLp` with exponent 2 for Lebesgue
measure restricted to the period (0, 1]; the pairing with g is the Lebesgue (Bochner) integral over
R and g specifies a functional is read as: the integrand is integrable for all f1, f2 (so the
integral is an honest one, not a junk value). No regularity is assumed on g.
Asks left out: the first question (an identification of the space X of admissible g) and the
generalisations to L^p and to continuous functions.
How it is settled: refuted in the proof file. Testing on f1 = 0, f2 = 1 shows g is integrable with
integral 1; testing on f2 = 0 and f1 = indicator of a set of finite measure shows all set integrals
of g vanish, hence g = 0 almost everywhere, a contradiction.
-/

namespace OMA.S_mo_369165

open MeasureTheory

theorem main : ¬ ∃ g : ℝ → ℝ, ∀ f₁ f₂ : ℝ → ℝ,
    MemLp f₁ 2 volume → Function.Periodic f₂ 1 →
    MemLp f₂ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) →
    Integrable (fun x => g x * (f₁ x + f₂ x)) volume ∧
      ∫ x, g x * (f₁ x + f₂ x) = ∫ x in Set.Ioc (0 : ℝ) 1, f₂ x := by sorry

end OMA.S_mo_369165
