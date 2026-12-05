import Mathlib

/-!
# Fourier series but different waveform
Source: https://mathoverflow.net/questions/467201
Credit: @pankajarm

What is stated:
Given a continuous 2*pi-periodic simple closed curve f : ℝ → ℂ avoiding 0 with
zero mean over [0, 2*pi], the family of dilated and reflected waveforms
f_n(t) = f(n * t) for n ∈ ℤ is linearly independent over ℂ.

Reading choices:
This settles the first question asked by the OP (whether (f_n)_{n ∈ ℤ} is linearly
independent). The OP considers a nondegenerate smooth simple closed convex curve
f : [0, 2*pi] → ℂ \ {0} with winding number 1 and zero mean, viewed as a
2*pi-periodic function on ℝ, and notes that smoothness/convexity may not be
essential. We state the theorem under the weaker, strictly more general hypotheses
that f : ℝ → ℂ is continuous, 2*pi-periodic, nonvanishing, injective on [0, 2*pi)
(simple closed), and has zero mean; every curve in the OP's setting satisfies these
hypotheses. By 2*pi-periodicity, linear independence of the functions t ↦ f(n * t)
on ℝ is equivalent to linear independence of their restrictions to [0, 2*pi].

Asks left out:
The second and third questions (whether (f_n) is total in L^p([0, 2*pi]) or forms
a Schauder basis of L^p([0, 2*pi]) for some p).

How it is settled:
Proved affirmatively following the posted answer. Split f = g + h into its even
and odd parts; zero mean and f(0) ≠ 0 imply g is non-zero with zero mean, and
injectivity on [0, 2*pi) implies h(pi / 2) ≠ 0 with zero mean. Both g and h thus
have a minimal positive nonzero Fourier coefficient (by Parseval's identity and
even/odd symmetry of Fourier coefficients). For any finite linear relation
∑ c_n f(n t) = 0, separating even and odd parts, integrating to force c_0 = 0,
and examining the (d_0 * n_0)-th Fourier coefficient at the minimal nonzero index
forces c_n + c_{-n} = 0 and c_n - c_{-n} = 0 for all n ≥ 1.
-/

namespace OMA.S_mo_467201

theorem main :
    ∀ (f : ℝ → ℂ),
      Continuous f →
      Function.Periodic f (2 * Real.pi) →
      (∀ t : ℝ, f t ≠ 0) →
      Set.InjOn f (Set.Ico 0 (2 * Real.pi)) →
      (∫ t in (0 : ℝ)..(2 * Real.pi), f t) = 0 →
      LinearIndependent ℂ (fun n : ℤ => fun t : ℝ => f (n * t)) := by
  sorry

end OMA.S_mo_467201
