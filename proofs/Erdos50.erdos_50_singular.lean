import FormalConjectures.ErdosProblems.«50»
import Mathlib

/-!
Adapted for the pinned Lean and Mathlib versions from the Apache-2.0 project
https://github.com/ChironTheCentaur/rh-lab-erdos50/tree/5f908e5325b283e6449a224a197a42a35c9458fb
Copyright 2026 Sky (ChironTheCentaur). Mathematical result due to Paul Erdős.
The bundled Zeta23 development is Copyright 2026 Anthropic, PBC, Apache-2.0.
Its Euler–Maclaurin and Mertens modules derive from PrimeNumberTheoremAnd
and Mathlib under Apache-2.0 with original notices below.
License: https://www.apache.org/licenses/LICENSE-2.0
-/
-- Zeta23.FromPNTPlus.EulerMaclaurin
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


/- We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/


open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}








end

-- Zeta23.FromPNTPlus.Mertens
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 10e1218932db7e2432aa5881d750acb819e91f19, file
PrimeNumberTheoremAnd/Mertens.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Original authors per that project's blueprint (Euler–Maclaurin and Mertens
sections drawn from Leo Goldmakher, "A quick proof of Mertens' theorem",
https://web.williams.edu/Mathematics/lg5/mertens.pdf).

Declarations ported (source lines 1–371):
  Mertens.sum_Ioc_one_eq_sum_Ioc_zero, Mertens.sum_log_eq, Mertens.sum_log_le,
  Mertens.integral_log_le, Mertens.sum_log_ge, Mertens.sum_log_eq_log_factorial,
  Mertens.sum_log_eq_sum_mangoldt, Mertens.E₁Λ, Mertens.sum_mangoldt_div_eq,
  Mertens.E₁Λ.ge, Mertens.E₁Λ.le, Mertens.sum_mangoldt_div_eq_log,
  Mertens.E₁Λ.bounded'.

Local modifications:
  * the source's `section EulerMaclaurin` (B1 ... sum_eq_integral_add_integral_deriv)
    now lives in Zeta23/FromPNTPlus/EulerMaclaurin.lean (re-ported from upstream
    v4.32.2, where that section was split out of Mertens.lean into its own file),
    imported here;
  * dropped `import Architect` and all `@[blueprint ...]` attributes and
    `blueprint_comment` blocks (blueprint tooling we do not vendor); statement
    text retained as plain docstrings on the main theorems;
  * dropped three root-level helpers unused by the ported region (each is
    referenced only past our truncation point): Filter.EventuallyEq.iff_eventually,
    Real.inv_log_eq_o_one, Real.one_eq_o_log_log — nothing is injected into the
    Real or Filter namespaces by this file;
  * dropped a stray `#check ArithmeticFunction.vonMangoldt_sum`;
  * truncated after E₁Λ.bounded' (everything later — the sorry'd E₁Λ.bounded,
    the prime-form/second/third theorems — is not ported; no sorry enters);
  * added the closing `end Mertens`.
Modified 2026 by Anthropic PBC.
-/




namespace Mertens


open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log



/-- For any `x ≥ 1`, `∑ n ≤ x, log n ≤ x log x`. -/
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)


lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

/-- For any `x ≥ 1`, `∑ n ≤ x, log n ≥ x log x - 2x`. -/
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]



/-- For any `x`, `∑ n ≤ x, log n = ∑ d ≤ x, Λ(d) ⌊x/d⌋`. -/
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

/-- The remainder term in Mertens' first theorem (von Mangoldt form): `E₁Λ x = ∑ d ≤ x, Λ(d)/d - log x`. -/
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x


/-- For any `x ≥ 1`, `E₁Λ x ≥ -2`. -/
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by positivity)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring


/-- For any `x ≥ 1`, `E₁Λ x ≤ log 4 + 4`. -/
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

/-- Mertens' first theorem (von Mangoldt form): for `x ≥ 1`, `|∑ d ≤ x, Λ(d)/d - log x| ≤ log 4 + 4`. -/
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]


end Mertens
end

-- Zeta23.Defs
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs.lean — fixed data of the paper.

Reference text: the paper "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line". Bracketed labels [eq:foo] below are the paper's own labels.

Design (ζ-free abstract layer): nothing in this file mentions
riemannZeta. The zeros enter only through the abstract structure ZeroConfig
("every locally finite multiset of points in the strip 0<β<1 that is invariant under ρ ↦ 1−ρ̄",
paper end of §4). Only Zeta23/Statement.lean instantiates ZeroConfig from Mathlib's ζ.
-/

open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## 0. Fourier convention dictionary  [Notation], [subsec:weil]

Paper: "Fourier transforms are f̂(τ) := ∫_ℝ f(u) e^{iτu} du, so that ∫ f ḡ = (1/2π) ∫ f̂ conj(ĝ)
and (f∗g)^ = f̂ ĝ."  and  "For f ∈ C_c²(ℝ) put h_f(z) := f̂(z) = ∫ f(u) e^{izu} du, an entire
function".  Mathlib's Real.fourierIntegral 𝓕 is ∫ f(v) e^{−2πi v ξ} dv, so for real τ:
    paperFT f τ = 𝓕 f (−τ / (2π)).
All paper-side statements use paperFT; conversion to 𝓕 happens only inside proofs. -/


/- ## 1. Scalars depending on T only  [Notation], [eq:RvM], [eq:Fdef] -/









/- ## 2. The densities μ, Π_X, P_X, ν_X  [eq:mudef]–[eq:nudef]

Paper, verbatim: "Define, for τ ∈ ℝ and X = e^L > 1, s := 1/2 + iτ,
  μ(τ)   := (1/2π) Re Γ'/Γ(1/4 + iτ/2) − (log π)/(2π),                      [eq:mudef]
  Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π) Re (X^s − 1)/s,                           [eq:Pidef]
  P_X(τ) := −(1/π) Σ_{n≤X} Λ(n)/√n · cos(τ log n),                           [eq:Pdef]
  ν_X    := μ + Π_X + P_X."                                                   [eq:nudef]
-/





/- ## 3. Abstract zero configurations  [Results], [subsec:weil], §4 closing paragraph -/




namespace ZeroConfig

variable (Z : ZeroConfig)












end ZeroConfig

/- ## 4. The test family  [subsec:family] -/




namespace Params

variable (P : Params) (T : ℝ)





















/- ### The prime-side matrix (second expression in [eq:Gdef]) -/







end Params

/- ### The zero-side matrices  [eq:Gdef] first expression, [eq:AE], §4 Block structure -/

namespace ZeroConfig









end ZeroConfig

end Zeta23
end
end

-- Zeta23.Hypotheses
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Hypotheses.lean — the hypothesis ("axiom") boundary.

Canonical text: the paper.

PRINCIPLE: the fields of PaperInputs are PUBLISHED, CLASSICAL inputs,
stated in the paper's own form with the paper's equation labels. Everything the paper itself derives
(lem:poisson, prop:block, prop:tail, [eq:PiPfacts], [eq:Bdef], prop:trace, thm:traces, §6, taper facts
[eq:phinorms]–[eq:psiints], …) is a proof obligation and must NOT be added here. There are NO Lean
axiom declarations anywhere in this project: hypotheses are fields of the Prop-valued structure
PaperInputs, which every headline theorem takes as an explicit argument, so #print axioms stays at
{propext, Classical.choice, Quot.sound} and the trust boundary is exactly this file.

Every field below: docstring = paper label + verbatim paper statement + literature source + any
deviation in shape (∃-constant form unless the constant is load-bearing).
-/

open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## H-EF — Weil's explicit formula in the paper's spectral form  [prop:EF], [eq:EF], [eq:Wdef] -/


/- ## H-RvM — Riemann–von Mangoldt + local zero count  [eq:RvM], [prop:tail] first line -/


/- ## H-cheb — Chebyshev–Mertens  [lem:cheb], [eq:cheb1], [eq:cheb2] -/


/- ## H-MV — Montgomery–Vaughan weighted Hilbert inequality  [lem:MV] -/


/- ## H-Γ — Stirling-type facts for μ  [eq:mufacts], [eq:muints] -/


/- ## The bundle -/


end Zeta23
end
end

-- Zeta23.Chebyshev
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Chebyshev.lean — discharge of the Chebyshev-type hypothesis H-cheb.

Paper: "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line", Lemma [lem:cheb], displays [eq:cheb1]–[eq:cheb2]:

  "For x ≥ 2,
     Σ_{n≤x} Λ(n) ≪ x,   Σ_{n≤x} Λ(n)/√n ≤ 3√x  (x ≥ x₀),
     Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x,   Σ_{n≤x} Λ(n)² ≪ x log x,    [eq:cheb1]
     Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x),
     Σ_{n≤x} Λ(n)²/n (log x − log n) = (log x)³/6 + O((log x)²).       [eq:cheb2]"

H-cheb is classical [MV07 §2.2].  All sums here run over n ∈ Finset.Ioc 0 ⌊x⌋₊,
matching Mathlib's `Chebyshev.psi`.  The ≪-bounds are stated with explicit
existential constants; the paper's "≤ 3√x eventually" is provided in the robust
∃-constant form (the constant is not load-bearing downstream — [eq:Bdef] only
needs *some* B = l + C√X).

The two [eq:cheb2] asymptotics need Mertens' first theorem
Σ_{n≤x} Λ(n)/n = log x + O(1), which is not in Mathlib; it is supplied by
`mertensFirst` below, via Zeta23/FromPNTPlus/Mertens.lean.

Everything else comes from Mathlib (NumberTheory.Chebyshev ψ-bounds +
elementary induction/splitting arguments).
-/

namespace Zeta23
namespace Cheb

open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

/- ## [eq:cheb1], first bound: Σ_{n≤x} Λ(n) ≪ x -/


/- ## [eq:cheb1], second bound: Σ_{n≤x} Λ(n)/√n ≪ √x -/


section Cheb1b

open MeasureTheory intervalIntegral





end Cheb1b





/- ## [eq:cheb1], third bound: Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x -/



/- ## [eq:cheb1], fourth bound: Σ_{n≤x} Λ(n)² ≪ x log x -/



/- ## [eq:cheb2]: the two Mertens-type asymptotics

Mertens' first theorem Σ_{n≤x} Λ(n)/n = log x + O(1) is supplied by
`Mertens.sum_mangoldt_div_eq_log` (see
Zeta23/FromPNTPlus/Mertens.lean), so both [eq:cheb2] bounds are unconditional. -/

section Cheb2

open MeasureTheory

/-- Mertens' first theorem (von Mangoldt form): |Σ_{n≤x} Λ(n)/n − log x| ≤ log 4 + 4
for x ≥ 1.  Paper [lem:cheb] cites it as "Mertens' formula"; classical [MV07 §2.2]. -/
theorem mertensFirst {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x| ≤ Real.log 4 + 4 :=
  Mertens.sum_mangoldt_div_eq_log hx
















/- ### The proper-prime-power defect

[lem:cheb] proof: "Σ_{n≤x} Λ(n)²/n = Σ_{n≤x} Λ(n) log n/n + O(1) (the two differ
only at proper prime powers)".  The defect Σ_{n≤x} Λ(n)(log n − Λ(n))/n is
supported on prime powers pᵏ with k ≥ 2, where its value is (k−1)log²p/pᵏ;
summing over all p, k bounds it by an absolute constant. -/















end Cheb2

end Cheb
end Zeta23
end

-- LeanClassics.MertensSecond
section
/-
Mertens' first and second theorems over primes:
  ∑_{p ≤ x} log p / p = log x + O(1),
  ∑_{p ≤ x} 1/p = log log x + B + O(1/log x) for a constant B.

Proof. zeta23 has the first theorem in von Mangoldt form, |∑_{n ≤ x} Λ(n)/n − log x| ≤ log 4 + 4
(`Zeta23.Cheb.mertensFirst`). Abel summation of e(n) = Λ(n) − 1_prime(n) log n against 1/t, whose partial sums
are ψ − θ = O(√t) (Mathlib's `Chebyshev.psi_sub_theta_le_mul_sqrt`), shows the prime powers p^k with
k ≥ 2 contribute O(1). Abel summation of c(p) = log p/p against 1/log t then gives
  ∑_{p ≤ x} 1/p = S(x)/log x + ∫₂ˣ S(t)/(t log²t) dt,  S(t) = ∑_{p ≤ t} log p/p = log t + R(t), |R| ≤ K,
and ∫₂ˣ dt/(t log t) = log log x − log log 2, while ∫ R(t)/(t log²t) converges on (2, ∞) with tail
≤ K/log x since ∫ₓ^∞ dt/(t log²t) = 1/log x.
-/

open Real Finset Filter Asymptotics MeasureTheory Set
open ArithmeticFunction hiding log

noncomputable section

namespace LeanClassics.MertensSecond

/-- `c(n) = log n / n` on primes, `0` otherwise. -/
def c (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

/-- `e(n) = Λ(n) − 1_prime(n) log n`. -/
def e (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - if n.Prime then Real.log n else 0

/-- `S(t) = ∑_{p ≤ t} log p / p`. -/
def S (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

lemma e_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, e k = Chebyshev.psi t - Chebyshev.theta t := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rfl


/-- `0 ≤ ψ − θ ≤ C √t` with `C ≥ 0`. -/
lemma psi_sub_theta_bound : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
    0 ≤ Chebyshev.psi t - Chebyshev.theta t ∧ Chebyshev.psi t - Chebyshev.theta t ≤ C * √t := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, fun t ht => ⟨by linarith [Chebyshev.theta_le_psi t], ?_⟩⟩
  exact (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- Prime powers `p^k`, `k ≥ 2`, contribute `O(1)` to `∑ Λ(n)/n`. -/
lemma lambda_sub_S_bound : ∃ D, ∀ x : ℝ, 2 ≤ x →
    |(∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k) - S x| ≤ D := by
  obtain ⟨C, hC0, hC⟩ := psi_sub_theta_bound
  refine ⟨3 * C, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have habel := sum_mul_eq_sub_integral_mul₁ e (f := fun t : ℝ => t⁻¹)
    (by simp [e]) (by simp [e]) x
    (fun t ht => differentiableAt_inv (by linarith [ht.1]))
    (by
      refine ContinuousOn.integrableOn_Icc fun t ht => ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      refine ContinuousAt.continuousWithinAt ?_
      have : deriv (fun t : ℝ => t⁻¹) = fun t => -(t ^ 2)⁻¹ := funext fun _ => deriv_inv
      rw [this]
      exact (((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).continuousAt).inv₀
        (pow_ne_zero 2 ht0)).neg)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ((k : ℝ)⁻¹) * e k
      = (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k) - S x := by
    rw [S, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, c]
    split_ifs <;> ring
  rw [hlhs] at habel
  simp only [e_sum] at habel
  rw [habel]
  -- the boundary term
  have hb := hC x hx0.le
  have h1 : |x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x)| ≤ C := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx0.le) hb.1), inv_mul_le_iff₀ hx0]
    have hs : √x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith [hb.2, mul_le_mul_of_nonneg_left hs hC0]
  -- the integral term
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-(3 : ℝ) / 2)) (Set.Ioc 2 x) := by
    have := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (r := -(3 : ℝ) / 2) (a := 2) (b := x)
      (Or.inr (by rw [Set.uIcc_of_le hx]; intro h; linarith [h.1]))).const_mul C
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp this
  have h2 : ‖∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t
      * (Chebyshev.psi t - Chebyshev.theta t)‖ ≤ ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) := by
    refine norm_integral_le_of_norm_le hint ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := by linarith [ht.1]
    have hbt := hC t ht0.le
    rw [deriv_inv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_nonneg hbt.1]
    calc (t ^ 2)⁻¹ * (Chebyshev.psi t - Chebyshev.theta t) ≤ (t ^ 2)⁻¹ * (C * √t) :=
          mul_le_mul_of_nonneg_left hbt.2 (by positivity)
      _ = C * t ^ (-(3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, show -(3 : ℝ) / 2 = 1 / 2 - 2 by norm_num,
            Real.rpow_sub ht0, Real.rpow_two]
          field_simp
  have h3 : ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) ≤ 2 * C := by
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, by rw [Set.uIcc_of_le hx]; intro h; linarith [h.1]⟩)]
    have hx' : 0 ≤ x ^ (-(3 : ℝ) / 2 + 1) := Real.rpow_nonneg hx0.le _
    have h2' : (2 : ℝ) ^ (-(3 : ℝ) / 2 + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have e : (x ^ (-(3 : ℝ) / 2 + 1) - 2 ^ (-(3 : ℝ) / 2 + 1)) / (-(3 : ℝ) / 2 + 1)
        = 2 * (2 ^ (-(3 : ℝ) / 2 + 1) - x ^ (-(3 : ℝ) / 2 + 1)) := by ring
    rw [e]
    nlinarith
  rw [Real.norm_eq_abs] at h2
  have := abs_sub (x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x))
    (∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t * (Chebyshev.psi t - Chebyshev.theta t))
  linarith

/-- **Mertens' first theorem over primes**: `∑_{p ≤ x} log p / p = log x + O(1)`. -/
theorem S_sub_log_bound : ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x → |S x - Real.log x| ≤ K := by
  obtain ⟨D, hD⟩ := lambda_sub_S_bound
  refine ⟨Real.log 4 + 4 + |D|, by positivity, fun x hx => ?_⟩
  have h1 := Zeta23.Cheb.mertensFirst (x := x) (by linarith)
  have hIcc : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / n := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]; simp
  have h2 := hD x hx
  rw [hIcc] at h2
  have := abs_sub_le (S x) (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / n)
    (Real.log x)
  rw [abs_sub_comm] at h2
  linarith [le_abs_self D]


/- ### Mertens' second theorem -/

lemma S_measurable : Measurable S := by
  have : S = (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, c k) ∘ (fun t : ℝ => ⌊t⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => -(Real.log t)⁻¹) (t⁻¹ / Real.log t ^ 2) t := by
  have hl := (Real.log_pos ht).ne'
  have := ((Real.hasDerivAt_log (by linarith)).inv hl).neg
  exact this.congr_deriv (by ring)

lemma tendsto_neg_inv_log : Tendsto (fun t => -(Real.log t)⁻¹) atTop (nhds 0) := by
  simpa using (tendsto_log_atTop.inv_tendsto_atTop).neg

lemma integrableOn_tail {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t => t⁻¹ / Real.log t ^ 2) (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log

lemma integral_tail {x : ℝ} (hx : 1 < x) :
    ∫ t in Ioi x, t⁻¹ / Real.log t ^ 2 = (Real.log x)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log]
  ring

/-- `h(t) = R(t)/(t log²t)` with `R = S − log`. -/
def h (t : ℝ) : ℝ := t⁻¹ * (S t - Real.log t) / Real.log t ^ 2

lemma h_measurable : Measurable h :=
  (measurable_inv.mul (S_measurable.sub Real.measurable_log)).div (Real.measurable_log.pow_const 2)

lemma integrableOn_h {K : ℝ} (hK : ∀ x : ℝ, 2 ≤ x → |S x - Real.log x| ≤ K) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn h (Ioi x) := by
  refine Integrable.mono' ((integrableOn_tail (by linarith)).const_mul K)
    h_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht2 : 2 ≤ t := by linarith [show x < t from ht]
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  rw [h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
    abs_of_pos (by positivity : 0 < Real.log t ^ 2), mul_div_assoc', mul_comm K]
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hK t ht2) (by positivity)) (inv_nonneg.mpr (by linarith))

/-- Mertens' second theorem with an explicit error: `|∑_{p ≤ x} 1/p − log log x − B| ≤ K/log x`
for `x ≥ 2`. -/
theorem sum_inv_prime_explicit : ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
      ≤ K / Real.log x := by
  obtain ⟨K, hK0, hK⟩ := S_sub_log_bound
  set I := ∫ t in Ioi 2, h t with hI
  refine ⟨1 - Real.log (Real.log 2) + I, 2 * K, by positivity, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  -- Abel summation against 1/log t
  have habel := sum_mul_eq_sub_integral_mul₁ c (f := fun t : ℝ => (Real.log t)⁻¹)
    (by simp [c]) (by simp [c]) x
    (fun z hz => by
      have hz1 : 1 < z := by linarith [hz.1]
      exact ((Real.hasDerivAt_log (by linarith)).inv (Real.log_pos hz1).ne').differentiableAt)
    (by
      refine ContinuousOn.integrableOn_Icc fun z ⟨hz, _⟩ ↦ ContinuousWithinAt.congr ?_
        (fun _ _ ↦ deriv_inv_log_apply) deriv_inv_log_apply
      have : z ≠ 0 := by linarith
      have : Real.log z ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 <| Real.log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
      exact ContinuousAt.continuousWithinAt <| by fun_prop)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * c k
      = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c]
    split_ifs with hk
    · have : Real.log k ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast hk.pos)
        (by exact_mod_cast hk.ne_one)
      field_simp
    · simp
  rw [hlhs] at habel
  simp only [deriv_inv_log_apply,
    show ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = S t from fun _ => rfl] at habel
  rw [habel]
  -- split the integral
  have hsplitfun : ∀ t ∈ Ioc (2 : ℝ) x, -t⁻¹ / Real.log t ^ 2 * S t = -(t⁻¹ / Real.log t + h t) := by
    intro t ht
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    simp only [h]; field_simp; ring
  have hA : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t) (Ioc 2 x) := by
    refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).mono_set Ioc_subset_Icc_self
    have : t ≠ 0 := by linarith [ht.1]
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hH2 := integrableOn_h hK (le_refl 2)
  have hHx := integrableOn_h hK hx
  have hJ : ∫ t in Ioc 2 x, -t⁻¹ / Real.log t ^ 2 * S t
      = -((∫ t in Ioc 2 x, t⁻¹ / Real.log t) + ∫ t in Ioc 2 x, h t) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hsplitfun, integral_neg,
      integral_add hA (hH2.mono_set Ioc_subset_Ioi_self)]
  have hLL : ∫ t in Ioc 2 x, t⁻¹ / Real.log t = Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (Real.log t))
      (fun t ht => ?_) ?_
    · have ht1 : 1 < t := by
        rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]
      have hl := (Real.log_pos ht1).ne'
      exact ((Real.hasDerivAt_log (by linarith)).log hl).congr_deriv (by field_simp)
    · refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      have : t ≠ 0 := by linarith [ht.1]
      have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hU : ∫ t in Ioi 2, h t = (∫ t in Ioc 2 x, h t) + ∫ t in Ioi x, h t := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hH2.mono_set Ioc_subset_Ioi_self) hHx]
  have hT : |∫ t in Ioi x, h t| ≤ K * (Real.log x)⁻¹ := by
    have hb : ‖∫ t in Ioi x, h t‖ ≤ ∫ t in Ioi x, K * (t⁻¹ / Real.log t ^ 2) := by
      refine norm_integral_le_of_norm_le ((integrableOn_tail hx1).const_mul K) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht2 : 2 ≤ t := by linarith [show x < t from ht]
      have hl : 0 < Real.log t := Real.log_pos (by linarith)
      rw [h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
        abs_of_pos (by positivity : 0 < Real.log t ^ 2), mul_div_assoc]
      calc t⁻¹ * (|S t - Real.log t| / Real.log t ^ 2) ≤ t⁻¹ * (K / Real.log t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK t ht2) (by positivity))
              (inv_nonneg.mpr (by linarith))
        _ = K * (t⁻¹ / Real.log t ^ 2) := by ring
    rw [integral_const_mul, integral_tail hx1, Real.norm_eq_abs] at hb
    exact hb
  have hR : |(Real.log x)⁻¹ * (S x - Real.log x)| ≤ K * (Real.log x)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlx), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK x hx) (inv_nonneg.mpr hlx.le)
  have hSx : (Real.log x)⁻¹ * S x = 1 + (Real.log x)⁻¹ * (S x - Real.log x) := by
    field_simp; ring
  rw [hJ, hLL, hSx, div_eq_mul_inv]
  have key : 1 + (Real.log x)⁻¹ * (S x - Real.log x)
      - -((Real.log (Real.log x) - Real.log (Real.log 2)) + ∫ t in Ioc 2 x, h t)
      - Real.log (Real.log x) - (1 - Real.log (Real.log 2) + I)
      = (Real.log x)⁻¹ * (S x - Real.log x) - ∫ t in Ioi x, h t := by
    rw [hI, hU]; ring
  rw [key]
  have := abs_sub ((Real.log x)⁻¹ * (S x - Real.log x)) (∫ t in Ioi x, h t)
  linarith


end LeanClassics.MertensSecond
end
end

-- LeanClassics.MertensThird
section
/-
Mertens' third theorem: ∏_{p ≤ x} (1 − 1/p)⁻¹ ~ e^γ log x, and Mertens' constant
∑_{p ≤ x} 1/p − log log x → γ + ∑_p (log(1 − 1/p) + 1/p).

Proof. Mertens' second theorem (`MertensSecond.sum_inv_prime_explicit`) gives P(x) = ∑_{p ≤ x} 1/p =
log log x + B + r(x), |r(x)| ≤ K/log x. For σ = 1 + ε > 1, Abel summation gives
∑_p p^{−σ} = ε ∫₂^∞ t^{−σ} P(t) dt. Substituting t = e^u and u = v/ε,
  ε ∫₂^∞ t^{−σ}(P(t) − B) dt = ∫_{ε log 2}^∞ e^{−v}(log v − log ε + r(e^{v/ε})) dv
    = −γ − log ε + o(1),
using ∫₀^∞ e^{−v} log v dv = Γ′(1) = −γ (Mathlib's `eulerMascheroniConstant_eq_neg_deriv` and
`hasDerivAt_GammaIntegral`) and dominated convergence for the r-term. So ∑_p p^{−σ} = B − γ − log ε + o(1).
The Euler product gives log ζ(σ) = ∑_p p^{−σ} + ∑_p δ(p^{−σ}), δ(y) = −log(1 − y) − y, and
log ζ(σ) + log ε → 0 because (s − 1)ζ(s) → 1. With ∑_p δ(p^{−σ}) → E = ∑_p δ(1/p), B + E = γ.
Then ∑_{p ≤ x} −log(1 − 1/p) = P(x) + ∑_{p ≤ x} δ(1/p) → log log x + γ, and exponentiate.
-/

open Real Finset Filter Asymptotics MeasureTheory Set Topology

noncomputable section

namespace LeanClassics.MertensThird

/- ### `∫₀^∞ e^{−v} log v dv = −γ` -/

lemma integral_exp_neg_mul_log :
    ∫ v in Ioi (0 : ℝ), Real.exp (-v) * Real.log v = -Real.eulerMascheroniConstant := by
  have hD := Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)
  have hev : Complex.GammaIntegral =ᶠ[𝓝 (1 : ℂ)] Complex.Gamma := by
    have : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with s hs
    exact (Complex.Gamma_eq_integral hs).symm
  have hG := (hD.congr_of_eventuallyEq hev.symm)
  have hR : HasDerivAt Real.Gamma
      ((∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))).re) 1 := by
    exact hG.real_of_complex
  have hint : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t)))
      = ((∫ t : ℝ in Ioi 0, Real.exp (-t) * Real.log t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [sub_self, Complex.cpow_zero, one_mul]
    push_cast; ring
  rw [hint, Complex.ofReal_re] at hR
  rw [Real.eulerMascheroniConstant_eq_neg_deriv, hR.deriv, neg_neg]

/-- `f(v) = e^{−v} log v`. -/
def fγ (v : ℝ) : ℝ := Real.exp (-v) * Real.log v

lemma abs_log_le {v : ℝ} (hv : 0 < v) : |Real.log v| ≤ 2 * v ^ (-(1 : ℝ) / 2) + v := by
  have hw : 0 ≤ v ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hv.le _
  rcases le_or_gt 1 v with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    linarith [Real.log_le_sub_one_of_pos hv]
  · rw [abs_of_neg (Real.log_neg hv h1)]
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv (-(1 : ℝ) / 2))
    rw [Real.log_rpow hv] at h
    linarith

lemma integrableOn_fγ : IntegrableOn fγ (Ioi 0) := by
  have h1 := (Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)).const_mul 2
  have h2 := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  refine Integrable.mono' (h1.add h2)
    (((Real.measurable_exp.comp measurable_neg).mul Real.measurable_log).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
  have hv0 : 0 < v := hv
  have e1 : v ^ ((1 : ℝ) / 2 - 1) = v ^ (-(1 : ℝ) / 2) := by norm_num
  have e2 : v ^ ((2 : ℝ) - 1) = v := by norm_num
  simp only [Pi.add_apply, e1, e2]
  rw [fγ, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left (abs_log_le hv0) (Real.exp_pos (-v)).le
  linarith

lemma tendsto_integral_Ioi_fγ :
    Tendsto (fun c => ∫ v in Ioi c, fγ v) (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  rw [← integral_exp_neg_mul_log]
  have hI : Integrable fγ (volume.restrict (Ioi 0)) := integrableOn_fγ
  have key : (fun c => ∫ v in Ioi 0, (Ioi c).indicator fγ v) =ᶠ[𝓝[>] (0 : ℝ)]
      fun c => ∫ v in Ioi c, fγ v := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (le_of_lt (show (0 : ℝ) < c from hc)))]
  refine Tendsto.congr' key ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖fγ v‖)
    (Eventually.of_forall fun c => (hI.indicator measurableSet_Ioi).aestronglyMeasurable)
    (Eventually.of_forall fun c => Eventually.of_forall fun v => norm_indicator_le_norm_self _ _)
    hI.norm ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < v from hv)] with c hc
  exact (Set.indicator_of_mem (show v ∈ Set.Ioi c from hc.2) fγ).symm

/- ### The Abelian limit -/

/-- `P(t) = ∑_{p ≤ t} 1/p`. -/
def P (t : ℝ) : ℝ := ∑ p ∈ Finset.Icc 0 ⌊t⌋₊ with p.Prime, (1 / p : ℝ)

lemma P_measurable : Measurable P := by
  have : P = (fun n : ℕ => ∑ p ∈ Finset.Icc 0 n with p.Prime, (1 / p : ℝ)) ∘ (fun t : ℝ => ⌊t⌋₊) :=
    rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma P_nonneg (t : ℝ) : 0 ≤ P t := Finset.sum_nonneg fun _ _ => by positivity

section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

/-- `r(u) = P(e^u) − B − log u`. -/
def r (B : ℝ) (u : ℝ) : ℝ := P (Real.exp u) - B - Real.log u

lemma r_measurable (B : ℝ) : Measurable (r B) :=
  ((P_measurable.comp Real.measurable_exp).sub measurable_const).sub Real.measurable_log

include hBK in
lemma abs_r_le {u : ℝ} (hu : Real.log 2 ≤ u) : |r B u| ≤ K / u := by
  have h2 : 2 ≤ Real.exp u := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp u := Real.exp_le_exp.mpr hu
  have := hBK (Real.exp u) h2
  rw [Real.log_exp] at this
  rw [r, show P (Real.exp u) - B - Real.log u = P (Real.exp u) - Real.log u - B by ring]
  exact this

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

include hK0 hBK in
/-- The substituted form: for `ε > 0`,
`ε ∫₂^∞ t^{−(1+ε)}(P(t) − B) dt + log ε = ∫_{c}^∞ e^{−v} log v dv + log ε (1 − e^{−c}) + R_ε`
with `c = ε log 2` and `R_ε = ∫_{c}^∞ e^{−v} r(v/ε) dv`. -/
lemma eps_identity {ε : ℝ} (hε : 0 < ε) :
    ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε
      = (∫ v in Ioi (ε * Real.log 2), fγ v)
        + Real.log ε * (1 - Real.exp (-(ε * Real.log 2)))
        + ∫ v in Ioi (ε * Real.log 2), Real.exp (-v) * r B (v / ε) := by
  set a := Real.log 2 with ha
  have ha0 : 0 < a := log_two_pos'
  set Q : ℝ → ℝ := fun u => P (Real.exp u) - B with hQ
  -- t = e^u
  have h1 : ∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)
      = ∫ u in Ioi a, Real.exp (-(ε * u)) * Q u := by
    rw [← integral_comp_log_Ioi (fun u => Real.exp (-(ε * u)) * Q u) (by norm_num : (0 : ℝ) < 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans (by norm_num) ht
    simp only [hQ, smul_eq_mul, Real.exp_log ht0]
    rw [show -(1 + ε) = -1 + -ε by ring, Real.rpow_add ht0, Real.rpow_neg_one,
      Real.rpow_def_of_pos ht0]
    ring_nf
  -- u = v/ε
  have h2 : ∫ u in Ioi a, Real.exp (-(ε * u)) * Q u
      = ε⁻¹ * ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε) := by
    rw [← smul_eq_mul, ← integral_comp_mul_left_Ioi (fun v => Real.exp (-v) * Q (v / ε)) a hε]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [mul_div_cancel_left₀ _ hε.ne']
  -- split
  have hint1 : IntegrableOn fγ (Ioi (ε * a)) :=
    integrableOn_fγ.mono_set (Set.Ioi_subset_Ioi (by positivity))
  have hint2 : IntegrableOn (fun v => Real.log ε * Real.exp (-v)) (Ioi (ε * a)) :=
    (integrableOn_exp_neg_Ioi _).const_mul _
  have hint3 : IntegrableOn (fun v => Real.exp (-v) * r B (v / ε)) (Ioi (ε * a)) := by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi (ε * a)).const_mul (K / a))
      ((Real.measurable_exp.comp measurable_neg).mul
        ((r_measurable B).comp (measurable_id.div_const ε))).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
    have hv' : a < v / ε := by rw [lt_div_iff₀ hε]; linarith [show ε * a < v from hv]
    have hr := abs_r_le hBK hv'.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right (hr.trans ?_) (Real.exp_pos _).le
    exact div_le_div_of_nonneg_left hK0 ha0 hv'.le
  have h3 : ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε)
      = (∫ v in Ioi (ε * a), fγ v) - (∫ v in Ioi (ε * a), Real.log ε * Real.exp (-v))
        + ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε) := by
    have e : ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε)
        = ∫ v in Ioi (ε * a), ((fγ v - Real.log ε * Real.exp (-v))
          + Real.exp (-v) * r B (v / ε)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv0 : 0 < v := lt_trans (by positivity) hv
      simp only [hQ, r, fγ, Real.log_div hv0.ne' hε.ne']
      ring
    rw [e, integral_add (f := fun v => fγ v - Real.log ε * Real.exp (-v)) (hint1.sub hint2) hint3,
      integral_sub hint1 hint2]
  rw [h1, h2, h3, integral_const_mul, integral_exp_neg_Ioi, ← mul_assoc, mul_inv_cancel₀ hε.ne',
    one_mul]
  ring

include hK0 hBK in
theorem tendsto_eps_integral :
    Tendsto (fun ε => ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  set a := Real.log 2 with ha
  have ha0 : 0 < a := log_two_pos'
  have hid : (fun ε => (∫ v in Ioi (ε * a), fγ v) + Real.log ε * (1 - Real.exp (-(ε * a)))
      + ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (eps_identity hK0 hBK hε).symm
  refine Tendsto.congr' hid ?_
  rw [show -Real.eulerMascheroniConstant = -Real.eulerMascheroniConstant + 0 + 0 by ring]
  have hc : Tendsto (fun ε : ℝ => ε * a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ε : ℝ => ε * a) (𝓝 0) (𝓝 (0 * a)) := tendsto_id.mul_const a
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hε ha0
  refine ((tendsto_integral_Ioi_fγ.comp hc).add ?_).add ?_
  · -- log ε (1 − e^{−εa}) → 0
    have hml : Tendsto (fun ε : ℝ => a * |ε * Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
        Real.continuous_mul_log.tendsto 0
      rw [zero_mul] at h0
      simpa using (h0.abs.const_mul a).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hml
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    have hx : 0 ≤ ε * a := by positivity
    have e1 : 1 - Real.exp (-(ε * a)) ≤ ε * a := by linarith [Real.add_one_le_exp (-(ε * a))]
    have e2 : 0 ≤ 1 - Real.exp (-(ε * a)) := by
      have : Real.exp (-(ε * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg e2, abs_mul, abs_of_pos hε0]
    calc |Real.log ε| * (1 - Real.exp (-(ε * a))) ≤ |Real.log ε| * (ε * a) :=
          mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
      _ = a * (ε * |Real.log ε|) := by ring
  · -- dominated convergence for the remainder
    have hI : Integrable (fun v => K / a * Real.exp (-v)) (volume.restrict (Ioi 0)) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have key : (fun ε => ∫ v in Ioi 0, (Ioi (ε * a)).indicator
        (fun v => Real.exp (-v) * r B (v / ε)) v) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by positivity))]
    refine Tendsto.congr' key ?_
    have hD := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (μ := volume.restrict (Ioi (0 : ℝ))) (f := fun _ : ℝ => (0 : ℝ))
      (F := fun ε v => (Ioi (ε * a)).indicator (fun v => Real.exp (-v) * r B (v / ε)) v)
      (fun v => K / a * Real.exp (-v))
      (Eventually.of_forall fun ε => (Measurable.indicator
        ((Real.measurable_exp.comp measurable_neg).mul
          ((r_measurable B).comp (measurable_id.div_const ε))) measurableSet_Ioi).aestronglyMeasurable)
      ?_ hI ?_
    · rwa [integral_zero] at hD
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      refine Eventually.of_forall fun v => ?_
      by_cases hv : v ∈ Ioi (ε * a)
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          mul_comm]
        have hv' : a < v / ε := by rw [lt_div_iff₀ hε0]; linarith [show ε * a < v from hv]
        refine mul_le_mul_of_nonneg_right ((abs_r_le hBK hv'.le).trans ?_) (Real.exp_pos _).le
        exact div_le_div_of_nonneg_left hK0 ha0 hv'.le
      · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
      have hv0 : 0 < v := hv
      have hlim : Tendsto (fun ε : ℝ => K * Real.exp (-v) / v * ε) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => K * Real.exp (-v) / v * ε) (𝓝 0)
            (𝓝 (K * Real.exp (-v) / v * 0)) := tendsto_id.const_mul _
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      by_cases hvm : v ∈ Ioi (ε * a)
      · rw [Set.indicator_of_mem hvm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hv' : a < v / ε := by rw [lt_div_iff₀ hε0]; linarith [show ε * a < v from hvm]
        have hr := abs_r_le hBK hv'.le
        calc Real.exp (-v) * |r B (v / ε)| ≤ Real.exp (-v) * (K / (v / ε)) :=
              mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
          _ = K * Real.exp (-v) / v * ε := by field_simp
      · rw [Set.indicator_of_notMem hvm, norm_zero]; positivity

end

/- ### Abel summation to infinity -/

/-- `a_σ(n) = n^{−σ}` on primes. -/
def aσ (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then (n : ℝ) ^ (-σ) else 0

lemma summable_aσ {σ : ℝ} (hσ : 1 < σ) : Summable (aσ σ) := by
  refine (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).of_nonneg_of_le
    (fun n => by unfold aσ; split_ifs <;> positivity) (fun n => ?_)
  unfold aσ; split_ifs <;> [exact le_rfl; positivity]

section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

include hK0 hBK in
lemma P_le_log {t : ℝ} (ht : 2 ≤ t) : P t ≤ Real.log t + (|B| + K / Real.log 2) := by
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have h1 := (abs_le.mp (hBK t ht)).2
  have h2 := Real.log_le_sub_one_of_pos hlt
  have h3 : K / Real.log t ≤ K / Real.log 2 :=
    div_le_div_of_nonneg_left hK0 log_two_pos' (Real.log_le_log (by norm_num) ht)
  linarith [le_abs_self B]

include hK0 hBK in
lemma integrableOn_rpow_mul_P {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => t ^ (-(1 + ε)) * P t) (Ioi 2) := by
  set C0 := |B| + K / Real.log 2
  have hC0 : 0 ≤ C0 := by have := log_two_pos'; positivity
  have hi1 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε / 2) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul (2 / ε)
  have hi2 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul C0
  refine Integrable.mono' (hi1.add hi2)
    (((measurable_id.pow_const _).mul P_measurable).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht2 : 2 ≤ t := le_of_lt ht
  have ht0 : 0 < t := by linarith
  have hP := P_le_log hK0 hBK ht2
  have hlog := Real.log_le_rpow_div ht0.le (by positivity : 0 < ε / 2)
  have hw : 0 < t ^ (-(1 + ε)) := Real.rpow_pos_of_pos ht0 _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw, abs_of_nonneg (P_nonneg t)]
  have e : t ^ (-(1 + ε)) * (t ^ (ε / 2) / (ε / 2)) = 2 / ε * t ^ (-(1 + ε / 2)) := by
    rw [mul_div_assoc', ← Real.rpow_add ht0]
    field_simp
    ring_nf
  calc t ^ (-(1 + ε)) * P t ≤ t ^ (-(1 + ε)) * (t ^ (ε / 2) / (ε / 2) + C0) :=
        mul_le_mul_of_nonneg_left (by linarith) hw.le
    _ = 2 / ε * t ^ (-(1 + ε / 2)) + C0 * t ^ (-(1 + ε)) := by rw [mul_add, e]; ring

include hK0 hBK in
/-- `∑_p p^{−(1+ε)} = ε ∫₂^∞ t^{−(1+ε)} P(t) dt`. -/
lemma tsum_aσ_eq {ε : ℝ} (hε : 0 < ε) :
    ∑' n, aσ (1 + ε) n = ε * ∫ t in Ioi 2, t ^ (-(1 + ε)) * P t := by
  set c₁ : ℕ → ℝ := fun n => if n.Prime then 1 / n else 0 with hc₁
  have hPsum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c₁ k = P t := fun t => by
    rw [P, Finset.sum_filter]
  have hderiv : deriv (fun t : ℝ => t ^ (-ε)) = fun t => -ε * t ^ (-ε - 1) := Real.deriv_rpow_const' _
  have habel : ∀ N : ℕ, 2 ≤ N → ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k
      = (N : ℝ) ^ (-ε) * P N + ε * ∫ t in (2 : ℝ)..N, t ^ (-(1 + ε)) * P t := by
    intro N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h := sum_mul_eq_sub_integral_mul₁ c₁ (f := fun t : ℝ => t ^ (-ε))
      (by simp [hc₁]) (by simp [hc₁, Nat.not_prime_one]) (N : ℝ)
      (fun t ht => Real.differentiableAt_rpow_const_of_ne _ (by linarith [ht.1]))
      (by
        rw [hderiv]
        refine ContinuousOn.integrableOn_Icc fun t ht => ?_
        exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
          (Or.inl (by linarith [ht.1])))).continuousWithinAt)
    simp only [hPsum, hderiv] at h
    rw [Nat.floor_natCast] at h
    have hl : ∑ k ∈ Finset.Icc 0 N, (k : ℝ) ^ (-ε) * c₁ k = ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hc₁, aσ]
      split_ifs with hk
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.pos
        rw [show -(1 + ε) = -ε + -1 by ring, Real.rpow_add hk0, Real.rpow_neg_one, one_div]
      · simp
    rw [hl] at h
    rw [h, intervalIntegral.integral_of_le hN', ← integral_const_mul, sub_eq_add_neg, ← integral_neg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    rw [show -ε - 1 = -(1 + ε) by ring]
    ring
  -- limits along N → ∞
  have hsum := (summable_aσ (by linarith : 1 < 1 + ε)).hasSum.tendsto_sum_nat
  have hL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k) atTop
      (𝓝 (∑' n, aσ (1 + ε) n)) := by
    have := hsum.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp [Function.comp, Nat.range_succ_eq_Icc_zero]
  have hint := integrableOn_rpow_mul_P hK0 hBK hε
  have hI := intervalIntegral_tendsto_integral_Ioi 2 hint tendsto_natCast_atTop_atTop
  have hB0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-ε) * P N) atTop (𝓝 0) := by
    set C0 := |B| + K / Real.log 2
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ε) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
    have h2 := tendsto_rpow_neg_atTop hε
    have h3 : Tendsto (fun x : ℝ => Real.log x / x ^ ε + C0 * x ^ (-ε)) atTop (𝓝 0) := by
      simpa using h1.add (h2.const_mul C0)
    refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (by positivity) (P_nonneg _))
      ?_ (h3.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hP := P_le_log hK0 hBK hN'
    simp only [Function.comp]
    rw [Real.rpow_neg hN0.le, div_eq_mul_inv, mul_comm (Real.log N)]
    have : 0 ≤ ((N : ℝ) ^ ε)⁻¹ := by positivity
    nlinarith
  have hR : Tendsto (fun N : ℕ => (N : ℝ) ^ (-ε) * P N + ε * ∫ t in (2 : ℝ)..N, t ^ (-(1 + ε)) * P t)
      atTop (𝓝 (0 + ε * ∫ t in Ioi 2, t ^ (-(1 + ε)) * P t)) := hB0.add (hI.const_mul ε)
  rw [zero_add] at hR
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (habel N hN).symm

end


/-- `−log(1 − p^{−σ})` on primes. -/
def lt (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - (n : ℝ) ^ (-σ)) else 0

/-- `δ(p^{−σ}) = −log(1 − p^{−σ}) − p^{−σ}` on primes. -/
def dd (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - (n : ℝ) ^ (-σ)) - (n : ℝ) ^ (-σ) else 0

lemma rpow_neg_le_inv {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 1 ≤ σ) :
    0 ≤ (n : ℝ) ^ (-σ) ∧ (n : ℝ) ^ (-σ) ≤ 1 / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨by positivity, ?_⟩
  calc (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    _ = 1 / n := by rw [Real.rpow_neg_one, one_div]

lemma abs_delta_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    |-Real.log (1 - y) - y| ≤ 2 * y ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := y) (by rw [abs_of_nonneg h0]; linarith) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h
  rw [abs_of_nonneg h0] at h
  rw [show -Real.log (1 - y) - y = -(y + Real.log (1 - y)) by ring, abs_neg]
  refine h.trans ?_
  rw [show y ^ (1 + 1) = y ^ 2 by ring, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 - 2 * y)]

lemma abs_dd_le {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) : ‖dd σ n‖ ≤ 2 / (n : ℝ) ^ 2 := by
  unfold dd
  split_ifs with hp
  · obtain ⟨h0, h1⟩ := rpow_neg_le_inv hp.two_le hσ
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have h12 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    rw [Real.norm_eq_abs]
    refine (abs_delta_le h0 (h1.trans h12)).trans ?_
    have : ((n : ℝ) ^ (-σ)) ^ 2 ≤ (1 / n) ^ 2 := pow_le_pow_left₀ h0 h1 2
    rw [div_pow, one_pow] at this
    calc 2 * ((n : ℝ) ^ (-σ)) ^ 2 ≤ 2 * (1 / (n : ℝ) ^ 2) := by linarith
      _ = 2 / (n : ℝ) ^ 2 := by ring
  · simp only [norm_zero]; positivity

lemma summable_bound : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 2) := by
  have := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2
  simpa [div_eq_mul_inv] using this

lemma summable_dd {σ : ℝ} (hσ : 1 ≤ σ) : Summable (dd σ) :=
  Summable.of_norm_bounded summable_bound (abs_dd_le hσ)

lemma lt_eq (σ : ℝ) : lt σ = fun n => aσ σ n + dd σ n := by
  funext n; unfold lt aσ dd; split_ifs <;> ring

/-- `ζ(σ) = exp(∑_p −log(1 − p^{−σ}))` for real `σ > 1`. -/
lemma zeta_eq_exp {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta σ = ((Real.exp (∑' n, lt σ n) : ℝ) : ℂ) := by
  rw [← riemannZeta_eulerProduct_exp_log (s := σ) (by simpa using hσ), Complex.ofReal_exp,
    Complex.ofReal_tsum]
  congr 1
  have := tsum_subtype {p : ℕ | p.Prime} (fun n : ℕ => -Complex.log (1 - (n : ℂ) ^ (-(σ : ℂ))))
  refine this.trans (tsum_congr fun n => ?_)
  by_cases hp : n.Prime
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    obtain ⟨h0, h1⟩ := rpow_neg_le_inv hp.two_le hσ.le
    have h12 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hp), lt, if_pos hp,
      Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast]
  · rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hp), lt, if_neg hp,
      Complex.ofReal_zero]

lemma tendsto_one_add : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 1) := by
  have : Tendsto (fun ε : ℝ => 1 + ε) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
  rw [add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `log ζ(1 + ε) + log ε → 0`. -/
lemma tendsto_L_add_log :
    Tendsto (fun ε => (∑' n, lt (1 + ε) n) + Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  have hg : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 1).comp tendsto_one_add
      rw [Complex.ofReal_one] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
  have h1 := (Complex.continuous_re.tendsto _).comp (riemannZeta_residue_one.comp hg)
  simp only [Complex.one_re] at h1
  have h2 := h1.log one_ne_zero
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp]
  rw [zeta_eq_exp (by linarith), show (((1 + ε : ℝ) : ℂ) - 1) = ((ε : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_mul, Complex.ofReal_re, Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- `∑_p δ(p^{−(1+ε)}) → ∑_p δ(1/p)`. -/
lemma tendsto_tsum_dd :
    Tendsto (fun ε => ∑' n, dd (1 + ε) n) (𝓝[>] 0) (𝓝 (∑' n, dd 1 n)) := by
  refine tendsto_tsum_of_dominated_convergence summable_bound (fun k => ?_) ?_
  · unfold dd
    split_ifs with hp
    · have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      obtain ⟨_, h1⟩ := rpow_neg_le_inv hp.two_le le_rfl
      have hn2 : (2 : ℝ) ≤ k := by exact_mod_cast hp.two_le
      have h12 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
      have hc : ContinuousAt (fun σ : ℝ => (k : ℝ) ^ (-σ)) 1 :=
        continuousAt_const.rpow continuousAt_neg (Or.inl hk)
      have hc2 : ContinuousAt (fun σ : ℝ => -Real.log (1 - (k : ℝ) ^ (-σ)) - (k : ℝ) ^ (-σ)) 1 :=
        ((continuousAt_const.sub hc).log (by
          intro h; change (1 : ℝ) - (k : ℝ) ^ (-(1 : ℝ)) = 0 at h; linarith)).neg.sub hc
      exact hc2.tendsto.comp tendsto_one_add
    · exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact abs_dd_le (by linarith)


/- ### The constant -/

section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

include hK0 hBK in
/-- `∑_p p^{−(1+ε)} + log ε → B − γ`. -/
lemma tendsto_tsum_aσ_add_log :
    Tendsto (fun ε => (∑' n, aσ (1 + ε) n) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant + B)) := by
  have h2 : Tendsto (fun ε : ℝ => B * (2 : ℝ) ^ (-ε)) (𝓝[>] 0) (𝓝 B) := by
    have hc : Continuous (fun ε : ℝ => (2 : ℝ) ^ (-ε)) :=
      continuous_const.rpow continuous_neg (fun _ => Or.inl two_ne_zero)
    have := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul B
    simpa using this
  refine ((tendsto_eps_integral hK0 hBK).add h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [tsum_aσ_eq hK0 hBK hε]
  have hi1 := integrableOn_rpow_mul_P hK0 hBK hε
  have hi2 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul B
  have hsplit : ∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)
      = (∫ t in Ioi 2, t ^ (-(1 + ε)) * P t) - ∫ t in Ioi 2, B * t ^ (-(1 + ε)) := by
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  rw [hsplit, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by norm_num),
    show -(1 + ε) + 1 = -ε by ring]
  field_simp
  ring

include hK0 hBK in
/-- Mertens' constant: `B = γ − ∑_p δ(1/p)`. -/
lemma B_eq : B = Real.eulerMascheroniConstant - ∑' n, dd 1 n := by
  have h := (tendsto_tsum_aσ_add_log hK0 hBK).add tendsto_tsum_dd
  have h' : Tendsto (fun ε => (∑' n, lt (1 + ε) n) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant + B + ∑' n, dd 1 n)) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [lt_eq, (summable_aσ (by linarith)).tsum_add (summable_dd (by linarith))]
    ring
  have := tendsto_nhds_unique h' tendsto_L_add_log
  linarith

end

lemma dd_one (n : ℕ) : dd 1 n = if n.Prime then -Real.log (1 - 1 / n) - 1 / n else 0 := by
  unfold dd; rw [Real.rpow_neg_one, one_div]

/-- **Mertens' constant**: `∑_{p ≤ x} 1/p − log log x → γ + ∑_p (log(1 − 1/p) + 1/p)`. -/
theorem tendsto_sum_inv_prime_sub_log_log :
    Tendsto (fun x : ℝ => (∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x))
      atTop (𝓝 (Real.eulerMascheroniConstant
        + ∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0)) := by
  obtain ⟨B, K, hK0, hBK⟩ := MertensSecond.sum_inv_prime_explicit
  have hB := B_eq (B := B) hK0 hBK
  have hD : (∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0) = -∑' n, dd 1 n := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [dd_one]; split_ifs <;> ring
  rw [hD, ← sub_eq_add_neg, ← hB]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hK : Tendsto (fun x : ℝ => K / Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hK
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact hBK x hx

/-- **Mertens' third theorem**: `∏_{p ≤ x} (1 − 1/p)⁻¹ / log x → e^γ`. -/
theorem tendsto_prod_div_log :
    Tendsto (fun x : ℝ => (∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹) / Real.log x)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  obtain ⟨B, K, hK0, hBK⟩ := MertensSecond.sum_inv_prime_explicit
  have hB := B_eq (B := B) hK0 hBK
  have hM := tendsto_sum_inv_prime_sub_log_log
  have hD : (∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0) = -∑' n, dd 1 n := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [dd_one]; split_ifs <;> ring
  rw [hD] at hM
  have hpart : Tendsto (fun x : ℝ => ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n) atTop (𝓝 (∑' n, dd 1 n)) := by
    have h0 := (summable_dd le_rfl).hasSum.tendsto_sum_nat
    have h1 := h0.comp ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
    refine h1.congr fun x => ?_
    simp [Function.comp, Nat.range_succ_eq_Icc_zero]
  have hsum := hM.add hpart
  rw [show Real.eulerMascheroniConstant + -∑' n, dd 1 n + ∑' n, dd 1 n
    = Real.eulerMascheroniConstant by ring] at hsum
  refine ((Real.continuous_exp.tendsto _).comp hsum).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hfac : ∀ p ∈ Finset.filter (fun p => p.Prime) (Finset.Icc 0 ⌊x⌋₊), 0 < (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have : 0 < 1 - 1 / (p : ℝ) := by linarith
    positivity
  have hprod := Finset.prod_pos hfac
  have hlog : Real.log (∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹)
      = (∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) + ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n := by
    have hdd : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n
        = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (-Real.log (1 - 1 / (p : ℝ)) - 1 / p) := by
      simp only [dd_one]; rw [Finset.sum_filter]
    rw [Real.log_prod fun p hp => (hfac p hp).ne', hdd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_inv]; ring
  simp only [Function.comp]
  rw [show ∀ a b c : ℝ, a - b + c = (a + c) - b from fun a b c => by ring, ← hlog, Real.exp_sub,
    Real.exp_log hprod, Real.exp_log hlx]

end LeanClassics.MertensThird
end
end

-- Erdos50FC.AtE
section
/-
# Erdős #50 at the points `φ(m)/m` (rung R1)

For every `f` with `IsDistributionOfPhiRatio f` (formal-conjectures' wording) and every `m ≥ 1`, `f` has no
derivative at all, within `Icc 0 1`, at `t = φ(m)/m`. So the open statement `Erdos50.erdos_50` holds at every point
of `E = {φ(n)/n}`, including `t = 1`.

This is known mathematics (Erdős 1946, Thm 3, for `t = 1`; Toulmonde, Acta Arith. 121 (2006), for all of `E`, with
the exact asymptotic); the point here is the machine-checked version.

Proof (the "spike" to the left of `t`). Put `P = ∏_{p ≤ Y} p` with `Y ≥ m`. The integers `n = m·k` with
`1 ≤ k ≤ (N − 1)/m`, `k` coprime to `P`, `k ≥ 2` and `φ(k) ≥ (1 − ε)k` satisfy `t(1 − ε)n ≤ φ(n) < tn`.
Coprimality to `P` has density `ρ = φ(P)/P = ∏_{p ≤ Y}(1 − 1/p)`, and Markov's inequality on
`1 − φ(k)/k ≤ ∑_{p ∣ k} 1/p` (every such `p > Y`) removes at most a proportion `2/(εY)`. Hence
`f(t) − f(t(1 − ε)) ≥ (ρ − 2/(εY))/m`. With `Y ≈ ε⁻²` and Mertens' third theorem, `ρ ≫ 1/log(1/ε)`, so the
left difference quotient is `≫ 1/(ε log(1/ε)) → ∞`, which no derivative allows.
-/

open Filter Finset Real Topology
open scoped Nat

noncomputable section

namespace Erdos50
namespace AtE

/- ### Elementary inequalities -/

lemma one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      prod_nonneg fun i hi => by linarith [h1 i (mem_insert_of_mem hi)]
    have hP1 : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      Finset.prod_le_one (fun i hi => by linarith [h1 i (mem_insert_of_mem hi)])
        (fun i hi => by linarith [h0 i (mem_insert_of_mem hi)])
    have ha0 := h0 j (mem_insert_self j s)
    have ha1 := h1 j (mem_insert_self j s)
    nlinarith

/-- `φ(k) = k ∏_{p ∣ k} (1 − 1/p)` over `ℝ`. -/
lemma totient_eq_mul_prod (k : ℕ) :
    (φ k : ℝ) = k * ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors k)
  simpa [one_div] using h


/- ### Partial densities as finset counts -/


/- ### The primorial-type product `P_Y = ∏_{p ≤ Y} p` -/

/-- Primes up to `Y`, as the filter used in `LeanClassics.MertensThird`. -/
def primesTo (Y : ℕ) : Finset ℕ := (Finset.Icc 0 Y).filter Nat.Prime

/-- `P_Y = ∏_{p ≤ Y} p`. -/
def bigP (Y : ℕ) : ℕ := ∏ p ∈ primesTo Y, p

/-- `ρ_Y = ∏_{p ≤ Y} (1 − 1/p)`. -/
def rho (Y : ℕ) : ℝ := ∏ p ∈ primesTo Y, (1 - 1 / (p : ℝ))

lemma bigP_pos (Y : ℕ) : 0 < bigP Y :=
  Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

lemma primeFactors_bigP (Y : ℕ) : (bigP Y).primeFactors = primesTo Y :=
  Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp hp).2

lemma totient_bigP (Y : ℕ) : (φ (bigP Y) : ℝ) = bigP Y * rho Y := by
  rw [totient_eq_mul_prod, primeFactors_bigP, rho]





/- ### Counting integers coprime to `P` -/



/- ### Markov's inequality for the bad `k` -/



/- ### The spike to the left of `t = φ(m)/m` -/




end AtE
end Erdos50

end
end

-- Erdos50FC.Main
section
/-
# Erdős #50 holds at every point of `E = {φ(m)/m}` (rung R1)

`Erdos50.AtE.no_deriv_at_totient_ratio`: for every `f` with `IsDistributionOfPhiRatio f` and every `m ≥ 1`,
there is no `y` (positive or not) with `HasDerivWithinAt f y (Icc 0 1) (φ m / m)`.

`Erdos50.AtE.erdos_50_on_E` restates it in the shape of formal-conjectures' open `erdos_50`, restricted to
`x ∈ E`.
-/

open Filter Set Finset Real Topology
open scoped Nat

namespace Erdos50
namespace AtE




end AtE
end Erdos50
end

-- Erdos50FC.Residual
section
/-
# Erdős #50 on a residual set (rung R3)

For every `f` with `IsDistributionOfPhiRatio f` (formal-conjectures' wording), the points `x ∈ [0,1]` at which the
upper right Dini derivative of `f` is `+∞` contain `G ∩ [0,1]` for a dense `G_δ` set `G ⊆ ℝ`: precisely, *residually
many* real `x` (`∀ᶠ x in residual ℝ`) satisfy
`x ∈ Icc 0 1 → ∀ M, ∃ t ∈ Icc 0 1, x < t < x + 1/(M+1), (f t − f x)/(t − x) > M`.
At such `x`, `f` has no derivative within `Icc 0 1` (of any value). So formal-conjectures' open `erdos_50` holds on a
comeagre subset of `[0,1]`.

Published incumbents say "dense set" (Erdős 1974, remark) and "dense continuum" (erdosproblemaday report, 2026-07-27,
unrefereed); comeagre is stronger, but routine for a monotone function with a dense set of one-sided infinite spikes,
so this is folklore-level made explicit, not new mathematics. It says nothing about Lebesgue measure: the trace of
the set on `[0,1]` is Lebesgue-null (`f` is monotone, so it has a finite derivative a.e.), and the open problem lives
on its complement.

Proof.
1. (`eventually_left_gt`) At `t = φ(m)/m`, for every `K`, eventually as `ε → 0⁺`, `K ε < f t − f (t(1 − ε))`
   (the R1 spike with `Y = ⌊ε⁻²⌋` and Mertens).
2. (`exists_left_interval`) Hence every `x` in a left interval `(t − r, t)` has `(f t − f x)/(t − x) > M`.
3. (`totient_ratio_dense`) `E = {φ(m)/m}` is dense in `[0,1]`: walk down the partial products of `(1 − 1/p)` over
   primes `p ≥ P₀` (steps `≤ 1/P₀`; they reach any `b > 0` because `∑ 1/p = ∞`).
4. So `U_M = interior {x : good at level M} ∪ (Icc 0 1)ᶜ` is open and dense, and Baire (`residual ℝ` is closed
   under countable intersections) finishes.
-/

open Filter Set Finset Real Topology
open scoped Nat

noncomputable section

namespace Erdos50
namespace Residual

open AtE

/- ### 1. The left spike beats every line -/


/- ### 2. Good points at level `M` -/



/- ### 3. `E = {φ(m)/m}` is dense in `[0,1]` -/

/-- Primes in `[P, L)`. -/
def primesIco (P L : ℕ) : Finset ℕ := (Finset.Ico P L).filter Nat.Prime

/-- `s(P, L) = ∏_{P ≤ p < L} (1 − 1/p)`. -/
def sprod (P L : ℕ) : ℝ := ∏ p ∈ primesIco P L, (1 - 1 / (p : ℝ))




/-- The partial products over primes `≥ P` fall below every `b > 0` (`∑ 1/p = ∞`). -/
lemma exists_sprod_lt (P : ℕ) {b : ℝ} (hb : 0 < b) : ∃ L, P ≤ L ∧ sprod P L < b := by
  -- partial sums of 1/p over primes diverge
  have hns : ¬ Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n)) :=
    not_summable_one_div_on_primes
  have hT : Tendsto (fun L : ℕ => ∑ n ∈ Finset.range L,
      Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => Set.indicator_nonneg (fun n _ => by positivity) n)).mp hns
  set C : ℝ := ∑ n ∈ Finset.range P, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n
  obtain ⟨L, hL⟩ := (hT.eventually (eventually_ge_atTop (C + Real.log b⁻¹ + 1))).and
    (eventually_ge_atTop P) |>.exists
  refine ⟨L, hL.2, ?_⟩
  -- ∑_{P ≤ p < L} 1/p ≥ log(1/b) + 1
  have hsplit : ∑ n ∈ Finset.range L, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n =
      C + ∑ p ∈ primesIco P L, 1 / (p : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hL.2]
    congr 1
    rw [primesIco, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime <;> simp [Set.indicator, hn]
  have hS : Real.log b⁻¹ + 1 ≤ ∑ p ∈ primesIco P L, 1 / (p : ℝ) := by linarith [hL.1]
  -- ∏ (1 − 1/p) ≤ exp(−∑ 1/p)
  have hexp : sprod P L ≤ Real.exp (-∑ p ∈ primesIco P L, 1 / (p : ℝ)) := by
    rw [sprod, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have := (Finset.mem_filter.mp hp).2.one_lt
      have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast this.le
      linarith
    · intro p _
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
  calc sprod P L ≤ Real.exp (-∑ p ∈ primesIco P L, 1 / (p : ℝ)) := hexp
    _ ≤ Real.exp (-(Real.log b⁻¹ + 1)) := Real.exp_le_exp.mpr (by linarith)
    _ < Real.exp (-(Real.log b⁻¹)) := Real.exp_lt_exp.mpr (by linarith)
    _ = b := by rw [Real.log_inv, neg_neg, Real.exp_log hb]


/- ### 4. Baire -/




/- ### 5. The results -/





end Residual
end Erdos50

end
end

-- Erdos50FC.Continuous
section
/-
# Erdős #50, rung R4a: the distribution function is continuous on `[0,1]`

For every `f` with `IsDistributionOfPhiRatio f` (formal-conjectures' wording), `ContinuousOn f (Icc 0 1)`. This is
the first conjunct of FC's `IsPurelySingularOn f (Icc 0 1)` (statement `erdos_50_singular`, Erdős 1939; continuity
itself is Schoenberg 1928). Known mathematics; the point is the machine-checked version from FC's hypothesis alone.

Proof (a Lévy-type "no atom" argument; nothing beyond `hf` is assumed).

Fix `N ≥ 2`, `Q = {p ≤ N prime}`, `T(n) = {p ∈ Q : p ∣ n}`, `h_T = ∏_{p∈T} (1 − 1/p)` and
`Z_T(c) = {n : T(n) = T, φ(n) < c n}`.

1. *Self-similarity* (`hd_selfsim`, `Z_selfsim`). For `p ∈ T`, `n ∈ Z_T(c)` iff `p ∣ n` and `n/p ∈ Z_T(c)` or
   `n/p ∈ Z_{T∖p}(c/(1 − 1/p))`. So the counting function satisfies `#W(b) = #W(⌈b/p⌉) + #U(⌈b/p⌉)`, and a
   contraction argument (`tendsto_of_contract`) gives `d(Z_T(c)) = d(Z_{T∖p}(c/(1−1/p)))/(p − 1)` whenever the
   right-hand density exists.
2. *Existence* (`Z_exists`). Induction on `j` with `c (1 + 1/N)^j > 1`: for `T ≠ ∅` use 1. one level down;
   `Z_∅(c) = S(c) ∖ ⋃_{T ≠ ∅} Z_T(c)` with `S(c) = {φ(n) < cn}` of density `f(c)` by `hf`. Closed form
   (`hd_Z_closed`): `d(Z_T(c)) = G(c/h_T)/∏_{p∈T}(p − 1)`, `G = d(Z_∅(·))`.
3. *The `h_T` are distinct* (`h_inj`): if `h_A = h_B` with `A, B` disjoint sets of primes then
   `φ(a) b = φ(b) a` for `a = ∏A`, `b = ∏B` coprime, so `a ∣ φ(a)`, `a = 1`.
4. *Band bound* (`band_le`). For `c > 0` and small `ε`, the intervals `[(c−ε)/h_T, (c+ε)/h_T)` are disjoint, so
   `F(c+ε) − F(c−ε) = ∑_T (G((c+ε)/h_T) − G((c−ε)/h_T))/∏(p−1) ≤ d(⋃_T bands) ≤ d{T(n) = ∅} = ∏_{p ≤ N}(1 − 1/p)`,
   which tends to 0 (`∑ 1/p = ∞`, R3's `exists_sprod_lt`).
5. *At `c = 0`* (`hd_S_small`): Markov on `∑_{p ∣ n, p > Y} 1/p` gives `d{φ(n) < εn} ≤ 4/Y` for `ε ≤ ρ_Y/2`.
-/

open Filter Finset Real Topology
open scoped Nat

noncomputable section

namespace Erdos50
namespace Cont

open AtE

/- ### 0. Densities: counting, finite additivity, monotonicity -/

/-- The counting function `#(S ∩ [0, b))`. -/
def cnt (S : Set ℕ) (b : ℕ) : ℕ := (S ∩ Set.Iio b).ncard

lemma finite_inter_Iio (S : Set ℕ) (b : ℕ) : (S ∩ Set.Iio b).Finite :=
  (Set.finite_Iio b).inter_of_right S

lemma pd_eq (S : Set ℕ) (b : ℕ) : S.partialDensity Set.univ b = (cnt S b : ℝ) / b := by
  have h2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by ext n; simp
  simp only [Set.partialDensity, Set.inter_univ, h2, Set.ncard_coe_finset, Finset.card_range, cnt]

lemma hasDensity_iff (S : Set ℕ) (a : ℝ) :
    S.HasDensity a ↔ Tendsto (fun b : ℕ => (cnt S b : ℝ) / b) atTop (𝓝 a) := by
  unfold Set.HasDensity
  simp only [pd_eq]

lemma cnt_le (S : Set ℕ) (b : ℕ) : cnt S b ≤ b := by
  calc cnt S b ≤ (Set.Iio b).ncard := Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio b)
    _ = b := by
      rw [show (Set.Iio b : Set ℕ) = ↑(Finset.range b) by ext; simp, Set.ncard_coe_finset,
        Finset.card_range]

lemma cnt_mono {A B : Set ℕ} (h : A ⊆ B) (b : ℕ) : cnt A b ≤ cnt B b :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h) (finite_inter_Iio B b)

lemma cnt_union {A B : Set ℕ} (h : Disjoint A B) (b : ℕ) : cnt (A ∪ B) b = cnt A b + cnt B b := by
  unfold cnt
  rw [Set.union_inter_distrib_right]
  exact Set.ncard_union_eq (h.mono Set.inter_subset_left Set.inter_subset_left)
    (finite_inter_Iio A b) (finite_inter_Iio B b)

lemma hd_union {A B : Set ℕ} {a b : ℝ} (hA : A.HasDensity a) (hB : B.HasDensity b) (h : Disjoint A B) :
    (A ∪ B).HasDensity (a + b) := by
  rw [hasDensity_iff] at *
  have := hA.add hB
  refine this.congr (fun x => ?_)
  rw [cnt_union h]; push_cast; ring

lemma hd_diff {A B : Set ℕ} {a b : ℝ} (hA : A.HasDensity a) (hB : B.HasDensity b) (h : B ⊆ A) :
    (A \ B).HasDensity (a - b) := by
  rw [hasDensity_iff] at *
  have := hA.sub hB
  refine this.congr (fun x => ?_)
  have hu : A = (A \ B) ∪ B := (Set.sdiff_union_of_subset h).symm
  have hc : cnt A x = cnt (A \ B) x + cnt B x := by
    conv_lhs => rw [hu]
    exact cnt_union Set.disjoint_sdiff_left x
  rw [hc]; push_cast; ring

lemma hd_le {A B : Set ℕ} {a b : ℝ} (hA : A.HasDensity a) (hB : B.HasDensity b) (h : A ⊆ B) : a ≤ b := by
  rw [hasDensity_iff] at *
  refine le_of_tendsto_of_tendsto' hA hB (fun x => ?_)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast cnt_mono h x

lemma hd_unique {A : Set ℕ} {a b : ℝ} (ha : A.HasDensity a) (hb : A.HasDensity b) : a = b :=
  tendsto_nhds_unique ha hb

lemma hd_nonneg {A : Set ℕ} {a : ℝ} (ha : A.HasDensity a) : 0 ≤ a := by
  rw [hasDensity_iff] at ha
  exact ge_of_tendsto' ha (fun x => by positivity)

lemma hd_empty : (∅ : Set ℕ).HasDensity 0 := by
  rw [hasDensity_iff]
  have : (fun b : ℕ => (cnt ∅ b : ℝ) / b) = fun _ => 0 := by
    funext b; simp [cnt]
  rw [this]; exact tendsto_const_nhds

lemma hd_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) (Y : ι → Set ℕ) (d : ι → ℝ)
    (hY : ∀ i ∈ s, (Y i).HasDensity (d i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Y i) (Y j)) :
    (⋃ i ∈ s, Y i).HasDensity (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hd_empty
  | insert k s hk ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
    refine hd_union (hY k (mem_insert_self k s))
      (ih (fun i hi => hY i (mem_insert_of_mem hi))
        (fun i hi j hj hij => hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)) ?_
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hdisj k (mem_insert_self k s) i (mem_insert_of_mem hi) (by rintro rfl; exact hk hi)

/- ### 1. A contraction lemma and the self-similar density -/

lemma tendsto_of_contract (a r s : ℕ → ℝ) (σ : ℕ → ℕ) (M : ℝ) (hM : ∀ b, |a b| ≤ M)
    (hσ : Tendsto σ atTop atTop) {ρ τ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hr : Tendsto r atTop (𝓝 ρ)) (hs : Tendsto s atTop (𝓝 τ))
    (h : ∀ᶠ b in atTop, a b = r b * (a (σ b) + s b)) :
    Tendsto a atTop (𝓝 (ρ * τ / (1 - ρ))) := by
  set v := ρ * τ / (1 - ρ) with hv_def
  have h1ρ : 0 < 1 - ρ := by linarith
  have hvfix : ρ * (v + τ) - v = 0 := by
    rw [hv_def]; field_simp; ring
  set θ := (1 + ρ) / 2 with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hrθ : ∀ᶠ b in atTop, |r b| ≤ θ := by
    have := hr.eventually (Ioo_mem_nhds (show -θ < ρ by linarith) (show ρ < θ by linarith))
    filter_upwards [this] with b hb
    exact abs_le.mpr ⟨hb.1.le, hb.2.le⟩
  -- error term
  set e : ℕ → ℝ := fun b => r b * (v + s b) - v
  have he : Tendsto e atTop (𝓝 0) := by
    have := (hr.mul ((tendsto_const_nhds (x := v)).add hs)).sub (tendsto_const_nhds (x := v))
    rw [hvfix] at this
    exact this
  have hrel : ∀ᶠ b in atTop, a b - v = r b * (a (σ b) - v) + e b := by
    filter_upwards [h] with b hb
    rw [hb]; simp only [e]; ring
  set B := M + |v|
  have hB : ∀ b, |a b - v| ≤ B := fun b => by
    calc |a b - v| ≤ |a b| + |v| := abs_sub _ _
      _ ≤ B := by linarith [hM b]
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ := η * (1 - θ) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; have : 0 < 1 - θ := by linarith
                         positivity
  have heδ : ∀ᶠ b in atTop, |e b| ≤ δ := by
    have := he.eventually (Metric.closedBall_mem_nhds 0 hδ0)
    filter_upwards [this] with b hb
    simpa [Metric.mem_closedBall, Real.dist_eq] using hb
  have hclaim : ∀ k : ℕ, ∀ᶠ b in atTop, |a b - v| ≤ θ ^ k * B + δ / (1 - θ) := by
    intro k
    induction k with
    | zero =>
      refine Eventually.of_forall (fun b => ?_)
      have : 0 ≤ δ / (1 - θ) := by have : 0 < 1 - θ := by linarith
                                   positivity
      simp only [pow_zero, one_mul]
      linarith [hB b]
    | succ k ih =>
      have ih' := hσ.eventually ih
      filter_upwards [ih', hrθ, heδ, hrel] with b hb1 hb2 hb3 hb4
      rw [hb4]
      have h1θ : 0 < 1 - θ := by linarith
      calc |r b * (a (σ b) - v) + e b| ≤ |r b * (a (σ b) - v)| + |e b| := abs_add_le _ _
        _ = |r b| * |a (σ b) - v| + |e b| := by rw [abs_mul]
        _ ≤ θ * (θ ^ k * B + δ / (1 - θ)) + δ := by
            have := abs_nonneg (a (σ b) - v)
            have := abs_nonneg (r b)
            gcongr
        _ = θ ^ (k + 1) * B + δ / (1 - θ) := by
            field_simp; ring
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, θ ^ k * B < η / 2 := by
    by_cases hB0' : B = 0
    · exact ⟨0, by rw [hB0']; linarith⟩
    · have hBp : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB0')
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < η / 2 / B by positivity) hθ1
      refine ⟨k, ?_⟩
      rw [lt_div_iff₀ hBp] at hk
      exact hk
  filter_upwards [hclaim k] with b hb
  rw [Real.dist_eq]
  have : δ / (1 - θ) = η / 2 := by
    rw [hδ]; have : (1 - θ) ≠ 0 := by linarith
    field_simp
  linarith

/-- `#{n < b : n ∈ W} = #{m < ⌈b/p⌉ : m ∈ W ∪ U}` when `n ∈ W ↔ p ∣ n ∧ n/p ∈ W ∪ U`. -/
lemma cnt_selfsim {W U : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hW : ∀ n, n ∈ W ↔ p ∣ n ∧ (n / p ∈ W ∨ n / p ∈ U)) (b : ℕ) :
    cnt W b = cnt (W ∪ U) ((b + p - 1) / p) := by
  have hp0 : 0 < p := by omega
  have himg : W ∩ Set.Iio b = (fun m => p * m) '' ((W ∪ U) ∩ Set.Iio ((b + p - 1) / p)) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_image, Set.mem_union]
    constructor
    · rintro ⟨hn, hnb⟩
      have h := (hW n).mp hn
      refine ⟨n / p, ⟨h.2, ?_⟩, Nat.mul_div_cancel' h.1⟩
      have hc := Nat.div_mul_cancel h.1
      have : n / p + 1 ≤ (b + p - 1) / p := by
        rw [Nat.le_div_iff_mul_le hp0, add_mul, one_mul, hc]; omega
      omega
    · rintro ⟨m, ⟨hm, hmb⟩, rfl⟩
      refine ⟨(hW (p * m)).mpr ⟨dvd_mul_right p m, by rwa [Nat.mul_div_cancel_left m hp0]⟩, ?_⟩
      have h1 : m + 1 ≤ (b + p - 1) / p := hmb
      rw [Nat.le_div_iff_mul_le hp0, add_mul, one_mul] at h1
      rw [mul_comm]
      set q := m * p
      omega
  unfold cnt
  rw [himg, Set.ncard_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_left hp0 hxy)]


lemma hd_selfsim {W U : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hW : ∀ n, n ∈ W ↔ p ∣ n ∧ (n / p ∈ W ∨ n / p ∈ U)) (hdisj : Disjoint W U) {u : ℝ}
    (hU : U.HasDensity u) : W.HasDensity (u / ((p : ℝ) - 1)) := by
  have hp0 : 0 < p := by omega
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set σ : ℕ → ℕ := fun b => (b + p - 1) / p with hσdef
  have hσ : Tendsto σ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨B * p, fun b hb => ?_⟩
    simp only [hσdef]
    rw [Nat.le_div_iff_mul_le hp0]; omega
  -- bounds on σ b
  have hσup : ∀ b : ℕ, (σ b : ℝ) ≤ b / p + 1 := by
    intro b
    have h1 : (σ b : ℝ) ≤ ((b + p - 1 : ℕ) : ℝ) / p := Nat.cast_div_le
    have h2 : ((b + p - 1 : ℕ) : ℝ) ≤ b + p := by
      have : b + p - 1 ≤ b + p := by omega
      exact_mod_cast this
    calc (σ b : ℝ) ≤ ((b + p - 1 : ℕ) : ℝ) / p := h1
      _ ≤ (b + p) / p := by gcongr
      _ = b / p + 1 := by field_simp
  have hσlo : ∀ b : ℕ, (b : ℝ) / p ≤ σ b := by
    intro b
    have h := Nat.div_add_mod (b + p - 1) p
    have hm := Nat.mod_lt (b + p - 1) hp0
    have : b ≤ p * σ b := by simp only [hσdef]; omega
    rw [div_le_iff₀ (by positivity)]
    have : (b : ℝ) ≤ p * σ b := by exact_mod_cast this
    linarith
  set a : ℕ → ℝ := fun b => (cnt W b : ℝ) / b
  set r : ℕ → ℝ := fun b => (σ b : ℝ) / b
  set s : ℕ → ℝ := fun b => (cnt U (σ b) : ℝ) / σ b
  have hr : Tendsto r atTop (𝓝 (1 / p)) := by
    have hlo : Tendsto (fun b : ℕ => (1 / p : ℝ) - 0 * (1 / (b : ℝ))) atTop (𝓝 (1 / p)) := by
      simpa using (tendsto_const_nhds (x := (1 / p : ℝ)))
    have hup : Tendsto (fun b : ℕ => (1 / p : ℝ) + 1 / (b : ℝ)) atTop (𝓝 (1 / p)) := by
      simpa using (tendsto_const_nhds (x := (1 / p : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with b hb
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      simp only [r, zero_mul, sub_zero]
      rw [le_div_iff₀ hb']
      have := hσlo b
      calc 1 / (p : ℝ) * b = b / p := by ring
        _ ≤ σ b := this
    · filter_upwards [eventually_gt_atTop 0] with b hb
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      simp only [r]
      rw [div_le_iff₀ hb']
      have := hσup b
      calc (σ b : ℝ) ≤ b / p + 1 := this
        _ = (1 / p + 1 / b) * b := by field_simp
  have hs : Tendsto s atTop (𝓝 u) := by
    rw [hasDensity_iff] at hU
    exact hU.comp hσ
  have hrel : ∀ᶠ b in atTop, a b = r b * (a (σ b) + s b) := by
    filter_upwards [eventually_gt_atTop 0] with b hb
    have hσ0 : 0 < σ b := Nat.div_pos (by omega) hp0
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hσ' : (σ b : ℝ) ≠ 0 := by exact_mod_cast hσ0.ne'
    simp only [a, r, s]
    rw [cnt_selfsim hp hW b, cnt_union hdisj]
    change _ = ((((b + p - 1) / p : ℕ) : ℝ) / b) * (_ / (((b + p - 1) / p : ℕ) : ℝ) + _ / (((b + p - 1) / p : ℕ) : ℝ))
    have hσ'' : (((b + p - 1) / p : ℕ) : ℝ) ≠ 0 := hσ'
    push_cast
    field_simp
    rfl
  have hM : ∀ b, |a b| ≤ 1 := by
    intro b
    simp only [a]
    rw [abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · rw [div_le_one (by exact_mod_cast hb)]; exact_mod_cast cnt_le W b
  have hρ1 : (1 / p : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have := tendsto_of_contract a r s σ 1 hM hσ (by positivity) hρ1 hr hs hrel
  rw [hasDensity_iff]
  convert this using 2
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/- ### 2. The sets `Z_T(c)` -/

/-- `T(n) = {p ≤ N prime : p ∣ n}`. -/
def Tn (N n : ℕ) : Finset ℕ := (primesTo N).filter (· ∣ n)

/-- `h_T = ∏_{p ∈ T} (1 − 1/p)`. -/
def h (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1 - 1 / (p : ℝ))

/-- `w_T = ∏_{p ∈ T} (p − 1)`. -/
def w (T : Finset ℕ) : ℝ := ∏ p ∈ T, ((p : ℝ) - 1)

/-- `S(c) = {n : φ(n) < c n}`. -/
def S (c : ℝ) : Set ℕ := {n | (φ n : ℝ) < c * n}

/-- `Z_T(c) = {n : T(n) = T, φ(n) < c n}`. -/
def Z (N : ℕ) (T : Finset ℕ) (c : ℝ) : Set ℕ := {n | Tn N n = T ∧ (φ n : ℝ) < c * n}

lemma prime_of_mem_primesTo {N p : ℕ} (hp : p ∈ primesTo N) : p.Prime := (Finset.mem_filter.mp hp).2

lemma one_sub_inv_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact this
  linarith

lemma h_pos {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : 0 < h T :=
  Finset.prod_pos fun p hp => one_sub_inv_pos (hT p hp)

lemma w_ge_one {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : 1 ≤ w T := by
  unfold w
  induction T using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    rw [Finset.prod_insert hq]
    have h1 := ih (fun p hp => hT p (mem_insert_of_mem hp))
    have : (2 : ℝ) ≤ q := by exact_mod_cast (hT q (mem_insert_self q T)).two_le
    nlinarith

lemma not_mem_Z_zero (N : ℕ) (T : Finset ℕ) (c : ℝ) : 0 ∉ Z N T c := by
  simp [Z]

lemma Tn_mul_of_dvd {N p m : ℕ} (hp : p ∈ primesTo N) (hpm : p ∣ m) : Tn N (p * m) = Tn N m := by
  ext q
  simp only [Tn, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hqd⟩
    refine ⟨hq, ?_⟩
    rcases (Nat.Prime.dvd_mul (prime_of_mem_primesTo hq)).mp hqd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq (prime_of_mem_primesTo hq) (prime_of_mem_primesTo hp)).mp h1
      subst this; exact hpm
    · exact h1
  · rintro ⟨hq, hqd⟩; exact ⟨hq, Dvd.dvd.mul_left hqd p⟩

lemma Tn_mul_of_not_dvd {N p m : ℕ} (hp : p ∈ primesTo N) :
    Tn N (p * m) = insert p (Tn N m) := by
  ext q
  simp only [Tn, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hq, hqd⟩
    rcases (Nat.Prime.dvd_mul (prime_of_mem_primesTo hq)).mp hqd with h1 | h1
    · left
      exact (Nat.prime_dvd_prime_iff_eq (prime_of_mem_primesTo hq) (prime_of_mem_primesTo hp)).mp h1
    · right; exact ⟨hq, h1⟩
  · rintro (rfl | ⟨hq, hqd⟩)
    · exact ⟨hp, dvd_mul_right _ _⟩
    · exact ⟨hq, Dvd.dvd.mul_left hqd p⟩

lemma mem_Tn {N p n : ℕ} : p ∈ Tn N n ↔ p ∈ primesTo N ∧ p ∣ n := Finset.mem_filter

/-- Membership of `p m` in `Z_T(c)`, for `p ∈ T`. -/
lemma mul_mem_Z {N p : ℕ} {T : Finset ℕ} (hT : T ⊆ primesTo N) (hpT : p ∈ T) (c : ℝ) (m : ℕ) :
    p * m ∈ Z N T c ↔ (m ∈ Z N T c ∨ m ∈ Z N (T.erase p) (c / (1 - 1 / (p : ℝ)))) := by
  have hpQ := hT hpT
  have hp := prime_of_mem_primesTo hpQ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos := one_sub_inv_pos hp
  by_cases hpm : p ∣ m
  · rw [show Z N T c = {n | Tn N n = T ∧ (φ n : ℝ) < c * n} from rfl]
    simp only [Z, Set.mem_ofPred_eq, Tn_mul_of_dvd hpQ hpm]
    have hne : Tn N m ≠ T.erase p := by
      intro h'
      have : p ∈ Tn N m := mem_Tn.mpr ⟨hpQ, hpm⟩
      rw [h'] at this; simp at this
    rw [Nat.totient_mul_of_prime_of_dvd hp hpm]
    push_cast
    have hp0 : (0 : ℝ) < p := by linarith
    constructor
    · rintro ⟨h1, h2⟩
      left; exact ⟨h1, by nlinarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by nlinarith⟩
      · exact absurd h1 hne
  · simp only [Z, Set.mem_ofPred_eq, Tn_mul_of_not_dvd (m := m) hpQ]
    have hpn : p ∉ Tn N m := fun h' => hpm (mem_Tn.mp h').2
    have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm
    rw [Nat.totient_mul hcop, Nat.totient_prime hp]
    have hins : insert p (Tn N m) = T ↔ Tn N m = T.erase p := by
      constructor
      · rintro rfl; rw [Finset.erase_insert hpn]
      · rintro h'; rw [h', Finset.insert_erase hpT]
    rw [hins]
    have hTm : Tn N m ≠ T := fun h' => hpn (h' ▸ hpT)
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le]; simp
    push_cast [hcast]
    have hp0 : (0 : ℝ) < p := by linarith
    have hkey : ((p : ℝ) - 1) * φ m < c * (p * m) ↔ (φ m : ℝ) < c / (1 - 1 / p) * m := by
      have : c / (1 - 1 / (p : ℝ)) = c * p / (p - 1) := by
        field_simp
      rw [this, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
      constructor <;> intro h' <;> linarith
    constructor
    · rintro ⟨h1, h2⟩; right; exact ⟨h1, hkey.mp (by linarith)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd h1 hTm
      · exact ⟨h1, by have := hkey.mpr h2; linarith⟩

lemma Z_selfsim {N p : ℕ} {T : Finset ℕ} (hT : T ⊆ primesTo N) (hpT : p ∈ T) (c : ℝ) (n : ℕ) :
    n ∈ Z N T c ↔ p ∣ n ∧ (n / p ∈ Z N T c ∨ n / p ∈ Z N (T.erase p) (c / (1 - 1 / (p : ℝ)))) := by
  have hpQ := hT hpT
  constructor
  · intro hn
    have hpn : p ∣ n := by
      have : p ∈ Tn N n := by rw [hn.1]; exact hpT
      exact (mem_Tn.mp this).2
    refine ⟨hpn, ?_⟩
    rw [← mul_mem_Z hT hpT c (n / p), Nat.mul_div_cancel' hpn]
    exact hn
  · rintro ⟨hpn, h'⟩
    rw [← mul_mem_Z hT hpT c (n / p), Nat.mul_div_cancel' hpn] at h'
    exact h'

lemma Z_disjoint_erase {N p : ℕ} {T : Finset ℕ} (hpT : p ∈ T) (c c' : ℝ) :
    Disjoint (Z N T c) (Z N (T.erase p) c') := by
  rw [Set.disjoint_left]
  rintro n ⟨h1, -⟩ ⟨h2, -⟩
  rw [h1] at h2
  have : p ∈ T.erase p := h2 ▸ hpT
  simp at this

/-- **Self-similarity**: `d Z_T(c) = d Z_{T∖p}(c/(1−1/p)) / (p − 1)`. -/
lemma hd_Z_insert {N p : ℕ} {T : Finset ℕ} (hT : T ⊆ primesTo N) (hpT : p ∈ T) (c : ℝ) {u : ℝ}
    (hu : (Z N (T.erase p) (c / (1 - 1 / (p : ℝ)))).HasDensity u) :
    (Z N T c).HasDensity (u / ((p : ℝ) - 1)) :=
  hd_selfsim (prime_of_mem_primesTo (hT hpT)).two_le (Z_selfsim hT hpT c) (Z_disjoint_erase hpT _ _) hu


/- ### 3. Base case: integers with no prime factor `≤ N` -/

lemma cnt_eq_card (A : Set ℕ) [DecidablePred (· ∈ A)] (b : ℕ) :
    cnt A b = ((Finset.range b).filter (· ∈ A)).card := by
  unfold cnt
  have : A ∩ Set.Iio b = ↑((Finset.range b).filter (· ∈ A)) := by ext n; simp [and_comm]
  rw [this, Set.ncard_coe_finset]

lemma card_coprime_range_mul (P k : ℕ) :
    ((Finset.range (k * P)).filter (P.Coprime ·)).card = k * φ P := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.range ((k + 1) * P) = Finset.range (k * P) ∪ Finset.Ico (k * P) (k * P + P) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, show (k + 1) * P = k * P + P by ring]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (by
        rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

lemma hd_coprime {P : ℕ} (hP : 0 < P) : {n : ℕ | P.Coprime n}.HasDensity ((φ P : ℝ) / P) := by
  rw [hasDensity_iff]
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hcnt : ∀ b, cnt {n : ℕ | P.Coprime n} b = ((Finset.range b).filter (P.Coprime ·)).card := by
    intro b; rw [cnt_eq_card]; rfl
  have hlo : ∀ b : ℕ, ((b / P : ℕ) : ℝ) * φ P ≤ cnt {n : ℕ | P.Coprime n} b := by
    intro b
    rw [hcnt, ← Nat.cast_mul, ← card_coprime_range_mul]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_subset_range.mpr (Nat.div_mul_le_self b P)))
  have hup : ∀ b : ℕ, (cnt {n : ℕ | P.Coprime n} b : ℝ) ≤ ((b / P + 1 : ℕ) : ℝ) * φ P := by
    intro b
    rw [hcnt, ← Nat.cast_mul, ← card_coprime_range_mul]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_subset_range.mpr (by
        have := Nat.lt_div_mul_add (a := b) hP
        rw [add_mul, one_mul]; omega)))
  have hφ : (0 : ℝ) ≤ φ P := Nat.cast_nonneg _
  have hL : Tendsto (fun b : ℕ => (φ P : ℝ) / P - φ P * (1 / (b : ℝ))) atTop (𝓝 ((φ P : ℝ) / P)) := by
    simpa using (tendsto_const_nhds (x := (φ P : ℝ) / P)).sub
      ((tendsto_const_nhds (x := (φ P : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat)
  have hU : Tendsto (fun b : ℕ => (φ P : ℝ) / P + φ P * (1 / (b : ℝ))) atTop (𝓝 ((φ P : ℝ) / P)) := by
    simpa using (tendsto_const_nhds (x := (φ P : ℝ) / P)).add
      ((tendsto_const_nhds (x := (φ P : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with b hb
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [le_div_iff₀ hb']
    have h1 := hlo b
    have h2 : (b : ℝ) / P - 1 ≤ ((b / P : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := b) hP
      have : (b : ℝ) < ((b / P : ℕ) : ℝ) * P + P := by exact_mod_cast this
      rw [div_sub_one hP'.ne', div_le_iff₀ hP']; linarith
    have : ((φ P : ℝ) / P - φ P * (1 / b)) * b = ((b : ℝ) / P - 1) * φ P := by
      field_simp
    rw [this]
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with b hb
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_le_iff₀ hb']
    have h1 := hup b
    have h2 : ((b / P + 1 : ℕ) : ℝ) ≤ (b : ℝ) / P + 1 := by
      push_cast; have := (Nat.cast_div_le (m := b) (n := P) (α := ℝ)); linarith
    have : ((φ P : ℝ) / P + φ P * (1 / b)) * b = ((b : ℝ) / P + 1) * φ P := by
      field_simp
    rw [this]
    nlinarith

/-- Integers with no prime factor `≤ N`. -/
def C0 (N : ℕ) : Set ℕ := {n | Tn N n = ∅}

lemma C0_eq (N : ℕ) : C0 N = {n : ℕ | (bigP N).Coprime n} := by
  ext n
  simp only [C0, Set.mem_ofPred_eq, bigP, Nat.coprime_prod_left_iff, Tn, Finset.filter_eq_empty_iff]
  constructor
  · intro h p hp
    exact (Nat.Prime.coprime_iff_not_dvd (prime_of_mem_primesTo hp)).mpr (h hp)
  · intro h p hp
    exact (Nat.Prime.coprime_iff_not_dvd (prime_of_mem_primesTo hp)).mp (h p hp)

lemma hd_C0 (N : ℕ) : (C0 N).HasDensity (rho N) := by
  rw [C0_eq]
  have h := hd_coprime (bigP_pos N)
  have hP : ((bigP N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (bigP_pos N).ne'
  rwa [totient_bigP, mul_div_cancel_left₀ _ hP] at h

lemma two_mem_primesTo {N : ℕ} (hN : 2 ≤ N) : 2 ∈ primesTo N :=
  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hN⟩, Nat.prime_two⟩

lemma Z_empty_eq_C0 {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 1 < c) : Z N ∅ c = C0 N := by
  ext n
  simp only [Z, C0, Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      have : 2 ∈ Tn N 0 := mem_Tn.mpr ⟨two_mem_primesTo hN, dvd_zero 2⟩
      rw [h] at this; simp at this
    · have h1 : (φ n : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
      have h2 : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith


lemma Z_mono (N : ℕ) (T : Finset ℕ) {c c' : ℝ} (hcc : c ≤ c') : Z N T c ⊆ Z N T c' := by
  rintro n ⟨h1, h2⟩
  refine ⟨h1, lt_of_lt_of_le h2 ?_⟩
  exact mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg n)

lemma Z_nonpos (N : ℕ) (T : Finset ℕ) {c : ℝ} (hc : c ≤ 0) : Z N T c = ∅ := by
  ext n
  simp only [Z, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  have : c * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg n)
  have : (0 : ℝ) ≤ φ n := Nat.cast_nonneg _
  linarith

lemma S_eq_iUnion (N : ℕ) (c : ℝ) : S c = ⋃ T ∈ (primesTo N).powerset, Z N T c := by
  ext n
  simp only [S, Z, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powerset, exists_prop]
  constructor
  · intro h; exact ⟨Tn N n, Finset.filter_subset _ _, rfl, h⟩
  · rintro ⟨T, -, -, h⟩; exact h

lemma Z_disjoint (N : ℕ) {T T' : Finset ℕ} (hTT : T ≠ T') (c c' : ℝ) : Disjoint (Z N T c) (Z N T' c') := by
  rw [Set.disjoint_left]
  rintro n ⟨h1, -⟩ ⟨h2, -⟩
  exact hTT (h1.symm.trans h2)

/- ### 4. Every `Z_T(c)` has a density -/

section Exist

variable {N : ℕ} (hN : 2 ≤ N) (hS : ∀ c : ℝ, ∃ v, (S c).HasDensity v)
include hN

lemma one_add_le_of_mem {p : ℕ} (hp : p ∈ primesTo N) : (1 + 1 / (N : ℝ)) * (1 - 1 / p) ≤ 1 := by
  have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_primesTo hp).two_le
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpN' : (p : ℝ) ≤ N := by exact_mod_cast hpN
  have key : (1 + 1 / (N : ℝ)) * (1 - 1 / p) = 1 - ((N : ℝ) - p + 1) / (N * p) := by
    field_simp; ring
  rw [key]
  have : 0 ≤ ((N : ℝ) - p + 1) / (N * p) := div_nonneg (by linarith) (by positivity)
  linarith

lemma base_exists : ∀ T ⊆ primesTo N, ∀ c : ℝ, 1 < c → ∃ v, (Z N T c).HasDensity v := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ c hc; exact ⟨rho N, (Z_empty_eq_C0 hN hc) ▸ hd_C0 N⟩
  | insert p T hp ih =>
    intro hT c hc
    have hpQ := hT (mem_insert_self p T)
    have hpos := one_sub_inv_pos (prime_of_mem_primesTo hpQ)
    have hlt : 1 - 1 / (p : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / p := by positivity
      linarith
    have hc' : 1 < c / (1 - 1 / (p : ℝ)) := by
      rw [lt_div_iff₀ hpos]; nlinarith
    obtain ⟨u, hu⟩ := ih ((Finset.subset_insert p T).trans hT) _ hc'
    rw [← Finset.erase_insert hp] at hu
    exact ⟨_, hd_Z_insert hT (mem_insert_self p T) c hu⟩

include hS in
lemma level_exists : ∀ j : ℕ, ∀ c : ℝ, 1 < c * (1 + 1 / (N : ℝ)) ^ j →
    ∀ T ⊆ primesTo N, ∃ v, (Z N T c).HasDensity v := by
  intro j
  induction j with
  | zero => intro c hc T hT; simp at hc; exact base_exists hN T hT c hc
  | succ j ih =>
    intro c hc T hT
    have hq : 1 < 1 + 1 / (N : ℝ) := lt_add_of_pos_right 1 (by positivity)
    have hc0 : 0 < c := by
      by_contra h0; push_neg at h0
      have : c * (1 + 1 / (N : ℝ)) ^ (j + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
      linarith
    -- every nonempty `T` from one level down
    have hne : ∀ T ⊆ primesTo N, T ≠ ∅ → ∃ v, (Z N T c).HasDensity v := by
      intro T hT hT0
      obtain ⟨p, hpT⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
      have hpQ := hT hpT
      have hpos := one_sub_inv_pos (prime_of_mem_primesTo hpQ)
      have hc' : 1 < c / (1 - 1 / (p : ℝ)) * (1 + 1 / (N : ℝ)) ^ j := by
        have h1 := one_add_le_of_mem hN hpQ
        have h2 : c * (1 + 1 / (N : ℝ)) ≤ c / (1 - 1 / (p : ℝ)) := by
          rw [le_div_iff₀ hpos]; nlinarith
        calc 1 < c * (1 + 1 / (N : ℝ)) ^ (j + 1) := hc
          _ = c * (1 + 1 / (N : ℝ)) * (1 + 1 / (N : ℝ)) ^ j := by ring
          _ ≤ c / (1 - 1 / (p : ℝ)) * (1 + 1 / (N : ℝ)) ^ j := by gcongr
      obtain ⟨u, hu⟩ := ih _ hc' (T.erase p) ((Finset.erase_subset p T).trans hT)
      exact ⟨_, hd_Z_insert hT hpT c hu⟩
    by_cases hT0 : T ≠ ∅
    · exact hne T hT hT0
    push_neg at hT0
    subst hT0
    set s := (primesTo N).powerset.erase ∅
    have hs : ∀ T ∈ s, ∃ v, (Z N T c).HasDensity v := fun T hT =>
      hne T (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)) (Finset.ne_of_mem_erase hT)
    choose! d hd using hs
    have hU := hd_biUnion s (fun T => Z N T c) d hd
      (fun i _ j _ hij => Z_disjoint N hij c c)
    obtain ⟨v, hv⟩ := hS c
    have hsub : (⋃ T ∈ s, Z N T c) ⊆ S c := by
      intro n hn
      rw [S_eq_iUnion N c]
      simp only [Set.mem_iUnion, exists_prop] at hn ⊢
      obtain ⟨T, hT, hn⟩ := hn
      exact ⟨T, Finset.mem_of_mem_erase hT, hn⟩
    have heq : Z N ∅ c = S c \ ⋃ T ∈ s, Z N T c := by
      ext n
      constructor
      · intro hn
        refine ⟨hn.2, ?_⟩
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro T hT hnT
        exact Z_disjoint N (Finset.ne_of_mem_erase hT).symm c c |>.ne_of_mem hn hnT rfl
      · rintro ⟨hn, hn'⟩
        rw [S_eq_iUnion N c] at hn
        simp only [Set.mem_iUnion, exists_prop] at hn hn'
        obtain ⟨T, hT, hnT⟩ := hn
        by_cases h0 : T = ∅
        · exact h0 ▸ hnT
        · exact absurd ⟨T, Finset.mem_erase.mpr ⟨h0, hT⟩, hnT⟩ hn'
    exact ⟨_, heq ▸ hd_diff hv hU hsub⟩

include hS in
lemma Z_exists (T : Finset ℕ) (hT : T ⊆ primesTo N) (c : ℝ) : ∃ v, (Z N T c).HasDensity v := by
  by_cases hc : c ≤ 0
  · exact ⟨0, (Z_nonpos N T hc) ▸ hd_empty⟩
  push_neg at hc
  have hq : 1 < 1 + 1 / (N : ℝ) := lt_add_of_pos_right 1 (by positivity)
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
    (eventually_gt_atTop (1 / c))).exists
  refine level_exists hN hS j c ?_ T hT
  rw [div_lt_iff₀ hc] at hj; linarith

end Exist

open Classical in
/-- `G(c) = d Z_∅(c)` (junk value `0` if it does not exist). -/
def G (N : ℕ) (c : ℝ) : ℝ := if h : ∃ v, (Z N ∅ c).HasDensity v then h.choose else 0

section Closed

variable {N : ℕ} (hN : 2 ≤ N) (hS : ∀ c : ℝ, ∃ v, (S c).HasDensity v)
include hN hS

lemma hd_G (c : ℝ) : (Z N ∅ c).HasDensity (G N c) := by
  have h := Z_exists hN hS ∅ (Finset.empty_subset _) c
  rw [G, dif_pos h]; exact h.choose_spec

lemma G_mono {c c' : ℝ} (hcc : c ≤ c') : G N c ≤ G N c' :=
  hd_le (hd_G hN hS c) (hd_G hN hS c') (Z_mono N ∅ hcc)


/-- **Closed form**: `d Z_T(c) = G(c/h_T)/w_T`. -/
lemma hd_Z_closed : ∀ T ⊆ primesTo N, ∀ c : ℝ, (Z N T c).HasDensity (G N (c / h T) / w T) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ c; simpa [h, w] using hd_G hN hS c
  | insert p T hp ih =>
    intro hT c
    have hpQ := hT (mem_insert_self p T)
    have hu := ih ((Finset.subset_insert p T).trans hT) (c / (1 - 1 / (p : ℝ)))
    rw [← Finset.erase_insert hp] at hu
    have := hd_Z_insert hT (mem_insert_self p T) c hu
    rw [Finset.erase_insert hp] at this
    convert this using 1
    rw [h, w, Finset.prod_insert hp, Finset.prod_insert hp, div_div, ← h, ← w, div_div]
    ring_nf

/-- `f(c) = ∑_T G(c/h_T)/w_T` (as densities of `S(c)`). -/
lemma hd_S_sum (c : ℝ) :
    (S c).HasDensity (∑ T ∈ (primesTo N).powerset, G N (c / h T) / w T) := by
  rw [S_eq_iUnion N c]
  exact hd_biUnion _ (fun T => Z N T c) _
    (fun T hT => hd_Z_closed hN hS T (Finset.mem_powerset.mp hT) c)
    (fun i _ j _ hij => Z_disjoint N hij c c)

end Closed


/- ### 5. The products `h_T` are pairwise distinct -/

lemma prod_anti {s t : Finset ℕ} (hst : s ⊆ t) (ht : ∀ p ∈ t, p.Prime) :
    ∏ p ∈ t, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  rw [← Finset.prod_sdiff hst]
  have h0 : 0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp => (one_sub_inv_pos (ht p (hst hp))).le
  have h1 : ∏ p ∈ t \ s, (1 - 1 / (p : ℝ)) ≤ 1 :=
    Finset.prod_le_one (fun p hp => (one_sub_inv_pos (ht p (Finset.sdiff_subset hp))).le)
      (fun p _ => by have : (0 : ℝ) ≤ 1 / p := by positivity
                     linarith)
  nlinarith

lemma h_eq_totient {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    h A = (φ (∏ p ∈ A, p) : ℝ) / (∏ p ∈ A, p : ℕ) := by
  have hpos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hA p hp).pos
  rw [totient_eq_mul_prod, Nat.primeFactors_prod hA, h]
  have : ((∏ p ∈ A, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

lemma eq_empty_of_h_eq {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hAB : Disjoint A B) (heq : h A = h B) : A = ∅ := by
  set a := ∏ p ∈ A, p
  set b := ∏ p ∈ B, p
  have ha : 0 < a := Finset.prod_pos fun p hp => (hA p hp).pos
  have hb : 0 < b := Finset.prod_pos fun p hp => (hB p hp).pos
  have hcross : φ a * b = φ b * a := by
    rw [h_eq_totient hA, h_eq_totient hB,
      div_eq_div_iff (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')] at heq
    exact_mod_cast heq
  have hcop : Nat.Coprime a b :=
    Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hA p hp) (hB q hq)).mpr (fun hpq => by
        subst hpq; exact Finset.disjoint_left.mp hAB hp hq)
  have hdvd : a ∣ φ a * b := by rw [hcross]; exact dvd_mul_left a _
  have ha1 : a ∣ φ a := hcop.dvd_of_dvd_mul_right hdvd
  have hle : a ≤ φ a := Nat.le_of_dvd (Nat.totient_pos.mpr ha) ha1
  have ha_one : a = 1 := by
    by_contra hne
    have : 1 < a := by omega
    have := Nat.totient_lt a this
    omega
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have : p ∣ a := Finset.dvd_prod_of_mem _ hp
  rw [ha_one] at this
  exact (hA p hp).one_lt.ne' (Nat.dvd_one.mp this)

lemma h_inj {T T' : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (hT' : ∀ p ∈ T', p.Prime) (heq : h T = h T') :
    T = T' := by
  have e1 : h T = h (T \ T') * h (T ∩ T') := by
    rw [h, h, h, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := T')),
      Finset.sdiff_inter_self_left]
  have e2 : h T' = h (T' \ T) * h (T ∩ T') := by
    have : T' \ (T ∩ T') = T' \ T := by ext x; simp
    rw [h, h, h, ← Finset.prod_sdiff (Finset.inter_subset_right (s₁ := T) (s₂ := T')), this]
  have hC : 0 < h (T ∩ T') := h_pos fun p hp => hT p (Finset.mem_inter.mp hp).1
  have hAB : h (T \ T') = h (T' \ T) := by
    rw [e1, e2] at heq; exact mul_right_cancel₀ hC.ne' heq
  have hd : Disjoint (T \ T') (T' \ T) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; exact hx.2 hx'.1
  have hA := eq_empty_of_h_eq (fun p hp => hT p (Finset.sdiff_subset hp))
    (fun p hp => hT' p (Finset.sdiff_subset hp)) hd hAB
  have hB := eq_empty_of_h_eq (fun p hp => hT' p (Finset.sdiff_subset hp))
    (fun p hp => hT p (Finset.sdiff_subset hp)) hd.symm hAB.symm
  exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hA)
    (Finset.sdiff_eq_empty_iff_subset.mp hB)

/- ### 6. The band bound -/

section Band

variable {N : ℕ} (hN : 2 ≤ N) (hS : ∀ c : ℝ, ∃ v, (S c).HasDensity v)
include hN hS

lemma band_le {c : ℝ} (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∑ T ∈ (primesTo N).powerset, (G N ((c + ε) / h T) - G N ((c - ε) / h T)) ≤ rho N := by
  set P := (primesTo N).powerset
  have hprime : ∀ T ∈ P, ∀ p ∈ T, p.Prime := fun T hT p hp =>
    prime_of_mem_primesTo (Finset.mem_powerset.mp hT hp)
  have tp : ∀ T : Finset ℕ, Tendsto (fun ε : ℝ => (c + ε) / h T) (𝓝[>] 0) (𝓝 (c / h T)) := by
    intro T
    have : Continuous (fun ε : ℝ => (c + ε) / h T) := (continuous_const.add continuous_id).div_const _
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have tm : ∀ T : Finset ℕ, Tendsto (fun ε : ℝ => (c - ε) / h T) (𝓝[>] 0) (𝓝 (c / h T)) := by
    intro T
    have : Continuous (fun ε : ℝ => (c - ε) / h T) := (continuous_const.sub continuous_id).div_const _
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpair : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ TT ∈ P ×ˢ P, TT.1 ≠ TT.2 →
      ((c + ε) / h TT.1 ≤ (c - ε) / h TT.2 ∨ (c + ε) / h TT.2 ≤ (c - ε) / h TT.1) := by
    rw [Filter.eventually_all_finset]
    rintro ⟨T, T'⟩ hTT
    obtain ⟨hT, hT'⟩ := Finset.mem_product.mp hTT
    by_cases he : T = T'
    · exact Eventually.of_forall (fun _ h' => absurd he h')
    have h1 := h_pos (hprime T hT)
    have h2 := h_pos (hprime T' hT')
    have hne : c / h T ≠ c / h T' := by
      intro hh
      apply he
      apply h_inj (hprime T hT) (hprime T' hT')
      rw [div_eq_div_iff h1.ne' h2.ne'] at hh
      exact (mul_left_cancel₀ hc.ne' hh).symm
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · filter_upwards [(tp T).eventually_lt (tm T') hlt] with ε hε _
      left; exact hε.le
    · filter_upwards [(tp T').eventually_lt (tm T) hlt] with ε hε _
      right; exact hε.le
  filter_upwards [hpair, self_mem_nhdsWithin] with ε hε hε0
  have hε0' : (0 : ℝ) < ε := hε0
  set Y : Finset ℕ → Set ℕ := fun T => Z N ∅ ((c + ε) / h T) \ Z N ∅ ((c - ε) / h T)
  have hY : ∀ T ∈ P, (Y T).HasDensity (G N ((c + ε) / h T) - G N ((c - ε) / h T)) := by
    intro T hT
    exact hd_diff (hd_G hN hS _) (hd_G hN hS _) (Z_mono N ∅
      (div_le_div_of_nonneg_right (by linarith) (h_pos (hprime T hT)).le))
  have hdisj : ∀ T ∈ P, ∀ T' ∈ P, T ≠ T' → Disjoint (Y T) (Y T') := by
    intro T hT T' hT' hne
    rw [Set.disjoint_left]
    rintro n ⟨⟨hn0, hn1⟩, hn2⟩ ⟨⟨-, hn3⟩, hn4⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases hε (T, T') (Finset.mem_product.mpr ⟨hT, hT'⟩) hne with hle | hle
    · apply hn4
      exact ⟨hn0, lt_of_lt_of_le hn1 (mul_le_mul_of_nonneg_right hle hn)⟩
    · apply hn2
      exact ⟨hn0, lt_of_lt_of_le hn3 (mul_le_mul_of_nonneg_right hle hn)⟩
  have hU := hd_biUnion P Y _ hY hdisj
  have hsub : (⋃ T ∈ P, Y T) ⊆ C0 N := by
    intro n hn
    simp only [Set.mem_iUnion, exists_prop] at hn
    obtain ⟨T, -, hnT⟩ := hn
    exact hnT.1.1
  exact hd_le hU (hd_C0 N) hsub

lemma sum_diff_le {c ε : ℝ} (hε : 0 ≤ ε) :
    (∑ T ∈ (primesTo N).powerset, G N ((c + ε) / h T) / w T) -
      ∑ T ∈ (primesTo N).powerset, G N ((c - ε) / h T) / w T ≤
    ∑ T ∈ (primesTo N).powerset, (G N ((c + ε) / h T) - G N ((c - ε) / h T)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro T hT
  have hprime : ∀ p ∈ T, p.Prime := fun p hp => prime_of_mem_primesTo (Finset.mem_powerset.mp hT hp)
  rw [← sub_div]
  apply div_le_self _ (w_ge_one hprime)
  exact sub_nonneg.mpr (G_mono hN hS (div_le_div_of_nonneg_right (by linarith) (h_pos hprime).le))

end Band

/- ### 7. Near `c = 0`: Markov on the large prime factors -/

/-- `s_Y(n) = ∑_{p ∣ n, p > Y} 1/p`. -/
def sY (Y n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ Y), 1 / (p : ℝ)

lemma sum_sY_le (Y M : ℕ) (hY : 1 ≤ Y) : ∑ n ∈ Finset.Ioc 0 M, sY Y n ≤ 2 * M / Y := by
  set A := Finset.Ioc 0 M
  set T := (Finset.Ioc Y M).filter Nat.Prime
  have hstep : ∀ k ∈ A, sY Y k ≤ ∑ p ∈ T, (if p ∣ k then 1 / (p : ℝ) else 0) := by
    intro k hk
    have hkM : k ≤ M := (Finset.mem_Ioc.mp hk).2
    have hsub : k.primeFactors.filter (fun p => ¬ p ≤ Y) ⊆ T := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ?_⟩,
        Nat.prime_of_mem_primeFactors hp'.1⟩
      exact (Nat.le_of_mem_primeFactors hp'.1).trans hkM
    calc sY Y k
        = ∑ p ∈ k.primeFactors.filter (fun p => ¬ p ≤ Y), (if p ∣ k then 1 / (p : ℝ) else 0) :=
          Finset.sum_congr rfl fun p hp => by
            rw [if_pos (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
      _ ≤ ∑ p ∈ T, (if p ∣ k then 1 / (p : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  calc ∑ k ∈ A, sY Y k
      ≤ ∑ k ∈ A, ∑ p ∈ T, (if p ∣ k then 1 / (p : ℝ) else 0) := Finset.sum_le_sum hstep
    _ = ∑ p ∈ T, ∑ k ∈ A, (if p ∣ k then 1 / (p : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ T, (M : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by
          exact_mod_cast (Finset.mem_filter.mp hp).2.pos
        rw [← Finset.sum_filter]
        have hcard : ((A.filter (p ∣ ·)).card : ℝ) ≤ (M : ℝ) / p := by
          have h1 := Nat.Ioc_filter_dvd_card_eq_div M p
          calc ((A.filter (p ∣ ·)).card : ℝ) = ((M / p : ℕ) : ℝ) := by exact_mod_cast h1
            _ ≤ (M : ℝ) / p := Nat.cast_div_le
        rw [Finset.sum_const, nsmul_eq_mul]
        calc ((A.filter (p ∣ ·)).card : ℝ) * (1 / (p : ℝ))
            ≤ (M : ℝ) / p * (1 / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (M : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by field_simp
    _ = (M : ℝ) * ∑ p ∈ T, ((p : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (M : ℝ) * ∑ i ∈ Finset.Ioo Y (M + 1), ((i : ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Ioo.mpr ⟨this.1, by omega⟩
        · intro i _ _; positivity
    _ ≤ (M : ℝ) * (2 / (Y + 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le Y (M + 1)) (Nat.cast_nonneg M)
    _ ≤ 2 * M / Y := by
        have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hY0]
        nlinarith [Nat.cast_nonneg (α := ℝ) M]

lemma rho_pos (Y : ℕ) : 0 < rho Y := Finset.prod_pos fun p hp => one_sub_inv_pos (prime_of_mem_primesTo hp)

lemma totient_ge (Y n : ℕ) : (n : ℝ) * (rho Y * (1 - sY Y n)) ≤ φ n := by
  rw [totient_eq_mul_prod]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hpr : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ Y)]
  set P1 := ∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 - 1 / (p : ℝ))
  set P2 := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ Y), (1 - 1 / (p : ℝ))
  have h1 : rho Y ≤ P1 := by
    apply prod_anti
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp'.2⟩, hpr p hp'.1⟩
    · intro p hp; exact prime_of_mem_primesTo hp
  have h2 : 1 - sY Y n ≤ P2 := by
    apply one_sub_sum_le_prod
    · intro p _; positivity
    · intro p hp
      have := (hpr p (Finset.mem_filter.mp hp).1).one_lt
      rw [div_le_one (by positivity)]; exact_mod_cast this.le
  have h3 : 0 ≤ P2 := Finset.prod_nonneg fun p hp => (one_sub_inv_pos (hpr p (Finset.mem_filter.mp hp).1)).le
  have h4 := (rho_pos Y).le
  nlinarith

lemma hd_S_small (Y : ℕ) (hY : 1 ≤ Y) {ε v : ℝ} (hε : ε ≤ rho Y / 2) (hv : (S ε).HasDensity v) :
    v ≤ 4 / Y := by
  classical
  rw [hasDensity_iff] at hv
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  apply le_of_tendsto hv
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb', cnt_eq_card]
  set B := (Finset.Ioc 0 b).filter (fun n => (1 : ℝ) / 2 ≤ sY Y n)
  have hsub : (Finset.range b).filter (· ∈ S ε) ⊆ B := by
    intro n hn
    obtain ⟨hnb, hnS⟩ := Finset.mem_filter.mp hn
    have hnS' : (φ n : ℝ) < ε * n := hnS
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp at hnS'
      · exact h
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn0, (Finset.mem_range.mp hnb).le⟩, ?_⟩
    by_contra hlt
    push_neg at hlt
    have := totient_ge Y n
    have hr := rho_pos Y
    have : (n : ℝ) * (rho Y / 2) < n * (rho Y * (1 - sY Y n)) := by
      apply mul_lt_mul_of_pos_left _ hn0'; nlinarith
    nlinarith
  have hcard : (1 / 2 : ℝ) * B.card ≤ 2 * b / Y := by
    calc (1 / 2 : ℝ) * B.card = ∑ n ∈ B, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ B, sY Y n := Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ Finset.Ioc 0 b, sY Y n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun n _ _ => Finset.sum_nonneg fun p _ => by positivity
      _ ≤ 2 * b / Y := sum_sY_le Y b hY
  have h1 : (((Finset.range b).filter (· ∈ S ε)).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card hsub
  have : (B.card : ℝ) ≤ 4 * b / Y := by
    have : (4 : ℝ) * b / Y = 2 * (2 * b / Y) := by ring
    rw [this]; linarith
  calc (((Finset.range b).filter (· ∈ S ε)).card : ℝ) ≤ 4 * b / Y := h1.trans this
    _ = 4 / Y * b := by ring

/- ### 8. Assembly -/

lemma hd_univ : (Set.univ : Set ℕ).HasDensity 1 := by
  rw [hasDensity_iff]
  have : ∀ b : ℕ, cnt Set.univ b = b := by
    intro b; unfold cnt
    rw [Set.univ_inter, show (Set.Iio b : Set ℕ) = ↑(Finset.range b) by ext; simp,
      Set.ncard_coe_finset, Finset.card_range]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [this]
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

lemma hd_zero : ({0} : Set ℕ).HasDensity 0 := by
  rw [hasDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat (fun b => by positivity) (fun b => ?_)
  have : cnt {0} b ≤ 1 := by
    unfold cnt
    calc ({0} ∩ Set.Iio b : Set ℕ).ncard ≤ ({0} : Set ℕ).ncard :=
          Set.ncard_le_ncard Set.inter_subset_left (Set.finite_singleton 0)
      _ = 1 := Set.ncard_singleton 0
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have h' : (cnt {0} b : ℝ) ≤ 1 := by
      have h := (Nat.cast_le (α := ℝ)).mpr this
      simpa using h
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)

lemma S_nonpos {c : ℝ} (hc : c ≤ 0) : S c = ∅ := by
  ext n
  simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  have : c * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg n)
  have : (0 : ℝ) ≤ φ n := Nat.cast_nonneg _
  linarith

lemma S_gt_one {c : ℝ} (hc : 1 < c) : S c = Set.univ \ {0} := by
  ext n
  simp only [S, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  constructor
  · rintro h rfl; simp at h
  · intro hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have : (φ n : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
    nlinarith

/-- FC's hypothesis gives a density of `S(c)` for every real `c`. -/
lemma hS_of_hf {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) : ∀ c : ℝ, ∃ v, (S c).HasDensity v := by
  intro c
  by_cases h0 : c < 0
  · exact ⟨0, (S_nonpos h0.le) ▸ hd_empty⟩
  by_cases h1 : 1 < c
  · exact ⟨1 - 0, (S_gt_one h1) ▸ hd_diff hd_univ hd_zero (Set.subset_univ _)⟩
  push_neg at h0 h1
  exact ⟨f c, hf c ⟨h0, h1⟩⟩

lemma exists_rho_lt {δ : ℝ} (hδ : 0 < δ) : ∃ N, 2 ≤ N ∧ rho N < δ := by
  obtain ⟨L, -, hL⟩ := Residual.exists_sprod_lt 0 hδ
  refine ⟨L + 2, by omega, lt_of_le_of_lt ?_ hL⟩
  apply prod_anti
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      by have := (Finset.mem_Ico.mp hp'.1).2; omega⟩, hp'.2⟩
  · intro p hp; exact prime_of_mem_primesTo hp

/-- **R4a.** For every `f` with `IsDistributionOfPhiRatio f`, `f` is continuous on `[0,1]`: the first conjunct of
FC's `IsPurelySingularOn f (Icc 0 1)`. -/
theorem continuousOn (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ContinuousOn f (Set.Icc 0 1) := by
  have hS := hS_of_hf hf
  choose F hF using hS
  have hfF : ∀ c ∈ Set.Icc (0 : ℝ) 1, f c = F c := fun c hc => hd_unique (hf c hc) (hF c)
  have hmono : ∀ {x y : ℝ}, x ≤ y → F x ≤ F y := fun {x y} hxy =>
    hd_le (hF x) (hF y) (fun n hn => lt_of_lt_of_le hn
      (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg n)))
  have hF0 : F 0 = 0 := hd_unique (hF 0) ((S_nonpos le_rfl) ▸ hd_empty)
  intro c hc
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  rcases eq_or_lt_of_le hc.1 with hc0 | hc0
  · -- `c = 0`
    subst hc0
    obtain ⟨Y, hY⟩ := exists_nat_gt (4 / δ)
    have hY1 : 1 ≤ Y := by
      have : (0 : ℝ) < Y := lt_trans (by positivity) hY
      exact_mod_cast this
    have hYδ : 4 / (Y : ℝ) < δ := by
      have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY1
      rw [div_lt_iff₀ hY0]; rw [div_lt_iff₀ hδ] at hY; linarith
    refine ⟨rho Y / 2, by have := rho_pos Y; positivity, fun {x} hx hdx => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hdx
    rw [Real.dist_eq, hfF x hx, hfF 0 hc, hF0, sub_zero]
    have hle : F x ≤ F (rho Y / 2) := hmono hdx.le
    have hsmall := hd_S_small Y hY1 le_rfl (hF (rho Y / 2))
    have hnn : 0 ≤ F x := hd_nonneg (hF x)
    rw [abs_of_nonneg hnn]
    linarith
  · -- `c > 0`
    obtain ⟨N, hN, hNδ⟩ := exists_rho_lt hδ
    have hS' : ∀ c : ℝ, ∃ v, (S c).HasDensity v := fun c => ⟨F c, hF c⟩
    obtain ⟨ε, hε, hε0⟩ := ((band_le hN hS' hc0).and self_mem_nhdsWithin).exists
    have hε0' : (0 : ℝ) < ε := hε0
    have hsum : ∀ x, F x = ∑ T ∈ (primesTo N).powerset, G N (x / h T) / w T :=
      fun x => hd_unique (hF x) (hd_S_sum hN hS' x)
    have hgap : F (c + ε) - F (c - ε) < δ := by
      rw [hsum, hsum]
      exact lt_of_le_of_lt ((sum_diff_le hN hS' hε0'.le).trans hε) hNδ
    refine ⟨ε, hε0', fun {x} hx hdx => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdx
    rw [Real.dist_eq, hfF x hx, hfF c hc, abs_lt]
    have h1 : F (c - ε) ≤ F x := hmono (by linarith)
    have h2 : F x ≤ F (c + ε) := hmono (by linarith)
    have h3 : F (c - ε) ≤ F c := hmono (by linarith)
    have h4 : F c ≤ F (c + ε) := hmono (by linarith)
    constructor <;> linarith

/-- **R4a, in FC's vocabulary.** Given `hf`, FC's `erdos_50_singular` (`IsPurelySingularOn f (Icc 0 1)`) is
equivalent to its almost-everywhere part alone: the continuity conjunct is `continuousOn`. -/
theorem singular_iff_ae (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    IsPurelySingularOn f (Set.Icc 0 1) ↔
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 0 :=
  ⟨fun h => h.2, fun h => ⟨continuousOn f hf, h⟩⟩

end Cont
end Erdos50
end
end

-- Erdos50FC.SingularAnalysis
section
/-
# Erdős #50, rung R4b-1: the real-analysis half of `f' = 0` a.e.

No number theory here.

* `ae_zero_of_covers`: a function monotone on `[0,1]` whose derivative puts at least a fixed fraction `c`
  of its total integral (up to `ε`) on sets of Lebesgue measure `≤ ε`, for every `ε > 0`, has
  `derivWithin f (Icc 0 1) = 0` a.e. on `[0,1]` (absolute continuity of the integral of `f' ∈ L¹`).
* `cover_ineq`: for `F x = ∑ᵢ aᵢ G(x/hᵢ)` with `G` monotone and constant on `(1,∞)`, writing
  `B = ∫₀¹ G'`: `∫₀¹ F' = (∑ aᵢ) B`, and on `U = ⋃_{i ∈ good} (hᵢ(1-ηᵢ), hᵢ)`,
  `∫_U F' ≥ ∑_{i∈good} aᵢ (B - (G(1-ηᵢ) - G 0))`, with `vol U ≤ ∑_{i∈good} hᵢ ηᵢ`.
  The copies `G(·/hᵢ)` all carry the same share `B` of derivative mass, which is the whole point.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Erdos50
namespace Sing

/- ### Part A: covers force `f' = 0` a.e. -/

lemma deriv_nonneg_of_monotoneOn {f : ℝ → ℝ} (hmono : MonotoneOn f (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ deriv f x := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hmono.derivWithin_nonneg

lemma integrableOn_deriv {f : ℝ → ℝ} (hmono : MonotoneOn f (Icc 0 1)) :
    IntegrableOn (deriv f) (Ioo (0 : ℝ) 1) := by
  have h := (MonotoneOn.intervalIntegrable_deriv (a := 0) (b := 1)
    (by rwa [uIcc_of_le zero_le_one])).1
  exact h.mono_set Ioo_subset_Ioc_self

/-- **Covers force `f' = 0` a.e.** -/
theorem ae_zero_of_covers {f : ℝ → ℝ} (hmono : MonotoneOn f (Icc 0 1)) {c : ℝ} (hc : 0 < c)
    (hcov : ∀ ε > 0, ∃ U ⊆ Ioo (0 : ℝ) 1, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal ε ∧
      c * (∫ x in Ioo (0 : ℝ) 1, deriv f x) - ε ≤ ∫ x in U, deriv f x) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), derivWithin f (Icc 0 1) x = 0 := by
  have hint := integrableOn_deriv hmono
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv f := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx => deriv_nonneg_of_monotoneOn hmono hx
  set A := ∫ x in Ioo (0 : ℝ) 1, deriv f x with hA
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun x hx => deriv_nonneg_of_monotoneOn hmono hx
  -- absolute continuity: `c * A ≤ δ'` for every `δ' > 0`
  have hsmall : ∀ δ' > 0, c * A ≤ δ' := by
    intro δ' hδ'
    have hfin : ∫⁻ x, ‖deriv f x‖ₑ ∂(volume.restrict (Ioo (0 : ℝ) 1)) ≠ ∞ :=
      (hasFiniteIntegral_iff_enorm.mp hint.2).ne
    obtain ⟨δ, hδ0, hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
      (ε := ENNReal.ofReal (δ' / 2)) (by simp [hδ'])
    obtain ⟨ε0, hε0, hε0δ⟩ : ∃ ε0 : ℝ, 0 < ε0 ∧ ENNReal.ofReal ε0 < δ := by
      obtain ⟨r, -, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ0
      exact ⟨r, ENNReal.ofReal_pos.mp hr0, hrδ⟩
    set ε := min ε0 (δ' / 2) with hε
    have hε0' : 0 < ε := lt_min hε0 (by linarith)
    obtain ⟨U, hUsub, hUm, hUvol, hUint⟩ := hcov ε hε0'
    have hμU : volume.restrict (Ioo (0 : ℝ) 1) U < δ := by
      rw [Measure.restrict_apply hUm]
      calc volume (U ∩ Ioo 0 1) ≤ volume U := measure_mono inter_subset_left
        _ ≤ ENNReal.ofReal ε := hUvol
        _ ≤ ENNReal.ofReal ε0 := ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ < δ := hε0δ
    have hl := hδ U hμU
    rw [Measure.restrict_restrict hUm, inter_eq_left.mpr hUsub] at hl
    have hle : ∫ x in U, deriv f x ≤ δ' / 2 := by
      have h1 : ‖∫ x in U, deriv f x‖ ≤ (∫⁻ x in U, ENNReal.ofReal ‖deriv f x‖).toReal :=
        norm_integral_le_lintegral_norm _
      have h2 : ∫⁻ x in U, ENNReal.ofReal ‖deriv f x‖ = ∫⁻ x in U, ‖deriv f x‖ₑ := by
        congr 1; ext x; exact ofReal_norm _
      rw [h2] at h1
      have h3 : (∫⁻ x in U, ‖deriv f x‖ₑ).toReal ≤ δ' / 2 := by
        rw [← ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ δ' / 2)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hl.le
      linarith [le_abs_self (∫ x in U, deriv f x), Real.norm_eq_abs (∫ x in U, deriv f x)]
    have : ε ≤ δ' / 2 := min_le_right _ _
    linarith
  have hcA : c * A ≤ 0 := le_of_forall_pos_le_add fun δ' hδ' => by simpa using hsmall δ' hδ'
  have hA' : A = 0 := le_antisymm (by nlinarith) hA0
  have hz : deriv f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint).mp hA'
  rw [← restrict_Ioo_eq_restrict_Icc]
  have hmem : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hz, hmem] with x hx hxm
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxm.1 hxm.2)]
  exact hx

/- ### Part B: the cover inequality for `F = ∑ᵢ aᵢ G(·/hᵢ)` -/

section PartB

variable {G : ℝ → ℝ}

lemma deriv_scale (G : ℝ → ℝ) (h x : ℝ) :
    deriv (fun y => G (y / h)) x = h⁻¹ * deriv G (x / h) := by
  have : (fun y => G (y / h)) = fun y => G (h⁻¹ * y) := by ext y; rw [div_eq_inv_mul]
  rw [this, deriv_comp_mul_left, smul_eq_mul, div_eq_inv_mul]

lemma mono_scale (hG : Monotone G) {h : ℝ} (hh : 0 < h) : Monotone fun y => G (y / h) :=
  fun _ _ hxy => hG (div_le_div_of_nonneg_right hxy hh.le)

lemma iint_deriv (hG : Monotone G) (u v : ℝ) : IntervalIntegrable (deriv G) volume u v :=
  (hG.monotoneOn _).intervalIntegrable_deriv

/-- `∫ᵤᵛ (G(·/h))' = ∫_{u/h}^{v/h} G'`. -/
lemma integral_deriv_scale (G : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (u v : ℝ) :
    ∫ x in u..v, deriv (fun y => G (y / h)) x = ∫ x in u / h..v / h, deriv G x := by
  simp_rw [deriv_scale]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div (f := deriv G) hh.ne',
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]

lemma deriv_eq_zero_of_gt_one (hG1 : ∀ x y : ℝ, 1 < x → 1 < y → G x = G y) {x : ℝ} (hx : 1 < x) :
    deriv G x = 0 := by
  have : G =ᶠ[𝓝 x] fun _ => G x :=
    Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy => hG1 y x hy hx
  rw [this.deriv_eq, deriv_const]

variable {ι : Type*} (I : Finset ι) (a h : ι → ℝ)

/-- a.e. derivative of `F = ∑ᵢ aᵢ G(·/hᵢ)`. -/
lemma deriv_F_ae (hG : Monotone G) (hh : ∀ i ∈ I, 0 < h i) :
    ∀ᵐ x, deriv (fun y => ∑ i ∈ I, a i * G (y / h i)) x =
      ∑ i ∈ I, a i * deriv (fun y => G (y / h i)) x := by
  have hall : ∀ᵐ x, ∀ i ∈ I, DifferentiableAt ℝ (fun y => G (y / h i)) x :=
    (eventually_all_finset I).mpr fun i hi => (mono_scale hG (hh i hi)).ae_differentiableAt
  filter_upwards [hall] with x hx
  rw [deriv_fun_sum (fun i hi => (hx i hi).const_mul (a i))]
  exact Finset.sum_congr rfl fun i hi => deriv_const_mul _ (hx i hi)

lemma iint_term (hG : Monotone G) {hi : ℝ} (hh : 0 < hi) (ai u v : ℝ) :
    IntervalIntegrable (fun x => ai * deriv (fun y => G (y / hi)) x) volume u v :=
  (((mono_scale hG hh).monotoneOn _).intervalIntegrable_deriv).const_mul ai

/-- **(i)** `∫₀¹ F' = (∑ aᵢ) ∫₀¹ G'`. -/
lemma integral_F (hG : Monotone G) (hG1 : ∀ x y : ℝ, 1 < x → 1 < y → G x = G y)
    (hh : ∀ i ∈ I, 0 < h i) (hh1 : ∀ i ∈ I, h i ≤ 1) :
    ∫ x in (0 : ℝ)..1, deriv (fun y => ∑ i ∈ I, a i * G (y / h i)) x =
      (∑ i ∈ I, a i) * ∫ x in (0 : ℝ)..1, deriv G x := by
  rw [intervalIntegral.integral_congr_ae ((deriv_F_ae I a h hG hh).mono fun x hx _ => hx),
    intervalIntegral.integral_finsetSum (fun i hi => iint_term hG (hh i hi) _ _ _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_const_mul, integral_deriv_scale G (hh i hi), zero_div]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (iint_deriv hG _ _) (iint_deriv hG _ _)]
  have h1 : 1 ≤ 1 / h i := by rw [le_div_iff₀ (hh i hi)]; simpa using hh1 i hi
  have hz : ∫ x in (1 : ℝ)..1 / h i, deriv G x = 0 := by
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [uIoo_of_le h1] at hx
    exact deriv_eq_zero_of_gt_one hG1 hx.1
  rw [hz, add_zero]

/-- The cover `U = ⋃_{i ∈ good} (hᵢ(1-ηᵢ), hᵢ)`. -/
def U (good : Finset ι) (h η : ι → ℝ) : Set ℝ := ⋃ i ∈ good, Ioo (h i * (1 - η i)) (h i)

lemma measurableSet_U (good : Finset ι) (h η : ι → ℝ) : MeasurableSet (U good h η) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo

lemma U_subset (good : Finset ι) (η : ι → ℝ) (hh : ∀ i ∈ good, 0 < h i) (hh1 : ∀ i ∈ good, h i ≤ 1)
    (hη : ∀ i ∈ good, η i < 1) : U good h η ⊆ Ioo 0 1 := by
  intro x hx
  simp only [U, mem_iUnion, mem_Ioo] at hx
  obtain ⟨i, hi, h1, h2⟩ := hx
  have := mul_pos (hh i hi) (sub_pos.mpr (hη i hi))
  exact ⟨by linarith, by linarith [hh1 i hi]⟩

lemma volume_U (good : Finset ι) (η : ι → ℝ) :
    volume (U good h η) ≤ ∑ i ∈ good, ENNReal.ofReal (h i * η i) := by
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [Real.volume_Ioo]; apply le_of_eq; congr 1; ring

/-- **(ii)** the cover inequality. -/
lemma cover_ineq (hG : Monotone G) (hh : ∀ i ∈ I, 0 < h i) (hh1 : ∀ i ∈ I, h i ≤ 1)
    (ha : ∀ i ∈ I, 0 ≤ a i) (good : Finset ι) (hgood : good ⊆ I) (η : ι → ℝ)
    (hη0 : ∀ i ∈ good, 0 ≤ η i) (hη1 : ∀ i ∈ good, η i < 1) :
    ∑ i ∈ good, a i * ((∫ x in (0 : ℝ)..1, deriv G x) - (G (1 - η i) - G 0)) ≤
      ∫ x in U good h η, deriv (fun y => ∑ i ∈ I, a i * G (y / h i)) x := by
  have hUm := measurableSet_U good h η
  have hUs : U good h η ⊆ Icc 0 1 :=
    (U_subset h good η (fun i hi => hh i (hgood hi)) (fun i hi => hh1 i (hgood hi)) hη1).trans
      Ioo_subset_Icc_self
  have hInt : ∀ i ∈ I, IntegrableOn (fun x => a i * deriv (fun y => G (y / h i)) x) (Icc 0 1) := by
    intro i hi
    have := (iint_term hG (hh i hi) (a i) 0 1)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at this
    exact this
  have hnn : ∀ i ∈ I, ∀ x, 0 ≤ a i * deriv (fun y => G (y / h i)) x := fun i hi x =>
    mul_nonneg (ha i hi) (mono_scale hG (hh i hi)).deriv_nonneg
  rw [setIntegral_congr_ae hUm ((deriv_F_ae I a h hG hh).mono fun x hx _ => hx),
    integral_finsetSum _ (fun i hi => (hInt i hi).mono_set hUs)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hgood fun i hi _ =>
    setIntegral_nonneg hUm fun x _ => hnn i hi x)
  refine Finset.sum_le_sum fun i hi => ?_
  have hiI := hgood hi
  have hhi := hh i hiI
  have hJ : Ioo (h i * (1 - η i)) (h i) ⊆ U good h η := by
    intro x hx; simp only [U, mem_iUnion]; exact ⟨i, hi, hx⟩
  have hle : h i * (1 - η i) ≤ h i := by nlinarith [hη0 i hi]
  calc a i * ((∫ x in (0 : ℝ)..1, deriv G x) - (G (1 - η i) - G 0))
      ≤ a i * ∫ x in (1 - η i)..1, deriv G x := by
        apply mul_le_mul_of_nonneg_left _ (ha i hiI)
        rw [← intervalIntegral.integral_interval_sub_left (iint_deriv hG 0 1) (iint_deriv hG 0 (1 - η i))]
        have hmem := (hG.monotoneOn (uIcc 0 (1 - η i))).intervalIntegral_deriv_mem_uIcc
        have hGle : G 0 ≤ G (1 - η i) := hG (by linarith [hη1 i hi])
        rw [uIcc_of_le (by linarith)] at hmem
        linarith [hmem.2]
    _ = ∫ x in Ioo (h i * (1 - η i)) (h i), a i * deriv (fun y => G (y / h i)) x := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_const_mul, integral_deriv_scale G hhi, mul_div_cancel_left₀ _ hhi.ne',
          div_self hhi.ne']
    _ ≤ ∫ x in U good h η, a i * deriv (fun y => G (y / h i)) x :=
        setIntegral_mono_set ((hInt i hiI).mono_set hUs)
          (Eventually.of_forall fun x => hnn i hiI x) (Eventually.of_forall hJ)

end PartB

end Sing
end Erdos50
end

-- LeanClassics.SquarefreeCount
section
/-
# Squarefree numbers: `#{n ≤ N squarefree} = 6N/π² + O(√N)`

`abs_card_squarefree_sub_le`: for `N ≥ 1`, `|#{1 ≤ n ≤ N : n squarefree} − 6N/π²| ≤ 5 √N`.

Proof. `μ(n)² = ∑_{d² ∣ n} μ(d)` (`sum_moebius_sq_dvd`, writing `n = b² a` with `a` squarefree,
so that `d² ∣ n ↔ d ∣ b`), hence `∑_{n ≤ N} μ(n)² = ∑_{d ≤ √N} μ(d) ⌊N/d²⌋`
(`sum_moebius_sq_eq`). Then `∑_d μ(d)/d² = 1/ζ(2) = 6/π²` (`tsum_moebius_div_sq`, from Mathlib's
`LSeries_zeta_mul_Lseries_moebius` and `riemannZeta_two`), whose tail beyond `M` is at most `1/M`
(`tail_le`).
-/

open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.SquarefreeCount








end LeanClassics.SquarefreeCount
end
end

-- LeanClassics.TotientSum
section
/-
# `∑_{n ≤ N} φ(n) = 3N²/π² + O(N log N)`

`abs_sum_totient_sub_le`: for `N ≥ 1`, `|∑_{1 ≤ n ≤ N} φ(n) − 3N²/π²| ≤ N (log N + 1)`.

Proof. Möbius inversion of `∑_{d ∣ n} φ(d) = n` (Mathlib's `Nat.sum_totient` and
`sum_eq_iff_sum_mul_moebius_eq`) gives `φ = μ * id`, so
`∑_{n ≤ N} φ(n) = ∑_{a ≤ N} μ(a) K_a(K_a + 1)/2` with `K_a = ⌊N/a⌋` (Mathlib's
`sum_Ioc_mul_eq_sum_sum`). Each term is `μ(a) N²/(2a²)` up to `N/(2a)`; the sum of these
errors is at most `(N/2)(1 + log N)` (Mathlib's `harmonic_le_one_add_log`), and
`(N²/2) |6/π² − ∑_{a ≤ N} μ(a)/a²| ≤ N/2` (`SquarefreeCount.tail_le`).
-/

open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.TotientSum






end LeanClassics.TotientSum
end
end

-- LeanClassics.SigmaSum
section
/-
# `∑_{n ≤ N} σ(n) = π²N²/12 + O(N log N)`

`abs_sum_sigma_one_sub_le`: for `N ≥ 1`, `|∑_{1 ≤ n ≤ N} σ(n) − π²N²/12| ≤ N (log N + 1)`,
where `σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`.

Proof. `σ = ζ * id` (Mathlib's `zeta_mul_pow_eq_sigma`), so
`∑_{n ≤ N} σ(n) = ∑_{a ≤ N} K_a(K_a + 1)/2` with `K_a = ⌊N/a⌋` (Mathlib's
`sum_Ioc_mul_eq_sum_sum`). Each term is `N²/(2a²)` up to `N/(2a)` (`TotientSum.term_le`);
the sum of these errors is at most `(N/2)(1 + log N)` (Mathlib's `harmonic_le_one_add_log`),
and `(N²/2) |π²/6 − ∑_{a ≤ N} 1/a²| ≤ N/2` (`tail_le`, from Mathlib's `hasSum_zeta_two`).
-/

open Real Finset

noncomputable section

namespace LeanClassics.SigmaSum





end LeanClassics.SigmaSum
end
end

-- LeanClassics.RatioSums
section
/-
# `∑_{n ≤ N} φ(n)/n = 6N/π² + O(log N)` and `∑_{n ≤ N} σ(n)/n = π²N/6 + O(log N)`

`abs_sum_totient_div_sub_le`: for `N ≥ 1`, `|∑_{1 ≤ n ≤ N} φ(n)/n − 6N/π²| ≤ log N + 2`.

`abs_sum_sigma_div_sub_le`: for `N ≥ 1`, `|∑_{1 ≤ n ≤ N} σ(n)/n − π²N/6| ≤ log N + 2`,
where `σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`.

Proof. `φ(n)/n = ∑_{d ∣ n} μ(d)/d` (Möbius inversion of Mathlib's `Nat.sum_totient`) and
`σ(n)/n = ∑_{d ∣ n} 1/d` (Mathlib's `sigma_eq_sum_div`). For `|g(d)| ≤ 1/d`,
`∑_{n ≤ N} ∑_{d ∣ n} g(d) = ∑_{d ≤ N} g(d) ⌊N/d⌋` (Mathlib's `sum_Ioc_mul_eq_sum_sum`) is
`N ∑_{d ≤ N} g(d)/d` up to `∑_{d ≤ N} 1/d ≤ 1 + log N` (`floor_sum_le`). The remaining
`N |c − ∑_{d ≤ N} g(d)/d| ≤ 1` comes from `SquarefreeCount.tail_le` and `SigmaSum.tail_le`.
-/

open Real Finset

noncomputable section

namespace LeanClassics.RatioSums

/-- `∑_{n ≤ N} ∑_{d ∣ n} g(d) = ∑_{d ≤ N} g(d) ⌊N/d⌋`. -/
lemma sum_sum_divisors (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, g d = ∑ d ∈ Ioc 0 N, g d * ((N / d : ℕ) : ℝ) := by
  let F : ArithmeticFunction ℝ := ⟨fun d => if d = 0 then 0 else g d, if_pos rfl⟩
  have hF : ∀ d, d ≠ 0 → F d = g d := fun d hd => if_neg hd
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum F (ArithmeticFunction.zeta : _) N
  have hl : ∀ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, g d =
      (F * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := fun n _ => by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    exact sum_congr rfl fun d hd => (hF d (Nat.pos_of_mem_divisors hd).ne').symm
  rw [sum_congr rfl hl, h]
  refine sum_congr rfl fun d hd => ?_
  rw [hF d (mem_Ioc.mp hd).1.ne']
  congr 1
  rw [sum_congr rfl fun m hm => by
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne
      (mem_Ioc.mp hm).1.ne']]
  simp






end LeanClassics.RatioSums
end
end

-- LeanClassics.ChebyshevIdentity
section
/-
# Chebyshev's identity `∑_{d ≤ N} Λ(d) ⌊N/d⌋ = log N!`

`sum_vonMangoldt_floor`: for every natural `N`, `∑_{1 ≤ d ≤ N} Λ(d) ⌊N/d⌋ = log N!`.

`abs_sum_vonMangoldt_floor_sub_le`: for `N ≥ 1`, `|∑_{d ≤ N} Λ(d) ⌊N/d⌋ − N log N| ≤ N`.

`sub_one_le_sum_vonMangoldt_div`: for `N ≥ 1`, `log N − 1 ≤ ∑_{d ≤ N} Λ(d)/d` (a one-sided bound
only).

Proof. `∑_{d ∣ n} Λ(d) = log n` (Mathlib's `vonMangoldt_sum`) and `RatioSums.sum_sum_divisors`
give the identity. `N! ≤ N^N` (Mathlib's `Nat.factorial_le_pow`) and `N^N/N! ≤ e^N`
(Mathlib's `Real.pow_div_factorial_le_exp`) give `N log N − N ≤ log N! ≤ N log N`. Since
`Λ ≥ 0` and `⌊N/d⌋ ≤ N/d`, `N ∑_{d ≤ N} Λ(d)/d ≥ log N!`.
-/

open Real Finset

noncomputable section

namespace LeanClassics.ChebyshevIdentity

/-- `log N! = ∑_{n ≤ N} log n`. -/
lemma log_factorial_eq (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ n ∈ Ioc 0 N, Real.log n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos N).ne'), ih, sum_Ioc_succ_top (Nat.zero_le N),
      add_comm]

/-- Chebyshev's identity: `∑_{d ≤ N} Λ(d) ⌊N/d⌋ = log N!`. -/
theorem sum_vonMangoldt_floor (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) =
      Real.log (N.factorial : ℝ) := by
  rw [← LeanClassics.RatioSums.sum_sum_divisors (fun d => ArithmeticFunction.vonMangoldt d),
    log_factorial_eq]
  exact sum_congr rfl fun n _ => ArithmeticFunction.vonMangoldt_sum




end LeanClassics.ChebyshevIdentity
end
end

-- LeanClassics.RobinMertensExplicit
section
/-
# Explicit Mertens-type bounds for the primorial bound (rung R2, session 2)

All unconditional, with explicit constants. `θ` and `ψ` are Mathlib's `Chebyshev.theta`, `Chebyshev.psi`;
`primesLE n` is the set of primes `≤ n`.

* `log_factorial_le`: `log n! ≤ n log n − n + (log n)/2 + 1` for `n ≥ 1` (Mathlib's Stirling sequence is
  antitone, with value `e/√2` at `1`).
* `sum_log_div_prime_le`: `∑_{p ≤ n} log p / p ≤ log n + 2/5` for `n ≥ 1000` (Legendre:
  `∑_p log p ⌊n/p⌋ ≤ ∑_d Λ(d) ⌊n/d⌋ = log n!`, `ChebyshevIdentity.sum_vonMangoldt_floor`; and
  `θ(n) ≤ n log 4`).
* `psi_ge`: `ψ(n) ≥ n log 2 − log(n + 1)` (Mathlib `Chebyshev.psi_ge`).
* `theta_ge_third`: `θ(n) ≥ n/3` for `n ≥ 2000` (with `|ψ − θ| ≤ 2 √x log x`,
  Mathlib `abs_psi_sub_theta_le_sqrt_mul_log`).
-/

open Real Finset

noncomputable section

namespace LeanClassics.RobinMertensExplicit

/- ### Stirling upper bound -/

theorem log_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    log (n.factorial : ℝ) ≤ n * log n - n + log n / 2 + 1 := by
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, zero_add] at hanti
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < √(2 * n : ℝ) * (n / exp 1) ^ n := by positivity
  rw [div_le_iff₀ hD] at hanti
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := log_le_log hf hanti
  have hs2 : (0 : ℝ) < √2 := by positivity
  rw [log_mul (by positivity) hD.ne', log_mul (by positivity) (by positivity), log_div (by positivity)
    hs2.ne', log_exp, log_pow, log_div hn0.ne' (exp_pos 1).ne', log_exp, log_sqrt (by positivity),
    log_sqrt (by norm_num), log_mul (by norm_num) hn0.ne'] at h
  linarith

/- ### Mertens' first theorem, upper half -/

lemma real_div_le_floor_add_one (n p : ℕ) (hp : 0 < p) :
    (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hp']
  have h1 : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  have h2 : n % p < p := Nat.mod_lt n hp
  have : (n : ℝ) = p * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : ((n % p : ℕ) : ℝ) ≤ p := by exact_mod_cast h2.le
  nlinarith

lemma sum_log_mul_floor_le_log_factorial (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, log p * ((n / p : ℕ) : ℝ) ≤ log (n.factorial : ℝ) := by
  rw [← ChebyshevIdentity.sum_vonMangoldt_floor]
  have hsub : Nat.primesLE n ⊆ Ioc 0 n := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    exact mem_Ioc.mpr ⟨hp.2.pos, hp.1⟩
  calc ∑ p ∈ Nat.primesLE n, log p * ((n / p : ℕ) : ℝ)
      = ∑ p ∈ Nat.primesLE n, ArithmeticFunction.vonMangoldt p * ((n / p : ℕ) : ℝ) := by
        refine sum_congr rfl fun p hp => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2]
    _ ≤ ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

lemma log_le_div_hundred {x : ℝ} (hx : 1000 ≤ x) : log x ≤ x / 100 := by
  have h1000 : log (1000 : ℝ) ≤ 6.9081 := by
    have : log (1000 : ℝ) = 3 * (log 2 + log 5) := by
      rw [show (1000 : ℝ) = (2 * 5) ^ 3 by norm_num, log_pow, log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [this]; linarith [log_two_lt_d9, log_five_lt_d9]
  have h := log_le_sub_one_of_pos (show 0 < x / 1000 by linarith)
  rw [log_div (by linarith) (by norm_num)] at h
  linarith

/-- **Mertens' first theorem, explicit upper half**: `∑_{p ≤ n} log p/p ≤ log n + 2/5` for `n ≥ 1000`. -/
theorem sum_log_div_prime_le {n : ℕ} (hn : 1000 ≤ n) :
    ∑ p ∈ Nat.primesLE n, log p / p ≤ log n + 2 / 5 := by
  have hnr : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- `n · ∑ log p / p ≤ ∑ log p ⌊n/p⌋ + θ(n)`
  have hmain : (n : ℝ) * ∑ p ∈ Nat.primesLE n, log p / p ≤
      ∑ p ∈ Nat.primesLE n, log p * ((n / p : ℕ) : ℝ) + ∑ p ∈ Nat.primesLE n, log p := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hpP := (Nat.mem_primesLE.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
    have hlog : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpP.one_lt.le)
    have := real_div_le_floor_add_one n p hpP.pos
    calc (n : ℝ) * (log p / p) = log p * ((n : ℝ) / p) := by ring
      _ ≤ log p * (((n / p : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left this hlog
      _ = _ := by ring
  have htheta : ∑ p ∈ Nat.primesLE n, log (p : ℝ) ≤ log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hfact := log_factorial_le (n := n) (by omega)
  have hleg := sum_log_mul_floor_le_log_factorial n
  have hlog4 : log (4 : ℝ) < 1.3863 := by
    have : log (4 : ℝ) = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    rw [this]; linarith [log_two_lt_d9]
  have hsmall := log_le_div_hundred hnr
  -- combine: n A ≤ n log n − n + log n / 2 + 1 + n log 4 ≤ n (log n + 2/5)
  have hA : (n : ℝ) * ∑ p ∈ Nat.primesLE n, log p / p ≤ n * (log n + 2 / 5) := by
    nlinarith
  exact le_of_mul_le_mul_left hA hn0

/- ### Chebyshev's lower bound for `θ` -/



end LeanClassics.RobinMertensExplicit
end
end

-- Erdos50FC.Singular
section
/-
# Erdős #50, rung R4b: `f' = 0` a.e. on `[0,1]` (Erdős 1939), hence FC's `erdos_50_singular`

The analysis half is
`Erdos50FC/SingularAnalysis.lean`; this file supplies the number theory and assembles.

For `N = y⁸`, R4a's decomposition `f(c) = ∑_{T ⊆ P_N} G_N(c/h_T)/w_T` is fed to `cover_ineq` with
`good = {T ⊆ P_y : ∑_{p∈T} log p ≤ 4 log y}`, `η_T = e^{-L_T}/y²`:
* good mass `∑_good 1/w_T ≥ (1/64)/ρ_N` (Markov on `L_T` with Mertens' first theorem, and
  `ρ_N/ρ_y ≥ 1/32` from Mertens' third);
* tail `G_N(1-η) ≤ 2/(Nη)` (Markov on `∑_{p ∣ n} 1/p`, all `p > N`);
* error and cover length `≪ log y / y`.
-/

open Filter Finset Real Topology MeasureTheory
open scoped Nat

namespace Erdos50
namespace Sing

open AtE Cont

/- ### 1. Sums over subsets of a set of primes -/

/-- `L_T = ∑_{p ∈ T} log p`. -/
noncomputable def L (T : Finset ℕ) : ℝ := ∑ p ∈ T, Real.log p

/-- `Q_P = ∏_{p ∈ P} (1 - 1/p)`. -/
noncomputable def Q (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))


lemma w_pos {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : 0 < w T :=
  lt_of_lt_of_le one_pos (w_ge_one hT)

lemma w_insert {q : ℕ} {T : Finset ℕ} (hq : q ∉ T) : w (insert q T) = ((q : ℝ) - 1) * w T := by
  rw [w, Finset.prod_insert hq, ← w]

lemma L_insert {q : ℕ} {T : Finset ℕ} (hq : q ∉ T) : L (insert q T) = Real.log q + L T := by
  rw [L, Finset.sum_insert hq, ← L]

lemma inv_Q_insert {q : ℕ} {P : Finset ℕ} (hq : q ∉ P) (hqp : q.Prime) :
    1 / Q (insert q P) = (1 + 1 / ((q : ℝ) - 1)) * (1 / Q P) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
  rw [Q, Finset.prod_insert hq, ← Q]
  have : (1 : ℝ) - 1 / q ≠ 0 := (one_sub_inv_pos hqp).ne'
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hqsub : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne'
  by_cases hQ : Q P = 0
  · simp [hQ]
  field_simp [hq0, hqsub, hQ, this]
  ring

/-- `∑_{T ⊆ P} 1/w_T = 1/Q_P`. -/
lemma sum_inv_w (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ T ∈ P.powerset, 1 / w T = 1 / Q P := by
  induction P using Finset.induction_on with
  | empty => simp [w, Q]
  | insert q P hq ih =>
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hqp := hP q (mem_insert_self q P)
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
    rw [Finset.sum_powerset_insert hq, inv_Q_insert hq hqp, ← ih hP', add_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
    rw [w_insert hqT]
    have := w_pos (fun p hp => hP' p (Finset.mem_powerset.mp hT hp))
    have : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp

/-- `∑_{T ⊆ P} L_T/w_T = (1/Q_P) ∑_{p ∈ P} log p / p`. -/
lemma sum_L_div_w (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ T ∈ P.powerset, L T / w T = (1 / Q P) * ∑ p ∈ P, Real.log p / p := by
  induction P using Finset.induction_on with
  | empty => simp [L]
  | insert q P hq ih =>
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hqp := hP q (mem_insert_self q P)
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
    have hq0 : (q : ℝ) - 1 ≠ 0 := by linarith
    rw [Finset.sum_powerset_insert hq, inv_Q_insert hq hqp, Finset.sum_insert hq]
    have h2 : ∑ T ∈ P.powerset, L (insert q T) / w (insert q T) =
        (1 / ((q : ℝ) - 1)) * (∑ T ∈ P.powerset, L T / w T) +
          (Real.log q / ((q : ℝ) - 1)) * ∑ T ∈ P.powerset, 1 / w T := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
      have := w_pos (fun p hp => hP' p (Finset.mem_powerset.mp hT hp))
      rw [w_insert hqT, L_insert hqT]
      field_simp
      ring
    rw [h2, ih hP', sum_inv_w P hP']
    have hq0' : (q : ℝ) ≠ 0 := by linarith
    field_simp
    ring

/-- Markov on `L_T`: the subsets with `L_T > t` carry `1/w`-mass at most `(1/Q_P)(∑ log p/p)/t`. -/
lemma sum_bad_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {t : ℝ} (ht : 0 < t) :
    ∑ T ∈ P.powerset.filter (fun T => t < L T), 1 / w T ≤
      (1 / Q P) * (∑ p ∈ P, Real.log p / p) / t := by
  rw [le_div_iff₀ ht, ← sum_L_div_w P hP, Finset.sum_mul]
  calc ∑ T ∈ P.powerset.filter (fun T => t < L T), 1 / w T * t
      ≤ ∑ T ∈ P.powerset.filter (fun T => t < L T), L T / w T := by
        refine Finset.sum_le_sum fun T hT => ?_
        obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
        have := w_pos (fun p hp => hP p (Finset.mem_powerset.mp hT1 hp))
        rw [div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right hT2.le this.le
    _ ≤ ∑ T ∈ P.powerset, L T / w T := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ => ?_
        have := w_pos (fun p hp => hP p (Finset.mem_powerset.mp hT hp))
        refine div_nonneg (Finset.sum_nonneg fun p hp => Real.log_natCast_nonneg p) this.le

/- ### 2. The tail law: `G_N(1-η) ≤ 2/(Nη)` -/

lemma totient_ge_of_Tn_empty {N n : ℕ} (hn : Tn N n = ∅) : (n : ℝ) * (1 - sY N n) ≤ φ n := by
  rw [totient_eq_mul_prod]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hfil : n.primeFactors.filter (fun p => ¬ p ≤ N) = n.primeFactors := by
    refine Finset.filter_true_of_mem fun p hp hpN => ?_
    have : p ∈ Tn N n := mem_Tn.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hpN⟩, Nat.prime_of_mem_primeFactors hp⟩,
      Nat.dvd_of_mem_primeFactors hp⟩
    rw [hn] at this; exact Finset.notMem_empty _ this
  rw [sY, hfil]
  apply one_sub_sum_le_prod
  · intro p _; positivity
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [div_le_one (by positivity)]; exact_mod_cast this.le

section Tail

variable {N : ℕ} (hN : 2 ≤ N) (hS : ∀ c : ℝ, ∃ v, (S c).HasDensity v)
include hN hS

lemma G_tail {η : ℝ} (hη : 0 < η) : G N (1 - η) ≤ 2 / (N * η) := by
  classical
  have hv := hd_G hN hS (1 - η)
  rw [hasDensity_iff] at hv
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply le_of_tendsto hv
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb', cnt_eq_card]
  set B := (Finset.Ioc 0 b).filter (fun n => η ≤ sY N n)
  have hsub : (Finset.range b).filter (· ∈ Z N ∅ (1 - η)) ⊆ B := by
    intro n hn
    obtain ⟨hnb, hnZ⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := fun h => not_mem_Z_zero N ∅ (1 - η) (h ▸ hnZ)
    obtain ⟨hT, hlt⟩ := hnZ
    have hn0' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0,
      (Finset.mem_range.mp hnb).le⟩, ?_⟩
    by_contra hcon
    push Not at hcon
    have := totient_ge_of_Tn_empty hT
    have : (n : ℝ) * (1 - η) < n * (1 - sY N n) := mul_lt_mul_of_pos_left (by linarith) hn0'
    linarith
  have hcard : η * B.card ≤ 2 * b / N := by
    calc η * B.card = ∑ n ∈ B, η := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ B, sY N n := Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ Finset.Ioc 0 b, sY N n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun n _ _ => Finset.sum_nonneg fun p _ => by positivity
      _ ≤ 2 * b / N := sum_sY_le N b (by omega)
  have h1 : (((Finset.range b).filter (· ∈ Z N ∅ (1 - η))).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 : (B.card : ℝ) ≤ 2 / (N * η) * b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [div_mul_cancel₀ (2 * (b : ℝ)) hN0.ne']
  exact h1.trans h2

lemma G_nonneg (c : ℝ) : 0 ≤ G N c := hd_nonneg (hd_G hN hS c)

lemma G_const {x y : ℝ} (hx : 1 < x) (hy : 1 < y) : G N x = G N y := by
  have h1 := hd_G hN hS x
  have h2 := hd_G hN hS y
  rw [Z_empty_eq_C0 hN hx] at h1
  rw [Z_empty_eq_C0 hN hy] at h2
  exact (hd_unique h1 (hd_C0 N)).trans (hd_unique h2 (hd_C0 N)).symm

lemma G_monotone : Monotone (G N) := fun _ _ h => G_mono hN hS h

end Tail

/- ### 3. Mertens -/

lemma primesLE_eq (n : ℕ) : Nat.primesLE n = primesTo n := by
  ext p
  simp only [Nat.primesLE, Nat.primesBelow, primesTo, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨Nat.zero_le _, by omega⟩, h2⟩
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨by omega, h2⟩

/-- Two-sided Mertens: eventually `(L/2) log x ≤ 1/ρ(⌊x⌋) ≤ 2 L log x`, `L = e^γ`. -/
lemma eventually_inv_rho :
    ∀ᶠ x : ℝ in atTop,
      Real.exp Real.eulerMascheroniConstant / 2 * Real.log x ≤ 1 / rho ⌊x⌋₊ ∧
      1 / rho ⌊x⌋₊ ≤ 2 * Real.exp Real.eulerMascheroniConstant * Real.log x := by
  have hM := LeanClassics.MertensThird.tendsto_prod_div_log
  set E := Real.exp Real.eulerMascheroniConstant
  have hE : 0 < E := Real.exp_pos _
  have h1 := hM.eventually (lt_mem_nhds (show E / 2 < E by linarith))
  have h2 := hM.eventually (gt_mem_nhds (show E < 2 * E by linarith))
  filter_upwards [h1, h2, eventually_gt_atTop (Real.exp 1)] with x hx1 hx2 hxe
  have hlog : 0 < Real.log x := Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hrho : 1 / rho ⌊x⌋₊ = ∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [rho, primesTo, Finset.prod_inv_distrib, one_div]
  rw [hrho]
  rw [lt_div_iff₀ hlog] at hx1
  rw [div_lt_iff₀ hlog] at hx2
  constructor <;> linarith

/- ### 4. Good mass, and `e^{±L_T}` -/

lemma one_le_log_of_ge {y : ℕ} (hy : 1000 ≤ y) : 1 ≤ Real.log y := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (1000 : ℝ) ≤ y := by exact_mod_cast hy
  linarith [Real.exp_one_lt_d9]

/-- For `y ≥ 1000`: `∑_{T ⊆ P_y, L_T ≤ 4 log y} 1/w_T ≥ (1/2)/ρ_y`. -/
lemma good_mass {y : ℕ} (hy : 1000 ≤ y) :
    (1 / 2) * (1 / rho y) ≤
      ∑ T ∈ (primesTo y).powerset.filter (fun T => L T ≤ 4 * Real.log y), 1 / w T := by
  have hP : ∀ p ∈ primesTo y, p.Prime := fun p hp => prime_of_mem_primesTo hp
  have hQ : Q (primesTo y) = rho y := rfl
  have hly := one_le_log_of_ge hy
  have ht : 0 < 4 * Real.log y := by linarith
  have hbad := sum_bad_le (primesTo y) hP ht
  have hm := LeanClassics.RobinMertensExplicit.sum_log_div_prime_le hy
  rw [primesLE_eq] at hm
  have htot := sum_inv_w (primesTo y) hP
  rw [← Finset.sum_filter_add_sum_filter_not (primesTo y).powerset
    (fun T => L T ≤ 4 * Real.log y)] at htot
  simp only [not_le] at htot
  rw [hQ] at hbad htot
  have hr : 0 < 1 / rho y := by have := rho_pos y; positivity
  have hS0 : 0 ≤ ∑ p ∈ primesTo y, Real.log p / p :=
    Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hb2 : (1 / rho y) * (∑ p ∈ primesTo y, Real.log p / p) / (4 * Real.log y) ≤
      (1 / 2) * (1 / rho y) := by
    rw [div_le_iff₀ ht]
    nlinarith
  linarith

lemma exp_L {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : Real.exp (L T) = ∏ p ∈ T, (p : ℝ) := by
  rw [L, Real.exp_sum]
  exact Finset.prod_congr rfl fun p hp => Real.exp_log (by exact_mod_cast (hT p hp).pos)

lemma exp_neg_L_le {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : Real.exp (-L T) ≤ 1 / w T := by
  rw [Real.exp_neg, exp_L hT, w, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    have := (hT p hp).pos; positivity
  · intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast (hT p hp).one_lt
    exact inv_anti₀ (by linarith) (by linarith)

lemma h_le_one {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : h T ≤ 1 := by
  have := prod_anti (Finset.empty_subset T) hT
  simpa [h] using this

/- ### 5. Assembly -/

lemma monotoneOn_f (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : MonotoneOn f (Set.Icc 0 1) :=
  fun c hc c' hc' hcc => hd_le (hf c hc) (hf c' hc') fun n (hn : (φ n : ℝ) < c * n) =>
    show (φ n : ℝ) < c' * n from lt_of_lt_of_le hn (mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg n))

lemma f_eq_F (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {N : ℕ} (hN : 2 ≤ N) :
    Set.EqOn f (fun x => ∑ T ∈ (primesTo N).powerset, 1 / w T * G N (x / h T)) (Set.Icc 0 1) := by
  intro c hc
  have h1 : (S c).HasDensity (f c) := hf c hc
  rw [hd_unique h1 (hd_S_sum hN (hS_of_hf hf) c)]
  exact Finset.sum_congr rfl fun T _ => by rw [div_eq_inv_mul, one_div]

/-- **R4b.** `f' = 0` almost everywhere on `[0,1]` (Erdős 1939). -/
theorem ae_derivWithin_eq_zero (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 0 := by
  have hS := hS_of_hf hf
  set E := Real.exp Real.eulerMascheroniConstant with hE_def
  have hE : 0 < E := Real.exp_pos _
  refine ae_zero_of_covers (monotoneOn_f f hf) (c := 1 / 64) (by norm_num) ?_
  intro ε hε
  have hev := eventually_inv_rho
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev
  have h2 := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (tendsto_pow_atTop (by norm_num : (8 : ℕ) ≠ 0))).eventually hev
  obtain ⟨y, ⟨hy1a, -⟩, ⟨-, hy2b⟩, hy3, hy4⟩ :=
    (h1.and (h2.and ((eventually_ge_atTop 1000).and (eventually_ge_atTop ⌈64 * E / ε⌉₊)))).exists
  simp only [Function.comp_apply, Nat.floor_natCast] at hy1a hy2b
  set N := y ^ 8 with hN_def
  have hy0 : (1000 : ℝ) ≤ y := by exact_mod_cast hy3
  have hypos : (0 : ℝ) < y := by linarith
  have hN : 2 ≤ N := le_trans (by omega) (Nat.le_self_pow (by norm_num) y)
  have hNr : (N : ℝ) = (y : ℝ) ^ 8 := by simp [hN_def]
  have hlogN : Real.log (N : ℝ) = 8 * Real.log y := by rw [hNr, Real.log_pow]; norm_num
  have hlogy : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hypos]
  have hlog1 := one_le_log_of_ge hy3
  have hyε : 64 * E / ε ≤ y := (Nat.le_ceil _).trans (by exact_mod_cast hy4)
  have hyε' : 64 * E ≤ ε * y := by rw [div_le_iff₀ hε] at hyε; linarith
  -- Mertens consequences
  set R := 1 / rho N with hR
  have hR0 : 0 < R := by have := rho_pos N; positivity
  have hRle : R ≤ 16 * E * y := by
    have := hy2b; rw [hlogN] at this; nlinarith
  have hry : (1 / 32) * R ≤ 1 / rho y := by
    have := hy2b; rw [hlogN] at this; nlinarith
  -- the data
  set I := (primesTo N).powerset with hI
  set good := (primesTo y).powerset.filter (fun T => L T ≤ 4 * Real.log y) with hgood_def
  set K : ℝ := (y : ℝ) ^ 2 with hK
  have hK1 : 1 < K := by rw [hK]; nlinarith
  set η : Finset ℕ → ℝ := fun T => Real.exp (-L T) / K with hη
  set F := fun x => ∑ T ∈ I, 1 / w T * G N (x / h T) with hF
  have hprI : ∀ T ∈ I, ∀ p ∈ T, p.Prime := fun T hT p hp =>
    prime_of_mem_primesTo (Finset.mem_powerset.mp hT hp)
  have hyN : primesTo y ⊆ primesTo N := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, h2⟩
    exact (Finset.mem_Icc.mp h1).2.trans (Nat.le_self_pow (by norm_num) y)
  have hgood : good ⊆ I := fun T hT =>
    Finset.mem_powerset.mpr ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1).trans hyN)
  have hhpos : ∀ T ∈ I, 0 < h T := fun T hT => h_pos (hprI T hT)
  have hh1 : ∀ T ∈ I, h T ≤ 1 := fun T hT => h_le_one (hprI T hT)
  have ha : ∀ T ∈ I, 0 ≤ 1 / w T := fun T hT => (one_div_pos.mpr (w_pos (hprI T hT))).le
  have hη0 : ∀ T ∈ good, 0 ≤ η T := fun T _ => by positivity
  have hη1 : ∀ T ∈ good, η T < 1 := fun T _ => by
    rw [hη, div_lt_one (by linarith)]
    calc Real.exp (-L T) ≤ 1 := Real.exp_le_one_iff.mpr (by
            simp only [neg_nonpos, L]
            exact Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)
      _ < K := hK1
  have hGm := G_monotone hN hS
  have hGc : ∀ x y : ℝ, 1 < x → 1 < y → G N x = G N y := fun x y hx hy => G_const hN hS hx hy
  -- f = F on Ioo 0 1, so their derivatives agree there
  have hEq : Set.EqOn (deriv f) (deriv F) (Set.Ioo 0 1) :=
    ((f_eq_F f hf hN).mono Set.Ioo_subset_Icc_self).deriv isOpen_Ioo
  have hUsub := U_subset h good η (fun T hT => hhpos T (hgood hT)) (fun T hT => hh1 T (hgood hT)) hη1
  have hUm := measurableSet_U good h η
  refine ⟨U good h η, hUsub, hUm, ?_, ?_⟩
  · -- length of the cover
    refine (volume_U h good η).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun T hT =>
      mul_nonneg (hhpos T (hgood hT)).le (hη0 T hT)]
    apply ENNReal.ofReal_le_ofReal
    calc ∑ T ∈ good, h T * η T ≤ ∑ T ∈ good, 1 / w T / K := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hTI := hgood hT
          calc h T * η T ≤ η T := mul_le_of_le_one_left (hη0 T hT) (hh1 T hTI)
            _ ≤ 1 / w T / K := div_le_div_of_nonneg_right (exp_neg_L_le (hprI T hTI)) (by linarith)
      _ ≤ ∑ T ∈ I, 1 / w T / K :=
          Finset.sum_le_sum_of_subset_of_nonneg hgood fun T hT _ => div_nonneg (ha T hT) (by linarith)
      _ = R / K := by
          rw [← Finset.sum_div, hI, sum_inv_w _ fun p hp => prime_of_mem_primesTo hp]; rfl
      _ ≤ ε := by
          rw [div_le_iff₀ (by linarith), hK]
          nlinarith
  · -- the cover inequality
    have hci := cover_ineq I (fun T => 1 / w T) h hGm hhpos hh1 ha good hgood η hη0 hη1
    have hiF := integral_F I (fun T => 1 / w T) h hGm hGc hhpos hh1
    set B := ∫ x in (0 : ℝ)..1, deriv (G N) x with hB
    have hB0 : 0 ≤ B := by
      have hmem := (hGm.monotoneOn (Set.uIcc 0 1)).intervalIntegral_deriv_mem_uIcc
      have : G N 0 ≤ G N 1 := hGm zero_le_one
      rw [Set.uIcc_of_le (by linarith)] at hmem
      exact hmem.1
    have hsumI : ∑ T ∈ I, 1 / w T = R := by
      rw [hI, sum_inv_w _ fun p hp => prime_of_mem_primesTo hp]; rfl
    have hA : ∫ x in Set.Ioo (0 : ℝ) 1, deriv f x = R * B := by
      rw [setIntegral_congr_fun measurableSet_Ioo hEq, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, hiF, hsumI]
    have hU : ∫ x in U good h η, deriv f x = ∫ x in U good h η, deriv F x :=
      setIntegral_congr_fun hUm fun x hx => hEq (hUsub hx)
    rw [hA, hU]
    refine le_trans ?_ hci
    -- per-T tail
    have htail : ∀ T ∈ good, G N (1 - η T) - G N 0 ≤ 2 / K := by
      intro T hT
      have hTI := hgood hT
      have hLT := (Finset.mem_filter.mp hT).2
      have hηpos : 0 < η T := by positivity
      have h0 := G_nonneg hN hS 0
      have ht := G_tail hN hS hηpos
      have hexp : 1 / (y : ℝ) ^ 4 ≤ Real.exp (-L T) := by
        rw [Real.exp_neg, one_div]
        apply inv_anti₀ (Real.exp_pos _)
        calc Real.exp (L T) ≤ Real.exp (4 * Real.log y) := Real.exp_le_exp.mpr hLT
          _ = (y : ℝ) ^ 4 := by
              rw [show 4 * Real.log (y : ℝ) = Real.log ((y : ℝ) ^ 4) by rw [Real.log_pow]; norm_num,
                Real.exp_log (by positivity)]
      have hNη : K ≤ N * η T := by
        rw [hNr, hη, hK, mul_div_assoc']
        rw [le_div_iff₀ (by positivity)]
        have : (y : ℝ) ^ 8 * (1 / (y : ℝ) ^ 4) = (y : ℝ) ^ 4 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (y : ℝ) ^ 8)]
      have : 2 / (N * η T) ≤ 2 / K := div_le_div_of_nonneg_left (by norm_num) (by linarith) hNη
      linarith
    have hgm := good_mass hy3
    have hgood_mass : (1 / 64) * R ≤ ∑ T ∈ good, 1 / w T := by linarith
    have herr : ∑ T ∈ good, 1 / w T * (G N (1 - η T) - G N 0) ≤ R * (2 / K) := by
      calc ∑ T ∈ good, 1 / w T * (G N (1 - η T) - G N 0) ≤ ∑ T ∈ good, 1 / w T * (2 / K) :=
            Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (htail T hT) (ha T (hgood hT))
        _ = (∑ T ∈ good, 1 / w T) * (2 / K) := by rw [Finset.sum_mul]
        _ ≤ (∑ T ∈ I, 1 / w T) * (2 / K) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg hgood fun T hT _ => ha T hT
        _ = R * (2 / K) := by rw [hsumI]
    have hRK : R * (2 / K) ≤ ε := by
      rw [hK, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hsplit : ∑ T ∈ good, 1 / w T * (B - (G N (1 - η T) - G N 0)) =
        B * ∑ T ∈ good, 1 / w T - ∑ T ∈ good, 1 / w T * (G N (1 - η T) - G N 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left hgood_mass hB0]

/-- **FC's `erdos_50_singular`** (Erdős 1939), in FC's exact wording, for every `f` with
`IsDistributionOfPhiRatio f`. -/
theorem singular_distribution (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    IsPurelySingularOn f (Set.Icc 0 1) :=
  (singular_iff_ae f hf).mpr (ae_derivWithin_eq_zero f hf)

end Sing
end Erdos50
end

theorem OMA.solution : type_of% @Erdos50.erdos_50_singular :=
  Erdos50.Sing.singular_distribution

/-
Apache 2.0 distribution notices from the source package:

Erdos50 (standalone package)
Copyright 2026 Sky (GitHub: ChironTheCentaur)

The original work in this package (Erdos50FC/, LeanClassics/, Erdos50.lean, check.py, AxiomAudit.lean,
PlantedSorry.lean, controls/) is licensed under the Apache License, Version 2.0 (see LICENSE).

The definitions `IsDistributionOfPhiRatio` and `IsPurelySingularOn`, the statement of `erdos_50_singular`, and the
definitions `Set.partialDensity` and `Set.HasDensity` (Erdos50FC/Statement.lean) are copied verbatim from
google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/50.lean and
FormalConjecturesForMathlib/Data/Set/Density.lean, commit ea8e3e19), Copyright The Formal Conjectures Authors,
licensed under the Apache License, Version 2.0.

Zeta23/ is a subset of zeta-23-lean, Copyright 2026 Anthropic, PBC, licensed under the Apache License, Version 2.0
(LICENSE.zeta23, NOTICE.zeta23), as ported to Lean v4.35.0 / Mathlib 56a005855ea1. It is not relicensed.

Mathlib and the Lean toolchain packages are fetched at build time and are not included.

Zeta23 — a Lean 4 formalization of critical-line zero-proportion theorems
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product includes software derived from PrimeNumberTheoremAnd
(https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
Copyright the PrimeNumberTheoremAnd contributors, licensed under the Apache License, Version 2.0.
The derived files are the ones under Zeta23/FromPNTPlus/; each carries its upstream notice
(source file, upstream commit, original copyright line) and a description of the local modifications.
Some of those files in turn derive from mathlib (https://github.com/leanprover-community/mathlib4),
Copyright the mathlib contributors, Apache License, Version 2.0; their original headers are preserved.

This product depends on, but does not include, Lean 4 (https://github.com/leanprover/lean4) and
mathlib4 with its standard dependency set — fetched by the build tool from their public repositories at the
revisions pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, import-graph, LeanSearchClient and
plausible are released under the Apache License, Version 2.0; Cli (leanprover/lean4-cli) is released under the
MIT License (Copyright (c) 2021 Marc Huisinga). None of these dependencies is included in this repository.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
