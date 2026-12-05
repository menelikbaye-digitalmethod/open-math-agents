import Mathlib

/-!
# Lower Bounds for Admissible Values of the Travelling Wave Speed in Asymmetrically Supported Beam

Source: https://arxiv.org/abs/2412.07500
Credit: @myonlinecode1988

H. Formánková Levá, G. Holubová, P. Nečesal, Conjecture 26 (first assertion). The paper says
all statements of Conjecture 26 remain hypotheses they are not able to prove or disprove, and
lists it as open question Q4 (Is it possible to confirm or refute Conjecture 26?).

Conjecture 26 (verbatim): Let Σ_T^P be the Fučík spectrum of (49) with a period T > 0 and
β̂ be given by (50). Then for any q > 1, β*(q) = β̂(q). Moreover, both suprema in (50) are
attained [...].

Only the first assertion, β*(q) = β̂(q) for every q > 1, is formalized here (not the
attainment part).

Objects of the paper:
* H²(ℝ) = W^{2,2}(ℝ) (Sobolev space, weak derivatives). In one dimension an element of
  W^{2,2}(ℝ) is exactly (the a.e. class of) a function v for which there are v₁, v₂ in L²(ℝ)
  with v(b) - v(a) = ∫_a^b v₁ and v₁(b) - v₁(a) = ∫_a^b v₂ for all a, b (absolutely continuous
  representatives, Brezis Thm 8.2); then v₁ = v' and v₂ = v'' are the weak derivatives, unique
  a.e. This is `IsH2 v v₁ v₂` below; no smoothness or compact support is assumed.
* (5)  J(α, β, v) = ∫_ℝ ((v'')² - 2 (v')² + α (v⁺)² + β (v⁻)²) dx, with v^± = max(±v, 0).
  `J α β v v₁ v₂` is this integral with the weak derivatives v₁ = v', v₂ = v''; all four terms
  are integrable since v, v₁, v₂ ∈ L².
* (13) β*(q) = sup {β > 0 : ∃ v ∈ H²(ℝ), J(qβ, β, v) = 0},  q > 1.
  Here v must be nontrivial: for v = 0 the condition holds for every β, which would make the
  supremum +∞, whereas the paper states 9/25 ≤ β*(q) ≤ 1 right after (13), and its own
  reformulation in Section 4 is the supremum of the Rayleigh quotient over v ∈ H²(ℝ) \ {0}.
  Nontriviality in H²(ℝ) means v is not a.e. zero.
* (49) v'''' + 2 v'' + α v⁺ - β v⁻ = 0, x ∈ ℝ, v(x + T) = v(x);  Σ_T^P is the set of
  (α, β) ∈ ℝ² for which (49) has a nontrivial solution. We use classical C⁴ solutions on ℝ
  (any weak periodic solution is C⁴ by bootstrapping, the nonlinearity being continuous).
* (50) β̂(q) = sup_{T > 0} sup {β > 0 : (qβ, β) ∈ Σ_T^P}. The iterated supremum equals the
  supremum of the union over T > 0 of these sets, which is what we use.

Since 9/25 ≤ β*(q) ≤ 1 (paper, after (13)), β*(q) is a real number, and the conjectured
equality β*(q) = β̂(q) of suprema is equivalent to: the set defining β*(q) and the union set
defining β̂(q) have the same real least upper bound. (If the second set were empty or
unbounded above, β̂(q) would not equal the real number β*(q), and `main` is false as well.)
-/

namespace OMA.S_arxiv_2412_07500

open MeasureTheory

/-- `v ∈ H²(ℝ) = W^{2,2}(ℝ)` with weak derivatives `v₁ = v'` and `v₂ = v''`: `v, v₁, v₂ ∈ L²(ℝ)`
and `v`, `v₁` are absolutely continuous with `v' = v₁`, `v₁' = v₂` (fundamental theorem of
calculus on every interval). -/
def IsH2 (v v₁ v₂ : ℝ → ℝ) : Prop :=
  MemLp v 2 volume ∧ MemLp v₁ 2 volume ∧ MemLp v₂ 2 volume ∧
    (∀ a b : ℝ, ∫ x in a..b, v₁ x = v b - v a) ∧
    (∀ a b : ℝ, ∫ x in a..b, v₂ x = v₁ b - v₁ a)

/-- The functional `J(α, β, v)` of equation (5), written with the weak derivatives
`v₁ = v'` and `v₂ = v''` of `v ∈ H²(ℝ)`. -/
noncomputable def J (α β : ℝ) (v v₁ v₂ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, ((v₂ x) ^ 2 - 2 * (v₁ x) ^ 2
    + α * (max (v x) 0) ^ 2 + β * (max (-(v x)) 0) ^ 2)

/-- The set whose supremum is `β*(q)` in equation (13), over nontrivial `v ∈ H²(ℝ)`. -/
def betaStarSet (q : ℝ) : Set ℝ :=
  {β : ℝ | 0 < β ∧ ∃ v v₁ v₂ : ℝ → ℝ, IsH2 v v₁ v₂ ∧ ¬ (v =ᵐ[volume] 0) ∧
    J (q * β) β v v₁ v₂ = 0}

/-- The Fučík spectrum `Σ_T^P` of the periodic problem (49) with period `T`. -/
def periodicFucikSpectrum (T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ v : ℝ → ℝ, ContDiff ℝ 4 v ∧ Function.Periodic v T ∧ v ≠ 0 ∧
    ∀ x : ℝ, iteratedDeriv 4 v x + 2 * iteratedDeriv 2 v x
      + p.1 * max (v x) 0 - p.2 * max (-(v x)) 0 = 0}

/-- The union over `T > 0` of the sets in (50); its supremum is `β̂(q)`. -/
def betaHatSet (q : ℝ) : Set ℝ :=
  {β : ℝ | 0 < β ∧ ∃ T : ℝ, 0 < T ∧ (q * β, β) ∈ periodicFucikSpectrum T}

/-- Conjecture 26 (first assertion): for every `q > 1`, `β*(q) = β̂(q)`. -/
theorem main :
    ∀ q : ℝ, 1 < q → ∃ b : ℝ, IsLUB (betaStarSet q) b ∧ IsLUB (betaHatSet q) b := by
  sorry

end OMA.S_arxiv_2412_07500
