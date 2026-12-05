import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Tactic

namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1

open Polynomial

/-- The image of finite principal parts modulo integral and diagonal families
computes the adelic genus: every restricted family is integral off a finite set. -/
def H1 : Prop :=
  let g (K : Type) [Field K] [Algebra ℚ K] : ℕ :=
    let P := {v : ValuationSubring K // v ≠ ⊤ ∧ ∀ c : ℚ, algebraMap ℚ K c ∈ v}
    let integral : Submodule ℚ (P → K) :=
      ⨅ v : P, (Submodule.span ℚ (v.val : Set K)).comap (LinearMap.proj v)
    let constants : K →ₗ[ℚ] (P → K) := LinearMap.pi fun _ => LinearMap.id
    let principalParts : (P →₀ K) →ₗ[ℚ] _ :=
      (integral ⊔ constants.range).mkQ.comp Finsupp.lcoeFun
    Module.finrank ℚ principalParts.range
  let genusBound (p : ℚ[X]) : Prop :=
    let A := AdjoinRoot ((X : Polynomial (ℚ[X]))^2 - C p)
    ∃ dom : IsDomain A, letI := dom
    2 ≤ g (FractionRing A)
  ∀ a b c : ℚ × ℚ, 0 < a.2 → 0 < b.2 → 0 < c.2 → a ≠ b → a ≠ c → b ≠ c →
    let q (v : ℚ × ℚ) : ℚ[X] := (X - C v.1)^2 + C v.2
    let p := q a * q b * q c
    genusBound p

/-- Degree-one-place Faltings in the principal-parts formulation for double covers. -/
def H2 : Prop :=
  let g (K : Type) [Field K] [Algebra ℚ K] : ℕ :=
    let P := {v : ValuationSubring K // v ≠ ⊤ ∧ ∀ c : ℚ, algebraMap ℚ K c ∈ v}
    let integral : Submodule ℚ (P → K) :=
      ⨅ v : P, (Submodule.span ℚ (v.val : Set K)).comap (LinearMap.proj v)
    let constants : K →ₗ[ℚ] (P → K) := LinearMap.pi fun _ => LinearMap.id
    let principalParts : (P →₀ K) →ₗ[ℚ] _ :=
      (integral ⊔ constants.range).mkQ.comp Finsupp.lcoeFun
    Module.finrank ℚ principalParts.range
  let genusBound (p : ℚ[X]) : Prop :=
    let A := AdjoinRoot ((X : Polynomial (ℚ[X]))^2 - C p)
    ∃ dom : IsDomain A, letI := dom
    2 ≤ g (FractionRing A)
  ∀ p : ℚ[X], genusBound p →
    let A := AdjoinRoot ((X : Polynomial (ℚ[X]))^2 - C p)
    ∃ dom : IsDomain A, letI := dom
    let K := FractionRing A
    {v : ValuationSubring K | v ≠ ⊤ ∧ (∀ c : ℚ, algebraMap ℚ K c ∈ v) ∧
      Nonempty (IsLocalRing.ResidueField v ≃+* ℚ)}.Finite

/-- Transfer away from the branch locus, via the valuation ring at an affine point. -/
def H3 : Prop :=
  ∀ p : ℚ[X], let A := AdjoinRoot ((X : Polynomial (ℚ[X]))^2 - C p)
    ∀ dom : IsDomain A, letI := dom
    let K := FractionRing A
    {v : ValuationSubring K | v ≠ ⊤ ∧ (∀ c : ℚ, algebraMap ℚ K c ∈ v) ∧
      Nonempty (IsLocalRing.ResidueField v ≃+* ℚ)}.Finite →
      {t : ℚ | ∃ y : ℚ, y^2 = p.eval t ∧ y ≠ 0}.Finite

theorem positive_ordinate (a b c : ℚ × ℚ) (ha : 0 < a.2) (hb : 0 < b.2)
    (hc : 0 < c.2) (t y : ℚ)
    (hy : y^2 = ((t-a.1)^2+a.2)*((t-b.1)^2+b.2)*((t-c.1)^2+c.2)) : y ≠ 0 := by
  have positive (v : ℚ × ℚ) (h : 0 < v.2) : 0 < (t-v.1)^2+v.2 := by positivity
  have hp := mul_pos (mul_pos (positive a ha) (positive b hb)) (positive c hc)
  intro hz
  have hp' : 0 < y^2 := hy.symm ▸ hp
  simpa only [hz, zero_pow (by decide : 2 ≠ 0), lt_self_iff_false] using hp'

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1.H1 := by
  intro genus faltings transfer a b c ha hb hc hab hac hbc
  let q (v : ℚ × ℚ) : ℚ[X] := (X - C v.1)^2 + C v.2
  let p := q a * q b * q c
  have bound := genus a b c ha hb hc hab hac hbc
  obtain ⟨dom, hfinite⟩ := faltings p bound
  apply Set.Finite.subset (transfer p dom hfinite)
  rintro t ⟨y, hy⟩
  exact ⟨y, by simpa only [p, q, eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C] using hy,
    positive_ordinate a b c ha hb hc t y hy⟩

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1
