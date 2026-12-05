import Mathlib

/-!
# Specific unit in ring of Witt vectors

Source: https://mathoverflow.net/questions/248164 (AndreasK, 24 August 2016)
Credit: @sobrien032

“My Question is now as follows: Does this unit come from the ring
𝒪 ⊗[ℤₚ] W(𝒪)?”

The question gives the equivalent formulation: “So the question is, whether
(π^(p-1),π^(p²-1),…) lies in the image of the 𝒪-linear extension of the ghost map
𝒪 ⊗[ℤₚ] W(𝒪) → 𝒪^ℕ.”

`main` states the affirmative answer for every prime, ring of integers and uniformizer.

* We present the ring of integers by a discrete valuation ring `O` finite over
  `ℤ_[p]` with injective structure map. Its fraction field is a finite extension
  of `ℚ_[p]`. Finiteness gives integrality and a discrete valuation ring is
  integrally closed, so `O` is the integral closure of `ℤ_[p]` in that field. Conversely
  the ring of integers of each such local field is a finite discrete valuation
  ring over `ℤ_[p]`. Total ramification means the residue field is induced
  surjectively by the base, expressed by surjectivity of the composite to
  `IsLocalRing.ResidueField O`. The base maximal ideal automatically maps to zero
  there because the extension is integral and the base is local.
* A uniformizer generates the maximal ideal. The Witt vectors and their ghost
  map are Mathlib's usual p-typical ones. The ℤ_[p]-algebra structure is the
  canonical one with constant ghosts, constructed over ℤ_[p] and then mapped
  to O. The extension is the actual tensor-product homomorphism, taking
  a ⊗ w to a times the ghost of w in every coordinate.
* The sequence starts at π^(p-1), so index n : ℕ has exponent
  p^(n+1)-1. The relative Witt ring and Verschiebung are implicit in the
  equivalent ghost formulation supplied in the question. Relative ghost
  coordinates are injective because π is a nonzero divisor, and the constant
  sequence of ones is the image of the tensor identity, so subtracting from
  that sequence preserves image membership.
-/

namespace OMA.S_mo_248164

open scoped TensorProduct
open WittVector

/-- The canonical map into the Witt vectors of the base, with its constant-ghost property. -/
noncomputable def padicWittConstants (p : ℕ) [Fact p.Prime] :
    {f : ℤ_[p] →+* WittVector p ℤ_[p] //
      ∀ a, ghostMap (f a) = Function.const ℕ a} := by
  classical
  let F : (ℕ → ℤ_[p]) → (ℕ → ℤ_[p]) := fun x => ghostMap (WittVector.mk p x)
  have hF : Continuous F := by
    apply continuous_pi
    intro n
    change Continuous (fun x : ℕ → ℤ_[p] => ghostComponent n (WittVector.mk p x))
    simp only [ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk]
    fun_prop
  have hex : ∀ a : ℤ_[p], ∃ w : WittVector p ℤ_[p], ghostMap w = Function.const ℕ a := by
    have hclosed : IsClosed (Set.range F) := (isCompact_range hF).isClosed
    intro a
    have ha : Function.const ℕ a ∈ Set.range F := by
      refine PadicInt.denseRange_intCast.induction_on a ?_ ?_
      · exact hclosed.preimage (continuous_pi fun _ => continuous_id)
      · intro z
        let w : WittVector p ℤ_[p] := z
        refine ⟨w.coeff, ?_⟩
        change ghostMap (WittVector.mk p w.coeff) = Function.const ℕ (z : ℤ_[p])
        rw [show WittVector.mk p w.coeff = w from WittVector.ext fun _ => rfl]
        exact map_intCast ghostMap z
    obtain ⟨x, hx⟩ := ha
    exact ⟨WittVector.mk p x, hx⟩
  have hinj : Function.Injective (ghostMap (p := p) (R := ℤ_[p])) := by
    intro x y h
    apply WittVector.ext
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have he := congrFun h n
      simp only [ghostMap_apply, ghostComponent_apply, aeval_wittPolynomial,
        Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at he
      have hsum :
          (∑ i ∈ Finset.range n, (p : ℤ_[p]) ^ i * x.coeff i ^ p ^ (n - i)) =
          ∑ i ∈ Finset.range n, (p : ℤ_[p]) ^ i * y.coeff i ^ p ^ (n - i) := by
        exact Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
      rw [hsum, add_right_inj] at he
      exact mul_left_cancel₀
        (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) he
  choose f hf using hex
  refine ⟨{ toFun := f
            map_zero' := hinj ?_
            map_one' := hinj ?_
            map_add' := fun a b => hinj ?_
            map_mul' := fun a b => hinj ?_ }, hf⟩
  all_goals
    simp only [hf, map_zero, map_one, map_add, map_mul]
    rfl

/-- The p-adic algebra structure on the ordinary Witt vectors used for scalar extension. -/
noncomputable abbrev padicWittAlgebra (p : ℕ) [Fact p.Prime] (O : Type*)
    [CommRing O] [Algebra ℤ_[p] O] : Algebra ℤ_[p] (WittVector p O) :=
  ((WittVector.map (algebraMap ℤ_[p] O)).comp (padicWittConstants p).1).toAlgebra

/-- The scalar extension of the usual ghost map. -/
noncomputable def extendedGhost (p : ℕ) [Fact p.Prime] (O : Type*)
    [CommRing O] [Algebra ℤ_[p] O] :
    letI := padicWittAlgebra p O
    O ⊗[ℤ_[p]] WittVector p O →ₐ[O] (ℕ → O) := by
  letI := padicWittAlgebra p O
  let g : WittVector p O →ₐ[ℤ_[p]] (ℕ → O) :=
    { ghostMap with
      commutes' := fun a => by
        funext n
        let w := (padicWittConstants p).1 a
        change ghostComponent n (WittVector.map (algebraMap ℤ_[p] O) w) = algebraMap ℤ_[p] O a
        have h := congrFun ((padicWittConstants p).2 a) n
        change ghostComponent n w = a at h
        rw [← h]
        simp only [ghostComponent_apply, aeval_wittPolynomial, WittVector.map_coeff,
          map_sum, map_mul, map_pow, map_natCast] }
  exact Algebra.TensorProduct.lift (Pi.constAlgHom (R := O) ℕ O) g (fun _ _ => Commute.all _ _)

/-- The specified ghost sequence belongs to the image for every totally ramified local field. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O] [IsDomain O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] [IsDiscreteValuationRing O],
    Function.Injective (algebraMap ℤ_[p] O) →
    Function.Surjective ((IsLocalRing.residue O).comp (algebraMap ℤ_[p] O)) →
    ∀ π : O, Ideal.span {π} = IsLocalRing.maximalIdeal O →
      (fun n : ℕ => π ^ (p ^ (n + 1) - 1)) ∈ Set.range (extendedGhost p O) := by
  sorry

end OMA.S_mo_248164
