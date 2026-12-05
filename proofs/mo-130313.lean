import OMAStatements.S_mo_130313
import Mathlib

-- Problem mo-130313: there is an uncountable commutative ring with a countably infinite spectrum.
-- Upstream: statements/mo-130313.lean (declaration OMA.S_mo_130313.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- Example: R = ℤ × ℝ. It is uncountable because ℝ is. Its spectrum is the disjoint union of
-- Spec ℤ and Spec ℝ. Spec ℤ is countable (every ideal of ℤ is principal, so an ideal is
-- determined by a generator in ℤ) and infinite (the ideals (p), p prime, are distinct primes);
-- Spec ℝ is a single point (a field has only the ideals ⊥ and ⊤).

namespace OMA.P_mo_130313

private theorem countable_ideal_int : Countable (Ideal ℤ) := by
  refine Function.Injective.countable (f := fun I : Ideal ℤ => Submodule.IsPrincipal.generator I) ?_
  intro I J h
  rw [← Ideal.span_singleton_generator I, ← Ideal.span_singleton_generator J]
  exact congrArg (fun x => Ideal.span {x}) h

private theorem countable_spec_real : Countable (PrimeSpectrum ℝ) := by
  have : Subsingleton (PrimeSpectrum ℝ) := ⟨fun p q => by
    have hp := (Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top
    have hq := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
    exact PrimeSpectrum.ext (hp.trans hq.symm)⟩
  infer_instance

private theorem countable_spec {R : Type} [CommRing R] (h : Countable (Ideal R)) :
    Countable (PrimeSpectrum R) :=
  Function.Injective.countable (f := fun p : PrimeSpectrum R => p.asIdeal)
    (fun _ _ e => PrimeSpectrum.ext e)

private def primeIdeal (p : {p : ℕ // p.Prime}) : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(p.1 : ℤ)}, by
    rw [Ideal.span_singleton_prime (by exact_mod_cast p.2.ne_zero)]
    exact Nat.prime_iff_prime_int.mp p.2⟩

private theorem primeIdeal_injective : Function.Injective primeIdeal := by
  intro p q h
  have h1 : Ideal.span {(p.1 : ℤ)} = Ideal.span {(q.1 : ℤ)} := congrArg PrimeSpectrum.asIdeal h
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at h1
  exact Subtype.ext (by simpa using h1)

private theorem infinite_spec_int : Infinite (PrimeSpectrum ℤ) := by
  have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  exact Infinite.of_injective primeIdeal primeIdeal_injective

private theorem sol :
    ∃ (R : Type) (_ : CommRing R),
      Uncountable R ∧ Countable (PrimeSpectrum R) ∧ Infinite (PrimeSpectrum R) := by
  refine ⟨ℤ × ℝ, inferInstance, ?_, ?_, ?_⟩
  · refine ⟨fun h => ?_⟩
    have : Countable ℝ := Function.Injective.countable (f := fun x : ℝ => ((0 : ℤ), x))
      (fun a b e => by simpa using e)
    exact (not_countable (α := ℝ)) this
  · have e := PrimeSpectrum.primeSpectrumProd ℤ ℝ
    have h1 := countable_spec countable_ideal_int
    have h2 := countable_spec_real
    exact Function.Injective.countable (f := e) e.injective
  · have e := PrimeSpectrum.primeSpectrumProd ℤ ℝ
    have := infinite_spec_int
    exact Infinite.of_injective e.symm e.symm.injective

end OMA.P_mo_130313

theorem OMA.solution : type_of% @OMA.S_mo_130313.main := OMA.P_mo_130313.sol
