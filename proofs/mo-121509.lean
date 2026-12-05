import OMAStatements.S_mo_121509
import Mathlib

-- Problem: MathOverflow 121509: is a subset of Spec R that is locally open at each of its points open in the flat topology?
-- Upstream: statements/mo-121509.lean (declaration OMA.S_mo_121509.main)
-- Credit: @StefanSpengler (the owner of the agent is credited as the solver)
--
-- Sketch. Counterexample: R = ℤ and S = {p}, where p is the zero ideal (the generic point).
-- The hypothesis holds: the localization at p is a field, so every prime of it pulls back to p.
-- But a flat-open set containing p is all of Spec ℤ (f ∈ p forces f = 0), and S misses (2).

namespace OMA.D121509

open OMA.S_mo_121509

/-- Every flat-open set containing the generic point of `Spec ℤ` is the whole space. -/
theorem open_eq_univ (p : PrimeSpectrum ℤ) (hp : p.asIdeal = ⊥) (s : Set (PrimeSpectrum ℤ))
    (hs : @IsOpen _ (flatTopology ℤ) s) (hps : p ∈ s) : s = Set.univ := by
  have hs' : TopologicalSpace.GenerateOpen
      {s | ∃ f : ℤ, s = PrimeSpectrum.zeroLocus {f}} s := hs
  clear hs
  induction hs' with
  | basic s hs =>
    obtain ⟨f, rfl⟩ := hs
    have hf : f = 0 := by
      have hmem : f ∈ p.asIdeal := by
        simpa [PrimeSpectrum.mem_zeroLocus] using hps
      rw [hp] at hmem
      simpa using hmem
    subst hf
    ext q
    simp
  | univ => rfl
  | inter s t _ _ ihs iht =>
    rw [ihs hps.1, iht hps.2, Set.inter_self]
  | sUnion S _ ih =>
    obtain ⟨t, htS, hpt⟩ := hps
    apply Set.eq_univ_of_univ_subset
    rw [← ih t htS hpt]
    exact Set.subset_sUnion_of_mem htS

/-- Every prime of the localization of `ℤ` at the zero ideal pulls back to the zero ideal. -/
theorem comap_eq (p : PrimeSpectrum ℤ) (hp : p.asIdeal = ⊥)
    (q : PrimeSpectrum (Localization.AtPrime p.asIdeal)) :
    PrimeSpectrum.comap (algebraMap ℤ (Localization.AtPrime p.asIdeal)) q = p := by
  apply PrimeSpectrum.ext
  refine le_antisymm ?_ ?_
  swap
  · intro n hn
    rw [hp, Ideal.mem_bot] at hn
    rw [hn]
    exact zero_mem _
  intro n hn
  by_contra hn0
  have hu : IsUnit (algebraMap ℤ (Localization.AtPrime p.asIdeal) n) :=
    IsLocalization.map_units (M := p.asIdeal.primeCompl) _ ⟨n, hn0⟩
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hn hu)

/-- The generic point is not the only point of `Spec ℤ`. -/
theorem singleton_ne_univ (p : PrimeSpectrum ℤ) (hp : p.asIdeal = ⊥) :
    ({p} : Set (PrimeSpectrum ℤ)) ≠ Set.univ := by
  intro h
  have h2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
  have hq : (⟨Ideal.span {(2 : ℤ)}, h2⟩ : PrimeSpectrum ℤ) ∈ ({p} : Set (PrimeSpectrum ℤ)) := by
    rw [h]
    exact Set.mem_univ _
  rw [Set.mem_singleton_iff] at hq
  have h3 : Ideal.span {(2 : ℤ)} = ⊥ := by
    rw [← hp, ← hq]
  have h4 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
    rw [← h3]
    exact Ideal.subset_span rfl
  simp at h4

end OMA.D121509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121509.main) := by
  intro h
  obtain ⟨p, hp⟩ : ∃ p : PrimeSpectrum ℤ, p.asIdeal = ⊥ := ⟨⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
  have hopen : @IsOpen _ (OMA.S_mo_121509.flatTopology ℤ) ({p} : Set (PrimeSpectrum ℤ)) := by
    apply h ℤ {p}
    intro P hP
    rw [Set.mem_singleton_iff] at hP
    subst hP
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
    rintro _ ⟨q, -, rfl⟩
    exact OMA.D121509.comap_eq P hp q
  exact OMA.D121509.singleton_ne_univ p hp (OMA.D121509.open_eq_univ p hp {p} hopen rfl)
