import OMAStatements.S_mo_491604
import Mathlib

-- Problem: mo-491604, a residually finite Dedekind domain of characteristic zero with a
-- transcendental element
-- Upstream: formal-conjectures statements/mo-491604.lean:0 (declaration OMA.S_mo_491604.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: a formalization of a standard example, the ring of 2-adic integers.
-- It is a discrete valuation ring of characteristic zero, its quotients by nonzero ideals are the
-- finite rings of integers modulo 2^n, and it is uncountable while only countably many of its
-- elements are algebraic over the integers. No new result is claimed, and the wider question of
-- the MathOverflow thread 491604 (what can be said about such domains) is not addressed.
--
-- Proof idea. Uncountability: the space of 2-adic integers is complete and has no isolated points
-- (x + 2^n tends to x), so the Cantor space embeds into it.

namespace OMA.MO491604

open Filter Topology

instance two_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The powers of `2` tend to `0` in the ring of 2-adic integers. -/
theorem tendsto_two_pow : Tendsto (fun n : ℕ => ((2 : ℕ) : ℤ_[2]) ^ n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [PadicInt.norm_p]
  norm_num

/-- The ring of 2-adic integers has no isolated points. -/
theorem perfect_univ : Perfect (Set.univ : Set ℤ_[2]) := by
  refine ⟨isClosed_univ, fun x _ => ?_⟩
  rw [accPt_iff_frequently]
  have h1 : Tendsto (fun n : ℕ => x + ((2 : ℕ) : ℤ_[2]) ^ n) atTop (𝓝 x) := by
    have := tendsto_two_pow.const_add x
    simpa using this
  refine h1.frequently (Frequently.of_forall (fun n => ⟨?_, Set.mem_univ _⟩))
  intro h
  have h2 : ((2 : ℕ) : ℤ_[2]) ^ n = 0 := by
    have h3 : x + ((2 : ℕ) : ℤ_[2]) ^ n = x + 0 := by rw [h, add_zero]
    exact add_left_cancel h3
  have h4 : ((2 : ℕ) : ℤ_[2]) ≠ 0 := by
    intro h5
    have h6 := PadicInt.norm_p (p := 2)
    rw [h5, norm_zero] at h6
    norm_num at h6
  exact pow_ne_zero n h4 h2

/-- The ring of 2-adic integers is not countable. -/
theorem not_countable : ¬ Countable ℤ_[2] := by
  intro hc
  obtain ⟨f, -, -, hf⟩ := perfect_univ.exists_nat_bool_injection ⟨0, Set.mem_univ _⟩
  have h1 : Cardinal.mk (ℕ → Bool) ≤ Cardinal.mk ℤ_[2] := Cardinal.mk_le_of_injective hf
  have h2 : Cardinal.mk ℤ_[2] ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have h3 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  rw [h3] at h1
  exact absurd (lt_of_lt_of_le Cardinal.aleph0_lt_continuum (le_trans h1 h2)) (lt_irrefl _)

/-- Some 2-adic integer is transcendental over the integers. -/
theorem exists_transcendental : ∃ x : ℤ_[2], Transcendental ℤ x := by
  by_contra h
  apply not_countable
  have h1 : ∀ x : ℤ_[2], IsAlgebraic ℤ x := by
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  have h2 : (Set.univ : Set ℤ_[2]).Countable := by
    have h3 := Algebraic.countable ℤ ℤ_[2]
    have h4 : {x : ℤ_[2] | IsAlgebraic ℤ x} = Set.univ := Set.eq_univ_of_forall h1
    rwa [h4] at h3
  exact Set.countable_univ_iff.mp h2

/-- Every quotient of the 2-adic integers by a nonzero ideal is finite. -/
theorem finite_quot (I : Ideal ℤ_[2]) (hI : I ≠ ⊥) : Finite (ℤ_[2] ⧸ I) := by
  obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p hI
  rw [hn, ← PadicInt.ker_toZModPow]
  exact Finite.of_injective _ (RingHom.kerLift_injective (PadicInt.toZModPow (p := 2) n))

end OMA.MO491604

theorem OMA.solution : type_of% @OMA.S_mo_491604.main := by
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact fun I hI => OMA.MO491604.finite_quot I hI
  · exact OMA.MO491604.exists_transcendental
