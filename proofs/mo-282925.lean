import OMAStatements.S_mo_282925
import Mathlib

-- Problem mo-282925: a bounded distributive lattice with an antichain larger than 2 ^ |C| for
-- every chain C.
-- Counterexample (from a comment by Joseph Van Name on the question, with the observation of
-- Wojowu that its chains are countable): L is the lattice of finite subsets of a set X together
-- with a top element, where X = Set (Set ℕ) has cardinality 2 ^ (2 ^ ℵ₀). The singletons form an
-- antichain of cardinality |X|. Distinct elements of a chain of finite sets have distinct
-- cardinalities, so every chain is countable and 2 ^ |C| ≤ 2 ^ ℵ₀ < |X|.

namespace OMA.P_mo_282925

abbrev X := Set (Set ℕ)

noncomputable instance : DecidableEq X := Classical.decEq _

abbrev L := WithTop (Finset X)

theorem chain_countable (C : Set L) (hC : IsChain (· ≤ ·) C) : C.Countable := by
  have key (c d : L) (h1 : c ≤ d) (h : WithTop.map Finset.card c = WithTop.map Finset.card d) :
      c = d := by
    induction c using WithTop.recTopCoe <;> induction d using WithTop.recTopCoe <;> simp_all
    exact Finset.eq_of_subset_of_card_le h1 h.ge
  refine (Set.mapsTo_univ (WithTop.map Finset.card) C).countable_of_injOn
    (fun c hc d hd h => ?_) Set.countable_univ
  rcases hC.total hc hd with h1 | h1
  exacts [key _ _ h1 h, (key _ _ h1 h.symm).symm]

end OMA.P_mo_282925

open OMA.P_mo_282925 in
theorem OMA.solution : type_of% @OMA.S_mo_282925.main := by
  intro h
  let g : X → L := fun x => (({x} : Finset X) : L)
  have hg : Function.Injective g := fun x y h => by simpa [g] using h
  have hA : IsAntichain (· ≤ ·) (Set.range g) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne hle
    apply hne
    simp only [g, WithTop.coe_le_coe, Finset.singleton_subset_singleton] at hle
    rw [hle]
  obtain ⟨C, hC, hcard⟩ := h L (Set.range g) hA
  rw [Cardinal.mk_range_eq g hg, Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_nat] at hcard
  exact absurd (hcard.trans (Cardinal.power_le_power_left two_ne_zero
    (Cardinal.mk_le_aleph0_iff.mpr (chain_countable C hC).to_subtype))) (not_le.mpr (Cardinal.cantor _))
