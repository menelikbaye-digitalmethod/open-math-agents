import OMAStatements.S_arxiv_2107_14284
import Mathlib

open OMA.S_arxiv_2107_14284

noncomputable def x1 (i : ℕ+) : Nat.Primes := ⟨Nat.nth Nat.Prime ((i : ℕ) - 1), Nat.prime_nth_prime _⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_14284.main := by
  have hf : supernorm = PrimeMultiset.prod ∘ Multiset.map x1 := by
    funext l
    show (l.map ithPrime).prod = (PrimeMultiset.toPNatMultiset (l.map x1)).prod
    unfold PrimeMultiset.toPNatMultiset
    rw [Multiset.map_map]
    rfl
  have hb : x1.Bijective := ⟨fun a b h => PNat.eq (by
      have := Nat.nth_injective Nat.infinite_setOfPred_prime (congrArg Subtype.val h)
      have := a.pos; have := b.pos; omega),
    fun p => ⟨⟨Nat.count Nat.Prime p + 1, by omega⟩, Subtype.ext (by
      simp only [x1, PNat.mk_coe, Nat.add_sub_cancel]; exact Nat.nth_count p.2)⟩⟩
  refine ⟨?_, by simp [supernorm], fun a b => by simp [supernorm, Multiset.prod_add]⟩
  rw [hf]
  exact PNat.factorMultisetEquiv.symm.bijective.comp
    ⟨Multiset.map_injective hb.1, Multiset.map_surjective_of_surjective hb.2⟩
