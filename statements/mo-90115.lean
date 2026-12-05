import Mathlib

namespace OMA.S_mo_90115

abbrev Class (n : ℕ) := ConjClasses (Equiv.Perm (Fin n))

/-- Take the cycle lengths, including one part of size one per fixed point. -/
def parts (n : ℕ) : Class n → Multiset ℕ :=
  @Quotient.lift (Equiv.Perm (Fin n)) (Multiset ℕ) (IsConj.setoid _)
    (fun g => g.partition.parts)
    (fun _ _ h => congrArg Nat.Partition.parts (Equiv.Perm.partition_eq_of_isConj.mp h))

/-- The finer partition can be grouped into blocks with the given coarser sums. -/
def Refines (finer coarser : Multiset ℕ) : Prop :=
  ∃ blocks : Multiset (Multiset ℕ), blocks.join = finer ∧ blocks.map Multiset.sum = coarser

noncomputable def classSize (n : ℕ) (a : Class n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => ConjClasses.mk g = a)).card

/-- The coefficient of the class sum of C in the product of the class sums of A and B.
Each element of C occurs equally often, by simultaneous conjugation. -/
noncomputable def coefficient (n : ℕ) (a b c : Class n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun gh : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    ConjClasses.mk gh.1 = a ∧ ConjClasses.mk gh.2 = b ∧
      ConjClasses.mk (gh.1 * gh.2) = c)).card / classSize n c

/-- The canonical Frobenius trace on the class-sum basis, given by the identity coefficient. -/
noncomputable def classTrace (n : ℕ) (a : Class n) : ℕ := by
  classical
  exact if a = 1 then 1 else 0

/-- MathOverflow question 90115, attributed to user79456 in the source catalog.
https://mathoverflow.net/questions/90115

Is refinement of cycle partitions determined by the structure constants and trace of the
complex class algebra in its class-sum basis? Intrinsic determination means invariance
under every relabeling of that basis preserving the product and trace. -/
theorem main :
    ∀ (n : ℕ) (e : Class n ≃ Class n),
      (∀ a b c, coefficient n (e a) (e b) (e c) = coefficient n a b c) →
      (∀ a, classTrace n (e a) = classTrace n a) →
      ∀ a b, Refines (parts n (e a)) (parts n (e b)) ↔ Refines (parts n a) (parts n b) := by
  sorry

end OMA.S_mo_90115
