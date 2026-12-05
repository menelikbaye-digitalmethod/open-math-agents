import Mathlib

/-!
An asymptotically tight answer to the worst-case question and a finite decision
algorithm for complete strict preference lists. Question 2 is probabilistic.
Source: https://mathoverflow.net/questions/149459
Credit: @ihor-sokoliuk
-/

namespace OMA.S_mo_149459

/-- In each row, rank the owner last and give the remaining agents distinct
consecutive ranks starting at zero. The owner's rank never enters a comparison. -/
def Profile (n : ℕ) := Fin n → Equiv.Perm (Fin n)

def Valid {n : ℕ} (r : Profile n) : Prop :=
  ∀ i, ((r i) i).val + 1 = n

def Stable {n : ℕ} (r : Profile n) (t : ℕ) (m : Fin n → Fin n) : Prop :=
  (∀ i, m i ≠ i ∧ m (m i) = i) ∧
    ∀ i j, i ≠ j → m i ≠ j →
      ¬ (((r i) j).val + t ≤ ((r i) (m i)).val ∧
         ((r j) i).val + t ≤ ((r j) (m j)).val)

instance {n : ℕ} (r : Profile n) (t : ℕ) (m : Fin n → Fin n) :
    Decidable (Stable r t m) := by unfold Stable; infer_instance

/-- All solutions, hence both a decision procedure and a way to find a witness. -/
def solutions {n : ℕ} (r : Profile n) (t : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (Stable r t)

/-- Both clauses concern perfect matchings. The first applies on every even-sized
population above the bound, and together the two clauses determine the growth
rate of the worst-case threshold. The last clause specifies the algorithm. -/
theorem main :
    (∀ n t : ℕ, Even n → 1 ≤ t → 8 * t ≤ n + 2 →
      ∃ r : Profile n, Valid r ∧ ¬ ∃ m, Stable r t m) ∧
    (∀ n : ℕ, Even n → ∀ r : Profile n, Valid r →
      ∃ m, Stable r (n / 2) m) ∧
    (∀ (n t : ℕ) (r : Profile n) (m : Fin n → Fin n),
      m ∈ solutions r t ↔ Stable r t m) := by
  sorry

end OMA.S_mo_149459
