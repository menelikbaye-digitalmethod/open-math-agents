import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Prime binary prefixes of Chaitin's halting probability

Source: https://math.stackexchange.com/questions/2285471/does-chaitins-constant-have-infinitely-many-prime-prefixes
Credit: @Mmexicann
-/

namespace OMA.S_mse_2285471

def IsPrefixFreeMachine (machine : List Bool →. List Bool) : Prop :=
  Partrec machine ∧
    ∀ p q : List Bool, (machine p).Dom → (machine q).Dom →
      (∃ suffix : List Bool, q = p ++ suffix) → p = q

def IsOptimalMachine (machine : List Bool →. List Bool) : Prop :=
  IsPrefixFreeMachine machine ∧
    ∀ other : List Bool →. List Bool, IsPrefixFreeMachine other →
      ∃ overhead : ℕ, ∀ program output : List Bool, output ∈ other program →
        ∃ code : List Bool, output ∈ machine code ∧ code.length ≤ program.length + overhead

noncomputable def haltingProbability (machine : List Bool →. List Bool) : ℝ := by
  classical
  exact ∑' program : List Bool, if (machine program).Dom then (1 / 2 : ℝ) ^ program.length else 0

theorem main :
    ∃ machine : List Bool →. List Bool, IsOptimalMachine machine ∧
      {n : ℕ | Nat.Prime ⌊(2 : ℝ) ^ n * haltingProbability machine⌋₊}.Infinite := by
  sorry

end OMA.S_mse_2285471
