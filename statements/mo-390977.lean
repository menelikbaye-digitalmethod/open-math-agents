import Mathlib

/-! Source: https://mathoverflow.net/questions/390977 -/

namespace OMA.S_mo_390977

/-- The given weights label the parts. A positive part assigned to weight a
corresponds to its unique positive multiplier when a is positive. -/
def valid (weights xs : List ℕ) (pool : Finset ℕ) (n : ℕ) : Prop :=
  List.Forall₂ (fun a x => a ∣ x) weights xs ∧ xs.Nodup ∧
    (∀ x ∈ xs, x ∈ pool) ∧ xs.sum = n

def count : List ℕ → Finset ℕ → ℕ → ℕ
  | [], _, n => if n = 0 then 1 else 0
  | a::as, pool, n => ∑ x ∈ pool.filter (fun x => a ∣ x ∧ x ≤ n),
      count as (pool.erase x) (n-x)

theorem main : ∀ (weights : List ℕ) (n : ℕ), ∃ T : Finset (List ℕ),
    (∀ xs, xs ∈ T ↔ valid weights xs (Finset.Icc 1 n) n) ∧
    T.card = count weights (Finset.Icc 1 n) n := by sorry

end OMA.S_mo_390977
