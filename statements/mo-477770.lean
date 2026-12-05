import Mathlib

/-!
# Polynomial-time ranking of alternating sign matrices

Source: https://mathoverflow.net/questions/477770
Credit: @romechenko

The input is encoded by a unary size prefix and two bits per matrix entry,
and the rank is encoded in binary. One machine must work for every size.
The required ranking is a bijection onto the consecutive integers
starting at one for each fixed size.
-/

namespace OMA.S_mo_477770

def prefixSum {n : ℕ} (r : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), r j

/-- All prefixes of an alternating row or column sum to zero or one,
and the entire row or column sums to one. -/
def IsAlternatingLine {n : ℕ} (r : Fin n → ℤ) : Prop :=
  (∑ j : Fin n, r j) = 1 ∧
  ∀ k : ℕ, k ≤ n → prefixSum r k = 0 ∨ prefixSum r k = 1

def IsAlternatingSignMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
  (∀ i, IsAlternatingLine (fun j => M i j)) ∧
  (∀ j, IsAlternatingLine (fun i => M i j))

abbrev ASM (n : ℕ) :=
  {M : Matrix (Fin n) (Fin n) ℤ // IsAlternatingSignMatrix M}

abbrev Input := Σ n : ℕ, ASM n

def encodeInput (x : Input) : List Bool :=
  let M := x.2.val
  let rows := List.ofFn fun i : Fin x.1 =>
    List.ofFn fun j : Fin x.1 => [M i j == -1, M i j == 1]
  List.replicate x.1 true ++ [false] ++ rows.flatten.flatten

def encodeRank (k : ℕ) : List Bool :=
  (Nat.digits 2 k).map fun b => b == 1

theorem main :
    ∃ rank : Input → ℕ,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeRank rank) ∧
      ∀ n : ℕ,
        (∀ M : ASM n, 1 ≤ rank ⟨n, M⟩ ∧ rank ⟨n, M⟩ ≤ Nat.card (ASM n)) ∧
        Function.Injective (fun M : ASM n => rank ⟨n, M⟩) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ Nat.card (ASM n) →
          ∃ M : ASM n, rank ⟨n, M⟩ = k) := by
  sorry

end OMA.S_mo_477770
