import Mathlib

/-!
# Partitioning all quadruples into families sharing at most one point

Source: https://mathoverflow.net/questions/363198, with the definition in
https://mathoverflow.net/questions/363026. Related sequence: OEIS A365910.
Credit: @strickvl

The finite optimum at ten through thirteen points is unconditional. The
large-n implication isolates Keevash's large-set existence theorem
(The existence of designs II, Theorem 1.2) as its explicit input.
-/

namespace OMA.S_mo_363198
namespace QuadColoring

open Finset

abbrev Block (n : ℕ) := {A : Finset (Fin n) // A.card = 4}

abbrev Pair (n : ℕ) := {T : Finset (Fin n) // T.card = 2}

def Good {n m : ℕ} (c : Block n → Fin m) : Prop :=
  ∀ A B : Block n, c A = c B → 2 ≤ (A.val ∩ B.val).card → A = B

def Large {n m : ℕ} (c : Block n → Fin m) : Prop :=
  ∀ (j : Fin m) (T : Pair n), ∃! A : Block n, c A = j ∧ T.val ⊆ A.val

def Feasible (n m : ℕ) : Prop := ∃ c : Block n → Fin m, Good c

def Minimum (n m : ℕ) : Prop := Feasible n m ∧ ∀ r : ℕ, Feasible n r → m ≤ r

def LargeAt (n : ℕ) : Prop := ∃ c : Block n → Fin ((n-2).choose 2), Large c

end QuadColoring
open QuadColoring

theorem main :
    (Minimum 10 42 ∧ Minimum 11 55 ∧ Minimum 12 55 ∧ Minimum 13 55) ∧
    (∀ {n m : ℕ} (c : Block n → Fin m), Good c → n.choose 4 ≤ m*(n*((n-1)/3)/4)) ∧
    (∀ {n m : ℕ}, 4≤n → ∀ (c : Block n → Fin m), Good c →
      (n % 3 = 0 → (n-1)*(n-2) ≤ 2*m) ∧ (n % 3 = 2 → (n-1)*(n-3) ≤ 2*m)) ∧
    (∀ {n : ℕ}, 4≤n → ∀ c : Block n → Fin ((n-2).choose 2),
      (Good c ↔ Large c) ∧ (Good c → n%12=1 ∨ n%12=4)) ∧
    (∀ {N₀ : ℕ}, (∀ N, N₀ ≤ N → (N%12=1 ∨ N%12=4) → LargeAt N) →
      ∀ n, 4≤n → N₀≤n →
      (∃ m, Minimum n m ∧ (n-2).choose 2 ≤ m ∧ m ≤ (n+6).choose 2) ∧
      ((n%12=1 ∨ n%12=4) → Minimum n ((n-2).choose 2)) ∧
      ((n%12=0 ∨ n%12=3) → Minimum n ((n-1).choose 2))) ∧
    (LargeAt 16 → Minimum 15 91 ∧ Minimum 16 91) := by
  sorry

end OMA.S_mo_363198
