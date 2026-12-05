import Mathlib

/-!
# Balancing first choices in families of bucket permutations

Source: https://mathoverflow.net/questions/110769
Credit: @strickvl

Each row ranks all buckets. Once a set of live buckets is chosen, each row
assigns its item to the first live bucket. Spread is measured in whole items.
The lower bound rules out a bounded gap for a growing polynomial number of
rows. For 32 buckets, 1024 rows force a gap of at least three, and three
deletions already suffice to force a gap of two. A second bound treats
840 rows. Two opposite orderings give gap one for any bucket count.
-/
noncomputable section
open Finset
namespace OMA.S_mo_110769

def wins {R A : Type*} [Fintype R] [DecidableEq A] (rank : R → A → ℕ)
    (S : Finset A) (a : A) : ℝ :=
  ∑ i, if ∀ b ∈ S.erase a, rank i a < rank i b then 1 else 0

def balanced {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (g : ℝ) : Prop :=
  ∀ (S : Finset A) (a b : A), a ∈ S → b ∈ S → |wins rank S a - wins rank S b| ≤ g

def c (t : ℕ) : ℝ := 2^t * (t.factorial:ℝ)^2 / (2*t+1).factorial

def opposite {n : ℕ} (row : Bool) (a : Fin n) : ℕ :=
  if row then a.val else n-1-a.val

def violation {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (minLive : ℕ) (threshold : ℝ) : Prop :=
  ∃ S : Finset (Fin 32), minLive ≤ S.card ∧
    ∃ a ∈ S, ∃ b ∈ S, threshold < |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S b|

theorem main :
    (∃ build : (n m g : ℕ) → Option (Fin m → Equiv.Perm (Fin n)), ∀ n m g,
      ((build n m g).isSome ↔ ∃ r : Fin m → Equiv.Perm (Fin n),
        balanced (fun i a => (r i a).val) g) ∧
      ∀ r, build n m g = some r → balanced (fun i a => (r i a).val) g) ∧
    (∀ r : Fin 1024 → Fin 32 ≃ Fin 32, violation r 1 2 ∧ violation r 29 1) ∧
    (∀ b t m : ℕ, 0 < m → 2*m ≤ b.choose t →
      ∀ (r : Fin m → Option (Fin b × Bool) ≃ Fin (2*b+1)) (g : ℝ),
      balanced (fun i a => (r i a).val) g → c t * Real.sqrt m / (4*4^t) ≤ g) ∧
    (∀ r : Fin 840 → Option (Fin 31) ≃ Fin 32,
      ∃ S : Finset (Option (Fin 31)), none ∈ S ∧ 4 ≤ S.card ∧ S.card ≤ 7 ∧
        ∃ a ∈ S, ∃ d ∈ S, 1 < |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S d|) ∧
    (∀ n : ℕ, balanced (@opposite n) 1) := by
  sorry

end OMA.S_mo_110769
