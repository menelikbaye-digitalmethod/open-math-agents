import Mathlib

namespace OMA.S_arxiv_2611_20784

open scoped BigOperators

/-- Sign written additively in the field of two elements. -/
def parity {n : ℕ} (p : Equiv.Perm (Fin n)) : ZMod 2 :=
  if Equiv.Perm.sign p = 1 then 0 else 1

structure Hypertournament (n : ℕ) (V : Type) where
  orient : (Fin n ↪ V) → ZMod 2
  alternate : ∀ t (p : Equiv.Perm (Fin n)),
    orient (p.toEmbedding.trans t) = orient t + parity p

def Preserves {n : ℕ} {V W : Type} (A : Hypertournament n V) (B : Hypertournament n W)
    (f : V ↪ W) : Prop :=
  ∀ t, B.orient (t.trans f) = A.orient t

def IsHomogeneous {n : ℕ} (M : Hypertournament n ℕ) : Prop :=
  ∀ (k : ℕ) (a b : Fin k ↪ ℕ),
    (∀ t : Fin n ↪ Fin k, M.orient (t.trans a) = M.orient (t.trans b)) →
    ∃ g : Equiv.Perm ℕ, Preserves M M g.toEmbedding ∧ ∀ i, g (a i) = b i

abbrev FiniteHypertournament (n : ℕ) := Σ k : ℕ, Hypertournament n (Fin k)

def Embeds {n : ℕ} (A : FiniteHypertournament n) {V : Type} (B : Hypertournament n V) : Prop :=
  ∃ f : Fin A.1 ↪ V, Preserves A.2 B f

/-- Each ordered pair has a nonconstant link in every ordering of the remaining vertices.
Quantifying over full orders is equivalent, since every order on the remainder extends. -/
def PairCancelling {n : ℕ} (A : FiniteHypertournament (n + 3)) : Prop :=
  n + 4 ≤ A.1 ∧ ∀ u v : Fin A.1, u ≠ v → ∀ order : LinearOrder (Fin A.1),
    letI := order
    ∃ s t : Fin (n + 3) ↪ Fin A.1,
      s 0 = u ∧ s 1 = v ∧ t 0 = u ∧ t 1 = v ∧
      (∀ i j : Fin (n + 3), 2 ≤ i.val → i < j → s i < s j) ∧
      (∀ i j : Fin (n + 3), 2 ≤ i.val → i < j → t i < t j) ∧
      A.2.orient s ≠ A.2.orient t

def ForbiddingAge {n : ℕ} (M : Hypertournament (n + 3) ℕ) : Prop :=
  ∃ F : Set (FiniteHypertournament (n + 3)),
    (∀ A ∈ F, PairCancelling A) ∧
    ∀ A : FiniteHypertournament (n + 3), Embeds A M ↔ ∀ B ∈ F, ¬ Embeds B A.2

def IsEven {n : ℕ} {V : Type} (A : Hypertournament n V) : Prop :=
  ∀ t : Fin (n + 1) ↪ V, ∑ i : Fin (n + 1), A.orient (i.succAboveEmb.trans t) = 0

def EvenAge {n : ℕ} (M : Hypertournament n ℕ) : Prop :=
  Odd n ∧ ∀ A : FiniteHypertournament n, Embeds A M ↔ IsEven A.2

/-- The rational line endowed with its induced strict cyclic order. -/
def Cyclic (a b c : ℚ) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

def IsCyclicOrder {n : ℕ} (M : Hypertournament (n + 3) ℕ) : Prop :=
  n = 0 ∧ ∃ e : ℕ ≃ ℚ,
    ∀ t : Fin (n + 3) ↪ ℕ, M.orient t = 0 ↔ Cyclic (e (t 0)) (e (t 1)) (e (t 2))

def ExactlyOne (A B C : Prop) : Prop :=
  (A ∧ ¬ B ∧ ¬ C) ∨ (B ∧ ¬ A ∧ ¬ C) ∨ (C ∧ ¬ A ∧ ¬ B)

/-- Conjecture 1.4 of Konečný. Arity n + 3 ranges over all arities at least three. -/
theorem main :
    ∀ (n : ℕ) (M : Hypertournament (n + 3) ℕ), IsHomogeneous M →
      ExactlyOne (ForbiddingAge M) (EvenAge M) (IsCyclicOrder M) := by
  sorry

end OMA.S_arxiv_2611_20784
