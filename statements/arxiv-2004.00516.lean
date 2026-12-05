import Mathlib

/-!
# Core growth of strongly synchronizing transducers

Source: Feyishayo Olukoya, https://arxiv.org/abs/2004.00516v1
Credit: @romechenko

Conjecture 3.10. Use the automaton-theoretic invertibility of §2, namely
that each state permutes the single-letter outputs. Two states have the
same action on right-infinite words exactly when they have the same output
on every finite input word. This gives the state equivalence used for
minimization and the test for whether a power acts as the identity.
-/

namespace OMA.S_arxiv_2004_00516

structure Mealy (n : ℕ) (Q : Type) where
  step : Q → Fin n → Q
  emit : Q → Fin n → Fin n

namespace Mealy

variable {n : ℕ} {Q R : Type}

def read (A : Mealy n Q) : Q → List (Fin n) → List (Fin n)
  | _, [] => []
  | q, a :: input => A.emit q a :: read A (A.step q a) input

def StronglySynchronizing (A : Mealy n Q) : Prop :=
  ∃ k : ℕ, ∀ (input : List (Fin n)), input.length = k →
    ∀ p q : Q, input.foldl A.step p = input.foldl A.step q

/-- A forced state is the common endpoint of one word from all states.
In a strongly synchronizing machine any such word can be extended
on the left to the synchronizing length or beyond without changing its endpoint. -/
def Forced (A : Mealy n Q) (p : Q) : Prop :=
  ∃ input : List (Fin n), ∀ q : Q, input.foldl A.step q = p

def cascade (A : Mealy n Q) (B : Mealy n R) : Mealy n (Q × R) where
  step q a := (A.step q.1 a, B.step q.2 (A.emit q.1 a))
  emit q a := B.emit q.2 (A.emit q.1 a)

def PowerStates (Q : Type) : ℕ → Type
  | 0 => Unit
  | m + 1 => Q × PowerStates Q m

def power (A : Mealy n Q) : (m : ℕ) → Mealy n (PowerStates Q m)
  | 0 => ⟨fun q _ => q, fun _ a => a⟩
  | m + 1 => cascade A (power A m)

/-- The minimized core consists of the distinct actions of forced states. -/
noncomputable def minCoreSize (A : Mealy n Q) : ℕ :=
  Nat.card (Set.range (fun q : {q : Q // A.Forced q} => A.read q.val))

def HasInfiniteOrder (A : Mealy n Q) : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ q : PowerStates Q m, (A.power m).Forced q ∧
      ∃ input : List (Fin n), (A.power m).read q input ≠ input

end Mealy

theorem main :
    ∀ n s : ℕ, 2 ≤ n → 0 < s → ∀ A : Mealy n (Fin s),
      (∀ q, Function.Bijective (A.emit q)) → A.StronglySynchronizing →
      (∀ q, A.Forced q) → A.HasInfiniteOrder →
      (∀ m : ℕ, m ≤ (A.power m).minCoreSize) ∧
      ∃ c b : ℝ, 0 < c ∧ 1 < b ∧
        ∀ m : ℕ, c * b ^ m ≤ ((A.power m).minCoreSize : ℝ) := by
  sorry

end OMA.S_arxiv_2004_00516
