import Mathlib

/-!
# Rare-event concentration for adaptive Bernoulli sums

Source: Fellow4, https://mathoverflow.net/questions/482514 (CC BY-SA 4.0).
Formalization: @thomasharvey94. The source compares with the martingale bound
in Beygelzimer et al., https://arxiv.org/abs/1002.4058.

A finite binary probability tree records the conditional Bernoulli law after
each history. Each node labels its modal bit and its probability q of a
deviation from that bit. fromProbability constructs precisely the usual node
with probability p of a one, including ties and deterministic branches.
prob is the event probability obtained by the law of total probability.
rareMass is the sum of the conditional smaller probabilities. variance is the
usual sum of conditional Bernoulli variances. The threshold index k below
corresponds to k+1 deviations from conditional modal predictions.
-/

namespace OMA.S_mo_482514
open Set

/-- Each node has its own conditional Bernoulli law. The first child follows
the modal bit, the second its complement. A tie may use either bit as mode. -/
inductive Tree : Type
| stop
| trial (mode : Bool) (q : Icc (0:ℝ) (1/2)) (usual unusual : Tree)

def Path : Tree → Type
| .stop => Unit
| .trial _ _ l r => Sum (Path l) (Path r)

noncomputable def prob : (T : Tree) → (Path T → Prop) → ℝ
| .stop, A => by classical exact if A () then 1 else 0
| .trial _ q l r, A => (1-q.1)*prob l (fun w => A (Sum.inl w)) +
  q.1*prob r (fun w => A (Sum.inr w))

def bit (b : Bool) : ℝ := if b then 1 else 0

def mean (m : Bool) (q : ℝ) : ℝ := if m then 1-q else q

def centered : (T : Tree) → Path T → ℝ
| .stop, _ => 0
| .trial m q l _, .inl w => bit m - mean m q + centered l w
| .trial m q _ r, .inr w => bit (!m) - mean m q + centered r w

def rareMass : (T : Tree) → Path T → ℝ
| .stop, _ => 0
| .trial _ q l _, .inl w => q.1 + rareMass l w
| .trial _ q _ r, .inr w => q.1 + rareMass r w

def variance : (T : Tree) → Path T → ℝ
| .stop, _ => 0
| .trial m q l _, .inl w => mean m q*(1-mean m q) + variance l w
| .trial m q _ r, .inr w => mean m q*(1-mean m q) + variance r w

def surprises : (T : Tree) → Path T → ℕ
| .stop, _ => 0
| .trial _ _ l _, .inl w => surprises l w
| .trial _ _ _ r, .inr w => surprises r w + 1

/-- Constructs a node from the ordinary conditional probability of a one. -/
noncomputable def fromProbability (p : Icc (0:ℝ) 1) (ifFalse ifTrue : Tree) : Tree :=
  if h : p.1≤1/2 then .trial false ⟨p.1,p.2.1,h⟩ ifFalse ifTrue
  else .trial true ⟨1-p.1,sub_nonneg.mpr p.2.2,by linarith⟩ ifTrue ifFalse

noncomputable def bound (r : ℝ) (k : ℕ) : ℝ := r^k/(Nat.factorial k:ℝ)

def singleTrial (q : Icc (0:ℝ) (1/2)) : Tree := .trial false q .stop .stop

theorem main : (∀ (T : Tree) (r : ℝ) (k : ℕ), 0≤r →
    prob T (fun w => rareMass T w≤r ∧ r+k< |centered T w|) ≤ min 1 (bound r (k+1)) ∧
    prob T (fun w => variance T w≤r ∧ 2*r+k< |centered T w|) ≤ min 1 (bound (2*r) (k+1))) ∧
    ∀ N : ℕ, 3≤N → ∃ q : Icc (0:ℝ) (1/2), q.1=1/(N:ℝ) ∧
      prob (singleTrial q) (fun w => |centered (singleTrial q) w|≤1/(N:ℝ))=1-1/(N:ℝ) ∧
      prob (singleTrial q) (fun w => 1/(N:ℝ)< |centered (singleTrial q) w|)=1/(N:ℝ) := by
  sorry

end OMA.S_mo_482514
