import Mathlib

namespace OMA.S_mo_475156

open Finset

/-- A finite bounded graded poset, presented as its rank layers. -/
structure Ranked (d : ℕ) where
  V : Fin (d + 2) → Type
  fin : ∀ i, Fintype (V i)
  rel : {i j : Fin (d + 2)} → V i → V j → Prop
  mono : ∀ {i j} {x : V i} {y : V j}, rel x y → i ≤ j
  same : ∀ {i} (x y : V i), rel x y ↔ x = y
  trans : ∀ {i j k} {x : V i} {y : V j} {z : V k}, rel x y → rel y z → rel x z
  bot : V 0
  top : V (Fin.last (d + 1))
  bot_le : ∀ {i} (x : V i), rel bot x
  le_top : ∀ {i} (x : V i), rel x top
  interpolate : ∀ {i j} (k) {x : V i} {y : V j}, rel x y → i ≤ k → k ≤ j →
    ∃ z : V k, rel x z ∧ rel z y

instance {d : ℕ} (P : Ranked d) (i : Fin (d + 2)) : Fintype (P.V i) := P.fin i

noncomputable def intervalSize {d} (P : Ranked d) {i j} (x : P.V i) (y : P.V j) (k : Fin (d + 2)) : ℕ :=
  Nat.card {z : P.V k // P.rel x z ∧ P.rel z y}

def Eulerian {d} (P : Ranked d) : Prop :=
  ∀ {i j} (x : P.V i) (y : P.V j), i < j → P.rel x y →
    ∑ k : Fin (d + 2), (-1 : ℤ) ^ k.val * intervalSize P x y k = 0

/-- Number of strict chains of the specified length in the proper part below the endpoint. -/
noncomputable def chains {d} (P : Ranked d) (n : ℕ) {j} (y : P.V j) : ℕ := by
  classical
  exact match n with
  | 0 => 1
  | n + 1 => ∑ i : Fin (d + 2), if 0 < i ∧ i < j then
      ∑ x : {x : P.V i // P.rel x y}, chains P n x.val else 0

/-- Coefficient of t^k in the h-polynomial of the proper order complex. -/
noncomputable def hEntry {d} (P : Ranked d) (k : ℕ) : ℤ :=
  ∑ m ∈ range (k + 1), (chains P m P.top : ℤ) * (-1 : ℤ) ^ (k - m) *
    (Nat.choose (d - m) (k - m) : ℤ)

theorem main : ∃ (d : ℕ) (P : Ranked d) (k : Fin (d + 1)),
    Eulerian P ∧ hEntry P k.val < 0 := by
  sorry

end OMA.S_mo_475156
