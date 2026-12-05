import Mathlib

/-!
# Vertex-deletion graph reconstruction as a decoding problem

Source: https://mathoverflow.net/questions/416568
Credit: @romechenko

The channel deletes one row and its matching column of an adjacency
matrix, then relabels the remaining vertices. A full transmission
uses each possible deletion once, in an arbitrary order. A decoder
that recovers every graph up to isomorphism exists exactly when
the deck determines the graph. The second conjunct states Bollobás's
almost-everywhere result for any three distinct deletion requests,
with the fraction taken over uniformly labeled graphs.
-/

namespace OMA.S_mo_416568

open Filter
open scoped Topology

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Word (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)

def card {n : ℕ} (G : Graph (n + 1)) (v : Fin (n + 1)) : Graph n :=
  G.comap v.succAbove

noncomputable def code {n : ℕ} (G : Graph n) : Word n := by
  classical
  exact G.adjMatrix (ZMod 2)

def Receives {n : ℕ} (G : Graph (n + 1)) (v : Fin (n + 1)) (W : Word n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j, W i j = code (card G v) (e i) (e j)

def FullTransmission {n : ℕ} (G : Graph (n + 1))
    (W : Fin (n + 1) → Word n) : Prop :=
  ∃ order : Equiv.Perm (Fin (n + 1)), ∀ i, Receives G (order i) (W i)

def DeckDetermines (n : ℕ) : Prop :=
  ∀ G H : Graph (n + 1),
    (∃ e : Equiv.Perm (Fin (n + 1)), ∀ v, Nonempty (card G v ≃g card H (e v))) →
    Nonempty (G ≃g H)

def AnyThreeDetermine {n : ℕ} (G : Graph (n + 1)) : Prop :=
  ∀ (H : Graph (n + 1)) (u v : Fin 3 ↪ Fin (n + 1)),
    (∀ i, Nonempty (card G (u i) ≃g card H (v i))) → Nonempty (G ≃g H)

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (DeckDetermines n ↔
        ∃ decode : (Fin (n + 1) → Word n) → Graph (n + 1),
          ∀ G W, FullTransmission G W → Nonempty (decode W ≃g G))) ∧
    Tendsto (fun n : ℕ =>
      (Nat.card {G : Graph (n + 1) // AnyThreeDetermine G} : ℝ) /
        (Nat.card (Graph (n + 1)) : ℝ)) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_416568
