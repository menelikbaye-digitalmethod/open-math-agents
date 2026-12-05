import Mathlib

/-!
# Characterizing cluster automorphisms by one cluster

Source: https://arxiv.org/abs/1812.05034v1, Conjecture 1 and Section 2.
The coefficient group ring is generated over the integers by the frozen
variables and their inverses. A cluster in Conjecture 1 is the mutable
part of a seed. Section 2.5 requires an automorphism also to permute the
frozen variables and commute with mutations.
-/

open scoped BigOperators

noncomputable section

namespace OMA.S_arxiv_1812_05034

abbrev Index (n l : ℕ) := Fin n ⊕ Fin l
abbrev Ambient (n l : ℕ) := FractionRing (MvPolynomial (Index n l) ℚ)
abbrev ExMatrix (n l : ℕ) := Index n l → Fin n → ℤ

def coordinate {n l : ℕ} (j : Index n l) : Ambient n l :=
  algebraMap (MvPolynomial (Index n l) ℚ) (Ambient n l) (MvPolynomial.X j)

def positivePart (z : ℤ) : ℤ := max z 0

def ExchangeData {n l : ℕ} (B : ExMatrix n l) : Prop :=
  (∃ d : Fin n → ℤ, (∀ i, 0 < d i) ∧
    ∀ i j, d i * B (.inl i) j = -(d j * B (.inl j) i)) ∧
  ∀ i j, Relation.ReflTransGen (fun i j => B (.inl i) j ≠ 0) i j

structure Seed (n l : ℕ) where
  cluster : Fin n → Ambient n l
  matrix : ExMatrix n l

def initial (n l : ℕ) (B : ExMatrix n l) : Seed n l :=
  ⟨fun i => coordinate (.inl i), B⟩

def Seed.mutate {n l : ℕ} (s : Seed n l) (k : Fin n) : Seed n l :=
  let entries := Sum.elim s.cluster (fun j => coordinate (.inr j))
  let exchange (sign : ℤ) :=
    ∏ j : Index n l, entries j ^ (positivePart (sign * s.matrix j k)).toNat
  ⟨fun i => if i = k then (exchange 1 + exchange (-1)) / s.cluster k else s.cluster i,
    fun i j => if i = .inl k ∨ j = k then -s.matrix i j
      else s.matrix i j + positivePart (-s.matrix i k) * s.matrix (.inl k) j +
        s.matrix i k * positivePart (s.matrix (.inl k) j)⟩

def seed {n l : ℕ} (B : ExMatrix n l) : List (Fin n) → Seed n l
  | [] => initial n l B
  | k :: w => (seed B w).mutate k

def generators {n l : ℕ} (B : ExMatrix n l) : Set (Ambient n l) :=
  {a | (∃ j : Fin l, a = coordinate (.inr j) ∨ a = (coordinate (.inr j))⁻¹) ∨
    ∃ (w : List (Fin n)) (i : Fin n), a = (seed B w).cluster i}

def clusterRing {n l : ℕ} (B : ExMatrix n l) : Subring (Ambient n l) :=
  Subring.closure (generators B)

def MapsCluster {n l : ℕ} {B : ExMatrix n l} (f : clusterRing B →+* clusterRing B)
    (u v : List (Fin n)) (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, ∃ h : (seed B u).cluster i ∈ clusterRing B,
    (f ⟨(seed B u).cluster i, h⟩ : Ambient n l) = (seed B v).cluster (e i)

def ClusterAutomorphism {n l : ℕ} {B : ExMatrix n l}
    (f : clusterRing B →+* clusterRing B) : Prop :=
  Function.Bijective f ∧
  (∃ e : Equiv.Perm (Fin l), ∀ j, ∃ h : coordinate (.inr j) ∈ clusterRing B,
    (f ⟨coordinate (.inr j), h⟩ : Ambient n l) = coordinate (.inr (e j))) ∧
  ∃ (u v : List (Fin n)) (e : Equiv.Perm (Fin n)),
    MapsCluster f u v e ∧ ∀ k, MapsCluster f (k :: u) (e k :: v) e

theorem main : ∀ (n l : ℕ), 1 < n → ∀ B : ExMatrix n l, ExchangeData B →
    ∀ f : clusterRing B →+* clusterRing B,
      ClusterAutomorphism f ↔ ∃ u v e, MapsCluster f u v e := by sorry

end OMA.S_arxiv_1812_05034
