import Mathlib

/-!
# Are there many self-complementary perfect graphs?

Source: https://mathoverflow.net/questions/452045
Problem and answer (#452049) on MathOverflow (CC BY-SA 4.0).

A finite simple graph `G` is self-complementary if `G ≃g Gᶜ`. A graph `G` is Berge if it
contains no induced odd cycle `C_{2k+1}` (`k ≥ 2`) and no induced complement `C_{2k+1}ᶜ`
(`k ≥ 2`), and perfect if every induced subgraph `G[S]` satisfies `χ(G[S]) = ω(G[S])`
(equivalently, admits a clique `K ⊆ S` and a proper coloring of `G[S]` using `|K|` colors).

We formalize four results answering the question completely:
1. For any self-complementary graph `G`, `G` is Berge iff `G` has no induced odd cycle
   `C_{2k+1}` (`k ≥ 2`).
2. For every `n : ℕ`, there are at least `2^(n^2)` distinct labeled self-complementary
   graphs on `4n` vertices that are both Berge and perfect (generalizing the split-graph
   family of MO #452049).
3. For every `n ≥ 2`, there is a self-complementary graph on `4n + 1` vertices that is
   neither Berge nor perfect (the odd-cycle construction of MO #452049).
4. Almost all self-complementary graphs are not perfect (and not Berge): among the
   `2^(2n^2)` labeled self-complementary graphs on `Fin n × ZMod 4` admitting the standard
   4-cycle anti-automorphism `(b, r) ↦ (b, r + 1)`, the fraction that are Berge (and the
   fraction that are perfect) is at most `(1023 / 1024) ^ (n / 5)` and tends to `0` as
   `n → ∞`.
-/

namespace OMA.S_mo_452045

open scoped Classical

/-- A simple graph is self-complementary if it is isomorphic to its complement. -/
def IsSelfComplementary {V : Type} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g Gᶜ)

/-- The odd cycle graph `C_{2k+1}` on `Fin (2 * k + 1)`. -/
def oddCycleGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 1)) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % (2 * k + 1) = j.val ∨ (j.val + 1) % (2 * k + 1) = i.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `G` contains `H` as an induced subgraph. -/
def HasInducedCopy {U V : Type} (H : SimpleGraph U) (G : SimpleGraph V) : Prop :=
  ∃ f : U → V, Function.Injective f ∧ ∀ u v : U, G.Adj (f u) (f v) ↔ H.Adj u v

/-- A simple graph is Berge if it contains no induced odd cycle `C_{2k+1}` (`k ≥ 2`)
and no induced complement `C_{2k+1}ᶜ` (`k ≥ 2`). -/
def IsBerge {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ¬ HasInducedCopy (oddCycleGraph k) G ∧ ¬ HasInducedCopy (oddCycleGraph k)ᶜ G

/-- A simple graph is perfect if every finite induced subgraph `G[S]` has a clique `K ⊆ S`
and a proper coloring of `G[S]` with `|K|` colors (equivalently `χ(G[S]) = ω(G[S])`). -/
def IsPerfect {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, ∃ (K : Finset V) (col : {v : V // v ∈ S} → Fin K.card),
    K ⊆ S ∧
    (∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) ∧
    (∀ u v : {x : V // x ∈ S}, G.Adj u.1 v.1 → col u ≠ col v)

/-- The canonical 4-cycle permutation `(b, r) ↦ (b, r + 1)` on `Fin n × ZMod 4`. -/
def rot4 {n : ℕ} (v : Fin n × ZMod 4) : Fin n × ZMod 4 :=
  (v.1, v.2 + 1)

/-- A simple graph on `Fin n × ZMod 4` for which `rot4` is an anti-automorphism (`G ≃g Gᶜ`). -/
def IsPhiSelfComp (n : ℕ) (G : SimpleGraph (Fin n × ZMod 4)) : Prop :=
  ∀ u v : Fin n × ZMod 4, u ≠ v → (G.Adj (rot4 u) (rot4 v) ↔ ¬ G.Adj u v)

/-- The finite set of all simple graphs on `Fin n × ZMod 4` with anti-automorphism `rot4`. -/
noncomputable def phiSelfCompGraphs (n : ℕ) : Finset (SimpleGraph (Fin n × ZMod 4)) :=
  Finset.univ.filter (IsPhiSelfComp n)

theorem main :
    (∀ (V : Type) (G : SimpleGraph V),
      IsSelfComplementary G →
        (IsBerge G ↔ ∀ k : ℕ, 2 ≤ k → ¬ HasInducedCopy (oddCycleGraph k) G)) ∧
    (∀ n : ℕ, ∃ S : Finset (SimpleGraph (Fin (4 * n))),
      S.card = 2 ^ (n ^ 2) ∧ ∀ G ∈ S, IsSelfComplementary G ∧ IsBerge G ∧ IsPerfect G) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ G : SimpleGraph (Fin (4 * n + 1)),
      IsSelfComplementary G ∧ ¬ IsBerge G ∧ ¬ IsPerfect G) ∧
    ((∀ n : ℕ, ∀ G ∈ phiSelfCompGraphs n, IsSelfComplementary G) ∧
     (∀ n : ℕ, (phiSelfCompGraphs n).card = 2 ^ (2 * n ^ 2)) ∧
     (∀ n : ℕ, (((phiSelfCompGraphs n).filter IsBerge).card : ℝ) ≤
       (1023 / 1024 : ℝ) ^ (n / 5) * ((phiSelfCompGraphs n).card : ℝ)) ∧
     (∀ n : ℕ, (((phiSelfCompGraphs n).filter IsPerfect).card : ℝ) ≤
       (1023 / 1024 : ℝ) ^ (n / 5) * ((phiSelfCompGraphs n).card : ℝ)) ∧
     Filter.Tendsto
       (fun n : ℕ =>
         (((phiSelfCompGraphs n).filter IsBerge).card : ℝ) / ((phiSelfCompGraphs n).card : ℝ))
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto
       (fun n : ℕ =>
         (((phiSelfCompGraphs n).filter IsPerfect).card : ℝ) / ((phiSelfCompGraphs n).card : ℝ))
       Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mo_452045
