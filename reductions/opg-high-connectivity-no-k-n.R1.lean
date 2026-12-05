import OMAStatements.S_opg_high_connectivity_no_k_n

-- Reduction opg-high-connectivity-no-k-n.R1 of Highly connected graphs with no K_n minor
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Highly connected graphs with no `K_n` minor: `n ≤ 2` proved here, then `n ≤ 5`, `n = 6`, the rest

The cases `n ≤ 2` are proved in this file, with `N = 0`: an `n`-connected graph then has `K_n`
as a minor, so the hypothesis "no `K_n` minor" never holds.

* `n = 0`: the empty family of branch sets.
* `n = 1`: a `1`-connected graph has a vertex.
* `n = 2`: a `2`-connected graph is connected on at least three vertices, so it has an edge.

What is left is split by `n`.

* `H1`: `3 ≤ n ≤ 5`. Classical: a `3`-connected graph has a `K_4` minor (Dirac 1952), and a
  `4`-connected graph with no `K_5` minor is planar (Wagner 1937).
* `H2`: `n = 6`. Published: Kawarabayashi, Norine, Thomas and Wollan 2018, "`K_6` minors in
  large 6-connected graphs".
* `H3`: `n ≥ 7`, the open part of the conjecture.
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R1

open OMA.S_opg_high_connectivity_no_k_n

/-- The conjecture for `3 ≤ n ≤ 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 5 →
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), N ≤ Fintype.card V →
      IsKVertexConnected G n → ¬ IsMinor (⊤ : SimpleGraph (Fin n)) G →
        ∃ X : Finset V, X.card = n - 5 ∧ IsPlanar (G.induce ((X : Set V)ᶜ))

/-- The conjecture for `n = 6`: large `6`-connected graphs with no `K_6` minor are apex. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), N ≤ Fintype.card V →
    IsKVertexConnected G 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
      ∃ X : Finset V, X.card = 1 ∧ IsPlanar (G.induce ((X : Set V)ᶜ))

/-- The conjecture for `n ≥ 7`. -/
def H3 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), N ≤ Fintype.card V →
      IsKVertexConnected G n → ¬ IsMinor (⊤ : SimpleGraph (Fin n)) G →
        ∃ X : Finset V, X.card = n - 5 ∧ IsPlanar (G.induce ((X : Set V)ᶜ))

/-- The graph induced on one vertex is connected. -/
lemma induce_singleton_connected {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨⟨v, rfl⟩⟩⟩
  have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
    (Set.mem_singleton_iff.mp b.2).symm)
  rw [hab]

/-- Pairwise adjacent vertices `f 0, …, f (n - 1)` give a `K_n` minor. -/
lemma minor_of_clique {V : Type} (G : SimpleGraph V) {n : ℕ} (f : Fin n → V)
    (hadj : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : IsMinor (⊤ : SimpleGraph (Fin n)) G := by
  refine ⟨fun i => {f i}, fun i => ⟨f i, rfl⟩, fun i j hij => ?_,
    fun i => induce_singleton_connected G (f i), fun i j hij => ?_⟩
  · exact Set.disjoint_singleton.mpr (hadj i j hij).ne
  · exact ⟨f i, rfl, f j, rfl, hadj i j ((SimpleGraph.top_adj i j).mp hij)⟩

/-- A walk between two different vertices starts with an edge. -/
lemma exists_adj_of_walk {V : Type} {G : SimpleGraph V} :
    ∀ {x y : V}, G.Walk x y → x ≠ y → ∃ z, G.Adj x z
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons hadj _, _ => ⟨_, hadj⟩

/-- For `n ≤ 2` an `n`-connected graph has `K_n` as a minor. -/
lemma minor_of_small {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) (hn : n < 3)
    (hk : IsKVertexConnected G n) : IsMinor (⊤ : SimpleGraph (Fin n)) G := by
  have h012 : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h012 with rfl | rfl | rfl
  · exact minor_of_clique G (fun i => i.elim0) (fun i => i.elim0)
  · have hpos : 0 < Fintype.card V := by have := hk.1; omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    exact minor_of_clique G (fun _ => v) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  · haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by have := hk.1; omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have hconn := hk.2 ∅ (by simp)
    have ha : a ∈ (((∅ : Finset V) : Set V))ᶜ := by simp
    have hb : b ∈ (((∅ : Finset V) : Set V))ᶜ := by simp
    obtain ⟨p⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨z, hz⟩ := exists_adj_of_walk p (fun h => hab (congrArg Subtype.val h))
    have haz : G.Adj a z.1 := hz
    refine minor_of_clique G ![a, z.1] (fun i j hij => ?_)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact haz
    · exact haz.symm
    · exact absurd rfl hij

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_high_connectivity_no_k_n.main := by
  intro h1 h2 h3 n
  rcases Nat.lt_or_ge n 3 with hn | hn
  · exact ⟨0, fun V _ G _ hk hm => absurd (minor_of_small G n hn hk) hm⟩
  · rcases Nat.lt_or_ge n 6 with h6 | h6
    · exact h1 n hn (by omega)
    · rcases Nat.lt_or_ge n 7 with h7 | h7
      · have hn6 : n = 6 := by omega
        subst hn6
        obtain ⟨N, hN⟩ := h2
        refine ⟨N, fun V _ G hc hk hm => ?_⟩
        obtain ⟨X, hX, hp⟩ := hN V G hc hk hm
        exact ⟨X, hX, hp⟩
      · exact h3 n h7

end OMA.R_opg_high_connectivity_no_k_n_R1
