import Mathlib

/-!
# Which of G^ℓ_n(1), G^ℓ_n(i₀) has more t-stars

Source: https://arxiv.org/abs/2504.01364 (v1)
Authors: Zhanar Berikkyzy, Kirsten Hogenson, Rachel Kirsch, Jessica McDonald.
Paper: Maximizing the number of stars in graphs with forbidden properties.

Conjecture 10: "In Corollary 8, if t < (n+ℓ+1)/2, then s_t(G^ℓ_n(i₀)) < s_t(G^ℓ_n(1)) for
sufficiently large n." The text before it reads: "We conjecture that the bound of
t ≥ (n+ℓ+1)/2 in Theorem 9 is tight in the sense that, for sufficiently large n, it is exactly
the threshold for which one of the two quantities is larger."

Definitions from the paper (Section 1). For integers n, i, ℓ with -1 ≤ ℓ ≤ n - 3 and
1 ≤ i ≤ (n-1-ℓ)/2, G^ℓ_n(i) is K_{i+ℓ} + (I_i ∪ K_{n-2i-ℓ}): a clique on i+ℓ vertices, completely
joined to the disjoint union of an independent set on i vertices and a clique on n-2i-ℓ
vertices (for i + ℓ = 0 this is I_1 ∪ K_{n-1}, which the same description gives).
i₀ = ⌊(n-1-ℓ)/2⌋. s_t(G) is the number of t-stars: the sum over vertices v of C(d(v), t) for
t ≥ 2, and e(G) for t = 1. In Corollary 8, t ∈ {1, …, n-1} and ℓ ∈ {0, -1, 1, k} with
1 ≤ k ≤ n - 3 (k-edge Hamiltonicity or k-Hamiltonicity), i.e. any integer -1 ≤ ℓ ≤ n - 3.

Formalization notes.
* `Gr a i c` is the graph on `Fin a ⊕ Fin i ⊕ Fin c`: the first block is the clique K_a
  joined to everything, the second the independent set I_i, the third the clique K_c.
  `G n ℓ i` is `Gr (i+ℓ) i (n-2i-ℓ)` (as natural numbers, nonnegative in the paper's range).
* The degree of v is the number of vertices adjacent to v.
* ℓ is fixed (it encodes the property) and "for sufficiently large n" is: there is N such
  that for all n ≥ N with ℓ ≤ n - 3 and every t with 1 ≤ t ≤ n - 1 and t < (n+ℓ+1)/2
  (written 2t < n+ℓ+1), the strict inequality holds.
-/

namespace OMA.S_arxiv_2504_01364

/-- Block of a vertex: 0 for K_a, 1 for I_i, 2 for K_c. -/
def part {a i c : ℕ} : Fin a ⊕ Fin i ⊕ Fin c → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- K_a + (I_i ∪ K_c). -/
def Gr (a i c : ℕ) : SimpleGraph (Fin a ⊕ Fin i ⊕ Fin c) where
  Adj u v := u ≠ v ∧ (part u = 0 ∨ part v = 0 ∨ (part u = 2 ∧ part v = 2))
  symm := ⟨fun u v h => ⟨h.1.symm, by rcases h.2 with h | h | h <;> simp_all⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance (a i c : ℕ) : DecidableRel (Gr a i c).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (part u = 0 ∨ part v = 0 ∨ (part u = 2 ∧ part v = 2))))

/-- G^ℓ_n(i) = K_{i+ℓ} + (I_i ∪ K_{n-2i-ℓ}). -/
abbrev G (n : ℕ) (ℓ : ℤ) (i : ℕ) :=
  Gr ((i : ℤ) + ℓ).toNat i ((n : ℤ) - 2 * i - ℓ).toNat

/-- i₀ = ⌊(n-1-ℓ)/2⌋. -/
def i0 (n : ℕ) (ℓ : ℤ) : ℕ := (((n : ℤ) - 1 - ℓ) / 2).toNat

/-- Number of t-stars: e(G) for t = 1, and the sum of C(d(v), t) over vertices otherwise. -/
def st {V : Type} [Fintype V] [DecidableEq V] (t : ℕ) (H : SimpleGraph V)
    [DecidableRel H.Adj] : ℕ :=
  if t = 1 then H.edgeFinset.card
  else ∑ v : V, ((Finset.univ.filter (H.Adj v)).card).choose t

theorem main : ∀ ℓ : ℤ, -1 ≤ ℓ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ℓ ≤ (n : ℤ) - 3 →
    ∀ t : ℕ, 1 ≤ t → t ≤ n - 1 → (2 * t : ℤ) < n + ℓ + 1 →
      st t (G n ℓ (i0 n ℓ)) < st t (G n ℓ 1) := by
  sorry

end OMA.S_arxiv_2504_01364
