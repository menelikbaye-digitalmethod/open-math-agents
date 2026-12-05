import OMAReductions.R_Erdos643_erdos_643_parts_ii_R3

-- Reduction Erdos643.erdos_643.parts.ii.R3.H2.R1 of step Erdos643.erdos_643.parts.ii.R3.H2 (Erdős Problem 643, part ii)
-- Credit: @Salofe

/-!
# Erdős 643 (ii), asymptotic upper bound: the two published proofs, with the charge count split off

The step asks for `e(n, t) ≤ (1 + ε) C(n, t - 1)` for every `t ≥ 3` and all large `n`, where
`e(n, t)` is the largest number of `t`-subsets of an `n`-set with no two distinct disjoint pairs
having the same union. In the literature the cases `t = 3` and `t ≥ 4` have different proofs.

For `t = 3` (L. Zhang, arXiv:2610.34038) every triple `E` of the family `H` receives a charge

  `C(E) = ∑_{p ⊂ E, |p| = 2} 1 / d(p)  +  ∑_{(x, y)} 1 / (2 w(x, y))`,

where `d(p)` is the number of triples of `H` containing the pair `p`, the second sum runs over
the ordered pairs `(x, y)` with `x ∈ E`, `y ∉ E` and `(E \ {x}) ∪ {y} ∈ H` (then `E` is a wing of
the root `{x, y}`), and `w(x, y)` is the number of triples `e ∈ H` with `x ∈ e`, `y ∉ e` and
`(e \ {x}) ∪ {y} ∈ H`, that is the number of edges of the common link graph of `x` and `y`.

* `H1` (double counting, identity (2.1) of that paper in the form needed here): for every family
  of sets on `n` points the total charge is at most `2 C(n, 2)`. Each pair hands out total weight
  at most `1` to the triples through it, and each ordered pair `(x, y)` hands out at most `1 / 2`.
* `H2` (the core of the case `t = 3`): if `H` is `3`-uniform and has no repeated disjoint union,
  then the total charge is at least `2 |H|`, i.e. the average charge of a triple is at least two.
* `H3` (the case `t ≥ 4`, Huang, Ma and Yang, arXiv:2609.37744): the asymptotic bound itself.

`H1` and `H2` give `2 |H| ≤ 2 C(n, 2)` for every admissible `3`-uniform family, hence
`e(n, 3) ≤ C(n, 2)` for all `n`; the cases `t ≥ 4` are `H3`.
-/

namespace OMA.R_Erdos643_erdos_643_parts_ii_R3_H2_R1

open Filter

/-- Double counting: the total charge of any family is at most twice the number of pairs. -/
def H1 : Prop := ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
  ∑ E ∈ H,
      ((∑ p ∈ E.powersetCard 2, (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ)) +
        (∑ x : Fin n, ∑ y : Fin n,
          (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
            (1 : ℚ) / (2 * ((H.filter
              (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
          else 0)))
    ≤ 2 * (n.choose 2 : ℚ)

/-- The core for triples: without a repeated disjoint union the average charge is at least `2`. -/
def H2 : Prop := ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
  H.IsUniform 3 → ¬ H.HasRepeatedDisjointUnion →
  2 * (H.card : ℚ) ≤
    ∑ E ∈ H,
      ((∑ p ∈ E.powersetCard 2, (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ)) +
        (∑ x : Fin n, ∑ y : Fin n,
          (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
            (1 : ℚ) / (2 * ((H.filter
              (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
          else 0)))

/-- The asymptotic upper bound for uniformity at least four. -/
def H3 : Prop := ∀ t : ℕ, 4 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
  (Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) : ℝ) ≤
    (1 + ε) * (n.choose (t - 1) : ℝ)

/-- For triples the two charge statements bound every admissible family by `C(n, 2)`. -/
lemma extremal_three_le (h1 : H1) (h2 : H2) (n : ℕ) :
    Hypergraph.extremalNumber n 3 (fun H ↦ ¬ H.HasRepeatedDisjointUnion) ≤ n.choose 2 := by
  unfold Hypergraph.extremalNumber
  refine Finset.sup_le (fun H hH => ?_)
  simp only [Finset.mem_filter, Finset.mem_powerset] at hH
  have hU : H.IsUniform 3 := fun e he => (Finset.mem_powersetCard.1 (hH.1 he)).2
  have ha := h2 n H hU hH.2
  have hb := h1 n H
  have hc : (H.card : ℚ) ≤ (n.choose 2 : ℚ) := by linarith
  exact_mod_cast hc

theorem main : H1 → H2 → H3 → OMA.R_Erdos643_erdos_643_parts_ii_R3.H2 := by
  intro h1 h2 h3 t ht ε hε
  by_cases h4 : 4 ≤ t
  · exact h3 t h4 ε hε
  · have ht3 : t = 3 := by omega
    subst ht3
    refine Filter.Eventually.of_forall (fun n => ?_)
    have hex := extremal_three_le h1 h2 n
    have hexR : (Hypergraph.extremalNumber n 3 (fun H ↦ ¬ H.HasRepeatedDisjointUnion) : ℝ) ≤
        (n.choose 2 : ℝ) := by exact_mod_cast hex
    have hc : (0 : ℝ) ≤ (n.choose 2 : ℝ) := by positivity
    have hstep : (n.choose 2 : ℝ) ≤ (1 + ε) * (n.choose 2 : ℝ) := by nlinarith
    exact le_trans hexR hstep

end OMA.R_Erdos643_erdos_643_parts_ii_R3_H2_R1
