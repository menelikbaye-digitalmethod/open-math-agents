import OMAStatements.S_wp_brouwer_s_conjecture

/-!
Reduction R1 for Brouwer's conjecture (`wp-brouwer-s-conjecture`).

In `main`, we prove via positive semidefiniteness of `G.lapMatrix ℝ` and the trace identity
`trace (G.lapMatrix ℝ) = 2 * G.edgeFinset.card` that Brouwer's inequality holds unconditionally
whenever `t * (t + 1) ≥ 2 * G.edgeFinset.card` (which includes `t = |V|`, `t = |V| - 1`, all
`G` with `|V| ≤ 2`, and all sparse graphs).

This reduces the general conjecture to three strictly simpler subgoals:
* `H1`: `t = 1` with `|V| ≥ 3` and `m ≥ 2` (Anderson-Morley 1985 theorem: `λ₁ ≤ m + 1`);
* `H2`: `t = 2` with `|V| ≥ 4` and `m ≥ 4` (Haemers-Mohammadian-Tayfeh-Rezaie 2010 theorem);
* `H3`: dense higher-rank open core (`t ≥ 3`, `t + 2 ≤ |V|`, `t * (t + 1) < 2 * m`).
-/

namespace OMA.R_wp_brouwer_s_conjecture_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 3 ≤ Fintype.card V), 2 ≤ G.edgeFinset.card →
      (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ ≤
        (G.edgeFinset.card : ℝ) + 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 4 ≤ Fintype.card V), 4 ≤ G.edgeFinset.card →
      (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ +
        (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨1, by omega⟩ ≤
          (G.edgeFinset.card : ℝ) + 3

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (t : ℕ) (ht : t + 2 ≤ Fintype.card V), 3 ≤ t →
      t * (t + 1) < 2 * G.edgeFinset.card →
      ∑ i : Fin t, (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀
          (Fin.castLE (by omega) i) ≤
        (G.edgeFinset.card : ℝ) + (t : ℝ) * (t + 1) / 2

lemma brouwer_eigenvalues₀_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : Fin (Fintype.card V)) :
    0 ≤ (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j := by
  have hpos : (G.lapMatrix ℝ).PosSemidef := SimpleGraph.posSemidef_lapMatrix ℝ G
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hnonneg := hpos.eigenvalues_nonneg (e j)
  simpa [Matrix.IsHermitian.eigenvalues, e] using hnonneg

lemma brouwer_sum_eigenvalues₀_eq_twice_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ j : Fin (Fintype.card V), (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j =
      2 * (G.edgeFinset.card : ℝ) := by
  have htr_eig : (G.lapMatrix ℝ).trace =
      ∑ v : V, (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues v := by
    simpa using (G.isHermitian_lapMatrix (R := ℝ)).trace_eq_sum_eigenvalues
  have htr_deg : (G.lapMatrix ℝ).trace = 2 * (G.edgeFinset.card : ℝ) := by
    have hdiag : ∀ v : V, (G.lapMatrix ℝ) v v = (G.degree v : ℝ) := by
      intro v
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
    calc
      (G.lapMatrix ℝ).trace = ∑ v : V, (G.lapMatrix ℝ) v v := rfl
      _ = ∑ v : V, (G.degree v : ℝ) := Finset.sum_congr rfl fun v _ => hdiag v
      _ = ((∑ v : V, G.degree v : ℕ) : ℝ) := by push_cast; rfl
      _ = ((2 * G.edgeFinset.card : ℕ) : ℝ) := by rw [G.sum_degrees_eq_twice_card_edges]
      _ = 2 * (G.edgeFinset.card : ℝ) := by push_cast; ring
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hsum_eq :
      ∑ v : V, (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues v =
        ∑ j : Fin (Fintype.card V), (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j := by
    refine Fintype.sum_equiv e.symm _ _ ?_
    intro v
    rfl
  linarith

lemma brouwer_sparse {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : t ≤ Fintype.card V)
    (hsparse : 2 * G.edgeFinset.card ≤ t * (t + 1)) :
    ∑ i : Fin t, (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ (Fin.castLE ht i) ≤
      (G.edgeFinset.card : ℝ) + (t : ℝ) * (t + 1) / 2 := by
  have hinj : Function.Injective (Fin.castLE ht) := fun a b hab => by
    ext
    simpa using congrArg Fin.val hab
  have hsub :
      ∑ i : Fin t, (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ (Fin.castLE ht i) ≤
        ∑ j : Fin (Fintype.card V), (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j := by
    calc
      ∑ i : Fin t, (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ (Fin.castLE ht i)
          = ∑ j ∈ (Finset.univ : Finset (Fin t)).image (Fin.castLE ht),
              (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j := by
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact hinj hab
      _ ≤ ∑ j : Fin (Fintype.card V), (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j := by
            refine Finset.sum_le_univ_sum_of_nonneg ?_
            intro j
            exact brouwer_eigenvalues₀_nonneg G j
  have hsum_all := brouwer_sum_eigenvalues₀_eq_twice_edges G
  have hreal : (2 * G.edgeFinset.card : ℝ) ≤ (t : ℝ) * ((t : ℝ) + 1) := by
    exact_mod_cast hsparse
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_brouwer_s_conjecture.main := by
  intro h1 h2 h3 V _ _ G _ t ht ht1
  by_cases hsparse : 2 * G.edgeFinset.card ≤ t * (t + 1)
  · exact brouwer_sparse G ht hsparse
  · have hdense : t * (t + 1) < 2 * G.edgeFinset.card := Nat.lt_of_not_ge hsparse
    have hedge_ub : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
      have h1_le : G.edgeFinset.card ≤ (Fintype.card V).choose 2 :=
        G.card_edgeFinset_le_card_choose_two
      have hch : (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) / 2 :=
        Nat.choose_two_right (Fintype.card V)
      have hmul : 2 * ((Fintype.card V).choose 2) ≤ Fintype.card V * (Fintype.card V - 1) := by
        rw [hch]
        exact Nat.mul_div_le (Fintype.card V * (Fintype.card V - 1)) 2
      omega
    have ht2 : t + 2 ≤ Fintype.card V := by
      by_contra hlt
      have hVle : Fintype.card V ≤ t + 1 := by omega
      have hprod : Fintype.card V * (Fintype.card V - 1) ≤ (t + 1) * t :=
        Nat.mul_le_mul hVle (by omega)
      nlinarith
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      have hV3 : 3 ≤ Fintype.card V := by omega
      have hm2 : 2 ≤ G.edgeFinset.card := by omega
      have hb := h1 V G hV3 hm2
      have h0 : Fin.castLE ht 0 = ⟨0, by omega⟩ := Fin.ext rfl
      rw [Fin.sum_univ_one, h0]
      linarith
    · by_cases ht_eq2 : t = 2
      · subst ht_eq2
        have hV4 : 4 ≤ Fintype.card V := by omega
        have hm4 : 4 ≤ G.edgeFinset.card := by omega
        have hb := h2 V G hV4 hm4
        have h0 : Fin.castLE ht 0 = ⟨0, by omega⟩ := Fin.ext rfl
        have h1' : Fin.castLE ht 1 = ⟨1, by omega⟩ := Fin.ext rfl
        rw [Fin.sum_univ_two, h0, h1']
        linarith
      · have ht3 : 3 ≤ t := by omega
        exact h3 V G t ht2 ht3 hdense

end OMA.R_wp_brouwer_s_conjecture_R1
