import OMAStatements.S_opg_what_is_the_largest_graph_of_positive_curvature

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

/-- Ghidelli's Figure 18.1, or the Nicholson–Sneddon example. -/
def H1 : Prop := ∃ G : SimpleGraph (Fin 208), IsPCC G

/-- Gauss–Bonnet for the dart permutation of a spherical map. -/
def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (r : Equiv.Perm G.Dart),
    n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
    ∑ v, curvature r v = 2

/-- Shifted total curvature bound for positive spherical maps, including the
exclusion of equality at 210 from Ghidelli's Section 16. -/
def H3 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
    ∀ r : Equiv.Perm G.Dart,
      (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
      n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
      (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
      ∃ ordinary : Finset (Fin n), ordinary.Nonempty ∧
        (∀ v ∉ ordinary, curvature r v = 1 / 105) ∧
        0 ≤ ∑ v ∈ ordinary, (curvature r v - 2 / 209)

/-- Doubling the larger side of a heart-triangle chain (Lemma 17.4). -/
def H4 : Prop :=
  (∃ G : SimpleGraph (Fin 209), IsPCC G) →
    ∃ n ≥ 210, ∃ G : SimpleGraph (Fin n), IsPCC G

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_opg_what_is_the_largest_graph_of_positive_curvature.main := by
  intro witness gb discharge surgery
  have bound {n : ℕ} (G : SimpleGraph (Fin n)) (h : IsPCC G) : n < 210 := by
    obtain ⟨r, hv, he, hf, hk⟩ := h.2.2.2
    classical
    obtain ⟨s, hs, hspecial, hordinary⟩ := discharge G h r hv he hf hk
    have hgain : 0 < ∑ v ∈ s, (curvature r v - 1 / 105) := by
      have hsize : (0 : ℚ) < s.card := by exact_mod_cast hs.card_pos
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hordinary ⊢
      linarith
    have hrest : ∑ v ∈ sᶜ, (curvature r v - 1 / 105) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv'
      rw [hspecial v (Finset.mem_compl.mp hv'), sub_self]
    have hp : 0 < ∑ v, (curvature r v - 1 / 105) := by
      rw [← Finset.sum_add_sum_compl s, hrest, add_zero]
      exact hgain
    rw [Finset.sum_sub_distrib, gb G r he] at hp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
    exact_mod_cast (by linarith : (n : ℚ) < 210)
  refine ⟨witness, ?_⟩
  rintro n ⟨G, h⟩
  have hn := bound G h
  by_contra! hn'
  have : n = 209 := by omega
  subst n
  obtain ⟨m, hm, G', h'⟩ := surgery ⟨G, h⟩
  exact (Nat.not_lt_of_ge hm) (bound G' h')

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2
