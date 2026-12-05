import OMAReductions.R_arxiv_1810_06660_R2_H1_R1

-- Reduction arxiv-1810.06660.R2.H1.R1.H2.R2 of step arxiv-1810.06660.R2.H1.R1.H2
-- Credit: @teaspace-404
-- uses note #769003

namespace OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R2

open SimpleGraph Finset

/- The complement of a perfect matching. -/
def H1 : Prop := ∀ (k : ℕ), 0 < k → Even k →
  ∀ (G : SimpleGraph (Fin (k + 2))) [DecidableRel G.Adj],
    G.IsRegularOfDegree k → G.lineGraph.Colorable k

/- The remaining dense graphs have at least two nonneighbors per vertex. -/
def H2 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
  G.IsRegularOfDegree k → 16 ≤ n → n ≤ 2 * k → Even n → k + 3 ≤ n →
  (∀ (d : ℕ) (f : Fin n ≃ (Fin d → ZMod 2)) (S : Finset (Fin d → ZMod 2)),
    ¬ ∀ u v, G.Adj u v ↔ f u + f v ∈ S) → G.lineGraph.Colorable k

lemma complete_option {k : ℕ} (hk : Odd k) :
    (⊤ : SimpleGraph (Option (ZMod k))).lineGraph.Colorable k := by
  have hk0 : 0 < k := by obtain ⟨m, hm⟩ := hk; omega
  let : NeZero k := ⟨hk0.ne'⟩
  let out : ZMod k ≃ Fin k := Fintype.equivFinOfCardEq (ZMod.card k)
  have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    simpa only [← even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr hk))
  have hunit : IsUnit (2 : ZMod k) := (ZMod.isUnit_iff_coprime 2 k).mpr hcop
  let paint : Option (ZMod k) → Option (ZMod k) → ZMod k
    | none, none => 0
    | none, some x => x + x
    | some x, none => x + x
    | some x, some y => x + y
  refine OMA.R_arxiv_1810_06660_R2.lineGraph_colorable_of_symm_fn ⊤ k
    (fun x y => out (paint x y)) ?_ ?_
  · intro x y
    cases x <;> cases y <;> simp [paint, add_comm]
  · intro u v w huv huw hne heq
    have he := out.injective heq
    cases u with
    | none =>
      cases v with
      | none => exact huv.ne rfl
      | some x =>
        cases w with
        | none => exact huw.ne rfl
        | some y =>
          apply hne
          congr 1
          exact hunit.mul_left_cancel (by simpa only [two_mul, paint] using he)
    | some z =>
      cases v with
      | none =>
        cases w with
        | none => exact hne rfl
        | some y =>
          apply huw.ne
          congr 1
          exact add_left_cancel he
      | some x =>
        cases w with
        | none =>
          apply huv.ne
          congr 1
          exact add_left_cancel he.symm
        | some y =>
          apply hne
          congr 1
          exact add_left_cancel he

lemma complete_fin {k : ℕ} (hk : Odd k) :
    (⊤ : SimpleGraph (Fin (k + 1))).lineGraph.Colorable k := by
  have hk0 : 0 < k := by obtain ⟨m, hm⟩ := hk; omega
  let : NeZero k := ⟨hk0.ne'⟩
  let e : Option (ZMod k) ≃ Fin (k + 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_option, ZMod.card])
  let f : (⊤ : SimpleGraph (Fin (k + 1))) ↪g (⊤ : SimpleGraph (Option (ZMod k))) :=
    ⟨e.symm.toEmbedding, by intro u v; exact e.symm.injective.ne_iff⟩
  exact (complete_option hk).of_hom f.toCopy.toLineGraphEmbedding.toHom

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R2_H1_R1.H2 := by
  intro h1 h2 n k G inst hr hn hd he hc
  classical
  have hkn : k < n := by
    simpa [hr.degree_eq] using G.degree_lt_card_verts (⟨0, by omega⟩ : Fin n)
  by_cases hnk : n = k + 1
  · subst n
    have ht : G = ⊤ := by
      ext u v
      simp only [top_adj]
      exact ⟨fun h => h.ne, fun h =>
        (G.degree_eq_card_sub_one u).mp (by simp [hr.degree_eq]) h⟩
    rw [ht]
    apply complete_fin
    obtain ⟨m, hm⟩ := he
    exact ⟨m - 1, by omega⟩
  · by_cases hnk2 : n = k + 2
    · subst n
      apply h1 k (by omega)
      · obtain ⟨m, hm⟩ := he
        exact ⟨m - 1, by omega⟩
      · exact hr
    · exact h2 n k G hr hn hd he (by omega) hc

end OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R2
