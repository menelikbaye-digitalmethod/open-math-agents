import OMAReductions.R_Erdos64_erdos_64_R1

/-! Independent-set expansion bounds cuts on either sheet of the bipartite double cover. -/
namespace OMA.R_Erdos64_erdos_64_R1_H1_R4
open SimpleGraph
open scoped Classical

/-- Parity descent can select a cubic obstruction expanding on independent sets. -/
def H1 : Prop :=
  let dyadic {V : Type} (G : SimpleGraph V) : Prop :=
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) → ¬ dyadic G →
    ∃ (n : ℕ) (K : SimpleGraph (Fin n)) (_ : DecidableRel K.Adj),
      Nonempty (Fin n) ∧ (∀ v, K.degree v = 3) ∧ ¬ dyadic K ∧
      ∀ A T : Finset (Fin n), 2 ≤ A.card →
        (∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v) →
        (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ T) → A.card + 3 ≤ T.card

/-- For disjoint sets in the two sheets, independent pairs on both sides
force at least six boundary incidences. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    Nonempty (Fin n) → (∀ v, K.degree v = 3) →
    (∀ L R : Finset (Fin n), Disjoint L R →
      (∃ P ⊆ L, 2 ≤ P.card ∧ ∀ u ∈ P, ∀ v ∈ P, ¬ K.Adj u v) →
      (∃ P ⊆ R, 2 ≤ P.card ∧ ∀ u ∈ P, ∀ v ∈ P, ¬ K.Adj u v) →
      6 ≤ (∑ u ∈ L, ((K.neighborFinset u) \ R).card) +
          ∑ v ∈ R, ((K.neighborFinset v) \ L).card) →
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

lemma side_bound {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (expand : ∀ A T : Finset (Fin n), 2 ≤ A.card →
      (∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v) →
      (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ T) → A.card + 3 ≤ T.card)
    (L R P : Finset (Fin n)) (sep : Disjoint L R) (hp : P ⊆ L) (size : 2 ≤ P.card)
    (ip : ∀ u ∈ P, ∀ v ∈ P, ¬ K.Adj u v) :
    L.card + 3 ≤ R.card + ∑ u ∈ L, ((K.neighborFinset u) \ R).card := by
  classical
  let f := fun u => K.neighborFinset u \ R
  let A := L.filter (fun u => u ∈ P ∨ f u = ∅)
  have al : A ⊆ L := Finset.filter_subset _ _
  have pa : P ⊆ A := fun u hu => Finset.mem_filter.mpr ⟨hp hu, Or.inl hu⟩
  have zero {u v} (hu : f u = ∅) (hv : v ∈ L) (e : K.Adj u v) : False := by
    have h : v ∈ f u := Finset.mem_sdiff.mpr
      ⟨(K.mem_neighborFinset _ _).mpr e, Finset.disjoint_left.mp sep hv⟩
    simpa [hu] using h
  have ia : ∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v := by
    intro u hu v hv e
    rcases (Finset.mem_filter.mp hu).2 with up | uz
    · rcases (Finset.mem_filter.mp hv).2 with vp | vz
      · exact ip u up v vp e
      · exact zero vz (al hu) e.symm
    · exact zero uz (al hv) e
  have h := expand A (R ∪ A.biUnion f) (size.trans (Finset.card_le_card pa)) ia (by
    intro u hu v e
    by_cases vr : v ∈ R
    · exact Finset.mem_union_left _ vr
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.mem_sdiff.mpr ⟨(K.mem_neighborFinset _ _).mpr e, vr⟩⟩))
  have hA := h.trans (Finset.card_union_le _ _)
  have hU := Finset.card_biUnion_le (s := A) (t := f)
  have hD : (L \ A).card ≤ ∑ u ∈ L \ A, (f u).card := by
    calc
      (L \ A).card = ∑ _u ∈ L \ A, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun u hu => by
        have hn : f u ≠ ∅ := fun hz => (Finset.mem_sdiff.mp hu).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, Or.inr hz⟩)
        exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn))
  have hs := Finset.sum_sdiff al (f := fun u => (f u).card)
  have hc := Finset.card_sdiff_add_card_eq_card al
  change L.card + 3 ≤ R.card + ∑ u ∈ L, (f u).card
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1.H1 := by
  intro select residual V G instV instAdj ne cubic
  by_contra bad
  obtain ⟨n, K, instK, hn, hk, noCycle, expand⟩ := select V G ne cubic bad
  apply noCycle
  apply @residual n K instK hn hk
  rintro L R sep ⟨P, pl, ps, pi⟩ ⟨Q, qr, qs, qi⟩
  have a := side_bound K expand L R P sep pl ps pi
  have b := side_bound K expand R L Q sep.symm qr qs qi
  omega

end OMA.R_Erdos64_erdos_64_R1_H1_R4
