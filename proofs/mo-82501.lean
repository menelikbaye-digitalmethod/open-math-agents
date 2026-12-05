import OMAStatements.S_mo_82501

open OMA.S_mo_82501 Polynomial
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_82501.main := by
  intro n G h p _ _
  let E := G.edgeFinset
  let Ω := (chords G).powersetCard p
  have count (A : Finset (Sym2 (Fin n))) (ha : A ⊆ E) :
      (Ω.filter (fun B => A ⊆ common h B)).card = (covering h A).card.choose p := by
    rw [← Finset.card_powersetCard]
    congr 1
    ext B
    simp only [Ω, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hb, hn⟩, hall⟩
      refine ⟨fun e he => Finset.mem_filter.mpr ⟨hb he, ?_⟩, hn⟩
      intro u hu
      exact (Finset.mem_filter.mp (hall hu)).2 e he
    · rintro ⟨hb, hn⟩
      refine ⟨⟨fun e he => (Finset.mem_filter.mp (hb he)).1, hn⟩, ?_⟩
      intro u hu
      exact Finset.mem_filter.mpr ⟨ha hu, fun e he => (Finset.mem_filter.mp (hb he)).2 hu⟩
  have expand (B : Finset (Chord n)) :
      (X : Polynomial ℚ) ^ (common h B).card =
      ∑ A ∈ E.powerset, if A ⊆ common h B then (X - 1) ^ A.card else 0 := by
    rw [← Finset.sum_filter]
    have hs : E.powerset.filter (fun A => A ⊆ common h B) = (common h B).powerset := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨And.right, fun ha => ⟨ha.trans (Finset.filter_subset _ _), ha⟩⟩
    rw [hs]
    simpa using (Finset.prod_add_one (f := fun _ : Sym2 (Fin n) => (X : Polynomial ℚ) - 1)
      (common h B))
  have gen : (∑ B ∈ Ω, (X : Polynomial ℚ) ^ (common h B).card) =
      ∑ A ∈ E.powerset, C ((covering h A).card.choose p : ℚ) * (X - 1) ^ A.card := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro A ha
    rw [← Finset.sum_filter, Finset.sum_const, count A (Finset.mem_powerset.mp ha)]
    simp [nsmul_eq_mul]
  constructor
  · intro k
    congr 1
    have hc := congrArg (fun q : Polynomial ℚ => q.coeff k) gen
    simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow, eq_comm] using hc
  · congr 1
    change (∑ B ∈ Ω, ((common h B).card : ℚ)) = _
    have hs (B : Finset (Chord n)) : ((common h B).card : ℚ) =
        ∑ u ∈ E, if {u} ⊆ common h B then (1:ℚ) else 0 := by
      simp only [Finset.singleton_subset_iff, Finset.sum_boole]
      have heq : E.filter (fun u => u ∈ common h B) = common h B := by
        ext u
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun hu => ⟨Finset.filter_subset _ _ hu, hu⟩⟩
      rw [heq]
    simp_rw [hs]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_boole, count {u} (Finset.singleton_subset_iff.mpr hu)]
