import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3

/-! Three vertical cuts separate the four positions. After this localization,
projection onto the two outer endpoints reduces the count to a strip incidence bound. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Three common cuts capture positive density in a family of ordered quadruples.
For a quantile partition, isolate heavy levels of x as singleton blocks. Strict
increase excludes repeated singleton blocks. In each light block B, injectivity
charges at most |B|² quadruples to each adjacent pair of positions. The surviving
quadruples use four distinct blocks, so one block pattern captures positive density. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α : Type) (x : α → ℝ) (V : Finset α) (Q : Finset (α × α × α × α)),
      N ≤ V.card → c * (V.card : ℝ) ^ 2 ≤ Q.card →
      (∀ q ∈ Q, q.1 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2.1 ∈ V ∧ q.2.2.2 ∈ V ∧
        x q.1 < x q.2.1 ∧ x q.2.1 < x q.2.2.1 ∧ x q.2.2.1 < x q.2.2.2) →
      Set.InjOn (fun q : α × α × α × α => (q.1, q.2.1)) (Q : Set _) →
      Set.InjOn (fun q : α × α × α × α => (q.2.1, q.2.2.1)) (Q : Set _) →
      Set.InjOn (fun q : α × α × α × α => (q.2.2.1, q.2.2.2)) (Q : Set _) →
      ∃ s t u : ℝ, s < t ∧ t < u ∧
        δ * (V.card : ℝ) ^ 2 ≤ (Q.filter (fun q =>
          x q.1 < s ∧ s < x q.2.1 ∧ x q.2.1 < t ∧ t < x q.2.2.1 ∧
          x q.2.2.1 < u ∧ u < x q.2.2.2)).card

/-- Count outer endpoint pairs whose line meets the point set in both inner strips.
The bound is uniform over the locations of the three vertical cuts. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ V : Finset ℝ²,
    N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ s t u : ℝ, s < t → t < u →
      (((V ×ˢ V).filter (fun e => e.1 0 < s ∧ u < e.2 0 ∧
        (∃ b ∈ V, s < b 0 ∧ b 0 < t ∧ b ∈ line[ℝ, e.1, e.2]) ∧
        (∃ c ∈ V, t < c 0 ∧ c 0 < u ∧ c ∈ line[ℝ, e.1, e.2]))).card : ℝ) <
        δ * (V.card : ℝ) ^ 2

private lemma middle_mem_endpoint_line {a b c d : ℝ²}
    (hbc : b 0 < c 0) (had : a 0 < d 0)
    (hb : b ∈ line[ℝ, a, c]) (hc : c ∈ line[ℝ, b, d]) :
    b ∈ line[ℝ, a, d] ∧ c ∈ line[ℝ, a, d] := by
  have nbc : b ≠ c := fun h => hbc.ne (congrArg (fun p : ℝ² => p 0) h)
  have nad : a ≠ d := fun h => had.ne (congrArg (fun p : ℝ² => p 0) h)
  have eac : line[ℝ, b, c] = line[ℝ, a, c] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hb (right_mem_affineSpan_pair ..) nbc
  have ebd : line[ℝ, b, c] = line[ℝ, b, d] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hc nbc
  have ha : a ∈ line[ℝ, b, c] := eac.symm ▸ left_mem_affineSpan_pair ℝ a c
  have hd : d ∈ line[ℝ, b, c] := ebd.symm ▸ right_mem_affineSpan_pair ℝ b d
  rw [affineSpan_pair_eq_of_mem_of_mem_of_ne ha hd nad]
  exact ⟨left_mem_affineSpan_pair .., right_mem_affineSpan_pair ..⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R3.H2 := by
  intro cuts sparse c hc
  obtain ⟨δ, hδ, M, capture⟩ := cuts c hc
  obtain ⟨N, bound⟩ := sparse δ hδ
  refine ⟨max M N, ?_⟩
  intro V W0 W1 W2 W3 hsize hnc h0 h1 h2 h3 _ _ _ _ _ _ Q hq uniquePair
  by_contra! hdense
  obtain ⟨s, t, u, hst, htu, hmany⟩ :=
    capture ℝ² (fun p => p 0) V Q ((le_max_left M N).trans hsize) hdense
      (fun q h => by
        obtain ⟨ha, hb, hk, hd, hab, hbk, hkd, _⟩ := hq q h
        exact ⟨h0 ha, h1 hb, h2 hk, h3 hd, hab, hbk, hkd⟩)
      (fun q h r hr e => uniquePair q h r hr (Or.inl (Prod.mk.inj e)))
      (fun q h r hr e => uniquePair q h r hr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.mk.inj e))))))
      (fun q h r hr e => uniquePair q h r hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.mk.inj e)))))))
  let S := Q.filter (fun q => q.1 0 < s ∧ s < q.2.1 0 ∧ q.2.1 0 < t ∧
    t < q.2.2.1 0 ∧ q.2.2.1 0 < u ∧ u < q.2.2.2 0)
  change δ * (V.card : ℝ) ^ 2 ≤ S.card at hmany
  let ends := fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.2.2)
  have hinj : Set.InjOn ends (S : Set _) := by
    intro q h r hr e
    exact uniquePair q (Finset.mem_filter.mp h).1 r (Finset.mem_filter.mp hr).1
      (Or.inr (Or.inr (Or.inl (Prod.mk.inj e))))
  have hbound := bound V ((le_max_right M N).trans hsize) hnc s t u hst htu
  apply (not_lt_of_ge hmany)
  apply lt_of_le_of_lt _ hbound
  exact_mod_cast (show S.card ≤ _ from by
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro e he
    obtain ⟨q, h, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hQ, has, hsb, hbt, htk, hku, hud⟩ := Finset.mem_filter.mp h
    obtain ⟨ha, hb, hk, hd, hab, hbk, hkd, _, ⟨α, _, _, eα⟩, ⟨β, _, _, eβ⟩, _⟩ := hq q hQ
    have hm := middle_mem_endpoint_line hbk (hab.trans (hbk.trans hkd))
      (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨α, eα.symm⟩)
      (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨β, eβ.symm⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0 ha, h3 hd⟩,
      has, hud, ⟨_, h1 hb, hsb, hbt, hm.1⟩, ⟨_, h2 hk, htk, hku, hm.2⟩⟩)

end OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1
