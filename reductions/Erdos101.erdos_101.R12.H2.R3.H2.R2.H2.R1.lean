import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical Finset

-- Bipartite four-cycle supersaturation for a family with unique endpoint pairs.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ,
    ∀ (U : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      M ≤ U.card →
      (∀ q ∈ Q, q.1 ∈ U ∧ q.2.2.2 ∈ U) →
      (∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.2.2 = r.2.2.2 → q = r) →
      δ * (U.card : ℝ)^2 ≤ Q.card →
      ∃ C : Finset (ℝ² × ℝ² × ℝ² × ℝ²), η * (U.card : ℝ)^4 ≤ C.card ∧
        ∀ z ∈ C, z.1 ≠ z.2.1 ∧ z.2.2.1 ≠ z.2.2.2 ∧
          ∀ x ∈ ([z.1, z.2.1] : List ℝ²), ∀ y ∈ ([z.2.2.1, z.2.2.2] : List ℝ²),
            ∃ q ∈ Q, q.1 = x ∧ q.2.2.2 = y

-- Count ordered quadrilaterals whose four cross-segments each have two marked points.
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (U : Finset ℝ²)
    (C : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) (u v a b c : ℝ),
    let f := fun p : ℝ² => u * p 0 + v * p 1
    N ≤ U.card →
    (∀ G : Finset ℝ², G ⊆ U → G.card = 5 →
      ¬ (∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G,
        (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0)) →
    (∀ z ∈ C, z.1 ≠ z.2.1 ∧ z.2.2.1 ≠ z.2.2.2 ∧
      ∀ x ∈ ([z.1, z.2.1] : List ℝ²), ∀ y ∈ ([z.2.2.1, z.2.2.2] : List ℝ²),
        x ∈ U ∧ y ∈ U ∧ ∃ s t : ℝ,
          let p := (1-s) • x + s • y
          let r := (1-t) • x + t • y
          p ∈ U ∧ r ∈ U ∧ f x < a ∧ a < f p ∧ f p < b ∧
            b < f r ∧ f r < c ∧ c < f y) →
    (C.card : ℝ) < η * (U.card : ℝ)^4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R2.H2 := by
  classical
  intro cycles sparse δ hδ
  obtain ⟨η, hη, M, hM⟩ := cycles δ hδ
  obtain ⟨N, hN⟩ := sparse η hη
  refine ⟨max M N, ?_⟩
  intro A B D E Q U hn hAB hAD hAE hBD hBE hDE hf hq hu hs
  obtain ⟨u,v,a,b,c,hsep⟩ := hs
  have memU (q) (h : q ∈ Q) :
      q.1 ∈ U ∧ q.2.1 ∈ U ∧ q.2.2.1 ∈ U ∧ q.2.2.2 ∈ U := by
    obtain ⟨h0,h1,h2,h3,_⟩ := hq q h
    dsimp [U]
    simp only [Finset.mem_union]
    tauto
  by_contra! hd
  apply hM U Q (le_trans (le_max_left _ _) hn) (fun q h => ⟨(memU q h).1,(memU q h).2.2.2⟩) at hd
  · obtain ⟨C,hC,hz⟩ := hd
    apply (not_lt_of_ge hC) (hN U C u v a b c (le_trans (le_max_right _ _) hn) hf ?_)
    intro z hzC
    obtain ⟨h1,h2,hcross⟩ := hz z hzC
    refine ⟨h1,h2,?_⟩
    intro x hx y hy
    obtain ⟨q,h, rfl,rfl⟩ := hcross x hx y hy
    obtain ⟨_,_,_,_,s,t,_,_,_,hp,hr⟩ := hq q h
    obtain ⟨h0,h1,h2,h3⟩ := memU q h
    refine ⟨h0,h3,s,t,?_⟩
    dsimp only
    rw [← hp, ← hr]
    exact ⟨h1,h2,hsep q h⟩
  · intro q h r k hx hy
    apply hu q h r k
    have hne : q.1 ≠ q.2.2.2 := fun he =>
      Finset.disjoint_left.mp hAE (hq q h).1 (he ▸ (hq q h).2.2.2.1)
    have sub : ({q.1, q.2.2.2} : Finset ℝ²) ⊆
        {q.1,q.2.1,q.2.2.1,q.2.2.2} ∩ {r.1,r.2.1,r.2.2.1,r.2.2.2} := by
      intro x h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> simp [← hx, ← hy]
    simpa [hne] using Finset.card_le_card sub

end OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R2_H2_R1
