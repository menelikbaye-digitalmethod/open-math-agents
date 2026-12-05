import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1

/-! Minimum-degree pruning and a bound for disjoint configurations meeting a finite cover. -/
namespace OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R2

open EuclideanGeometry
open scoped Classical

/-- Delete triples at low-degree vertices in each of the three positions.
Each position has at most as many vertices as the ambient set. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V × V)) (δ : ℝ),
    0 < δ → δ * (Fintype.card V : ℝ) ^ 2 ≤ E.card →
    ∃ T ⊆ E, (δ / 2) * (Fintype.card V : ℝ) ^ 2 ≤ T.card ∧
      ∀ p ∈ ({Prod.fst, fun e => e.2.1, fun e => e.2.2} : Finset ((V × V × V) → V)),
        ∀ e ∈ T, (δ / 6) * Fintype.card V ≤ ((T.filter fun f => p f = p e).card : ℝ)

/-- Geometric concentration on a family with linear minimum degree in every
active position. Every configuration outside the palette meets a bounded vertex set. The palette and the exceptional set may depend on the family. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ E : Finset (S × S × S), δ * (S.card : ℝ) ^ 2 ≤ E.card →
      (E : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ E, (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ p ∈ ({Prod.fst, fun e => e.2.1, fun e => e.2.2} : Finset ((S × S × S) → S)),
        ∀ e ∈ E, (δ / 3) * S.card ≤ ((E.filter fun f => p f = p e).card : ℝ)) →
      ∃ U ⊆ E, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
        let t := fun x y z : S => ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
        let ratio := fun f : Fin 6 → S =>
          (1 - t (f 0) (f 4) (f 2)) *
          (t (f 0) (f 1) (f 3) / (1 - t (f 0) (f 1) (f 3))) / t (f 5) (f 1) (f 2)
        ∃ C : Finset ℝ, C.card ≤ k ∧ ∃ B : Finset S, B.card ≤ k ∧
          ∀ f : Fin 6 → S, (f 0, f 1, f 3) ∈ U → (f 0, f 4, f 2) ∈ U →
            (f 5, f 1, f 2) ∈ U → ratio f ∈ C ∨ ∃ i, f i ∈ B

lemma cover_bound {S : Type} [DecidableEq S] (R : Finset (Fin 6 → S)) (r : (Fin 6 → S) → ℝ)
    (C : Finset ℝ) (B : Finset S)
    (hcover : ∀ f ∈ R, r f ∈ C ∨ ∃ i, f i ∈ B)
    (hdis : (R : Set (Fin 6 → S)).Pairwise (fun f g => Disjoint (Finset.univ.image f) (Finset.univ.image g)))
    (hi : (R : Set (Fin 6 → S)).InjOn r) : R.card ≤ C.card + B.card := by
  let A := R.filter fun f => r f ∈ C
  let D := R.filter fun f => r f ∉ C
  have ha : A.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn r
    · intro f hf
      exact (Finset.mem_filter.mp hf).2
    · exact hi.mono (Finset.filter_subset _ _)
  have hit (f : Fin 6 → S) (hf : f ∈ D) : ∃ i, f i ∈ B := by
    obtain ⟨hr, hout⟩ := Finset.mem_filter.mp hf
    exact (hcover f hr).resolve_left hout
  let v := fun f : Fin 6 → S => if hf : f ∈ D then f (hit f hf).choose else f 0
  have hb : D.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn v
    · intro f hf
      change f ∈ D at hf
      change v f ∈ B
      dsimp only [v]
      rw [dif_pos hf]
      exact (hit f hf).choose_spec
    · intro f hf g hg heq
      by_contra hn
      have dis := hdis (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hg).1 hn
      change f ∈ D at hf
      change g ∈ D at hg
      simp only [v, dif_pos hf, dif_pos hg] at heq
      exact Finset.disjoint_left.mp dis (Finset.mem_image_of_mem f (Finset.mem_univ (hit f hf).choose))
        (by rw [heq]
            exact Finset.mem_image_of_mem g (Finset.mem_univ _))
  have total : A.card + D.card = R.card := Finset.card_filter_add_card_filter_not (s := R) (fun f => r f ∈ C)
  omega

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1.H1 := by
  intro prune concentrate δ hδ
  obtain ⟨k, η, hη, N, hN⟩ := concentrate (δ / 2) (by positivity)
  refine ⟨k + k, η, hη, N, ?_⟩
  intro S hS hfive E hd hinj hline
  obtain ⟨T, hTE, hT, hdeg⟩ := prune S E δ hδ (by simpa using hd)
  simp only [Fintype.card_coe] at hT hdeg
  obtain ⟨U, hUT, hU, C, hC, B, hB, hcover⟩ := hN S hS hfive T hT
    (hinj.mono hTE) (fun e he => hline e (hTE he)) (by
      intro p hp e he
      rw [show δ / 2 / 3 = δ / 6 by ring]
      exact hdeg p hp e he)
  refine ⟨U, hUT.trans hTE, hU, ?_⟩
  dsimp only
  intro R hR hdis hi
  let t := fun x y z : S => ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
  let r := fun f : Fin 6 → S =>
    (1 - t (f 0) (f 4) (f 2)) *
    (t (f 0) (f 1) (f 3) / (1 - t (f 0) (f 1) (f 3))) / t (f 5) (f 1) (f 2)
  refine (cover_bound R r C B ?_ hdis hi).trans (Nat.add_le_add hC hB)
  intro f hf
  obtain ⟨h₁,h₂,h₃⟩ := hR f hf
  exact hcover f h₁ h₂ h₃

end OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R2
