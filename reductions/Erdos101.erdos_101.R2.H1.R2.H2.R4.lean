import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2

/-!
Use the fourth marked point on every carrier. Write t and s for its
color-2 and color-3 parameters on the axis from color 0 to color 1.
The cross ratio of its four marks is t(1-s)/(s(1-t)).

For a triangle of carriers, use the three color-3 marks as a second
transversal. Its oriented product is
  s₁/(1-s₁) · (s₂-t₂)/s₂ · (1-s₃)/(t₃-s₃).
In a nondegenerate triangle, collinearity of those marks makes this
product -1 by Menelaus' theorem. H1 shows that a common four-point
cross ratio on the carriers negates the product when changing back
to the original three marks. Thus a bounded fourth-point palette
gives a bounded original palette of the same size. The extraction
of a dense subfamily with these properties is the open input H2.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R4

open EuclideanGeometry Finset
open scoped Classical

/-- Transfer the triangle gain between its two marked transversals. -/
def H1 : Prop :=
  ∀ (t s : Fin 3 → ℝ) (h : ℝ),
    (∀ i, t i ≠ 0 ∧ t i ≠ 1 ∧ s i ≠ 0 ∧ s i ≠ 1 ∧ t i ≠ s i) →
    (∀ i, t i * (1-s i) = h * s i * (1-t i)) →
    (1-t 1) * (t 0 / (1-t 0)) / t 2 =
      -(s 0 / (1-s 0) * ((s 1-t 1)/s 1) * ((1-s 2)/(t 2-s 2)))

/-- Extract a dense family with a shared four-point cross ratio and
a bounded palette for the three color-3 marks on each triangle. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ V : Fin 4 → Finset ℝ², (∀ i, V i ⊆ S) → Pairwise (fun i j => Disjoint (V i) (V j)) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ)^2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ i, ((V i).filter (fun p => p ∈ L)).card = 1) →
    ∃ B ⊆ A, η * (S.card : ℝ)^2 ≤ B.card ∧ ∃ (K : Finset ℝˣ) (h : ℝ), K.card ≤ k ∧
    ∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B,
    ∀ x ∈ V 0, ∀ y ∈ V 1, ∀ z ∈ V 2, ∀ a ∈ V 2, ∀ b ∈ V 1, ∀ c ∈ V 0,
      x ∈ L₁ → y ∈ L₁ → a ∈ L₁ → x ∈ L₂ → b ∈ L₂ → z ∈ L₂ →
      c ∈ L₃ → y ∈ L₃ → z ∈ L₃ →
      let mix := fun (r : ℝ) (p q : ℝ²) => (1-r) • p + r • q
      ∀ t : Fin 3 → ℝ, a = mix (t 0) x y → z = mix (t 1) x b → z = mix (t 2) c y →
      ∃ s : Fin 3 → ℝ,
        mix (s 0) x y ∈ V 3 ∧ mix (s 1) x b ∈ V 3 ∧ mix (s 2) c y ∈ V 3 ∧
        (∀ i, t i ≠ 0 ∧ t i ≠ 1 ∧ s i ≠ 0 ∧ s i ≠ 1 ∧ t i ≠ s i) ∧
        (∀ i, t i * (1-s i) = h * s i * (1-t i)) ∧
        ∃ v ∈ K, (v : ℝ) = s 0/(1-s 0) * ((s 1-t 1)/s 1) * ((1-s 2)/(t 2-s 2))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2.H2 := by
  classical
  intro transfer extract ρ pos
  obtain ⟨k,η,hη,N,core⟩ := extract ρ pos
  refine ⟨k,η,hη,N,?_⟩
  intro S size noFive V0 V1 V2 V3 sub0 sub1 sub2 sub3 d01 d02 d03 d12 d13 d23 A dense rich
  let V : Fin 4 → Finset ℝ² := ![V0,V1,V2,V3]
  have sub (i : Fin 4) : V i ⊆ S := by fin_cases i <;> assumption
  have dis : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j different
    fin_cases i <;> fin_cases j <;> first | assumption | exact False.elim (different rfl) | apply Disjoint.symm; assumption
  have colors (L) (hL : L ∈ A) : L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ i, ((V i).filter (fun p => p ∈ L)).card = 1 := by
    obtain ⟨hr,a,b,c,d⟩ := rich L hL
    refine ⟨hr, fun i => ?_⟩
    fin_cases i <;> assumption
  obtain ⟨B,hBA,large,K,h,small,vals⟩ := core S size noFive V sub dis A dense colors
  refine ⟨B,hBA,large,K.image (fun v : ℝˣ => -v),card_image_le.trans small,?_⟩
  intro L₁ hl₁ L₂ hl₂ L₃ hl₃ x hx y hy z hz a ha b hb c hc
    xl₁ yl₁ al₁ xl₂ bl₂ zl₂ cl₃ yl₃ zl₃ t₁ t₂ t₃ e₁ e₂ e₃
  let t : Fin 3 → ℝ := ![t₁,t₂,t₃]
  obtain ⟨s,_,_,_,sep,cross,v,hv,value⟩ :=
    vals L₁ hl₁ L₂ hl₂ L₃ hl₃ x hx y hy z hz a ha b hb c hc
      xl₁ yl₁ al₁ xl₂ bl₂ zl₂ cl₃ yl₃ zl₃ t e₁ e₂ e₃
  refine ⟨-v,mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
  change -(v : ℝ) = (1-t 1)*(t 0/(1-t 0))/t 2
  rw [value,transfer t s h sep cross]

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R4
