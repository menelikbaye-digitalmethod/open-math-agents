import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators

/-- Count balanced rectangles on each of the two bipartite projections. An anchor
and an opposite edge are counted when all four entries are nonzero and the
two diagonal products agree. The support condition requires the cross entries
to represent triples in the input. The two projections can be treated separately. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ)^2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
      ∀ other : Bool,
        let i := fun e : S × S × S => (e.1 : ℝ²)
        let j := fun e : S × S × S => if other then (e.2.1 : ℝ²) else (e.2.2 : ℝ²)
        ∃ G : ℝ² → ℝ² → ℝ,
          (∀ p q, G p q ≠ 0 → ∃ e ∈ T, i e = p ∧ j e = q) ∧
          (∀ e ∈ T, ∀ t : ℝ, (e.2.2 : ℝ²) = (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
            G (i e) (j e) = if other then t / (1-t) else 1-t) ∧
          δ * (S.card : ℝ)^4 ≤ ∑ a ∈ S ×ˢ S,
            ((T.filter fun e => G a.1 a.2 ≠ 0 ∧ G (i e) a.2 ≠ 0 ∧ G a.1 (j e) ≠ 0 ∧
              G (i e) (j e) * G a.1 a.2 = G (i e) a.2 * G a.1 (j e)).card : ℝ)

/-- A weighted bipartite matrix with many balanced rectangles has a dense
collection of entries that factor into a row weight divided by a column weight.
The third index lets the conclusion select the original triples. -/
def H2 : Prop :=
  ∀ (E : Type) (S : Finset ℝ²) (T : Finset E) (i j : E → ℝ²) (G : ℝ² → ℝ² → ℝ)
    (δ : ℝ), 0 < S.card →
    δ * (S.card : ℝ)^4 ≤ ∑ a ∈ S ×ˢ S,
      ((T.filter fun e => G a.1 a.2 ≠ 0 ∧ G (i e) a.2 ≠ 0 ∧ G a.1 (j e) ≠ 0 ∧
        G (i e) (j e) * G a.1 a.2 = G (i e) a.2 * G a.1 (j e)).card : ℝ) →
    ∃ U ⊆ T, δ * (S.card : ℝ)^2 ≤ U.card ∧
      ∃ A C : ℝ² → ℝˣ, ∀ e ∈ U, G (i e) (j e) * (C (j e) : ℝ) = (A (i e) : ℝ)

/-- Glue two independently factored gains on disjoint vertex classes.
A common nonzero rescaling avoids all finitely many forbidden center weights. -/
lemma glue (S X Y Z : Finset ℝ²) (hXS : X ⊆ S)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (A B C D : ℝ² → ℝˣ) :
    ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
      ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ t : ℝ,
        (1-t) * (C z : ℝ) = A x → t / (1-t) * (D y : ℝ) = B x →
        (h z : ℝ) = (1-(s x : ℝ)) * (h x : ℝ) + (s x : ℝ) * (h y : ℝ) ∧
          t * (h z : ℝ) = (s x : ℝ) * (h y : ℝ) := by
  classical
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset
    (insert (0 : ℝ) (S.image fun x => (A x : ℝ) * (B x : ℝ)))
  have hk0 : k ≠ 0 := fun e => hk (by simp [e])
  let s (x : ℝ²) : ℝˣ := (A x * B x) / Units.mk0 k hk0
  have hs (x) (hx : x ∈ S) : (s x : ℝ) ≠ 1 := by
    simp only [s, Units.val_mul, Units.val_div_eq_div_val, Units.val_mk0]
    intro heq
    have he : (A x : ℝ) * (B x : ℝ) = k := (div_eq_one_iff_eq hk0).mp heq
    exact hk (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, he⟩))
  let h (x : ℝ²) : ℝˣ := if hx : x ∈ X then
      A x / Units.mk0 (1 - (s x : ℝ)) (sub_ne_zero.mpr (hs x (hXS hx)).symm)
    else if x ∈ Y then Units.mk0 k hk0 / D x else C x
  refine ⟨h, s, fun x hx he => hs x hx (by rw [he]; rfl), ?_⟩
  intro x hx y hy z hz t hc hd
  have hyx : y ∉ X := fun hy' => Finset.disjoint_left.mp hXY hy' hy
  have hzx : z ∉ X := fun hz' => Finset.disjoint_left.mp hXZ hz' hz
  have hzy : z ∉ Y := fun hz' => Finset.disjoint_left.mp hYZ hz' hz
  have ht : 1-t ≠ 0 := by
    intro he
    exact (A x).ne_zero (by rw [he, zero_mul] at hc; exact hc.symm)
  have hd' : t * (D y : ℝ) = (B x : ℝ) * (1-t) := by
    field_simp [ht] at hd
    linarith
  have hprod : t * (C z : ℝ) * (D y : ℝ) = (A x : ℝ) * (B x : ℝ) := by
    calc
      _ = (t * (D y : ℝ)) * (C z : ℝ) := by ring
      _ = (A x : ℝ) * (B x : ℝ) := by rw [hd', ← hc]; ring
  have hsecond : t * (C z : ℝ) = (s x : ℝ) * (k / (D y : ℝ)) := by
    simp only [s, Units.val_mul, Units.val_div_eq_div_val, Units.val_mk0]
    calc
      t * (C z : ℝ) = ((A x : ℝ) * (B x : ℝ)) / (D y : ℝ) :=
        (eq_div_iff (D y).ne_zero).mpr hprod
      _ = _ := by field_simp [hk0, (D y).ne_zero]
  have hfirst : (1 - (s x : ℝ)) * ((A x : ℝ) / (1 - (s x : ℝ))) = A x := by
    field_simp [sub_ne_zero.mpr (hs x (hXS hx)).symm]
  simp only [h, dif_pos hx, dif_neg hyx, dif_neg hzx, if_pos hy, if_neg hzy,
    Units.val_div_eq_div_val, Units.val_mk0]
  exact ⟨by rw [hfirst, ← hsecond, ← hc]; ring, hsecond⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1.H2 := by
  intro rectangles extract ρ hρ
  obtain ⟨δ, hδ, N₁, first⟩ := rectangles ρ hρ
  obtain ⟨η, hη, N₂, second⟩ := rectangles δ hδ
  refine ⟨η, hη, max 1 (max N₁ N₂), ?_⟩
  intro S hN hcap X Y Z hsets T hsize hinj hmem
  have hn := (le_max_right 1 (max N₁ N₂)).trans hN
  have hpos : 0 < S.card := (le_max_left 1 (max N₁ N₂)).trans hN
  obtain ⟨G, _, hG, hrect⟩ := first S ((le_max_left _ _).trans hn) hcap
    X Y Z hsets T hsize hinj hmem false
  obtain ⟨V, hVT, hV, A, C, hAC⟩ := extract _ S T (fun e => (e.1 : ℝ²))
    (fun e => (e.2.2 : ℝ²)) G δ hpos hrect
  obtain ⟨F, _, hF, hrect'⟩ := second S ((le_max_right _ _).trans hn) hcap
    X Y Z hsets V hV (hinj.mono (Finset.coe_subset.mpr hVT))
      (fun e he => hmem e (hVT he)) true
  obtain ⟨U, hUV, hU, B, D, hBD⟩ := extract _ S V (fun e => (e.1 : ℝ²))
    (fun e => (e.2.1 : ℝ²)) F η hpos hrect'
  obtain ⟨h, s, hs, hglue⟩ := glue S X Y Z hsets.1 hsets.2.2.2.1
    hsets.2.2.2.2.1 hsets.2.2.2.2.2 A B C D
  refine ⟨U, hUV.trans hVT, hU, h, s, hs, ?_⟩
  intro e he t ht
  have heV := hUV he
  have heT := hVT heV
  obtain ⟨hx, hy, hz, _⟩ := hmem e heT
  apply hglue _ hx _ hy _ hz t
  · have hv := hAC e heV
    change G (e.1 : ℝ²) (e.2.2 : ℝ²) * (C e.2.2 : ℝ) = (A e.1 : ℝ) at hv
    rw [show G (e.1 : ℝ²) (e.2.2 : ℝ²) = 1-t from hG e heT t ht] at hv
    exact hv
  · have hu := hBD e he
    change F (e.1 : ℝ²) (e.2.1 : ℝ²) * (D e.2.1 : ℝ) = (B e.1 : ℝ) at hu
    rw [show F (e.1 : ℝ²) (e.2.1 : ℝ²) = t/(1-t) from hF e heV t ht] at hu
    exact hu

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1
