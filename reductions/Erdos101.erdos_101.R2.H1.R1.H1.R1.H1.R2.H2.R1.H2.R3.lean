import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# From pivot-sharing collision fibers to global rectangle defect collisions

Attribution:
- Builds on the bipartite four-cycle supersaturation and rectangle-defect
  framework of `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1` (PR #51469).
- Uses Cauchy–Schwarz cherry double-counting (Kovári–Sós–Turán method)
  combined with cocycle cancellation across distinct defect fibers at a single
  pivot.

We decompose the global eight-line defect-collision target into:
1. `H1`: bipartite four-cycle supersaturation (`κ * |X|^4 ≤ |B|`).
2. `H2`: a positive proportion `γ` of pivot-sharing rectangle pairs
   `((p, e₁), (p, e₂))` (at most seven marked lines) have equal multiplicative
   defect `d (p, e₁) = d (p, e₂)`.

Cauchy–Schwarz and averaging over `p ∈ E` extract a single pivot edge `p ∈ E`
with at least `δ * |S|^4` (`δ = γ * κ^2`) collisions for `e ↦ d (p, e)` on
`B_p`. Summing Cauchy–Schwarz over all defect fibers at `p` yields at least
`(δ / 2) * |S|^3` unit-defect four-cycles anchored at `p.1`, and a second
Cauchy–Schwarz bound across shared right-endpoint pairs `(z₁, z₂)` produces at
least `(δ^2 / 8) * |S|^4` global unit-defect four-cycles in `B`, giving global
collision density `η = δ^4 / 64`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

/-- Supersaturation of ordered, nondegenerate bipartite four-cycles.
The two parts can be copies of the same finite set. -/
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ (X : Type) [Fintype X],
    N ≤ Fintype.card X → ∀ E : Finset (X × X),
    μ * (Fintype.card X : ℝ) ^ 2 ≤ E.card →
    κ * (Fintype.card X : ℝ) ^ 4 ≤ (((E ×ˢ E).filter (fun p ↦
      p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E)).card : ℝ)

/-- A positive proportion of pivot-sharing pairs of genuine endpoint rectangles
have the same multiplicative barycentric defect. Each colliding pair shares a
fixed pivot edge `p ∈ E`, and hence involves at most seven marked lines. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T : Finset (S × S × S)) (g : S × S → ℝˣ) (b : (S × S × S) → ℝˣ),
    ExplicitDisjoint T →
    (T : Set (S × S × S)).InjOn (fun e ↦ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    (∀ e ∈ T, (g (e.1, e.2.2) : ℝ) + (b e : ℝ) = 1 ∧
      (e.2.2 : ℝ²) = (g (e.1, e.2.2) : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) →
    μ * (S.card : ℝ) ^ 2 ≤ T.card →
    let E := T.image (fun e ↦ (e.1, e.2.2))
    let B := (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E)
    let d := fun p : (S × S) × (S × S) ↦ g p.1 * g p.2 / (g (p.1.1, p.2.2) * g (p.2.1, p.1.2))
    let B_p := fun p : S × S ↦ E.filter (fun e ↦ (p, e) ∈ B)
    γ * (∑ p ∈ E, ((B_p p).card : ℝ) ^ 2) ≤
      ∑ p ∈ E, (((B_p p ×ˢ B_p p).filter (fun q ↦ d (p, q.1) = d (p, q.2))).card : ℝ)

/-- Elementary Cauchy–Schwarz inequality on a finite set. -/
theorem sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [h2]
    ring
  linarith

/-- The collision count of a map on a finite set equals the sum of the squared
sizes of its nonempty fibers. -/
theorem card_collisions_eq_sum_fiber_sq {α β : Type*} (A : Finset α) (h : α → β) :
    ((A ×ˢ A).filter (fun q ↦ h q.1 = h q.2)).card =
      ∑ t ∈ A.image h, (A.filter (fun x ↦ h x = t)).card ^ 2 := by
  have hbi :
      (A ×ˢ A).filter (fun q ↦ h q.1 = h q.2) =
        (A.image h).biUnion (fun t ↦
          A.filter (fun x ↦ h x = t) ×ˢ A.filter (fun x ↦ h x = t)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨h a, ⟨a, ha, rfl⟩, ⟨ha, rfl⟩, ⟨hb, hab.symm⟩⟩
    · rintro ⟨t, _, ⟨ha, rfl⟩, ⟨hb, hb'⟩⟩
      exact ⟨⟨ha, hb⟩, hb'.symm⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.card_product, sq]
  · intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro ⟨a, b⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
    exact hne (h₁.1.2.symm.trans h₂.1.2)

/-- Cauchy–Schwarz bucket bound separating diagonal and off-diagonal collisions. -/
theorem sq_card_le_fintype_mul_offdiag_add {α γ : Type*} [Fintype γ]
    (A : Finset α) (k : α → γ) (P : Finset (α × α))
    (hP : ∀ q, q ∈ P ↔ q ∈ A ×ˢ A ∧ k q.1 = k q.2 ∧ q.1 ≠ q.2) :
    (A.card : ℝ) ^ 2 ≤ (Fintype.card γ : ℝ) * ((P.card : ℝ) + (A.card : ℝ)) := by
  have hpart : A = Finset.univ.biUnion (fun y : γ ↦ A.filter (fun a ↦ k a = y)) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ha ↦ ⟨k a, ha, rfl⟩, fun ⟨_, ha, _⟩ ↦ ha⟩
  have hcard : A.card = ∑ y : γ, (A.filter (fun a ↦ k a = y)).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro a h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hcs :
      (A.card : ℝ) ^ 2 ≤
        (Fintype.card γ : ℝ) * ∑ y : γ, ((A.filter (fun a ↦ k a = y)).card : ℝ) ^ 2 := by
    have hsum :
        (A.card : ℝ) = ∑ y ∈ (Finset.univ : Finset γ), ((A.filter (fun a ↦ k a = y)).card : ℝ) := by
      rw [hcard]
      push_cast
      rfl
    rw [hsum]
    simpa only [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset γ)
        (fun y ↦ ((A.filter (fun a ↦ k a = y)).card : ℝ))
  have hpair :
      ((A ×ˢ A).filter (fun q ↦ k q.1 = k q.2)).card =
        ∑ y : γ, (A.filter (fun a ↦ k a = y)).card ^ 2 := by
    have hbi :
        (A ×ˢ A).filter (fun q ↦ k q.1 = k q.2) =
          Finset.univ.biUnion (fun y : γ ↦
            A.filter (fun a ↦ k a = y) ×ˢ A.filter (fun a ↦ k a = y)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        exact ⟨k a, ⟨ha, rfl⟩, ⟨hb, hab.symm⟩⟩
      · rintro ⟨y, ⟨ha, rfl⟩, ⟨hb, hb'⟩⟩
        exact ⟨⟨ha, hb⟩, hb'.symm⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.card_product, sq]
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro ⟨a, b⟩ h₁ h₂
      simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
      exact hne (h₁.1.2.symm.trans h₂.1.2)
  have hsplit :
      ((A ×ˢ A).filter (fun q ↦ k q.1 = k q.2)).card ≤ P.card + A.card := by
    have hsub :
        (A ×ˢ A).filter (fun q ↦ k q.1 = k q.2) ⊆ P ∪ A.image (fun a ↦ (a, a)) := by
      intro ⟨a, b⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image] at hq ⊢
      by_cases hab : a = b
      · right
        exact ⟨a, hq.1.1, Prod.ext rfl hab⟩
      · left
        exact (hP (a, b)).mpr ⟨Finset.mem_product.mpr hq.1, hq.2, hab⟩
    calc
      ((A ×ˢ A).filter (fun q ↦ k q.1 = k q.2)).card
          ≤ (P ∪ A.image (fun a ↦ (a, a))).card := Finset.card_le_card hsub
      _ ≤ P.card + (A.image (fun a ↦ (a, a))).card := Finset.card_union_le _ _
      _ ≤ P.card + A.card := Nat.add_le_add_left Finset.card_image_le _
  have hpair_real :
      ∑ y : γ, ((A.filter (fun a ↦ k a = y)).card : ℝ) ^ 2 ≤ (P.card : ℝ) + (A.card : ℝ) := by
    have hcast :
        ∑ y : γ, ((A.filter (fun a ↦ k a = y)).card : ℝ) ^ 2 =
          (((A ×ˢ A).filter (fun q ↦ k q.1 = k q.2)).card : ℝ) := by
      rw [hpair]
      push_cast
      rfl
    rw [hcast]
    exact_mod_cast hsplit
  exact hcs.trans (mul_le_mul_of_nonneg_left hpair_real (Nat.cast_nonneg _))

/-- If two closing edges `(x, z₁)` and `(x, z₂)` in the same row `x` share the
same multiplicative defect against pivot `p`, then the four-cycle
`((p.1, z₁), (x, z₂))` has unit defect. -/
theorem defect_one_of_same_row_pivot_eq {X G : Type*} [CommGroup G] (g : X × X → G)
    (p : X × X) (x z₁ z₂ : X)
    (heq : g p * g (x, z₁) / (g (p.1, z₁) * g (x, p.2)) =
      g p * g (x, z₂) / (g (p.1, z₂) * g (x, p.2))) :
    g (p.1, z₁) * g (x, z₂) / (g (p.1, z₂) * g (x, z₁)) = 1 := by
  have h1 : g p * g (x, z₁) * (g (p.1, z₂) * g (x, p.2)) =
      g p * g (x, z₂) * (g (p.1, z₁) * g (x, p.2)) :=
    div_eq_div_iff_mul_eq_mul.mp heq
  have h2 : g p * g (x, p.2) * (g (x, z₁) * g (p.1, z₂)) =
      g p * g (x, p.2) * (g (x, z₂) * g (p.1, z₁)) := by
    calc
      g p * g (x, p.2) * (g (x, z₁) * g (p.1, z₂))
          = g p * g (x, z₁) * (g (p.1, z₂) * g (x, p.2)) := by ac_rfl
      _ = g p * g (x, z₂) * (g (p.1, z₁) * g (x, p.2)) := h1
      _ = g p * g (x, p.2) * (g (x, z₂) * g (p.1, z₁)) := by ac_rfl
  have h3 : g (x, z₁) * g (p.1, z₂) = g (x, z₂) * g (p.1, z₁) :=
    mul_left_cancel h2
  have h4 : g (p.1, z₁) * g (x, z₂) = g (p.1, z₂) * g (x, z₁) := by
    calc
      g (p.1, z₁) * g (x, z₂) = g (x, z₂) * g (p.1, z₁) := by ac_rfl
      _ = g (x, z₁) * g (p.1, z₂) := h3.symm
      _ = g (p.1, z₂) * g (x, z₁) := by ac_rfl
  rw [h4]
  simp

/-- If two four-cycles anchored at vertex `x₀` share the same right endpoints
`(z₁, z₂)` and the same multiplicative defect, then `((x₁, z₁), (x₂, z₂))` has
unit defect. -/
theorem defect_one_of_vertex_pivot_eq {X G : Type*} [CommGroup G] (g : X × X → G)
    (x₀ x₁ x₂ z₁ z₂ : X)
    (heq : g (x₀, z₁) * g (x₁, z₂) / (g (x₀, z₂) * g (x₁, z₁)) =
      g (x₀, z₁) * g (x₂, z₂) / (g (x₀, z₂) * g (x₂, z₁))) :
    g (x₁, z₁) * g (x₂, z₂) / (g (x₁, z₂) * g (x₂, z₁)) = 1 := by
  have h1 : g (x₀, z₁) * g (x₁, z₂) * (g (x₀, z₂) * g (x₂, z₁)) =
      g (x₀, z₁) * g (x₂, z₂) * (g (x₀, z₂) * g (x₁, z₁)) :=
    div_eq_div_iff_mul_eq_mul.mp heq
  have h2 : g (x₀, z₁) * g (x₀, z₂) * (g (x₁, z₂) * g (x₂, z₁)) =
      g (x₀, z₁) * g (x₀, z₂) * (g (x₁, z₁) * g (x₂, z₂)) := by
    calc
      g (x₀, z₁) * g (x₀, z₂) * (g (x₁, z₂) * g (x₂, z₁))
          = g (x₀, z₁) * g (x₁, z₂) * (g (x₀, z₂) * g (x₂, z₁)) := by ac_rfl
      _ = g (x₀, z₁) * g (x₂, z₂) * (g (x₀, z₂) * g (x₁, z₁)) := h1
      _ = g (x₀, z₁) * g (x₀, z₂) * (g (x₁, z₁) * g (x₂, z₂)) := by ac_rfl
  have h3 : g (x₁, z₂) * g (x₂, z₁) = g (x₁, z₁) * g (x₂, z₂) :=
    mul_left_cancel h2
  rw [h3]
  simp

/-- From a lower bound on the number of nondegenerate four-cycles `B` and a
positive proportion `γ` of defect collisions among pivot-sharing rectangle
pairs, Cauchy–Schwarz and averaging over `E` extract a single pivot `p ∈ E`
with at least `γ * κ ^ 2 * |X| ^ 4` defect collisions. -/
theorem exists_pivot_collisions_of_avg {X β : Type*} [Fintype X]
    (E : Finset (X × X))
    (B : Finset ((X × X) × (X × X)))
    (B_p : X × X → Finset (X × X))
    (C_p : X × X → Finset β)
    (κ γ : ℝ) (hκ : 0 < κ) (hγ : 0 < γ)
    (hX : 0 < Fintype.card X)
    (hB_sub : B ⊆ E ×ˢ E)
    (hBp : ∀ p e, e ∈ B_p p ↔ e ∈ E ∧ (p, e) ∈ B)
    (hB_lower : κ * (Fintype.card X : ℝ) ^ 4 ≤ (B.card : ℝ))
    (havg :
      γ * (∑ p ∈ E, ((B_p p).card : ℝ) ^ 2) ≤
        ∑ p ∈ E, ((C_p p).card : ℝ)) :
    ∃ p ∈ E,
      γ * κ ^ 2 * (Fintype.card X : ℝ) ^ 4 ≤ ((C_p p).card : ℝ) := by
  have hx_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hX
  have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hκ (pow_pos hx_pos 4)) hB_lower
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hB_pos)
  have hE_ne : E.Nonempty := by
    obtain ⟨⟨p₀, e₀⟩, hp₀⟩ := hB_ne
    exact ⟨p₀, (Finset.mem_product.mp (hB_sub hp₀)).1⟩
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE_ne
  have hE_le : (E.card : ℝ) ≤ (Fintype.card X : ℝ) ^ 2 := by
    have hE_nat : E.card ≤ Fintype.card X ^ 2 := by
      calc
        E.card ≤ Fintype.card (X × X) := Finset.card_le_univ E
        _ = Fintype.card X ^ 2 := by rw [Fintype.card_prod, sq]
    exact_mod_cast hE_nat
  have hsum_nat : B.card = ∑ p ∈ E, (B_p p).card := by
    calc
      B.card = ((E ×ˢ E).filter (fun q ↦ (q.1, q.2) ∈ B)).card := by
        congr 1
        ext ⟨p, e⟩
        simp only [Finset.mem_filter]
        exact ⟨fun hq ↦ ⟨hB_sub hq, hq⟩, fun hq ↦ hq.2⟩
      _ = ∑ q ∈ E ×ˢ E, if (q.1, q.2) ∈ B then 1 else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ = ∑ p ∈ E, ∑ e ∈ E, if (p, e) ∈ B then 1 else 0 := Finset.sum_product ..
      _ = ∑ p ∈ E, (B_p p).card := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hEq : E.filter (fun e ↦ (p, e) ∈ B) = B_p p := by
          ext e
          simp only [Finset.mem_filter, hBp]
        rw [← Finset.sum_filter, hEq]
        simp
  have hcs : (B.card : ℝ) ^ 2 ≤ (E.card : ℝ) * ∑ p ∈ E, ((B_p p).card : ℝ) ^ 2 := by
    have hsum_real : (B.card : ℝ) = ∑ p ∈ E, ((B_p p).card : ℝ) := by
      rw [hsum_nat]
      push_cast
      rfl
    rw [hsum_real]
    exact sq_sum_le_card_mul_sum_sq_real E (fun p ↦ ((B_p p).card : ℝ))
  obtain ⟨p, hpE, hmax⟩ := E.exists_max_image (fun p ↦ (C_p p).card) hE_ne
  refine ⟨p, hpE, ?_⟩
  have hsum_Cp :
      ∑ q ∈ E, ((C_p q).card : ℝ) ≤ (E.card : ℝ) * ((C_p p).card : ℝ) := by
    have hnat : ∑ q ∈ E, (C_p q).card ≤ E.card * (C_p p).card := by
      simpa using Finset.sum_le_sum fun q hq ↦ hmax q hq
    exact_mod_cast hnat
  have hB_sq : κ ^ 2 * (Fintype.card X : ℝ) ^ 8 ≤ (B.card : ℝ) ^ 2 := by
    have hmul := mul_le_mul hB_lower hB_lower
      (mul_nonneg hκ.le (pow_nonneg hx_pos.le 4)) (Nat.cast_nonneg _)
    linarith only [hmul,
      (show (κ * (Fintype.card X : ℝ) ^ 4) * (κ * (Fintype.card X : ℝ) ^ 4) =
        κ ^ 2 * (Fintype.card X : ℝ) ^ 8 by ring),
      (show (B.card : ℝ) * (B.card : ℝ) = (B.card : ℝ) ^ 2 by ring)]
  have hE_sq : (E.card : ℝ) ^ 2 ≤ (Fintype.card X : ℝ) ^ 4 := by
    have hmul := mul_le_mul hE_le hE_le (Nat.cast_nonneg _) (pow_nonneg hx_pos.le 2)
    linarith only [hmul,
      (show (E.card : ℝ) * (E.card : ℝ) = (E.card : ℝ) ^ 2 by ring),
      (show (Fintype.card X : ℝ) ^ 2 * (Fintype.card X : ℝ) ^ 2 =
        (Fintype.card X : ℝ) ^ 4 by ring)]
  have hchain :
      γ * κ ^ 2 * (Fintype.card X : ℝ) ^ 8 ≤
        (Fintype.card X : ℝ) ^ 4 * ((C_p p).card : ℝ) := by
    calc
      γ * κ ^ 2 * (Fintype.card X : ℝ) ^ 8
          = γ * (κ ^ 2 * (Fintype.card X : ℝ) ^ 8) := by ring
      _ ≤ γ * (B.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hB_sq hγ.le
      _ ≤ γ * ((E.card : ℝ) * ∑ q ∈ E, ((B_p q).card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs hγ.le
      _ = (E.card : ℝ) * (γ * ∑ q ∈ E, ((B_p q).card : ℝ) ^ 2) := by ring
      _ ≤ (E.card : ℝ) * ∑ q ∈ E, ((C_p q).card : ℝ) :=
            mul_le_mul_of_nonneg_left havg hE_pos.le
      _ ≤ (E.card : ℝ) * ((E.card : ℝ) * ((C_p p).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_Cp hE_pos.le
      _ = (E.card : ℝ) ^ 2 * ((C_p p).card : ℝ) := by ring
      _ ≤ (Fintype.card X : ℝ) ^ 4 * ((C_p p).card : ℝ) :=
            mul_le_mul_of_nonneg_right hE_sq (Nat.cast_nonneg _)
  apply (mul_le_mul_iff_right₀ (pow_pos hx_pos 4)).mp
  linarith only [hchain,
    (show γ * κ ^ 2 * (Fintype.card X : ℝ) ^ 4 * (Fintype.card X : ℝ) ^ 4 =
      γ * κ ^ 2 * (Fintype.card X : ℝ) ^ 8 by ring),
    (show ((C_p p).card : ℝ) * (Fintype.card X : ℝ) ^ 4 =
      (Fintype.card X : ℝ) ^ 4 * ((C_p p).card : ℝ) by ring)]

/-- Quantitative collision-fiber bound at a single pivot edge `p`: summing
Cauchy–Schwarz over all defect fibers of `e ↦ d (p, e)` on `B_p` converts
edge-pivot collisions into unit-defect four-cycles anchored at `p.1`. -/
theorem pivot_collisions_le_vertex_unit_fiber {X G : Type*} [Fintype X] [CommGroup G]
    (E : Finset (X × X)) (g : X × X → G) (p : X × X)
    (B : Finset ((X × X) × (X × X)))
    (B_p : Finset (X × X))
    (C_p : Finset ((X × X) × (X × X)))
    (U : Finset ((X × X) × (X × X)))
    (hB : ∀ q, q ∈ B ↔ q ∈ E ×ˢ E ∧ q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
      (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
    (hBp : ∀ e, e ∈ B_p ↔ e ∈ E ∧ (p, e) ∈ B)
    (hCp : ∀ q, q ∈ C_p ↔ q ∈ B_p ×ˢ B_p ∧
      g p * g q.1 / (g (p.1, q.1.2) * g (q.1.1, p.2)) =
        g p * g q.2 / (g (p.1, q.2.2) * g (q.2.1, p.2)))
    (hU : ∀ q, q ∈ U ↔ q ∈ B ∧ q.1.1 = p.1 ∧
      g q.1 * g q.2 / (g (q.1.1, q.2.2) * g (q.2.1, q.1.2)) = 1) :
    (C_p.card : ℝ) ≤ (Fintype.card X : ℝ) * ((U.card : ℝ) + (B_p.card : ℝ)) := by
  let f : X × X → G := fun e ↦ g p * g e / (g (p.1, e.2) * g (e.1, p.2))
  let F : G → Finset (X × X) := fun t ↦ B_p.filter (fun e ↦ f e = t)
  have hCp_eq : C_p = (B_p ×ˢ B_p).filter (fun q ↦ f q.1 = f q.2) := by
    ext q
    simpa only [Finset.mem_filter, f] using hCp q
  have hcoll : (C_p.card : ℝ) = ∑ t ∈ B_p.image f, ((F t).card : ℝ) ^ 2 := by
    rw [hCp_eq, card_collisions_eq_sum_fiber_sq B_p f]
    push_cast
    rfl
  have hfib_sum : ∑ t ∈ B_p.image f, ((F t).card : ℝ) = (B_p.card : ℝ) := by
    have hbi : B_p = (B_p.image f).biUnion F := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_image, F, Finset.mem_filter]
      constructor
      · intro he
        exact ⟨f e, ⟨e, he, rfl⟩, he, rfl⟩
      · rintro ⟨_, _, he, _⟩
        exact he
    have hnat : B_p.card = ∑ t ∈ B_p.image f, (F t).card := by
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro e h₁ h₂
      simp only [F, Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
    rw [hnat]
    push_cast
    rfl
  let R := (B_p ×ˢ B_p).filter (fun q ↦ q.1.1 = q.2.1 ∧ f q.1 = f q.2 ∧ q.1 ≠ q.2)
  have hoff_sum :
      ∑ t ∈ B_p.image f,
        (((F t ×ˢ F t).filter (fun q ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2)).card : ℝ) =
          (R.card : ℝ) := by
    have hbi :
        R = (B_p.image f).biUnion
          (fun t ↦ (F t ×ˢ F t).filter (fun q ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2)) := by
      ext ⟨e₁, e₂⟩
      simp only [R, F, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨he₁, he₂⟩, hrow, hfeq, hne⟩
        exact ⟨f e₁, ⟨e₁, he₁, rfl⟩, ⟨⟨he₁, rfl⟩, ⟨he₂, hfeq.symm⟩⟩, hrow, hne⟩
      · rintro ⟨t, _, ⟨⟨he₁, rfl⟩, ⟨he₂, hf₂⟩⟩, hrow, hne⟩
        exact ⟨⟨he₁, he₂⟩, hrow, hf₂.symm, hne⟩
    have hnat :
        R.card =
          ∑ t ∈ B_p.image f,
            ((F t ×ˢ F t).filter (fun q ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2)).card := by
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro ⟨e₁, e₂⟩ h₁ h₂
      simp only [F, Finset.mem_filter, Finset.mem_product] at h₁ h₂
      exact hne (h₁.1.1.2.symm.trans h₂.1.1.2)
    rw [hnat]
    push_cast
    rfl
  have hR_le_U : R.card ≤ U.card := by
    let ψ : (X × X) × (X × X) → (X × X) × (X × X) :=
      fun q ↦ ((p.1, q.1.2), (q.1.1, q.2.2))
    refine Finset.card_le_card_of_injOn ψ ?_ ?_
    · intro ⟨⟨x₁, z₁⟩, ⟨x₂, z₂⟩⟩ hq
      simp only [R, f, ψ, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
      rcases hq with ⟨⟨he₁, he₂⟩, hrow, hfeq, hne⟩
      have h1 := (hBp (x₁, z₁)).mp he₁
      have h2 := (hBp (x₂, z₂)).mp he₂
      have hB1 := (hB (p, (x₁, z₁))).mp h1.2
      have hB2 := (hB (p, (x₂, z₂))).mp h2.2
      subst x₂
      have hz_ne : z₁ ≠ z₂ := fun hz ↦ hne (by subst hz; rfl)
      have hd1 :
          g (p.1, z₁) * g (x₁, z₂) / (g (p.1, z₂) * g (x₁, z₁)) = 1 :=
        defect_one_of_same_row_pivot_eq g p x₁ z₁ z₂ hfeq
      have hmemB : ((p.1, z₁), (x₁, z₂)) ∈ B := by
        refine (hB ((p.1, z₁), (x₁, z₂))).mpr ?_
        exact ⟨Finset.mem_product.mpr ⟨hB1.2.2.2.1, h2.1⟩,
          hB1.2.1, hz_ne, hB2.2.2.2.1, h1.1⟩
      exact (hU ((p.1, z₁), (x₁, z₂))).mpr ⟨hmemB, rfl, hd1⟩
    · intro ⟨e₁, e₂⟩ h₁ ⟨e₁', e₂'⟩ h₂ hψ
      simp only [R, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      have hrow₁ : e₁.1 = e₂.1 := h₁.2.1
      have hrow₂ : e₁'.1 = e₂'.1 := h₂.2.1
      have h12 : e₁.2 = e₁'.2 := congrArg (fun q ↦ q.1.2) hψ
      have h11 : e₁.1 = e₁'.1 := congrArg (fun q ↦ q.2.1) hψ
      have h22 : e₂.2 = e₂'.2 := congrArg (fun q ↦ q.2.2) hψ
      have h21 : e₂.1 = e₂'.1 := hrow₁.symm.trans (h11.trans hrow₂)
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  have hsum_le :
      ∑ t ∈ B_p.image f, ((F t).card : ℝ) ^ 2 ≤
        (Fintype.card X : ℝ) * ((R.card : ℝ) + (B_p.card : ℝ)) := by
    calc
      ∑ t ∈ B_p.image f, ((F t).card : ℝ) ^ 2
          ≤ ∑ t ∈ B_p.image f,
              (Fintype.card X : ℝ) *
                ((((F t ×ˢ F t).filter (fun q ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2)).card : ℝ) +
                  ((F t).card : ℝ)) :=
            Finset.sum_le_sum fun t _ ↦
              sq_card_le_fintype_mul_offdiag_add (F t) (fun e : X × X ↦ e.1)
                ((F t ×ˢ F t).filter (fun q ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2))
                (fun q ↦ by simp only [Finset.mem_filter])
      _ = (Fintype.card X : ℝ) *
            ((∑ t ∈ B_p.image f,
                (((F t ×ˢ F t).filter (fun q ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2)).card : ℝ)) +
              ∑ t ∈ B_p.image f, ((F t).card : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (Fintype.card X : ℝ) * ((R.card : ℝ) + (B_p.card : ℝ)) := by
            rw [hoff_sum, hfib_sum]
  calc
    (C_p.card : ℝ) = ∑ t ∈ B_p.image f, ((F t).card : ℝ) ^ 2 := hcoll
    _ ≤ (Fintype.card X : ℝ) * ((R.card : ℝ) + (B_p.card : ℝ)) := hsum_le
    _ ≤ (Fintype.card X : ℝ) * ((U.card : ℝ) + (B_p.card : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (by exact_mod_cast hR_le_U) le_rfl)
            (Nat.cast_nonneg _)

/-- Quantitative fiber bound at a single vertex pivot `x₀`: any defect fiber
`U = {q ∈ B : q.1.1 = x₀ ∧ d q = t}` yields global unit-defect four-cycles in
`B` via Cauchy–Schwarz over shared right-endpoint pairs `(q.1.2, q.2.2)`. -/
theorem vertex_fiber_sq_le_global_unit_fiber {X G : Type*} [Fintype X] [CommGroup G]
    (E : Finset (X × X)) (g : X × X → G) (x₀ : X) (t : G)
    (B : Finset ((X × X) × (X × X)))
    (U : Finset ((X × X) × (X × X)))
    (B₁ : Finset ((X × X) × (X × X)))
    (hB : ∀ q, q ∈ B ↔ q ∈ E ×ˢ E ∧ q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
      (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
    (hU : ∀ q, q ∈ U ↔ q ∈ B ∧ q.1.1 = x₀ ∧
      g q.1 * g q.2 / (g (q.1.1, q.2.2) * g (q.2.1, q.1.2)) = t)
    (hB₁ : ∀ q, q ∈ B₁ ↔ q ∈ B ∧
      g q.1 * g q.2 / (g (q.1.1, q.2.2) * g (q.2.1, q.1.2)) = 1) :
    (U.card : ℝ) ^ 2 ≤ (Fintype.card X : ℝ) ^ 2 * ((B₁.card : ℝ) + (U.card : ℝ)) := by
  let k : (X × X) × (X × X) → X × X := fun q ↦ (q.1.2, q.2.2)
  let Q := (U ×ˢ U).filter (fun r ↦ k r.1 = k r.2 ∧ r.1 ≠ r.2)
  have hQ_le_B₁ : Q.card ≤ B₁.card := by
    let φ : ((X × X) × (X × X)) × ((X × X) × (X × X)) → (X × X) × (X × X) :=
      fun r ↦ ((r.1.2.1, r.1.1.2), (r.2.2.1, r.2.2.2))
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro ⟨⟨⟨a₁, z₁⟩, ⟨x₁, z₂⟩⟩, ⟨⟨a₂, z₁'⟩, ⟨x₂, z₂'⟩⟩⟩ hr
      simp only [Q, k, φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Prod.mk.injEq] at hr ⊢
      rcases hr with ⟨⟨hu₁, hu₂⟩, ⟨hz1eq, hz2eq⟩, hne⟩
      rcases (hU ((a₁, z₁), (x₁, z₂))).mp hu₁ with ⟨hb₁, ha₁, hd₁⟩
      rcases (hU ((a₂, z₁'), (x₂, z₂'))).mp hu₂ with ⟨hb₂, ha₂, hd₂⟩
      rcases (hB ((a₁, z₁), (x₁, z₂))).mp hb₁ with ⟨h1E, _, hz12, _, h1d⟩
      rcases (hB ((a₂, z₁'), (x₂, z₂'))).mp hb₂ with ⟨h2E, _, _, _, h2d⟩
      have h1b : (x₁, z₂) ∈ E := (Finset.mem_product.mp h1E).2
      have h2b : (x₂, z₂') ∈ E := (Finset.mem_product.mp h2E).2
      dsimp only at ha₁ ha₂ hd₁ hd₂ hz12 h1d h2d
      subst a₁; subst a₂; subst z₁'; subst z₂'
      have hx_ne : x₁ ≠ x₂ := by
        intro hx
        subst x₂
        exact hne rfl
      have hd1 :
          g (x₁, z₁) * g (x₂, z₂) / (g (x₁, z₂) * g (x₂, z₁)) = 1 :=
        defect_one_of_vertex_pivot_eq g x₀ x₁ x₂ z₁ z₂ (hd₁.trans hd₂.symm)
      have hmemB : ((x₁, z₁), (x₂, z₂)) ∈ B := by
        refine (hB ((x₁, z₁), (x₂, z₂))).mpr ?_
        exact ⟨Finset.mem_product.mpr ⟨h1d, h2b⟩, hx_ne, hz12, h1b, h2d⟩
      exact (hB₁ ((x₁, z₁), (x₂, z₂))).mpr ⟨hmemB, hd1⟩
    · intro ⟨⟨⟨a₁, z₁⟩, ⟨x₁, z₂⟩⟩, ⟨⟨a₂, z₁'⟩, ⟨x₂, z₂'⟩⟩⟩ h₁
        ⟨⟨⟨b₁, w₁⟩, ⟨y₁, w₂⟩⟩, ⟨⟨b₂, w₁'⟩, ⟨y₂, w₂'⟩⟩⟩ h₂ hφ
      simp only [Q, k, φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Prod.mk.injEq] at h₁ h₂ hφ
      rcases h₁ with ⟨⟨hu₁, hu₂⟩, ⟨hz1, hz2⟩, _⟩
      rcases h₂ with ⟨⟨hv₁, hv₂⟩, ⟨hw1, hw2⟩, _⟩
      rcases (hU _).mp hu₁ with ⟨_, ha₁, _⟩
      rcases (hU _).mp hu₂ with ⟨_, ha₂, _⟩
      rcases (hU _).mp hv₁ with ⟨_, hb₁, _⟩
      rcases (hU _).mp hv₂ with ⟨_, hb₂, _⟩
      rcases hφ with ⟨⟨hx1, hzw1⟩, ⟨hx2, hzw2⟩⟩
      dsimp only at ha₁ ha₂ hb₁ hb₂
      simp only [ha₁, ha₂, hb₁, hb₂, ← hz1, hz2, ← hw1, hw2, hx1, hx2, hzw1, hzw2]
  have hcs := sq_card_le_fintype_mul_offdiag_add U k Q (fun q ↦ by simp only [Q, Finset.mem_filter])
  have hcard_prod : (Fintype.card (X × X) : ℝ) = (Fintype.card X : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, sq]
  rw [hcard_prod] at hcs
  have hQ_card : (Q.card : ℝ) ≤ (B₁.card : ℝ) := by exact_mod_cast hQ_le_B₁
  exact hcs.trans (mul_le_mul_of_nonneg_left (add_le_add hQ_card le_rfl) (sq_nonneg _))

/-- Combining pivot selection, collision-fiber cancellation at a pivot edge `p`,
and vertex-pivot cancellation at `p.1` converts average pivot-sharing defect
collisions into global defect collisions on `B`. -/
theorem global_collisions_of_avg {X G : Type*} [Fintype X] [CommGroup G]
    (E : Finset (X × X)) (g : X × X → G)
    (B : Finset ((X × X) × (X × X)))
    (B_p : X × X → Finset (X × X))
    (C_p : X × X → Finset ((X × X) × (X × X)))
    (D_coll : Finset (((X × X) × (X × X)) × ((X × X) × (X × X))))
    (κ γ : ℝ) (hκ : 0 < κ) (hγ : 0 < γ)
    (hX1 : 1 ≤ Fintype.card X)
    (hXceil : Nat.ceil (4 / (γ * κ ^ 2)) ≤ Fintype.card X)
    (hB : ∀ q, q ∈ B ↔ q ∈ E ×ˢ E ∧ q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
      (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
    (hBp : ∀ p e, e ∈ B_p p ↔ e ∈ E ∧ (p, e) ∈ B)
    (hCp : ∀ p q, q ∈ C_p p ↔ q ∈ B_p p ×ˢ B_p p ∧
      g p * g q.1 / (g (p.1, q.1.2) * g (q.1.1, p.2)) =
        g p * g q.2 / (g (p.1, q.2.2) * g (q.2.1, p.2)))
    (hD_coll : ∀ q₁ q₂, q₁ ∈ B → q₂ ∈ B →
      g q₁.1 * g q₁.2 / (g (q₁.1.1, q₁.2.2) * g (q₁.2.1, q₁.1.2)) = 1 →
      g q₂.1 * g q₂.2 / (g (q₂.1.1, q₂.2.2) * g (q₂.2.1, q₂.1.2)) = 1 →
      (q₁, q₂) ∈ D_coll)
    (hB_lower : κ * (Fintype.card X : ℝ) ^ 4 ≤ (B.card : ℝ))
    (havg :
      γ * (∑ p ∈ E, ((B_p p).card : ℝ) ^ 2) ≤
        ∑ p ∈ E, ((C_p p).card : ℝ)) :
    ((γ * κ ^ 2) ^ 4 / 64) * (B.card : ℝ) ^ 2 ≤ (D_coll.card : ℝ) := by
  let δ : ℝ := γ * κ ^ 2
  have hδ : 0 < δ := mul_pos hγ (pow_pos hκ 2)
  have hX_pos_nat : 0 < Fintype.card X := by omega
  have hn_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hX_pos_nat
  have hδn : 4 ≤ δ * (Fintype.card X : ℝ) := by
    have hdiv : 4 / δ ≤ (Fintype.card X : ℝ) :=
      (Nat.le_ceil (4 / δ)).trans (by exact_mod_cast hXceil)
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hdiv
  have hB_sub : B ⊆ E ×ˢ E := fun q hq ↦ ((hB q).mp hq).1
  obtain ⟨p, _, hp_coll⟩ :=
    exists_pivot_collisions_of_avg E B B_p C_p κ γ hκ hγ hX_pos_nat hB_sub hBp hB_lower havg
  let U := B.filter (fun q ↦ q.1.1 = p.1 ∧
    g q.1 * g q.2 / (g (q.1.1, q.2.2) * g (q.2.1, q.1.2)) = 1)
  let B₁ := B.filter (fun q ↦
    g q.1 * g q.2 / (g (q.1.1, q.2.2) * g (q.2.1, q.1.2)) = 1)
  have hU_mem : ∀ q, q ∈ U ↔ q ∈ B ∧ q.1.1 = p.1 ∧
      g q.1 * g q.2 / (g (q.1.1, q.2.2) * g (q.2.1, q.1.2)) = 1 := by
    intro q
    simp only [U, Finset.mem_filter]
  have hB₁_mem : ∀ q, q ∈ B₁ ↔ q ∈ B ∧
      g q.1 * g q.2 / (g (q.1.1, q.2.2) * g (q.2.1, q.1.2)) = 1 := by
    intro q
    simp only [B₁, Finset.mem_filter]
  have hstep1 :
      ((C_p p).card : ℝ) ≤ (Fintype.card X : ℝ) * ((U.card : ℝ) + ((B_p p).card : ℝ)) :=
    pivot_collisions_le_vertex_unit_fiber E g p B (B_p p) (C_p p) U hB (hBp p) (hCp p) hU_mem
  have hstep2 : (U.card : ℝ) ^ 2 ≤ (Fintype.card X : ℝ) ^ 2 * ((B₁.card : ℝ) + (U.card : ℝ)) :=
    vertex_fiber_sq_le_global_unit_fiber E g p.1 1 B U B₁ hB hU_mem hB₁_mem
  have hBp_le : ((B_p p).card : ℝ) ≤ (Fintype.card X : ℝ) ^ 2 := by
    have hnat : (B_p p).card ≤ Fintype.card X ^ 2 := by
      calc
        (B_p p).card ≤ Fintype.card (X × X) := Finset.card_le_univ (B_p p)
        _ = Fintype.card X ^ 2 := by rw [Fintype.card_prod, sq]
    exact_mod_cast hnat
  have hB_le : (B.card : ℝ) ≤ (Fintype.card X : ℝ) ^ 4 := by
    have hnat : B.card ≤ Fintype.card X ^ 4 := by
      calc
        B.card ≤ Fintype.card ((X × X) × (X × X)) := Finset.card_le_univ B
        _ = Fintype.card X ^ 4 := by
          rw [Fintype.card_prod, Fintype.card_prod]
          ring
    exact_mod_cast hnat
  have h3 : 2 * (Fintype.card X : ℝ) ^ 2 ≤ (δ / 2) * (Fintype.card X : ℝ) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hδn (sq_nonneg (Fintype.card X : ℝ))
    linarith only [hmul,
      (show δ * (Fintype.card X : ℝ) * (Fintype.card X : ℝ) ^ 2 =
        δ * (Fintype.card X : ℝ) ^ 3 by ring)]
  have hU_lower : (δ / 2) * (Fintype.card X : ℝ) ^ 3 ≤ (U.card : ℝ) := by
    have h1 :
        δ * (Fintype.card X : ℝ) ^ 4 ≤
          (Fintype.card X : ℝ) * ((U.card : ℝ) + (Fintype.card X : ℝ) ^ 2) := by
      calc
        δ * (Fintype.card X : ℝ) ^ 4 ≤ ((C_p p).card : ℝ) := hp_coll
        _ ≤ (Fintype.card X : ℝ) * ((U.card : ℝ) + ((B_p p).card : ℝ)) := hstep1
        _ ≤ (Fintype.card X : ℝ) * ((U.card : ℝ) + (Fintype.card X : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl hBp_le) hn_pos.le
    have h2 : δ * (Fintype.card X : ℝ) ^ 3 ≤ (U.card : ℝ) + (Fintype.card X : ℝ) ^ 2 := by
      apply (mul_le_mul_iff_right₀ hn_pos).mp
      linarith only [h1,
        (show δ * (Fintype.card X : ℝ) ^ 3 * (Fintype.card X : ℝ) =
          δ * (Fintype.card X : ℝ) ^ 4 by ring),
        (show ((U.card : ℝ) + (Fintype.card X : ℝ) ^ 2) * (Fintype.card X : ℝ) =
          (Fintype.card X : ℝ) * ((U.card : ℝ) + (Fintype.card X : ℝ) ^ 2) by ring)]
    linarith only [h2, h3, sq_nonneg (Fintype.card X : ℝ)]
  have hB₁_lower : (δ ^ 2 / 8) * (Fintype.card X : ℝ) ^ 4 ≤ (B₁.card : ℝ) := by
    have hU_ge_sq : 2 * (Fintype.card X : ℝ) ^ 2 ≤ (U.card : ℝ) := h3.trans hU_lower
    have hU_sq_ge : 2 * (Fintype.card X : ℝ) ^ 2 * (U.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
      simpa only [sq] using mul_le_mul_of_nonneg_right hU_ge_sq (Nat.cast_nonneg U.card)
    have hhalf : (U.card : ℝ) ^ 2 / 2 ≤ (Fintype.card X : ℝ) ^ 2 * (B₁.card : ℝ) := by
      linarith only [hstep2, hU_sq_ge,
        (show (Fintype.card X : ℝ) ^ 2 * ((B₁.card : ℝ) + (U.card : ℝ)) =
          (Fintype.card X : ℝ) ^ 2 * (B₁.card : ℝ) +
            (Fintype.card X : ℝ) ^ 2 * (U.card : ℝ) by ring)]
    have hδ_half_nonneg : 0 ≤ (δ / 2) * (Fintype.card X : ℝ) ^ 3 :=
      mul_nonneg (div_nonneg hδ.le (by norm_num)) (pow_nonneg hn_pos.le 3)
    have hsq_lower : ((δ / 2) * (Fintype.card X : ℝ) ^ 3) ^ 2 ≤ (U.card : ℝ) ^ 2 := by
      simpa only [sq] using mul_le_mul hU_lower hU_lower hδ_half_nonneg (Nat.cast_nonneg U.card)
    have h6 :
        (δ ^ 2 / 8) * (Fintype.card X : ℝ) ^ 6 ≤ (Fintype.card X : ℝ) ^ 2 * (B₁.card : ℝ) := by
      linarith only [hhalf, hsq_lower,
        (show ((δ / 2) * (Fintype.card X : ℝ) ^ 3) ^ 2 / 2 =
          (δ ^ 2 / 8) * (Fintype.card X : ℝ) ^ 6 by ring)]
    apply (mul_le_mul_iff_right₀ (pow_pos hn_pos 2)).mp
    linarith only [h6,
      (show (δ ^ 2 / 8) * (Fintype.card X : ℝ) ^ 4 * (Fintype.card X : ℝ) ^ 2 =
        (δ ^ 2 / 8) * (Fintype.card X : ℝ) ^ 6 by ring),
      (show (B₁.card : ℝ) * (Fintype.card X : ℝ) ^ 2 =
        (Fintype.card X : ℝ) ^ 2 * (B₁.card : ℝ) by ring)]
  have hB₁_coll : (B₁.card : ℝ) ^ 2 ≤ (D_coll.card : ℝ) := by
    have hsub : B₁ ×ˢ B₁ ⊆ D_coll := by
      intro ⟨q₁, q₂⟩ hq
      rcases Finset.mem_product.mp hq with ⟨hq₁, hq₂⟩
      rcases (hB₁_mem q₁).mp hq₁ with ⟨hb₁, hd₁⟩
      rcases (hB₁_mem q₂).mp hq₂ with ⟨hb₂, hd₂⟩
      exact hD_coll q₁ q₂ hb₁ hb₂ hd₁ hd₂
    have hnat : B₁.card ^ 2 ≤ D_coll.card := by
      calc
        B₁.card ^ 2 = (B₁ ×ˢ B₁).card := by rw [Finset.card_product, sq]
        _ ≤ D_coll.card := Finset.card_le_card hsub
    exact_mod_cast hnat
  have hB_sq_le : (B.card : ℝ) ^ 2 ≤ (Fintype.card X : ℝ) ^ 8 := by
    have hmul := mul_le_mul hB_le hB_le (Nat.cast_nonneg _) (pow_nonneg hn_pos.le 4)
    linarith only [hmul,
      (show (B.card : ℝ) * (B.card : ℝ) = (B.card : ℝ) ^ 2 by ring),
      (show (Fintype.card X : ℝ) ^ 4 * (Fintype.card X : ℝ) ^ 4 =
        (Fintype.card X : ℝ) ^ 8 by ring)]
  have hB₁_sq_lower : (δ ^ 4 / 64) * (Fintype.card X : ℝ) ^ 8 ≤ (B₁.card : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ (δ ^ 2 / 8) * (Fintype.card X : ℝ) ^ 4 :=
      mul_nonneg (div_nonneg (sq_nonneg δ) (by norm_num)) (pow_nonneg hn_pos.le 4)
    have hmul := mul_le_mul hB₁_lower hB₁_lower hnonneg (Nat.cast_nonneg B₁.card)
    linarith only [hmul,
      (show ((δ ^ 2 / 8) * (Fintype.card X : ℝ) ^ 4) *
          ((δ ^ 2 / 8) * (Fintype.card X : ℝ) ^ 4) =
        (δ ^ 4 / 64) * (Fintype.card X : ℝ) ^ 8 by ring),
      (show (B₁.card : ℝ) * (B₁.card : ℝ) = (B₁.card : ℝ) ^ 2 by ring)]
  have hcoeff_nonneg : 0 ≤ δ ^ 4 / 64 := div_nonneg (pow_nonneg hδ.le 4) (by norm_num)
  calc
    (δ ^ 4 / 64) * (B.card : ℝ) ^ 2
        ≤ (δ ^ 4 / 64) * (Fintype.card X : ℝ) ^ 8 :=
          mul_le_mul_of_nonneg_left hB_sq_le hcoeff_nonneg
    _ ≤ (B₁.card : ℝ) ^ 2 := hB₁_sq_lower
    _ ≤ (D_coll.card : ℝ) := hB₁_coll

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro hbox havg μ hμ
  obtain ⟨κ, hκ, N₁, hH₁⟩ := hbox μ hμ
  obtain ⟨γ, hγ, N₂, hH₂⟩ := havg μ hμ
  have hδ : 0 < γ * κ ^ 2 := mul_pos hγ (pow_pos hκ 2)
  refine ⟨(γ * κ ^ 2) ^ 4 / 64, div_pos (pow_pos hδ 4) (by norm_num),
    max (max N₁ N₂) (max 1 (Nat.ceil (4 / (γ * κ ^ 2)))), ?_⟩
  intro S hN hcap T g b hed hinj hpoints hcol hbary hdense E B d
  have hN₁ : N₁ ≤ S.card :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ S.card :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hS1 : 1 ≤ S.card :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hSceil : Nat.ceil (4 / (γ * κ ^ 2)) ≤ S.card :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hE_inj : (T : Set (S × S × S)).InjOn (fun e ↦ (e.1, e.2.2)) := by
    rintro ⟨x, y, z⟩ he ⟨u, v, w⟩ hf eq
    change (x, z) = (u, w) at eq
    cases eq
    rw [hed.inj₁ he hf]
  have hE_card : E.card = T.card := Finset.card_image_of_injOn hE_inj
  have hB_lower : κ * (Fintype.card S : ℝ) ^ 4 ≤ (B.card : ℝ) := by
    have hraw := hH₁ S (by simpa only [Fintype.card_coe] using hN₁) E
      (by simpa only [Fintype.card_coe, hE_card] using hdense)
    exact hraw.trans (by
      exact_mod_cast Finset.card_le_card (fun q hq ↦ Finset.mem_filter.mpr (Finset.mem_filter.mp hq)))
  let B' := (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
    (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E)
  let B_p : S × S → Finset (S × S) := fun p ↦ E.filter (fun e ↦ (p, e) ∈ B')
  let C_p : S × S → Finset ((S × S) × (S × S)) :=
    fun p ↦ (B_p p ×ˢ B_p p).filter (fun q ↦ d (p, q.1) = d (p, q.2))
  have havg_S :
      γ * (∑ p ∈ E, ((B_p p).card : ℝ) ^ 2) ≤ ∑ p ∈ E, ((C_p p).card : ℝ) :=
    hH₂ S hN₂ hcap T g b hed hinj hpoints hcol hbary hdense
  exact global_collisions_of_avg E g B B_p C_p
    ((B ×ˢ B).filter (fun p ↦ d p.1 = d p.2))
    κ γ hκ hγ
    (by simpa only [Fintype.card_coe] using hS1)
    (by simpa only [Fintype.card_coe] using hSceil)
    (fun q ↦ by simp only [B, Finset.mem_filter])
    (fun p e ↦ by simp only [B_p, B', B, Finset.mem_filter])
    (fun p q ↦ by simp only [C_p, d, Finset.mem_filter])
    (fun q₁ q₂ hq₁ hq₂ hd₁ hd₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, d]
      exact ⟨⟨hq₁, hq₂⟩, hd₁.trans hd₂.symm⟩)
    hB_lower
    havg_S

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3
