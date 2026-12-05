import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3

/-!
# Two energy estimates for affine triangle ratios

Write the first three colored points of a line as `x, y, z`, with
`z = (1 - t) • x + t • y`. The first estimate counts vanishing two-by-two
minors of the matrix of coefficients `t(y,z)`. Averaging over a corner gives
a dense family with `t(y,z) = P(y) / Q(z)`.

For the second estimate lift `y` to `(P(y), P(y) • y)` and lift `z` similarly
using `Q`. Their difference is `(d, d • x)`, where `d = Q(z) - P(y) ≠ 0`.
The restricted additive energy counts equal differences of lifts. Each such
pair belongs to the same pencil through `x`. Keeping the most frequent
difference on each pencil gives `Q(z) - P(y) = U(x)` on a dense subfamily.
The three point weights then cancel on every triangle, giving ratio one.
-/

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R3.H3.R1
-- Credit: @yuka30240

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1

open EuclideanGeometry Finset
open scoped Classical

/-- In a dense rainbow family, at least a positive multiple of `|S|⁴` ordered pairs
of opposite corners give a balanced rectangle. Unoccupied matrix entries are zero. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S V0 V1 V2 V3 : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    V0 ∪ V1 ∪ V2 ∪ V3 ⊆ S → [V0, V1, V2, V3].Pairwise Disjoint →
  ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (x y z : AffineSubspace ℝ ℝ² → ℝ²),
    ρ * (S.card : ℝ) ^ 2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      x L ∈ V0 ∧ x L ∈ L ∧ y L ∈ V1 ∧ y L ∈ L ∧ z L ∈ V2 ∧ z L ∈ L ∧
      (∃ w ∈ V3, w ∈ L) ∧ (x L) 0 ≠ (y L) 0) →
  ∀ b : ℝ² → ℝ² → ℝ,
    (∀ L ∈ A, z L = (1 - b (y L) (z L)) • x L + b (y L) (z L) • y L) →
    (∀ p q, (¬ ∃ L ∈ A, y L = p ∧ z L = q) → b p q = 0) →
    c * (S.card : ℝ) ^ 4 ≤
      ((∑ D ∈ A, (A.filter (fun L =>
        b (y L) (z L) * b (y D) (z D) = b (y L) (z D) * b (y D) (z L))).card : ℕ) : ℝ)

/-- If the weighted lifts have the prescribed secant directions, their restricted
additive energy on the selected lines is at least a positive multiple of `|S|³`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S V0 V1 V2 V3 : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    V0 ∪ V1 ∪ V2 ∪ V3 ⊆ S → [V0, V1, V2, V3].Pairwise Disjoint →
  ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (x y z : AffineSubspace ℝ ℝ² → ℝ²),
    ρ * (S.card : ℝ) ^ 2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      x L ∈ V0 ∧ x L ∈ L ∧ y L ∈ V1 ∧ y L ∈ L ∧ z L ∈ V2 ∧ z L ∈ L ∧
      (∃ w ∈ V3, w ∈ L) ∧ (x L) 0 ≠ (y L) 0) →
  ∀ P Q : ℝ² → ℝ,
    (∀ L ∈ A, P (y L) ≠ 0 ∧ Q (z L) ≠ 0 ∧ Q (z L) - P (y L) ≠ 0 ∧
      Q (z L) • z L - P (y L) • y L = (Q (z L) - P (y L)) • x L) →
    let diff := fun L : AffineSubspace ℝ ℝ² =>
      (Q (z L), Q (z L) • z L) - (P (y L), P (y L) • y L)
    c * (S.card : ℝ) ^ 3 ≤
      ((∑ L ∈ A, (A.filter (fun M => diff M = diff L)).card : ℕ) : ℝ)

/-- Averaging the rectangle count over its first corner preserves quadratic density. -/
lemma rectangle_fiber {ι : Type*} (A : Finset ι) (n : ℕ) (c : ℝ)
    (hn : 0 < n) (hc : 0 < c) (hsize : A.card ≤ n ^ 2) (count : ι → ℕ)
    (henergy : c * (n : ℝ) ^ 4 ≤ (∑ L ∈ A, count L : ℕ)) :
    ∃ D ∈ A, c * (n : ℝ) ^ 2 ≤ count D := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hne : A.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at henergy
    simp only [Finset.sum_empty, Nat.cast_zero] at henergy
    exact (not_lt_of_ge henergy) (by positivity)
  obtain ⟨D, hD, hmax⟩ := A.exists_max_image count hne
  have hsum : (∑ L ∈ A, count L) ≤ n ^ 2 * count D := calc
    _ ≤ ∑ _L ∈ A, count D := Finset.sum_le_sum hmax
    _ = A.card * count D := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hsize
  have he : c * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 * (count D : ℝ) :=
    henergy.trans (by exact_mod_cast hsum)
  refine ⟨D, hD, ?_⟩
  apply (le_of_mul_le_mul_right (a := (n : ℝ) ^ 2) _ (by positivity))
  calc
    c * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = c * (n : ℝ) ^ 4 := by ring
    _ ≤ _ := he
    _ = _ := mul_comm _ _

/-- Choosing one most frequent label per fiber retains at least the collision
count divided by the maximum fiber size. -/
lemma select_frequent {ι α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β] (A : Finset ι)
    (center : ι → α) (label : ι → β) (n : ℕ)
    (hsize : ∀ p, (A.filter (fun L => center L = p)).card ≤ n) :
    ∃ U : α → β,
      (∑ L ∈ A, (A.filter (fun M => center M = center L ∧ label M = label L)).card)
        ≤ n * (A.filter (fun L => label L = U (center L))).card := by
  classical
  let freq (p : α) (b : β) := (A.filter (fun L => center L = p ∧ label L = b)).card
  have best (p : α) : ∃ b : β, ∀ L ∈ A, center L = p → freq p (label L) ≤ freq p b := by
    by_cases h : (A.filter (fun L => center L = p)).Nonempty
    · obtain ⟨M, _, hM⟩ := Finset.exists_max_image _ (fun L => freq p (label L)) h
      exact ⟨label M, fun L hL hp => hM L (Finset.mem_filter.mpr ⟨hL, hp⟩)⟩
    · exact ⟨Classical.arbitrary β, fun L hL hp =>
        (h ⟨L, Finset.mem_filter.mpr ⟨hL, hp⟩⟩).elim⟩
  choose U hU using best
  let B := A.filter (fun L => label L = U (center L))
  let C := A.image center
  have hmap : ∀ L ∈ A, center L ∈ C := fun _ h => Finset.mem_image_of_mem _ h
  have hmapB : Set.MapsTo center (B : Set ι) (C : Set α) :=
    fun _ h => hmap _ (Finset.mem_filter.mp h).1
  have hfreq (p : α) : freq p (U p) = (B.filter (fun L => center L = p)).card := by
    apply congrArg Finset.card
    ext L
    simp only [B, Finset.mem_filter]
    constructor
    · rintro ⟨hL, hp, hb⟩
      exact ⟨⟨hL, hp.symm ▸ hb⟩, hp⟩
    · rintro ⟨⟨hL, hb⟩, hp⟩
      exact ⟨hL, hp, hp ▸ hb⟩
  refine ⟨U, ?_⟩
  change (∑ L ∈ A, freq (center L) (label L)) ≤ n * B.card
  calc
    _ ≤ ∑ L ∈ A, freq (center L) (U (center L)) :=
      Finset.sum_le_sum fun L hL => hU _ L hL rfl
    _ = ∑ p ∈ C, ∑ L ∈ A.filter (fun L => center L = p), freq (center L) (U (center L)) :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ p ∈ C, n * (B.filter (fun L => center L = p)).card := by
      apply Finset.sum_le_sum
      intro p _
      calc
        _ = ∑ _L ∈ A.filter (fun L => center L = p), freq p (U p) :=
          Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.mp hL).2]
        _ = (A.filter (fun L => center L = p)).card * freq p (U p) := by simp
        _ ≤ _ := by rw [hfreq]; exact Nat.mul_le_mul_right _ (hsize p)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise hmapB]
lemma choose_mark (A : Finset (AffineSubspace ℝ ℝ²)) (V : Finset ℝ²)
    (h : ∀ L ∈ A, (V.filter (fun p => p ∈ L)).card = 1) :
    ∃ f : AffineSubspace ℝ ℝ² → ℝ², ∀ L ∈ A,
      f L ∈ V ∧ f L ∈ L ∧ ∀ p ∈ V, p ∈ L → p = f L := by
  classical
  have pick (L : {L // L ∈ A}) : ∃ q : ℝ²,
      q ∈ V ∧ q ∈ L.val ∧ ∀ p ∈ V, p ∈ L.val → p = q := by
    obtain ⟨q, hq, hu⟩ :=
      OMA.R_Erdos101_erdos_101_R2_H1_R2.existsUnique_of_filter_card_eq_one (h L.val L.property)
    exact ⟨q, hq.1, hq.2, fun p hp hpL => hu p ⟨hp, hpL⟩⟩
  choose f hf using pick
  refine ⟨fun L => if hL : L ∈ A then f ⟨L, hL⟩ else 0, ?_⟩
  intro L hL
  simpa only [dif_pos hL] using hf ⟨L, hL⟩

lemma marks_ne {U V : Finset ℝ²} (hd : Disjoint U V) {u v : ℝ²}
    (hu : u ∈ U) (hv : v ∈ V) : u ≠ v := by
  rintro rfl
  exact Finset.disjoint_left.mp hd hu hv

/-- A pair of marks determines the line and hence its barycentric coefficient. -/
lemma coefficient_matrix {ι : Type*} (A : Finset ι) (x y z : ι → ℝ²)
    (hinj : ∀ L ∈ A, ∀ M ∈ A, y L = y M → z L = z M → L = M)
    (hpar : ∀ L ∈ A, ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ z L = (1 - t) • x L + t • y L) :
    ∃ b : ℝ² → ℝ² → ℝ,
      (∀ L ∈ A, b (y L) (z L) ≠ 0 ∧ b (y L) (z L) ≠ 1 ∧
        z L = (1 - b (y L) (z L)) • x L + b (y L) (z L) • y L) ∧
      ∀ p q, (¬ ∃ L ∈ A, y L = p ∧ z L = q) → b p q = 0 := by
  classical
  let t (L : ι) := if h : L ∈ A then (hpar L h).choose else 0
  let b (p q : ℝ²) := if h : ∃ L ∈ A, y L = p ∧ z L = q then t h.choose else 0
  refine ⟨b, ?_, fun p q h => by simp [b, h]⟩
  intro L hL
  have hex : ∃ M ∈ A, y M = y L ∧ z M = z L := ⟨L, hL, rfl, rfl⟩
  have heq := hinj _ hex.choose_spec.1 L hL hex.choose_spec.2.1 hex.choose_spec.2.2
  simpa only [b, dif_pos hex, heq, t, dif_pos hL] using (hpar L hL).choose_spec

/-- A balanced rectangle with a nonzero diagonal factors the weight at its
opposite corner. The same factorization yields the direction of the lifted secant. -/
lemma factor_corner {u v w t : ℝ} (ht : t ≠ 0) (ht1 : t ≠ 1) (hu : u ≠ 0)
    (hrect : t * u = v * w) {x y z : ℝ²} (hz : z = (1-t) • x + t • y) :
    v ≠ 0 ∧ u / w ≠ 0 ∧ u / w - v ≠ 0 ∧
    (u / w) * t = v ∧ (u / w) * (1-t) = u / w - v ∧
    (u / w) • z - v • y = (u / w - v) • x := by
  have hdiag : v * w ≠ 0 := hrect ▸ mul_ne_zero ht hu
  obtain ⟨hv, hw⟩ := mul_ne_zero_iff.mp hdiag
  have hq : u / w ≠ 0 := div_ne_zero hu hw
  have hqt : u / w * t = v := by
    field_simp [hw]
    linear_combination hrect
  have hqc : u / w * (1-t) = u / w - v := by linear_combination -hqt
  have hdiff : u / w - v ≠ 0 := hqc ▸ mul_ne_zero hq (sub_ne_zero.mpr ht1.symm)
  refine ⟨hv, hq, hdiff, hqt, hqc, ?_⟩
  rw [hz, smul_add, smul_smul, smul_smul, hqt, hqc, add_sub_cancel_right]

/-- Equal nonzero lifted differences have the same direction and scalar component. -/
lemma same_difference {d e : ℝ} {x y : ℝ²} (he : e ≠ 0)
    (h : (d, d • x) = (e, e • y)) : x = y ∧ d = e := by
  obtain ⟨rfl, hv⟩ := Prod.mk.inj h
  have hs : d • (x - y) = 0 := by rw [smul_sub, hv, sub_self]
  exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_left he), rfl⟩

lemma cancel_triangle {q r t₁ t₂ t₃ : ℝ} (hq : q ≠ 0)
    (h₁ : t₁ ≠ 1) (h₃ : t₃ ≠ 0)
    (ha : q * (1-t₂) = r * (1-t₁)) (hb : r * t₁ = q * t₃) :
    (1-t₂) * (t₁ / (1-t₁)) / t₃ = 1 := by
  have hc : (1-t₂) * t₁ = (1-t₁) * t₃ := by
    apply mul_left_cancel₀ hq
    linear_combination t₁ * ha + (1-t₁) * hb
  field_simp [sub_ne_zero.mpr h₁.symm, h₃]
  linear_combination hc

lemma dense_equal_differences {ι : Type*} (A : Finset ι) (x : ι → ℝ²) (d : ι → ℝ)
    (diff : ι → ℝ × ℝ²) (n : ℕ) (hn : 0 < n) (c : ℝ)
    (hsize : ∀ p, (A.filter (fun L => x L = p)).card ≤ n)
    (hdir : ∀ L ∈ A, d L ≠ 0 ∧ diff L = (d L, d L • x L))
    (henergy : c * (n : ℝ) ^ 3 ≤
      ((∑ L ∈ A, (A.filter (fun M => diff M = diff L)).card : ℕ) : ℝ)) :
    ∃ B ⊆ A, c * (n : ℝ) ^ 2 ≤ B.card ∧ ∃ U : ℝ² → ℝ, ∀ L ∈ B, d L = U (x L) := by
  classical
  obtain ⟨U, hU⟩ := select_frequent A x d n hsize
  let B := A.filter (fun L => d L = U (x L))
  have hcount : (∑ L ∈ A, (A.filter (fun M => diff M = diff L)).card) ≤ n * B.card := by
    refine le_trans (Finset.sum_le_sum ?_) hU
    intro L hL
    apply Finset.card_le_card
    intro M hM
    obtain ⟨hMA, heq⟩ := Finset.mem_filter.mp hM
    rw [(hdir M hMA).2, (hdir L hL).2] at heq
    exact Finset.mem_filter.mpr ⟨hMA, same_difference (hdir L hL).1 heq⟩
  have hreal : c * (n : ℝ) ^ 3 ≤ (n : ℝ) * B.card :=
    henergy.trans (by exact_mod_cast hcount)
  refine ⟨B, Finset.filter_subset _ _, ?_, U, fun L hL => (Finset.mem_filter.mp hL).2⟩
  apply le_of_mul_le_mul_right (a := (n : ℝ)) _ (by exact_mod_cast hn)
  calc
    c * (n : ℝ) ^ 2 * n = c * (n : ℝ) ^ 3 := by ring
    _ ≤ _ := hreal
    _ = _ := mul_comm _ _

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3.H3 := by
  classical
  intro hrectangles hsecants hinccap _ ρ hρ
  obtain ⟨c, hc, N₁, hr⟩ := hrectangles ρ hρ
  obtain ⟨η, hη, N₂, hs⟩ := hsecants c hc
  refine ⟨1, η, hη, max 1 (max N₁ N₂), ?_⟩
  intro S hN hcap V0 V1 V2 V3 h0 h1 h2 h3 h01 h02 h03 h12 h13 h23 A hAcard hA hnv
  have hn : 0 < S.card := by omega
  have hsub : V0 ∪ V1 ∪ V2 ∪ V3 ⊆ S := Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3
  have hdis : [V0, V1, V2, V3].Pairwise Disjoint := by
    simp [List.pairwise_cons, h01, h02, h03, h12, h13, h23]
  obtain ⟨x, hx⟩ := choose_mark A V0 (fun L hL => (hA L hL).2.1)
  obtain ⟨y, hy⟩ := choose_mark A V1 (fun L hL => (hA L hL).2.2.1)
  obtain ⟨z, hz⟩ := choose_mark A V2 (fun L hL => (hA L hL).2.2.2.1)
  have hgeometry (L) (hL : L ∈ A) :
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      x L ∈ V0 ∧ x L ∈ L ∧ y L ∈ V1 ∧ y L ∈ L ∧ z L ∈ V2 ∧ z L ∈ L ∧
      (∃ w ∈ V3, w ∈ L) ∧ (x L) 0 ≠ (y L) 0 := by
    obtain ⟨w, hw, _⟩ :=
      OMA.R_Erdos101_erdos_101_R2_H1_R2.existsUnique_of_filter_card_eq_one (hA L hL).2.2.2.2
    have hxL := hx L hL
    have hyL := hy L hL
    have hzL := hz L hL
    exact ⟨(hA L hL).1, hxL.1, hxL.2.1, hyL.1, hyL.2.1, hzL.1, hzL.2.1, ⟨w, hw⟩,
      hnv L hL _ (h0 hxL.1) _ (h1 hyL.1) hxL.2.1 hyL.2.1 (marks_ne h01 hxL.1 hyL.1)⟩
  have hpar (L) (hL : L ∈ A) :
      ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ z L = (1-t) • x L + t • y L := by
    apply OMA.R_Erdos101_erdos_101_R2_H1_R2.exists_affine_param
      (marks_ne h02 (hx L hL).1 (hz L hL).1) (marks_ne h12 (hy L hL).1 (hz L hL).1)
    rw [OMA.R_Erdos101_erdos_101_R2_H1_R2.line_eq_of_mem_linesWithPointsFor (hA L hL).1
      (hx L hL).2.1 (hy L hL).2.1 (marks_ne h01 (hx L hL).1 (hy L hL).1)]
    exact (hz L hL).2.1
  have hline (L) (hL : L ∈ A) : line[ℝ, y L, z L] = L :=
    OMA.R_Erdos101_erdos_101_R2_H1_R2.line_eq_of_mem_linesWithPointsFor (hA L hL).1
      (hy L hL).2.1 (hz L hL).2.1 (marks_ne h12 (hy L hL).1 (hz L hL).1)
  obtain ⟨b, hb, hbzero⟩ := coefficient_matrix A x y z (fun L hL M hM hyz hzz => by
    calc L = line[ℝ, y L, z L] := (hline L hL).symm
         _ = line[ℝ, y M, z M] := by rw [hyz, hzz]
         _ = M := hline M hM) hpar
  have hsize : A.card ≤ S.card ^ 2 := by
    have hfilter : A.filter (fun L => ∃ p ∈ S, p ∈ L) = A :=
      Finset.filter_eq_self.mpr fun L hL => ⟨x L, h0 (hx L hL).1, (hx L hL).2.1⟩
    simpa only [hfilter, pow_two] using hinccap S S A (fun L hL => (hA L hL).1)
  have hrect := hr S V0 V1 V2 V3 (by omega) hcap hsub hdis A x y z hAcard
    hgeometry b (fun L hL => (hb L hL).2.2) hbzero
  obtain ⟨D, hD, hdense⟩ := rectangle_fiber A S.card c hn hc hsize _ hrect
  let C := A.filter (fun L =>
    b (y L) (z L) * b (y D) (z D) = b (y L) (z D) * b (y D) (z L))
  have hCA : C ⊆ A := Finset.filter_subset _ _
  let P := fun p => b p (z D)
  let Q := fun q => b (y D) (z D) / b (y D) q
  let d := fun L => Q (z L) - P (y L)
  let diff := fun L => (Q (z L), Q (z L) • z L) - (P (y L), P (y L) • y L)
  have hfactor (L) (hL : L ∈ C) :
      P (y L) ≠ 0 ∧ Q (z L) ≠ 0 ∧ d L ≠ 0 ∧
      Q (z L) * b (y L) (z L) = P (y L) ∧
      Q (z L) * (1 - b (y L) (z L)) = d L ∧
      Q (z L) • z L - P (y L) • y L = d L • x L := by
    obtain ⟨ht, ht1, he⟩ := hb L (hCA hL)
    exact factor_corner ht ht1 (hb D hD).1 (Finset.mem_filter.mp hL).2 he
  have henergy := hs S V0 V1 V2 V3 (by omega) hcap hsub hdis C x y z hdense
    (fun L hL => hgeometry L (hCA hL)) P Q (fun L hL => by
      obtain ⟨hp, hq, hd, _, _, hv⟩ := hfactor L hL
      exact ⟨hp, hq, hd, hv⟩)
  have hdegree (p : ℝ²) : (C.filter (fun L => x L = p)).card ≤ S.card := by
    calc
      _ ≤ (C.filter (fun L => ∃ q ∈ ({p} : Finset ℝ²), q ∈ L)).card := by
        apply Finset.card_le_card
        intro L hL
        obtain ⟨hLC, hp⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_filter.mpr ⟨hLC, p, by simp, hp ▸ (hx L (hCA hLC)).2.1⟩
      _ ≤ _ := by simpa using hinccap S {p} C (fun L hL => (hA L (hCA hL)).1)
  obtain ⟨B, hBC, hBcard, U, hU⟩ := dense_equal_differences C x d diff S.card hn η hdegree
    (fun L hL => ⟨(hfactor L hL).2.2.1, Prod.ext rfl (hfactor L hL).2.2.2.2.2⟩) henergy
  have hBA := hBC.trans hCA
  refine ⟨B, hBA, hBcard, {1}, by simp, ?_⟩
  intro L1 hL1 L2 hL2 L3 hL3 a ha v hv s hsp w1 hw1 w2 hw2 w3 hw3
    ha1 hv1 hw11 ha2 hw22 hs2 hw33 hv3 hs3 t1 t2 t3 ht1 ht2 ht3
  have normalized (L) (hL : L ∈ B) {i j k : ℝ²} (hi : i ∈ V0) (hj : j ∈ V1)
      (hk : k ∈ V2) (hiL : i ∈ L) (hjL : j ∈ L) (hkL : k ∈ L)
      {t : ℝ} (ht : k = (1-t) • i + t • j) :
      Q k ≠ 0 ∧ t ≠ 0 ∧ t ≠ 1 ∧ Q k * t = P j ∧ Q k * (1-t) = U i := by
    have hLA := hBA hL
    obtain rfl := (hx L hLA).2.2 i hi hiL
    obtain rfl := (hy L hLA).2.2 j hj hjL
    obtain rfl := (hz L hLA).2.2 k hk hkL
    obtain rfl := OMA.R_Erdos101_erdos_101_R2_H1_R2.affine_param_unique
      (marks_ne h01 hi hj) ht (hb L hLA).2.2
    obtain ⟨_, hq, _, hqt, hqc, _⟩ := hfactor L (hBC hL)
    exact ⟨hq, (hb L hLA).1, (hb L hLA).2.1, hqt, hqc.trans (hU L hL)⟩
  obtain ⟨_, _, hn1, hb1, hc1⟩ := normalized L1 hL1 ha hv hw1 ha1 hv1 hw11 ht1
  obtain ⟨hq, _, _, _, hc2⟩ := normalized L2 hL2 ha hw2 hsp ha2 hw22 hs2 ht2
  obtain ⟨_, hn3, _, hb3, _⟩ := normalized L3 hL3 hw3 hv hsp hw33 hv3 hs3 ht3
  exact ⟨1, by simp, (cancel_triangle hq hn1 hn3 (hc2.trans hc1.symm) (hb1.trans hb3.symm)).symm⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1
