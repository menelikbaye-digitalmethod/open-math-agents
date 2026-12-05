import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H1.R3 of step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H1
-- Credit: @tsik2011-dev

/-!
# Pinned Base-Witness Extraction and Menelaus Algebraic Reduction

Reduces `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H1` (bounded-degree curve capture for
three-partite collinear-side triangles with a transversal) in two stages:

1. Unconditionally proves:
   - `heavy_base_pairs`: by fiberwise counting over `W1 × W2`, a cubic family `C ⊆ W1 × W2 × W3`
     of density `δ` contains at least `(δ / 2) * n^2` heavy base pairs `(a, b) ∈ W1 × W2`, each
     having at least `(δ / 2) * n` third vertices `c ∈ W3`.
   - `menelaus_algebraic_witness`: for any noncollinear triangle `(a, b, c) ∈ W1 × W2 × W3`
     across pairwise disjoint sets with transversal witnesses `x ∈ W1`, `y ∈ W2`, `z ∈ W3` on
     `bc`, `ac`, `ab` respectively, the `lineMap` parameters `(u, v, w)` all avoid `{0, 1}` and
     satisfy the Menelaus algebraic identity `w * u * (1 - v) + (1 - w) * (1 - u) * v = 0`.
2. Splits the remaining proof into:
   - `H1`: extracting a single pinned side witness `z ∈ W3` on `line[ℝ, a, b]` per heavy base pair
     using `NonCollinearFor 5`.
   - `H2`: bounded-degree curve capture for pinned algebraic Menelaus pencils.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

lemma noncollinear_det_ne_zero {a b c : ℝ²} (hab : a ≠ b) (hc : c ∉ line[ℝ, a, b]) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 := by
  intro hdet
  by_cases hx : b 0 - a 0 = 0
  · have hy : b 1 - a 1 ≠ 0 := by
      intro hy0
      apply hab
      ext i
      fin_cases i
      · exact sub_eq_zero.mp hx |>.symm
      · exact sub_eq_zero.mp hy0 |>.symm
    have hcx : c 0 - a 0 = 0 := by
      have hmul : (b 1 - a 1) * (c 0 - a 0) = 0 := by
        linear_combination -hdet + (c 1 - a 1) * hx
      exact (mul_eq_zero.mp hmul).resolve_left hy
    apply hc
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply_module]
      linear_combination -hcx + ((c 1 - a 1) / (b 1 - a 1)) * hx
    · simp [AffineMap.lineMap_apply_module]
      field_simp
      ring
  · apply hc
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply_module]
      field_simp
      ring
    · simp [AffineMap.lineMap_apply_module]
      field_simp
      linear_combination -hdet

lemma menelaus_algebraic_witness {W1 W2 W3 : Finset ℝ²}
    (d12 : Disjoint W1 W2) (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    {a x : W1} {b y : W2} {c z : W3}
    (hcol : (c : ℝ²) ∉ line[ℝ, (a : ℝ²), (b : ℝ²)])
    (hx : (x : ℝ²) ∈ line[ℝ, (b : ℝ²), (c : ℝ²)])
    (hy : (y : ℝ²) ∈ line[ℝ, (a : ℝ²), (c : ℝ²)])
    (hz : (z : ℝ²) ∈ line[ℝ, (a : ℝ²), (b : ℝ²)])
    (hxy : (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)]) :
    ∃ u v w : ℝ, u ≠ 0 ∧ u ≠ 1 ∧ v ≠ 0 ∧ v ≠ 1 ∧ w ≠ 0 ∧ w ≠ 1 ∧
      (x : ℝ²) = AffineMap.lineMap (b : ℝ²) (c : ℝ²) u ∧
      (y : ℝ²) = AffineMap.lineMap (a : ℝ²) (c : ℝ²) v ∧
      (z : ℝ²) = AffineMap.lineMap (a : ℝ²) (b : ℝ²) w ∧
      w * u * (1 - v) + (1 - w) * (1 - u) * v = 0 := by
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  obtain ⟨w, hw⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxy
  have hab : (a : ℝ²) ≠ (b : ℝ²) := fun eq =>
    Finset.disjoint_left.mp d12 a.property (eq ▸ b.property)
  have hdet := noncollinear_det_ne_zero hab hcol
  have hu0 : u ≠ 0 := by
    rintro rfl
    have hxb : (x : ℝ²) = (b : ℝ²) := by simpa using hu.symm
    exact Finset.disjoint_left.mp d12 x.property (hxb ▸ b.property)
  have hu1 : u ≠ 1 := by
    rintro rfl
    have hxc : (x : ℝ²) = (c : ℝ²) := by simpa using hu.symm
    exact Finset.disjoint_left.mp d13 x.property (hxc ▸ c.property)
  have hv0 : v ≠ 0 := by
    rintro rfl
    have hya : (y : ℝ²) = (a : ℝ²) := by simpa using hv.symm
    exact Finset.disjoint_left.mp d12 a.property (hya ▸ y.property)
  have hv1 : v ≠ 1 := by
    rintro rfl
    have hyc : (y : ℝ²) = (c : ℝ²) := by simpa using hv.symm
    exact Finset.disjoint_left.mp d23 y.property (hyc ▸ c.property)
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hza : (z : ℝ²) = (a : ℝ²) := by simpa using hw.symm
    exact Finset.disjoint_left.mp d13 a.property (hza ▸ z.property)
  have hw1 : w ≠ 1 := by
    rintro rfl
    have hzb : (z : ℝ²) = (b : ℝ²) := by simpa using hw.symm
    exact Finset.disjoint_left.mp d23 b.property (hzb ▸ z.property)
  have hcoord : ∀ i : Fin 2,
      (w - (1 - s) * (1 - u)) * ((b : ℝ²) i - (a : ℝ²) i) -
        ((1 - s) * u + s * v) * ((c : ℝ²) i - (a : ℝ²) i) = 0 := by
    intro i
    have hzi : (AffineMap.lineMap (x : ℝ²) (y : ℝ²) s) i =
        (AffineMap.lineMap (a : ℝ²) (b : ℝ²) w) i := by
      rw [hs, hw]
    have hxi : (x : ℝ²) i = (AffineMap.lineMap (b : ℝ²) (c : ℝ²) u) i := by rw [hu]
    have hyi : (y : ℝ²) i = (AffineMap.lineMap (a : ℝ²) (c : ℝ²) v) i := by rw [hv]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at hzi hxi hyi
    rw [hxi, hyi] at hzi
    linear_combination -hzi
  have h0 := hcoord 0
  have h1 := hcoord 1
  have hmul1 : (w - (1 - s) * (1 - u)) *
      (((b : ℝ²) 0 - (a : ℝ²) 0) * ((c : ℝ²) 1 - (a : ℝ²) 1) -
       ((b : ℝ²) 1 - (a : ℝ²) 1) * ((c : ℝ²) 0 - (a : ℝ²) 0)) = 0 := by
    linear_combination ((c : ℝ²) 1 - (a : ℝ²) 1) * h0 - ((c : ℝ²) 0 - (a : ℝ²) 0) * h1
  have hmul2 : ((1 - s) * u + s * v) *
      (((b : ℝ²) 0 - (a : ℝ²) 0) * ((c : ℝ²) 1 - (a : ℝ²) 1) -
       ((b : ℝ²) 1 - (a : ℝ²) 1) * ((c : ℝ²) 0 - (a : ℝ²) 0)) = 0 := by
    linear_combination ((b : ℝ²) 1 - (a : ℝ²) 1) * h0 - ((b : ℝ²) 0 - (a : ℝ²) 0) * h1
  have hw_eq : w - (1 - s) * (1 - u) = 0 := (mul_eq_zero.mp hmul1).resolve_right hdet
  have huv_eq : (1 - s) * u + s * v = 0 := (mul_eq_zero.mp hmul2).resolve_right hdet
  refine ⟨u, v, w, hu0, hu1, hv0, hv1, hw0, hw1, hu.symm, hv.symm, hw.symm, ?_⟩
  linear_combination (u * (1 - v) - (1 - u) * v) * hw_eq + (1 - u) * huv_eq

lemma heavy_base_pairs {W1 W2 W3 : Finset ℝ²} {C : Finset (W1 × W2 × W3)} {δ : ℝ}
    (hδ : 0 < δ) (hn : 1 ≤ (W1 ∪ W2 ∪ W3).card)
    (hdense : δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 ≤ C.card) :
    (δ / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤
      ((Finset.univ : Finset (W1 × W2)).filter (fun ab =>
        (δ / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
          ((Finset.univ : Finset W3).filter (fun c => (ab.1, ab.2, c) ∈ C)).card)).card := by
  let n : ℝ := (W1 ∪ W2 ∪ W3).card
  have hn0 : 0 < n := by
    dsimp [n]
    exact_mod_cast (by omega : 0 < (W1 ∪ W2 ∪ W3).card)
  let fib := fun ab : W1 × W2 =>
    (Finset.univ : Finset W3).filter (fun c => (ab.1, ab.2, c) ∈ C)
  let P := (Finset.univ : Finset (W1 × W2)).filter (fun ab => (δ / 2) * n ≤ ((fib ab).card : ℝ))
  have hmaps : Set.MapsTo (fun e : W1 × W2 × W3 => (e.1, e.2.1)) (C : Set (W1 × W2 × W3))
      ((Finset.univ : Finset (W1 × W2)) : Set (W1 × W2)) := fun _ _ => Finset.mem_univ _
  have hfibeq : ∀ ab : W1 × W2,
      (C.filter (fun e => (e.1, e.2.1) = ab)).card = (fib ab).card := by
    intro ab
    refine Finset.card_bij (fun e _ => e.2.2) (fun e he => ?_) (fun e₁ he₁ e₂ he₂ eq => ?_)
      (fun c hc => ?_)
    · obtain ⟨heC, heq⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases e with ⟨a, b, c⟩
      change (a, b) = ab at heq
      subst heq
      exact heC
    · obtain ⟨_, he₁q⟩ := Finset.mem_filter.mp he₁
      obtain ⟨_, he₂q⟩ := Finset.mem_filter.mp he₂
      rcases e₁ with ⟨a₁, b₁, c₁⟩
      rcases e₂ with ⟨a₂, b₂, c₂⟩
      change (a₁, b₁) = ab at he₁q
      change (a₂, b₂) = ab at he₂q
      change c₁ = c₂ at eq
      have h12 : (a₁, b₁) = (a₂, b₂) := he₁q.trans he₂q.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
      rw [eq]
    · obtain ⟨_, hcC⟩ := Finset.mem_filter.mp hc
      exact ⟨(ab.1, ab.2, c), Finset.mem_filter.mpr ⟨hcC, rfl⟩, rfl⟩
  have hsum : (∑ ab ∈ (Finset.univ : Finset (W1 × W2)), ((fib ab).card : ℝ)) = (C.card : ℝ) := by
    have hnat : (∑ ab ∈ (Finset.univ : Finset (W1 × W2)), (fib ab).card) = C.card := by
      calc
        _ = ∑ ab ∈ (Finset.univ : Finset (W1 × W2)), (C.filter (fun e => (e.1, e.2.1) = ab)).card :=
          Finset.sum_congr rfl fun ab _ => (hfibeq ab).symm
        _ = C.card := (Finset.card_eq_sum_card_fiberwise hmaps).symm
    exact_mod_cast hnat
  have hcap (ab : W1 × W2) : ((fib ab).card : ℝ) ≤ n := by
    have h1 : (fib ab).card ≤ Fintype.card W3 := Finset.card_le_univ _
    have h2 : Fintype.card W3 = W3.card := Fintype.card_coe W3
    have h3 : W3.card ≤ (W1 ∪ W2 ∪ W3).card := Finset.card_le_card Finset.subset_union_right
    dsimp [n]
    exact_mod_cast h1.trans (h2 ▸ h3)
  have huniv : ((Finset.univ : Finset (W1 × W2)).card : ℝ) ≤ n ^ 2 := by
    have hW1 : W1.card ≤ (W1 ∪ W2 ∪ W3).card :=
      Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)
    have hW2 : W2.card ≤ (W1 ∪ W2 ∪ W3).card :=
      Finset.card_le_card (Finset.subset_union_right.trans Finset.subset_union_left)
    have hc : (Finset.univ : Finset (W1 × W2)).card = W1.card * W2.card := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    have hle : W1.card * W2.card ≤ (W1 ∪ W2 ∪ W3).card ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hW1 hW2
    dsimp [n]
    exact_mod_cast hc ▸ hle
  have hPsum : (∑ ab ∈ P, ((fib ab).card : ℝ)) ≤ (P.card : ℝ) * n := by
    calc
      _ ≤ ∑ _ab ∈ P, n := Finset.sum_le_sum fun ab _ => hcap ab
      _ = _ := by simp
  have hlight : (∑ ab ∈ (Finset.univ : Finset (W1 × W2)) \ P, ((fib ab).card : ℝ)) ≤
      (δ / 2) * n ^ 3 := by
    calc
      _ ≤ ∑ _ab ∈ (Finset.univ : Finset (W1 × W2)) \ P, (δ / 2) * n := by
        apply Finset.sum_le_sum
        intro ab hab
        have hnot := (Finset.mem_sdiff.mp hab).2
        exact le_of_not_ge fun hge => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      _ = (((Finset.univ : Finset (W1 × W2)) \ P).card : ℝ) * ((δ / 2) * n) := by simp
      _ ≤ n ^ 2 * ((δ / 2) * n) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (half_pos hδ).le hn0.le)
        exact (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans huniv
      _ = (δ / 2) * n ^ 3 := by ring
  have hsplit := Finset.sum_sdiff (Finset.filter_subset (fun ab => (δ / 2) * n ≤ ((fib ab).card : ℝ))
    (Finset.univ : Finset (W1 × W2))) (f := fun ab => ((fib ab).card : ℝ))
  rw [hsum] at hsplit
  change δ * n ^ 3 ≤ (C.card : ℝ) at hdense
  have hmul : (δ / 2) * n ^ 2 * n ≤ (P.card : ℝ) * n := by
    nlinarith only [hsplit, hPsum, hlight, hdense]
  exact le_of_mul_le_mul_right hmul hn0

/-- Pinned base-witness extraction: for every heavy base pair `(a, b)`, `NonCollinearFor 5` leaves
at most two points of `W3` on `line[ℝ, a, b]`, so a single witness `z ∈ W3` serves at least half
the fiber. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ C : Finset (W1 × W2 × W3),
        ∀ P : Finset (W1 × W2), η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ P.card →
        (∀ ab ∈ P, η * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
          ((Finset.univ : Finset W3).filter (fun c => (ab.1, ab.2, c) ∈ C)).card) →
        (∀ e ∈ C, (e.2.2 : ℝ²) ∉ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
          ∃ x : W1, ∃ y : W2, ∃ z : W3,
            (x : ℝ²) ∈ line[ℝ, (e.2.1 : ℝ²), (e.2.2 : ℝ²)] ∧
            (y : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.2 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)]) →
        ∀ ab ∈ P, ∃ z : W3, (z : ℝ²) ∈ line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)] ∧
          ∃ S : Finset W3, (η / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ S.card ∧
            ∀ c ∈ S, (ab.1, ab.2, c) ∈ C ∧
              ∃ x : W1, ∃ y : W2,
                (x : ℝ²) ∈ line[ℝ, (ab.2 : ℝ²), (c : ℝ²)] ∧
                (y : ℝ²) ∈ line[ℝ, (ab.1 : ℝ²), (c : ℝ²)] ∧
                (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)]

/-- Bounded-degree curve capture for pinned algebraic Menelaus pencils. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ P : Finset (W1 × W2), η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ P.card →
        (∀ ab ∈ P, ∃ z : W3, ∃ w : ℝ, w ≠ 0 ∧ w ≠ 1 ∧
          (z : ℝ²) = AffineMap.lineMap (ab.1 : ℝ²) (ab.2 : ℝ²) w ∧
          ∃ S : Finset W3, (η / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ S.card ∧
            ∀ c ∈ S, (c : ℝ²) ∉ line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)] ∧
              ∃ x : W1, ∃ y : W2, ∃ u v : ℝ,
                u ≠ 0 ∧ u ≠ 1 ∧ v ≠ 0 ∧ v ≠ 1 ∧
                (x : ℝ²) = AffineMap.lineMap (ab.2 : ℝ²) (c : ℝ²) u ∧
                (y : ℝ²) = AffineMap.lineMap (ab.1 : ℝ²) (c : ℝ²) v ∧
                w * u * (1 - v) + (1 - w) * (1 - u) * v = 0) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 δ hδ
  have hη : 0 < δ / 2 := half_pos hδ
  obtain ⟨N₁, hN₁⟩ := h1 (δ / 2) hη
  obtain ⟨d, c, hc, N₂, hN₂⟩ := h2 (δ / 2) hη
  refine ⟨d, c, hc, max 1 (max N₁ N₂), ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hN hcap C hCdense hCprop
  have hn1 : 1 ≤ (W1 ∪ W2 ∪ W3).card := (le_max_left ..).trans hN
  have hN1 : N₁ ≤ (W1 ∪ W2 ∪ W3).card := ((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans hN
  have hN2 : N₂ ≤ (W1 ∪ W2 ∪ W3).card := ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans hN
  let P := (Finset.univ : Finset (W1 × W2)).filter (fun ab =>
    (δ / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
      ((Finset.univ : Finset W3).filter (fun c => (ab.1, ab.2, c) ∈ C)).card)
  have hPdense : (δ / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ P.card :=
    heavy_base_pairs hδ hn1 hCdense
  have hPfib : ∀ ab ∈ P, (δ / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
      ((Finset.univ : Finset W3).filter (fun c => (ab.1, ab.2, c) ∈ C)).card :=
    fun ab hab => (Finset.mem_filter.mp hab).2
  have hpin := hN₁ W1 W2 W3 hd12 hd13 hd23 hN1 hcap C P hPdense hPfib hCprop
  refine hN₂ W1 W2 W3 hd12 hd13 hd23 hN2 hcap P hPdense ?_
  intro ab hab
  obtain ⟨z, hzL, S, hScard, hSprop⟩ := hpin ab hab
  obtain ⟨w, hw⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hzL
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hza : (z : ℝ²) = (ab.1 : ℝ²) := by simpa using hw.symm
    exact Finset.disjoint_left.mp hd13 ab.1.property (hza ▸ z.property)
  have hw1 : w ≠ 1 := by
    rintro rfl
    have hzb : (z : ℝ²) = (ab.2 : ℝ²) := by simpa using hw.symm
    exact Finset.disjoint_left.mp hd23 ab.2.property (hzb ▸ z.property)
  refine ⟨z, w, hw0, hw1, hw.symm, S, hScard, ?_⟩
  intro c hcS
  obtain ⟨hcC, x, y, hx, hy, hxy⟩ := hSprop c hcS
  have hcnot : (c : ℝ²) ∉ line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)] := (hCprop _ hcC).1
  obtain ⟨u, v, w', hu0, hu1, hv0, hv1, _, _, hux, hvy, hwz, hmen⟩ :=
    menelaus_algebraic_witness hd12 hd13 hd23 hcnot hx hy hzL hxy
  have hww' : w = w' := by
    have hline : AffineMap.lineMap (ab.1 : ℝ²) (ab.2 : ℝ²) w =
        AffineMap.lineMap (ab.1 : ℝ²) (ab.2 : ℝ²) w' := hw.trans hwz
    have habne : (ab.1 : ℝ²) ≠ (ab.2 : ℝ²) := fun eq =>
      Finset.disjoint_left.mp hd12 ab.1.property (eq ▸ ab.2.property)
    by_contra hne
    have hsub : w - w' ≠ 0 := sub_ne_zero.mpr hne
    apply habne
    ext i
    have hi := congrArg (fun p : ℝ² => p i) hline
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    have hmul : (w - w') * ((ab.2 : ℝ²) i - (ab.1 : ℝ²) i) = 0 := by linear_combination hi
    have hd0 : (ab.2 : ℝ²) i - (ab.1 : ℝ²) i = 0 := (mul_eq_zero.mp hmul).resolve_left hsub
    exact (sub_eq_zero.mp hd0).symm
  refine ⟨hcnot, x, y, u, v, hu0, hu1, hv0, hv1, hux, hvy, hww' ▸ hmen⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3
