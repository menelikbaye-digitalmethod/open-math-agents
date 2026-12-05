import OMAReductions.R_Erdos588_erdos_588_R1
import Mathlib

-- Credit: @carterleffen

/-!
# Bounded triangle ratios on collinear triples for arbitrary line caps

This file proves `OMA.R_Erdos588_erdos_588_R1.H2`: for every line cap `k + 1`,
every ratio bound `m`, and every density `ε > 0`, any linear (`ExplicitDisjoint`)
family of collinear triples on a large finite point set `S ⊆ ℝ²` with no `k + 1`
collinear points and at most `m` triangle-ratio values has size `< ε |S|²`.

The proof generalizes the four-point (`k = 4`) argument for Erdos 101 (by ubuwaits
and yves-pires) to all `k : ℕ`, including the vacuous edge cases `k = 0` and `k = 1`:

1. Fox-Sudakov pair dependent random choice and Markov pruning (`Erdos588.DRC`).
2. Superlinear difference growth for finite subsets of a real vector space with no
   `k + 1` collinear points (`Erdos588.DivisionRatios.unbounded_difference_growth`),
   via progression packing, translate growth, popular differences, and Plunnecke-Ruzsa.
3. Popular-difference bound and sparse restricted sums (`Erdos588.Popular` and
   `Erdos588.DivisionRatios.sparse_restricted_sums`).
4. Projective lift from `ℝ²` to `ℝ × ℝ²` preserving `NonCollinearFor (k + 1)`
   (`Erdos588.ProjectiveSums.lift_no_collinear` and `sparse_homogeneous_sums`).
5. Two-anchor triangle-removal reduction splitting a dense linear triple family into
   at most `m³` homogeneous-sum fibers (`Erdos588.Ceva.sparse_bounded_triangle_ratios`).
-/

open Finset

namespace Erdos588.DRC

open scoped Classical

/-- Pair dependent random choice (Fox-Sudakov): in a dense bipartite graph
`F ⊆ X × Y` of density at least `c`, there exists `U ⊆ X` of size at least
`(c / 2) |X|` such that at most `η |U|²` ordered pairs in `U × U` have common
neighborhood in `Y` smaller than `(η c² / 2) |Y|`. -/
theorem pair_drc {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (hX : X.Nonempty) (hY : Y.Nonempty)
    (F : Finset (α × β)) (hF : F ⊆ X ×ˢ Y)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hdense : c * (X.card : ℝ) * (Y.card : ℝ) ≤ (F.card : ℝ)) :
    ∃ U : Finset α, U ⊆ X ∧
      (c / 2) * (X.card : ℝ) ≤ (U.card : ℝ) ∧
      (((U ×ˢ U).filter fun p : α × α =>
        ((Y.filter fun y => (p.1, y) ∈ F ∧ (p.2, y) ∈ F).card : ℝ) <
          (η * c ^ 2 / 2) * (Y.card : ℝ)).card : ℝ) ≤
        η * (U.card : ℝ) ^ 2 := by
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  let nbr : β → Finset α := fun y => X.filter (fun x => (x, y) ∈ F)
  let codeg : α × α → ℕ := fun p => (Y.filter (fun y => (p.1, y) ∈ F ∧ (p.2, y) ∈ F)).card
  let τ : ℝ := (η * c ^ 2 / 2) * (Y.card : ℝ)
  let bad : Finset (α × α) := (X ×ˢ X).filter (fun p => (codeg p : ℝ) < τ)
  let badIn : β → Finset (α × α) := fun y => (nbr y ×ˢ nbr y).filter (fun p => (codeg p : ℝ) < τ)
  have hsum_nbr : ∑ y ∈ Y, ((nbr y).card : ℝ) = (F.card : ℝ) := by
    have hnat : F.card = ∑ y ∈ Y, (nbr y).card := by
      have hF_eq : F = (X ×ˢ Y).filter (fun p => p ∈ F) := by
        ext p
        exact ⟨fun hp => mem_filter.mpr ⟨hF hp, hp⟩, fun hp => (mem_filter.mp hp).2⟩
      conv_lhs => rw [hF_eq]
      rw [card_eq_sum_ones, sum_filter, sum_product_right]
      refine sum_congr rfl fun y _ => ?_
      rw [card_eq_sum_ones, sum_filter]
    exact_mod_cast hnat.symm
  have hCS : (F.card : ℝ) ^ 2 ≤ (Y.card : ℝ) * ∑ y ∈ Y, ((nbr y).card : ℝ) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq Y (fun _ : β => (1 : ℝ)) (fun y => ((nbr y).card : ℝ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hsum_nbr] at h
    exact h
  have hsum_sq : c ^ 2 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ≤ ∑ y ∈ Y, ((nbr y).card : ℝ) ^ 2 := by
    have hsq : (c * (X.card : ℝ) * (Y.card : ℝ)) ^ 2 ≤ (F.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdense 2
    have hcomb := hsq.trans hCS
    have hrw : (c * (X.card : ℝ) * (Y.card : ℝ)) ^ 2 =
        (Y.card : ℝ) * (c ^ 2 * (X.card : ℝ) ^ 2 * (Y.card : ℝ)) := by ring
    rw [hrw] at hcomb
    exact le_of_mul_le_mul_left hcomb hYpos
  have hsum_bad : ∑ y ∈ Y, ((badIn y).card : ℝ) ≤
      (η * c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) := by
    have hswap : ∑ y ∈ Y, (badIn y).card = ∑ p ∈ bad, codeg p := by
      have hfiber : ∀ y ∈ Y, (badIn y).card =
          ∑ p ∈ bad, (if (p.1, y) ∈ F ∧ (p.2, y) ∈ F then 1 else 0) := by
        intro y _
        have heq : badIn y = bad.filter (fun p => (p.1, y) ∈ F ∧ (p.2, y) ∈ F) := by
          ext p
          simp only [badIn, bad, nbr, mem_filter, mem_product]
          tauto
        rw [heq, card_eq_sum_ones, sum_filter]
      rw [sum_congr rfl hfiber, sum_comm]
      refine sum_congr rfl fun p _ => ?_
      dsimp only [codeg]
      rw [card_eq_sum_ones, sum_filter]
    have hswapR : ∑ y ∈ Y, ((badIn y).card : ℝ) = ∑ p ∈ bad, (codeg p : ℝ) := by
      exact_mod_cast hswap
    rw [hswapR]
    have hbad_le : (bad.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by
      have h1 : bad.card ≤ (X ×ˢ X).card := card_le_card (filter_subset ..)
      rw [card_product, ← sq] at h1
      exact_mod_cast h1
    calc
      ∑ p ∈ bad, (codeg p : ℝ) ≤ ∑ _p ∈ bad, τ :=
        sum_le_sum fun p hp => le_of_lt (mem_filter.mp hp).2
      _ = (bad.card : ℝ) * τ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (X.card : ℝ) ^ 2 * τ := mul_le_mul_of_nonneg_right hbad_le (by positivity)
      _ = (η * c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) := by dsimp [τ]; ring
  let φ : β → ℝ := fun y => ((nbr y).card : ℝ) ^ 2 - (1 / η) * ((badIn y).card : ℝ)
  have hsum_φ : ∑ _y ∈ Y, (c ^ 2 / 2) * (X.card : ℝ) ^ 2 ≤ ∑ y ∈ Y, φ y := by
    rw [sum_const, nsmul_eq_mul]
    have hsplit : ∑ y ∈ Y, φ y =
        (∑ y ∈ Y, ((nbr y).card : ℝ) ^ 2) - (1 / η) * ∑ y ∈ Y, ((badIn y).card : ℝ) := by
      simp only [φ, sum_sub_distrib, mul_sum]
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left hsum_bad (show (0 : ℝ) ≤ 1 / η by positivity)
    have hcancel : (1 / η) * ((η * c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ)) =
        (c ^ 2 / 2) * (X.card : ℝ) ^ 2 * (Y.card : ℝ) := by field_simp
    rw [hcancel] at hmul
    linarith
  obtain ⟨y, _, hy⟩ := exists_le_of_sum_le hY hsum_φ
  refine ⟨nbr y, filter_subset .., ?_, ?_⟩
  · have hbad_nn : (0 : ℝ) ≤ (1 / η) * ((badIn y).card : ℝ) := by positivity
    have hsq_lb : ((c / 2) * (X.card : ℝ)) ^ 2 ≤ ((nbr y).card : ℝ) ^ 2 := by
      have : ((c / 2) * (X.card : ℝ)) ^ 2 ≤ (c ^ 2 / 2) * (X.card : ℝ) ^ 2 := by
        nlinarith [sq_nonneg c, sq_nonneg (X.card : ℝ)]
      linarith
    have h1 : (0 : ℝ) ≤ (c / 2) * (X.card : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ((nbr y).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hpos_lb : (0 : ℝ) ≤ (c ^ 2 / 2) * (X.card : ℝ) ^ 2 := by positivity
    have h1 : (1 / η) * ((badIn y).card : ℝ) ≤ ((nbr y).card : ℝ) ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hη.le
    have hcancel : η * ((1 / η) * ((badIn y).card : ℝ)) = ((badIn y).card : ℝ) := by field_simp
    rw [hcancel] at h2
    exact h2

/-- Markov pruning: if at most `κ |U|²` ordered pairs in `U × U` have low codegree,
then at least half the elements of `U` have at most `2 κ |U|` low-codegree partners. -/
theorem markov_prune {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (Y : Finset β) (F : Finset (α × β)) (τ κ : ℝ)
    (hκ : 0 < κ) (hU : (0 : ℝ) < (U.card : ℝ))
    (hbad : (((U ×ˢ U).filter fun p : α × α =>
        ((Y.filter fun y => (p.1, y) ∈ F ∧ (p.2, y) ∈ F).card : ℝ) < τ).card : ℝ)
      ≤ κ * (U.card : ℝ) ^ 2) :
    ∃ V : Finset α, V ⊆ U ∧
      (U.card : ℝ) / 2 ≤ (V.card : ℝ) ∧
      ∀ x ∈ V,
        ((U.filter fun z =>
          ((Y.filter fun y => (x, y) ∈ F ∧ (z, y) ∈ F).card : ℝ) < τ).card : ℝ)
          ≤ 2 * κ * (U.card : ℝ) := by
  let badOf : α → Finset α := fun x =>
    U.filter (fun z => ((Y.filter (fun y => (x, y) ∈ F ∧ (z, y) ∈ F)).card : ℝ) < τ)
  let V : Finset α := U.filter (fun x => ((badOf x).card : ℝ) ≤ 2 * κ * (U.card : ℝ))
  have hVU : V ⊆ U := filter_subset ..
  let badPairs : Finset (α × α) := (U ×ˢ U).filter (fun p =>
    ((Y.filter (fun y => (p.1, y) ∈ F ∧ (p.2, y) ∈ F)).card : ℝ) < τ)
  have hsum_eq : (badPairs.card : ℝ) = ∑ x ∈ U, ((badOf x).card : ℝ) := by
    have hnat : badPairs.card = ∑ x ∈ U, (badOf x).card := by
      rw [card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun x _ => ?_
      rw [card_eq_sum_ones, sum_filter]
    exact_mod_cast hnat
  have hsum_split : ∑ x ∈ U, ((badOf x).card : ℝ) =
      (∑ x ∈ V, ((badOf x).card : ℝ)) + ∑ x ∈ U \ V, ((badOf x).card : ℝ) := by
    rw [← sum_sdiff hVU, add_comm]
  have hdiff_lb : ((U \ V).card : ℝ) * (2 * κ * (U.card : ℝ)) ≤
      ∑ x ∈ U \ V, ((badOf x).card : ℝ) := by
    rw [show ((U \ V).card : ℝ) * (2 * κ * (U.card : ℝ)) =
        ∑ _x ∈ U \ V, (2 * κ * (U.card : ℝ)) from by rw [sum_const, nsmul_eq_mul]]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hxU, hxV⟩ := mem_sdiff.mp hx
    by_contra! hlt
    exact hxV (mem_filter.mpr ⟨hxU, hlt.le⟩)
  have hV_nn : (0 : ℝ) ≤ ∑ x ∈ V, ((badOf x).card : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hchain : ((U \ V).card : ℝ) * (2 * κ * (U.card : ℝ)) ≤
      ((U.card : ℝ) / 2) * (2 * κ * (U.card : ℝ)) := by
    calc
      ((U \ V).card : ℝ) * (2 * κ * (U.card : ℝ))
          ≤ ∑ x ∈ U \ V, ((badOf x).card : ℝ) := hdiff_lb
      _ ≤ ∑ x ∈ U, ((badOf x).card : ℝ) := by linarith
      _ = (badPairs.card : ℝ) := hsum_eq.symm
      _ ≤ κ * (U.card : ℝ) ^ 2 := hbad
      _ = ((U.card : ℝ) / 2) * (2 * κ * (U.card : ℝ)) := by ring
  have hdiff_le : ((U \ V).card : ℝ) ≤ (U.card : ℝ) / 2 :=
    le_of_mul_le_mul_right hchain (by positivity)
  have hcard_add : ((U \ V).card : ℝ) + (V.card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hVU
  exact ⟨V, hVU, by linarith, fun x hx => (mem_filter.mp hx).2⟩

end Erdos588.DRC

namespace Erdos588.DivisionRatios

open EuclideanGeometry
open scoped Classical Pointwise

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- No `k + 1` points of `S` lie on an affine line in the ambient real vector space. -/
abbrev NC (k : ℕ) (S : Set E) : Prop :=
  ∀ T : Set E, T ⊆ S → T.Finite → T.ncard = k + 1 → ¬ Collinear ℝ T

omit [DecidableEq E] in
private theorem card_le_k {k : ℕ} {A U : Finset E} (hA : NC k (A : Set E))
    (hU : U ⊆ A) (hline : Collinear ℝ (U : Set E)) : U.card ≤ k := by
  by_contra! h
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (show k + 1 ≤ U.card by omega)
  apply hA (T : Set E) (coe_subset.mpr (hT.trans hU)) T.finite_toSet
    (by simpa using hcard)
  exact Collinear.subset (coe_subset.mpr hT) hline

/-- A run of equally spaced points in `A + A` produces translates of `A` inside
`A + A + A` with fiber multiplicity at most `k`. -/
private theorem progression_packing {k : ℕ} {A : Finset E} (hA : NC k (A : Set E))
    {p d : E} (hd : d ≠ 0) {m : ℕ}
    (hprog : ∀ i < m, p + i • d ∈ A + A) :
    A.card * m ≤ (A + A + A).card * k := by
  classical
  let P := A ×ˢ range m
  let f : E × ℕ → E := fun t => (p + t.2 • d) + t.1
  have hmaps : (P : Set (E × ℕ)).MapsTo f (A + A + A : Finset E) := by
    intro t ht
    obtain ⟨ha, hi⟩ := mem_product.mp ht
    exact add_mem_add (hprog t.2 (mem_range.mp hi)) ha
  have hcount (z : E) : (P.filter (fun t => f t = z)).card ≤ k := by
    let T := P.filter (fun t => f t = z)
    have hinj : (T : Set (E × ℕ)).InjOn Prod.fst := by
      rintro ⟨a, i⟩ hi ⟨b, j⟩ hj hab
      change a = b at hab
      subst b
      have heq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      change p + i • d + a = p + j • d + a at heq
      have hsmul := add_left_cancel (add_right_cancel heq)
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at hsmul
      have hreal := (smul_left_injective ℝ hd) hsmul
      have hij : i = j := by exact_mod_cast hreal
      simp [hij]
    change T.card ≤ k
    rw [← card_image_of_injOn hinj]
    apply card_le_k hA
    · intro a ha
      obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
      exact (mem_product.mp (mem_filter.mp ht).1).1
    · rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨z - p, d, ?_⟩
      intro a ha
      obtain ⟨⟨b, i⟩, ht, rfl⟩ := mem_image.mp ha
      refine ⟨-(i : ℝ), ?_⟩
      have heq := (mem_filter.mp ht).2
      change p + i • d + b = z at heq
      change b = -(i : ℝ) • d + (z - p)
      rw [neg_smul, Nat.cast_smul_eq_nsmul, ← heq]
      abel
  calc
    A.card * m = P.card := by simp [P]
    _ = _ := card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _z ∈ A + A + A, k := sum_le_sum (fun z _ => hcount z)
    _ = _ := by simp

omit [Module ℝ E] in
/-- If every point of `Y` exits `Y` in fewer than `m` steps along `d`, then
translating `Y` by `d` increases its cardinality by at least `|Y| / m`. -/
private theorem translate_growth {Y : Finset E} {d : E} {m : ℕ}
    (hexit : ∀ y ∈ Y, ∃ j < m, y + j • d ∉ Y) :
    m * Y.card + Y.card ≤ m * (Y ∪ Y.image (· + d)).card := by
  classical
  let boundary := Y.image (· + d) \ Y
  have hfirst (y : E) (hy : y ∈ Y) :
      ∃ j < m, y + j • d ∈ boundary := by
    obtain ⟨j, hj, hout⟩ := hexit y hy
    let H : ∃ i : ℕ, y + i • d ∉ Y := ⟨j, hout⟩
    have hle : Nat.find H ≤ j := Nat.find_min' H hout
    have hnot := Nat.find_spec H
    refine ⟨Nat.find H, by omega, mem_sdiff.mpr ⟨?_, hnot⟩⟩
    generalize hr : Nat.find H = r at *
    cases r with
    | zero => simp_all
    | succ r =>
      have hprev : y + r • d ∈ Y := by
        by_contra hn
        have := Nat.find_min' H hn
        omega
      exact mem_image.mpr ⟨y + r • d, hprev, by simp [succ_nsmul, add_assoc]⟩
  have hsub : Y ⊆ (range m ×ˢ boundary).image (fun t : ℕ × E => t.2 - t.1 • d) := by
    intro y hy
    obtain ⟨j, hj, hz⟩ := hfirst y hy
    exact mem_image.mpr ⟨(j, y + j • d),
      mem_product.mpr ⟨mem_range.mpr hj, hz⟩, by simp⟩
  have hbound := (card_le_card hsub).trans card_image_le
  have hcard : (Y ∪ Y.image (· + d)).card = Y.card + boundary.card := by
    rw [← card_union_of_disjoint (disjoint_sdiff : Disjoint Y boundary)]
    exact congrArg card (union_sdiff_self_eq_union (s := Y) (t := Y.image (· + d))).symm
  rw [hcard, Nat.mul_add]
  simpa using hbound

omit [Module ℝ E] in
/-- A large subset `X ⊆ A` inside a set with small difference set has a popular
nonzero difference `d` whose translate overlaps `X` significantly. -/
private theorem popular_difference {A X : Finset E} {K R : ℕ} (hX : X ⊆ A)
    (hx : 2 ≤ X.card) (hr : A.card ≤ R * X.card)
    (hdiff : (A - A).card ≤ K * A.card) :
    ∃ d : E, d ≠ 0 ∧ A.card ≤ (2 * K * R ^ 2) * (X.filter (fun x => x + d ∈ X)).card := by
  classical
  let D := (A - A).erase 0
  let f : E × E → E := fun p => p.2 - p.1
  have hmaps : (X.offDiag : Set (E × E)).MapsTo f D := by
    intro p hp
    obtain ⟨hx₁, hx₂, hne⟩ := mem_offDiag.mp hp
    exact mem_erase.mpr ⟨sub_ne_zero.mpr hne.symm, sub_mem_sub (hX hx₂) (hX hx₁)⟩
  obtain ⟨a, b, ha, hb, hne⟩ := one_lt_card_iff.mp hx
  have hD : D.Nonempty := ⟨f (a, b), hmaps (mem_offDiag.mpr ⟨ha, hb, hne⟩)⟩
  let count := fun d : E => (X.filter (fun x => x + d ∈ X)).card
  obtain ⟨d, hd, hmax⟩ := exists_max_image D count hD
  refine ⟨d, (mem_erase.mp hd).1, ?_⟩
  have hfiber (e : E) :
      (X.offDiag.filter (fun p => f p = e)).card ≤ count e := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hp', he⟩ := mem_filter.mp hp
      obtain ⟨h₁, h₂, _⟩ := mem_offDiag.mp hp'
      exact mem_filter.mpr ⟨h₁, by simpa [← he, f, add_comm] using h₂⟩
    · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' he
      change x = x' at he
      subst x'
      have h := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      change y - x = y' - x at h
      exact Prod.ext rfl (sub_left_injective h)
  have hpairs : X.offDiag.card ≤ (K * A.card) * count d := calc
    _ = _ := card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _ ∈ D, count d := sum_le_sum (fun e he => (hfiber e).trans (hmax e he))
    _ = D.card * count d := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (erase_subset ..)).trans hdiff)
  have hx' : X.card * 2 ≤ X.card * X.card := Nat.mul_le_mul_left _ hx
  have h₀ : X.card * X.card ≤ 2 * X.offDiag.card := by rw [offDiag_card]; omega
  have hp : 0 < A.card := lt_of_lt_of_le (by omega : 0 < X.card) (card_le_card hX)
  apply Nat.le_of_mul_le_mul_left (a := A.card) _ hp
  change A.card * A.card ≤ A.card * (2 * K * R ^ 2 * count d)
  calc
    _ ≤ (R * X.card) * (R * X.card) := Nat.mul_le_mul hr hr
    _ = R ^ 2 * (X.card * X.card) := by ring
    _ ≤ R ^ 2 * (2 * ((K * A.card) * count d)) :=
      Nat.mul_le_mul_left _ (h₀.trans (Nat.mul_le_mul_left 2 hpairs))
    _ = _ := by ring

private theorem grow_translates (k K m : ℕ) (hm : k * K < m) (j : ℕ) :
    ∃ R N : ℕ, ∀ A : Finset E, N ≤ A.card →
      NC k (A : Set E) → (A - A).card ≤ K * A.card →
      (A + A + A).card ≤ K * A.card →
      ∃ X Y : Finset E, X ⊆ A ∧ A ⊆ Y ∧ A.card ≤ R * X.card ∧
        (∀ x ∈ X, ∀ y ∈ Y, x + y ∈ A + A) ∧ (m + j) * A.card ≤ m * Y.card := by
  classical
  induction j with
  | zero =>
    refine ⟨1, 1, fun A _ _ _ _ => ⟨A, A, by rfl, by rfl, by simp, ?_, by simp⟩⟩
    exact fun _ hx _ hy => add_mem_add hx hy
  | succ j ih =>
    obtain ⟨R, N, ih⟩ := ih
    refine ⟨2 * K * R ^ 2, max N (2 * R + 1), ?_⟩
    intro A hn hA hdiff htriple
    obtain ⟨X, Y, hX, hY, hsize, hsum, hgrowth⟩ :=
      ih A ((le_max_left ..).trans hn) hA hdiff htriple
    have hlarge := (le_max_right N (2 * R + 1)).trans hn
    have hx : 2 ≤ X.card := by
      by_contra! h
      have := Nat.mul_le_mul_left R (show X.card ≤ 1 by omega)
      omega
    obtain ⟨d, hd, hpop⟩ := popular_difference hX hx hsize hdiff
    let X' := X.filter (fun x => x + d ∈ X)
    let Y' := Y ∪ Y.image (· + d)
    have hg' : ∀ x ∈ X', ∀ y ∈ Y', x + y ∈ A + A := by
      intro x hmem y hy
      obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hmem
      rcases mem_union.mp hy with hy | hy
      · exact hsum x hx₁ y hy
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
        simpa [add_assoc, add_comm, add_left_comm] using hsum (x + d) hx₂ z hz
    refine ⟨X', Y', (filter_subset ..).trans hX, hY.trans subset_union_left,
      hpop, hg', ?_⟩
    obtain ⟨x, hxmem⟩ := card_pos.mp (show 0 < X.card by omega)
    have hexit : ∀ y ∈ Y, ∃ i < m, y + i • d ∉ Y := by
      intro y _hy
      by_contra! hall
      have hpack := progression_packing hA hd (p := x + y) (m := m) (fun i hi => by
        simpa [add_assoc] using hsum x hxmem (y + i • d) (hall i hi))
      have hl : A.card * m ≤ K * A.card * k := hpack.trans (Nat.mul_le_mul_right k htriple)
      have hp : 0 < A.card := by omega
      have hf : A.card * (k * K) < A.card * m := Nat.mul_lt_mul_of_pos_left hm hp
      have hcomm : K * A.card * k = A.card * (k * K) := by ring
      omega
    have hstep := translate_growth hexit
    change (m + j + 1) * A.card ≤ m * Y'.card
    calc
      _ = (m + j) * A.card + A.card := by ring
      _ ≤ m * Y.card + Y.card := Nat.add_le_add hgrowth (card_le_card hY)
      _ ≤ _ := hstep

/-- Bounded differences and bounded triple sums force `k + 1` collinear points
once the cardinality exceeds a bound depending only on `k` and `K`. -/
theorem unbounded_additive_growth (k K : ℕ) :
    ∃ N : ℕ, ∀ A : Finset E, N ≤ A.card → NC k (A : Set E) →
      (A - A).card ≤ K * A.card → K * A.card < (A + A + A).card := by
  classical
  let m := k * K + 1
  obtain ⟨R, N, h⟩ := grow_translates (E := E) k K m (by dsimp [m]; omega) (m * K + 1)
  refine ⟨max 1 N, ?_⟩
  intro A hn hcap hdiff
  by_contra! htriple
  have hp : 0 < A.card := (le_max_left 1 N).trans hn
  obtain ⟨X, Y, _, _, hx, hxy, hlarge⟩ := h A ((le_max_right ..).trans hn) hcap hdiff htriple
  have hxpos : X.Nonempty := by
    apply card_pos.mp
    by_contra! hzero
    rw [show X.card = 0 by omega, Nat.mul_zero] at hx
    omega
  obtain ⟨x, hx⟩ := hxpos
  have hY : Y.card ≤ (A + A).card :=
    card_le_card_of_injOn (x + ·) (hxy x hx) (add_right_injective x).injOn
  have h₂ : (A + A).card ≤ (A + A + A).card :=
    card_le_card_add_right (card_pos.mp hp)
  have hub : m * Y.card ≤ m * (K * A.card) := Nat.mul_le_mul_left m (hY.trans (h₂.trans htriple))
  have hstrict : m * K * A.card < (m + (m * K + 1)) * A.card :=
    Nat.mul_lt_mul_of_pos_right (show m * K < m + (m * K + 1) by omega) hp
  have hassoc : m * (K * A.card) = m * K * A.card := by ring
  omega

/-- The difference set has superlinear size, uniformly among all configurations
with at most `k` points on each line. -/
theorem unbounded_difference_growth (k K : ℕ) :
    ∃ N : ℕ, ∀ A : Finset E, N ≤ A.card → NC k (A : Set E) →
      K * A.card < (A - A).card := by
  classical
  obtain ⟨N, h⟩ := unbounded_additive_growth (E := E) k (K + K ^ 3)
  refine ⟨max 1 N, ?_⟩
  intro A hn hcap
  by_contra! hsmall
  have hp : 0 < A.card := (le_max_left 1 N).trans hn
  have hratio : ((A - A).card : ℚ≥0) / A.card ≤ K :=
    (div_le_iff₀ (show (0 : ℚ≥0) < A.card by exact_mod_cast hp)).mpr (by exact_mod_cast hsmall)
  have hpl := pluennecke_ruzsa_inequality_nsmul_sub (card_pos.mp hp) A 3
  have hq : (((3 : ℕ) • A).card : ℚ≥0) ≤ (K : ℚ≥0) ^ 3 * A.card :=
    hpl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio 3) (by positivity))
  have hnat : ((3 : ℕ) • A).card ≤ K ^ 3 * A.card := by exact_mod_cast hq
  rw [show (3 : ℕ) = 2 + 1 by decide, succ_nsmul, two_nsmul] at hnat
  have hlow := h A ((le_max_right ..).trans hn) hcap
    (hsmall.trans (Nat.mul_le_mul_right _ (Nat.le_add_right K (K ^ 3))))
  exact (not_lt_of_ge (hnat.trans (Nat.mul_le_mul_right _ (Nat.le_add_left (K ^ 3) K)))) hlow

end VectorSpace
end Erdos588.DivisionRatios

open scoped Pointwise Classical

namespace Erdos588.Popular

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def reps (S : Finset G) (d : G) : Finset (G × G) :=
  (S ×ˢ S).filter (fun p => p.1 - p.2 = d)

/-- Each ordered pair has just one difference, so differences with multiplicity
at least `m` account for at most `|S|²` pairs in total. -/
private theorem count_differences (S D : Finset G) (m : ℝ)
    (hm : ∀ d ∈ D, m ≤ ((reps S d).card : ℝ)) :
    (D.card : ℝ) * m ≤ (S.card : ℝ) ^ 2 := by
  calc
    (D.card : ℝ) * m = ∑ _d ∈ D, m := by simp
    _ ≤ ∑ d ∈ D, ((reps S d).card : ℝ) := sum_le_sum hm
    _ ≤ (S.card : ℝ) ^ 2 := by
      have h := sum_card_fiberwise_eq_card_filter (S ×ˢ S) D
        (fun p : G × G => p.1 - p.2)
      have h' := h.le.trans (card_filter_le ..)
      simp only [card_product, ← sq] at h'
      exact_mod_cast h'

/-- If every vertex in `V` has few low-codegree partners in `U`, then the
differences of `V` have many reps by pairs of popular differences of `C`. -/
theorem difference_bound (B C U V : Finset G) (τ : ℝ) (hτ : 0 < τ)
    (hgood : ∀ x ∈ V, ((U.filter (fun z =>
      ((B.filter (fun b => x + b ∈ C ∧ z + b ∈ C)).card : ℝ) < τ)).card : ℝ) ≤ (U.card : ℝ) / 4) :
    ((V - V).card : ℝ) * (U.card : ℝ) / 2 ≤ (((C.card : ℝ) ^ 2) / τ) ^ 2 := by
  let P := (C - C).filter (fun d => τ ≤ ((reps C d).card : ℝ))
  have hP : (P.card : ℝ) ≤ (C.card : ℝ) ^ 2 / τ :=
    (le_div_iff₀ hτ).mpr (count_differences C P τ (fun _ hd => (mem_filter.mp hd).2))
  let common (x z : G) := B.filter (fun b => x + b ∈ C ∧ z + b ∈ C)
  let bad (x : G) := U.filter (fun z => ((common x z).card : ℝ) < τ)
  have popular (x z : G) (hz : z ∈ U) (h : z ∉ bad x) : x - z ∈ P := by
    have hn : τ ≤ ((common x z).card : ℝ) :=
      le_of_not_gt (fun hlt => h (mem_filter.mpr ⟨hz, hlt⟩))
    have hmap : (common x z).card ≤ (reps C (x - z)).card := by
      apply card_le_card_of_injOn (fun b => (x + b, z + b))
      · intro b hb
        exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hb).2, by simp⟩
      · intro b _ c _ hbc
        exact add_left_cancel (congrArg Prod.fst hbc)
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (common x z).card by exact_mod_cast hτ.trans_le hn)
    obtain ⟨hb₁, hb₂⟩ := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨by simpa using sub_mem_sub hb₁ hb₂, hn.trans (by exact_mod_cast hmap)⟩
  have hmult (d : G) (hd : d ∈ V - V) : (U.card : ℝ) / 2 ≤ ((reps P d).card : ℝ) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    let W := U \ (bad x ∪ bad y)
    have hcover : U.card ≤ W.card + ((bad x).card + (bad y).card) :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_union_le ..) _)
    have hw : (U.card : ℝ) / 2 ≤ (W.card : ℝ) := by
      have hr : (U.card : ℝ) ≤ W.card + ((bad x).card + (bad y).card : ℝ) := by exact_mod_cast hcover
      have hx' : ((bad x).card : ℝ) ≤ (U.card : ℝ) / 4 := hgood x hx
      have hy' : ((bad y).card : ℝ) ≤ (U.card : ℝ) / 4 := hgood y hy
      linarith only [hr, hx', hy']
    have hinj : W.card ≤ (reps P (x - y)).card := by
      apply card_le_card_of_injOn (fun z => (x - z, y - z))
      · intro z hz
        obtain ⟨hu, hb⟩ := mem_sdiff.mp hz
        exact mem_filter.mpr ⟨mem_product.mpr
          ⟨popular x z hu (fun h => hb (mem_union_left _ h)),
           popular y z hu (fun h => hb (mem_union_right _ h))⟩, by simp⟩
      · intro z _ w _ h
        exact sub_right_injective (congrArg Prod.fst h)
    exact hw.trans (by exact_mod_cast hinj)
  calc
    ((V - V).card : ℝ) * (U.card : ℝ) / 2 = ((V - V).card : ℝ) * ((U.card : ℝ) / 2) := by ring
    _ ≤ (P.card : ℝ) ^ 2 := count_differences P (V - V) _ hmult
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hP 2

end Erdos588.Popular

namespace Erdos588.DivisionRatios

open scoped Classical Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Uniformly in three point sets of compatible sizes, a positive fraction of
all sums cannot land in the third set when the first set has no `k + 1` collinear. -/
theorem sparse_restricted_sums (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ A B C : Finset E, N ≤ A.card → B.card = A.card → C.card ≤ A.card →
      NC k (A : Set E) →
      (((A ×ˢ B).filter (fun p => p.1 + p.2 ∈ C)).card : ℝ) < ε * (A.card : ℝ) ^ 2 := by
  classical
  let c := min ε 1
  have hc : 0 < c := lt_min hε zero_lt_one
  obtain ⟨K, hK⟩ := exists_nat_gt (4096 / c ^ 6)
  obtain ⟨M, hM⟩ := unbounded_difference_growth (E := E) k K
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (M : ℝ) / c)
  refine ⟨max 1 N, ?_⟩
  intro A B C hn hB hC hA
  by_contra! hdense
  have ha : 0 < A.card := (le_max_left 1 N).trans hn
  have han : 0 < (A.card : ℝ) := by exact_mod_cast ha
  let F := (A ×ˢ B).filter (fun p => p.1 + p.2 ∈ C)
  have hF : c * (A.card : ℝ) * B.card ≤ F.card := by
    rw [hB, mul_assoc, ← sq]
    exact (mul_le_mul_of_nonneg_right (min_le_left ε 1) (sq_nonneg _)).trans hdense
  obtain ⟨U, hUA, hsize, hbad⟩ := Erdos588.DRC.pair_drc A B
    (card_pos.mp ha) (card_pos.mp (hB ▸ ha))
    F (filter_subset ..) hc (show (0 : ℝ) < 1 / 8 by norm_num) hF
  have hU : 0 < (U.card : ℝ) := lt_of_lt_of_le (by positivity) hsize
  let τ := ((1 / 8 : ℝ) * c ^ 2 / 2) * B.card
  have ht : τ = c ^ 2 * A.card / 16 := by dsimp [τ]; rw [hB]; ring
  have htpos : 0 < τ := by rw [ht]; positivity
  obtain ⟨V, hVU, hhalf, hgood⟩ := Erdos588.DRC.markov_prune
    U B F τ (1 / 8) (by norm_num) hU hbad
  have hV : c * A.card / 4 ≤ (V.card : ℝ) := by linarith
  have hUhalf : c * A.card / 4 ≤ (U.card : ℝ) / 2 := by linarith
  have hMV : M ≤ V.card := by
    have hNA : (N : ℝ) ≤ A.card := by exact_mod_cast (le_max_right 1 N).trans hn
    have hMN := ((div_lt_iff₀ hc).mp hN).trans_le (mul_le_mul_of_nonneg_right hNA hc.le)
    exact_mod_cast (show (M : ℝ) ≤ V.card by linarith)
  have hlower := hM V hMV (fun T hT => hA T (hT.trans (coe_subset.mpr (hVU.trans hUA))))
  have hdiff := Erdos588.Popular.difference_bound B C U V τ htpos (by
    intro x hx
    have heq (z : E) (hz : z ∈ U) :
        B.filter (fun b => (x, b) ∈ F ∧ (z, b) ∈ F) =
          B.filter (fun b => x + b ∈ C ∧ z + b ∈ C) := by
      ext b
      simp [F, hUA (hVU hx), hUA hz, and_assoc, and_left_comm]
    have heq' := filter_congr (s := U) (fun z hz =>
      show (((B.filter (fun b => (x, b) ∈ F ∧ (z, b) ∈ F)).card : ℝ) < τ) ↔
          (((B.filter (fun b => x + b ∈ C ∧ z + b ∈ C)).card : ℝ) < τ) by rw [heq z hz])
    have h := hgood x hx
    rw [heq'] at h
    linarith)
  have hquot : (C.card : ℝ) ^ 2 / τ ≤ 16 / c ^ 2 * A.card := by
    apply (div_le_iff₀ htpos).mpr
    calc
      (C.card : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hC) 2
      _ = 16 / c ^ 2 * A.card * τ := by rw [ht]; field_simp
  have hfinal : ((V - V).card : ℝ) ≤ (K : ℝ) * V.card := by
    apply le_of_mul_le_mul_right _ (show 0 < (U.card : ℝ) / 2 by positivity)
    calc
      ((V - V).card : ℝ) * ((U.card : ℝ) / 2) = ((V - V).card : ℝ) * U.card / 2 := by ring
      _ ≤ _ := hdiff
      _ ≤ (16 / c ^ 2 * (A.card : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hquot 2
      _ = 4096 / c ^ 6 * (c * A.card / 4) * (c * A.card / 4) := by field_simp; ring
      _ ≤ (K : ℝ) * V.card * ((U.card : ℝ) / 2) :=
        mul_le_mul (mul_le_mul hK.le hV (by positivity) (by positivity)) hUhalf
          (by positivity) (by positivity)
  exact (not_lt_of_ge (show (V - V).card ≤ K * V.card by exact_mod_cast hfinal)) hlower

end Erdos588.DivisionRatios

noncomputable section

namespace Erdos588.ProjectiveSums

open EuclideanGeometry
open scoped Classical

abbrev Height := ℝ² → ℝˣ

/-- A homogeneous representative of an affine point. -/
def lift (h : Height) (p : ℝ²) : ℝ × ℝ² := ((h p : ℝ), (h p : ℝ) • p)

theorem lift_injective (h : Height) : Function.Injective (lift h) := by
  apply Function.LeftInverse.injective (g := fun v : ℝ × ℝ² => v.1⁻¹ • v.2)
  intro x
  simp [lift, smul_smul]

private theorem project_mem_line (h : Height) {x y z : ℝ²}
    (hz : lift h z ∈ line[ℝ, lift h x, lift h y]) : z ∈ line[ℝ, x, y] := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [AffineMap.lineMap_apply_module] at ht
  have hs := congrArg Prod.fst ht
  change (1 - t) * (h x : ℝ) + t * (h y : ℝ) = (h z : ℝ) at hs
  have hv := congrArg Prod.snd ht
  change (1 - t) • ((h x : ℝ) • x) + t • ((h y : ℝ) • y) = (h z : ℝ) • z at hv
  rw [smul_smul, smul_smul] at hv
  let s := t * (h y : ℝ) / (h z : ℝ)
  have h₂ : (h z : ℝ) * s = t * (h y : ℝ) := by
    dsimp [s]
    field_simp
  have h₁ : (h z : ℝ) * (1 - s) = (1 - t) * (h x : ℝ) := by
    rw [mul_sub, mul_one, h₂]
    linarith only [hs]
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨s, (smul_right_injective ℝ² (h z).ne_zero) ?_⟩
  simpa only [AffineMap.lineMap_apply_module, smul_add, smul_smul, h₁, h₂] using hv

/-- The affine span of any collinear lifted points projects into a single
projective line, preserving the `(k + 1)`-point non-collinearity cap for all `k`. -/
theorem lift_no_collinear {k : ℕ} {S : Finset ℝ²} (hS : NonCollinearFor (k + 1) (S : Set ℝ²))
    (h : Height) : DivisionRatios.NC k (S.image (lift h) : Set (ℝ × ℝ²)) := by
  classical
  intro T hT hfin hcard hcol
  let Q := S.filter (fun x => lift h x ∈ T)
  have himage : Q.image (lift h) = hfin.toFinset := by
    ext v
    rw [hfin.mem_toFinset]
    constructor
    · rintro hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hx).2
    · intro hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (hT hv)
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hv⟩, rfl⟩
  have hQ : Q.card = k + 1 := calc
    Q.card = (Q.image (lift h)).card := (card_image_of_injective _ (lift_injective h)).symm
    _ = hfin.toFinset.card := congrArg card himage
    _ = k + 1 := (Set.ncard_eq_toFinset_card T hfin).symm.trans hcard
  apply hS (Q : Set ℝ²) (coe_subset.mpr (filter_subset ..)) Q.finite_toSet
    (by simpa only [Set.ncard_coe_finset] using hQ)
  rcases k with _ | k
  · obtain ⟨x, hx⟩ := card_eq_one.mp hQ
    rw [hx, coe_singleton]
    exact collinear_singleton ℝ x
  · obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_card_iff.mp (show 1 < Q.card by omega)
    apply (collinear_iff_of_mem hx).mpr
    refine ⟨y - x, ?_⟩
    intro z hz
    have hl := hcol.mem_affineSpan_of_mem_of_ne (mem_filter.mp hx).2
      (mem_filter.mp hy).2 (mem_filter.mp hz).2 ((lift_injective h).ne hxy)
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (project_mem_line h hl)
    exact ⟨t, by simpa only [AffineMap.lineMap_apply_module', vadd_eq_add] using ht.symm⟩

/-- Three arbitrary height functions give subquadratic homogeneous sum incidences
whenever `S` has no `k + 1` collinear points. -/
theorem sparse_homogeneous_sums (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor (k + 1) (S : Set ℝ²) →
      ∀ f g h : Height,
        (((S ×ˢ S).filter (fun p => lift f p.1 + lift g p.2 ∈ S.image (lift h))).card : ℝ)
          < ε * (S.card : ℝ) ^ 2 := by
  classical
  obtain ⟨N, hN⟩ := DivisionRatios.sparse_restricted_sums (E := ℝ × ℝ²) k ε hε
  refine ⟨N, ?_⟩
  intro S hn hS f g h
  have hsize (r : Height) : (S.image (lift r)).card = S.card :=
    card_image_of_injective _ (lift_injective r)
  have hb := hN (S.image (lift f)) (S.image (lift g)) (S.image (lift h))
    (by simpa only [hsize] using hn) (by simp only [hsize]) (by simp only [hsize, le_refl])
    (lift_no_collinear hS f)
  rw [hsize] at hb
  apply lt_of_le_of_lt _ hb
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun p : ℝ² × ℝ² => (lift f p.1, lift g p.2))
  · intro p hp
    obtain ⟨hp, hs⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩, hs⟩
  · intro p _ q _ he
    exact Prod.ext (lift_injective f (congrArg Prod.fst he)) (lift_injective g (congrArg Prod.snd he))

end Erdos588.ProjectiveSums

end

noncomputable section

namespace Erdos588.Ceva

open SimpleGraph TripartiteFromTriangles
open scoped Classical

section Triples

variable {α : Type*} [Fintype α] [DecidableEq α]

def XY (T : Finset (α × α × α)) (x y : α) : Prop := ∃ z, (x, y, z) ∈ T
def XZ (T : Finset (α × α × α)) (x z : α) : Prop := ∃ y, (x, y, z) ∈ T
def YZ (T : Finset (α × α × α)) (y z : α) : Prop := ∃ x, (x, y, z) ∈ T

def atLast (T : Finset (α × α × α)) (p : α) :=
  T.filter (fun e => XZ T e.1 p ∧ YZ T e.2.1 p)

def ad (δ : ℝ) := triangleRemovalBound (δ / 9)

theorem adpos {δ : ℝ} (hδ : 0 < δ) : 0 < ad δ :=
  triangleRemovalBound_pos (div_pos hδ (by norm_num))

/-- One vertex in the last class sees both endpoints of a positive density
of the original records. -/
theorem anchor_last [Nonempty α] (T : Finset (α × α × α)) [ExplicitDisjoint T]
    {δ : ℝ} (hδ : 0 < δ) (hT : δ * (Fintype.card α : ℝ) ^ 2 ≤ T.card) :
    ∃ p, ad δ * (Fintype.card α : ℝ) ^ 2 ≤ (atLast T p).card := by
  classical
  have hfar : (graph T).FarFromTriangleFree (δ / 9) := by
    apply farFromTriangleFree
    push_cast
    calc
      _ = δ * (Fintype.card α : ℝ) ^ 2 := by ring
      _ ≤ _ := hT
  let C := (graph T).cliqueFinset 3
  let image (p : α) := (atLast T p).image (fun e => toTriangle (e.1, e.2.1, p))
  have hsub : C ⊆ univ.biUnion image := by
    intro s hs
    have hs' : (graph T).IsNClique 3 s := SimpleGraph.mem_cliqueFinset_iff.mp hs
    obtain ⟨i, j, r, hij, hir, hjr, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs'
    obtain ⟨x, y, p, he, hxy, hxp, hyp⟩ := graph_triple hij hir hjr
    obtain ⟨z, ht⟩ := Graph.in₀₁_iff.mp hxy
    exact mem_biUnion.mpr ⟨p, mem_univ _, mem_image.mpr
      ⟨(x, y, z), mem_filter.mpr ⟨ht, Graph.in₀₂_iff.mp hxp, Graph.in₁₂_iff.mp hyp⟩, he⟩⟩
  obtain ⟨p, _, hbig⟩ := exists_max_image (univ : Finset α)
    (fun a => (atLast T a).card) univ_nonempty
  have hC : C.card ≤ Fintype.card α * (atLast T p).card := calc
    _ ≤ _ := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _ : α, (atLast T p).card := sum_le_sum
      (fun a ha => card_image_le.trans (hbig a ha))
    _ = _ := by simp
  have hlarge : ad δ * (Fintype.card α : ℝ) ^ 3 ≤ C.card := by
    apply le_trans _ hfar.le_card_cliqueFinset
    dsimp [ad]
    gcongr
    simp only [Fintype.card_sum]
    omega
  have hn : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (Fintype.card_pos (α := α))
  refine ⟨p, le_of_mul_le_mul_right ?_ hn⟩
  calc
    _ = ad δ * (Fintype.card α : ℝ) ^ 3 := by ring
    _ ≤ C.card := hlarge
    _ ≤ _ := by
      rw [mul_comm]
      exact_mod_cast hC

private def swapLast : (α × α × α) ↪ (α × α × α) :=
  ⟨fun e => (e.1, e.2.2, e.2.1), by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simpa [and_comm] using h⟩

omit [Fintype α] [DecidableEq α] in
private theorem mem_swap {T : Finset (α × α × α)} {x y z : α} :
    (x, y, z) ∈ T.map swapLast ↔ (x, z, y) ∈ T := by
  constructor
  · intro h
    obtain ⟨⟨a, b, c⟩, he, hh⟩ := mem_map.mp h
    change (a, c, b) = (x, y, z) at hh
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hh |>.imp_right Prod.mk.inj
    exact he
  · exact fun h => mem_map.mpr ⟨(x, z, y), h, rfl⟩

omit [Fintype α] [DecidableEq α] in
private theorem disjoint_subset {T U : Finset (α × α × α)} (hd : ExplicitDisjoint T) (hU : U ⊆ T) :
    ExplicitDisjoint U :=
  ⟨fun {_ _ _ _} he hf => hd.inj₀ (hU he) (hU hf),
   fun {_ _ _ _} he hf => hd.inj₁ (hU he) (hU hf),
   fun {_ _ _ _} he hf => hd.inj₂ (hU he) (hU hf)⟩

omit [Fintype α] [DecidableEq α] in
private theorem disjoint_swap {T : Finset (α × α × α)} (h : ExplicitDisjoint T) :
    ExplicitDisjoint (T.map swapLast) :=
  ⟨fun {_ _ _ _} he hf => h.inj₀ (mem_swap.mp he) (mem_swap.mp hf),
   fun {_ _ _ _} he hf => h.inj₂ (mem_swap.mp he) (mem_swap.mp hf),
   fun {_ _ _ _} he hf => h.inj₁ (mem_swap.mp he) (mem_swap.mp hf)⟩

/-- Two fixed vertices suffice to test the three mixed triangles used in the
weight comparison. -/
theorem two_anchors [Nonempty α] (T : Finset (α × α × α)) [hd : ExplicitDisjoint T]
    {δ : ℝ} (hδ : 0 < δ) (hT : δ * (Fintype.card α : ℝ) ^ 2 ≤ T.card) :
    ∃ (p q : α) (U : Finset (α × α × α)), U ⊆ T ∧
      ad (ad δ) * (Fintype.card α : ℝ) ^ 2 ≤ U.card ∧
      YZ T q p ∧ ∀ e ∈ U, XZ T e.1 p ∧ YZ T e.2.1 p ∧ XY T e.1 q ∧ YZ T q e.2.2 := by
  classical
  obtain ⟨p, hp⟩ := anchor_last T hδ hT
  let P := atLast T p
  have hP : P ⊆ T := filter_subset ..
  let T' := P.map swapLast
  have : ExplicitDisjoint T' := disjoint_swap (disjoint_subset hd hP)
  obtain ⟨q, hq⟩ := anchor_last T' (adpos hδ)
    (by simpa only [T', card_map] using hp)
  let U := (atLast T' q).map swapLast
  have hsize : ad (ad δ) * (Fintype.card α : ℝ) ^ 2 ≤ U.card := by
    simpa only [U, card_map] using hq
  have info {x y z : α} (he : (x, y, z) ∈ U) :
      (x, y, z) ∈ T ∧ XZ T x p ∧ YZ T y p ∧ XY T x q ∧ YZ T q z := by
    obtain ⟨he', ⟨b, hb⟩, ⟨a, ha⟩⟩ := mem_filter.mp (mem_swap.mp he)
    have hp' := mem_swap.mp he'
    obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp hp'
    exact ⟨h₁, h₂, h₃, ⟨b, hP (mem_swap.mp hb)⟩, ⟨a, hP (mem_swap.mp ha)⟩⟩
  have hpos : (0 : ℝ) < U.card := lt_of_lt_of_le
    (mul_pos (adpos (adpos hδ)) (by positivity)) hsize
  obtain ⟨⟨x, y, z⟩, he⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨_, ⟨b, hb⟩, _⟩ := mem_filter.mp (mem_swap.mp he)
  have hqp := (mem_filter.mp (mem_swap.mp hb)).2.2
  exact ⟨p, q, U, fun _ he => (info he).1, hsize, hqp, fun _ he => (info he).2⟩

end Triples

open EuclideanGeometry ProjectiveSums

/-- Affine combination coefficients and ratio recorded on each triple in `T`. -/
def Represents (S : Finset ℝ²) (T : Finset (S × S × S)) (a b d : S → S → ℝˣ) : Prop :=
  ∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
    (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
    d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2

/-- The signed triangle ratio around a triangle of observed pairs. -/
def tr {α : Type*} (a b d : α → α → ℝˣ) (x y z : α) : ℝˣ :=
  a x z * d x y / b y z

private def eh (S : Finset ℝ²) (f : S → ℝˣ) : Height :=
  fun x => if hx : x ∈ S then f ⟨x, hx⟩ else 1

private theorem lift_of_coefficients {S : Finset ℝ²} (f g h : S → ℝˣ) {x y z : S}
    {a b : ℝˣ} (hs : (a : ℝ) + b = 1) (hv : (a : ℝ) • (x : ℝ²) + (b : ℝ) • (y : ℝ²) = z)
    (hf : f x = h z * a) (hg : g y = h z * b) :
    lift (eh S f) x + lift (eh S g) y = lift (eh S h) z := by
  apply Prod.ext
  · change ((eh S f x : ℝ) + (eh S g y : ℝ)) = (eh S h z : ℝ)
    simp only [eh, dif_pos x.property, dif_pos y.property, dif_pos z.property,
      hf, hg, Units.val_mul]
    rw [← mul_add, hs, mul_one]
  · change (eh S f x : ℝ) • (x : ℝ²) + (eh S g y : ℝ) • (y : ℝ²) =
      (eh S h z : ℝ) • (z : ℝ²)
    simp only [eh, dif_pos x.property, dif_pos y.property, dif_pos z.property,
      hf, hg, Units.val_mul]
    rw [← smul_smul, ← smul_smul, ← smul_add, hv]

/-- If the triangle ratios of a linear family of collinear triples take at most
`m` distinct values in a configuration with no `k + 1` collinear points, the family
has uniformly subquadratic size. -/
theorem sparse_bounded_triangle_ratios (k m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor (k + 1) (S : Set ℝ²) →
    ∀ (T : Finset (S × S × S)), ExplicitDisjoint T →
    ∀ (a b d : S → S → ℝˣ) (K : Finset ℝˣ), Represents S T a b d →
      K.card ≤ m →
      (∀ x y z, XY T x y → XZ T x z → YZ T y z → tr a b d x y z ∈ K) →
      (T.card : ℝ) < ε * (S.card : ℝ) ^ 2 := by
  classical
  let c := ad (ad ε)
  have hc : 0 < c := adpos (adpos hε)
  let η := c / ((m : ℝ) + 1) ^ 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N, hN⟩ := sparse_homogeneous_sums k η hη
  refine ⟨max N 1, ?_⟩
  intro S hn hcap T hd a b d K hw hm hK
  by_contra! hdense
  have hns : 0 < S.card := (le_max_right N 1).trans hn
  have hnr : (0 : ℝ) < S.card := Nat.cast_pos.mpr hns
  have : Nonempty S := nonempty_coe_sort.mpr (card_pos.mp hns)
  obtain ⟨p, q, U, hUT, hsize, hqp, hpairs⟩ := two_anchors T hε (by simpa using hdense)
  let ratio := tr a b d
  let color (e : S × S × S) := (ratio e.1 e.2.1 p, ratio e.1 q p, ratio e.1 q e.2.2)
  let W := K ×ˢ (K ×ˢ K)
  have hmap : Set.MapsTo color (U : Set _) (W : Set _) := by
    rintro ⟨x, y, z⟩ he
    obtain ⟨hxp, hyp, hxq, hqz⟩ := hpairs _ he
    have hT := hUT he
    exact mem_product.mpr ⟨hK _ _ _ ⟨z, hT⟩ hxp hyp, mem_product.mpr
      ⟨hK _ _ _ hxq hxp hqp, hK _ _ _ hxq ⟨y, hT⟩ hqz⟩⟩
  let fiber (w : ℝˣ × ℝˣ × ℝˣ) := U.filter (fun e => color e = w)
  have bound (w : ℝˣ × ℝˣ × ℝˣ) : ((fiber w).card : ℝ) < η * (S.card : ℝ) ^ 2 := by
    let f (x : S) := a x p * w.2.2 / w.2.1
    let g (y : S) := b y p * w.1 * w.2.2 / w.2.1
    let h (z : S) := b q p / b q z
    have hs := hN S ((le_max_left ..).trans hn) hcap (eh S f) (eh S g) (eh S h)
    apply lt_of_le_of_lt _ hs
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun e : S × S × S => ((e.1 : ℝ²), (e.2.1 : ℝ²)))
    · rintro ⟨x, y, z⟩ he
      obtain ⟨hu, heq⟩ := mem_filter.mp he
      obtain ⟨hsum, hvec, hdxy⟩ := hw _ (hUT hu)
      obtain rfl : w = (ratio x y p, ratio x q p, ratio x q z) := heq.symm
      have hf : f x = h z * a x z := by
        apply Units.ext
        simp [f, h, ratio, tr]
        field_simp
      have hg : g y = h z * b y z := by
        apply Units.ext
        simp [g, h, ratio, tr, hdxy]
        field_simp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨x.property, y.property⟩,
        mem_image.mpr ⟨z, z.property, (lift_of_coefficients f g h hsum hvec hf hg).symm⟩⟩
    · rintro ⟨x, y, z⟩ he ⟨x', y', z'⟩ he' hxy
      obtain rfl : x = x' := Subtype.ext (congrArg Prod.fst hxy)
      obtain rfl : y = y' := Subtype.ext (congrArg Prod.snd hxy)
      have hzz := hd.inj₂ (hUT (mem_filter.mp he).1) (hUT (mem_filter.mp he').1)
      simpa using hzz
  have hmass : (U.card : ℝ) ≤ W.card * (η * (S.card : ℝ) ^ 2) := calc
    _ = ∑ w ∈ W, ((fiber w).card : ℝ) := by exact_mod_cast card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _w ∈ W, η * (S.card : ℝ) ^ 2 := sum_le_sum (fun w _ => (bound w).le)
    _ = _ := by simp
  have hcard : W.card ≤ m ^ 3 := by
    simp only [W, card_product]
    calc
      _ ≤ m * (m * m) := Nat.mul_le_mul hm (Nat.mul_le_mul hm hm)
      _ = _ := by ring
  have hstrict : (W.card : ℝ) < ((m : ℝ) + 1) ^ 3 :=
    (show (W.card : ℝ) ≤ (m : ℝ) ^ 3 by exact_mod_cast hcard).trans_lt (by gcongr; linarith)
  have hupper : (U.card : ℝ) < c * (S.card : ℝ) ^ 2 := calc
    _ ≤ _ := hmass
    _ < ((m : ℝ) + 1) ^ 3 * (η * (S.card : ℝ) ^ 2) := mul_lt_mul_of_pos_right hstrict (by positivity)
    _ = _ := by dsimp [η]; field_simp
  exact (not_lt_of_ge (by simpa [c] using hsize)) hupper

end Erdos588.Ceva

end

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R1.H2 :=
  Erdos588.Ceva.sparse_bounded_triangle_ratios
