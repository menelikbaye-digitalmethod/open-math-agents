import OMAStatements.S_mo_239094

namespace Proof_S_mo_239094

/-!
The convolution is bounded by the common cardinality, so the cubic moment
hypothesis gives a lower bound for the quadratic moment. Away from maximal
energy we count paths in the graph of popular sums. Near maximal energy
the sets of popular sums give the bounds directly, with losses tending
to zero as the energy tends to its maximum.
-/

open Finset
open scoped Pointwise
open scoped Classical

noncomputable section

private def size {X : Type*} (A : Finset X) : ℝ := A.card

@[simp] private lemma size_product {X Y : Type*} (A : Finset X) (B : Finset Y) :
    size (A ×ˢ B) = size A * size B := by simp [size]

private lemma size_nonneg {X : Type*} (A : Finset X) : 0 ≤ size A := by
  exact Nat.cast_nonneg _

private lemma size_pos {X : Type*} {A : Finset X} (h : A.Nonempty) : 0 < size A :=
  Nat.cast_pos.mpr h.card_pos

private lemma size_mono {X : Type*} {A B : Finset X} (h : A ⊆ B) : size A ≤ size B :=
  Nat.cast_le.mpr (card_le_card h)

private lemma size_inj {X Y : Type*} {A : Finset X} {B : Finset Y} (f : X → Y)
    (hf : Set.MapsTo f A B) (hi : Set.InjOn f A) : size A ≤ size B :=
  Nat.cast_le.mpr (card_le_card_of_injOn f hf hi)

private lemma sum_const_size {X : Type*} (A : Finset X) (r : ℝ) :
    ∑ _x ∈ A, r = size A * r := by simp [size]

private lemma avg_le_exists {X : Type*} (A : Finset X) (hA : A.Nonempty)
    (f : X → ℝ) (c : ℝ) (h : size A * c ≤ ∑ x ∈ A, f x) :
    ∃ x ∈ A, c ≤ f x := by
  apply exists_le_of_sum_le hA (f := fun _ => c) (g := f)
  rwa [sum_const_size]

private lemma size_split {X : Type*} (A : Finset X) (p : X → Prop)
    [DecidablePred p] [(x : X) → Decidable (¬ p x)] :
    size (A.filter p) + size (A.filter (fun x => ¬ p x)) = size A := by
  simpa only [sum_const_size, mul_one] using
    sum_filter_add_sum_filter_not A p (fun _ => (1 : ℝ))

private lemma size_fibers {X Y : Type*} [DecidableEq Y] (A : Finset X) (B : Finset Y) (f : X → Y) :
    ∑ y ∈ B, size (A.filter (fun x => f x = y)) = size (A.filter (fun x => f x ∈ B)) := by
  simp only [size, ← Nat.cast_sum]
  exact congrArg (fun n : ℕ => (n : ℝ)) (sum_card_fiberwise_eq_card_filter A B f)

private def neigh {X Y : Type*} (B : Finset Y) (R : X → Y → Prop) (a : X) : Finset Y :=
  B.filter (R a)

private lemma mem_neigh {X Y : Type*} {B : Finset Y} {R : X → Y → Prop}
    {a : X} {b : Y} : b ∈ neigh B R a ↔ b ∈ B ∧ R a b :=
  mem_filter

private lemma neigh_subset {X Y : Type*} (B : Finset Y) (R : X → Y → Prop) (a : X) :
    neigh B R a ⊆ B := fun _ hx => (mem_neigh.mp hx).1

private lemma swap_degree {X Y : Type*} (A : Finset X) (B : Finset Y) (R : X → Y → Prop) :
    ∑ a ∈ A, size (neigh B R a) = ∑ b ∈ B, size (neigh A (fun b a => R a b) b) := by
  simp only [neigh, size, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  exact sum_comm

private lemma size_edges {X Y : Type*} (A : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [DecidablePred (fun p : X × Y => R p.1 p.2)] :
    size ((A ×ˢ B).filter (fun p => R p.1 p.2)) = ∑ a ∈ A, size (neigh B R a) := by
  simp only [neigh, size, card_eq_sum_ones, Nat.cast_sum, sum_filter, sum_product]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : R a b <;> simp [h]

private lemma filter_mass_bound {X : Type*} (A : Finset X) (f : X → ℝ) (r : ℝ)
    (hn : ∀ x ∈ A, 0 ≤ f x) :
    size (A.filter (fun x => r ≤ f x)) * r ≤ ∑ x ∈ A, f x := by
  rw [← sum_const_size]
  exact (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => hn x hx)

private lemma filter_mass_lower {X : Type*} (A : Finset X) (f : X → ℝ) (r m : ℝ)
    (hr : 0 ≤ r) (hf : ∀ x ∈ A, f x ≤ m) :
    (∑ x ∈ A, f x) - size A * r ≤ size (A.filter (fun x => r ≤ f x)) * m := by
  let p := fun x => r ≤ f x
  have hsplit := sum_filter_add_sum_filter_not A p f
  have hgood : ∑ x ∈ A.filter p, f x ≤ size (A.filter p) * m := by
    rw [← sum_const_size]
    exact sum_le_sum fun x hx => hf x (mem_filter.mp hx).1
  have hbad : ∑ x ∈ A.filter (fun x => ¬ p x), f x ≤ size A * r := by
    rw [← sum_const_size]
    exact (sum_le_sum fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hr)
  linarith

-- A neighborhood with few pairs of small codegree supplies many paths of length three.
set_option maxHeartbeats 1000000 in
private lemma graph_extract {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B S : Finset G) (m a : ℝ) (hm : 0 < m) (ha : 0 < a)
    (hA : size A = m) (hB : size B = m)
    (he : a * m ^ 2 ≤ ∑ x ∈ A, size (neigh B (fun x y => x + y ∈ S) x)) :
    ∃ U ⊆ A, ∃ V ⊆ B, a * m / 8 ≤ size U ∧ a * m / 4 ≤ size V ∧
      ∀ x ∈ U, ∀ y ∈ V,
        a ^ 5 * m ^ 2 / 16384 ≤
          size (((S ×ˢ S) ×ˢ S).filter (fun p => p.1.1 - p.1.2 + p.2 = x + y)) := by
  let R (x y : G) := x + y ∈ S
  let F := A.filter (fun x => a * m / 2 ≤ size (neigh B R x))
  let N (y : G) := neigh F (fun y x => R x y) y
  let Bad (p : G × G) := size (neigh B (fun p y => R p.1 y ∧ R p.2 y) p) < a ^ 3 * m / 512
  let Q (y : G) := ((N y) ×ˢ (N y)).filter Bad
  have hF : ∀ x ∈ F, a * m / 2 ≤ size (neigh B R x) :=
    fun x hx => (mem_filter.mp hx).2
  have hedges : a * m ^ 2 / 2 ≤ ∑ x ∈ F, size (neigh B R x) := by
    change a * m ^ 2 ≤ ∑ x ∈ A, size (neigh B R x) at he
    rw [← sum_filter_add_sum_filter_not A (fun x => a * m / 2 ≤ size (neigh B R x))
      (fun x => size (neigh B R x))] at he
    have hrest : ∑ x ∈ A.filter (fun x => ¬ a * m / 2 ≤ size (neigh B R x)),
        size (neigh B R x) ≤ m * (a * m / 2) := by
      rw [← hA, ← sum_const_size]
      exact (sum_le_sum fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          div_nonneg (mul_nonneg ha.le (size_nonneg A)) (by norm_num))
    dsimp only [F]
    nlinarith
  have hbad : ∑ y ∈ B, size (Q y) ≤ m ^ 2 * (a ^ 3 * m / 512) := by
    let L := (F ×ˢ F).filter Bad
    let R' (p : G × G) (y : G) := R p.1 y ∧ R p.2 y
    have hQ (y : G) : Q y = neigh L (fun y p => R' p y) y := by
      ext p
      simp only [Q, N, neigh, L, R', mem_filter, mem_product]
      tauto
    simp_rw [hQ, ← swap_degree L B R']
    have hbL : size L ≤ m ^ 2 := by
      calc
        size L ≤ size (A ×ˢ A) :=
          size_mono ((filter_subset _ _).trans (product_subset_product (filter_subset _ _) (filter_subset _ _)))
        _ = m ^ 2 := by rw [size_product, hA, sq]
    calc
      _ ≤ ∑ _ ∈ L, a ^ 3 * m / 512 :=
        sum_le_sum fun x hx => ((mem_filter.mp hx).2 : _ < _).le
      _ ≤ _ := by
        rw [sum_const_size]
        exact mul_le_mul_of_nonneg_right hbL (by positivity)
  have hsumN : a * m ^ 2 / 2 ≤ ∑ y ∈ B, size (N y) := by
    rw [← swap_degree F B R]
    exact hedges
  have hBne : B.Nonempty := by
    rw [← card_pos]
    exact Nat.cast_pos.mp (hB ▸ hm : 0 < size B)
  have hscore : size B * (a ^ 3 * m ^ 2 / 4) ≤
      ∑ y ∈ B, (a ^ 2 * m * size (N y) - 128 * size (Q y)) := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hB]
    have h := mul_le_mul_of_nonneg_left hsumN (show 0 ≤ a ^ 2 * m by positivity)
    nlinarith
  obtain ⟨y₀, _, hy₀⟩ := avg_le_exists B hBne _ _ hscore
  let D := N y₀
  have hD : a * m / 4 ≤ size D := by
    have h := size_nonneg (Q y₀)
    have hb : a ^ 2 * m * (a * m / 4) ≤ a ^ 2 * m * size D := by
      dsimp only [D]
      nlinarith
    exact le_of_mul_le_mul_left hb (by positivity)
  have hD0 : 0 ≤ size D := size_nonneg _
  let badDegree (x : G) := size (neigh D (fun x z => Bad (x, z)) x)
  let U := D.filter (fun x => badDegree x < a * size D / 8)
  let V := B.filter (fun y => a * size D / 4 ≤ size (neigh D (fun y x => R x y) y))
  have hQ' : ∑ x ∈ D, badDegree x = size (Q y₀) := by
    exact (size_edges D D (fun x z => Bad (x, z))).symm
  have hU : a * m / 8 ≤ size U := by
    have hcut := filter_mass_bound D badDegree (a * size D / 8) (fun _ _ => size_nonneg _)
    rw [hQ'] at hcut
    have hsplit := size_split D (fun x => badDegree x < a * size D / 8)
    change size U + _ = _ at hsplit
    simp only [not_lt] at hsplit
    have hmul := mul_le_mul_of_nonneg_left hD (show 0 ≤ a * size D by positivity)
    have hu : (a * size D) * ((3 / 4) * size D) ≤ (a * size D) * size U := by
      change a ^ 3 * m ^ 2 / 4 ≤ a ^ 2 * m * size D - 128 * size (Q y₀) at hy₀
      have h₀ : 0 ≤ a ^ 3 * m ^ 2 / 4 := by positivity
      nlinarith only [h₀, hy₀, hcut, hmul, congrArg (fun t => a * size D * t) hsplit]
    have hw : (3 / 4) * size D ≤ size U :=
      le_of_mul_le_mul_left hu (mul_pos ha (lt_of_lt_of_le (by positivity) hD))
    linarith
  have hV : a * m / 4 ≤ size V := by
    have hsum : size D * (a * m / 2) ≤ ∑ y ∈ B, size (neigh D (fun y x => R x y) y) := by
      rw [← swap_degree D B R, ← sum_const_size]
      exact sum_le_sum fun x hx => hF x (mem_neigh.mp hx).1
    have h := filter_mass_lower B (fun y => size (neigh D (fun y x => R x y) y))
      (a * size D / 4) (size D) (by positivity)
      (fun y _ => size_mono (neigh_subset D (fun y x => R x y) y))
    rw [hB] at h
    have hv : (a * m / 4) * size D ≤ size V * size D := by
      dsimp only [V]
      nlinarith
    exact le_of_mul_le_mul_right hv (lt_of_lt_of_le (by positivity) hD)
  have hUsub : U ⊆ A := by
    intro x hx
    have hxD : x ∈ D := (mem_filter.mp hx).1
    have hxF : x ∈ F := (mem_neigh.mp hxD).1
    exact (mem_filter.mp hxF).1
  refine ⟨U, hUsub, V, filter_subset _ _, hU, hV, ?_⟩
  intro x hx y hy
  let W := (neigh D (fun y z => R z y) y).filter (fun z => ¬ Bad (x, z))
  have hW : a * size D / 8 ≤ size W := by
    have hsplit := size_split (neigh D (fun y z => R z y) y) (fun z => ¬ Bad (x, z))
    have hsmall : size ((neigh D (fun y z => R z y) y).filter (fun z => ¬ ¬ Bad (x, z))) ≤ badDegree x := by
      apply size_mono
      intro z hz
      exact mem_neigh.mpr ⟨(mem_neigh.mp (mem_filter.mp hz).1).1, not_not.mp (mem_filter.mp hz).2⟩
    have hx' : badDegree x < a * size D / 8 := (mem_filter.mp hx).2
    have hy' : a * size D / 4 ≤ size (neigh D (fun y z => R z y) y) := (mem_filter.mp hy).2
    change size W + _ = _ at hsplit
    linarith
  let paths := (W ×ˢ B).filter (fun p => R x p.2 ∧ R p.1 p.2)
  have hpaths : a ^ 5 * m ^ 2 / 16384 ≤ size paths := by
    have hp : size paths = ∑ z ∈ W, size (neigh B (fun z t => R x t ∧ R z t) z) := by
      exact size_edges W B (fun z t => R x t ∧ R z t)
    rw [hp]
    have hsum : size W * (a ^ 3 * m / 512) ≤
        ∑ z ∈ W, size (neigh B (fun z t => R x t ∧ R z t) z) := by
      rw [← sum_const_size]
      exact sum_le_sum fun z hz => not_lt.mp (mem_filter.mp hz).2
    have h₁ := mul_le_mul_of_nonneg_right hW (show 0 ≤ a ^ 3 * m / 512 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hD (show 0 ≤ a ^ 4 * m by positivity)
    nlinarith
  refine hpaths.trans (size_inj (fun (p : G × G) => ((x + p.2, p.1 + p.2), p.1 + y)) ?_ ?_)
  · intro p hp
    have hp' := mem_filter.mp hp
    have hz := (mem_product.mp hp'.1).1
    have hzy : R p.1 y := (mem_neigh.mp (mem_filter.mp hz).1).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr hp'.2, hzy⟩, by
      change x + p.2 - (p.1 + p.2) + (p.1 + y) = x + y
      abel⟩
  · intro p _ q _ hpq
    have ht : p.2 = q.2 := add_left_cancel (congrArg (fun r : (G × G) × G => r.1.1) hpq)
    have hz : p.1 = q.1 := add_right_cancel (congrArg (fun r : (G × G) × G => r.2) hpq)
    exact Prod.ext hz ht

section Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

private def reps (A B : Finset G) (x : G) : ℝ :=
  size ((A ×ˢ B).filter (fun p => p.1 + p.2 = x))

omit [Fintype G] in
private lemma reps_nonneg (A B : Finset G) (x : G) : 0 ≤ reps A B x := size_nonneg _

omit [Fintype G] in
private lemma reps_le_left (A B : Finset G) (x : G) : reps A B x ≤ size A :=
  Nat.cast_le.mpr (addConvolution_le_card_left (A := A) (B := B) (x := x))

private lemma reps_all (A B : Finset G) : ∑ x : G, reps A B x = size A * size B := by
  rw [← size_product]
  simpa only [reps, mem_univ, filter_true] using
    size_fibers (A ×ˢ B) (univ : Finset G) (fun p => p.1 + p.2)

omit [Fintype G] in
private lemma reps_edges (A B S : Finset G) :
    ∑ x ∈ S, reps A B x = ∑ x ∈ A, size (neigh B (fun x y => x + y ∈ S) x) := by
  refine (size_fibers (A ×ˢ B) S (fun p => p.1 + p.2)).trans ?_
  exact size_edges A B (fun x y => x + y ∈ S)

omit [Fintype G] in
private lemma reps_inter (A B : Finset G) (x : G) :
    reps A B x = size (A ∩ (x +ᵥ -B)) :=
  congrArg (fun n : ℕ => (n : ℝ)) (card_inter_vadd_neg A B x).symm

private lemma reps_energy (A B : Finset G) (m a : ℝ) (hm : 0 < m) (ha : 0 < a)
    (hA : size A = m) (hB : size B = m)
    (henergy : 2 * a * m ^ 3 ≤ ∑ x : G, reps A B x ^ 2) :
    ∃ U ⊆ A, ∃ V ⊆ B, a * m / 8 ≤ size U ∧ a * m / 4 ≤ size V ∧
      a ^ 9 * size (U + V) ≤ 65536 * size V := by
  let S := univ.filter (fun x : G => a * m ≤ reps A B x)
  have hr := reps_all A B
  rw [hA, hB] at hr
  have hc : ∀ x : G, reps A B x ≤ m := fun x => hA ▸ reps_le_left A B x
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset G)
    (fun x => a * m ≤ reps A B x) (fun x => reps A B x ^ 2)
  change (∑ x ∈ S, reps A B x ^ 2) + _ = _ at hsplit
  have hSgood : (∑ x ∈ S, reps A B x ^ 2) ≤ m * ∑ x ∈ S, reps A B x := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => by
      simpa only [sq, mul_comm] using
        mul_le_mul_of_nonneg_left (hc x) (reps_nonneg A B x)
  have hSbad : (∑ x ∈ univ.filter (fun x => ¬ a * m ≤ reps A B x), reps A B x ^ 2) ≤
      a * m * (m * m) := by
    rw [← hr, mul_sum]
    refine (sum_le_sum (g := fun x => a * m * reps A B x) fun x hx => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
        mul_nonneg (by positivity) (reps_nonneg A B x))
    have h := (lt_of_not_ge (mem_filter.mp hx).2).le
    simpa only [sq, mul_comm] using
      mul_le_mul_of_nonneg_right h (reps_nonneg A B x)
  have hSmass : a * m ^ 2 ≤ ∑ x ∈ S, reps A B x := by
    refine le_of_mul_le_mul_left ?_ hm
    nlinarith
  have hS : a * size S ≤ m := by
    have hh := filter_mass_bound (univ : Finset G) (reps A B) (a * m)
      (fun x _ => reps_nonneg A B x)
    rw [hr] at hh
    refine le_of_mul_le_mul_right ?_ hm
    change size S * (a * m) ≤ m * m at hh
    nlinarith
  rw [reps_edges] at hSmass
  obtain ⟨U, hU, V, hV, hUsize, hVsize, hpaths⟩ :=
    graph_extract A B S m a hm ha hA hB hSmass
  refine ⟨U, hU, V, hV, hUsize, hVsize, ?_⟩
  let P := (S ×ˢ S) ×ˢ S
  let f (p : (G × G) × G) := p.1.1 - p.1.2 + p.2
  have hcover : size (U + V) * (a ^ 5 * m ^ 2 / 16384) ≤ size S ^ 3 := by
    rw [← sum_const_size]
    calc
      _ ≤ ∑ z ∈ U + V, size (P.filter (fun p => f p = z)) := by
        apply sum_le_sum
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
        exact hpaths x hx y hy
      _ ≤ size P := by rw [size_fibers]; exact size_mono (filter_subset _ _)
      _ = _ := by simp only [P, size_product]; ring
  have hmul := mul_le_mul_of_nonneg_left hcover (show 0 ≤ a ^ 3 by positivity)
  have hS3 := pow_le_pow_left₀ (mul_nonneg ha.le (size_nonneg S)) hS 3
  rw [mul_pow] at hS3
  have hcanc : a ^ 8 * size (U + V) ≤ 16384 * m := by
    refine le_of_mul_le_mul_right ?_ (show 0 < m ^ 2 by positivity)
    nlinarith
  have hmul' := mul_le_mul_of_nonneg_left hcanc ha.le
  nlinarith

private lemma trim {X : Type*} (A : Finset X) (f : X → ℝ) (c d : ℝ) (hc : 0 < c)
    (hf : ∀ x ∈ A, f x ≤ c)
    (hs : (1 - d) * size A * c ≤ ∑ x ∈ A, f x) :
    (1 - 2 * d) * size A ≤ size (A.filter (fun x => c / 2 ≤ f x)) := by
  let P := fun x => c / 2 ≤ f x
  have ht := sum_filter_add_sum_filter_not A P f
  have hn := size_split A P
  have hp : (∑ x ∈ A.filter P, f x) ≤ size (A.filter P) * c := by
    rw [← sum_const_size]
    exact sum_le_sum fun x hx => hf x (mem_filter.mp hx).1
  have hq : (∑ x ∈ A.filter (fun x => ¬ P x), f x) ≤
      size (A.filter (fun x => ¬ P x)) * (c / 2) := by
    rw [← sum_const_size]
    exact sum_le_sum fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le
  refine le_of_mul_le_mul_right ?_ hc
  change _ ≤ size (A.filter P) * c
  nlinarith only [hs, ht, hp, hq, congrArg (fun x => x * c) hn]

omit [Fintype G] in
private lemma size_vadd (x : G) (A : Finset G) : size (x +ᵥ A) = size A := by
  simp [size, card_vadd_finset]

omit [Fintype G] [AddCommGroup G] in
private lemma inter_lower (X Y Z : Finset G) :
    size (X ∩ Y) + size (Y ∩ Z) - size Y ≤ size (X ∩ Z) := by
  have heq : size ((X ∩ Y) ∩ (Y ∩ Z)) + size ((X ∩ Y) ∪ (Y ∩ Z)) =
      size (X ∩ Y) + size (Y ∩ Z) := by
    simp only [size, ← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n : ℝ)) (card_inter_add_card_union (X ∩ Y) (Y ∩ Z))
  have h1 : size ((X ∩ Y) ∩ (Y ∩ Z)) ≤ size (X ∩ Z) := by
    apply size_mono
    intro p hp
    obtain ⟨⟨hx, _⟩, _, hz⟩ := by simpa only [mem_inter] using hp
    exact mem_inter.mpr ⟨hx, hz⟩
  have h2 : size ((X ∩ Y) ∪ (Y ∩ Z)) ≤ size Y :=
    size_mono (union_subset inter_subset_right inter_subset_left)
  linarith

omit [Fintype G] in
private def loss (A : Finset G) (x : G) : ℝ :=
  size A - size (A ∩ (x +ᵥ A))

omit [Fintype G] in
private lemma loss_add (A : Finset G) (x y : G) : loss A (x + y) ≤ loss A x + loss A y := by
  have h := inter_lower A (x +ᵥ A) ((x + y) +ᵥ A)
  rw [size_vadd, add_vadd, ← vadd_finset_inter, size_vadd] at h
  simp only [loss, add_vadd]
  linarith only [h]

omit [Fintype G] in
private lemma loss_sub_le (A B : Finset G) (x y : G) :
    loss A (x - y) ≤ size A + size B - reps A B x - reps A B y := by
  have h := inter_lower A (x +ᵥ -B) ((x - y) +ᵥ A)
  have hy : size ((x +ᵥ -B) ∩ ((x - y) +ᵥ A)) = reps A B y := by
    calc
      _ = size ((x - y) +ᵥ (A ∩ (y +ᵥ -B))) := by
        rw [vadd_finset_inter, ← add_vadd, sub_add_cancel, inter_comm]
      _ = _ := by rw [size_vadd, reps_inter]
  rw [hy, size_vadd, ← reps_inter] at h
  have heq : size (-B) = size B := by simp [size]
  rw [heq] at h
  unfold loss
  linarith

private lemma overlap_all (A : Finset G) : ∑ x : G, (size A - loss A x) = size A ^ 2 := by
  have h : ∀ x, size A - loss A x = reps A (-A) x := by
    intro x
    rw [reps_inter, neg_neg, loss]
    ring
  simp_rw [h, reps_all, sq]
  simp only [size, card_neg]

private lemma tight_mass (A B : Finset G) (m d : ℝ) (hm : 0 < m) (hd : 0 ≤ d)
    (hA : size A = m) (hB : size B = m)
    (hdef : ∑ x : G, reps A B x * (m - reps A B x) ≤ d * m ^ 3) :
    (9 / 10) * m ^ 2 ≤ ∑ x ∈ univ.filter (fun x => (1 - 10 * d) * m ≤ reps A B x), reps A B x := by
  let P := fun x => (1 - 10 * d) * m ≤ reps A B x
  let W := univ.filter (fun x => ¬ P x)
  have hs := sum_filter_add_sum_filter_not (univ : Finset G) P (reps A B)
  rw [reps_all, hA, hB] at hs
  change _ + (∑ x ∈ W, reps A B x) = m * m at hs
  have hpos (x : G) : 0 ≤ reps A B x * (m - reps A B x) := by
    exact mul_nonneg (reps_nonneg A B x) (sub_nonneg.mpr (hA ▸ reps_le_left A B x))
  have hb : (∑ x ∈ W, reps A B x) ≤ m ^ 2 / 10 := by
    rcases eq_or_lt_of_le hd with hz | hd'
    · have hzero : (∑ x : G, reps A B x * (m - reps A B x)) = 0 := by
        rw [← hz, zero_mul] at hdef
        exact le_antisymm hdef (sum_nonneg fun x _ => hpos x)
      have hpoint := (sum_eq_zero_iff_of_nonneg (fun x _ => hpos x)).mp hzero
      have hz' : ∑ x ∈ W, reps A B x = 0 := by
        apply sum_eq_zero
        intro x hx
        have hn : reps A B x < m := by
          have hx' : ¬ P x := (mem_filter.mp hx).2
          simpa [P, ← hz] using lt_of_not_ge hx'
        exact (mul_eq_zero.mp (hpoint x (mem_univ x))).resolve_right (sub_ne_zero.mpr hn.ne')
      rw [hz']
      positivity
    · have hq : (10 * d * m) * (∑ x ∈ W, reps A B x) ≤ d * m ^ 3 := by
        rw [mul_sum]
        refine (sum_le_sum (g := fun x => reps A B x * (m - reps A B x)) fun x hx => ?_).trans
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hpos x).trans hdef)
        have hn : reps A B x < (1 - 10 * d) * m := lt_of_not_ge (mem_filter.mp hx).2
        have hi : 10 * d * m ≤ m - reps A B x := by linarith
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hi (reps_nonneg A B x)
      refine le_of_mul_le_mul_left ?_ (show 0 < 10 * d * m by positivity)
      nlinarith only [hq]
  linarith

-- When the energy is nearly maximal, retain almost every vertex and use only very popular sums.
set_option maxHeartbeats 1000000 in
private lemma near_energy (A B : Finset G) (m d : ℝ) (hm : 0 < m) (hd : 0 ≤ d)
    (hd' : d ≤ 1 / 10000) (hA : size A = m) (hB : size B = m)
    (hdef : ∑ x : G, reps A B x * (m - reps A B x) ≤ d * m ^ 3) :
    ∃ U ⊆ A, ∃ V ⊆ B, (1 - 20 * d) * m ≤ size U ∧ (1 - 20 * d) * m ≤ size V ∧
      (1 - 40 * d) * size (U + V) ≤ m := by
  let T := univ.filter (fun x : G => (1 - 10 * d) * m ≤ reps A B x)
  let R (x y : G) := x + y ∈ T
  let L (x : G) := neigh B R x
  let N (y : G) := neigh A (fun y x => R x y) y
  have hmass : (9 / 10) * m ^ 2 ≤ ∑ x ∈ T, reps A B x :=
    tight_mass A B m d hm hd hA hB hdef
  have ht (x : G) (hx : x ∈ T) : (1 - 10 * d) * m ≤ reps A B x := (mem_filter.mp hx).2
  have hT : (9 / 10) * m ≤ size T := by
    have hle : (∑ x ∈ T, reps A B x) ≤ size T * m := by
      rw [← sum_const_size]
      exact sum_le_sum fun x _ => hA ▸ reps_le_left A B x
    refine le_of_mul_le_mul_right ?_ hm
    nlinarith only [hmass, hle]
  have hTpos : 0 < size T := lt_of_lt_of_le (by positivity) hT
  have hpopular : (1 - 10 * d) * m * size T ≤ ∑ x ∈ T, reps A B x := by
    rw [mul_comm, ← sum_const_size]
    exact sum_le_sum ht
  let U := A.filter (fun x => size T / 2 ≤ size (L x))
  let V := B.filter (fun y => size T / 2 ≤ size (N y))
  have hU : (1 - 20 * d) * m ≤ size U := by
    have hle (x : G) : size (L x) ≤ size T := by
      refine size_inj (fun y => x + y) ?_ (fun _ _ _ _ h => add_left_cancel h)
      intro y hy
      exact (mem_neigh.mp hy).2
    simpa only [hA, show 2 * (10 * d) = 20 * d by ring] using
      trim A (fun x => size (L x)) (size T) (10 * d) hTpos (fun x _ => hle x)
        (by rw [hA]; exact hpopular.trans_eq (reps_edges A B T))
  have hV : (1 - 20 * d) * m ≤ size V := by
    have hle (y : G) : size (N y) ≤ size T := by
      refine size_inj (fun x => x + y) ?_ (fun _ _ _ _ h => add_right_cancel h)
      intro x hx
      exact (mem_neigh.mp hx).2
    simpa only [hB, show 2 * (10 * d) = 20 * d by ring] using
      trim B (fun y => size (N y)) (size T) (10 * d) hTpos (fun y _ => hle y)
        (by rw [hB, ← swap_degree A B R]; exact hpopular.trans_eq (reps_edges A B T))
  refine ⟨U, filter_subset _ _, V, filter_subset _ _, hU, hV, ?_⟩
  let F := (T - T) + T
  have hsub : U + V ⊆ F := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    have hx' : size T / 2 ≤ size (L x) := (mem_filter.mp hx).2
    have hy' : size T / 2 ≤ size (N y) := (mem_filter.mp hy).2
    let Bad := (A ×ˢ B).filter (fun p => ¬ R p.1 p.2)
    have hbad : size Bad ≤ m ^ 2 / 10 := by
      have hs := size_split (A ×ˢ B) (fun p => R p.1 p.2)
      rw [size_edges A B R, ← reps_edges A B T, size_product, hA, hB] at hs
      change _ + size Bad = _ at hs
      nlinarith only [hs, hmass]
    by_contra hnot
    have hp : N y ×ˢ L x ⊆ Bad := by
      intro p hp
      obtain ⟨ha, hay⟩ := mem_neigh.mp (mem_product.mp hp).1
      obtain ⟨hb, hxb⟩ := mem_neigh.mp (mem_product.mp hp).2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, ?_⟩
      intro hmid
      apply hnot
      refine mem_add.mpr ⟨(x + p.2) - (p.1 + p.2),
        mem_sub.mpr ⟨_, hxb, _, hmid, rfl⟩, _, hay, ?_⟩
      abel
    have hp' := size_mono hp
    rw [size_product] at hp'
    have hlarge := mul_le_mul
      (show (9 / 20) * m ≤ size (N y) by linarith only [hT, hy'])
      (show (9 / 20) * m ≤ size (L x) by linarith only [hT, hx'])
      (show 0 ≤ (9 / 20 : ℝ) * m by positivity) (size_nonneg _)
    nlinarith only [hp', hbad, hlarge, sq_pos_of_pos hm]
  obtain ⟨t₀, ht₀⟩ : T.Nonempty := card_pos.mp (Nat.cast_pos.mp hTpos)
  let H := F.image (fun z => z - t₀)
  have hsize : size H = size F := by
    exact congrArg (fun n : ℕ => (n : ℝ))
      (card_image_of_injective F (fun _ _ hh => add_right_cancel (by
        simpa only [sub_eq_add_neg] using hh)))
  have hsmall : ∀ z ∈ H, loss A z ≤ 40 * d * m := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨v, hv, t₃, ht₃, rfl⟩ := mem_add.mp hw
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := mem_sub.mp hv
    have h₁ := loss_sub_le A B t₁ t₂
    have h₂ := loss_sub_le A B t₃ t₀
    have h₃ := loss_add A (t₁ - t₂) (t₃ - t₀)
    rw [hA, hB] at h₁ h₂
    rw [show t₁ - t₂ + t₃ - t₀ = t₁ - t₂ + (t₃ - t₀) by abel]
    nlinarith only [h₁, h₂, h₃, ht t₁ ht₁, ht t₂ ht₂, ht t₃ ht₃, ht t₀ ht₀]
  have hbound : size H * ((1 - 40 * d) * m) ≤ m ^ 2 := by
    rw [← sum_const_size, ← hA, ← overlap_all]
    refine (sum_le_sum (g := fun z => size A - loss A z) fun z hz => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ H) fun z _ _ => ?_)
    · have hb := hsmall z hz
      rw [hA]
      nlinarith only [hb]
    · rw [loss]
      simp only [sub_sub_cancel]
      exact size_nonneg _
  rw [hsize] at hbound
  have hfac : 0 ≤ 1 - 40 * d := by linarith only [hd']
  have hF : (1 - 40 * d) * size F ≤ m := by
    refine le_of_mul_le_mul_right ?_ hm
    nlinarith only [hbound]
  exact (mul_le_mul_of_nonneg_left (size_mono hsub) hfac).trans hF

private lemma bernoulli (K : ℝ) (hK : 1 ≤ K) (n : ℕ) :
    1 + (n : ℝ) * (K - 1) ≤ K ^ n := by
  simpa only [show 1 + (K - 1) = K by ring] using
    one_add_mul_le_pow (a := K - 1) (by linarith) n

private lemma keep_size {P m c u : ℝ} (hP : 0 < P) (hm : 0 ≤ m)
    (hc : 1 ≤ P * c) (hu : c * m ≤ u) : P⁻¹ * m ≤ u := by
  refine le_of_mul_le_mul_left ?_ hP
  calc
    P * (P⁻¹ * m) = m := by rw [← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul]
    _ = 1 * m := (one_mul _).symm
    _ ≤ (P * c) * m := mul_le_mul_of_nonneg_right hc hm
    _ = P * (c * m) := mul_assoc _ _ _
    _ ≤ P * u := mul_le_mul_of_nonneg_left hu hP.le

set_option maxHeartbeats 1000000 in
private lemma energy_bsg (A B : Finset G) (m K : ℝ) (hm : 0 < m) (hK : 1 ≤ K)
    (hA : size A = m) (hB : size B = m)
    (hE : K⁻¹ ^ 3 * m ^ 3 ≤ ∑ x : G, reps A B x ^ 2) :
    ∃ U ⊆ A, ∃ V ⊆ B,
      (K ^ (750027 : ℕ))⁻¹ * m ≤ size U ∧ (K ^ (750027 : ℕ))⁻¹ * m ≤ size V ∧
      size (U + V) ≤ K ^ (750027 : ℕ) * size V := by
  let P := K ^ (750027 : ℕ)
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hP : 0 < P := pow_pos hk _
  -- Above this threshold, Bernoulli's inequality gives a factor of two
  -- for each block of 30000 powers. Those factors absorb the fixed losses.
  by_cases hnear : K ≤ 1 + 1 / 30000
  · let d := 1 - K⁻¹ ^ 3
    have hi : K⁻¹ ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left hK (inv_nonneg.mpr hk.le)
      rwa [mul_one, inv_mul_cancel₀ hk.ne'] at hh
    have hi0 : 0 ≤ K⁻¹ := inv_nonneg.mpr hk.le
    have hi3 := pow_le_pow_left₀ hi0 hi 3
    rw [one_pow] at hi3
    have hd : 0 ≤ d := sub_nonneg.mpr hi3
    have hslope : d ≤ 3 * (K - 1) := by
      have hi2 := pow_le_pow_left₀ hi0 hi 2
      rw [one_pow] at hi2
      have hh := mul_le_mul_of_nonneg_left
        (show 1 + K⁻¹ + K⁻¹ ^ 2 ≤ 3 by linarith only [hi, hi2])
        (show 0 ≤ 1 - K⁻¹ by linarith only [hi])
      have hk' := mul_le_mul_of_nonneg_left hK (show 0 ≤ 1 - K⁻¹ by linarith only [hi])
      rw [mul_one, sub_mul, one_mul, inv_mul_cancel₀ hk.ne'] at hk'
      dsimp only [d]
      nlinarith only [hh, hk']
    have hd' : d ≤ 1 / 10000 := by linarith only [hslope, hnear]
    have hdef : ∑ x : G, reps A B x * (m - reps A B x) ≤ d * m ^ 3 := by
      calc
        _ = ∑ x : G, (m * reps A B x - reps A B x ^ 2) := by
          apply sum_congr rfl
          intro x _
          ring
        _ = m ^ 3 - ∑ x : G, reps A B x ^ 2 := by
          rw [sum_sub_distrib, ← mul_sum, reps_all, hA, hB]
          ring
        _ ≤ _ := by dsimp only [d]; nlinarith only [hE]
    obtain ⟨U, hU, V, hV, hu, hv, hsum⟩ := near_energy A B m d hm hd hd' hA hB hdef
    have hB' := (bernoulli K hK 200).trans
      (pow_right_mono₀ hK (show 200 ≤ (750027 : ℕ) by norm_num))
    push_cast at hB'
    have hP60 : 1 ≤ P * (1 - 60 * d) := by
      have hh := mul_le_mul_of_nonneg_right hB' (show 0 ≤ 1 - 60 * d by linarith only [hd'])
      have hh' := mul_le_mul_of_nonneg_left (show (9 / 10 : ℝ) ≤ 1 - 60 * d by linarith only [hd'])
        (show 0 ≤ 200 * (K - 1) by linarith only [hK])
      change _ ≤ P * (1 - 60 * d) at hh
      nlinarith only [hh, hh', hslope]
    have hf : 1 ≤ P * (1 - 20 * d) := hP60.trans
      (mul_le_mul_of_nonneg_left (by linarith only [hd]) hP.le)
    have hprod : 1 ≤ P * (1 - 20 * d) * (1 - 40 * d) := by
      rw [mul_assoc]
      exact hP60.trans (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg d]) hP.le)
    refine ⟨U, hU, V, hV, keep_size hP hm.le hf hu, keep_size hP hm.le hf hv, ?_⟩
    calc
      size (U + V) = 1 * size (U + V) := (one_mul _).symm
      _ ≤ (P * (1 - 20 * d) * (1 - 40 * d)) * size (U + V) :=
        mul_le_mul_of_nonneg_right hprod (size_nonneg _)
      _ = (P * (1 - 20 * d)) * ((1 - 40 * d) * size (U + V)) := mul_assoc _ _ _
      _ ≤ (P * (1 - 20 * d)) * m :=
        mul_le_mul_of_nonneg_left hsum (le_trans zero_le_one hf)
      _ = P * ((1 - 20 * d) * m) := mul_assoc _ _ _
      _ ≤ P * size V := mul_le_mul_of_nonneg_left hv hP.le
  · let a := K⁻¹ ^ 3 / 2
    have ha : 0 < a := by dsimp only [a]; positivity
    have henergy : 2 * a * m ^ 3 ≤ ∑ x : G, reps A B x ^ 2 := by
      dsimp only [a]
      nlinarith only [hE]
    obtain ⟨U, hU, V, hV, hu, hv, hsum⟩ := reps_energy A B m a hm ha hA hB henergy
    have h₂ : (2 : ℝ) ≤ K ^ (30000 : ℕ) := by
      have h := bernoulli K hK 30000
      push_cast at h
      linarith only [h, le_of_not_ge hnear]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h₂ 25
    rw [← pow_mul] at hp
    have hp' := mul_le_mul_of_nonneg_right hp (show 0 ≤ K ^ (27 : ℕ) by positivity)
    rw [← pow_add] at hp'
    have hbig : 33554432 * K ^ (27 : ℕ) ≤ P := by
      norm_num only [Nat.reduceMul, Nat.reduceAdd, OfNat.ofNat] at hp'
      exact hp'
    have haE : a * (2 * K ^ 3) = 1 := by
      calc
        a * (2 * K ^ 3) = (K⁻¹ * K) ^ 3 := by dsimp only [a]; rw [mul_pow]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hk.ne', one_pow]
    have hscale : 0 < 2 * K ^ 3 := by positivity
    have hpa : 8 ≤ P * a := by
      refine le_of_mul_le_mul_right ?_ hscale
      have hpow := pow_right_mono₀ hK (show 3 ≤ (27 : ℕ) by norm_num)
      have hle : 16 * K ^ (3 : ℕ) ≤ 33554432 * K ^ (27 : ℕ) := by
        apply mul_le_mul (by norm_num) hpow (by positivity) (by norm_num)
      calc
        _ = 16 * K ^ (3 : ℕ) := by ring
        _ ≤ P := hle.trans hbig
        _ = _ := by rw [mul_assoc, haE, mul_one]
    have hkeep : P⁻¹ * m ≤ a * m / 8 := by
      have hc : 1 ≤ P * (a / 8) := by nlinarith only [hpa]
      calc
        _ ≤ (a / 8) * m := keep_size hP hm.le hc le_rfl
        _ = _ := by ring
    refine ⟨U, hU, V, hV, hkeep.trans hu, hkeep.trans (hv.trans' ?_), ?_⟩
    · nlinarith only [mul_nonneg ha.le hm.le]
    have hpa9 : 65536 ≤ P * a ^ 9 := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hscale 9)
      have hunit : a ^ 9 * (2 * K ^ 3) ^ 9 = 1 := by rw [← mul_pow, haE, one_pow]
      calc
        _ = 33554432 * K ^ (27 : ℕ) := by ring
        _ ≤ P := hbig
        _ = _ := by rw [mul_assoc, hunit, mul_one]
    refine le_of_mul_le_mul_left ?_ (pow_pos ha 9)
    calc
      _ ≤ 65536 * size V := hsum
      _ ≤ (P * a ^ 9) * size V := mul_le_mul_of_nonneg_right hpa9 (size_nonneg _)
      _ = _ := by ring

private lemma root_cube (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_three (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) :=
  Real.rpow_natCast x 3

private lemma rpow_exponent (x : ℝ) : x ^ (750027 : ℝ) = x ^ (750027 : ℕ) :=
  Real.rpow_natCast x 750027

private lemma statement_reps {n : ℕ} [NeZero n] (A B : Finset (ZMod n)) (x : ZMod n) :
    OMA.S_mo_239094.conv A B x = reps A B x := by
  unfold OMA.S_mo_239094.conv reps size
  apply congrArg (fun s : Finset (ZMod n × ZMod n) => (s.card : ℝ))
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_product, and_assoc]

private lemma statement_add {n : ℕ} [NeZero n] (A B : Finset (ZMod n)) :
    OMA.S_mo_239094.sumset A B = A + B := by
  ext z
  simp only [OMA.S_mo_239094.sumset, mem_image, mem_product, Prod.exists, mem_add]
  aesop

set_option maxHeartbeats 1000000 in
private lemma result (n : ℕ) [NeZero n] (A B : Finset (ZMod n)) (K : ℝ)
    (hK : 1 ≤ K) (hA : A.Nonempty) (hAB : A.card = B.card)
    (hn : K⁻¹ * (A.card : ℝ) * (B.card : ℝ) ^ (1 / (3 : ℝ)) ≤
      OMA.S_mo_239094.convNorm 3 A B) :
    ∃ U ⊆ A, ∃ V ⊆ B,
      K ^ (-(750027 : ℝ)) * (A.card : ℝ) ≤ (U.card : ℝ) ∧
      K ^ (-(750027 : ℝ)) * (B.card : ℝ) ≤ (V.card : ℝ) ∧
      ((OMA.S_mo_239094.sumset U V).card : ℝ) ≤ K ^ (750027 : ℝ) * (V.card : ℝ) := by
  let m := size A
  have hm : 0 < m := size_pos hA
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hB : size B = m := by exact congrArg (fun n : ℕ => (n : ℝ)) hAB.symm
  have hcard : (B.card : ℝ) = m := hB
  unfold OMA.S_mo_239094.convNorm at hn
  simp_rw [statement_reps, rpow_three, hcard] at hn
  change K⁻¹ * m * m ^ (1 / 3 : ℝ) ≤ (∑ x, reps A B x ^ 3) ^ (1 / 3 : ℝ) at hn
  have hpos : 0 ≤ ∑ x : ZMod n, reps A B x ^ 3 :=
    sum_nonneg fun x _ => pow_nonneg (reps_nonneg A B x) _
  have hCube := pow_le_pow_left₀ (show 0 ≤ K⁻¹ * m * m ^ (1 / 3 : ℝ) by positivity) hn 3
  rw [root_cube _ hpos, mul_pow, mul_pow, root_cube _ hm.le] at hCube
  have hcap : (∑ x : ZMod n, reps A B x ^ 3) ≤ m * ∑ x : ZMod n, reps A B x ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    calc
      _ = reps A B x * reps A B x ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (reps_le_left A B x) (sq_nonneg _)
  have hE : K⁻¹ ^ 3 * m ^ 3 ≤ ∑ x : ZMod n, reps A B x ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hm
    nlinarith only [hCube, hcap]
  obtain ⟨U, hU, V, hV, hu, hv, hsum⟩ := energy_bsg A B m K hm hK rfl hB hE
  rw [Real.rpow_neg hk.le, rpow_exponent, hcard]
  exact ⟨U, hU, V, hV, hu, hv, by simpa only [statement_add, size] using hsum⟩
end Additive

end

end Proof_S_mo_239094

theorem OMA.solution : type_of% @OMA.S_mo_239094.main := by
  refine ⟨3, by norm_num, 750027, ?_⟩
  intro n inst A B K hK hA hAB hn
  exact Proof_S_mo_239094.result n A B K hK hA hAB hn
