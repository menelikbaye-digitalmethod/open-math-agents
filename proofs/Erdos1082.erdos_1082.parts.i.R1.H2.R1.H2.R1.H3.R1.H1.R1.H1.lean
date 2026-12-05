import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Geometry given the six-word catalogue for Erdos problem 1082

We prove `OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1`:
assuming the finite six-word catalogue for the symmetric diameter-pentagon polynomial system,
we prove both:
1. For any diameter pentagon `z : Fin 5 → A` with `D.card = 3`, at most 6 points `x ∈ A` have
   at most one distance to `z 0, ..., z 4` outside `D`.
2. For any non-trilinear planar set `A` containing a diameter 5-cycle with
   `distanceMultiplicity A M ≤ 5` and `(distanceSet A).card ≤ 5`, we have `A.card ≤ 11`.
-/

open EuclideanGeometry
open scoped InnerProductSpace

namespace OMA.E1082Geom

private lemma fin5_cases (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  fin_cases k <;> simp

/- ### Part 1: Planar squared distance, cross product, and Gram/Cayley-Menger identities -/

private def dsq (p q : ℝ²) : ℝ := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

private lemma dsq_eq (p q : ℝ²) : dsq p q = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [dsq, Real.dist_eq]

private lemma dsq_comm (p q : ℝ²) : dsq p q = dsq q p := by
  unfold dsq; ring

private def cross (o e f : ℝ²) : ℝ :=
  (e 0 - o 0) * (f 1 - o 1) - (e 1 - o 1) * (f 0 - o 0)

private lemma collinear_of_cross_zero (o e f : ℝ²) (hoe : o ≠ e) (he : cross o e f = 0) :
    Collinear ℝ ({o, e, f} : Set ℝ²) := by
  apply (collinear_iff_of_mem (k := ℝ) (Set.mem_insert o ({e, f} : Set ℝ²))).mpr
  refine ⟨e - o, ?_⟩
  intro x hx
  rcases hx with h | h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  · have hx' : x = f := h
    subst x
    dsimp [cross] at he
    have hev (i : Fin 2) (k : ℝ) : (k • (e - o) +ᵥ o) i = k * (e i - o i) + o i := rfl
    have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
    by_cases h0 : e 0 - o 0 = 0
    · have h1 : e 1 - o 1 ≠ 0 := by
        intro h1
        apply hoe
        ext i
        rcases hfin2 i with rfl | rfl <;> linarith
      refine ⟨(f 1 - o 1) / (e 1 - o 1), ?_⟩
      ext i
      rw [hev]
      rcases hfin2 i with rfl | rfl
      · change f 0 = (f 1 - o 1) / (e 1 - o 1) * (e 0 - o 0) + o 0
        rw [h0, mul_zero, zero_add]
        have hh : f 0 - o 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination -he + (f 1 - o 1) * h0 :
            (e 1 - o 1) * (f 0 - o 0) = 0)).resolve_left h1
        linarith
      · change f 1 = (f 1 - o 1) / (e 1 - o 1) * (e 1 - o 1) + o 1
        field_simp [h1]; ring
    · refine ⟨(f 0 - o 0) / (e 0 - o 0), ?_⟩
      ext i
      rw [hev]
      rcases hfin2 i with rfl | rfl
      · change f 0 = (f 0 - o 0) / (e 0 - o 0) * (e 0 - o 0) + o 0
        field_simp [h0]; ring
      · change f 1 = (f 0 - o 0) / (e 0 - o 0) * (e 1 - o 1) + o 1
        field_simp [h0]
        linear_combination he

private lemma cross_ne_zero_of_not_collinear {o e f : ℝ²} (hoe : o ≠ e)
    (hn : ¬ Collinear ℝ ({o, e, f} : Set ℝ²)) : cross o e f ≠ 0 :=
  fun h => hn (collinear_of_cross_zero o e f hoe h)

private def area (a b c : ℝ) : ℝ := 4 * a * b - (a + b - c) ^ 2

private def gram (a b c d0 d1 d2 e0 e1 e2 h : ℝ) : ℝ :=
  let g := a + b - c
  let u := a + d0 - d1
  let v := b + d0 - d2
  let w := a + e0 - e1
  let z := b + e0 - e2
  2 * b * u * w - g * (u * z + v * w) + 2 * a * v * z - area a b c * (d0 + e0 - h)

private lemma gram_identity (o e f x y : ℝ²) (s : ℝ) :
    gram (s * dsq o e) (s * dsq o f) (s * dsq e f)
      (s * dsq o x) (s * dsq e x) (s * dsq f x)
      (s * dsq o y) (s * dsq e y) (s * dsq f y) (s * dsq x y) = 0 := by
  unfold gram area dsq; ring

private def E_fn (a x y z u w q l : ℝ) : ℝ :=
  let h := fun x y : ℝ => 1 + x - y
  let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
  (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q

private lemma E_fn_eq_neg_two_gram (a x y z u w q l : ℝ) :
    E_fn a x y z u w q l = -2 * gram 1 a 1 x y z u w q l := by
  unfold E_fn gram area; ring

private lemma E_identity (o e f x y : ℝ²) (s a : ℝ)
    (hoe : s * dsq o e = 1) (hof : s * dsq o f = a) (hef : s * dsq e f = 1) :
    E_fn a (s * dsq o x) (s * dsq e x) (s * dsq f x)
      (s * dsq o y) (s * dsq e y) (s * dsq f y) (s * dsq x y) = 0 := by
  rw [E_fn_eq_neg_two_gram]
  have hg := gram_identity o e f x y s
  rw [hoe, hof, hef] at hg
  linarith

/- ### Part 2: Point uniqueness from 3 fixed distances or 3 equal distances -/

private lemma eq_of_lin_perp {o e f x y : ℝ²} (hoe : o ≠ e)
    (hn : ¬ Collinear ℝ ({o, e, f} : Set ℝ²))
    (h1 : (e 0 - o 0) * (x 0 - y 0) + (e 1 - o 1) * (x 1 - y 1) = 0)
    (h2 : (f 0 - o 0) * (x 0 - y 0) + (f 1 - o 1) * (x 1 - y 1) = 0) : x = y := by
  have hc : cross o e f ≠ 0 := cross_ne_zero_of_not_collinear hoe hn
  have hx0 : cross o e f * (x 0 - y 0) = 0 := by
    unfold cross; linear_combination (f 1 - o 1) * h1 - (e 1 - o 1) * h2
  have hx1 : cross o e f * (x 1 - y 1) = 0 := by
    unfold cross; linear_combination -(f 0 - o 0) * h1 + (e 0 - o 0) * h2
  have h0 : x 0 = y 0 := sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left hc)
  have h1' : x 1 = y 1 := sub_eq_zero.mp ((mul_eq_zero.mp hx1).resolve_left hc)
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
  ext i
  rcases hfin2 i with rfl | rfl <;> assumption

private lemma eq_of_three_dists_eq {o e f x y : ℝ²} (hoe : o ≠ e)
    (hn : ¬ Collinear ℝ ({o, e, f} : Set ℝ²))
    (ho : dsq o x = dsq o y) (he : dsq e x = dsq e y) (hf : dsq f x = dsq f y) : x = y := by
  apply eq_of_lin_perp hoe hn
  · unfold dsq at ho he; linear_combination (ho - he) / 2
  · unfold dsq at ho hf; linear_combination (ho - hf) / 2

private lemma eq_of_three_equidist {o e f x y : ℝ²} (hoe : o ≠ e)
    (hn : ¬ Collinear ℝ ({o, e, f} : Set ℝ²))
    (hxe : dsq o x = dsq e x) (hxf : dsq o x = dsq f x)
    (hye : dsq o y = dsq e y) (hyf : dsq o y = dsq f y) : x = y := by
  apply eq_of_lin_perp hoe hn
  · unfold dsq at hxe hye; linear_combination (hxe - hye) / 2
  · unfold dsq at hxf hyf; linear_combination (hxf - hyf) / 2

private lemma exists_three_of_card_ge_three {α : Type*} [DecidableEq α] {T : Finset α}
    (hT : 3 ≤ T.card) : ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, i ≠ j ∧ j ≠ k ∧ i ≠ k := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have h1 : 2 ≤ (T.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase i).card)
  have h2 : 1 ≤ ((T.erase i).erase j).card := by rw [Finset.card_erase_of_mem hj]; omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase i).erase j).card)
  have hj' := Finset.mem_erase.mp hj
  have hk' := Finset.mem_erase.mp hk
  have hk'' := Finset.mem_erase.mp hk'.2
  exact ⟨i, hi, j, hj'.2, k, hk''.2, hj'.1.symm, hk'.1.symm, hk''.1.symm⟩

private lemma eq_of_same_word {p : Fin 5 → ℝ²} (hp : Function.Injective p)
    (hn : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({p i, p j, p k} : Set ℝ²))
    {s a b c tx ty : ℝ} (hs : s ≠ 0) {r : Fin 5 → Fin 4} {x y : ℝ²}
    (hx : ∀ i : Fin 5, (![a, b, c, tx] : Fin 4 → ℝ) (r i) = s * dsq (p i) x)
    (hy : ∀ i : Fin 5, (![a, b, c, ty] : Fin 4 → ℝ) (r i) = s * dsq (p i) y) : x = y := by
  let T3 := Finset.univ.filter (fun i : Fin 5 => r i = 3)
  let Tnot3 := Finset.univ.filter (fun i : Fin 5 => r i ≠ 3)
  have hsum : T3.card + Tnot3.card = 5 := by
    simpa [T3, Tnot3] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (p := fun i : Fin 5 => r i = 3)
  by_cases h3 : 3 ≤ T3.card
  · obtain ⟨i, hi, j, hj, k, hk, hij, hjk, hik⟩ := exists_three_of_card_ge_three h3
    have hri : r i = 3 := (Finset.mem_filter.mp hi).2
    have hrj : r j = 3 := (Finset.mem_filter.mp hj).2
    have hrk : r k = 3 := (Finset.mem_filter.mp hk).2
    have hxi := hx i; rw [hri] at hxi
    have hxj := hx j; rw [hrj] at hxj
    have hxk := hx k; rw [hrk] at hxk
    have hyi := hy i; rw [hri] at hyi
    have hyj := hy j; rw [hrj] at hyj
    have hyk := hy k; rw [hrk] at hyk
    exact eq_of_three_equidist (fun h => hij (hp h)) (hn i j k hij hjk hik)
      (mul_left_cancel₀ hs (hxi.symm.trans hxj))
      (mul_left_cancel₀ hs (hxi.symm.trans hxk))
      (mul_left_cancel₀ hs (hyi.symm.trans hyj))
      (mul_left_cancel₀ hs (hyi.symm.trans hyk))
  · have hnot3 : 3 ≤ Tnot3.card := by omega
    obtain ⟨i, hi, j, hj, k, hk, hij, hjk, hik⟩ := exists_three_of_card_ge_three hnot3
    have hsame : ∀ m ∈ Tnot3, dsq (p m) x = dsq (p m) y := by
      intro m hm
      have hrm : r m ≠ 3 := (Finset.mem_filter.mp hm).2
      have hxm := hx m; have hym := hy m
      have hval : (![a, b, c, tx] : Fin 4 → ℝ) (r m) = (![a, b, c, ty] : Fin 4 → ℝ) (r m) := by
        have h4 : ∀ v : Fin 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by intro v; fin_cases v <;> simp
        rcases h4 (r m) with h | h | h | h
        · rw [h]; rfl
        · rw [h]; rfl
        · rw [h]; rfl
        · exact False.elim (hrm h)
      exact mul_left_cancel₀ hs (hxm.symm.trans (hval.trans hym))
    exact eq_of_three_dists_eq (fun h => hij (hp h)) (hn i j k hij hjk hik)
      (hsame i hi) (hsame j hj) (hsame k hk)

/- ### Part 3: Diameter pentagon rigidity and chord classification -/

private lemma pentagon_short_lt_one {p : Fin 5 → ℝ²} (hp : Function.Injective p)
    {s : ℝ} (hs : 0 < s) (hbd : ∀ i j, s * dsq (p i) (p j) ≤ 1)
    (hedge : ∀ i : Fin 5, s * dsq (p i) (p (i + 1)) = 1) (i : Fin 5) :
    s * dsq (p i) (p (i + 2)) < 1 := by
  have hle : s * dsq (p i) (p (i + 2)) ≤ 1 := hbd i (i + 2)
  by_contra hge
  have heq : s * dsq (p i) (p (i + 2)) = 1 := le_antisymm hle (not_lt.mp hge)
  set a := s * dsq (p i) (p (i + 3))
  set b := s * dsq (p (i + 2)) (p (i + 4))
  have ha_pos : 0 < a := by
    have hne : p i ≠ p (i + 3) := fun h => by
      have : i = i + 3 := hp h; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
    dsimp [a]; rw [dsq_eq]; exact mul_pos hs (sq_pos_of_pos (dist_pos.mpr hne))
  have hb_pos : 0 < b := by
    have hne : p (i + 2) ≠ p (i + 4) := fun h => by
      have : i + 2 = i + 4 := hp h; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
    dsimp [b]; rw [dsq_eq]; exact mul_pos hs (sq_pos_of_pos (dist_pos.mpr hne))
  have ha_le : a ≤ 1 := hbd i (i + 3)
  have hb_le : b ≤ 1 := hbd (i + 2) (i + 4)
  have h23 : s * dsq (p (i + 2)) (p (i + 3)) = 1 := by
    have h := hedge (i + 2)
    rwa [show i + 2 + 1 = i + 3 by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> decide] at h
  have h34 : s * dsq (p (i + 3)) (p (i + 4)) = 1 := by
    have h := hedge (i + 3)
    rwa [show i + 3 + 1 = i + 4 by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> decide] at h
  have h04 : s * dsq (p i) (p (i + 4)) = 1 := by
    rw [dsq_comm]
    have h := hedge (i + 4)
    rwa [show i + 4 + 1 = i by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> decide] at h
  have hg := gram_identity (p i) (p (i + 2)) (p (i + 3)) (p (i + 4)) (p (i + 4)) s
  have h44 : dsq (p (i + 4)) (p (i + 4)) = 0 := by simp [dsq]
  rw [heq, h23, h04, h34, h44, mul_zero] at hg
  have hfac : 2 * a * b * (a + b - 4) = 0 := by
    unfold gram area at hg; linarith only [hg]
  have hpos : 0 < 2 * a * b := by positivity
  have hneg : a + b - 4 < 0 := by linarith only [ha_le, hb_le]
  nlinarith only [hfac, hpos, hneg]

private lemma pentagon_adj_eq {p : Fin 5 → ℝ²} (hp : Function.Injective p)
    {s : ℝ} (hs : 0 < s) (hbd : ∀ i j, s * dsq (p i) (p j) ≤ 1)
    (hedge : ∀ i : Fin 5, s * dsq (p i) (p (i + 1)) = 1)
    (heq : s * dsq (p 0) (p 2) = s * dsq (p 1) (p 3)) :
    let a := s * dsq (p 0) (p 2)
    let b := s * dsq (p 2) (p 4)
    0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
    s * dsq (p 3) (p 0) = (a - 1) ^ 2 ∧
    s * dsq (p 4) (p 1) = b ∧
    a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 := by
  intro a b
  have ha_pos : 0 < a := by
    dsimp [a]; rw [dsq_eq]
    exact mul_pos hs (sq_pos_of_pos (dist_pos.mpr (fun h => (by decide : (0 : Fin 5) ≠ 2) (hp h))))
  have ha_lt : a < 1 := pentagon_short_lt_one hp hs hbd hedge 0
  have hb_pos : 0 < b := by
    dsimp [b]; rw [dsq_eq]
    exact mul_pos hs (sq_pos_of_pos (dist_pos.mpr (fun h => (by decide : (2 : Fin 5) ≠ 4) (hp h))))
  have hb_lt : b < 1 := pentagon_short_lt_one hp hs hbd hedge 2
  set t := s * dsq (p 0) (p 3)
  set x := s * dsq (p 1) (p 4)
  have h12 : s * dsq (p 1) (p 2) = 1 := hedge 1
  have h10 : s * dsq (p 1) (p 0) = 1 := by rw [dsq_comm]; exact hedge 0
  have h20 : s * dsq (p 2) (p 0) = a := by rw [dsq_comm]
  have h13 : s * dsq (p 1) (p 3) = a := heq.symm
  have h23 : s * dsq (p 2) (p 3) = 1 := hedge 2
  have h04 : s * dsq (p 0) (p 4) = 1 := by rw [dsq_comm]; exact hedge 4
  have h34 : s * dsq (p 3) (p 4) = 1 := hedge 3
  have h33 : dsq (p 3) (p 3) = 0 := by simp [dsq]
  have hg1 := gram_identity (p 1) (p 2) (p 0) (p 3) (p 3) s
  rw [h12, h10, h20, h13, h23, h33, mul_zero] at hg1
  have hfac1 : (t - (a - 1) ^ 2) * (t - (1 + 2 * a)) = 0 := by
    unfold gram area at hg1; linarith
  have ht_le : t ≤ 1 := hbd 0 3
  have ht_eq : t = (a - 1) ^ 2 := by
    rcases mul_eq_zero.mp hfac1 with h | h <;> linarith
  have h30 : s * dsq (p 3) (p 0) = (a - 1) ^ 2 := by rw [dsq_comm]; exact ht_eq
  have hg2 := gram_identity (p 1) (p 2) (p 0) (p 3) (p 4) s
  rw [h12, h10, h20, h13, h23, h04, h34] at hg2
  change gram 1 1 a a 1 t x b 1 1 = 0 at hg2
  rw [ht_eq] at hg2
  have hfac2 : a * (1 - a) * (4 - a) * (x - b) = 0 := by
    unfold gram area at hg2; linarith
  have hxb : x = b := by
    have hcoeff : a * (1 - a) * (4 - a) ≠ 0 := by nlinarith
    linarith [(mul_eq_zero.mp hfac2).resolve_left hcoeff]
  have h41 : s * dsq (p 4) (p 1) = b := by rw [dsq_comm]; exact hxb
  have hE := E_identity (p 0) (p 1) (p 2) (p 4) (p 4) s a (hedge 0) rfl (hedge 1)
  have h44 : dsq (p 4) (p 4) = 0 := by simp [dsq]
  have h14 : s * dsq (p 1) (p 4) = b := hxb
  rw [h04, h14, h44, mul_zero] at hE
  have hpoly : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 := by
    unfold E_fn at hE; linarith only [hE]
  exact ⟨ha_pos, ha_lt, hb_pos, hb_lt, h30, h41, hpoly⟩

private lemma pentagon_shared_eq {p : Fin 5 → ℝ²} (hp : Function.Injective p)
    {s : ℝ} (hs : 0 < s) (hbd : ∀ i j, s * dsq (p i) (p j) ≤ 1)
    (hedge : ∀ i : Fin 5, s * dsq (p i) (p (i + 1)) = 1)
    (heq : s * dsq (p 0) (p 2) = s * dsq (p 0) (p 3)) :
    s * dsq (p 1) (p 3) = s * dsq (p 2) (p 4) := by
  set u := s * dsq (p 0) (p 2)
  set w1 := s * dsq (p 1) (p 3)
  set w2 := s * dsq (p 2) (p 4)
  have hu_pos : 0 < u := by
    dsimp [u]; rw [dsq_eq]
    exact mul_pos hs (sq_pos_of_pos (dist_pos.mpr (fun h => (by decide : (0 : Fin 5) ≠ 2) (hp h))))
  have hw1_le : w1 ≤ 1 := hbd 1 3
  have hw2_le : w2 ≤ 1 := hbd 2 4
  have h23 : s * dsq (p 2) (p 3) = 1 := hedge 2
  have h32 : s * dsq (p 3) (p 2) = 1 := by rw [dsq_comm]; exact hedge 2
  have h20 : s * dsq (p 2) (p 0) = u := by rw [dsq_comm]
  have h30 : s * dsq (p 3) (p 0) = u := by rw [dsq_comm]; exact heq.symm
  have h21 : s * dsq (p 2) (p 1) = 1 := by rw [dsq_comm]; exact hedge 1
  have h31 : s * dsq (p 3) (p 1) = w1 := by rw [dsq_comm]
  have h01 : s * dsq (p 0) (p 1) = 1 := hedge 0
  have h34 : s * dsq (p 3) (p 4) = 1 := hedge 3
  have h04 : s * dsq (p 0) (p 4) = 1 := by rw [dsq_comm]; exact hedge 4
  have h11 : dsq (p 1) (p 1) = 0 := by simp [dsq]
  have h44 : dsq (p 4) (p 4) = 0 := by simp [dsq]
  have hg1 := gram_identity (p 2) (p 3) (p 0) (p 1) (p 1) s
  rw [h23, h20, h30, h21, h31, h01, h11, mul_zero] at hg1
  have hcm1 : 4 * u * (w1 - 3 / 2) ^ 2 = (4 - u) * (4 * u - 1) := by
    unfold gram area at hg1; linarith
  have hg2 := gram_identity (p 3) (p 2) (p 0) (p 4) (p 4) s
  rw [h32, h30, h20, h34, h04, h44, mul_zero] at hg2
  have hcm2 : 4 * u * (w2 - 3 / 2) ^ 2 = (4 - u) * (4 * u - 1) := by
    unfold gram area at hg2; linarith
  have hsq : (w1 - 3 / 2) ^ 2 = (w2 - 3 / 2) ^ 2 := by nlinarith
  have hfac : (w1 - w2) * (w1 + w2 - 3) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h | h <;> linarith

private lemma sym_collapse_iff {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hpoly : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    (a = (a - 1) ^ 2 ∨ a = b ∨ b = (a - 1) ^ 2) → a = b ∧ a = (a - 1) ^ 2 := by
  rintro (h1 | h2 | h3)
  · have hb_eq : b ^ 2 - 3 * b + 1 = 0 := by
      have : a ^ 2 - 3 * a + 1 = 0 := by linarith
      linear_combination hpoly - b * this
    have hfac : (a - b) * (a + b - 3) = 0 := by
      have : a ^ 2 - 3 * a + 1 = 0 := by linarith
      linarith
    have hab : a = b := by rcases mul_eq_zero.mp hfac with h | h <;> linarith
    exact ⟨hab, h1⟩
  · subst h2
    have hfac : (a + 1) * (a ^ 2 - 3 * a + 1) = 0 := by linarith
    have hquad : a ^ 2 - 3 * a + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (by linarith)
    exact ⟨rfl, by linarith⟩
  · subst h3
    have hfac : a * (2 * a - 3) * (a ^ 2 - 3 * a + 1) = 0 := by linarith
    have hquad : a ^ 2 - 3 * a + 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (by nlinarith)
    exact ⟨by linarith, by linarith⟩

/-- Any diameter pentagon with non-injective short chords has a cyclic shift whose short
chord squares are `![a, a, b, (a - 1) ^ 2, b]` satisfying `a^2*b + b^2 - 3*a*b - 2*b + 1 = 0`. -/
private lemma pentagon_of_not_inj {p : Fin 5 → ℝ²} (hp : Function.Injective p)
    {s : ℝ} (hs : 0 < s) (hbd : ∀ i j, s * dsq (p i) (p j) ≤ 1)
    (hedge : ∀ i : Fin 5, s * dsq (p i) (p (i + 1)) = 1)
    (hnotinj : ¬ Function.Injective (fun i : Fin 5 => s * dsq (p i) (p (i + 2)))) :
    ∃ (k0 : Fin 5) (a b : ℝ),
      0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
      ∀ i : Fin 5, s * dsq (p (i + k0)) (p (i + 2 + k0)) =
        (![a, a, b, (a - 1) ^ 2, b] : Fin 5 → ℝ) i := by
  have hex_adj : ∃ k0 : Fin 5,
      s * dsq (p k0) (p (k0 + 2)) = s * dsq (p (k0 + 1)) (p (k0 + 3)) := by
    have hshift_shared : ∀ k : Fin 5,
        s * dsq (p k) (p (k + 2)) = s * dsq (p k) (p (k + 3)) →
        s * dsq (p (k + 1)) (p (k + 1 + 2)) = s * dsq (p (k + 1 + 1)) (p (k + 1 + 3)) := by
      intro k hk
      let q : Fin 5 → ℝ² := fun i => p (i + k)
      have hq : Function.Injective q := fun i j h => add_right_cancel (hp h)
      have hq_edge : ∀ i : Fin 5, s * dsq (q i) (q (i + 1)) = 1 := fun i => by
        have : (i + k) + 1 = (i + 1) + k := add_right_comm i k 1
        dsimp [q]; rw [← this]; exact hedge (i + k)
      have hq_eq : s * dsq (q 0) (q 2) = s * dsq (q 0) (q 3) := by
        dsimp [q]; simpa [add_comm] using hk
      have hres := pentagon_shared_eq hq hs (fun i j => hbd _ _) hq_edge hq_eq
      dsimp [q] at hres
      have h1 : (1 : Fin 5) + k = k + 1 := add_comm 1 k
      have h2 : (2 : Fin 5) + k = k + 1 + 1 := by rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;> decide
      have h3 : (3 : Fin 5) + k = k + 1 + 2 := by rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;> decide
      have h4 : (4 : Fin 5) + k = k + 1 + 3 := by rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;> decide
      rwa [h1, h2, h3, h4] at hres
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨i, j, hij, hne⟩ := hnotinj
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact ⟨0, hij⟩
    · exact ⟨3, hshift_shared 2 (by simpa [dsq_comm] using hij.symm)⟩
    · exact ⟨1, hshift_shared 0 (by simpa [dsq_comm] using hij)⟩
    · exact ⟨4, by simpa using hij.symm⟩
    · exact ⟨0, hij.symm⟩
    · exact False.elim (hne rfl)
    · exact ⟨1, hij⟩
    · exact ⟨4, hshift_shared 3 (by simpa [dsq_comm] using hij.symm)⟩
    · exact ⟨2, hshift_shared 1 (by simpa [dsq_comm] using hij)⟩
    · exact ⟨3, hshift_shared 2 (by simpa [dsq_comm] using hij)⟩
    · exact ⟨1, hij.symm⟩
    · exact False.elim (hne rfl)
    · exact ⟨2, hij⟩
    · exact ⟨0, by simpa using hshift_shared 4 (by simpa [dsq_comm] using hij.symm)⟩
    · exact ⟨1, hshift_shared 0 (by simpa [dsq_comm] using hij.symm)⟩
    · exact ⟨4, hshift_shared 3 (by simpa [dsq_comm] using hij)⟩
    · exact ⟨2, hij.symm⟩
    · exact False.elim (hne rfl)
    · exact ⟨3, hij⟩
    · exact ⟨4, by simpa using hij⟩
    · exact ⟨2, hshift_shared 1 (by simpa [dsq_comm] using hij.symm)⟩
    · exact ⟨0, by simpa using hshift_shared 4 (by simpa [dsq_comm] using hij)⟩
    · exact ⟨3, hij.symm⟩
    · exact False.elim (hne rfl)
  obtain ⟨k0, hk0⟩ := hex_adj
  let q : Fin 5 → ℝ² := fun i => p (i + k0)
  have hq : Function.Injective q := fun i j h => add_right_cancel (hp h)
  have hq_edge : ∀ i : Fin 5, s * dsq (q i) (q (i + 1)) = 1 := fun i => by
    have : (i + k0) + 1 = (i + 1) + k0 := add_right_comm i k0 1
    dsimp [q]; rw [← this]; exact hedge (i + k0)
  have hq_adj : s * dsq (q 0) (q 2) = s * dsq (q 1) (q 3) := by
    dsimp [q]; simpa [add_comm] using hk0
  have ⟨ha0, ha1, hb0, hb1, h30, h41, hpoly⟩ :=
    pentagon_adj_eq hq hs (fun i j => hbd _ _) hq_edge hq_adj
  refine ⟨k0, s * dsq (q 0) (q 2), s * dsq (q 2) (q 4), ha0, ha1, hb0, hb1, hpoly, ?_⟩
  intro i
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · simp [q]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact hq_adj.symm
  · simp [q]
  · simp only [Matrix.cons_val]; exact h30
  · simp only [Matrix.cons_val]; exact h41

/- ### Part 4: Regular pentagon with ≤ 4 non-diameter distances has ≤ 5 external points -/

private lemma regular_pentagon_le_five {A S : Finset ℝ²} (hNT : NonTrilinear (A : Set ℝ²))
    (hSA : S ⊆ A) {p : Fin 5 → ℝ²} (hpA : ∀ i, p i ∈ A) (hpS : ∀ i, p i ∉ S)
    (hp : Function.Injective p) {s a : ℝ} (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1)
    (hedge : ∀ i : Fin 5, s * dsq (p i) (p (i + 1)) = 1)
    (hshort : ∀ i : Fin 5, s * dsq (p i) (p (i + 2)) = a)
    (hcard4 : ∀ x ∈ S, (Finset.univ.image (fun i : Fin 5 => dist (p i) x)).card ≤ 4) :
    S.card ≤ 5 := by
  classical
  let q : Fin 5 → ℝ² := fun k => p (k + k)
  have hqA : ∀ k, q k ∈ A := fun k => hpA (k + k)
  have hqS : ∀ k, q k ∉ S := fun k => hpS (k + k)
  have hqInj : Function.Injective q := by
    intro i j hij
    have h2 := hp hij
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h2 (by decide)
  have hq_dsq : ∀ k l : Fin 5,
      s * dsq (q k) (q l) = if k = l then 0 else if l = k + 1 ∨ k = l + 1 then a else 1 := by
    have hshort' : ∀ {i j : Fin 5}, j = i + 2 → s * dsq (p i) (p j) = a := fun h => h ▸ hshort _
    have hedge' : ∀ {i j : Fin 5}, j = i + 1 → s * dsq (p i) (p j) = 1 := fun h => h ▸ hedge _
    intro k l
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases l with rfl | rfl | rfl | rfl | rfl <;>
      simp only [q, Fin.reduceAdd, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte] <;>
      first
      | (simp [dsq]; done)
      | exact hshort' (by decide)
      | (rw [dsq_comm]; exact hshort' (by decide))
      | exact hedge' (by decide)
      | (rw [dsq_comm]; exact hedge' (by decide))
  let O : ℝ² := (1 / 5 : ℝ) • ∑ k : Fin 5, q k
  let v : Fin 5 → ℝ² := fun k => q k - O
  have hv_sum : ∑ k : Fin 5, v k = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, O]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hv_diff_sq : ∀ k l : Fin 5,
      ‖v k - v l‖ ^ 2 = (if k = l then 0 else if l = k + 1 ∨ k = l + 1 then a else 1) / s := by
    intro k l
    have h1 : ‖v k - v l‖ ^ 2 = dsq (q k) (q l) := by
      rw [dsq_eq, dist_eq_norm]; simp [v]
    rw [h1, ← hq_dsq k l]; field_simp [hs.ne']
  have hv_norm_sq : ∀ k : Fin 5, ‖v k‖ ^ 2 = (a + 1) / (5 * s) := by
    have hsum_eq : ∀ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 5 * ‖v k‖ ^ 2 + ∑ l : Fin 5, ‖v l‖ ^ 2 := by
      intro k
      have hterm : ∀ l : Fin 5, ‖v k - v l‖ ^ 2 = ‖v k‖ ^ 2 + ‖v l‖ ^ 2 - 2 * ⟪v k, v l⟫_ℝ := by
        intro l; rw [norm_sub_sq_real]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul,
        ← Finset.mul_sum, ← inner_sum, hv_sum, inner_zero_right, mul_zero, sub_zero]
      norm_num
    have hsum_val : ∀ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 2 * (a + 1) / s := by
      intro k
      simp_rw [hv_diff_sq]
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Fin.sum_univ_five, Fin.reduceAdd, Fin.reduceEq, or_self, or_true, true_or,
          ↓reduceIte]; ring)
    have htot : ∑ l : Fin 5, ‖v l‖ ^ 2 = (a + 1) / s := by
      have h1 : ∑ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 10 * (a + 1) / s := by
        simp [hsum_val]; ring
      have h2 : ∑ k : Fin 5, ∑ l : Fin 5, ‖v k - v l‖ ^ 2 = 10 * ∑ l : Fin 5, ‖v l‖ ^ 2 := by
        simp_rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
        norm_num; ring
      have h10 : 10 * (a + 1) / s = 10 * ((a + 1) / s) := by ring
      linarith
    intro k
    have := hsum_eq k
    rw [hsum_val k, htot] at this
    have h5 : 2 * (a + 1) / s = 5 * ((a + 1) / (5 * s)) + (a + 1) / s := by field_simp [hs.ne']; ring
    linarith
  have hv_inner : ∀ k l : Fin 5,
      2 * ⟪v k, v l⟫_ℝ = 2 * ((a + 1) / (5 * s)) -
        (if k = l then 0 else if l = k + 1 ∨ k = l + 1 then a else 1) / s := by
    intro k l
    have hsub := norm_sub_sq_real (v k) (v l)
    rw [hv_norm_sq k, hv_norm_sq l, hv_diff_sq k l] at hsub
    linarith
  let onAxis (k : Fin 5) (z : ℝ²) : Prop := ∃ t : ℝ, z - O = t • v k
  have hmem_axis : ∀ z ∈ S, ∃ k : Fin 5, onAxis k z := by
    intro z hz
    have hlt5 : (Finset.univ.image (fun k : Fin 5 => dist (q k) z)).card < 5 := by
      have hsub : Finset.univ.image (fun k : Fin 5 => dist (q k) z) ⊆
          Finset.univ.image (fun i : Fin 5 => dist (p i) z) := by
        intro d hd
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_image.mpr ⟨k + k, Finset.mem_univ _, rfl⟩
      exact Nat.lt_of_le_of_lt (Finset.card_le_card hsub) (Nat.lt_succ_of_le (hcard4 z hz))
    have hnotinj : ¬ Function.Injective (fun k : Fin 5 => dist (q k) z) := by
      intro hinj
      have := Finset.card_image_of_injective Finset.univ hinj
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨i, j, hij, hne⟩ := hnotinj
    set k : Fin 5 := 3 * (i + j)
    refine ⟨k, ?_⟩
    have horth_z : ⟪z - O, v i - v j⟫_ℝ = 0 := by
      have hsq : ‖(z - O) - v i‖ ^ 2 = ‖(z - O) - v j‖ ^ 2 := by
        have h1 : (z - O) - v i = z - q i := by simp [v]
        have h2 : (z - O) - v j = z - q j := by simp [v]
        rw [h1, h2, ← dist_eq_norm, ← dist_eq_norm, dist_comm z, dist_comm z, hij]
      rw [norm_sub_sq_real (z - O) (v i), norm_sub_sq_real (z - O) (v j), hv_norm_sq i, hv_norm_sq j] at hsq
      rw [inner_sub_right]
      linarith
    have horth_k : ⟪v k, v i - v j⟫_ℝ = 0 := by
      rw [inner_sub_right]
      have hki := hv_inner k i
      have hkj := hv_inner k j
      have hsym_all : ∀ a b : Fin 5, a ≠ b →
          (3 * (a + b) = a ↔ 3 * (a + b) = b) ∧
          ((a = 3 * (a + b) + 1 ∨ 3 * (a + b) = a + 1) ↔
           (b = 3 * (a + b) + 1 ∨ 3 * (a + b) = b + 1)) := by decide
      have hsym := hsym_all i j hne
      dsimp only [k] at hki hkj
      simp only [hsym.1, hsym.2] at hki
      linarith
    have hd_ne : v i - v j ≠ 0 := by
      intro h0
      have : q i = q j := by
        have : q i - O = q j - O := sub_eq_zero.mp h0
        exact sub_left_injective this
      exact hne (hqInj this)
    have hvk_ne : v k ≠ 0 := by
      intro h0
      have := hv_norm_sq k
      rw [h0, norm_zero, zero_pow (by decide)] at this
      have hpos : 0 < (a + 1) / (5 * s) := by positivity
      linarith
    have hi2 : ∀ u w : ℝ², ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 := fun u w => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [mul_comm]
    rw [hi2] at horth_z horth_k
    set d := v i - v j
    have hd01 : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hd_ne; ext m
      have hfin2 : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases hfin2 with rfl | rfl <;> [exact hall.1; exact hall.2]
    have hdet : (z - O) 0 * (v k) 1 - (z - O) 1 * (v k) 0 = 0 := by
      rcases hd01 with hd0 | hd1
      · have hmul : d 0 * ((z - O) 0 * (v k) 1 - (z - O) 1 * (v k) 0) = 0 := by
          linear_combination (v k) 1 * horth_z - (z - O) 1 * horth_k
        exact (mul_eq_zero.mp hmul).resolve_left hd0
      · have hmul : d 1 * ((z - O) 0 * (v k) 1 - (z - O) 1 * (v k) 0) = 0 := by
          linear_combination (z - O) 0 * horth_k - (v k) 0 * horth_z
        exact (mul_eq_zero.mp hmul).resolve_left hd1
    have hv01 : (v k) 0 ≠ 0 ∨ (v k) 1 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hvk_ne; ext m
      have hfin2 : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases hfin2 with rfl | rfl <;> [exact hall.1; exact hall.2]
    rcases hv01 with hv0 | hv1
    · refine ⟨(z - O) 0 / (v k) 0, ?_⟩
      ext m; have hfin2 : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases hfin2 with rfl | rfl
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hv0]
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hv0]; linarith
    · refine ⟨(z - O) 1 / (v k) 1, ?_⟩
      ext m; have hfin2 : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases hfin2 with rfl | rfl
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hv1]; linarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hv1]
  have haxis_le1 : ∀ k : Fin 5, (S.filter (fun z => onAxis k z)).card ≤ 1 := by
    intro k
    rw [Finset.card_le_one]
    intro z1 hz1 z2 hz2
    simp only [Finset.mem_filter] at hz1 hz2
    by_contra hne
    obtain ⟨t1, ht1⟩ := hz1.2
    obtain ⟨t2, ht2⟩ := hz2.2
    have hqne1 : q k ≠ z1 := fun h => hqS k (h ▸ hz1.1)
    have hqne2 : q k ≠ z2 := fun h => hqS k (h ▸ hz2.1)
    have hcol : Collinear ℝ ({q k, z1, z2} : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨O, q k - O, ?_⟩
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨t1, by simp [← ht1, v]⟩
      · exact ⟨t2, by simp [← ht2, v]⟩
    exact hNT (hqA k) (hSA hz1.1) (hSA hz2.1) hqne1 hne hqne2 hcol
  have hsub : S ⊆ Finset.univ.biUnion (fun k : Fin 5 => S.filter (fun z => onAxis k z)) := by
    intro z hz
    obtain ⟨k, hk⟩ := hmem_axis z hz
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hz, hk⟩⟩
  calc S.card
      ≤ (Finset.univ.biUnion (fun k : Fin 5 => S.filter (fun z => onAxis k z))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k : Fin 5, (S.filter (fun z => onAxis k z)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin 5, 1 := Finset.sum_le_sum (fun k _ => haxis_le1 k)
    _ = 5 := by simp

/- ### Part 5: Main theorem combining the catalogue and both geometric conjuncts -/

set_option maxHeartbeats 1200000 in
private lemma main_geom :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  rintro ⟨W, hWcard, hWmem⟩ A hNT M hM hbd
  let s : ℝ := (M ^ 2)⁻¹
  have hs : 0 < s := inv_pos.mpr (sq_pos_of_pos hM)
  -- First prove the second conjunct (for any diameter pentagon with D.card = 3)
  have hconj2 : ∀ z : Fin 5 → A, Function.Injective z → (∀ i, dist (z i).1 (z (i + 1)).1 = M) →
      let D := Finset.univ.image (fun i : Fin 5 => dist (z i).1 (z (i + 2)).1)
      D.card = 3 →
      (A.filter fun x => (Finset.univ.image (fun i : Fin 5 => dist (z i).1 x) \ D).card ≤ 1).card ≤ 6 := by
    intro z hz hedge D hDcard
    let p : Fin 5 → ℝ² := fun i => (z i).1
    have hp : Function.Injective p := fun i j h => hz (Subtype.ext h)
    have hp_bd : ∀ i j : Fin 5, s * dsq (p i) (p j) ≤ 1 := by
      intro i j
      rw [dsq_eq]
      have h1 : dist (p i) (p j) ≤ M := hbd (z i) (z j)
      have h2 : dist (p i) (p j) ^ 2 ≤ M ^ 2 := by nlinarith [dist_nonneg (x := p i) (y := p j)]
      calc s * dist (p i) (p j) ^ 2 ≤ s * M ^ 2 := mul_le_mul_of_nonneg_left h2 hs.le
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hM.ne')
    have hp_edge : ∀ i : Fin 5, s * dsq (p i) (p (i + 1)) = 1 := by
      intro i; rw [dsq_eq]; dsimp [s, p]; rw [hedge i]; exact inv_mul_cancel₀ (pow_ne_zero 2 hM.ne')
    have hnotinj : ¬ Function.Injective (fun i : Fin 5 => s * dsq (p i) (p (i + 2))) := by
      intro hinj
      have hinj_d : Function.Injective (fun i : Fin 5 => dist (z i).1 (z (i + 2)).1) := by
        intro i j hij
        apply hinj
        simp only [dsq_eq, p, hij]
      have hcard5 : D.card = 5 := by
        dsimp [D]; rw [Finset.card_image_of_injective _ hinj_d, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k0, a, b, ha0, ha1, hb0, hb1, hpoly, hchords⟩ :=
      pentagon_of_not_inj hp hs hp_bd hp_edge hnotinj
    let p' : Fin 5 → ℝ² := fun i => p (i + k0)
    have hp' : Function.Injective p' := fun i j h => add_right_cancel (hp h)
    have hp'_edge : ∀ i : Fin 5, s * dsq (p' i) (p' (i + 1)) = 1 := by
      intro i
      have : (i + k0) + 1 = (i + 1) + k0 := add_right_comm i k0 1
      dsimp [p']; rw [← this]; exact hp_edge (i + k0)
    have hp'_short : ∀ i : Fin 5, s * dsq (p' i) (p' (i + 2)) =
        (![a, a, b, (a - 1) ^ 2, b] : Fin 5 → ℝ) i := by
      intro i
      have : i + 2 + k0 = (i + 2) + k0 := rfl
      exact hchords i
    have hp'_nontri : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
        ¬ Collinear ℝ ({p' i, p' j, p' k} : Set ℝ²) := by
      intro i j k hij hjk hik
      exact hNT (z (i + k0)).2 (z (j + k0)).2 (z (k + k0)).2
        (fun h => hij (hp' h)) (fun h => hjk (hp' h)) (fun h => hik (hp' h))
    -- Because D.card = 3, a, b, (a - 1)^2 must be pairwise distinct!
    have hdistinct : a ≠ (a - 1) ^ 2 ∧ a ≠ b ∧ b ≠ (a - 1) ^ 2 := by
      by_contra hnot
      have hcol_hyp : a = (a - 1) ^ 2 ∨ a = b ∨ b = (a - 1) ^ 2 := by tauto
      have ⟨hab, haa1⟩ := sym_collapse_iff ha0 ha1 hb0 hb1 hpoly hcol_hyp
      have hsub1 : D ⊆ {dist (p' 0) (p' 2)} := by
        intro d hd
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
        rw [Finset.mem_singleton]
        have hsq : s * dist (z i).1 (z (i + 2)).1 ^ 2 = s * dist (p' 0) (p' 2) ^ 2 := by
          rw [← dsq_eq, ← dsq_eq]
          have hi_eq : s * dsq (p' (i - k0)) (p' (i - k0 + 2)) =
              (![a, a, b, (a - 1) ^ 2, b] : Fin 5 → ℝ) (i - k0) := hp'_short (i - k0)
          have h0_eq : s * dsq (p' 0) (p' 2) = a := hp'_short 0
          have hidx1 : (i - k0) + k0 = i := sub_add_cancel i k0
          have hidx2 : (i - k0 + 2) + k0 = i + 2 := by
            rw [add_right_comm, sub_add_cancel]
          dsimp [p'] at hi_eq
          rw [hidx1, hidx2] at hi_eq
          rw [h0_eq, hi_eq]
          rcases fin5_cases (i - k0) with h | h | h | h | h <;> rw [h] <;> simp [hab.symm, haa1.symm]
        have hsq' : dist (z i).1 (z (i + 2)).1 ^ 2 = dist (p' 0) (p' 2) ^ 2 :=
          mul_left_cancel₀ hs.ne' hsq
        nlinarith [dist_nonneg (x := (z i).1) (y := (z (i + 2)).1), dist_nonneg (x := p' 0) (y := p' 2)]
      have : D.card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
      omega
    -- Characterization of membership in D via squared distance
    have hD_iff : ∀ d : ℝ, 0 ≤ d → (d ∈ D ↔ s * d ^ 2 = a ∨ s * d ^ 2 = b ∨ s * d ^ 2 = (a - 1) ^ 2) := by
      intro d hd0
      constructor
      · intro hd
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
        have hi := hp'_short (i - k0)
        have hidx1 : (i - k0) + k0 = i := sub_add_cancel i k0
        have hidx2 : (i - k0 + 2) + k0 = i + 2 := by rw [add_right_comm, sub_add_cancel]
        dsimp [p'] at hi
        rw [hidx1, hidx2, dsq_eq] at hi
        rw [hi]
        rcases fin5_cases (i - k0) with h | h | h | h | h <;> rw [h] <;> simp
      · intro hval
        have hex : ∃ i : Fin 5, s * d ^ 2 = s * dsq (p' i) (p' (i + 2)) := by
          rcases hval with h | h | h
          · exact ⟨0, by rw [hp'_short 0]; exact h⟩
          · exact ⟨2, by rw [hp'_short 2]; exact h⟩
          · exact ⟨3, by rw [hp'_short 3]; exact h⟩
        obtain ⟨i, hi⟩ := hex
        rw [dsq_eq] at hi
        have hdeq : d = dist (p' i) (p' (i + 2)) := by
          have hsq := mul_left_cancel₀ hs.ne' hi
          nlinarith [dist_nonneg (x := p' i) (y := p' (i + 2))]
        rw [hdeq]
        have hidx : (i + 2) + k0 = (i + k0) + 2 := add_right_comm i 2 k0
        dsimp [p']
        rw [hidx]
        exact Finset.mem_image.mpr ⟨i + k0, Finset.mem_univ _, rfl⟩
    -- Define the filtered set F and assign each x ∈ F a word r_x and fourth value t_x
    let F := A.filter fun x => (Finset.univ.image (fun i : Fin 5 => dist (z i).1 x) \ D).card ≤ 1
    have hex_word : ∀ x ∈ F, ∃ (r : Fin 5 → Fin 4) (t : ℝ),
        t ≠ b ∧ t ≠ (a - 1) ^ 2 ∧
        (∀ i : Fin 5, (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i) = s * dsq (p' i) x) ∧
        (256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val) ∈ W a := by
      intro x hx
      have hcard_out : (Finset.univ.image (fun i : Fin 5 => dist (z i).1 x) \ D).card ≤ 1 :=
        (Finset.mem_filter.mp hx).2
      let out := Finset.univ.image (fun i : Fin 5 => dist (z i).1 x) \ D
      have hex_t : ∃ t : ℝ, t ≠ b ∧ t ≠ (a - 1) ^ 2 ∧
          ∀ i : Fin 5, s * dsq (p' i) x = a ∨ s * dsq (p' i) x = b ∨
            s * dsq (p' i) x = (a - 1) ^ 2 ∨ s * dsq (p' i) x = t := by
        by_cases hemp : out = ∅
        · refine ⟨2, by linarith, by nlinarith, fun i => ?_⟩
          have hmem : dist (p' i) x ∈ D := by
            by_contra hnot
            have : dist (p' i) x ∈ out :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i + k0, Finset.mem_univ _, rfl⟩, hnot⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          rw [dsq_eq]
          rcases (hD_iff _ dist_nonneg).mp hmem with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · obtain ⟨d0, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hout_eq : out = {d0} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            refine ⟨hd0, fun d hd => ?_⟩
            exact Finset.card_le_one.mp hcard_out d hd d0 hd0
          have hd0_nonneg : 0 ≤ d0 := by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hd0).1
            exact dist_nonneg
          have hd0_notD : d0 ∉ D := (Finset.mem_sdiff.mp hd0).2
          have ht_ne : s * d0 ^ 2 ≠ b ∧ s * d0 ^ 2 ≠ (a - 1) ^ 2 := by
            constructor
            · intro h; exact hd0_notD ((hD_iff d0 hd0_nonneg).mpr (Or.inr (Or.inl h)))
            · intro h; exact hd0_notD ((hD_iff d0 hd0_nonneg).mpr (Or.inr (Or.inr h)))
          refine ⟨s * d0 ^ 2, ht_ne.1, ht_ne.2, fun i => ?_⟩
          by_cases hmem : dist (p' i) x ∈ D
          · rw [dsq_eq]
            rcases (hD_iff _ dist_nonneg).mp hmem with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · have : dist (p' i) x ∈ out :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i + k0, Finset.mem_univ _, rfl⟩, hmem⟩
            rw [hout_eq, Finset.mem_singleton] at this
            rw [dsq_eq, this]; exact Or.inr (Or.inr (Or.inr rfl))
      obtain ⟨t, htb, hta1, hvals⟩ := hex_t
      let r : Fin 5 → Fin 4 := fun i =>
        if s * dsq (p' i) x = a then 0
        else if s * dsq (p' i) x = b then 1
        else if s * dsq (p' i) x = (a - 1) ^ 2 then 2
        else 3
      have hr_eq : ∀ i : Fin 5, (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i) = s * dsq (p' i) x := by
        intro i
        dsimp only [r]
        split_ifs with h1 h2 h3
        · exact h1.symm
        · exact h2.symm
        · exact h3.symm
        · rcases hvals i with h | h | h | h
          · exact False.elim (h1 h)
          · exact False.elim (h2 h)
          · exact False.elim (h3 h)
          · exact h.symm
      -- Verify both polynomial systems A r and A ![r 3, r 2, r 1, r 0, r 4] via E_identity!
      have hp01 : s * dsq (p' 0) (p' 1) = 1 := hp'_edge 0
      have hp12 : s * dsq (p' 1) (p' 2) = 1 := hp'_edge 1
      have hp23 : s * dsq (p' 2) (p' 3) = 1 := hp'_edge 2
      have hp34 : s * dsq (p' 3) (p' 4) = 1 := hp'_edge 3
      have hp40 : s * dsq (p' 4) (p' 0) = 1 := hp'_edge 4
      have hp02 : s * dsq (p' 0) (p' 2) = a := hp'_short 0
      have hp13 : s * dsq (p' 1) (p' 3) = a := hp'_short 1
      have hp24 : s * dsq (p' 2) (p' 4) = b := hp'_short 2
      have hp30 : s * dsq (p' 3) (p' 0) = (a - 1) ^ 2 := hp'_short 3
      have hp41 : s * dsq (p' 4) (p' 1) = b := hp'_short 4
      have hxx : dsq x x = 0 := by simp [dsq]
      have hAr : let h := fun x y : ℝ => 1 + x - y
          let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
          let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
          let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i)
          a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
          E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
          E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
          E (u 0) (u 1) (u 2) 1 b b (u 4) = 0 := by
        refine ⟨hpoly, ?_, ?_, ?_⟩
        · have hE := E_identity (p' 0) (p' 1) (p' 2) x x s a hp01 hp02 hp12
          rw [hxx, mul_zero] at hE
          simpa only [E_fn, hr_eq] using hE
        · have hE := E_identity (p' 0) (p' 1) (p' 2) x (p' 3) s a hp01 hp02 hp12
          rw [dsq_comm (p' 0) (p' 3), hp30, hp13, hp23, dsq_comm x (p' 3)] at hE
          simpa only [E_fn, hr_eq] using hE
        · have hE := E_identity (p' 0) (p' 1) (p' 2) x (p' 4) s a hp01 hp02 hp12
          rw [dsq_comm (p' 0) (p' 4), hp40, dsq_comm (p' 1) (p' 4), hp41, hp24, dsq_comm x (p' 4)] at hE
          simpa only [E_fn, hr_eq] using hE
      have hArev : let h := fun x y : ℝ => 1 + x - y
          let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
          let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
          let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) i)
          a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
          E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
          E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
          E (u 0) (u 1) (u 2) 1 b b (u 4) = 0 := by
        have hp32 : s * dsq (p' 3) (p' 2) = 1 := by rw [dsq_comm]; exact hp23
        have hp31 : s * dsq (p' 3) (p' 1) = a := by rw [dsq_comm]; exact hp13
        have hp21 : s * dsq (p' 2) (p' 1) = 1 := by rw [dsq_comm]; exact hp12
        have hu0 : (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) 0) = s * dsq (p' 3) x := hr_eq 3
        have hu1 : (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) 1) = s * dsq (p' 2) x := hr_eq 2
        have hu2 : (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) 2) = s * dsq (p' 1) x := hr_eq 1
        have hu3 : (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) 3) = s * dsq (p' 0) x := hr_eq 0
        have hu4 : (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) 4) = s * dsq (p' 4) x := hr_eq 4
        refine ⟨hpoly, ?_, ?_, ?_⟩
        · have hE := E_identity (p' 3) (p' 2) (p' 1) x x s a hp32 hp31 hp21
          rw [hxx, mul_zero] at hE
          dsimp only; rw [hu0, hu1, hu2]; exact hE
        · have hE := E_identity (p' 3) (p' 2) (p' 1) x (p' 0) s a hp32 hp31 hp21
          rw [hp30, dsq_comm (p' 2) (p' 0), hp02, dsq_comm (p' 1) (p' 0), hp01, dsq_comm x (p' 0)] at hE
          dsimp only; rw [hu0, hu1, hu2, hu3]; exact hE
        · have hE := E_identity (p' 3) (p' 2) (p' 1) x (p' 4) s a hp32 hp31 hp21
          rw [hp34, hp24, dsq_comm (p' 1) (p' 4), hp41, dsq_comm x (p' 4)] at hE
          dsimp only; rw [hu0, hu1, hu2, hu4]; exact hE
      have hmemW := hWmem r a b t ha0 ha1 hdistinct.1 htb hta1 hAr hArev
      exact ⟨r, t, htb, hta1, hr_eq, hmemW⟩
    -- Use Classical.choose to build an injective map F → W a
    let rOf (x : ℝ²) : Fin 5 → Fin 4 :=
      if hx : x ∈ F then (hex_word x hx).choose else fun _ => 0
    let codeOf (x : ℝ²) : ℕ :=
      let r := rOf x
      256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val
    have hmap_mem : ∀ x ∈ F, codeOf x ∈ W a := by
      intro x hx
      have hspec := (hex_word x hx).choose_spec
      obtain ⟨t, _, _, _, hW⟩ := hspec
      simpa only [codeOf, rOf, dif_pos hx] using hW
    have hmap_inj : Set.InjOn codeOf (F : Set ℝ²) := by
      intro x hx y hy hcode
      have hrx : ∃ tx, ∀ i, (![a, b, (a - 1) ^ 2, tx] : Fin 4 → ℝ) (rOf x i) = s * dsq (p' i) x := by
        obtain ⟨tx, _, _, heqx, _⟩ := (hex_word x hx).choose_spec
        have hrx_eq : rOf x = (hex_word x hx).choose := dif_pos hx
        exact ⟨tx, fun i => by rw [hrx_eq]; exact heqx i⟩
      have hry : ∃ ty, ∀ i, (![a, b, (a - 1) ^ 2, ty] : Fin 4 → ℝ) (rOf y i) = s * dsq (p' i) y := by
        obtain ⟨ty, _, _, heqy, _⟩ := (hex_word y hy).choose_spec
        have hry_eq : rOf y = (hex_word y hy).choose := dif_pos hy
        exact ⟨ty, fun i => by rw [hry_eq]; exact heqy i⟩
      have hreq : rOf x = rOf y := by
        dsimp only [codeOf] at hcode
        have hx0 := (rOf x 0).isLt; have hx1 := (rOf x 1).isLt; have hx2 := (rOf x 2).isLt
        have hx3 := (rOf x 3).isLt; have hx4 := (rOf x 4).isLt
        have hy0 := (rOf y 0).isLt; have hy1 := (rOf y 1).isLt; have hy2 := (rOf y 2).isLt
        have hy3 := (rOf y 3).isLt; have hy4 := (rOf y 4).isLt
        ext i
        rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> omega
      obtain ⟨tx, htx⟩ := hrx
      obtain ⟨ty, hty⟩ := hry
      rw [← hreq] at hty
      exact eq_of_same_word hp' hp'_nontri hs.ne' htx hty
    calc F.card = (F.image codeOf).card := (Finset.card_image_of_injOn hmap_inj).symm
      _ ≤ (W a).card := Finset.card_le_card (fun c hc => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc; exact hmap_mem x hx)
      _ ≤ 6 := hWcard a
  -- Now prove the first conjunct!
  refine ⟨?_, hconj2⟩
  rintro ⟨a0, b0, c0, d0, e0, hnodup, hab, hbc, hcd, hde, hea⟩ hmult hD5
  let z : Fin 5 → A := ![a0, b0, c0, d0, e0]
  have hz_inj : Function.Injective z := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hnodup
    rcases hnodup with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩
    intro i j hij
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val] at hij <;>
      first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 |
        exact absurd hij h04 | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h14 |
        exact absurd hij h23 | exact absurd hij h24 | exact absurd hij h34 |
        exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03 |
        exact absurd hij.symm h04 | exact absurd hij.symm h12 | exact absurd hij.symm h13 |
        exact absurd hij.symm h14 | exact absurd hij.symm h23 | exact absurd hij.symm h24 |
        exact absurd hij.symm h34
  have hz_edge : ∀ i : Fin 5, dist (z i).1 (z (i + 1)).1 = M := by
    intro i
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact hab
    · exact hbc
    · exact hcd
    · exact hde
    · exact hea
  let p : Fin 5 → ℝ² := fun i => (z i).1
  have hp : Function.Injective p := fun i j h => hz_inj (Subtype.ext h)
  let P : Finset ℝ² := Finset.univ.image p
  have hPA : P ⊆ A := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (z i).2
  have hPcard : P.card = 5 := by
    dsimp [P]; rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  let S : Finset ℝ² := A \ P
  have hSA : S ⊆ A := Finset.sdiff_subset
  have hAcard : A.card = 5 + S.card := by
    have hsd : S.card + P.card = A.card := Finset.card_sdiff_add_card_eq_card hPA
    omega
  -- No point in S has distance M to any p i (otherwise distanceMultiplicity A M ≥ 6)
  have hS_noM : ∀ x ∈ S, ∀ i : Fin 5, dist (p i) x ≠ M := by
    intro x hx i hMxi
    have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
    have hxnotP : x ∉ P := (Finset.mem_sdiff.mp hx).2
    let edges : Finset (ℝ² × ℝ²) :=
      (Finset.univ.image (fun k : Fin 5 => (p k, p (k + 1)))) ∪
      (Finset.univ.image (fun k : Fin 5 => (p (k + 1), p k)))
    have hedges_card : edges.card = 10 := by
      have hdisj : Disjoint (Finset.univ.image (fun k : Fin 5 => (p k, p (k + 1))))
          (Finset.univ.image (fun k : Fin 5 => (p (k + 1), p k))) := by
        rw [Finset.disjoint_left]
        intro pair h1 h2
        obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨k2, _, h2'⟩ := Finset.mem_image.mp h2
        have hp1 : k2 + 1 = k1 := hp (Prod.ext_iff.mp h2').1
        have hp2 : k2 = k1 + 1 := hp (Prod.ext_iff.mp h2').2
        have hbad : k1 + 1 + 1 = k1 := by rw [← hp2, hp1]
        have hno : ∀ k : Fin 5, k + 1 + 1 ≠ k := by decide
        exact hno k1 hbad
      have hinj1 : Function.Injective (fun k : Fin 5 => (p k, p (k + 1))) :=
        fun k1 k2 h => hp (Prod.ext_iff.mp h).1
      have hinj2 : Function.Injective (fun k : Fin 5 => (p (k + 1), p k)) :=
        fun k1 k2 h => hp (Prod.ext_iff.mp h).2
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
        Finset.card_univ, Fintype.card_fin]
    have hnot1 : (p i, x) ∉ edges := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
        exact hxnotP (Finset.mem_image.mpr ⟨k + 1, Finset.mem_univ _, (Prod.ext_iff.mp hk).2⟩)
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
        exact hxnotP (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (Prod.ext_iff.mp hk).2⟩)
    have hnot2 : (x, p i) ∉ edges := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
        exact hxnotP (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (Prod.ext_iff.mp hk).1⟩)
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
        exact hxnotP (Finset.mem_image.mpr ⟨k + 1, Finset.mem_univ _, (Prod.ext_iff.mp hk).1⟩)
    have hne_pair : (p i, x) ≠ (x, p i) := by
      intro h
      exact hxnotP (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Prod.ext_iff.mp h).1⟩)
    have hsub : insert (p i, x) (insert (x, p i) edges) ⊆
        A.offDiag.filter (fun pair : ℝ² × ℝ² => dist pair.1 pair.2 = M) := by
      intro pair hpair
      simp only [Finset.mem_insert] at hpair
      rw [Finset.mem_filter, Finset.mem_offDiag]
      rcases hpair with rfl | rfl | hedge_mem
      · refine ⟨⟨(z i).2, hxA, fun h => hxnotP (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)⟩, hMxi⟩
      · refine ⟨⟨hxA, (z i).2, fun h => hxnotP (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)⟩,
          by rw [dist_comm]; exact hMxi⟩
      · rcases Finset.mem_union.mp hedge_mem with h1 | h2
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
          refine ⟨⟨(z k).2, (z (k + 1)).2, fun h => by
            have := hp h; rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)⟩,
            hz_edge k⟩
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
          refine ⟨⟨(z (k + 1)).2, (z k).2, fun h => by
            have := hp h; rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)⟩,
            by rw [dist_comm]; exact hz_edge k⟩
    have hcard12 : 12 ≤ (A.offDiag.filter (fun pair : ℝ² × ℝ² => dist pair.1 pair.2 = M)).card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hne_pair, hnot1]),
        Finset.card_insert_of_notMem hnot2, hedges_card] at h1
      exact h1
    unfold distanceMultiplicity at hmult
    omega
  -- Non-diameter distances have cardinality ≤ 4
  have hM_mem : M ∈ distanceSet A := by
    unfold distanceSet
    refine Finset.mem_image.mpr ⟨(p 0, p 1), Finset.mem_offDiag.mpr ⟨(z 0).2, (z 1).2,
      fun h => (by decide : (0 : Fin 5) ≠ 1) (hp h)⟩, hz_edge 0⟩
  have hD4 : ((distanceSet A).erase M).card ≤ 4 := by
    rw [Finset.card_erase_of_mem hM_mem]; omega
  -- Short chords D are a subset of (distanceSet A).erase M
  have hp_bd : ∀ i j : Fin 5, s * dsq (p i) (p j) ≤ 1 := by
    intro i j; rw [dsq_eq]
    have h1 : dist (p i) (p j) ≤ M := hbd (z i) (z j)
    have h2 : dist (p i) (p j) ^ 2 ≤ M ^ 2 := by nlinarith [dist_nonneg (x := p i) (y := p j)]
    calc s * dist (p i) (p j) ^ 2 ≤ s * M ^ 2 := mul_le_mul_of_nonneg_left h2 hs.le
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hM.ne')
  have hp_edge : ∀ i : Fin 5, s * dsq (p i) (p (i + 1)) = 1 := by
    intro i; rw [dsq_eq]; dsimp [s, p]; rw [hz_edge i]; exact inv_mul_cancel₀ (pow_ne_zero 2 hM.ne')
  let D := Finset.univ.image (fun i : Fin 5 => dist (z i).1 (z (i + 2)).1)
  have hD_sub : D ⊆ (distanceSet A).erase M := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hEq
      have hlt := pentagon_short_lt_one hp hs hp_bd hp_edge i
      rw [dsq_eq] at hlt
      dsimp [s, p] at hlt
      rw [hEq, inv_mul_cancel₀ (pow_ne_zero 2 hM.ne')] at hlt
      linarith
    · exact Finset.mem_image.mpr ⟨(p i, p (i + 2)), Finset.mem_offDiag.mpr ⟨(z i).2, (z (i + 2)).2,
        fun h => by
          have := hp h; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)⟩, rfl⟩
  have hD_le4 : D.card ≤ 4 := (Finset.card_le_card hD_sub).trans hD4
  have hnotinj : ¬ Function.Injective (fun i : Fin 5 => s * dsq (p i) (p (i + 2))) := by
    intro hinj
    have hinj_d : Function.Injective (fun i : Fin 5 => dist (z i).1 (z (i + 2)).1) := by
      intro i j hij; apply hinj; simp only [dsq_eq, p, hij]
    have hcard5 : D.card = 5 := by
      dsimp [D]; rw [Finset.card_image_of_injective _ hinj_d, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k0, a, b, ha0, ha1, hb0, hb1, hpoly, hchords⟩ :=
    pentagon_of_not_inj hp hs hp_bd hp_edge hnotinj
  -- Every x ∈ S has all 5 distances to p i inside (distanceSet A).erase M
  have hS_sub : ∀ x ∈ S, Finset.univ.image (fun i : Fin 5 => dist (p i) x) ⊆ (distanceSet A).erase M := by
    intro x hx d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
    have hxnotP : x ∉ P := (Finset.mem_sdiff.mp hx).2
    refine Finset.mem_erase.mpr ⟨hS_noM x hx i, ?_⟩
    exact Finset.mem_image.mpr ⟨(p i, x), Finset.mem_offDiag.mpr ⟨(z i).2, hxA,
      fun h => hxnotP (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)⟩, rfl⟩
  by_cases hcoll : a = (a - 1) ^ 2 ∨ a = b ∨ b = (a - 1) ^ 2
  · -- Regular pentagon case: S.card ≤ 5 so A.card ≤ 10 ≤ 11
    have ⟨hab, haa1⟩ := sym_collapse_iff ha0 ha1 hb0 hb1 hpoly hcoll
    have hshort_all : ∀ i : Fin 5, s * dsq (p i) (p (i + 2)) = a := by
      intro i
      have hi := hchords (i - k0)
      have hidx1 : (i - k0) + k0 = i := sub_add_cancel i k0
      have hidx2 : i - k0 + 2 + k0 = i + 2 := by rw [add_right_comm, sub_add_cancel]
      rw [hidx1, hidx2] at hi
      rw [hi]
      rcases fin5_cases (i - k0) with h | h | h | h | h <;> rw [h] <;> simp [hab.symm, haa1.symm]
    have hS5 : S.card ≤ 5 :=
      regular_pentagon_le_five hNT hSA (fun i => (z i).2)
        (fun i h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        hp hs ha0 ha1 hp_edge hshort_all
        (fun x hx => (Finset.card_le_card (hS_sub x hx)).trans hD4)
    omega
  · -- Symmetric non-regular pentagon case: D.card = 3, apply hconj2!
    have hne1 : a ≠ (a - 1) ^ 2 := fun h => hcoll (Or.inl h)
    have hne2 : a ≠ b := fun h => hcoll (Or.inr (Or.inl h))
    have hne3 : b ≠ (a - 1) ^ 2 := fun h => hcoll (Or.inr (Or.inr h))
    have hD3 : D.card = 3 := by
      have hda : dist (p (0 + k0)) (p (0 + 2 + k0)) ∈ D := by
        have : 0 + 2 + k0 = (0 + k0) + 2 := add_right_comm 0 2 k0
        rw [this]; exact Finset.mem_image.mpr ⟨0 + k0, Finset.mem_univ _, rfl⟩
      have hdb : dist (p (2 + k0)) (p (2 + 2 + k0)) ∈ D := by
        have : 2 + 2 + k0 = (2 + k0) + 2 := add_right_comm 2 2 k0
        rw [this]; exact Finset.mem_image.mpr ⟨2 + k0, Finset.mem_univ _, rfl⟩
      have hdc : dist (p (3 + k0)) (p (3 + 2 + k0)) ∈ D := by
        have : 3 + 2 + k0 = (3 + k0) + 2 := add_right_comm 3 2 k0
        rw [this]; exact Finset.mem_image.mpr ⟨3 + k0, Finset.mem_univ _, rfl⟩
      have heq3 : D = {dist (p (0 + k0)) (p (0 + 2 + k0)),
          dist (p (2 + k0)) (p (2 + 2 + k0)),
          dist (p (3 + k0)) (p (3 + 2 + k0))} := by
        apply Finset.Subset.antisymm
        · intro d hd
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
          have hi := hchords (i - k0)
          have hidx1 : (i - k0) + k0 = i := sub_add_cancel i k0
          have hidx2 : i - k0 + 2 + k0 = i + 2 := by rw [add_right_comm, sub_add_cancel]
          rw [hidx1, hidx2] at hi
          have h0 := hchords 0; have h2 := hchords 2; have h3 := hchords 3
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have hmatch : s * dsq (p i) (p (i + 2)) = s * dsq (p (0 + k0)) (p (0 + 2 + k0)) ∨
              s * dsq (p i) (p (i + 2)) = s * dsq (p (2 + k0)) (p (2 + 2 + k0)) ∨
              s * dsq (p i) (p (i + 2)) = s * dsq (p (3 + k0)) (p (3 + 2 + k0)) := by
            rw [hi, h0, h2, h3]
            rcases fin5_cases (i - k0) with h | h | h | h | h <;> rw [h] <;> simp
          rcases hmatch with h | h | h
          · left; rw [dsq_eq, dsq_eq] at h; have := mul_left_cancel₀ hs.ne' h
            nlinarith [dist_nonneg (x := p i) (y := p (i + 2)), dist_nonneg (x := p (0 + k0)) (y := p (0 + 2 + k0))]
          · right; left; rw [dsq_eq, dsq_eq] at h; have := mul_left_cancel₀ hs.ne' h
            nlinarith [dist_nonneg (x := p i) (y := p (i + 2)), dist_nonneg (x := p (2 + k0)) (y := p (2 + 2 + k0))]
          · right; right; rw [dsq_eq, dsq_eq] at h; have := mul_left_cancel₀ hs.ne' h
            nlinarith [dist_nonneg (x := p i) (y := p (i + 2)), dist_nonneg (x := p (3 + k0)) (y := p (3 + 2 + k0))]
        · intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl <;> assumption
      rw [heq3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro h
        have hsq : s * dsq (p (2 + k0)) (p (2 + 2 + k0)) = s * dsq (p (3 + k0)) (p (3 + 2 + k0)) := by
          rw [dsq_eq, dsq_eq, h]
        rw [hchords 2, hchords 3] at hsq; exact hne3 hsq
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro h
          have hsq : s * dsq (p (0 + k0)) (p (0 + 2 + k0)) = s * dsq (p (2 + k0)) (p (2 + 2 + k0)) := by
            rw [dsq_eq, dsq_eq, h]
          rw [hchords 0, hchords 2] at hsq; exact hne2 hsq
        · intro h
          have hsq : s * dsq (p (0 + k0)) (p (0 + 2 + k0)) = s * dsq (p (3 + k0)) (p (3 + 2 + k0)) := by
            rw [dsq_eq, dsq_eq, h]
          rw [hchords 0, hchords 3] at hsq; exact hne1 hsq
    have hS_sub_F : S ⊆ A.filter (fun x => (Finset.univ.image (fun i : Fin 5 => dist (z i).1 x) \ D).card ≤ 1) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, ?_⟩
      have hsub1 : Finset.univ.image (fun i : Fin 5 => dist (z i).1 x) \ D ⊆
          (distanceSet A).erase M \ D :=
        Finset.sdiff_subset_sdiff (hS_sub x hx) (Finset.Subset.refl D)
      have hcard_diff : ((distanceSet A).erase M \ D).card ≤ 1 := by
        have := Finset.card_sdiff_add_card_eq_card hD_sub
        omega
      exact (Finset.card_le_card hsub1).trans hcard_diff
    have hS6 : S.card ≤ 6 := (Finset.card_le_card hS_sub_F).trans (hconj2 z hz_inj hz_edge hD3)
    omega

end OMA.E1082Geom

theorem OMA.solution :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.E1082Geom.main_geom
