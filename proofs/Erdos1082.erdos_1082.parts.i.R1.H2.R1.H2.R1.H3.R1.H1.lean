import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Combined proof for hypothesis H1 of reduction Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1. -/


/- Separation of the planar argument and the finite catalogue of exterior distance words. The fourth label may represent a different distance at every point. -/

open EuclideanGeometry
namespace OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-- Geometry given the six-word bound for each parameter. -/
def H1 : Prop := (∃W:ℝ→Finset ℕ,(∀a,(W a).card≤6)∧ ∀r:Fin 5→Fin 4,∀a b t:ℝ,let h:=fun x y:ℝ=>1+x-y;let v:=fun x y z:ℝ=>2*(x+a-z)-a*h x y;let E:=fun x y z u w q l:ℝ=>(4*a-a^2)*(2*(x+u-l)-h x y*h u w)-v x y z*v u w q;let A:=fun r:Fin 5→Fin 4=>let u:=fun i:Fin 5=>(![a,b,(a-1)^2,t]:Fin 4→ℝ) (r i);a^2*b+b^2-3*a*b-2*b+1=0∧E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0=0∧E (u 0) (u 1) (u 2) ((a-1)^2) a 1 (u 3)=0∧E (u 0) (u 1) (u 2) 1 b b (u 4)=0;0<a→a<1→a≠(a-1)^2→t≠b→t≠(a-1)^2→A r→A ![r 3,r 2,r 1,r 0,r 4]→(256*(r 0).val+64*(r 1).val+16*(r 2).val+4*(r 3).val+(r 4).val)∈W a)→∀A:Finset ℝ²,NonTrilinear (A:Set ℝ²)→∀M:ℝ,0<M→(∀x y:A,dist x.1 y.1≤M)→((∃ a b c d e : A, [a,b,c,d,e].Nodup ∧ dist a.1 b.1=M ∧ dist b.1 c.1=M ∧ dist c.1 d.1=M ∧
      dist d.1 e.1=M ∧ dist e.1 a.1=M)→distanceMultiplicity A M≤5→(distanceSet A).card≤5→A.card≤11) ∧ (∀z:Fin 5→A,Function.Injective z→(∀i,dist (z i).1 (z (i+1)).1=M)→let D:=Finset.univ.image (fun i:Fin 5=>dist (z i).1 (z (i+2)).1); D.card=3→(A.filter fun x=>(Finset.univ.image (fun i:Fin 5=>dist (z i).1 x)\D).card≤1).card≤6)

/-- A catalogue with at most six compatible words at each parameter. -/
def H2 : Prop := ∃W:ℝ→Finset ℕ,(∀a,(W a).card≤6)∧ ∀r:Fin 5→Fin 4,∀a b t:ℝ,let h:=fun x y:ℝ=>1+x-y;let v:=fun x y z:ℝ=>2*(x+a-z)-a*h x y;let E:=fun x y z u w q l:ℝ=>(4*a-a^2)*(2*(x+u-l)-h x y*h u w)-v x y z*v u w q;let A:=fun r:Fin 5→Fin 4=>let u:=fun i:Fin 5=>(![a,b,(a-1)^2,t]:Fin 4→ℝ) (r i);a^2*b+b^2-3*a*b-2*b+1=0∧E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0=0∧E (u 0) (u 1) (u 2) ((a-1)^2) a 1 (u 3)=0∧E (u 0) (u 1) (u 2) 1 b b (u 4)=0;0<a→a<1→a≠(a-1)^2→t≠b→t≠(a-1)^2→A r→A ![r 3,r 2,r 1,r 0,r 4]→(256*(r 0).val+64*(r 1).val+16*(r 2).val+4*(r 3).val+(r 4).val)∈W a

theorem main : H1 → H2 → OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro geometry catalogue
  exact geometry catalogue
end OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1


/-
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

theorem sol_h1 :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.E1082Geom.main_geom


/-
# Proof of `Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2`

We construct a finite catalogue `W : ℝ → Finset ℕ` with `(W a).card ≤ 6` for every `a : ℝ`
containing every exterior distance word `r : Fin 5 → Fin 4` compatible with the symmetric
diameter-pentagon polynomial system `A r ∧ A ![r 3, r 2, r 1, r 0, r 4]`.

1. Using reflected polynomial arithmetic in `ℤ[a]` and the quadratic quotient ring
   `R = ℤ[a][b] / (b^2 + (a^2 - 3a - 2)b + 1)`, each of the six equations in `A r ∧ A (rev r)`
   is represented as a quadratic polynomial in `t` over `R`.
2. Eliminating `t` via norms and Sylvester resultants, taking pseudo-Euclidean GCDs in `ℤ[a]`,
   and stripping the forbidden factors `a, a - 1, a - 2, a - 3, a - 4, a^2 - 3a + 1` (plus
   `3a^2 - 9a + 4` for the ten words whose only solution at `3a^2 - 9a + 4 = 0` violates
   `t ≠ b` or `t ≠ (a - 1)^2`, certified in `ℚ[a]/(3a^2 - 9a + 4)`), every word produces a
   univariate polynomial in `ℤ[a]` vanishing at `a`.
3. A kernel-checked table of 32 pairwise coprime polynomials in `ℤ[a]`, each paired with at
   most six word codes, completely factors the resulting polynomial for all 1024 words.
-/

namespace OMA.E1082Catalogue

/- ### Part 1: Reflected polynomial arithmetic over `ℤ[a]` -/

/-- Evaluate a polynomial `List ℤ` at `a : ℝ` by Horner's rule. -/
def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, a => (c : ℝ) + a * evalZ p a

/-- Remove trailing zeros. -/
def ptrim : List ℤ → List ℤ
  | [] => []
  | c :: p =>
    match ptrim p with
    | [] => if c == 0 then [] else [c]
    | q => c :: q

private lemma evalZ_ptrim (p : List ℤ) (a : ℝ) : evalZ (ptrim p) a = evalZ p a := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [ptrim, evalZ]
    cases h : ptrim p with
    | nil =>
      rw [h] at ih
      simp only [evalZ] at ih
      by_cases hc : c = 0
      · subst hc; simp [evalZ, ← ih]
      · simp [hc, evalZ, ← ih]
    | cons d q =>
      rw [h] at ih
      simp only [evalZ, ← ih]

def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | c :: p, d :: q => (c + d) :: padd p q

private lemma evalZ_padd (p q : List ℤ) (a : ℝ) : evalZ (padd p q) a = evalZ p a + evalZ q a := by
  induction p generalizing q with
  | nil => simp [padd, evalZ]
  | cons c p ih =>
    cases q with
    | nil => simp [padd, evalZ]
    | cons d q =>
      simp only [padd, evalZ, ih, Int.cast_add]
      ring

def psub : List ℤ → List ℤ → List ℤ
  | [], q => q.map (fun x => -x)
  | p, [] => p
  | c :: p, d :: q => (c - d) :: psub p q

private lemma evalZ_neg (q : List ℤ) (a : ℝ) : evalZ (q.map (fun x => -x)) a = -evalZ q a := by
  induction q with
  | nil => simp [evalZ]
  | cons d q ih =>
    simp only [List.map_cons, evalZ, ih, Int.cast_neg]
    ring

private lemma evalZ_psub (p q : List ℤ) (a : ℝ) : evalZ (psub p q) a = evalZ p a - evalZ q a := by
  induction p generalizing q with
  | nil => simp [psub, evalZ, evalZ_neg]
  | cons c p ih =>
    cases q with
    | nil => simp [psub, evalZ]
    | cons d q =>
      simp only [psub, evalZ, ih, Int.cast_sub]
      ring

def pscale (p : List ℤ) (c : ℤ) : List ℤ :=
  if c == 0 then [] else p.map (· * c)

private lemma evalZ_pscale (p : List ℤ) (c : ℤ) (a : ℝ) :
    evalZ (pscale p c) a = (c : ℝ) * evalZ p a := by
  unfold pscale
  by_cases hc : c = 0
  · subst hc; simp [evalZ]
  · simp only [beq_iff_eq, hc, ↓reduceIte]
    induction p with
    | nil => simp [evalZ]
    | cons d p ih =>
      simp only [List.map_cons, evalZ, ih, Int.cast_mul]
      ring

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: p, q => padd (pscale q c) (0 :: pmul p q)

private lemma evalZ_pmul (p q : List ℤ) (a : ℝ) :
    evalZ (pmul p q) a = evalZ p a * evalZ q a := by
  induction p with
  | nil => simp [pmul, evalZ]
  | cons c p ih =>
    simp only [pmul, evalZ_padd, evalZ_pscale, evalZ, ih, Int.cast_zero, zero_add]
    ring

def pshift : ℕ → List ℤ → List ℤ
  | 0, p => p
  | k + 1, p => 0 :: pshift k p

private lemma evalZ_pshift (k : ℕ) (p : List ℤ) (a : ℝ) :
    evalZ (pshift k p) a = a ^ k * evalZ p a := by
  induction k with
  | zero => simp [pshift]
  | succ k ih =>
    simp only [pshift, evalZ, ih, Int.cast_zero, zero_add, pow_succ']
    ring

def pcontent : List ℤ → ℕ
  | [] => 0
  | c :: p => Nat.gcd c.natAbs (pcontent p)

def pprim (p : List ℤ) : List ℤ :=
  let p' := ptrim p
  let g := pcontent p'
  if g ≤ 1 then p'
  else
    let q := p'.map (· / (g : ℤ))
    if pscale q (g : ℤ) == p' then q else p'

private lemma evalZ_pprim_eq_zero {p : List ℤ} {a : ℝ} (h : evalZ p a = 0) :
    evalZ (pprim p) a = 0 := by
  unfold pprim
  dsimp only
  have hp' : evalZ (ptrim p) a = 0 := by rw [evalZ_ptrim]; exact h
  split_ifs with hg heq
  · exact hp'
  · have hEq : pscale ((ptrim p).map (· / (pcontent (ptrim p) : ℤ))) (pcontent (ptrim p) : ℤ) = ptrim p :=
      beq_iff_eq.mp heq
    have hmul : ((pcontent (ptrim p) : ℤ) : ℝ) *
        evalZ ((ptrim p).map (· / (pcontent (ptrim p) : ℤ))) a = 0 := by
      rw [← evalZ_pscale, hEq, hp']
    have hgnz : ((pcontent (ptrim p) : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (show (pcontent (ptrim p) : ℤ) ≠ 0 by omega)
    exact (mul_eq_zero.mp hmul).resolve_left hgnz
  · exact hp'

def plast : List ℤ → ℤ
  | [] => 0
  | [c] => c
  | _ :: p => plast p

def pmodStep (a b : List ℤ) : List ℤ :=
  let a' := ptrim a
  let b' := ptrim b
  if a'.length < b'.length || b'.isEmpty then a'
  else
    let la := plast a'
    let lb := plast b'
    let g := Nat.gcd la.natAbs lb.natAbs
    let g' : ℤ := if g == 0 then 1 else (g : ℤ)
    let m1 := lb / g'
    let m2 := la / g'
    pprim (psub (pscale a' m1) (pscale (pshift (a'.length - b'.length) b') m2))

private lemma evalZ_pmodStep_eq_zero {p q : List ℤ} {x : ℝ}
    (hp : evalZ p x = 0) (hq : evalZ q x = 0) : evalZ (pmodStep p q) x = 0 := by
  unfold pmodStep
  dsimp only
  have hp' : evalZ (ptrim p) x = 0 := by rw [evalZ_ptrim]; exact hp
  have hq' : evalZ (ptrim q) x = 0 := by rw [evalZ_ptrim]; exact hq
  by_cases hcond : ((ptrim p).length < (ptrim q).length || (ptrim q).isEmpty) = true
  · simp only [hcond, ↓reduceIte]; exact hp'
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    apply evalZ_pprim_eq_zero
    simp only [evalZ_psub, evalZ_pscale, evalZ_pshift, hp', hq', mul_zero, sub_self]

def pmodFuel : ℕ → List ℤ → List ℤ → List ℤ
  | 0, a, _ => ptrim a
  | fuel + 1, a, b =>
    let a' := ptrim a
    let b' := ptrim b
    if a'.length < b'.length || b'.isEmpty then a'
    else pmodFuel fuel (pmodStep a' b') b'

private lemma evalZ_pmodFuel_eq_zero (fuel : ℕ) :
    ∀ {p q : List ℤ} {x : ℝ}, evalZ p x = 0 → evalZ q x = 0 → evalZ (pmodFuel fuel p q) x = 0 := by
  induction fuel with
  | zero => intro p q x hp _; rw [pmodFuel, evalZ_ptrim]; exact hp
  | succ fuel ih =>
    intro p q x hp hq
    unfold pmodFuel
    dsimp only
    have hp' : evalZ (ptrim p) x = 0 := by rw [evalZ_ptrim]; exact hp
    have hq' : evalZ (ptrim q) x = 0 := by rw [evalZ_ptrim]; exact hq
    split_ifs
    · exact hp'
    · exact ih (evalZ_pmodStep_eq_zero hp' hq') hq'

def pgcdFuel : ℕ → List ℤ → List ℤ → List ℤ
  | 0, a, _ => pprim a
  | fuel + 1, a, b =>
    let a' := pprim a
    let b' := pprim b
    if b'.isEmpty then a'
    else pgcdFuel fuel b' (pmodFuel 25 a' b')

private lemma evalZ_pgcdFuel_eq_zero (fuel : ℕ) :
    ∀ {p q : List ℤ} {x : ℝ}, evalZ p x = 0 → evalZ q x = 0 → evalZ (pgcdFuel fuel p q) x = 0 := by
  induction fuel with
  | zero => intro p q x hp _; exact evalZ_pprim_eq_zero hp
  | succ fuel ih =>
    intro p q x hp hq
    unfold pgcdFuel
    dsimp only
    have hp' : evalZ (pprim p) x = 0 := evalZ_pprim_eq_zero hp
    have hq' : evalZ (pprim q) x = 0 := evalZ_pprim_eq_zero hq
    split_ifs
    · exact hp'
    · exact ih hq' (evalZ_pmodFuel_eq_zero 25 hp' hq')

def pdivLoop : ℕ → List ℤ → List ℤ → List ℤ → Option (List ℤ)
  | 0, rem, _, acc => if (ptrim rem).isEmpty then some (ptrim acc) else none
  | fuel + 1, rem, b, acc =>
    let rem' := ptrim rem
    if rem'.isEmpty then some (ptrim acc)
    else if rem'.length < b.length then none
    else
      let la := plast rem'
      let lb := plast b
      if lb == 0 || la % lb != 0 then none
      else
        let c := la / lb
        let diff := rem'.length - b.length
        let term := pshift diff [c]
        let rem'' := ptrim (psub rem' (pscale (pshift diff b) c))
        pdivLoop fuel rem'' b (padd acc term)

def pdivExact (a b : List ℤ) : Option (List ℤ) :=
  let a' := ptrim a
  let b' := ptrim b
  if b'.isEmpty then none
  else
    match pdivLoop (a'.length + 1) a' b' [] with
    | some q => if ptrim (pmul q b') == a' then some q else none
    | none => none

private lemma pdivExact_sound {p d q : List ℤ} (h : pdivExact p d = some q) (x : ℝ) :
    evalZ p x = evalZ q x * evalZ d x := by
  unfold pdivExact at h
  dsimp only at h
  split_ifs at h with h1
  cases hloop : pdivLoop ((ptrim p).length + 1) (ptrim p) (ptrim d) [] with
  | none => rw [hloop] at h; cases h
  | some q' =>
    rw [hloop] at h
    dsimp only at h
    split_ifs at h with hmul
    cases h
    have heq : ptrim (pmul q (ptrim d)) = ptrim p := beq_iff_eq.mp hmul
    calc evalZ p x = evalZ (ptrim p) x := (evalZ_ptrim p x).symm
      _ = evalZ (ptrim (pmul q (ptrim d))) x := by rw [heq]
      _ = evalZ (pmul q (ptrim d)) x := evalZ_ptrim _ x
      _ = evalZ q x * evalZ (ptrim d) x := evalZ_pmul _ _ x
      _ = evalZ q x * evalZ d x := by rw [evalZ_ptrim]

def pstripFactor : ℕ → List ℤ → List ℤ → List ℤ
  | 0, p, _ => ptrim p
  | fuel + 1, p, f =>
    match pdivExact p f with
    | some q => pstripFactor fuel q f
    | none => ptrim p

private lemma evalZ_pstripFactor (fuel : ℕ) :
    ∀ {p f : List ℤ} {x : ℝ}, evalZ p x = 0 → evalZ f x ≠ 0 →
      evalZ (pstripFactor fuel p f) x = 0 := by
  induction fuel with
  | zero => intro p f x hp _; rw [pstripFactor, evalZ_ptrim]; exact hp
  | succ fuel ih =>
    intro p f x hp hf
    unfold pstripFactor
    cases hd : pdivExact p f with
    | none => rw [evalZ_ptrim]; exact hp
    | some q =>
      have hmul := pdivExact_sound hd x
      rw [hp] at hmul
      have hq : evalZ q x = 0 := (mul_eq_zero.mp hmul.symm).resolve_right hf
      exact ih hq hf

def isNonzeroConst (p : List ℤ) : Bool :=
  match ptrim p with
  | [c] => c != 0
  | _ => false

private lemma evalZ_ne_zero_of_isNonzeroConst {p : List ℤ} (h : isNonzeroConst p = true) (x : ℝ) :
    evalZ p x ≠ 0 := by
  unfold isNonzeroConst at h
  rw [← evalZ_ptrim]
  cases hp : ptrim p with
  | nil => rw [hp] at h; cases h
  | cons c tl =>
    rw [hp] at h
    cases tl with
    | nil =>
      simp only [bne_iff_ne, ne_eq] at h
      simp only [evalZ, mul_zero, add_zero]
      exact_mod_cast h
    | cons _ _ => cases h

/- ### Part 2: Quotient ring `R = ℤ[a][b] / (b^2 + (a^2 - 3a - 2)b + 1)` and quadratics in `t` -/

abbrev RPoly := List ℤ × List ℤ

def evalR (x : RPoly) (a b : ℝ) : ℝ := evalZ x.1 a + evalZ x.2 a * b

def bLin : List ℤ := [2, 3, -1]

def r0 : RPoly := ([], [])
def r1 : RPoly := ([1], [])
def ra : RPoly := ([0, 1], [])
def rb : RPoly := ([], [1])
def ra1sq : RPoly := ([1, -2, 1], [])
def r4aa2 : RPoly := ([0, 4, -1], [])

def radd (x y : RPoly) : RPoly := (ptrim (padd x.1 y.1), ptrim (padd x.2 y.2))
def rsub (x y : RPoly) : RPoly := (ptrim (psub x.1 y.1), ptrim (psub x.2 y.2))
def rscale (x : RPoly) (c : ℤ) : RPoly := (ptrim (pscale x.1 c), ptrim (pscale x.2 c))

def rmul (x y : RPoly) : RPoly :=
  let qq := pmul x.2 y.2
  (ptrim (psub (pmul x.1 y.1) qq),
   ptrim (padd (padd (pmul x.1 y.2) (pmul x.2 y.1)) (pmul qq bLin)))

def rnorm (x : RPoly) : List ℤ :=
  pprim (padd (padd (pmul x.1 x.1) (pmul (pmul x.1 x.2) bLin)) (pmul x.2 x.2))

def rzero (x : RPoly) : Bool := (ptrim x.1).isEmpty && (ptrim x.2).isEmpty

private lemma evalR_radd (x y : RPoly) (a b : ℝ) :
    evalR (radd x y) a b = evalR x a b + evalR y a b := by
  simp only [radd, evalR, evalZ_ptrim, evalZ_padd]; ring

private lemma evalR_rsub (x y : RPoly) (a b : ℝ) :
    evalR (rsub x y) a b = evalR x a b - evalR y a b := by
  simp only [rsub, evalR, evalZ_ptrim, evalZ_psub]; ring

private lemma evalR_rscale (x : RPoly) (c : ℤ) (a b : ℝ) :
    evalR (rscale x c) a b = (c : ℝ) * evalR x a b := by
  simp only [rscale, evalR, evalZ_ptrim, evalZ_pscale]; ring

private lemma evalR_rmul (x y : RPoly) {a b : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    evalR (rmul x y) a b = evalR x a b * evalR y a b := by
  simp only [rmul, evalR, evalZ_ptrim, evalZ_padd, evalZ_psub, evalZ_pmul, bLin, evalZ]
  linear_combination -(evalZ x.2 a * evalZ y.2 a) * hab

private lemma evalZ_rnorm_eq_zero {x : RPoly} {a b : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hx : evalR x a b = 0) : evalZ (rnorm x) a = 0 := by
  apply evalZ_pprim_eq_zero
  have h : evalZ (padd (padd (pmul x.1 x.1) (pmul (pmul x.1 x.2) bLin)) (pmul x.2 x.2)) a =
      evalR x a b * (evalZ x.1 a + evalZ x.2 a * (2 + 3 * a - a ^ 2 - b)) +
      (evalZ x.2 a) ^ 2 * (a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1) := by
    simp only [evalZ_padd, evalZ_pmul, evalR, bLin, evalZ]
    ring
  rw [h, hx, hab]; ring

private lemma evalR_of_rzero {x : RPoly} (h : rzero x = true) (a b : ℝ) :
    evalR x a b = 0 := by
  simp only [rzero, Bool.and_eq_true, List.isEmpty_iff] at h
  rw [evalR, ← evalZ_ptrim x.1, ← evalZ_ptrim x.2, h.1, h.2]
  simp [evalZ]

abbrev TPoly := RPoly × RPoly × RPoly

def evalT (f : TPoly) (a b t : ℝ) : ℝ :=
  evalR f.1 a b + evalR f.2.1 a b * t + evalR f.2.2 a b * t ^ 2

def t0 : TPoly := (r0, r0, r0)
def t1 : TPoly := (r1, r0, r0)
def ta : TPoly := (ra, r0, r0)
def tb : TPoly := (rb, r0, r0)
def ta1sq : TPoly := (ra1sq, r0, r0)
def tt : TPoly := (r0, r1, r0)

def tadd (f g : TPoly) : TPoly := (radd f.1 g.1, radd f.2.1 g.2.1, radd f.2.2 g.2.2)
def tsub (f g : TPoly) : TPoly := (rsub f.1 g.1, rsub f.2.1 g.2.1, rsub f.2.2 g.2.2)
def tscale (f : TPoly) (c : ℤ) : TPoly := (rscale f.1 c, rscale f.2.1 c, rscale f.2.2 c)
def tmulR (r : RPoly) (f : TPoly) : TPoly := (rmul r f.1, rmul r f.2.1, rmul r f.2.2)
def tmul11 (f g : TPoly) : TPoly :=
  (rmul f.1 g.1, radd (rmul f.1 g.2.1) (rmul f.2.1 g.1), rmul f.2.1 g.2.1)

private lemma evalT_tadd (f g : TPoly) (a b t : ℝ) :
    evalT (tadd f g) a b t = evalT f a b t + evalT g a b t := by
  simp only [tadd, evalT, evalR_radd]; ring

private lemma evalT_tsub (f g : TPoly) (a b t : ℝ) :
    evalT (tsub f g) a b t = evalT f a b t - evalT g a b t := by
  simp only [tsub, evalT, evalR_rsub]; ring

private lemma evalT_tscale (f : TPoly) (c : ℤ) (a b t : ℝ) :
    evalT (tscale f c) a b t = (c : ℝ) * evalT f a b t := by
  simp only [tscale, evalT, evalR_rscale]; ring

private lemma evalT_tmulR (r : RPoly) (f : TPoly) {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    evalT (tmulR r f) a b t = evalR r a b * evalT f a b t := by
  simp only [tmulR, evalT, evalR_rmul _ _ hab]; ring

private lemma evalT_tmul11 {f g : TPoly} (hf : f.2.2 = r0) (hg : g.2.2 = r0) {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    evalT (tmul11 f g) a b t = evalT f a b t * evalT g a b t := by
  simp only [tmul11, evalT, hf, hg, evalR_radd, evalR_rmul _ _ hab]
  have hz : evalR r0 a b = 0 := by simp [r0, evalR, evalZ]
  rw [hz]; ring

def th (x y : TPoly) : TPoly := tsub (tadd t1 x) y
def tv (x y z : TPoly) : TPoly := tsub (tscale (tsub (tadd x ta) z) 2) (tmulR ra (th x y))
def tE (x y z u w q l : TPoly) : TPoly :=
  tsub (tmulR r4aa2 (tsub (tscale (tsub (tadd x u) l) 2) (tmul11 (th x y) (th u w))))
       (tmul11 (tv x y z) (tv u w q))

private lemma th_snd2 {x y : TPoly} (hx : x.2.2 = r0) (hy : y.2.2 = r0) : (th x y).2.2 = r0 := by
  simp [th, tsub, tadd, t1, rsub, radd, hx, hy, r0, psub, padd, ptrim]

private lemma tv_snd2 {x y z : TPoly} (hx : x.2.2 = r0) (hy : y.2.2 = r0) (hz : z.2.2 = r0) :
    (tv x y z).2.2 = r0 := by
  have hth := th_snd2 hx hy
  simp [tv, tsub, tscale, tadd, tmulR, ta, ra, rsub, rscale, radd, rmul, hx, hz, hth, r0,
    psub, pscale, padd, pmul, ptrim]

private lemma evalT_th (x y : TPoly) (a b t : ℝ) :
    evalT (th x y) a b t = 1 + evalT x a b t - evalT y a b t := by
  simp only [th, evalT_tsub, evalT_tadd]
  have h1 : evalT t1 a b t = 1 := by simp [t1, evalT, r1, r0, evalR, evalZ]
  rw [h1]

private lemma evalT_tv (x y z : TPoly) {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    evalT (tv x y z) a b t =
      2 * (evalT x a b t + a - evalT z a b t) - a * (1 + evalT x a b t - evalT y a b t) := by
  simp only [tv, evalT_tsub, evalT_tscale, evalT_tadd, evalT_tmulR _ _ hab, evalT_th]
  have ha1 : evalT ta a b t = a := by simp [ta, ra, r0, evalT, evalR, evalZ]
  have ha2 : evalR ra a b = a := by simp [ra, evalR, evalZ]
  rw [ha1, ha2]; norm_num

private lemma evalT_tE {x y z u w q l : TPoly}
    (hx : x.2.2 = r0) (hy : y.2.2 = r0) (hz : z.2.2 = r0)
    (hu : u.2.2 = r0) (hw : w.2.2 = r0) (hq : q.2.2 = r0) {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    evalT (tE x y z u w q l) a b t =
      (4 * a - a ^ 2) * (2 * (evalT x a b t + evalT u a b t - evalT l a b t) -
        (1 + evalT x a b t - evalT y a b t) * (1 + evalT u a b t - evalT w a b t)) -
      (2 * (evalT x a b t + a - evalT z a b t) - a * (1 + evalT x a b t - evalT y a b t)) *
      (2 * (evalT u a b t + a - evalT q a b t) - a * (1 + evalT u a b t - evalT w a b t)) := by
  have h1 := th_snd2 hx hy
  have h2 := th_snd2 hu hw
  have h3 := tv_snd2 hx hy hz
  have h4 := tv_snd2 hu hw hq
  simp only [tE, evalT_tsub, evalT_tmulR _ _ hab, evalT_tscale, evalT_tadd,
    evalT_tmul11 h1 h2 hab, evalT_tmul11 h3 h4 hab, evalT_th, evalT_tv _ _ _ hab,
    r4aa2, evalR, evalZ]
  ring

def tval : Nat → TPoly
  | 0 => ta
  | 1 => tb
  | 2 => ta1sq
  | _ => tt

private lemma tval_snd2 (k : Nat) : (tval k).2.2 = r0 := by
  rcases k with _ | _ | _ | _ <;> rfl

private lemma evalT_tval (i : Fin 4) (a b t : ℝ) :
    evalT (tval i.val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) i := by
  fin_cases i
  · simp [tval, ta, ra, r0, evalT, evalR, evalZ]
  · simp [tval, tb, rb, r0, evalT, evalR, evalZ]
  · simp [tval, ta1sq, ra1sq, r0, evalT, evalR, evalZ]; ring
  · simp [tval, tt, r0, r1, evalT, evalR, evalZ]

def tdeg (f : TPoly) : ℕ :=
  if !rzero f.2.2 then 2
  else if !rzero f.2.1 then 1
  else 0

def sylvesterRes (f g : TPoly) : RPoly :=
  let df := tdeg f
  let dg := tdeg g
  if df == 0 then f.1
  else if dg == 0 then g.1
  else if df == 1 && dg == 1 then rsub (rmul f.2.1 g.1) (rmul f.1 g.2.1)
  else if df == 1 then
    radd (rsub (rmul (rmul f.2.1 f.2.1) g.1) (rmul (rmul f.2.1 f.1) g.2.1))
         (rmul (rmul f.1 f.1) g.2.2)
  else if dg == 1 then
    radd (rsub (rmul (rmul g.2.1 g.2.1) f.1) (rmul (rmul g.2.1 g.1) f.2.1))
         (rmul (rmul g.1 g.1) f.2.2)
  else
    let A := rsub (rmul f.2.2 g.1) (rmul f.1 g.2.2)
    let B := rsub (rmul f.2.2 g.2.1) (rmul f.2.1 g.2.2)
    let C := rsub (rmul f.2.1 g.1) (rmul f.1 g.2.1)
    rsub (rmul A A) (rmul B C)

private lemma evalR_deg0 {f : TPoly} (hd : tdeg f = 0) {a b t : ℝ} (hf : evalT f a b t = 0) :
    evalR f.1 a b = 0 := by
  unfold tdeg at hd
  cases h2 : rzero f.2.2 <;> cases h1 : rzero f.2.1 <;> simp_all
  have hz2 := evalR_of_rzero h2 a b
  have hz1 := evalR_of_rzero h1 a b
  simp only [evalT, hz2, hz1, zero_mul, add_zero] at hf
  exact hf

private lemma evalR_deg1_snd2 {f : TPoly} (hd : tdeg f = 1) (a b : ℝ) :
    evalR f.2.2 a b = 0 := by
  unfold tdeg at hd
  cases h2 : rzero f.2.2 <;> simp_all
  exact evalR_of_rzero h2 a b

private lemma evalR_sylvesterRes_eq_zero {f g : TPoly} {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hf : evalT f a b t = 0) (hg : evalT g a b t = 0) :
    evalR (sylvesterRes f g) a b = 0 := by
  unfold sylvesterRes
  dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · exact evalR_deg0 (beq_iff_eq.mp h1) hf
  · exact evalR_deg0 (beq_iff_eq.mp h2) hg
  · simp only [Bool.and_eq_true, beq_iff_eq] at h3
    have hf2 := evalR_deg1_snd2 h3.1 a b
    have hg2 := evalR_deg1_snd2 h3.2 a b
    simp only [evalT, hf2, hg2, zero_mul, add_zero] at hf hg
    simp only [evalR_rsub, evalR_rmul _ _ hab]
    linear_combination evalR f.2.1 a b * hg - evalR g.2.1 a b * hf
  · have hf2 := evalR_deg1_snd2 (beq_iff_eq.mp h4) a b
    simp only [evalT, hf2, zero_mul, add_zero] at hf
    simp only [evalT] at hg
    simp only [evalR_radd, evalR_rsub, evalR_rmul _ _ hab]
    linear_combination (evalR f.2.1 a b) ^ 2 * hg -
      (evalR f.2.1 a b * evalR g.2.1 a b + evalR g.2.2 a b * (evalR f.2.1 a b * t - evalR f.1 a b)) * hf
  · have hg2 := evalR_deg1_snd2 (beq_iff_eq.mp h5) a b
    simp only [evalT, hg2, zero_mul, add_zero] at hg
    simp only [evalT] at hf
    simp only [evalR_radd, evalR_rsub, evalR_rmul _ _ hab]
    linear_combination (evalR g.2.1 a b) ^ 2 * hf -
      (evalR g.2.1 a b * evalR f.2.1 a b + evalR f.2.2 a b * (evalR g.2.1 a b * t - evalR g.1 a b)) * hg
  · simp only [evalT] at hf hg
    simp only [evalR_rsub, evalR_rmul _ _ hab]
    set f0 := evalR f.1 a b; set f1 := evalR f.2.1 a b; set f2 := evalR f.2.2 a b
    set g0 := evalR g.1 a b; set g1 := evalR g.2.1 a b; set g2 := evalR g.2.2 a b
    linear_combination
      ((f2 * g0 - f0 * g2) * f2 - (f2 * g1 - f1 * g2) * (f1 + f2 * t)) * hg -
      ((f2 * g0 - f0 * g2) * g2 - (f2 * g1 - f1 * g2) * (g1 + g2 * t)) * hf

/- ### Part 3: Checker at `3a^2 - 9a + 4 = 0` over `ℚ[a] / (3a^2 - 9a + 4)` -/

abbrev QElem := ℚ × ℚ

def evalQ (x : QElem) (a : ℝ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * a

def q0 : QElem := (0, 0)
def q1 : QElem := (1, 0)
def qa : QElem := (0, 1)
def qa1sq : QElem := (-1 / 3, 1)
def q4aa2 : QElem := (4 / 3, 1)

def qadd (x y : QElem) : QElem := (x.1 + y.1, x.2 + y.2)
def qsub (x y : QElem) : QElem := (x.1 - y.1, x.2 - y.2)
def qscale (x : QElem) (c : ℚ) : QElem := (x.1 * c, x.2 * c)
def qmul (x y : QElem) : QElem :=
  (x.1 * y.1 - (4 / 3 : ℚ) * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + 3 * x.2 * y.2)
def qnorm (x : QElem) : ℚ := x.1 * x.1 + 3 * x.1 * x.2 + (4 / 3 : ℚ) * x.2 * x.2
def qzero (x : QElem) : Bool := x.1 == 0 && x.2 == 0

private lemma evalQ_qadd (x y : QElem) (a : ℝ) : evalQ (qadd x y) a = evalQ x a + evalQ y a := by
  simp only [qadd, evalQ, Rat.cast_add]; ring

private lemma evalQ_qsub (x y : QElem) (a : ℝ) : evalQ (qsub x y) a = evalQ x a - evalQ y a := by
  simp only [qsub, evalQ, Rat.cast_sub]; ring

private lemma evalQ_qscale (x : QElem) (c : ℚ) (a : ℝ) :
    evalQ (qscale x c) a = (c : ℝ) * evalQ x a := by
  simp only [qscale, evalQ, Rat.cast_mul]; ring

private lemma evalQ_qmul (x y : QElem) {a : ℝ} (hq : 3 * a ^ 2 - 9 * a + 4 = 0) :
    evalQ (qmul x y) a = evalQ x a * evalQ y a := by
  simp only [qmul, evalQ]
  push_cast
  linear_combination -(1 / 3 : ℝ) * (x.2 : ℝ) * (y.2 : ℝ) * hq

private lemma evalQ_ne_zero_of_qnorm {x : QElem} {a : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hn : qnorm x ≠ 0) : evalQ x a ≠ 0 := by
  intro hx
  have h : (qnorm x : ℝ) = evalQ x a * ((x.1 : ℝ) + (3 - a) * (x.2 : ℝ)) +
      (1 / 3 : ℝ) * (x.2 : ℝ) ^ 2 * (3 * a ^ 2 - 9 * a + 4) := by
    simp only [qnorm, evalQ]
    push_cast
    ring
  rw [hx, hq] at h
  have h0 : (qnorm x : ℝ) = 0 := by linarith
  exact hn (by exact_mod_cast h0)

private lemma evalQ_of_qzero {x : QElem} (h : qzero x = true) (a : ℝ) : evalQ x a = 0 := by
  simp only [qzero, Bool.and_eq_true, beq_iff_eq] at h
  simp [evalQ, h.1, h.2]

abbrev QTPoly := QElem × QElem × QElem

def evalQT (f : QTPoly) (a t : ℝ) : ℝ :=
  evalQ f.1 a + evalQ f.2.1 a * t + evalQ f.2.2 a * t ^ 2

def qt0 : QTPoly := (q0, q0, q0)
def qt1 : QTPoly := (q1, q0, q0)
def qta : QTPoly := (qa, q0, q0)
def qta1sq : QTPoly := (qa1sq, q0, q0)
def qtt : QTPoly := (q0, q1, q0)

def qtadd (f g : QTPoly) : QTPoly := (qadd f.1 g.1, qadd f.2.1 g.2.1, qadd f.2.2 g.2.2)
def qtsub (f g : QTPoly) : QTPoly := (qsub f.1 g.1, qsub f.2.1 g.2.1, qsub f.2.2 g.2.2)
def qtscale (f : QTPoly) (c : ℚ) : QTPoly := (qscale f.1 c, qscale f.2.1 c, qscale f.2.2 c)
def qtmulQ (r : QElem) (f : QTPoly) : QTPoly := (qmul r f.1, qmul r f.2.1, qmul r f.2.2)
def qtmul11 (f g : QTPoly) : QTPoly :=
  (qmul f.1 g.1, qadd (qmul f.1 g.2.1) (qmul f.2.1 g.1), qmul f.2.1 g.2.1)

private lemma evalQT_qtadd (f g : QTPoly) (a t : ℝ) :
    evalQT (qtadd f g) a t = evalQT f a t + evalQT g a t := by
  simp only [qtadd, evalQT, evalQ_qadd]; ring

private lemma evalQT_qtsub (f g : QTPoly) (a t : ℝ) :
    evalQT (qtsub f g) a t = evalQT f a t - evalQT g a t := by
  simp only [qtsub, evalQT, evalQ_qsub]; ring

private lemma evalQT_qtscale (f : QTPoly) (c : ℚ) (a t : ℝ) :
    evalQT (qtscale f c) a t = (c : ℝ) * evalQT f a t := by
  simp only [qtscale, evalQT, evalQ_qscale]; ring

private lemma evalQT_qtmulQ (r : QElem) (f : QTPoly) {a t : ℝ} (hq : 3 * a ^ 2 - 9 * a + 4 = 0) :
    evalQT (qtmulQ r f) a t = evalQ r a * evalQT f a t := by
  simp only [qtmulQ, evalQT, evalQ_qmul _ _ hq]; ring

private lemma evalQT_qtmul11 {f g : QTPoly} (hf : f.2.2 = q0) (hg : g.2.2 = q0) {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) :
    evalQT (qtmul11 f g) a t = evalQT f a t * evalQT g a t := by
  simp only [qtmul11, evalQT, hf, hg, evalQ_qadd, evalQ_qmul _ _ hq]
  have hz : evalQ q0 a = 0 := by simp [q0, evalQ]
  rw [hz]; ring

def qth (x y : QTPoly) : QTPoly := qtsub (qtadd qt1 x) y
def qtv (x y z : QTPoly) : QTPoly := qtsub (qtscale (qtsub (qtadd x qta) z) 2) (qtmulQ qa (qth x y))
def qtE (x y z u w q l : QTPoly) : QTPoly :=
  qtsub (qtmulQ q4aa2 (qtsub (qtscale (qtsub (qtadd x u) l) 2) (qtmul11 (qth x y) (qth u w))))
        (qtmul11 (qtv x y z) (qtv u w q))

private lemma qth_snd2 {x y : QTPoly} (hx : x.2.2 = q0) (hy : y.2.2 = q0) : (qth x y).2.2 = q0 := by
  simp [qth, qtsub, qtadd, qt1, qsub, qadd, hx, hy, q0]

private lemma qtv_snd2 {x y z : QTPoly} (hx : x.2.2 = q0) (hy : y.2.2 = q0) (hz : z.2.2 = q0) :
    (qtv x y z).2.2 = q0 := by
  have h1 := qth_snd2 hx hy
  simp [qtv, qtsub, qtscale, qtadd, qtmulQ, qta, qa, qsub, qscale, qadd, qmul, hx, hz, h1, q0]

private lemma evalQT_qth (x y : QTPoly) (a t : ℝ) :
    evalQT (qth x y) a t = 1 + evalQT x a t - evalQT y a t := by
  simp only [qth, evalQT_qtsub, evalQT_qtadd]
  have h1 : evalQT qt1 a t = 1 := by simp [qt1, evalQT, q1, q0, evalQ]
  rw [h1]

private lemma evalQT_qtv (x y z : QTPoly) {a t : ℝ} (hq : 3 * a ^ 2 - 9 * a + 4 = 0) :
    evalQT (qtv x y z) a t =
      2 * (evalQT x a t + a - evalQT z a t) - a * (1 + evalQT x a t - evalQT y a t) := by
  simp only [qtv, evalQT_qtsub, evalQT_qtscale, evalQT_qtadd, evalQT_qtmulQ _ _ hq, evalQT_qth]
  have ha1 : evalQT qta a t = a := by simp [qta, qa, q0, evalQT, evalQ]
  have ha2 : evalQ qa a = a := by simp [qa, evalQ]
  rw [ha1, ha2]; norm_num

private lemma evalQT_qtE {x y z u w q l : QTPoly}
    (hx : x.2.2 = q0) (hy : y.2.2 = q0) (hz : z.2.2 = q0)
    (hu : u.2.2 = q0) (hw : w.2.2 = q0) (hqq : q.2.2 = q0) {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) :
    evalQT (qtE x y z u w q l) a t =
      (4 * a - a ^ 2) * (2 * (evalQT x a t + evalQT u a t - evalQT l a t) -
        (1 + evalQT x a t - evalQT y a t) * (1 + evalQT u a t - evalQT w a t)) -
      (2 * (evalQT x a t + a - evalQT z a t) - a * (1 + evalQT x a t - evalQT y a t)) *
      (2 * (evalQT u a t + a - evalQT q a t) - a * (1 + evalQT u a t - evalQT w a t)) := by
  have h1 := qth_snd2 hx hy
  have h2 := qth_snd2 hu hw
  have h3 := qtv_snd2 hx hy hz
  have h4 := qtv_snd2 hu hw hqq
  simp only [qtE, evalQT_qtsub, evalQT_qtmulQ _ _ hq, evalQT_qtscale, evalQT_qtadd,
    evalQT_qtmul11 h1 h2 hq, evalQT_qtmul11 h3 h4 hq, evalQT_qth, evalQT_qtv _ _ _ hq,
    q4aa2, evalQ]
  push_cast
  linear_combination (1 / 3 : ℝ) *
    (2 * (evalQT x a t + evalQT u a t - evalQT l a t) -
      (1 + evalQT x a t - evalQT y a t) * (1 + evalQT u a t - evalQT w a t)) * hq

def qtdeg (f : QTPoly) : ℕ :=
  if !qzero f.2.2 then 2
  else if !qzero f.2.1 then 1
  else 0

def qtEvalAt (f : QTPoly) (r : QElem) : QElem :=
  qadd f.1 (qmul r (qadd f.2.1 (qmul r f.2.2)))

def divRootStep (f : QTPoly) (r : QElem) : QTPoly :=
  if qtdeg f ≥ 1 && qzero (qtEvalAt f r) then
    (qadd f.2.1 (qmul f.2.2 r), f.2.2, q0)
  else f

def divRoot2 (f : QTPoly) (r : QElem) : QTPoly :=
  divRootStep (divRootStep f r) r

private lemma evalQT_divRootStep_eq_zero {f : QTPoly} {r : QElem} {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hf : evalQT f a t = 0) (hne : t ≠ evalQ r a) :
    evalQT (divRootStep f r) a t = 0 := by
  unfold divRootStep
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    have hz := evalQ_of_qzero hc.2 a
    simp only [qtEvalAt, evalQ_qadd, evalQ_qmul _ _ hq] at hz
    have hfac : evalQT f a t = (t - evalQ r a) * evalQT (qadd f.2.1 (qmul f.2.2 r), f.2.2, q0) a t +
        (evalQ f.1 a + evalQ r a * (evalQ f.2.1 a + evalQ r a * evalQ f.2.2 a)) := by
      simp only [evalQT, evalQ_qadd, evalQ_qmul _ _ hq]
      have hz0 : evalQ q0 a = 0 := by simp [q0, evalQ]
      rw [hz0]; ring
    rw [hf, hz, add_zero] at hfac
    exact (mul_eq_zero.mp hfac.symm).resolve_left (sub_ne_zero.mpr hne)
  · exact hf

private lemma evalQT_divRoot2_eq_zero {f : QTPoly} {r : QElem} {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hf : evalQT f a t = 0) (hne : t ≠ evalQ r a) :
    evalQT (divRoot2 f r) a t = 0 :=
  evalQT_divRootStep_eq_zero hq (evalQT_divRootStep_eq_zero hq hf hne) hne

def qres (f g : QTPoly) : QElem :=
  let df := qtdeg f
  let dg := qtdeg g
  if df == 0 then f.1
  else if dg == 0 then g.1
  else if df == 1 && dg == 1 then qsub (qmul f.2.1 g.1) (qmul f.1 g.2.1)
  else if df == 1 then
    qadd (qsub (qmul (qmul f.2.1 f.2.1) g.1) (qmul (qmul f.2.1 f.1) g.2.1))
         (qmul (qmul f.1 f.1) g.2.2)
  else if dg == 1 then
    qadd (qsub (qmul (qmul g.2.1 g.2.1) f.1) (qmul (qmul g.2.1 g.1) f.2.1))
         (qmul (qmul g.1 g.1) f.2.2)
  else
    let A := qsub (qmul f.2.2 g.1) (qmul f.1 g.2.2)
    let B := qsub (qmul f.2.2 g.2.1) (qmul f.2.1 g.2.2)
    let C := qsub (qmul f.2.1 g.1) (qmul f.1 g.2.1)
    qsub (qmul A A) (qmul B C)

private lemma evalQ_deg0 {f : QTPoly} (hd : qtdeg f = 0) {a t : ℝ} (hf : evalQT f a t = 0) :
    evalQ f.1 a = 0 := by
  unfold qtdeg at hd
  cases h2 : qzero f.2.2 <;> cases h1 : qzero f.2.1 <;> simp_all
  have hz2 := evalQ_of_qzero h2 a
  have hz1 := evalQ_of_qzero h1 a
  simp only [evalQT, hz2, hz1, zero_mul, add_zero] at hf
  exact hf

private lemma evalQ_deg1_snd2 {f : QTPoly} (hd : qtdeg f = 1) (a : ℝ) : evalQ f.2.2 a = 0 := by
  unfold qtdeg at hd
  cases h2 : qzero f.2.2 <;> simp_all
  exact evalQ_of_qzero h2 a

private lemma evalQ_qres_eq_zero {f g : QTPoly} {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hf : evalQT f a t = 0) (hg : evalQT g a t = 0) :
    evalQ (qres f g) a = 0 := by
  unfold qres
  dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · exact evalQ_deg0 (beq_iff_eq.mp h1) hf
  · exact evalQ_deg0 (beq_iff_eq.mp h2) hg
  · simp only [Bool.and_eq_true, beq_iff_eq] at h3
    have hf2 := evalQ_deg1_snd2 h3.1 a
    have hg2 := evalQ_deg1_snd2 h3.2 a
    simp only [evalQT, hf2, hg2, zero_mul, add_zero] at hf hg
    simp only [evalQ_qsub, evalQ_qmul _ _ hq]
    linear_combination evalQ f.2.1 a * hg - evalQ g.2.1 a * hf
  · have hf2 := evalQ_deg1_snd2 (beq_iff_eq.mp h4) a
    simp only [evalQT, hf2, zero_mul, add_zero] at hf
    simp only [evalQT] at hg
    simp only [evalQ_qadd, evalQ_qsub, evalQ_qmul _ _ hq]
    linear_combination (evalQ f.2.1 a) ^ 2 * hg -
      (evalQ f.2.1 a * evalQ g.2.1 a + evalQ g.2.2 a * (evalQ f.2.1 a * t - evalQ f.1 a)) * hf
  · have hg2 := evalQ_deg1_snd2 (beq_iff_eq.mp h5) a
    simp only [evalQT, hg2, zero_mul, add_zero] at hg
    simp only [evalQT] at hf
    simp only [evalQ_qadd, evalQ_qsub, evalQ_qmul _ _ hq]
    linear_combination (evalQ g.2.1 a) ^ 2 * hf -
      (evalQ g.2.1 a * evalQ f.2.1 a + evalQ f.2.2 a * (evalQ g.2.1 a * t - evalQ g.1 a)) * hg
  · simp only [evalQT] at hf hg
    simp only [evalQ_qsub, evalQ_qmul _ _ hq]
    set f0 := evalQ f.1 a; set f1 := evalQ f.2.1 a; set f2 := evalQ f.2.2 a
    set g0 := evalQ g.1 a; set g1 := evalQ g.2.1 a; set g2 := evalQ g.2.2 a
    linear_combination
      ((f2 * g0 - f0 * g2) * f2 - (f2 * g1 - f1 * g2) * (f1 + f2 * t)) * hg -
      ((f2 * g0 - f0 * g2) * g2 - (f2 * g1 - f1 * g2) * (g1 + g2 * t)) * hf

def qtval (bval : ℚ) : Nat → QTPoly
  | 0 => qta
  | 1 => ((bval, 0), q0, q0)
  | 2 => qta1sq
  | _ => qtt

private lemma qtval_snd2 (bval : ℚ) (k : Nat) : (qtval bval k).2.2 = q0 := by
  rcases k with _ | _ | _ | _ <;> rfl

private lemma evalQT_qtval (bval : ℚ) (i : Fin 4) {a b t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hb : b = (bval : ℝ)) :
    evalQT (qtval bval i.val) a t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) i := by
  fin_cases i
  · simp [qtval, qta, qa, q0, evalQT, evalQ]
  · simp [qtval, q0, evalQT, evalQ, hb]
  · simp only [qtval, qta1sq, qa1sq, q0, evalQT, evalQ]
    push_cast
    linear_combination -(1 / 3 : ℝ) * hq
  · simp [qtval, qtt, q0, q1, evalQT, evalQ]

def qWordEqs (bval : ℚ) (d0 d1 d2 d3 d4 : Nat) : List QTPoly :=
  let u0 := qtval bval d0; let u1 := qtval bval d1; let u2 := qtval bval d2
  let u3 := qtval bval d3; let u4 := qtval bval d4
  let qb : QTPoly := ((bval, 0), q0, q0)
  [ qtE u0 u1 u2 u0 u1 u2 qt0,
    qtE u0 u1 u2 qta1sq qta qt1 u3,
    qtE u0 u1 u2 qt1 qb qb u4,
    qtE u3 u2 u1 u3 u2 u1 qt0,
    qtE u3 u2 u1 qta1sq qta qt1 u0,
    qtE u3 u2 u1 qt1 qb qb u4 ]

def anyPairNonzeroQ : List QTPoly → Bool
  | [] => false
  | f :: fs =>
    (qtdeg f == 0 && qnorm f.1 != 0) ||
    fs.any (fun g => qnorm (qres f g) != 0) ||
    anyPairNonzeroQ fs

private lemma anyPairNonzeroQ_sound {fs : List QTPoly} {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0)
    (hfs : ∀ f ∈ fs, evalQT f a t = 0) (hchk : anyPairNonzeroQ fs = true) : False := by
  induction fs with
  | nil => simp [anyPairNonzeroQ] at hchk
  | cons f fs ih =>
    simp only [anyPairNonzeroQ, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      List.any_eq_true] at hchk
    have hf : evalQT f a t = 0 := hfs f List.mem_cons_self
    rcases hchk with (⟨hdeg, hnz⟩ | ⟨g, hg, hnz⟩) | hrest
    · exact evalQ_ne_zero_of_qnorm hq hnz (evalQ_deg0 hdeg hf)
    · exact evalQ_ne_zero_of_qnorm hq hnz
        (evalQ_qres_eq_zero hq hf (hfs g (List.mem_cons_of_mem f hg)))
    · exact ih (fun g hg => hfs g (List.mem_cons_of_mem f hg)) hrest

def checkNotAtQForB (bval : ℚ) (code : ℕ) : Bool :=
  let d0 := (code / 256) % 4
  let d1 := (code / 64) % 4
  let d2 := (code / 16) % 4
  let d3 := (code / 4) % 4
  let d4 := code % 4
  let eqs := qWordEqs bval d0 d1 d2 d3 d4
  let red := eqs.map (fun f => divRoot2 (divRoot2 f (bval, 0)) qa1sq)
  anyPairNonzeroQ red

def checkNotAtQ (code : ℕ) : Bool :=
  checkNotAtQForB (1 / 3) code && checkNotAtQForB 3 code

/- ### Part 4: Elimination over `ℤ[a]` and the 32-entry basis table -/

def wordEqs (d0 d1 d2 d3 d4 : Nat) : List TPoly :=
  let u0 := tval d0; let u1 := tval d1; let u2 := tval d2
  let u3 := tval d3; let u4 := tval d4
  [ tE u0 u1 u2 u0 u1 u2 t0,
    tE u0 u1 u2 ta1sq ta t1 u3,
    tE u0 u1 u2 t1 tb tb u4,
    tE u3 u2 u1 u3 u2 u1 t0,
    tE u3 u2 u1 ta1sq ta t1 u0,
    tE u3 u2 u1 t1 tb tb u4 ]

def gcdAdd (g nrm : List ℤ) : List ℤ :=
  let n' := pprim nrm
  if n'.isEmpty then g
  else if g.isEmpty then n'
  else pgcdFuel 15 g n'

private lemma evalZ_gcdAdd_eq_zero {g nrm : List ℤ} {a : ℝ}
    (hg : evalZ g a = 0) (hn : evalZ nrm a = 0) : evalZ (gcdAdd g nrm) a = 0 := by
  unfold gcdAdd
  dsimp only
  split_ifs
  · exact hg
  · exact evalZ_pprim_eq_zero hn
  · exact evalZ_pgcdFuel_eq_zero 15 hg (evalZ_pprim_eq_zero hn)

def elimDeg0 : List TPoly → List ℤ → List ℤ
  | [], g => g
  | f :: fs, g =>
    if isNonzeroConst g then g
    else if tdeg f == 0 then elimDeg0 fs (gcdAdd g (rnorm f.1))
    else elimDeg0 fs g

private lemma evalZ_elimDeg0_eq_zero {fs : List TPoly} {g : List ℤ} {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hfs : ∀ f ∈ fs, evalT f a b t = 0) (hg : evalZ g a = 0) :
    evalZ (elimDeg0 fs g) a = 0 := by
  induction fs generalizing g with
  | nil => exact hg
  | cons f fs ih =>
    unfold elimDeg0
    split_ifs with hc hd
    · exact hg
    · have hf0 := evalR_deg0 (beq_iff_eq.mp hd) (hfs f List.mem_cons_self)
      have hn := evalZ_rnorm_eq_zero hab hf0
      exact ih (fun h hh => hfs h (List.mem_cons_of_mem f hh)) (evalZ_gcdAdd_eq_zero hg hn)
    · exact ih (fun h hh => hfs h (List.mem_cons_of_mem f hh)) hg

def elimPairsWith (f : TPoly) : List TPoly → List ℤ → List ℤ
  | [], g => g
  | h :: hs, g =>
    if isNonzeroConst g then g
    else elimPairsWith f hs (gcdAdd g (rnorm (sylvesterRes f h)))

private lemma evalZ_elimPairsWith_eq_zero {f : TPoly} {hs : List TPoly} {g : List ℤ} {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hf : evalT f a b t = 0) (hhs : ∀ h ∈ hs, evalT h a b t = 0) (hg : evalZ g a = 0) :
    evalZ (elimPairsWith f hs g) a = 0 := by
  induction hs generalizing g with
  | nil => exact hg
  | cons h hs ih =>
    unfold elimPairsWith
    split_ifs
    · exact hg
    · have hr := evalR_sylvesterRes_eq_zero hab hf (hhs h List.mem_cons_self)
      have hn := evalZ_rnorm_eq_zero hab hr
      exact ih (fun k hk => hhs k (List.mem_cons_of_mem h hk)) (evalZ_gcdAdd_eq_zero hg hn)

def elimPairs : List TPoly → List ℤ → List ℤ
  | [], g => g
  | f :: fs, g =>
    if isNonzeroConst g then g
    else elimPairs fs (elimPairsWith f fs g)

private lemma evalZ_elimPairs_eq_zero {fs : List TPoly} {g : List ℤ} {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hfs : ∀ f ∈ fs, evalT f a b t = 0) (hg : evalZ g a = 0) :
    evalZ (elimPairs fs g) a = 0 := by
  induction fs generalizing g with
  | nil => exact hg
  | cons f fs ih =>
    unfold elimPairs
    split_ifs
    · exact hg
    · have hf := hfs f List.mem_cons_self
      have hrest : ∀ h ∈ fs, evalT h a b t = 0 := fun h hh => hfs h (List.mem_cons_of_mem f hh)
      exact ih hrest (evalZ_elimPairsWith_eq_zero hab hf hrest hg)

def forbiddenFactors : List (List ℤ) :=
  [[0, 1], [-1, 1], [-2, 1], [-3, 1], [-4, 1], [1, -3, 1]]

def stripList : List (List ℤ) → List ℤ → List ℤ
  | [], p => p
  | f :: fs, p => stripList fs (pstripFactor 10 p f)

private lemma evalZ_stripList {fs : List (List ℤ)} {p : List ℤ} {a : ℝ}
    (hp : evalZ p a = 0) (hfs : ∀ f ∈ fs, evalZ f a ≠ 0) :
    evalZ (stripList fs p) a = 0 := by
  induction fs generalizing p with
  | nil => exact hp
  | cons f fs ih =>
    exact ih (evalZ_pstripFactor 10 hp (hfs f List.mem_cons_self))
      (fun g hg => hfs g (List.mem_cons_of_mem f hg))

def qSpecial : List ℤ := [4, -9, 3]

def keepSpecial : List ℕ := [198, 306, 601]

def computeWordPoly (code : ℕ) : List ℤ :=
  let d0 := (code / 256) % 4
  let d1 := (code / 64) % 4
  let d2 := (code / 16) % 4
  let d3 := (code / 4) % 4
  let d4 := code % 4
  let eqs := wordEqs d0 d1 d2 d3 d4
  let g0 := elimDeg0 eqs []
  let g1 := if isNonzeroConst g0 then g0 else
    let pos1 := eqs.filter (fun f => tdeg f == 1)
    let pos2 := eqs.filter (fun f => tdeg f == 2)
    elimPairs (pos1 ++ pos2) g0
  let g2 := stripList forbiddenFactors g1
  if !(keepSpecial.contains code) && (pdivExact g2 qSpecial).isSome && checkNotAtQ code then
    pstripFactor 10 g2 qSpecial
  else g2

/-- The 32 pairwise coprime polynomials in `ℤ[a]` and their admissible word codes (each `≤ 6`). -/
def basis : List (List ℤ × List ℕ) :=
  [ ([1, -4, 0, 1], [30, 263, 493, 780, 834, 949]),
    ([3, -5, 1], [301, 343, 376, 724, 901]),
    ([1, -6, 2], [83, 242, 316, 964]),
    ([4, -9, 3], [198, 306, 601]),
    ([-1, 8, -6, 1], [540, 840]),
    ([1, -6, 8, 1, -4, 1], [441, 741]),
    ([1, -4, 1], [3, 523]),
    ([1, 0, -3, -2, 1], [461, 821]),
    ([4, -16, 32, -24, 5], [503, 862]),
    ([-75, 299, -355, 184, -44, 4], [940]),
    ([-27, 79, -53, 10], [423]),
    ([-3, 5, 2, -4, 1], [500]),
    ([-3, 5, 4], [860]),
    ([-3, 9, -6, 1], [683]),
    ([-2, 4, 2, -4, 1], [762]),
    ([-1, 10, -30, 29, -10, 1], [243]),
    ([1, -52, 181, -210, 106, -24, 2], [1022]),
    ([1, -8, 17, -11, 2], [163]),
    ([1, -8, 18, -5, -12, 4], [781]),
    ([1, -8, 19, -16, 5], [942]),
    ([1, -6, 5, 5, -5, 1], [241]),
    ([1, -6, 42, -200, 414, -396, 189, -44, 4], [782]),
    ([1, -3, -2, 1], [240]),
    ([1, -2, -5, -1, 10, -6, 1], [761]),
    ([1, -2, -1, -20, 64, -48, 10], [502]),
    ([1, 0, -12, -14, 12, 7, -6, 1], [783]),
    ([1, 0, 3, -4, 1], [263]),
    ([4, -37, 45, 76, -89, -16, 45, -17, 2], [943]),
    ([4, -25, 71, -150, 250, -261, 151, -44, 5], [941]),
    ([4, -4, -5, 2], [863]),
    ([4, -1, -3, 1], [501]),
    ([9, -30, -5, 23, -9, 1], [1020]) ]

def checkCode (code : ℕ) : Bool :=
  let g := computeWordPoly code
  let qs := (basis.filter (fun entry => entry.2.contains code)).map Prod.fst
  isNonzeroConst (stripList qs g)

def revCode (code : ℕ) : ℕ :=
  let d0 := (code / 256) % 4
  let d1 := (code / 64) % 4
  let d2 := (code / 16) % 4
  let d3 := (code / 4) % 4
  let d4 := code % 4
  256 * d3 + 64 * d2 + 16 * d1 + 4 * d0 + d4

def checkSymRange : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len + 1 =>
    (if start ≤ revCode start then checkCode start else true) && checkSymRange (start + 1) len

def checkPairwiseCoprimeAux : List (List ℤ × List ℕ) → Bool
  | [] => true
  | e :: es =>
    es.all (fun e' => isNonzeroConst (pgcdFuel 15 e.1 e'.1)) && checkPairwiseCoprimeAux es

/- ### Part 5: Kernel-verified certificates -/

private lemma cert_basis_cards : basis.all (fun e => e.2.length ≤ 6) = true := by decide

private lemma cert_basis_sym :
    basis.all (fun e => e.2.all (fun c => e.2.contains (revCode c))) = true := by decide

set_option maxHeartbeats 4000000 in
private lemma cert_basis_coprime : checkPairwiseCoprimeAux basis = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s00 : checkSymRange 0 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s01 : checkSymRange 32 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s02 : checkSymRange 64 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s03 : checkSymRange 96 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s04 : checkSymRange 128 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s05 : checkSymRange 160 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s06 : checkSymRange 192 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s07 : checkSymRange 224 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s08 : checkSymRange 256 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s09 : checkSymRange 288 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s10 : checkSymRange 320 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s11 : checkSymRange 352 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s12 : checkSymRange 384 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s13 : checkSymRange 416 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s14 : checkSymRange 448 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s15 : checkSymRange 480 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s16 : checkSymRange 512 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s17 : checkSymRange 544 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s18 : checkSymRange 576 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s19 : checkSymRange 608 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s20 : checkSymRange 640 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s21 : checkSymRange 672 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s22 : checkSymRange 704 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s23 : checkSymRange 736 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s24 : checkSymRange 768 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s25 : checkSymRange 800 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s26 : checkSymRange 832 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s27 : checkSymRange 864 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s28 : checkSymRange 896 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s29 : checkSymRange 928 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s30 : checkSymRange 960 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_s31 : checkSymRange 992 32 = true := by decide +kernel

private lemma checkSymRange_sound {start len code : ℕ} (h : checkSymRange start len = true)
    (hlo : start ≤ code) (hhi : code < start + len) (hsym : code ≤ revCode code) :
    checkCode code = true := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    simp only [checkSymRange, Bool.and_eq_true] at h
    by_cases heq : code = start
    · subst heq; simpa [hsym] using h.1
    · exact ih h.2 (by omega) (by omega)

private lemma checkCode_sym {code : ℕ} (hc : code < 1024) (hsym : code ≤ revCode code) :
    checkCode code = true := by
  have hq : code / 32 < 32 := by omega
  have hr : code = 32 * (code / 32) + code % 32 := by omega
  have hmod : code % 32 < 32 := by omega
  interval_cases h : code / 32
  · exact checkSymRange_sound cert_s00 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s01 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s02 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s03 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s04 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s05 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s06 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s07 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s08 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s09 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s10 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s11 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s12 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s13 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s14 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s15 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s16 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s17 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s18 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s19 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s20 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s21 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s22 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s23 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s24 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s25 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s26 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s27 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s28 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s29 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s30 (by omega) (by omega) hsym
  · exact checkSymRange_sound cert_s31 (by omega) (by omega) hsym

/- ### Part 6: Connecting to the target statement -/

open scoped Classical in
noncomputable def W (a : ℝ) : Finset ℕ :=
  match basis.find? (fun e => decide (evalZ e.1 a = 0)) with
  | some e => e.2.toFinset
  | none => ∅

private lemma W_card_le (a : ℝ) : (W a).card ≤ 6 := by
  unfold W
  cases hf : basis.find? (fun e => @decide (evalZ e.1 a = 0) (Classical.propDecidable _)) with
  | none => simp
  | some e =>
    have hmem : e ∈ basis := List.mem_of_find?_eq_some hf
    have hall : e.2.length ≤ 6 := by
      have := List.all_eq_true.mp cert_basis_cards e hmem
      simpa using this
    exact (List.toFinset_card_le e.2).trans hall

private lemma pairwise_disjoint_roots {L : List (List ℤ × List ℕ)}
    (hcop : checkPairwiseCoprimeAux L = true) (a : ℝ) :
    ∀ e ∈ L, evalZ e.1 a = 0 →
      (L.find? (fun e' => @decide (evalZ e'.1 a = 0) (Classical.propDecidable _))) = some e := by
  induction L with
  | nil => intro e he; cases he
  | cons x xs ih =>
    simp only [checkPairwiseCoprimeAux, Bool.and_eq_true, List.all_eq_true] at hcop
    intro e he hea
    rw [List.find?_cons]
    rcases List.mem_cons.mp he with rfl | hmem
    · simp [hea]
    · have hne : evalZ x.1 a ≠ 0 := by
        intro hx
        have hnz := hcop.1 e hmem
        exact evalZ_ne_zero_of_isNonzeroConst hnz a (evalZ_pgcdFuel_eq_zero 15 hx hea)
      simp only [decide_eq_false hne]
      exact ih hcop.2 e hmem hea

private lemma code_mem_W_of_basis {a : ℝ} {code : ℕ} {e : List ℤ × List ℕ}
    (he : e ∈ basis) (hea : evalZ e.1 a = 0) (hc : e.2.contains code = true) :
    code ∈ W a := by
  unfold W
  rw [pairwise_disjoint_roots cert_basis_coprime a e he hea]
  exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hc)

private lemma wordEqs_vanish (r : Fin 5 → Fin 4) {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hE1 : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i)
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0)
    (hE2 : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) i)
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0) :
    ∀ f ∈ wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val, evalT f a b t = 0 := by
  intro f hf
  simp only [wordEqs, List.mem_cons, List.not_mem_nil, or_false] at hf
  have h0 : evalT (tval (r 0).val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r 0) := evalT_tval (r 0) a b t
  have h1 : evalT (tval (r 1).val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r 1) := evalT_tval (r 1) a b t
  have h2 : evalT (tval (r 2).val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r 2) := evalT_tval (r 2) a b t
  have h3 : evalT (tval (r 3).val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r 3) := evalT_tval (r 3) a b t
  have h4 : evalT (tval (r 4).val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r 4) := evalT_tval (r 4) a b t
  have ht0 : evalT t0 a b t = 0 := by simp [t0, r0, evalT, evalR, evalZ]
  have ht1 : evalT t1 a b t = 1 := by simp [t1, r1, r0, evalT, evalR, evalZ]
  have hta : evalT ta a b t = a := by simp [ta, ra, r0, evalT, evalR, evalZ]
  have htb : evalT tb a b t = b := by simp [tb, rb, r0, evalT, evalR, evalZ]
  have hta1 : evalT ta1sq a b t = (a - 1) ^ 2 := by
    simp [ta1sq, ra1sq, r0, evalT, evalR, evalZ]; ring
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) hab,
      h0, h1, h2, ht0]
    exact hE1.1
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) rfl rfl rfl hab,
      h0, h1, h2, h3, hta1, hta, ht1]
    exact hE1.2.1
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) rfl rfl rfl hab,
      h0, h1, h2, h4, ht1, htb]
    exact hE1.2.2
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) hab,
      h3, h2, h1, ht0]
    exact hE2.1
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) rfl rfl rfl hab,
      h3, h2, h1, h0, hta1, hta, ht1]
    exact hE2.2.1
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) rfl rfl rfl hab,
      h3, h2, h1, h4, ht1, htb]
    exact hE2.2.2

private lemma qWordEqs_vanish (r : Fin 5 → Fin 4) (bval : ℚ) {a b t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hb : b = (bval : ℝ))
    (hE1 : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i)
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0)
    (hE2 : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) i)
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0) :
    ∀ f ∈ qWordEqs bval (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val, evalQT f a t = 0 := by
  intro f hf
  simp only [qWordEqs, List.mem_cons, List.not_mem_nil, or_false] at hf
  have h0 := evalQT_qtval bval (r 0) hq hb (t := t)
  have h1 := evalQT_qtval bval (r 1) hq hb (t := t)
  have h2 := evalQT_qtval bval (r 2) hq hb (t := t)
  have h3 := evalQT_qtval bval (r 3) hq hb (t := t)
  have h4 := evalQT_qtval bval (r 4) hq hb (t := t)
  have ht0 : evalQT qt0 a t = 0 := by simp [qt0, q0, evalQT, evalQ]
  have ht1 : evalQT qt1 a t = 1 := by simp [qt1, q1, q0, evalQT, evalQ]
  have hta : evalQT qta a t = a := by simp [qta, qa, q0, evalQT, evalQ]
  have htb : evalQT ((bval, 0), q0, q0) a t = b := by simp [q0, evalQT, evalQ, hb]
  have hta1 : evalQT qta1sq a t = (a - 1) ^ 2 := by
    simp only [qta1sq, qa1sq, q0, evalQT, evalQ]
    push_cast
    linear_combination -(1 / 3 : ℝ) * hq
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) hq,
      h0, h1, h2, ht0]
    exact hE1.1
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) rfl rfl rfl hq,
      h0, h1, h2, h3, hta1, hta, ht1]
    exact hE1.2.1
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) rfl rfl rfl hq,
      h0, h1, h2, h4, ht1, htb]
    exact hE1.2.2
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) hq,
      h3, h2, h1, ht0]
    exact hE2.1
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) rfl rfl rfl hq,
      h3, h2, h1, h0, hta1, hta, ht1]
    exact hE2.2.1
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) rfl rfl rfl hq,
      h3, h2, h1, h4, ht1, htb]
    exact hE2.2.2

private lemma evalZ_forbidden_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ha2 : a ≠ (a - 1) ^ 2) :
    ∀ f ∈ forbiddenFactors, evalZ f a ≠ 0 := by
  intro f hf
  simp only [forbiddenFactors, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [evalZ]; linarith
  · simp [evalZ]; linarith
  · simp [evalZ]; linarith
  · simp [evalZ]; linarith
  · simp [evalZ]; linarith
  · simp only [evalZ]; push_cast
    intro h; apply ha2; linarith

private lemma decode_digits (r : Fin 5 → Fin 4) :
    let code := 256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val
    (code / 256) % 4 = (r 0).val ∧
    (code / 64) % 4 = (r 1).val ∧
    (code / 16) % 4 = (r 2).val ∧
    (code / 4) % 4 = (r 3).val ∧
    code % 4 = (r 4).val ∧
    code < 1024 := by
  have h0 := (r 0).isLt; have h1 := (r 1).isLt; have h2 := (r 2).isLt
  have h3 := (r 3).isLt; have h4 := (r 4).isLt
  omega

private lemma mem_W_of_rev {a : ℝ} {code : ℕ} (h : revCode code ∈ W a) (hinv : revCode (revCode code) = code) :
    code ∈ W a := by
  unfold W at h ⊢
  cases hf : basis.find? (fun e => @decide (evalZ e.1 a = 0) (Classical.propDecidable _)) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    have hmem : e ∈ basis := List.mem_of_find?_eq_some hf
    have hsym := List.all_eq_true.mp (List.all_eq_true.mp cert_basis_sym e hmem) (revCode code)
      (List.mem_toFinset.mp h)
    rw [hinv] at hsym
    exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hsym)

private lemma main_catalogue_sym (r : Fin 5 → Fin 4) {a b t : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (ha2 : a ≠ (a - 1) ^ 2) (htb : t ≠ b) (hta1 : t ≠ (a - 1) ^ 2)
    (hsym : let code := 256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val
      code ≤ revCode code)
    (hAr : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i)
      a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0)
    (hArev : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) i)
      a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0) :
    256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val ∈ W a := by
  dsimp only at hAr hArev hsym
  rcases hAr with ⟨hab, hE1a, hE1b, hE1c⟩
  rcases hArev with ⟨_, hE2a, hE2b, hE2c⟩
  set code := 256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val
  have ⟨hd0, hd1, hd2, hd3, hd4, hclt⟩ := decode_digits r
  have heqs : ∀ f ∈ wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val, evalT f a b t = 0 :=
    wordEqs_vanish r hab ⟨hE1a, hE1b, hE1c⟩ ⟨hE2a, hE2b, hE2c⟩
  have hg_zero : evalZ (computeWordPoly code) a = 0 := by
    unfold computeWordPoly
    dsimp only
    rw [hd0, hd1, hd2, hd3, hd4]
    have hg0 : evalZ (elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []) a = 0 :=
      evalZ_elimDeg0_eq_zero hab heqs rfl
    have hg1 : evalZ (if isNonzeroConst (elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []) then
        elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []
      else elimPairs (List.filter (fun f => tdeg f == 1) (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) ++
        List.filter (fun f => tdeg f == 2) (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val))
        (elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) [])) a = 0 := by
      split_ifs
      · exact hg0
      · exact evalZ_elimPairs_eq_zero hab (fun f hf => by
          simp only [List.mem_append, List.mem_filter] at hf
          rcases hf with ⟨h, _⟩ | ⟨h, _⟩ <;> exact heqs f h) hg0
    set g := stripList forbiddenFactors (if isNonzeroConst (elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []) then
        elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []
      else elimPairs (List.filter (fun f => tdeg f == 1) (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) ++
        List.filter (fun f => tdeg f == 2) (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val))
        (elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []))
    have hg2 : evalZ g a = 0 :=
      evalZ_stripList hg1 (evalZ_forbidden_ne_zero ha0 ha1 ha2)
    by_cases hsp : ((!keepSpecial.contains code && (pdivExact g qSpecial).isSome && checkNotAtQ code) = true)
    · rw [if_pos hsp]
      simp only [Bool.and_eq_true] at hsp
      have hqne : evalZ qSpecial a ≠ 0 := by
        intro hqz
        have hq : 3 * a ^ 2 - 9 * a + 4 = 0 := by
          simp only [qSpecial, evalZ] at hqz; push_cast at hqz; linarith
        have hb3 : (3 * b - 1) * (b - 3) = 0 := by
          linear_combination 3 * hab - b * hq
        have hbc : b = ((1 / 3 : ℚ) : ℝ) ∨ b = ((3 : ℚ) : ℝ) := by
          rcases mul_eq_zero.mp hb3 with h | h
          · left; push_cast; linarith
          · right; push_cast; linarith
        have hchkQ := hsp.2
        simp only [checkNotAtQ, Bool.and_eq_true] at hchkQ
        have hne_a1 : t ≠ evalQ qa1sq a := by
          intro heq
          apply hta1
          rw [heq]
          simp only [qa1sq, evalQ]; push_cast
          linear_combination -(1 / 3 : ℝ) * hq
        rcases hbc with hb1 | hb2
        · have hne_b : t ≠ evalQ ((1 / 3 : ℚ), 0) a := by
            simp only [evalQ, Rat.cast_zero, zero_mul, add_zero]; rwa [← hb1]
          have hqeqs := qWordEqs_vanish r (1 / 3) hq hb1 ⟨hE1a, hE1b, hE1c⟩ ⟨hE2a, hE2b, hE2c⟩
          have hred : ∀ f ∈ (qWordEqs (1 / 3) (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val).map
              (fun f => divRoot2 (divRoot2 f ((1 / 3 : ℚ), 0)) qa1sq), evalQT f a t = 0 := by
            intro f hf
            obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
            exact evalQT_divRoot2_eq_zero hq (evalQT_divRoot2_eq_zero hq (hqeqs f0 hf0) hne_b) hne_a1
          have hchk1 := hchkQ.1
          unfold checkNotAtQForB at hchk1
          dsimp only at hchk1
          rw [hd0, hd1, hd2, hd3, hd4] at hchk1
          exact anyPairNonzeroQ_sound hq hred hchk1
        · have hne_b : t ≠ evalQ ((3 : ℚ), 0) a := by
            simp only [evalQ, Rat.cast_zero, zero_mul, add_zero]; rwa [← hb2]
          have hqeqs := qWordEqs_vanish r 3 hq hb2 ⟨hE1a, hE1b, hE1c⟩ ⟨hE2a, hE2b, hE2c⟩
          have hred : ∀ f ∈ (qWordEqs 3 (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val).map
              (fun f => divRoot2 (divRoot2 f ((3 : ℚ), 0)) qa1sq), evalQT f a t = 0 := by
            intro f hf
            obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
            exact evalQT_divRoot2_eq_zero hq (evalQT_divRoot2_eq_zero hq (hqeqs f0 hf0) hne_b) hne_a1
          have hchk2 := hchkQ.2
          unfold checkNotAtQForB at hchk2
          dsimp only at hchk2
          rw [hd0, hd1, hd2, hd3, hd4] at hchk2
          exact anyPairNonzeroQ_sound hq hred hchk2
      exact evalZ_pstripFactor 10 hg2 hqne
    · rw [if_neg hsp]
      exact hg2
  have hchk := checkCode_sym hclt hsym
  unfold checkCode at hchk
  dsimp only at hchk
  by_contra hnotmem
  have hqs_nz : ∀ q ∈ (basis.filter (fun entry => entry.2.contains code)).map Prod.fst,
      evalZ q a ≠ 0 := by
    intro q hq hqz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_filter] at he
    exact hnotmem (code_mem_W_of_basis he.1 hqz he.2)
  exact evalZ_ne_zero_of_isNonzeroConst hchk a (evalZ_stripList hg_zero hqs_nz)

private lemma main_catalogue :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  refine ⟨W, W_card_le, ?_⟩
  intro r a b t
  dsimp only
  intro ha0 ha1 ha2 htb hta1 hAr hArev
  set code := 256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val
  have ⟨hd0, hd1, hd2, hd3, hd4, hclt⟩ := decode_digits r
  by_cases hle : code ≤ revCode code
  · exact main_catalogue_sym r ha0 ha1 ha2 htb hta1 hle hAr hArev
  · let r' : Fin 5 → Fin 4 := ![r 3, r 2, r 1, r 0, r 4]
    have hrev_r' : (![r' 3, r' 2, r' 1, r' 0, r' 4] : Fin 5 → Fin 4) = r := by
      ext i; fin_cases i <;> rfl
    have hcode' : 256 * (r' 0).val + 64 * (r' 1).val + 16 * (r' 2).val + 4 * (r' 3).val + (r' 4).val =
        revCode code := by
      unfold revCode; dsimp only [r']; rw [hd0, hd1, hd2, hd3, hd4]; rfl
    have hinv : revCode (revCode code) = code := by
      have ⟨hd0', hd1', hd2', hd3', hd4', _⟩ := decode_digits r'
      rw [← hcode']; unfold revCode; dsimp only; rw [hd0', hd1', hd2', hd3', hd4']; rfl
    have hle' : 256 * (r' 0).val + 64 * (r' 1).val + 16 * (r' 2).val + 4 * (r' 3).val + (r' 4).val ≤
        revCode (256 * (r' 0).val + 64 * (r' 1).val + 16 * (r' 2).val + 4 * (r' 3).val + (r' 4).val) := by
      rw [hcode', hinv]; omega
    have hArev' : (let h := fun x y : ℝ => 1 + x - y
        let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
        let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
        let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r' 3, r' 2, r' 1, r' 0, r' 4] : Fin 5 → Fin 4) i)
        a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
        E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
        E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
        E (u 0) (u 1) (u 2) 1 b b (u 4) = 0) := by
      rw [hrev_r']; exact hAr
    have hmem' := main_catalogue_sym r' ha0 ha1 ha2 htb hta1 hle' hArev hArev'
    rw [hcode'] at hmem'
    exact mem_W_of_rev hmem' hinv

end OMA.E1082Catalogue

theorem sol_h2 :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.E1082Catalogue.main_catalogue


theorem OMA.solution : OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.main sol_h1 sol_h2
