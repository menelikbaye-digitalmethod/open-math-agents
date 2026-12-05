import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1
import Mathlib

/-! Count integer points using the extreme columns and the vertical span of
the fullest column. Repeated-vertex triples bound both coordinate spans. -/
open Finset

theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R1.H2 := by
  classical
  intro m hm S avoids low
  by_cases empty : S = ∅
  · simp [empty]
  have ne := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨l,hl,hmin⟩ := S.exists_min_image Prod.fst ne
  obtain ⟨r,hr,hmax⟩ := S.exists_max_image Prod.fst ne
  let X := S.image Prod.fst
  let col (x : ℤ) := S.filter fun p => p.1 = x
  obtain ⟨k,hk,full⟩ := X.exists_max_image (fun x => (col x).card) (ne.image _)
  obtain ⟨someP,hP,hPk⟩ := mem_image.mp hk
  have hcol : (col k).Nonempty := ⟨someP,mem_filter.mpr ⟨hP,hPk⟩⟩
  obtain ⟨b,hb,bmin⟩ := (col k).exists_min_image Prod.snd hcol
  obtain ⟨t,ht,tmax⟩ := (col k).exists_max_image Prod.snd hcol
  obtain ⟨hbS,hbx⟩ := mem_filter.mp hb
  obtain ⟨htS,htx⟩ := mem_filter.mp ht
  let W := r.1-l.1
  let V := t.2-b.2
  have w0 : 0 ≤ W := sub_nonneg.mpr (hmax l hl)
  have v0 : 0 ≤ V := sub_nonneg.mpr (bmin t ht)
  have pair (p q : ℤ × ℤ) (hp : p ∈ S) (hq : q ∈ S) :
      max |q.1-p.1| |q.2-p.2| < 2*(m:ℤ)^2 := by
    have h := avoids p hp q hq p hp
    simpa [abs_mul,sq_nonneg] using h
  have wle : W ≤ 2*(m:ℤ)^2 :=
    (le_abs_self _).trans ((le_max_left _ _).trans (pair l r hl hr).le)
  have vle : V ≤ 2*(m:ℤ)^2 :=
    (le_abs_self _).trans ((le_max_right _ _).trans (pair b t hbS htS).le)
  have area : W*V ≤ 4*(m:ℤ)^2 := by
    have left := low b hbS t htS l hl
    have right := low t htS b hbS r hr
    change (t.1-b.1)*(l.2-b.2)-(t.2-b.2)*(l.1-b.1) ≤ _ at left
    change (b.1-t.1)*(r.2-t.2)-(b.2-t.2)*(r.1-t.1) ≤ _ at right
    rw [hbx,htx] at left right
    dsimp [W,V]
    nlinarith only [left,right]
  have nx : (X.card:ℤ) ≤ W+1 := by
    have sub : X ⊆ Icc l.1 r.1 := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact mem_Icc.mpr ⟨hmin p hp,hmax p hp⟩
    have e : ((Icc l.1 r.1).card:ℤ) = W+1 := by
      rw [Int.card_Icc_of_le (a := l.1) (b := r.1) (by dsimp [W] at w0; omega)]
      dsimp [W];ring
    exact (Int.ofNat_le.mpr (card_le_card sub)).trans_eq e
  have ny : ((col k).card:ℤ) ≤ V+1 := by
    have h : (col k).card ≤ (Icc b.2 t.2).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro x hx
        exact mem_Icc.mpr ⟨bmin x hx,tmax x hx⟩
      · intro x hx y hy eq
        exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
    have e : ((Icc b.2 t.2).card:ℤ) = V+1 := by
      rw [Int.card_Icc_of_le (a := b.2) (b := t.2) (by dsimp [V] at v0; omega)]
      dsimp [V];ring
    exact (Int.ofNat_le.mpr h).trans_eq e
  have count : S.card ≤ X.card*(col k).card := by
    calc
      S.card = ∑ x ∈ X, (col x).card := card_eq_sum_card_image Prod.fst S
      _ ≤ ∑ _ ∈ X, (col k).card := sum_le_sum full
      _ = _ := by simp
  have count' : (S.card:ℤ) ≤ (X.card:ℤ)*(col k).card := by exact_mod_cast count
  have product := mul_le_mul nx ny (Int.natCast_nonneg _) (by omega)
  have m1 : (1:ℤ) ≤ m := by exact_mod_cast hm
  have pos : 1 ≤ (m:ℤ)^2 := by nlinarith [sq_nonneg ((m:ℤ)-1)]
  have last : (S.card:ℤ) ≤ 16*(m:ℤ)^2 := by
    nlinarith only [count'.trans product,area,wle,vle,pos]
  exact_mod_cast last
