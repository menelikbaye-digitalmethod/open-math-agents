import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! A cardinality product bound using the widest horizontal chord and the
vertical extent of the most populated column of each of two sets. -/
namespace Product352
open Finset
abbrev Site := ℤ × ℤ

lemma frame (S : Finset Site) (ne : S.Nonempty) :
    ∃ l ∈ S, ∃ r ∈ S, ∃ b ∈ S, ∃ t ∈ S, b.1=t.1 ∧ l.1≤r.1 ∧ b.2≤t.2 ∧
      (S.card:ℤ) ≤ (r.1-l.1+1)*(t.2-b.2+1) := by
  classical
  obtain ⟨l,hl,hmin⟩ := S.exists_min_image Prod.fst ne
  obtain ⟨r,hr,hmax⟩ := S.exists_max_image Prod.fst ne
  let X := S.image Prod.fst
  let col (x : ℤ) := S.filter fun p => p.1=x
  obtain ⟨k,hk,full⟩ := X.exists_max_image (fun x => (col x).card) (ne.image _)
  obtain ⟨p,hp,pk⟩ := mem_image.mp hk
  have hn : (col k).Nonempty := ⟨p,mem_filter.mpr ⟨hp,pk⟩⟩
  obtain ⟨b,hb,bmin⟩ := (col k).exists_min_image Prod.snd hn
  obtain ⟨t,ht,tmax⟩ := (col k).exists_max_image Prod.snd hn
  obtain ⟨hbS,bx⟩ := mem_filter.mp hb
  obtain ⟨htS,tx⟩ := mem_filter.mp ht
  have lr := hmax l hl
  have bt := bmin t ht
  refine ⟨l,hl,r,hr,b,hbS,t,htS,bx.trans tx.symm,lr,bt,?_⟩
  have nx : (X.card:ℤ) ≤ r.1-l.1+1 := by
    have sub : X ⊆ Icc l.1 r.1 := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨hmin _ hp,hmax _ hp⟩
    have h := Int.ofNat_le.mpr (card_le_card sub)
    rw [Int.card_Icc_of_le (a := l.1) (b := r.1) (by omega)] at h
    omega
  have ny : ((col k).card:ℤ) ≤ t.2-b.2+1 := by
    have h : (col k).card ≤ (Icc b.2 t.2).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro p hp; exact mem_Icc.mpr ⟨bmin _ hp,tmax _ hp⟩
      · intro p hp q hq e
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
    have hh := Int.ofNat_le.mpr h
    rw [Int.card_Icc_of_le (a := b.2) (b := t.2) (by omega)] at hh
    omega
  have cnt : S.card ≤ X.card*(col k).card := by
    calc
      S.card = ∑ x ∈ X, (col x).card := card_eq_sum_card_image Prod.fst S
      _ ≤ ∑ _ ∈ X, (col k).card := sum_le_sum full
      _ = _ := by simp
  have co : (S.card:ℤ) ≤ (X.card:ℤ)*(col k).card := by exact_mod_cast cnt
  exact co.trans (mul_le_mul nx ny (by positivity) (by omega))
end Product352

open Product352 in
theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro m hm S gap E he F hf cross
  by_cases e : E = ∅
  · simp [e]
  by_cases f : F = ∅
  · simp [f]
  obtain ⟨l,hl,r,hr,b,hb,t,ht,ex,ew,eh,countE⟩ := frame E (Finset.nonempty_iff_ne_empty.mpr e)
  obtain ⟨L,hL,R,hR,B,hB,T,hT,fx,fw,fh,countF⟩ := frame F (Finset.nonempty_iff_ne_empty.mpr f)
  let n := 2*(m:ℤ)^2
  have diam (p q : Site) (hp : p ∈ S) (hq : q ∈ S) :
      q.1-p.1 < n ∧ q.2-p.2 < n := by
    have g := gap p hp q hq p hp
    have h : max |q.1-p.1| |q.2-p.2| < n := by simpa [n,abs_mul,sq_nonneg] using g
    exact ⟨(le_abs_self _).trans_lt ((le_max_left _ _).trans_lt h),
      (le_abs_self _).trans_lt ((le_max_right _ _).trans_lt h)⟩
  have wl := (diam l r (he hl) (he hr)).1
  have vl := (diam b t (he hb) (he ht)).2
  have wr := (diam L R (hf hL) (hf hR)).1
  have vr := (diam B T (hf hB) (hf hT)).2
  have c1 := (abs_le.mp (cross l hl r hr B hB T hT)).2
  have c2 := (abs_le.mp (cross b hb t ht L hL R hR)).1
  rw [fx] at c1
  rw [ex] at c2
  have cap1 : (r.1-l.1+1)*(T.2-B.2+1) ≤ 4*n := by
    dsimp [n] at *
    nlinarith only [c1,wl,vr]
  have cap2 : (R.1-L.1+1)*(t.2-b.2+1) ≤ 4*n := by
    dsimp [n] at *
    nlinarith only [c2,wr,vl]
  have cnt := mul_le_mul countE countF (by positivity) (mul_nonneg (by omega) (by omega))
  have total := mul_le_mul cap1 cap2 (mul_nonneg (by omega) (by omega))
    (by dsimp [n]; positivity)
  have last : (E.card:ℤ)*(F.card:ℤ) ≤ 64*(m:ℤ)^4 := by
    dsimp [n] at total
    nlinarith only [cnt,total]
  exact_mod_cast last
