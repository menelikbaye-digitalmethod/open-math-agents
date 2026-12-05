import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1_H1_R1
import Mathlib

/-! Direct finite bound for a full affine array. One near-target triangle
is found by quotient and remainder in the translates of two adjacent rows. -/
namespace Arrays352
abbrev Site := ℤ × ℤ
def w (u : Site) := max |u.1| |u.2|
def cross (u v : Site) := u.1*v.2-u.2*v.1
def det (p q r : Site) := cross (q-p) (r-p)
def atSite (o u v : Site) (i j : ℤ) : Site := (o.1+i*u.1+j*v.1,o.2+i*u.2+j*v.2)

lemma w_nonneg (z : Site) : 0 ≤ w z := (abs_nonneg _).trans (le_max_left _ _)
lemma abs_cross (u v : Site) : |cross u v| ≤ 2*w u*w v := by
  have tri := abs_sub (u.1*v.2) (u.2*v.1)
  rw [abs_mul,abs_mul] at tri
  have a := mul_le_mul (le_max_left |u.1| |u.2|) (le_max_right |v.1| |v.2|)
    (abs_nonneg _) (w_nonneg u)
  have b := mul_le_mul (le_max_right |u.1| |u.2|) (le_max_left |v.1| |v.2|)
    (abs_nonneg _) (w_nonneg u)
  dsimp [cross,w] at *
  linarith only [tri,a,b]

lemma long_base (a : ℤ) (ha : 0 ≤ a) (u v : Site) :
    a*w u ≤ w (a*u.1-v.1,a*u.2-v.2)+w v := by
  have coord (x y : ℤ) : a*|x| ≤ |a*x-y|+|y| := by
    have e := abs_add_le (a*x-y) y
    simpa [abs_mul,abs_of_nonneg ha] using e
  have h1 := coord u.1 v.1
  have h2 := coord u.2 v.2
  simp only [w,mul_max_of_nonneg _ _ ha,max_le_iff]
  constructor
  · exact h1.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact h2.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- If all triples of a full, rank-two integer array satisfy the rounding
margin, its number of sites is at most 12t, or 24m² for target t=2m². -/
theorem full_array (a b t : ℤ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (o u v : Site) (indep : cross u v ≠ 0)
    (avoid : ∀ i ∈ Set.Icc 0 a, ∀ j ∈ Set.Icc 0 b,
      ∀ k ∈ Set.Icc 0 a, ∀ l ∈ Set.Icc 0 b,
      ∀ h ∈ Set.Icc 0 a, ∀ s ∈ Set.Icc 0 b,
      w (atSite o u v k l-atSite o u v i j) <
        |det (atSite o u v i j) (atSite o u v k l) (atSite o u v h s)-t|) :
    (a+1)*(b+1) ≤ 12*t := by
  have small : (a+1)*(b+1) ≤ 4*(a*b) := by
    have a1 : a+1 ≤ 2*a := by omega
    have b1 : b+1 ≤ 2*b := by omega
    nlinarith only [mul_le_mul a1 b1 (by omega : 0 ≤ b+1) (by omega : 0 ≤ 2*a)]
  suffices bound : a*b ≤ 3*t by linarith
  by_cases enough : a*b ≤ t
  · omega
  let D := |cross u v|
  have dp : 0 < D := abs_pos.mpr indep
  let n := t/D
  have hn : 0 ≤ n := Int.ediv_nonneg ht.le dp.le
  have nab : n < b*a := by
    dsimp [n]; rw [mul_comm b a]
    exact (Int.ediv_le_self D ht.le).trans_lt (lt_of_not_ge enough)
  let i := n%a
  let j := n/a
  have hi : i ∈ Set.Icc 0 a := ⟨Int.emod_nonneg _ (by omega),(Int.emod_lt_of_pos _ ha).le⟩
  have hj : j+1 ∈ Set.Icc 0 b := by
    have l := Int.ediv_nonneg hn ha.le
    have h := (Int.ediv_lt_iff_lt_mul ha).mpr nab
    dsimp [j]; constructor <;> omega
  have zA : 0 ∈ Set.Icc (0:ℤ) a := ⟨le_rfl,ha.le⟩
  have zB : 0 ∈ Set.Icc (0:ℤ) b := ⟨le_rfl,hb.le⟩
  have eB : 1 ∈ Set.Icc (0:ℤ) b := ⟨by decide,by omega⟩
  have aA : a ∈ Set.Icc (0:ℤ) a := ⟨ha.le,le_rfl⟩
  have bB : b ∈ Set.Icc (0:ℤ) b := ⟨hb.le,le_rfl⟩
  let p := atSite o u v 0 1
  let q := atSite o u v a 0
  let r := atSite o u v i (j+1)
  have repr : i+j*a=n := Int.emod_add_ediv_mul _ _
  have value : det p q r = n*cross u v := by
    rw [← repr]
    dsimp [det,cross,p,q,r,atSite]
    ring
  have neg : det q p r = -det p q r := by dsimp [det,cross]; ring
  have span_symm : w (p-q) = w (q-p) := by
    simp only [w,Prod.fst_sub,Prod.snd_sub,abs_sub_comm]
  have near : w (q-p) < |n*D-t| := by
    by_cases sign : 0 ≤ cross u v
    · simpa only [D,abs_of_nonneg sign,← value] using
        avoid 0 zA 1 eB a aA 0 zB i hi (j+1) hj
    · have h := avoid a aA 0 zB 0 zA 1 eB i hi (j+1) hj
      change w (p-q) < |det q p r-t| at h
      rw [span_symm,neg,value] at h
      simpa only [D,abs_of_neg (lt_of_not_ge sign),mul_neg] using h
  have rem := Int.emod_add_ediv_mul t D
  change t%D+n*D=t at rem
  have mod0 := Int.emod_nonneg t dp.ne'
  have modlt := Int.emod_lt_of_pos t dp
  have normlt : w (q-p) < D := by
    rw [abs_of_nonpos (by omega : n*D-t ≤ 0)] at near
    omega
  have base : q-p = (a*u.1-v.1,a*u.2-v.2) := by
    ext <;> dsimp [p,q,atSite] <;> ring
  rw [base] at normlt
  have du := abs_cross u v
  have uw : 1 ≤ w u := by
    by_contra! h
    have z : w u = 0 := by have := w_nonneg u; omega
    rw [z] at du
    dsimp [D] at dp
    linarith
  have vcomp : w v ≤ w u * w v := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right uw (w_nonneg v)
  have cap := long_base a ha.le u v
  have product : a*w u < (3*w v)*w u := by
    dsimp [D] at normlt
    linarith only [cap,normlt,du,vcomp]
  have aBound : a < 3*w v := lt_of_mul_lt_mul_right product (w_nonneg u)
  have chord := avoid 0 zA 0 zB 0 zA b bB 0 zA 0 zB
  have ev : atSite o u v 0 b-atSite o u v 0 0 = (b*v.1,b*v.2) := by
    ext <;> dsimp [atSite] <;> ring
  have origin : det (atSite o u v 0 0) (atSite o u v 0 b) (atSite o u v 0 0) = 0 := by
    simp [det,cross]
  rw [ev,origin,zero_sub,abs_neg,abs_of_pos ht] at chord
  have scale : w (b*v.1,b*v.2) = b*w v := by
    simp only [w,abs_mul,abs_of_pos hb,mul_max_of_nonneg _ _ hb.le]
  rw [scale] at chord
  nlinarith only [mul_lt_mul_of_pos_right aBound hb,chord]
open Finset

def indexBox (W H : ℤ) : Finset Site := Icc 0 (W-1,H-1)
lemma index_size {W H : ℤ} (hw : 0 < W) (hh : 0 < H) : ((indexBox W H).card:ℤ) = W*H := by
  rw [indexBox,Icc_prod_def,card_product,Nat.cast_mul]
  change ((Icc (0:ℤ) (W-1)).card:ℤ)*((Icc (0:ℤ) (H-1)).card:ℤ) = W*H
  rw [Int.card_Icc_of_le (a := 0) (b := W-1) (by omega),
      Int.card_Icc_of_le (a := 0) (b := H-1) (by omega)]
  ring

lemma translate {X P T : Finset Site} (x y z : Site)
    (fits : ∀ k ∈ T, k+x ∈ X ∧ k+y ∈ X ∧ k+z ∈ X)
    (mass : 3*(X \ P).card < T.card) :
    ∃ k ∈ T, k+x ∈ P ∧ k+y ∈ P ∧ k+z ∈ P := by
  classical
  let bad (u : Site) := T.filter fun k => k+u ∉ P
  have cost (u : Site) (inside : ∀ k ∈ T, k+u ∈ X) :
      (bad u).card ≤ (X \ P).card := by
    apply card_le_card_of_injOn (fun k => k+u)
    · intro k hk
      obtain ⟨ht,miss⟩ := mem_filter.mp hk
      exact mem_sdiff.mpr ⟨inside _ ht,miss⟩
    · exact (add_left_injective u).injOn
  by_contra none
  have cover : T ⊆ bad x ∪ bad y ∪ bad z := by
    intro k hk
    by_contra missing
    simp only [bad,mem_union,mem_filter,hk,true_and,not_or,not_not] at missing
    exact none ⟨k,hk,missing.1.1,missing.1.2,missing.2⟩
  have c := card_le_card cover
  have d := card_union_le (bad x) (bad y)
  have e := card_union_le (bad x ∪ bad y) (bad z)
  have u := cost x fun k h => (fits k h).1
  have v := cost y fun k h => (fits k h).2.1
  have w' := cost z fun k h => (fits k h).2.2
  omega

lemma w_scale (a : ℤ) (ha : 0 ≤ a) (u : Site) : w (a*u.1,a*u.2) = a*w u := by
  simp [w,abs_mul,abs_of_nonneg ha,mul_max_of_nonneg _ _ ha]

lemma index_shift (o u v k : Site) (i j : ℤ) :
    atSite o u v (k.1+i) (k.2+j) =
      atSite o u v i j + (k.1*u.1+k.2*v.1,k.1*u.2+k.2*v.2) := by
  ext <;> dsimp [atSite] <;> ring

lemma full_all (a b t : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (o u v : Site) (indep : cross u v ≠ 0)
    (avoid : ∀ i ∈ Set.Icc 0 a, ∀ j ∈ Set.Icc 0 b,
      ∀ k ∈ Set.Icc 0 a, ∀ l ∈ Set.Icc 0 b,
      ∀ h ∈ Set.Icc 0 a, ∀ s ∈ Set.Icc 0 b,
      w (atSite o u v k l-atSite o u v i j) <
        |det (atSite o u v i j) (atSite o u v k l) (atSite o u v h s)-t|) :
    (a+1)*(b+1) ≤ 12*t := by
  have zA : 0 ∈ Set.Icc (0:ℤ) a := ⟨le_rfl,ha⟩
  have zB : 0 ∈ Set.Icc (0:ℤ) b := ⟨le_rfl,hb⟩
  have k := avoid 0 zA 0 zB a ⟨ha,le_rfl⟩ b ⟨hb,le_rfl⟩ 0 zA 0 zB
  have ev : atSite o u v a b-atSite o u v 0 0 = (a*u.1+b*v.1,a*u.2+b*v.2) := by
    ext <;> dsimp [atSite] <;> ring
  have d0 : det (atSite o u v 0 0) (atSite o u v a b) (atSite o u v 0 0) = 0 := by
    simp [det,cross]
  rw [ev,d0,zero_sub,abs_neg,abs_of_pos ht] at k
  have prod := lt_of_lt_of_le (abs_pos.mpr indep) (abs_cross u v)
  by_cases az : a=0
  · subst a
    simp only [zero_mul,zero_add,w_scale _ hb] at k
    have vpos : 1 ≤ w v := by
      by_contra! v0
      have h : w v=0 := by have := w_nonneg v; omega
      rw [h] at prod; omega
    have hb' := mul_le_mul_of_nonneg_left vpos hb
    simp only [mul_one] at hb'
    simp; omega
  by_cases bz : b=0
  · subst b
    simp only [zero_mul,add_zero,w_scale _ ha] at k
    have upos : 1 ≤ w u := by
      by_contra! u0
      have h : w u=0 := by have := w_nonneg u; omega
      rw [h] at prod; simp at prod
    have ha' := mul_le_mul_of_nonneg_left upos ha
    simp only [mul_one] at ha'
    simp; omega
  exact full_array a b t (by omega) (by omega) ht o u v indep avoid

end Arrays352

open Finset Arrays352 in
theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1.H2 := by
  classical
  intro m hm S avoid covered
  obtain ⟨o,u,v,W,H,hw,hh,indep,dense,half⟩ := covered
  let X := indexBox W H
  let site (z : Site) := atSite o u v z.1 z.2
  let P := X.filter fun z => site z ∈ S
  change 3*X.card ≤ 4*P.card at dense
  change S.card ≤ 2*P.card at half
  have inX : P ⊆ X := filter_subset _ _
  have areaX : (X.card:ℤ) = W*H := index_size hw hh
  let a := (W-1)/8
  let b := (H-1)/8
  have a0 : 0 ≤ a := Int.ediv_nonneg (by omega) (by decide)
  have b0 : 0 ≤ b := Int.ediv_nonneg (by omega) (by decide)
  have ra := Int.emod_add_ediv_mul (W-1) 8
  have rb := Int.emod_add_ediv_mul (H-1) 8
  change (W-1)%8+a*8=W-1 at ra
  change (H-1)%8+b*8=H-1 at rb
  have aw : 7*W ≤ 8*(W-a) := by omega
  have bh : 7*H ≤ 8*(H-b) := by omega
  have wsize : W ≤ 8*(a+1) := by omega
  have hsize : H ≤ 8*(b+1) := by omega
  have wa : 0 < W-a := by omega
  have hb : 0 < H-b := by omega
  let T := indexBox (W-a) (H-b)
  have areaT : (T.card:ℤ) = (W-a)*(H-b) := index_size wa hb
  have bigT : 3*(X \ P).card < T.card := by
    have h := mul_le_mul aw bh (by omega) (by omega)
    have whpos := mul_pos hw hh
    have d : 3*(X.card:ℤ) ≤ 4*(P.card:ℤ) := by exact_mod_cast dense
    have pcap : P.card ≤ X.card := card_le_card inX
    have eq := card_sdiff_of_subset inX
    have cap : (3:ℤ)*((X \ P).card:ℤ) < T.card := by
      have diff : ((X \ P).card:ℤ) = (X.card:ℤ)-(P.card:ℤ) := by
        rw [eq,Nat.cast_sub pcap]
      nlinarith only [d,diff,areaX,areaT,h,whpos]
    exact_mod_cast cap
  have fits (k : Site) (hk : k ∈ T) (i j : ℤ) (hi : i ∈ Set.Icc 0 a)
      (hj : j ∈ Set.Icc 0 b) : k+(i,j) ∈ X := by
    obtain ⟨⟨kx,ky⟩,⟨lx,ly⟩⟩ := mem_Icc.mp hk
    obtain ⟨il,iu⟩ := hi
    obtain ⟨jl,ju⟩ := hj
    change 0 ≤ k.1 at kx
    change 0 ≤ k.2 at ky
    change k.1 ≤ W-a-1 at lx
    change k.2 ≤ H-b-1 at ly
    apply mem_Icc.mpr
    exact ⟨⟨by change 0 ≤ k.1+i; omega,by change 0 ≤ k.2+j; omega⟩,
      ⟨by change k.1+i ≤ W-1; omega,by change k.2+j ≤ H-1; omega⟩⟩
  let t := 2*(m:ℤ)^2
  have pos : 0 < t := by dsimp [t]; positivity
  have small : (a+1)*(b+1) ≤ 12*t := by
    apply full_all a b t a0 b0 pos o u v indep
    intro i hi j hj k hk l hl p hp q hq
    obtain ⟨s,_,hx,hy,hz⟩ := translate (i,j) (k,l) (p,q)
      (fun s hs => ⟨fits _ hs _ _ hi hj,fits _ hs _ _ hk hl,fits _ hs _ _ hp hq⟩) bigT
    have gap := avoid _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 _ (mem_filter.mp hz).2
    change w (atSite o u v (s.1+k) (s.2+l) - atSite o u v (s.1+i) (s.2+j)) <
      |det (atSite o u v (s.1+i) (s.2+j)) (atSite o u v (s.1+k) (s.2+l))
          (atSite o u v (s.1+p) (s.2+q)) - t| at gap
    simpa only [index_shift,det,add_sub_add_right_eq_sub] using gap
  have whcap := mul_le_mul wsize hsize (by omega) (by omega)
  have ncap : (S.card:ℤ) ≤ 2*(X.card:ℤ) := by
    exact_mod_cast (half.trans (Nat.mul_le_mul_left _ (card_le_card inX)))
  have last : (S.card:ℤ) ≤ 3072*(m:ℤ)^2 := by
    dsimp [t] at small
    nlinarith only [small,whcap,ncap,areaX]
  exact_mod_cast last
