import OMAReductions.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Count low determinants around each pin and grow a set of high triples. -/
namespace Clique352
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

def d (p q : Site) := max |q.1-p.1| |q.2-p.2|
def det (p q r : Site) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
def value (p q r : Site) := |det p q r|
lemma reverse (p q r : Site) : value p q r = value p r q := by
  have h : det p q r = -det p r q := by unfold det; ring
  simp [value,h]
lemma cycle (p q r : Site) : value p q r = value q r p := by
  have h : det p q r=det q r p := by unfold det; ring
  rw [value,value,h]
lemma swap_first (p q r : Site) : value p q r = value q p r :=
  (cycle _ _ _).trans (reverse _ _ _)
lemma d0 (p q : Site) : 0 ≤ d p q := (abs_nonneg _).trans (le_max_left _ _)

lemma in_strip {p q : Site} {t : ℤ} (ht : 0<t) (short : d p q<t)
    (main : |q.1-p.1|=d p q) (L : Finset Site)
    (inside : ∀ r ∈ L, d p r ≤ d p q ∧ value p q r ≤ t) : (L.card:ℤ) ≤ 9*t := by
  classical
  by_cases empty : L=∅
  · simp [empty]; omega
  obtain ⟨l,hl,r,hr,b,hb,a,ha,x,wx,vy,cnt⟩ := frame L (nonempty_iff_ne_empty.mpr empty)
  let s := d p q
  have s0 : 0 ≤ s := d0 _ _
  have bound (z : Site) (hz : z ∈ L) :
      (-(s) ≤ z.1-p.1 ∧ z.1-p.1 ≤ s) ∧ (-s ≤ z.2-p.2 ∧ z.2-p.2 ≤ s) := by
    have e := max_le_iff.mp (inside z hz).1
    exact ⟨abs_le.mp e.1,abs_le.mp e.2⟩
  have W : r.1-l.1 ≤ 2*s := by linarith [(bound l hl).1.1,(bound r hr).1.2]
  have V : a.2-b.2 ≤ 2*s := by linarith [(bound b hb).2.1,(bound a ha).2.2]
  have eq : det p q a-det p q b=(q.1-p.1)*(a.2-b.2) := by unfold det; rw [x]; ring
  have hi := abs_sub (det p q a) (det p q b)
  rw [eq,abs_mul,main,abs_of_nonneg (sub_nonneg.mpr vy)] at hi
  have U : s*(a.2-b.2) ≤ 2*t := by
    have b1 := (inside a ha).2
    have b2 := (inside b hb).2
    change |det p q a| ≤ t at b1
    change |det p q b| ≤ t at b2
    change s*(a.2-b.2) ≤ _ at hi
    omega
  have area := mul_le_mul_of_nonneg_right W (sub_nonneg.mpr vy)
  change s<t at short
  nlinarith only [area,U,W,V,short,ht,cnt]

lemma flip_d (p q : Site) : d p.swap q.swap = d p q := by simp [d,max_comm]
lemma flip_v (p q r : Site) : value p.swap q.swap r.swap = value p q r := by
  have h : det p.swap q.swap r.swap= -det p q r := by dsimp [det];ring
  simp [value,h]

lemma near_count {p q : Site} {t : ℤ} (ht : 0<t) (short : d p q<t)
    (L : Finset Site) (inside : ∀ r ∈ L, d p r ≤ d p q ∧ value p q r ≤ t) :
    (L.card:ℤ) ≤ 9*t := by
  classical
  by_cases big : |q.2-p.2| ≤ |q.1-p.1|
  · exact in_strip ht short (max_eq_left big).symm L inside
  let F := L.image Prod.swap
  have size : F.card=L.card := card_image_of_injective _ Prod.swap_injective
  rw [← size]
  apply in_strip (p := p.swap) (q := q.swap) ht (by simpa only [flip_d] using short)
  · rw [flip_d]; exact (max_eq_right (le_of_not_ge big)).symm
  · intro r h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    simpa only [flip_d,flip_v] using inside z hz

def bad (t : ℤ) (p x : Site) (X : Finset Site) := X.filter fun y => value p x y ≤ t

lemma pin_sum {t : ℕ} (ht : 0<t) {p : Site} (X : Finset Site)
    (diam : ∀ x ∈ X, d p x < (t:ℤ)) :
    ∑ x ∈ X, (bad t p x X).card ≤ X.card*(18*t) := by
  classical
  let f (x y : Site) : ℕ := if d p y ≤ d p x ∧ value p x y ≤ (t:ℤ) then 1 else 0
  have one (x : Site) (hx : x ∈ X) : ∑ y ∈ X, f x y ≤ 9*t := by
    let L := X.filter fun y => d p y ≤ d p x ∧ value p x y ≤ (t:ℤ)
    have cap := near_count (by exact_mod_cast ht) (diam x hx) L (fun y hy => (mem_filter.mp hy).2)
    have natcap : L.card ≤ 9*t := by exact_mod_cast cap
    simpa only [L,card_filter,f] using natcap
  have pairs (x y : Site) : (if value p x y ≤ (t:ℤ) then 1 else 0) ≤ f x y+f y x := by
    by_cases yes : value p x y ≤ (t:ℤ)
    · have yes' : value p y x ≤ (t:ℤ) := by rwa [reverse p y x]
      rcases le_total (d p y) (d p x) with le|ge
      · simp [f,yes,le]
      · simp [f,yes,yes',ge]
    · simp [yes]
  have bound : ∑ x ∈ X, ∑ y ∈ X, f x y ≤ X.card*(9*t) := by
    calc
      _ ≤ ∑ _ ∈ X, 9*t := sum_le_sum one
      _ = _ := by simp
  calc
    _ ≤ ∑ x ∈ X, ∑ y ∈ X, (f x y+f y x) := by
      apply sum_le_sum
      intro x hx
      rw [bad,card_filter]
      exact sum_le_sum fun y _ => pairs x y
    _ = (∑ x ∈ X, ∑ y ∈ X, f x y)+(∑ x ∈ X, ∑ y ∈ X, f y x) := by simp only [sum_add_distrib]
    _ = 2*(∑ x ∈ X, ∑ y ∈ X, f x y) := by
      rw [show (∑ x ∈ X, ∑ y ∈ X, f y x)=(∑ x ∈ X, ∑ y ∈ X, f x y) from sum_comm]
      omega
    _ ≤ _ := by nlinarith only [bound]

def Good (t : ℤ) (A : Finset Site) := ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A,
  p ≠ q → p ≠ r → q ≠ r → t < value p q r
def Ext (t : ℤ) (A : Finset Site) (r : Site) :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → t < value p q r

lemma good_insert {t : ℤ} {A : Finset Site} {x : Site} (h : Good t A) (ext : Ext t A x) :
    Good t (insert x A) := by
  intro p hp q hq r hr pq pr qr
  by_cases px : p=x
  · subst p
    rw [cycle]; exact ext _ (mem_of_mem_insert_of_ne hq pq.symm) _
      (mem_of_mem_insert_of_ne hr pr.symm) qr
  have pA := mem_of_mem_insert_of_ne hp px
  by_cases qx : q=x
  · subst q
    rw [reverse]; exact ext _ pA _ (mem_of_mem_insert_of_ne hr qr.symm) pr
  have qA := mem_of_mem_insert_of_ne hq qx
  by_cases rx : r=x
  · subst r; exact ext _ pA _ qA pq
  · exact h _ pA _ qA _ (mem_of_mem_insert_of_ne hr rx) pq pr qr

lemma ext_insert {t : ℤ} {A : Finset Site} {x y : Site} (h : Ext t A y)
    (pairs : ∀ a ∈ A, t < value a x y) : Ext t (insert x A) y := by
  intro p hp q hq pq
  by_cases px : p=x
  · subst p; rw [swap_first]; exact pairs _ (mem_of_mem_insert_of_ne hq pq.symm)
  have pA := mem_of_mem_insert_of_ne hp px
  by_cases qx : q=x
  · subst q; exact pairs _ pA
  · exact h _ pA _ (mem_of_mem_insert_of_ne hq qx) pq

lemma grow {S : Finset Site} {t K : ℕ} (ht : 0<t)
    (diam : ∀ p∈S, ∀ q∈S, d p q < (t:ℤ))
    (n : ℕ) (A X : Finset Site) (As : A⊆S) (Xs : X⊆S)
    (dis : ∀ x∈X, x∉A) (good : Good t A) (can : ∀ x∈X, Ext t A x)
    (limit : A.card+n ≤ K) (space : n*(1+K*(18*t)) ≤ X.card) :
    ∃ U, A⊆U ∧ U⊆A∪X ∧ A.card+n ≤ U.card ∧ Good t U := by
  classical
  induction n generalizing A X with
  | zero => exact ⟨A,Subset.rfl,subset_union_left,by simp,good⟩
  | succ n ih =>
    let load (x : Site) := ∑ a ∈ A, (bad t a x X).card
    have total : ∑ x ∈ X,load x ≤ X.card*(A.card*(18*t)) := by
      calc
        _ = ∑ a ∈ A, ∑ x ∈ X, (bad t a x X).card := sum_comm
        _ ≤ ∑ _ ∈ A, X.card*(18*t) := sum_le_sum fun a ha => pin_sum ht X (fun x hx => diam a (As ha) x (Xs hx))
        _ = _ := by simp;ring
    have ne : X.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) space)
    obtain ⟨x,hx,least⟩ := X.exists_min_image load ne
    have low : load x ≤ A.card*(18*t) := by
      have h : X.card*load x ≤ ∑ y ∈ X,load y := by
        simpa using (sum_le_sum least : ∑ _ ∈ X, load x ≤ _)
      exact Nat.le_of_mul_le_mul_left (h.trans total) (card_pos.mpr ne)
    let B := A.biUnion fun a => bad t a x X
    let Y := (X.erase x) \ B
    have bcap : B.card ≤ load x := card_biUnion_le
    have yx (y : Site) (hy : y∈Y) : y∈X := mem_of_mem_erase (mem_sdiff.mp hy).1
    have ynew (y : Site) (hy : y∈Y) : y∉insert x A := by
      exact fun e => (mem_insert.mp e).elim (ne_of_mem_erase (mem_sdiff.mp hy).1) (dis y (yx y hy))
    have cy (y : Site) (hy : y∈Y) : Ext t (insert x A) y := by
      apply ext_insert (can _ (yx y hy))
      intro a ha
      by_contra! small
      exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨yx _ hy,small⟩⟩)
    have keep : X.card ≤ Y.card+1+B.card := by
      have h := card_le_card_sdiff_add_card (s := X.erase x) (t := B)
      change (X.erase x).card ≤ Y.card+B.card at h
      have hh := card_erase_add_one hx
      omega
    have haK : A.card ≤ K := by omega
    have cost := Nat.mul_le_mul_right (18*t) haK
    have enough : n*(1+K*(18*t)) ≤ Y.card := by
      rw [Nat.succ_mul] at space
      omega
    have num := card_insert_of_notMem (dis x hx)
    obtain ⟨U,au,uu,quantity,result⟩ := ih (insert x A) Y (insert_subset (Xs hx) As)
      (fun _ hy => Xs (yx _ hy)) ynew (good_insert good (can x hx)) cy (by rw [num];omega) enough
    refine ⟨U,(subset_insert _ _).trans au,?_,by omega,result⟩
    intro y hy
    rcases mem_union.mp (uu hy) with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact mem_union_right _ hx
      · exact mem_union_left _ h
    · exact mem_union_right _ (yx _ h)

end Clique352

open Clique352 Finset in
theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro m hm S gap K large E sub half a ha
  let t := 2*m^2
  have ht : 0<t := by dsimp [t];positivity
  have diam (p : Site) (hp : p∈S) (q : Site) (hq : q∈S) : d p q < (t:ℤ) := by
    have h := gap p hp q hq p hp
    simpa [d,t,abs_mul,sq_nonneg] using h
  let X := E.erase a
  let A := ({a} : Finset Site)
  let L := K+1
  have budget : K*(1+L*(18*t)) ≤ X.card := by
    have m1 : 1 ≤ m^2 := Nat.succ_le_of_lt (pow_pos hm _)
    have kcap : 2*(K*(1+(K+1)*(18*(2*m^2)))+1) ≤ 1024*(K+1)^2*m^2 := by
      nlinarith only [Nat.mul_le_mul_left K m1,m1,Nat.zero_le (K^2*m^2),Nat.zero_le (K*m^2)]
    have e := card_erase_of_mem (s := E) (a := a)
    by_cases inE : a∈E
    · dsimp [X,L,t];rw [e inE];omega
    · dsimp [X,L,t];rw [erase_eq_of_notMem inE];omega
  obtain ⟨U,mem,reach,sz,good⟩ := grow ht diam K A X (singleton_subset_iff.mpr ha)
    (fun _ h => sub (mem_of_mem_erase h)) (fun _ hx h => (ne_of_mem_erase hx) (mem_singleton.mp h))
    (by simp [Good,A]) (by simp [Clique352.Ext,A]) (by simp [L,A,Nat.add_comm]) budget
  refine ⟨U,?_,mem (mem_singleton_self _),(show K ≤ A.card+K by omega).trans sz,good⟩
  intro p hp
  rcases mem_union.mp (reach hp) with h|h
  · exact mem_insert.mpr (Or.inl (mem_singleton.mp h))
  · exact mem_insert_of_mem (mem_of_mem_erase h)
