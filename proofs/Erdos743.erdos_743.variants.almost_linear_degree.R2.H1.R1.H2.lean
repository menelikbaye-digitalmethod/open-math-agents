import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1
import Mathlib

/-!
Guest-colored leaf matching in the reduction of Erdős 743.
For the tree-packing context see Allen, Böttcher, Clemens and Taraz,
arXiv 1906.11558, Lemma 20 and Claims 22–24.

A cyclic switch of four positions bounds how often any edge occurs among the
perfect matchings at a host. A second-moment estimate supplies the cut bounds
for this switch. Pairs of slots belonging to one guest enter as exceptions.

The hosts are processed in order. At each host an exponential potential selects a
matching while controlling all future row and column deletions. Its logarithmic
loss is absorbed by the assumed cap on the number of slots of a single guest.
-/

-- Credit: @peters

namespace LeafSwitch
open Finset
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

def turn (x i j : X) : Equiv.Perm X :=
  (Equiv.swap x j).trans (Equiv.swap i j)

noncomputable def pool (A : X → Y → Prop) : Finset (X ≃ Y) :=
  univ.filter fun f => ∀ u, A u (f u)

noncomputable def hit (A : X → Y → Prop) (x : X) (y : Y) : Finset (X ≃ Y) :=
  (pool A).filter fun f => f x = y

noncomputable def miss (A : X → Y → Prop) (x : X) (y : Y) : Finset (X ≃ Y) :=
  (pool A).filter fun f => f x ≠ y

end LeafSwitch


namespace LeafQuad
open Finset
open scoped Classical
variable {X Y : Type*} [DecidableEq X]

def cycle (x i j k : X) : Equiv.Perm X :=
  (Equiv.swap x k).trans (LeafSwitch.turn i j k)

def exchange (f : X ≃ Y) (x i j k : X) : X ≃ Y := (cycle x i j k).trans f

lemma first (f : X ≃ Y) {x i j k : X} (hij : i ≠ j) (hik : i ≠ k) :
    exchange f x i j k x = f i := by
  simp [exchange, cycle, LeafSwitch.turn, Equiv.swap_apply_of_ne_of_ne hij hik]

lemma second (f : X ≃ Y) {x i j k : X} (hxi : x ≠ i) (hik : i ≠ k) :
    exchange f x i j k i = f j := by
  simp [exchange, cycle, LeafSwitch.turn, Equiv.swap_apply_of_ne_of_ne hxi.symm hik]

lemma third (f : X ≃ Y) {x i j k : X} (hxj : x ≠ j) (hij : i ≠ j) (hjk : j ≠ k) :
    exchange f x i j k j = f k := by
  simp [exchange, cycle, LeafSwitch.turn, Equiv.swap_apply_of_ne_of_ne hxj.symm hjk,
    Equiv.swap_apply_of_ne_of_ne hij.symm hjk]

lemma fourth (f : X ≃ Y) {x i j k : X} (hxi : x ≠ i) (hxj : x ≠ j) (hxk : x ≠ k) :
    exchange f x i j k k = f x := by
  simp [exchange, cycle, LeafSwitch.turn, Equiv.swap_apply_of_ne_of_ne hxi hxk,
    Equiv.swap_apply_of_ne_of_ne hxj hxk]

lemma other (f : X ≃ Y) {x i j k v : X} (hx : v ≠ x) (hi : v ≠ i)
    (hj : v ≠ j) (hk : v ≠ k) : exchange f x i j k v = f v := by
  simp [exchange, cycle, LeafSwitch.turn, Equiv.swap_apply_of_ne_of_ne hx hk,
    Equiv.swap_apply_of_ne_of_ne hi hk, Equiv.swap_apply_of_ne_of_ne hj hk]

variable [Fintype X] [Fintype Y]

noncomputable def ways (A : X → Y → Prop) (f : X ≃ Y) (x : X) : Finset (X × X × X) :=
  univ.filter fun ⟨i,j,k⟩ => x ≠ i ∧ x ≠ j ∧ x ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    A x (f i) ∧ A i (f j) ∧ A j (f k) ∧ A k (f x)

noncomputable def back (A : X → Y → Prop) (g : X ≃ Y) (x : X) (y : Y) : Finset (X × X) :=
  univ.filter fun ⟨i,j⟩ => A i (g x) ∧ A j (g i) ∧ A (g.symm y) (g j)

lemma valid (A : X → Y → Prop) {f : X ≃ Y} {x i j k : X} {y : Y}
    (hf : f ∈ LeafSwitch.hit A x y) (h : (i,j,k) ∈ ways A f x) :
    let g := exchange f x i j k
    g ∈ LeafSwitch.miss A x y ∧ g k = y ∧ (i,j) ∈ back A g x y := by
  obtain ⟨hp,hxy⟩ := mem_filter.mp hf
  have old : ∀ u, A u (f u) := (mem_filter.mp hp).2
  obtain ⟨hxi,hxj,hxk,hij,hik,hjk,ai,aj,ak,ax⟩ := (mem_filter.mp h).2
  have ex := @first _ _ _ f x i j k hij hik
  have ei := @second _ _ _ f x i j k hxi hik
  have ej := @third _ _ _ f x i j k hxj hij hjk
  have ek := @fourth _ _ _ f x i j k hxi hxj hxk
  have ey := ek.trans hxy
  have inv : (exchange f x i j k).symm y = k := (Equiv.symm_apply_eq _).mpr ey.symm
  dsimp only
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩, ey,?_⟩
  · intro u
    by_cases a : u = x
    · simpa [a,ex] using ai
    by_cases b : u = i
    · simpa [b,ei] using aj
    by_cases c : u = j
    · simpa [c,ej] using ak
    by_cases d : u = k
    · simpa [d,ek] using ax
    simpa [other f a b c d] using old u
  · rw [ex, ← hxy]
    exact fun he => hxi (f.injective he).symm
  · apply mem_filter.mpr
    exact ⟨mem_univ _,by simpa [ex,ei,ej,inv] using And.intro (old i) ⟨old j,old k⟩⟩

theorem count (A : X → Y → Prop) (x : X) (y : Y) (lo hi : ℕ)
    (lower : ∀ f ∈ LeafSwitch.hit A x y, lo ≤ (ways A f x).card)
    (upper : ∀ g ∈ LeafSwitch.miss A x y, (back A g x y).card ≤ hi) :
    (lo + hi) * (LeafSwitch.hit A x y).card ≤ hi * (LeafSwitch.pool A).card := by
  classical
  let source := (LeafSwitch.hit A x y).sigma fun f => ways A f x
  let target := (LeafSwitch.miss A x y).sigma fun g => back A g x y
  let tag (a : (f : X ≃ Y) × (X × X × X)) : (g : X ≃ Y) × (X × X) :=
    ⟨exchange a.1 x a.2.1 a.2.2.1 a.2.2.2,a.2.1,a.2.2.1⟩
  have into : Set.MapsTo tag source target := by
    rintro ⟨f,i,j,k⟩ hs
    obtain ⟨hf,hm⟩ := mem_sigma.mp hs
    obtain ⟨ht,_,hb⟩ := valid A hf hm
    exact mem_sigma.mpr ⟨ht,hb⟩
  have one : (source : Set ((f : X ≃ Y) × (X × X × X))).InjOn tag := by
    rintro ⟨f,i,j,k⟩ hs ⟨g,u,v,z⟩ ht eq
    obtain ⟨hf,hm⟩ := mem_sigma.mp hs
    obtain ⟨hg,hn⟩ := mem_sigma.mp ht
    have hui : i = u := congrArg (fun e => (Sigma.snd e : X × X).1) eq
    have hvj : j = v := congrArg (fun e => (Sigma.snd e : X × X).2) eq
    subst u; subst v
    have he : exchange f x i j k = exchange g x i j z := congrArg Sigma.fst eq
    have hk : exchange f x i j k k = y := (valid A hf hm).2.1
    have hz : exchange f x i j k z = y := he ▸ (valid A hg hn).2.1
    have hkz : k = z := (exchange f x i j k).injective (hk.trans hz.symm)
    subst z
    have hfg : f = g := by
      ext a
      obtain ⟨t,rfl⟩ := (cycle x i j k).surjective a
      exact congrArg (fun e : X ≃ Y => e t) he
    subst g
    rfl
  have bound : lo * (LeafSwitch.hit A x y).card ≤ hi * (LeafSwitch.miss A x y).card := calc
    _ = ∑ _f ∈ LeafSwitch.hit A x y, lo := by simp [mul_comm]
    _ ≤ ∑ f ∈ LeafSwitch.hit A x y, (ways A f x).card := sum_le_sum lower
    _ = source.card := by simp [source]
    _ ≤ target.card := card_le_card_of_injOn tag into one
    _ = ∑ g ∈ LeafSwitch.miss A x y, (back A g x y).card := by simp [target]
    _ ≤ ∑ _g ∈ LeafSwitch.miss A x y, hi := sum_le_sum upper
    _ = hi * (LeafSwitch.miss A x y).card := by simp [mul_comm]
  have part : (LeafSwitch.hit A x y).card + (LeafSwitch.miss A x y).card =
      (LeafSwitch.pool A).card := card_filter_add_card_filter_not _
  rw [← part, add_mul, mul_add]
  omega

end LeafQuad

namespace LeafCuts
open Finset
open scoped Classical
variable {X Y : Type*}

noncomputable def edges (B : X → Y → Prop) (U : Finset X) (W : Finset Y) : Finset (X × Y) :=
  (U ×ˢ W).filter fun p => B p.1 p.2

lemma row_sum (B : X → Y → Prop) (U : Finset X) (W : Finset Y) :
    (edges B U W).card = ∑ i ∈ U, (W.filter fun j => B i j).card := by
  simp only [edges,Finset.card_filter,Finset.sum_product]

lemma col_sum (B : X → Y → Prop) (U : Finset X) (W : Finset Y) :
    (edges B U W).card = ∑ j ∈ W, (U.filter fun i => B i j).card := by
  rw [row_sum]
  simp only [Finset.card_filter]
  rw [sum_comm]

lemma few {V : Type*} [Fintype V] (num : V → ℕ) {r s : ℕ} (hr : 0 < r)
    (density : ∀ W : Finset V, r ≤ W.card → W.card*s ≤ ∑ v ∈ W, num v) :
    (univ.filter fun v => num v < s).card < r := by
  let W := univ.filter fun v => num v < s
  by_contra! h
  change r ≤ W.card at h
  have hi := density W h
  have someW : W.Nonempty := card_pos.mp (hr.trans_le h)
  have step : ∑ v ∈ W, num v < ∑ _v ∈ W, s :=
    sum_lt_sum_of_nonempty someW fun v hv => (mem_filter.mp hv).2
  simp only [sum_const, smul_eq_mul] at step
  omega

variable [Fintype X] [Fintype Y] [DecidableEq X]

lemma back_count (A : X → Y → Prop) (g : X ≃ Y) (x : X) (y : Y) :
    let B (i j : X) := A i (g j)
    (LeafQuad.back A g x y).card = (edges B
      (univ.filter fun j => B (g.symm y) j)
      (univ.filter fun i => B i x)).card := by
  dsimp only
  apply Finset.card_bijective Prod.swap (Equiv.prodComm X X).bijective
  rintro ⟨i,j⟩
  simp [LeafQuad.back,edges,and_comm,and_left_comm]

theorem forward_count (A : X → Y → Prop) (f : X ≃ Y) (x : X) (I K : Finset X)
    (hI : ∀ i ∈ I, x ≠ i ∧ A x (f i)) (hK : ∀ k ∈ K, x ≠ k ∧ A k (f x))
    (r s : ℕ) (hr : 0 < r)
    (firstCut : ∀ W : Finset X, r ≤ W.card →
       W.card * s ≤ (edges (fun i j => A i (f j)) I W).card)
    (lastCut : ∀ W : Finset X, r ≤ W.card →
       W.card * s ≤ (edges (fun i j => A i (f j)) W K).card) :
    (Fintype.card X - (2*r+1)) * (s-1) * (s-2) ≤ (LeafQuad.ways A f x).card := by
  classical
  let left (j : X) := I.filter fun i => A i (f j)
  let right (j : X) := K.filter fun k => A j (f k)
  let badL := univ.filter fun j => (left j).card < s
  let badR := univ.filter fun j => (right j).card < s
  have smallL : badL.card < r := few (fun j => (left j).card) hr fun W hW => by
    simpa [col_sum,left] using firstCut W hW
  have smallR : badR.card < r := few (fun j => (right j).card) hr fun W hW => by
    simpa [row_sum,right] using lastCut W hW
  let excluded := insert x (badL ∪ badR)
  let good := univ \ excluded
  have discarded : excluded.card ≤ 2*r+1 := by
    have h1 := card_insert_le x (badL ∪ badR)
    have h2 := card_union_le badL badR
    dsimp [excluded]
    omega
  have goodSize : Fintype.card X - (2*r+1) ≤ good.card := by
    have h := le_card_sdiff excluded (univ : Finset X)
    rw [card_univ] at h
    exact (Nat.sub_le_sub_left discarded _).trans h
  have ok {j} (hj : j ∈ good) : x ≠ j ∧ s ≤ (left j).card ∧ s ≤ (right j).card := by
    have hx := (mem_sdiff.mp hj).2
    simp [excluded,badL,badR] at hx
    exact ⟨fun eq => hx.1 eq.symm,hx.2.1,hx.2.2⟩
  let triples := good.sigma fun j => ((left j).erase j).sigma fun i =>
    ((right j).erase j).erase i
  let reorder (z : (j : X) × (i : X) × X) := (z.2.1,z.1,z.2.2)
  have into : Set.MapsTo reorder triples (LeafQuad.ways A f x) := by
    rintro ⟨j,i,k⟩ h
    obtain ⟨hj,hh⟩ := mem_sigma.mp h
    obtain ⟨hi,hk⟩ := mem_sigma.mp hh
    obtain ⟨hij,hi⟩ := mem_erase.mp hi
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    obtain ⟨hkj,hk⟩ := mem_erase.mp hk
    obtain ⟨hiI,hiA⟩ := mem_filter.mp hi
    obtain ⟨hkK,hkA⟩ := mem_filter.mp hk
    obtain ⟨hxi,ax⟩ := hI i hiI
    obtain ⟨hxk,ak⟩ := hK k hkK
    exact mem_filter.mpr ⟨mem_univ _,hxi,(ok hj).1,hxk,hij,hki.symm,hkj.symm,ax,hiA,hkA,ak⟩
  have one : Function.Injective reorder := by
    rintro ⟨a,b,c⟩ ⟨d,e,z⟩ h
    change (b,a,c) = (e,d,z) at h
    simp_all
  have each (j) (hj : j ∈ good) :
      (s-1)*(s-2) ≤ (((left j).erase j).sigma fun i => ((right j).erase j).erase i).card := by
    have hj1 := (ok hj).2.1
    have hj2 := (ok hj).2.2
    have hleft := (pred_card_le_card_erase (s := left j) (a := j))
    calc
      _ ≤ ((left j).erase j).card * (s-2) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _i ∈ (left j).erase j, (s-2) := by simp
      _ ≤ ∑ i ∈ (left j).erase j, (((right j).erase j).erase i).card := by
        apply sum_le_sum
        intro i _
        have h1 := (pred_card_le_card_erase (s := right j) (a := j))
        have h2 := (pred_card_le_card_erase (s := (right j).erase j) (a := i))
        omega
      _ = _ := by simp
  calc
    _ = (Fintype.card X - (2*r+1)) * ((s-1)*(s-2)) := by ac_rfl
    _ ≤ good.card * ((s-1)*(s-2)) := Nat.mul_le_mul_right _ goodSize
    _ = ∑ _j ∈ good, (s-1)*(s-2) := by simp
    _ ≤ ∑ j ∈ good, (((left j).erase j).sigma fun i => ((right j).erase j).erase i).card :=
      sum_le_sum each
    _ = triples.card := by simp [triples]
    _ ≤ _ := card_le_card_of_injOn reorder into one.injOn

end LeafCuts

namespace LeafRegular
open Finset
open scoped Classical
variable {X Y : Type*}

lemma map_edges (A : X → Y → Prop) (f : X ≃ Y) (U W : Finset X) :
    (LeafCuts.edges (fun u v => A u (f v)) U W).card =
    (LeafCuts.edges A U (W.map f.toEmbedding)).card := by
  let e := Equiv.prodCongr (Equiv.refl X) f
  apply Finset.card_bijective e e.bijective
  rintro ⟨u,v⟩
  simp [LeafCuts.edges,e]

variable [Fintype X] [Fintype Y]

noncomputable def row (A : X → Y → Prop) (x : X) := univ.filter fun y => A x y
noncomputable def col (A : X → Y → Prop) (y : Y) := univ.filter fun x => A x y

lemma row_relabel (A : X → Y → Prop) (f : X ≃ Y) (x : X) :
    (row (fun u v => A u (f v)) x).card = (row A x).card := by
  apply Finset.card_bijective f f.bijective
  simp [row]

end LeafRegular

namespace LeafHall
open Finset
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

theorem nonempty (A : X → Y → Prop) (r : ℕ) (bal : Fintype.card X = Fintype.card Y)
    (rd : ∀ x, r ≤ (LeafRegular.row A x).card)
    (cd : ∀ y, r ≤ (LeafRegular.col A y).card)
    (cut : ∀ U : Finset X, ∀ W : Finset Y, r ≤ U.card → r ≤ W.card →
      0 < (LeafCuts.edges A U W).card) : (LeafSwitch.pool A).Nonempty := by
  classical
  have hall (U : Finset X) : U.card ≤ (U.biUnion (LeafRegular.row A)).card := by
    by_contra! short
    let N := U.biUnion (LeafRegular.row A)
    let W := (univ : Finset Y) \ N
    let outside := (univ : Finset X) \ U
    change N.card < U.card at short
    have splitU : outside.card + U.card = Fintype.card X := by
      simpa [outside] using card_sdiff_add_card_eq_card (s := U) (t := univ) (subset_univ U)
    have splitW : W.card + N.card = Fintype.card Y := by
      simpa [W] using card_sdiff_add_card_eq_card (s := N) (t := univ) (subset_univ N)
    have bigger : outside.card < W.card := by omega
    obtain ⟨u,hu⟩ := card_pos.mp ((Nat.zero_le _).trans_lt short)
    have hrow : LeafRegular.row A u ⊆ N := fun y hy => mem_biUnion.mpr ⟨u,hu,hy⟩
    have hU := ((rd u).trans (card_le_card hrow)).trans short.le
    obtain ⟨y,hy⟩ := card_pos.mp ((Nat.zero_le _).trans_lt bigger)
    have noEdge {v z} (hv : v ∈ U) (hz : z ∈ W) : ¬ A v z := by
      intro haz
      exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,haz⟩⟩)
    have hcol : LeafRegular.col A y ⊆ outside := by
      intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => noEdge h hy (mem_filter.mp hv).2⟩
    have hW := ((cd y).trans (card_le_card hcol)).trans bigger.le
    obtain ⟨⟨v,z⟩,he⟩ := card_pos.mp (cut U W hU hW)
    obtain ⟨hp,hadj⟩ := mem_filter.mp he
    exact noEdge (mem_product.mp hp).1 (mem_product.mp hp).2 hadj
  obtain ⟨f,hinj,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' (LeafRegular.row A)).mp hall
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,bal⟩)
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,fun x => (mem_filter.mp (hm x)).2⟩⟩

theorem numeric {α m s r h : ℝ} (ha : 0 ≤ α) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (rsmall : 2*r+1 ≤ m/20) (slarge : 9/10*α^2*m ≤ s-2)
    (hsmall : h ≤ 11/10*α^3*m^2) :
    α*m*h ≤ 2*((m-(2*r+1))*(s-1)*(s-2)+h) := by
  have hs0 : 0 ≤ 9/10*α^2*m := by positivity
  have hr0 : 19/20*m ≤ m-(2*r+1) := by linarith
  have h1 : 9/10*α^2*m ≤ s-1 := by linarith
  have hrem : 0 ≤ m-(2*r+1) := (by positivity : 0 ≤ 19/20*m).trans hr0
  have hs1 : 0 ≤ s-1 := hs0.trans h1
  have hprod := mul_nonneg hrem hs1
  have product : (19/20*m)*(9/10*α^2*m)*(9/10*α^2*m) ≤ (m-(2*r+1))*(s-1)*(s-2) := by
    gcongr
  have lhs := mul_le_mul_of_nonneg_left hsmall (mul_nonneg ha hm)
  have positive : 0 ≤ α^4*m^3 := by positivity
  nlinarith only [product,lhs,hh,positive]

theorem twice_bound {α m L H used total : ℝ} (used0 : 0 ≤ used) (Hpos : 0 < H)
    (switch : (L+H)*used ≤ H*total) (ratio : α*m*H ≤ 2*(L+H)) :
    α*m*used ≤ 2*total := by
  apply le_of_mul_le_mul_left _ Hpos
  calc
    H*(α*m*used) = (α*m*H)*used := by ring
    _ ≤ (2*(L+H))*used := mul_le_mul_of_nonneg_right ratio used0
    _ = 2*((L+H)*used) := by ring
    _ ≤ 2*(H*total) := by gcongr
    _ = H*(2*total) := by ring

end LeafHall

namespace LeafUniform
open Finset
open scoped Classical

lemma after_erase {V : Type*} [DecidableEq V] (P : Finset V) (v : V) {z : ℝ}
    (hz : 100 ≤ z) (h : 99/100*z ≤ (P.card : ℝ)) :
    98/100*z ≤ ((P.erase v).card : ℝ) := by
  have h0 := pred_card_le_card_erase (s := P) (a := v)
  have h1 : P.card ≤ (P.erase v).card+1 := by omega
  have h2 : (P.card : ℝ) ≤ ((P.erase v).card : ℝ)+1 := by exact_mod_cast h1
  linarith

lemma first_mass {α m z s : ℝ} (ha : 0 ≤ α) (hm : 0 ≤ m)
    (hz : 98/100*α*m ≤ z) (hs : s ≤ 95/100*α^2*m) : s ≤ 99/100*α*z := by
  have moved := mul_le_mul_of_nonneg_left hz ha
  have nonneg := mul_nonneg (sq_nonneg α) hm
  nlinarith only [moved,nonneg,hs]

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

theorem one_edge (A : X → Y → Prop) (α : ℝ) (r : ℕ) (ha : 0 < α) (ha1 : α ≤ 1)
    (hr : 0 < r) (bal : Fintype.card X = Fintype.card Y)
    (size : 100 ≤ α^2*(Fintype.card X : ℝ))
    (scale : (r : ℝ) ≤ α*(Fintype.card X : ℝ)/100)
    (rd : ∀ i, 99/100*α*(Fintype.card X : ℝ) ≤ (LeafRegular.row A i).card ∧
      ((LeafRegular.row A i).card : ℝ) ≤ 101/100*α*(Fintype.card X : ℝ))
    (cd : ∀ j, 99/100*α*(Fintype.card X : ℝ) ≤ (LeafRegular.col A j).card ∧
      ((LeafRegular.col A j).card : ℝ) ≤ 101/100*α*(Fintype.card X : ℝ))
    (reg : ∀ U : Finset X, ∀ W : Finset Y, r ≤ U.card → r ≤ W.card →
      99/100*α*(U.card : ℝ)*(W.card : ℝ) ≤ (LeafCuts.edges A U W).card ∧
      ((LeafCuts.edges A U W).card : ℝ) ≤ 101/100*α*(U.card : ℝ)*(W.card : ℝ)) :
    (LeafSwitch.pool A).Nonempty ∧ ∀ x y, α*(Fintype.card X : ℝ)*(LeafSwitch.hit A x y).card ≤
      2*(LeafSwitch.pool A).card := by
  classical
  let m : ℝ := Fintype.card X
  have m0 : 0 ≤ m := by dsimp [m]; positivity
  have am0 := mul_nonneg ha.le m0
  have amMax : α*m ≤ m := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha1) m0]
  have aMax : α^2*m ≤ α*m := by nlinarith only [mul_nonneg am0 (sub_nonneg.mpr ha1)]
  change 100 ≤ α^2*m at size
  change (r : ℝ) ≤ α*m/100 at scale
  have amLarge := size.trans aMax
  have mLarge := amLarge.trans amMax
  have rsmall : 2*(r : ℝ)+1 ≤ m/20 := by linarith
  have rD : (r : ℝ) ≤ 98/100*α*m := by linarith
  have allrow (i : X) : r ≤ (LeafRegular.row A i).card := by
    have h := (rd i).1
    change 99/100*α*m ≤ _ at h
    exact_mod_cast (show (r : ℝ) ≤ (LeafRegular.row A i).card by linarith)
  have allcol (j : Y) : r ≤ (LeafRegular.col A j).card := by
    have h := (cd j).1
    change 99/100*α*m ≤ _ at h
    exact_mod_cast (show (r : ℝ) ≤ (LeafRegular.col A j).card by linarith)
  constructor
  · apply LeafHall.nonempty A r bal allrow allcol
    intro U W hU hW
    have hx : (0:ℝ) < U.card := by exact_mod_cast hr.trans_le hU
    have hy : (0:ℝ) < W.card := by exact_mod_cast hr.trans_le hW
    have pos : (0:ℝ) < 99/100*α*(U.card : ℝ)*(W.card : ℝ) := by positivity
    exact_mod_cast (pos.trans_le (reg U W hU hW).1)
  intro x y
  let s := ⌊95/100*α^2*m⌋₊
  let H := ⌊11/10*α^3*m^2⌋₊
  let L := (Fintype.card X-(2*r+1))*(s-1)*(s-2)
  have sf : (s : ℝ) ≤ 95/100*α^2*m := Nat.floor_le (by positivity)
  have sr : 9/10*α^2*m ≤ (s : ℝ)-2 := by
    have z : 95/100*α^2*m < (s : ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have Hf : (H : ℝ) ≤ 11/10*α^3*m^2 := Nat.floor_le (by positivity)
  have Hp : 0 < H := by
    have prod : (100:ℝ)*100 ≤ (α^2*m)*(α*m) := mul_le_mul size amLarge (by norm_num) (by positivity)
    have nn : 0 ≤ α^3*m^2 := by positivity
    apply (Nat.one_le_floor_iff _).2
    nlinarith only [prod,nn]
  have hcount : (L+H)*(LeafSwitch.hit A x y).card ≤ H*(LeafSwitch.pool A).card := by
    apply LeafQuad.count
    · intro f _
      let B (u v : X) := A u (f v)
      let I := (LeafRegular.row B x).erase x
      let K := (LeafRegular.col B x).erase x
      have hI : 98/100*α*m ≤ (I.card : ℝ) := by
        rw [mul_assoc]
        apply after_erase (LeafRegular.row B x) x amLarge
        change 99/100*(α*m) ≤ ((LeafRegular.row (fun u v => A u (f v)) x).card : ℝ)
        rw [LeafRegular.row_relabel]
        simpa [m,mul_assoc] using (rd x).1
      have hK : 98/100*α*m ≤ (K.card : ℝ) := by
        rw [mul_assoc]
        apply after_erase (LeafRegular.col B x) x amLarge
        change 99/100*(α*m) ≤ ((LeafRegular.col A (f x)).card : ℝ)
        simpa [m,mul_assoc] using (cd (f x)).1
      have ri : r ≤ I.card := by exact_mod_cast rD.trans hI
      have rk : r ≤ K.card := by exact_mod_cast rD.trans hK
      refine LeafCuts.forward_count A f x I K ?_ ?_ r s hr ?_ ?_
      · intro i hi
        obtain ⟨ne,h⟩ := mem_erase.mp hi
        exact ⟨Ne.symm ne,(mem_filter.mp h).2⟩
      · intro k hk
        obtain ⟨ne,h⟩ := mem_erase.mp hk
        exact ⟨Ne.symm ne,(mem_filter.mp h).2⟩
      · intro W hW
        have e := (reg I (W.map f.toEmbedding) ri (by simpa using hW)).1
        rw [card_map, ← LeafRegular.map_edges] at e
        have a := mul_le_mul_of_nonneg_right (first_mass ha.le m0 hI sf) (Nat.cast_nonneg W.card)
        exact_mod_cast (show (W.card : ℝ)*(s : ℝ) ≤ (LeafCuts.edges B I W).card by
          change _ ≤ ((LeafCuts.edges B I W).card : ℝ) at e
          linarith only [a,e])
      · intro W hW
        have e := (reg W (K.map f.toEmbedding) hW (by simpa using rk)).1
        rw [card_map, ← LeafRegular.map_edges] at e
        have a := mul_le_mul_of_nonneg_right (first_mass ha.le m0 hK sf) (Nat.cast_nonneg W.card)
        exact_mod_cast (show (W.card : ℝ)*(s : ℝ) ≤ (LeafCuts.edges B W K).card by
          change _ ≤ ((LeafCuts.edges B W K).card : ℝ) at e
          linarith only [a,e])
    · intro g _
      let B (u v : X) := A u (g v)
      let U := LeafRegular.row B (g.symm y)
      let W := LeafRegular.col B x
      have ue : U.card = (LeafRegular.row A (g.symm y)).card := LeafRegular.row_relabel _ _ _
      have we : W.card = (LeafRegular.col A (g x)).card := rfl
      have ru : r ≤ U.card := ue ▸ allrow _
      have rw' : r ≤ W.card := we ▸ allcol _
      have u : (U.card : ℝ) ≤ 101/100*α*m := by rw [ue]; exact (rd _).2
      have v : (W.card : ℝ) ≤ 101/100*α*m := by rw [we]; exact (cd _).2
      have e := (reg U (W.map g.toEmbedding) ru (by simpa using rw')).2
      rw [card_map, ← LeafRegular.map_edges] at e
      change ((LeafCuts.edges B U W).card : ℝ) ≤ _ at e
      have p : 101/100*α*(U.card : ℝ)*(W.card : ℝ) ≤ 101/100*α*(101/100*α*m)*(101/100*α*m) := by
        gcongr
      have nn : 0 ≤ α^3*m^2 := by positivity
      rw [LeafCuts.back_count]
      apply Nat.le_floor
      change ((LeafCuts.edges B U W).card : ℝ) ≤ 11/10*α^3*m^2
      nlinarith only [e,p,nn]
  have rn : 2*r+1 ≤ Fintype.card X := by
    exact_mod_cast (show (2:ℝ)*r+1 ≤ (Fintype.card X : ℝ) by change _ ≤ m; linarith)
  have s2 : 2 ≤ s := by
    have nn := mul_nonneg (sq_nonneg α) m0
    exact_mod_cast (show (2:ℝ) ≤ (s : ℝ) by linarith)
  have s1 : 1 ≤ s := by omega
  have lc : (L : ℝ) = (m-(2*(r:ℝ)+1))*((s:ℝ)-1)*((s:ℝ)-2) := by
    simp only [L,m,Nat.cast_mul,Nat.cast_sub rn,Nat.cast_sub s1,Nat.cast_sub s2,
      Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  have ratio := LeafHall.numeric ha.le m0 (Nat.cast_nonneg H) rsmall sr Hf
  rw [← lc] at ratio
  have counted : ((L:ℝ)+H)*(LeafSwitch.hit A x y).card ≤ (H:ℝ)*(LeafSwitch.pool A).card := by
    exact_mod_cast hcount
  exact LeafHall.twice_bound (Nat.cast_nonneg _) (by exact_mod_cast Hp) counted ratio

end LeafUniform

namespace LeafMoments
open Finset
open scoped Classical
variable {X Y : Type*}

noncomputable def mark (A : X → Y → Prop) (i : X) (j : Y) : ℝ := if A i j then 1 else 0
noncomputable def load (A : X → Y → Prop) (U : Finset X) (j : Y) : ℝ := ∑ i ∈ U, mark A i j

lemma cuts (A : X → Y → Prop) (U : Finset X) (W : Finset Y) :
    ((LeafCuts.edges A U W).card : ℝ) = ∑ j ∈ W, load A U j := by
  rw [LeafCuts.col_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  simp only [load,mark,Finset.card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp

variable [Fintype Y]

noncomputable def degree (A : X → Y → Prop) (i : X) : ℝ := ∑ j, mark A i j
noncomputable def codegree (A : X → Y → Prop) (i k : X) : ℝ := ∑ j, mark A i j*mark A k j

lemma first_moment (A : X → Y → Prop) (U : Finset X) :
    ∑ j, load A U j = ∑ i ∈ U, degree A i := Finset.sum_comm

lemma second_moment (A : X → Y → Prop) (U : Finset X) :
    ∑ j, (load A U j)^2 = ∑ p ∈ U ×ˢ U, codegree A p.1 p.2 := by
  calc
    _ = ∑ j, ∑ p ∈ U ×ˢ U, mark A p.1 j * mark A p.2 j := by
      apply sum_congr rfl
      intro j _
      simp only [load,pow_two,sum_product,sum_mul,mul_sum]
      exact sum_congr rfl (fun i _ => sum_congr rfl (fun k _ => mul_comm _ _))
    _ = _ := sum_comm

lemma codegree_le (A : X → Y → Prop) (i k : X) : codegree A i k ≤ Fintype.card Y := by
  calc
    _ ≤ ∑ _j : Y, (1:ℝ) := by
      apply sum_le_sum
      intro j _
      simp only [mark]
      split <;> split <;> norm_num
    _ = _ := by simp

theorem variance (A : X → Y → Prop) (U : Finset X) (bad : Finset (X × X)) (d γ : ℝ)
    (hd : 0 ≤ d) (hγ : 0 ≤ γ)
    (low : ∀ i ∈ U, (1-γ)*d*(Fintype.card Y : ℝ) ≤ degree A i)
    (high : ∀ i ∈ U, ∀ k ∈ U, (i,k) ∉ bad → codegree A i k ≤ (1+γ)*d^2*(Fintype.card Y : ℝ)) :
    ∑ j, (load A U j - d*(U.card:ℝ))^2 ≤
      3*γ*d^2*(Fintype.card Y : ℝ)*(U.card:ℝ)^2 + (bad.card : ℝ)*(Fintype.card Y : ℝ) := by
  classical
  let m : ℝ := Fintype.card Y
  let u : ℝ := U.card
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have u0 : 0 ≤ u := Nat.cast_nonneg _
  have mean : u*((1-γ)*d*m) ≤ ∑ j, load A U j := by
    rw [first_moment]
    calc
      _ = ∑ _i ∈ U, (1-γ)*d*m := by simp [u]
      _ ≤ _ := sum_le_sum low
  have exceptional : (∑ p ∈ U ×ˢ U, if p ∈ bad then m else 0) ≤ (bad.card:ℝ)*m := by
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ m0
    exact_mod_cast (card_le_card (fun p hp => (mem_filter.mp hp).2) :
      ((U ×ˢ U).filter fun p => p ∈ bad).card ≤ bad.card)
  have moments : (∑ j, (load A U j)^2) ≤ u^2*((1+γ)*d^2*m) + (bad.card:ℝ)*m := by
    rw [second_moment]
    calc
      _ ≤ ∑ p ∈ U ×ˢ U, ((1+γ)*d^2*m + if p ∈ bad then m else 0) := by
        apply sum_le_sum
        rintro ⟨i,k⟩ hp
        by_cases mem : (i,k) ∈ bad
        · simp only [mem,ite_true]
          have h := codegree_le A i k
          change _ ≤ m at h
          have n : 0 ≤ (1+γ)*d^2*m := by positivity
          linarith
        · simp only [mem,ite_false,add_zero]
          exact high i (mem_product.mp hp).1 k (mem_product.mp hp).2 mem
      _ ≤ _ := by
        rw [sum_add_distrib]
        simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
        change u*u*((1+γ)*d^2*m) + _ ≤ _
        rw [pow_two u]
        exact add_le_add le_rfl exceptional
  have expand : (∑ j, (load A U j - d*u)^2) =
      (∑ j, (load A U j)^2) - (2*d*u)*(∑ j, load A U j) + m*(d*u)^2 := by
    calc
      _ = ∑ j : Y, ((load A U j)^2 - (2*d*u)*(load A U j) + (d*u)^2) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,m]
  have negterm := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2*d*u)
  change (∑ j, (load A U j-d*u)^2) ≤ 3*γ*d^2*m*u^2+(bad.card:ℝ)*m
  rw [expand]
  nlinarith only [moments,negterm]

theorem discrepancy (A : X → Y → Prop) (U : Finset X) (W : Finset Y)
    (bad : Finset (X × X)) (d γ : ℝ) (hd : 0 ≤ d) (hγ : 0 ≤ γ)
    (low : ∀ i ∈ U, (1-γ)*d*(Fintype.card Y : ℝ) ≤ degree A i)
    (high : ∀ i ∈ U, ∀ k ∈ U, (i,k) ∉ bad → codegree A i k ≤ (1+γ)*d^2*(Fintype.card Y : ℝ)) :
    (((LeafCuts.edges A U W).card:ℝ)-d*(U.card:ℝ)*(W.card:ℝ))^2 ≤
      (W.card:ℝ)*(3*γ*d^2*(Fintype.card Y:ℝ)*(U.card:ℝ)^2+(bad.card:ℝ)*(Fintype.card Y:ℝ)) := by
  classical
  let z j := load A U j-d*(U.card:ℝ)
  have same : (LeafCuts.edges A U W).card-d*(U.card:ℝ)*(W.card:ℝ) = ∑ j ∈ W, z j := by
    simp only [cuts,z,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ : Y => (1:ℝ)) z
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cauchy
  have restricted : ∑ j ∈ W, (z j)^2 ≤ ∑ j, (z j)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun j _ _ => sq_nonneg _)
  rw [same]
  exact cauchy.trans (mul_le_mul_of_nonneg_left
    (restricted.trans (variance A U bad d γ hd hγ low high)) (Nat.cast_nonneg _))

end LeafMoments

namespace LeafResilience
open Finset
open scoped Classical
variable {X Y : Type*} [Fintype Y]

lemma deleted_cut (A B : X → Y → Prop) (sub : ∀ i j, B i j → A i j)
    (U : Finset X) (W : Finset Y) (budget : ℝ)
    (loss : ∀ i ∈ U, (((univ : Finset Y).filter fun j => A i j ∧ ¬ B i j).card : ℝ) ≤ budget) :
    ((LeafCuts.edges B U W).card:ℝ) ≤ (LeafCuts.edges A U W).card ∧
    ((LeafCuts.edges A U W).card:ℝ) ≤ (LeafCuts.edges B U W).card + (U.card:ℝ)*budget := by
  classical
  constructor
  · exact_mod_cast (card_le_card (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,
      sub _ _ (mem_filter.mp hp).2⟩) : (LeafCuts.edges B U W).card ≤ (LeafCuts.edges A U W).card)
  rw [LeafCuts.row_sum,LeafCuts.row_sum,Nat.cast_sum,Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ U, (((W.filter fun j => B i j).card : ℝ)+budget) := by
      apply sum_le_sum
      intro i hi
      let T := W.filter fun j => A i j
      have part : (T.filter fun j => B i j).card + (T.filter fun j => ¬ B i j).card = T.card :=
        card_filter_add_card_filter_not _
      have ok : (T.filter fun j => B i j) = W.filter fun j => B i j := by
        ext j
        simp only [T,mem_filter]
        exact ⟨fun ⟨⟨w,_⟩,b⟩ => ⟨w,b⟩,fun ⟨w,b⟩ => ⟨⟨w,sub _ _ b⟩,b⟩⟩
      rw [ok] at part
      have edge : (T.filter fun j => ¬ B i j) ⊆ (univ.filter fun j => A i j ∧ ¬ B i j) :=
        fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩
      have bound : ((T.filter fun j => ¬ B i j).card : ℝ) ≤ budget :=
        (by exact_mod_cast card_le_card edge : ((T.filter fun j => ¬ B i j).card:ℝ) ≤ _).trans (loss i hi)
      change (T.card : ℝ) ≤ _
      rw [← part,Nat.cast_add]
      linarith
    _ = _ := by simp [sum_add_distrib]

lemma moment_budget {r u w m d γ e η : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ u) (hw : r ≤ w)
    (lin : 3*γ*m ≤ η^2/2*r) (exc : e*m ≤ η^2/2*d^2*r^3) :
    w*(3*γ*d^2*m*u^2 + e*m) ≤ (η*d*u*w)^2 := by
  have w0 := hr.trans hw
  have u0 := hr.trans hu
  have hL : 3*γ*m ≤ η^2/2*w := lin.trans (by gcongr)
  have part1 := mul_le_mul_of_nonneg_right hL (mul_nonneg (sq_nonneg d) (sq_nonneg u))
  have rw3 : r^3 ≤ u^2*w := by
    calc
      _ = r*r*r := by ring
      _ ≤ u*u*w := by gcongr
      _ = _ := by ring
  have part2 := exc.trans (mul_le_mul_of_nonneg_left rw3 (by positivity : 0 ≤ η^2/2*d^2))
  have sum : 3*γ*d^2*m*u^2+e*m ≤ η^2*d^2*u^2*w := by nlinarith only [part1,part2]
  have both := mul_le_mul_of_nonneg_left sum w0
  nlinarith only [both]

theorem regular_after_deletions (A B : X → Y → Prop) (sub : ∀ i j, B i j → A i j)
    (bad : Finset (X × X)) (r : ℕ) (d γ : ℝ) (hd : 0 ≤ d) (hg : 0 ≤ γ)
    (low : ∀ i, (1-γ)*d*(Fintype.card Y:ℝ) ≤ LeafMoments.degree A i)
    (codeg : ∀ i k, (i,k) ∉ bad → LeafMoments.codegree A i k ≤ (1+γ)*d^2*(Fintype.card Y:ℝ))
    (lin : 3*γ*(Fintype.card Y:ℝ) ≤ (1/200:ℝ)^2/2*(r:ℝ))
    (exc : (bad.card:ℝ)*(Fintype.card Y:ℝ) ≤ (1/200:ℝ)^2/2*d^2*(r:ℝ)^3)
    (loss : ∀ i, (((univ : Finset Y).filter fun j => A i j ∧ ¬ B i j).card:ℝ) ≤ d*(r:ℝ)/200)
    (U : Finset X) (W : Finset Y) (hU : r ≤ U.card) (hW : r ≤ W.card) :
    99/100*d*(U.card:ℝ)*(W.card:ℝ) ≤ (LeafCuts.edges B U W).card ∧
    ((LeafCuts.edges B U W).card:ℝ) ≤ 101/100*d*(U.card:ℝ)*(W.card:ℝ) := by
  have uR : (r:ℝ) ≤ U.card := by exact_mod_cast hU
  have wR : (r:ℝ) ≤ W.card := by exact_mod_cast hW
  have variance := LeafMoments.discrepancy A U W bad d γ hd hg (fun i _ => low i)
    (fun i _ k _ => codeg i k)
  have hbound := variance.trans (moment_budget (Nat.cast_nonneg r) uR wR lin exc)
  let z := d*(U.card:ℝ)*(W.card:ℝ)
  have z0 : 0 ≤ z := by dsimp [z]; positivity
  have finalSq : (((LeafCuts.edges A U W).card:ℝ)-z)^2 ≤ (z/200)^2 := by
    calc
      _ ≤ ((1/200:ℝ)*d*(U.card:ℝ)*(W.card:ℝ))^2 := hbound
      _ = _ := by dsimp only [z]; ring
  have absolute : |((LeafCuts.edges A U W).card:ℝ)-z| ≤ z/200 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ z/200)).mp
    simpa only [sq_abs] using finalSq
  obtain ⟨left,right⟩ := abs_le.mp absolute
  obtain ⟨below,lost⟩ := deleted_cut A B sub U W (d*(r:ℝ)/200) (fun i _ => loss i)
  have wmul := mul_le_mul_of_nonneg_left wR (mul_nonneg hd (Nat.cast_nonneg U.card))
  have damage : (U.card:ℝ)*(d*(r:ℝ)/200) ≤ z/200 := by dsimp [z]; nlinarith only [wmul]
  dsimp [z] at left right damage
  constructor <;> linarith only [left,right,below,lost,damage]

end LeafResilience

namespace LeafLocal
open Finset
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

lemma degree_count (A : X → Y → Prop) (i : X) :
    LeafMoments.degree A i = ((LeafRegular.row A i).card:ℝ) := by
  simp only [LeafRegular.row,LeafMoments.degree,LeafMoments.mark,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  split <;> simp

lemma preserve_degree {V : Type*} [Fintype V] (P Q : V → Prop) (sub : ∀ v, Q v → P v)
    {d γ m r : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ m) (hg : γ ≤ 1/200) (hr : r ≤ m)
    (lo : (1-γ)*d*m ≤ ((univ.filter P).card : ℝ))
    (hi : ((univ.filter P).card : ℝ) ≤ (1+γ)*d*m)
    (loss : ((univ.filter fun j => P j ∧ ¬ Q j).card : ℝ) ≤ d*r/200) :
    99/100*d*m ≤ ((univ.filter Q).card:ℝ) ∧ ((univ.filter Q).card:ℝ) ≤ 101/100*d*m := by
  let T := univ.filter P
  have part := card_filter_add_card_filter_not (fun j => Q j) (s := T)
  have eq1 : T.filter Q = univ.filter Q := by
    ext v
    simp only [T,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨sub v h,h⟩⟩
  have eq2 : (T.filter fun j => ¬ Q j) = (univ.filter fun j => P j ∧ ¬ Q j) := by
    ext v
    simp [T]
  rw [eq1,eq2] at part
  have es : ((univ.filter Q).card:ℝ) + ((univ.filter fun j => P j ∧ ¬ Q j).card:ℝ)
      = ((univ.filter P).card:ℝ) := by exact_mod_cast part
  have d1 := mul_le_mul_of_nonneg_left hr hd
  have d2 := mul_le_mul_of_nonneg_right hg (mul_nonneg hd hm)
  have nn : 0 ≤ d*m := mul_nonneg hd hm
  have lost0 := Nat.cast_nonneg (α:=ℝ) ((univ.filter fun j => P j ∧ ¬ Q j).card)
  constructor <;> nlinarith only [es,lo,hi,loss,d1,d2,nn,lost0]

theorem matching_after_deletions (A B : X → Y → Prop) (sub : ∀ i j, B i j → A i j)
    (bad : Finset (X × X)) (r : ℕ) (d γ : ℝ) (hd : 0 < d) (hd1 : d ≤ 1)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1/200) (hr : 0 < r) (bal : Fintype.card X = Fintype.card Y)
    (many : 100 ≤ d^2*(Fintype.card X : ℝ)) (small : (r:ℝ) ≤ d*(Fintype.card X:ℝ)/100)
    (row : ∀ i, (1-γ)*d*(Fintype.card X:ℝ) ≤ (LeafRegular.row A i).card ∧
      ((LeafRegular.row A i).card:ℝ) ≤ (1+γ)*d*(Fintype.card X:ℝ))
    (col : ∀ j, (1-γ)*d*(Fintype.card X:ℝ) ≤ (LeafRegular.col A j).card ∧
      ((LeafRegular.col A j).card:ℝ) ≤ (1+γ)*d*(Fintype.card X:ℝ))
    (codeg : ∀ i k, (i,k) ∉ bad → LeafMoments.codegree A i k ≤ (1+γ)*d^2*(Fintype.card X:ℝ))
    (lin : 3*γ*(Fintype.card X:ℝ) ≤ (1/200:ℝ)^2/2*(r:ℝ))
    (exc : (bad.card:ℝ)*(Fintype.card X:ℝ) ≤ (1/200:ℝ)^2/2*d^2*(r:ℝ)^3)
    (dr : ∀ i, ((univ.filter fun j => A i j ∧ ¬ B i j).card:ℝ) ≤ d*(r:ℝ)/200)
    (dc : ∀ j, ((univ.filter fun i => A i j ∧ ¬ B i j).card:ℝ) ≤ d*(r:ℝ)/200) :
    (LeafSwitch.pool B).Nonempty ∧ ∀ i j, d*(Fintype.card X:ℝ)*(LeafSwitch.hit B i j).card ≤
      2*(LeafSwitch.pool B).card := by
  have m0 := Nat.cast_nonneg (α:=ℝ) (Fintype.card X)
  have hrm : (r:ℝ) ≤ Fintype.card X := by
    have h := mul_le_mul_of_nonneg_right hd1 m0
    linarith
  apply LeafUniform.one_edge B d r hd hd1 hr bal many small
  · intro i
    exact preserve_degree (A i) (B i) (sub i) hd.le m0 hg1 hrm (row i).1 (row i).2 (dr i)
  · intro j
    exact preserve_degree (fun i => A i j) (fun i => B i j) (fun i => sub i j)
      hd.le m0 hg1 hrm (col j).1 (col j).2 (dc j)
  · apply LeafResilience.regular_after_deletions A B sub bad r d γ hd.le hg
    · intro i
      rw [←bal,degree_count]
      exact (row i).1
    · simpa only [←bal] using codeg
    · rwa [←bal]
    · rwa [←bal]
    · exact dr

end LeafLocal

namespace LeafLabels
open Finset
open scoped Classical
variable {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]

noncomputable def count (label : X → K) (k : K) := (univ.filter fun x => label x=k).card

lemma by_label (label : X → K) (h : K → ℝ) :
    ∑ x, h (label x) = ∑ k, (count label k:ℝ)*h k := by
  calc
    _ = ∑ x, ∑ k : K, if label x=k then h k else 0 := by
      apply sum_congr rfl
      intro x _
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [←sum_filter]
      simp [count]

lemma same_label_bound (label : X → K) (B : ℝ) (cap : ∀ k, (count label k:ℝ) ≤ B) :
    ((LeafCuts.edges (fun i j => label i=label j) univ univ).card:ℝ) ≤ (Fintype.card X:ℝ)*B := by
  rw [LeafCuts.row_sum,Nat.cast_sum]
  calc
    _ ≤ ∑ _i : X, B := by
      apply sum_le_sum
      intro i _
      simpa only [count,eq_comm] using cap (label i)
    _ = _ := by simp

variable [DecidableEq Y]

lemma row_identity (D : Finset Y) (A : K → Finset Y) (label : X → K) (x : X) :
    (LeafRegular.row (fun i (z : D) => z.val ∈ A (label i)) x).card = (D ∩ A (label x)).card := by
  apply card_bij (fun z _ => z.val)
  · intro z hz
    exact mem_inter.mpr ⟨z.property,by simpa [LeafRegular.row] using hz⟩
  · intro z _ w _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hd,hp⟩ := mem_inter.mp hy
    exact ⟨⟨y,hd⟩,by simpa [LeafRegular.row] using hp,rfl⟩

lemma col_identity (D : Finset Y) (A : K → Finset Y) (label : X → K) (y : D) :
    ((LeafRegular.col (fun i (z:D) => z.val ∈ A (label i)) y).card:ℝ) =
    ∑ k, if y.val ∈ A k then (count label k:ℝ) else 0 := by
  calc
    _ = ∑ i:X, (if y.val ∈ A (label i) then (1:ℝ) else 0) := by
      simp [LeafRegular.col]
    _ = ∑ k, (count label k:ℝ)*(if y.val∈A k then 1 else 0) := by
      exact by_label label (fun k => if y.val ∈ A k then 1 else 0)
    _ = _ := by
      apply sum_congr rfl
      intro k _
      by_cases h : y.val∈A k <;> simp [h]

lemma codeg_identity (D : Finset Y) (A : K → Finset Y) (label : X → K) (i j : X) :
    LeafMoments.codegree (fun x (y:D) => y.val ∈ A (label x)) i j =
    ((D ∩ A (label i) ∩ A (label j)).card:ℝ) := by
  calc
    _ = ∑ y:D, (if y.val∈A (label i) ∧ y.val∈A (label j) then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro y _
      by_cases a : y.val ∈ A (label i) <;> by_cases b : y.val∈ A (label j) <;> simp [LeafMoments.mark,a,b]
    _ = (((univ : Finset D).filter fun y => y.val∈A (label i) ∧ y.val∈A (label j)).card:ℝ) := by simp
    _ = _ := by
      apply congrArg Nat.cast
      apply card_bij (fun z _ => z.val)
      · intro z hz
        obtain ⟨hi,hj⟩ := (mem_filter.mp hz).2
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨z.property,hi⟩,hj⟩
      · intro z _ w _ h
        exact Subtype.ext h
      · intro y hy
        obtain ⟨hd,hj⟩ := mem_inter.mp hy
        obtain ⟨hD,hi⟩ := mem_inter.mp hd
        exact ⟨⟨y,hD⟩,mem_filter.mpr ⟨mem_univ _,hi,hj⟩,rfl⟩

end LeafLabels

namespace LeafColors
open Finset
open scoped Classical
variable {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq Y]

noncomputable def choices (D : Finset Y) (label : D → K) (A : K → Finset Y)
    (used : K → Y → Prop) : Finset (Equiv.Perm D) :=
  LeafSwitch.pool (fun i j => j.val∈A (label i) ∧ ¬used (label i) j.val)

lemma valid {D : Finset Y} {label : D → K} {A : K → Finset Y} {used : K → Y → Prop}
    {f : Equiv.Perm D} (hf : f ∈ choices D label A used) (i : D) :
    (f i).val∈A (label i) ∧ ¬used (label i) (f i).val := by
  have support : ∀ j, (f j).val∈A (label j) ∧ ¬used (label j) (f j).val := by
    simpa only [choices,LeafSwitch.pool,mem_filter,mem_univ,true_and] using hf
  exact support i

set_option maxHeartbeats 1200000 in
theorem distribution (D : Finset Y) (label : D → K) (A : K → Finset Y) (used : K → Y → Prop)
    (r : ℕ) (α γ B q : ℝ) (ha : 0 < α) (ha1 : α ≤ 1) (hg : 0 ≤ γ) (hg1 : γ ≤ 1/200)
    (hr : 0 < r) (many : 100 ≤ α^2*(D.card:ℝ)) (small : (r:ℝ) ≤ α*(D.card:ℝ)/100)
    (row : ∀ k, 0 < LeafLabels.count label k →
      (1-γ)*α*(D.card:ℝ) ≤ (D∩A k).card ∧ ((D∩A k).card:ℝ) ≤ (1+γ)*α*(D.card:ℝ))
    (col : ∀ y ∈ D, (1-γ)*α*(D.card:ℝ) ≤ (∑ k, if y∈A k then (LeafLabels.count label k:ℝ) else 0) ∧
      (∑ k, if y∈A k then (LeafLabels.count label k:ℝ) else 0) ≤ (1+γ)*α*(D.card:ℝ))
    (codeg : ∀ k l, k≠l → 0<LeafLabels.count label k → 0<LeafLabels.count label l →
      ((D∩A k∩A l).card:ℝ) ≤ (1+γ)*α^2*(D.card:ℝ))
    (cap : ∀ k, (LeafLabels.count label k:ℝ) ≤ B)
    (lin : 3*γ*(D.card:ℝ) ≤ (1/200:ℝ)^2/2*(r:ℝ))
    (exc : B*(D.card:ℝ)^2 ≤ (1/200:ℝ)^2/2*α^2*(r:ℝ)^3)
    (dr : ∀ k, (((univ : Finset D).filter fun j => used k j.val).card:ℝ) ≤ α*(r:ℝ)/200)
    (dc : ∀ j:D, (((univ : Finset D).filter fun i => used (label i) j.val).card:ℝ) ≤ α*(r:ℝ)/200)
    (qok : 2 ≤ q*α*(D.card:ℝ)) :
    let P := choices D label A used
    P.Nonempty ∧ ∀ i j : D, ((P.filter fun f => f i=j).card:ℝ) ≤ q*(P.card:ℝ) := by
  classical
  let old (i j : D) := j.val∈A (label i)
  let new (i j : D) := old i j ∧ ¬used (label i) j.val
  let bad := LeafCuts.edges (fun (i j:D) => label i=label j) univ univ
  have seen (i:D) : 0 < LeafLabels.count label (label i) :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have lrow (i:D) : (1-γ)*α*(Fintype.card D:ℝ) ≤ (LeafRegular.row old i).card ∧
      ((LeafRegular.row old i).card:ℝ) ≤ (1+γ)*α*(Fintype.card D:ℝ) := by
    rw [Fintype.card_coe,LeafLabels.row_identity D A label i]
    exact row _ (seen i)
  have lcol (j:D) : (1-γ)*α*(Fintype.card D:ℝ) ≤ (LeafRegular.col old j).card ∧
      ((LeafRegular.col old j).card:ℝ) ≤ (1+γ)*α*(Fintype.card D:ℝ) := by
    rw [Fintype.card_coe,LeafLabels.col_identity D A label j]
    exact col j.val j.property
  have cod (i k:D) (h : (i,k) ∉ bad) : LeafMoments.codegree old i k ≤
      (1+γ)*α^2*(Fintype.card D:ℝ) := by
    have dif : label i ≠ label k := fun eq => h (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,eq⟩)
    rw [Fintype.card_coe,LeafLabels.codeg_identity D A label i k]
    exact codeg _ _ dif (seen i) (seen k)
  have ex : (bad.card:ℝ)*(Fintype.card D:ℝ) ≤ (1/200:ℝ)^2/2*α^2*(r:ℝ)^3 := by
    have b := LeafLabels.same_label_bound label B cap
    rw [Fintype.card_coe] at b ⊢
    have bound := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg D.card)
    change (bad.card:ℝ)*(D.card:ℝ) ≤ _ at bound
    nlinarith only [bound,exc]
  have deleteR (i:D) : ((univ.filter fun j => old i j ∧ ¬new i j).card:ℝ) ≤ α*(r:ℝ)/200 := by
    apply le_trans _ (dr (label i))
    exact_mod_cast (card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ _,by
      obtain ⟨good,removed⟩ := (mem_filter.mp hj).2
      by_contra! absent
      exact removed ⟨good,absent⟩⟩) :
      (univ.filter fun j => old i j ∧ ¬new i j).card ≤ (univ.filter fun j:D => used (label i) j.val).card)
  have deleteC (j:D) : ((univ.filter fun i => old i j ∧ ¬new i j).card:ℝ) ≤ α*(r:ℝ)/200 := by
    apply le_trans _ (dc j)
    exact_mod_cast (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,by
      obtain ⟨good,removed⟩ := (mem_filter.mp hi).2
      by_contra! absent
      exact removed ⟨good,absent⟩⟩) :
      (univ.filter fun i => old i j ∧ ¬new i j).card ≤ (univ.filter fun i:D => used (label i) j.val).card)
  obtain ⟨ne,freq⟩ := LeafLocal.matching_after_deletions old new (fun _ _ h => h.1) bad r α γ
    ha ha1 hg hg1 hr rfl (by simpa using many) (by simpa using small) lrow lcol cod
    (by simpa using lin) ex (fun i => by convert deleteR i using 2 <;> congr!)
    (fun j => by convert deleteC j using 2 <;> congr!)
  refine ⟨ne,fun i j => ?_⟩
  have pop : (0:ℝ) < D.card := by
    by_contra! no
    have zero : (D.card:ℝ)=0 := le_antisymm no (Nat.cast_nonneg _)
    rw [zero,mul_zero] at many
    norm_num at many
  have factor := mul_pos ha pop
  have bound := freq i j
  rw [Fintype.card_coe] at bound
  have pool_eq : LeafSwitch.pool new = choices D label A used := by
    ext f
    simp [LeafSwitch.pool,choices,new,old]
  have hit_eq : LeafSwitch.hit new i j = ((choices D label A used).filter fun f => f i=j) := by
    ext f
    simp only [LeafSwitch.hit,mem_filter,pool_eq]
  rw [hit_eq,pool_eq] at bound
  apply le_of_mul_le_mul_left _ factor
  calc
    _ ≤ 2*((choices D label A used).card:ℝ) := bound
    _ ≤ (q*α*(D.card:ℝ))*((choices D label A used).card:ℝ) :=
      mul_le_mul_of_nonneg_right qok (Nat.cast_nonneg _)
    _ = _ := by ring

end LeafColors

namespace LeafMeans
open Finset
open scoped Classical
variable {X Y K : Type*} [Fintype X] [Fintype Y]

lemma mass_at (P : Finset (X ≃ Y)) (i : X) (w : Y → ℝ) :
    ∑ f ∈ P, w (f i) = ∑ y, w y * ((P.filter fun f => f i = y).card:ℝ) := by
  calc
    _ = ∑ f ∈ P, ∑ y : Y, if f i = y then w y else 0 := by
      apply sum_congr rfl
      intro f _
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [←sum_filter]
      simp [mul_comm]

lemma edge_payoff (P : Finset (X ≃ Y)) (A : X → Y → Prop) (q : ℝ)
    (mass : ∀ i y, ((P.filter fun f => f i = y).card:ℝ) ≤ q*(P.card:ℝ))
    (valid : ∀ f ∈ P, ∀ i, A i (f i))
    (w : X → Y → ℝ) (nonnegative : ∀ i y, 0 ≤ w i y) :
    ∑ f ∈ P, ∑ i, w i (f i) ≤ (q*(P.card:ℝ)) * ∑ i, ∑ y, if A i y then w i y else 0 := by
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mass_at,mul_sum]
  apply sum_le_sum
  intro y _
  by_cases h : A i y
  · simpa [h,mul_comm] using mul_le_mul_of_nonneg_left (mass i y) (nonnegative i y)
  · have no : (P.filter fun f => f i = y) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hp,eq⟩ := mem_filter.mp hf
      exact h (eq ▸ valid f hp i)
    simp [h,no]

noncomputable def row_loss (color : X → K) (k : K) (W : Finset Y) (f : X ≃ Y) : ℕ :=
  (univ.filter fun i => color i = k ∧ f i ∈ W).card

lemma row_cap (color : X → K) (k : K) (W : Finset Y) (f : X ≃ Y) :
    row_loss color k W f ≤ (univ.filter fun i => color i=k).card :=
  card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)

lemma row_mean (P : Finset (X ≃ Y)) (color : X → K) (k : K) (W : Finset Y) (q : ℝ)
    (mass : ∀ i y, ((P.filter fun f => f i = y).card:ℝ) ≤ q*(P.card:ℝ)) :
    ∑ f ∈ P, (row_loss color k W f:ℝ) ≤
    q*(P.card:ℝ)*((univ.filter fun i => color i=k).card:ℝ)*(W.card:ℝ) := by
  let pay (i : X) (y : Y) : ℝ := if color i=k ∧ y∈W then 1 else 0
  have nn (i : X) (y : Y) : 0 ≤ pay i y := by dsimp [pay]; split <;> norm_num
  have localMass (f : X ≃ Y) : (row_loss color k W f:ℝ) = ∑ i, pay i (f i) := by
    simp only [row_loss,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    dsimp [pay]
    split <;> norm_num
  have wsum (i:X) : ∑ y, pay i y = if color i=k then (W.card:ℝ) else 0 := by
    by_cases h : color i=k
    · simp [pay,h]
    · simp [pay,h]
  have bound : ∑ f ∈ P, ∑ i, pay i (f i) ≤ (q*(P.card:ℝ))*∑ i, ∑ y, pay i y := by
    simpa using edge_payoff P (fun _ _ => True) q mass (by simp) pay nn
  simp_rw [wsum] at bound
  rw [←sum_filter] at bound
  simp only [sum_const,nsmul_eq_mul] at bound
  simp only [localMass]
  simpa [mul_assoc] using bound

lemma column_mean (P : Finset (X ≃ Y)) (color : X → K) (y : Y) (A : K → Y → Prop)
    (weight : K → ℝ) (nn : ∀ k, 0 ≤ weight k) (q : ℝ)
    (mass : ∀ i z, ((P.filter fun f => f i=z).card:ℝ) ≤ q*(P.card:ℝ))
    (valid : ∀ f ∈ P, ∀ i, A (color i) (f i)) :
    ∑ f ∈ P, weight (color (f.symm y)) ≤
      q*(P.card:ℝ)*∑ i:X, if A (color i) y then weight (color i) else 0 := by
  let pay (i:X) (z:Y) : ℝ := if z=y then weight (color i) else 0
  have pos (i:X) (z:Y) : 0 ≤ pay i z := by dsimp [pay]; split <;> first | exact nn _ | exact le_rfl
  have one (f : X ≃ Y) : ∑ i, pay i (f i) = weight (color (f.symm y)) := by
    simp [pay,←Equiv.eq_symm_apply]
  have col (i:X) : (∑ z, if A (color i) z then pay i z else 0) =
      if A (color i) y then weight (color i) else 0 := by
    rw [sum_eq_single y]
    · simp [pay]
    · intro z _ hz
      simp [pay,hz]
    · simp
  simpa only [one,col] using edge_payoff P (fun i z => A (color i) z) q mass valid pay pos

end LeafMeans

namespace LeafExposure
open Finset Real
open scoped Classical
variable {V K Y : Type*} [Fintype V] [Fintype K]

noncomputable def credit (D : V → Finset Y) (A : K → Finset Y) (w : V → K → ℝ)
    (q overlap : ℝ) (u : V) : (V × K) ⊕ (V × Y) → ℝ
  | .inl (_,k) => q*overlap*w u k
  | .inr (v,y) => if y∈D v ∧ y∈D u then q*∑ k, if y∈A k then w u k*w v k else 0 else 0

lemma credit_nonneg (D : V → Finset Y) (A : K → Finset Y) (w : V → K → ℝ)
    {q overlap : ℝ} (hq : 0 ≤ q) (ho : 0 ≤ overlap) (nn : ∀ u k, 0 ≤ w u k)
    (u : V) (t : (V × K) ⊕ (V × Y)) : 0 ≤ credit D A w q overlap u t := by
  rcases t with ⟨v,k⟩ | ⟨v,y⟩
  · exact mul_nonneg (mul_nonneg hq ho) (nn _ _)
  · dsimp only [credit]
    split
    · apply mul_nonneg hq
      apply sum_nonneg
      intro k _
      split <;> first | exact mul_nonneg (nn _ _) (nn _ _) | exact le_rfl
    · exact le_rfl

theorem total (D : V → Finset Y) (A : K → Finset Y) (w : V → K → ℝ)
    {q overlap guest incoming row : ℝ} (hq : 0 ≤ q) (ho : 0 ≤ overlap) (nn : ∀ u k, 0 ≤ w u k)
    (totalGuest : ∀ k, ∑ u, w u k ≤ guest)
    (available : ∀ v y, y∈D v → (∑ k, if y∈A k then w v k else 0) ≤ row)
    (inc : ∀ k y, y∈A k → (∑ u, if y∈D u then w u k else 0) ≤ incoming)
    (incoming0 : 0 ≤ incoming) (row0 : 0 ≤ row)
    (t : (V × K) ⊕ (V × Y)) :
    ∑ u, credit D A w q overlap u t ≤ max (q*overlap*guest) (q*incoming*row) := by
  rcases t with ⟨v,k⟩ | ⟨v,y⟩
  · simp only [credit,←mul_sum]
    exact (mul_le_mul_of_nonneg_left (totalGuest k) (mul_nonneg hq ho)).trans (le_max_left ..)
  · by_cases hy : y∈D v
    · apply le_trans _ (le_max_right ..)
      have rearrange :
        (∑ u, credit D A w q overlap u (.inr (v,y))) =
          q*∑ k, if y∈A k then w v k * ∑ u, if y∈D u then w u k else 0 else 0 := by
        let contribution (u:V) (k:K) := if y∈D u ∧ y∈A k then q*(w v k*w u k) else 0
        calc
          _ = ∑ u, ∑ k, contribution u k := by
            apply sum_congr rfl
            intro u _
            by_cases hu : y∈D u
            · simp [credit,contribution,hy,hu,mul_sum,mul_ite,mul_comm]
            · simp [credit,contribution,hy,hu]
          _ = ∑ k, ∑ u, contribution u k := sum_comm
          _ = _ := by
            rw [mul_sum]
            apply sum_congr rfl
            intro k _
            by_cases hk : y∈A k
            · simp [contribution,hk,mul_sum,mul_ite]
            · simp [contribution,hk]
      rw [rearrange]
      have sumCap :
          (∑ k, if y∈A k then w v k*(∑ u, if y∈D u then w u k else 0) else 0) ≤
          incoming*(∑ k, if y∈A k then w v k else 0) := by
        rw [mul_sum]
        apply sum_le_sum
        intro k _
        by_cases h : y∈A k
        · simpa [h,mul_comm] using mul_le_mul_of_nonneg_left (inc k y h) (nn v k)
        · simp [h]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sumCap.trans (mul_le_mul_of_nonneg_left
        (available v y hy) incoming0)) hq
    · simp [credit,hy]
      exact Or.inr (mul_nonneg (mul_nonneg hq incoming0) row0)

end LeafExposure

namespace LeafPotential
open Finset Real
open scoped Classical

lemma exp_chord {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : exp x ≤ 1 + 2*x := by
  have h : exp ((1-x)*0+x*1) ≤ (1-x)*exp 0+x*exp 1 :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) hx (by ring)
  simp only [mul_zero,zero_add,mul_one,Real.exp_zero] at h
  have p := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hx
  linarith

lemma one_budget {V : Type*} (choices : Finset V) (c : V → ℝ) (B a : ℝ) (hB : 0 < B)
    (cap : ∀ v ∈ choices, 0 ≤ c v ∧ c v ≤ B)
    (mean : ∑ v ∈ choices, c v ≤ (choices.card:ℝ)*a) :
    ∑ v ∈ choices, exp ((c v-2*a)/B) ≤ (choices.card:ℝ) := by
  have costs : ∑ v ∈ choices, exp (c v/B) ≤ (choices.card:ℝ)*exp (2*a/B) := by
    calc
      _ ≤ ∑ v ∈ choices, (1+2*(c v/B)) := sum_le_sum (fun v hv =>
        exp_chord (div_nonneg (cap v hv).1 hB.le) ((div_le_one hB).mpr (cap v hv).2))
      _ = (choices.card:ℝ)+(2/B)*(∑ v ∈ choices, c v) := by
        rw [sum_add_distrib,mul_sum]
        simp only [sum_const,nsmul_eq_mul,mul_one]
        congr 1
        apply sum_congr rfl
        intro v _
        ring
      _ ≤ (choices.card:ℝ)*(1+2*a/B) := by
        have e := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2/B)
        calc
          _ ≤ (choices.card:ℝ)+(2/B)*((choices.card:ℝ)*a) := add_le_add le_rfl e
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (2*a/B)])
        (Nat.cast_nonneg _)
  calc
    _ = exp (-(2*a/B)) * ∑ v ∈ choices, exp (c v/B) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      rw [←exp_add]
      congr 1
      ring
    _ ≤ exp (-(2*a/B))*((choices.card:ℝ)*exp (2*a/B)) :=
      mul_le_mul_of_nonneg_left costs (exp_pos _).le
    _ = _ := by rw [mul_left_comm,←exp_add,neg_add_cancel,exp_zero,mul_one]

theorem choose {V T : Type*} (choices : Finset V) (targets : Finset T) (nonempty : choices.Nonempty)
    (cost : V → T → ℝ) (credit mass : T → ℝ) (B : ℝ) (hB : 0 < B)
    (positive : ∀ t ∈ targets, 0 ≤ mass t)
    (cap : ∀ t ∈ targets, ∀ v ∈ choices, 0 ≤ cost v t ∧ cost v t ≤ B)
    (mean : ∀ t ∈ targets, ∑ v ∈ choices, cost v t ≤ (choices.card:ℝ)*credit t) :
    ∃ v ∈ choices, ∑ t ∈ targets, mass t * exp ((cost v t-2*credit t)/B) ≤
      ∑ t ∈ targets, mass t := by
  apply exists_le_of_sum_le nonempty
  calc
    (∑ v ∈ choices, ∑ t ∈ targets, mass t * exp ((cost v t-2*credit t)/B)) =
      ∑ t ∈ targets, mass t * ∑ v ∈ choices, exp ((cost v t-2*credit t)/B) := by
        rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ t ∈ targets, mass t*(choices.card:ℝ) :=
      sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left
        (one_budget choices (fun v => cost v t) B (credit t) hB (cap t ht) (mean t ht)) (positive t ht))
    _ = ∑ _v ∈ choices, ∑ t ∈ targets, mass t := by
      simp [←sum_mul,mul_comm]

theorem avoid_overload {T : Type*} (targets : Finset T) (load credit : T → ℝ) (B : ℝ) (hB : 0 < B)
    (invariant : ∑ t ∈ targets, exp ((load t-2*credit t)/B) ≤ (targets.card:ℝ)) {t} (ht : t ∈ targets) :
    load t ≤ 2*credit t + B*log (targets.card:ℝ) := by
  have ex : exp ((load t-2*credit t)/B) ≤ targets.card :=
    (single_le_sum (f := fun t => exp ((load t-2*credit t)/B)) (fun i _ => (exp_pos _).le) ht).trans invariant
  have pos : (0:ℝ) < targets.card := by exact_mod_cast (card_pos.mpr ⟨t,ht⟩)
  have estimate := (Real.le_log_iff_exp_le pos).mpr ex
  have scaled := (div_le_iff₀ hB).mp estimate
  linarith

end LeafPotential

namespace LeafStages
open Finset Real
open scoped Classical

theorem select {State T : Type*} (Option : ℕ → Type*) (targets : Finset T) (n : ℕ) (B : ℝ) (hB : 0 < B)
    (credit : ℕ → T → ℝ) (load : ℕ → State → T → ℝ)
    (legal : ℕ → State → Prop) (options : (h : ℕ) → State → Finset (Option h)) (next : (h : ℕ) → State → Option h → State)
    (start : State) (init : legal 0 start) (zeroLoad : ∀ t ∈ targets, load 0 start t = 0)
    (step : ∀ h < n, ∀ state, legal h state →
      (∀ t ∈ targets, load h state t ≤ 2*(∑ i ∈ range h, credit i t)+B*log (targets.card:ℝ)) →
      (options h state).Nonempty ∧
      (∀ v ∈ options h state, legal (h+1) (next h state v)) ∧
      (∀ t ∈ targets, ∀ v ∈ options h state,
        0 ≤ load (h+1) (next h state v) t-load h state t ∧ load (h+1) (next h state v) t-load h state t ≤ B) ∧
      (∀ t ∈ targets, ∑ v ∈ options h state, (load (h+1) (next h state v) t-load h state t) ≤
        ((options h state).card:ℝ)*credit h t)) :
    ∃ state, legal n state ∧ ∀ t ∈ targets,
      load n state t ≤ 2*(∑ i ∈ range n, credit i t)+B*log (targets.card:ℝ) := by
  classical
  let paid (h : ℕ) (t : T) := ∑ i ∈ range h, credit i t
  let potential (h : ℕ) (s : State) := ∑ t ∈ targets, exp ((load h s t-2*paid h t)/B)
  have reach (h : ℕ) (hn : h ≤ n) : ∃ s, legal h s ∧ potential h s ≤ (targets.card:ℝ) := by
    induction h with
    | zero =>
      refine ⟨start,init,?_⟩
      dsimp [potential,paid]
      calc
        _ = ∑ _t ∈ targets, (1:ℝ) := by
          apply sum_congr rfl
          intro t ht
          simp [zeroLoad t ht]
        _ ≤ (targets.card:ℝ) := by simp
    | succ h ih =>
      obtain ⟨s,leg,pot⟩ := ih (by omega)
      have control (t) (ht : t ∈ targets) := LeafPotential.avoid_overload targets (load h s) (paid h) B hB pot ht
      obtain ⟨ne,preserve,cap,avg⟩ := step h (by omega) s leg control
      let mass t := exp ((load h s t-2*paid h t)/B)
      let change (v : Option h) (t : T) := load (h+1) (next h s v) t-load h s t
      obtain ⟨v,hv,new⟩ := LeafPotential.choose (options h s) targets ne change (credit h) mass B hB
        (fun t _ => (exp_pos _).le) cap avg
      refine ⟨next h s v,preserve v hv,?_⟩
      calc
        potential (h+1) (next h s v) =
          ∑ t ∈ targets, mass t*exp ((change v t-2*credit h t)/B) := by
            apply sum_congr rfl
            intro t _
            dsimp only [mass,paid,change]
            rw [sum_range_succ,←exp_add]
            congr 1
            ring
        _ ≤ potential h s := new
        _ ≤ _ := pot
  obtain ⟨s,hs,p⟩ := reach n le_rfl
  exact ⟨s,hs,fun t ht => LeafPotential.avoid_overload targets (load n s) (paid n) B hB p ht⟩

end LeafStages

namespace LeafHosts
open Finset
open scoped Classical

def index (n : ℕ) [NeZero n] (h : ℕ) : Fin n :=
  ⟨h%n,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

lemma index_val {n h : ℕ} [NeZero n] (hh : h<n) : (index n h).val = h := Nat.mod_eq_of_lt hh

variable {n : ℕ} [NeZero n] {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq Y]

def occupied (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u : Fin n)
    (f : Equiv.Perm (D u)) (k : K) (y : Y) : Prop :=
  ∃ i : D u, label u i=k ∧ (f i).val=y

lemma occupied_at (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u : Fin n)
    (f : Equiv.Perm (D u)) (k : K) (y : D u) :
    occupied D label u f k y.val ↔ label u (f.symm y)=k := by
  constructor
  · rintro ⟨i,hi,hy⟩
    have e : f i=y := Subtype.ext hy
    simpa [← e] using hi
  · intro h
    exact ⟨f.symm y,h,by simp⟩

noncomputable def delta (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u : Fin n)
    (f : Equiv.Perm (D u)) : (Fin n × K) ⊕ (Fin n × Y) → ℝ
  | .inl (v,k) => if u=v then 0 else ((univ : Finset (D v)).filter fun y => occupied D label u f k y.val).card
  | .inr (v,y) => if y∈D v then ((univ : Finset (D v)).filter fun i => occupied D label u f (label v i) y).card else 0

lemma row_transfer (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u v : Fin n)
    (f : Equiv.Perm (D u)) (k : K) :
    ((univ : Finset (D v)).filter fun y => occupied D label u f k y.val).card =
    LeafMeans.row_loss (label u) k (univ.filter fun a : D u => a.val∈D v) f := by
  classical
  symm
  let dest (a:D u) (ha : a ∈ (univ.filter fun i => label u i=k ∧ f i∈(univ.filter fun a:D u => a.val∈D v))) :
      D v := ⟨(f a).val,(mem_filter.mp (mem_filter.mp ha).2.2).2⟩
  have same : LeafMeans.row_loss (label u) k (univ.filter fun a:D u => a.val∈D v) f =
      (univ.filter fun i => label u i=k ∧ f i∈(univ.filter fun a:D u => a.val∈D v)).card := by
    unfold LeafMeans.row_loss
    congr!
  rw [same]
  apply card_bij dest
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,⟨i, (mem_filter.mp hi).2.1,rfl⟩⟩
  · intro a _ b _ he
    apply f.injective
    exact Subtype.ext (congrArg (fun z : D v => z.val) he)
  · intro z hz
    obtain ⟨i,hi,hy⟩ := (mem_filter.mp hz).2
    have inD : (f i).val∈D v := hy ▸ z.property
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi,mem_filter.mpr ⟨mem_univ _,inD⟩⟩,Subtype.ext hy⟩

lemma column_value (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u v : Fin n)
    (f : Equiv.Perm (D u)) (y : Y) (hy : y∈D u) :
    ((univ : Finset (D v)).filter fun i => occupied D label u f (label v i) y).card =
      LeafLabels.count (label v) (label u (f.symm ⟨y,hy⟩)) := by
  apply congrArg Finset.card
  ext i
  simp only [LeafLabels.count,mem_filter,mem_univ,true_and]
  exact (occupied_at D label u f _ ⟨y,hy⟩).trans eq_comm

lemma column_absent (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u v : Fin n)
    (f : Equiv.Perm (D u)) (y : Y) (hy : y∉D u) :
    ((univ : Finset (D v)).filter fun i => occupied D label u f (label v i) y).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨a,_,ha⟩ := (mem_filter.mp hi).2
  exact hy (ha ▸ (f a).property)

lemma delta_cap (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (u : Fin n)
    (f : Equiv.Perm (D u)) (B : ℝ) (hB : 0 ≤ B)
    (cap : ∀ v k, (LeafLabels.count (label v) k : ℝ) ≤ B)
    (t : (Fin n × K) ⊕ (Fin n × Y)) : 0 ≤ delta D label u f t ∧ delta D label u f t ≤ B := by
  rcases t with ⟨v,k⟩ | ⟨v,y⟩
  · by_cases h : u=v
    · simp [delta,h,hB]
    · simp only [delta,h,ite_false,row_transfer]
      exact ⟨Nat.cast_nonneg _,(by exact_mod_cast LeafMeans.row_cap (label u) k _ f :
        (LeafMeans.row_loss (label u) k _ f:ℝ) ≤ _).trans (cap u k)⟩
  · by_cases hv : y∈D v
    · simp only [delta,hv,ite_true]
      by_cases hu : y∈D u
      · rw [column_value D label u v f y hu]
        exact ⟨Nat.cast_nonneg _,cap _ _⟩
      · rw [column_absent D label u v f y hu]
        simpa using hB
    · simp [delta,hv,hB]

end LeafHosts

namespace LeafHosts
open Finset
open scoped Classical
variable {n : ℕ} [NeZero n] {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq Y]

lemma intersection_card (D E : Finset Y) :
    ((univ : Finset D).filter fun i => i.val∈E).card = (D∩E).card := by
  apply card_bij (fun z _ => z.val)
  · intro z hz
    exact mem_inter.mpr ⟨z.property,(mem_filter.mp hz).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨d,e⟩ := mem_inter.mp hy
    exact ⟨⟨y,d⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩

theorem step_mean (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (A : K → Finset Y)
    (u : Fin n) (P : Finset (Equiv.Perm (D u))) (q overlap : ℝ) (hq : 0 ≤ q) (ho : 0 ≤ overlap)
    (pairBound : ∀ v, u≠v → ((D u∩D v).card:ℝ) ≤ overlap)
    (marg : ∀ i j : D u, ((P.filter fun f => f i=j).card:ℝ) ≤ q*(P.card:ℝ))
    (ok : ∀ f ∈ P, ∀ i, (f i).val∈A (label u i))
    (t : (Fin n × K) ⊕ (Fin n × Y)) :
    ∑ f ∈ P, delta D label u f t ≤ (P.card:ℝ)*
      LeafExposure.credit D A (fun v k => (LeafLabels.count (label v) k:ℝ)) q overlap u t := by
  classical
  let w (v : Fin n) (k : K) : ℝ := LeafLabels.count (label v) k
  have nn (v k) : 0 ≤ w v k := Nat.cast_nonneg _
  rcases t with ⟨v,k⟩ | ⟨v,y⟩
  · by_cases eq : u=v
    · simp only [delta,eq,ite_true,sum_const_zero,LeafExposure.credit]
      positivity
    · let W := (univ : Finset (D u)).filter fun i => i.val∈D v
      have cardW : (W.card:ℝ) ≤ overlap := by rw [show W.card=(D u∩D v).card from intersection_card ..]; exact pairBound v eq
      have localBound := LeafMeans.row_mean P (label u) k W q
        (fun i j => by convert marg i j using 2 <;> congr!)
      simp only [delta,eq,ite_false,row_transfer,LeafExposure.credit]
      change (∑ f ∈ P, (LeafMeans.row_loss (label u) k W f:ℝ)) ≤ (P.card:ℝ)*(q*overlap*w u k)
      change _ ≤ q*(P.card:ℝ)*w u k*(W.card:ℝ) at localBound
      calc
        _ ≤ _ := localBound
        _ ≤ q*(P.card:ℝ)*w u k*overlap := mul_le_mul_of_nonneg_left cardW (by
          have := nn u k
          positivity)
        _ = _ := by ring
  · by_cases hv : y∈D v
    · by_cases hu : y∈D u
      · let z : D u := ⟨y,hu⟩
        have colmean := LeafMeans.column_mean P (label u) z (fun k (j : D u) => j.val∈A k) (w v)
          (nn v) q (fun i j => by convert marg i j using 2 <;> congr!) ok
        have byColor : (∑ i:D u, if y∈A (label u i) then w v (label u i) else 0) =
              ∑ k, if y∈A k then w u k*w v k else 0 := by
          calc
            _ = ∑ k, w u k*(if y∈A k then w v k else 0) :=
              LeafLabels.by_label (label u) (fun k => if y∈A k then w v k else 0)
            _ = _ := by apply sum_congr rfl; intro k _; split <;> simp_all
        have cm : (∑ f ∈ P, w v (label u (f.symm z))) ≤ q*(P.card:ℝ)*
          (∑ i:D u, if y∈A (label u i) then w v (label u i) else 0) := by
          convert colmean using 2 <;> congr!
        rw [byColor] at cm
        simp only [delta,hv,hu,ite_true,true_and,LeafExposure.credit]
        have vals (f : Equiv.Perm (D u)) :
            (((univ : Finset (D v)).filter fun i => occupied D label u f (label v i) y).card:ℝ)
              = w v (label u (f.symm z)) := by
          exact congrArg (fun a:ℕ => (a:ℝ)) (column_value D label u v f y hu)
        simp_rw [vals]
        calc
          _ ≤ _ := cm
          _ = _ := by change q*(P.card:ℝ)*_ = (P.card:ℝ)*(q*_); ring
      · simp only [delta,LeafExposure.credit,hv,hu,true_and,ite_true,ite_false,mul_zero]
        have emptyVal (f : Equiv.Perm (D u)) :
            (((univ : Finset (D v)).filter fun i => occupied D label u f (label v i) y).card:ℝ) = 0 := by
          exact_mod_cast column_absent D label u v f y hu
        simp_rw [emptyVal]
        simp
    · simp [delta,LeafExposure.credit,hv]

end LeafHosts

namespace LeafHistory
open Finset LeafHosts
open scoped Classical
variable {n : ℕ} [NeZero n] {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq Y]

abbrev State (D : Fin n → Finset Y) := (u : Fin n) → Equiv.Perm (D u)

def used (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (h : ℕ) (s : State D) (k:K) (y:Y) : Prop :=
  ∃ i ∈ range h, occupied D label (index n i) (s (index n i)) k y

def legal (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (A : K → Finset Y)
    (h : ℕ) (s : State D) : Prop :=
  ∀ j ∈ range h, ∀ i : D (index n j), ((s (index n j)) i).val ∈ A (label _ i) ∧
    ¬used D label j s (label _ i) ((s (index n j)) i).val

noncomputable def loads (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K)
    (h : ℕ) (s : State D) (t : (Fin n×K) ⊕ (Fin n×Y)) :=
  ∑ i ∈ range h, delta D label (index n i) (s (index n i)) t

lemma index_ne {j h : ℕ} (hj : j<h) (hn : h<n) : index n j ≠ index n h := by
  intro eq
  have e := congrArg Fin.val eq
  rw [index_val (hj.trans hn),index_val hn] at e
  omega

lemma used_update (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K)
    {j h : ℕ} (hj : j≤h) (hn : h<n) (s : State D) (f : Equiv.Perm (D (index n h))) (k:K) (y:Y) :
    used D label j (Function.update s (index n h) f) k y ↔ used D label j s k y := by
  constructor <;> rintro ⟨i,hi,occ⟩ <;> refine ⟨i,hi,?_⟩
  · simpa [Function.update_of_ne (index_ne ((mem_range.mp hi).trans_le hj) hn)] using occ
  · simpa [Function.update_of_ne (index_ne ((mem_range.mp hi).trans_le hj) hn)] using occ

lemma extend (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (A : K → Finset Y)
    {h : ℕ} (hn : h<n) {s : State D} (good : legal D label A h s)
    {f : Equiv.Perm (D (index n h))}
    (hf : f ∈ LeafColors.choices (D (index n h)) (label _) A (used D label h s)) :
    legal D label A (h+1) (Function.update s (index n h) f) := by
  intro j hj i
  by_cases eq : j=h
  · subst j
    rw [Function.update_self,used_update D label le_rfl hn]
    exact LeafColors.valid hf i
  · have less : j<h := by have := mem_range.mp hj; omega
    rw [Function.update_of_ne (index_ne less hn),used_update D label less.le hn]
    exact good j (mem_range.mpr less) i

lemma one_more (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) {h : ℕ} (hn : h<n)
    (s : State D) (f : Equiv.Perm (D (index n h))) (t : (Fin n×K) ⊕ (Fin n×Y)) :
    loads D label (h+1) (Function.update s (index n h) f) t-loads D label h s t =
      delta D label (index n h) f t := by
  simp only [loads,sum_range_succ,Function.update_self]
  have same : (∑ i ∈ range h, delta D label (index n i) ((Function.update s (index n h) f) (index n i)) t) =
    ∑ i ∈ range h, delta D label (index n i) (s (index n i)) t := by
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (index_ne (mem_range.mp hi) hn)]
  rw [same]
  ring

lemma covered {U V : Type*} (points : Finset U) (past : Finset V) (test : V → U → Prop) :
    ((points.filter fun p => ∃ v ∈ past, test v p).card:ℝ) ≤
      ∑ v ∈ past, ((points.filter fun p => test v p).card:ℝ) := by
  classical
  have sub : (points.filter fun p => ∃ v ∈ past, test v p) ⊆
      past.biUnion (fun v => points.filter fun p => test v p) := by
    intro p hp
    obtain ⟨hm,v,hv,hvp⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hm,hvp⟩⟩
  have bound := (card_le_card sub).trans (card_biUnion_le ..)
  exact_mod_cast bound

lemma row_damage (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) {h : ℕ} (hn : h<n)
    (s : State D) (k : K) :
    ((((univ : Finset (D (index n h))).filter fun y => used D label h s k y.val).card):ℝ) ≤
      loads D label h s (.inl (index n h,k)) := by
  let v := index n h
  let test (i : ℕ) (y : D v) := occupied D label (index n i) (s (index n i)) k y.val
  calc
    ((((univ : Finset (D (index n h))).filter fun y => used D label h s k y.val).card):ℝ) ≤
        ∑ j ∈ range h, (((univ : Finset (D v)).filter fun y => test j y).card:ℝ) := by
      convert covered (univ : Finset (D v)) (range h) test using 2 <;> congr!
    _ = loads D label h s (.inl (v,k)) := by
      unfold loads
      apply sum_congr rfl
      intro j hj
      simp only [delta,v,test,index_ne (mem_range.mp hj) hn,ite_false]

lemma column_damage (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (h : ℕ)
    (s : State D) (y : D (index n h)) :
    ((((univ : Finset (D (index n h))).filter fun i => used D label h s (label _ i) y.val).card):ℝ) ≤
      loads D label h s (.inr (index n h,y.val)) := by
  let v := index n h
  let test (j:ℕ) (i:D v) := occupied D label (index n j) (s (index n j)) (label v i) y.val
  calc
    ((((univ : Finset (D (index n h))).filter fun i => used D label h s (label _ i) y.val).card):ℝ) ≤
        ∑ j ∈ range h, (((univ : Finset (D v)).filter fun i => test j i).card:ℝ) := by
      convert covered (univ : Finset (D v)) (range h) test using 2 <;> congr!
    _ = loads D label h s (.inr (v,y.val)) := by
      unfold loads
      apply sum_congr rfl
      intro j _
      simp only [delta,v,test,y.property,ite_true]

end LeafHistory

namespace LeafSchedule
open Finset Real LeafHosts LeafHistory
open scoped Classical
variable {n : ℕ} [NeZero n] {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq Y]

lemma index_self (u : Fin n) : index n u.val=u := Fin.ext (index_val u.isLt)

lemma partial_sum (a : Fin n → ℝ) (nn : ∀ u, 0 ≤ a u) {h : ℕ} (hn : h≤n) :
    ∑ j ∈ range h, a (index n j) ≤ ∑ u, a u := by
  calc
    _ ≤ ∑ j ∈ range n, a (index n j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun j _ _ => nn _)
    _ = ∑ u : Fin n, a (index n u.val) := (Fin.sum_univ_eq_sum_range (fun j => a (index n j)) n).symm
    _ = ∑ u, a u := by simp [index_self]

theorem allocate (D : Fin n → Finset Y) (label : (u:Fin n) → D u → K) (A : K → Finset Y)
    (q overlap guest incoming row B budget : ℝ) (hq : 0 ≤ q) (ho : 0 ≤ overlap)
    (hi : 0 ≤ incoming) (hr : 0 ≤ row) (hB : 0 < B)
    (pairBound : ∀ u v, u≠v → ((D u∩D v).card:ℝ) ≤ overlap)
    (cap : ∀ u k, (LeafLabels.count (label u) k:ℝ) ≤ B)
    (guests : ∀ k, ∑ u, (LeafLabels.count (label u) k:ℝ) ≤ guest)
    (available : ∀ v y, y∈D v →
      (∑ k, if y∈A k then (LeafLabels.count (label v) k:ℝ) else 0) ≤ row)
    (incomingBound : ∀ k y, y∈A k →
      (∑ u, if y∈D u then (LeafLabels.count (label u) k:ℝ) else 0) ≤ incoming)
    (room : 2*max (q*overlap*guest) (q*incoming*row)+B*log (Fintype.card ((Fin n×K) ⊕ (Fin n×Y)):ℝ) ≤ budget)
    (uniform : ∀ u (used : K → Y → Prop),
      (∀ k, (((univ : Finset (D u)).filter fun y => used k y.val).card:ℝ) ≤ budget) →
      (∀ y:D u, (((univ : Finset (D u)).filter fun i => used (label u i) y.val).card:ℝ) ≤ budget) →
      let P := LeafColors.choices (D u) (label u) A used
      P.Nonempty ∧ ∀ i j:D u, ((P.filter fun f => f i=j).card:ℝ) ≤ q*(P.card:ℝ)) :
    ∃ s : LeafHistory.State D, (∀ u i, (s u i).val∈A (label u i)) ∧
      ∀ u v, u.val<v.val → ∀ i j, label u i=label v j → (s u i).val≠(s v j).val := by
  classical
  let T := (Fin n×K) ⊕ (Fin n×Y)
  let all := (univ : Finset T)
  let w (v : Fin n) (k:K) : ℝ := LeafLabels.count (label v) k
  let charge (u:Fin n) (t:T) := LeafExposure.credit D A w q overlap u t
  let pay (j : ℕ) (t:T) := charge (index n j) t
  let opts (h : ℕ) (s : LeafHistory.State D) :=
    LeafColors.choices (D (index n h)) (label _) A (LeafHistory.used D label h s)
  let update (h:ℕ) (s:LeafHistory.State D) (f:Equiv.Perm (D (index n h))) := Function.update s (index n h) f
  let start : LeafHistory.State D := fun u => Equiv.refl (D u)
  have positive (u t) : 0 ≤ charge u t := LeafExposure.credit_nonneg D A w hq ho
    (fun _ _ => Nat.cast_nonneg _) u t
  have total (t:T) : ∑ u, charge u t ≤ max (q*overlap*guest) (q*incoming*row) :=
    LeafExposure.total D A w hq ho (fun _ _ => Nat.cast_nonneg _) guests
      (fun v y hy => by convert available v y hy using 2 <;> congr!)
      (fun k y hy => by convert incomingBound k y hy using 2 <;> congr!) hi hr t
  have run : ∃ s : LeafHistory.State D, LeafHistory.legal D label A n s ∧ ∀ t ∈ all,
      LeafHistory.loads D label n s t ≤ 2*(∑ j ∈ range n, pay j t)+B*log (all.card:ℝ) := by
    refine LeafStages.select (fun h => Equiv.Perm (D (index n h))) all n B hB pay
      (LeafHistory.loads D label) (LeafHistory.legal D label A) opts update start ?_ ?_ ?_
    · intro i h
      simp at h
    · intro t _
      simp [LeafHistory.loads]
    · intro h hn s leg control
      have bound (t:T) : LeafHistory.loads D label h s t ≤ budget := by
        have hpartial := (partial_sum (fun u => charge u t) (fun u => positive u t) hn.le).trans (total t)
        have usedBound := control t (mem_univ _)
        change (∑ j ∈ range h, pay j t) ≤ _ at hpartial
        have eq : all.card=Fintype.card ((Fin n×K) ⊕ (Fin n×Y)) := card_univ
        rw [eq] at usedBound
        linarith only [usedBound,hpartial,room]
      let v := index n h
      obtain ⟨ne,marg⟩ := uniform v (LeafHistory.used D label h s)
        (fun k => (LeafHistory.row_damage D label hn s k).trans (bound (.inl (v,k))))
        (fun y => (LeafHistory.column_damage D label h s y).trans (bound (.inr (v,y.val))))
      refine ⟨ne,fun f hf => LeafHistory.extend D label A hn leg hf,?_,?_⟩
      · intro t _ f _
        rw [LeafHistory.one_more D label hn]
        exact LeafHosts.delta_cap D label _ f B hB.le cap t
      · intro t _
        have e := LeafHosts.step_mean D label A v (opts h s) q overlap hq ho (pairBound v)
          marg (fun f hf i => (LeafColors.valid hf i).1) t
        dsimp only [update]
        simp_rw [LeafHistory.one_more D label hn]
        exact e
  obtain ⟨s,legal,_⟩ := run
  have allowed (v : Fin n) (i:D v) : (s v i).val∈A (label v i) ∧
      ¬ LeafHistory.used D label v.val s (label v i) (s v i).val := by
    have h := legal v.val (mem_range.mpr v.isLt)
    rw [index_self] at h
    exact h i
  refine ⟨s,fun u i => (allowed u i).1,?_⟩
  intro u v huv i j color same
  apply (allowed v j).2
  refine ⟨u.val,mem_range.mpr huv,?_⟩
  rw [index_self]
  exact ⟨i,color,same⟩

end LeafSchedule

namespace LeafParameters
open Real

lemma nearly {p μ m M x : ℝ} (hp : 0 ≤ p) (hp4 : p ≤ 1/4) (hμ : 0 ≤ μ) (hm : 0 ≤ m)
    (host : |M-m| ≤ p*m) (count : |x-μ*m| ≤ p*(μ*m)) :
    (1-4*p)*μ*M ≤ x ∧ x ≤ (1+4*p)*μ*M := by
  obtain ⟨hl,hh⟩ := abs_le.mp host
  obtain ⟨cl,ch⟩ := abs_le.mp count
  have hLo : (1-p)*m ≤ M := by linarith
  have hHi : M ≤ (1+p)*m := by linarith
  have fLo : 0 ≤ (1-4*p)*μ := mul_nonneg (by linarith) hμ
  have fHi : 0 ≤ (1+4*p)*μ := by positivity
  have z := mul_nonneg hμ hm
  have g1 : (1-4*p)*(1+p) ≤ 1-p := by nlinarith only [hp,sq_nonneg p]
  have g2 : 1+p ≤ (1+4*p)*(1-p) := by nlinarith only [mul_nonneg hp (by linarith : 0 ≤ 2-4*p)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hHi fLo,mul_le_mul_of_nonneg_right g1 z,cl]
  · nlinarith only [mul_le_mul_of_nonneg_left hLo fHi,mul_le_mul_of_nonneg_right g2 z,ch]

lemma power_small {μ : ℝ} (hm : 0 ≤ μ) (h1 : μ ≤ 1) {u v : ℕ} (hvu : v≤u) :
    μ^u ≤ μ^v := pow_le_pow_of_le_one hm h1 hvu

lemma host_bounds {p m M : ℝ} (hp : 0 ≤ p) (hp4 : p ≤ 1/4) (hm : 0 ≤ m)
    (host : |M-m| ≤ p*m) : m/2 ≤ M ∧ M ≤ 2*m := by
  obtain ⟨lo,hi⟩ := abs_le.mp host
  have q := mul_le_mul_of_nonneg_right hp4 hm
  constructor <;> linarith

theorem local_bounds {μ p N M B : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hp : 0 < p)
    (smallp : p ≤ μ^4/10000000000) (hN : 0 ≤ N) (scale : 1600 ≤ μ^2*p*N)
    (bigM : p*N/4 ≤ M) (hB : B ≤ μ^6*p*N/10000000000000000) :
    let r := ⌊μ*M/200⌋₊
    0 < r ∧ 100 ≤ μ^2*M ∧ (r:ℝ) ≤ μ*M/100 ∧ 4*p ≤ 1/200 ∧
      3*(4*p)*M ≤ (1/200:ℝ)^2/2*(r:ℝ) ∧
      B*M^2 ≤ (1/200:ℝ)^2/2*μ^2*(r:ℝ)^3 ∧
      μ^2*p*N/400000 ≤ μ*(r:ℝ)/200 ∧
      2 ≤ (8/(μ*p*N))*μ*M := by
  let r := ⌊μ*M/200⌋₊
  dsimp only
  have hpn : 0 < p*N := by
    by_contra! h
    have e := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg μ) h
    nlinarith only [e,scale]
  have m0 : 0 ≤ M := (div_nonneg hpn.le (by norm_num)).trans bigM
  have square : 400 ≤ μ^2*M := by
    have := mul_le_mul_of_nonneg_left bigM (sq_nonneg μ)
    nlinarith only [this,scale]
  have p41 : μ^4 ≤ 1 := by simpa using power_small hμ.le hμ1 (by decide : 0≤4)
  have p4μ : μ^4 ≤ μ := by simpa using power_small hμ.le hμ1 (by decide : 1≤4)
  have μ2 : μ^2 ≤ μ := by simpa using power_small hμ.le hμ1 (by decide : 1≤2)
  have large : 400 ≤ μ*M := square.trans (mul_le_mul_of_nonneg_right μ2 m0)
  have low : μ*M/400 ≤ (r:ℝ) := by
    have near : μ*M/200 < (r:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have high : (r:ℝ) ≤ μ*M/200 := Nat.floor_le (by positivity)
  have posr : 0 < r := by exact_mod_cast (show (0:ℝ) < (r:ℝ) by linarith)
  have little : 12*p ≤ μ/32000000 := by linarith only [smallp,p4μ,hμ.le]
  have c1 := mul_le_mul_of_nonneg_right little m0
  have μ6 : μ^6 ≤ μ^5 := power_small hμ.le hμ1 (by decide)
  have pN : p*N ≤ 4*M := by linarith
  have b1 := mul_le_mul_of_nonneg_left pN (by positivity : 0 ≤ μ^6)
  have b2 := mul_le_mul_of_nonneg_right μ6 m0
  have hb : B ≤ 4/10000000000000000*μ^5*M := by nlinarith only [hB,b1,b2]
  have b3 := mul_le_mul_of_nonneg_right hb (sq_nonneg M)
  have lower3 : (μ*M/400)^3 ≤ (r:ℝ)^3 := by gcongr
  have b4 := mul_le_mul_of_nonneg_left lower3 (by positivity : 0 ≤ (1/200:ℝ)^2/2*μ^2)
  have μ5M3 : 0 ≤ μ^5*M^3 := by positivity
  have b5 := mul_le_mul_of_nonneg_left pN (sq_nonneg μ)
  have b6 := mul_le_mul_of_nonneg_left low hμ.le
  have denom : 0 < μ*p*N := by nlinarith only [mul_pos hμ hpn]
  refine ⟨posr,by linarith,by linarith,by linarith only [smallp,p41],by linarith only [c1,low],
    by nlinarith only [b3,b4,μ5M3],?_,?_⟩
  · have nonneg : 0 ≤ μ^2*M := by positivity
    nlinarith only [b5,b6,nonneg]
  · rw [show (8/(μ*p*N))*μ*M = (8*μ*M)/(μ*p*N) by ring,le_div_iff₀ denom]
    nlinarith only [mul_le_mul_of_nonneg_left pN hμ.le]

lemma logarithms (n : ℕ) (hn : 4 ≤ n) : 1 ≤ log (n:ℝ) ∧ log (2*(n:ℝ)^2) ≤ 3*log (n:ℝ) := by
  have four : (4:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  constructor
  · apply (le_log_iff_exp_le pos).2
    exact Real.exp_one_lt_three.le.trans (by linarith)
  · have two : log 2 ≤ log (n:ℝ) := Real.log_le_log (by norm_num) (by linarith)
    rw [log_mul (by norm_num) (pow_ne_zero _ pos.ne'),log_pow]
    push_cast
    linarith

end LeafParameters

namespace LeafRoom
open Real
open scoped Classical

lemma count_indices (n : ℕ) :
    Fintype.card (Set.Icc 2 n) ≤ n := by
  let encode (k : Set.Icc 2 n) : Fin n := ⟨k.val-1,by have := k.property.1; have := k.property.2; omega⟩
  have inj : Function.Injective encode := by
    intro k l h
    have d := congrArg Fin.val h
    change k.val-1=l.val-1 at d
    apply Subtype.ext
    have := k.property.1
    have := l.property.1
    omega
  simpa using Fintype.card_le_of_injective encode inj

theorem room (n : ℕ) (hn : 4 ≤ n) {μ p : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hp : 0 < p)
    (little : p ≤ μ^4/10000000000) :
    let N : ℝ := n
    let q := 8/(μ*p*N)
    let B := (μ^6*p/10000000000000000)*N/log N
    2*max (q*(2*p^2*N)*(p*N/μ)) (q*(10*p^2*N/μ)*(μ*p*N))+
      B*log (Fintype.card ((Fin n×Set.Icc 2 n) ⊕ (Fin n×Fin n)):ℝ) ≤ μ^2*p*N/400000 := by
  let N : ℝ := n
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  have nn : (0:ℝ) < n := hN
  have cs := count_indices n
  have cN : (Fintype.card (Set.Icc 2 n):ℝ) ≤ N := by dsimp [N]; exact_mod_cast cs
  have logs := LeafParameters.logarithms n hn
  change 1 ≤ log N ∧ log (2*N^2) ≤ 3*log N at logs
  have logN : 0 < log N := by linarith only [logs.1]
  have cardinal : log (Fintype.card ((Fin n×Set.Icc 2 n) ⊕ (Fin n×Fin n)):ℝ) ≤ 3*log N := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul]
    apply le_trans _ logs.2
    apply log_le_log (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left cN hN.le]
  have bpos : 0 ≤ (μ^6*p/10000000000000000)*N/log N := by positivity
  have cost := mul_le_mul_of_nonneg_left cardinal bpos
  have logcancel : ((μ^6*p/10000000000000000)*N/log N)*(3*log N)=3*μ^6*p*N/10000000000000000 := by
    field_simp
  rw [logcancel] at cost
  have term1 : (8/(μ*p*N))*(2*p^2*N)*(p*N/μ)=16*p^2*N/μ^2 := by field_simp; ring
  have term2 : (8/(μ*p*N))*(10*p^2*N/μ)*(μ*p*N)=80*p^2*N/μ := by field_simp; ring
  have second : 80*p^2*N/μ ≤ 80*p^2*N/μ^2 := by
    apply (div_le_div_iff₀ hμ (sq_pos_of_pos hμ)).2
    have t := mul_le_mul_of_nonneg_left hμ1 (by positivity : 0 ≤ 80*p^2*N*μ)
    nlinarith only [t]
  have both : max (16*p^2*N/μ^2) (80*p^2*N/μ) ≤ 80*p^2*N/μ^2 :=
    max_le (div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg (sq_nonneg p) hN.le]) (sq_nonneg μ)) second
  have small : 80*p^2*N/μ^2 ≤ 80*μ^2*p*N/10000000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hμ)).2
    have z := mul_le_mul_of_nonneg_right little (by positivity : 0 ≤ 80*p*N)
    nlinarith only [z]
  have mu6 : μ^6 ≤ μ^2 := LeafParameters.power_small hμ.le hμ1 (by decide)
  have tail := mul_le_mul_of_nonneg_right mu6 (by positivity : 0 ≤ p*N)
  have posq : 0 ≤ μ^2*p*N := by positivity
  dsimp only
  change 2*max ((8/(μ*p*N))*(2*p^2*N)*(p*N/μ)) ((8/(μ*p*N))*(10*p^2*N/μ)*(μ*p*N))+
    ((μ^6*p/10000000000000000)*N/log N)*log _ ≤ μ^2*p*N/400000
  rw [term1,term2]
  nlinarith only [both.trans small,cost,tail,posq]
end LeafRoom

namespace LeafBridge
open Finset
open scoped Classical
variable {K V Y : Type*} {L : K → Type*}

abbrev Slots (host : (k : K) → L k → V) (u : V) := (k:K) × {a:L k // host k a=u}

def sigma_color (G : K → Type*) (k:K) : {t : Sigma G // t.1=k} ≃ G k where
  toFun t := t.property ▸ t.val.2
  invFun a := ⟨⟨k,a⟩,rfl⟩
  left_inv := by rintro ⟨⟨l,a⟩,h⟩; cases h; rfl
  right_inv _ := rfl

variable [Fintype K] [∀ k, Fintype (L k)] [DecidableEq V]

noncomputable def slots_equiv (host : (k:K) → L k → V) (D : V → Finset Y)
    (bal : ∀ u, ∑ k, Nat.card {a:L k // host k a=u} = (D u).card) (u : V) :
    Slots host u ≃ D u := by
  classical
  apply Fintype.equivOfCardEq
  simpa [Slots,Fintype.card_sigma,Nat.card_eq_fintype_card] using bal u

theorem card_color (host : (k:K) → L k → V) (D : V → Finset Y)
    (e : (u:V) → Slots host u ≃ D u) (u : V) (k:K) :
    LeafLabels.count (fun t : D u => ((e u).symm t).1) k = Nat.card {a:L k // host k a=u} := by
  classical
  let fiber := {z : D u // ((e u).symm z).1=k}
  let transfer := Equiv.subtypeEquiv (e u).symm (p := fun z : D u => ((e u).symm z).1=k)
    (q := fun t : Slots host u => t.1=k) (fun _ => Iff.rfl)
  calc
    _ = Fintype.card fiber := by simp [fiber,LeafLabels.count,Fintype.card_subtype]
    _ = Fintype.card {a:L k // host k a=u} :=
      Fintype.card_congr (transfer.trans (sigma_color (fun i => {a:L i // host i a=u}) k))
    _ = _ := Nat.card_eq_fintype_card.symm

theorem assemble {n : ℕ} (host : (k:K) → L k → Fin n) (D : Fin n → Finset Y) (A : K → Finset Y)
    (e : (u:Fin n) → Slots host u ≃ D u) (s : (u:Fin n) → Equiv.Perm (D u))
    (allowed : ∀ u (i:D u), (s u i).val∈A (((e u).symm i).1))
    (apart : ∀ u v:Fin n, u.val<v.val → ∀ (i:D u) (j:D v), ((e u).symm i).1=((e v).symm j).1 →
      (s u i).val≠(s v j).val) :
    ∃ g : (k:K) → L k ↪ Y,
      (∀ k x, g k x∈D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x=host l y → g k x=g l y → k=l := by
  classical
  let target (k:K) (x:L k) : Y := (s (host k x) (e (host k x) ⟨k,⟨x,rfl⟩⟩)).val
  have at_host (u : Fin n) (k:K) (x:L k) (h : host k x=u) :
      target k x=(s u (e u ⟨k,⟨x,h⟩⟩)).val := by subst u; rfl
  have inject_slot (u:Fin n) (a b:Slots host u) (he : (s u (e u a)).val=(s u (e u b)).val) : a=b :=
    (e u).injective ((s u).injective (Subtype.ext he))
  have different (k l : K) (x:L k) (y:L l) (hl : (host k x).val < (host l y).val) (kl : k=l) :
      target k x≠target l y := by
    apply apart _ _ hl (e _ ⟨k,⟨x,rfl⟩⟩) (e _ ⟨l,⟨y,rfl⟩⟩)
    simpa only [Equiv.symm_apply_apply] using kl
  have inj (k:K) : Function.Injective (target k) := by
    intro x y eq
    by_cases hh : host k x=host k y
    · rw [at_host (host k x) k x rfl,at_host (host k x) k y hh.symm] at eq
      have slots := inject_slot _ _ _ eq
      have same : (⟨x,rfl⟩ : {a:L k // host k a=host k x}) = ⟨y,hh.symm⟩ :=
        eq_of_heq (Sigma.mk.inj slots).2
      exact congrArg Subtype.val same
    · rcases lt_or_gt_of_ne hh with h | h
      · exact (different k k x y h rfl eq).elim
      · exact (different k k y x h rfl eq.symm).elim
  refine ⟨fun k => ⟨target k,inj k⟩,?_,?_⟩
  · intro k x
    have h := allowed (host k x) (e (host k x) ⟨k,⟨x,rfl⟩⟩)
    simp only [Equiv.symm_apply_apply] at h
    exact mem_inter.mpr ⟨(s (host k x) (e (host k x) ⟨k,⟨x,rfl⟩⟩)).property,h⟩
  · intro k l x y hh eq
    change target k x=target l y at eq
    rw [at_host (host k x) k x rfl,at_host (host k x) l y hh.symm] at eq
    exact congrArg Sigma.fst (inject_slot _ _ _ eq)

end LeafBridge

open Finset Filter Real
open scoped Classical

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1.H2 := by
  classical
  intro μ hμ hμ1
  refine ⟨μ^4/10000000000, by positivity, ?_⟩
  intro p hpq
  obtain ⟨hp,little⟩ := hpq
  have μ4 : μ^4 ≤ 1 := by simpa using LeafParameters.power_small hμ.le hμ1 (by decide : 0≤4)
  have hp4 : p ≤ 1/4 := by linarith only [little.le,μ4]
  let d := μ^6*p/10000000000000000
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d,hd, Filter.eventually_atTop.2 ⟨max 4 ⌈1600/(μ^2*p)⌉₊,?_⟩⟩
  intro n hn
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have np : 0 < n := by omega
  have : NeZero n := ⟨np.ne'⟩
  let N : ℝ := n
  have hN : 0 < N := by dsimp [N]; exact_mod_cast np
  have large : 1600 ≤ μ^2*p*N := by
    have ceilLe : ⌈1600/(μ^2*p)⌉₊ ≤ n := (le_max_right _ _).trans hn
    have rl : (⌈1600/(μ^2*p)⌉₊:ℝ) ≤ N := by dsimp [N]; exact_mod_cast ceilLe
    have raw := (div_le_iff₀ (by positivity : 0 < μ^2*p)).mp ((Nat.le_ceil _).trans rl)
    nlinarith only [raw]
  intro S C host D A weights
  let L (k:S) := {v:Fin k // v∉C k}
  let w (u:Fin n) (k:S) := Nat.card {x:L k // host k x=u}
  let m := p*N/2
  let B := d*N/log N
  let budget := μ^2*p*N/400000
  let Q := 8/(μ*p*N)
  have hg : 0 ≤ 4*p := by positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hM0 : 0 ≤ m := by dsimp [m]; positivity
  have logs := LeafParameters.logarithms n hn4
  change 1 ≤ log N ∧ _ at logs
  have lg : 0 < log N := by linarith only [logs.1]
  have hB : 0 < B := by dsimp [B]; positivity
  have Bupper : B ≤ μ^6*p*N/10000000000000000 := by
    change d*N/log N ≤ _
    have denom := mul_le_mul_of_nonneg_left logs.1 (by positivity : 0 ≤ d*N)
    apply (div_le_iff₀ lg).2
    dsimp [d] at denom ⊢
    nlinarith only [denom]
  rintro ⟨balance,nearD,weightCap,rows,cols,codegrees,pairs,guestMass,inMass⟩
  let e := LeafBridge.slots_equiv host D balance
  let label (u:Fin n) (z:D u) : S := ((e u).symm z).1
  have counts (u:Fin n) (k:S) : LeafLabels.count (label u) k=w u k :=
    LeafBridge.card_color host D e u k
  have cap (u:Fin n) (k:S) : (LeafLabels.count (label u) k:ℝ) ≤ B := by
    rw [counts]
    exact weightCap u k
  have guests (k:S) : ∑ u, (LeafLabels.count (label u) k:ℝ) ≤ p*N/μ := by
    simp_rw [counts]
    exact guestMass k
  have incoming (k:S) (y:Fin n) (hy:y∈A k) :
      (∑ u, if y∈D u then (LeafLabels.count (label u) k:ℝ) else 0) ≤ 10*p^2*N/μ := by
    simp_rw [counts]
    convert inMass k y hy using 2
  have column (u:Fin n) (y:Fin n) (hy:y∈D u) :
      |(∑ k, if y∈A k then (LeafLabels.count (label u) k:ℝ) else 0)-μ*m| ≤ p*(μ*m) := by
    simp_rw [counts]
    convert cols u y hy using 2
  have available (u:Fin n) (y:Fin n) (hy:y∈D u) :
      (∑ k, if y∈A k then (LeafLabels.count (label u) k:ℝ) else 0) ≤ μ*p*N := by
    have upper := (abs_le.mp (column u y hy)).2
    have hpm := mul_le_mul_of_nonneg_right (show p ≤ 1 by linarith only [hp4])
      (by positivity : 0 ≤ μ*m)
    dsimp [m] at upper hpm
    nlinarith only [upper,hpm]
  have room := LeafRoom.room n hn4 hμ hμ1 hp little.le
  have uniform (u:Fin n) (used:S → Fin n → Prop)
      (dr : ∀ k, (((univ : Finset (D u)).filter fun y => used k y.val).card:ℝ) ≤ budget)
      (dc : ∀ y:D u, (((univ : Finset (D u)).filter fun i => used (label u i) y.val).card:ℝ) ≤ budget) :
      let P := LeafColors.choices (D u) (label u) A used
      P.Nonempty ∧ ∀ i j:D u, ((P.filter fun f => f i=j).card:ℝ) ≤ Q*(P.card:ℝ) := by
    let M : ℝ := (D u).card
    have nearM : |M-m| ≤ p*m := nearD u
    have bigM : p*N/4 ≤ M := by
      have h := (LeafParameters.host_bounds hp.le hp4 hM0 nearM).1
      dsimp [m] at h
      linarith
    let r := ⌊μ*M/200⌋₊
    obtain ⟨rpos,many,small,gmax,lin,exc,damage,qok⟩ :=
      LeafParameters.local_bounds hμ hμ1 hp little.le hN.le large bigM Bupper
    apply LeafColors.distribution (D u) (label u) A used r μ (4*p) B Q hμ hμ1 hg gmax rpos many small
    · intro k hk
      rw [counts] at hk
      exact LeafParameters.nearly hp.le hp4 hμ.le hM0 nearM (rows u k hk)
    · intro y hy
      have h := LeafParameters.nearly hp.le hp4 hμ.le hM0 nearM (column u y hy)
      convert h using 2
    · intro k l hkl hk hl
      rw [counts] at hk hl
      exact (LeafParameters.nearly hp.le hp4 (sq_nonneg μ) hM0 nearM (codegrees u k l hkl hk hl)).2
    · exact cap u
    · exact lin
    · exact exc
    · intro k
      exact (dr k).trans damage
    · intro j
      exact (dc j).trans damage
    · exact qok
  obtain ⟨perm,allowed,apart⟩ := LeafSchedule.allocate D label A Q (2*p^2*N) (p*N/μ)
    (10*p^2*N/μ) (μ*p*N) B budget hQ (by positivity) (by positivity) (by positivity) hB
    pairs cap guests (fun u y hy => by convert available u y hy using 2)
    (fun k y hy => by convert incoming k y hy using 2) room uniform
  obtain ⟨g,members,sep⟩ := LeafBridge.assemble host D A e perm allowed apart
  refine ⟨g,?_,sep⟩
  intro k x
  simpa only [Finset.mem_inter] using members k x
