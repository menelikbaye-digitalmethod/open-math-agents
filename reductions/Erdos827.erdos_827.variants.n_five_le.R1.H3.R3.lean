import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3 of step Erdos827.erdos_827.variants.n_five_le.R1.H3
-- Credit: @bnb9001
-- Reused code: fixed-chord bound and radius coloring by @ivillar (#4882) and @Genbox (#1550);
-- shadow budget and link counting by Marcus Buffett (#4926) and @lettucrisp (#25886).

/-! # Erdős 827, dense case: a refined count absorbs up to 26 dense pairs

The merged count (`n_five_le.R1.H2`, Marcus Buffett #4926; one dense pair in
`n_five_le.R1.H3.R2`, @lettucrisp #25886) charges every five-set whose two equal-radius
triangles meet in one vertex `a` to an equal-colour pair of edges of the radius link at `a`.
That link has maximum degree two. Two disjoint link edges joined by a third link edge never
give such a five-set, since the three triangles contain a bad four-set. For a graph of maximum
degree two, the adjacent pairs minus these distance-one pairs number at most half the edges,
plus the edges of triangle components. Triangle components are paid for by four-sets with
three equal faces, which carry at least six ordered equal-face pairs.

Set `d` = bad four-sets, `A` = ordered equal-colour pairs of triangles sharing an edge
(`A ≤ 666 * 34`, `A ≥ 2d + 4 d₃`), and `EX` = the dense excess below. Then the bad five-sets
without a bad four-set number at most `(279720 + EX - 4A + 16 d₃)/2`, while
`shadow_budget` leaves at least `389277 - 25d` of them. So `EX ≥ 23310` unless a rainbow
five-set exists. No geometry beyond the fixed-chord bound is used.

The surviving configurations are split by whether some vertex carries two distinct dense radii
(H1) or every vertex carries at most one (H2), in which case at least 27 vertices are dense.
The helper notions of the count (triangles through a vertex, edge-sharing partners, middle
edges, ordered edge-sharing pairs) are written out in full, since a reduction file declares no
definitions besides its hypotheses. -/


-- The radius coloring below is copied from the merged reduction n_five_le.R1.H3.R1
-- (fixed-chord bound by @ivillar, #4882, reusing @Genbox, #1550).
open Erdos827 EuclideanGeometry Finset

namespace OMA.Erdos827RefinedGeoAux

private theorem two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private theorem radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hax : a ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hbx : b ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hxx : x ∈ (insert x {a, b} : Finset ℝ²) := by simp
  by_cases he : c = d
  · exact (hc x hxx).symm.trans (he ▸ hd x hxx)
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a hax) (hc b hbx) (hc x hxx)
        (hd a hax) (hd b hbx) (hd x hxx) with h | h <;> simp [h]))

private theorem three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  classical
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, ?_⟩
      intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  have ha (w : ℝ²) : a ∈ (insert w {a, b} : Finset ℝ²) := by simp
  have hb (w : ℝ²) : b ∈ (insert w {a, b} : Finset ℝ²) := by simp
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (ha x))) ((dist_comm _ _).trans (hd a (ha y)))
    ((dist_comm _ _).trans (he a (ha z))) ((dist_comm _ _).trans (hc b (hb x)))
    ((dist_comm _ _).trans (hd b (hb y))) ((dist_comm _ _).trans (he b (hb z)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private theorem radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by
    have := Finset.card_erase_add_one hp
    omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

private theorem exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact EuclideanGeometry.mem_sphere.mp (hcs hp')

end OMA.Erdos827RefinedGeoAux

open Erdos827 EuclideanGeometry Finset OMA.Erdos827RefinedGeoAux in
theorem Erdos827RefinedGeo.radius_coloring : ∀ X : Finset ℝ², InGeneralPosition (X:Set ℝ²) →
  ∃ c : Finset ℝ²→ℝ, (∀ T⊆X,T.card=3 → ∀ r, c T=r ↔ OnCircleOfRadius T r) ∧
    ∀ B⊆X,B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2 := by
  intro X hX
  obtain ⟨hNT, hNF⟩ := hX
  classical
  let c : Finset ℝ² → ℝ := fun T => if h : ∃ r, OnCircleOfRadius T r then h.choose else 0
  have hc : ∀ T ⊆ X, T.card = 3 → OnCircleOfRadius T (c T) := by
    intro T hT h3
    have h := exists_radius hNT hT h3
    simp only [c, dif_pos h]
    exact h.choose_spec
  refine ⟨c, ?_, ?_⟩
  · intro T hT h3 r
    constructor
    · rintro rfl
      exact hc T hT h3
    · intro hr
      exact radius_unique h3 (hc T hT h3) hr
  · intro B hB h2 r
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlt
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx hy hz
    have hins (w : ℝ²) (hw : w ∈ X) (hwB : w ∉ B) :
        OnCircleOfRadius (insert w B) (c (insert w B)) :=
      hc _ (Finset.insert_subset hw hB) (by rw [Finset.card_insert_of_notMem hwB, h2])
    have ox := hins x hx.1.1 hx.1.2
    have oy := hins y hy.1.1 hy.1.2
    have oz := hins z hz.1.1 hz.1.2
    rw [hx.2] at ox
    rw [hy.2] at oy
    rw [hz.2] at oz
    exact three_insert_impossible hNF hB h2 hx.1.1 hy.1.1 hz.1.1 hx.1.2 hy.1.2 hz.1.2
      hxy hxz hyz ox oy oz



namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma exchange {β γ : Type*} (S : Finset β) (T : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, (T.filter (R a)).card) = ∑ b ∈ T, (S.filter fun a => R a b).card := by
  simp only [card_filter]
  exact sum_comm

lemma restrict_below (X d : Finset α) (sub : d⊆X) (k : ℕ) :
    ((X.powersetCard k).filter (· ⊆ d)) = d.powersetCard k := by
  ext z
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩

lemma choose_sum {β γ : Type*} (S : Finset β) (D : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, ((D.filter (R a)).card).choose 2) =
    ∑ Q ∈ D.powersetCard 2, (S.filter fun a => ∀ d ∈ Q, R a d).card := by
  have one (a : β) : (D.filter (R a)).powersetCard 2 =
      (D.powersetCard 2).filter (fun Q => ∀ d ∈ Q, R a d) := by
    ext Q
    simp only [mem_filter,mem_powersetCard]
    constructor
    · intro h
      exact ⟨⟨h.1.trans (filter_subset _ _),h.2⟩,fun d hd => (mem_filter.mp (h.1 hd)).2⟩
    · rintro ⟨⟨sub,sz⟩,rel⟩
      exact ⟨fun d hd => mem_filter.mpr ⟨sub hd,rel d hd⟩,sz⟩
  calc _ = ∑ a ∈ S, ((D.powersetCard 2).filter (fun Q => ∀ d ∈ Q, R a d)).card :=
         sum_congr rfl fun a _ => (card_powersetCard 2 (D.filter (R a))).symm.trans (congrArg Finset.card (one a))
       _ = _ := exchange _ _ _

lemma pair_shadow (X : Finset α) (D : Finset (Finset α)) (hd : D ⊆ X.powersetCard 4) :
    (∑ B ∈ X.powersetCard 3, ((D.filter (B ⊆ ·)).card).choose 2) ≤
    ∑ Y ∈ X.powersetCard 5, ((D.filter (· ⊆ Y)).card).choose 2 := by
  rw [choose_sum (X.powersetCard 3) D (fun B d => B⊆d),
      choose_sum (X.powersetCard 5) D (fun Y d => d⊆Y)]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hQ
  obtain ⟨d,e,ne,rfl⟩ := card_eq_two.mp sz
  have ds := mem_powersetCard.mp (hd (sub (by simp : d ∈ ({d,e} : Finset _))))
  have es := mem_powersetCard.mp (hd (sub (by simp : e ∈ ({d,e} : Finset _))))
  have hlt : (d∩e).card < 4 := by
    by_contra! h
    have one := eq_of_subset_of_card_le (inter_subset_left (s₁ := d) (s₂ := e)) (ds.2 ▸ h)
    have two := eq_of_subset_of_card_le (inter_subset_right (s₁ := d) (s₂ := e)) (es.2 ▸ h)
    exact ne (one.symm.trans two)
  by_cases haveB : ∃ B ∈ X.powersetCard 3, B⊆d ∧ B⊆e
  · obtain ⟨B,hB,hBd,hBe⟩ := haveB
    have z := card_le_card (subset_inter hBd hBe)
    have sb := (mem_powersetCard.mp hB).2
    have hi : (d∩e).card=3 := by omega
    have un := card_union_add_card_inter d e
    have hu : d∪e ∈ X.powersetCard 5 :=
      mem_powersetCard.mpr ⟨union_subset ds.1 es.1,by omega⟩
    have small : ((X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      have ident (z) (hz : z ∈ (X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)) :
          z=d∩e := by
        obtain ⟨hz,holds⟩ := mem_filter.mp hz
        apply eq_of_subset_of_card_le (subset_inter (holds d (by simp)) (holds e (by simp)))
        rw [hi,(mem_powersetCard.mp hz).2]
      exact (ident a ha).trans (ident b hb).symm
    apply small.trans
    apply card_pos.mpr
    exact ⟨d∪e,mem_filter.mpr ⟨hu,by simp⟩⟩
  · have no : ((X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha,ok⟩ := mem_filter.mp ha
      exact haveB ⟨a,ha,ok d (by simp),ok e (by simp)⟩
    rw [no,card_empty]
    exact Nat.zero_le _

lemma shadow_budget (X : Finset α) (D : Finset (Finset α)) (hX : X.card=37)
    (hd : D ⊆ X.powersetCard 4) :
    ((X.powersetCard 5).filter fun Y => ∃ d ∈ D, d⊆Y).card ≤ 25*D.card + 46620 := by
  let A := X.powersetCard 3
  let Z := X.powersetCard 5
  let n (B : Finset α) := (D.filter (B ⊆ ·)).card
  let k (Y : Finset α) := (D.filter (· ⊆ Y)).card
  have na : (∑ B ∈ A, n B) = 4*D.card := by
    change (∑ B ∈ A, (D.filter (B⊆·)).card) = _
    rw [exchange A D (fun B d => B⊆d)]
    have one (d) (h : d∈D) : (A.filter (·⊆d)).card=4 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [A]
      rw [restrict_below _ _ s,card_powersetCard,sz]; decide
    simpa [mul_comm] using sum_congr rfl one
  have kz : (∑ Y ∈ Z, k Y) = 33*D.card := by
    change (∑ Y ∈ Z, (D.filter (·⊆Y)).card) = _
    rw [exchange Z D (fun Y d => d⊆Y)]
    have one (d) (h : d∈D) : (Z.filter (d⊆·)).card=33 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [Z]
      rw [card_filter_powersetCard_subset _ _ _ s (by omega),sz,hX]; decide
    simpa [mul_comm] using sum_congr rfl one
  have choose_low (a : ℕ) : 5*a ≤ a.choose 2 + 15 := by
    induction a with
    | zero => decide
    | succ a ih =>
      by_cases h : a<5
      · interval_cases a <;> decide
      · have iden : (a+1).choose 2 = a + a.choose 2 := by simpa only [Nat.choose_one_right] using Nat.choose_succ_succ a 1
        omega
  have countA : A.card=7770 := by dsimp only [A]; rw [card_powersetCard,hX]; decide
  have lo := sum_le_sum (s := A) (fun B _ => choose_low (n B))
  simp only [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,countA,na] at lo
  have common := pair_shadow X D hd
  change (∑ B ∈ A, (n B).choose 2) ≤ ∑ Y ∈ Z, (k Y).choose 2 at common
  have upper (Y) (hY : Y∈Z) : 2*(k Y).choose 2 + 5*(if 0<k Y then 1 else 0) ≤ 5*k Y := by
    have h : D.filter (·⊆Y) ⊆ Y.powersetCard 4 := fun d h => mem_powersetCard.mpr
      ⟨(mem_filter.mp h).2,(mem_powersetCard.mp (hd (mem_filter.mp h).1)).2⟩
    have bound := card_le_card h
    rw [card_powersetCard,(mem_powersetCard.mp hY).2] at bound
    change k Y ≤ 5 at bound
    generalize e : k Y = a at *
    interval_cases a <;> decide
  have up := sum_le_sum upper
  simp only [sum_add_distrib,←mul_sum,kz] at up
  have c : ((X.powersetCard 5).filter fun Y => ∃ d ∈ D,d⊆Y).card =
      ∑ Y ∈ Z, if 0<k Y then 1 else 0 := by
    rw [card_filter]
    apply sum_congr rfl
    intro Y _
    have iff : (∃ d ∈ D,d⊆Y) ↔ 0<k Y := by simp only [k,card_pos,filter_nonempty_iff]
    simp only [iff]
  rw [c]
  omega

end OMA.DenseMany

namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma link_budget (S : Finset (Finset α)) (c : Finset α → ℝ) (F : Finset (Finset α))
    (p q : Finset α → Finset α) (k : ℕ)
    (pair : ∀ Y∈F, p Y∈S ∧ q Y∈S ∧ p Y ≠ q Y ∧ c (p Y)=c (q Y) ∧ p Y ∪ q Y=Y)
    (cap : ∀ r, (S.filter fun T => c T=r).card ≤ k+1) : 2*F.card ≤ S.card*k := by
  classical
  let R (Y T : Finset α) := T=p Y ∨ T=q Y
  have low (Y) (h : Y∈F) : 2 ≤ (S.filter (R Y)).card := by
    obtain ⟨hp,hq,ne,_,_⟩ := pair Y h
    have eq : S.filter (R Y)={p Y,q Y} := by ext T; simp [R]; aesop
    simp [eq,ne]
  have high (T) (hT : T ∈ S) : (F.filter (fun Y => R Y T)).card ≤ k := by
    let other (Y : Finset α) := if T=p Y then q Y else p Y
    have info {Y} (h : Y ∈ F.filter (fun Y => R Y T)) :
        other Y ∈ S ∧ other Y ≠ T ∧ c (other Y) = c T ∧ T ∪ other Y=Y := by
      obtain ⟨hY,rel⟩ := mem_filter.mp h
      obtain ⟨hp,hq,ne,col,un⟩ := pair Y hY
      rcases rel with e|e
      · simp only [other,e,ite_true]
        exact ⟨hq,ne.symm,col.symm,un⟩
      · simp only [other,e,if_neg ne.symm]
        exact ⟨hp,ne,col,(union_comm _ _).trans un⟩
    have cmp : (F.filter (fun Y => R Y T)).card ≤ ((S.filter fun U => c U=c T).erase T).card := by
      apply card_le_card_of_injOn other
      · intro Y h
        obtain ⟨hs,hn,hc,_⟩ := info h
        exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hs,hc⟩⟩
      · intro Y hY Z hZ eq
        rw [←(info hY).2.2.2,←(info hZ).2.2.2,eq]
    have del := card_erase_add_one (mem_filter.mpr ⟨hT,rfl⟩ : T∈S.filter fun U => c U=c T)
    have lim := cap (c T)
    omega
  have e : F.card • (2:ℕ) ≤ S.card • k :=
    card_nsmul_le_card_nsmul (r := R) (s := F) (t := S) low high
  simpa only [smul_eq_mul,mul_comm F.card] using e

lemma vertex_fiber (X : Finset α) (c : Finset α → ℝ) (a : α) (r : ℝ) (k : ℕ)
    (cap : (((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card ≤ k) :
    (((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)).card ≤ k := by
  apply le_trans _ cap
  apply card_le_card_of_injOn (fun T : Finset α => T.erase a)
  · intro T hT
    obtain ⟨hT,col⟩ := mem_filter.mp hT
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
    have ha := singleton_subset_iff.mp contains
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ sub,?_⟩,?_⟩
    · rw [card_erase_of_mem ha,sz]
    · simpa only [insert_erase ha] using col
  · intro T hT U hU eq
    have h (V) (hv : V ∈ ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)) :
        a∈V := singleton_subset_iff.mp (mem_filter.mp (mem_filter.mp hv).1).2
    exact (insert_erase (h _ hT)).symm.trans ((congrArg (insert a) eq).trans (insert_erase (h _ hU)))

lemma edge_fiber (X B : Finset α) (c : Finset α → ℝ) (r : ℝ) (sb : B.card=2)
    (cap : ((X\B).filter fun z => c (insert z B)=r).card ≤ 2) :
    (((X.powersetCard 3).filter (B ⊆ ·)).filter (fun T => c T=r)).card ≤ 2 := by
  let S := ((X.powersetCard 3).filter (B ⊆ ·)).filter fun T => c T=r
  let Z := (X\B).filter fun z => c (insert z B)=r
  have sub : S ⊆ Z.image (fun z => insert z B) := by
    intro T h
    obtain ⟨hT,col⟩ := mem_filter.mp h
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨tx,st⟩ := mem_powersetCard.mp hT
    have cs : (T\B).card=1 := by rw [card_sdiff_of_subset contains,st,sb]
    obtain ⟨z,hz⟩ := card_eq_one.mp cs
    have inD : z∈T\B := by rw [hz]; simp
    have eq : insert z B=T := by
      rw [←singleton_union,←hz,sdiff_union_of_subset contains]
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨tx (mem_sdiff.mp inD).1,(mem_sdiff.mp inD).2⟩,eq ▸ col⟩,eq⟩
  exact (card_le_card sub).trans (card_image_le.trans cap)

end OMA.DenseMany

namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]


lemma adjR_symm {c : Finset α → ℝ} {a : α} {p g : Finset α} (h : (a ∈ p ∧ a ∈ g ∧ p ≠ g ∧ c p = c g ∧ (p ∩ g).card = 2)) : (a ∈ g ∧ a ∈ p ∧ g ≠ p ∧ c g = c p ∧ (g ∩ p).card = 2) :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm, by rw [inter_comm]; exact h.2.2.2.2⟩

lemma card_filter_prod {β γ : Type*} (s : Finset β) (t : Finset γ) (P : β → γ → Prop)
    [∀ a b, Decidable (P a b)] :
    ((s ×ˢ t).filter (fun x => P x.1 x.2)).card = ∑ a ∈ s, (t.filter (P a)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

/-- A triangle through `a` shares an edge through `a` with at most two others of its colour. -/
lemma partner_le (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} {p : Finset α} (hp : p ∈ X.powersetCard 3) (ha : a ∈ p) :
    ((X.powersetCard 3).filter ((fun v3ₑ => (a ∈ p ∧ a ∈ v3ₑ ∧ p ≠ v3ₑ ∧ c p = c v3ₑ ∧ (p ∩ v3ₑ).card = 2)))).card ≤ 2 := by
  have px := (mem_powersetCard.mp hp).1
  have sub : (X.powersetCard 3).filter ((fun v3ₑ => (a ∈ p ∧ a ∈ v3ₑ ∧ p ≠ v3ₑ ∧ c p = c v3ₑ ∧ (p ∩ v3ₑ).card = 2))) ⊆
      (p.erase a).biUnion (fun u => ((((X.powersetCard 3).filter (({a,u}:Finset α) ⊆ ·)).filter
        (fun T => c T = c p)).erase p)) := by
    intro g hg
    obtain ⟨hg3, -, ag, ne, col, int⟩ := mem_filter.mp hg
    have h1 : ((p ∩ g).erase a).card = 1 := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨ha, ag⟩), int]
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have hu' : u ∈ (p ∩ g).erase a := by rw [hu]; exact mem_singleton_self u
    obtain ⟨hua, hupg⟩ := mem_erase.mp hu'
    obtain ⟨hup, hug⟩ := mem_inter.mp hupg
    refine mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hua, hup⟩, ?_⟩
    refine mem_erase.mpr ⟨ne.symm, mem_filter.mpr ⟨mem_filter.mpr ⟨hg3, ?_⟩, col.symm⟩⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ag
    · rw [mem_singleton.mp hx]; exact hug
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have each (u) (hu : u ∈ p.erase a) : (((((X.powersetCard 3).filter (({a,u}:Finset α) ⊆ ·)).filter
        (fun T => c T = c p)).erase p)).card ≤ 1 := by
    obtain ⟨hua, hup⟩ := mem_erase.mp hu
    have B2 : ({a,u} : Finset α).card = 2 := card_pair (Ne.symm hua)
    have BX : ({a,u} : Finset α) ⊆ X := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact px ha
      · rw [mem_singleton.mp hx]; exact px hup
    have h2 := edge_fiber X {a,u} c (c p) B2 (edges _ BX B2 _)
    have pin : p ∈ (((X.powersetCard 3).filter (({a,u}:Finset α) ⊆ ·)).filter
        (fun T => c T = c p)) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [mem_singleton.mp hx]; exact hup
    rw [card_erase_of_mem pin]; omega
  calc ∑ u ∈ p.erase a, _ ≤ ∑ u ∈ p.erase a, 1 := sum_le_sum each
    _ = 2 := by rw [sum_const, card_erase_of_mem ha, (mem_powersetCard.mp hp).2]; rfl

/-- Ordered equal-colour pairs of triangles through a fixed pair: at most 34. -/
lemma pair_ordered_le (X B : Finset α) (c : Finset α → ℝ) (hX : X.card = 37) (bx : B ⊆ X)
    (sb : B.card = 2) (cap : ∀ r, ((X\B).filter fun z => c (insert z B)=r).card ≤ 2) :
    (((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))).card ≤ 34 := by
  set S := (X.powersetCard 3).filter (B ⊆ ·) with hSdef
  have hS : S.card = 35 := by
    rw [hSdef, card_filter_powersetCard_subset _ _ _ bx (by omega), sb, hX]; decide
  rw [card_filter_prod S S (fun p q => q ≠ p ∧ c q = c p)]
  have eqv (p) : S.filter (fun q => q ≠ p ∧ c q = c p) = (S.filter (fun q => c q = c p)).erase p := by
    ext q; simp only [mem_filter, mem_erase]; tauto
  simp only [eqv]
  have fib (r) : (S.filter (fun q => c q = r)).card ≤ 2 := edge_fiber X B c r sb (cap r)
  have le1 (p) (hp : p ∈ S) : ((S.filter (fun q => c q = c p)).erase p).card ≤ 1 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hp, rfl⟩ : p ∈ S.filter (fun q => c q = c p))]
    have := fib (c p); omega
  have tot : ∑ p ∈ S, ((S.filter (fun q => c q = c p)).erase p).card ≤ 35 := by
    calc _ ≤ ∑ p ∈ S, 1 := sum_le_sum le1
      _ = 35 := by simp [hS]
  have ev : Even (∑ p ∈ S, ((S.filter (fun q => c q = c p)).erase p).card) := by
    rw [← sum_fiberwise_of_maps_to (g := c) (t := S.image c) (fun p hp => mem_image_of_mem c hp)]
    apply even_sum
    intro r _
    have h (p) (hp : p ∈ S.filter (fun p => c p = r)) :
        ((S.filter (fun q => c q = c p)).erase p).card = (S.filter (fun q => c q = r)).card - 1 := by
      obtain ⟨hp, e⟩ := mem_filter.mp hp
      rw [e, card_erase_of_mem (mem_filter.mpr ⟨hp, e⟩)]
    rw [sum_congr rfl h, sum_const, smul_eq_mul]
    exact Nat.even_mul_pred_self _
  obtain ⟨k, hk⟩ := ev
  omega

/-- Two distinct faces of a four-set share an edge and span it. -/
lemma two_faces {Q p q : Finset α} (hQ : Q.card = 4) (hp : p ⊆ Q) (hq : q ⊆ Q)
    (p3 : p.card = 3) (q3 : q.card = 3) (ne : p ≠ q) : (p ∩ q).card = 2 ∧ p ∪ q = Q := by
  have u := card_union_add_card_inter p q
  have le4 := card_le_card (union_subset hp hq)
  have lt3 : (p ∩ q).card ≠ 3 := by
    intro h
    have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
    have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
    exact ne (e1.symm.trans e2)
  have le3 : (p ∩ q).card ≤ 3 := p3 ▸ card_le_card inter_subset_left
  refine ⟨by omega, eq_of_subset_of_card_le (union_subset hp hq) (by omega)⟩







lemma adj_upper (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card ≤ 22644 := by
  have sub : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)) ⊆ (X.powersetCard 2).biUnion (fun B =>
      ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) := by
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    refine mem_biUnion.mpr ⟨x.1 ∩ x.2, mem_powersetCard.mpr
      ⟨inter_subset_left.trans (mem_powersetCard.mp h1).1, int⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h1, inter_subset_left⟩,
      mem_filter.mpr ⟨h2, inter_subset_right⟩⟩, ne, col⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ B ∈ X.powersetCard 2, 34 := sum_le_sum (fun B hB => by
          obtain ⟨bx, sb⟩ := mem_powersetCard.mp hB
          exact pair_ordered_le X B c hX bx sb (edges B bx sb))
    _ = 22644 := by
          rw [sum_const, card_powersetCard, hX, smul_eq_mul, show Nat.choose 37 2 = 666 by decide]

lemma adj_lower (X : Finset α) (c : Finset α → ℝ) :
    2 * ((X.powersetCard 4).filter (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))).card
      + 4 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card := by
  have maps : ∀ x ∈ ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)), x.1 ∪ x.2 ∈ X.powersetCard 4 := by
    intro x hx
    obtain ⟨hx, -, -, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
    have u := card_union_add_card_inter x.1 x.2
    exact mem_powersetCard.mpr ⟨union_subset s1 s2, by omega⟩
  rw [card_eq_sum_card_fiberwise maps, card_filter, card_filter, mul_sum, mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨qx, q4⟩ := mem_powersetCard.mp hQ
  by_cases six : 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x => x.1 ∪ x.2 = Q)).card
  · rw [if_pos six]; split_ifs <;> omega
  · rw [if_neg six]
    by_cases bad : ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))
    · rw [if_pos bad]
      simp only [Set.InjOn, not_forall] at bad
      obtain ⟨p, hp, q, hq, col, ne⟩ := bad
      have hp' := mem_powersetCard.mp (mem_coe.mp hp)
      have hq' := mem_powersetCard.mp (mem_coe.mp hq)
      obtain ⟨int, un⟩ := two_faces q4 hp'.1 hq'.1 hp'.2 hq'.2 ne
      have p3 : p ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hp'.1.trans qx, hp'.2⟩
      have q3 : q ∈ X.powersetCard 3 := mem_powersetCard.mpr ⟨hq'.1.trans qx, hq'.2⟩
      have sub : ({(p,q),(q,p)} : Finset (Finset α × Finset α)) ⊆
          (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x => x.1 ∪ x.2 = Q) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨p3, q3⟩, Ne.symm ne, col.symm,
            int⟩, un⟩
        · rw [mem_singleton.mp hx]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨q3, p3⟩, ne, col,
            by rw [inter_comm]; exact int⟩, by rw [union_comm]; exact un⟩
      have two : ({(p,q),(q,p)} : Finset (Finset α × Finset α)).card = 2 :=
        card_pair (fun h => ne (Prod.mk.inj h).1)
      have := card_le_card sub
      omega
    · rw [if_neg bad]; omega

lemma tri_bound (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    ((X ×ˢ X.powersetCard 3).filter (fun x => x.1 ∈ x.2 ∧ 2 ≤ (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card ∧
      ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤ 16 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
  have sub : (X ×ˢ X.powersetCard 3).filter (fun x => x.1 ∈ x.2 ∧ 2 ≤ (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card ∧
      ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)) ⊆ (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).biUnion (fun Q => Q ×ˢ Q.powersetCard 3) := by
    intro x hx
    obtain ⟨hx, ag, two, ng⟩ := mem_filter.mp hx
    obtain ⟨-, hg⟩ := mem_product.mp hx
    obtain ⟨gx, g3⟩ := mem_powersetCard.mp hg
    obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp (show 1 < (((((X.powersetCard 3).filter (x.1 ∈ ·))).filter (fun w₀ => (x.1 ∈ x.2 ∧ x.1 ∈ w₀ ∧ x.2 ≠ w₀ ∧ c x.2 = c w₀ ∧ (x.2 ∩ w₀).card = 2)))).card by omega)
    have pqi : (p ∩ q).card = 2 := by
      by_contra h; exact ng ⟨p, hp, q, hq, pq, h⟩
    obtain ⟨hpG, adp⟩ := mem_filter.mp hp
    obtain ⟨hqG, adq⟩ := mem_filter.mp hq
    obtain ⟨hp3, -⟩ := mem_filter.mp hpG
    obtain ⟨hq3, -⟩ := mem_filter.mp hqG
    obtain ⟨px, p3⟩ := mem_powersetCard.mp hp3
    obtain ⟨qx, q3⟩ := mem_powersetCard.mp hq3
    obtain ⟨-, -, gp, cgp, igp⟩ := adp
    obtain ⟨-, -, gq, cgq, igq⟩ := adq
    -- q lies in g ∪ p
    have qsub : q ⊆ x.2 ∪ p := by
      by_contra hn
      have lt : (q ∩ (x.2 ∪ p)).card < 3 := by
        by_contra h
        have e := eq_of_subset_of_card_le (inter_subset_left : q ∩ (x.2 ∪ p) ⊆ q)
          (by omega : q.card ≤ (q ∩ (x.2 ∪ p)).card)
        exact hn (by rw [← e]; exact inter_subset_right)
      rw [inter_union_distrib_left] at lt
      have u := card_union_add_card_inter (q ∩ x.2) (q ∩ p)
      rw [inter_comm q x.2, inter_comm q p] at u lt
      have e : (x.2 ∩ q) ∩ (p ∩ q) = x.2 ∩ p := eq_of_subset_of_card_le
        (fun z hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1,
          (mem_inter.mp (mem_inter.mp hz).2).1⟩) (by omega)
      have Bq : x.2 ∩ p ⊆ q := fun z hz => by
        rw [← e] at hz; exact (mem_inter.mp (mem_inter.mp hz).1).2
      have BX : x.2 ∩ p ⊆ X := inter_subset_left.trans gx
      have fib := edge_fiber X (x.2 ∩ p) c (c x.2) igp (edges _ BX igp _)
      have three : ({x.2, p, q} : Finset (Finset α)) ⊆
          ((X.powersetCard 3).filter ((x.2 ∩ p) ⊆ ·)).filter (fun T => c T = c x.2) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg, inter_subset_left⟩, rfl⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp3, inter_subset_right⟩, cgp.symm⟩
        · rw [mem_singleton.mp hz]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq3, Bq⟩, cgq.symm⟩
      have c3 : ({x.2, p, q} : Finset (Finset α)).card = 3 :=
        card_eq_three.mpr ⟨_, _, _, gp, gq, pq, rfl⟩
      have := card_le_card three
      omega
    have Q4 : (x.2 ∪ p).card = 4 := by have := card_union_add_card_inter x.2 p; omega
    set Q := x.2 ∪ p with hQ
    have QX : Q ⊆ X := union_subset gx px
    have facts : ∀ u ∈ ({x.2, p, q} : Finset (Finset α)),
        u ∈ X.powersetCard 3 ∧ u ⊆ Q ∧ c u = c x.2 := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hg, subset_union_left, rfl⟩
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hp3, subset_union_right, cgp.symm⟩
      · rw [mem_singleton.mp hu]; exact ⟨hq3, qsub, cgq.symm⟩
    have off : ({x.2, p, q} : Finset (Finset α)).offDiag ⊆
        (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun y => y.1 ∪ y.2 = Q) := by
      intro y hy
      obtain ⟨h1, h2, ne⟩ := mem_offDiag.mp hy
      obtain ⟨u3, uQ, cu⟩ := facts _ h1
      obtain ⟨v3, vQ, cv⟩ := facts _ h2
      obtain ⟨int, un⟩ := two_faces Q4 uQ vQ (mem_powersetCard.mp u3).2
        (mem_powersetCard.mp v3).2 ne
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨u3, v3⟩, Ne.symm ne,
        cv.trans cu.symm, int⟩, un⟩
    have c3 : ({x.2, p, q} : Finset (Finset α)).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, gp, gq, pq, rfl⟩
    have six := card_le_card off
    rw [offDiag_card, c3] at six
    refine mem_biUnion.mpr ⟨Q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨QX, Q4⟩, by omega⟩, ?_⟩
    exact mem_product.mpr ⟨subset_union_left ag, mem_powersetCard.mpr ⟨subset_union_left, g3⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ Q ∈ ((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card)), 16 := sum_le_sum (fun Q hQ => by
          have q4 := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
          rw [card_product, card_powersetCard, q4]; decide)
    _ = 16 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by rw [sum_const, smul_eq_mul, mul_comm]

end OMA.DenseMany

namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- A third triangle through `a` sharing edges with two equal-colour triangles that meet only
in `a` closes a bad four-set inside their union. -/
lemma no_middle {X : Finset α} {c : Finset α → ℝ} {a : α} {u v Y : Finset α}
    (u3 : u ∈ X.powersetCard 3) (uv : u ∩ v = {a}) (un : u ∪ v = Y)
    (clean : ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
      (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y) :
    ¬ ∃ h ∈ X.powersetCard 3, (a ∈ u ∧ a ∈ h ∧ u ≠ h ∧ c u = c h ∧ (u ∩ h).card = 2) ∧ (a ∈ v ∧ a ∈ h ∧ v ≠ h ∧ c v = c h ∧ (v ∩ h).card = 2) := by
  rintro ⟨h, h3, ⟨-, -, uh, cuh, iuh⟩, ⟨-, -, -, -, ivh⟩⟩
  have hc := (mem_powersetCard.mp h3).2
  have uc := (mem_powersetCard.mp u3).2
  have hu : (h ∩ u).card = 2 := by rw [inter_comm]; exact iuh
  have hv : (h ∩ v).card = 2 := by rw [inter_comm]; exact ivh
  have i1 : (h ∩ u) ∩ (h ∩ v) ⊆ u ∩ v := fun z hz => mem_inter.mpr
    ⟨(mem_inter.mp (mem_inter.mp hz).1).2, (mem_inter.mp (mem_inter.mp hz).2).2⟩
  have i2 := card_le_card i1
  rw [uv, card_singleton] at i2
  have uu := card_union_add_card_inter (h ∩ u) (h ∩ v)
  have e : (h ∩ u) ∪ (h ∩ v) = h :=
    eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) (by omega)
  have hsub : h ⊆ u ∪ v := by
    intro z hz
    rw [← e] at hz
    rcases mem_union.mp hz with hz | hz
    · exact mem_union_left _ (mem_inter.mp hz).2
    · exact mem_union_right _ (mem_inter.mp hz).2
  have c4 : (u ∪ h).card = 4 := by have := card_union_add_card_inter u h; omega
  exact clean u u3 h h3 uh cuh c4 (by rw [← un]; exact union_subset subset_union_left hsub)

/-- The refined vertex budget. -/
lemma vertex_bound (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α)) (p q : Finset α → Finset α)
    (hE : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧ c (p Y) = c (q Y) ∧
       p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
       (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y) :
    2 * Ea.card + 2 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 630 +
      ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
  set G := ((X.powersetCard 3).filter (a ∈ ·)) with hG
  have G3 : ∀ g ∈ G, g ∈ X.powersetCard 3 ∧ a ∈ g := fun g hg => mem_filter.mp hg
  have Gcard : G.card = 630 := by
    have e : G = (X.powersetCard 3).filter ({a} ⊆ ·) := by
      rw [hG]; exact filter_congr (fun T _ => singleton_subset_iff.symm)
    rw [e, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp), hX,
      card_singleton]; decide
  have Ale : ∀ g ∈ G, (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ 2 := by
    intro g hg
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (partner_le X c edges (G3 g hg).1 (G3 g hg).2)
  let N (g : Finset α) := (G.filter (fun q => c q = c g)).erase g
  let W (g : Finset α) := (N g).filter (fun q => (g ∩ q).card ≠ 2 ∧
    ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
  let Eg (g : Finset α) := Ea.filter (fun Y => p Y = g ∨ q Y = g)
  have aE : ∀ Y ∈ Ea, a ∈ p Y ∧ a ∈ q Y := by
    intro Y hY
    have : a ∈ p Y ∩ q Y := by rw [(hE Y hY).2.2.2.1]; exact mem_singleton_self a
    exact mem_inter.mp this
  -- step 1: three disjoint kinds of partners
  have step1 : ∀ g ∈ G, (Eg g).card + (W g).card + (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ (N g).card := by
    intro g hg
    obtain ⟨g3, ag⟩ := G3 g hg
    have splitN := card_filter_add_card_filter_not (s := N g) (fun q => (g ∩ q).card = 2)
    have splitM := card_filter_add_card_filter_not
      (s := (N g).filter (fun q => ¬ (g ∩ q).card = 2))
      (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))
    have hA : (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ ((N g).filter (fun q => (g ∩ q).card = 2)).card := by
      apply card_le_card
      intro q hq
      obtain ⟨hqG, adj⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨adj.2.2.1.symm, mem_filter.mpr ⟨hqG, adj.2.2.2.1.symm⟩⟩,
        adj.2.2.2.2⟩
    have hW : W g = ((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2)) := by
      simp only [W, filter_filter]
    let other (Y : Finset α) := if p Y = g then q Y else p Y
    have key : ∀ Y ∈ Eg g, other Y ∈ X.powersetCard 3 ∧ c (other Y) = c g ∧
        g ∩ other Y = {a} ∧ g ∪ other Y = Y := by
      intro Y hY
      obtain ⟨hYE, hg'⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, int, un⟩ := hE Y hYE
      by_cases e : p Y = g
      · simp only [other, if_pos e]
        refine ⟨q3, ?_, ?_, ?_⟩ <;> rw [← e]
        · exact col.symm
        · exact int
        · exact un
      · have e2 : q Y = g := hg'.resolve_left e
        simp only [other, if_neg e]
        refine ⟨p3, ?_, ?_, ?_⟩ <;> rw [← e2]
        · exact col
        · rw [inter_comm]; exact int
        · rw [union_comm]; exact un
    have hEle : (Eg g).card ≤ (((N g).filter (fun q => ¬ (g ∩ q).card = 2)).filter
        (fun q => ¬ ∃ h ∈ X.powersetCard 3, (a ∈ g ∧ a ∈ h ∧ g ≠ h ∧ c g = c h ∧ (g ∩ h).card = 2) ∧ (a ∈ q ∧ a ∈ h ∧ q ≠ h ∧ c q = c h ∧ (q ∩ h).card = 2))).card := by
      apply card_le_card_of_injOn other
      · intro Y hY
        obtain ⟨o3, oc, oi, ou⟩ := key Y hY
        have hYE := (mem_filter.mp hY).1
        have ao : a ∈ other Y := by
          have : a ∈ g ∩ other Y := by rw [oi]; exact mem_singleton_self a
          exact (mem_inter.mp this).2
        have ne : other Y ≠ g := by
          intro h
          rw [h, inter_self] at oi
          have := (mem_powersetCard.mp g3).2
          rw [oi, card_singleton] at this
          omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne, mem_filter.mpr
          ⟨mem_filter.mpr ⟨o3, ao⟩, oc⟩⟩, by rw [oi, card_singleton]; omega⟩, ?_⟩
        exact no_middle g3 oi ou (clean Y hYE)
      · intro Y hY Z hZ e
        rw [← (key Y hY).2.2.2, ← (key Z hZ).2.2.2]
        exact congrArg (g ∪ ·) e
    rw [hW]
    omega
  -- step 2: each E-set is counted at both of its triangles
  have step2 : 2 * Ea.card ≤ ∑ g ∈ G, (Eg g).card := by
    rw [exchange G Ea (fun g Y => p Y = g ∨ q Y = g)]
    calc 2 * Ea.card = ∑ Y ∈ Ea, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum (fun Y hY => by
          obtain ⟨p3, q3, -, int, -⟩ := hE Y hY
          have ne : p Y ≠ q Y := by
            intro h
            rw [h, inter_self] at int
            have := (mem_powersetCard.mp q3).2
            rw [int, card_singleton] at this
            omega
          have sub : ({p Y, q Y} : Finset (Finset α)) ⊆ G.filter (fun g => p Y = g ∨ q Y = g) := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_filter.mpr ⟨mem_filter.mpr ⟨p3, (aE Y hY).1⟩, Or.inl rfl⟩
            · rw [mem_singleton.mp hz]
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨q3, (aE Y hY).2⟩, Or.inr rfl⟩
          have := card_le_card sub
          rw [card_pair ne] at this
          exact this)
  -- step 4: middles with disjoint ends are paid by W
  have step4 : ∑ g ∈ G, (if (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) ≤ ∑ g ∈ G, (W g).card := by
    have h4a : ∀ g ∈ G, 2 * (if (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) ≤
        (G.filter (fun q => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
      intro g hg
      split_ifs with hgood
      · obtain ⟨q1, h1, q2, h2, ne, -⟩ := id hgood
        have sub : ({q1, q2} : Finset (Finset α)) ⊆
            G.filter (fun q => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)) := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h1).2, hgood⟩
          · rw [mem_singleton.mp hz]
            exact mem_filter.mpr ⟨(mem_filter.mp h2).1, (mem_filter.mp h2).2, hgood⟩
        have := card_le_card sub
        rw [card_pair ne] at this
        omega
      · simp
    have h4b : ∀ q ∈ G, (G.filter (fun g => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤
        2 * (W q).card := by
      intro q hq
      by_cases emp : G.filter (fun g => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)) = ∅
      · rw [emp, card_empty]; exact Nat.zero_le _
      · obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.mpr emp
        obtain ⟨hgG, adj, q1, h1, q2, h2, ne12, i12⟩ := mem_filter.mp hg
        have le2 : (G.filter (fun g => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card ≤ 2 := by
          refine (card_le_card ?_).trans (Ale q hq)
          intro g' hg'
          obtain ⟨hg'G, adj', -⟩ := mem_filter.mp hg'
          exact mem_filter.mpr ⟨hg'G, adjR_symm adj'⟩
        have qAp : q ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))) := mem_filter.mpr ⟨hq, adj⟩
        have hAg := Ale g hgG
        have memW : ∀ u v, u ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))) → v ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))) → u ≠ v → (u ∩ v).card ≠ 2 →
            v ∈ W u := by
          intro u v hu hv ne i
          obtain ⟨huG, au⟩ := mem_filter.mp hu
          obtain ⟨hvG, av⟩ := mem_filter.mp hv
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm, mem_filter.mpr
            ⟨hvG, av.2.2.2.1.symm.trans au.2.2.2.1⟩⟩, i, g, (G3 g hgG).1, adjR_symm au,
            adjR_symm av⟩
        have one : q = q1 ∨ q = q2 := by
          by_contra hcon
          push Not at hcon
          have sub : ({q, q1, q2} : Finset (Finset α)) ⊆ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))) := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz
            · exact qAp
            rcases mem_insert.mp hz with rfl | hz
            · exact h1
            · rw [mem_singleton.mp hz]; exact h2
          have c3 : ({q, q1, q2} : Finset (Finset α)).card = 3 :=
            card_eq_three.mpr ⟨_, _, _, hcon.1, hcon.2, ne12, rfl⟩
          have := card_le_card sub
          omega
        have Wpos : (W q).Nonempty := by
          rcases one with e | e
          · exact ⟨q2, by rw [e]; exact memW q1 q2 h1 h2 ne12 i12⟩
          · exact ⟨q1, by rw [e]; exact memW q2 q1 h2 h1 ne12.symm (by rw [inter_comm]; exact i12)⟩
        have := card_pos.mpr Wpos
        omega
    have s1 := sum_le_sum h4a
    rw [exchange G G (fun g q => (a ∈ g ∧ a ∈ q ∧ g ≠ q ∧ c g = c q ∧ (g ∩ q).card = 2) ∧ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))] at s1
    have s2 := sum_le_sum h4b
    rw [← mul_sum] at s1 s2
    omega
  -- step 5: per-edge inequality
  have step5' : ∀ g ∈ G, (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤ 1 + (if (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) +
      (if 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) := by
    intro g hg
    have := Ale g hg
    by_cases hg2 : (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
    · rw [if_pos hg2, if_neg (fun h => h.2 hg2)]; omega
    · rw [if_neg hg2]
      by_cases h2 : 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card
      · rw [if_pos ⟨h2, hg2⟩]; omega
      · rw [if_neg (fun h => h2 h.1)]; omega
  have s5 := sum_le_sum step5'
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, Gcard] at s5
  have htri : (∑ g ∈ G, if 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2) then 1 else 0) =
      (G.filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := (card_filter _ _).symm
  have s1 := sum_le_sum step1
  simp only [sum_add_distrib] at s1
  have hN : ∀ g ∈ G, (N g).card = (G.filter (fun q => c q = c g)).card - 1 := by
    intro g hg
    exact card_erase_of_mem (mem_filter.mpr ⟨hg, rfl⟩ : g ∈ G.filter (fun q => c q = c g))
  rw [sum_congr rfl hN] at s1
  simp only [← hG] at *
  omega

end OMA.DenseMany

namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma Gv_card (X : Finset α) (hX : X.card = 37) {a : α} (ha : a ∈ X) : (((X.powersetCard 3).filter (a ∈ ·))).card = 630 := by
  have e : ((X.powersetCard 3).filter (a ∈ ·)) = (X.powersetCard 3).filter ({a} ⊆ ·) := by
    exact filter_congr (fun T _ => singleton_subset_iff.symm)
  rw [e, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp), hX,
    card_singleton]; decide

/-- Refined count: a colouring with at most two completions per pair and colour whose dense
excess is below `37 * 630` has a rainbow five-set. -/
theorem rainbow_refined (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    (thin : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) < 23310) :
    ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  by_contra! no
  set D := (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) with hD
  set E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D, d⊆Y with hEdef
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have pick (Y : Finset α) (hY : Y ∈ E) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    obtain ⟨yx, sy⟩ := mem_powersetCard.mp hY5
    have hb := no Y yx sy
    simp only [Set.InjOn, not_forall] at hb
    obtain ⟨p, hp, q, hq, col, ne⟩ := hb
    obtain ⟨py, sp⟩ := mem_powersetCard.mp (mem_coe.mp hp)
    obtain ⟨qy, sq⟩ := mem_powersetCard.mp (mem_coe.mp hq)
    have un : p ∪ q ⊆ Y := union_subset py qy
    have u := card_union_add_card_inter p q
    have le3 : (p ∩ q).card ≤ 2 := by
      by_contra h
      have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
      have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
      exact ne (e1.symm.trans e2)
    have not2 : (p ∩ q).card ≠ 2 := by
      intro h2
      apply nod
      refine ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans yx, by omega⟩, ?_⟩, un⟩
      intro inj
      exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right, sq⟩) col)
    have le5 := card_le_card un
    refine ⟨p, q, mem_powersetCard.mpr ⟨py.trans yx, sp⟩, mem_powersetCard.mpr ⟨qy.trans yx, sq⟩,
      col, by omega, eq_of_subset_of_card_le un (by omega)⟩
  choose! p q pair using pick
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have clean : ∀ Y ∈ E, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
      (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y := by
    intro Y hY g hg h hh ne col c4 sub
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    apply nod
    refine ⟨g ∪ h, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (mem_powersetCard.mp hY5).1, c4⟩, ?_⟩, sub⟩
    intro inj
    exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hg).2⟩)
      (mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hh).2⟩) col)
  have vb : ∀ a ∈ X, 2 * (Ea a).card + 2 * ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ≤
      ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) + 630 +
      ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card := by
    intro a ha
    apply vertex_bound X c hX edges ha (Ea a) p q
    · intro Y hY
      obtain ⟨hYE, aI⟩ := mem_filter.mp hY
      obtain ⟨p3, q3, col, i1, un⟩ := pair Y hYE
      obtain ⟨b, hb⟩ := card_eq_one.mp i1
      rw [hb, mem_singleton] at aI
      rw [← aI] at hb
      exact ⟨p3, q3, col, hb, un⟩
    · intro Y hY
      exact clean Y (mem_filter.mp hY).1
  -- summing over vertices
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = _
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y)]
    rw [card_eq_sum_ones E]
    apply sum_congr rfl
    intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := pair Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have sumA : 2 * (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card ≤ ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card := by
    have step (a : α) : ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3) ((fun v2ₑ v3ₑ => (a ∈ v2ₑ ∧ a ∈ v3ₑ ∧ v2ₑ ≠ v3ₑ ∧ c v2ₑ = c v3ₑ ∧ (v2ₑ ∩ v3ₑ).card = 2)))]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter ((fun v3ₑ => (a ∈ g ∧ a ∈ v3ₑ ∧ g ≠ v3ₑ ∧ c g = c v3ₑ ∧ (g ∩ v3ₑ).card = 2)))).card = 0 := by
        apply sum_eq_zero
        intro g hg
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl
      intro g hg
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3) (fun a x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))]
    rw [card_eq_sum_ones, mul_sum]
    have hsub : (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2) ⊆
        X.powersetCard 3 ×ˢ X.powersetCard 3 := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset hsub)
    apply sum_le_sum
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, -⟩ := mem_product.mp hx
    have : X.filter (fun a => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)) = x.1 ∩ x.2 := by
      ext z
      simp only [mem_filter, mem_inter]
      constructor
      · intro h; exact ⟨h.2.1, h.2.2.1⟩
      · intro h
        exact ⟨(mem_powersetCard.mp h1).1 h.1, h.1, h.2, Ne.symm ne, col.symm, int⟩
    rw [this, int]
    omega
  have sumN : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
      256410 + ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
    have per (a : α) (ha : a ∈ X) :
        ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
        6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
      calc _ ≤ ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (11 + (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
            sum_le_sum (fun g _ => by omega)
        _ = _ := by rw [sum_add_distrib, sum_const, Gv_card X hX ha, smul_eq_mul]
    calc _ ≤ ∑ a ∈ X, (6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
          sum_le_sum per
      _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]
  have sumT : ∑ a ∈ X, ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
      ≤ 16 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
    refine le_trans (le_of_eq ?_) (tri_bound X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
    apply sum_congr rfl
    intro a _
    rw [filter_filter]
  have total := sum_le_sum vb
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, hX,
    smul_eq_mul, sumE] at total
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D, d⊆Y)
  rw [← hEdef, card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have low := adj_lower X c
  rw [← hD] at low
  have up := adj_upper X c hX edges
  omega

end OMA.DenseMany



namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

theorem fan_degree' {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter fun z => c (insert z B)=r).card≤2)
    {a : α} (ha : a ∈ X) (r : ℝ) (b : α) :
    let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r
    (L.filter (b ∈ ·)).card ≤ 2 := by
  dsimp only
  let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r
  let U := L.biUnion id
  have support : U ⊆ X.erase a := by
    intro x hx
    obtain ⟨B,hB,mem⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (mem_filter.mp hB).1).1 mem
  change (L.filter (b ∈ ·)).card ≤ 2
  by_cases inU : b ∈ U
  ·
    have hb : b ∈ X.erase a := support inU
    have ba : b ≠ a := (mem_erase.mp hb).1
    let P : Finset α := {a,b}
    have sz : P.card = 2 := card_pair ba.symm
    have hP : P ⊆ X := insert_subset ha (singleton_subset_iff.mpr (mem_erase.mp hb).2)
    let T := (X\P).filter fun z => c (insert z P) = r
    have sub : L.filter (b ∈ ·) ⊆ T.image (fun z => ({b,z} : Finset α)) := by
      intro B h
      obtain ⟨hB,bB⟩ := mem_filter.mp h
      obtain ⟨hB,col⟩ := mem_filter.mp hB
      obtain ⟨inV,szB⟩ := mem_powersetCard.mp hB
      obtain ⟨z,ne,w,eq⟩ := Finset.card_eq_two.mp szB
      rcases (show b = z ∨ b = ne by simpa [eq] using bB) with e|e
      · subst z
        have hn := mem_erase.mp (inV (show ne∈B by simp [eq]))
        exact mem_image.mpr ⟨ne,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2,by simp [P,hn.1,w.symm]⟩,
          by convert col using 2; ext x; simp [P,eq]; tauto⟩,eq.symm⟩
      · subst ne
        have hn := mem_erase.mp (inV (show z∈B by simp [eq]))
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2,by simp [P,hn.1,w]⟩,
          by convert col using 2; ext x; simp [P,eq]; tauto⟩,by rw [eq,pair_comm]⟩
    exact (card_le_card sub).trans (card_image_le.trans (edges P hP sz r))
  · have empty : L.filter (b ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B h
      obtain ⟨hB,hb⟩ := mem_filter.mp h
      exact inU (mem_biUnion.mpr ⟨B,hB,hb⟩)
    simp [empty]



/-- Weighted form of `link_budget`: each triple `T` pairs with at most `w T` others. -/
lemma link_budget_w (S : Finset (Finset α)) (c : Finset α → ℝ) (F : Finset (Finset α))
    (p q : Finset α → Finset α) (w : Finset α → ℕ)
    (pair : ∀ Y∈F, p Y∈S ∧ q Y∈S ∧ p Y ≠ q Y ∧ c (p Y)=c (q Y) ∧ p Y ∪ q Y=Y)
    (cap : ∀ T ∈ S, (S.filter fun U => c U=c T).card ≤ w T+1) : 2*F.card ≤ ∑ T ∈ S, w T := by
  classical
  let R (Y T : Finset α) := T=p Y ∨ T=q Y
  have low (Y) (h : Y∈F) : 2 ≤ (S.filter (R Y)).card := by
    obtain ⟨hp,hq,ne,_,_⟩ := pair Y h
    have eq : S.filter (R Y)={p Y,q Y} := by ext T; simp [R]; aesop
    simp [eq,ne]
  have high (T) (hT : T ∈ S) : (F.filter (fun Y => R Y T)).card ≤ w T := by
    let other (Y : Finset α) := if T=p Y then q Y else p Y
    have info {Y} (h : Y ∈ F.filter (fun Y => R Y T)) :
        other Y ∈ S ∧ other Y ≠ T ∧ c (other Y) = c T ∧ T ∪ other Y=Y := by
      obtain ⟨hY,rel⟩ := mem_filter.mp h
      obtain ⟨hp,hq,ne,col,un⟩ := pair Y hY
      rcases rel with e|e
      · simp only [other,e,ite_true]
        exact ⟨hq,ne.symm,col.symm,un⟩
      · simp only [other,e,if_neg ne.symm]
        exact ⟨hp,ne,col,(union_comm _ _).trans un⟩
    have cmp : (F.filter (fun Y => R Y T)).card ≤ ((S.filter fun U => c U=c T).erase T).card := by
      apply card_le_card_of_injOn other
      · intro Y h
        obtain ⟨hs,hn,hc,_⟩ := info h
        exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hs,hc⟩⟩
      · intro Y hY Z hZ eq
        rw [←(info hY).2.2.2,←(info hZ).2.2.2,eq]
    have del := card_erase_add_one (mem_filter.mpr ⟨hT,rfl⟩ : T∈S.filter fun U => c U=c T)
    have lim := cap T hT
    omega
  have two : 2*F.card ≤ ∑ Y ∈ F, (S.filter (R Y)).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum low
  calc 2*F.card ≤ ∑ Y ∈ F, (S.filter (R Y)).card := two
    _ = ∑ T ∈ S, (F.filter (fun Y => R Y T)).card := exchange F S R
    _ ≤ ∑ T ∈ S, w T := sum_le_sum high

/-- A vertex link has at most 36 edges: every point lies on at most two of them. -/
lemma fan_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter fun z => c (insert z B)=r).card≤2)
    {a : α} (ha : a ∈ X) (r : ℝ) :
    (((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r).card ≤ 36 := by
  classical
  set L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r with hL
  have deg (b : α) : (L.filter (b ∈ ·)).card ≤ 2 := fan_degree' X c edges ha r b
  have ex := exchange (X.erase a) L (fun b B => b ∈ B)
  have each (B) (hB : B ∈ L) : ((X.erase a).filter (· ∈ B)).card = 2 := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hB).1
    rw [← sz]; congr 1; ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [sum_congr rfl each, sum_const, smul_eq_mul] at ex
  have up : ∑ b ∈ X.erase a, (L.filter (b ∈ ·)).card ≤ ∑ b ∈ X.erase a, 2 := sum_le_sum fun b _ => deg b
  rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hX] at up
  omega


end OMA.DenseMany

namespace OMA.DenseMany
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- The dense excess at one vertex is at most `864` per dense radius. -/
lemma ex_vertex_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) (R : Finset ℝ)
    (thin : ∀ r, r ∉ R → (((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r).card ≤ 12) :
    ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤ 864 * R.card := by
  have conv : ∀ r, (((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r) =
      ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T = r) := by
    intro r
    congr 1
    exact filter_congr (fun T _ => singleton_subset_iff.symm)
  have m36 : ∀ r, ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r)).card ≤ 36 := by
    intro r
    rw [conv]
    exact vertex_fiber X c a r 36 (fan_le X c hX edges ha r)
  have term : ∀ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤
      if c g ∈ R then 24 else 0 := by
    intro g _
    split_ifs with h
    · have := m36 (c g); omega
    · have := vertex_fiber X c a (c g) 12 (thin (c g) h)
      rw [← conv] at this
      omega
  refine (sum_le_sum term).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  have sub : (((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => c g ∈ R) ⊆
      R.biUnion (fun r => (((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r)) := by
    intro g hg
    obtain ⟨hg, hR⟩ := mem_filter.mp hg
    exact mem_biUnion.mpr ⟨c g, hR, mem_filter.mpr ⟨hg, rfl⟩⟩
  have le : ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => c g ∈ R)).card ≤ 36 * R.card := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc _ ≤ ∑ r ∈ R, 36 := sum_le_sum (fun r _ => m36 r)
      _ = 36 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

end OMA.DenseMany

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Dense excess at least `37 * 630` and some vertex with two distinct dense radii.
For a vertex `a` and a radius `r`, let `m` be the number of triangles through `a` of
circumradius `r`; the double sum adds `m - 12` (truncated at zero) once for each of those
`m` triangles, so a dense pair (`m ≥ 13`) contributes `m * (m - 12) ≤ 864`. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- Dense excess at least `37 * 630` and at most one dense radius at every vertex. Since a
vertex with a single dense radius contributes at most `36 * 24 = 864`, at least 27 distinct
vertices are dense; this consequence is included as a hypothesis (it is proved in `main`). -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  (∀ a ∈ X, ∀ r s : ℝ,
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card →
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card →
    r = s) →
  27 ≤ (X.filter (fun a => ∃ r : ℝ,
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card)).card →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1.H3 := by
  intro two one X size gp a ha r rich
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have excess : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) =
      ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    congr 2
    ext U
    simp only [mem_filter]
    constructor
    · rintro ⟨hU, bU, h⟩
      exact ⟨⟨hU, bU⟩, (same T hT3 U hU).mp h⟩
    · rintro ⟨⟨hU, bU⟩, h⟩
      exact ⟨hU, bU, (same T hT3 U hU).mpr h⟩
  by_cases big : 23310 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  · by_cases h : ∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
        13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
        13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card
    · exact two X size gp big h
    · have uniq : ∀ b ∈ X, ∀ r s : ℝ,
          13 ≤ (((X.erase b).powersetCard 2).filter (fun B => OnCircleOfRadius (insert b B) r)).card →
          13 ≤ (((X.erase b).powersetCard 2).filter (fun B => OnCircleOfRadius (insert b B) s)).card →
          r = s := by
        intro b hb r s hr hs
        by_contra ne
        exact h ⟨b, hb, r, s, ne, hr, hs⟩
      refine one X size gp big uniq ?_
      have colors : ∀ v ∈ X, ∀ s : ℝ,
          (((X.erase v).powersetCard 2).filter (fun B => OnCircleOfRadius (insert v B) s)).card =
          (((X.erase v).powersetCard 2).filter (fun B => c (insert v B) = s)).card := by
        intro v hv s
        congr 1
        apply filter_congr
        intro B hB
        obtain ⟨sub, sz⟩ := mem_powersetCard.mp hB
        have an : v ∉ B := fun h => notMem_erase v X (sub h)
        exact (track _ (insert_subset hv (sub.trans (erase_subset ..))) (by simp [an, sz]) s).symm
      have per : ∀ v ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (v ∈ ·)),
          (((((X.powersetCard 3).filter (v ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤
          864 * (if ∃ r : ℝ, 13 ≤ (((X.erase v).powersetCard 2).filter
            (fun B => OnCircleOfRadius (insert v B) r)).card then 1 else 0) := by
        intro v hv
        by_cases hd : ∃ r : ℝ, 13 ≤ (((X.erase v).powersetCard 2).filter
            (fun B => OnCircleOfRadius (insert v B) r)).card
        · rw [if_pos hd]
          obtain ⟨r0, h0⟩ := hd
          have e := OMA.DenseMany.ex_vertex_le X c size cap hv {r0} (fun r hr => by
            have : ¬ 13 ≤ (((X.erase v).powersetCard 2).filter
                (fun B => OnCircleOfRadius (insert v B) r)).card :=
              fun h => hr (mem_singleton.mpr (uniq v hv r r0 h h0))
            rw [← colors v hv r]
            omega)
          rw [card_singleton] at e
          exact e
        · rw [if_neg hd]
          have e := OMA.DenseMany.ex_vertex_le X c size cap hv ∅ (fun r _ => by
            have : ¬ 13 ≤ (((X.erase v).powersetCard 2).filter
                (fun B => OnCircleOfRadius (insert v B) r)).card := fun h => hd ⟨r, h⟩
            rw [← colors v hv r]
            omega)
          rw [card_empty] at e
          exact e
      have tot := sum_le_sum per
      rw [← mul_sum, ← card_filter, ← excess] at tot
      omega
  · rw [excess] at big
    obtain ⟨Y, yx, sy, injective⟩ := OMA.DenseMany.rainbow_refined X c size cap (by omega)
    refine ⟨Y, yx, sy, ?_⟩
    intro T ty U uy st su ne s hr hs
    apply ne
    exact injective (mem_powersetCard.mpr ⟨ty, st⟩) (mem_powersetCard.mpr ⟨uy, su⟩)
      (((track T (Subset.trans ty yx) st s).mpr hr).trans
        ((track U (Subset.trans uy yx) su s).mpr hs).symm)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3
