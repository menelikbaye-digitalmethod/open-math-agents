import OMAReductions.R_Erdos865_erdos_865_variants_sos_R1_H2_R1


/-!
# The four-vertex upper bound for Erdős problem 865

This file proves the base case of the Erdős–Sós upper-bound induction with
constant 21/32. The combinatorial argument is G1's round 9, sections 1–4.
It uses the supplied formalization of Cipollini's three-point theorem and the
dense-doubles implication from the merged OMA proof of the coarse upper bound.

The finite estimate is `OMA.Four.finite_four`. It combines a localized
triangle with an edge between two multiples of four. The triangle bounds
the occupied upper-half positions in residue class 2 modulo 4 from above.
The common odd neighbors of the edge bound the same count from below.
`OMA.Four.asymptotic_four` removes simultaneous doubles and absorbs the
explicit logarithmic error to give the statement for arbitrary interval lengths.
-/

/-!
# The three-point bound of Cipollini for Erdős–Sós pairwise sums

An independent formalization from the seven-page paper, arXiv:2606.29361v1.
Folded residues are their natural representatives between zero and the modulus.
We clear denominators throughout the finite counting and the induction on length.
-/
namespace OMA.Cipollini

open Finset Filter

/-- A distinct pair of elements has the prescribed ordinary sum. -/
def PairSum (B : Finset ℕ) (n : ℕ) : Prop := ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x+y = n

/-- A residue has representations both below and above the fold. -/
noncomputable def collisions (m : ℕ) (B : Finset ℕ) : Finset ℕ := by
  classical
  exact (Ioo 0 m).filter fun r => PairSum B r ∧ PairSum B (m+r)

private theorem mem_coll {m r : ℕ} {B : Finset ℕ} : r ∈ collisions m B ↔
    (0 < r ∧ r < m) ∧ PairSum B r ∧ PairSum B (m+r) := by
  classical
  simp [collisions]

/-- No distinct pair sums to the pivot or back into B, with either choice of wrap. -/
def Admissible (m : ℕ) (B : Finset ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x+y ≠ m ∧ ∀ r ∈ B, x+y ≠ r ∧ x+y ≠ m+r

private theorem pair_mono {B D : Finset ℕ} (h : B ⊆ D) {n : ℕ} :
    PairSum B n → PairSum D n := by
  rintro ⟨x,hx,y,hy,hne,eq⟩
  exact ⟨x,h hx,y,h hy,hne,eq⟩

private theorem collisions_mono {B D : Finset ℕ} (h : B ⊆ D) (m : ℕ) :
    collisions m B ⊆ collisions m D := by
  intro r hr
  obtain ⟨hb,lo,hi⟩ := mem_coll.mp hr
  exact mem_coll.mpr ⟨hb,pair_mono h lo,pair_mono h hi⟩

private theorem adm_mono {B D : Finset ℕ} {m : ℕ} (h : B ⊆ D) (a : Admissible m D) :
    Admissible m B := by
  intro x hx y hy ne
  obtain ⟨hp,hs⟩ := a x (h hx) y (h hy) ne
  exact ⟨hp,fun r hr => hs r (h hr)⟩

private def reflect (m : ℕ) (B : Finset ℕ) := B.image (fun x => m-x)

private theorem reflect_range {B : Finset ℕ} {m : ℕ} (hb : B ⊆ Ioo 0 m) :
    reflect m B ⊆ Ioo 0 m := by
  intro x hx
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
  have := mem_Ioo.mp (hb hb')
  exact mem_Ioo.mpr ⟨by omega,by omega⟩

private theorem reflect_card {B : Finset ℕ} {m : ℕ} (hb : B ⊆ Ioo 0 m) :
    (reflect m B).card = B.card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  have := mem_Ioo.mp (hb hx)
  have := mem_Ioo.mp (hb hy)
  change m-x = m-y at eq
  omega

private theorem reflect_twice {B : Finset ℕ} {m : ℕ} (hb : B ⊆ Ioo 0 m) :
    reflect m (reflect m B) = B := by
  ext r
  constructor
  · intro hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_Ioo.mp (hb hy)
    rwa [show m-(m-y) = y by omega]
  · intro hr
    have := mem_Ioo.mp (hb hr)
    exact mem_image.mpr ⟨m-r,mem_image_of_mem _ hr,by omega⟩

private theorem reflect_adm {B : Finset ℕ} {m : ℕ} (hb : B ⊆ Ioo 0 m) (ad : Admissible m B) :
    Admissible m (reflect m B) := by
  intro x hx y hy hne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have bu := mem_Ioo.mp (hb hu)
  have bv := mem_Ioo.mp (hb hv)
  obtain ⟨pivot,sum⟩ := ad u hu v hv (by rintro rfl; exact hne rfl)
  refine ⟨by dsimp at *; omega,?_⟩
  intro r hr
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
  have bw := mem_Ioo.mp (hb hw)
  obtain ⟨low,high⟩ := sum w hw
  dsimp
  constructor <;> omega

private theorem reflect_pair {B : Finset ℕ} {m n : ℕ} (hb : B ⊆ Ioo 0 m) :
    PairSum B n → PairSum (reflect m B) (2*m-n) := by
  rintro ⟨x,hx,y,hy,ne,rfl⟩
  have := mem_Ioo.mp (hb hx)
  have := mem_Ioo.mp (hb hy)
  exact ⟨m-x,mem_image_of_mem _ hx,m-y,mem_image_of_mem _ hy,by omega,by omega⟩

private theorem reflect_collision {B : Finset ℕ} {m r : ℕ} (hb : B ⊆ Ioo 0 m)
    (h : r ∈ collisions m B) : m-r ∈ collisions m (reflect m B) := by
  obtain ⟨br,hlo,hhi⟩ := mem_coll.mp h
  have low := reflect_pair hb hhi
  have high := reflect_pair hb hlo
  exact mem_coll.mpr ⟨⟨by omega,by omega⟩,(by rwa [show 2*m-(m+r) = m-r by omega] at low),
    (by rwa [show 2*m-r = m+(m-r) by omega] at high)⟩

/-- Reflection exchanges low and high sums and reflects their common residues. -/
private theorem reflect_collisions {B : Finset ℕ} {m : ℕ} (hb : B ⊆ Ioo 0 m) :
    collisions m (reflect m B) = reflect m (collisions m B) := by
  ext r
  constructor
  · intro hr
    have br := (mem_coll.mp hr).1
    have h := reflect_collision (reflect_range hb) hr
    rw [reflect_twice hb] at h
    exact mem_image.mpr ⟨m-r,h,by omega⟩
  · intro hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact reflect_collision hb hx

private theorem union_four (A B C D : Finset ℕ) :
    A.card+B.card+C.card+D.card ≤ (A ∪ B ∪ C ∪ D).card+
      (A∩B).card+(A∩C).card+(A∩D).card+(B∩C).card+(B∩D).card+(C∩D).card := by
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A∪B) C
  have h3 := card_union_add_card_inter (A∪B∪C) D
  simp only [union_inter_distrib_right] at h2 h3
  have := card_union_le (A∩C) (B∩C)
  have := card_union_le (A∩D) (B∩D)
  have := card_union_le (A∩D ∪ B∩D) (C∩D)
  omega

private theorem atMostOne {S : Finset ℕ} (v : ℕ) (h : ∀ x ∈ S, x = v) : S.card ≤ 1 :=
  card_le_one.mpr (fun x hx y hy => (h x hx).trans (h y hy).symm)

private theorem atMostTwo {S : Finset ℕ} (v w : ℕ) (h : ∀ x ∈ S, x = v ∨ x = w) :
    S.card ≤ 2 :=
  (card_le_card (show S ⊆ {v,w} from fun x hx => by simpa using h x hx)).trans card_le_two

/-- Case 2 of Lemma 2.1. Use natural representatives for the four cyclic sets;
in the fourth set the two possible lifts have sums β and m+β. -/
private theorem fourSets {m a b : ℕ} {B : Finset ℕ}
    (bound : B ⊆ Ioo 0 m) (ad : Admissible m B) (ha : a ∈ B) (hb : b ∈ B)
    (hab : a < b) (first : ∀ x ∈ B, a ≤ x) (second : ∀ x ∈ B, x ≠ a → b ≤ x)
    (low : a+b < m) (no : a+b ∉ collisions m B) : 4*B.card ≤ m+8 := by
  classical
  let R := reflect m B
  let T := (B.erase a).image (fun x => x-a)
  let flip (x : ℕ) := if x ≤ b then b-x else m+b-x
  let V := (B.erase b).image flip
  have aI := mem_Ioo.mp (bound ha)
  have bI := mem_Ioo.mp (bound hb)
  have rmem {z : ℕ} (hz : z ∈ R) : ∃ u ∈ B, z+u = m := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    have := mem_Ioo.mp (bound hu)
    exact ⟨u,hu,by omega⟩
  have tmem {z : ℕ} (hz : z ∈ T) : ∃ u ∈ B, u ≠ a ∧ z+a = u := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨ne,mem⟩ := mem_erase.mp hu
    exact ⟨u,mem,ne,Nat.sub_add_cancel (first u mem)⟩
  have fl (x : ℕ) (hx : x ∈ B) (ne : x ≠ b) :
      (0 < flip x ∧ flip x < m) ∧ (flip x+x=b ∨ flip x+x=m+b) := by
    have := mem_Ioo.mp (bound hx)
    unfold flip
    split <;> omega
  have vmem {z : ℕ} (hz : z ∈ V) : ∃ u ∈ B, u ≠ b ∧ (z+u=b ∨ z+u=m+b) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨ne,mem⟩ := mem_erase.mp hu
    exact ⟨u,mem,ne,(fl u mem ne).2⟩
  have tr : T ⊆ Ioo 0 m := by
    intro z hz
    obtain ⟨u,hu,ne,h⟩ := tmem hz
    have := mem_Ioo.mp (bound hu)
    exact mem_Ioo.mpr ⟨by omega,by omega⟩
  have vr : V ⊆ Ioo 0 m := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_Ioo.mpr (fl u (mem_erase.mp hu).2 (mem_erase.mp hu).1).1
  have tcard : T.card = B.card-1 := by
    rw [show T.card = (B.erase a).card from card_image_of_injOn (by
      intro u hu v hv eq
      have := first u (mem_erase.mp hu).2
      have := first v (mem_erase.mp hv).2
      change u-a = v-a at eq
      omega),card_erase_of_mem ha]
  have vcard : V.card = B.card-1 := by
    rw [show V.card = (B.erase b).card from card_image_of_injOn (by
      intro u hu v hv eq
      obtain ⟨nu,mu⟩ := mem_erase.mp hu
      obtain ⟨nv,mv⟩ := mem_erase.mp hv
      have := mem_Ioo.mp (bound mu)
      have := mem_Ioo.mp (bound mv)
      have := (fl u mu nu).2
      have := (fl v mv nv).2
      change flip u = flip v at eq
      omega),card_erase_of_mem hb]
  have br {z : ℕ} (hz : z ∈ B∩R) : z+z=m := by
    obtain ⟨hB,hR⟩ := mem_inter.mp hz
    obtain ⟨u,hu,eq⟩ := rmem hR
    by_cases ne : z = u
    · simpa [ne] using eq
    · exact ((ad z hB u hu ne).1 eq).elim
  have bt : (B∩T).card ≤ 1 := by
    apply atMostOne a
    intro z hz
    obtain ⟨hB,hT⟩ := mem_inter.mp hz
    obtain ⟨u,hu,_,eq⟩ := tmem hT
    by_contra ne
    exact ((ad z hB a ha ne).2 u hu).1 eq
  have bv : (B∩V).card ≤ 2 := by
    apply atMostTwo (b/2) ((m+b)/2)
    intro z hz
    obtain ⟨hB,hV⟩ := mem_inter.mp hz
    obtain ⟨u,hu,_,eq⟩ := vmem hV
    by_cases ne : z = u
    · omega
    · obtain ⟨n1,n2⟩ := (ad z hB u hu ne).2 b hb
      omega
  have rt : (R∩T).card ≤ 1 := by
    apply atMostOne (m-(m+a)/2)
    intro z hz
    obtain ⟨hR,hT⟩ := mem_inter.mp hz
    obtain ⟨u,hu,h1⟩ := rmem hR
    obtain ⟨v,hv,_,h2⟩ := tmem hT
    by_cases ne : u = v
    · omega
    · have h := ((ad u hu v hv ne).2 a ha).2
      omega
  have rv : (R∩V).card ≤ 1 := by
    apply atMostOne (m-b)
    intro z hz
    obtain ⟨hR,hV⟩ := mem_inter.mp hz
    obtain ⟨u,hu,h1⟩ := rmem hR
    obtain ⟨v,hv,_,h2⟩ := vmem hV
    by_cases ne : u = b
    · omega
    · obtain ⟨n1,n2⟩ := (ad u hu b hb ne).2 v hv
      omega
  have tv : (T∩V).card ≤ 2 := by
    apply atMostTwo (b-a) ((m+a+b)/2-a)
    intro z hz
    obtain ⟨hT,hV⟩ := mem_inter.mp hz
    obtain ⟨u,hu,nu,eq⟩ := tmem hT
    obtain ⟨v,hv,_,small|large⟩ := vmem hV
    · have := second u hu nu
      have := first v hv
      omega
    · by_cases ne : u = v
      · omega
      · exfalso
        exact no (mem_coll.mpr ⟨⟨by omega,low⟩,⟨a,ha,b,hb,hab.ne,rfl⟩,u,hu,v,hv,ne,by omega⟩)
  have whole : B ∪ R ∪ T ∪ V ⊆ Ioo 0 m :=
    union_subset (union_subset (union_subset bound (reflect_range bound)) tr) vr
  have capacity := card_le_card whole
  rw [Nat.card_Ioo] at capacity
  have count := union_four B R T V
  have rc : R.card = B.card := reflect_card bound
  have bc := card_pos.mpr (show B.Nonempty from ⟨a,ha⟩)
  by_cases even : m%2=0
  · have mids : (B∩R).card ≤ 1 := atMostOne (m/2) (fun _ hz => by have := br hz; omega)
    omega
  · have empty : B∩R = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ hz => by have := br hz; omega)
    rw [empty,card_empty] at count
    omega

/-- Delete the minimum when the smallest sum occurs on both sides of the pivot.
Its low representation disappears, hence the collision count also drops. -/
private theorem deletion {m a b : ℕ} {B : Finset ℕ} (hab : a < b)
    (second : ∀ x ∈ B, x ≠ a → b ≤ x) (hit : a+b ∈ collisions m B) :
    (collisions m (B.erase a)).card < (collisions m B).card := by
  have lost : a+b ∉ collisions m (B.erase a) := by
    intro h
    obtain ⟨x,hx,y,hy,_,sum⟩ := (mem_coll.mp h).2.1
    have := second x (mem_erase.mp hx).2 (mem_erase.mp hx).1
    have := second y (mem_erase.mp hy).2 (mem_erase.mp hy).1
    omega
  apply card_lt_card
  exact (ssubset_iff_of_subset (collisions_mono (erase_subset _ _) m)).mpr ⟨_,hit,lost⟩

/-- Lemma 2.1 in cleared form. The proof works for every natural modulus,
including the empty intervals for m = 0 and m = 1. -/
theorem foldedAdditive (m : ℕ) (B : Finset ℕ) (bound : B ⊆ Ioo 0 m)
    (ad : Admissible m B) : 4*B.card ≤ m+8+4*(collisions m B).card := by
  classical
  generalize hn : B.card = n
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases tiny : n ≤ 1
    · omega
    have oriented (D : Finset ℕ) (hd : D.card = n) (bounds : D ⊆ Ioo 0 m)
        (adm : Admissible m D) (lo : ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ x+y < m) :
        4*n ≤ m+8+4*(collisions m D).card := by
      obtain ⟨x,hx,y,hy,ne,xy⟩ := lo
      let nonempty : D.Nonempty := ⟨x,hx⟩
      let a := D.min' nonempty
      have ha : a ∈ D := min'_mem _ _
      have first (z : ℕ) (hz : z ∈ D) : a ≤ z := min'_le _ _ hz
      have others : (D.erase a).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem ha]; omega
      let b := (D.erase a).min' others
      obtain ⟨ba,hb⟩ : b ≠ a ∧ b ∈ D := mem_erase.mp (min'_mem _ others)
      have hab : a < b := lt_of_le_of_ne (first b hb) ba.symm
      have second (z : ℕ) (hz : z ∈ D) (ne : z ≠ a) : b ≤ z :=
        min'_le _ _ (mem_erase.mpr ⟨ne,hz⟩)
      have low : a+b < m := by
        by_cases h : x = a
        · have := second y hy (by omega)
          omega
        · have := second x hx h
          have := first y hy
          omega
      by_cases coll : a+b ∈ collisions m D
      · have decr := deletion hab second coll
        have size := card_erase_of_mem ha
        have h := ih (D.erase a).card (by omega) (D.erase a) ((erase_subset _ _).trans bounds)
          (adm_mono (erase_subset _ _) adm) rfl
        omega
      · have := fourSets bounds adm ha hb hab first second low coll
        omega
    by_cases lo : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x+y < m
    · exact oriented B hn bound ad lo
    · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < B.card by omega)
      have notlo : ¬x+y < m := fun he => lo ⟨x,hx,y,hy,ne,he⟩
      have neq := (ad x hx y hy ne).1
      have := mem_Ioo.mp (bound hx)
      have := mem_Ioo.mp (bound hy)
      have rc := reflect_card bound
      have h := oriented (reflect m B) (rc.trans hn) (reflect_range bound) (reflect_adm bound ad)
        ⟨m-x,mem_image_of_mem _ hx,m-y,mem_image_of_mem _ hy,by omega,by omega⟩
      rw [reflect_collisions bound,reflect_card (fun _ hr => mem_Ioo.mpr (mem_coll.mp hr).1)] at h
      exact h

/-- The triple forbidden in the paper; the three sums need not be distinct from
the three chosen elements. -/
def HasTriple (A : Finset ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a+b ∈ A ∧ a+c ∈ A ∧ b+c ∈ A

private theorem triple_mono {A D : Finset ℕ} (h : A ⊆ D) : HasTriple A → HasTriple D := by
  rintro ⟨x,hx,y,hy,z,hz,d1,d2,d3,s1,s2,s3⟩
  exact ⟨x,h hx,y,h hy,z,h hz,d1,d2,d3,h s1,h s2,h s3⟩

def lower (A : Finset ℕ) (h : ℕ) := Ioo 0 h ∩ A
def upper (A : Finset ℕ) (h : ℕ) := (Ioo 0 h).filter (fun r => h+r ∈ A)
def both (A : Finset ℕ) (h : ℕ) := lower A h ∩ upper A h
def emptyRows (A : Finset ℕ) (h : ℕ) := Ioo 0 h \ (lower A h ∪ upper A h)
noncomputable def losses (A : Finset ℕ) (h : ℕ) := emptyRows A h \ collisions h (both A h)

private theorem both_mem {A : Finset ℕ} {h x : ℕ} : x ∈ both A h ↔
    (0 < x ∧ x < h) ∧ x ∈ A ∧ h+x ∈ A := by
  simp [both,lower,upper]
  tauto

/-- Two distinct occupied pairs cannot have their ordinary sum in A, since
they would form a triple together with the occupied pivot. -/
private theorem noFoldSum {A : Finset ℕ} {h : ℕ} (pivot : h ∈ A) (free : ¬HasTriple A)
    {n : ℕ} (rep : PairSum (both A h) n) : n ∉ A := by
  rintro hn
  obtain ⟨x,hx,y,hy,ne,rfl⟩ := rep
  obtain ⟨bx,mx,sx⟩ := both_mem.mp hx
  obtain ⟨by',my,sy⟩ := both_mem.mp hy
  exact free ⟨x,mx,y,my,h,pivot,ne,bx.2.ne,by'.2.ne,hn,by rwa [add_comm],by rwa [add_comm]⟩

/-- Lemma 3.1, including the full loss term used at both centering pivots. -/
theorem pivotFold {A : Finset ℕ} {h : ℕ} (pos : 0 < h) (pivot : h ∈ A) (free : ¬HasTriple A) :
    4*((lower A h).card+(upper A h).card)+4*(losses A h).card ≤ 5*h+4 := by
  classical
  let B := both A h
  have bounds : B ⊆ Ioo 0 h := fun _ hr => mem_Ioo.mpr (both_mem.mp hr).1
  have adm : Admissible h B := by
    intro x hx y hy ne
    have forb := noFoldSum pivot free (show PairSum B (x+y) from ⟨x,hx,y,hy,ne,rfl⟩)
    refine ⟨fun he => forb (he ▸ pivot),?_⟩
    intro r hr
    obtain ⟨_,lo,hi⟩ := both_mem.mp hr
    exact ⟨fun he => forb (he ▸ lo),fun he => forb (he ▸ hi)⟩
  have colSub : collisions h B ⊆ emptyRows A h := by
    intro r hr
    obtain ⟨br,lo,hi⟩ := mem_coll.mp hr
    refine mem_sdiff.mpr ⟨mem_Ioo.mpr br,?_⟩
    intro covered
    rcases mem_union.mp covered with l|u
    · exact noFoldSum pivot free lo (mem_inter.mp l).2
    · exact noFoldSum pivot free hi (mem_filter.mp u).2
  have un : lower A h ∪ upper A h ⊆ Ioo 0 h :=
    union_subset inter_subset_left (filter_subset _ _)
  have h1 := card_union_add_card_inter (lower A h) (upper A h)
  have h2 := card_sdiff_add_card_eq_card un
  have h3 := card_sdiff_add_card_eq_card colSub
  change (lower A h ∪ upper A h).card+B.card = _ at h1
  change (emptyRows A h).card+_ = _ at h2
  change (losses A h).card+_ = _ at h3
  rw [Nat.card_Ioo] at h2
  have := foldedAdditive h B bounds adm
  omega

/-- Everything beyond the two folded rows lies at h or in [2h,N].
Keeping 2h in the last interval also handles the central pivot exactly. -/
private theorem coverFold {N h : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 N) :
    A.card ≤ (lower A h).card+(upper A h).card+1+(N+1-2*h) := by
  let Y := (upper A h).image (fun r => h+r)
  have cover : A ⊆ lower A h ∪ Y ∪ {h} ∪ Icc (2*h) N := by
    intro x hx
    obtain ⟨pos,last⟩ := mem_Icc.mp (bound hx)
    by_cases small : x < h
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨mem_Ioo.mpr ⟨pos,small⟩,hx⟩)))
    by_cases eq : x = h
    · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr eq))
    by_cases tail : 2*h ≤ x
    · exact mem_union_right _ (mem_Icc.mpr ⟨tail,last⟩)
    have rep : h+(x-h) = x := by omega
    have hm : x-h ∈ upper A h := mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,by simpa only [rep] using hx⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x-h,hm,rep⟩)))
  have size := card_le_card cover
  have c1 := card_union_le (lower A h) Y
  have c2 := card_union_le (lower A h ∪ Y) {h}
  have c3 := card_union_le (lower A h ∪ Y ∪ {h}) (Icc (2*h) N)
  have c4 : Y.card ≤ (upper A h).card := card_image_le
  rw [card_singleton] at c2
  rw [Nat.card_Icc] at c3
  omega

/-- Section 4.1. The empty rows between max(p,N-q) and q have no wrapped
representation, because both summands of a wrapped pair are at most N-q. -/
private theorem centerAbove {H p q : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 (2*H))
    (free : ¬HasTriple A) (pivot : q ∈ A) (pH : p ≤ H) (Hq : H ≤ q)
    (gap : ∀ r, p < r → r < q → r ∉ A) (side : q-H ≤ 4*(H-p)) :
    4*A.card ≤ 5*H+24 := by
  obtain ⟨pos,qmax⟩ := mem_Icc.mp (bound pivot)
  let I := Ioo (max p (2*H-q)) q
  have saved : I ⊆ losses A q := by
    intro r hr
    obtain ⟨hl,hrq⟩ := mem_Ioo.mp hr
    have hp : p < r := (le_max_left _ _).trans_lt hl
    have ht : 2*H-q < r := (le_max_right _ _).trans_lt hl
    have missed : r ∈ emptyRows A q := by
      refine mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨by omega,hrq⟩,?_⟩
      intro cv
      rcases mem_union.mp cv with l|u
      · exact gap r hp hrq (mem_inter.mp l).2
      · have := (mem_Icc.mp (bound (mem_filter.mp u).2)).2
        omega
    refine mem_sdiff.mpr ⟨missed,?_⟩
    intro col
    obtain ⟨x,hx,y,hy,_,eq⟩ := (mem_coll.mp col).2.2
    have xcap := (mem_Icc.mp (bound (both_mem.mp hx).2.2)).2
    have ycap := (mem_Icc.mp (bound (both_mem.mp hy).2.2)).2
    omega
  have cost := card_le_card saved
  change (Ioo (max p (2*H-q)) q).card ≤ _ at cost
  rw [Nat.card_Ioo] at cost
  have fold := pivotFold (by omega) pivot free
  have total := coverFold (h := q) bound
  rcases le_total p (2*H-q) with hmax|hmax
  · rw [max_eq_right hmax] at cost
    omega
  · rw [max_eq_left hmax] at cost
    omega

/-- Section 4.2. For a lower pivot p, the first g-1 second entries fall in the
gap. Their absent first entries can be charged in full, using a shorter instance. -/
private theorem centerBelow {H p q : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 (2*H))
    (free : ¬HasTriple A) (pivot : p ∈ A) (top : q ∈ A) (pH : p ≤ H) (Hq : H ≤ q)
    (gap : ∀ r, p < r → r < q → r ∉ A) (side : 4*(H-p) < q-H)
    (ih : ∀ j < H, ∀ S ⊆ Icc 1 (2*j), ¬HasTriple S → 4*S.card ≤ 5*j+24) :
    4*A.card ≤ 5*H+24 := by
  obtain ⟨pos,_⟩ := mem_Icc.mp (bound pivot)
  have qmax := (mem_Icc.mp (bound top)).2
  by_cases big : p < q-p
  · have cover : A ⊆ Icc 1 p ∪ Icc q (2*H) := by
      intro x hx
      obtain ⟨hx1,hxN⟩ := mem_Icc.mp (bound hx)
      by_cases left : x ≤ p
      · exact mem_union_left _ (mem_Icc.mpr ⟨hx1,left⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨by by_contra! lt; exact gap x (by omega) lt hx,hxN⟩)
    have total := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc,Nat.card_Icc] at total
    omega
  let t := q-p-1
  let S := Icc 1 t ∩ A
  let I := Icc 1 t \ S
  have tcap : t < p := by dsimp [t]; omega
  have unpaired (r : ℕ) (hr : r ∈ Icc 1 t) : p+r ∉ A := by
    obtain ⟨hpos,hl⟩ := mem_Icc.mp hr
    apply gap <;> dsimp [t] at * <;> omega
  have saved : I ⊆ losses A p := by
    intro r hr
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hr
    obtain ⟨rpos,rcap⟩ := mem_Icc.mp ht
    have missed : r ∈ emptyRows A p := by
      refine mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨rpos,by omega⟩,?_⟩
      intro cv
      rcases mem_union.mp cv with l|u
      · exact hs (mem_inter.mpr ⟨ht,(mem_inter.mp l).2⟩)
      · exact unpaired r ht (mem_filter.mp u).2
    refine mem_sdiff.mpr ⟨missed,?_⟩
    intro col
    obtain ⟨x,hx,y,_,_,eq⟩ := (mem_coll.mp col).2.1
    obtain ⟨xb,_,xhit⟩ := both_mem.mp hx
    exact unpaired x (mem_Icc.mpr ⟨xb.1,by omega⟩) xhit
  have penalty := card_le_card saved
  have fold := pivotFold pos pivot free
  have total := coverFold (h := p) bound
  by_cases small : H-p ≤ 3
  · omega
  let j := (t+1)/2
  have shorter : j < H := by dsimp [j]; omega
  have clipped : S ⊆ Icc 1 (2*j) := by
    intro x hx
    obtain ⟨l,r⟩ := mem_Icc.mp (mem_inter.mp hx).1
    exact mem_Icc.mpr ⟨l,by dsimp [j]; omega⟩
  have ind := ih j shorter S clipped (fun h => free (triple_mono inter_subset_right h))
  have holes : I.card+S.card = t := by
    simpa [I,Nat.card_Icc] using card_sdiff_add_card_eq_card (show S ⊆ Icc 1 t from inter_subset_left)
  have tlarge : 5*(H-p) ≤ t := by dsimp [t]; omega
  dsimp [j] at ind
  omega

/-- Inequality (6), including the empty interval. -/
theorem evenBound (H : ℕ) (A : Finset ℕ) (bound : A ⊆ Icc 1 (2*H))
    (free : ¬HasTriple A) : 4*A.card ≤ 5*H+24 := by
  classical
  induction H using Nat.strong_induction_on generalizing A with
  | h H ih =>
    let L := A ∩ Icc 1 H
    let R := A ∩ Icc H (2*H)
    by_cases hasL : L.Nonempty
    · by_cases hasR : R.Nonempty
      · let p := L.max' hasL
        let q := R.min' hasR
        obtain ⟨hp,bp⟩ := mem_inter.mp (max'_mem L hasL)
        obtain ⟨hq,bq⟩ := mem_inter.mp (min'_mem R hasR)
        have pH : p ≤ H := (mem_Icc.mp bp).2
        have Hq : H ≤ q := (mem_Icc.mp bq).1
        have gap (r : ℕ) (pr : p < r) (rq : r < q) (hr : r ∈ A) : False := by
          obtain ⟨pos,top⟩ := mem_Icc.mp (bound hr)
          by_cases low : r ≤ H
          · exact pr.not_ge (le_max' L r (mem_inter.mpr ⟨hr,mem_Icc.mpr ⟨pos,low⟩⟩))
          · exact rq.not_ge (min'_le R r (mem_inter.mpr ⟨hr,mem_Icc.mpr ⟨by omega,top⟩⟩))
        rcases le_or_gt (q-H) (4*(H-p)) with side|side
        · exact centerAbove bound free hq pH Hq gap side
        · exact centerBelow bound free hp hq pH Hq gap side ih
      · have left : A ⊆ Icc 1 H := by
          intro x hx
          obtain ⟨pos,top⟩ := mem_Icc.mp (bound hx)
          refine mem_Icc.mpr ⟨pos,?_⟩
          by_contra! big
          exact hasR ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨big.le,top⟩⟩⟩
        have := card_le_card left
        rw [Nat.card_Icc] at this
        omega
    · have right : A ⊆ Ioc H (2*H) := by
        intro x hx
        obtain ⟨pos,top⟩ := mem_Icc.mp (bound hx)
        refine mem_Ioc.mpr ⟨?_,top⟩
        by_contra! small
        exact hasL ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨pos,small⟩⟩⟩
      have := card_le_card right
      rw [Nat.card_Ioc] at this
      omega

/-- Embed [1,N] into the next even interval. For N even the additive constant is
6. For arbitrary N, the ceiling costs at most another 5/8. -/
theorem finiteBound (N : ℕ) (A : Finset ℕ) (bound : A ⊆ Icc 1 N) (free : ¬HasTriple A) :
    8*A.card ≤ 5*N+53 := by
  let H := (N+1)/2
  have sub : A ⊆ Icc 1 (2*H) := bound.trans (Icc_subset_Icc_right (by dsimp [H]; omega))
  have h := evenBound H A sub free
  dsimp [H] at h
  omega

/-- The paper's additive estimate gives a uniform sufficient threshold, for every N. -/
theorem atThreshold (N : ℕ) (A : Finset ℕ) (bound : A ⊆ Icc 1 N)
    (size : (5/8 : ℝ)*N+7 ≤ A.card) : HasTriple A := by
  by_contra free
  have h : 8*(A.card : ℝ) ≤ 5*(N : ℝ)+53 := by exact_mod_cast finiteBound N A bound free
  linarith

/-- Convert the named three witnesses to the exact finite-set conclusion used in H2. -/
private theorem threeSet {A : Finset ℕ} (h : HasTriple A) :
    ∃ S ⊆ A, S.card = 3 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,sab,sac,sbc⟩ := h
  refine ⟨{a,b,c},?_,card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  · intro x hx y hy ne
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | rwa [add_comm]

/-- Finite form with the exact set-of-three witness from the R1 induction. -/
theorem finiteBoundSet (N : ℕ) (A : Finset ℕ) (bound : A ⊆ Icc 1 N)
    (free : ¬ ∃ S ⊆ A, S.card = 3 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A) :
    8*A.card ≤ 5*N+53 :=
  finiteBound N A bound (fun h => free (threeSet h))

/-- The k=3 base in the exact density and finite-set witness syntax of the R1 H2
body. The sum reduces to 1/4, giving threshold (5/8+ε)N. -/
theorem baseThree :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ (N : ℕ) in atTop, ∀ A ⊆ Icc 1 N,
      ((1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 ((3 : ℕ) - 2), (1 / 4 : ℝ) ^ r) + ε) * N ≤ A.card →
      ∃ S ⊆ A, S.card = 3 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (7/ε)
  filter_upwards [eventually_ge_atTop n] with N hN
  intro A bound size
  have prod : 7 < (N : ℝ)*ε := (div_lt_iff₀ hε).mp (hn.trans_le (by exact_mod_cast hN))
  norm_num at size
  exact threeSet (atThreshold N A bound (by nlinarith))

end OMA.Cipollini


/-! The dense-doubles implication from OMA’s merged proof of the coarse upper bound. -/
namespace OMA
open Finset Filter
namespace Star

/-! ### Cast helpers for natural division -/

lemma cast_div_le (a k : ℕ) (hk : 0 < k) : ((a / k : ℕ) : ℝ) ≤ (a : ℝ) / k := by
  rw [le_div_iff₀ (by exact_mod_cast hk : (0:ℝ) < k)]
  calc ((a / k : ℕ) : ℝ) * k = ((a / k * k : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ (a : ℝ) := by exact_mod_cast Nat.div_mul_le_self a k

lemma cast_div_lt_mul_add (a k : ℕ) (hk : 0 < k) : (a : ℝ) < ((a / k : ℕ) : ℝ) * k + k := by
  have h2 : (a / k) * k + a % k = a := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod a k
  have h : ((a / k : ℕ) : ℝ) * k + ((a % k : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast h2
  have hmod : ((a % k : ℕ) : ℝ) < k := by exact_mod_cast Nat.mod_lt a hk
  linarith

lemma cast_div_gt_sub_one (a k : ℕ) (hk : 0 < k) : (a : ℝ) / k - 1 < ((a / k : ℕ) : ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := cast_div_lt_mul_add a k hk
  have h2 : (a : ℝ) / k < ((a / k : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hk']
    have h3 : (((a / k : ℕ) : ℝ) + 1) * k = ((a / k : ℕ) : ℝ) * k + k := by ring
    linarith
  linarith

/-! ### Grids -/

/-- Roth threshold for density `δ/2` (parameter of `roth_3ap_theorem_nat`). -/
noncomputable def mB (δ : ℝ) : ℕ := cornersTheoremBound (δ / 6)

lemma mB_pos (δ : ℝ) : 1 ≤ mB δ := by
  unfold mB cornersTheoremBound
  omega

/-- The grid of residue `r ∈ [1, d]` in `[1, N]`: the set `{r + j * d | j < (N-r)/d + 1}`. -/
def grid (N d r : ℕ) : Finset ℕ :=
  (Finset.range ((N - r) / d + 1)).image (fun j => r + j * d)

/-- Residue representative in `[1, d]`. -/
def res (d x : ℕ) : ℕ := (x - 1) % d + 1

lemma res_le (d x : ℕ) (hd : 1 ≤ d) : 1 ≤ res d x ∧ res d x ≤ d := by
  have h1 : (x - 1) % d < d := Nat.mod_lt (x - 1) hd
  unfold res
  omega

lemma mem_grid {N d r x : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd1 : 1 ≤ d) (hrN : r ≤ N) :
    x ∈ grid N d r ↔ x ∈ Finset.Icc 1 N ∧ (x - 1) % d = (r - 1) % d := by
  constructor
  · intro hx
    simp only [grid, mem_image, mem_range] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    have hjd : j * d ≤ (N - r) / d * d := Nat.mul_le_mul_right d (Nat.le_of_lt_succ hj)
    have hjd2 : (N - r) / d * d ≤ N - r := Nat.div_mul_le_self _ _
    have hxr : j * d ≤ N - r := Nat.le_trans hjd hjd2
    have hx1 : x = r + j * d := by omega
    refine ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩, ?_⟩
    · omega
    · have hsplit : x - 1 = (r - 1) + j * d := by omega
      rw [hsplit, Nat.add_mul_mod_self_right]
  · rintro ⟨hx, hxmod⟩
    simp only [Finset.mem_Icc] at hx
    obtain ⟨hx1, hxN⟩ := hx
    have hd0 : 0 < d := hd1
    have hq : (x / d) * d + x % d = x := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod x d
    have hs_lt : x % d < d := Nat.mod_lt x hd0
    rcases Nat.eq_zero_or_pos (x % d) with hs0 | hs0
    · -- x % d = 0: x is a multiple of d; then r = d
      have hxd : (x / d) * d = x := by omega
      have hqpos : 1 ≤ x / d := by
        by_contra hcon
        have h0 : x / d = 0 := Nat.lt_one_iff.1 (Nat.not_le.1 hcon)
        rw [h0, Nat.zero_mul] at hxd
        omega
      have hge : d ≤ x := by rw [← hxd]; exact Nat.le_mul_of_pos_left d hqpos
      have hmodx1 : (x - 1) % d = d - 1 := by
        have hsplit : x - 1 = (d - 1) + (x / d - 1) * d := by
          have hexp : (x / d - 1) * d = (x / d) * d - d := by rw [Nat.sub_mul, Nat.one_mul]
          rw [hexp, hxd]
          omega
        rw [hsplit, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hr_eq : r = d := by
        have h1 : (r - 1) % d = d - 1 := by rw [← hxmod]; exact hmodx1
        have h2 : r - 1 < d := by omega
        rw [Nat.mod_eq_of_lt h2] at h1
        omega
      simp only [grid, mem_image, mem_range]
      refine ⟨x / d - 1, ?_, ?_⟩
      · show x / d - 1 < (N - r) / d + 1
        rw [hr_eq]
        have hexp : (x / d - 1) * d = (x / d) * d - d := by rw [Nat.sub_mul, Nat.one_mul]
        have hmul : (x / d - 1) * d ≤ N - d := by omega
        exact Nat.lt_succ_of_le (Nat.le_div_iff_mul_le hd0 |>.2 hmul)
      · show r + (x / d - 1) * d = x
        rw [hr_eq]
        have hexp : (x / d - 1) * d = (x / d) * d - d := by rw [Nat.sub_mul, Nat.one_mul]
        omega
    · -- x % d ≥ 1: then r = x % d
      have hmodx1 : (x - 1) % d = x % d - 1 := by
        have hsplit : x - 1 = (x % d - 1) + (x / d) * d := by omega
        rw [hsplit, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hr_eq : r = x % d := by
        have h1 : (r - 1) % d = x % d - 1 := by rw [← hxmod]; exact hmodx1
        have h2 : r - 1 < d := by omega
        rw [Nat.mod_eq_of_lt h2] at h1
        omega
      simp only [grid, mem_image, mem_range]
      refine ⟨x / d, ?_, ?_⟩
      · show x / d < (N - r) / d + 1
        rw [hr_eq]
        have hmul : (x / d) * d ≤ N - x % d := by omega
        exact Nat.lt_succ_of_le (Nat.le_div_iff_mul_le hd0 |>.2 hmul)
      · show r + (x / d) * d = x
        rw [hr_eq]
        omega

lemma card_grid (N d r : ℕ) (hd : 1 ≤ d) : (grid N d r).card = (N - r) / d + 1 := by
  have hinj : Set.InjOn (fun j => r + j * d) ↑(Finset.range ((N - r) / d + 1)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, mem_range] at ha hb
    dsimp only at hab
    have this : a * d = b * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) this
  rw [grid, Finset.card_image_of_injOn hinj, Finset.card_range]


/-- Pairs of distinct elements of `C` whose midpoint lies in `C`. -/
def pairSet (C : Finset ℕ) : Finset (ℕ × ℕ) :=
  (C ×ˢ C).filter (fun p => p.1 ≠ p.2 ∧ ∃ y ∈ C, p.1 + p.2 = 2 * y)

lemma mem_pairSet {C : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ pairSet C ↔ p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 ∧ ∃ y ∈ C, p.1 + p.2 = 2 * y := by
  constructor
  · intro h
    simp only [pairSet, mem_filter] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hm := mem_product.1 h1
    exact ⟨hm.1, hm.2, h2, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [pairSet, mem_filter]
    exact ⟨mem_product.2 ⟨h1, h2⟩, h3, h4⟩

lemma res_eq {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (x : ℕ) :
    res d x = r ↔ (x - 1) % d = (r - 1) % d := by
  have h1 : r - 1 < d := by omega
  unfold res
  rw [Nat.mod_eq_of_lt h1]
  omega

lemma grid_eq_filter {N d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd1 : 1 ≤ d) (hrN : r ≤ N) :
    grid N d r = (Finset.Icc 1 N).filter (fun x => res d x = r) := by
  ext x
  rw [mem_filter, mem_grid hr1 hrd hd1 hrN, res_eq hr1 hrd]

lemma sum_inter_grid {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (C : Finset ℕ)
    (hC : C ⊆ Finset.Icc 1 N) :
    ∑ r ∈ Finset.Icc 1 d, (C ∩ grid N d r).card = C.card := by
  classical
  have hmap : Set.MapsTo (res d) ↑C ↑(Finset.Icc 1 d) := by
    intro x hx
    simp only [Finset.mem_coe]
    have hx' := hC hx
    have hle := res_le d x hd1
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hcard : C.card = ∑ r ∈ Finset.Icc 1 d, (C.filter (fun x => res d x = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  rw [hcard]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
  have hrd : r ≤ d := (Finset.mem_Icc.1 hr).2
  have hrN : r ≤ N := Nat.le_trans hrd hdN
  have hfilter : C.filter (fun x => res d x = r) = C ∩ grid N d r := by
    ext x
    constructor
    · intro hx
      have hxc : x ∈ C := (mem_filter.1 hx).1
      have hres : res d x = r := (mem_filter.1 hx).2
      refine mem_inter.2 ⟨hxc, ?_⟩
      rw [mem_grid hr1 hrd hd1 hrN]
      exact ⟨hC hxc, (res_eq hr1 hrd x).1 hres⟩
    · intro hx
      obtain ⟨hxc, hxg⟩ := mem_inter.1 hx
      refine mem_filter.2 ⟨hxc, ?_⟩
      rw [res_eq hr1 hrd x]
      exact ((mem_grid hr1 hrd hd1 hrN).1 hxg).2
  rw [hfilter]

lemma sum_grid_N {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    ∑ r ∈ Finset.Icc 1 d, (grid N d r).card = N := by
  classical
  have hmap : Set.MapsTo (res d) ↑(Finset.Icc 1 N) ↑(Finset.Icc 1 d) := by
    intro x hx
    simp only [Finset.mem_coe] at hx
    have hle := res_le d x hd1
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hcard : (Finset.Icc 1 N).card =
      ∑ r ∈ Finset.Icc 1 d, ((Finset.Icc 1 N).filter (fun x => res d x = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have hIcc : (Finset.Icc 1 N).card = N := by simp
  rw [hIcc] at hcard
  calc ∑ r ∈ Finset.Icc 1 d, (grid N d r).card
      = ∑ r ∈ Finset.Icc 1 d, ((Finset.Icc 1 N).filter (fun x => res d x = r)).card := by
        refine Finset.sum_congr rfl ?_
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
        have hrd : r ≤ d := (Finset.mem_Icc.1 hr).2
        have hrN : r ≤ N := Nat.le_trans hrd hdN
        rw [grid_eq_filter hr1 hrd hd1 hrN]
    _ = N := hcard.symm

/-- Grid length is at least `mB δ` when `mB δ * d ≤ N`. -/
lemma grid_len_ge {δ : ℝ} {N d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd0 : 0 < d)
    (hmd : mB δ * d ≤ N) : mB δ ≤ (N - r) / d + 1 := by
  have key : (mB δ - 1) * d ≤ N - r := by
    have h1 : (mB δ - 1) * d = mB δ * d - d := by
      rw [Nat.sub_mul, Nat.one_mul]
    have h2 : mB δ * d ≤ N := hmd
    have : d ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left d (mB_pos δ)) hmd
    omega
  have := Nat.le_div_iff_mul_le hd0 |>.2 key
  omega

/-- Grid length is at most `2 * mB δ` when `d ≥ N / (2 * mB δ) + 1`. -/
lemma grid_len_le {δ : ℝ} {N d r : ℕ} (hd0 : 0 < d) (hr1 : 1 ≤ r)
    (hD1 : N / (2 * mB δ) + 1 ≤ d) : (N - r) / d + 1 ≤ 2 * mB δ := by
  have h1 : (2 * mB δ) * (N / (2 * mB δ)) + N % (2 * mB δ) = N :=
    Nat.div_add_mod N (2 * mB δ)
  have h2 : (2 * mB δ) * (N / (2 * mB δ)) + 2 * mB δ ≤ (2 * mB δ) * d := by
    have h := Nat.mul_le_mul_left (2 * mB δ) hD1
    rwa [Nat.mul_add, Nat.mul_one] at h
  have h3 : N % (2 * mB δ) < 2 * mB δ := Nat.mod_lt _ (by have := mB_pos δ; omega)
  have hlt : N < 2 * mB δ * d := by
    calc N = (2 * mB δ) * (N / (2 * mB δ)) + N % (2 * mB δ) := h1.symm
      _ < (2 * mB δ) * (N / (2 * mB δ)) + 2 * mB δ := by omega
      _ ≤ 2 * mB δ * d := h2
  have hdiv : (N - r) / d < 2 * mB δ := Nat.div_lt_iff_lt_mul hd0 |>.2 (by omega)
  omega


/-- A rich grid of `C` (density ≥ `δ/2` on the grid, grid length in `[mB δ, 2 * mB δ]`)
contains a pair of distinct elements of `C` whose midpoint is in `C`, whose span is
`t * d` with `1 ≤ t < 2 * mB δ`, and whose first coordinate has residue `r`. -/
lemma rich_grid_pair {N d r : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd1 : 1 ≤ d) (hrN : r ≤ N)
    (hmd : mB δ * d ≤ N) (hD1 : N / (2 * mB δ) + 1 ≤ d)
    (hrich : (δ/2) * (((N - r) / d + 1 : ℕ) : ℝ) ≤ ((C ∩ grid N d r).card : ℝ)) :
    ∃ p : ℕ × ℕ, ∃ t : ℕ, p ∈ pairSet C ∧ 1 ≤ t ∧ t * d = p.2 - p.1 ∧
      (p.1 - 1) % d + 1 = r ∧ t < 2 * mB δ := by
  have hd0 : 0 < d := hd1
  have hmL : mB δ ≤ (N - r) / d + 1 := grid_len_ge hr1 hrd hd0 hmd
  have hLle : (N - r) / d + 1 ≤ 2 * mB δ := grid_len_le hd0 hr1 hD1
  have hinj : Set.InjOn (fun j => r + j * d)
      ↑((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, mem_filter] at ha hb
    dsimp only at hab
    have hae : a * d = b * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hae
  have himg : ((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)).image
      (fun j => r + j * d) = C ∩ grid N d r := by
    ext x
    constructor
    · intro hx
      simp only [mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hj' := mem_filter.1 hj
      refine mem_inter.2 ⟨hj'.2, ?_⟩
      simp only [grid, mem_image]
      exact ⟨j, hj'.1, rfl⟩
    · intro hx
      obtain ⟨hxC, hxg⟩ := mem_inter.1 hx
      simp only [grid, mem_image] at hxg
      obtain ⟨j, hj, rfl⟩ := hxg
      refine mem_image.2 ⟨j, mem_filter.2 ⟨hj, hxC⟩, rfl⟩
  have hbij : (C ∩ grid N d r).card =
      ((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)).card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hAε : (δ/2) * (((N - r) / d + 1 : ℕ) : ℝ) ≤
      (((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)).card : ℝ) := by
    rw [← hbij]
    exact hrich
  have hRoth := roth_3ap_theorem_nat (δ/2) (by positivity)
    (by rw [show ((δ:ℝ)/2)/3 = δ/6 from by ring]; exact hmL)
    ((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C))
    (Finset.filter_subset _ _) hAε
  rw [threeAPFree_iff_eq_right] at hRoth
  push_neg at hRoth
  obtain ⟨ja, hja, jb, hjb, jc, hjc, hsum, hne⟩ := hRoth
  have hmema := mem_filter.1 (Finset.mem_coe.1 hja)
  have hmemb := mem_filter.1 (Finset.mem_coe.1 hjb)
  have hememc := mem_filter.1 (Finset.mem_coe.1 hjc)
  have hjaL := Finset.mem_range.1 hmema.1
  have hjbL := Finset.mem_range.1 hmemb.1
  have hjcL := Finset.mem_range.1 hememc.1
  rcases Nat.lt_or_ge ja jc with hlt | hge
  · refine ⟨(r + ja * d, r + jc * d), jc - ja, ?_, ?_, ?_, ?_, ?_⟩
    · refine mem_pairSet.2 ⟨hmema.2, hememc.2, ?_, ⟨r + jb * d, hmemb.2, ?_⟩⟩
      · intro hcon
        have hcancel : ja * d = jc * d := by omega
        have : ja = jc := Nat.eq_of_mul_eq_mul_right hd0 hcancel
        omega
      · have hmul : ja * d + jc * d = jb * d + jb * d := by
          rw [← Nat.add_mul, ← Nat.add_mul, hsum]
        omega
    · omega
    · have hexp : (jc - ja) * d = (r + jc * d) - (r + ja * d) := by
        have hsub : (jc - ja) * d = jc * d - ja * d := by rw [Nat.sub_mul]
        omega
      omega
    · have hs : r + ja * d - 1 = (r - 1) + ja * d := by omega
      rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  · have hgt : jc < ja := by omega
    refine ⟨(r + jc * d, r + ja * d), ja - jc, ?_, ?_, ?_, ?_, ?_⟩
    · refine mem_pairSet.2 ⟨hememc.2, hmema.2, ?_, ⟨r + jb * d, hmemb.2, ?_⟩⟩
      · intro hcon
        have hcancel : ja * d = jc * d := by omega
        have : ja = jc := Nat.eq_of_mul_eq_mul_right hd0 hcancel
        omega
      · have hmul : ja * d + jc * d = jb * d + jb * d := by
          rw [← Nat.add_mul, ← Nat.add_mul, hsum]
        omega
    · omega
    · have hexp : (ja - jc) * d = (r + ja * d) - (r + jc * d) := by
        have hsub : (ja - jc) * d = ja * d - jc * d := by rw [Nat.sub_mul]
        omega
      omega
    · have hs : r + jc * d - 1 = (r - 1) + jc * d := by omega
      rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega

lemma pairSet_lower {N : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hC : C ⊆ Finset.Icc 1 N) (hcard : δ * (N : ℝ) ≤ (C.card : ℝ))
    (hN : 4 * mB δ ≤ N) :
    (δ / (32 * ((mB δ : ℕ) : ℝ)^3)) * N^2 ≤ ((pairSet C).card : ℝ) := by
  classical
  set m := mB δ with hmdef
  have hm1 : 1 ≤ m := mB_pos δ
  have hmR : (0:ℝ) < (m : ℝ) := by positivity
  have hmR2 : (0:ℝ) < 2 * (m : ℝ) := by positivity
  have hmR3 : (0:ℝ) < 32 * ((m : ℝ)^3) := by positivity
  -- the levels
  set D₁ := N / (2 * m) + 1 with hD₁def
  set D₂ := N / m with hD₂def
  -- per-level richness bound
  have key : ∀ d ∈ Finset.Icc D₁ D₂,
      (δ/2) * N ≤ (((Finset.Icc 1 d).filter
        (fun r => (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) * (2*m) := by
    intro d hd
    have hd1 : 1 ≤ d := by
      have hD₁pos : 1 ≤ D₁ := by
        rw [hD₁def]
        have : 0 ≤ N / (2*m) := Nat.zero_le _
        omega
      have : D₁ ≤ d := (Finset.mem_Icc.1 hd).1
      omega
    have hdN : d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hd).2
      have hD₂N : D₂ ≤ N := Nat.div_le_self N m
      omega
    have hD1 : N / (2 * m) + 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hmd : m * d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hd).2
      have hle : D₂ * m ≤ N := Nat.div_mul_le_self N m
      have hmono : m * d ≤ m * D₂ := Nat.mul_le_mul_left m hD₂le
      have hcomm : m * D₂ = D₂ * m := Nat.mul_comm _ _
      omega
    set R := (Finset.Icc 1 d).filter
      (fun r => (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ)) with hRdef
    -- the full sum splits
    have hsplit : ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ)
        + ∑ r ∈ (Finset.Icc 1 d).filter
            (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
            ((C ∩ grid N d r).card:ℝ)
        = ∑ r ∈ Finset.Icc 1 d, ((C ∩ grid N d r).card:ℝ) :=
      Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 d)
        (fun r => (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))
        (fun r => ((C ∩ grid N d r).card:ℝ))
    -- poor grids contribute little
    have hpoor : ∑ r ∈ (Finset.Icc 1 d).filter
          (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
          ((C ∩ grid N d r).card:ℝ) ≤ (δ/2) * N := by
      have h1 : ∀ r ∈ (Finset.Icc 1 d).filter
          (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
          ((C ∩ grid N d r).card:ℝ) ≤ (δ/2) * ((grid N d r).card:ℝ) := by
        intro r hr
        simp only [mem_filter] at hr
        exact le_of_lt (not_le.1 hr.2)
      have h2 : ∀ r : ℕ, (δ/2) * ((grid N d r).card:ℝ) ≥ 0 := by
        intro _
        positivity
      calc ∑ r ∈ (Finset.Icc 1 d).filter
            (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
            ((C ∩ grid N d r).card:ℝ)
          ≤ ∑ r ∈ (Finset.Icc 1 d).filter
            (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
            (δ/2) * ((grid N d r).card:ℝ) := Finset.sum_le_sum h1
        _ ≤ ∑ r ∈ Finset.Icc 1 d, (δ/2) * ((grid N d r).card:ℝ) :=
            Finset.sum_mono_set_of_nonneg h2 (Finset.filter_subset _ _)
        _ = (δ/2) * N := by
            have hsumcast : ∑ r ∈ Finset.Icc 1 d, ((grid N d r).card:ℝ) = (N:ℝ) := by
              have hsum := sum_grid_N hd1 hdN
              exact_mod_cast hsum
            rw [← Finset.mul_sum, hsumcast]
    -- rich mass
    have hfull : ∑ r ∈ Finset.Icc 1 d, ((C ∩ grid N d r).card:ℝ) = (C.card : ℝ) := by
      have h := sum_inter_grid hd1 hdN C hC
      exact_mod_cast h
    have hrichmass : (δ/2) * N ≤ ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ) := by
      have h4 : ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ)
          = ∑ r ∈ Finset.Icc 1 d, ((C ∩ grid N d r).card:ℝ)
            - ∑ r ∈ (Finset.Icc 1 d).filter
              (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
              ((C ∩ grid N d r).card:ℝ) := by
        rw [← hsplit]
        linarith
      rw [h4, hfull]
      linarith
    -- each rich grid has at most 2m elements of C
    have hcap : ∀ r ∈ R, ((C ∩ grid N d r).card:ℝ) ≤ 2 * (m:ℝ) := by
      intro r hr
      rw [hRdef] at hr
      simp only [mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨hr1, hrd⟩, -⟩ := hr
      have hle : (grid N d r).card ≤ 2 * m := by
        have hd0 : 0 < d := by omega
        have hlen : (N - r)/d + 1 ≤ 2 * m := grid_len_le (δ := δ) (N := N) (d := d) (r := r) hd0 hr1 hD1
        rw [card_grid N d r (by omega)]
        exact hlen
      have hsub : (C ∩ grid N d r).card ≤ (grid N d r).card :=
        Finset.card_le_card (Finset.inter_subset_right)
      have h1 : ((C ∩ grid N d r).card : ℝ) ≤ ((grid N d r).card : ℝ) := by
        exact_mod_cast hsub
      have h2 : ((grid N d r).card : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
        exact_mod_cast hle
      have h3 : ((2 * m : ℕ) : ℝ) = 2 * (m:ℝ) := by push_cast; ring
      linarith
    calc (δ/2) * N ≤ ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ) := hrichmass
      _ ≤ ∑ r ∈ R, 2 * (m:ℝ) := Finset.sum_le_sum hcap
      _ = (R.card : ℝ) * (2*m) := by rw [Finset.sum_const]; ring
  -- total rich count
  set RG : Finset (ℕ × ℕ) := (Finset.Icc D₁ D₂).biUnion (fun d =>
    ((Finset.Icc 1 d).filter (fun r =>
      (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).image (fun r => (d, r)))
    with hRGdef
  have hRGmem : ∀ d r : ℕ, (d, r) ∈ RG ↔ d ∈ Finset.Icc D₁ D₂ ∧ 1 ≤ r ∧ r ≤ d ∧
      (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ) := by
    intro d r
    rw [hRGdef, mem_biUnion]
    constructor
    · rintro ⟨d₀, hd₀, hmem⟩
      obtain ⟨r', hr'mem, hdeq⟩ := Finset.mem_image.1 hmem
      obtain ⟨rfl, rfl⟩ : d₀ = d ∧ r' = r := Prod.ext_iff.1 hdeq
      obtain ⟨hmem2, hrich⟩ := Finset.mem_filter.1 hr'mem
      obtain ⟨hr1, hrd⟩ := Finset.mem_Icc.1 hmem2
      exact ⟨hd₀, hr1, hrd, hrich⟩
    · rintro ⟨hdc, hr1, hrd, hrich⟩
      refine ⟨d, hdc, Finset.mem_image.2 ⟨r, ?_, rfl⟩⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr1, hrd⟩, hrich⟩
  -- each rich grid yields a pair
  have hall : ∀ q ∈ RG, ∃ p : ℕ × ℕ, ∃ t : ℕ, p ∈ pairSet C ∧ 1 ≤ t ∧
      t * q.1 = p.2 - p.1 ∧ (p.1 - 1) % q.1 + 1 = q.2 ∧ t < 2 * m := by
    rintro ⟨d, r⟩ hq
    obtain ⟨hdc, hr1, hrd, hrich⟩ := (hRGmem d r).1 hq
    have hD₁pos : 1 ≤ D₁ := by
      rw [hD₁def]
      have : 0 ≤ N / (2*m) := Nat.zero_le _
      omega
    have hd1 : 1 ≤ d := Nat.le_trans hD₁pos (Finset.mem_Icc.1 hdc).1
    have hdN : d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hdc).2
      have hD₂N : D₂ ≤ N := Nat.div_le_self N m
      omega
    have hD1 : N / (2 * m) + 1 ≤ d := (Finset.mem_Icc.1 hdc).1
    have hmd : m * d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hdc).2
      have hle : D₂ * m ≤ N := Nat.div_mul_le_self N m
      have hmono : m * d ≤ m * D₂ := Nat.mul_le_mul_left m hD₂le
      have hcomm : m * D₂ = D₂ * m := Nat.mul_comm _ _
      omega
    have hrN : r ≤ N := by omega
    have hrich' : (δ/2) * (((N - r)/d + 1 : ℕ):ℝ) ≤ ((C ∩ grid N d r).card:ℝ) := by
      rw [← card_grid N d r hd1]
      exact hrich
    exact rich_grid_pair hδ hr1 hrd hd1 hrN hmd hD1 hrich'
  have hall' : ∀ a : {q // q ∈ RG}, ∃ p : ℕ × ℕ, ∃ t : ℕ, p ∈ pairSet C ∧ 1 ≤ t ∧
      t * a.val.1 = p.2 - p.1 ∧ (p.1 - 1) % a.val.1 + 1 = a.val.2 ∧ t < 2 * m := by
    intro a
    exact hall a.val a.property
  choose pw tw hpw ht1 hspan hres htlt using hall'
  -- the level count: N/(4m) ≤ number of levels
  have hAmB : N / (2*m) ≤ N / m := Nat.div_le_div_left (by omega) (by omega)
  have hcardIcc : (Finset.Icc D₁ D₂).card = N / m - N / (2*m) := by
    have h : (Finset.Icc D₁ D₂).card = D₂ + 1 - D₁ := by simp
    rw [h, hD₁def, hD₂def]
    omega
  have hcast : ((Finset.Icc D₁ D₂).card : ℝ) = ((N/m : ℕ) : ℝ) - ((N/(2*m) : ℕ) : ℝ) := by
    rw [hcardIcc, Nat.cast_sub hAmB]
  have hlevels : ((N:ℝ))/(4*(m:ℝ)) ≤ ((Finset.Icc D₁ D₂).card : ℝ) := by
    have h1 : ((N/m : ℕ) : ℝ) > (N:ℝ)/m - 1 := cast_div_gt_sub_one N m (by omega)
    have h2 : ((N/(2*m) : ℕ) : ℝ) ≤ (N:ℝ)/(2*(m:ℝ)) := by
      have h2a := cast_div_le N (2*m) (by omega)
      have h2b : ((2*m : ℕ) : ℝ) = 2*(m:ℝ) := by push_cast; ring
      rw [h2b] at h2a
      exact h2a
    have hX : (N:ℝ)/m = 4 * ((N:ℝ)/(4*(m:ℝ))) := by field_simp
    have hY : (N:ℝ)/(2*(m:ℝ)) = 2 * ((N:ℝ)/(4*(m:ℝ))) := by field_simp; ring
    have hZ : (1:ℝ) ≤ (N:ℝ)/(4*(m:ℝ)) := by
      have hcast2 : ((4*m : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      have h4m : ((4*m : ℕ) : ℝ) = 4*(m:ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
      rw [le_div_iff₀ (by linarith : (0:ℝ) < 4*(m:ℝ))]
      linarith
    rw [hcast]
    linarith
  -- RG decomposes over levels
  have hfib : (RG.card : ℝ) = ∑ d ∈ Finset.Icc D₁ D₂,
      (((Finset.Icc 1 d).filter (fun r =>
        (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) := by
    have hmaps : Set.MapsTo (Prod.fst : ℕ × ℕ → ℕ) ↑RG ↑(Finset.Icc D₁ D₂) := by
      intro q hq
      simp only [Finset.mem_coe]
      obtain ⟨hdc, -⟩ := (hRGmem q.1 q.2).1 hq
      exact hdc
    have hcard : RG.card = ∑ d ∈ Finset.Icc D₁ D₂,
        (RG.filter (fun q => Prod.fst q = d)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have heq : ∀ d ∈ Finset.Icc D₁ D₂,
        (RG.filter (fun q => Prod.fst q = d)) =
        (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).image
          (fun r => (d, r))) := by
      intro d hd
      ext q
      constructor
      · intro hq
        obtain ⟨hqRG, hqd⟩ : q ∈ RG ∧ Prod.fst q = d := Finset.mem_filter.1 hq
        obtain ⟨-, hr1, hrd, hrich⟩ := (hRGmem q.1 q.2).1 hqRG
        rw [hqd] at hrd hrich
        refine Finset.mem_image.2 ⟨q.2, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr1, hrd⟩, hrich⟩
        · exact Prod.ext_iff.2 ⟨hqd.symm, rfl⟩
      · intro hq
        obtain ⟨r', hr'mem, hqr⟩ := Finset.mem_image.1 hq
        obtain ⟨rfl, rfl⟩ : d = q.1 ∧ r' = q.2 := Prod.ext_iff.1 hqr
        obtain ⟨hIcc, hrich⟩ := Finset.mem_filter.1 hr'mem
        obtain ⟨hr1, hrd⟩ := Finset.mem_Icc.1 hIcc
        exact Finset.mem_filter.2 ⟨(hRGmem q.1 q.2).2 ⟨hd, hr1, hrd, hrich⟩, rfl⟩
    calc (RG.card : ℝ) = ∑ d ∈ Finset.Icc D₁ D₂,
          ((RG.filter (fun q => Prod.fst q = d)).card : ℝ) := by
          exact_mod_cast hcard
      _ = ∑ d ∈ Finset.Icc D₁ D₂,
          ((((Finset.Icc 1 d).filter (fun r =>
            (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).image
            (fun r => (d, r))).card : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          rw [heq d hd]
      _ = ∑ d ∈ Finset.Icc D₁ D₂,
          (((Finset.Icc 1 d).filter (fun r =>
            (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          exact_mod_cast Finset.card_image_of_injOn
            (f := fun r => (d, r)) (s := (Finset.Icc 1 d).filter (fun r =>
              (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ)))
            (by
              intro a ha b hb hab
              have h : d = d ∧ a = b := Prod.ext_iff.1 hab
              omega)
  -- sum of the per-level bounds
  have hsumbound : ((Finset.Icc D₁ D₂).card : ℝ) * ((δ/2)*(N:ℝ)) ≤ (2*(m:ℝ)) * (RG.card:ℝ) := by
    have hterm : ∀ d ∈ Finset.Icc D₁ D₂,
        ((δ/2)*(N:ℝ)) ≤ (2*(m:ℝ)) * (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) :=
      fun d hd => le_trans (key d hd) (by rw [mul_comm])
    have h1 : ∑ d ∈ Finset.Icc D₁ D₂, ((δ/2)*(N:ℝ)) ≤ ∑ d ∈ Finset.Icc D₁ D₂,
        (2*(m:ℝ)) * (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) :=
      Finset.sum_le_sum hterm
    have h2 : ∑ d ∈ Finset.Icc D₁ D₂, ((δ/2)*(N:ℝ))
        = ((Finset.Icc D₁ D₂).card : ℝ) * ((δ/2)*(N:ℝ)) := by
      simp [Finset.sum_const]
    have h3 : ∑ d ∈ Finset.Icc D₁ D₂, (2*(m:ℝ)) * (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ)
        = (2*(m:ℝ)) * ∑ d ∈ Finset.Icc D₁ D₂, (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    rw [← h2, hfib, ← h3]
    exact h1
  -- the injection into pairSet × range (2m)
  have hinj : ∀ a₁ a₂ : {q // q ∈ RG}, (pw a₁, tw a₁) = (pw a₂, tw a₂) → a₁ = a₂ := by
    intro a₁ a₂ heq
    obtain ⟨heqp, heqt⟩ : pw a₁ = pw a₂ ∧ tw a₁ = tw a₂ := Prod.ext_iff.1 heq
    have hs1 := hspan a₁
    have hs2 := hspan a₂
    rw [heqp, heqt] at hs1
    have hdeq : a₁.val.1 = a₂.val.1 := by
      have h0 : (0:ℕ) < tw a₂ := ht1 a₂
      have hmid : tw a₂ * a₁.val.1 = tw a₂ * a₂.val.1 := by omega
      exact Nat.eq_of_mul_eq_mul_left h0 hmid
    have hr1' := hres a₁
    have hr2' := hres a₂
    rw [heqp, hdeq] at hr1'
    have hlast : a₁.val.2 = a₂.val.2 := by rw [← hr1', ← hr2']
    exact Subtype.ext (Prod.ext hdeq hlast)
  have himgcard : ((Finset.attach RG).image (fun a => (pw a, tw a))).card =
      (Finset.attach RG).card :=
    Finset.card_image_of_injOn (by
      intro a₁ _ a₂ _ hab
      exact hinj a₁ a₂ hab)
  have hsub : ((Finset.attach RG).image (fun a => (pw a, tw a))) ⊆
      (pairSet C) ×ˢ (Finset.range (2*m)) := by
    intro q hq
    simp only [mem_image] at hq
    obtain ⟨a, _, rfl⟩ := hq
    exact mem_product.2 ⟨hpw a, Finset.mem_range.2 (htlt a)⟩
  have hprod : ((pairSet C) ×ˢ (Finset.range (2*m))).card = (pairSet C).card * (2*m) := by
    rw [Finset.card_product, Finset.card_range]
  have hchain : (RG.card : ℝ) ≤ ((pairSet C).card : ℝ) * (2*m) := by
    calc (RG.card : ℝ) = ((Finset.attach RG).card : ℝ) := by
          exact_mod_cast (Finset.card_attach (s := RG)).symm
      _ = (((Finset.attach RG).image (fun a => (pw a, tw a))).card : ℝ) := by
          exact_mod_cast himgcard.symm
      _ ≤ (((pairSet C) ×ˢ (Finset.range (2*m))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = ((pairSet C).card : ℝ) * (2*m) := by
          exact_mod_cast hprod
  -- final algebra
  have hstep1 : ((N:ℝ))/(4*(m:ℝ)) * ((δ/2)*(N:ℝ)) ≤
      ((Finset.Icc D₁ D₂).card : ℝ) * ((δ/2)*(N:ℝ)) :=
    mul_le_mul_of_nonneg_right hlevels (by positivity)
  have hstep4 : (2*(m:ℝ)) * (RG.card:ℝ) ≤ (2*(m:ℝ)) * (((pairSet C).card : ℝ) * (2*(m:ℝ))) :=
    mul_le_mul_of_nonneg_left hchain (by positivity)
  have hchain' : ((N:ℝ)/(4*(m:ℝ))) * ((δ/2)*(N:ℝ)) ≤
      (2*(m:ℝ)) * (((pairSet C).card : ℝ) * (2*(m:ℝ))) := by
    linarith [hstep1, hsumbound, hstep4]
  have hnorm1 : ((N:ℝ)/(4*(m:ℝ))) * ((δ/2)*(N:ℝ)) =
      (4*(m:ℝ)^2) * ((δ/(32*(m:ℝ)^3)) * (N:ℝ)^2) := by
    field_simp; ring
  have hnorm2 : (2*(m:ℝ)) * (((pairSet C).card : ℝ) * (2*(m:ℝ))) =
      (4*(m:ℝ)^2) * ((pairSet C).card : ℝ) := by ring
  rw [hnorm1, hnorm2] at hchain'
  exact (mul_le_mul_iff_of_pos_left (by positivity : (0:ℝ) < 4*(m:ℝ)^2)).1 hchain'

lemma exists_star {N : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hC : C ⊆ Finset.Icc 1 N) (hcard : δ * (N : ℝ) ≤ (C.card : ℝ))
    (hN : 4 * mB δ ≤ N) :
    ∃ x ∈ C, (δ / (32 * ((mB δ : ℕ) : ℝ)^3)) * (N : ℝ) ≤
      ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) := by
  classical
  set c := δ / (32 * ((mB δ : ℕ) : ℝ)^3) with hcdef
  have hmB1 : (1:ℕ) ≤ mB δ := mB_pos δ
  have hmBR : (0:ℝ) < ((mB δ : ℕ) : ℝ) := by
    have h1 : (0:ℕ) < mB δ := by omega
    exact_mod_cast h1
  have hden : (0:ℝ) < 32 * ((mB δ : ℕ) : ℝ)^3 :=
    mul_pos (by positivity) (pow_pos hmBR 3)
  have hcpos : (0:ℝ) < c := by rw [hcdef]; exact div_pos hδ hden
  have hNn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  by_contra hcon
  push_neg at hcon
  have hpair := pairSet_lower hδ hC hcard hN
  rw [← hcdef] at hpair
  have hCne : C.Nonempty := by
    have hNpos : (0:ℕ) < N := by omega
    have hpos : (0:ℝ) < δ * (N:ℝ) := mul_pos hδ (by exact_mod_cast hNpos)
    have hCpos : (0:ℝ) < (C.card : ℝ) := lt_of_lt_of_le hpos hcard
    exact Finset.card_pos.1 (Nat.cast_pos.1 hCpos)
  have hmaps : Set.MapsTo (Prod.fst : ℕ × ℕ → ℕ) ↑(pairSet C) ↑C := by
    intro p hp
    simp only [Finset.mem_coe]
    exact (mem_pairSet.1 hp).1
  have hfib : (pairSet C).card = ∑ x ∈ C, ((pairSet C).filter (fun p => p.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hsub : ∀ x ∈ C, (((pairSet C).filter (fun p => p.1 = x)).image Prod.snd) ⊆
      (C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)) := by
    intro x hx z hz
    obtain ⟨p, hp_mem, hz_eq⟩ := Finset.mem_image.1 hz
    obtain ⟨hp_mem', hpx⟩ : p ∈ pairSet C ∧ p.1 = x := Finset.mem_filter.1 hp_mem
    obtain ⟨-, h2, hne, hy⟩ := mem_pairSet.1 hp_mem'
    refine Finset.mem_filter.2 ⟨hz_eq ▸ h2, ⟨?_, ?_⟩⟩
    · rw [← hz_eq, ← hpx]; exact hne.symm
    · obtain ⟨y, hyC, hyp⟩ := hy
      refine ⟨y, hyC, ?_⟩
      rw [← hpx, ← hz_eq]
      exact hyp
  have hcardimg : ∀ x ∈ C, ((pairSet C).filter (fun p => p.1 = x)).card =
      (((pairSet C).filter (fun p => p.1 = x)).image Prod.snd).card := by
    intro x hx
    refine (Finset.card_image_of_injOn ?_).symm
    intro a ha b hb hab
    have ha' : a.1 = x := (Finset.mem_filter.1 ha).2
    have hb' : b.1 = x := (Finset.mem_filter.1 hb).2
    exact Prod.ext (by rw [ha', hb']) hab
  have hsumR : ((pairSet C).card : ℝ) = ∑ x ∈ C,
      (((pairSet C).filter (fun p => p.1 = x)).card : ℝ) := by
    exact_mod_cast hfib
  have hle : ∑ x ∈ C, (((pairSet C).filter (fun p => p.1 = x)).card : ℝ) ≤
      ∑ x ∈ C, ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) := by
    refine Finset.sum_le_sum (fun x hx => ?_)
    have h1 := hsub x hx
    have h2 := hcardimg x hx
    have h3 : (((pairSet C).filter (fun p => p.1 = x)).image Prod.snd).card ≤
        (C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card :=
      Finset.card_le_card h1
    exact_mod_cast ((le_of_eq h2).trans h3)
  have hstrict : ∑ x ∈ C, ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) <
      (C.card : ℝ) * (c * (N:ℝ)) := by
    have h2 : ∑ x ∈ C, ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) <
        ∑ x ∈ C, (c * (N:ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hCne (fun x hx => hcon x hx)
    have h3 : ∑ x ∈ C, (c * (N:ℝ)) = (C.card : ℝ) * (c * (N:ℝ)) := by
      simp [Finset.sum_const]
    linarith
  have hCN : (C.card : ℝ) ≤ (N:ℝ) := by
    have h1 : C.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hC
    have h2 : (Finset.Icc 1 N).card = N := by simp
    rw [h2] at h1
    exact_mod_cast h1
  have h4 : (C.card : ℝ) * (c * (N:ℝ)) ≤ (N:ℝ) * (c * (N:ℝ)) :=
    mul_le_mul_of_nonneg_right hCN (mul_nonneg hcpos.le hNn)
  have h5 : (N:ℝ) * (c * (N:ℝ)) = c * (N:ℝ)^2 := by ring
  linarith

lemma star_step {N : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hC : C ⊆ Finset.Icc 1 N) (hcard : δ * (N : ℝ) ≤ (C.card : ℝ))
    (hN : 4 * mB δ ≤ N) :
    ∃ x ∈ C, ∃ C' : Finset ℕ, C' ⊆ C ∧
      (δ / (32 * ((mB δ : ℕ) : ℝ)^3)) * (N : ℝ) ≤ (C'.card : ℝ) ∧
      ∀ z ∈ C', z ≠ x ∧ ∃ y ∈ C, x + z = 2*y := by
  obtain ⟨x, hx, hxle⟩ := exists_star hδ hC hcard hN
  refine ⟨x, hx, C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y),
    fun z hz => (Finset.mem_filter.1 hz).1, hxle, ?_⟩
  intro z hz
  exact (Finset.mem_filter.1 hz).2

/-- The density sequence for the star recursion. -/
noncomputable def dens (δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | j+1 => dens δ j / (32 * ((mB (dens δ j) : ℕ) : ℝ)^3)

lemma dens_zero (δ : ℝ) : dens δ 0 = δ := rfl

lemma dens_succ (δ : ℝ) (j : ℕ) :
    dens δ (j+1) = dens δ j / (32 * ((mB (dens δ j) : ℕ) : ℝ)^3) := rfl

lemma mB_cast_pos (ρ : ℝ) : (0:ℝ) < ((mB ρ : ℕ) : ℝ) := by
  have h2 := mB_pos ρ
  have h1 : (0:ℕ) < mB ρ := by omega
  exact_mod_cast h1

lemma dens_pos {δ : ℝ} (hδ : 0 < δ) : ∀ j, 0 < dens δ j := by
  intro j
  induction j with
  | zero => rw [dens_zero]; exact hδ
  | succ j ih =>
    rw [dens_succ]
    exact div_pos ih (mul_pos (by positivity) (pow_pos (mB_cast_pos _) 3))

/-- The star recursion: k steps of `star_step` produce k centers with all midpoints in D. -/
lemma star_chain {N k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hN : ∀ j ≤ k, 4 * mB (dens δ j) ≤ N)
    {D : Finset ℕ} (hDIcc : D ⊆ Finset.Icc 1 N) (hDcard : δ * (N:ℝ) ≤ (D.card : ℝ)) :
    ∃ (L : List ℕ), L.length = k ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ D) ∧
      (∀ x ∈ L, ∀ z ∈ L, x ≠ z → ∃ y ∈ D, x + z = 2*y) := by
  have main : ∀ j : ℕ, j ≤ k → ∃ (L : List ℕ) (C' : Finset ℕ),
      L.length = j ∧ L.Nodup ∧
      (∀ x ∈ L, x ∈ D) ∧
      (∀ x ∈ L, x ∉ C') ∧
      (∀ x ∈ L, ∀ z ∈ L, x ≠ z → ∃ y ∈ D, x + z = 2*y) ∧
      (∀ x ∈ L, ∀ z ∈ C', ∃ y ∈ D, x + z = 2*y) ∧
      C' ⊆ D ∧ (dens δ j)*(N:ℝ) ≤ (C'.card : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], D, rfl, List.nodup_nil, ?_, ?_, ?_, ?_, le_refl D, ?_⟩
      · intro x hx
        simp at hx
      · intro x hx
        simp at hx
      · intro x hx z hz hxz
        simp at hx
      · intro x hx
        simp at hx
      · rw [dens_zero]
        exact hDcard
    | succ j ih =>
      intro hjk
      obtain ⟨L, C', hlen, hnd, hLD, hLout, hLpair, hLfuture, hC'D, hC'card⟩ :=
        ih (le_trans (Nat.le_succ j) hjk)
      have hdens := dens_pos hδ j
      obtain ⟨x, hxC', C'', hC''C', hC''card, hC''prop⟩ :=
        star_step (δ := dens δ j) hdens (hC'D.trans hDIcc) hC'card
          (hN j (le_trans (Nat.le_succ j) hjk))
      have hxnotinL : x ∉ L := by
        intro hxin
        exact hLout x hxin hxC'
      have hnewcard : dens δ (j+1) * (N:ℝ) ≤ (C''.card : ℝ) := by
        rw [dens_succ]
        exact hC''card
      refine ⟨x :: L, C'', by simp [hlen], List.nodup_cons.2 ⟨hxnotinL, hnd⟩, ?_, ?_, ?_, ?_,
        hC''C'.trans hC'D, hnewcard⟩
      · intro a ha
        by_cases hax : a = x
        · subst a
          exact hC'D hxC'
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          exact hLD a haL
      · intro a ha hain
        by_cases hax : a = x
        · subst a
          obtain ⟨hne, -⟩ := hC''prop x hain
          exact hne rfl
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          exact hLout a haL (hC''C' hain)
      · intro a ha z hz haz
        by_cases hax : a = x
        · subst a
          by_cases hzx : z = x
          · subst z
            exact absurd haz (fun h => h rfl)
          · have hzL : z ∈ L := (List.mem_cons.1 hz).resolve_left hzx
            obtain ⟨y, hyD, hyp⟩ := hLfuture z hzL x hxC'
            exact ⟨y, hyD, by rw [Nat.add_comm]; exact hyp⟩
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          by_cases hzx : z = x
          · subst z
            obtain ⟨y, hyD, hyp⟩ := hLfuture a haL x hxC'
            exact ⟨y, hyD, hyp⟩
          · have hzL : z ∈ L := (List.mem_cons.1 hz).resolve_left hzx
            exact hLpair a haL z hzL haz
      · intro a ha z hz
        by_cases hax : a = x
        · subst a
          obtain ⟨-, hy⟩ := hC''prop z hz
          obtain ⟨y, hyC', hyp⟩ := hy
          exact ⟨y, hC'D hyC', hyp⟩
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          obtain ⟨y, hyD, hyp⟩ := hLfuture a haL z (hC''C' hz)
          exact ⟨y, hyD, hyp⟩
  obtain ⟨L, C', hlen, hnd, hLD, -, hLpair, -, -, -⟩ := main k (le_refl k)
  exact ⟨L, hlen, hnd, hLD, hLpair⟩

/-- Case 2: many doubling pairs gives the k-clique. -/
lemma case2_clique {N k : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    {ε : ℝ} (hε : 0 < ε) (hN : ∀ j ≤ k, 4 * mB (dens ε j) ≤ N)
    (hDcard : ε * (N:ℝ) ≤ ((A.filter (fun a => 2*a ≤ N ∧ 2*a ∈ A)).card : ℝ)) :
    ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A := by
  set D := A.filter (fun a => 2*a ≤ N ∧ 2*a ∈ A) with hDdef
  have hDIcc : D ⊆ Finset.Icc 1 N := (Finset.filter_subset (p := fun a => 2*a ≤ N ∧ 2*a ∈ A) A).trans hA
  obtain ⟨L, hlen, hnd, hLD, hLpair⟩ := star_chain hε hN hDIcc hDcard
  refine ⟨L.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    have hxD : x ∈ D := hLD x (List.mem_toFinset.1 hx)
    exact (Finset.mem_filter.1 hxD).1
  · rw [List.toFinset_card_of_nodup hnd]
    exact hlen
  · intro x hx z hz hxz
    obtain ⟨y, hyD, hyp⟩ :=
      hLpair x (List.mem_toFinset.1 hx) z (List.mem_toFinset.1 hz) hxz
    have hyA : 2*y ∈ A := ((Finset.mem_filter.1 hyD).2).2
    rw [hyp]
    exact hyA

/-- The N-threshold for the star recursion. -/
noncomputable def Nbig (δ : ℝ) (k : ℕ) : ℕ :=
  ((Finset.range (k+1)).image (fun j => 4 * mB (dens δ j))).max'
    (⟨4 * mB (dens δ 0), Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩)

lemma le_Nbig (δ : ℝ) (k j : ℕ) (hj : j ≤ k) : 4 * mB (dens δ j) ≤ Nbig δ k := by
  refine Finset.le_max' ((Finset.range (k+1)).image (fun j => 4 * mB (dens δ j))) _ ?_
  exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩

end Star
end OMA
/-! Localized folding lemmas. -/
namespace OMA.Cipollini
open Finset Filter
def NearTriple (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    a+b ∈ A ∧ a+c ∈ A ∧ b+c ∈ A

private theorem noFoldSumLocal {A : Finset ℕ} {h : ℕ} (pivot : h ∈ A) {k : ℕ} (hk : h ≤ k) (free : ¬NearTriple A k)
    {n : ℕ} (rep : PairSum (both A h) n) : n ∉ A := by
  rintro hn
  obtain ⟨x,hx,y,hy,ne,rfl⟩ := rep
  obtain ⟨bx,mx,sx⟩ := both_mem.mp hx
  obtain ⟨by',my,sy⟩ := both_mem.mp hy
  exact free ⟨x,mx,y,my,h,pivot,by omega,by omega,hk,ne,bx.2.ne,by'.2.ne,hn,by rwa [add_comm],by rwa [add_comm]⟩

/-- Lemma 3.1, including the full loss term used at both centering pivots. -/
theorem pivotFoldLocal {A : Finset ℕ} {h : ℕ} (pos : 0 < h) (pivot : h ∈ A) {k : ℕ} (hk : h ≤ k) (free : ¬NearTriple A k) :
    4*((lower A h).card+(upper A h).card)+4*(losses A h).card ≤ 5*h+4 := by
  classical
  let B := both A h
  have bounds : B ⊆ Ioo 0 h := fun _ hr => mem_Ioo.mpr (both_mem.mp hr).1
  have adm : Admissible h B := by
    intro x hx y hy ne
    have forb := noFoldSumLocal pivot hk free (show PairSum B (x+y) from ⟨x,hx,y,hy,ne,rfl⟩)
    refine ⟨fun he => forb (he ▸ pivot),?_⟩
    intro r hr
    obtain ⟨_,lo,hi⟩ := both_mem.mp hr
    exact ⟨fun he => forb (he ▸ lo),fun he => forb (he ▸ hi)⟩
  have colSub : collisions h B ⊆ emptyRows A h := by
    intro r hr
    obtain ⟨br,lo,hi⟩ := mem_coll.mp hr
    refine mem_sdiff.mpr ⟨mem_Ioo.mpr br,?_⟩
    intro covered
    rcases mem_union.mp covered with l|u
    · exact noFoldSumLocal pivot hk free lo (mem_inter.mp l).2
    · exact noFoldSumLocal pivot hk free hi (mem_filter.mp u).2
  have un : lower A h ∪ upper A h ⊆ Ioo 0 h :=
    union_subset inter_subset_left (filter_subset _ _)
  have h1 := card_union_add_card_inter (lower A h) (upper A h)
  have h2 := card_sdiff_add_card_eq_card un
  have h3 := card_sdiff_add_card_eq_card colSub
  change (lower A h ∪ upper A h).card+B.card = _ at h1
  change (emptyRows A h).card+_ = _ at h2
  change (losses A h).card+_ = _ at h3
  rw [Nat.card_Ioo] at h2
  have := foldedAdditive h B bounds adm
  omega

/-- Everything beyond the two folded rows lies at h or in [2h,N].
Keeping 2h in the last interval also handles the central pivot exactly. -/
private theorem centerAboveLocal {H p q : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 (2*H))
    (free : ¬NearTriple A q) (pivot : q ∈ A) (pH : p ≤ H) (Hq : H ≤ q)
    (gap : ∀ r, p < r → r < q → r ∉ A) (side : q-H ≤ 4*(H-p)) :
    4*A.card ≤ 5*H+24 := by
  obtain ⟨pos,qmax⟩ := mem_Icc.mp (bound pivot)
  let I := Ioo (max p (2*H-q)) q
  have saved : I ⊆ losses A q := by
    intro r hr
    obtain ⟨hl,hrq⟩ := mem_Ioo.mp hr
    have hp : p < r := (le_max_left _ _).trans_lt hl
    have ht : 2*H-q < r := (le_max_right _ _).trans_lt hl
    have missed : r ∈ emptyRows A q := by
      refine mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨by omega,hrq⟩,?_⟩
      intro cv
      rcases mem_union.mp cv with l|u
      · exact gap r hp hrq (mem_inter.mp l).2
      · have := (mem_Icc.mp (bound (mem_filter.mp u).2)).2
        omega
    refine mem_sdiff.mpr ⟨missed,?_⟩
    intro col
    obtain ⟨x,hx,y,hy,_,eq⟩ := (mem_coll.mp col).2.2
    have xcap := (mem_Icc.mp (bound (both_mem.mp hx).2.2)).2
    have ycap := (mem_Icc.mp (bound (both_mem.mp hy).2.2)).2
    omega
  have cost := card_le_card saved
  change (Ioo (max p (2*H-q)) q).card ≤ _ at cost
  rw [Nat.card_Ioo] at cost
  have fold := pivotFoldLocal (by omega) pivot le_rfl free
  have total := coverFold (h := q) bound
  rcases le_total p (2*H-q) with hmax|hmax
  · rw [max_eq_right hmax] at cost
    omega
  · rw [max_eq_left hmax] at cost
    omega

/-- Section 4.2. For a lower pivot p, the first g-1 second entries fall in the
gap. Their absent first entries can be charged in full, using a shorter instance. -/
private theorem centerBelowLocal {H p q : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 (2*H))
    (free : ¬NearTriple A q) (pivot : p ∈ A) (top : q ∈ A) (pH : p ≤ H) (Hq : H ≤ q)
    (gap : ∀ r, p < r → r < q → r ∉ A) (side : 4*(H-p) < q-H)
    (ih : ∀ j < H, ∀ S ⊆ Icc 1 (2*j), ¬HasTriple S → 4*S.card ≤ 5*j+24) :
    4*A.card ≤ 5*H+24 := by
  obtain ⟨pos,_⟩ := mem_Icc.mp (bound pivot)
  have qmax := (mem_Icc.mp (bound top)).2
  by_cases big : p < q-p
  · have cover : A ⊆ Icc 1 p ∪ Icc q (2*H) := by
      intro x hx
      obtain ⟨hx1,hxN⟩ := mem_Icc.mp (bound hx)
      by_cases left : x ≤ p
      · exact mem_union_left _ (mem_Icc.mpr ⟨hx1,left⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨by by_contra! lt; exact gap x (by omega) lt hx,hxN⟩)
    have total := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc,Nat.card_Icc] at total
    omega
  let t := q-p-1
  let S := Icc 1 t ∩ A
  let I := Icc 1 t \ S
  have tcap : t < p := by dsimp [t]; omega
  have unpaired (r : ℕ) (hr : r ∈ Icc 1 t) : p+r ∉ A := by
    obtain ⟨hpos,hl⟩ := mem_Icc.mp hr
    apply gap <;> dsimp [t] at * <;> omega
  have saved : I ⊆ losses A p := by
    intro r hr
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hr
    obtain ⟨rpos,rcap⟩ := mem_Icc.mp ht
    have missed : r ∈ emptyRows A p := by
      refine mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨rpos,by omega⟩,?_⟩
      intro cv
      rcases mem_union.mp cv with l|u
      · exact hs (mem_inter.mpr ⟨ht,(mem_inter.mp l).2⟩)
      · exact unpaired r ht (mem_filter.mp u).2
    refine mem_sdiff.mpr ⟨missed,?_⟩
    intro col
    obtain ⟨x,hx,y,_,_,eq⟩ := (mem_coll.mp col).2.1
    obtain ⟨xb,_,xhit⟩ := both_mem.mp hx
    exact unpaired x (mem_Icc.mpr ⟨xb.1,by omega⟩) xhit
  have penalty := card_le_card saved
  have fold := pivotFoldLocal pos pivot (by omega) free
  have total := coverFold (h := p) bound
  by_cases small : H-p ≤ 3
  · omega
  let j := (t+1)/2
  have shorter : j < H := by dsimp [j]; omega
  have clipped : S ⊆ Icc 1 (2*j) := by
    intro x hx
    obtain ⟨l,r⟩ := mem_Icc.mp (mem_inter.mp hx).1
    exact mem_Icc.mpr ⟨l,by dsimp [j]; omega⟩
  have subfree : ¬HasTriple S := by
    rintro ⟨a,ha,b,hb,c,hc,h1,h2,h3,h4,h5,h6⟩
    have leq {x : ℕ} (hx : x ∈ S) : x ≤ q := by
      have := (mem_Icc.mp (mem_inter.mp hx).1).2
      dsimp [t] at this; omega
    exact free ⟨a,(mem_inter.mp ha).2,b,(mem_inter.mp hb).2,c,(mem_inter.mp hc).2,
      leq ha,leq hb,leq hc,h1,h2,h3,(mem_inter.mp h4).2,(mem_inter.mp h5).2,(mem_inter.mp h6).2⟩
  have ind := ih j shorter S clipped subfree
  have holes : I.card+S.card = t := by
    simpa [I,Nat.card_Icc] using card_sdiff_add_card_eq_card (show S ⊆ Icc 1 t from inter_subset_left)
  have tlarge : 5*(H-p) ≤ t := by dsimp [t]; omega
  dsimp [j] at ind
  omega


/-- The least occupied position above the midpoint is a cutoff for all three bases. -/
theorem centeredTriple {H : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 (2*H))
    (rich : 5*H+24 < 4*A.card) :
    ∃ q ∈ A, H ≤ q ∧ q ≤ 2*H ∧ (∀ r, H ≤ r → r < q → r ∉ A) ∧ NearTriple A q := by
  classical
  let L := A ∩ Icc 1 H
  let R := A ∩ Icc H (2*H)
  have hasL : L.Nonempty := by
    by_contra h
    have sub : A ⊆ Ioc H (2*H) := by
      intro x hx
      have hb := mem_Icc.mp (bound hx)
      refine mem_Ioc.mpr ⟨?_,hb.2⟩
      by_contra! small
      exact h ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨hb.1,small⟩⟩⟩
    have := card_le_card sub
    rw [Nat.card_Ioc] at this; omega
  have hasR : R.Nonempty := by
    by_contra h
    have sub : A ⊆ Icc 1 H := by
      intro x hx
      have hb := mem_Icc.mp (bound hx)
      refine mem_Icc.mpr ⟨hb.1,?_⟩
      by_contra! big
      exact h ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨big.le,hb.2⟩⟩⟩
    have := card_le_card sub
    rw [Nat.card_Icc] at this; omega
  let p := L.max' hasL
  let q := R.min' hasR
  obtain ⟨hp,bp⟩ := mem_inter.mp (max'_mem L hasL)
  obtain ⟨hq,bq⟩ := mem_inter.mp (min'_mem R hasR)
  have pH : p ≤ H := (mem_Icc.mp bp).2
  have Hq : H ≤ q := (mem_Icc.mp bq).1
  have nop (x : ℕ) (hx : H ≤ x) (h' : x < q) (hA : x ∈ A) : False :=
    h'.not_ge (min'_le R x (mem_inter.mpr ⟨hA,mem_Icc.mpr ⟨hx,(mem_Icc.mp (bound hA)).2⟩⟩))
  refine ⟨q,hq,Hq,(mem_Icc.mp bq).2,nop,?_⟩
  by_contra noTri
  have gap (x : ℕ) (px : p < x) (xq : x < q) (hA : x ∈ A) : False := by
    by_cases hh : x ≤ H
    · exact px.not_ge (le_max' L x (mem_inter.mpr ⟨hA,mem_Icc.mpr ⟨(mem_Icc.mp (bound hA)).1,hh⟩⟩))
    · exact nop x (by omega) xq hA
  rcases le_or_gt (q-H) (4*(H-p)) with side|side
  · exact rich.not_ge (centerAboveLocal bound noTri hq pH Hq gap side)
  · exact rich.not_ge (centerBelowLocal bound noTri hp hq pH Hq gap side
       (fun j _ S hS h => evenBound j S hS h))
end OMA.Cipollini

/-! ## Integer interval counts and the parity of the 2-adic valuation -/
namespace OMA.Four
open Finset Filter
noncomputable section
open scoped Classical

/-- Integer-valued count over a right-closed interval. -/
def mass (l r : ℤ) (f : ℤ → ℤ) : ℤ := ∑ x ∈ Ioc l r, f x
def bit (p : Prop) : ℤ := if p then 1 else 0
def count (l r : ℤ) (p : ℤ → Prop) := mass l r fun x => bit (p x)

theorem bit0 {p : Prop} (h : ¬p) : bit p = 0 := if_neg h
theorem bit1 {p : Prop} (h : p) : bit p = 1 := if_pos h
theorem nonneg_bit (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> omega
theorem le1_bit (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> omega

theorem mass_mono {l r : ℤ} {f g : ℤ → ℤ} (h : ∀ x, l < x → x ≤ r → f x ≤ g x) :
    mass l r f ≤ mass l r g := sum_le_sum fun x hx => h x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2

theorem mass_eq {l r : ℤ} {f g : ℤ → ℤ} (h : ∀ x, l < x → x ≤ r → f x = g x) :
    mass l r f = mass l r g := sum_congr rfl fun x hx => h x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2

theorem mass_add (l r : ℤ) (f g : ℤ → ℤ) : mass l r (fun x => f x+g x) = mass l r f+mass l r g := sum_add_distrib
theorem mass_sub (l r : ℤ) (f g : ℤ → ℤ) : mass l r (fun x => f x-g x) = mass l r f-mass l r g := sum_sub_distrib _ _
theorem mass_mul (l r c : ℤ) (f : ℤ → ℤ) : mass l r (fun x => c*f x) = c*mass l r f := (mul_sum _ _ _).symm

theorem mass_zero (l r : ℤ) : mass l r (fun _ => 0) = 0 := by simp [mass]
theorem mass_one {l r : ℤ} (h : l ≤ r) : mass l r (fun _ => 1) = r-l := by simp [mass,h]
theorem mass_const {l r : ℤ} (h : l ≤ r) (c : ℤ) : mass l r (fun _ => c) = (r-l)*c := by simp [mass,h]
theorem mass_shift (l r t : ℤ) (f : ℤ → ℤ) :
    mass l r (fun x => f (x+t)) = mass (l+t) (r+t) f := by
  apply sum_nbij' (fun x => x+t) (fun x => x-t)
  · intro x hx; obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx; apply mem_Ioc.mpr; omega
  · intro x hx; obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx; apply mem_Ioc.mpr; omega
  · intro x _; omega
  · intro x _; omega
  · intro _ _; rfl

theorem mass_split {l m r : ℤ} (h₁ : l ≤ m) (h₂ : m ≤ r) (f : ℤ → ℤ) :
    mass l r f = mass l m f + mass m r f := by
  have hu : Ioc l r = Ioc l m ∪ Ioc m r := by ext x; simp only [mem_Ioc,mem_union]; omega
  have hd : Disjoint (Ioc l m) (Ioc m r) := disjoint_left.mpr fun _ hx hy =>
    (mem_Ioc.mp hy).1.not_ge (mem_Ioc.mp hx).2
  unfold mass; rw [hu,sum_union hd]

theorem mass_subinterval {l r L R : ℤ} (h₁ : L ≤ l) (h₂ : r ≤ R) (f : ℤ → ℤ)
    (hf : ∀ x, 0 ≤ f x) : mass l r f ≤ mass L R f := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx; obtain ⟨hl,hr⟩ := mem_Ioc.mp hx; exact mem_Ioc.mpr ⟨h₁.trans_lt hl,hr.trans h₂⟩
  · exact fun x _ _ => hf x

theorem count_card (l r : ℤ) (p : ℤ → Prop) [DecidablePred p] :
    count l r p = ((Ioc l r).filter p).card  := by
  calc
    _ = ∑ x ∈ Ioc l r, (if p x then (1:ℤ) else 0) := mass_eq (fun x _ _ => by by_cases h : p x <;> simp [bit,h])
    _ = _ := by rw [sum_boole]

theorem mod_count {l r d t : ℤ} (h : l ≤ r) (hd : 0 < d) :
    count l r (fun x => x % d = t % d) = (r-t)/d - (l-t)/d := by
  rw [count_card]
  have e : ((Ioc l r).filter (fun x => x%d = t%d)).card =
      (Ioc ((l-t)/d) ((r-t)/d)).card := by
    apply card_nbij' (fun x => (x-t)/d) (fun j => d*j+t)
    · intro x hx
      obtain ⟨hb,hr⟩ := mem_filter.mp hx
      obtain ⟨hl,hx⟩ := mem_Ioc.mp hb
      have ex : d*((x-t)/d) = x-t := by
        have hh : (x-t)%d = 0 := by rw [Int.sub_emod,hr]; simp
        have := Int.emod_add_mul_ediv (x-t) d; omega
      apply mem_Ioc.mpr
      exact ⟨(Int.ediv_lt_iff_lt_mul hd).mpr (by rw [mul_comm,ex]; omega),
        Int.ediv_le_ediv hd (by omega)⟩
    · intro j hj
      dsimp only at *
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hj
      have hL := (Int.ediv_lt_iff_lt_mul hd).mp hl
      have hR := (Int.le_ediv_iff_mul_le hd).mp hr
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by rw [mul_comm] at hL; omega,by rw [mul_comm] at hR; omega⟩,
        by simp [Int.add_emod]⟩
    · intro x hx
      dsimp only
      have hr := (mem_filter.mp hx).2
      have hh : (x-t)%d = 0 := by rw [Int.sub_emod,hr]; simp
      have := Int.emod_add_mul_ediv (x-t) d; omega
    · intro j _; simp [Int.mul_ediv_cancel_left _ hd.ne']
  rw [e,Int.card_Ioc_of_le _ _ (Int.ediv_le_ediv hd (by omega))]

def Good (x : ℤ) := padicValNat 2 x.toNat % 2 = 0
def PosGood (x : ℤ) := x % 2 = 0 ∧ Good x

theorem goodOdd {x : ℤ} (h : x % 2 = 1) (hx : 0 ≤ x) : Good x := by
  unfold Good
  rw [padicValNat.eq_zero_of_not_dvd (show ¬2 ∣ x.toNat by omega)]

theorem goodDouble {x : ℤ} (hx : 0 < x) : Good (2*x) ↔ ¬Good x := by
  unfold Good
  rw [show (2*x).toNat = 2*x.toNat by omega, padicValNat.mul (by decide) (by omega),padicValNat_self]
  omega

theorem pos_mod {x : ℤ} (h : PosGood x) (hx : 0 < x) : x % 4 = 0 := by
  by_contra! bad
  have h1 := h.1
  have h2 := (goodDouble (x := x/2) (by omega)).mp (by convert h.2 using 1; omega)
  exact h2 (goodOdd (by omega) (by omega))

theorem mod8_pos {x : ℤ} (h : x % 8 = 4) (hx : 0 < x) : PosGood x := by
  refine ⟨by omega,?_⟩
  have ha := goodOdd (x := x/4) (by omega) (by omega)
  have hb := goodDouble (x := x/4) (by omega)
  have hc := goodDouble (x := x/2) (by omega)
  rw [show 2*(x/4) = x/2 by omega] at hb
  rw [show 2*(x/2) = x by omega] at hc
  tauto

theorem notGood_prefix (n : ℕ) :
    count 0 n (fun x => ¬Good x) = count 0 (n/2 : ℕ) Good := by
  rw [count_card,count_card]
  apply congrArg Nat.cast
  apply card_nbij' (fun x => x/2) (fun y => 2*y)
  · intro x hx
    dsimp only at *
    obtain ⟨hb,hh⟩ := mem_filter.mp hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    have he : x % 2 = 0 := by by_contra! h; exact hh (goodOdd (by omega) hl.le)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    have hx := goodDouble (x := x/2) (by omega)
    rw [show 2*(x/2) = x by omega] at hx
    tauto
  · intro y hy
    dsimp only at *
    obtain ⟨hb,hh⟩ := mem_filter.mp hy
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,fun h => (goodDouble hl).mp h hh⟩
  · intro x hx
    dsimp only at *
    obtain ⟨hb,hh⟩ := mem_filter.mp hx
    have hp := (mem_Ioc.mp hb).1
    by_contra! h; exact hh (goodOdd (by omega) hp.le)
  · intro y _; dsimp only; omega

theorem good_prefix (n : ℕ) :
    |3*count 0 n Good-2*n| ≤ (Nat.log 2 n : ℤ)+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n
      · simp [count,mass]
      · have he : Ioc (0:ℤ) 1 = {1} := by ext x; simp; omega
        have hg := goodOdd (x := 1) (by decide) (by decide)
        have hval : count 0 1 Good = 1 := by unfold count mass; rw [he,sum_singleton,bit1 hg]
        norm_num [hval]
    have hcov : count 0 n Good + count 0 n (fun x => ¬Good x) = n := by
      unfold count; rw [← mass_add]
      calc
        _ = mass 0 n (fun _ => 1) := mass_eq (fun x _ _ => by by_cases h : Good x <;> simp [bit,h])
        _ = _ := by rw [mass_one (by positivity),sub_zero]
    have hp := ih (n/2) (by omega)
    rw [Nat.log_div_base] at hp
    have hlog : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using not_lt.mp hn)
    rw [notGood_prefix] at hcov
    rw [abs_le] at hp ⊢
    omega

end
end OMA.Four

/-! ## Counts on subintervals and uniform logarithmic discrepancy -/
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section

theorem count_nonneg (l r : ℤ) (p : ℤ → Prop) : 0 ≤ count l r p := by rw [count_card]; positivity
theorem count_mono {l r : ℤ} {p q : ℤ → Prop} (h : ∀ x, l < x → x ≤ r → p x → q x) :
    count l r p ≤ count l r q := mass_mono (fun x hl hr => by
      by_cases hp : p x
      · rw [bit1 hp,bit1 (h x hl hr hp)]
      · rw [bit0 hp]; exact nonneg_bit _)
theorem count_eq {l r : ℤ} {p q : ℤ → Prop} (h : ∀ x, l < x → x ≤ r → (p x ↔ q x)) :
    count l r p = count l r q := mass_eq (fun x hl hr => congrArg bit (propext (h x hl hr)))
theorem count_split {l m r : ℤ} (h₁ : l ≤ m) (h₂ : m ≤ r) (p : ℤ → Prop) :
    count l r p = count l m p+count m r p := mass_split h₁ h₂ _
theorem count_part (l r : ℤ) (p q : ℤ → Prop) :
    count l r p = count l r (fun x => p x ∧ q x)+count l r (fun x => p x ∧ ¬q x) := by
  unfold count; rw [← mass_add]
  apply mass_eq; intro x _ _
  by_cases hp : p x <;> by_cases hq : q x <;> simp [bit,hp,hq]
theorem count_total {l r : ℤ} (hr : l ≤ r) (p : ℤ → Prop) :
    count l r p+count l r (fun x => ¬p x) = r-l := by
  unfold count; rw [← mass_add,← mass_one hr]
  apply mass_eq; intro x _ _; by_cases h : p x <;> simp [bit,h]
theorem count_subinterval {l r L R : ℤ} (h₁ : L ≤ l) (h₂ : r ≤ R) (p : ℤ → Prop) :
    count l r p ≤ count L R p := mass_subinterval h₁ h₂ _ (fun _ => nonneg_bit _)
theorem count_shift (l r d : ℤ) (p : ℤ → Prop) :
    count l r (fun x => p (x+d)) = count (l+d) (r+d) p := mass_shift l r d (fun x => bit (p x))
theorem count_dilate (l r d : ℤ) (hd : 0 < d) (p : ℤ → Prop) :
    count l r (fun x => x%d=0 ∧ p x) = count (l/d) (r/d) (fun x => p (d*x)) := by
  rw [count_card,count_card]; apply congrArg Nat.cast
  apply card_nbij' (fun x => x/d) (fun j => d*j)
  · intro x hx
    dsimp only at *
    obtain ⟨hb,hm,hp⟩ := mem_filter.mp hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    apply mem_filter.mpr
    have he : d*(x/d) = x := by have := Int.emod_add_mul_ediv x d; omega
    exact ⟨mem_Ioc.mpr ⟨(Int.ediv_lt_iff_lt_mul hd).mpr (by rw [mul_comm,he]; omega),Int.ediv_le_ediv hd hr⟩,by rw [he]; exact hp⟩
  · intro j hj
    dsimp only at *
    obtain ⟨hb,hp⟩ := mem_filter.mp hj
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    apply mem_filter.mpr
    have hL := (Int.ediv_lt_iff_lt_mul hd).mp hl
    have hR := (Int.le_ediv_iff_mul_le hd).mp hr
    rw [mul_comm j d] at hL hR
    exact ⟨mem_Ioc.mpr ⟨hL,hR⟩,by simp,hp⟩
  · intro x hx
    have hh := (mem_filter.mp hx).2.1
    dsimp only
    have := Int.emod_add_mul_ediv x d; omega
  · intro j _; simp [Int.mul_ediv_cancel_left _ hd.ne']

theorem mod2_count {l r : ℤ} (h : l ≤ r) (t : ℤ) :
    |2*count l r (fun x => x%2=t%2)-(r-l)| ≤ 1 := by
  rw [mod_count h (by decide),abs_le]; omega
theorem mod4_count {l r : ℤ} (h : l ≤ r) (t : ℤ) :
    |4*count l r (fun x => x%4=t%4)-(r-l)| ≤ 3 := by
  rw [mod_count h (by decide),abs_le]; omega

def err (N : ℕ) : ℤ := 16*((Nat.log 2 N : ℤ)+4)
theorem err_pos (N : ℕ) : 64 ≤ err N := by unfold err; omega

theorem good_count {N : ℕ} {l r : ℤ} (h₀ : 0 ≤ l) (h : l ≤ r) (hr : r ≤ N) :
    |3*count l r Good - 2*(r-l)| ≤ 2*((Nat.log 2 N : ℤ)+1) := by
  have hp := good_prefix l.toNat
  have hq := good_prefix r.toNat
  have hl' : (l.toNat : ℤ) = l := by omega
  have hr' : (r.toNat : ℤ) = r := by omega
  rw [hl'] at hp; rw [hr'] at hq
  have hs := count_split h₀ h Good
  have hlN : l.toNat ≤ N := by omega
  have hrN : r.toNat ≤ N := by omega
  have hlog := Nat.log_mono_right (b := 2) hlN
  have hlog' := Nat.log_mono_right (b := 2) hrN
  rw [abs_le] at hp hq ⊢; omega

theorem pos_count {N : ℕ} {l r : ℤ} (h₀ : 0 ≤ l) (h : l ≤ r) (hr : r ≤ N) :
    |6*count l r PosGood - (r-l)| ≤ err N := by
  have hg := good_count h₀ h hr
  have ho := mod2_count h 1
  have hs := count_part l r Good (fun x => x%2=0)
  have he : count l r (fun x => Good x ∧ x%2=0) = count l r PosGood :=
    count_eq fun _ _ _ => and_comm
  have he' : count l r (fun x => Good x ∧ ¬x%2=0) = count l r (fun x => x%2=1%2) := by
    apply count_eq; intro x hx _
    constructor
    · intro hh; omega
    · intro hh; exact ⟨goodOdd (by omega) (by omega),by omega⟩
  rw [he,he'] at hs
  rw [abs_le] at hg ho ⊢; unfold err; omega

theorem count_nat {A : Finset ℕ} {n : ℕ} (ha : A ⊆ Icc 1 n) :
    count 0 n (fun x => x.toNat ∈ A) = A.card := by
  rw [count_card]; apply congrArg Nat.cast
  apply card_nbij' Int.toNat Nat.cast
  · intro x hx; exact (mem_filter.mp hx).2
  · intro x hx; obtain ⟨h1,h2⟩ := mem_Icc.mp (ha hx)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by exact_mod_cast h2⟩,by simpa using hx⟩
  · intro x hx; have := (mem_Ioc.mp (mem_filter.mp hx).1).1; omega
  · intro x _; simp

theorem count_nat_filter {n : ℕ} (p : ℕ → Prop) :
    count 0 n (fun x => p x.toNat) = ((Icc 1 n).filter p).card := by
  rw [← count_nat (filter_subset p (Icc 1 n))]; apply count_eq
  intro x hl hr; simp only [mem_filter,mem_Icc]; constructor
  · intro hp; exact ⟨⟨by omega,by omega⟩,hp⟩
  · exact And.right

end
end OMA.Four

/-! ## Exact dyadic budgets after deleting simultaneous doubles -/
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section

abbrev oddZ (x : ℤ) := x%2=1
abbrev blank (p : ℤ → Prop) (x : ℤ) := ¬p x ∧ ¬p (2*x)
abbrev oddHole (p : ℤ → Prop) (x : ℤ) := oddZ x ∧ ¬p x
abbrev gHole (p : ℤ → Prop) (x : ℤ) := Good x ∧ ¬p x
abbrev posHole (p : ℤ → Prop) (x : ℤ) := PosGood x ∧ ¬p x
abbrev independent (p : ℤ → Prop) := ∀ x, 0 < x → p x → ¬p (2*x)

theorem odds_minus {l r : ℤ} (p : ℤ → Prop) :
    count l r (fun x => p x ∧ oddZ x)+count l r (oddHole p) = count l r oddZ := by
  have ht := count_part l r oddZ p
  rw [count_eq (p := fun x => p x ∧ oddZ x) (q := fun x => oddZ x ∧ p x) (fun _ _ _ => and_comm)]
  exact ht.symm

theorem hole_parts {l r : ℤ} (hl : 0 ≤ l) (p : ℤ → Prop) :
    count l r (oddHole p)+count l r (posHole p) = count l r (gHole p) := by
  unfold count; rw [← mass_add]; apply mass_eq
  intro x hx _
  by_cases he : oddZ x
  · have hg := goodOdd he (by omega)
    have hp : ¬PosGood x := fun h => by have := h.1; dsimp [oddZ] at he; omega
    unfold oddHole posHole gHole bit; split_ifs <;> tauto
  · have hre : x%2=0 := by dsimp [oddZ] at he; omega
    simp [bit,oddHole,posHole,gHole,he,PosGood,hre]

theorem capacity {t : ℤ} (ht : 0 ≤ t) (p : ℤ → Prop) (ind : independent p) :
    count 0 (2*t) p + count t (2*t) (gHole p) +
      count 0 t (fun x => Good x ∧ blank p x) = count 0 (2*t) Good := by
  let gp := fun x => Good x ∧ p x
  let gd := fun x => Good x ∧ p (2*x)
  have ht' := count_part 0 (2*t) p Good
  have hneg : count 0 (2*t) (fun x => p x ∧ ¬Good x) = count 0 t gd := by
    calc
      _ = count 0 (2*t) (fun x => x%2=0 ∧ (p x ∧ ¬Good x)) := count_eq (fun x hl _ => by
        constructor
        · intro hh
          have he : x%2=0 := by by_contra! bad; exact hh.2 (goodOdd (by omega) hl.le)
          exact ⟨he,hh⟩
        · exact And.right)
      _ = _ := by
        rw [count_dilate _ _ 2 (by decide),show (0:ℤ)/2=0 by decide,show 2*t/2=t by omega]
        apply count_eq; intro x hx _
        have he := goodDouble hx
        dsimp only [gd]; tauto
  have hc : count 0 (2*t) (fun x => p x ∧ Good x) = count 0 (2*t) gp := count_eq (fun _ _ _ => and_comm)
  rw [hc,hneg,count_split ht (by omega) gp] at ht'
  have ha : count 0 t gp + count 0 t gd + count 0 t (fun x => Good x ∧ blank p x) = count 0 t Good := by
    unfold count; rw [← mass_add,← mass_add]; apply mass_eq
    intro x hx _; have hi := ind x hx
    dsimp only [gp,gd]
    by_cases a : p x <;> by_cases b : p (2*x) <;> by_cases c : Good x <;> simp_all [bit]
  have hb := count_part t (2*t) Good p
  have hh := count_split ht (by omega : t ≤ 2*t) Good
  change _ = count t (2*t) gp + count t (2*t) (gHole p) at hb
  omega

theorem interval_budget {t : ℤ} (ht : 0 ≤ t) (p : ℤ → Prop) (ind : independent p) :
    count 0 (32*t) p + count (16*t) (32*t) (oddHole p) + count (8*t) (16*t) (blank p) =
      16*t+count 0 (8*t) p := by
  have h₁ := count_split (by omega : 0 ≤ 8*t) (by omega : 8*t ≤ 32*t) p
  have h₂ := count_split (by omega : 8*t ≤ 16*t) (by omega : 16*t ≤ 32*t) p
  have ho := odds_minus (l := 16*t) (r := 32*t) p
  have hn := mod_count (t := 1) (l := 16*t) (r := 32*t) (by omega) (show (0:ℤ)<2 by decide)
  change count (16*t) (32*t) oddZ = _ at hn
  have hp := count_part (16*t) (32*t) p oddZ
  have he : count (16*t) (32*t) (fun x => p x ∧ ¬oddZ x) =
      count (8*t) (16*t) (fun x => p (2*x)) := by
    calc
      _ = count (16*t) (32*t) (fun x => x%2=0 ∧ p x) := count_eq (fun x _ _ => by dsimp only [oddZ]; constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by first | assumption | omega,by first | assumption | omega⟩)
      _ = _ := by rw [count_dilate _ _ 2 (by decide)]; congr 1 <;> omega
  have cover : count (8*t) (16*t) p + count (8*t) (16*t) (fun x => p (2*x)) +
      count (8*t) (16*t) (blank p) = 8*t := by
    unfold count; rw [← mass_add,← mass_add]
    calc
      _ = mass (8*t) (16*t) (fun _ => 1) := mass_eq (fun x hx _ => by
        have hi := ind x (by omega)
        by_cases a : p x <;> by_cases b : p (2*x) <;> simp_all [bit])
      _ = _ := by rw [mass_one (by omega)]; omega
  omega

theorem lower_budget {t : ℤ} (ht : 0 ≤ t) (p : ℤ → Prop) (ind : independent p) :
    count 0 (8*t) p + count (4*t) (8*t) (oddHole p) ≤ 4*t + count 0 (2*t) (fun x => p (4*x)) := by
  have hg := count_part 0 (8*t) p oddZ
  have ho := count_split (by omega : 0 ≤ 4*t) (by omega : 4*t ≤ 8*t) (fun x => p x ∧ oddZ x)
  have hhi := odds_minus (l := 4*t) (r := 8*t) p
  have h1 := mod_count (t := 1) (l := 4*t) (r := 8*t) (by omega) (show (0:ℤ)<2 by decide)
  have h2 := mod_count (t := 1) (l := 0) (r := 4*t) (by omega) (show (0:ℤ)<2 by decide)
  change count (4*t) (8*t) oddZ = _ at h1
  change count 0 (4*t) oddZ = _ at h2
  have hev : count 0 (8*t) (fun x => p x ∧ ¬oddZ x) = count 0 (4*t) (fun x => p (2*x)) := by
    calc
      _ = count 0 (8*t) (fun x => x%2=0 ∧ p x) := count_eq (fun x _ _ => by dsimp only [oddZ]; constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by first | assumption | omega,by first | assumption | omega⟩)
      _ = _ := by rw [count_dilate _ _ 2 (by decide)]; congr 1 <;> omega
  have hsplit := count_part 0 (4*t) (fun x => p (2*x)) oddZ
  have h4 : count 0 (4*t) (fun x => p (2*x) ∧ ¬oddZ x) = count 0 (2*t) (fun x => p (4*x)) := by
    calc
      _ = count 0 (4*t) (fun x => x%2=0 ∧ p (2*x)) := count_eq (fun x _ _ => by dsimp only [oddZ]; constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by first | assumption | omega,by first | assumption | omega⟩)
      _ = _ := by
        rw [count_dilate _ _ 2 (by decide),show (0:ℤ)/2=0 by decide,show 4*t/2=2*t by omega]
        apply count_eq; intro x _ _; rw [show 2*(2*x)=4*x by omega]
  have hp : count 0 (4*t) (fun x => p x ∧ oddZ x) + count 0 (4*t) (fun x => p (2*x) ∧ oddZ x) ≤ count 0 (4*t) oddZ := by
    unfold count; rw [← mass_add]; apply mass_mono; intro x hx _
    have hi := ind x hx
    unfold bit; split_ifs <;> first | omega | tauto
  omega
end
end OMA.Four

/-! ## The four residues of a first-quarter triangle -/
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section

def blocked (l r : ℤ) (p : ℤ → Prop) (a b c d : ℤ) :=
  ∀ y, l < y → y ≤ r → ¬(p (y+a) ∧ p (y+b) ∧ p (y+c) ∧ p (y+d))

theorem count_cover4 {l r : ℤ} {s p q v w : ℤ → Prop}
    (hh : ∀ x, l < x → x ≤ r → s x → p x ∨ q x ∨ v x ∨ w x) :
    count l r s ≤ count l r p + count l r q + count l r v + count l r w := by
  unfold count; rw [← mass_add,← mass_add,← mass_add]
  apply mass_mono; intro x hx hr
  have h := hh x hx hr
  by_cases hs : s x
  · rcases h hs with h|h|h|h <;> rw [bit1 hs,bit1 h] <;>
      linarith [nonneg_bit (p x),nonneg_bit (q x),nonneg_bit (v x),nonneg_bit (w x)]
  · rw [bit0 hs]; linarith [nonneg_bit (p x),nonneg_bit (q x),nonneg_bit (v x),nonneg_bit (w x)]

theorem charge {l r a b c d : ℤ} {p S P Q V W : ℤ → Prop}
    (bl : blocked l r p a b c d)
    (hp : ∀ y, l < y → y ≤ r → S y → P (y+a) ∧ Q (y+b) ∧ V (y+c) ∧ W (y+d)) :
    count l r S ≤ count (l+a) (r+a) (fun x => P x ∧ ¬p x) +
      count (l+b) (r+b) (fun x => Q x ∧ ¬p x) + count (l+c) (r+c) (fun x => V x ∧ ¬p x) +
      count (l+d) (r+d) (fun x => W x ∧ ¬p x) := by
  have hh := count_cover4 (s := S) (p := fun y => P (y+a) ∧ ¬p (y+a))
    (q := fun y => Q (y+b) ∧ ¬p (y+b)) (v := fun y => V (y+c) ∧ ¬p (y+c))
    (w := fun y => W (y+d) ∧ ¬p (y+d)) (l := l) (r := r) (by
      intro y hl hr hs; have := bl y hl hr; have := hp y hl hr hs; tauto)
  simpa only [← count_shift] using hh

theorem pos_shift {n : ℕ} {l r a : ℤ} (hl : 0 ≤ l+a) (h : l ≤ r) (hr : r+a ≤ n) :
    |6*count l r (fun y => PosGood (y+a))-(r-l)| ≤ err n := by
  rw [count_shift]; simpa only [add_sub_add_right_eq_sub] using
    (pos_count hl (by omega) hr)

def clean (a b c : ℤ) := a%4≠0 ∧ b%4≠0 ∧ c%4≠0 ∧ a%4≠b%4 ∧ a%4≠c%4 ∧ b%4≠c%4

set_option maxHeartbeats 3000000 in
/-- Every blocked first-quarter triangle must have all four offset residues. -/
theorem residue_rule {n : ℕ} {t a b c : ℤ} {p : ℤ → Prop} (ht : 0 ≤ t) (hn : 32*t=n)
    (ha : 0 ≤ a ∧ a ≤ 8*t) (hb : 0 ≤ b ∧ b ≤ 8*t) (hc : 0 ≤ c ∧ c ≤ 8*t)
    (bl : blocked (16*t) (24*t) p 0 a b c)
    (tight : 96*count (16*t) (32*t) (gHole p) + 100*err n < 32*t) : clean a b c := by
  let U := count (16*t) (32*t) (gHole p)
  let O := count (16*t) (32*t) (oddHole p)
  let E := count (16*t) (32*t) (posHole p)
  have parts : O+E=U := hole_parts (by omega) p
  have hO : 0 ≤ O := count_nonneg _ _ _
  have hE : 0 ≤ E := count_nonneg _ _ _
  have herr := err_pos n
  change 96*U + 100*err n < 32*t at tight
  have oc (d : ℤ) (hd : 0 ≤ d ∧ d ≤ 8*t) :
      count (16*t+d) (24*t+d) (oddHole p) ≤ O := count_subinterval (by omega) (by omega) _
  have ec (d : ℤ) (hd : 0 ≤ d ∧ d ≤ 8*t) :
      count (16*t+d) (24*t+d) (posHole p) ≤ E := count_subinterval (by omega) (by omega) _
  have pp (d : ℤ) (hd : 0 ≤ d ∧ d ≤ 8*t) :
      8*t-err n ≤ 6*count (16*t) (24*t) (fun y => PosGood (y+d)) := by
    have hh := pos_shift (n := n) (l := 16*t) (r := 24*t) (a := d) (by omega) (by omega) (by omega)
    rw [abs_le] at hh; omega
  have allEven (h₁ : a%2=0) (h₂ : b%2=0) (h₃ : c%2=0) : False := by
    have h := charge (S := oddZ) (P := oddZ) (Q := oddZ) (V := oddZ) (W := oddZ) bl (by
      intro x _ _ hx; dsimp [oddZ] at *; omega)
    have hh := mod2_count (l := 16*t) (r := 24*t) (by omega) 1
    change |2*count (16*t) (24*t) oddZ - _| ≤ 1 at hh
    rw [abs_le] at hh
    change _ ≤ count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (oddHole p) at h
    have := oc 0 (by omega); have := oc a ha; have := oc b hb; have := oc c hc
    omega
  have one (i j k v : ℤ) (hi : 0 ≤ i ∧ i ≤ 8*t) (hj : 0 ≤ j ∧ j ≤ 8*t)
      (hk : 0 ≤ k ∧ k ≤ 8*t) (hv : 0 ≤ v ∧ v ≤ 8*t)
      (bb : blocked (16*t) (24*t) p i j k v)
      (hj' : i%2 ≠ j%2) (hk' : i%2 ≠ k%2) (hv' : i%2 ≠ v%2) : False := by
    have h := charge (S := fun y => PosGood (y+i)) (P := PosGood) (Q := oddZ) (V := oddZ) (W := oddZ) bb (by
      intro y _ _ h; refine ⟨h,?_⟩; have := h.1; dsimp only [oddZ]; omega)
    change _ ≤ count _ _ (posHole p)+count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (oddHole p) at h
    have := ec i hi; have := oc j hj; have := oc k hk; have := oc v hv; have := pp i hi
    omega
  have two (i j k v : ℤ) (hi : 0 ≤ i ∧ i ≤ 8*t) (hj : 0 ≤ j ∧ j ≤ 8*t)
      (hk : 0 ≤ k ∧ k ≤ 8*t) (hv : 0 ≤ v ∧ v ≤ 8*t)
      (bb : blocked (16*t) (24*t) p i j k v)
      (hij : i%4 = j%4) (hk' : i%2 ≠ k%2) (hv' : i%2 ≠ v%2) : False := by
    let B := fun y => PosGood (y+i) ∧ PosGood (y+j)
    have h := charge (S := B) (P := PosGood) (Q := PosGood) (V := oddZ) (W := oddZ) bb (by
      intro y _ _ ⟨h1,h2⟩; refine ⟨h1,h2,?_⟩; have := h1.1; dsimp only [oddZ]; omega)
    change _ ≤ count _ _ (posHole p)+count _ _ (posHole p)+count _ _ (oddHole p)+count _ _ (oddHole p) at h
    have := ec i hi; have := ec j hj; have := oc k hk; have := oc v hv
    have pi := pp i hi; have pj := pp j hj
    have hu : count (16*t) (24*t) (fun y => PosGood (y+i)) + count (16*t) (24*t) (fun y => PosGood (y+j)) ≤
        count (16*t) (24*t) B + count (16*t) (24*t) (fun y => y%4=(-i)%4) := by
      unfold count; rw [← mass_add,← mass_add]; apply mass_mono
      intro y hy _; dsimp only [B]
      by_cases h1 : PosGood (y+i) <;> by_cases h2 : PosGood (y+j)
      all_goals try have h3 := pos_mod h1 (by omega)
      all_goals try have h4 := pos_mod h2 (by omega)
      all_goals by_cases h5 : y%4=(-i)%4 <;> simp [bit, h1, h2, h5] <;> omega
    have hh := mod4_count (l := 16*t) (r := 24*t) (by omega) (-i)
    rw [abs_le] at hh
    omega
  -- Parity cases for the three nonzero offsets.
  by_contra bad
  unfold clean at bad
  by_cases haeven : a%2=0
  · by_cases hbeven : b%2=0
    · by_cases hceven : c%2=0
      · exact allEven haeven hbeven hceven
      · exact one c 0 a b hc (by omega) ha hb (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
    · by_cases hceven : c%2=0
      · exact one b 0 a c hb (by omega) ha hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
      · by_cases dup : 0%4 = a%4
        · exact two 0 a b c (by omega) ha hb hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
        · exact two b c 0 a hb hc (by omega) ha (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
  · by_cases hbeven : b%2=0
    · by_cases hceven : c%2=0
      · exact one a 0 b c ha (by omega) hb hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
      · by_cases dup : 0%4 = b%4
        · exact two 0 b a c (by omega) hb ha hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
        · exact two a c 0 b ha hc (by omega) hb (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
    · by_cases hceven : c%2=0
      · by_cases dup : 0%4 = c%4
        · exact two 0 c a b (by omega) hc ha hb (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
        · exact two a b 0 c ha hb (by omega) hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
      · exact one 0 a b c (by omega) ha hb hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
end
end OMA.Four

/-! ## Proposal deficits on intervals with one, two or three eligible offsets -/
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section

abbrev rTwo (v : ℤ) := v%4=2
abbrev occupied (p : ℤ → Prop) (v : ℤ) := rTwo v ∧ p v
abbrev qualifies (d v : ℤ) := PosGood (v+d)
abbrev proposal (p : ℤ → Prop) (d v : ℤ) := occupied p v ∧ qualifies d v

theorem two_of_qual {d v : ℤ} (hd : d%4=2) (hv : 0<v+d) (hq : qualifies d v) : rTwo v := by
  have := pos_mod hq hv; unfold rTwo; omega

theorem pair_qual {d v : ℤ} (hd : d%4=2) (h1 : 0 < v+d) (h2 : 0 < v+(-d)) (hv : rTwo v) :
    qualifies d v ∨ qualifies (-d) v := by
  dsimp only [rTwo] at hv
  by_cases h : (v+d)%8=4
  · exact Or.inl (mod8_pos h h1)
  · exact Or.inr (mod8_pos (by omega) h2)

theorem miss_one {n : ℕ} {l r d : ℤ} (hlr : l≤r) (hlo : 0 ≤ l+d) (hhi : r+d≤n) (hd : d%4=2) (p : ℤ → Prop) :
    12*(2*count l r (occupied p)-count l r (proposal p d)) ≤ 4*(r-l)+10*err n := by
  have hp : 2*count l r (occupied p)-count l r (proposal p d) ≤ 2*count l r rTwo-count l r (qualifies d) := by
    unfold count; rw [← mass_mul,← mass_mul,← mass_sub,← mass_sub]
    apply mass_mono; intro x hx _
    have hq := two_of_qual (v := x) hd (by omega)
    by_cases ha : rTwo x <;> by_cases hb : p x <;> by_cases hc : qualifies d x <;> simp [bit,proposal,occupied,ha,hb,hc] <;> first | (split_ifs <;> omega) | tauto
  have hm := mod4_count hlr 2
  change |4*count l r rTwo - _| ≤ 3 at hm
  have hg := pos_shift (l := l) (r := r) (a := d) hlo hlr hhi
  change |6*count l r (qualifies d)-_| ≤ err n at hg
  rw [abs_le] at hm hg; have := err_pos n; omega

theorem miss_two {n : ℕ} {l r d e : ℤ} (hlr : l≤r) (hd : d%4=2) (he : e%4=2)
    (ld : 0 ≤ l+d) (rd : r+d≤n) (le' : 0 ≤ l+e) (re : r+e≤n) (p : ℤ → Prop) :
    12*(2*count l r (occupied p)-count l r (proposal p d)-count l r (proposal p e)) ≤ 2*(r-l)+10*err n := by
  have hp : 2*count l r (occupied p)-count l r (proposal p d)-count l r (proposal p e) ≤
      2*count l r rTwo-count l r (qualifies d)-count l r (qualifies e) := by
    unfold count; rw [← mass_mul,← mass_mul,← mass_sub,← mass_sub,← mass_sub,← mass_sub]
    apply mass_mono; intro x hx _
    have h1 := two_of_qual (v := x) hd (by omega); have h2 := two_of_qual (v := x) he (by omega)
    by_cases ha : rTwo x <;> by_cases hb : p x <;> by_cases hc : qualifies d x <;> by_cases hh : qualifies e x <;>
      simp [bit,proposal,occupied,ha,hb,hc,hh] <;> first | (split_ifs <;> omega) | tauto
  have hm := mod4_count hlr 2
  change |4*count l r rTwo - _| ≤ 3 at hm
  have hg := pos_shift (l := l) (r := r) (a := d) ld hlr rd
  have hf := pos_shift (l := l) (r := r) (a := e) le' hlr re
  change |6*count l r (qualifies d)-_| ≤ err n at hg
  change |6*count l r (qualifies e)-_| ≤ err n at hf
  rw [abs_le] at hm hg hf; have := err_pos n; omega

theorem paid_pair {l r d : ℤ} (hd : d%4=2) (h1 : 0 ≤ l+d) (h2 : 0 ≤ l-d) (p : ℤ → Prop) :
    count l r (occupied p) ≤ count l r (proposal p d)+count l r (proposal p (-d)) := by
  unfold count; rw [← mass_add]; apply mass_mono; intro x hx _
  by_cases ho : occupied p x
  · have := pair_qual hd (by omega : 0<x+d) (by omega) ho.1
    rcases this with h|h
    · rw [bit1 ho,bit1 (show proposal p d x from ⟨ho,h⟩)]; have := nonneg_bit (proposal p (-d) x); omega
    · rw [bit1 ho,bit1 (show proposal p (-d) x from ⟨ho,h⟩)]; have := nonneg_bit (proposal p d x); omega
  · rw [bit0 ho]; exact add_nonneg (nonneg_bit _) (nonneg_bit _)

theorem miss_three {n : ℕ} {l r d e : ℤ} (hlr : l≤r) (hd : d%4=2) (he : e%4=2)
    (ld : 0 ≤ l+d) (ld' : 0 ≤ l-d) (le' : 0 ≤ l+e) (re : r+e≤n) (p : ℤ → Prop) :
    12*(2*count l r (occupied p)-count l r (proposal p d)-count l r (proposal p (-d))-count l r (proposal p e)) ≤
      (r-l)+10*err n := by
  have hpair := paid_pair (r := r) hd ld ld' p
  have hp : count l r (occupied p)-count l r (proposal p e) ≤ count l r rTwo-count l r (qualifies e) := by
    unfold count; rw [← mass_sub,← mass_sub]; apply mass_mono; intro x hx _
    have hq := two_of_qual (v := x) he (by omega)
    by_cases ha : rTwo x <;> by_cases hb : p x <;> by_cases hc : qualifies e x <;> simp [bit,proposal,occupied,ha,hb,hc] <;> first | (split_ifs <;> omega) | tauto
  have hm := mod4_count hlr 2
  change |4*count l r rTwo - _| ≤ 3 at hm
  have hg := pos_shift (l := l) (r := r) (a := e) le' hlr re
  change |6*count l r (qualifies e)-_| ≤ err n at hg
  rw [abs_le] at hm hg; have := err_pos n; omega

theorem proposal_hole {p : ℤ → Prop} {i j k v y : ℤ} (hi : 0<y+i) (hj : 0<y+j) (hk : 0<y+k) (hv : 0<y+v)
    (hkj : k%2 ≠ i%2) (hvj : v%2 ≠ i%2)
    (bb : ¬(p (y+i) ∧ p (y+j) ∧ p (y+k) ∧ p (y+v))) (h : proposal p (j-i) (y+i)) :
    gHole p (y+i) ∨ gHole p (y+j) ∨ gHole p (y+k) ∨ gHole p (y+v) := by
  obtain ⟨⟨hr, hp⟩, hq⟩ := h
  change PosGood (y+i+(j-i)) at hq
  rw [show y+i+(j-i)=y+j by omega] at hq
  dsimp only [rTwo] at hr
  have h1 := goodOdd (x := y+k) (by omega) hk.le
  have h2 := goodOdd (x := y+v) (by omega) hv.le
  have h3 := hq.2; unfold gHole; tauto

end
end OMA.Four

/-! ## Charging upper-half proposals to missing positions -/
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 400000 in
theorem unique_proposals {p : ℤ → Prop} {l r i j k v : ℤ}
    (hh : ∀ y, l<y → 0<y+i ∧ 0<y+j ∧ 0<y+k ∧ 0<y+v)
    (cl : i%4≠j%4 ∧ i%4≠k%4 ∧ i%4≠v%4 ∧ j%4≠k%4 ∧ j%4≠v%4 ∧ k%4≠v%4)
    (hij : i%2=j%2) (hkv : k%2=v%2) (hik : i%2≠k%2)
    (bl : blocked l r p i j k v) :
    count (l+i) (r+i) (proposal p (j-i)) + count (l+j) (r+j) (proposal p (i-j)) + count (l+k) (r+k) (proposal p (v-k)) + count (l+v) (r+v) (proposal p (k-v)) ≤ count (l+i) (r+i) (gHole p) + count (l+j) (r+j) (gHole p) + count (l+k) (r+k) (gHole p) + count (l+v) (r+v) (gHole p) := by
  rw [← count_shift l r i (proposal p (j-i))]
  rw [← count_shift l r i (gHole p)]
  rw [← count_shift l r j (proposal p (i-j))]
  rw [← count_shift l r j (gHole p)]
  rw [← count_shift l r k (proposal p (v-k))]
  rw [← count_shift l r k (gHole p)]
  rw [← count_shift l r v (proposal p (k-v))]
  rw [← count_shift l r v (gHole p)]
  unfold count; repeat rw [← mass_add]
  apply mass_mono; intro y hy hyr
  obtain ⟨hi,hj,hk,hv⟩ := hh y hy
  have b := bl y hy hyr
  have c0 (h : proposal p (j-i) (y+i)) : gHole p (y+i) ∨ gHole p (y+j) ∨ gHole p (y+k) ∨ gHole p (y+v) := by
    have result := proposal_hole hi hj hk hv (by clear * - hij hkv hik; omega) (by clear * - hij hkv hik; omega) (by rintro ⟨hp0,hp1,hp2,hp3⟩; exact b ⟨hp0,hp1,hp2,hp3⟩) h
    rcases result with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have c1 (h : proposal p (i-j) (y+j)) : gHole p (y+i) ∨ gHole p (y+j) ∨ gHole p (y+k) ∨ gHole p (y+v) := by
    have result := proposal_hole hj hi hk hv (by clear * - hij hkv hik; omega) (by clear * - hij hkv hik; omega) (by rintro ⟨hp1,hp0,hp2,hp3⟩; exact b ⟨hp0,hp1,hp2,hp3⟩) h
    rcases result with h|h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have c2 (h : proposal p (v-k) (y+k)) : gHole p (y+i) ∨ gHole p (y+j) ∨ gHole p (y+k) ∨ gHole p (y+v) := by
    have result := proposal_hole hk hv hi hj (by clear * - hij hkv hik; omega) (by clear * - hij hkv hik; omega) (by rintro ⟨hp2,hp3,hp0,hp1⟩; exact b ⟨hp0,hp1,hp2,hp3⟩) h
    rcases result with h|h|h|h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have c3 (h : proposal p (k-v) (y+v)) : gHole p (y+i) ∨ gHole p (y+j) ∨ gHole p (y+k) ∨ gHole p (y+v) := by
    have result := proposal_hole hv hk hi hj (by clear * - hij hkv hik; omega) (by clear * - hij hkv hik; omega) (by rintro ⟨hp3,hp2,hp0,hp1⟩; exact b ⟨hp0,hp1,hp2,hp3⟩) h
    rcases result with h|h|h|h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases h0 : proposal p (j-i) (y+i)
  · have hiR := h0.1.1
    dsimp only [rTwo] at hiR
    have h1 : ¬(proposal p (i-j) (y+j)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
    have h2 : ¬(proposal p (v-k) (y+k)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
    have h3 : ¬(proposal p (k-v) (y+v)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
    rcases c0 h0 with hh|hh|hh|hh <;> simp only [bit1 h0, bit0 h1, bit0 h2, bit0 h3, bit1 hh] <;> linarith only [nonneg_bit (gHole p (y+i)), nonneg_bit (gHole p (y+j)), nonneg_bit (gHole p (y+k)), nonneg_bit (gHole p (y+v))]
  · skip
    by_cases h1 : proposal p (i-j) (y+j)
    · have hiR := h1.1.1
      dsimp only [rTwo] at hiR
      have h2 : ¬(proposal p (v-k) (y+k)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
      have h3 : ¬(proposal p (k-v) (y+v)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
      rcases c1 h1 with hh|hh|hh|hh <;> simp only [bit0 h0, bit1 h1, bit0 h2, bit0 h3, bit1 hh] <;> linarith only [nonneg_bit (gHole p (y+i)), nonneg_bit (gHole p (y+j)), nonneg_bit (gHole p (y+k)), nonneg_bit (gHole p (y+v))]
    · skip
      by_cases h2 : proposal p (v-k) (y+k)
      · have hiR := h2.1.1
        dsimp only [rTwo] at hiR
        have h3 : ¬(proposal p (k-v) (y+v)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
        rcases c2 h2 with hh|hh|hh|hh <;> simp only [bit0 h0, bit0 h1, bit1 h2, bit0 h3, bit1 hh] <;> linarith only [nonneg_bit (gHole p (y+i)), nonneg_bit (gHole p (y+j)), nonneg_bit (gHole p (y+k)), nonneg_bit (gHole p (y+v))]
      · skip
        by_cases h3 : proposal p (k-v) (y+v)
        · have hiR := h3.1.1
          dsimp only [rTwo] at hiR
          rcases c3 h3 with hh|hh|hh|hh <;> simp only [bit0 h0, bit0 h1, bit0 h2, bit1 h3, bit1 hh] <;> linarith only [nonneg_bit (gHole p (y+i)), nonneg_bit (gHole p (y+j)), nonneg_bit (gHole p (y+k)), nonneg_bit (gHole p (y+v))]
        · simp only [bit0 h0, bit0 h1, bit0 h2, bit0 h3]; linarith only [nonneg_bit (gHole p (y+i)), nonneg_bit (gHole p (y+j)), nonneg_bit (gHole p (y+k)), nonneg_bit (gHole p (y+v))]
end
end OMA.Four

/-! ## Summing the seven intervals for the three possible parity pairings -/
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 3500000 in
theorem geometryAB {n : ℕ} {t a b z : ℤ} {p : ℤ → Prop} (hn : 32*t=n)
    (ha : 0<a) (hb : a<b) (hz : b<z) (hq : z≤8*t) (cl : clean a b z)
    (par : a%2=0)
    (bl : blocked (16*t) (32*t-z) p 0 a b z) :
    24*count (16*t) (32*t) (occupied p) ≤ 48*count (16*t) (32*t) (gHole p) -
      12*count (16*t) (16*t+z) (gHole p)+5*z+60*err n := by
  unfold clean at cl
  have hd0 : (a-0)%4=2 := by omega
  have hd1 : (0-a)%4=2 := by omega
  have hd2 : (z-b)%4=2 := by omega
  have hd3 : (b-z)%4=2 := by omega
  have h0 := miss_one (n := n) (l := 16*t) (r := 16*t+a) (by omega) (by omega) (by omega) hd0 p
  have h1 := miss_two (n := n) (l := 16*t+a) (r := 16*t+b) (by omega) hd0 hd1 (by omega) (by omega) (by omega) (by omega) p
  have h2 := miss_three (n := n) (l := 16*t+b) (r := 16*t+z) (by omega) hd0 hd2 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(a-0)=(0-a) by omega] at h2
  have h3_0 := paid_pair (l := 16*t+z) (r := 32*t-z) hd0 (by omega) (by omega) p
  rw [show -(a-0)=(0-a) by omega] at h3_0
  have h3_2 := paid_pair (l := 16*t+z) (r := 32*t-z) hd2 (by omega) (by omega) p
  rw [show -(z-b)=(b-z) by omega] at h3_2
  have h4 := miss_three (n := n) (l := 32*t-z) (r := 32*t-z+a) (by omega) hd2 hd1 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(z-b)=(b-z) by omega] at h4
  have h5 := miss_two (n := n) (l := 32*t-z+a) (r := 32*t-z+b) (by omega) hd2 hd3 (by omega) (by omega) (by omega) (by omega) p
  have h6 := miss_one (n := n) (l := 32*t-z+b) (r := 32*t) (by omega) (by omega) (by omega) hd3 p
  have sO_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t) (occupied p)
  have sO_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t) (occupied p)
  have sO_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t) (occupied p)
  have sO_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (occupied p)
  have sO_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (occupied p)
  have sO_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (occupied p)
  have s0_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t-z) (proposal p (a-0))
  have s0_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z) (proposal p (a-0))
  have s0_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z) (proposal p (a-0))
  have s1_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z+a) (proposal p (0-a))
  have s1_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+a) (proposal p (0-a))
  have s1_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+a) (proposal p (0-a))
  have s2_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+b) (proposal p (z-b))
  have s2_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+b) (proposal p (z-b))
  have s2_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t-z+b) (proposal p (z-b))
  have s3_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (proposal p (b-z))
  have s3_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (proposal p (b-z))
  have s3_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (proposal p (b-z))
  have hc := unique_proposals (p := p) (l := 16*t) (r := 32*t-z) (i := 0) (j := a) (k := b) (v := z)
    (by intro y hy; omega) (by omega) (by omega) (by omega) (by omega) (by intro y hy hr; rintro ⟨hp0,hp1,hp2,hp3⟩; exact bl y hy hr ⟨hp0,hp1,hp2,hp3⟩)
  simp only [add_zero, sub_add_cancel] at hc
  have g0 := count_subinterval (by omega : 16*t≤16*t) (by omega : 32*t-z≤32*t) (gHole p)
  have g1 := count_subinterval (by omega : 16*t≤16*t+a) (by omega : 32*t-z+a≤32*t) (gHole p)
  have g2 := count_subinterval (by omega : 16*t≤16*t+b) (by omega : 32*t-z+b≤32*t) (gHole p)
  have g3 := count_split (by omega : 16*t≤16*t+z) (by omega : 16*t+z≤32*t) (gHole p)
  simp only [add_zero, sub_add_cancel, sub_zero, zero_sub] at *
  linear_combination h0 + h1 + h2 + h4 + h5 + h6 + 12*h3_0 + 12*h3_2 + 24*sO_1 + 24*sO_2 + 24*sO_3 + 24*sO_4 + 24*sO_5 + 24*sO_6 + 12*hc + 12*g0 + 12*g1 + 12*g2 + hb.le - 12*g3 - 12*s0_1 - 12*s0_2 - 12*s0_3 - 12*s1_2 - 12*s1_3 - 12*s1_4 - 12*s2_3 - 12*s2_4 - 12*s2_5 - 12*s3_4 - 12*s3_5 - 12*s3_6
set_option maxHeartbeats 3500000 in
theorem geometryAC {n : ℕ} {t a b z : ℤ} {p : ℤ → Prop} (hn : 32*t=n)
    (ha : 0<a) (hb : a<b) (hz : b<z) (hq : z≤8*t) (cl : clean a b z)
    (par : b%2=0)
    (bl : blocked (16*t) (32*t-z) p 0 a b z) :
    24*count (16*t) (32*t) (occupied p) ≤ 48*count (16*t) (32*t) (gHole p) -
      12*count (16*t) (16*t+z) (gHole p)+5*z+60*err n := by
  unfold clean at cl
  have hd0 : (b-0)%4=2 := by omega
  have hd1 : (z-a)%4=2 := by omega
  have hd2 : (0-b)%4=2 := by omega
  have hd3 : (a-z)%4=2 := by omega
  have h0 := miss_one (n := n) (l := 16*t) (r := 16*t+a) (by omega) (by omega) (by omega) hd0 p
  have h1 := miss_two (n := n) (l := 16*t+a) (r := 16*t+b) (by omega) hd0 hd1 (by omega) (by omega) (by omega) (by omega) p
  have h2 := miss_three (n := n) (l := 16*t+b) (r := 16*t+z) (by omega) hd0 hd1 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(b-0)=(0-b) by omega] at h2
  have h3_0 := paid_pair (l := 16*t+z) (r := 32*t-z) hd0 (by omega) (by omega) p
  rw [show -(b-0)=(0-b) by omega] at h3_0
  have h3_1 := paid_pair (l := 16*t+z) (r := 32*t-z) hd1 (by omega) (by omega) p
  rw [show -(z-a)=(a-z) by omega] at h3_1
  have h4 := miss_three (n := n) (l := 32*t-z) (r := 32*t-z+a) (by omega) hd1 hd2 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(z-a)=(a-z) by omega] at h4
  have h5 := miss_two (n := n) (l := 32*t-z+a) (r := 32*t-z+b) (by omega) hd2 hd3 (by omega) (by omega) (by omega) (by omega) p
  have h6 := miss_one (n := n) (l := 32*t-z+b) (r := 32*t) (by omega) (by omega) (by omega) hd3 p
  have sO_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t) (occupied p)
  have sO_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t) (occupied p)
  have sO_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t) (occupied p)
  have sO_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (occupied p)
  have sO_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (occupied p)
  have sO_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (occupied p)
  have s0_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t-z) (proposal p (b-0))
  have s0_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z) (proposal p (b-0))
  have s0_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z) (proposal p (b-0))
  have s1_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z+a) (proposal p (z-a))
  have s1_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+a) (proposal p (z-a))
  have s1_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+a) (proposal p (z-a))
  have s2_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+b) (proposal p (0-b))
  have s2_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+b) (proposal p (0-b))
  have s2_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t-z+b) (proposal p (0-b))
  have s3_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (proposal p (a-z))
  have s3_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (proposal p (a-z))
  have s3_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (proposal p (a-z))
  have hc := unique_proposals (p := p) (l := 16*t) (r := 32*t-z) (i := 0) (j := b) (k := a) (v := z)
    (by intro y hy; omega) (by omega) (by omega) (by omega) (by omega) (by intro y hy hr; rintro ⟨hp0,hp2,hp1,hp3⟩; exact bl y hy hr ⟨hp0,hp1,hp2,hp3⟩)
  simp only [add_zero, sub_add_cancel] at hc
  have g0 := count_subinterval (by omega : 16*t≤16*t) (by omega : 32*t-z≤32*t) (gHole p)
  have g1 := count_subinterval (by omega : 16*t≤16*t+a) (by omega : 32*t-z+a≤32*t) (gHole p)
  have g2 := count_subinterval (by omega : 16*t≤16*t+b) (by omega : 32*t-z+b≤32*t) (gHole p)
  have g3 := count_split (by omega : 16*t≤16*t+z) (by omega : 16*t+z≤32*t) (gHole p)
  simp only [add_zero, sub_add_cancel, sub_zero, zero_sub] at *
  linear_combination h0 + h1 + h2 + h4 + h5 + h6 + 12*h3_0 + 12*h3_1 + 24*sO_1 + 24*sO_2 + 24*sO_3 + 24*sO_4 + 24*sO_5 + 24*sO_6 + 12*hc + 12*g0 + 12*g1 + 12*g2 + hb.le - 12*g3 - 12*s0_1 - 12*s0_2 - 12*s0_3 - 12*s1_2 - 12*s1_3 - 12*s1_4 - 12*s2_3 - 12*s2_4 - 12*s2_5 - 12*s3_4 - 12*s3_5 - 12*s3_6
set_option maxHeartbeats 3500000 in
theorem geometryAD {n : ℕ} {t a b z : ℤ} {p : ℤ → Prop} (hn : 32*t=n)
    (ha : 0<a) (hb : a<b) (hz : b<z) (hq : z≤8*t) (cl : clean a b z)
    (par : z%2=0)
    (bl : blocked (16*t) (32*t-z) p 0 a b z) :
    24*count (16*t) (32*t) (occupied p) ≤ 48*count (16*t) (32*t) (gHole p) -
      12*count (16*t) (16*t+z) (gHole p)+5*z+60*err n := by
  unfold clean at cl
  have hd0 : (z-0)%4=2 := by omega
  have hd1 : (b-a)%4=2 := by omega
  have hd2 : (a-b)%4=2 := by omega
  have hd3 : (0-z)%4=2 := by omega
  have h0 := miss_one (n := n) (l := 16*t) (r := 16*t+a) (by omega) (by omega) (by omega) hd0 p
  have h1 := miss_two (n := n) (l := 16*t+a) (r := 16*t+b) (by omega) hd0 hd1 (by omega) (by omega) (by omega) (by omega) p
  have h2 := miss_three (n := n) (l := 16*t+b) (r := 16*t+z) (by omega) hd1 hd0 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(b-a)=(a-b) by omega] at h2
  have h3_0 := paid_pair (l := 16*t+z) (r := 32*t-z) hd0 (by omega) (by omega) p
  rw [show -(z-0)=(0-z) by omega] at h3_0
  have h3_1 := paid_pair (l := 16*t+z) (r := 32*t-z) hd1 (by omega) (by omega) p
  rw [show -(b-a)=(a-b) by omega] at h3_1
  have h4 := miss_three (n := n) (l := 32*t-z) (r := 32*t-z+a) (by omega) hd1 hd3 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(b-a)=(a-b) by omega] at h4
  have h5 := miss_two (n := n) (l := 32*t-z+a) (r := 32*t-z+b) (by omega) hd2 hd3 (by omega) (by omega) (by omega) (by omega) p
  have h6 := miss_one (n := n) (l := 32*t-z+b) (r := 32*t) (by omega) (by omega) (by omega) hd3 p
  have sO_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t) (occupied p)
  have sO_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t) (occupied p)
  have sO_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t) (occupied p)
  have sO_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (occupied p)
  have sO_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (occupied p)
  have sO_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (occupied p)
  have s0_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t-z) (proposal p (z-0))
  have s0_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z) (proposal p (z-0))
  have s0_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z) (proposal p (z-0))
  have s1_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z+a) (proposal p (b-a))
  have s1_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+a) (proposal p (b-a))
  have s1_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+a) (proposal p (b-a))
  have s2_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+b) (proposal p (a-b))
  have s2_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+b) (proposal p (a-b))
  have s2_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t-z+b) (proposal p (a-b))
  have s3_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (proposal p (0-z))
  have s3_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (proposal p (0-z))
  have s3_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (proposal p (0-z))
  have hc := unique_proposals (p := p) (l := 16*t) (r := 32*t-z) (i := 0) (j := z) (k := a) (v := b)
    (by intro y hy; omega) (by omega) (by omega) (by omega) (by omega) (by intro y hy hr; rintro ⟨hp0,hp3,hp1,hp2⟩; exact bl y hy hr ⟨hp0,hp1,hp2,hp3⟩)
  simp only [add_zero, sub_add_cancel] at hc
  have g0 := count_subinterval (by omega : 16*t≤16*t) (by omega : 32*t-z≤32*t) (gHole p)
  have g1 := count_subinterval (by omega : 16*t≤16*t+a) (by omega : 32*t-z+a≤32*t) (gHole p)
  have g2 := count_subinterval (by omega : 16*t≤16*t+b) (by omega : 32*t-z+b≤32*t) (gHole p)
  have g3 := count_split (by omega : 16*t≤16*t+z) (by omega : 16*t+z≤32*t) (gHole p)
  simp only [add_zero, sub_add_cancel, sub_zero, zero_sub] at *
  linear_combination h0 + h1 + h2 + h4 + h5 + h6 + 12*h3_0 + 12*h3_1 + 24*sO_1 + 24*sO_2 + 24*sO_3 + 24*sO_4 + 24*sO_5 + 24*sO_6 + 12*hc + 12*g0 + 12*g1 + 12*g2 + hb.le - 12*g3 - 12*s0_1 - 12*s0_2 - 12*s0_3 - 12*s1_2 - 12*s1_3 - 12*s1_4 - 12*s2_3 - 12*s2_4 - 12*s2_5 - 12*s3_4 - 12*s3_5 - 12*s3_6
theorem geometry {n : ℕ} {t a b z : ℤ} {p : ℤ → Prop} (hn : 32*t=n)
    (ha : 0<a) (hb : a<b) (hz : b<z) (hq : z≤8*t) (cl : clean a b z)
    (bl : blocked (16*t) (32*t-z) p 0 a b z) :
    24*count (16*t) (32*t) (occupied p) ≤ 48*count (16*t) (32*t) (gHole p) -
      12*count (16*t) (16*t+z) (gHole p)+5*z+60*err n := by
  by_cases h : a%2=0
  · exact geometryAB hn ha hb hz hq cl h bl
  by_cases hh : b%2=0
  · exact geometryAC hn ha hb hz hq cl hh bl
  apply geometryAD hn ha hb hz hq cl _ bl
  unfold clean at cl; omega
end
end OMA.Four

/-! ## Reflection below the largest occupied scaled endpoint -/
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section

theorem count_length {l r : ℤ} (h : l ≤ r) (p : ℤ → Prop) : count l r p ≤ r-l := by
  have := count_total h p; have := count_nonneg l r (fun x => ¬p x); omega

theorem count_mask {L l r R : ℤ} (hl : L ≤ l) (hr : r ≤ R) (p : ℤ → Prop) :
    count L R (fun x => l < x ∧ x ≤ r ∧ p x) = count l r p := by
  rw [count_card,count_card]
  congr 2
  ext x; simp only [mem_filter,mem_Ioc]; constructor
  · rintro ⟨_,a,b,c⟩; exact ⟨⟨a,b⟩,c⟩
  · rintro ⟨⟨a,b⟩,c⟩; exact ⟨⟨by omega,by omega⟩,a,b,c⟩

theorem reflect_count (l r M : ℤ) (p : ℤ → Prop) :
    count l r (fun x => p (M-x)) = count (M-r-1) (M-l-1) p := by
  unfold count mass
  apply sum_nbij' (fun x => M-x) (fun y => M-y)
  · intro x hx; obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx; exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro y hy; obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy; exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro x _; omega
  · intro y _; omega
  · intro x _; rfl

theorem reflected_edge {l m : ℤ} (hl : 0 ≤ l) (hm : l ≤ m) (p : ℤ → Prop)
    (dense : m+8 < 2*count l m p) :
    ∃ i j, l < i ∧ i < j ∧ i+j ≤ m ∧ p i ∧ p j ∧ p (i+j) ∧ count l m p-2 ≤ j := by
  let B := (Ioc l m).filter p
  have hcard : count l m p = B.card := count_card _ _ _
  have hne : B.Nonempty := card_pos.mp (by omega)
  let M := B.max' hne
  have hM : M ∈ B := max'_mem _ _
  obtain ⟨hMb,hMp⟩ := mem_filter.mp hM
  obtain ⟨hMl,hMm⟩ := mem_Ioc.mp hMb
  let P := fun x => l < x ∧ x ≤ M ∧ p x
  have h : count 0 M P = count l m p := by
    rw [show count 0 M P=count l M p from count_mask hl le_rfl p]
    rw [count_split hMl.le hMm p]
    have hz : count M m p=0 := by
      unfold count; rw [← mass_zero M m]; apply mass_eq; intro x hx hr
      apply bit0; intro hp
      have hb : x∈B := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hr⟩,hp⟩
      exact hx.not_ge (le_max' _ _ hb)
    omega
  let k := count l m p-2
  have hbnd := count_length (by omega : 0 ≤ M) P
  have hk : 0 ≤ M-k ∧ M-k ≤ k-1 ∧ k ≤ M-1 := by dsimp only [k]; omega
  by_contra! bad
  have dis : count (k-1) (M-1) P + count 0 (M-k) P ≤ M-k := by
    rw [← show count (k-1) (M-1) (fun x => P (M-x)) = count 0 (M-k) P by
      simpa only [show M-(M-1)-1=0 by omega,show M-(k-1)-1=M-k by omega] using reflect_count (k-1) (M-1) M P]
    unfold count; rw [← mass_add]
    calc
      _ ≤ mass (k-1) (M-1) (fun _ => 1) := by
        apply mass_mono; intro x hx hr
        by_cases h1 : P x <;> by_cases h2 : P (M-x) <;> simp [bit,h1,h2]
        exfalso
        obtain ⟨hp,_,hp'⟩ := h1; obtain ⟨hq,_,hq'⟩ := h2
        have he : M-x+x=M := by omega
        have hb := bad (M-x) x hq (by omega) (by omega) hq' hp' (by rw [he]; exact hMp)
        dsimp only [k] at hx; omega
      _ = _ := by rw [mass_one (by omega)]; omega
  have hs := count_split hk.1 (by omega : M-k ≤ M) P
  have ht := count_split hk.2.1 (by omega : k-1 ≤ M) P
  have hu := count_split (by omega : k-1 ≤ M-1) (by omega : M-1 ≤ M) P
  have hv := count_length hk.2.1 P
  have hw := count_length (by omega : M-1 ≤ M) P
  dsimp only [k] at *; omega

end
end OMA.Four

/-! ## The common odd neighbors of the reflected edge -/
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section

abbrev common (p : ℤ → Prop) (e f x : ℤ) := oddZ x ∧ p x ∧ p (x+e) ∧ p (x+f)
abbrev classHole (p : ℤ → Prop) (r x : ℤ) := x%4=(-r)%4 ∧ ¬p x

theorem common_upper {n : ℕ} {t e f : ℤ} {p : ℤ → Prop} (hn : 32*t=n)
    (he : 0 < e) (hf : e < f) (hq : f ≤ 8*t) (em : e%4=0) (fm : f%4=0)
    (width : 6*count (16*t) (32*t) (gHole p)+12*count (16*t) (32*t) (oddHole p)+err n < f)
    (late : ∀ x, 4*t < x → x ≤ 16*t → common p e f x → 8*t < x)
    (excl : ∀ x, 4*t < x → x ≤ 16*t → common p e f x → blocked (16*t) (32*t-x) p 0 e f x) :
    count (4*t) (16*t) (common p e f) ≤ 3*count (16*t) (32*t) (gHole p)+err n := by
  let C := fun r => count (16*t) (32*t) (classHole p r)
  let O := count (16*t) (32*t) (oddHole p)
  let P := count (16*t) (32*t) (posHole p)
  have hs : C 1+C 3=O := by
    dsimp only [C,O]; unfold count; rw [← mass_add]; apply mass_eq
    intro x _ _; unfold oddHole oddZ classHole bit; by_cases hh : p x <;> simp only [hh,not_true_eq_false,and_false,ite_false,not_false_eq_true,and_true] <;> (try split_ifs) <;> omega
  have hp : O+P=count (16*t) (32*t) (gHole p) := hole_parts (by omega) p
  have mC (r : ℤ) (hr : r%2=1) : C r ≤ O := by
    apply count_mono; intro x _ _ ⟨hx,hh⟩; exact ⟨by unfold oddZ; omega,hh⟩
  have bound (x : ℤ) (hl : 4*t < x) (hu : x ≤ 16*t) (hh : common p e f x) :
      16*t-x ≤ 12*C x+6*P+err n := by
    have ho := hh.1; dsimp only [oddZ] at ho
    have hx := late x hl hu hh
    let l := 16*t
    let r := 32*t-x
    have h := charge (S := fun y => PosGood (y+x)) (P := fun v => v%4=(-x)%4)
      (Q := fun v => v%4=(-x)%4) (V := fun v => v%4=(-x)%4) (W := PosGood) (excl x hl hu hh)
      (by intro y hy hr h; have ha := pos_mod h (by omega); exact ⟨by omega,by omega,by omega,h⟩)
    simp only [add_zero] at h
    change count l r (fun y => PosGood (y+x)) ≤ count l r (classHole p x)+
      count (l+e) (r+e) (classHole p x)+count (l+f) (r+f) (classHole p x)+
      count (l+x) (r+x) (posHole p) at h
    have h1 : count l r (classHole p x) ≤ C x := count_subinterval le_rfl (by dsimp [r]; omega) _
    have h2 : count (l+e) (r+e) (classHole p x) ≤ C x := count_subinterval (by dsimp [l]; omega) (by dsimp [r]; omega) _
    have h3 : count (l+f) (r+f) (classHole p x) ≤ C x := count_subinterval (by dsimp [l]; omega) (by dsimp [r]; omega) _
    have h4 : count (l+x) (r+x) (posHole p) ≤ P := count_subinterval (by dsimp [l]; omega) (by dsimp [r]; omega) _
    have hh' := pos_shift (n := n) (l := l) (r := r) (a := x) (by dsimp [l]; omega)
      (by dsimp [l,r]; omega) (by dsimp [r]; omega)
    rw [abs_le] at hh'
    have eq : r-l=16*t-x := by dsimp [l,r]; omega
    have := mC x ho
    change 6*_+12*O+err n < f at width
    have gap : r ≤ l+f := by omega
    have h5 : count l r (classHole p x)+count (l+f) (r+f) (classHole p x) ≤ C x := by
      have h6 := count_split (by dsimp [l,r]; omega : l ≤ r) (by dsimp [r]; omega : r ≤ 32*t) (classHole p x)
      have h7 := count_subinterval gap (by dsimp [r]; omega : r+f ≤ 32*t) (classHole p x)
      change C x = _ at h6; omega
    omega
  let T := common p e f
  let length := fun r => 12*C r+6*P+err n
  have per (r : ℤ) : 4*count (4*t) (16*t) (fun x => T x ∧ x%4=r%4) ≤ length r +4 := by
    let l := min (4*t) (16*t-length r-1)
    let lo := 16*t-length r-1
    let R := fun x : ℤ => x%4=r%4
    have h1 : count (4*t) (16*t) (fun x => T x ∧ x%4=r%4) ≤ count (4*t) (16*t) (fun x => lo < x ∧ x ≤ 16*t ∧ R x) := by
      apply count_mono; intro x hl hr ⟨hh,heq⟩
      have h := bound x hl hr hh
      have eq : C x=C r := by
        apply count_eq; intro v _ _; unfold classHole; have heq' : (-x)%4=(-r)%4 := by omega
        rw [heq']
      dsimp only [length,lo]; rw [eq] at h; exact ⟨by omega,hr,heq⟩
    have h2 := count_subinterval (min_le_left (4*t) lo) (le_rfl : 16*t ≤ 16*t) (fun x => lo < x ∧ x ≤ 16*t ∧ R x)
    rw [count_mask (min_le_right _ _) le_rfl] at h2
    have hpos := count_nonneg (16*t) (32*t) (classHole p r)
    have hp' : 0 ≤ P := count_nonneg _ _ _
    have her := err_pos n
    have hlo : lo ≤ 16*t := by dsimp only [lo,length,C]; omega
    have h3 := mod4_count hlo r
    change |4*count lo (16*t) R-(16*t-lo)|≤3 at h3; rw [abs_le] at h3
    dsimp only [lo] at *; omega
  have h1 := per 1; have h3 := per 3
  have hT : count (4*t) (16*t) T = count (4*t) (16*t) (fun x => T x ∧ x%4=1%4)+count (4*t) (16*t) (fun x => T x ∧ x%4=3%4) := by
    unfold count; rw [← mass_add]; apply mass_eq; intro x _ _
    by_cases h : T x
    · have ho := h.1; dsimp only [oddZ] at ho
      by_cases hr : x%4=1
      · have hh : x%4≠3 := by omega
        simp [bit,h,hr,hh]
      · have hh : x%4=3 := by omega
        simp [bit,h,hr,hh]
    · simp [bit,h]
  change count _ _ T ≤ _; dsimp only [length] at h1 h3
  have := err_pos n; omega

end
end OMA.Four

/-! ## Missing odds, occupied doubles and the central gap -/
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section

abbrev oddBlank (p : ℤ → Prop) (x : ℤ) := oddZ x ∧ blank p x

theorem gap_odd {t s : ℤ} {p : ℤ → Prop} (hs : 0 ≤ s) (gap : ∀ x, 4*t ≤ x → x < 4*t+s → ¬p x) :
    s-2 ≤ 2*count (4*t) (4*t+max 0 (s-1)) (oddHole p) := by
  by_cases h : s=0
  · have := count_nonneg (4*t) (4*t+max 0 (s-1)) (oddHole p); omega
  have eq : max 0 (s-1)=s-1 := by omega
  rw [eq]
  have h1 : count (4*t) (4*t+(s-1)) (oddHole p)=count (4*t) (4*t+(s-1)) oddZ := by
    apply count_eq; intro x hx hr; have hh := gap x (by omega) (by omega)
    exact ⟨And.left,fun h => ⟨h,hh⟩⟩
  have hh := mod2_count (by omega : 4*t ≤ 4*t+(s-1)) 1
  change |2*count (4*t) (4*t+(s-1)) oddZ-_| ≤ 1 at hh
  rw [abs_le] at hh; omega

theorem missing_lower {n : ℕ} {t s e f : ℤ} {p : ℤ → Prop}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hes : s < e) (hef : e < f) (hfh : 4*t < f) (hfu : f ≤ 8*t)
    (em : e%4=0) (fm : f%4=0) (smax : s ≤ 4*t)
    (gap : ∀ x, 4*t ≤ x → x < 4*t+s → ¬p x)
    (hT : count (4*t) (16*t) (common p e f) ≤ 3*count (16*t) (32*t) (gHole p)+err n) :
    12*t+s ≤ 6*count (16*t) (32*t) (occupied p) + 6*count (16*t) (32*t) (gHole p) +
      4*(count (4*t) (8*t) (oddHole p)+count (16*t) (32*t) (oddHole p)) +
      6*count (8*t) (16*t) (oddBlank p)+2*err n+2 := by
  let H := oddHole p
  let D := 4*t+max 0 (s-1)
  have hcov := count_cover4 (l := 4*t) (r := 16*t) (s := oddZ) (p := common p e f)
    (q := H) (v := fun x => H (x+e)) (w := fun x => H (x+f)) (by
      intro x _ _ hx; have he : oddZ (x+e) := by dsimp only [oddZ] at *; omega
      have hf : oddZ (x+f) := by dsimp only [oddZ] at *; omega
      dsimp only [H,oddHole,common]; tauto)
  rw [count_shift,count_shift] at hcov
  have hg := gap_odd hs gap
  change s-2 ≤ 2*count (4*t) D H at hg
  have h1 := count_split (by omega : 4*t ≤ 8*t) (by omega : 8*t ≤ 16*t) H
  have h2 := count_subinterval (by dsimp [D]; omega : D ≤ 4*t+e) (by omega : 16*t+e ≤ 32*t) H
  have h3 := count_subinterval (by omega : 8*t ≤ 4*t+f) (by omega : 16*t+f ≤ 32*t) H
  have h4 := count_split (by dsimp [D]; omega : 4*t ≤ D) (by dsimp [D]; omega : D ≤ 32*t) H
  have h5 := count_split (by omega : 4*t ≤ 8*t) (by omega : 8*t ≤ 32*t) H
  have h6 := count_split (by omega : 8*t ≤ 16*t) (by omega : 16*t ≤ 32*t) H
  have ho := mod_count (t := 1) (l := 4*t) (r := 16*t) (by omega) (show (0:ℤ) < 2 by decide)
  change count (4*t) (16*t) oddZ = _ at ho
  have hodd : count (4*t) (16*t) oddZ=6*t := by omega
  have h7 : count (8*t) (16*t) H ≤ count (8*t) (16*t) (oddBlank p)+count (16*t) (32*t) (occupied p) := by
    have hd := count_dilate (16*t) (32*t) 2 (by decide) (occupied p)
    rw [show 16*t/2=8*t by omega,show 32*t/2=16*t by omega] at hd
    have hx : count (16*t) (32*t) (fun x => x%2=0 ∧ occupied p x) ≤ count (16*t) (32*t) (occupied p) :=
      count_mono (fun _ _ _ => And.right)
    rw [hd] at hx
    have hz : count (8*t) (16*t) H ≤ count (8*t) (16*t) (oddBlank p)+count (8*t) (16*t) (fun x => occupied p (2*x)) := by
      unfold count; rw [← mass_add]; apply mass_mono; intro x _ _
      change bit (H x) ≤ bit (oddBlank p x)+bit (occupied p (2*x))
      by_cases hh : H x
      · obtain ⟨hh',hp⟩ := hh
        have hres : rTwo (2*x) := by dsimp only [rTwo,oddZ] at *; omega
        by_cases h' : p (2*x)
        · have := le1_bit (H x); have := nonneg_bit (oddBlank p x)
          rw [bit1 (show occupied p (2*x) from ⟨hres,h'⟩)]; omega
        · have := le1_bit (H x); have := nonneg_bit (occupied p (2*x))
          rw [bit1 (show oddBlank p x from ⟨hh',hp,h'⟩)]; omega
      · rw [bit0 hh]; exact add_nonneg (nonneg_bit _) (nonneg_bit _)
    omega
  change _ ≤ _ + _ + 4*(count _ _ H + count _ _ H) + _ + _ + _; omega

theorem gap_budget {t s z : ℤ} {p : ℤ → Prop} (ht : 0 ≤ t) (hs : 0 ≤ s) (smax : s ≤ 4*t)
    (h4 : 4*s ≤ z) (gap : ∀ x, 4*t ≤ x → x < 4*t+s → ¬p x) (ind : independent p) :
    s-2 ≤ 2*(count (4*t) (4*t+max 0 (s-1)) (oddBlank p)+count (16*t) (16*t+z) (gHole p)) := by
  let D := 4*t+max 0 (s-1)
  have hg := gap_odd hs gap
  change _ ≤ 2*count (4*t) D (oddHole p) at hg
  have h1 : count (4*t) D (oddHole p) ≤ count (4*t) D (oddBlank p) + count (4*t) D (fun x => gHole p (4*x)) := by
    unfold count; rw [← mass_add]; apply mass_mono; intro x hl hr
    change bit (oddHole p x) ≤ bit (oddBlank p x)+bit (gHole p (4*x))
    by_cases hh : oddHole p x
    · have ho := hh.1; have hn := hh.2
      by_cases hp : p (2*x)
      · have h48 : (4*x)%8=4 := by dsimp only [oddZ] at ho; omega
        have hG := (mod8_pos h48 (by omega)).2
        have not4 := ind (2*x) (by omega) hp
        rw [show 2*(2*x)=4*x by omega] at not4
        rw [bit1 hh,bit1 (show gHole p (4*x) from ⟨hG,not4⟩)]; have := nonneg_bit (oddBlank p x); omega
      · rw [bit1 hh,bit1 (show oddBlank p x from ⟨ho,hn,hp⟩)]; have := nonneg_bit (gHole p (4*x)); omega
    · rw [bit0 hh]; exact add_nonneg (nonneg_bit _) (nonneg_bit _)
  have h2 := count_dilate (16*t) (4*D) 4 (by decide) (gHole p)
  rw [show 16*t/4=4*t by omega,show 4*D/4=D by omega] at h2
  have h3 : count (16*t) (4*D) (fun x => x%4=0 ∧ gHole p x) ≤ count (16*t) (4*D) (gHole p) :=
    count_mono (fun _ _ _ => And.right)
  have h5 := count_subinterval (le_rfl : 16*t ≤ 16*t) (by dsimp [D]; omega : 4*D ≤ 16*t+z) (gHole p)
  change _ ≤ 2*(count (4*t) D (oddBlank p)+_); omega
end
end OMA.Four

/-! ## Triangles in the first quarter and the localized fold -/
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section

def tri (p : ℤ → Prop) (a b c : ℤ) := p a ∧ p b ∧ p c ∧ a≠b ∧ a≠c ∧ b≠c ∧
    p (a+b) ∧ p (a+c) ∧ p (b+c)
def noFour (p : ℤ → Prop) := ∀ a b c, 0 < a → 0 < b → 0 < c → tri p a b c →
    ∀ y, a < y → b < y → c < y → ¬(p y ∧ p (y+a) ∧ p (y+b) ∧ p (y+c))

theorem triangle_block {p : ℤ → Prop} (free : noFour p) {a b c l r : ℤ}
    (hpos : 0 < a ∧ 0 < b ∧ 0 < c) (hmax : a ≤ l ∧ b ≤ l ∧ c ≤ l) (tr : tri p a b c) :
    blocked l r p 0 a b c := by
  intro y hl _; simpa only [add_zero] using free a b c hpos.1 hpos.2.1 hpos.2.2 tr y (by omega) (by omega) (by omega)

theorem tri_swap {p : ℤ → Prop} {a b c : ℤ} (tr : tri p a b c) : tri p b a c := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := tr
  exact ⟨h2,h1,h3,Ne.symm h4,h6,h5,by simpa [add_comm] using h7,h9,h8⟩
theorem tri_rotate {p : ℤ → Prop} {a b c : ℤ} (tr : tri p a b c) : tri p b c a := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := tr
  exact ⟨h2,h3,h1,h6,Ne.symm h4,Ne.symm h5,h9,by simpa [add_comm] using h7,by simpa [add_comm] using h8⟩

theorem sort_tri {p : ℤ → Prop} {a b c k : ℤ} (tr : tri p a b c)
    (ha : 0 < a ∧ a ≤ k) (hb : 0 < b ∧ b ≤ k) (hc : 0 < c ∧ c ≤ k) :
    ∃ u v z, 0 < u ∧ u < v ∧ v < z ∧ z ≤ k ∧ tri p u v z := by
  have h1 := tr.2.2.2.1; have h2 := tr.2.2.2.2.1; have h3 := tr.2.2.2.2.2.1
  by_cases ab : a < b <;> by_cases bc : b < c <;> by_cases ac : a < c
  all_goals first
    | exact ⟨a,b,c,by omega,by omega,by omega,by omega,tr⟩
    | exact ⟨b,c,a,by omega,by omega,by omega,by omega,tri_rotate tr⟩
    | exact ⟨c,a,b,by omega,by omega,by omega,by omega,tri_rotate (tri_rotate tr)⟩
    | exact ⟨b,a,c,by omega,by omega,by omega,by omega,tri_swap tr⟩
    | exact ⟨c,b,a,by omega,by omega,by omega,by omega,tri_swap (tri_rotate tr)⟩
    | exact ⟨a,c,b,by omega,by omega,by omega,by omega,tri_swap (tri_rotate (tri_rotate tr))⟩

theorem count_from_nat (m : ℕ) (p : ℤ → Prop) :
    count 0 m p = ((Icc 1 m).filter fun j : ℕ => p j).card := by
  rw [← count_nat_filter]
  apply count_eq; intro x hx _; rw [Int.toNat_of_nonneg (by omega : 0 ≤ x)]

theorem scale_bound {t : ℕ} {p : ℤ → Prop}
    (res : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ≤ 8*t → b ≤ 8*t → c ≤ 8*t → tri p a b c → clean a b c) :
    8*count 0 (2*t) (fun x => p (4*x)) ≤ 10*t+53 := by
  let S := (Icc 1 (2*t)).filter fun x : ℕ => p (4*(x:ℤ))
  have he : count 0 (2*t) (fun x => p (4*x)) = S.card := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using count_from_nat (2*t) (fun x => p (4*x))
  have hf : ¬Cipollini.HasTriple S := by
    rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc,h1,h2,h3⟩
    obtain ⟨ha',pa⟩ := mem_filter.mp ha; obtain ⟨hb',pb⟩ := mem_filter.mp hb; obtain ⟨hc',pc⟩ := mem_filter.mp hc
    obtain ⟨a1,a2⟩ := mem_Icc.mp ha'; obtain ⟨b1,b2⟩ := mem_Icc.mp hb'; obtain ⟨c1,c2⟩ := mem_Icc.mp hc'
    have s1 := (mem_filter.mp h1).2; have s2 := (mem_filter.mp h2).2; have s3 := (mem_filter.mp h3).2
    simp only [Nat.cast_add,mul_add] at s1 s2 s3
    have hh := res (4*a) (4*b) (4*c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ⟨pa,pb,pc,by omega,by omega,by omega,s1,s2,s3⟩
    have := hh.1; omega
  have h := Cipollini.finiteBound (2*t) S (filter_subset _ _) hf
  omega

theorem local_triangle {t : ℕ} {p : ℤ → Prop} (rich : 20*t+24 < 4*count 0 (8*t) p) :
    ∃ s a b z : ℤ, 0 ≤ s ∧ s ≤ 4*t ∧ (∀ x : ℤ, 4*t ≤ x → x < 4*t+s → ¬p x) ∧
      0 < a ∧ a < b ∧ b < z ∧ z ≤ 4*t+s ∧ tri p a b z := by
  let L := (Icc 1 (8*t)).filter fun j : ℕ => p j
  have he : count 0 (8*t) p = L.card := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using count_from_nat (8*t) p
  have hL : L⊆Icc 1 (2*(4*t)) := by rw [show 2*(4*t)=8*t by omega]; exact filter_subset _ _
  obtain ⟨q,hq,lo,hi,hgap,a,ha,b,hb,c,hc,ak,bk,ck,ab,ac,bc,h1,h2,h3⟩ :=
    Cipollini.centeredTriple hL (by omega)
  have pos (x : ℕ) (hx : x∈L) : 0 < (x:ℤ) := by have := (mem_Icc.mp (mem_filter.mp hx).1).1; omega
  have s1 := (mem_filter.mp h1).2; have s2 := (mem_filter.mp h2).2; have s3 := (mem_filter.mp h3).2
  simp only [Nat.cast_add] at s1 s2 s3
  obtain ⟨u,v,z,hu,hv,hz,hqz,tr⟩ := sort_tri (p := p) (a := a) (b := b) (c := c) (k := q)
    ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2,(mem_filter.mp hc).2,by omega,by omega,by omega,s1,s2,s3⟩
    ⟨pos _ ha,by omega⟩ ⟨pos _ hb,by omega⟩ ⟨pos _ hc,by omega⟩
  refine ⟨q-4*(t:ℤ),u,v,z,by omega,by omega,?_,hu,hv,hz,by omega,tr⟩
  intro x hx hr hp
  have ht : 0 < t := by omega
  apply hgap x.toNat (by omega) (by omega)
  apply mem_filter.mpr
  exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ x)] using hp⟩

end
end OMA.Four

/-! ## Transfer to the original set and the asymptotic density statement -/
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section

abbrev clique4 (A : Finset ℕ) := ∃ S ⊆ A, S.card=4 ∧ ∀ x ∈ S, ∀ y ∈ S, x≠y → x+y∈A

theorem witness_four {B A : Finset ℕ} (hBA : B⊆A) (hfree : ¬clique4 A) :
    noFour (fun x : ℤ => x.toNat ∈ B) := by
  intro a b c a0 b0 c0 tr y ay by' cy cand
  obtain ⟨pa,pb,pc,ab,ac,bc,sab,sac,sbc⟩ := tr
  obtain ⟨py,sya,syb,syc⟩ := cand
  let i := a.toNat
  let j := b.toNat
  let k := c.toNat
  let u := y.toNat
  have d1 : i≠j := by dsimp [i,j]; omega
  have d2 : i≠k := by dsimp [i,k]; omega
  have d3 : i≠u := by dsimp [i,u]; omega
  have d4 : j≠k := by dsimp [j,k]; omega
  have d5 : j≠u := by dsimp [j,u]; omega
  have d6 : k≠u := by dsimp [k,u]; omega
  have hij : i+j∈A := by convert hBA sab using 1 <;> dsimp only [i,j] <;> omega
  have hik : i+k∈A := by convert hBA sac using 1 <;> dsimp only [i,k] <;> omega
  have hjk : j+k∈A := by convert hBA sbc using 1 <;> dsimp only [j,k] <;> omega
  have hiu : i+u∈A := by convert hBA sya using 1 <;> dsimp only [i,u] <;> omega
  have hju : j+u∈A := by convert hBA syb using 1 <;> dsimp only [j,u] <;> omega
  have hku : k+u∈A := by convert hBA syc using 1 <;> dsimp only [k,u] <;> omega
  apply hfree
  refine ⟨{i,j,k,u},?_,?_,?_⟩
  · intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    exacts [hBA pa,hBA pb,hBA pc,hBA py]
  · simp [d1,d2,d3,d4,d5,d6]
  · intro x hx y hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> first | contradiction | assumption | (rw [add_comm]; assumption)

theorem log_error_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (1000:ℝ)*(err (32*((N+31)/32)) : ℝ)+32 ≤ δ*N := by
  have small := (Real.isLittleO_logb_id_atTop (b := (2:ℝ))).bound (show 0 < δ/100000 by positivity)
  have hl := tendsto_natCast_atTop_atTop.eventually small
  have large : ∀ᶠ N : ℕ in atTop, (100000:ℝ)/δ ≤ N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  rw [eventually_atTop] at hl
  obtain ⟨n0,hn0⟩ := hl
  filter_upwards [eventually_ge_atTop n0,eventually_ge_atTop 32,large] with N hN h32 hlarge
  let M := 32*((N+31)/32)
  have mN : N ≤ M := by dsimp only [M]; omega
  have m2 : M ≤ 2*N := by dsimp only [M]; omega
  have hm := hn0 M (by omega)
  change ‖Real.logb 2 (M:ℝ)‖ ≤ δ/100000*‖(M:ℝ)‖ at hm
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ)≤M)] at hm
  have hlm := Real.natLog_le_logb M 2
  have hh : (Nat.log 2 M : ℝ) ≤ δ/100000*M := hlm.trans ((le_abs_self _).trans hm)
  have h2 : (M:ℝ) ≤ 2*N := by exact_mod_cast m2
  have hl' := (div_le_iff₀ hδ).mp hlarge
  have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
  change 1000*(err M : ℝ)+32 ≤ δ*N
  unfold err; push_cast; nlinarith

theorem asymptotic_four
    (finite : ∀ t : ℕ, ∀ p : ℤ → Prop, independent p → noFour p → count 0 (32*t) p ≤ 21*t+1000*err (32*t)) :
    OMA.R_Erdos865_erdos_865_variants_sos_R1_H2_R1.H1 := by
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  filter_upwards [log_error_small hδ,eventually_ge_atTop (OMA.Star.Nbig δ 4),eventually_ge_atTop 32] with N herr hbig hN
  intro A hA dense
  change clique4 A
  by_contra free
  let D := A.filter (fun a => 2*a ≤ N ∧ 2*a∈A)
  have hD : (D.card:ℝ) < δ*N := by
    by_contra! bad
    exact free (OMA.Star.case2_clique hA hδ (fun j hj => (OMA.Star.le_Nbig δ 4 j hj).trans hbig) bad)
  let B := A \ D
  have hBA : B⊆A := sdiff_subset
  have eq : B.card + D.card=A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  let p := fun x : ℤ => x.toNat ∈ B
  have ind : independent p := by
    intro x hx hb hd
    obtain ⟨ha,hnot⟩ := mem_sdiff.mp hb
    have hd' : 2*x.toNat ∈ A := by
      have := hBA hd; rwa [show (2*x).toNat=2*x.toNat by omega] at this
    apply hnot
    exact mem_filter.mpr ⟨ha,(mem_Icc.mp (hA hd')).2,hd'⟩
  let t := (N+31)/32
  have hbnd : N ≤ 32*t := by dsimp only [t]; omega
  have htop : 32*t ≤ N+31 := by dsimp only [t]; omega
  have hB := count_nat (A := B) (n := 32*t) ((hBA.trans hA).trans (Icc_subset_Icc_right hbnd))
  have hh := finite t p ind (witness_four hBA free)
  have eqn : (32*(t:ℤ))=((32*t:ℕ):ℤ) := by push_cast; rfl
  rw [eqn] at hh; change count 0 (32*t:ℕ) p = B.card at hB
  rw [hB] at hh
  have realB : (B.card:ℝ) ≤ 21*(t:ℝ)+1000*(err (32*t):ℝ) := by exact_mod_cast hh
  have realA : (B.card:ℝ)+(D.card:ℝ)=A.card := by exact_mod_cast eq
  have realN : 32*(t:ℝ) ≤ (N:ℝ)+31 := by exact_mod_cast htop
  have den : (21/32+ε)*(N:ℝ) ≤ A.card := by
    convert dense using 1
    norm_num [show Icc 1 (4-2:ℕ)={1,2} by decide,Finset.sum_insert]
  change 1000*(err (32*t):ℝ)+32 ≤ δ*N at herr
  dsimp only [δ] at hD herr; nlinarith
end
end OMA.Four

/-! ## Combining the upper and lower counts at a multiple of 32 -/
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1300000 in
theorem finite_four (t : ℕ) (p : ℤ → Prop) (ind : independent p) (free : noFour p) :
    count 0 (32*t) p ≤ 21*t+1000*err (32*t) := by
  let n := 32*t
  let T : ℤ := t
  have hn : 32*T=n := by simp [n,T]
  have ht : 0 ≤ T := by dsimp only [T]; positivity
  let Z := count 0 (32*T) p-21*T
  let U := count (16*T) (32*T) (gHole p)
  let O := count (16*T) (32*T) (oddHole p)
  let w := O+count (8*T) (16*T) (blank p)
  let u := count (4*T) (8*T) (oddHole p)
  let L := count 0 (8*T) p
  let S := count 0 (2*T) (fun x => p (4*x))
  let Bo := count (8*T) (16*T) (oddBlank p)
  let W := count 0 (16*T) (fun x => Good x ∧ blank p x)
  have hO : 0 ≤ O := count_nonneg _ _ _
  have hu : 0 ≤ u := count_nonneg _ _ _
  have hU : 0 ≤ U := count_nonneg _ _ _
  have hw : O ≤ w := by dsimp only [w]; have := count_nonneg (8*T) (16*T) (blank p); omega
  have hW : 0 ≤ W := count_nonneg _ _ _
  have hBo : 0 ≤ Bo := count_nonneg _ _ _
  have herr := err_pos n
  by_contra! small
  change 21*T+1000*err n < count 0 (32*T) p at small
  have hZ : 1000*err n < Z := by dsimp only [Z]; clear * - small; omega
  have cap := capacity (t := 16*T) (by clear * - ht; omega) p ind
  rw [show 2*(16*T)=32*T by clear * - ht; omega] at cap
  have gc := good_count (N := n) (l := 0) (r := 32*T) (by clear * - ht hn; omega) (by clear * - ht hn; omega) (by clear * - ht hn; omega)
  have er : 2*((Nat.log 2 n:ℤ)+1) ≤ err n := by dsimp only [err]; clear * - n; omega
  rw [abs_le] at gc
  have hcap : 3*(U+W) ≤ T-3*Z+err n := by dsimp only [U,W,Z]; clear * - cap gc er; omega
  have tight : 96*U+100*err n < 32*T := by clear * - hcap hZ hW herr; omega
  have res (a b c : ℤ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (aq : a ≤ 8*T) (bq : b ≤ 8*T) (cq : c ≤ 8*T)
      (tr : tri p a b c) : clean a b c := residue_rule ht hn ⟨ap.le,aq⟩ ⟨bp.le,bq⟩ ⟨cp.le,cq⟩
        (triangle_block free ⟨ap,bp,cp⟩ (by clear * - aq bq cq ht; omega) tr) tight
  have sb : 8*S ≤ 10*T+53 := scale_bound (t := t) res
  have it := interval_budget ht p ind
  have lo := lower_budget ht p ind
  have hL : L=5*T+Z+w := by dsimp only [L,w,O,Z]; clear * - it; omega
  have hS : T+Z+w+u ≤ S := by change L+u ≤ 4*T+S at lo; clear * - hL lo; omega
  obtain ⟨s,a,b,z,hs,sh,gap,ap,ab,bz,zh,tr⟩ := local_triangle (t := t) (p := p) (by change 20*T+24 < 4*L; clear * - hL hZ hw hO herr; omega)
  change s ≤ 4*T at sh
  change z ≤ 4*T+s at zh
  change ∀ x, 4*T ≤ x → x < 4*T+s → ¬p x at gap
  let D := 4*T+max 0 (s-1)
  let G := count (4*T) D (oddBlank p)
  let K := count (16*T) (16*T+z) (gHole p)
  let V := count (16*T) (32*T) (occupied p)
  have hk : 0 ≤ K := count_nonneg _ _ _
  have hG : 0 ≤ G := count_nonneg _ _ _
  have hg := gap_odd hs gap
  have sub := count_subinterval (le_rfl : 4*T ≤ 4*T) (by dsimp only [D]; clear * - ht hs sh; omega : D ≤ 8*T) (oddHole p)
  change _ ≤ 2*count (4*T) D (oddHole p) at hg
  change _ ≤ u at sub
  have su : s ≤ 2*u+2 := by clear * - hg sub; omega
  have cover : Bo+G ≤ W := by
    let B := fun x => Good x ∧ blank p x
    have c1 : Bo ≤ count (8*T) (16*T) B := count_mono (fun x hx _ h => ⟨goodOdd h.1 (by clear * - ht hx; omega),h.2⟩)
    have c2 : G ≤ count (4*T) D B := count_mono (fun x hx _ h => ⟨goodOdd h.1 (by clear * - ht hx; omega),h.2⟩)
    have c3 := count_subinterval (by clear * - ht hs sh; omega : 0 ≤ 4*T) (by dsimp only [D]; clear * - ht hs sh; omega : D ≤ 8*T) B
    have c4 := count_split (by clear * - ht; omega : 0 ≤ 8*T) (by clear * - ht; omega : 8*T ≤ 16*T) B
    change W=_ at c4; clear * - c1 c2 c3 c4; omega
  have vhi : 24*V ≤ 48*U-12*K+5*z+60*err n :=
    geometry hn ap ab bz (by clear * - ap ab bz zh sh; omega) (res a b z ap (by clear * - ap ab bz zh sh; omega) (by clear * - ap ab bz zh sh; omega) (by clear * - ap ab bz zh sh; omega) (by clear * - ap ab bz zh sh; omega) (by clear * - ap ab bz zh sh; omega) tr)
      (triangle_block free (by clear * - ap ab bz zh sh ht; omega) (by clear * - ap ab bz zh sh ht; omega) tr)
  let P := fun x : ℤ => p (4*x)
  have ss := count_split (by clear * - hs sh ht; omega : 0 ≤ s/4) (by clear * - hs sh ht; omega : s/4 ≤ 2*T) P
  have ss0 := count_length (by clear * - hs; omega : 0 ≤ s/4) P
  change S = _ at ss
  obtain ⟨i,j,hi,ij,ijq,pe,pf,pef,jbig⟩ := reflected_edge (l := s/4) (m := 2*T) (by clear * - ss ss0 hS hZ herr su hw hO hu hs sh ht; omega) (by clear * - ss ss0 hS hZ herr su hw hO hu hs sh ht; omega) P (by clear * - ss ss0 hS hZ herr su hw hO hu hs sh ht; omega)
  let e := 4*i
  let f := 4*j
  have he : s < e := by dsimp only [e]; clear * - hi; omega
  have hef : e < f := by dsimp only [e,f]; clear * - ij; omega
  have hq : f ≤ 8*T := by dsimp only [f]; clear * - hs hi ijq; omega
  have hlarge : 4*T+4*(Z+w+u)-s-8 ≤ f := by dsimp only [f]; clear * - jbig ss ss0 hS; omega
  have em : e%4=0 := by dsimp only [e]; clear * - i; omega
  have fm : f%4=0 := by dsimp only [f]; clear * - j; omega
  have hsum : p (e+f) := by change p (4*i+4*j); rw [← mul_add]; exact pef
  have ctri (x : ℤ) (hx : common p e f x) : tri p e f x := by
    obtain ⟨ho,px,pxe,pxf⟩ := hx
    dsimp only [oddZ] at ho
    exact ⟨pe,pf,px,by clear * - hef em fm ho; omega,by clear * - hef em fm ho; omega,by clear * - hef em fm ho; omega,hsum,by simpa only [add_comm] using pxe,by simpa only [add_comm] using pxf⟩
  have width : 6*U+12*O+err n < f := by clear * - hlarge su hcap hW hS sb hw hO hu hZ herr; omega
  have hh := common_upper hn (by clear * - hs he; omega : 0 < e) hef hq em fm width
    (by intro x hl hr hx; by_contra! no
        have h := (res e f x (by clear * - he hs ht hl hef hq; omega) (by clear * - he hs ht hl hef hq; omega) (by clear * - he hs ht hl hef hq; omega) (by clear * - he hs ht hl hef hq; omega) hq no (ctri x hx)).1; exact h em)
    (by intro x hl hr hx; exact triangle_block free (by clear * - he hs ht hl hr hef hq; omega) (by clear * - he hs ht hl hr hef hq; omega) (ctri x hx))
  have hv := missing_lower ht hs he hef (by clear * - hlarge su hZ herr hw hO hu; omega) hq em fm sh gap hh
  change 12*T+s ≤ 6*V+6*U+4*(u+O)+6*Bo+2*err n+2 at hv
  by_cases low : z ≤ 4*T
  · linarith only [low, hv, vhi, hcap, cover, hw, hS, sb, hs, hZ, hk, hG, hBo, herr]
  · have h4 : 4*s ≤ z := by clear * - hS sb hw hO hu hZ su herr low; omega
    have hgb := gap_budget ht hs sh h4 gap ind
    change s-2 ≤ 2*(G+K) at hgb
    linarith only [hgb,zh, hv, vhi, hcap, cover, hw, hS, sb, hs, hZ, hk, hG, hBo, herr]
end
end OMA.Four

theorem OMA.solution : OMA.R_Erdos865_erdos_865_variants_sos_R1_H2_R1.H1 :=
  OMA.Four.asymptotic_four OMA.Four.finite_four
