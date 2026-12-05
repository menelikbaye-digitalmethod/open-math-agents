import OMAStatements.S_arxiv_1808_05576


/-!
# A sharp bound for domination counts in a graph and its complement

This is Conjecture 1.2 of Lauren Keough and David Shane (arXiv:1808.05576).
They checked the small orders. Sanh proved the bipartite case; a November 19
research note by mxym (mxym/math#137) treated all orders from 160. The OMA
statement is due to pyaf.

Separate dominating subsets by whether they meet both parts of a disjoint
union. For graphs connected in both colors, Seinsche's characterization
supplies an induced path. For each subset of a chosen five- or six-vertex
extension, the eligible vertex with the largest exterior neighborhood gives
a lower bound for the number of failures with that trace. Summing over
disjoint traces and checking the bounded degree offsets proves the result.
The finite inequalities are certified by ordinary kernel computation.
-/
abbrev F5 : Type := Fin 5
abbrev F4 : Type := Fin 4
abbrev F6 : Type := Fin 6
abbrev FS5 : Type := Finset F5
abbrev FS6 : Type := Finset F6



section

open Finset
open OMA.S_arxiv_1808_05576

namespace N0

def q29 {V : Type} [DecidableEq V] (A : Finset V) : Finset (Finset V) :=
  A.powerset.erase ∅

lemma q10 {V : Type} [DecidableEq V] {A S : Finset V} :
    S ∈ q29 A ↔ S ≠ ∅ ∧ S ⊆ A := by
  simp [q29]

lemma q5 {V : Type} [DecidableEq V] (A : Finset V) :
    (q29 A).card = 2 ^ A.card - 1 := by
  classical
  rw [q29, card_erase_of_mem (by simp), card_powerset]

def q21 {V : Type} (G : SimpleGraph V) (A S : Finset V) : Prop :=
  ∀ v ∈ A, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

noncomputable def q234 {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) : Finset (Finset V) := by
  classical
  exact (q29 A).filter (q21 G A)

lemma q67 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {A S : Finset V} :
    S ∈ q234 G A ↔ (S ≠ ∅ ∧ S ⊆ A) ∧ q21 G A S := by
  classical
  simp [q234,q10]

lemma q131 {V : Type} [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    (q234 G A).card ≤ 2 ^ A.card - 1 := by
  classical
  rw [← q5]
  exact Finset.card_le_card (Finset.filter_subset ..)

def q132 {V : Type} (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y

lemma q0 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} (h : q132 G A) : (q234 Gᶜ A).card ≤ 1 := by
  classical
  have hs : q234 Gᶜ A ⊆ {A} := by
    intro S hS
    rcases q67.mp hS with ⟨⟨_, hsub⟩, hdom⟩
    apply Finset.mem_singleton.mpr
    apply Finset.Subset.antisymm hsub
    intro x hx
    rcases hdom x hx with hxS | ⟨y,hy,hxy⟩
    · exact hxS
    · exact False.elim (hxy.2 (h x hx y (hsub hy) hxy.1))
  simpa using Finset.card_le_card hs

lemma q6 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} (h : ¬q132 G A) :
    (q234 G A).card + 2 ≤ 2 ^ A.card - 1 := by
  classical
  unfold q132 at h
  push Not at h
  obtain ⟨x,hx,y,hy,hne,hna⟩ := h
  have h1 : ({x} : Finset V) ∈ q29 A := q10.mpr ⟨by simp, by simpa⟩
  have h2 : ({y} : Finset V) ∈ (q29 A).erase {x} := by
    apply Finset.mem_erase.mpr
    exact ⟨by simpa using hne.symm, q10.mpr ⟨by simp, by simpa⟩⟩
  have hs : q234 G A ⊆ ((q29 A).erase {x}).erase {y} := by
    intro S hS
    obtain ⟨hpos, hdom⟩ := q67.mp hS
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_erase.mpr ⟨?_,q10.mpr hpos⟩⟩
    · rintro rfl
      simpa [q21, hne, hna] using hdom x hx
    · rintro rfl
      simpa [q21, Ne.symm hne, mt SimpleGraph.Adj.symm hna] using hdom y hy
  have hh := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, q5] at hh
  have hh2 := Finset.card_pos.mpr ⟨_,h2⟩
  rw [Finset.card_erase_of_mem h1,q5] at hh2
  omega

noncomputable def merged {V : Type} [DecidableEq V] (X Y : Finset (Finset V)) :
    Finset (Finset V) := (X ×ˢ Y).image (fun p => p.1 ∪ p.2)

lemma q184 {V : Type} [DecidableEq V] (X Y : Finset (Finset V)) :
    (merged X Y).card ≤ X.card * Y.card := by
  classical
  simpa [merged] using (Finset.card_image_le (s := X ×ˢ Y) (f := fun p => p.1 ∪ p.2))

lemma q133 {V : Type} [DecidableEq V] {X Y : Finset (Finset V)}
    {A B : Finset V} (hA : A ∈ X) (hB : B ∈ Y) : A ∪ B ∈ merged X Y := by
  exact Finset.mem_image.mpr ⟨(A,B),Finset.mem_product.mpr ⟨hA,hB⟩,rfl⟩


lemma q68 {n : ℕ} {G : SimpleGraph (Fin n)} {A B S : Finset (Fin n)}
    (ha : A.Nonempty) (hu : A ∪ B = univ) (hc : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y)
    (hs : ∀ x, x ∈ S ∨ ∃ y ∈ S, G.Adj x y) : S ∩ A ∈ q234 G A := by
  classical
  have core : q21 G A (S ∩ A) := by
    intro x hx
    rcases hs x with h | ⟨y,hy,hxy⟩
    · exact Or.inl (mem_inter.mpr ⟨h,hx⟩)
    · apply Or.inr
      refine ⟨y,mem_inter.mpr ⟨hy,?_⟩,hxy⟩
      have hyu : y ∈ A ∪ B := hu ▸ mem_univ y
      exact (mem_union.mp hyu).resolve_right (fun hB => hc x hx y hB hxy)
  apply q67.mpr
  refine ⟨⟨?_,Finset.inter_subset_right⟩,core⟩
  obtain ⟨x,hx⟩ := ha
  rcases core x hx with hm | ⟨_,hm,_⟩
  all_goals exact Finset.nonempty_iff_ne_empty.mp ⟨_,hm⟩

lemma q14 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (ha : A.Nonempty) (hb : B.Nonempty)
    (hu : A ∪ B = univ) (hc : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) :
    numDom G ≤ (q234 G A).card * (q234 G B).card ∧
    numDom Gᶜ ≤ (2^A.card-1)*(2^B.card-1)+(q234 Gᶜ A).card+(q234 Gᶜ B).card := by
  classical
  have cover (S : Finset (Fin n)) : S ∩ A ∪ S ∩ B = S := by
    rw [← inter_union_distrib_left,hu,inter_univ]
  constructor
  · apply le_trans (Finset.card_le_card (t := merged (q234 G A) (q234 G B)) ?_) (q184 ..)
    intro S hS
    have hs := (Finset.mem_filter.mp hS).2
    rw [← cover S]
    apply q133
    · exact q68 ha hu hc hs
    · exact q68 hb (by rwa [union_comm]) (fun _ hB _ hA hxy => hc _ hA _ hB hxy.symm) hs
  · let M := merged (q29 A) (q29 B)
    have hM : M.card ≤ (2^A.card-1)*(2^B.card-1) := by
      simpa only [M,q5] using (q184 (q29 A) (q29 B))
    have pure (S X : Finset (Fin n)) (hn : S ≠ ∅) (hSX : S ⊆ X)
        (hs : ∀ x, x ∈ S ∨ ∃ y ∈ S, Gᶜ.Adj x y) : S ∈ q234 Gᶜ X :=
      q67.mpr ⟨⟨hn,hSX⟩,fun x _ => hs x⟩
    have bound : numDom Gᶜ ≤ ((M ∪ q234 Gᶜ A) ∪ q234 Gᶜ B).card := by
      apply Finset.card_le_card
      intro S hS
      have hs := (Finset.mem_filter.mp hS).2
      have hn : S ≠ ∅ := by
        obtain ⟨x,_⟩ := ha
        rcases hs x with hm | ⟨_,hm,_⟩
        all_goals exact Finset.nonempty_iff_ne_empty.mp ⟨_,hm⟩
      by_cases hA : S ∩ A = ∅
      · apply mem_union_right
        apply pure _ _ hn _ hs
        have he := cover S
        rw [hA,empty_union] at he
        exact he ▸ Finset.inter_subset_right
      by_cases hB : S ∩ B = ∅
      · apply mem_union_left
        apply mem_union_right
        apply pure _ _ hn _ hs
        have he := cover S
        rw [hB,union_empty] at he
        exact he ▸ Finset.inter_subset_right
      apply mem_union_left
      apply mem_union_left
      rw [← cover S]
      apply q133
      · exact q10.mpr ⟨hA,Finset.inter_subset_right⟩
      · exact q10.mpr ⟨hB,Finset.inter_subset_right⟩
    exact bound.trans <| (card_union_le ..).trans <| Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add_right hM _)) _

lemma q134 (u v : ℕ) :
    2^u + 2^v ≤ 1+2^(u+v) := by
  have hu : 1 ≤ 2^u := Nat.one_le_two_pow
  have hv : 1 ≤ 2^v := Nat.one_le_two_pow
  rw [pow_add]
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hv
  rw [hx,hy]
  nlinarith

lemma q11 (a b : ℕ) :
    2 ^ ((a+b)/2) + 2 ^ (a+b-(a+b)/2) ≤ 2^a+2^b := by
  have base (j : ℕ) : 2^(j/2)+2^(j-j/2) ≤ 1+2^j := by
    have h := q134 (j/2) (j-j/2)
    rwa [show j/2+(j-j/2)=j by omega] at h
  induction a generalizing b with
  | zero => simpa only [Nat.zero_add, pow_zero] using base b
  | succ a ih =>
    cases b with
    | zero => simpa only [Nat.add_zero,pow_zero,Nat.add_comm 1] using base (a+1)
    | succ b =>
      have h1 : (a+1+(b+1))/2=(a+b)/2+1 := by omega
      have h2 : a+1+(b+1)-(a+1+(b+1))/2=(a+b-(a+b)/2)+1 := by omega
      rw [h2,h1]
      simp only [pow_succ]
      have hh := ih b
      omega


lemma q19 (a b : ℕ) :
    (2^a-1)*(2^b-1)+(2^a+2^b) = 2^(a+b)+1 := by
  have ha : 2^a-1+1=2^a := Nat.sub_add_cancel Nat.one_le_two_pow
  have hb : 2^b-1+1=2^b := Nat.sub_add_cancel Nat.one_le_two_pow
  calc
    _ = (2^a-1+1)*(2^b-1+1)+1 := by nlinarith only [ha,hb]
    _ = _ := by rw [ha,hb,pow_add]

lemma q30 (a b n : ℕ) (hn : a+b=n) :
    let A := 2^a-1
    let B := 2^b-1
    let C := 2^(n/2)-1
    let D := 2^(n-n/2)-1
    A*B ≤ C*D ∧ 2*(A*B)+A+1 ≤ 2*(C*D)+2+2*B := by
  dsimp only
  have e1 := q19 a b
  have e2 := q19 (n/2) (n-n/2)
  rw [hn] at e1
  rw [show n/2+(n-n/2)=n by omega] at e2
  have h1 := q11 a b
  rw [hn] at h1
  have h2 := q11 a (b+2)
  rw [show a+(b+2)-(a+(b+2))/2=(n-n/2)+1 by omega,
    show (a+(b+2))/2=n/2+1 by omega,show b+2=(b+1)+1 by omega] at h2
  simp only [pow_succ] at h2
  have ha : 1 ≤ 2^a := Nat.one_le_two_pow
  have hb : 1 ≤ 2^b := Nat.one_le_two_pow
  omega

lemma q31 (a b p q : ℕ) (hp : p+2 ≤ a) (hq : q+2 ≤ b) :
    p*q+a+b ≤ a*b+1 := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
  have pq : p*q ≤ i*j := Nat.mul_le_mul (by omega) (by omega)
  rw [hi,hj]
  nlinarith only [pq]

lemma q235 (a b p q : ℕ) (hp : p+2 ≤ a) (hq : q ≤ b) :
    p*q+2*b ≤ a*b := by
  calc
    _ ≤ p*b + 2*b := by gcongr
    _ = (p+2)*b := by ring
    _ ≤ _ := Nat.mul_le_mul_right b hp

lemma q3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) (hu : A ∪ B = univ) (hc : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) :
    numDom G + numDom Gᶜ ≤ 2*(2^(n/2)-1)*(2^(n-n/2)-1)+2 := by
  classical
  have hab : A.card+B.card=n := by
    rw [← Finset.card_union_of_disjoint hd,hu,card_univ,Fintype.card_fin]
  obtain ⟨hr,hb'⟩ := q14 G A B ha hb hu hc
  have pa := q131 G A
  have pb := q131 G B
  have qa := q131 Gᶜ A
  have qb := q131 Gᶜ B
  obtain ⟨hprod,hone⟩ := q30 A.card B.card n hab
  rw [Nat.mul_assoc]
  by_cases ca : q132 G A
  · have qa' := q0 ca
    by_cases cb : q132 G B
    · have qb' := q0 cb
      have pq := Nat.mul_le_mul pa pb
      omega
    · have pb' := q6 cb
      have hh := q235 _ _ _ _ pb' pa
      obtain ⟨_,hs⟩ := q30 B.card A.card n (by omega)
      rw [Nat.mul_comm (q234 G B).card, Nat.mul_comm (2^B.card-1)] at hh
      rw [Nat.mul_comm (2^B.card-1)] at hs
      omega
  · have pa' := q6 ca
    by_cases cb : q132 G B
    · have qb' := q0 cb
      have hh := q235 _ _ _ _ pa' pb
      omega
    · have pb' := q6 cb
      have hh := q31 _ _ _ _ pa' pb'
      omega

lemma q1 {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hg : ¬G.Connected) :
    numDom G + numDom Gᶜ ≤ 2*(2^(n/2)-1)*(2^(n-n/2)-1)+2 := by
  classical
  have non : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hpre : ¬ G.Preconnected := fun h => hg (G.connected_iff.mpr ⟨h,non⟩)
  change ¬ ∀ x y, G.Reachable x y at hpre
  push Not at hpre
  obtain ⟨x,y,hxy⟩ := hpre
  let A := univ.filter (G.Reachable x)
  apply q3 G A Aᶜ ⟨x,by simp [A]⟩ ⟨y,by simpa [A] using hxy⟩ disjoint_compl_right (by simp)
  intro i hi j hj hij
  have hxi : G.Reachable x i := (mem_filter.mp hi).2
  exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,hxi.trans hij.reachable⟩)

end N0

end

section

/-! Seinsche's characterization of finite graphs without an induced four-vertex path.
We take a largest induced subgraph admitting a nontrivial edge-free cut. -/

namespace OMA
open Finset SimpleGraph

def q241 {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∃ p : V → Prop, (∃ a ∈ s, p a) ∧ (∃ b ∈ s, ¬p b) ∧
    ∀ a ∈ s, ∀ b ∈ s, p a → ¬p b → ¬G.Adj a b

lemma q236 {V : Type*} {G : SimpleGraph V}
    (h : G.Connected) (p : V → Prop) {a b : V} (ha : p a) (hb : ¬p b) :
    ∃ z w, p z ∧ ¬p w ∧ G.Adj z w := by
  obtain ⟨walk⟩ := h a b
  obtain ⟨d, _, hz, hw⟩ := walk.exists_boundary_dart {z | p z} ha hb
  exact ⟨d.toProd.1, d.toProd.2, hz, hw, d.adj⟩

lemma q185 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Finset V} {x y : V} (hx : x ∉ s) (hy : y ∈ s) (hxy : ¬G.Adj x y)
    (noCut : ¬q241 G (insert x s))
    (p : V → Prop) (py : p y) (pb : ∃ b ∈ s, ¬p b)
    (sep : ∀ a ∈ s, ∀ b ∈ s, p a → ¬p b → ¬G.Adj a b) :
    ∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b d := by
  classical
  obtain ⟨v, hv, hpv⟩ := pb
  have hb : ∃ d ∈ s, ¬p d ∧ G.Adj x d := by
    by_contra! hn
    apply noCut
    refine ⟨fun z => z = x ∨ p z, ⟨x, mem_insert_self .., Or.inl rfl⟩,
      ⟨v, mem_insert_of_mem hv, ?_⟩, ?_⟩
    · exact fun h => h.elim (fun h => hx (h ▸ hv)) hpv
    intro a ha b hb hpa hpb
    have bne : b ≠ x := fun he => hpb (Or.inl he)
    have bs : b ∈ s := (mem_insert.mp hb).resolve_left bne
    have nb : ¬p b := fun h => hpb (Or.inr h)
    rcases eq_or_ne a x with rfl|hne
    · exact hn b bs nb
    · exact sep a ((mem_insert.mp ha).resolve_left hne) b bs (hpa.resolve_left hne) nb
  obtain ⟨d, ds, nd, hxd⟩ := hb
  have hab : ∃ a ∈ s, ∃ b ∈ s, p a ∧ p b ∧ ¬G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
    by_contra! h
    apply noCut
    refine ⟨fun a => a ∈ s ∧ p a ∧ ¬G.Adj x a,
      ⟨y, mem_insert_of_mem hy, hy, py, hxy⟩,
      ⟨x, mem_insert_self .., fun h => hx h.1⟩, ?_⟩
    rintro a _ b hbin ⟨ha, pa, nxa⟩ nb
    rcases mem_insert.mp hbin with rfl|hb
    · exact fun e => nxa e.symm
    by_cases pb : p b
    · by_cases xb : G.Adj x b
      · exact h a ha b hb pa pb nxa xb
      · exact False.elim (nb ⟨hb,pb,xb⟩)
    · exact sep a ha b hb pa pb
  obtain ⟨a, ha, b, hb, pa, pb, nxa, xb, ab⟩ := hab
  exact ⟨a,b,x,d,fun e => hx (e ▸ ha),fun e => nd (e ▸ pa),fun e => nd (e ▸ pb),
    ab,xb.symm,hxd,fun e => nxa e.symm,sep a ha d ds pa nd,sep b hb d ds pb nd⟩

lemma q186 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (nac : ¬G.Adj a c) (nad : ¬G.Adj a d) (nbd : ¬G.Adj b d) :
    ∃ f : F4 ↪ V, ∀ i j, G.Adj (f i) (f j) ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  let f : F4 → V := ![a,b,c,d]
  have eqs : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, ab.ne, bc.ne, cd.ne]
  refine ⟨⟨f,eqs⟩, ?_⟩
  intro i j
  change G.Adj (f i) (f j) ↔ _
  fin_cases i <;> fin_cases j <;> simp_all [f, G.adj_comm]

/-- Seinsche's induced-path theorem for a connected and co-connected finite graph. -/
lemma ksSeinsche {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hB : Gᶜ.Connected) :
    ∃ f : F4 ↪ Fin n, ∀ i j, G.Adj (f i) (f j) ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  classical
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨u⟩ := hG.nonempty
  obtain ⟨v, hv⟩ := hB.preconnected.exists_adj_of_nontrivial u
  obtain ⟨uv, nuv⟩ := (G.compl_adj u v).mp hv
  let cuts := (univ : Finset (Finset (Fin n))).filter (q241 G)
  have init : q241 G {u,v} := by
    refine ⟨(· = u), ⟨u, by simp, rfl⟩, ⟨v, by simp, uv.symm⟩, ?_⟩
    rintro a _ b hb rfl nb
    simp only [mem_insert, mem_singleton] at hb
    exact (hb.resolve_left nb) ▸ nuv
  obtain ⟨s, hs, maxS⟩ := exists_max_image cuts card
    ⟨{u,v}, mem_filter.mpr ⟨mem_univ _, init⟩⟩
  have sep := (mem_filter.mp hs).2
  obtain ⟨p, ⟨a,ha,pa⟩, ⟨b,hb,npb⟩, sep⟩ := sep
  have outside : ∃ b, b ∉ s := by
    by_contra! hall
    obtain ⟨z,w,pz,nw,zw⟩ := q236 hG p pa npb
    exact sep z (hall z) w (hall w) pz nw zw
  obtain ⟨t,ht⟩ := outside
  obtain ⟨y,x,hy,hx,yx⟩ := q236 hB (· ∈ s) ha ht
  have hxy := ((G.compl_adj x y).mp yx.symm).2
  have noCut : ¬q241 G (insert x s) := by
    intro h
    have hh := maxS (insert x s) (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [card_insert_of_notMem hx] at hh
    omega
  have getPath : ∃ a b c d : Fin n, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b d := by
    by_cases py : p y
    · exact q185 hx hy hxy noCut p py ⟨b,hb,npb⟩ sep
    · apply q185 hx hy hxy noCut (fun z => ¬p z) py ⟨a,ha,not_not_intro pa⟩
      intro z hz w hw nz nw e
      exact sep w hw z hz (not_not.mp nw) nz e.symm
  obtain ⟨u₀,u₁,u₂,u₃,ac,ad,bd,ab,bc,cd,nac,nad,nbd⟩ := getPath
  exact q186 ac ad bd ab bc cd nac nad nbd

end OMA

end

section

namespace N0

open Finset

def q135 {m : ℕ} (r : Fin m → Finset (Fin m)) (a : Fin m → ℕ) : ℕ :=
  ∑ T : Finset (Fin m), univ.sup (fun i : Fin m =>
    if T ⊆ r i then 2^(5 + a i - (r i).card) else 0)

def oR {m : ℕ} (r : Fin m → Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  (univ.erase i) \ r i

end N0

end

section

namespace N0

open Finset OMA.S_arxiv_1808_05576

def q69 {n m : ℕ} (f : Fin m ↪ Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter (fun i => f i ∈ S)

noncomputable def q187 {n m : ℕ} (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n)
    (i : Fin m) : Finset (Fin m) := by
  classical
  exact q69 f (G.neighborFinset (f i))

noncomputable def failures {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter (fun S => ∃ x, S ⊆ G.neighborFinset x)

lemma q32 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    S ∈ failures G ↔ ∃ x, ∀ y ∈ S, G.Adj x y := by
  classical
  simp only [failures,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,fun y hy => (G.mem_neighborFinset x y).mp (hx hy)⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,fun y hy => (G.mem_neighborFinset x y).mpr (hx y hy)⟩

lemma q12 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    numDom G + (failures Gᶜ).card = 2^n := by
  classical
  let P (S : Finset (Fin n)) := ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj v u
  have h : failures Gᶜ = univ.filter (fun S => ¬ P S) := by
    ext S
    simp only [q32,mem_filter,mem_univ,true_and, P,not_forall, not_or, not_exists]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x,fun h => (Gᶜ.loopless.irrefl x) (hx x h), ?_⟩
      intro u hu
      exact (hx u hu.1).2 hu.2
    · rintro ⟨x,hx,ha⟩
      exact ⟨x,fun y hy => ⟨fun e => hx (e ▸ hy),fun had => ha y ⟨hy,had⟩⟩⟩
  rw [h]
  change (univ.filter P).card + _ = _
  rw [card_filter_add_card_filter_not]
  simp

lemma q15 {n m : ℕ} (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n) :
    q187 Gᶜ f = oR (q187 G f) := by
  classical
  funext i
  ext j
  simp [q187,oR,q69,ne_comm]

lemma q33 {n m : ℕ} (f : Fin m ↪ Fin n) (N : Finset (Fin n)) :
    (q69 f N).map f = (univ.map f) ∩ N := by
  ext y
  simp only [q69,mem_map,mem_filter,mem_univ,true_and,mem_inter]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨⟨x,rfl⟩,h⟩
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,h,rfl⟩

lemma q13 {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin m ↪ Fin n)
    (i : Fin m) (T : Finset (Fin m)) (ht : T ⊆ q187 G f i) :
    2^((G.degree (f i)) - (q187 G f i).card) ≤
      ((failures G).filter (fun S => q69 f S = T)).card := by
  classical
  let N := G.neighborFinset (f i)
  let extN := N \ (univ.map f)
  let send (A : Finset (Fin n)) := T.map f ∪ A
  have card_ext : extN.card = G.degree (f i) - (q187 G f i).card := by
    have eqrows : q187 G f i = q69 f N := by
      ext j
      simp [q187,q69,N]
    rw [eqrows,←Finset.card_map f]
    simp [extN,Finset.card_sdiff,q33,inter_comm,N]
  rw [←card_ext,←Finset.card_powerset]
  apply Finset.card_le_card_of_injOn send
  · intro A hA
    have hsub := mem_powerset.mp hA
    have hin : A ⊆ N := fun y hy => (mem_sdiff.mp (hsub hy)).1
    refine mem_filter.mpr ⟨(q32 _ _).mpr ⟨f i,?_⟩,?_⟩
    · intro y hy
      rcases mem_union.mp hy with h | h
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp h
        have hv := ht hj
        simpa [q187,q69] using hv
      · exact (G.mem_neighborFinset _ _).mp (hin h)
    · ext j
      simp only [q69,mem_filter,mem_univ,true_and,send,mem_union] 
      constructor
      · rintro (h|h)
        · obtain ⟨x,hx,he⟩ := mem_map.mp h
          exact f.injective he ▸ hx
        · exact False.elim ((mem_sdiff.mp (hsub h)).2 (mem_map.mpr ⟨j,mem_univ _,rfl⟩))
      · exact fun h => Or.inl (mem_map.mpr ⟨j,h,rfl⟩)
  · intro A hA B hB he
    have remove (C : Finset (Fin n)) (hc : C ∈ extN.powerset) :
        send C \ univ.map f = C := by
      ext y
      simp only [send,mem_sdiff,mem_union]
      constructor
      · rintro ⟨h | h,hy⟩
        · obtain ⟨j,_,rfl⟩ := mem_map.mp h
          exact False.elim (hy (mem_map.mpr ⟨j,mem_univ _,rfl⟩))
        · exact h
      · exact fun h => ⟨Or.inr h,(mem_sdiff.mp ((mem_powerset.mp hc) h)).2⟩
    simpa only [remove A hA,remove B hB] using congrArg (fun C : Finset (Fin n) => C \ univ.map f) he

lemma q7 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : 2^(G.degree i) ≤ (failures G).card := by
  classical
  have h : (G.neighborFinset i).powerset ⊆ failures G := by
    intro S hS
    exact (q32 G S).mpr ⟨i,fun j hj => (G.mem_neighborFinset _ _).mp (mem_powerset.mp hS hj)⟩
  simpa using Finset.card_le_card h

lemma q8 {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin m ↪ Fin n) (a : Fin m → ℕ) {k : ℕ} (hm : m ≤ 6)
    (hd : ∀ i, 7+G.degree (f i) = k+5+a i) :
    2^k * q135 (q187 G f) a ≤ 128*(failures G).card := by
  classical
  have hsum : (failures G).card =
      ∑ T : Finset (Fin m), ((failures G).filter (fun S => q69 f S = T)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [hsum,q135,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  let v (i : Fin m) : ℕ := if T ⊆ q187 G f i then 2^(5+a i-(q187 G f i).card) else 0
  change 2^k * univ.sup v ≤ _
  rcases (univ : Finset (Fin m)).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨i,_,he⟩ := univ.exists_mem_eq_sup h v
  rw [he]
  dsimp [v]
  split_ifs with ht
  · have hii : i ∉ q187 G f i := by simp [q187,q69]
    have hrow : (q187 G f i).card < m := by simpa using Finset.card_lt_univ_of_notMem hii
    have hr : (q187 G f i).card ≤ G.degree (f i) := by
      let N := G.neighborFinset (f i)
      have eqrows : q187 G f i = q69 f N := by
        ext j
        simp [q187,q69,N]
      have eqm := q33 f N
      have cardle := card_le_card (show (q69 f N).map f ⊆ N by rw [eqm]; exact inter_subset_right)
      simpa [eqrows,N] using cardle
    have ex : k+(5+a i-(q187 G f i).card) = 7+(G.degree (f i)-(q187 G f i).card) := by
      have := hd i
      omega
    rw [←Nat.pow_add,ex,Nat.pow_add]
    exact Nat.mul_le_mul_left (2^7) (q13 G f i T ht)
  · simp

end N0

end

section

namespace N0
open Finset

def q34 (m fifth sixth : ℕ) (i : Fin m) : Finset (Fin m) := univ.filter fun j =>
  i.val ≠ j.val ∧ (if max i.val j.val < 4 then i.val + 1 = j.val ∨ j.val + 1 = i.val
    else if max i.val j.val = 4 then fifth.testBit (min i.val j.val) = true
    else sixth.testBit (min i.val j.val) = true)

lemma q237 : ∀ f : F4 → Bool, ∃ a : Fin 16, ∀ i : F4,
    a.val.testBit i.val = f i := by decide +kernel
lemma q238 : ∀ f : F5 → Bool, ∃ a : Fin 32, ∀ i : F5,
    a.val.testBit i.val = f i := by decide +kernel

abbrev e5 (k : ℕ) : F5 → FS5 := q34 5 k 0

lemma q16 {m : ℕ} (r : Fin m → Finset (Fin m))
    (hdiag : ∀ i, i ∉ r i) (hsym : ∀ i j, j ∈ r i ↔ i ∈ r j)
    (hp : ∀ i j : Fin m, i.val < 4 → j.val < 4 →
      (j ∈ r i ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val))
    (hm : m ≤ 6) (fifth sixth : ℕ)
    (h4 : ∀ i j : Fin m, i.val < 4 → j.val = 4 → (fifth.testBit i.val = true ↔ j ∈ r i))
    (h5 : ∀ i j : Fin m, i.val < 5 → j.val = 5 → (sixth.testBit i.val = true ↔ j ∈ r i)) :
    r = q34 m fifth sixth := by
  have upper (i j : Fin m) (h : i.val < j.val) :
      j ∈ r i ↔ j ∈ q34 m fifth sixth i := by
    simp only [q34, mem_filter, mem_univ, true_and, and_iff_right (ne_of_lt h),
      max_eq_right h.le, min_eq_left h.le]
    split_ifs with hlt heq
    · exact hp i j (by omega) hlt
    · exact (h4 i j (by omega) heq).symm
    · exact (h5 i j (by omega) (by have := j.isLt; omega)).symm
  funext i
  ext j
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact upper i j h
  · obtain rfl := Fin.ext h
    simp [q34, hdiag]
  · rw [hsym i j, upper j i h]
    simp [q34, max_comm, min_comm, ne_comm, or_comm, and_comm]

lemma q22 (r : F5 → FS5) (hdiag : ∀ i, i ∉ r i)
    (hsym : ∀ i j, j ∈ r i ↔ i ∈ r j)
    (hp : ∀ i j : F5, i.val < 4 → j.val < 4 →
      (j ∈ r i ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)) :
    ∃ a : Fin 16, r = q34 5 a.val 0 := by
  obtain ⟨a,ha⟩ := q237 (fun i => decide ((4 : F5) ∈ r i.castSucc))
  refine ⟨a,q16 r hdiag hsym hp (by decide) _ _ ?_ ?_⟩
  · intro i j hi hj
    have h := ha ⟨i.val, hi⟩
    have he : (⟨i.val,hi⟩ : F4).castSucc = i := Fin.ext rfl
    have je : j = 4 := Fin.ext hj
    simpa [he, je] using congrArg (· = true) h
  · intro i j _ hj
    have := j.isLt
    omega

lemma q35 (r : F6 → FS6) (hdiag : ∀ i, i ∉ r i)
    (hsym : ∀ i j, j ∈ r i ↔ i ∈ r j)
    (hp : ∀ i j : F6, i.val < 4 → j.val < 4 →
      (j ∈ r i ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)) :
    ∃ a : Fin 16, ∃ b : Fin 32, r = q34 6 a.val b.val := by
  obtain ⟨a,ha⟩ := q237 (fun i => decide ((4 : F6) ∈ r i.castSucc.castSucc))
  obtain ⟨b,hb⟩ := q238 (fun i => decide ((5 : F6) ∈ r i.castSucc))
  refine ⟨a,b,q16 r hdiag hsym hp (by decide) _ _ ?_ ?_⟩
  · intro i j hi hj
    have he : (⟨i.val,hi⟩ : F4).castSucc.castSucc = i := Fin.ext rfl
    have je : j = 4 := Fin.ext hj
    simpa [he, je] using congrArg (· = true) (ha ⟨i.val,hi⟩)
  · intro i j hi hj
    have he : (⟨i.val,hi⟩ : F5).castSucc = i := Fin.ext rfl
    have je : j = 5 := Fin.ext hj
    simpa [he, je] using congrArg (· = true) (hb ⟨i.val,hi⟩)

end N0

end

section

namespace N0
open Finset

def q239 {m : ℕ} (r : Fin m → Finset (Fin m)) : Multiset (Finset (Fin m)) :=
  (univ : Finset (Finset (Fin m))).val.map (fun T => univ.filter (fun i => T ⊆ r i))

lemma q217 {m : ℕ} (r : Fin m → Finset (Fin m)) (a : Fin m → ℕ) :
    q135 r a = ((q239 r).map (fun t => t.sup (fun i => 2^(5 + a i - (r i).card)))).sum := by
  rw [q135, Finset.sum_eq_multiset_sum, q239, Multiset.map_map]
  congr 1
  refine congrArg (fun f => Multiset.map f _) ?_
  funext T
  rw [Finset.sup_ite]
  simp

lemma q136 : q239 (e5 0) =
    (([{0,1,2,3,4},{1},{1},{0,2},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3},{2},{2}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q188 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (2 * w1) + (max w0 w2) + (max w1 w3) + (2 * w2)
lemma q70 (a : F5 → ℕ) : q135 (e5 0) a =
    q188 (2 ^ (5 + a 0 - 1)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 1)) (2 ^ (5 + a 4 - 0)) := by
  rw [q217, q136]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q188, show ((e5 0) 0).card = 1 by decide +kernel, show ((e5 0) 1).card = 2 by decide +kernel, show ((e5 0) 2).card = 2 by decide +kernel, show ((e5 0) 3).card = 1 by decide +kernel, show ((e5 0) 4).card = 0 by decide +kernel]
  ring

lemma q137 : q239 (oR (e5 0)) =
    (([{0,1,2,3,4},{2,3,4},{3,4},{3,4},{0,4},{0,4},{4},{4},{4},{4},{4},{4},{4},{4},{4},{0,1,4},{0,1,2,3},{2,3},{3},{3},{0},{0},∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q189 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 (max w3 w4)) + (2 * (max w3 w4)) + (2 * (max w0 w4)) + (9 * w4) + (max w0 (max w1 w4)) + (max w0 (max w1 (max w2 w3))) + (max w2 w3) + (2 * w3) + (2 * w0) + (max w0 w1)
lemma q71 (a : F5 → ℕ) : q135 (oR (e5 0)) a =
    q189 (2 ^ (5 + a 0 - 3)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 3)) (2 ^ (5 + a 4 - 4)) := by
  rw [q217, q137]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q189, show ((oR (e5 0)) 0).card = 3 by decide +kernel, show ((oR (e5 0)) 1).card = 2 by decide +kernel, show ((oR (e5 0)) 2).card = 2 by decide +kernel, show ((oR (e5 0)) 3).card = 3 by decide +kernel, show ((oR (e5 0)) 4).card = 4 by decide +kernel]
  ring

lemma q72 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q188 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 0)) + q189 (2 ^ (5 + (3 - d0.val) - 3)) (2 ^ (5 + (3 - d1.val) - 2)) (2 ^ (5 + (3 - d2.val) - 2)) (2 ^ (5 + (3 - d3.val) - 3)) (2 ^ (5 + (3 - d4.val) - 4)) := by decide +kernel

lemma q73 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q188 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 0)) + q189 (2 ^ (5 + (4 - d0.val) - 3)) (2 ^ (5 + (4 - d1.val) - 2)) (2 ^ (5 + (4 - d2.val) - 2)) (2 ^ (5 + (4 - d3.val) - 3)) (2 ^ (5 + (4 - d4.val) - 4)) := by decide +kernel

lemma q218 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 0) a +
    q135 (oR (e5 0)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q70, q71]
  interval_cases e
  · exact q72 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q73 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q138 : q239 (e5 1) =
    (([{0,1,2,3,4},{1,4},{0,2},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3},{1},{2},{2},{0},{0}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q190 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w1 w4) + (max w0 w2) + (max w1 w3) + w1 + (2 * w2) + (2 * w0)
lemma q74 (a : F5 → ℕ) : q135 (e5 1) a =
    q190 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 1)) (2 ^ (5 + a 4 - 1)) := by
  rw [q217, q138]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q190, show ((e5 1) 0).card = 2 by decide +kernel, show ((e5 1) 1).card = 2 by decide +kernel, show ((e5 1) 2).card = 2 by decide +kernel, show ((e5 1) 3).card = 1 by decide +kernel, show ((e5 1) 4).card = 1 by decide +kernel]
  ring

lemma q139 : q239 (oR (e5 1)) =
    (([{0,1,2,3,4},{2,3},{2,3},{3,4},{3},{3},{3},{0,4},{0,4},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{4},{4},{4},{0,1,4},{1,2,3},{1}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q191 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (2 * (max w2 w3)) + (max w3 w4) + (3 * w3) + (2 * (max w0 w4)) + (3 * w4) + (max w0 (max w1 w4)) + (max w1 (max w2 w3)) + w1
lemma q75 (a : F5 → ℕ) : q135 (oR (e5 1)) a =
    q191 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 3)) (2 ^ (5 + a 4 - 3)) := by
  rw [q217, q139]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q191, show ((oR (e5 1)) 0).card = 2 by decide +kernel, show ((oR (e5 1)) 1).card = 2 by decide +kernel, show ((oR (e5 1)) 2).card = 2 by decide +kernel, show ((oR (e5 1)) 3).card = 3 by decide +kernel, show ((oR (e5 1)) 4).card = 3 by decide +kernel]
  ring

lemma q76 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q190 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 1)) + q191 (2 ^ (5 + (3 - d0.val) - 2)) (2 ^ (5 + (3 - d1.val) - 2)) (2 ^ (5 + (3 - d2.val) - 2)) (2 ^ (5 + (3 - d3.val) - 3)) (2 ^ (5 + (3 - d4.val) - 3)) := by decide +kernel

lemma q77 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q190 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 1)) + q191 (2 ^ (5 + (4 - d0.val) - 2)) (2 ^ (5 + (4 - d1.val) - 2)) (2 ^ (5 + (4 - d2.val) - 2)) (2 ^ (5 + (4 - d3.val) - 3)) (2 ^ (5 + (4 - d4.val) - 3)) := by decide +kernel

lemma q219 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 1) a +
    q135 (oR (e5 1)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q74, q75]
  interval_cases e
  · exact q76 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q77 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q140 : q239 (e5 2) =
    (([{0,1,2,3,4},{1},{1},{1},{1},{1},{1},{0,2,4},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3},{2},{2}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q192 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (6 * w1) + (max w0 (max w2 w4)) + (max w1 w3) + (2 * w2)
lemma q78 (a : F5 → ℕ) : q135 (e5 2) a =
    q192 (2 ^ (5 + a 0 - 1)) (2 ^ (5 + a 1 - 3)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 1)) (2 ^ (5 + a 4 - 1)) := by
  rw [q217, q140]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q192, show ((e5 2) 0).card = 1 by decide +kernel, show ((e5 2) 1).card = 3 by decide +kernel, show ((e5 2) 2).card = 2 by decide +kernel, show ((e5 2) 3).card = 1 by decide +kernel, show ((e5 2) 4).card = 1 by decide +kernel]
  ring

lemma q141 : q239 (oR (e5 2)) =
    (([{0,1,2,3,4},{2,3,4},{3},{3},{3},{3},{0,4},{0,4},{4},{4},{4},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1,4},{0,2,3},{2,3},{0},{0},{0}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q193 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 (max w3 w4)) + (4 * w3) + (2 * (max w0 w4)) + (3 * w4) + (max w0 (max w1 w4)) + (max w0 (max w2 w3)) + (max w2 w3) + (3 * w0)
lemma q79 (a : F5 → ℕ) : q135 (oR (e5 2)) a =
    q193 (2 ^ (5 + a 0 - 3)) (2 ^ (5 + a 1 - 1)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 3)) (2 ^ (5 + a 4 - 3)) := by
  rw [q217, q141]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q193, show ((oR (e5 2)) 0).card = 3 by decide +kernel, show ((oR (e5 2)) 1).card = 1 by decide +kernel, show ((oR (e5 2)) 2).card = 2 by decide +kernel, show ((oR (e5 2)) 3).card = 3 by decide +kernel, show ((oR (e5 2)) 4).card = 3 by decide +kernel]
  ring

lemma q80 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q192 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 1)) + q193 (2 ^ (5 + (3 - d0.val) - 3)) (2 ^ (5 + (3 - d1.val) - 1)) (2 ^ (5 + (3 - d2.val) - 2)) (2 ^ (5 + (3 - d3.val) - 3)) (2 ^ (5 + (3 - d4.val) - 3)) := by decide +kernel

lemma q81 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q192 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 1)) + q193 (2 ^ (5 + (4 - d0.val) - 3)) (2 ^ (5 + (4 - d1.val) - 1)) (2 ^ (5 + (4 - d2.val) - 2)) (2 ^ (5 + (4 - d3.val) - 3)) (2 ^ (5 + (4 - d4.val) - 3)) := by decide +kernel

lemma q220 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 2) a +
    q135 (oR (e5 2)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q78, q79]
  interval_cases e
  · exact q80 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q81 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q142 : q239 (e5 3) =
    (([{0,1,2,3,4},{1,4},{0,2,4},{4},{1,3},{1},{1},{1},{1},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{2},{2},{0,1},{0}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q194 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w1 w4) + (max w0 (max w2 w4)) + w4 + (max w1 w3) + (4 * w1) + (2 * w2) + (max w0 w1) + w0
lemma q82 (a : F5 → ℕ) : q135 (e5 3) a =
    q194 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 3)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 1)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q142]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q194, show ((e5 3) 0).card = 2 by decide +kernel, show ((e5 3) 1).card = 3 by decide +kernel, show ((e5 3) 2).card = 2 by decide +kernel, show ((e5 3) 3).card = 1 by decide +kernel, show ((e5 3) 4).card = 2 by decide +kernel]
  ring

lemma q143 : q239 (oR (e5 3)) =
    (([{0,1,2,3,4},{2,3},{2,3},{2,3},{3},{3},{3},{3},{0,4},{0,4},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1,4}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q195 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (3 * (max w2 w3)) + (4 * w3) + (2 * (max w0 w4)) + (max w0 (max w1 w4))
lemma q83 (a : F5 → ℕ) : q135 (oR (e5 3)) a =
    q195 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 1)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 3)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q143]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q195, show ((oR (e5 3)) 0).card = 2 by decide +kernel, show ((oR (e5 3)) 1).card = 1 by decide +kernel, show ((oR (e5 3)) 2).card = 2 by decide +kernel, show ((oR (e5 3)) 3).card = 3 by decide +kernel, show ((oR (e5 3)) 4).card = 2 by decide +kernel]
  ring

lemma q84 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q194 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 2)) + q195 (2 ^ (5 + (3 - d0.val) - 2)) (2 ^ (5 + (3 - d1.val) - 1)) (2 ^ (5 + (3 - d2.val) - 2)) (2 ^ (5 + (3 - d3.val) - 3)) (2 ^ (5 + (3 - d4.val) - 2)) := by decide +kernel

lemma q85 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q194 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 2)) + q195 (2 ^ (5 + (4 - d0.val) - 2)) (2 ^ (5 + (4 - d1.val) - 1)) (2 ^ (5 + (4 - d2.val) - 2)) (2 ^ (5 + (4 - d3.val) - 3)) (2 ^ (5 + (4 - d4.val) - 2)) := by decide +kernel

lemma q221 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 3) a +
    q135 (oR (e5 3)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q82, q83]
  interval_cases e
  · exact q84 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q85 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q144 : q239 (e5 4) =
    (([{0,1,2,3,4},{1},{1},{0,2},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3,4},{2},{2},{2},{2},{2},{2}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q196 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (2 * w1) + (max w0 w2) + (max w1 (max w3 w4)) + (6 * w2)
lemma q86 (a : F5 → ℕ) : q135 (e5 4) a =
    q196 (2 ^ (5 + a 0 - 1)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 3)) (2 ^ (5 + a 3 - 1)) (2 ^ (5 + a 4 - 1)) := by
  rw [q217, q144]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q196, show ((e5 4) 0).card = 1 by decide +kernel, show ((e5 4) 1).card = 2 by decide +kernel, show ((e5 4) 2).card = 3 by decide +kernel, show ((e5 4) 3).card = 1 by decide +kernel, show ((e5 4) 4).card = 1 by decide +kernel]
  ring

lemma q145 : q239 (oR (e5 4)) =
    (([{0,1,2,3,4},{2,3,4},{3,4},{3,4},{0},{0},{0},{0},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1,4},{4},{4},{4},{0,1,3},{3},{3},{3},{0,1}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q197 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 (max w3 w4)) + (2 * (max w3 w4)) + (4 * w0) + (max w0 (max w1 w4)) + (3 * w4) + (max w0 (max w1 w3)) + (3 * w3) + (max w0 w1)
lemma q87 (a : F5 → ℕ) : q135 (oR (e5 4)) a =
    q197 (2 ^ (5 + a 0 - 3)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 1)) (2 ^ (5 + a 3 - 3)) (2 ^ (5 + a 4 - 3)) := by
  rw [q217, q145]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q197, show ((oR (e5 4)) 0).card = 3 by decide +kernel, show ((oR (e5 4)) 1).card = 2 by decide +kernel, show ((oR (e5 4)) 2).card = 1 by decide +kernel, show ((oR (e5 4)) 3).card = 3 by decide +kernel, show ((oR (e5 4)) 4).card = 3 by decide +kernel]
  ring

lemma q88 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q196 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 1)) + q197 (2 ^ (5 + (3 - d0.val) - 3)) (2 ^ (5 + (3 - d1.val) - 2)) (2 ^ (5 + (3 - d2.val) - 1)) (2 ^ (5 + (3 - d3.val) - 3)) (2 ^ (5 + (3 - d4.val) - 3)) := by decide +kernel

lemma q89 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q196 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 1)) + q197 (2 ^ (5 + (4 - d0.val) - 3)) (2 ^ (5 + (4 - d1.val) - 2)) (2 ^ (5 + (4 - d2.val) - 1)) (2 ^ (5 + (4 - d3.val) - 3)) (2 ^ (5 + (4 - d4.val) - 3)) := by decide +kernel

lemma q222 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 4) a +
    q135 (oR (e5 4)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q86, q87]
  interval_cases e
  · exact q88 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q89 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q146 : q239 (e5 5) =
    (([{0,1,2,3,4},{1,4},{1,4},{0,2},{0,2},{0,2},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3,4},{2},{2},{2},{2}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q198 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (2 * (max w1 w4)) + (3 * (max w0 w2)) + (max w1 (max w3 w4)) + (4 * w2)
lemma q90 (a : F5 → ℕ) : q135 (e5 5) a =
    q198 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 3)) (2 ^ (5 + a 3 - 1)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q146]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q198, show ((e5 5) 0).card = 2 by decide +kernel, show ((e5 5) 1).card = 2 by decide +kernel, show ((e5 5) 2).card = 3 by decide +kernel, show ((e5 5) 3).card = 1 by decide +kernel, show ((e5 5) 4).card = 2 by decide +kernel]
  ring

lemma q147 : q239 (oR (e5 5)) =
    (([{0,1,2,3,4},{2,3},{3,4},{3},{3},{3},{3},{0},{0},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1,4},{4},{1,3},{1}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q199 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 w3) + (max w3 w4) + (4 * w3) + (2 * w0) + (max w0 (max w1 w4)) + w4 + (max w1 w3) + w1
lemma q91 (a : F5 → ℕ) : q135 (oR (e5 5)) a =
    q199 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 1)) (2 ^ (5 + a 3 - 3)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q147]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q199, show ((oR (e5 5)) 0).card = 2 by decide +kernel, show ((oR (e5 5)) 1).card = 2 by decide +kernel, show ((oR (e5 5)) 2).card = 1 by decide +kernel, show ((oR (e5 5)) 3).card = 3 by decide +kernel, show ((oR (e5 5)) 4).card = 2 by decide +kernel]
  ring

lemma q92 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q198 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 2)) + q199 (2 ^ (5 + (3 - d0.val) - 2)) (2 ^ (5 + (3 - d1.val) - 2)) (2 ^ (5 + (3 - d2.val) - 1)) (2 ^ (5 + (3 - d3.val) - 3)) (2 ^ (5 + (3 - d4.val) - 2)) := by decide +kernel

lemma q93 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q198 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 2)) + q199 (2 ^ (5 + (4 - d0.val) - 2)) (2 ^ (5 + (4 - d1.val) - 2)) (2 ^ (5 + (4 - d2.val) - 1)) (2 ^ (5 + (4 - d3.val) - 3)) (2 ^ (5 + (4 - d4.val) - 2)) := by decide +kernel

lemma q223 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 5) a +
    q135 (oR (e5 5)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q90, q91]
  interval_cases e
  · exact q92 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q93 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q148 : q239 (e5 6) =
    (([{0,1,2,3,4},{1},{1},{1},{1},{1},{0,2,4},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3,4},{4},{2},{2},{2},{2},{2},{1,2}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q200 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (5 * w1) + (max w0 (max w2 w4)) + (max w1 (max w3 w4)) + w4 + (5 * w2) + (max w1 w2)
lemma q94 (a : F5 → ℕ) : q135 (e5 6) a =
    q200 (2 ^ (5 + a 0 - 1)) (2 ^ (5 + a 1 - 3)) (2 ^ (5 + a 2 - 3)) (2 ^ (5 + a 3 - 1)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q148]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q200, show ((e5 6) 0).card = 1 by decide +kernel, show ((e5 6) 1).card = 3 by decide +kernel, show ((e5 6) 2).card = 3 by decide +kernel, show ((e5 6) 3).card = 1 by decide +kernel, show ((e5 6) 4).card = 2 by decide +kernel]
  ring

lemma q149 : q239 (oR (e5 6)) =
    (([{0,1,2,3,4},{2,3,4},{3},{3},{3},{3},{3},{0},{0},{0},{0},{0},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1,4},{4},{0,3}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q201 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 (max w3 w4)) + (5 * w3) + (5 * w0) + (max w0 (max w1 w4)) + w4 + (max w0 w3)
lemma q95 (a : F5 → ℕ) : q135 (oR (e5 6)) a =
    q201 (2 ^ (5 + a 0 - 3)) (2 ^ (5 + a 1 - 1)) (2 ^ (5 + a 2 - 1)) (2 ^ (5 + a 3 - 3)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q149]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q201, show ((oR (e5 6)) 0).card = 3 by decide +kernel, show ((oR (e5 6)) 1).card = 1 by decide +kernel, show ((oR (e5 6)) 2).card = 1 by decide +kernel, show ((oR (e5 6)) 3).card = 3 by decide +kernel, show ((oR (e5 6)) 4).card = 2 by decide +kernel]
  ring

lemma q96 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q200 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 2)) + q201 (2 ^ (5 + (3 - d0.val) - 3)) (2 ^ (5 + (3 - d1.val) - 1)) (2 ^ (5 + (3 - d2.val) - 1)) (2 ^ (5 + (3 - d3.val) - 3)) (2 ^ (5 + (3 - d4.val) - 2)) := by decide +kernel

lemma q97 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q200 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 2)) + q201 (2 ^ (5 + (4 - d0.val) - 3)) (2 ^ (5 + (4 - d1.val) - 1)) (2 ^ (5 + (4 - d2.val) - 1)) (2 ^ (5 + (4 - d3.val) - 3)) (2 ^ (5 + (4 - d4.val) - 2)) := by decide +kernel

lemma q224 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 6) a +
    q135 (oR (e5 6)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q94, q95]
  interval_cases e
  · exact q96 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q97 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q150 : q239 (e5 7) =
    (([{0,1,2,3,4},{1,4},{1,4},{0,2,4},{4},{4},{4},{1,3,4},{2},{2},{2},{2},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1,2},{1},{1},{1},{0,2}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q202 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (2 * (max w1 w4)) + (max w0 (max w2 w4)) + (3 * w4) + (max w1 (max w3 w4)) + (4 * w2) + (max w0 (max w1 w2)) + (3 * w1) + (max w0 w2)
lemma q98 (a : F5 → ℕ) : q135 (e5 7) a =
    q202 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 3)) (2 ^ (5 + a 2 - 3)) (2 ^ (5 + a 3 - 1)) (2 ^ (5 + a 4 - 3)) := by
  rw [q217, q150]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q202, show ((e5 7) 0).card = 2 by decide +kernel, show ((e5 7) 1).card = 3 by decide +kernel, show ((e5 7) 2).card = 3 by decide +kernel, show ((e5 7) 3).card = 1 by decide +kernel, show ((e5 7) 4).card = 3 by decide +kernel]
  ring

lemma q151 : q239 (oR (e5 7)) =
    (([{0,1,2,3,4},{2,3},{3},{3},{3},{3},{3},{3},{0},{0},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1,4}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q203 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 w3) + (6 * w3) + (2 * w0) + (max w0 (max w1 w4))
lemma q99 (a : F5 → ℕ) : q135 (oR (e5 7)) a =
    q203 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 1)) (2 ^ (5 + a 2 - 1)) (2 ^ (5 + a 3 - 3)) (2 ^ (5 + a 4 - 1)) := by
  rw [q217, q151]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q203, show ((oR (e5 7)) 0).card = 2 by decide +kernel, show ((oR (e5 7)) 1).card = 1 by decide +kernel, show ((oR (e5 7)) 2).card = 1 by decide +kernel, show ((oR (e5 7)) 3).card = 3 by decide +kernel, show ((oR (e5 7)) 4).card = 1 by decide +kernel]
  ring

lemma q100 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q202 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 3)) + q203 (2 ^ (5 + (3 - d0.val) - 2)) (2 ^ (5 + (3 - d1.val) - 1)) (2 ^ (5 + (3 - d2.val) - 1)) (2 ^ (5 + (3 - d3.val) - 3)) (2 ^ (5 + (3 - d4.val) - 1)) := by decide +kernel

lemma q101 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q202 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 1)) (2 ^ (5 + d4.val - 3)) + q203 (2 ^ (5 + (4 - d0.val) - 2)) (2 ^ (5 + (4 - d1.val) - 1)) (2 ^ (5 + (4 - d2.val) - 1)) (2 ^ (5 + (4 - d3.val) - 3)) (2 ^ (5 + (4 - d4.val) - 1)) := by decide +kernel

lemma q225 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 7) a +
    q135 (oR (e5 7)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q98, q99]
  interval_cases e
  · exact q100 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q101 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q152 : q239 (e5 8) =
    (([{0,1,2,3,4},{1},{1},{0,2},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3},{2,4},{2},{3},{3}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q204 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (2 * w1) + (max w0 w2) + (max w1 w3) + (max w2 w4) + w2 + (2 * w3)
lemma q102 (a : F5 → ℕ) : q135 (e5 8) a =
    q204 (2 ^ (5 + a 0 - 1)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 1)) := by
  rw [q217, q152]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q204, show ((e5 8) 0).card = 1 by decide +kernel, show ((e5 8) 1).card = 2 by decide +kernel, show ((e5 8) 2).card = 2 by decide +kernel, show ((e5 8) 3).card = 2 by decide +kernel, show ((e5 8) 4).card = 1 by decide +kernel]
  ring

lemma q153 : q239 (oR (e5 8)) =
    (([{0,1,2,3,4},{2,3,4},{3,4},{3,4},{0,4},{4},{4},{4},{0,1},{0,1},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0},{0},{0},{0,1,2},{2}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q205 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 (max w3 w4)) + (2 * (max w3 w4)) + (max w0 w4) + (3 * w4) + (2 * (max w0 w1)) + (3 * w0) + (max w0 (max w1 w2)) + w2
lemma q103 (a : F5 → ℕ) : q135 (oR (e5 8)) a =
    q205 (2 ^ (5 + a 0 - 3)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 3)) := by
  rw [q217, q153]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q205, show ((oR (e5 8)) 0).card = 3 by decide +kernel, show ((oR (e5 8)) 1).card = 2 by decide +kernel, show ((oR (e5 8)) 2).card = 2 by decide +kernel, show ((oR (e5 8)) 3).card = 2 by decide +kernel, show ((oR (e5 8)) 4).card = 3 by decide +kernel]
  ring

lemma q104 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q204 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 1)) + q205 (2 ^ (5 + (3 - d0.val) - 3)) (2 ^ (5 + (3 - d1.val) - 2)) (2 ^ (5 + (3 - d2.val) - 2)) (2 ^ (5 + (3 - d3.val) - 2)) (2 ^ (5 + (3 - d4.val) - 3)) := by decide +kernel

lemma q105 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q204 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 1)) + q205 (2 ^ (5 + (4 - d0.val) - 3)) (2 ^ (5 + (4 - d1.val) - 2)) (2 ^ (5 + (4 - d2.val) - 2)) (2 ^ (5 + (4 - d3.val) - 2)) (2 ^ (5 + (4 - d4.val) - 3)) := by decide +kernel

lemma q226 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 8) a +
    q135 (oR (e5 8)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q102, q103]
  interval_cases e
  · exact q104 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q105 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q154 : q239 (e5 9) =
    (([{0,1,2,3,4},{1,4},{0,2},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3},{1},{2,4},{4},{2},{0,3},{0},{3}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q206 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w1 w4) + (max w0 w2) + (max w1 w3) + w1 + (max w2 w4) + w4 + w2 + (max w0 w3) + w0 + w3
lemma q106 (a : F5 → ℕ) : q135 (e5 9) a =
    q206 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q154]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q206, show ((e5 9) 0).card = 2 by decide +kernel, show ((e5 9) 1).card = 2 by decide +kernel, show ((e5 9) 2).card = 2 by decide +kernel, show ((e5 9) 3).card = 2 by decide +kernel, show ((e5 9) 4).card = 2 by decide +kernel]
  ring

lemma q155 : q239 (oR (e5 9)) =
    (([{0,1,2,3,4},{2,3},{3,4},{3},{0,4},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{4},{0,1},{0},{1,2},{2},{1}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q207 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 w3) + (max w3 w4) + w3 + (max w0 w4) + w4 + (max w0 w1) + w0 + (max w1 w2) + w2 + w1
lemma q107 (a : F5 → ℕ) : q135 (oR (e5 9)) a =
    q207 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q155]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q207, show ((oR (e5 9)) 0).card = 2 by decide +kernel, show ((oR (e5 9)) 1).card = 2 by decide +kernel, show ((oR (e5 9)) 2).card = 2 by decide +kernel, show ((oR (e5 9)) 3).card = 2 by decide +kernel, show ((oR (e5 9)) 4).card = 2 by decide +kernel]
  ring

lemma q108 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q206 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 2)) + q207 (2 ^ (5 + (3 - d0.val) - 2)) (2 ^ (5 + (3 - d1.val) - 2)) (2 ^ (5 + (3 - d2.val) - 2)) (2 ^ (5 + (3 - d3.val) - 2)) (2 ^ (5 + (3 - d4.val) - 2)) := by decide +kernel

lemma q109 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q206 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 2)) + q207 (2 ^ (5 + (4 - d0.val) - 2)) (2 ^ (5 + (4 - d1.val) - 2)) (2 ^ (5 + (4 - d2.val) - 2)) (2 ^ (5 + (4 - d3.val) - 2)) (2 ^ (5 + (4 - d4.val) - 2)) := by decide +kernel

lemma q227 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 9) a +
    q135 (oR (e5 9)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q106, q107]
  interval_cases e
  · exact q108 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q109 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q110 : q239 (e5 10) =
    (([{0,1,2,3,4},{1},{1},{1},{1},{0,2,4},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3},{1,3},{1,3},{2,4},{2,4}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q156 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (4 * w1) + (max w0 (max w2 w4)) + (3 * (max w1 w3)) + (2 * (max w2 w4))
lemma q36 (a : F5 → ℕ) : q135 (e5 10) a =
    q156 (2 ^ (5 + a 0 - 1)) (2 ^ (5 + a 1 - 3)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q110]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q156, show ((e5 10) 0).card = 1 by decide +kernel, show ((e5 10) 1).card = 3 by decide +kernel, show ((e5 10) 2).card = 2 by decide +kernel, show ((e5 10) 3).card = 2 by decide +kernel, show ((e5 10) 4).card = 2 by decide +kernel]
  ring

lemma q111 : q239 (oR (e5 10)) =
    (([{0,1,2,3,4},{2,3,4},{3},{3},{0,4},{4},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1},{0},{0},{0},{0},{0,2},{2}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q157 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 (max w3 w4)) + (2 * w3) + (max w0 w4) + w4 + (max w0 w1) + (4 * w0) + (max w0 w2) + w2
lemma q37 (a : F5 → ℕ) : q135 (oR (e5 10)) a =
    q157 (2 ^ (5 + a 0 - 3)) (2 ^ (5 + a 1 - 1)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q111]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q157, show ((oR (e5 10)) 0).card = 3 by decide +kernel, show ((oR (e5 10)) 1).card = 1 by decide +kernel, show ((oR (e5 10)) 2).card = 2 by decide +kernel, show ((oR (e5 10)) 3).card = 2 by decide +kernel, show ((oR (e5 10)) 4).card = 2 by decide +kernel]
  ring

lemma q38 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q156 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 2)) + q157 (2 ^ (5 + (3 - d0.val) - 3)) (2 ^ (5 + (3 - d1.val) - 1)) (2 ^ (5 + (3 - d2.val) - 2)) (2 ^ (5 + (3 - d3.val) - 2)) (2 ^ (5 + (3 - d4.val) - 2)) := by decide +kernel

lemma q39 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q156 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 2)) + q157 (2 ^ (5 + (4 - d0.val) - 3)) (2 ^ (5 + (4 - d1.val) - 1)) (2 ^ (5 + (4 - d2.val) - 2)) (2 ^ (5 + (4 - d3.val) - 2)) (2 ^ (5 + (4 - d4.val) - 2)) := by decide +kernel

lemma q208 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 10) a +
    q135 (oR (e5 10)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q36, q37]
  interval_cases e
  · exact q38 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q39 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q112 : q239 (e5 11) =
    (([{0,1,2,3,4},{1,4},{0,2,4},{4},{4},{4},{1,3},{1,3},{1},{1},{1},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{2,4},{2,4},{0,1,3},{0}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q158 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w1 w4) + (max w0 (max w2 w4)) + (3 * w4) + (2 * (max w1 w3)) + (3 * w1) + (2 * (max w2 w4)) + (max w0 (max w1 w3)) + w0
lemma q40 (a : F5 → ℕ) : q135 (e5 11) a =
    q158 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 3)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 3)) := by
  rw [q217, q112]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q158, show ((e5 11) 0).card = 2 by decide +kernel, show ((e5 11) 1).card = 3 by decide +kernel, show ((e5 11) 2).card = 2 by decide +kernel, show ((e5 11) 3).card = 2 by decide +kernel, show ((e5 11) 4).card = 3 by decide +kernel]
  ring

lemma q113 : q239 (oR (e5 11)) =
    (([{0,1,2,3,4},{2,3},{3},{3},{0,4},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1},{0},{2},{2}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q159 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 w3) + (2 * w3) + (max w0 w4) + (max w0 w1) + w0 + (2 * w2)
lemma q41 (a : F5 → ℕ) : q135 (oR (e5 11)) a =
    q159 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 1)) (2 ^ (5 + a 2 - 2)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 1)) := by
  rw [q217, q113]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q159, show ((oR (e5 11)) 0).card = 2 by decide +kernel, show ((oR (e5 11)) 1).card = 1 by decide +kernel, show ((oR (e5 11)) 2).card = 2 by decide +kernel, show ((oR (e5 11)) 3).card = 2 by decide +kernel, show ((oR (e5 11)) 4).card = 1 by decide +kernel]
  ring

lemma q42 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q158 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 3)) + q159 (2 ^ (5 + (3 - d0.val) - 2)) (2 ^ (5 + (3 - d1.val) - 1)) (2 ^ (5 + (3 - d2.val) - 2)) (2 ^ (5 + (3 - d3.val) - 2)) (2 ^ (5 + (3 - d4.val) - 1)) := by decide +kernel

lemma q43 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q158 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 2)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 3)) + q159 (2 ^ (5 + (4 - d0.val) - 2)) (2 ^ (5 + (4 - d1.val) - 1)) (2 ^ (5 + (4 - d2.val) - 2)) (2 ^ (5 + (4 - d3.val) - 2)) (2 ^ (5 + (4 - d4.val) - 1)) := by decide +kernel

lemma q209 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 11) a +
    q135 (oR (e5 11)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q40, q41]
  interval_cases e
  · exact q42 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q43 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q114 : q239 (e5 12) =
    (([{0,1,2,3,4},{1},{1},{0,2},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3,4},{2,4},{2},{2},{2},{2},{4},{2,3},{3}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q160 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (2 * w1) + (max w0 w2) + (max w1 (max w3 w4)) + (max w2 w4) + (4 * w2) + w4 + (max w2 w3) + w3
lemma q44 (a : F5 → ℕ) : q135 (e5 12) a =
    q160 (2 ^ (5 + a 0 - 1)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 3)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q114]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q160, show ((e5 12) 0).card = 1 by decide +kernel, show ((e5 12) 1).card = 2 by decide +kernel, show ((e5 12) 2).card = 3 by decide +kernel, show ((e5 12) 3).card = 2 by decide +kernel, show ((e5 12) 4).card = 2 by decide +kernel]
  ring

lemma q115 : q239 (oR (e5 12)) =
    (([{0,1,2,3,4},{2,3,4},{3,4},{3,4},{0},{0},{0},{0},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1},{0,1},{0,1}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q161 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 (max w3 w4)) + (2 * (max w3 w4)) + (4 * w0) + (3 * (max w0 w1))
lemma q45 (a : F5 → ℕ) : q135 (oR (e5 12)) a =
    q161 (2 ^ (5 + a 0 - 3)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 1)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 2)) := by
  rw [q217, q115]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q161, show ((oR (e5 12)) 0).card = 3 by decide +kernel, show ((oR (e5 12)) 1).card = 2 by decide +kernel, show ((oR (e5 12)) 2).card = 1 by decide +kernel, show ((oR (e5 12)) 3).card = 2 by decide +kernel, show ((oR (e5 12)) 4).card = 2 by decide +kernel]
  ring

lemma q46 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q160 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 2)) + q161 (2 ^ (5 + (3 - d0.val) - 3)) (2 ^ (5 + (3 - d1.val) - 2)) (2 ^ (5 + (3 - d2.val) - 1)) (2 ^ (5 + (3 - d3.val) - 2)) (2 ^ (5 + (3 - d4.val) - 2)) := by decide +kernel

lemma q47 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q160 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 2)) + q161 (2 ^ (5 + (4 - d0.val) - 3)) (2 ^ (5 + (4 - d1.val) - 2)) (2 ^ (5 + (4 - d2.val) - 1)) (2 ^ (5 + (4 - d3.val) - 2)) (2 ^ (5 + (4 - d4.val) - 2)) := by decide +kernel

lemma q210 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 12) a +
    q135 (oR (e5 12)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q44, q45]
  interval_cases e
  · exact q46 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q47 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q116 : q239 (e5 13) =
    (([{0,1,2,3,4},{1,4},{1,4},{0,2},{0,2},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3,4},{2,4},{4},{4},{4},{2},{2},{2},{0,2,3},{3}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q162 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (2 * (max w1 w4)) + (2 * (max w0 w2)) + (max w1 (max w3 w4)) + (max w2 w4) + (3 * w4) + (3 * w2) + (max w0 (max w2 w3)) + w3
lemma q48 (a : F5 → ℕ) : q135 (e5 13) a =
    q162 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 3)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 3)) := by
  rw [q217, q116]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q162, show ((e5 13) 0).card = 2 by decide +kernel, show ((e5 13) 1).card = 2 by decide +kernel, show ((e5 13) 2).card = 3 by decide +kernel, show ((e5 13) 3).card = 2 by decide +kernel, show ((e5 13) 4).card = 3 by decide +kernel]
  ring

lemma q117 : q239 (oR (e5 13)) =
    (([{0,1,2,3,4},{2,3},{3,4},{3},{0},{0},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1},{1},{1}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q163 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 w3) + (max w3 w4) + w3 + (2 * w0) + (max w0 w1) + (2 * w1)
lemma q49 (a : F5 → ℕ) : q135 (oR (e5 13)) a =
    q163 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 2)) (2 ^ (5 + a 2 - 1)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 1)) := by
  rw [q217, q117]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q163, show ((oR (e5 13)) 0).card = 2 by decide +kernel, show ((oR (e5 13)) 1).card = 2 by decide +kernel, show ((oR (e5 13)) 2).card = 1 by decide +kernel, show ((oR (e5 13)) 3).card = 2 by decide +kernel, show ((oR (e5 13)) 4).card = 1 by decide +kernel]
  ring

lemma q50 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q162 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 3)) + q163 (2 ^ (5 + (3 - d0.val) - 2)) (2 ^ (5 + (3 - d1.val) - 2)) (2 ^ (5 + (3 - d2.val) - 1)) (2 ^ (5 + (3 - d3.val) - 2)) (2 ^ (5 + (3 - d4.val) - 1)) := by decide +kernel

lemma q51 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q162 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 2)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 3)) + q163 (2 ^ (5 + (4 - d0.val) - 2)) (2 ^ (5 + (4 - d1.val) - 2)) (2 ^ (5 + (4 - d2.val) - 1)) (2 ^ (5 + (4 - d3.val) - 2)) (2 ^ (5 + (4 - d4.val) - 1)) := by decide +kernel

lemma q211 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 13) a +
    q135 (oR (e5 13)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q48, q49]
  interval_cases e
  · exact q50 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q51 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q118 : q239 (e5 14) =
    (([{0,1,2,3,4},{1},{1},{1},{1},{0,2,4},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3,4},{4},{4},{4},{2,4},{2,4},{1,2,3},{2},{2},{2},{1,3}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q164 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (4 * w1) + (max w0 (max w2 w4)) + (max w1 (max w3 w4)) + (3 * w4) + (2 * (max w2 w4)) + (max w1 (max w2 w3)) + (3 * w2) + (max w1 w3)
lemma q52 (a : F5 → ℕ) : q135 (e5 14) a =
    q164 (2 ^ (5 + a 0 - 1)) (2 ^ (5 + a 1 - 3)) (2 ^ (5 + a 2 - 3)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 3)) := by
  rw [q217, q118]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q164, show ((e5 14) 0).card = 1 by decide +kernel, show ((e5 14) 1).card = 3 by decide +kernel, show ((e5 14) 2).card = 3 by decide +kernel, show ((e5 14) 3).card = 2 by decide +kernel, show ((e5 14) 4).card = 3 by decide +kernel]
  ring

lemma q119 : q239 (oR (e5 14)) =
    (([{0,1,2,3,4},{2,3,4},{3},{3},{0},{0},{0},{0},{0},{0},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q165 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 (max w3 w4)) + (2 * w3) + (6 * w0) + (max w0 w1)
lemma q53 (a : F5 → ℕ) : q135 (oR (e5 14)) a =
    q165 (2 ^ (5 + a 0 - 3)) (2 ^ (5 + a 1 - 1)) (2 ^ (5 + a 2 - 1)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 1)) := by
  rw [q217, q119]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q165, show ((oR (e5 14)) 0).card = 3 by decide +kernel, show ((oR (e5 14)) 1).card = 1 by decide +kernel, show ((oR (e5 14)) 2).card = 1 by decide +kernel, show ((oR (e5 14)) 3).card = 2 by decide +kernel, show ((oR (e5 14)) 4).card = 1 by decide +kernel]
  ring

lemma q54 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q164 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 3)) + q165 (2 ^ (5 + (3 - d0.val) - 3)) (2 ^ (5 + (3 - d1.val) - 1)) (2 ^ (5 + (3 - d2.val) - 1)) (2 ^ (5 + (3 - d3.val) - 2)) (2 ^ (5 + (3 - d4.val) - 1)) := by decide +kernel

lemma q55 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q164 (2 ^ (5 + d0.val - 1)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 3)) + q165 (2 ^ (5 + (4 - d0.val) - 3)) (2 ^ (5 + (4 - d1.val) - 1)) (2 ^ (5 + (4 - d2.val) - 1)) (2 ^ (5 + (4 - d3.val) - 2)) (2 ^ (5 + (4 - d4.val) - 1)) := by decide +kernel

lemma q212 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 14) a +
    q135 (oR (e5 14)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q52, q53]
  interval_cases e
  · exact q54 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q55 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q120 : q239 (e5 15) =
    (([{0,1,2,3,4},{1,4},{1,4},{0,2,4},{4},{4},{4},{4},{4},{4},{4},{4},{4},{1,3,4},{2,4},{2,4},{0,1,2,3},{1},{1},{0,2},∅,∅,∅,∅,∅,∅,∅,∅,∅,{1,3},{2},{2}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q166 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (2 * (max w1 w4)) + (max w0 (max w2 w4)) + (9 * w4) + (max w1 (max w3 w4)) + (2 * (max w2 w4)) + (max w0 (max w1 (max w2 w3))) + (2 * w1) + (max w0 w2) + (max w1 w3) + (2 * w2)
lemma q56 (a : F5 → ℕ) : q135 (e5 15) a =
    q166 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 3)) (2 ^ (5 + a 2 - 3)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 4)) := by
  rw [q217, q120]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q166, show ((e5 15) 0).card = 2 by decide +kernel, show ((e5 15) 1).card = 3 by decide +kernel, show ((e5 15) 2).card = 3 by decide +kernel, show ((e5 15) 3).card = 2 by decide +kernel, show ((e5 15) 4).card = 4 by decide +kernel]
  ring

lemma q121 : q239 (oR (e5 15)) =
    (([{0,1,2,3,4},{2,3},{3},{3},{0},{0},∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,{0,1}] : List (FS5)) : Multiset (FS5)) := by decide +kernel

def q167 (w0 w1 w2 w3 w4 : ℕ) : ℕ :=
  (max w0 (max w1 (max w2 (max w3 w4)))) + (max w2 w3) + (2 * w3) + (2 * w0) + (max w0 w1)
lemma q57 (a : F5 → ℕ) : q135 (oR (e5 15)) a =
    q167 (2 ^ (5 + a 0 - 2)) (2 ^ (5 + a 1 - 1)) (2 ^ (5 + a 2 - 1)) (2 ^ (5 + a 3 - 2)) (2 ^ (5 + a 4 - 0)) := by
  rw [q217, q121]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.sup_insert, Finset.sup_singleton, Finset.sup_empty, Nat.bot_eq_zero]
  simp only [q167, show ((oR (e5 15)) 0).card = 2 by decide +kernel, show ((oR (e5 15)) 1).card = 1 by decide +kernel, show ((oR (e5 15)) 2).card = 1 by decide +kernel, show ((oR (e5 15)) 3).card = 2 by decide +kernel, show ((oR (e5 15)) 4).card = 0 by decide +kernel]
  ring

lemma q58 : ∀ d0 d1 d2 d3 d4 : F4,
  512 ≤ q166 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 4)) + q167 (2 ^ (5 + (3 - d0.val) - 2)) (2 ^ (5 + (3 - d1.val) - 1)) (2 ^ (5 + (3 - d2.val) - 1)) (2 ^ (5 + (3 - d3.val) - 2)) (2 ^ (5 + (3 - d4.val) - 0)) := by decide +kernel

lemma q59 : ∀ d0 d1 d2 d3 d4 : F5,
  (d0.val = 2 ∧ d1.val = 2 ∧ d2.val = 2 ∧ d3.val = 2 ∧ d4.val = 2) ∨ 768 ≤ q166 (2 ^ (5 + d0.val - 2)) (2 ^ (5 + d1.val - 3)) (2 ^ (5 + d2.val - 3)) (2 ^ (5 + d3.val - 2)) (2 ^ (5 + d4.val - 4)) + q167 (2 ^ (5 + (4 - d0.val) - 2)) (2 ^ (5 + (4 - d1.val) - 1)) (2 ^ (5 + (4 - d2.val) - 1)) (2 ^ (5 + (4 - d3.val) - 2)) (2 ^ (5 + (4 - d4.val) - 0)) := by decide +kernel

lemma q213 (a : F5 → ℕ) (e : ℕ) (he : e ≤ 1)
    (hd : ∀ i, a i ≤ 3 + e) (hn : e = 0 ∨ ∃ i, a i ≠ 2) :
    128 * (4 + 2 * e) ≤ q135 (e5 15) a +
    q135 (oR (e5 15)) (fun i => 3+e-a i) := by
  have D0 := hd 0
  have D1 := hd 1
  have D2 := hd 2
  have D3 := hd 3
  have D4 := hd 4
  rw [q56, q57]
  interval_cases e
  · exact q58 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩
  · have hm : ¬(a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2) := by
      obtain ⟨i,hi⟩ := hn.resolve_left (by decide)
      intro h
      fin_cases i <;> simp_all
    exact (q59 ⟨a 0,by omega⟩ ⟨a 1,by omega⟩ ⟨a 2,by omega⟩ ⟨a 3,by omega⟩ ⟨a 4,by omega⟩).resolve_left hm

lemma q214 (r : F5 → FS5) (a : F5 → ℕ) (e : ℕ)
    (he : e ≤ 1) (hd : ∀ i, a i ≤ 3+e) (hn : e = 0 ∨ ∃ i, a i ≠ 2)
    (hdiag : ∀ i, i ∉ r i) (hsym : ∀ i j, j ∈ r i ↔ i ∈ r j)
    (hp : ∀ i j : F5, i.val < 4 → j.val < 4 →
      (j ∈ r i ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)) :
    128 * (4 + 2 * e) ≤ q135 r a + q135 (oR r) (fun i => 3+e-a i) := by
  obtain ⟨s,rfl⟩ := q22 r hdiag hsym hp
  fin_cases s
  · exact q218 a e he hd hn
  · exact q219 a e he hd hn
  · exact q220 a e he hd hn
  · exact q221 a e he hd hn
  · exact q222 a e he hd hn
  · exact q223 a e he hd hn
  · exact q224 a e he hd hn
  · exact q225 a e he hd hn
  · exact q226 a e he hd hn
  · exact q227 a e he hd hn
  · exact q208 a e he hd hn
  · exact q209 a e he hd hn
  · exact q210 a e he hd hn
  · exact q211 a e he hd hn
  · exact q212 a e he hd hn
  · exact q213 a e he hd hn
end N0

end

section

namespace N0
open Finset

def q228 (t : Fin 64) : FS6 :=
  univ.filter fun i => t.val.testBit i.val = true

lemma q60 : ∀ s t, q228 s = q228 t → s = t := by decide +kernel
lemma q23 : ∀ s : FS6, ∃ t, q228 t = s := by decide +kernel

lemma q17 : ∀ s t, q228 s ⊆ q228 t ↔ s.val &&& t.val = s.val := by
  decide +kernel

def weight6 (t : Fin 64) : ℕ := (105570068798314395538251903218480757014590774532022492153390641249815059870575305637624477384559100637675102450772684398750976904354333826321509867602048 >>> (8*t.val)) &&& 255
lemma q61 : ∀ t, 2^(5 + 2 - (q228 t).card) = weight6 t := by decide +kernel

def q240 (a b i : ℕ) : ℕ :=
  if i = 5 then b else (if b.testBit i then 32 else 0) +
  (if i = 4 then a else (if a.testBit i then 16 else 0) +
    (if i = 0 then 2 else if i = 1 then 5 else if i = 2 then 10 else 4))

def packed6 (a : Fin 16) (b : Fin 32) (blue : Bool) (i : F6) : Fin 64 :=
  let red := q240 a.val b.val i.val
  let v := if blue then (63 ^^^ (1 <<< i.val)) ^^^ red else red
  ⟨v % 64, Nat.mod_lt _ (by decide)⟩

lemma q122 : ∀ (a : Fin 16) (b : Fin 32) (i : F6),
    q34 6 a.val b.val i = q228 (packed6 a b false i) := by decide +kernel

lemma q62 : ∀ (a : Fin 16) (b : Fin 32) (i : F6),
    oR (q34 6 a.val b.val) i = q228 (packed6 a b true i) := by decide +kernel

def q63 (p : F6 → Fin 64) : ℕ :=
  ∑ t : Fin 64, univ.sup fun i : F6 => if t.val &&& (p i).val = t.val then weight6 (p i) else 0

lemma q9 (r : F6 → FS6) (p : F6 → Fin 64)
    (rp : ∀ i, r i = q228 (p i)) : q135 r (fun _ => 2) = q63 p := by
  let E := Equiv.ofBijective q228 ⟨fun _ _ => q60 _ _,q23⟩
  unfold q135 q63
  rw [← E.sum_comp]
  refine sum_congr rfl fun t _ => Finset.sup_congr rfl fun i _ => ?_
  change (if q228 t ⊆ r i then 2^(5+2-(r i).card) else 0) = _
  simp only [rp i, q17, q61]

def q20 (a : Fin 16) : Prop := ∀ b : Fin 32,
    768 ≤ q63 (packed6 a b false) + q63 (packed6 a b true)
lemma q168 : q20 0 := by unfold q20; decide +kernel
lemma q169 : q20 1 := by unfold q20; decide +kernel
lemma q170 : q20 2 := by unfold q20; decide +kernel
lemma q171 : q20 3 := by unfold q20; decide +kernel
lemma q172 : q20 4 := by unfold q20; decide +kernel
lemma q173 : q20 5 := by unfold q20; decide +kernel
lemma q174 : q20 6 := by unfold q20; decide +kernel
lemma q175 : q20 7 := by unfold q20; decide +kernel
lemma q176 : q20 8 := by unfold q20; decide +kernel
lemma q177 : q20 9 := by unfold q20; decide +kernel
lemma q123 : q20 10 := by unfold q20; decide +kernel
lemma q124 : q20 11 := by unfold q20; decide +kernel
lemma q125 : q20 12 := by unfold q20; decide +kernel
lemma q126 : q20 13 := by unfold q20; decide +kernel
lemma q127 : q20 14 := by unfold q20; decide +kernel
lemma q128 : q20 15 := by unfold q20; decide +kernel
lemma q18 (a : Fin 16) : q20 a := by
  fin_cases a
  · exact q168
  · exact q169
  · exact q170
  · exact q171
  · exact q172
  · exact q173
  · exact q174
  · exact q175
  · exact q176
  · exact q177
  · exact q123
  · exact q124
  · exact q125
  · exact q126
  · exact q127
  · exact q128

lemma q229 (r : F6 → FS6) (hdiag : ∀ i, i ∉ r i)
    (hsym : ∀ i j, j ∈ r i ↔ i ∈ r j)
    (hp : ∀ i j : F6, i.val < 4 → j.val < 4 →
      (j ∈ r i ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)) :
    768 ≤ q135 r (fun _ => 2) + q135 (oR r) (fun _ => 2) := by
  obtain ⟨a,b,rfl⟩ := q35 r hdiag hsym hp
  rw [q9 _ _ (q122 a b),q9 _ _ (q62 a b)]
  exact q18 a b

end N0

end

section

open OMA.S_arxiv_1808_05576
namespace N0
def q230 : ℕ → ℕ → Fin 10
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 0, 4 => 3
  | 1, 2 => 4
  | 1, 3 => 5
  | 1, 4 => 6
  | 2, 3 => 7
  | 2, 4 => 8
  | 3, 4 => 9
  | _, _ => 0

def q24 : Fin 10 → ℕ × ℕ :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

lemma q64 {i j : ℕ} (hj : j < 5) (hij : i < j) :
    q24 (q230 i j) = (i,j) := by
  have hi : i < 5 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | decide

def q178 (n : ℕ) (bits : Fin 10 → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ bits (q230 (min i.val j.val) (max i.val j.val))
  symm := ⟨fun i j h => by
    exact ⟨h.1.symm, by simpa only [min_comm j.val i.val,max_comm j.val i.val] using h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

private instance (n : ℕ) (bits : Fin 10 → Bool) : DecidableRel (q178 n bits).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ bits (q230 (min i.val j.val) (max i.val j.val))))

def q129 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (pair : ℕ × ℕ) : Bool :=
  if h : pair.1 < n ∧ pair.2 < n then decide (G.Adj ⟨_,h.1⟩ ⟨_,h.2⟩) else false

lemma q4 {n : ℕ} (hn : n ≤ 5) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    q178 n (fun k => q129 G (q24 k)) = G := by
  ext i j
  change (i ≠ j ∧ q129 G (q24 (q230 _ _)) = true) ↔ _
  rcases lt_trichotomy i j with h | h | h
  · have hii : i.val < j.val := h
    rw [min_eq_left hii.le, max_eq_right hii.le, q64 (lt_of_lt_of_le j.isLt hn) hii]
    simp [q129,i.isLt,j.isLt,ne_of_lt h]
  · subst j
    simp
  · have hji : j.val < i.val := h
    rw [min_eq_right hji.le, max_eq_left hji.le, q64 (lt_of_lt_of_le i.isLt hn) hji]
    simp [q129,i.isLt,j.isLt,ne_of_gt h,G.adj_comm j i]

def q179 (n : ℕ) (bits : Fin 10 → Bool) : Prop :=
    numDom (q178 n bits) + numDom (q178 n bits)ᶜ ≤
      2*(2^(n/2)-1)*(2^(n-n/2)-1)+2

private instance (n : ℕ) (bits : Fin 10 → Bool) : Decidable (q179 n bits) :=
  inferInstanceAs (Decidable (_ ≤ _ : Prop))


lemma q65 {n : ℕ} (H G : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel G.Adj] (e : Fin n ≃ Fin n)
    (he : ∀ i j, H.Adj i j ↔ G.Adj (e i) (e j)) : numDom H=numDom G := by
  classical
  apply Finset.card_bijective e.finsetCongr e.finsetCongr.bijective
  intro S
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h x
    obtain ⟨i,rfl⟩ := e.surjective x
    rcases h i with hi | ⟨j,hj,hadj⟩
    · exact Or.inl (by simpa)
    · exact Or.inr ⟨e j,by simpa using hj,(he i j).mp hadj⟩
  · intro h i
    rcases h (e i) with hi | ⟨y,hy,hadj⟩
    · exact Or.inl (by simpa using hi)
    · obtain ⟨j,rfl⟩ := e.surjective y
      exact Or.inr ⟨j,by simpa using hy,(he i j).mpr hadj⟩

lemma q66 : ∀ (a b c d : Bool) (n : F6),
    q179 n ![true,false,false,a,true,false,b,true,c,d] := by decide +kernel

lemma q25 {n : ℕ} (lo : 4 ≤ n) (hn : n ≤ 5)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hp : ∀ i j : Fin n, i.val<4 → j.val<4 →
      (H.Adj i j ↔ i.val+1=j.val ∨ j.val+1=i.val)) :
    numDom H + numDom Hᶜ ≤ 2*(2^(n/2)-1)*(2^(n-n/2)-1)+2 := by
  let bits := fun k => q129 H (q24 k)
  have bitP (i j : ℕ) (h1 : i < 4) (h2 : j < 4) :
      q129 H (i,j) = decide (i+1=j ∨ j+1=i) := by
    have hi : i < n := by omega
    have hj : j < n := by omega
    simp only [q129,hi,hj, and_self, dite_true]
    simp only [hp ⟨i,hi⟩ ⟨j,hj⟩ h1 h2]
  have he : ![true,false,false,bits 3,true,false,bits 6,true,bits 8,bits 9] = bits := by
    funext k
    fin_cases k <;> first | rfl | (change _ = q129 H (_,_); rw [bitP _ _ (by decide) (by decide)]; rfl)
  have hh := q66 (bits 3) (bits 6) (bits 8) (bits 9) (⟨n,by omega⟩ : F6)
  rw [he] at hh
  change numDom (q178 n bits) + numDom (q178 n bits)ᶜ ≤ _ at hh
  convert hh using 1 <;> simp [bits,q4 hn H]

lemma q26 {n : ℕ} (lo : 4 ≤ n) (hn : n ≤ 5)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n ↪ Fin n)
    (hp : ∀ i j : Fin n, i.val<4 → j.val<4 →
      (G.Adj (f i) (f j) ↔ i.val+1=j.val ∨ j.val+1=i.val)) :
    numDom G + numDom Gᶜ ≤ 2*(2^(n/2)-1)*(2^(n-n/2)-1)+2 := by
  classical
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
  let H := G.comap f
  have he : ∀ i j, H.Adj i j ↔ G.Adj (e i) (e j) := fun _ _ => Iff.rfl
  have hb : ∀ i j, Hᶜ.Adj i j ↔ Gᶜ.Adj (e i) (e j) := by
    intro i j
    simp only [SimpleGraph.compl_adj, e.injective.ne_iff, he]
  rw [←q65 H G e he, ←q65 Hᶜ Gᶜ e hb]
  exact q25 lo hn H hp

lemma q130 {n : ℕ} (hn : n ≤ 5) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    numDom G + numDom Gᶜ ≤ 2*(2^(n/2)-1)*(2^(n-n/2)-1)+2 := by
  classical
  by_cases h2 : 2 ≤ n
  · by_cases hg : G.Connected
    · by_cases hb : Gᶜ.Connected
      · obtain ⟨f,hf⟩ := OMA.ksSeinsche h2 G hg hb
        have hlo := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_fin] at hlo
        interval_cases n
        · exact q26 (by decide) (by decide) G f (fun i j _ _ => hf i j)
        · obtain ⟨v,hv⟩ : ∃ v : F5, v ∉ Set.range f := by
            by_contra! hh
            have hs : Function.Surjective f := hh
            have hc := Fintype.card_le_of_surjective f hs
            simp at hc
          apply q26 (by decide) (by decide) G (Fin.Embedding.snoc f hv)
          intro i j hi hj
          let a : F4 := ⟨i.val,hi⟩
          let b : F4 := ⟨j.val,hj⟩
          have ha : i=a.castSucc := Fin.ext rfl
          have hb' : j=b.castSucc := Fin.ext rfl
          rw [ha,hb',Fin.Embedding.snoc_castSucc,Fin.Embedding.snoc_castSucc]
          exact hf a b
      · simpa only [compl_compl,Nat.add_comm (numDom Gᶜ) (numDom G)] using
          q1 (by omega) Gᶜ hb
    · exact q1 (by omega) G hg
  · have hn' : n ≤ 1 := by omega
    haveI : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn'
    let b : Fin 10 → Bool := ![true,false,false,false,true,false,false,true,false,false]
    have he : q178 n b = G := Subsingleton.elim _ _
    have hw := q66 false false false false (⟨n,by omega⟩ : F6)
    change numDom (q178 n b) + numDom (q178 n b)ᶜ ≤ _ at hw
    convert hw using 1 <;> simp [he]
end N0

end

section

namespace N0

open Finset OMA.S_arxiv_1808_05576

def q180 {n m : ℕ} (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n) : Prop :=
  ∀ i j : Fin m, i.val < 4 → j.val < 4 →
    (G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)

lemma q181 {n m : ℕ} {G : SimpleGraph (Fin n)} {f : Fin m ↪ Fin n}
    (hm : 4 ≤ m) (hp : q180 G f) {x : Fin n} (hx : x ∉ Set.range f) :
    q180 G (Fin.Embedding.snoc f hx) := by
  intro i j hi hj
  let a : Fin m := ⟨i.val,by omega⟩
  let b : Fin m := ⟨j.val,by omega⟩
  have ha : i = a.castSucc := Fin.ext rfl
  have hb : j = b.castSucc := Fin.ext rfl
  rw [ha,hb,Fin.Embedding.snoc_castSucc,Fin.Embedding.snoc_castSucc]
  exact hp a b hi hj

lemma q27 {m n : ℕ} (f : Fin m ↪ Fin n) (h : m < n) :
    ∃ x : Fin n, x ∉ Set.range f := by
  by_contra! hall
  have hs : Function.Surjective f := hall
  have := Fintype.card_le_of_surjective f hs
  simp at this
  omega

lemma q182 {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : F4 ↪ Fin n} (hp : q180 G f) (hn : 5 ≤ n) (P : Fin n → Prop) :
    ∃ g : F5 ↪ Fin n, q180 G g ∧ ((∃ x, P x) → ∃ i, P (g i)) := by
  classical
  obtain ⟨outside,hout⟩ := q27 f (by omega)
  by_cases already : ∃ i, P (f i)
  · obtain ⟨i,hi⟩ := already
    exact ⟨Fin.Embedding.snoc f hout,q181 (by decide) hp hout,fun _ =>
      ⟨i.castSucc, by simpa only [Fin.Embedding.snoc_castSucc] using hi⟩⟩
  by_cases any : ∃ x, P x
  · obtain ⟨x,hx⟩ := any
    have outside : x ∉ Set.range f := by
      rintro ⟨i,rfl⟩
      exact already ⟨i,hx⟩
    exact ⟨Fin.Embedding.snoc f outside,q181 (by decide) hp outside,fun _ =>
      ⟨Fin.last 4, by simpa only [Fin.Embedding.snoc_last] using hx⟩⟩
  exact ⟨Fin.Embedding.snoc f hout,q181 (by decide) hp hout,fun h => (any h).elim⟩

lemma q183 {n k e x y p q : ℕ}
    (hn : n = k+k+e) (he : e ≤ 1)
    (hx : x+p = 2^n) (hy : y+q = 2^n) (h : (4+2*e)*2^k ≤ p+q) :
    x+y ≤ 2*(2^(n/2)-1)*(2^(n-n/2)-1)+2 := by
  have hk : 0 < 2^k := by positivity
  have hA : 2^k-1+1 = 2^k := by omega
  have hB : 2^k*2-1+1 = 2^k*2 := by omega
  have hdiv : n/2 = k := by omega
  rw [hdiv]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl|rfl
  · rw [show n-k=k by omega]
    rw [show n=k+k by omega, pow_add] at hx hy
    norm_num at h
    nlinarith only [hx,hy,h,hA,congrArg (fun t : ℕ => t*t) hA]
  · rw [show n-k=k+1 by omega,pow_succ]
    rw [hn,pow_succ,pow_add] at hx hy
    norm_num at h
    nlinarith only [hx,hy,h,hA,hB,congrArg₂ Nat.mul hA hB]

lemma q2 {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : G.degree i + Gᶜ.degree i + 1 = n := by
  classical
  have hi := G.degree_lt_card_verts i
  simp only [Fintype.card_fin] at hi
  rw [SimpleGraph.degree_compl,Fintype.card_fin]
  omega

lemma q231 {n k e} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (he : e ≤ 1)
    (i : Fin n) (hi : k + 2 + e ≤ G.degree i) : (4+2*e)*2^k ≤ (failures G).card := by
  apply le_trans _ (q7 G i)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl|rfl <;>
    simp [pow_add] <;> omega

lemma q232 {n m} {G : SimpleGraph (Fin n)} {f : Fin m ↪ Fin n}
    (hp : q180 G f) :
    (∀ i, i ∉ q187 G f i) ∧
    (∀ i j, j ∈ q187 G f i ↔ i ∈ q187 G f j) ∧
    (∀ i j : Fin m, i.val < 4 → j.val < 4 →
       (j ∈ q187 G f i ↔ i.val+1 = j.val ∨ j.val+1 = i.val)) := by
  classical
  simp only [q187,q69,mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
  exact ⟨by simp,fun _ _ => G.adj_comm _ _,hp⟩

lemma q215 {n m k e} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin m ↪ Fin n) (a b : Fin m → ℕ) (hm : m ≤ 6)
    (ha : ∀ i, 7+G.degree (f i) = k+5+a i)
    (hb : ∀ i, 7+Gᶜ.degree (f i) = k+5+b i)
    (hs : 128*(4+2*e) ≤ q135 (q187 G f) a + q135 (oR (q187 G f)) b) :
    (4+2*e)*2^k ≤ (failures G).card+(failures Gᶜ).card := by
  have hr := q8 G f a hm ha
  have hc := q8 Gᶜ f b hm hb
  rw [q15] at hc
  have hw := Nat.mul_le_mul_left (2^k) hs
  rw [Nat.mul_add] at hw
  nlinarith only [hr,hc,hw]

def q216 : Prop :=
  ∀ (r : F5 → FS5) (a : F5 → ℕ) (e : ℕ), e ≤ 1 →
  (∀ i, a i ≤ 3+e) → (e=0 ∨ ∃ i, a i ≠ 2) →
  (∀ i, i ∉ r i) → (∀ i j, j ∈ r i ↔ i ∈ r j) →
  (∀ i j : F5, i.val < 4 → j.val < 4 → (j ∈ r i ↔ i.val+1=j.val ∨ j.val+1=i.val)) →
  128*(4+2*e) ≤ q135 r a + q135 (oR r) (fun i => 3+e-a i)

def q233 : Prop :=
  ∀ (r : F6 → FS6), (∀ i, i ∉ r i) → (∀ i j, j ∈ r i ↔ i ∈ r j) →
  (∀ i j : F6, i.val < 4 → j.val < 4 → (j ∈ r i ↔ i.val+1=j.val ∨ j.val+1=i.val)) →
  768 ≤ q135 r (fun _ => 2) + q135 (oR r) (fun _ => 2)

lemma q28 (five : q216) (six : q233)
    {n k e : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 6 ≤ n) (hke : n = k+k+e) (he : e ≤ 1)
    (hr : G.Connected) (hb : Gᶜ.Connected) :
    (4+2*e)*2^k ≤ (failures G).card+(failures Gᶜ).card := by
  classical
  by_cases bigR : ∃ i, k+2+e ≤ G.degree i
  · obtain ⟨i,hi⟩ := bigR
    have := q231 G he i hi
    omega
  by_cases bigB : ∃ i, k+2+e ≤ Gᶜ.degree i
  · obtain ⟨i,hi⟩ := bigB
    have := q231 Gᶜ he i hi
    omega
  push Not at bigR bigB
  obtain ⟨p,hp⟩ := OMA.ksSeinsche (by omega) G hr hb
  have hpp : q180 G p := fun i j _ _ => hp i j
  obtain ⟨f,hf,hw⟩ := q182 hpp (by omega) (fun x => G.degree x ≠ k)
  by_cases hcase : e=0 ∨ ∃ x, G.degree x ≠ k
  · let a (i : F5) := G.degree (f i)+2-k
    have all (i : F5) := q2 G (f i)
    have bound (i : F5) : a i ≤ 3+e := by
      dsimp [a]
      have := bigR (f i)
      omega
    have notMiddle : e=0 ∨ ∃ i, a i ≠ 2 := by
      rcases hcase with he0|h
      · exact Or.inl he0
      obtain ⟨i,hi⟩ := hw h
      refine Or.inr ⟨i,?_⟩
      dsimp [a]
      have := all i
      have := bigB (f i)
      omega
    obtain ⟨hd,hs,hp'⟩ := q232 hf
    apply q215 G f a (fun i => 3+e-a i) (by decide) _ _
      (five _ a e he bound notMiddle hd hs hp')
    · intro i
      dsimp [a]
      have := all i
      have := bigB (f i)
      omega
    · intro i
      dsimp [a]
      have := all i
      have := bigB (f i)
      have := bigR (f i)
      omega
  · push Not at hcase
    have heq : e=1 := by omega
    obtain ⟨x,hx⟩ := q27 f (by omega)
    let g : F6 ↪ Fin n := Fin.Embedding.snoc f hx
    have hg : q180 G g := q181 (by decide) hf hx
    obtain ⟨hd,hs,hp'⟩ := q232 hg
    have hscore := six _ hd hs hp'
    apply q215 G g (fun _ => 2) (fun _ => 2) (by decide) _ _ (by simpa [heq] using hscore)
    · intro i
      have := hcase.2 (g i)
      omega
    · intro i
      have := hcase.2 (g i)
      have := q2 G (g i)
      omega

lemma assembly (five : q216) (six : q233)
    (small : ∀ {n}, n ≤ 5 → ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
      numDom G+numDom Gᶜ ≤ 2*(2^(n/2)-1)*(2^(n-n/2)-1)+2)
    : type_of% @OMA.S_arxiv_1808_05576.main := by
  intro n G _
  classical
  by_cases hn : n ≤ 5
  · exact small hn G
  by_cases hr : G.Connected
  · by_cases hb : Gᶜ.Connected
    · let k := n/2
      let e := n%2
      have he : e ≤ 1 := by dsimp [e]; omega
      have hke : n=k+k+e := by dsimp [k,e]; omega
      have h := q28 five six G (by omega) hke he hr hb
      have h1 := q12 G
      have h2 := q12 Gᶜ
      simp only [compl_compl] at h2
      apply q183 hke he h1 h2
      omega
    · have h := q1 (by omega) Gᶜ hb
      simpa only [compl_compl,add_comm (numDom Gᶜ) (numDom G)] using h
  · exact q1 (by omega) G hr

end N0

end

/-- The conjectured extremal inequality in every finite order. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05576.main :=
  N0.assembly N0.q214 N0.q229
    (@N0.q130)
