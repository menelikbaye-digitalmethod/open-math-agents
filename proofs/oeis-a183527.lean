import OMAStatements.S_oeis_a183527
import Mathlib

/-!
The proposed sequence has a tail with 73 repeating differences and translation 1658.
Bitsets verify the finite prefix, distinguishing unique representations from repeated
ones. Above the cutoff, a sum using two tail terms can be redistributed to give
another representation. A sum using one tail term translates by 1658.
-/

namespace OMA.FourUlam
open OMA.S_oeis_a183527

private def firstTerms : List ℕ := [0, 1, 2, 3, 4, 10, 16, 17, 18, 19, 22, 64, 65, 66, 68, 69, 128, 132, 188, 190, 191, 194, 252, 253, 255, 313, 314, 318, 374, 376, 377, 436, 441, 496, 497, 499, 500, 502, 560, 561, 563, 621, 622, 626, 682, 684, 685, 687, 745, 746, 805, 811]
private def baseTerms : List ℕ := [865, 866, 867, 869, 870, 871, 930, 932, 990, 991, 995, 1051, 1053, 1054, 1056, 1114, 1115, 1174, 1180, 1234, 1235, 1236, 1238, 1239, 1240, 1299, 1301, 1359, 1360, 1419, 1486, 1540, 1541, 1542, 1544, 1545, 1546, 1605, 1607, 1665, 1666, 1670, 1726, 1728, 1729, 1731, 1789, 1790, 1849, 1855, 1909, 1910, 1911, 1913, 1914, 1915, 1974, 1976, 2034, 2035, 2094, 2161, 2217, 2219, 2220, 2223, 2281, 2282, 2284, 2342, 2343, 2402, 2469]

private abbrev base (i : ℕ) := baseTerms[i]?.getD 0

private def seq (n : ℕ) : ℕ :=
  if n < 52 then firstTerms[n]?.getD 0
  else base ((n-52)%73)+1658*((n-52)/73)

private def valid (x : ℕ) : Prop := x ∈ Set.range (fun j => seq (j+1))

private lemma seq_tail (r q : ℕ) (hr : r < 73) :
    seq (52+73*q+r) = base r+1658*q := by
  unfold seq
  rw [if_neg (by omega),show 52+73*q+r-52 = 73*q+r by omega,
    show (73*q+r)%73=r by omega,show (73*q+r)/73=q by omega]

private lemma seq_shift (n : ℕ) (hn : 52 ≤ n) : seq (n+73)=seq n+1658 := by
  have h : n = 52+73*((n-52)/73)+(n-52)%73 := by
    have := Nat.mod_add_div (n-52) 73
    omega
  have h' : n+73=52+73*((n-52)/73+1)+(n-52)%73 := by omega
  rw [h',seq_tail _ _ (Nat.mod_lt _ (by decide : 0 < 73))]
  conv_rhs => rw [h,seq_tail _ _ (Nat.mod_lt _ (by decide : 0 < 73))]
  omega

set_option maxRecDepth 10000 in
private lemma seq_small_mono : ∀ n : Fin 52, seq n < seq (n+1) := by decide +kernel

private lemma base_rise : ∀ r : Fin (73-1), base r < base (r+1) := by decide +kernel
private lemma base_bounds : ∀ r : Fin 73, 865 ≤ base r ∧ base r < 865+1658 := by decide +kernel
private lemma cross_rise : base (73-1) < base 0+1658 := by decide +kernel

private lemma seq_mono : StrictMono seq := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n < 52
  · exact seq_small_mono ⟨n,hn⟩
  · let q := (n-52)/73
    let r := (n-52)%73
    have hr : r < 73 := Nat.mod_lt _ (by decide)
    have h : n=52+73*q+r := by
      dsimp [q,r]
      have := Nat.mod_add_div (n-52) 73
      omega
    rw [h,seq_tail r q hr]
    by_cases hs : r+1 < 73
    · rw [show 52+73*q+r+1=52+73*q+(r+1) by omega,seq_tail _ _ hs]
      have h' := base_rise ⟨r, by omega⟩
      exact Nat.add_lt_add_right h' _
    · rw [show 52+73*q+r+1=52+73*(q+1)+0 by omega,
        seq_tail _ _ (by decide)]
      have he : r=73-1 := by omega
      rw [he]
      have h' := cross_rise
      omega

private lemma valid_pos {n : ℕ} (h : valid n) : 0 < n := by
  obtain ⟨i,rfl⟩ := h
  have h := seq_mono (Nat.zero_lt_succ i)
  rw [show seq 0=0 by decide] at h
  exact h

private lemma valid_tail {n : ℕ} (hn : 865 ≤ n) : valid n ↔ ∃ i < 73, ∃ q, n=base i+1658*q := by
  constructor
  · rintro ⟨j,rfl⟩
    have h52 : seq 52=865 := by decide
    have ht : 52 ≤ j+1 := seq_mono.le_iff_le.mp (h52.symm ▸ hn)
    change ∃ i < 73, ∃ q, seq (j+1)=base i+1658*q
    rw [seq,if_neg (not_lt_of_ge ht)]
    exact ⟨(j+1-52)%73,Nat.mod_lt _ (by decide), (j+1-52)/73,rfl⟩
  · rintro ⟨i,hi,q,rfl⟩
    refine ⟨52+73*q+i-1,?_⟩
    change seq (52+73*q+i-1+1)=base i+1658*q
    rw [Nat.sub_add_cancel (by omega),seq_tail i q hi]

private lemma valid_shift (x : ℕ) (hx : 865 ≤ x) : valid x ↔ valid (x+1658) := by
  rw [valid_tail hx,valid_tail (by omega : 865 ≤ x+1658)]
  constructor
  · rintro ⟨i,hi,q,hq⟩
    exact ⟨i,hi,q+1,by omega⟩
  · rintro ⟨i,hi,q,hq⟩
    have hb := (base_bounds ⟨i,hi⟩).2
    have hqpos : 0 < q := by change base i < 865+1658 at hb; omega
    exact ⟨i,hi,q-1,by omega⟩

private lemma valid_pad (x k : ℕ) (hx : 865 ≤ x) (hv : valid x) : valid (x+1658*k) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [show x+1658*(k+1)=x+1658*k+1658 by omega]; exact (valid_shift _ (by omega)).mp ih

private def norm (i x : ℕ) : ℕ :=
  if x < 865 then x else 865+(x-865)%1658+1658*i

private lemma norm_props (i x : ℕ) (hx : valid x) :
    valid (norm i x) ∧ norm i x%1658=x%1658 ∧
    (if x < 865 then norm i x=x else 865+1658*i ≤ norm i x ∧ norm i x < 865+1658*(i+1)) := by
  by_cases h : x < 865
  · simp [norm,h,hx]
  · obtain ⟨r,hr,q,he⟩ := (valid_tail (by omega : 865 ≤ x)).mp hx
    have hb := base_bounds ⟨r,hr⟩
    change 865 ≤ base r ∧ base r < 865+1658 at hb
    have er : norm i x=base r+1658*i := by
      unfold norm
      rw [if_neg h]
      omega
    refine ⟨(valid_tail (by omega : 865 ≤ norm i x)).mpr ⟨r,hr,i,er⟩,by omega,?_⟩
    simp only [if_neg h]
    omega

private lemma norm_lt {i j x y : ℕ} (h : i < j) (hxy : x < y) (hx : valid x) (hy : valid y) : norm i x < norm j y := by
  have hp := (norm_props i x hx).2.2
  have hq := (norm_props j y hy).2.2
  by_cases hx' : x < 865 <;> by_cases hy' : y < 865 <;> simp only [hx',hy',if_true,if_false] at hp hq <;> omega

private lemma norm_bound (i x : ℕ) (hx : valid x) : norm i x < 865+1658*(i+1) := by
  have h := (norm_props i x hx).2.2
  split at h <;> omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma seq_finite_recur : ∀ n : Fin 199,
    (seq n : ℤ)-back seq n 1-back seq n 73+back seq n 74=(numerator[n.val]?).getD 0 := by decide +kernel

private lemma seq_recur (n : ℕ) :
    (seq n : ℤ)-back seq n 1-back seq n 73+back seq n 74=(numerator[n]?).getD 0 := by
  by_cases h : n < 199
  · exact seq_finite_recur ⟨n,h⟩
  · have ns : n=n-73+73 := by omega
    have nt : n-1=n-74+73 := by omega
    have ex := seq_shift (n-73) (by omega)
    have ey := seq_shift (n-74) (by omega)
    rw [←ns] at ex
    rw [←nt] at ey
    rw [show numerator[n]?=none from List.getElem?_eq_none (by have : numerator.length=125 := rfl; omega)]
    simp only [back,if_pos (show 1 ≤ n by omega),if_pos (show (73:ℕ) ≤ n by omega),
      if_pos (show (74:ℕ) ≤ n by omega),Option.getD_none,ex,ey,Nat.cast_add]
    ring

private structure Four where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

private def Fits (m : ℕ) (p : Four) : Prop :=
  p.a < p.b ∧ p.b < p.c ∧ p.c < p.d ∧ valid p.a ∧ valid p.b ∧ valid p.c ∧ valid p.d ∧
  p.a+p.b+p.c+p.d=m

private def up (p : Four) : Four := {p with d := p.d+1658}
private def down (p : Four) : Four := {p with d := p.d-1658}

private lemma up_inj : Function.Injective up := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ hp
  simp only [up,Four.mk.injEq,Nat.add_right_cancel_iff] at hp
  simp only [Four.mk.injEq]; exact hp

private lemma up_fits {p : Four} {m : ℕ} (hm : 25000 ≤ m) (hp : Fits m p) : Fits (m+1658) (up p) := by
  obtain ⟨h1,h2,h3,ha,hb,hc,hd,hs⟩ := hp
  have hcut : 865 ≤ p.d := by omega
  exact ⟨h1,h2,by simp [up]; omega,ha,hb,hc,(valid_shift _ hcut).mp hd,by simp [up]; omega⟩

set_option maxRecDepth 15000 in
private lemma down_fits {p : Four} {m : ℕ} (hm : 25000 ≤ m) (hp : Fits (m+1658) p)
    (hc' : p.c < 865) : Fits m (down p) := by
  obtain ⟨h1,h2,h3,ha,hb,hc,hd,hs⟩ := hp
  have hcut : 865 ≤ p.d-1658 := by omega
  have hd' : valid (p.d-1658+1658) := by simpa [Nat.sub_add_cancel (show 1658 ≤ p.d by omega)] using hd
  unfold Fits
  simp only [down]
  exact ⟨h1,h2,by omega,ha,hb,hc,(valid_shift _ hcut).mpr hd',by omega⟩

private lemma up_down {p : Four} {m : ℕ} (hm : 25000 ≤ m) (hp : Fits (m+1658) p) : up (down p)=p := by
  obtain ⟨h1,h2,h3,ha,hb,hc,hd,hs⟩ := hp
  have hd' : 1658 ≤ p.d := by omega
  cases p
  simp [up,down,Nat.sub_add_cancel hd']

private lemma two_fits {p : Four} {m n : ℕ} (hn : 25000 ≤ n) (heq : n%1658=m%1658)
    (hp : Fits m p) (hc : 865 ≤ p.c) : ∃ f g : Four, Fits n f ∧ Fits n g ∧ f ≠ g := by
  obtain ⟨h1,h2,h3,ha,hb,hc',hd,hs⟩ := hp
  let a := norm 0 p.a
  let b := norm 1 p.b
  let c := norm 2 p.c
  let d := norm 3 p.d
  have hab : a < b := norm_lt (by decide : 0 < 1) h1 ha hb
  have hbc : b < c := norm_lt (by decide : 1 < 2) h2 hb hc'
  have hcd : c < d := norm_lt (by decide : 2 < 3) h3 hc' hd
  have hA : a < 865+1658 := by exact norm_bound 0 _ ha
  have hB : b < 865+2*1658 := by exact norm_bound 1 _ hb
  have hC : c < 865+3*1658 := by exact norm_bound 2 _ hc'
  have hD : d < 865+4*1658 := by exact norm_bound 3 _ hd
  have hvc : 865 ≤ c := by
    have hh := (norm_props 2 _ hc').2.2
    simp only [if_neg (by omega : ¬p.c < 865)] at hh
    omega
  have hvd : 865 ≤ d := by omega
  have hmod : (a+b+c+d)%1658=n%1658 := by
    have e : Nat.ModEq 1658 (a+b+c+d) (p.a+p.b+p.c+p.d) :=
      ((Nat.ModEq.add ((norm_props 0 _ ha).2.1) ((norm_props 1 _ hb).2.1)).add
        ((norm_props 2 _ hc').2.1)).add ((norm_props 3 _ hd).2.1)
    exact (show (a+b+c+d)%1658=(p.a+p.b+p.c+p.d)%1658 from e).trans (by rw [hs,heq])
  let t := (n-(a+b+c+d))/1658
  have ht : n=a+b+c+d+1658*t := by dsimp [t]; omega
  have ht' : 2 ≤ t := by omega
  have VA := (norm_props 0 _ ha).1
  have VB := (norm_props 1 _ hb).1
  have VC := (norm_props 2 _ hc').1
  have VD := (norm_props 3 _ hd).1
  refine ⟨⟨a,b,c,d+1658*t⟩,⟨a,b,c+1658,d+1658*(t-1)⟩,?_,?_,?_⟩
  · change a < b ∧ b < c ∧ c < d+1658*t ∧ valid a ∧ valid b ∧ valid c ∧ valid (d+1658*t) ∧ a+b+c+(d+1658*t)=n
    exact ⟨hab,hbc,by omega,VA,VB,VC,valid_pad _ _ hvd VD,by omega⟩
  · change a < b ∧ b < c+1658 ∧ c+1658 < d+1658*(t-1) ∧ valid a ∧ valid b ∧ valid (c+1658) ∧ valid (d+1658*(t-1)) ∧ _
    refine ⟨hab,by omega,by omega,VA,VB,(valid_shift c hvc).mp VC,valid_pad _ _ hvd VD,?_⟩
    change a+b+(c+1658)+(d+1658*(t-1))=n
    omega
  · intro e
    have ec := congrArg Four.c e
    change c=c+1658 at ec
    omega

private lemma unique_period (m : ℕ) (hm : 25000 ≤ m) :
    (∃! p, Fits (m+1658) p) ↔ ∃! p, Fits m p := by
  constructor
  · rintro ⟨p,hp,hu⟩
    have hc : p.c < 865 := by
      by_contra h
      obtain ⟨r,s,hr,hs,ne⟩ := two_fits (n:=m+1658) (by omega) rfl hp (by omega)
      exact ne ((hu r hr).trans (hu s hs).symm)
    refine ⟨down p,down_fits hm hp hc,?_⟩
    intro q hq
    apply up_inj
    rw [up_down hm hp]
    exact hu _ (up_fits hm hq)
  · rintro ⟨p,hp,hu⟩
    refine ⟨up p,up_fits hm hp,?_⟩
    intro q hq
    have hc : q.c < 865 := by
      by_contra h
      obtain ⟨r,s,hr,hs,ne⟩ := two_fits (n:=m) hm (by omega) hq (by omega)
      exact ne ((hu r hr).trans (hu s hs).symm)
    have he := congrArg up (hu _ (down_fits hm hq hc))
    simpa only [up_down hm hq] using he

private structure Counts where
  seen : ℕ
  duplicate : ℕ
  deriving DecidableEq

private def onceZero : Counts := ⟨1,0⟩
private def noneSeen : Counts := ⟨0,0⟩

private def addCount (x : ℕ) (p q : Counts) : Counts :=
  let shifted := q.seen <<< x
  ⟨p.seen ||| shifted, p.duplicate ||| (q.duplicate <<< x) ||| (p.seen &&& shifted)⟩

private structure Table where
  first : Counts
  second : Counts
  third : Counts
  fourth : Counts
  deriving DecidableEq

private def addValue (x : ℕ) (t : Table) : Table :=
  ⟨addCount x t.first onceZero,addCount x t.second t.first,
    addCount x t.third t.second,addCount x t.fourth t.third⟩

private def tally : ℕ → Table
  | 0 => ⟨noneSeen,noneSeen,noneSeen,noneSeen⟩
  | n+1 => addValue (seq (n+1)) (tally n)

private def listed : ℕ → ℕ
  | 0 => 0
  | n+1 => listed n ||| 2^seq (n+1)

private lemma final_bound : 26658 < seq 1250 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private lemma equal_bits :
    (((tally 1250).fourth.seen ^^^ (tally 1250).fourth.duplicate) >>> 5) % 2^26653 =
      (listed 1250 >>> 5) % 2^26653 := by decide +kernel

private def selected (N : ℕ) : Finset ℕ := (Finset.range N).image (fun i => seq (i+1))

private lemma selected_succ (N : ℕ) : selected (N+1)=insert (seq (N+1)) (selected N) := by
  rw [selected,Finset.range_add_one,Finset.image_insert]; rfl

private lemma selected_fresh (N : ℕ) : seq (N+1) ∉ selected N := by
  simp only [selected,Finset.mem_image,Finset.mem_range]
  rintro ⟨i,hi,h⟩
  exact (Nat.ne_of_lt (seq_mono (by omega : i+1 < N+1))) h

private def Pick (S : Finset ℕ) (k m : ℕ) (t : Finset ℕ) : Prop :=
  t ⊆ S ∧ t.card=k ∧ t.sum id=m

private def Twice {α : Type*} (P : α → Prop) : Prop := ∃ x y, P x ∧ P y ∧ x≠y

private lemma twice_or {α : Type*} {P Q : α → Prop} (hd : ∀ x, P x → Q x → False) :
    Twice (fun x => P x ∨ Q x) ↔ Twice P ∨ Twice Q ∨ ((∃ x, P x) ∧ ∃ y, Q y) := by
  constructor
  · rintro ⟨x,y,hx,hy,hn⟩
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Or.inl ⟨x,y,hx,hy,hn⟩
    · exact Or.inr (Or.inr ⟨⟨x,hx⟩,⟨y,hy⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨y,hy⟩,⟨x,hx⟩⟩)
    · exact Or.inr (Or.inl ⟨x,y,hx,hy,hn⟩)
  · rintro (⟨x,y,hx,hy,hn⟩ | ⟨x,y,hx,hy,hn⟩ | ⟨⟨x,hx⟩,⟨y,hy⟩⟩)
    · exact ⟨x,y,Or.inl hx,Or.inl hy,hn⟩
    · exact ⟨x,y,Or.inr hx,Or.inr hy,hn⟩
    · exact ⟨x,y,Or.inl hx,Or.inr hy,by rintro rfl; exact hd _ hx hy⟩

private lemma pick_insert {S t : Finset ℕ} {x k m : ℕ} (hx : x ∉ S) :
    Pick (insert x S) (k+1) m t ↔
      Pick S (k+1) m t ∨ (x ≤ m ∧ ∃ u, Pick S k (m-x) u ∧ insert x u=t) := by
  constructor
  · rintro ⟨hsub,hk,hs⟩
    by_cases ht : x∈t
    · have h₁ : t.erase x ⊆ S := by
        intro y hy
        have hys := hsub (Finset.mem_of_mem_erase hy)
        exact (Finset.mem_insert.mp hys).resolve_left (Finset.ne_of_mem_erase hy)
      have h₂ : (t.erase x).card=k := by rw [Finset.card_erase_of_mem ht,hk]; omega
      have h₃ : (t.erase x).sum id + x = m := by
        have he : (t.erase x).sum id + id x = t.sum id := Finset.sum_erase_add t id ht
        exact he.trans hs
      exact Or.inr ⟨by omega,t.erase x,⟨h₁,h₂,by omega⟩,Finset.insert_erase ht⟩
    · apply Or.inl
      refine ⟨?_,hk,hs⟩
      intro y hy
      exact (Finset.mem_insert.mp (hsub hy)).resolve_left (by rintro rfl; exact ht hy)
  · rintro (⟨h,ha,hb⟩ | ⟨hm,u,⟨hu,hk,hs⟩,rfl⟩)
    · exact ⟨h.trans (Finset.subset_insert _ _),ha,hb⟩
    · have hxu : x∉u := fun hh => hx (hu hh)
      refine ⟨Finset.insert_subset_insert _ hu,by rw [Finset.card_insert_of_notMem hxu,hk],?_⟩
      rw [Finset.sum_insert hxu,hs]
      simp only [id_eq]
      omega

private lemma add_pick (S : Finset ℕ) (x k m : ℕ) (hx : x∉S) :
    (∃ t, Pick (insert x S) (k+1) m t) ↔
      (∃ t, Pick S (k+1) m t) ∨ (x ≤ m ∧ ∃ t, Pick S k (m-x) t) := by
  simp only [pick_insert hx,exists_or]
  constructor
  · rintro (h | ⟨t,hm,u,h,_⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hm,u,h⟩
  · rintro (h | ⟨hm,u,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨insert x u,hm,u,h,rfl⟩

private lemma add_twice (S : Finset ℕ) (x k m : ℕ) (hx : x∉S) :
    Twice (Pick (insert x S) (k+1) m) ↔
      Twice (Pick S (k+1) m) ∨ (x ≤ m ∧ Twice (Pick S k (m-x))) ∨
        ((∃ t, Pick S (k+1) m t) ∧ x ≤ m ∧ ∃ t, Pick S k (m-x) t) := by
  let Q := fun t => x ≤ m ∧ ∃ u, Pick S k (m-x) u ∧ insert x u=t
  have ee : Pick (insert x S) (k+1) m = fun t => Pick S (k+1) m t ∨ Q t :=
    funext fun t => propext (pick_insert hx)
  have hd : ∀ t, Pick S (k+1) m t → Q t → False := by
    rintro t h ⟨_,u,_,rfl⟩
    exact hx (h.1 (by simp))
  have eq1 : (∃ t, Q t) ↔ x ≤ m ∧ ∃ t, Pick S k (m-x) t := by
    constructor
    · rintro ⟨t,hm,u,hu,_⟩; exact ⟨hm,u,hu⟩
    · rintro ⟨hm,u,hu⟩; exact ⟨insert x u,hm,u,hu,rfl⟩
  have eq2 : Twice Q ↔ x ≤ m ∧ Twice (Pick S k (m-x)) := by
    constructor
    · rintro ⟨a,b,⟨ha,u,hu,rfl⟩,⟨_,v,hv,rfl⟩,hn⟩
      exact ⟨ha,u,v,hu,hv,by rintro rfl; exact hn rfl⟩
    · rintro ⟨hm,u,v,hu,hv,hn⟩
      refine ⟨insert x u,insert x v,⟨hm,u,hu,rfl⟩,⟨hm,v,hv,rfl⟩,?_⟩
      intro e
      have ee := congrArg (fun t : Finset ℕ => t.erase x) e
      simp only [Finset.erase_insert (fun hx' => hx (hu.1 hx')),
        Finset.erase_insert (fun hx' => hx (hv.1 hx'))] at ee
      exact hn ee
  rw [ee,twice_or hd,eq1,eq2]

private def Correct (C : Counts) (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ m : ℕ, (C.seen.testBit m=true ↔ ∃ t, Pick S k m t) ∧
    (C.duplicate.testBit m=true ↔ Twice (Pick S k m))

private lemma correct_zero (S : Finset ℕ) : Correct onceZero S 0 := by
  intro m
  have h (t : Finset ℕ) : Pick S 0 m t ↔ t=∅ ∧ m=0 := by
    simp only [Pick,Finset.card_eq_zero]
    constructor
    · rintro ⟨_,rfl,hm⟩; simpa using hm.symm
    · rintro ⟨rfl,rfl⟩; simp
  simp [onceZero,Nat.testBit_one_eq_true_iff_self_eq_zero,h,Twice]

private lemma correct_none (k : ℕ) (hk : k≠0) : Correct noneSeen ∅ k := by
  intro m
  have h (t : Finset ℕ) : ¬ Pick ∅ k m t := by
    rintro ⟨hs,hk',_⟩
    have he : t=∅ := Finset.subset_empty.mp hs
    rw [he,Finset.card_empty] at hk'
    exact hk hk'.symm
  simp [noneSeen,h,Twice]

private lemma correct_add {p q : Counts} {S : Finset ℕ} {x k : ℕ} (hx : x∉S)
    (hp : Correct p S (k+1)) (hq : Correct q S k) : Correct (addCount x p q) (insert x S) (k+1) := by
  intro m
  simp only [addCount,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,(hp m).1,(hp m).2,(hq (m-x)).1,(hq (m-x)).2,
    add_pick _ _ _ _ hx,add_twice _ _ _ _ hx]
  tauto

private def countOf (t : Table) : ℕ → Counts
  | 0 => onceZero
  | 1 => t.first
  | 2 => t.second
  | 3 => t.third
  | 4 => t.fourth
  | _ => noneSeen

private lemma tally_correct (N k : ℕ) (hk : k ≤ 4) : Correct (countOf (tally N) k) (selected N) k := by
  induction N generalizing k with
  | zero =>
    interval_cases k
    · exact correct_zero _
    all_goals exact correct_none _ (by decide)
  | succ N ih =>
    rw [selected_succ]
    interval_cases k
    · exact correct_zero _
    · exact correct_add (selected_fresh N) (ih 1 (by decide)) (ih 0 (by decide))
    · exact correct_add (selected_fresh N) (ih 2 (by decide)) (ih 1 (by decide))
    · exact correct_add (selected_fresh N) (ih 3 (by decide)) (ih 2 (by decide))
    · exact correct_add (selected_fresh N) (ih 4 (by decide)) (ih 3 (by decide))

private lemma listed_bit (N m : ℕ) : (listed N).testBit m=true ↔ m∈selected N := by
  induction N with
  | zero => simp [listed,selected]
  | succ N ih =>
    rw [listed,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow,decide_eq_true_eq,
      selected_succ,Finset.mem_insert]
    tauto

private lemma unique_iff {α : Type*} {P : α→Prop} :
    (∃! x, P x) ↔ (∃ x, P x) ∧ ¬ Twice P := by
  constructor
  · rintro ⟨x,hx,hU⟩
    exact ⟨⟨x,hx⟩,by rintro ⟨p,q,hp,hq,hn⟩; exact hn ((hU p hp).trans (hU q hq).symm)⟩
  · rintro ⟨⟨x,hx⟩,hn⟩
    exact ⟨x,hx,fun y hy => by by_contra h; exact hn ⟨y,x,hy,hx,h⟩⟩

private lemma bit_bridge (m : ℕ) (hm : 5 ≤ m) (hh : m < 26658) :
    m ∈ selected 1250 ↔ ∃! u, Pick (selected 1250) 4 m u := by
  have eh := congrArg (fun n : ℕ => n.testBit (m-5)) equal_bits
  simp only [Nat.testBit_mod_two_pow,show m-5 < 26653 by omega,decide_true,Bool.true_and,
    Nat.testBit_shiftRight,Nat.add_sub_of_le hm,Nat.testBit_xor] at eh
  rw [←listed_bit,←eh,unique_iff]
  have hp := tally_correct 1250 4 (by decide) m
  change ((tally 1250).fourth.seen.testBit m = true ↔ ∃ u, Pick (selected 1250) 4 m u) ∧
    ((tally 1250).fourth.duplicate.testBit m=true ↔ Twice (Pick (selected 1250) 4 m)) at hp
  have hm' : Twice (Pick (selected 1250) 4 m) → ∃ u, Pick (selected 1250) 4 m u := by
    rintro ⟨a,b,ha,_,_⟩; exact ⟨a,ha⟩
  cases h1 : (tally 1250).fourth.seen.testBit m <;> cases h2 : (tally 1250).fourth.duplicate.testBit m <;>
    simp_all

private def Four.list (p : Four) : List ℕ := [p.a,p.b,p.c,p.d]
private def Four.points (p : Four) : Finset ℕ := p.list.toFinset

private lemma list_order {m : ℕ} {p : Four} (hp : Fits m p) : p.list.Pairwise (· < ·) := by
  obtain ⟨h1,h2,h3,_,_,_,_,_⟩ := hp
  simp [Four.list,List.pairwise_cons]
  omega

private def Rep (m : ℕ) (t : Finset ℕ) : Prop :=
  t.card=4 ∧ (∀ x∈t, valid x) ∧ t.sum id=m

private lemma points_fits {m : ℕ} {p : Four} (hp : Fits m p) : Rep m p.points := by
  have hn : p.list.Nodup := (list_order hp).imp (fun h => Nat.ne_of_lt h)
  obtain ⟨h1,h2,h3,ha,hb,hc,hd,hs⟩ := hp
  refine ⟨List.toFinset_card_of_nodup hn,?_,?_⟩
  · intro x hx
    simp [Four.points,Four.list] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · unfold Four.points
    rw [List.sum_toFinset _ hn]
    simp [Four.list]
    omega

private lemma points_inj {m : ℕ} {p q : Four} (hp : Fits m p) (hq : Fits m q)
    (h : p.points=q.points) : p=q := by
  have hl := list_order hp
  have hh := list_order hq
  have hnp : p.list.Nodup := hl.imp Nat.ne_of_lt
  have hnq : q.list.Nodup := hh.imp Nat.ne_of_lt
  have ph : p.list.Perm q.list := by
    apply (List.perm_ext_iff_of_nodup hnp hnq).mpr
    intro x
    simpa only [Four.points,List.mem_toFinset] using (show x∈p.points ↔ x∈q.points by rw [h])
  have he := List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 => by omega) hl hh ph
  cases p; cases q
  simpa [Four.list,Four.mk.injEq] using he

private lemma rep_surj {m : ℕ} {t : Finset ℕ} (ht : Rep m t) : ∃ p, Fits m p ∧ p.points=t := by
  let l := t.sort (·≤·)
  have hlen : l.length=4 := (Finset.length_sort _).trans ht.1
  have hlin : l.Nodup := Finset.sort_nodup _ _
  have horder : l.Pairwise (·≤·) := Finset.pairwise_sort _ _
  have hm (x : ℕ) : x∈l ↔ x∈t := by simp [l]
  obtain ⟨a,b,c,d,he⟩ : ∃ a b c d, l=[a,b,c,d] := by
    obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,xs⟩⟩⟩⟩ := l
    all_goals simp_all
  let p : Four := ⟨a,b,c,d⟩
  have e : p.list=l := he.symm
  have hpts : p.points=t := by ext x; simp [Four.points,e,hm]
  have hsum := ht.2.2
  rw [←hpts,Four.points,List.sum_toFinset _ (e ▸ hlin)] at hsum
  have hdis : a≠b ∧ b≠c ∧ c≠d := by
    simp [he,List.nodup_cons] at hlin
    tauto
  have hnat : a ≤ b ∧ b ≤ c ∧ c ≤ d := by
    simp [he,List.pairwise_cons] at horder
    tauto
  refine ⟨p,?_,hpts⟩
  change a < b ∧ b < c ∧ c < d ∧ valid a ∧ valid b ∧ valid c ∧ valid d ∧ a+b+c+d=m
  refine ⟨by omega,by omega,by omega,?_,?_,?_,?_,?_⟩
  all_goals try apply ht.2.1; rw [←hpts]; simp [Four.points,Four.list,p]
  simp [Four.list,p] at hsum
  omega

private lemma unique_bridge (m : ℕ) : (∃! p, Fits m p) ↔ uniqueSum (Set.range (fun j => seq (j+1))) m := by
  change (∃! p, Fits m p) ↔ ∃! t, Rep m t
  constructor
  · rintro ⟨p,hp,hu⟩
    refine ⟨p.points,points_fits hp,?_⟩
    intro t ht
    obtain ⟨q,hq,rfl⟩ := rep_surj ht
    rw [hu q hq]
  · rintro ⟨t,ht,hu⟩
    obtain ⟨p,hp,hpt⟩ := rep_surj ht
    exact ⟨p,hp,fun q hq => points_inj hq hp ((hu _ (points_fits hq)).trans hpt.symm)⟩

private lemma selected_valid (x : ℕ) (hx : x < 26658) : x∈selected 1250 ↔ valid x := by
  simp only [selected,Finset.mem_image,Finset.mem_range,valid,Set.mem_range]
  constructor
  · rintro ⟨i,_,rfl⟩; exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    have hi : i < 1250 := by
      by_contra hi
      have le := seq_mono.monotone (show 1250 ≤ i+1 by omega)
      have hB := final_bound
      omega
    exact ⟨i,hi,rfl⟩

private lemma pick_rep (m : ℕ) (hm : m < 26658) (t : Finset ℕ) : Pick (selected 1250) 4 m t ↔ Rep m t := by
  unfold Pick Rep
  constructor
  · rintro ⟨hs,hc,ht⟩
    refine ⟨hc,fun x hx => (selected_valid x ?_).mp (hs hx),ht⟩
    have hh : x ≤ t.sum id := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hx
    omega
  · rintro ⟨hc,hs,ht⟩
    refine ⟨fun x hx => (selected_valid x ?_).mpr (hs x hx),hc,ht⟩
    have hh : x ≤ t.sum id := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hx
    omega

private lemma finite_valid (m : ℕ) (hh : 5 ≤ m) (hm : m < 26658) : valid m ↔ ∃! p, Fits m p := by
  rw [unique_bridge,←selected_valid m hm,bit_bridge m hh hm]
  change (∃! t, Pick (selected 1250) 4 m t) ↔ ∃! t, Rep m t
  have e : Pick (selected 1250) 4 m = Rep m := funext (fun t => propext (pick_rep m hm t))
  rw [e]

private lemma all_valid (m : ℕ) (hm : 4 < m) : valid m ↔ ∃! p, Fits m p := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m < 26658
    · exact finite_valid m (by omega) he
    · let j := m-1658
      have hj : 25000 ≤ j := by omega
      have e : j+1658=m := by dsimp [j]; omega
      have ht := (valid_shift j (by omega)).symm.trans ((ih j (by omega) (by omega)).trans
        (unique_period j hj).symm)
      simpa only [e] using ht

private lemma initial : ∀ j : Fin 5, seq j=j := by decide +kernel

private lemma final : ∃ a : ℕ → ℕ, a 0 = 0 ∧ StrictMono a ∧
    (∀ j ≤ 4, a j=j) ∧ (∀ m > 4, m∈Set.range (fun j => a (j+1)) ↔
      uniqueSum (Set.range (fun j => a (j+1))) m) ∧
    ∀ n, (a n : ℤ)-back a n 1-back a n 73+back a n 74=(numerator[n]?).getD 0 := by
  refine ⟨seq,by decide,seq_mono,fun j hj => initial ⟨j,by omega⟩,?_,seq_recur⟩
  intro m hm
  exact (all_valid m hm).trans (unique_bridge m)
end OMA.FourUlam
open OMA.FourUlam in
theorem OMA.solution : type_of% @OMA.S_oeis_a183527.main := final
