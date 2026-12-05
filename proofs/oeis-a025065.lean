import OMAStatements.S_oeis_a025065

/-! Kimberling's maximal-prefix conjecture, OEIS A025065.
The first blocks of the lexicographic row enumerate the partitions of each
remainder through floor(n/2). The next partition length gives the first mismatch.
The same sum counts palindromic partitions: halve all multiplicities and retain
the possibly unpaired part. Credits for the partition-count identities are
given with the respective counting and row arguments below. -/

namespace OMA.A025065
open OMA.S_oeis_a025065

theorem enum_nodup (f n c : ℕ) : (parts f n c).Nodup := by
  induction f generalizing n c with
  | zero => simp only [parts]; split <;> simp
  | succ f ih =>
    rw [parts]
    split
    · simp
    · apply List.nodup_flatMap.mpr
      constructor
      · intro j _
        exact (ih _ _).map (fun _ _ e => (List.cons.inj e).2)
      · apply (List.nodup_reverse.mpr List.nodup_range).imp
        intro j k hjk xs hx hk
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨b,_,e⟩ := List.mem_map.mp hk
        exact hjk (by have := (List.cons.inj e).1; omega)

theorem mem_enum (f n c : ℕ) (xs : List ℕ) :
    xs ∈ parts f n c ↔ xs.sum = n ∧ xs.length ≤ f ∧
    (∀ x ∈ xs, 0 < x ∧ x ≤ c) ∧ xs.Pairwise (· ≥ ·) := by
  induction f generalizing n c xs with
  | zero =>
    cases xs with
    | nil => simp [parts,eq_comm]
    | cons x xs => by_cases h : n=0 <;> simp [parts,h]
  | succ f ih =>
    by_cases hn : n=0
    · subst n
      cases xs with
      | nil => simp [parts]
      | cons x xs =>
        simp only [parts,if_true,List.mem_singleton,List.cons_ne_nil,false_iff,not_and]
        rintro hs _ h _
        have hp := (h x (by simp)).1
        simp only [List.sum_cons] at hs
        omega
    · rw [parts, if_neg hn, List.mem_flatMap]
      cases xs with
      | nil =>
        constructor
        · rintro ⟨j,_,hh⟩
          obtain ⟨z,_,hz⟩ := List.mem_map.mp hh
          exact False.elim (List.cons_ne_nil _ _ hz)
        · rintro ⟨h, _⟩
          exact False.elim (hn h.symm)
      | cons x xs =>
        constructor
        · rintro ⟨j,hj,w⟩
          obtain ⟨ys,hy,e⟩ := List.mem_map.mp w
          obtain ⟨rfl,rfl⟩ := List.cons.inj e
          have jp := List.mem_range.mp (List.mem_reverse.mp hj)
          obtain ⟨hs,hl,hcap,hpair⟩ := (ih _ _ _).1 hy
          simp only [List.sum_cons,List.length_cons,List.pairwise_cons]
          refine ⟨by omega,by omega,?_,fun y hy => (hcap y hy).2,hpair⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have := hcap y hy
            omega
        · rintro ⟨hs,hl,hcap,hpair⟩
          have hx := hcap x (by simp)
          have hpair' := List.pairwise_cons.mp hpair
          simp only [List.sum_cons] at hs
          simp only [List.length_cons] at hl
          refine ⟨x-1,List.mem_reverse.mpr (List.mem_range.mpr (by omega)),?_⟩
          apply List.mem_map.mpr
          refine ⟨xs,?_,by congr 1; omega⟩
          apply (ih _ _ _).2
          exact ⟨by omega,by omega,fun y hy => ⟨(hcap y (by simp [hy])).1,by have := hpair'.1 y hy; omega⟩,hpair'.2⟩

end OMA.A025065

namespace OMA.A025065
open OMA.S_oeis_a025065
private theorem positive_length {xs : List ℕ} (h : ∀ x ∈ xs, 0 < x) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x (by simp)
    have := ih (fun z hz => h z (by simp [hz]))
    simp only [List.sum_cons,List.length_cons]
    omega

abbrev Listed (n : ℕ) := ↥(parts n n n).toFinset
abbrev Multi (n : ℕ) := {s : Multiset ℕ // s.sum = n ∧ 0 ∉ s}

private theorem sorted_mem {n : ℕ} (s : Multi n) : s.val.sort (· ≥ ·) ∈ parts n n n := by
  let l := s.val.sort (· ≥ ·)
  have hsum : l.sum = n := by
    have hh := congrArg Multiset.sum (Multiset.sort_eq s.val (· ≥ ·))
    simpa only [Multiset.sum_coe, s.property.1, l] using hh
  have hp (x) (hx : x ∈ l) : 0 < x := by
    have hx' := (Multiset.mem_sort (· ≥ ·)).mp hx
    have := s.property.2
    by_contra! e
    obtain rfl : x = 0 := by omega
    contradiction
  exact (mem_enum _ _ _ _).2 ⟨hsum, (positive_length hp).trans hsum.le,
    fun x hx => ⟨hp x hx,(List.le_sum_of_mem hx).trans hsum.le⟩, Multiset.pairwise_sort _ _⟩

def listMulti (n : ℕ) : Listed n ≃ Multi n where
  toFun l := ⟨↑l.val, by
    obtain ⟨hs,_,hp,_⟩ := (mem_enum _ _ _ _).mp (List.mem_toFinset.mp l.property)
    exact ⟨by simpa using hs, fun hz => (by have := (hp 0 hz).1; omega)⟩⟩
  invFun s := ⟨s.val.sort (· ≥ ·),List.mem_toFinset.mpr (sorted_mem s)⟩
  left_inv l := by
    apply Subtype.ext
    change (l.val : Multiset ℕ).sort (· ≥ ·) = l.val
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ ((mem_enum _ _ _ _).mp (List.mem_toFinset.mp l.property)).2.2.2
  right_inv s := Subtype.ext (Multiset.sort_eq _ _)

private theorem distinct_erase (l : List ℕ) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], distinct_erase _⟩
termination_by l.length
decreasing_by
  have := List.length_filter_le (fun b => !(b == x)) xs
  simp only [List.length_cons]
  omega

def onlyOdd (s : Multiset ℕ) : Prop :=
  ∀ a b : ℕ, s.count a % 2 = 1 → s.count b % 2 = 1 → a=b

theorem list_odd_iff (l : List ℕ) :
    (l.eraseDups.filter fun d => l.count d % 2 == 1).length ≤ 1 ↔ onlyOdd (l : Multiset ℕ) := by
  let xs := l.eraseDups.filter fun d => l.count d % 2 == 1
  have nd : xs.Nodup := (distinct_erase l).filter _
  change xs.length ≤ 1 ↔ _
  rw [← List.toFinset_card_of_nodup nd, Finset.card_le_one]
  have mem (d : ℕ) : d ∈ xs.toFinset ↔ l.count d % 2 = 1 := by
    simp only [xs,List.mem_toFinset,List.mem_filter,List.mem_eraseDups,beq_iff_eq]
    exact ⟨And.right, fun h => ⟨List.count_pos_iff.mp (by omega),h⟩⟩
  simp only [onlyOdd,Multiset.coe_count,mem]
  aesop

end OMA.A025065

namespace OMA.A025065

noncomputable def half (s : Multiset ℕ) : Multiset ℕ :=
  (s.toFinsupp.mapRange (fun k => k/2) rfl).toMultiset

noncomputable def residue (s : Multiset ℕ) : Multiset ℕ :=
  (s.toFinsupp.mapRange (fun k => k%2) rfl).toMultiset

def IsPal (s : Multiset ℕ) : Prop :=
  ∀ a b : ℕ, s.count a%2=1 → s.count b%2=1 → a=b

theorem count_half (s : Multiset ℕ) (a : ℕ) : (half s).count a=s.count a/2 := by
  simp [half,Finsupp.count_toMultiset]

theorem count_residue (s : Multiset ℕ) (a : ℕ) : (residue s).count a=s.count a%2 := by
  simp [residue,Finsupp.count_toMultiset]

theorem split_half (s : Multiset ℕ) : s=half s+half s+residue s := by
  apply Multiset.ext.mpr
  intro a
  simp only [Multiset.count_add,count_half,count_residue]
  omega

private theorem odd_of_mem {s : Multiset ℕ} {a : ℕ} (h : a∈residue s) :
    s.count a%2=1 := by
  have t := Multiset.count_pos.mpr h
  rw [count_residue] at t
  omega

private theorem residue_cases {s : Multiset ℕ} (pal : IsPal s) :
    residue s=0 ∨ ∃ a, residue s={a} := by
  by_cases empty : residue s=0
  · exact Or.inl empty
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero empty
  refine Or.inr ⟨a,Multiset.ext.mpr (fun b => ?_)⟩
  by_cases eq : b=a
  · subst b
    simp [count_residue,odd_of_mem ha]
  · have out : b∉residue s := fun hb => eq (pal b a (odd_of_mem hb) (odd_of_mem ha))
    simp [Multiset.count_eq_zero.mpr out,eq]

theorem isPal_iff_card (s : Multiset ℕ) : IsPal s ↔ (residue s).card≤1 := by
  constructor
  · intro h
    rcases residue_cases h with e | ⟨a,e⟩ <;> simp [e]
  · intro bound a b ha hb
    have ma : a∈residue s := Multiset.count_pos.mp (by rw [count_residue,ha]; decide)
    have mb : b∈residue s := Multiset.count_pos.mp (by rw [count_residue,hb]; decide)
    have pos := Multiset.card_pos.mpr (show residue s≠0 from fun e => by simp [e] at ma)
    obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp (show (residue s).card=1 by omega)
    rw [hj,Multiset.mem_singleton] at ma mb
    exact ma.trans mb.symm

def encode (n : ℕ) (Q : Multiset ℕ) : Multiset ℕ :=
  Q+Q+(if n=2*Q.sum then 0 else {n-2*Q.sum})

theorem half_encode (n : ℕ) (Q : Multiset ℕ) : half (encode n Q)=Q := by
  apply Multiset.ext.mpr
  intro a
  rw [count_half,encode]
  split
  · simp
    omega
  · by_cases eq : a=n-2*Q.sum <;>
      simp [eq] <;> omega

theorem residue_encode (n : ℕ) (Q : Multiset ℕ) :
    residue (encode n Q) = (if n=2*Q.sum then 0 else {n-2*Q.sum}) := by
  apply Multiset.ext.mpr
  intro a
  rw [count_residue,encode]
  by_cases zero : n=2*Q.sum
  · simp [zero]; omega
  · by_cases eq : a=n-2*Q.sum <;> simp [zero,eq] <;> omega

theorem isPal_encode (n : ℕ) (Q : Multiset ℕ) : IsPal (encode n Q) := by
  rw [isPal_iff_card,residue_encode]
  split <;> simp

theorem sum_encode {n : ℕ} {Q : Multiset ℕ} (bound : Q.sum≤n/2) : (encode n Q).sum=n := by
  rw [encode]
  split <;> simp <;> omega

theorem not_mem_zero_encode {n : ℕ} {Q : Multiset ℕ} (nz : 0∉Q) (bound : Q.sum≤n/2) :
    0 ∉ encode n Q := by
  rw [encode]
  split <;> simp [nz]
  omega

theorem half_nz {s : Multiset ℕ} (nz : 0∉s) : 0∉half s := by
  apply Multiset.count_eq_zero.mp
  rw [count_half,Multiset.count_eq_zero.mpr nz]

theorem half_sum_bound {s : Multiset ℕ} {n : ℕ} (total : s.sum=n) : (half s).sum≤n/2 := by
  have eq := congrArg Multiset.sum (split_half s)
  simp only [Multiset.sum_add] at eq
  omega

theorem encode_half {n : ℕ} {s : Multiset ℕ} (nz : 0∉s) (total : s.sum=n) (pal : IsPal s) :
    encode n (half s)=s := by
  have orig := split_half s
  have eq := congrArg Multiset.sum orig
  simp only [Multiset.sum_add] at eq
  rcases residue_cases pal with empty | ⟨a,one⟩
  · rw [empty] at eq orig
    simp only [Multiset.sum_zero,add_zero] at eq orig
    have amount : n=2*(half s).sum := by omega
    simpa [encode,amount] using orig.symm
  · rw [one] at eq orig
    simp only [Multiset.sum_singleton] at eq
    have az : a≠0 := by
      rintro rfl
      exact nz (orig ▸ (by simp))
    have rest : n-2*(half s).sum=a := by omega
    have ne : n≠2*(half s).sum := by omega
    simpa [encode,ne,rest] using orig.symm

noncomputable def halvesEquiv (n : ℕ) :
    {s : Multiset ℕ // 0∉s ∧ s.sum=n ∧ IsPal s} ≃
      {Q : Multiset ℕ // 0∉Q ∧ Q.sum≤n/2} where
  toFun s := ⟨half s.val,half_nz s.prop.1,half_sum_bound s.prop.2.1⟩
  invFun Q := ⟨encode n Q.val,not_mem_zero_encode Q.prop.1 Q.prop.2,
    sum_encode Q.prop.2,isPal_encode n Q.val⟩
  left_inv s := Subtype.ext (encode_half s.prop.1 s.prop.2.1 s.prop.2.2)
  right_inv Q := Subtype.ext (half_encode n Q.val)

end OMA.A025065

namespace OMA.A025065
open OMA.S_oeis_a025065 Finset
abbrev goodList (xs : List ℕ) : Bool :=
  decide ((xs.eraseDups.filter fun d => xs.count d % 2 == 1).length ≤ 1)
abbrev PalListed (n : ℕ) := ↥((parts n n n).filter goodList).toFinset
abbrev PalMulti (n : ℕ) := {s : Multi n // IsPal s.val}
abbrev Capped (n : ℕ) := {s : Multiset ℕ // s.sum ≤ n/2 ∧ 0 ∉ s}

private def restrictPal (n : ℕ) :
    PalListed n ≃ {l : Listed n // IsPal ((listMulti n l).val)} where
  toFun u := by
    refine ⟨⟨u.val,?_⟩,?_⟩
    · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp u.property)).1
    · apply (list_odd_iff u.val).1
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp u.property)).2
  invFun l := ⟨l.val.val,List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_toFinset.mp l.val.property, decide_eq_true ((list_odd_iff _).2 l.property)⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def palListMulti (n : ℕ) : PalListed n ≃ PalMulti n :=
  (restrictPal n).trans ((listMulti n).subtypeEquiv (p := fun l => IsPal ((listMulti n l).val))
      (q := fun s => IsPal s.val) (fun _ => Iff.rfl))

private noncomputable def cut (n : ℕ) : PalMulti n ≃ Capped n where
  toFun s := ⟨half s.val.val,half_sum_bound s.val.property.1,half_nz s.val.property.2⟩
  invFun q := ⟨⟨encode n q.val,sum_encode q.property.1,
    not_mem_zero_encode q.property.2 q.property.1⟩,isPal_encode _ _⟩
  left_inv s := Subtype.ext (Subtype.ext (encode_half s.val.property.2 s.val.property.1 s.property))
  right_inv _ := Subtype.ext (half_encode _ _)

private def bySum (n : ℕ) : Capped n ≃ (k : Fin (n/2+1)) × Multi k.val where
  toFun q := ⟨⟨q.val.sum,Nat.lt_succ_of_le q.property.1⟩,q.val,rfl,q.property.2⟩
  invFun p := ⟨p.2.val, p.2.property.1.le.trans (Nat.lt_succ_iff.mp p.1.isLt), p.2.property.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k,hk⟩,s,hs,hz⟩
    change s.sum = k at hs
    subst k
    rfl

theorem pal_eq_sum (n : ℕ) : palCount n = ∑ k ∈ range (n/2+1), (parts k k k).length := by
  classical
  let E := (((palListMulti n).trans (cut n)).trans (bySum n)).trans
    (Equiv.sigmaCongrRight (fun k : Fin (n/2+1) => (listMulti k.val).symm))
  have h := Nat.card_congr E
  change Nat.card (PalListed n) = Nat.card ((k : Fin (n/2+1)) × Listed k.val) at h
  rw [Nat.card_sigma,Fin.sum_univ_eq_sum_range (fun k => Nat.card (Listed k))] at h
  change ((parts n n n).filter goodList).length = _
  simpa only [PalListed, Listed,Nat.card_eq_fintype_card,Fintype.card_coe,
    List.toFinset_card_of_nodup (enum_nodup _ _ _),
    List.toFinset_card_of_nodup ((enum_nodup _ _ _).filter _)] using h

end OMA.A025065

/-!
Clark Kimberling proposed the common-prefix identity in OEIS A025065 (2019).
Reinhard Zumkeller identified the corresponding partial partition sum (2010),
Gus Wiseman identified the equivalent largest-part count (2021), and
Hoang Xuan Thanh gave the explicit summation program (2026).
Here the first mismatch follows directly from the lexicographic enumeration.
See https://oeis.org/A025065 and https://oeis.org/A308355.
-/
namespace OMA.A025065
open OMA.S_oeis_a025065

private theorem zero_parts (f c : ℕ) : parts f 0 c = [[]] := by
  cases f <;> simp [parts]

private theorem stable (t f g c : ℕ) (hf : t ≤ f) (hg : t ≤ g) :
    parts f t c = parts g t c := by
  induction t using Nat.strong_induction_on generalizing f g c with
  | h t ih =>
    rcases t with _ | t
    · simp [zero_parts]
    cases f with
    | zero => omega
    | succ f =>
      cases g with
      | zero => omega
      | succ g =>
        simp only [parts, Nat.succ_ne_zero, ↓reduceIte]
        congr 1
        funext j
        rw [ih (t+1-(j+1)) (by omega) f g (j+1) (by omega) (by omega)]

private theorem cap_eq (t f c : ℕ) (hc : t ≤ c) :
    parts f t c = parts f t t := by
  cases f with
  | zero => rfl
  | succ f => simp only [parts, Nat.min_eq_left hc, Nat.min_self]

private def block (r : ℕ) := (parts r r r).map (fun z => z.length+1)
private def blocksBefore : ℕ → List ℕ
  | 0 => []
  | k+1 => blocksBefore k ++ block k

/-- Rows are read in decreasing order of their largest part. -/
private def suffix (n c : ℕ) := (parts n n c).map List.length

private theorem suffix_step {n c : ℕ} (hc : c+1 ≤ n) :
    suffix n (c+1) =
      (parts (n-1) (n-(c+1)) (c+1)).map (fun z => z.length+1) ++ suffix n c := by
  cases n with
  | zero => omega
  | succ n =>
    simp [suffix, parts, Nat.min_eq_right hc, Nat.min_eq_right (by omega : c ≤ n+1),
      List.range_succ, List.map_map, Function.comp_def]

private theorem prefix_split {n k : ℕ} (hk : k ≤ n)
    (h : ∀ i < k, i ≤ n-i) :
    row n = blocksBefore k ++ suffix n (n-k) := by
  induction k with
  | zero => simp [blocksBefore, row, suffix]
  | succ k ih =>
    rw [ih (by omega) (fun i hi => h i (by omega)), blocksBefore, List.append_assoc]
    congr 1
    have he : n-k = (n-(k+1))+1 := by omega
    rw [he, suffix_step (by omega)]
    rw [show n-(n-(k+1)+1) = k by omega]
    rw [cap_eq k _ _ (by have := h k (by omega); omega),
      stable k (n-1) k k (by omega) le_rfl]
    rfl

private theorem parts_stats {f t c : ℕ} {xs : List ℕ} (hx : xs ∈ parts f t c) :
    xs.sum = t ∧ xs.sum ≤ c*xs.length := by
  induction f generalizing t c xs with
  | zero =>
    by_cases h : t = 0
    · subst t
      simp [parts] at hx
      simp [hx]
    · simp [parts, h] at hx
  | succ f ih =>
    by_cases h : t = 0
    · subst t
      simp [parts] at hx
      simp [hx]
    simp only [parts, h, ↓reduceIte, List.mem_flatMap, List.mem_reverse,
      List.mem_range, List.mem_map] at hx
    obtain ⟨j,hj,tail,ht,rfl⟩ := hx
    have := ih ht
    have hjc : j + 1 ≤ c := by omega
    have hg := Nat.mul_le_mul_right tail.length hjc
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    constructor <;> omega

private theorem block_head (j : ℕ) : ∃ rest, block (j+1) = 2 :: rest := by
  simp [block, parts, List.range_succ, zero_parts]

private theorem common_append (p s t : List ℕ) :
    common (p++s) (p++t) = p.length + common s t := by
  induction p with
  | nil => simp
  | cons a l ih => simp [common, ih, Nat.add_assoc, Nat.add_left_comm]

/-- After the blocks for residual weights 0 through ⌊n/2⌋, every remaining
partition of n has at least three parts. Larger rows begin their next
block with a two-part partition. -/
theorem common_row {n m : ℕ} (hn : 2 ≤ n) (hm : 2*(n/2)+2 ≤ m) :
    common (row n) (row m) = (blocksBefore (n/2+1)).length := by
  let h := n/2
  change common (row n) (row m) = (blocksBefore (h+1)).length
  have hs : row n = blocksBefore (h+1) ++ suffix n (n-(h+1)) :=
    prefix_split (by dsimp [h]; omega) (by intro i hi; dsimp [h] at *; omega)
  have hl : row m = blocksBefore (h+2) ++ suffix m (m-(h+2)) :=
    prefix_split (by dsimp [h]; omega) (by intro i hi; dsimp [h] at *; omega)
  obtain ⟨r,hr⟩ := block_head h
  rw [hs, hl, show blocksBefore (h+2) = blocksBefore (h+1) ++ block (h+1) by rfl,
    List.append_assoc, hr, List.cons_append, common_append]
  suffices common (suffix n (n-(h+1))) (2 :: (r ++ suffix m (m-(h+2)))) = 0 by omega
  generalize he : suffix n (n-(h+1)) = s
  cases s with
  | nil => rfl
  | cons a l =>
    have ha : a ∈ suffix n (n-(h+1)) := by simp [he]
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    have hz' := parts_stats hz
    have hne : z.length ≠ 2 := by
      intro hlen
      rw [hlen,Nat.mul_two] at hz'
      dsimp [h] at *
      omega
    simp [common,hne]

theorem common_eq_sum {n m : ℕ} (hn : 2 ≤ n) (hm : 2*(n/2)+2 ≤ m) :
    common (row n) (row m) = ∑ k ∈ Finset.range (n/2+1), (parts k k k).length := by
  rw [common_row hn hm]
  generalize n/2+1 = j
  induction j with
  | zero => simp [blocksBefore]
  | succ j ih => simp [blocksBefore, block, Finset.sum_range_succ, ih]

end OMA.A025065

theorem OMA.solution : type_of% @OMA.S_oeis_a025065.main := by
  intro n hn
  refine ⟨2*(n/2)+2, fun m hm => ?_⟩
  exact (OMA.A025065.common_eq_sum hn hm).trans (OMA.A025065.pal_eq_sum n).symm
