import OMAStatements.S_oeis_a399995
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat

/-!
# Weinstein's earlier-pair-counting sequence: it suffices to control record highs

Source: https://oeis.org/A399995 (Joshua B. Weinstein). Project statement by
@max-otc. Reduction: @aleksandralekseev78140-star, with Arena Agent Mode.
For a record value R>54 at zero-based position r, D is the number of distinct
positive terms in the r earlier positions. H1 is a support-size lower bound;
H2 is a record-height upper bound. Neither is assumed proved. Together they
give at least eight representations before a new value can cause a low return.
The small prefix certificate is checked directly from the defining recurrence.
-/
namespace OMA.R_oeis_a399995_R1
open OMA.S_oeis_a399995 Finset

/-- At a record R above 54, at least half (rounded down) of the number of
preceding positions have already appeared as distinct positive values. -/
def H1 : Prop :=
  let t := fun i : ℕ => (lists i).getLast?.getD 0
  ∀ r : ℕ, 0 < r → (∀ k < r, t k < t r) → 54 < t r →
    r/2 ≤ ((lists (r-1)).toFinset.erase 0).card

/-- At those same records, the half-height plus eight is bounded by half
the number of preceding positions (both halves use integer division). -/
def H2 : Prop :=
  let t := fun i : ℕ => (lists i).getLast?.getD 0
  ∀ r : ℕ, 0 < r → (∀ k < r, t k < t r) → 54 < t r → t r/2 + 8 ≤ r/2

section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399995.main := by
  intro support height
  let pairs (l : List ℕ) (t : ℕ) : Finset (ℕ × ℕ) :=
    (range l.length ×ˢ range l.length).filter fun p =>
      p.1 < p.2 ∧ l.getD p.1 0 + l.getD p.2 0 = t

  let ways (l : List ℕ) (t : ℕ) := (pairs l t).card

  let col (l : List ℕ) (x t : ℕ) : Finset ℕ :=
    (range l.length).filter fun i => l.getD i 0 + x = t

  have old_get {l : List ℕ} (r : List ℕ) {i : ℕ} (hi : i < l.length) :
      (l ++ r).getD i 0 = l.getD i 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

  have last_get (l : List ℕ) (x : ℕ) :
      (l ++ [x]).getD l.length 0 = x := by
    simp [List.getD_eq_getElem?_getD]

  have mem_pairs {l : List ℕ} {t i j : ℕ} :
      (i,j) ∈ pairs l t ↔ i < j ∧ j < l.length ∧ l.getD i 0 + l.getD j 0 = t := by
    simp only [pairs, mem_filter, mem_product, mem_range]
    omega

  /- Appending a term preserves old pairs and adds precisely one column. -/
  have ways_snoc (l : List ℕ) (x t : ℕ) :
      ways (l ++ [x]) t = ways l t + (col l x t).card := by
    let C := col l x t ×ˢ ({l.length} : Finset ℕ)
    have hc (i j : ℕ) : (i,j) ∈ C ↔ (i < l.length ∧ l.getD i 0 + x = t) ∧ j = l.length := by
      simp [C, col, eq_comm]
    have he : pairs (l ++ [x]) t = pairs l t ∪ C := by
      ext ⟨i,j⟩
      simp only [mem_union, mem_pairs, hc, List.length_append, List.length_singleton]
      constructor
      · rintro ⟨hij,hj,hs⟩
        by_cases h : j < l.length
        · exact Or.inl ⟨hij,h,by simpa only [old_get _ (hij.trans h),old_get _ h] using hs⟩
        · have h' : j = l.length := by omega
          subst j
          exact Or.inr ⟨⟨hij,by simpa only [old_get _ hij,last_get] using hs⟩,rfl⟩
      · rintro (⟨hij,hj,hs⟩ | ⟨⟨hi,hs⟩,rfl⟩)
        · exact ⟨hij,by omega,by simpa only [old_get _ (hij.trans hj),old_get _ hj] using hs⟩
        · exact ⟨hi,by omega,by simpa only [old_get _ hi,last_get] using hs⟩
    have hd : Disjoint (pairs l t) C := by
      apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ hp hq
      have := (mem_pairs.mp hp).2.1
      have := ((hc i j).mp hq).2
      omega
    simp only [ways, he, Finset.card_union_of_disjoint hd, C, Finset.card_product,
      Finset.card_singleton, Nat.mul_one]

  let v (i : ℕ) : ℕ := (lists i).getLast?.getD 0

  have len (i : ℕ) : (lists i).length = i+1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [lists, ih]

  have next_v (i : ℕ) : v (i+1) = next (lists i) := by
    simp [v,lists]

  have succ_ways (i : ℕ) : v (i+1) = ways (lists i) (v i) := next_v i

  have a_eq (i : ℕ) : a (i+1) = v i := by
    cases i with
    | zero => rfl
    | succ i =>
      simp only [a, Nat.add_sub_cancel, next_v, lists]
      rw [← len i, last_get]

  have hist_snoc (i : ℕ) : lists (i+1) = lists i ++ [v (i+1)] := by
    rw [next_v]; rfl

  have ways_mono (t : ℕ) : Monotone fun i => ways (lists i) t := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hist_snoc, ways_snoc]
    omega

  have zero_head (i : ℕ) : (lists (i+1)).getD 0 0 = 0 ∧ (lists (i+1)).getD 1 0 = 0 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [hist_snoc]
      have h := len (i+1)
      simpa only [old_get _ (show 0 < (lists (i+1)).length by omega),
        old_get _ (show 1 < (lists (i+1)).length by omega)] using ih

  have two_zeros (i x : ℕ) : 2 ≤ (col (lists (i+1)) x x).card := by
    have hz := zero_head i
    have le : ({0,1} : Finset ℕ) ⊆ col (lists (i+1)) x x := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter.mpr ⟨mem_range.mpr (by rw [len]; omega), by rw [hz.1,Nat.zero_add]⟩
      · exact mem_filter.mpr ⟨mem_range.mpr (by rw [len]; omega), by rw [hz.2,Nat.zero_add]⟩
    exact le_trans (by decide : 2 ≤ ({0,1} : Finset ℕ).card) (card_le_card le)

  /- Successors of repeated visits to the same value are separated by at least two. -/
  have return_gap {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hv : v i = v j) :
      v (i+1) + 2 ≤ v (j+1) := by
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, j=k+1+1 := ⟨j-2,by omega⟩
    have hm := ways_mono (v i) (show i ≤ k+1 by omega)
    change ways (lists i) (v i) ≤ ways (lists (k+1)) (v i) at hm
    have hc := two_zeros k (v i)
    rw [succ_ways i, succ_ways (k+1+1), ← hv, hist_snoc (k+1), ← hv, ways_snoc]
    omega

  have col_count (l : List ℕ) (x t : ℕ) :
      (col l x t).card = l.countP (fun d => decide (d+x=t)) := by
    have hr : (List.range l.length).toFinset = range l.length := by ext; simp
    have hl : (List.range l.length).map (fun i => l.getD i 0) = l := by
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        simp [List.getD_eq_getElem?_getD,h₂]
    have hc := congrArg (List.countP (fun d : ℕ => decide (d+x=t))) hl
    dsimp only [col]
    rw [←hr,List.Nodup.card_eq_countP (List.nodup_range)]
    simpa only [List.countP_map,Function.comp_def] using hc

  /- Pair count in a reversed prefix, executable using only equality and lists. -/
  let fast (t : ℕ) (r : List ℕ) : ℕ :=
    List.rec (motive := fun _ : List ℕ => ℕ) 0
      (fun x s acc => acc + s.countP (fun d => decide (d+x=t))) r

  have fast_correct (t : ℕ) (r : List ℕ) : fast t r = ways r.reverse t := by
    induction r with
    | nil => rfl
    | cons x r ih =>
      change fast t r + _ = ways (x::r).reverse t
      simp only [List.reverse_cons,ways_snoc,col_count,List.countP_reverse,ih]

  /- Validate proposed terms from the recurrence; the input is not assumed correct. -/
  let valid (r xs : List ℕ) : Bool :=
    List.rec (motive := fun _ : List ℕ => List ℕ → Bool) (fun _ => true)
      (fun x _ more p => (x == fast (p.reverse.getLast?.getD 0) p) && more (x::p)) xs r

  have valid_sound (tail r : List ℕ) (i : ℕ) (hr : r.reverse = lists i)
      (h : valid r tail = true) : r.reverse ++ tail = lists (i+tail.length) := by
    induction tail generalizing r i with
    | nil => simp [hr]
    | cons x xs ih =>
      obtain ⟨hx,hs⟩ := Bool.and_eq_true_iff.mp h
      have hx' : x = next (lists i) := by
        change (x == fast _ r) = true at hx
        rw [beq_iff_eq,fast_correct,hr] at hx
        exact hx
      have hn : (x::r).reverse = lists (i+1) := by simp [List.reverse_cons,hr,hx',lists]
      have he := ih (x::r) (i+1) hn hs
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        Nat.add_right_comm i 1 xs.length,Nat.add_assoc] using he

  /- A finite set of old representations gives a permanent lower bound, not
  just a bound on the index of a possible counterexample. -/
  have buffered {i m : ℕ} (him : m < i) (hi : 2 ≤ i) :
      ways (lists m) (v i) + 2 ≤ v (i+1) := by
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = k+1+1 := ⟨i-2,by omega⟩
    have hm : ways (lists m) (v (k+1+1)) ≤ ways (lists (k+1)) (v (k+1+1)) :=
      ways_mono _ (by omega : m ≤ k+1)
    have hc := two_zeros k (v (k+1+1))
    rw [succ_ways (k+1+1),hist_snoc (k+1),ways_snoc]
    omega

  let sample : List ℕ := [
      0,1,2,2,4,3,4,6,6,8,7,6,10,11,6,12,
      13,10,15,8,14,18,14,20,16,19,13,13,15,17,21,26,
      18,22,22,24,27,22,26,30,28,37,20,26,36,27,27]


  have checkpoint : [0] ++ sample = lists 47 := by
    exact valid_sound sample [0] 0 rfl (by decide)

  have sample9 : ∀ i : Fin 55, 6 ≤ i.val → 8 ≤ fast i.val ([0] ++ sample).reverse := by
    decide

  /- A 9 cannot follow a predecessor between 6 and 54 after the checkpoint. -/
  have guard9 (i : ℕ) (hi : 48 ≤ i) (hl : 6 ≤ v i) (hu : v i ≤ 54) : 10 ≤ v (i+1) := by
    have hr := sample9 ⟨v i, by omega⟩ hl
    change 8 ≤ fast (v i) ([0] ++ sample).reverse at hr
    rw [fast_correct,List.reverse_reverse,checkpoint] at hr
    have h := buffered (i:=i) (m:=47) (by omega) (by omega)
    omega

  /- The prefix ends with 27; the following term (the 49th) is 29. -/
  have start_val : v 48 = 29 := by
    rw [show 48 = 47+1 by decide,succ_ways]
    unfold v
    rw [← checkpoint]
    have h : fast (([0] ++ sample).getLast?.getD 0) ([0] ++ sample).reverse = 29 := by decide
    simpa only [fast_correct,List.reverse_reverse] using h

  have old_mem {i j : ℕ} (h : i ≤ j) : v i ∈ lists j := by
    induction j, h using Nat.le_induction with
    | base => cases i with
              | zero => decide
              | succ n => rw [hist_snoc n]; simp
    | succ j h ih => rw [hist_snoc j]; exact List.mem_append_left _ ih

  have prefix_info {i : ℕ} (hi : i ≤ 47) :
      v i ≤ 37 ∧ v i ≠ 5 ∧ v i ≠ 9 := by
    have hm := old_mem hi
    rw [← checkpoint] at hm
    have hg : ([0] ++ sample).all (fun x => decide (x ≤ 37 ∧ x ≠ 5 ∧ x ≠ 9)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hg _ hm)

  /- For the first low return, just one class of predecessors is left: an
  entirely new value beyond the covered band, with at most seven earlier pairs.
  The bound and freshness hold at any later time, not just inside the prefix. -/
  have new_obstruction {endI : ℕ} (he : 48 ≤ endI) (hlo : v endI < 10) :
      ∃ j, 48 ≤ j ∧ j < endI ∧ 54 < v j ∧ (∀ z < j, v z ≠ v j) ∧
        ways (lists (j-1)) (v j) ≤ 7 ∧ v (j+1) < 10 := by
    classical
    let P := fun n : ℕ => 48 ≤ n ∧ v n < 10
    have ex : ∃ n, P n := ⟨endI,he,hlo⟩
    let n := Nat.find ex
    have hn : 48 ≤ n ∧ v n < 10 := Nat.find_spec ex
    have hle : n ≤ endI := Nat.find_min' ex ⟨he,hlo⟩
    have h48 : n ≠ 48 := by intro eq; rw [eq,start_val] at hn; omega
    let j := n-1
    have hj : 48 ≤ j := by dsimp [j]; omega
    have hsucc : j+1 = n := by dsimp [j]; omega
    have small : v (j+1) < 10 := hsucc ▸ hn.2
    have earlier (k : ℕ) (hk : 48 ≤ k) (hkn : k < n) : 10 ≤ v k := by
      by_contra h
      exact Nat.find_min ex hkn ⟨hk,by omega⟩
    have large : 54 < v j := by
      have hb := earlier j hj (by omega)
      by_contra h'
      have hg := guard9 j hj (by omega) (by omega)
      omega
    have fresh (z : ℕ) (hz : z < j) (hEq : v z = v j) : False := by
      by_cases hearly : z ≤ 47
      · have h := (prefix_info hearly).1; omega
      · have h := earlier (z+1) (by omega) (by omega)
        have gap := return_gap (by omega : 1 ≤ z) hz hEq
        omega
    have buf := buffered (i:=j) (m:=j-1) (by omega) (by omega)
    exact ⟨j,hj,by omega,large,fresh,by omega,small⟩

  /- An explicit necessary obstruction to failure of the original conjecture. -/
  have failure_needs_new (h : ¬ (∀ n : ℕ, 1 ≤ n → a n ≠ 5 ∧ a n ≠ 9)) :
      ∃ j, 48 ≤ j ∧ 54 < v j ∧ (∀ z < j, v z ≠ v j) ∧
        ways (lists (j-1)) (v j) ≤ 7 ∧ v (j+1) < 10 := by
    by_contra hno
    apply h
    intro n hn
    obtain ⟨i,rfl⟩ : ∃ i : ℕ, n=i+1 := ⟨n-1,by omega⟩
    rw [a_eq]
    by_cases hi : i ≤ 47
    · exact (prefix_info hi).2
    · have hg : 10 ≤ v i := by
        by_contra hl
        obtain ⟨j,hj,_,hv,hf,hw,hs⟩ := new_obstruction (by omega : 48 ≤ i) (by omega)
        exact hno ⟨j,hj,hv,hf,hw,hs⟩
      omega

  /- Distinct strictly positive entries below x. -/
  let smallSet (l : List ℕ) (x : ℕ) := l.toFinset.filter fun d => 0 < d ∧ d < x

  have idx_value {l : List ℕ} {d : ℕ} (h : d ∈ l) :
      l.getD (l.idxOf d) 0 = d := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_idxOf h,Option.getD_some]

  /- Complementary-pair pigeonhole principle with multiplicities and with
  no assumption on the prefix. Each pair of distinct complementary values
  occupies at least one pair of distinct positions. -/
  have density_bound (l : List ℕ) (x : ℕ) : (smallSet l x).card ≤ x/2 + ways l x := by
    let ordered := fun i j : ℕ => if i < j then (i,j) else (j,i)
    let key := fun d : ℕ => if 2*d ≤ x then (Sum.inl d : ℕ ⊕ (ℕ × ℕ))
      else if x-d ∈ l then Sum.inr (ordered (l.idxOf d) (l.idxOf (x-d))) else Sum.inl (x-d)
    let decode : ℕ ⊕ (ℕ × ℕ) → ℕ := Sum.elim
      (fun b => if b ∈ l then b else x-b)
      (fun p => max (l.getD p.1 0) (l.getD p.2 0))
    have info {d : ℕ} (h : d ∈ smallSet l x) : d ∈ l ∧ 0 < d ∧ d < x := by
      simpa [smallSet] using h
    have leftInv {d : ℕ} (hs : d ∈ smallSet l x) : decode (key d) = d := by
      obtain ⟨hd,hp,hx⟩ := info hs
      by_cases he : 2*d ≤ x
      · simp [key,he,decode,hd]
      · by_cases hc : x-d ∈ l
        · have hle : x-d ≤ d := by omega
          by_cases hlt : l.idxOf d < l.idxOf (x-d)
          · simp only [key,if_neg he,if_pos hc,ordered,if_pos hlt,decode,Sum.elim_inr]
            rw [idx_value hd,idx_value hc,max_eq_left hle]
          · simp only [key,if_neg he,if_pos hc,ordered,if_neg hlt,decode,Sum.elim_inr]
            rw [idx_value hd,idx_value hc,max_eq_right hle]
        · simpa [key,he,hc,decode] using (show x-(x-d)=d by omega)
    have target : Set.MapsTo key (smallSet l x)
        ((Finset.Icc 1 (x/2)).disjSum (pairs l x)) := by
      intro d hs
      change key d ∈ ((Finset.Icc 1 (x/2)).disjSum (pairs l x))
      obtain ⟨hd,hp,hx⟩ := info hs
      by_cases he : 2*d ≤ x
      · simp only [key,if_pos he,inl_mem_disjSum,mem_Icc]
        omega
      · by_cases hc : x-d ∈ l
        · have ha := List.idxOf_lt_length_of_mem hd
          have hb := List.idxOf_lt_length_of_mem hc
          have hne : l.idxOf d ≠ l.idxOf (x-d) := by
            intro eq
            have := (idx_value hd).symm.trans ((congrArg (fun i => l.getD i 0) eq).trans (idx_value hc))
            omega
          by_cases hlt : l.idxOf d < l.idxOf (x-d)
          · simp only [key,if_neg he,if_pos hc,ordered,if_pos hlt,inr_mem_disjSum,mem_pairs]
            exact ⟨hlt,hb,by rw [idx_value hd,idx_value hc]; omega⟩
          · simp only [key,if_neg he,if_pos hc,ordered,if_neg hlt,inr_mem_disjSum,mem_pairs]
            exact ⟨by omega,ha,by rw [idx_value hd,idx_value hc]; omega⟩
        · simp only [key,if_neg he,if_neg hc,inl_mem_disjSum,mem_Icc]
          omega
    have h := Finset.card_le_card_of_injOn key target (by
      intro d hd e he hh
      exact (leftInv hd).symm.trans ((congrArg decode hh).trans (leftInv he)))
    simpa [Finset.card_disjSum,ways] using h

  have mem_was {n t : ℕ} (h : t ∈ lists n) : ∃ z ≤ n, v z = t := by
    induction n with
    | zero =>
      have ht : t = 0 := by simpa [lists] using h
      exact ⟨0,Nat.zero_le _,by rw [ht]; rfl⟩
    | succ n ih =>
      rw [hist_snoc n,List.mem_append] at h
      rcases h with h | h
      · obtain ⟨z,hz,he⟩ := ih h
        exact ⟨z,by omega,he⟩
      · exact ⟨n+1,le_rfl,(List.mem_singleton.mp h).symm⟩

  /- Count of distinct positive terms strictly before zero-based index r. -/
  let seenBefore (r : ℕ) := ((lists (r-1)).toFinset.erase 0).card

  let recordAt (r : ℕ) : Prop := 0 < r ∧ ∀ k < r, v k < v r

  /- The original conjecture follows from a quantitative inequality at **record
  highs only**. This file proves the implication, not its hypothesis. -/
  have record_criterion
      (denseRecords : ∀ r, recordAt r → 54 < v r → v r / 2 + 8 ≤ seenBefore r) :
      type_of% @OMA.S_oeis_a399995.main := by
    classical
    by_contra h
    obtain ⟨j,hj,hx,_,hs,_⟩ := failure_needs_new h
    have ex : ∃ n, v j ≤ v n := ⟨j,le_rfl⟩
    let r := Nat.find ex
    have hr : v j ≤ v r := Nat.find_spec ex
    have hrj : r ≤ j := Nat.find_min' ex (le_rfl : v j ≤ v j)
    have early (k : ℕ) (hk : k < r) : v k < v j := Nat.lt_of_not_ge (Nat.find_min ex hk)
    have hpos : 0 < r := by
      by_contra hn
      have eq : r=0 := by omega
      rw [eq,show v 0=0 by rfl] at hr
      omega
    have hrec : recordAt r := ⟨hpos,fun k hk => (early k hk).trans_le hr⟩
    have hsubset : (lists (r-1)).toFinset.erase 0 ⊆ smallSet (lists (j-1)) (v j) := by
      intro d hd
      obtain ⟨h0,hm⟩ := Finset.mem_erase.mp hd
      obtain ⟨z,hz,hv⟩ := mem_was (List.mem_toFinset.mp hm)
      have hlo := early z (by omega)
      have hmem := old_mem (by omega : z ≤ j-1)
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hv ▸ hmem),by omega,by omega⟩
    have hdense := denseRecords r hrec (by omega)
    have hcard : seenBefore r ≤ (smallSet (lists (j-1)) (v j)).card := Finset.card_le_card hsubset
    have hcover := density_bound (lists (j-1)) (v j)
    omega
  exact record_criterion fun r hr hx => (height r hr.1 hr.2 hx).trans (support r hr.1 hr.2 hx)

end

end OMA.R_oeis_a399995_R1
