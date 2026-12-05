import OMAStatements.S_oeis_a034007
import Mathlib

-- Credit: @jsnider3

namespace OMAa034007
open OMA.S_oeis_a034007 Finset

def hit (l : List ℕ) (m i : ℕ) : Prop := i < l.length ∧ l.getD i 0 = m

def window (l : List ℕ) (m k i : ℕ) : Prop := ∀ t < k, hit l m (i+t)

lemma right_window (l : List ℕ) (m k i : ℕ) :
    window l m (k+1) i ↔ window l m k i ∧ hit l m (i+k) := by
  unfold window
  constructor
  · intro h
    exact ⟨fun t ht => h t (by omega), h k (by omega)⟩
  · rintro ⟨h, h'⟩ t ht
    rcases Nat.lt_or_eq_of_le (by omega : t ≤ k) with hi|rfl
    · exact h t hi
    · exact h'

lemma left_window (l : List ℕ) (m k i : ℕ) :
    window l m (k+1) i ↔ hit l m i ∧ window l m k (i+1) := by
  unfold window
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by omega), fun t ht => by
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (t+1) (by omega)⟩
  · rintro ⟨h, h'⟩ (_|t) ht
    · simpa using h
    · simpa [Nat.add_assoc, Nat.add_comm 1 t] using h' t (by omega)

instance (l : List ℕ) (m i : ℕ) : Decidable (hit l m i) := by unfold hit; infer_instance

instance (l : List ℕ) (m k i : ℕ) : Decidable (window l m k i) :=
  by unfold window hit; infer_instance

def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def windows (l : List ℕ) (m k : ℕ) := ∑ i ∈ range l.length, ind (window l m k i)

lemma range_count (p : ℕ → Bool) (n : ℕ) :
    (((List.range n).countP p : ℕ) : ℤ) = ∑ i ∈ range n, ind (p i = true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.countP_append, Nat.cast_add, sum_range_succ, ih]
    cases h : p n <;> simp [ind,h]

lemma shifted (f : ℕ → ℤ) (n : ℕ) (h : f (n-1) = 0) :
    (∑ i ∈ range n, (if i = 0 then 0 else f (i-1))) = ∑ i ∈ range n, f i := by
  have e := sum_range_succ' (fun i => if i = 0 then (0:ℤ) else f (i-1)) n
  rw [sum_range_succ] at e
  cases n <;> simp_all

lemma diff_windows (l : List ℕ) (m k : ℕ) (hk : 0 < k) (hm : 0 < m) :
    (runCount m k l : ℤ) = windows l m k - 2 * windows l m (k+1) + windows l m (k+2) := by
  classical
  let back := fun (s i : ℕ) => if i = 0 then (0:ℤ) else ind (window l m s (i-1))
  have hb (s : ℕ) (hs : 1 < s) : (∑ i ∈ range l.length, back s i) = windows l m s := by
    apply shifted (fun i => ind (window l m s i))
    have hn : ¬ window l m s (l.length-1) := fun h => by
      have := (h 1 hs).1
      omega
    simp [ind,hn]
  rw [runCount, range_count]
  calc
    _ = ∑ i ∈ range l.length, (ind (window l m k i) - ind (window l m (k+1) i) -
        back (k+1) i + back (k+2) i) := by
      apply sum_congr rfl
      intro i hi
      have hil := mem_range.mp hi
      have endiff : (i+k = l.length ∨ l.getD (i+k) 0 ≠ m) ↔ ¬ hit l m (i+k) := by
        by_cases h : i+k < l.length
        · simp [hit,h, Nat.ne_of_lt h]
        · simp [hit,h]
          omega
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
      change ind (((window l m k i) ∧ _) ∧ _) = _
      cases i with
      | zero =>
        simp only [back, if_pos rfl, sub_zero, add_zero, true_or, and_true, endiff,
          right_window]
        unfold ind
        split_ifs <;> simp_all
      | succ i =>
        simp only [back, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, false_or]
        have prev : l.getD i 0 ≠ m ↔ ¬ hit l m i := by simp [hit, show i < l.length by omega]
        simp only [prev, endiff, left_window l m k i, left_window l m (k+1) i,
          right_window l m k (i+1)]
        unfold ind
        split_ifs <;> simp_all
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, hb _ (by omega : 1 < k+1),
        hb _ (by omega : 1 < k+2), windows]
      ring

lemma win_count (l : List ℕ) : windows l 1 1 = l.count 1 := by
  induction l with
  | nil => simp [windows]
  | cons a l ih =>
    rw [windows,List.length_cons, sum_range_succ']
    have shift (i : ℕ) : window (a::l) 1 1 (i+1) ↔ window l 1 1 i := by
      simp [window,hit,List.getD_eq_getElem?_getD]
    simp_rw [propext (shift _)]
    change windows l 1 1 + _ = _
    rw [ih]
    by_cases h : a = 1 <;> simp [ind,h,window,hit]

abbrev Mark (n m k : ℕ) := (c : Composition n) × {i : Fin c.blocks.length // window c.blocks m k i}
abbrev Pairs (j : ℕ) := (i : Fin (j+1)) × Composition i × Composition (j-i)

lemma card_mark (n m k : ℕ) : (Fintype.card (Mark n m k) : ℤ) =
    ∑ c : Composition n, windows c.blocks m k := by
  classical
  rw [Fintype.card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, windows,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  by_cases h : window c.blocks m k i <;> simp [ind,h]

lemma window_slice {l : List ℕ} {i m k : ℕ} (hk : 0 < k) (h : window l m k i) :
    l = l.take i ++ (List.replicate k m ++ l.drop (i+k)) := by
  have bound := (h (k-1) (by omega)).1
  have eqn : (l.drop i).take k = List.replicate k m := by
    apply List.ext_getElem
    · simp; omega
    · intro t ht ht'
      have hlt : t < k := by simpa using ht'
      have e := (h t hlt).2
      rw [List.getD_eq_getElem _ _ (h t hlt).1] at e
      simpa using e
  rw [← eqn, List.drop_take_append_drop, List.take_append_drop]

def pack {j m k : ℕ} (hm : 0 < m) (hk : 0 < k) (p : Pairs j) : Mark (j+m*k) m k := by
  rcases p with ⟨i,a,b⟩
  let l := a.blocks ++ (List.replicate k m ++ b.blocks)
  have hl : l.sum = j+m*k := by
    simp [l,Nat.mul_comm k m]
    omega
  refine ⟨⟨l, ?_, hl⟩, ⟨⟨a.blocks.length, ?_⟩, ?_⟩⟩
  · intro x hx
    simp only [l,List.mem_append,List.mem_replicate] at hx
    rcases hx with h | ⟨_,rfl⟩ | h
    · exact a.blocks_pos h
    · exact hm
    · exact b.blocks_pos h
  · simp [l]; omega
  · intro t ht
    constructor
    · simp [l]; omega
    · simp only [l,List.getD_append_right _ _ _ _ (by omega : a.blocks.length ≤ a.blocks.length+t),
        Nat.add_sub_cancel_left]
      rw [List.getD_append _ _ _ _ (by simpa using ht), List.getD_replicate _ ht]

lemma mark_ext {n m k : ℕ} {x y : Mark n m k} (hc : x.1.blocks = y.1.blocks)
    (hi : x.2.val.val = y.2.val.val) : x = y := by
  rcases x with ⟨c,i⟩
  rcases y with ⟨d,j⟩
  have e : c = d := Composition.ext hc
  subst d
  exact congrArg (Sigma.mk c) (Subtype.ext (Fin.ext hi))

lemma pack_bij {j m k : ℕ} (hm : 0 < m) (hk : 0 < k) : Function.Bijective (@pack j m k hm hk) := by
  constructor
  · rintro ⟨i,a,b⟩ ⟨i',a',b'⟩ eqp
    have eqL := congrArg (fun z : Mark (j+m*k) m k => z.1.blocks) eqp
    have eqI := congrArg (fun z : Mark (j+m*k) m k => z.2.val.val) eqp
    change a.blocks.length = a'.blocks.length at eqI
    change a.blocks ++ (_ ++ b.blocks) = a'.blocks ++ (_ ++ b'.blocks) at eqL
    have ea := congrArg (List.take a.blocks.length) eqL
    simp only [List.take_left] at ea
    rw [eqI] at ea
    simp only [List.take_left] at ea
    have ei : i = i' := Fin.ext (by simpa using congrArg List.sum ea)
    subst i'
    have ec : a = a' := Composition.ext ea
    subst a'
    simp only [List.append_cancel_left_eq] at eqL
    cases Composition.ext eqL
    rfl
  · rintro ⟨c,⟨i,h⟩⟩
    let a := c.blocks.take i
    let b := c.blocks.drop (i+k)
    have e : c.blocks = a ++ (List.replicate k m ++ b) := window_slice hk h
    have es := congrArg List.sum e
    simp only [List.sum_append,List.sum_replicate_nat,c.blocks_sum] at es
    rw [Nat.mul_comm k m] at es
    let u : Fin (j+1) := ⟨a.sum,by omega⟩
    let ca : Composition u := ⟨a,fun hx => c.blocks_pos (List.mem_of_mem_take hx),rfl⟩
    let cb : Composition (j-u) := ⟨b,fun hx => c.blocks_pos (List.mem_of_mem_drop hx),by dsimp [u]; omega⟩
    refine ⟨⟨u,ca,cb⟩, ?_⟩
    apply mark_ext e.symm
    simp [pack,ca,a]

lemma sum_pairs (j m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (∑ c : Composition (j+m*k), windows c.blocks m k) = Fintype.card (Pairs j) := by
  rw [← card_mark]
  exact_mod_cast (Fintype.card_congr (Equiv.ofBijective _ (pack_bij (j:=j) hm hk))).symm

lemma ones_pairs (j : ℕ) : (a045623 j : ℤ) = Fintype.card (Pairs j) := by
  simpa [a045623,win_count] using sum_pairs j 1 1 (by decide) (by decide)

lemma all_windows (n m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (∑ c : Composition n, windows c.blocks m k) = a045623Z ((n:ℤ)-m*k) := by
  by_cases hn : m*k ≤ n
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
    have he : n = j+m*k := by omega
    rw [he,sum_pairs j m k hm hk, ← ones_pairs]
    simp [a045623Z]
  · have neg : (n:ℤ) - m*k < 0 := by
      apply sub_neg.mpr
      exact_mod_cast Nat.lt_of_not_ge hn
    rw [a045623Z,if_pos neg, ← card_mark]
    have : IsEmpty (Mark n m k) := ⟨by
      rintro ⟨c,⟨i,h⟩⟩
      have eqs := congrArg List.sum (window_slice hk h)
      simp only [c.blocks_sum,List.sum_append,List.sum_replicate_nat,Nat.mul_comm k m] at eqs
      omega⟩
    simp

lemma second (n m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (R n m k : ℤ) = a045623Z ((n:ℤ)-m*k) - 2*a045623Z ((n:ℤ)-m*(k+1)) +
      a045623Z ((n:ℤ)-m*(k+2)) := by
  simp only [R,Nat.cast_sum,diff_windows _ _ _ hk hm,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,all_windows _ _ _ hm hk,all_windows _ _ _ hm (by omega : 0 < k+1),
    all_windows _ _ _ hm (by omega : 0 < k+2),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

lemma pair_sum (j : ℕ) : Fintype.card (Pairs j) =
    ∑ i ∈ range (j+1), 2^(i-1) * 2^(j-i-1) := by
  rw [Fintype.card_sigma,← Fin.sum_univ_eq_sum_range]
  simp [Fintype.card_prod,composition_card]

lemma ones_large (t : ℕ) : (a045623 (t+2) : ℤ) = (t+5)*2^t := by
  rw [ones_pairs,pair_sum,sum_range_succ,sum_range_succ']
  have middle : (∑ x ∈ range (t+1), 2^(x+1-1) * 2^(t+2-(x+1)-1)) = (t+1)*2^t := by
    calc
      _ = ∑ _i ∈ range (t+1), 2^t := by
        apply sum_congr rfl
        intro i hi
        rw [← pow_add]
        congr 1
        have := mem_range.mp hi
        omega
      _ = _ := by simp
  rw [middle]
  simp [pow_succ]
  ring

lemma first_value (j : ℕ) : a045623Z j - 2*a045623Z ((j:ℤ)-1) +
    a045623Z ((j:ℤ)-2) = a034007 j := by
  have a0 : (a045623 0 : ℤ) = 1 := by rw [ones_pairs,pair_sum]; decide
  have a1 : (a045623 1 : ℤ) = 2 := by rw [ones_pairs,pair_sum]; decide
  obtain _|j := j
  · norm_num [a045623Z,a034007,a0]
  obtain _|j := j
  · norm_num [a045623Z,a034007,a0,a1]
  obtain _|j := j
  · norm_num [a045623Z,a034007,a0,a1]
    change (a045623 (0+2) : ℤ) - 4 + 1 = 2
    rw [ones_large]
    decide
  obtain _|j := j
  · norm_num [a045623Z,a034007,a1,Finset.sum_range_succ]
    change (a045623 (1+2) : ℤ) - 2 * a045623 (0+2) + 2 = 4
    rw [ones_large,ones_large]
    decide
  have eq1 : ((j+4:ℕ):ℤ)-1 = (j+3:ℕ) := by omega
  have eq2 : ((j+4:ℕ):ℤ)-2 = (j+2:ℕ) := by omega
  change a045623Z ((j+4:ℕ):ℤ) - 2*a045623Z (((j+4:ℕ):ℤ)-1) +
    a045623Z (((j+4:ℕ):ℤ)-2) = a034007 (j+4)
  rw [eq1,eq2]
  simp only [a045623Z,Int.natCast_nonneg,not_lt.mpr,if_false,Int.toNat_natCast]
  rw [ones_large (j+2),ones_large (j+1),ones_large j]
  simp [a034007,add_mul,sum_add_distrib,← mul_sum,Nat.sum_range_mul_choose,
    Nat.sum_range_choose,pow_succ]
  ring

end OMAa034007

theorem OMA.solution : type_of% @OMA.S_oeis_a034007.main := by
  constructor
  · intro n k hn hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.add_one_sub_one]
    apply Int.ofNat_inj.mp
    rw [OMAa034007.second _ _ _ (by decide) hk]
    rw [show j.succ+k-1 = j+k by omega]
    push_cast
    simp only [one_mul, add_sub_cancel_right]
    rw [show (j:ℤ)+k-(k+1) = j-1 by ring, show (j:ℤ)+k-(k+2) = j-2 by ring]
    exact OMAa034007.first_value j
  · exact OMAa034007.second
