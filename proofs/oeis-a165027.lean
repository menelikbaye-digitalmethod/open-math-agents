import OMAStatements.S_oeis_a165027

namespace Proof_S_oeis_a165027

open OMA.S_oeis_a165027
open Finset PowerSeries

/- The three families are from Kay and Downes-Ward, arXiv:2408.12257, Section 3.
   The subtraction can be verified uniformly by using the six cut positions
   from the ascending and descending digit lists. -/

/-- The sorted base-4 digit list in least-significant-first order. -/
private def word (a b c d : ℕ) : List ℕ :=
  List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2 ++ List.replicate d 3

@[simp] private lemma length_word (a b c d : ℕ) : (word a b c d).length = a+b+c+d := by
  simp [word, Nat.add_assoc]

private lemma word_bound (a b c d k : ℕ) (hk : k ∈ word a b c d) : k < 4 := by
  simp only [word, List.mem_append] at hk
  rcases hk with ((h|h)|h)|h <;> have := List.eq_of_mem_replicate h <;> omega

private lemma word_sorted (a b c d : ℕ) : (word a b c d).Pairwise (· ≤ ·) := by
  simp only [word, List.pairwise_append]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | (apply List.pairwise_replicate.mpr; simp)
    | (intro i hi j hj
       simp only [List.mem_append, List.mem_replicate] at hi hj
       omega)

private lemma sort_eq_word (l : List ℕ) (hb : ∀ k ∈ l, k < 4) :
    l.insertionSort (· ≤ ·) = word (l.count 0) (l.count 1) (l.count 2) (l.count 3) := by
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (word_sorted ..)
  apply (List.perm_insertionSort _ _).trans
  apply List.perm_iff_count.mpr
  intro k
  by_cases hk : k < 4
  · interval_cases k <;> simp [word, List.count_replicate]
  · have hn : k ∉ l := fun h => hk (hb k h)
    have hw : k ∉ word (l.count 0) (l.count 1) (l.count 2) (l.count 3) :=
      fun h => hk (word_bound _ _ _ _ _ h)
    exact (List.count_eq_zero.mpr hn).trans (List.count_eq_zero.mpr hw).symm

private def val (l : List ℕ) : ℤ := Nat.ofDigits (4 : ℤ) l

private lemma val_cast (l : List ℕ) : val l = ((Nat.ofDigits (4 : ℕ) l : ℕ) : ℤ) := by
  simpa only [val, Nat.cast_ofNat] using (Nat.coe_ofDigits ℤ 4 l).symm

@[simp] private lemma val_cons (x : ℕ) (l : List ℕ) : val (x :: l) = x + 4 * val l := rfl

@[simp] private lemma val_append (l r : List ℕ) :
    val (l ++ r) = val l + 4 ^ l.length * val r := by
  induction l with
  | nil => simp [val, Nat.ofDigits]
  | cons x l ih =>
    simp only [List.cons_append, val_cons, ih, List.length_cons, pow_succ]
    ring

private lemma val_replicate (n x : ℕ) :
    3 * val (List.replicate n x) = x * (4 ^ n - 1) := by
  induction n with
  | zero => simp [val, Nat.ofDigits]
  | succ n ih =>
    rw [List.replicate_succ, val_cons, pow_succ]
    linear_combination 4 * ih

private lemma val_word (a b c d : ℕ) :
    3 * val (word a b c d) =
      3 * 4 ^ (a+b+c+d) - 4 ^ a - 4 ^ (a+b) - 4 ^ (a+b+c) := by
  simp only [word, val_append, List.length_append, List.length_replicate, pow_add]
  linear_combination val_replicate a 0 + 4 ^ a * val_replicate b 1 +
    4 ^ a * 4 ^ b * val_replicate c 2 + 4 ^ a * 4 ^ b * 4 ^ c * val_replicate d 3

private lemma val_word_rev (a b c d : ℕ) :
    3 * val (word a b c d).reverse = 4 ^ d + 4 ^ (d+c) + 4 ^ (d+c+b) - 3 := by
  simp only [word, List.reverse_append, List.reverse_replicate, val_append,
    List.length_replicate, pow_add]
  linear_combination val_replicate d 3 + 4 ^ d * val_replicate c 2 +
    4 ^ d * 4 ^ c * val_replicate b 1 + 4 ^ d * 4 ^ c * 4 ^ b * val_replicate a 0

/-- Take the smaller member of each pair `(i, n - i)` and arrange the three results
    in increasing order. Here `a`, `b`, and `c` are the cuts of the ascending list. -/
private def cuts (n a b c : ℕ) : ℕ × ℕ × ℕ :=
  if 2*c ≤ n then (a,b,c)
  else if 2*b ≤ n then
    if n-c ≤ a then (n-c,a,b)
    else if n-c ≤ b then (a,n-c,b)
    else (a,b,n-c)
  else if 2*a ≤ n then
    if a ≤ n-c then (a,n-c,n-b)
    else if a ≤ n-b then (n-c,a,n-b)
    else (n-c,n-b,a)
  else (n-c,n-b,n-a)

private def pairedPowers (n a b c : ℕ) : ℤ :=
  4 ^ a + 4 ^ b + 4 ^ c + 4 ^ (n-a) + 4 ^ (n-b) + 4 ^ (n-c)

private lemma cuts_spec (n a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcn : c ≤ n) :
    let (s,t,u) := cuts n a b c
    s ≤ t ∧ t ≤ u ∧ 2*u ≤ n ∧ pairedPowers n s t u = pairedPowers n a b c := by
  have h₁ : n - (n-a) = a := by omega
  have h₂ : n - (n-b) = b := by omega
  have h₃ : n - (n-c) = c := by omega
  unfold cuts
  split_ifs <;> dsimp <;>
    refine ⟨by omega, by omega, by omega, ?_⟩ <;>
    simp only [pairedPowers, h₁,h₂,h₃] <;> ring

private def changeHead (f : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => f x :: l

@[simp] private lemma length_changeHead (f : ℕ → ℕ) (l : List ℕ) :
    (changeHead f l).length = l.length := by cases l <;> rfl

private lemma val_bump (l : List ℕ) (h : l ≠ []) :
    val (changeHead (·+1) l) = val l + 1 := by
  cases l <;> simp_all [changeHead, add_right_comm]

private lemma val_drop (l : List ℕ) (h : l ≠ []) (hpos : 0 < l.headD 0) :
    val (changeHead (·-1) l) = val l - 1 := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    simp only [List.headD_cons] at hpos
    simp only [changeHead, val_cons, Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one]
    ring

/-- The cuts `s ≤ t ≤ u` describe the column differences. The first block
    has a borrow out and the second block starts where that borrow is cleared.
    The two head changes account for the start and end of the borrow. -/
private def output (n s t u : ℕ) : List ℕ :=
  changeHead (·+1) (word s (t-s) (u-t) (n-2*u)) ++
    changeHead (·-1) (word 0 (u-t) (t-s) s)

private lemma head_replicate_append (k d : ℕ) (l : List ℕ) :
    ((List.replicate k d) ++ l).headD 0 = if k = 0 then l.headD 0 else d := by
  cases k <;> simp [List.replicate_succ]

private lemma head_word (a b c d : ℕ) :
    (word a b c d).headD 0 =
      if a ≠ 0 then 0 else if b ≠ 0 then 1 else if c ≠ 0 then 2 else if d ≠ 0 then 3 else 0 := by
  have hd' : (List.replicate d 3).headD 0 = if d = 0 then 0 else 3 := by cases d <;> simp [List.replicate_succ]
  simp only [word, List.append_assoc, head_replicate_append, hd']
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    by_cases hd : d = 0 <;> simp [ha,hb,hc,hd]

private lemma output_length (n s t u : ℕ) (hst : s ≤ t) (htu : t ≤ u) (hun : 2*u ≤ n) :
    (output n s t u).length = n := by
  simp only [output, List.length_append, length_changeHead, length_word]
  omega

private lemma output_val (n s t u : ℕ) (hst : s ≤ t) (htu : t ≤ u)
    (hun : 2*u ≤ n) (hu : 0 < u) :
    3 * val (output n s t u) = 3 * 4 ^ n + 3 - pairedPowers n s t u := by
  let l := word s (t-s) (u-t) (n-2*u)
  let r := word 0 (u-t) (t-s) s
  have hl : l.length = n-u := by simp [l]; omega
  have hr : r.length = u := by simp [r]; omega
  have hlne : l ≠ [] := by intro h; simp [h] at hl; omega
  have hrne : r ≠ [] := by intro h; simp [h] at hr; omega
  have hrpos : 0 < r.headD 0 := by
    dsimp [r]
    rw [head_word]
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  have e₁ : 3 * val l = 3 * 4 ^ (n-u) - 4 ^ s - 4 ^ t - 4 ^ u := by
    simpa only [show s+(t-s) = t by omega, show t+(u-t) = u by omega,
      show u+(n-2*u) = n-u by omega] using val_word s (t-s) (u-t) (n-2*u)
  have e₂ : 3 * val r = 3 * 4 ^ u - 1 - 4 ^ (u-t) - 4 ^ (u-s) := by
    simpa only [zero_add, show (u-t)+(t-s) = u-s by omega, show u-s+s = u by omega,
      pow_zero] using val_word 0 (u-t) (t-s) s
  change 3 * val (changeHead (·+1) l ++ changeHead (·-1) r) = _
  rw [val_append, length_changeHead, hl, val_bump l hlne, val_drop r hrne hrpos]
  unfold pairedPowers
  -- Rewrite only the three powers involving the upper part of the word.
  have p (k : ℕ) (hk : k ≤ u) :
      (4 : ℤ) ^ (n-u) * 4 ^ (u-k) = 4 ^ (n-k) := by
    rw [← pow_add, show n-u+(u-k)=n-k by omega]
  have p₀ : (4 : ℤ) ^ (n-u) * 4 ^ u = 4 ^ n := by rw [← pow_add, show n-u+u=n by omega]
  linear_combination e₁ + 4 ^ (n-u) * e₂ + 3 * p₀ - p t htu - p s (by omega)


private lemma lower_head (n s t u : ℕ) (hst : s ≤ t) (htu : t ≤ u) (hu : 0 < u) :
    (word s (t-s) (u-t) (n-2*u)).headD 0 =
      if s ≠ 0 then 0 else if t ≠ 0 then 1 else 2 := by
  rw [head_word]
  by_cases hs : s = 0
  · subst s
    by_cases ht : t = 0
    · subst t
      simp [Nat.ne_of_gt hu]
    · simp [ht]
  · simp [hs]

private lemma upper_head (s t u : ℕ) (hst : s ≤ t) (htu : t ≤ u) (hu : 0 < u) :
    (word 0 (u-t) (t-s) s).headD 0 =
      if t < u then 1 else if s < t then 2 else 3 := by
  simp only [head_word, ne_eq, not_true_eq_false, if_false]
  by_cases h₁ : t < u
  · simp [h₁, show u-t ≠ 0 by omega]
  · have e₁ : u-t = 0 := by omega
    by_cases h₂ : s < t
    · simp [h₁, h₂, e₁, show t-s ≠ 0 by omega]
    · simp [h₁, h₂, e₁, show t-s=0 by omega, show s≠0 by omega]

private lemma bound_changeHead (l : List ℕ) (f : ℕ → ℕ)
    (hl : ∀ k ∈ l, k < 4) (hf : f (l.headD 0) < 4) :
    ∀ k ∈ changeHead f l, k < 4 := by
  cases l with
  | nil => simp [changeHead]
  | cons x xs =>
    intro k hk
    simp only [changeHead, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact hf
    · exact hl k (List.mem_cons_of_mem _ hk)

private lemma output_bound (n s t u : ℕ) (hst : s ≤ t) (htu : t ≤ u) (hu : 0 < u) :
    ∀ k ∈ output n s t u, k < 4 := by
  intro k hk
  simp only [output, List.mem_append] at hk
  rcases hk with hk | hk
  · refine bound_changeHead _ _ (fun j hj => word_bound _ _ _ _ j hj) ?_ k hk
    rw [lower_head n s t u hst htu hu]
    split_ifs <;> decide
  · refine bound_changeHead _ _ (fun j hj => word_bound _ _ _ _ j hj) ?_ k hk
    rw [upper_head s t u hst htu hu]
    split_ifs <;> decide

private def hit (i k : ℕ) : ℤ := if i = k then 1 else 0

private lemma count_changeHead (l : List ℕ) (f : ℕ → ℕ) (k : ℕ) (hl : l ≠ []) :
    (List.count k (changeHead f l) : ℤ) =
      (l.count k : ℤ) + hit (f (l.headD 0)) k - hit (l.headD 0) k := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    simp only [changeHead, List.count_cons, List.headD_cons, hit, beq_iff_eq]
    split <;> split <;> simp <;> omega

private def sameCounts (a b c d : ℕ) (l : List ℕ) : Prop :=
  (l.count 0 : ℤ) = a ∧ (l.count 1 : ℤ) = b ∧ (l.count 2 : ℤ) = c ∧ (l.count 3 : ℤ) = d

/-- The unadjusted counts plus the two corrections from borrowing. -/
private def compatible (a b c d n s t u : ℕ) : Prop :=
  let l := if s ≠ 0 then 0 else if t ≠ 0 then 1 else 2
  let r := if t < u then 1 else if s < t then 2 else 3
  let change := fun k => hit (l+1) k - hit l k + hit (r-1) k - hit r k
  (a : ℤ) = s + change 0 ∧
  (b : ℤ) = (u : ℤ)-s + change 1 ∧
  (c : ℤ) = (u : ℤ)-s + change 2 ∧
  (d : ℤ) = s + (n - 2*u : ℕ) + change 3

private lemma matches_iff (a b c d n s t u : ℕ) (hst : s ≤ t) (htu : t ≤ u)
    (hu : 0 < u) :
    sameCounts a b c d (output n s t u) ↔ compatible a b c d n s t u := by
  let l := word s (t-s) (u-t) (n-2*u)
  let r := word 0 (u-t) (t-s) s
  have hlne : l ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [l] at this
    omega
  have hrne : r ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [r] at this
    omega
  have e₁ := lower_head n s t u hst htu hu
  have e₂ := upper_head s t u hst htu hu
  change l.headD 0 = _ at e₁
  change r.headD 0 = _ at e₂
  change sameCounts a b c d (changeHead (·+1) l ++ changeHead (·-1) r) ↔ _
  unfold sameCounts compatible
  simp only [List.count_append, Nat.cast_add, count_changeHead l _ _ hlne,
    count_changeHead r _ _ hrne, e₁, e₂]
  dsimp only [l,r]
  simp only [word, List.count_append, List.count_replicate, Nat.reduceBEq,
    Bool.false_eq_true, if_true, if_false, Nat.cast_zero, add_zero, zero_add,
    Nat.cast_sub htu, Nat.cast_sub hst]
  constructor <;> rintro ⟨h₀,h₁,h₂,h₃⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;>
    first | linarith only [h₀] | linarith only [h₁] | linarith only [h₂] | linarith only [h₃]

private def classified (a b c d : ℕ) : Prop :=
  b = c ∧ ((0 < a ∧ a ≤ d ∧ d < a+b) ∨ (a = 0 ∧ 0 < b ∧ b = d))


set_option maxHeartbeats 4000000 in
private lemma classify_cuts (a b c d : ℕ) :
    let n := a+b+c+d
    let (s,t,u) := cuts n a (a+b) (a+b+c)
    ((0 < u ∧ compatible a b c d n s t u) ↔ classified a b c d) ∧
      (classified a b c d → 0 < t) := by
  dsimp only
  unfold cuts
  split_ifs <;> dsimp only <;> constructor
  all_goals try (unfold classified; omega)
  all_goals
    unfold compatible classified
    dsimp only
    split_ifs <;> norm_num [hit] <;> omega

private def encode (a b c d : ℕ) : ℕ :=
  Nat.ofDigits 4 (word a b c d) - Nat.ofDigits 4 (word a b c d).reverse

private lemma difference (a b c d : ℕ) :
    3 * (val (word a b c d) - val (word a b c d).reverse) =
      3 * 4 ^ (a+b+c+d) + 3 - pairedPowers (a+b+c+d) a (a+b) (a+b+c) := by
  unfold pairedPowers
  rw [show a+b+c+d-a = d+c+b by omega, show a+b+c+d-(a+b)=d+c by omega,
    show a+b+c+d-(a+b+c)=d by omega]
  linear_combination val_word a b c d - val_word_rev a b c d

private lemma cuts_data (a b c d s t u : ℕ)
    (h : cuts (a+b+c+d) a (a+b) (a+b+c) = (s,t,u)) :
    s ≤ t ∧ t ≤ u ∧ 2*u ≤ a+b+c+d ∧
      pairedPowers (a+b+c+d) s t u = pairedPowers (a+b+c+d) a (a+b) (a+b+c) := by
  have e := cuts_spec (a+b+c+d) a (a+b) (a+b+c) (by omega) (by omega) (by omega)
  rw [h] at e
  exact e

private lemma encode_output (a b c d s t u : ℕ)
    (h : cuts (a+b+c+d) a (a+b) (a+b+c) = (s,t,u)) (hu : 0 < u) :
    encode a b c d = Nat.ofDigits 4 (output (a+b+c+d) s t u) := by
  obtain ⟨hst,htu,hun,hp⟩ := cuts_data a b c d s t u h
  have e := output_val (a+b+c+d) s t u hst htu hun hu
  rw [hp] at e
  have f := difference a b c d
  simp only [val_cast] at e f
  unfold encode
  omega

private lemma encode_zero (a b c d s t u : ℕ)
    (h : cuts (a+b+c+d) a (a+b) (a+b+c) = (s,t,u)) (hu : u = 0) :
    encode a b c d = 0 := by
  obtain ⟨hst,htu,_,hp⟩ := cuts_data a b c d s t u h
  have f := difference a b c d
  rw [← hp, show s=0 by omega, show t=0 by omega, hu] at f
  simp only [pairedPowers, Nat.sub_zero, pow_zero, val_cast] at f
  unfold encode
  omega

private lemma changed_last (l : List ℕ) (hl : ∀ k ∈ l, 0 < k)
    (he : ∃ k ∈ l, 2 ≤ k) (hn : changeHead (·-1) l ≠ []) :
    (changeHead (·-1) l).getLast hn ≠ 0 := by
  cases l with
  | nil => exact False.elim (hn rfl)
  | cons x xs =>
    cases xs with
    | nil =>
      simp [changeHead] at he ⊢
      omega
    | cons y ys =>
      simp only [changeHead, List.getLast_cons_cons]
      exact Nat.ne_of_gt (hl _ (List.mem_cons_of_mem _ (List.getLast_mem _)))

private lemma output_last (n s t u : ℕ) (htu : t ≤ u) (ht : 0 < t)
    (hn : output n s t u ≠ []) : (output n s t u).getLast hn ≠ 0 := by
  let r := word 0 (u-t) (t-s) s
  have hr : changeHead (·-1) r ≠ [] := by
    intro hh
    have e := congrArg List.length hh
    simp [r] at e
    omega
  unfold output at hn ⊢
  rw [List.getLast_append_of_ne_nil hn hr]
  apply changed_last r _ _ hr
  · intro k hk
    simp only [r,word,List.replicate_zero,List.nil_append,List.mem_append,List.mem_replicate] at hk
    omega
  · by_cases hs : s = 0
    · exact ⟨2, by simp [r,word,hs,Nat.ne_of_gt ht], by decide⟩
    · exact ⟨3, by simp [r,word,hs], by decide⟩

private lemma counts_sort {l : List ℕ} (hb : ∀ k ∈ l, k < 4) {a b c d : ℕ}
    (h : sameCounts a b c d l) : l.insertionSort (· ≤ ·) = word a b c d := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  rw [sort_eq_word l hb, show l.count 0 = a by omega, show l.count 1 = b by omega,
    show l.count 2 = c by omega, show l.count 3 = d by omega]

private lemma encoded_fixed (a b c d : ℕ) (hc : classified a b c d) :
    let m := encode a b c d
    m ≠ 0 ∧ sameCounts a b c d (Nat.digits 4 m) ∧
      (Nat.digits 4 m).length = a+b+c+d ∧ kaprekar m = m := by
  generalize h : cuts (a+b+c+d) a (a+b) (a+b+c) = k
  rcases k with ⟨s,t,u⟩
  have hclass := classify_cuts a b c d
  dsimp only at hclass
  rw [h] at hclass
  obtain ⟨hu,hco⟩ := hclass.1.mpr hc
  have ht := hclass.2 hc
  obtain ⟨hst,htu,hun,_⟩ := cuts_data a b c d s t u h
  have hb := output_bound (a+b+c+d) s t u hst htu hu
  have he := encode_output a b c d s t u h hu
  have hd : Nat.digits 4 (encode a b c d) = output (a+b+c+d) s t u := by
    rw [he, Nat.digits_ofDigits 4 (by decide) _ hb (output_last _ _ _ _ htu ht)]
  have hl := output_length (a+b+c+d) s t u hst htu hun
  have hm : encode a b c d ≠ 0 := by
    intro hz
    simp [hz, ← hd] at hl
    have : 0 < a+b+c+d := by unfold classified at hc; omega
    omega
  have hmch := (matches_iff a b c d (a+b+c+d) s t u hst htu hu).mpr hco
  have hs := counts_sort hb hmch
  refine ⟨hm, ?_, ?_, ?_⟩
  · simpa only [hd] using hmch
  · simpa only [hd] using hl
  · unfold kaprekar
    rw [hd, hs]
    rfl

private lemma fixed_encoded (m : ℕ) (hm : m ≠ 0) (hf : kaprekar m = m) :
    let l := Nat.digits 4 m
    let a := l.count 0
    let b := l.count 1
    let c := l.count 2
    let d := l.count 3
    classified a b c d ∧ encode a b c d = m ∧ l.length = a+b+c+d := by
  let l := Nat.digits 4 m
  let a := l.count 0
  let b := l.count 1
  let c := l.count 2
  let d := l.count 3
  have hb : ∀ k ∈ l, k < 4 := fun k hk => Nat.digits_lt_base (by decide) hk
  have hs : l.insertionSort (· ≤ ·) = word a b c d := sort_eq_word l hb
  have hl : l.length = a+b+c+d := by
    simpa using congrArg List.length hs
  have he : encode a b c d = m := by
    unfold kaprekar at hf
    change Nat.ofDigits 4 (l.insertionSort (· ≤ ·)) -
      Nat.ofDigits 4 (l.insertionSort (· ≤ ·)).reverse = m at hf
    rw [hs] at hf
    exact hf
  generalize h : cuts (a+b+c+d) a (a+b) (a+b+c) = k
  rcases k with ⟨s,t,u⟩
  have hu : 0 < u := by
    by_contra hn
    exact hm (he.symm.trans (encode_zero a b c d s t u h (by omega)))
  obtain ⟨hst,htu,hun,_⟩ := cuts_data a b c d s t u h
  have hclass := classify_cuts a b c d
  dsimp only at hclass
  rw [h] at hclass
  refine ⟨hclass.1.mp ⟨hu, ?_⟩, he, hl⟩
  apply (matches_iff a b c d (a+b+c+d) s t u hst htu hu).mp
  have heo := encode_output a b c d s t u h hu
  have e : l = output (a+b+c+d) s t u := by
    apply Nat.ofDigits_inj_of_len_eq (by decide)
      (hl.trans (output_length _ _ _ _ hst htu hun).symm) hb (output_bound _ _ _ _ hst htu hu)
    change Nat.ofDigits 4 (Nat.digits 4 m) = _
    rw [Nat.ofDigits_digits, ← he, heo]
  rw [← e]
  exact ⟨rfl,rfl,rfl,rfl⟩


/- The two families containing all four digits share three free parameters.
   The third parameter is the excess of threes over zeros. -/

private def Parameters := Unit ⊕ (ℕ ⊕ (ℕ × (ℕ × ℕ)))

private def number : Parameters → ℕ
  | .inl _ => 0
  | .inr (.inl z) => encode 0 (z+1) (z+1) (z+1)
  | .inr (.inr (x,y,z)) => encode (x+1) (y+1+z) (y+1+z) (x+1+z)

private def weight : Parameters → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun z => 3 + 3*z)
    (fun p => 4 + (2*p.1 + (2*p.2.1 + 3*p.2.2))))

private lemma encoded_numDigits (a b c d : ℕ) (h : classified a b c d) :
    numDigits (encode a b c d) = a+b+c+d := by
  obtain ⟨hm,_,hl,_⟩ := encoded_fixed a b c d h
  exact (if_neg hm).trans hl

private lemma number_spec (p : Parameters) :
    numDigits (number p) = weight p ∧ kaprekar (number p) = number p := by
  rcases p with _ | z | ⟨x,y,z⟩
  · exact ⟨rfl,rfl⟩
  · have h : classified 0 (z+1) (z+1) (z+1) := by unfold classified; omega
    change numDigits (encode 0 (z+1) (z+1) (z+1)) = 3 + 3*z ∧ _
    refine ⟨?_, (encoded_fixed _ _ _ _ h).2.2.2⟩
    rw [encoded_numDigits _ _ _ _ h]
    omega
  · have h : classified (x+1) (y+1+z) (y+1+z) (x+1+z) := by unfold classified; omega
    change numDigits (encode (x+1) (y+1+z) (y+1+z) (x+1+z)) = 4+(2*x+(2*y+3*z)) ∧ _
    refine ⟨?_, (encoded_fixed _ _ _ _ h).2.2.2⟩
    rw [encoded_numDigits _ _ _ _ h]
    omega

private def recover (m : ℕ) : Parameters :=
  if m = 0 then .inl ()
  else
    let l := Nat.digits 4 m
    if l.count 0 = 0 then .inr (.inl (l.count 1-1))
    else
      let z := l.count 3 - l.count 0
      .inr (.inr (l.count 0-1, l.count 1-z-1, z))

private lemma recover_number : Function.LeftInverse recover number := by
  rintro (_ | z | ⟨x,y,z⟩)
  · rfl
  · have hc : classified 0 (z+1) (z+1) (z+1) := by unfold classified; omega
    obtain ⟨hm,hcount,_,_⟩ := encoded_fixed _ _ _ _ hc
    obtain ⟨hc₀,hc₁,_,_⟩ := hcount
    have h₀ : (Nat.digits 4 (encode 0 (z+1) (z+1) (z+1))).count 0 = 0 := by omega
    have h₁ : (Nat.digits 4 (encode 0 (z+1) (z+1) (z+1))).count 1 = z+1 := by omega
    simp [recover,number,hm,h₀,h₁]
    rfl
  · have hc : classified (x+1) (y+1+z) (y+1+z) (x+1+z) := by unfold classified; omega
    obtain ⟨hm,hcount,_,_⟩ := encoded_fixed _ _ _ _ hc
    obtain ⟨hc₀,hc₁,_,hc₃⟩ := hcount
    let l := Nat.digits 4 (encode (x+1) (y+1+z) (y+1+z) (x+1+z))
    have h₀ : l.count 0 = x+1 := by change (l.count 0 : ℤ) = _ at hc₀; omega
    have h₁ : l.count 1 = y+1+z := by change (l.count 1 : ℤ) = _ at hc₁; omega
    have h₃ : l.count 3 = x+1+z := by change (l.count 3 : ℤ) = _ at hc₃; omega
    change (if encode _ _ _ _ = 0 then Sum.inl () else
      if l.count 0 = 0 then Sum.inr (Sum.inl (l.count 1-1))
      else Sum.inr (Sum.inr (l.count 0-1,l.count 1-(l.count 3-l.count 0)-1,l.count 3-l.count 0))) = _
    simp only [if_neg hm, h₀, h₁, h₃, if_neg (show x+1 ≠ 0 by omega),
      show x+1+z-(x+1)=z by omega, show x+1-1=x by omega,
      show y+1+z-z-1=y by omega]

private lemma number_surj (m : ℕ) (hf : kaprekar m = m) :
    ∃ p, number p = m := by
  by_cases hm : m = 0
  · exact ⟨.inl (),hm.symm⟩
  · obtain ⟨hc,he,_⟩ := fixed_encoded m hm hf
    let l := Nat.digits 4 m
    let a := l.count 0
    let b := l.count 1
    let c := l.count 2
    let d := l.count 3
    change classified a b c d at hc
    change encode a b c d = m at he
    obtain ⟨hbc, hc | hc⟩ := hc
    · let z := d-a
      refine ⟨.inr (.inr (a-1,b-z-1,z)),?_⟩
      change encode (a-1+1) (b-z-1+1+z) (b-z-1+1+z) (a-1+1+z) = m
      rcases hc with ⟨ha,had,hdb⟩
      have hz : z = d-a := rfl
      rw [show a-1+1=a by omega, show b-z-1+1+z=b by omega,
        show a+z=d by omega]
      simpa [← hbc] using he
    · rcases hc with ⟨ha,hb,hbd⟩
      refine ⟨.inr (.inl (b-1)),?_⟩
      change encode 0 (b-1+1) (b-1+1) (b-1+1) = m
      rw [show b-1+1=b by omega]
      simpa [ha, ← hbc, ← hbd] using he

private def fiber {α : Type} (f : α → ℕ) (n : ℕ) := {p : α // f p = n}

/-- Each choice of parameters gives one fixed point with the specified digit length. -/
private lemma card_fiber_weight (n : ℕ) : Nat.card (fiber weight n) = a n := by
  let s := (range (4^n)).filter fun m => numDigits m = n ∧ kaprekar m = m
  have hn (p : fiber weight n) : number p.1 ∈ s := by
    obtain ⟨hd,hf⟩ := number_spec p.1
    rw [p.2] at hd
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hd,hf⟩
    by_cases hm : number p.1 = 0
    · simp [hm, pow_pos]
    · exact (Nat.digits_length_le_iff (by decide) _).mp (le_of_eq ((if_neg hm).symm.trans hd))
  let f : fiber weight n → ↥s := fun p => ⟨number p.1,hn p⟩
  have hi : Function.Injective f := by
    intro p q h
    exact Subtype.ext (recover_number.injective (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    intro m
    obtain ⟨_,hd,hf⟩ := mem_filter.mp m.2
    obtain ⟨p,hp⟩ := number_surj m.1 hf
    have hw := (number_spec p).1
    rw [hp,hd] at hw
    exact ⟨⟨p,hw.symm⟩, Subtype.ext hp⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).trans (Nat.card_eq_finsetCard s)

private noncomputable def series {α : Type} (f : α → ℕ) : PowerSeries ℤ :=
  mk fun n => (Nat.card (fiber f n) : ℤ)

private def finiteFibers {α : Type} (f : α → ℕ) : Prop := ∀ n, Finite (fiber f n)

private lemma finite_linear (k : ℕ) (hk : 0 < k) : finiteFibers (fun i => k*i) := by
  intro n
  let f : fiber (fun i => k*i) n → Fin (n+1) := fun x =>
    ⟨x.1, by have e : k * x.1 = n := x.2; nlinarith⟩
  exact Finite.of_injective f (fun x y e => Subtype.ext (congrArg Fin.val e))

private lemma finite_shift {α : Type} {f : α → ℕ} (h : finiteFibers f) (k : ℕ) :
    finiteFibers (fun x => k + f x) := by
  intro n
  let _ : Finite _ := h (n-k)
  let g : fiber (fun x => k + f x) n → fiber f (n-k) := fun x =>
    ⟨x.1, by have e : k+f x.1 = n := x.2; omega⟩
  exact Finite.of_injective g (fun x y e => Subtype.ext (congrArg (fun z : fiber f (n-k) => z.1) e))

/-- Splitting the total weight by the two component weights gives convolution. -/
private def fiber_prod_equiv {α β : Type} (f : α → ℕ) (g : β → ℕ) (n : ℕ) :
    fiber (fun x : α × β => f x.1 + g x.2) n ≃
      Σ p : ↥(Finset.HasAntidiagonal.antidiagonal n), fiber f p.1.1 × fiber g p.1.2 := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨⟨x,y⟩,h⟩
    exact ⟨⟨(f x,g y), by simpa using h⟩, ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩⟩
  · rintro ⟨⟨⟨i,j⟩,h⟩,⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨(x,y), ?_⟩
    change f x + g y = n
    rw [show f x = i from hx, show g y = j from hy]
    exact Finset.HasAntidiagonal.mem_antidiagonal.mp h
  · rintro ⟨⟨x,y⟩,h⟩
    rfl
  · rintro ⟨⟨⟨i,j⟩,h⟩,⟨x,hx⟩,⟨y,hy⟩⟩
    change f x = i at hx
    change g y = j at hy
    subst i
    subst j
    rfl

private lemma finite_prod {α β : Type} {f : α → ℕ} {g : β → ℕ}
    (hf : finiteFibers f) (hg : finiteFibers g) :
    finiteFibers (fun x : α × β => f x.1 + g x.2) := by
  intro n
  let this (p : ↥(Finset.HasAntidiagonal.antidiagonal n)) : Finite (fiber f p.1.1 × fiber g p.1.2) := by
    let _ : Finite _ := hf p.1.1
    let _ : Finite _ := hg p.1.2
    infer_instance
  exact Finite.of_equiv _ (fiber_prod_equiv f g n).symm

private lemma finite_sum {α β : Type} {f : α → ℕ} {g : β → ℕ}
    (hf : finiteFibers f) (hg : finiteFibers g) : finiteFibers (Sum.elim f g) := by
  intro n
  let _ : Finite _ := hf n
  let _ : Finite _ := hg n
  have e : fiber (Sum.elim f g) n ≃ fiber f n ⊕ fiber g n := Equiv.subtypeSum
  exact Finite.of_equiv _ e.symm

private lemma series_sum {α β : Type} {f : α → ℕ} {g : β → ℕ}
    (hf : finiteFibers f) (hg : finiteFibers g) : series (Sum.elim f g) = series f + series g := by
  ext n
  let _ : Finite _ := hf n
  let _ : Finite _ := hg n
  have e : fiber (Sum.elim f g) n ≃ fiber f n ⊕ fiber g n := Equiv.subtypeSum
  simp only [series, map_add, coeff_mk, Nat.card_congr e, Nat.card_sum, Nat.cast_add]

private lemma series_mul {α β : Type} {f : α → ℕ} {g : β → ℕ}
    (hf : finiteFibers f) (hg : finiteFibers g) :
    series (fun x : α × β => f x.1 + g x.2) = series f * series g := by
  ext n
  let this (p : ↥(Finset.HasAntidiagonal.antidiagonal n)) : Finite (fiber f p.1.1 × fiber g p.1.2) := by
    let _ : Finite _ := hf p.1.1
    let _ : Finite _ := hg p.1.2
    infer_instance
  rw [coeff_mul]
  simp only [series, coeff_mk, Nat.card_congr (fiber_prod_equiv f g n), Nat.card_sigma,
    Nat.card_prod, Nat.cast_sum, Nat.cast_mul]
  exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n)
    (fun p => (Nat.card (fiber f p.1) : ℤ) * Nat.card (fiber g p.2))

private lemma series_shift {α : Type} (f : α → ℕ) (k : ℕ) :
    series (fun x => k + f x) = X^k * series f := by
  ext n
  rw [coeff_X_pow_mul']
  by_cases h : k ≤ n
  · have e : fiber (fun x => k + f x) n ≃ fiber f (n-k) := by
      apply Equiv.subtypeEquivProp
      funext x
      exact propext (show k + f x = n ↔ f x = n-k by omega)
    simp only [series,coeff_mk,if_pos h,Nat.card_congr e]
  · have : IsEmpty (fiber (fun x => k + f x) n) :=
      ⟨fun x => h (by have e : k+f x.1=n := x.2; omega)⟩
    simp [series,h]

private lemma series_single : series (fun _ : Unit => 1) = X := by
  ext n
  rw [coeff_X]
  by_cases hn : n = 1
  · subst n
    have : Subsingleton (fiber (fun _ : Unit => 1) 1) :=
      ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
    have e : Nat.card (fiber (fun _ : Unit => 1) 1) = 1 :=
      Nat.card_of_subsingleton ⟨(),rfl⟩
    simp [series,e]
  · have : IsEmpty (fiber (fun _ : Unit => 1) n) := ⟨fun x => hn x.2.symm⟩
    simp [series,hn]

private lemma coeff_linear (k n : ℕ) (hk : 0 < k) :
    coeff n (series (fun i => k*i)) = if k ∣ n then 1 else 0 := by
  by_cases h : k ∣ n
  · obtain ⟨q,e⟩ := h
    have c : Nat.card (fiber (fun i => k*i) n) = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨⟨q,e.symm⟩,?_⟩
      intro x
      apply Subtype.ext
      exact Nat.eq_of_mul_eq_mul_left hk (x.2.trans e)
    simp [series,show k ∣ n from ⟨q,e⟩,c]
  · have : IsEmpty (fiber (fun i => k*i) n) := ⟨fun x => h ⟨x.1,x.2.symm⟩⟩
    simp [series,h]

private lemma geometric_mul (k : ℕ) (hk : 0 < k) :
    series (fun i => k*i) * (1-X^k) = 1 := by
  ext n
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_linear k _ hk, coeff_one]
  by_cases hkn : k ≤ n
  · have e : k ∣ n ↔ k ∣ n-k := by
      constructor
      · intro h
        exact Nat.dvd_sub h (dvd_refl k)
      · intro h
        simpa only [Nat.sub_add_cancel hkn] using Nat.dvd_add h (dvd_refl k)
    have hn : n ≠ 0 := by omega
    by_cases hd : k ∣ n
    · simp only [if_pos hkn, if_pos hd, if_pos (e.mp hd), sub_self, if_neg hn]
    · simp only [if_pos hkn, if_neg hd, if_neg (mt e.mpr hd), sub_self, if_neg hn]
  · by_cases hn : n = 0
    · simp [hn, Nat.ne_of_gt hk]
    · have hd : ¬ k ∣ n := fun h => hkn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
      simp [hkn,hn,hd]

private lemma series_weight :
    mk (fun n => (a n : ℤ)) =
      X + X^3 * series (fun z => 3*z) +
        X^4 * (series (fun x => 2*x) * (series (fun y => 2*y) * series (fun z => 3*z))) := by
  let f (i : ℕ) := 2*i
  let g (i : ℕ) := 3*i
  let p (x : ℕ × ℕ) := f x.1 + g x.2
  let q (x : ℕ × (ℕ × ℕ)) := f x.1 + p x.2
  have hf : finiteFibers f := finite_linear 2 (by decide)
  have hg : finiteFibers g := finite_linear 3 (by decide)
  have hp : finiteFibers p := finite_prod hf hg
  have hq : finiteFibers q := finite_prod hf hp
  have hu : finiteFibers (fun _ : Unit => 1) := fun n =>
    Finite.of_injective (fun x : fiber (fun _ : Unit => 1) n => x.1) Subtype.val_injective
  have e : mk (fun n => (a n : ℤ)) = series weight := by
    ext n
    simp [series, card_fiber_weight]
  rw [e]
  change series (Sum.elim (fun _ : Unit => 1)
    (Sum.elim (fun z => 3 + g z) (fun x => 4 + q x))) = _
  rw [series_sum hu (finite_sum (finite_shift hg 3) (finite_shift hq 4)),
    series_sum (finite_shift hg 3) (finite_shift hq 4), series_single,
    series_shift g 3, series_shift q 4]
  rw [show series q = series f * series p from series_mul hf hp,
    show series p = series f * series g from series_mul hf hg]
  exact (add_assoc _ _ _).symm

private lemma generating :
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1) ^ 2 * (X ^ 2 + X + 1)) =
      (X * (X ^ 7 - X ^ 6 - 2 * X ^ 5 + X ^ 4 + X ^ 2 - 1) : PowerSeries ℤ) := by
  rw [series_weight]
  have h₂ := geometric_mul 2 (by decide)
  have h₃ := geometric_mul 3 (by decide)
  let t : PowerSeries ℤ := X
  let u : PowerSeries ℤ := series (fun x => 2*x)
  let v : PowerSeries ℤ := series (fun x => 3*x)
  change (t + t^3*v + t^4*(u*(u*v))) * ((t-1)^3*(t+1)^2*(t^2+t+1)) = _
  change u * (1-t^2) = 1 at h₂
  change v * (1-t^3) = 1 at h₃
  change _ = t * (t^7-t^6-2*t^5+t^4+t^2-1)
  calc
    _ = -(t*(1-t^2)^2*(1-t^3) + t^3*(1-t^2)^2*(v*(1-t^3)) +
        t^4*(u*(1-t^2))^2*(v*(1-t^3))) := by ring
    _ = _ := by rw [h₂,h₃]; ring

private lemma recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 2*a (n-2) + a (n-3) - a (n-4) - 2*a (n-5) + a (n-7) := by
  let S := mk (fun n => (a n : ℤ))
  let t : PowerSeries ℤ := X
  have hD : (t-1)^3*(t+1)^2*(t^2+t+1) =
      t^2 + t^2 + t^3 - t^4 - t^5 - t^5 + t^7 - 1 := by ring
  have hN : t*(t^7-t^6-2*t^5+t^4+t^2-1) =
      t^8-t^7-t^6-t^6+t^5+t^3-t := by ring
  have h := generating
  change S * ((t-1)^3*(t+1)^2*(t^2+t+1)) = t*(t^7-t^6-2*t^5+t^4+t^2-1) at h
  rw [hD,hN] at h
  unfold t at h
  have e := congrArg (coeff n) h
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_X_pow,
    coeff_X, show ¬ n=8 by omega, show ¬ n=7 by omega, show ¬ n=6 by omega,
    show ¬ n=5 by omega, show ¬ n=3 by omega, show ¬ n=1 by omega,
    show 2≤n by omega, show 3≤n by omega, show 4≤n by omega,
    show 5≤n by omega, show 7≤n by omega, if_true, if_false] at e
  simp only [S,coeff_mk] at e
  omega

end Proof_S_oeis_a165027

theorem OMA.solution : type_of% @OMA.S_oeis_a165027.main := by
  exact ⟨Proof_S_oeis_a165027.recurrence, Proof_S_oeis_a165027.generating⟩
