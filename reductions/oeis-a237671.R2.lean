import OMAStatements.S_oeis_a237671

-- Credit: @Rainbows4Blood

namespace OMA.R_oeis_a237671_R2

open OMA.S_oeis_a237671

private theorem sort_pad (xs : List ℕ) (k : ℕ) :
    (xs ++ List.replicate k 0).insertionSort (fun x y : ℕ => y ≤ x) =
      xs.insertionSort (fun x y : ℕ => y ≤ x) ++ List.replicate k 0 := by
  apply List.Perm.eq_of_pairwise' (r := (fun x y : ℕ => y ≤ x))
  · exact List.pairwise_insertionSort _ _
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_insertionSort _ _, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (by simp)
    · intro a _ c hc
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc
      exact Nat.zero_le _
  · exact (List.perm_insertionSort _ _).trans ((List.perm_insertionSort (fun x y : ℕ => y ≤ x) xs).append_right _).symm

private theorem padded_sort (B M x : ℕ) :
    Nat.ofDigits B ((Nat.digitsAppend B M x).insertionSort (fun x y : ℕ => y ≤ x)) = sortDigits B x := by
  simp [Nat.digitsAppend, sort_pad, sortDigits]

private theorem sort_fixed (B : ℕ) (hB : 2 ≤ B) (x : ℕ) :
    sortDigits B (sortDigits B x) = sortDigits B x := by
  let ds := (Nat.digits B x).insertionSort (fun x y : ℕ => y ≤ x)
  have hds : ∀ d ∈ ds, d < B := fun d hd =>
    Nat.digits_lt_base hB ((List.mem_insertionSort (fun x y : ℕ => y ≤ x)).mp hd)
  have he : Nat.digitsAppend B ds.length (Nat.ofDigits B ds) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  change sortDigits B (Nat.ofDigits B ds) = Nat.ofDigits B ds
  rw [← padded_sort B ds.length, he, (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _).insertionSort_eq]

private theorem term_fixed (B : ℕ) (hB : 2 ≤ B) (k : ℕ) :
    sortDigits B (b B k) = b B k := by
  cases k with
  | zero => simp [b, sortDigits]
  | succ k =>
    cases k with
    | zero => simp [b, sortDigits, Nat.digits_of_lt B 1 (by decide) hB, List.insertionSort]
    | succ k => exact sort_fixed B hB _

private theorem digit_encoding (B M : ℕ) (hB : 2 ≤ B) :
    ∃ key : {x : ℕ // x < B^M} → Sym (Fin B) M, ∀ x y,
      key x = key y → sortDigits B x.val = sortDigits B y.val := by
  let key (x : {n : ℕ // n < B^M}) : Sym (Fin B) M :=
    ⟨((Nat.digitsAppend B M x.val).map (fun d => (⟨d % B, Nat.mod_lt _ (by omega)⟩ : Fin B)) : List (Fin B)),
      by simp [Nat.length_digitsAppend hB M x.property]⟩
  have recover (x : {n : ℕ // n < B^M}) :
      Multiset.map Fin.val (key x).val = (Nat.digitsAppend B M x.val : List ℕ) := by
    change ((List.map Fin.val ((Nat.digitsAppend B M x.val).map _) : List ℕ) : Multiset ℕ) = _
    apply congrArg (fun ds : List ℕ => (ds : Multiset ℕ))
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (Nat.digitsAppend B M x.val)]
    apply List.map_congr_left
    intro d hd
    exact Nat.mod_eq_of_lt (Nat.lt_of_mem_digitsAppend hB M d hd)
  refine ⟨key, ?_⟩
  intro x y he
  have hm := congrArg (fun s : Sym (Fin B) M => Multiset.map Fin.val s.val) he
  rw [recover, recover] at hm
  have hp := Multiset.coe_eq_coe.mp hm
  rw [← padded_sort B M x, ← padded_sort B M y]
  apply congrArg (Nat.ofDigits B)
  exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _)
    (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _)
    (((List.perm_insertionSort (fun x y : ℕ => y ≤ x) _).trans hp).trans (List.perm_insertionSort (fun x y : ℕ => y ≤ x) _).symm)

private theorem repeat_tail (B i j : ℕ) (hi : b B i = b B j)
    (hi' : b B (i+1) = b B (j+1)) (t : ℕ) : b B (i+t) = b B (j+t) := by
  induction t using Nat.twoStepInduction with
  | zero => simpa using hi
  | one => exact hi'
  | more t ht ht' =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, b, b, ht]
    rw [Nat.add_assoc, Nat.add_assoc, ht']

/-- If the first C+2 terms fit in M digits, then they already include the beginning of
a periodic tail. C counts ordered pairs of multisets of M padded base-B digits. -/
theorem periodic_of_sorted_prefix (B M : ℕ) (hB : 2 ≤ B)
    (h : ∀ k ≤ ((B+M-1).choose M)^2+1, b B k < B^M) :
    ∃ N p : ℕ, 0 < p ∧ N+p ≤ ((B+M-1).choose M)^2 ∧
      ∀ k, N ≤ k → b B (k+p) = b B k := by
  classical
  let C := ((B+M-1).choose M)^2
  obtain ⟨encode, hinj⟩ := digit_encoding B M hB
  let key (k : ℕ) (hk : k ≤ C+1) := encode ⟨b B k, h k hk⟩
  let pair (i : Fin (C+1)) := (key i.val (by omega), key (i.val+1) (by omega))
  have hc : Fintype.card (Sym (Fin B) M × Sym (Fin B) M) < Fintype.card (Fin (C+1)) := by
    simp [Fintype.card_prod, Sym.card_sym_eq_choose, C, pow_two]
  obtain ⟨i,j,hn,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt pair hc
  have extract (u v : Fin (C+1)) (huv : u < v) (he : pair u = pair v) :
      ∃ N p : ℕ, 0 < p ∧ N+p ≤ C ∧ ∀ k, N ≤ k → b B (k+p) = b B k := by
    have e0 := congrArg Prod.fst he
    have e1 := congrArg Prod.snd he
    have a := hinj ⟨b B u.val, h _ (by change ↑u ≤ C+1; omega)⟩
      ⟨b B v.val, h _ (by change ↑v ≤ C+1; omega)⟩ e0
    have a' := hinj ⟨b B (u.val+1), h _ (by change ↑u+1 ≤ C+1; omega)⟩
      ⟨b B (v.val+1), h _ (by change ↑v+1 ≤ C+1; omega)⟩ e1
    simp only [term_fixed B hB] at a a'
    have huv' : u.val < v.val := huv
    refine ⟨u.val, v.val-u.val, by omega, by omega, ?_⟩
    intro k hk
    have hh := repeat_tail B u.val v.val a a' (k-u.val)
    rwa [show u.val+(k-u.val) = k by omega,
      show v.val+(k-u.val) = k+(v.val-u.val) by omega, eq_comm] at hh
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact extract i j hlt hij
  · exact extract j i hgt hij.symm

private theorem pad_value (B m s : ℕ) :
    Nat.ofDigits B (Nat.digitsAppend B m s) = s := by
  simp [Nat.digitsAppend, Nat.ofDigits_digits]

private theorem sort_value (B : ℕ) (hB : 2 ≤ B) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < B) :
    sortDigits B (Nat.ofDigits B ds) = Nat.ofDigits B (ds.insertionSort (fun x y : ℕ => y ≤ x)) := by
  rw [← padded_sort B ds.length, (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hd⟩]

private theorem sort_perm {xs ys : List ℕ} (h : xs.Perm ys) :
    xs.insertionSort (fun x y : ℕ => y ≤ x) = ys.insertionSort (fun x y : ℕ => y ≤ x) :=
  List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _)
    (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _)
    (((List.perm_insertionSort (fun x y : ℕ => y ≤ x) _).trans h).trans (List.perm_insertionSort (fun x y : ℕ => y ≤ x) _).symm)

private theorem sort_lt_pow (B m x : ℕ) (hB : 2 ≤ B) (hx : x < B^m) :
    sortDigits B x < B^m := by
  rw [← padded_sort B m]
  have hl : ((Nat.digitsAppend B m x).insertionSort (fun x y : ℕ => y ≤ x)).length = m := by
    simp [Nat.length_digitsAppend hB m hx]
  have hbound := Nat.ofDigits_lt_base_pow_length (b := B) (l := (Nat.digitsAppend B m x).insertionSort (fun x y : ℕ => y ≤ x)) hB
    (fun d hd => Nat.lt_of_mem_digitsAppend hB m d ((List.mem_insertionSort (fun x y : ℕ => y ≤ x)).mp hd))
  rwa [hl] at hbound

/-- Below this threshold a carry that adds a leading 1 also puts a zero immediately
after it. Sorting deletes that zero, so there is no extra digit. -/
private theorem record_threshold (B m s : ℕ) (hB : 2 ≤ B)
    (hs : s < B^(m+1) + B^m) : sortDigits B s < B^(m+1) := by
  by_cases hlo : s < B^(m+1)
  · exact sort_lt_pow B _ _ hB hlo
  let ds := Nat.digitsAppend B m (s-B^(m+1))
  have hlen : ds.length = m := Nat.length_digitsAppend hB m (by omega)
  have hv : Nat.ofDigits B (ds ++ [0,1]) = s := by
    rw [Nat.ofDigits_append, hlen, pad_value, Nat.ofDigits_cons, Nat.ofDigits_singleton,
      Nat.zero_add, Nat.mul_one, ← pow_succ]
    omega
  have hd : ∀ d ∈ ds, d < B := Nat.lt_of_mem_digitsAppend hB m
  have hperm : (ds ++ [0,1]).Perm ((1::ds) ++ [0]) := by
    have h := List.perm_middle (l₁ := ds ++ [0]) (l₂ := []) (a := 1)
    rw [List.append_nil] at h
    change ((ds ++ [0]) ++ [1]).Perm (1 :: (ds ++ [0])) at h
    rw [List.append_assoc] at h
    exact h
  rw [← hv, sort_value B hB _ (by
    intro d h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ht | rfl | rfl
    · exact hd _ ht
    · omega
    · omega),
    sort_perm hperm]
  change Nat.ofDigits B (((1::ds) ++ List.replicate 1 0).insertionSort (fun x y : ℕ => y ≤ x)) < _
  rw [sort_pad, Nat.ofDigits_append_replicate_zero]
  have he := Nat.ofDigits_lt_base_pow_length (b := B) (l := (1::ds).insertionSort (fun x y : ℕ => y ≤ x)) hB
    (by simpa using ⟨show 1 < B by omega, hd⟩)
  simpa only [List.length_insertionSort, List.length_cons, hlen] using he

private theorem max_word_value (B n : ℕ) (hB : 2 ≤ B) :
    Nat.ofDigits B (List.replicate n (B-1)) + 1 = B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ', ← ih, Nat.mul_add, Nat.mul_one]
    omega

private theorem sorted_high_word (B m : ℕ) (hB : 2 ≤ B) (ds : List ℕ)
    (hl : ds.length = m+1) (hd : ∀ d ∈ ds, d < B) (hs : ds.Pairwise (fun x y : ℕ => y ≤ x))
    (hhi : (B-1)*B^m ≤ Nat.ofDigits B ds) : ds = List.replicate (m+1) (B-1) := by
  induction ds using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton pre d _ =>
    have hl' : pre.length = m := by simpa using hl
    have hd' : ∀ e ∈ pre, e < B := fun e he => hd e (by simp [he])
    have hp := Nat.ofDigits_lt_base_pow_length hB hd'
    rw [hl'] at hp
    have hdB := hd d (by simp)
    rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hl', Nat.mul_comm (B^m)] at hhi
    have hdmax : d = B-1 := by
      by_contra hf
      have hle : d+1 ≤ B-1 := by omega
      have hmul := Nat.mul_le_mul_right (B^m) hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    apply List.eq_replicate_iff.mpr
    refine ⟨hl, ?_⟩
    intro e he
    rcases List.mem_append.mp he with hpre | hlast
    · have hlo := (List.pairwise_append.mp hs).2.2 e hpre d (by simp)
      change d ≤ e at hlo
      specialize hd' e hpre
      omega
    · simpa using (List.mem_singleton.mp hlast).trans hdmax

private theorem high_fixed (B m x : ℕ) (hB : 2 ≤ B) (hx : x < B^(m+1))
    (hf : sortDigits B x = x) (hh : (B-1)*B^m ≤ x) : x+1=B^(m+1) := by
  let ds := (Nat.digitsAppend B (m+1) x).insertionSort (fun x y : ℕ => y ≤ x)
  have hl : ds.length = m+1 := by simp [ds, Nat.length_digitsAppend hB _ hx]
  have hv : Nat.ofDigits B ds = x := (padded_sort B (m+1) x).trans hf
  have he := sorted_high_word B m hB ds hl
    (fun d hd => Nat.lt_of_mem_digitsAppend hB _ d ((List.mem_insertionSort (fun x y : ℕ => y ≤ x)).mp hd))
    (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _) (hv.symm ▸ hh)
  rw [← hv, he]
  exact max_word_value B _ hB

private theorem perm_of_sort_value {B : ℕ} (hB : 2 ≤ B) {ds ys : List ℕ}
    (hlen : ds.length = ys.length)
    (hd : ∀ d ∈ ds, d < B) (hy : ∀ d ∈ ys, d < B)
    (hv : sortDigits B (Nat.ofDigits B ds) = Nat.ofDigits B ys) :
    ds.Perm ys := by
  rw [sort_value B hB ds hd] at hv
  have he := Nat.ofDigits_inj_of_len_eq hB ((List.length_insertionSort (fun x y : ℕ => y ≤ x) ds).trans hlen)
    (fun d hh => hd d ((List.mem_insertionSort (fun x y : ℕ => y ≤ x)).mp hh)) hy hv
  exact he ▸ (List.perm_insertionSort (fun x y : ℕ => y ≤ x) ds).symm

/-- A sorted sum giving M maximal digits must already have been that repdigit, if its
operands fit in M digits. An overflowing sum has a leading 1 which survives sorting. -/
private theorem input_of_max (B n s : ℕ) (hB : 3 ≤ B) (hs : s < 2 * B^n)
    (hr : sortDigits B s + 1 = B^n) : s + 1 = B^n := by
  have h2 : 2 ≤ B := by omega
  let ys := List.replicate n (B-1)
  have hy : ∀ d ∈ ys, d < B := by
    intro d hd
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd
    omega
  have hyval : Nat.ofDigits B ys + 1 = B^n := max_word_value B n h2
  have hsv : sortDigits B s = Nat.ofDigits B ys := by omega
  by_cases hlo : s < B^n
  · let ds := Nat.digitsAppend B n s
    have he := perm_of_sort_value h2 (ds := ds) (ys := ys)
      (by simp [ds, ys, Nat.length_digitsAppend h2 _ hlo])
      (Nat.lt_of_mem_digitsAppend h2 _) hy (by simpa [ds, pad_value] using hsv)
    have hds : ds = ys := List.eq_replicate_iff.mpr
      ⟨Nat.length_digitsAppend h2 n hlo, fun d hd => (List.mem_replicate.mp (he.mem_iff.mp hd)).2⟩
    have hv : Nat.ofDigits B ds = s := pad_value B n s
    rw [← hv, hds]
    exact hyval
  · let ds := Nat.digitsAppend B n (s-B^n)
    have hlen : ds.length = n := Nat.length_digitsAppend h2 n (by omega)
    have hv : Nat.ofDigits B (ds ++ [1]) = s := by
      rw [Nat.ofDigits_append, hlen, pad_value, Nat.ofDigits_singleton, Nat.mul_one]
      omega
    have hd : ∀ d ∈ ds ++ [1], d < B := by
      intro d hh
      rcases List.mem_append.mp hh with h | h
      · exact Nat.lt_of_mem_digitsAppend h2 n d h
      · rw [List.mem_singleton.mp h]
        omega
    have hy' : ∀ d ∈ ys ++ [0], d < B := by
      intro d hh
      rcases List.mem_append.mp hh with h | h
      · exact hy d h
      · rw [List.mem_singleton.mp h]
        omega
    have he := perm_of_sort_value h2 (ds := ds ++ [1]) (ys := ys ++ [0])
      (by simp [hlen,ys]) hd hy' (by simpa only [hv, Nat.ofDigits_append_zero] using hsv)
    have hm : 1 ∈ ys ++ [0] := he.mem_iff.mp (by simp)
    simp [ys, List.mem_replicate] at hm
    omega

/-- In the raw sum of a word and its digitwise complement, no column carries. -/
private theorem complement_value (B : ℕ) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < B) :
    Nat.ofDigits B ds + Nat.ofDigits B (ds.map (fun d => B-1-d)) + 1 = B^ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd' := hd d (by simp)
    have ht := ih (fun x hx => hd x (by simp [hx]))
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ']
    rw [← ht, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

/-- If two sorted words sum to the all-maximal-digit word, both are constant words
of the same padded length and their repeated digits are complementary. -/
theorem complementary_words (B n x y : ℕ) (hB : 2 ≤ B) (hn : 0 < n)
    (hx : sortDigits B x=x) (hy : sortDigits B y=y) (hs : x+y+1=B^n) :
    ∃ d < B, x=Nat.ofDigits B (List.replicate n d) ∧
      y=Nat.ofDigits B (List.replicate n (B-1-d)) := by
  let xs := (Nat.digitsAppend B n x).insertionSort (fun a b : ℕ => b ≤ a)
  let ys := (Nat.digitsAppend B n y).insertionSort (fun a b : ℕ => b ≤ a)
  have hxs : xs.length = n := by simp [xs, Nat.length_digitsAppend hB n (by omega : x < B^n)]
  have hys : ys.length = n := by simp [ys, Nat.length_digitsAppend hB n (by omega : y < B^n)]
  have xval : Nat.ofDigits B xs=x := (padded_sort B n x).trans hx
  have yval : Nat.ofDigits B ys=y := (padded_sort B n y).trans hy
  have xd : ∀ d ∈ xs, d < B := fun d hh => Nat.lt_of_mem_digitsAppend hB n d
    ((List.mem_insertionSort _).mp hh)
  have yd : ∀ d ∈ ys, d < B := fun d hh => Nat.lt_of_mem_digitsAppend hB n d
    ((List.mem_insertionSort _).mp hh)
  have hcomp := complement_value B xs xd
  rw [hxs, xval] at hcomp
  have he : xs.map (fun d => B-1-d) = ys := Nat.ofDigits_inj_of_len_eq hB
    (by simp [hxs,hys]) (by
      intro d hd
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hd
      omega) yd (by omega)
  have xp : xs.Pairwise (fun a b => b ≤ a) := List.pairwise_insertionSort _ _
  have yp : ys.Pairwise (fun a b => b ≤ a) := List.pairwise_insertionSort _ _
  rw [← he, List.pairwise_map] at yp
  have hconst : ∃ d < B, xs = List.replicate n d := by
    cases hl : xs with
    | nil => simp [hl] at hxs; omega
    | cons d ds =>
      rw [hl] at xp yp xd hxs
      have hd := xd d (by simp)
      refine ⟨d,hd,List.eq_replicate_iff.mpr ⟨hxs,?_⟩⟩
      intro e hh
      rcases List.mem_cons.mp hh with rfl | ht
      · rfl
      · have h₁ := (List.pairwise_cons.mp xp).1 e ht
        have h₂ := (List.pairwise_cons.mp yp).1 e ht
        change B-1-e ≤ B-1-d at h₂
        change e ≤ d at h₁
        omega
  obtain ⟨d,hd,hconst⟩ := hconst
  refine ⟨d,hd, ?_, ?_⟩
  · rw [← hconst, xval]
  · rw [← yval, ← he, hconst, List.map_replicate]

/-- A trailing zero in the ordinary sum is lost on sorting. -/
private theorem sort_multiple (B s : ℕ) (hB : 2 ≤ B) :
    sortDigits B (B*s) = sortDigits B s := by
  by_cases h : s=0
  · simp [h]
  unfold sortDigits
  rw [Nat.digits_base_mul hB (by omega)]
  have perm : (0 :: Nat.digits B s).Perm (Nat.digits B s ++ [0]) := by
    simpa only [List.append_nil] using
      (List.perm_middle (l₁ := Nat.digits B s) (l₂ := []) (a := 0)).symm
  rw [sort_perm perm]
  change Nat.ofDigits B (((Nat.digits B s) ++ List.replicate 1 0).insertionSort _) = _
  rw [sort_pad, Nat.ofDigits_append_replicate_zero]

private theorem rep_add (B n d e : ℕ) :
    Nat.ofDigits B (List.replicate n d) + Nat.ofDigits B (List.replicate n e) =
      Nat.ofDigits B (List.replicate n (d+e)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons]
    rw [← ih]
    ring

private theorem rep_scale (B n d : ℕ) :
    Nat.ofDigits B (List.replicate n d) = d * Nat.ofDigits B (List.replicate n 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons]
    rw [ih]
    ring

private theorem rep_fixed {B : ℕ} (hB : 2 ≤ B) (n d : ℕ) (hd : d < B) :
    sortDigits B (Nat.ofDigits B (List.replicate n d)) = Nat.ofDigits B (List.replicate n d) := by
  rw [sort_value B hB _ (fun t ht => (List.mem_replicate.mp ht).2 ▸ hd)]
  rw [(List.pairwise_replicate.mpr (Or.inr (le_refl d)) :
    (List.replicate n d).Pairwise (fun a b => b ≤ a)).insertionSort_eq]

/-- Sums of equal-width constant words stay within this family up to the first
strict overshoot of the base by the repeated digits. Equality gives the repunit. -/
theorem repdigit_transition {B : ℕ} (hB : 2 ≤ B) (n d e : ℕ) (hle : d+e ≤ B) :
    ∃ f < B, sortDigits B (Nat.ofDigits B (List.replicate n d) +
      Nat.ofDigits B (List.replicate n e)) = Nat.ofDigits B (List.replicate n f) := by
  rw [rep_add]
  rcases lt_or_eq_of_le hle with h | h
  · exact ⟨d+e, h, rep_fixed hB n _ h⟩
  · refine ⟨1, by omega, ?_⟩
    rw [h, rep_scale B n B, sort_multiple B _ hB, rep_fixed hB n 1 (by omega)]

/-- Equal-width repdigits with repeated digits summing above B eventually disappear
from the specified search windows before a first exit as the digit width increases. -/
def H1 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ m₀ : ℕ, ∀ m ≥ m₀,
  ∀ k ≤ ((B + m).choose (m + 1)) ^ 2 + 1,
    (∀ j ≤ k+1, OMA.S_oeis_a237671.b B j < B^(m+1)) → ∀ d < B, ∀ e < B,
    OMA.S_oeis_a237671.b B k = Nat.ofDigits B (List.replicate (m+1) d) →
    OMA.S_oeis_a237671.b B (k+1) = Nat.ofDigits B (List.replicate (m+1) e) → d+e ≤ B

/-- In sufficiently wide windows, any potentially overflowing pair whose two words
start with digits at least two must consist of two constant words. -/
def H2 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ m₀ : ℕ, ∀ m ≥ m₀,
  ∀ k ≤ ((B + m).choose (m + 1)) ^ 2 + 1,
    (∀ j ≤ k+1, OMA.S_oeis_a237671.b B j < B^(m+1)) →
    let x := OMA.S_oeis_a237671.b B k
    let y := OMA.S_oeis_a237671.b B (k+1)
    2 * B^m ≤ x → x < B^(m+1) → 2 * B^m ≤ y → y < B^(m+1) →
      ¬ B ∣ x + y → B^(m+1)+B^m ≤ x+y →
        (∃ d < B, x = Nat.ofDigits B (List.replicate (m+1) d)) ∧
        (∃ e < B, y = Nat.ofDigits B (List.replicate (m+1) e))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237671.main := by
  intro hr hh B hB
  by_cases hb2 : B=2
  · subst B
    have a : b 2 1 = b 2 2 := by decide
    have a' : b 2 (1+1) = b 2 (2+1) := by decide
    refine ⟨1, by decide, 1, ?_⟩
    intro k hk
    have h := repeat_tail 2 1 2 a a' (k-1)
    rwa [show 1+(k-1)=k by omega, show 2+(k-1)=k+1 by omega, eq_comm] at h
  have h3 : 3 ≤ B := by omega
  obtain ⟨r, hr⟩ := hr B h3
  obtain ⟨t, hh⟩ := hh B h3
  let m := max r t
  let q := B^m
  let P := B^(m+1)
  let T := ((B+m).choose (m+1))^2+1
  have hP : P = (B-1)*q+q := by
    change B^(m+1)=(B-1)*B^m+B^m
    rw [pow_succ', ← Nat.succ_mul, show (B-1).succ = B by omega]
  have hq : 0<q := pow_pos (by omega) _
  have hbig : 2 < P := by
    have h := Nat.pow_le_pow_right (n := B) (by omega) (show 1 ≤ m+1 by omega)
    simpa [P] using (lt_of_lt_of_le (show 2 < B^1 by simpa only [pow_one] using (show 2 < B by omega)) h)
  let Rep (x : ℕ) := ∃ d < B, x=Nat.ofDigits B (List.replicate (m+1) d)
  have rep_lt {x : ℕ} (h : Rep x) : x < P := by
    obtain ⟨d, hd, rfl⟩ := h
    have bound := Nat.ofDigits_lt_base_pow_length (b := B) (l := List.replicate (m+1) d)
      hB (fun t ht => (List.mem_replicate.mp ht).2 ▸ hd)
    simpa [P] using bound
  have stay (k : ℕ) : k ≤ T →
      b B k < P ∧ b B (k+1) < P ∧
      (b B k+1=P ∨ b B (k+1)+1=P → Rep (b B k) ∧ Rep (b B (k+1))) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero =>
        simp only [b]
        exact ⟨by omega, by omega, by omega⟩
      | succ k =>
        obtain ⟨hx,hy,hm⟩ := ih k (by omega) (by omega)
        have prior (j : ℕ) (hj : j ≤ k+1) : b B j < P := by
          rcases Nat.eq_or_lt_of_le hj with rfl | hj'
          · exact hy
          · exact (ih j (by omega) (by omega)).1
        have test := hh m (Nat.le_max_right r t) k (by omega : k ≤ T) prior
        change b B (k+1) < P ∧ b B (k+2) < P ∧
          (b B (k+1)+1=P ∨ b B (k+2)+1=P → Rep (b B (k+1)) ∧ Rep (b B (k+2)))
        rw [show b B (k+2) = sortDigits B (b B (k+1) + b B k) from rfl, Nat.add_comm (b B (k+1))]
        refine ⟨hy, ?_⟩
        by_cases bothrep : Rep (b B k) ∧ Rep (b B (k+1))
        · obtain ⟨⟨d,hd,hxv⟩,⟨e,he,hyv⟩⟩ := bothrep
          have hsafe := hr m (Nat.le_max_left r t) k (by omega : k ≤ T) prior d hd e he hxv hyv
          have hz : Rep (sortDigits B (b B k + b B (k+1))) := by
            rw [hxv, hyv]
            exact repdigit_transition hB (m+1) d e hsafe
          exact ⟨rep_lt hz, fun _ => ⟨⟨e,he,hyv⟩, hz⟩⟩
        have nx : b B k+1≠P := fun h => bothrep (hm (Or.inl h))
        have ny : b B (k+1)+1≠P := fun h => bothrep (hm (Or.inr h))
        constructor
        · by_cases hdiv : B ∣ b B k + b B (k+1)
          · obtain ⟨s, hs⟩ := hdiv
            have hlt : s < P := by
              by_contra! h
              have hmul := Nat.mul_le_mul_left B h
              have hmul' := Nat.mul_le_mul_right P hB
              omega
            rw [hs, sort_multiple B s hB]
            exact sort_lt_pow B (m+1) s hB hlt
          apply record_threshold B m _ hB
          by_contra! hrec
          have both (x y : ℕ) (hs : P+q ≤ x+y) (hlt : y<P)
              (hfix : sortDigits B y=y) (hn : y+1≠P) : 2*q ≤ x := by
            by_contra! hlow
            have hhigh : (B-1)*B^m ≤ y := by change (B-1)*q ≤ y; omega
            exact hn (high_fixed B m y hB hlt hfix hhigh)
          have hlarge := both _ _ hrec hy (term_fixed B hB _) ny
          have hlarge' := both _ _ (by simpa [Nat.add_comm] using hrec :
            P+q ≤ b B (k+1) + b B k) hx (term_fixed B hB _) nx
          exact bothrep (test hlarge hx hlarge' hy hdiv hrec)
        · intro hz
          rcases hz with hy' | hz'
          · exact (ny hy').elim
          have hsum := input_of_max B (m+1) _ h3 (by change _ < 2*P; omega) hz'
          obtain ⟨d, hd, hdx, hdy⟩ := complementary_words B (m+1) _ _ hB
            (by omega) (term_fixed B hB k) (term_fixed B hB (k+1)) hsum
          exact (bothrep ⟨⟨d, hd, hdx⟩, ⟨B-1-d, by omega, hdy⟩⟩).elim
  have hprefix (k : ℕ) (hk : k ≤ ((B+(m+1)-1).choose (m+1))^2+1) : b B k < B^(m+1) :=
    (stay k (by simpa [T] using hk)).1
  obtain ⟨N,p,hp,_,h⟩ := periodic_of_sorted_prefix B (m+1) hB hprefix
  exact ⟨p,hp,N,h⟩

end OMA.R_oeis_a237671_R2
