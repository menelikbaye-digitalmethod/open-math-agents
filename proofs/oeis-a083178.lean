import OMAStatements.S_oeis_a083178

/-! Exact product-maximizing decimal numerals. Positive digit products give the
finite bound m < 10^(digitSum m), so the supremum is an attained largest maximizer.
Local replacements exclude digits > = 5, then1, then4 (22 ties product and is larger).
The canonical numeral has at mosttwo low-end2s and the remaining digits3.
Its exact three-step geometric law gives Barker's requested recurrence. -/
namespace A083178Proof

def digitSum (m : ℕ) : ℕ := (Nat.digits 10 m).sum
def digitProd (m : ℕ) : ℕ := (Nat.digits 10 m).prod
def IsMaxProd (n m : ℕ) : Prop := digitSum m = n ∧ ∀ m', digitSum m' = n → digitProd m' ≤ digitProd m
noncomputable def a (n : ℕ) : ℕ := sSup {m : ℕ | IsMaxProd n m}
def Valid (l : List ℕ) : Prop := ∀ d ∈ l, 0 < d ∧ d < 10
def value (l : List ℕ) : ℕ := Nat.ofDigits 10 l

def Best (n m : ℕ) : Prop := IsMaxProd n m ∧ ∀ m', IsMaxProd n m' → m' ≤ m

lemma digits_value {l : List ℕ} (hl : Valid l) : Nat.digits 10 (value l) = l := by
  apply Nat.digits_ofDigits 10 (by decide) l (fun d hd => (hl d hd).2)
  intro hn
  exact (hl _ (List.getLast_mem hn)).1.ne'

lemma value_sum {l : List ℕ} (hl : Valid l) : digitSum (value l) = l.sum := by
  rw [digitSum, digits_value hl]
lemma value_prod {l : List ℕ} (hl : Valid l) : digitProd (value l) = l.prod := by
  rw [digitProd, digits_value hl]

lemma valid_prod_pos {l : List ℕ} (hl : Valid l) : 0 < l.prod := by
  apply Nat.pos_of_ne_zero
  intro h
  have hm := List.prod_eq_zero_iff.mp h
  have := (hl 0 hm).1
  omega

lemma digits_valid {m : ℕ} (hm : 0 < digitProd m) : Valid (Nat.digits 10 m) := by
  intro d hd
  refine ⟨?_, Nat.digits_lt_base (by decide) hd⟩
  by_contra h
  have hz : d = 0 := by omega
  subst d
  have he : digitProd m = 0 := List.prod_eq_zero_iff.mpr hd
  omega

lemma value_bound {l : List ℕ} (hl : Valid l) : value l < 10^l.length :=
  Nat.ofDigits_lt_base_pow_length (by decide) (fun d hd => (hl d hd).2)

lemma bound_of_prod_pos {m : ℕ} (hm : 0 < digitProd m) : m < 10^(digitSum m) := by
  have hl := digits_valid hm
  have hlen : (Nat.digits 10 m).length ≤ digitSum m :=
    List.length_le_sum_of_one_le _ (fun d hd => (hl d hd).1)
  exact (Nat.lt_base_pow_length_digits (by decide : 1 < 10)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 10) hlen)

lemma ones_valid (n : ℕ) : Valid (List.replicate n 1) := by
  intro d hd
  have : d = 1 := (List.mem_replicate.mp hd).2
  subst d
  decide

lemma exists_best (n : ℕ) : ∃ m, Best n m := by
  classical
  let q := 10^n
  let F := (Finset.range q).filter (fun m => digitSum m = n)
  let o := value (List.replicate n 1)
  have hos : digitSum o = n := by simpa [o] using value_sum (ones_valid n)
  have hop : digitProd o = 1 := by simpa [o] using value_prod (ones_valid n)
  have hob : o < q := by simpa [o, q] using value_bound (ones_valid n)
  have hoF : o ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hob, hos⟩
  obtain ⟨m, hm, hscore⟩ := Finset.exists_max_image F (fun m => digitProd m*q+m) ⟨o, hoF⟩
  have hmb : m < q := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  have hms : digitSum m = n := (Finset.mem_filter.mp hm).2
  have hmp : 0 < digitProd m := by
    have hs := hscore o hoF
    rw [hop] at hs
    by_contra hh
    have hz : digitProd m = 0 := by omega
    rw [hz] at hs
    omega
  have hmMax : IsMaxProd n m := by
    refine ⟨hms, ?_⟩
    intro x hxs
    by_cases hx : digitProd x = 0
    · simp [hx]
    have hxb : x < q := by simpa [hxs, q] using bound_of_prod_pos (Nat.pos_of_ne_zero hx)
    have hxF : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxb, hxs⟩
    have hs := hscore x hxF
    by_contra hh
    have hprod : (digitProd m+1)*q ≤ digitProd x*q := Nat.mul_le_mul_right q (by omega)
    nlinarith
  refine ⟨m, hmMax, ?_⟩
  intro x hx
  have hxp : 0 < digitProd x := lt_of_lt_of_le hmp (hx.2 m hms)
  have hxb : x < q := by simpa [hx.1, q] using bound_of_prod_pos hxp
  have hxF : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxb, hx.1⟩
  have he : digitProd x = digitProd m := Nat.le_antisymm (hmMax.2 x hx.1) (hx.2 m hms)
  have hs := hscore x hxF
  rw [he] at hs
  omega

lemma a_best (n : ℕ) : Best n (a n) := by
  obtain ⟨m, hm⟩ := exists_best n
  have hg : IsGreatest {x : ℕ | IsMaxProd n x} m := ⟨hm.1, hm.2⟩
  have he : a n = m := hg.csSup_eq
  rwa [he]
end A083178Proof
namespace A083178Proof

def Optimal (l : List ℕ) : Prop := Valid l ∧ ∀ w, Valid w → w.sum = l.sum → w.prod ≤ l.prod
def GreatestWord (l : List ℕ) : Prop := Optimal l ∧ ∀ w, Valid w → w.sum = l.sum → w.prod = l.prod → value w ≤ value l

lemma Valid.append {u v : List ℕ} (hu : Valid u) (hv : Valid v) : Valid (u++v) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (hu d) (hv d)
lemma Valid.cons {v : List ℕ} {d : ℕ} (hd : 0 < d ∧ d < 10) (hv : Valid v) : Valid (d::v) := by
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · exact hd
  · exact hv e he
lemma Valid.left {u v : List ℕ} (h : Valid (u++v)) : Valid u := fun d hd => h d (List.mem_append_left _ hd)
lemma Valid.right {u v : List ℕ} (h : Valid (u++v)) : Valid v := fun d hd => h d (List.mem_append_right _ hd)
lemma Valid.tail {v : List ℕ} {d : ℕ} (h : Valid (d::v)) : Valid v := fun e he => h e (List.mem_cons_of_mem _ he)

lemma best_prod_pos {n m : ℕ} (hm : Best n m) : 0 < digitProd m := by
  have hs : digitSum (value (List.replicate n 1)) = n := by simpa using value_sum (ones_valid n)
  have hp := hm.1.2 _ hs
  rw [value_prod (ones_valid n)] at hp
  have hh : 1 ≤ digitProd m := by simpa using hp
  omega

lemma best_word {n m : ℕ} (hm : Best n m) : GreatestWord (Nat.digits 10 m) := by
  have hv : Valid (Nat.digits 10 m) := digits_valid (best_prod_pos hm)
  refine ⟨⟨hv, ?_⟩, ?_⟩
  · intro w hw hs
    have hh := hm.1.2 (value w) (by rw [value_sum hw, hs]; exact hm.1.1)
    rw [value_prod hw] at hh
    exact hh
  · intro w hw hs hp
    have hmax : IsMaxProd n (value w) := by
      refine ⟨?_, ?_⟩
      · rw [value_sum hw, hs]; exact hm.1.1
      · intro x hx
        rw [value_prod hw, hp]
        exact hm.1.2 x hx
    have hh := hm.2 _ hmax
    simpa [value, Nat.ofDigits_digits] using hh

lemma Optimal.perm {l r : List ℕ} (hl : Optimal l) (hp : l.Perm r) : Optimal r := by
  refine ⟨?_, ?_⟩
  · intro d hd
    exact hl.1 d (hp.mem_iff.mpr hd)
  · intro w hw hs
    have hh := hl.2 w hw (hs.trans hp.sum_eq.symm)
    simpa only [hp.prod_eq] using hh

lemma Optimal.replace_prefix {u v : List ℕ} (h : Optimal (u++v))
    (w : List ℕ) (hw : Valid w) (hs : w.sum = u.sum) : w.prod ≤ u.prod := by
  have hv := h.1.right
  have hh := h.2 (w++v) (hw.append hv) (by simp only [List.sum_append, hs])
  simp only [List.prod_append] at hh
  exact Nat.le_of_mul_le_mul_right hh (valid_prod_pos hv)

lemma Optimal.digit_le_four {l : List ℕ} (hl : Optimal l) {d : ℕ} (hd : d ∈ l) : d ≤ 4 := by
  by_contra hh
  have hlow : 5 ≤ d := by omega
  have hhigh := (hl.1 d hd).2
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hd
  have hp : (u++d::v).Perm (d::(u++v)) := List.perm_middle
  have hr := hl.perm hp
  have hw : Valid [3, d-3] := by
    apply Valid.cons (by decide)
    apply Valid.cons (by omega)
    intro e he; simp at he
  have hs : [3, d-3].sum = ([d] : List ℕ).sum := by simp; omega
  have hineq := Optimal.replace_prefix (u:=[d]) (v:=u++v) hr [3, d-3] hw hs
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one] at hineq
  omega

lemma Optimal.no_one {l : List ℕ} (hl : Optimal l) (hn : 2 ≤ l.sum) : 1 ∉ l := by
  intro hmem
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hmem
  have hp : (u++1::v).Perm (1::(u++v)) := List.perm_middle
  have hr := hl.perm hp
  have hne : u++v ≠ [] := by
    intro he
    have hs := hp.sum_eq
    rw [he] at hs
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    omega
  cases he : u++v with
  | nil => exact hne he
  | cons d rest =>
    rw [he] at hr
    have hpos : 1 ≤ d := (hr.1 d (by simp)).1
    have hmax : d ≤ 4 := hr.digit_le_four (by simp)
    interval_cases d
    · have hh := Optimal.replace_prefix (u:=[1, 1]) (v:=rest) hr [2] (by norm_num [Valid]) (by decide)
      norm_num at hh
    · have hh := Optimal.replace_prefix (u:=[1, 2]) (v:=rest) hr [3] (by norm_num [Valid]) (by decide)
      norm_num at hh
    · have hh := Optimal.replace_prefix (u:=[1, 3]) (v:=rest) hr [2, 2] (by norm_num [Valid]) (by decide)
      norm_num at hh
    · have hh := Optimal.replace_prefix (u:=[1, 4]) (v:=rest) hr [2, 3] (by norm_num [Valid]) (by decide)
      norm_num at hh

lemma GreatestWord.no_four {l : List ℕ} (hl : GreatestWord l) : 4 ∉ l := by
  intro hd
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hd
  have hu : Valid u := hl.1.1.left
  have hv : Valid v := hl.1.1.right.tail
  have hw : Valid (u++2::2::v) := hu.append ((Valid.cons (by decide) (Valid.cons (by decide) hv)))
  have hs : (u++2::2::v).sum = (u++4::v).sum := by simp; omega
  have hp : (u++2::2::v).prod = (u++4::v).prod := by simp only [List.prod_append, List.prod_cons]; ring
  have hineq := hl.2 _ hw hs hp
  simp only [value, Nat.ofDigits_append, Nat.ofDigits_cons] at hineq
  have hpos : 0 < 10^u.length := pow_pos (by decide) _
  have hi : 4+10*Nat.ofDigits 10 v < 2+10*(2+10*Nat.ofDigits 10 v) := by omega
  have ht := Nat.mul_lt_mul_of_pos_left hi hpos
  omega

lemma GreatestWord.digits_two_three {l : List ℕ} (hl : GreatestWord l) (hn : 2 ≤ l.sum) : 
    ∀ d ∈ l, d = 2 ∨ d = 3 := by
  intro d hd
  have hlo := (hl.1.1 d hd).1
  have hhi := hl.1.digit_le_four hd
  have h1 : d ≠ 1 := by intro he; subst d; exact hl.1.no_one hn hd
  have h4 : d ≠ 4 := by intro he; subst d; exact hl.no_four hd
  omega
end A083178Proof
namespace A083178Proof

def word (b c : ℕ) : List ℕ := List.replicate b 2++List.replicate c 3
def V (b c : ℕ) : ℕ := value (word b c)

lemma word_valid (b c : ℕ) : Valid (word b c) := by
  intro d hd
  simp only [word, List.mem_append, List.mem_replicate] at hd
  rcases hd with ⟨_, rfl⟩|⟨_, rfl⟩ <;> decide
lemma word_sum (b c : ℕ) : (word b c).sum = 2*b+3*c := by
  simp [word, List.sum_replicate];ring
lemma word_prod (b c : ℕ) : (word b c).prod = 2^b*3^c := by simp [word]
lemma V_suc (b c : ℕ) : V (b+1) c = 2+10*V b c := by
  simp [V, word, List.replicate_succ, value, Nat.ofDigits_cons]
lemma V_zero_suc (c : ℕ) : V 0 (c+1) = 3+10*V 0 c := by
  simp [V, word, List.replicate_succ, value, Nat.ofDigits_cons]
lemma V_step (b c : ℕ) : V b (c+1) = 10*V b c+10^b+2 := by
  induction b with
  | zero => rw [V_zero_suc];simp only [pow_zero];omega
  | succ b ih => rw [V_suc, V_suc, ih, pow_succ];ring

lemma move_three (b : ℕ) (v : List ℕ) : 
    value (3::(List.replicate b 2++v)) ≤ value (List.replicate b 2++3::v) := by
  induction b with
  | zero => simp
  | succ b ih =>
    change 3+10*(2+10*value (List.replicate b 2++v)) ≤ 2+10*value (List.replicate b 2++3::v)
    change 3+10*value (List.replicate b 2++v) ≤ value (List.replicate b 2++3::v) at ih
    omega

lemma three_le (b c : ℕ) : 3+10*V b c ≤ V b (c+1) := by
  simpa [V, word, value, Nat.ofDigits_cons, List.replicate_succ] using move_three b (List.replicate c 3)

lemma word_bound (l : List ℕ) (hl : ∀ d ∈ l, d = 2 ∨ d = 3) : value l ≤ V (l.count 2) (l.count 3) := by
  induction l with
  | nil => simp [V, word, value, Nat.ofDigits]
  | cons d l ih =>
    have htail : ∀ e ∈ l, e = 2 ∨ e = 3 := fun e he => hl e (List.mem_cons_of_mem _ he)
    have hi := ih htail
    rcases hl d (by simp) with rfl|rfl
    · simpa [List.count_cons, V_suc, value, Nat.ofDigits_cons] using Nat.add_le_add_left (Nat.mul_le_mul_left 10 hi) 2
    · have hh : 3+10*value l ≤ 3+10*V (l.count 2) (l.count 3) := Nat.add_le_add_left (Nat.mul_le_mul_left 10 hi) 3
      have hfin := hh.trans (three_le (l.count 2) (l.count 3))
      simpa [List.count_cons, value, Nat.ofDigits_cons] using hfin

lemma perm_word (l : List ℕ) (hl : ∀ d ∈ l, d = 2 ∨ d = 3) : l.Perm (word (l.count 2) (l.count 3)) := by
  apply (List.perm_replicate_append_replicate (by decide : (2 : ℕ) ≠ 3)).mpr
  refine ⟨rfl, rfl, ?_⟩
  intro d hd
  simpa using hl d hd

lemma Optimal.two_count_le {l : List ℕ} (hl : Optimal l) (hd : ∀ d ∈ l, d = 2 ∨ d = 3) : l.count 2 ≤ 2 := by
  let b := l.count 2
  let c := l.count 3
  have hp := perm_word l hd
  have hopt : Optimal (word b c) := hl.perm hp
  by_contra hh
  have hb : 3 ≤ b := by omega
  have hs : (word (b-3) (c+2)).sum = (word b c).sum := by rw [word_sum, word_sum];omega
  have hi := hopt.2 _ (word_valid (b-3) (c+2)) hs
  rw [word_prod, word_prod] at hi
  have he2 : 2^b = 8*2^(b-3) := by
    rw [show b = b-3+3 by omega, pow_add]
    norm_num
    ring
  have he3 : 3^(c+2) = 9*3^c := by rw [pow_add];norm_num;ring
  rw [he2, he3] at hi
  have hpos : 0 < 2^(b-3)*3^c := Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
  nlinarith

lemma a_canonical (n : ℕ) (hn : 2 ≤ n) : ∃ b c : ℕ, b ≤ 2 ∧ n = 2*b+3*c ∧ a n = V b c := by
  let l := Nat.digits 10 (a n)
  have hb := a_best n
  have hg : GreatestWord l := best_word hb
  have hs : l.sum = n := hb.1.1
  have hns : 2 ≤ l.sum := by omega
  have hd := hg.digits_two_three hns
  let b := l.count 2
  let c := l.count 3
  have hp : l.Perm (word b c) := perm_word l hd
  have hsum : n = 2*b+3*c := hs.symm.trans (hp.sum_eq.trans (word_sum b c))
  have hprod : (word b c).prod = l.prod := hp.prod_eq.symm
  have hv1 : value l ≤ V b c := word_bound l hd
  have hv2 : V b c ≤ value l := hg.2 _ (word_valid b c) hp.sum_eq.symm hprod
  have he : value l = V b c := Nat.le_antisymm hv1 hv2
  refine ⟨b, c, hg.1.two_count_le hd, hsum, ?_⟩
  simpa [l, value, Nat.ofDigits_digits] using he
end A083178Proof
namespace A083178Proof

lemma canonical_shift (n b c : ℕ) (hn : 2 ≤ n) (hb : b ≤ 2) (hs : n = 2*b+3*c) (k : ℕ) : 
    a (n+3*k) = V b (c+k) := by
  obtain ⟨b', c', hb', hs', ha'⟩ := a_canonical (n+3*k) (by omega)
  have heB : b' = b := by omega
  have heC : c' = c+k := by omega
  simpa only [heB, heC] using ha'

lemma main_proof : ∀ n : ℕ, 10 < n → 
    (a n : ℤ) = 10*(a (n-3) : ℤ)+(a (n-6) : ℤ)-10*(a (n-9) : ℤ) := by
  intro n hn
  let N := n-9
  have hN : 2 ≤ N := by dsimp [N];omega
  obtain ⟨b, c, hb, hs, ha⟩ := a_canonical N hN
  have h1 : a (N+3) = V b (c+1) := by simpa using canonical_shift N b c hN hb hs 1
  have h3 : a (N+9) = V b (c+3) := by simpa using canonical_shift N b c hN hb hs 3
  have he : n = N+9 := by dsimp [N];omega
  rw [he, show N+9-3 = N+6 by omega, show N+9-6 = N+3 by omega, show N+9-9 = N by omega]
  have h2 : a (N+6) = V b (c+2) := by simpa using canonical_shift N b c hN hb hs 2
  rw [h3, h2, h1, ha]
  have hv0 := congrArg (fun z : ℕ => (z : ℤ)) (V_step b c)
  have hv2 := congrArg (fun z : ℕ => (z : ℤ)) (V_step b (c+2))
  rw [show c+2+1 = c+3 by omega] at hv2
  push_cast at hv0 hv2
  linear_combination hv2-hv0
end A083178Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a083178.main := A083178Proof.main_proof
