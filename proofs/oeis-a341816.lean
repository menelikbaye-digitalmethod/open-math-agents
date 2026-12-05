import OMAStatements.S_oeis_a341816

-- Problem: A341816: Lexicographically earliest sequence of distinct positive integers such
-- that the a(n)-th digit of the concatenation appears in a(n+1) is a permutation of N+.
-- Proof: Characterize extendable prefixes via ValidPrefix (using pandigital tails for
-- extension), build the lexicographically least sequence greedily, show active future
-- constraints F(n) become monotone non-increasing once startOf(n) >= 10*n + 20, derive a
-- linear bound a(n) <= 10^(C+3)*(n+1) forcing F(n) = 0 eventually, and conclude surjectivity
-- by comparing the 9^s bound on digit-avoiding numbers against 10^s/(2*s).

namespace OMA.A341816Proof

open OMA.S_oeis_a341816

private def fromDigits (ds : List ℕ) : ℕ :=
  Nat.ofDigits 10 ds.reverse

private lemma ofDigits_lt_pow (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length := by
  induction l with
  | nil => simp
  | cons d tl ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']
    have hd : d < 10 := hl d (by simp)
    have htl : Nat.ofDigits 10 tl < 10 ^ tl.length :=
      ih fun x hx => hl x (by simp [hx])
    omega

private lemma digits_fromDigits (ds : List ℕ) (hne : ds ≠ [])
    (hhead : ds.head hne ≠ 0) (hds : ∀ d ∈ ds, d < 10) :
    digits (fromDigits ds) = ds := by
  unfold digits fromDigits
  have h1 : ∀ d ∈ ds.reverse, d < 10 := fun d hd => hds d (List.mem_reverse.mp hd)
  have h2 : ∀ h : ds.reverse ≠ [], ds.reverse.getLast h ≠ 0 := by
    intro h
    rcases List.exists_cons_of_ne_nil hne with ⟨a, tl, rfl⟩
    simp only [List.head_cons] at hhead
    simp only [List.reverse_cons, List.getLast_append_singleton]
    exact hhead
  rw [Nat.digits_ofDigits 10 (by norm_num) ds.reverse h1 h2, List.reverse_reverse]

private lemma fromDigits_pos (ds : List ℕ) (hne : ds ≠ [])
    (hhead : ds.head hne ≠ 0) (hds : ∀ d ∈ ds, d < 10) : 0 < fromDigits ds := by
  by_contra h0
  have hz : fromDigits ds = 0 := by omega
  have hd := digits_fromDigits ds hne hhead hds
  rw [hz] at hd
  exact hne (by simpa [digits] using hd.symm)

private lemma fromDigits_lt_pow (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10) :
    fromDigits ds < 10 ^ ds.length := by
  unfold fromDigits
  have h := ofDigits_lt_pow ds.reverse (fun d hd => hds d (List.mem_reverse.mp hd))
  simpa using h

private lemma digits_lt_ten {n d : ℕ} (hd : d ∈ digits n) : d < 10 := by
  unfold digits at hd
  exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)

private lemma digits_ne_nil {n : ℕ} (hn : 0 < n) : digits n ≠ [] := by
  unfold digits
  intro h
  have h0 : Nat.digits 10 n = [] := by simpa using h
  have hne := Nat.digits_ne_nil_iff_ne_zero (b := 10) (n := n)
  exact (hne.mpr (by omega)) h0

private lemma digits_head_ne_zero {n : ℕ} (hn : 0 < n) :
    (digits n).head (digits_ne_nil hn) ≠ 0 := by
  have hne_d : Nat.digits 10 n ≠ [] :=
    (Nat.digits_ne_nil_iff_ne_zero (b := 10) (n := n)).mpr (by omega)
  have hgl : (Nat.digits 10 n).getLast hne_d ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 (by omega)
  have hsplit : (Nat.digits 10 n).dropLast ++ [(Nat.digits 10 n).getLast hne_d] = Nat.digits 10 n :=
    List.dropLast_append_getLast hne_d
  have hrev : digits n = (Nat.digits 10 n).getLast hne_d :: (Nat.digits 10 n).dropLast.reverse := by
    unfold digits
    conv_lhs => rw [← hsplit]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  have hhead_eq : (digits n).head (digits_ne_nil hn) = (Nat.digits 10 n).getLast hne_d := by
    simp [hrev]
  rw [hhead_eq]
  exact hgl

private lemma digits_length_pos {n : ℕ} (hn : 0 < n) : 0 < (digits n).length := by
  unfold digits
  rw [List.length_reverse, Nat.length_digits 10 n (by norm_num) (by omega)]
  omega

private lemma digits_length_le_of_lt {n k : ℕ} (h : n < 10 ^ k) : (digits n).length ≤ k := by
  by_cases hn : n = 0
  · subst hn
    simp [digits]
  · unfold digits
    rw [List.length_reverse, Nat.length_digits 10 n (by norm_num) hn]
    have hlog : Nat.log 10 n < k := Nat.log_lt_of_lt_pow hn h
    omega

private lemma digits_length_gt_of_pow_le {n k : ℕ} (h : 10 ^ k ≤ n) : k < (digits n).length := by
  have hn : n ≠ 0 := by
    have hp : 0 < 10 ^ k := by positivity
    omega
  unfold digits
  rw [List.length_reverse, Nat.length_digits 10 n (by norm_num) hn]
  have hlog : k ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by norm_num) h
  omega

private lemma digits_length_mono {x y : ℕ} (h : x ≤ y) :
    (digits x).length ≤ (digits y).length := by
  by_cases hx : x = 0
  · subst hx
    simp [digits]
  · have hy : y ≠ 0 := by omega
    unfold digits
    rw [List.length_reverse, List.length_reverse,
      Nat.length_digits 10 x (by norm_num) hx, Nat.length_digits 10 y (by norm_num) hy]
    have hlog := Nat.log_mono_right h (b := 10)
    omega

private lemma pow_digits_length_le {n : ℕ} (hn : 0 < n) : 10 ^ (digits n).length ≤ 10 * n := by
  unfold digits
  rw [List.length_reverse, Nat.length_digits 10 n (by norm_num) (by omega), pow_succ']
  exact Nat.mul_le_mul_left 10 (Nat.pow_log_le_self 10 (by omega))

private lemma lt_pow_digits_length (n : ℕ) : n < 10 ^ (digits n).length := by
  by_cases hn : n = 0
  · subst hn
    simp [digits]
  · unfold digits
    rw [List.length_reverse, Nat.length_digits 10 n (by norm_num) hn]
    exact Nat.lt_pow_succ_log_self (by norm_num) n

private lemma mod_ten_mem_digits {n : ℕ} (hn : 0 < n) : n % 10 ∈ digits n := by
  unfold digits
  rw [List.mem_reverse, Nat.digits_def' (by norm_num) hn]
  exact List.mem_cons_self

private lemma digits_ten_mul_add {q r : ℕ} (hq : 0 < q) (hr : r < 10) :
    digits (10 * q + r) = digits q ++ [r] := by
  unfold digits
  have hpos : 0 < 10 * q + r := by omega
  rw [Nat.digits_def' (by norm_num) hpos]
  have hmod : (10 * q + r) % 10 = r := by omega
  have hdiv : (10 * q + r) / 10 = q := by omega
  rw [hmod, hdiv, List.reverse_cons]

private lemma list_get_congr {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (j : Fin l₁.length) : l₁.get j = l₂.get ⟨j.val, h ▸ j.isLt⟩ := by
  subst h
  rfl

private lemma startOf_zero (a : ℕ → ℕ) : startOf a 0 = 0 := by
  simp [startOf]

private lemma startOf_succ (a : ℕ → ℕ) (i : ℕ) :
    startOf a (i + 1) = startOf a i + (digits (a i)).length :=
  Finset.sum_range_succ _ i

private lemma startOf_strictMono {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i) :
    StrictMono (startOf a) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [startOf_succ]
  have hlen := digits_length_pos (hpos i)
  omega

private lemma startOf_mono (a : ℕ → ℕ) : Monotone (startOf a) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

private lemma digitAt_unique {a : ℕ → ℕ} {k d1 d2 : ℕ}
    (h1 : DigitAt a k d1) (h2 : DigitAt a k d2) : d1 = d2 := by
  rcases h1 with ⟨i1, j1, hk1, hd1⟩
  rcases h2 with ⟨i2, j2, hk2, hd2⟩
  have hi : i1 = i2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : startOf a (i1 + 1) ≤ startOf a i2 := startOf_mono a (by omega)
      rw [startOf_succ] at hle
      have hj1 := j1.isLt
      omega
    · have hle : startOf a (i2 + 1) ≤ startOf a i1 := startOf_mono a (by omega)
      rw [startOf_succ] at hle
      have hj2 := j2.isLt
      omega
  subst hi
  have hj : j1 = j2 := Fin.ext (by omega)
  subst hj
  rw [← hd1, hd2]

private lemma exists_digitAt {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i) (k : ℕ) :
    ∃ (i : ℕ) (j : Fin (digits (a i)).length), startOf a i + j.val = k := by
  have hsm := startOf_strictMono hpos
  have hex : ∃ i : ℕ, k < startOf a (i + 1) := by
    refine ⟨k, ?_⟩
    have hle : k + 1 ≤ startOf a (k + 1) := hsm.id_le (k + 1)
    omega
  classical
  let i := Nat.find hex
  have hlt : k < startOf a (i + 1) := Nat.find_spec hex
  have hle : startOf a i ≤ k := by
    cases hi : i with
    | zero =>
      rw [startOf_zero]
      exact Nat.zero_le k
    | succ i' =>
      have hnot : ¬ k < startOf a (i' + 1) := Nat.find_min hex (by omega)
      omega
  rw [startOf_succ] at hlt
  refine ⟨i, ⟨k - startOf a i, by omega⟩, by dsimp; omega⟩

private lemma getD_append_left : ∀ (L M : List ℕ) (i : ℕ), i < L.length →
    (L ++ M).getD i 0 = L.getD i 0
  | [], _, _, hi => by simp at hi
  | x :: xs, M, 0, _ => by simp
  | x :: xs, M, i + 1, hi => by
    simp only [List.cons_append, List.getD_cons_succ]
    exact getD_append_left xs M i (by simp at hi; omega)

private lemma getD_append_right : ∀ (L : List ℕ) (x : ℕ),
    (L ++ [x]).getD L.length 0 = x
  | [], x => by simp
  | _ :: xs, x => by
    simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
    exact getD_append_right xs x

private lemma getD_mem_of_lt : ∀ (L : List ℕ) (i : ℕ), i < L.length → L.getD i 0 ∈ L
  | [], _, hi => by simp at hi
  | x :: _, 0, _ => by simp
  | _ :: xs, i + 1, hi => by
    simp only [List.getD_cons_succ, List.mem_cons]
    exact Or.inr (getD_mem_of_lt xs i (by simp at hi; omega))

private lemma mem_iff_exists_getD : ∀ (L : List ℕ) (x : ℕ),
    x ∈ L ↔ ∃ i < L.length, L.getD i 0 = x
  | [], x => by simp
  | y :: ys, x => by
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | hmem
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨i, hi, heq⟩ := (mem_iff_exists_getD ys x).mp hmem
        exact ⟨i + 1, by simp; omega, by simpa using heq⟩
    · rintro ⟨i, hi, heq⟩
      cases i with
      | zero =>
        simp only [List.getD_cons_zero] at heq
        subst heq
        simp
      | succ i =>
        simp only [List.getD_cons_succ] at heq
        exact List.mem_cons_of_mem y ((mem_iff_exists_getD ys x).mpr ⟨i, by simp at hi; omega, heq⟩)

private lemma nodup_getD_inj : ∀ (L : List ℕ), L.Nodup →
    ∀ i < L.length, ∀ j < L.length, L.getD i 0 = L.getD j 0 → i = j
  | [], _, _, hi, _, _, _ => by simp at hi
  | x :: xs, hnd, i, hi, j, hj, heq => by
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hmem : x ∈ xs := heq ▸ getD_mem_of_lt xs j (by simp at hj; omega)
        exact False.elim (hnd.1 hmem)
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hmem : x ∈ xs := heq.symm ▸ getD_mem_of_lt xs i (by simp at hi; omega)
        exact False.elim (hnd.1 hmem)
      | succ j =>
        simp only [List.getD_cons_succ] at heq
        have := nodup_getD_inj xs hnd.2 i (by simp at hi; omega) j (by simp at hj; omega) heq
        omega

private def listStart (L : List ℕ) (i : ℕ) : ℕ :=
  (Finset.range i).sum fun j => (digits (L.getD j 0)).length

private lemma listStart_succ (L : List ℕ) (i : ℕ) :
    listStart L (i + 1) = listStart L i + (digits (L.getD i 0)).length :=
  Finset.sum_range_succ _ i

private lemma listStart_mono (L : List ℕ) : Monotone (listStart L) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

private lemma listStart_append_eq (L M : List ℕ) (i : ℕ) (hi : i ≤ L.length) :
    listStart (L ++ M) i = listStart L i := by
  unfold listStart
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjl : j < L.length := lt_of_lt_of_le (Finset.mem_range.mp hj) hi
  rw [getD_append_left L M j hjl]

private lemma listStart_eq_startOf {a : ℕ → ℕ} {L : List ℕ} {n : ℕ}
    (h : ∀ j < n, a j = L.getD j 0) (i : ℕ) (hi : i ≤ n) :
    startOf a i = listStart L i := by
  unfold startOf listStart
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)]

private def ValidPrefix (L : List ℕ) : Prop :=
  L.Nodup ∧
  (∀ x ∈ L, 0 < x) ∧
  (∀ i, i + 1 < L.length → ∀ r < L.length, ∀ j : Fin (digits (L.getD r 0)).length,
    listStart L r + j.val = L.getD i 0 - 1 →
    (digits (L.getD r 0)).get j ∈ digits (L.getD (i + 1) 0))

private lemma validPrefix_nil : ValidPrefix [] := by
  refine ⟨List.nodup_nil, ?_, ?_⟩ <;> simp

private lemma allowed_imp_validPrefix {b : ℕ → ℕ} (hb : Allowed b) (n : ℕ) :
    ValidPrefix ((List.range n).map b) := by
  rcases hb with ⟨hinj, hpos, hdig⟩
  let L := (List.range n).map b
  have hlen : L.length = n := by simp [L]
  have hget : ∀ i < n, L.getD i 0 = b i := by
    intro i hi
    simp only [L, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
  have hstart : ∀ i ≤ n, listStart L i = startOf b i := by
    intro i hi
    exact (listStart_eq_startOf (fun j hj => (hget j hj).symm) i hi).symm
  refine ⟨?_, ?_, ?_⟩
  · exact List.nodup_range.map hinj
  · intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact hpos i
  · intro i hi r hr j heq
    rw [hlen] at hi hr
    rw [hstart r (by omega), hget i (by omega)] at heq
    obtain ⟨d, hdmem, hdAt⟩ := hdig i
    have hgetr : L.getD r 0 = b r := hget r hr
    have hdg : digits (L.getD r 0) = digits (b r) := congrArg digits hgetr
    have hdAt2 : DigitAt b (b i - 1) ((digits (L.getD r 0)).get j) :=
      ⟨r, ⟨j.val, hdg ▸ j.isLt⟩, heq, (list_get_congr hdg j).symm⟩
    have hdeq : d = (digits (L.getD r 0)).get j := digitAt_unique hdAt hdAt2
    rw [← hdeq, hget (i + 1) hi]
    exact hdmem

private def allTen : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

private def panTail (len : ℕ) : ℕ :=
  fromDigits (List.replicate len 1 ++ allTen)

private lemma digits_panTail {len : ℕ} (hlen : 0 < len) :
    digits (panTail len) = List.replicate len 1 ++ allTen := by
  have hne : List.replicate len 1 ++ allTen ≠ [] := by simp [allTen]
  have hhead : (List.replicate len 1 ++ allTen).head hne ≠ 0 := by
    cases len with
    | zero => omega
    | succ len' => simp
  have hds : ∀ d ∈ List.replicate len 1 ++ allTen, d < 10 := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · have := List.eq_of_mem_replicate h1; omega
    · simp only [allTen, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact digits_fromDigits _ hne hhead hds

private lemma panTail_pos {len : ℕ} (hlen : 0 < len) : 0 < panTail len := by
  have hne : List.replicate len 1 ++ allTen ≠ [] := by simp [allTen]
  have hhead : (List.replicate len 1 ++ allTen).head hne ≠ 0 := by
    cases len with
    | zero => omega
    | succ len' => simp
  have hds : ∀ d ∈ List.replicate len 1 ++ allTen, d < 10 := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · have := List.eq_of_mem_replicate h1; omega
    · simp only [allTen, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact fromDigits_pos _ hne hhead hds

private lemma mem_digits_panTail {len d : ℕ} (hlen : 0 < len) (hd : d < 10) :
    d ∈ digits (panTail len) := by
  rw [digits_panTail hlen, List.mem_append]
  right
  simp only [allTen, List.mem_cons, List.not_mem_nil, or_false]
  omega

private lemma validPrefix_extend_allowed {L : List ℕ} (hV : ValidPrefix L) :
    ∃ b : ℕ → ℕ, Allowed b ∧ ∀ i < L.length, b i = L.getD i 0 := by
  classical
  rcases hV with ⟨hnd, hposL, hpast⟩
  let n := L.length
  let S := listStart L n
  let M := (Finset.range n).sup fun i => L.getD i 0
  let Dmax := (Finset.range n).sup fun i => (digits (L.getD i 0)).length
  let P := M + Dmax + 2
  let R := P + 10
  have hPge : 2 ≤ P := by omega
  let hasHit : Fin R → Prop := fun p =>
    p.val < P ∧ ∃ i, i + 1 < n ∧ L.getD i 0 - 1 = S + p.val
  let dFun : Fin R → ℕ := fun p =>
    if h : hasHit p then
      let i := Classical.choose h.2
      have hi1 : i + 1 < n := (Classical.choose_spec h.2).1
      (digits (L.getD (i + 1) 0)).head (digits_ne_nil (hposL _ (getD_mem_of_lt L (i + 1) hi1)))
    else if p.val < P then 1
    else p.val - P
  let ds : List ℕ := List.ofFn dFun
  have hds_len : ds.length = R := List.length_ofFn
  have hds_ne : ds ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [hds_len] at this
    simp at this
  have hds_valid : ∀ d ∈ ds, d < 10 := by
    intro d hd
    simp only [ds, List.mem_ofFn] at hd
    rcases hd with ⟨p, rfl⟩
    dsimp only [dFun]
    split_ifs with h1 h2
    · exact digits_lt_ten (List.head_mem _)
    · omega
    · omega
  have hds_head : ds.head hds_ne ≠ 0 := by
    have h0 : ds.head hds_ne = dFun ⟨0, by omega⟩ := by
      rw [List.head_eq_getElem]
      simp only [ds, List.getElem_ofFn]
    rw [h0]
    dsimp only [dFun]
    split_ifs with h1 h2
    · exact digits_head_ne_zero (hposL _ (getD_mem_of_lt L _ (Classical.choose_spec h1.2).1))
    · omega
    · omega
  let pad := fromDigits ds
  have hdigits_pad : digits pad = ds := digits_fromDigits ds hds_ne hds_head hds_valid
  have hpad_len : (digits pad).length = R := by rw [hdigits_pad, hds_len]
  have hpad_pos : 0 < pad := fromDigits_pos ds hds_ne hds_head hds_valid
  have hpad_all : ∀ d < 10, d ∈ digits pad := by
    intro d hd
    rw [hdigits_pad]
    have hmem : dFun ⟨P + d, by omega⟩ ∈ ds := by
      simp only [ds, List.mem_ofFn]
      exact ⟨⟨P + d, by omega⟩, rfl⟩
    have hval : dFun ⟨P + d, by omega⟩ = d := by
      dsimp only [dFun]
      have hnh : ¬ hasHit ⟨P + d, by omega⟩ := by
        intro h
        exact absurd h.1 (by dsimp; omega)
      rw [dif_neg hnh, if_neg (by omega)]
      omega
    rwa [hval] at hmem
  let b : ℕ → ℕ := fun i =>
    if i < n then L.getD i 0
    else if i = n then pad
    else panTail (R + (i - n))
  have hb_pref : ∀ i < n, b i = L.getD i 0 := fun i hi => if_pos hi
  have hb_n : b n = pad := by simp [b]
  have hb_gt : ∀ i, n < i → b i = panTail (R + (i - n)) := by
    intro i hi
    simp only [b, if_neg (by omega : ¬ i < n), if_neg (by omega : i ≠ n)]
  have hb_pos : ∀ i, 0 < b i := by
    intro i
    by_cases h1 : i < n
    · rw [hb_pref i h1]
      exact hposL _ (getD_mem_of_lt L i h1)
    · by_cases h2 : i = n
      · subst h2; rw [hb_n]; exact hpad_pos
      · rw [hb_gt i (by omega)]
        exact panTail_pos (by omega)
  have hb_len_lt : ∀ i < n, (digits (b i)).length ≤ Dmax := by
    intro i hi
    rw [hb_pref i hi]
    exact Finset.le_sup (f := fun j => (digits (L.getD j 0)).length) (Finset.mem_range.mpr hi)
  have hb_len_gt : ∀ i, n < i → (digits (b i)).length = R + (i - n) + 10 := by
    intro i hi
    rw [hb_gt i hi, digits_panTail (by omega), List.length_append, List.length_replicate]
    rfl
  have hb_inj : Function.Injective b := by
    intro i1 i2 heq
    by_contra hne
    have hlt_case : ∀ u v, u < v → b u = b v → False := by
      intro u v huv hbuv
      by_cases hv : v < n
      · have hu : u < n := lt_trans huv hv
        rw [hb_pref u hu, hb_pref v hv] at hbuv
        exact absurd (nodup_getD_inj L hnd u hu v hv hbuv) (by omega)
      · by_cases hvn : v = n
        · subst hvn
          have h1 := hb_len_lt u huv
          have h2 : (digits (b n)).length = R := by rw [hb_n, hpad_len]
          have hlen_eq := congrArg (fun x => (digits x).length) hbuv
          omega
        · have hvgt : n < v := by omega
          have hvlen := hb_len_gt v hvgt
          have hlen_eq := congrArg (fun x => (digits x).length) hbuv
          by_cases hu : u < n
          · have h1 := hb_len_lt u hu
            omega
          · by_cases hun : u = n
            · subst hun
              have h1 : (digits (b n)).length = R := by rw [hb_n, hpad_len]
              omega
            · have hugt : n < u := by omega
              have hulen := hb_len_gt u hugt
              omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_case i1 i2 h heq
    · exact hlt_case i2 i1 h heq.symm
  have hstart_le : ∀ i ≤ n, startOf b i = listStart L i :=
    listStart_eq_startOf hb_pref
  have hstart_n1 : startOf b (n + 1) = S + R := by
    rw [startOf_succ, hstart_le n le_rfl, hb_n, hpad_len]
  have hdig_cond : ∀ i, ∃ d ∈ digits (b (i + 1)), DigitAt b (b i - 1) d := by
    intro i
    let k := b i - 1
    obtain ⟨r, j, hk⟩ := exists_digitAt hb_pos k
    refine ⟨(digits (b r)).get j, ?_, ⟨r, j, hk, rfl⟩⟩
    by_cases hi1 : i + 1 < n
    · have hi : i < n := by omega
      have hbi_leM : L.getD i 0 ≤ M :=
        Finset.le_sup (f := fun t => L.getD t 0) (Finset.mem_range.mpr hi)
      have hk_eq : k = L.getD i 0 - 1 := by
        dsimp only [k]
        rw [hb_pref i hi]
      have hk_ltP : k < P := by omega
      have hr_le : r ≤ n := by
        by_contra hgt
        have h1 : startOf b (n + 1) ≤ startOf b r := startOf_mono b (by omega)
        rw [hstart_n1] at h1
        omega
      by_cases hr : r < n
      · have hbr := hb_pref r hr
        have hbi1 := hb_pref (i + 1) hi1
        have heq_r : listStart L r + j.val = L.getD i 0 - 1 := by
          rw [← hstart_le r (by omega), ← hk_eq]
          exact hk
        have hdg : digits (b r) = digits (L.getD r 0) := congrArg digits hbr
        rw [list_get_congr hdg j, hbi1]
        exact hpast i hi1 r hr ⟨j.val, hdg ▸ j.isLt⟩ heq_r
      · have hrn : r = n := by omega
        subst hrn
        have hSj : S + j.val = L.getD i 0 - 1 := by
          dsimp only [S]
          rw [← hstart_le n le_rfl, ← hk_eq]
          exact hk
        have hj_lt_R : j.val < R := by rw [← hpad_len, ← hb_n]; exact j.isLt
        have hbn : digits (b n) = ds := by rw [hb_n, hdigits_pad]
        have hdig_val : (digits (b n)).get j = dFun ⟨j.val, hj_lt_R⟩ := by
          rw [list_get_congr hbn j]
          simp only [ds, List.get_eq_getElem, List.getElem_ofFn]
        rw [hdig_val, hb_pref (i + 1) hi1]
        have hhit : hasHit ⟨j.val, hj_lt_R⟩ := ⟨by dsimp; omega, i, hi1, hSj.symm⟩
        dsimp only [dFun]
        rw [dif_pos hhit]
        have hchoose_spec := Classical.choose_spec hhit.2
        have hi_eq : Classical.choose hhit.2 = i := by
          have hpos_c : 0 < L.getD (Classical.choose hhit.2) 0 :=
            hposL _ (getD_mem_of_lt L _ (by omega))
          have hpos_i : 0 < L.getD i 0 := hposL _ (getD_mem_of_lt L i hi)
          have hval_eq : L.getD (Classical.choose hhit.2) 0 = L.getD i 0 := by
            have h1 := hchoose_spec.2
            dsimp at h1
            omega
          exact nodup_getD_inj L hnd _ (by omega) i hi hval_eq
        rw [← hi_eq]
        exact List.head_mem _
    · have hd10 : (digits (b r)).get j < 10 := digits_lt_ten (List.get_mem _ _)
      by_cases hi1n : i + 1 = n
      · rw [hi1n, hb_n]
        exact hpad_all _ hd10
      · rw [hb_gt (i + 1) (by omega)]
        exact mem_digits_panTail (by omega) hd10
  exact ⟨b, ⟨hb_inj, hb_pos, hdig_cond⟩, hb_pref⟩

private lemma validPrefix_snoc_of_conds {L : List ℕ} (hV : ValidPrefix L) {x : ℕ}
    (hxpos : 0 < x) (hxnot : x ∉ L)
    (hcondA : 0 < L.length → ∀ r < L.length, ∀ j : Fin (digits (L.getD r 0)).length,
      listStart L r + j.val = L.getD (L.length - 1) 0 - 1 →
      (digits (L.getD r 0)).get j ∈ digits x)
    (hcondB : ∀ i, i + 1 < L.length → ∀ j : Fin (digits x).length,
      listStart L L.length + j.val = L.getD i 0 - 1 →
      (digits x).get j ∈ digits (L.getD (i + 1) 0)) :
    ValidPrefix (L ++ [x]) := by
  rcases hV with ⟨hnd, hposL, hpast⟩
  let n := L.length
  let Lx := L ++ [x]
  have hlen : Lx.length = n + 1 := by simp [Lx, n]
  have hget_lt : ∀ i < n, Lx.getD i 0 = L.getD i 0 := fun i hi => getD_append_left L [x] i hi
  have hget_n : Lx.getD n 0 = x := getD_append_right L x
  have hstart_le : ∀ i ≤ n, listStart Lx i = listStart L i :=
    fun i hi => listStart_append_eq L [x] i hi
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton x, ?_⟩
    intro y hy z hz
    simp only [List.mem_singleton] at hz
    subst hz
    intro heq
    subst heq
    exact hxnot hy
  · intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · exact hposL y h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact hxpos
  · intro i hi r hr j heq
    rw [hlen] at hi hr
    by_cases hi1 : i + 1 < n
    · rw [hget_lt i (by omega)] at heq
      rw [hget_lt (i + 1) hi1]
      by_cases hrn : r = n
      · subst hrn
        rw [hstart_le n le_rfl] at heq
        have hdg : digits (Lx.getD n 0) = digits x := congrArg digits hget_n
        rw [list_get_congr hdg j]
        exact hcondB i hi1 ⟨j.val, hdg ▸ j.isLt⟩ heq
      · have hrlt : r < n := by omega
        rw [hstart_le r (by omega)] at heq
        have hdg : digits (Lx.getD r 0) = digits (L.getD r 0) := congrArg digits (hget_lt r hrlt)
        rw [list_get_congr hdg j]
        exact hpast i hi1 r hrlt ⟨j.val, hdg ▸ j.isLt⟩ heq
    · have hin : i + 1 = n := by omega
      have hnpos : 0 < n := by omega
      have hi_eq : i = n - 1 := by omega
      rw [hin, hget_n]
      by_cases hrn : r = n
      · subst hrn
        have hdg : digits (Lx.getD n 0) = digits x := congrArg digits hget_n
        rw [list_get_congr hdg j]
        exact List.get_mem _ _
      · have hrlt : r < n := by omega
        rw [hstart_le r (by omega), hget_lt i (by omega), hi_eq] at heq
        have hdg : digits (Lx.getD r 0) = digits (L.getD r 0) := congrArg digits (hget_lt r hrlt)
        rw [list_get_congr hdg j]
        exact hcondA hnpos r hrlt ⟨j.val, hdg ▸ j.isLt⟩ heq

private noncomputable def pref : ℕ → List ℕ
  | 0 => []
  | n + 1 => pref n ++ [sInf {x : ℕ | ValidPrefix (pref n ++ [x])}]

private noncomputable def aSeq (n : ℕ) : ℕ :=
  sInf {x : ℕ | ValidPrefix (pref n ++ [x])}

private lemma pref_succ (n : ℕ) : pref (n + 1) = pref n ++ [aSeq n] := rfl

private lemma pref_length (n : ℕ) : (pref n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pref_succ, ih]

private lemma pref_getD (n i : ℕ) (hi : i < n) : (pref n).getD i 0 = aSeq i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pref_succ]
    by_cases hlt : i < n
    · rw [getD_append_left (pref n) [aSeq n] i (by rw [pref_length]; exact hlt)]
      exact ih hlt
    · have heq : i = n := by omega
      subst heq
      have hlen : (pref i).length = i := pref_length i
      exact (congrArg (fun k => (pref i ++ [aSeq i]).getD k 0) hlen.symm).trans
        (getD_append_right (pref i) (aSeq i))

private lemma pref_eq_map_range (n : ℕ) : pref n = (List.range n).map aSeq := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pref_succ, ih, List.range_succ, List.map_append, List.map_singleton]

private lemma pref_valid (n : ℕ) : ValidPrefix (pref n) := by
  induction n with
  | zero => exact validPrefix_nil
  | succ n ih =>
    rw [pref_succ]
    have hne : {x : ℕ | ValidPrefix (pref n ++ [x])}.Nonempty := by
      obtain ⟨b, hb, hpref⟩ := validPrefix_extend_allowed ih
      refine ⟨b n, ?_⟩
      change ValidPrefix (pref n ++ [b n])
      have hVn1 := allowed_imp_validPrefix hb (n + 1)
      have heq : (List.range (n + 1)).map b = pref n ++ [b n] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
        congr 1
        apply List.ext_getElem
        · simp [pref_length]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_range]
          have hi : i < (pref n).length := h2
          rw [hpref i hi]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [← heq]
      exact hVn1
    exact Nat.sInf_mem hne

private lemma aSeq_le_of_valid (n x : ℕ) (h : ValidPrefix (pref n ++ [x])) : aSeq n ≤ x :=
  Nat.sInf_le h

private lemma aSeq_pos (i : ℕ) : 0 < aSeq i := by
  have hV := pref_valid (i + 1)
  have hmem : aSeq i ∈ pref (i + 1) := by
    rw [pref_succ]
    simp
  exact hV.2.1 _ hmem

private lemma aSeq_inj : Function.Injective aSeq := by
  intro i j heq
  let N := max i j + 1
  have hnd := (pref_valid N).1
  have hi : i < (pref N).length := by rw [pref_length]; omega
  have hj : j < (pref N).length := by rw [pref_length]; omega
  have hget : (pref N).getD i 0 = (pref N).getD j 0 := by
    rw [pref_getD N i (by omega), pref_getD N j (by omega)]
    exact heq
  exact nodup_getD_inj (pref N) hnd i hi j hj hget

private lemma listStart_pref (n i : ℕ) (hi : i ≤ n) :
    listStart (pref n) i = startOf aSeq i :=
  (listStart_eq_startOf (fun j hj => (pref_getD n j hj).symm) i hi).symm

private lemma aSeq_allowed : Allowed aSeq := by
  refine ⟨aSeq_inj, aSeq_pos, ?_⟩
  intro i
  let k := aSeq i - 1
  obtain ⟨r, j, hk⟩ := exists_digitAt aSeq_pos k
  refine ⟨(digits (aSeq r)).get j, ?_, ⟨r, j, hk, rfl⟩⟩
  let N := max (i + 1) r + 1
  have hV := pref_valid N
  have hi1N : i + 1 < (pref N).length := by rw [pref_length]; omega
  have hrN : r < (pref N).length := by rw [pref_length]; omega
  have hgetr : (pref N).getD r 0 = aSeq r := pref_getD N r (by omega)
  have hgeti : (pref N).getD i 0 = aSeq i := pref_getD N i (by omega)
  have hgeti1 : (pref N).getD (i + 1) 0 = aSeq (i + 1) := pref_getD N (i + 1) (by omega)
  have heq : listStart (pref N) r + j.val = (pref N).getD i 0 - 1 := by
    rw [listStart_pref N r (by omega), hgeti]
    exact hk
  have hdg : digits (aSeq r) = digits ((pref N).getD r 0) := congrArg digits hgetr.symm
  rw [list_get_congr hdg j, ← hgeti1]
  exact hV.2.2 i hi1N r hrN ⟨j.val, hdg ▸ j.isLt⟩ heq

private lemma aSeq_lex_least (b : ℕ → ℕ) (hb : Allowed b) :
    aSeq = b ∨ Earlier aSeq b := by
  by_cases heq : aSeq = b
  · exact Or.inl heq
  · right
    have hne : ∃ i, aSeq i ≠ b i := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    classical
    let i := Nat.find hne
    have hdiff : aSeq i ≠ b i := Nat.find_spec hne
    have hlt_eq : ∀ j < i, aSeq j = b j := by
      intro j hj
      by_contra h
      exact Nat.find_min hne hj h
    have hVbi : ValidPrefix (pref i ++ [b i]) := by
      have hVi1 := allowed_imp_validPrefix hb (i + 1)
      have hlist : (List.range (i + 1)).map b = pref i ++ [b i] := by
        rw [List.range_succ, List.map_append, List.map_singleton, pref_eq_map_range]
        congr 1
        refine List.map_congr_left fun j hj => ?_
        exact (hlt_eq j (List.mem_range.mp hj)).symm
      rw [← hlist]
      exact hVi1
    have hle : aSeq i ≤ b i := aSeq_le_of_valid i (b i) hVbi
    exact ⟨i, hlt_eq, by omega⟩

private lemma exists_reqDigit_at_step (n : ℕ) :
    ∃ d < 10, ∀ x : ℕ, d ∈ digits x →
      0 < (pref n).length → ∀ r < (pref n).length,
        ∀ j : Fin (digits ((pref n).getD r 0)).length,
          listStart (pref n) r + j.val = (pref n).getD ((pref n).length - 1) 0 - 1 →
          (digits ((pref n).getD r 0)).get j ∈ digits x := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, by omega, fun _ _ h => by simp [pref_length] at h⟩
  · have hnpos : 0 < n := by omega
    obtain ⟨r0, j0, hk0⟩ := exists_digitAt aSeq_pos (aSeq (n - 1) - 1)
    refine ⟨(digits (aSeq r0)).get j0, digits_lt_ten (List.get_mem _ _), ?_⟩
    intro x hdx _ r hr j heq
    rw [pref_length] at hr heq
    have hgetr : (pref n).getD r 0 = aSeq r := pref_getD n r hr
    have hgetn1 : (pref n).getD (n - 1) 0 = aSeq (n - 1) := pref_getD n (n - 1) (by omega)
    rw [listStart_pref n r (by omega), hgetn1] at heq
    have hdg : digits ((pref n).getD r 0) = digits (aSeq r) := congrArg digits hgetr
    have hAt1 : DigitAt aSeq (aSeq (n - 1) - 1) ((digits (aSeq r0)).get j0) :=
      ⟨r0, j0, hk0, rfl⟩
    have hAt2 : DigitAt aSeq (aSeq (n - 1) - 1) ((digits ((pref n).getD r 0)).get j) :=
      ⟨r, ⟨j.val, hdg ▸ j.isLt⟩, heq, (list_get_congr hdg j).symm⟩
    have hdeq := digitAt_unique hAt1 hAt2
    rwa [← hdeq]

private lemma startOf_superlinear (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * n + 20 ≤ startOf aSeq n := by
  let D := 2 * C + 40
  refine ⟨2 * 10 ^ D + 20, ?_⟩
  intro n hn
  let bigSet : Finset ℕ := (Finset.range n).filter fun i => 10 ^ D ≤ aSeq i
  let smallSet : Finset ℕ := (Finset.range n).filter fun i => aSeq i < 10 ^ D
  have hsmall_card : smallSet.card ≤ 10 ^ D := by
    have hcard : smallSet.card ≤ (Finset.range (10 ^ D)).card := by
      refine Finset.card_le_card_of_injOn aSeq ?_ ?_
      · intro i hi
        simp only [smallSet, Finset.mem_coe, Finset.mem_filter] at hi
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)
      · intro i1 _ i2 _ h
        exact aSeq_inj h
    simpa using hcard
  have hsplit : bigSet.card + smallSet.card = n := by
    have hdisj : Disjoint bigSet smallSet := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      omega
    have hunion : bigSet ∪ smallSet = Finset.range n := by
      ext i
      simp only [bigSet, smallSet, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hbig_ge : n - 10 ^ D ≤ bigSet.card := by omega
  have hsum_le : (n - 10 ^ D) * (D + 1) ≤ startOf aSeq n := by
    have hsub : bigSet ⊆ Finset.range n := Finset.filter_subset _ _
    have h1 : ∑ i ∈ bigSet, (D + 1) ≤ ∑ i ∈ bigSet, (digits (aSeq i)).length := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hge := (Finset.mem_filter.mp hi).2
      have hgt := digits_length_gt_of_pow_le hge
      omega
    have h2 : ∑ i ∈ bigSet, (digits (aSeq i)).length ≤ startOf aSeq n :=
      Finset.sum_le_sum_of_subset hsub
    simp only [Finset.sum_const, smul_eq_mul] at h1
    have h3 : (n - 10 ^ D) * (D + 1) ≤ bigSet.card * (D + 1) := Nat.mul_le_mul_right _ hbig_ge
    omega
  have h2mul : 2 * (C * n + 20) ≤ 2 * ((n - 10 ^ D) * (D + 1)) := by
    have hhalf : n ≤ 2 * (n - 10 ^ D) := by omega
    have h4 : n * (D + 1) ≤ 2 * (n - 10 ^ D) * (D + 1) := Nat.mul_le_mul_right _ hhalf
    have h5 : 2 * ((n - 10 ^ D) * (D + 1)) = 2 * (n - 10 ^ D) * (D + 1) := by ring
    rw [h5]
    have h6 : 2 * (C * n + 20) ≤ n * (2 * C + 41) := by nlinarith
    have hD1 : D + 1 = 2 * C + 41 := rfl
    rw [hD1] at h4 ⊢
    omega
  omega

private noncomputable def activeSet (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun t => startOf aSeq n ≤ aSeq t - 1

private lemma activeSet_card_step {n : ℕ} (hn1 : 1 ≤ n)
    (hstart : 10 * n + 20 ≤ startOf aSeq n) :
    (activeSet (n + 1)).card ≤ (activeSet n).card := by
  by_cases hle : aSeq n ≤ 10 * n + 19
  · have hsub : activeSet (n + 1) ⊆ activeSet n := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htr, htge⟩
      have htlt : t < n + 1 := Finset.mem_range.mp htr
      have hne : t ≠ n := by
        intro heq
        rw [heq] at htge
        have hmono : startOf aSeq n ≤ startOf aSeq (n + 1) := startOf_mono aSeq (by omega)
        omega
      have hmono : startOf aSeq n ≤ startOf aSeq (n + 1) := startOf_mono aSeq (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_trans hmono htge⟩
    exact Finset.card_le_card hsub
  · have hgt : 10 * n + 19 < aSeq n := by omega
    obtain ⟨dstar, hd10, hcondA_d⟩ := exists_reqDigit_at_step n
    have hex_u : ∃ u ∈ Finset.Icc 1 (n + 1), 10 * u + dstar ∉ pref n := by
      by_contra hall
      push Not at hall
      have hcard : (Finset.Icc 1 (n + 1)).card ≤ (pref n).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun u => 10 * u + dstar) ?_ ?_
        · intro u hu
          exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hall u hu))
        · intro u1 _ u2 _ heq
          dsimp only at heq
          omega
      have htofin : (pref n).toFinset.card ≤ n := by
        have h1 := List.toFinset_card_le (pref n)
        rw [pref_length] at h1
        exact h1
      simp only [Nat.card_Icc] at hcard
      omega
    obtain ⟨u, huIcc, huNot⟩ := hex_u
    rcases Finset.mem_Icc.mp huIcc with ⟨hu1, hun1⟩
    let x := 10 * u + dstar
    have hxpos : 0 < x := by dsimp only [x]; omega
    have hxlt : x < aSeq n := by dsimp only [x]; omega
    have hdx : dstar ∈ digits x := by
      have hmod : x % 10 = dstar := by dsimp only [x]; omega
      rw [← hmod]
      exact mod_ten_mem_digits hxpos
    have hnotV : ¬ ValidPrefix (pref n ++ [x]) := by
      intro hV
      have hle_a := aSeq_le_of_valid n x hV
      omega
    have hfailB : ¬ ∀ i, i + 1 < (pref n).length → ∀ j : Fin (digits x).length,
        listStart (pref n) (pref n).length + j.val = (pref n).getD i 0 - 1 →
        (digits x).get j ∈ digits ((pref n).getD (i + 1) 0) := by
      intro hB
      exact hnotV (validPrefix_snoc_of_conds (pref_valid n) hxpos huNot (hcondA_d x hdx) hB)
    push Not at hfailB
    rcases hfailB with ⟨t, ht1, j, heq, _⟩
    rw [pref_length] at ht1 heq
    rw [listStart_pref n n le_rfl, pref_getD n t (by omega)] at heq
    have hlen_le : (digits x).length ≤ (digits (aSeq n)).length :=
      digits_length_mono (le_of_lt hxlt)
    have ht_in : t ∈ activeSet n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      omega
    have ht_out : t ∉ activeSet (n + 1) := by
      intro hmem
      have hge := (Finset.mem_filter.mp hmem).2
      rw [startOf_succ] at hge
      have hjlt := j.isLt
      omega
    have hsub : activeSet (n + 1) ⊆ insert n ((activeSet n).erase t) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsr, hsge⟩
      have hslt : s < n + 1 := Finset.mem_range.mp hsr
      by_cases hsn : s = n
      · subst hsn
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩)
        · intro hst
          subst hst
          exact ht_out hs
        · have hmono : startOf aSeq n ≤ startOf aSeq (n + 1) := startOf_mono aSeq (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_trans hmono hsge⟩
    have hcard1 := Finset.card_le_card hsub
    have hcard2 := Finset.card_insert_le n ((activeSet n).erase t)
    have hcard3 : ((activeSet n).erase t).card + 1 = (activeSet n).card :=
      Finset.card_erase_add_one ht_in
    omega

private lemma aSeq_bound_of_active_card {n C : ℕ} (hC : (activeSet n).card ≤ C) :
    aSeq n < 10 ^ (C + 3) * (n + 1) := by
  classical
  let r := (digits (n + 1)).length
  have hr_gt : n + 1 < 10 ^ r := lt_pow_digits_length (n + 1)
  have hr_le : 10 ^ r ≤ 10 * (n + 1) := pow_digits_length_le (by omega)
  let k := C + 2 + r
  have hk2 : 2 ≤ k := by omega
  obtain ⟨dstar, hd10, hcondA_d⟩ := exists_reqDigit_at_step n
  let S := startOf aSeq n
  let constrPred : Fin k → Prop := fun p => ∃ t, t + 1 < n ∧ aSeq t - 1 = S + p.val
  let constrPos : Finset (Fin k) := Finset.univ.filter constrPred
  have hconstr_card : constrPos.card ≤ C := by
    let pickT : Fin k → ℕ := fun p => if h : constrPred p then Classical.choose h else 0
    have hcard : constrPos.card ≤ (activeSet n).card := by
      refine Finset.card_le_card_of_injOn pickT ?_ ?_
      · intro p hp
        simp only [constrPos, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hspec := Classical.choose_spec hp
        have hpeq : pickT p = Classical.choose hp := dif_pos hp
        rw [hpeq]
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
        dsimp only [S] at hspec
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [constrPos, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hs1 := Classical.choose_spec hp1
        have hs2 := Classical.choose_spec hp2
        have he1 : pickT p1 = Classical.choose hp1 := dif_pos hp1
        have he2 : pickT p2 = Classical.choose hp2 := dif_pos hp2
        rw [he1, he2] at heq
        have hval : aSeq (Classical.choose hp1) - 1 = aSeq (Classical.choose hp2) - 1 := by
          rw [heq]
        apply Fin.ext
        omega
    exact le_trans hcard hC
  let freePos : Finset (Fin k) := Finset.univ \ constrPos
  have hfree_card : r + 2 ≤ freePos.card := by
    have hsub : constrPos ⊆ Finset.univ := Finset.subset_univ _
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hsd
    dsimp only [freePos]
    omega
  let pZero : Fin k := ⟨0, by omega⟩
  let freePosPos : Finset (Fin k) := freePos.erase pZero
  have hfreePP_card : r + 1 ≤ freePosPos.card := by
    have h1 := Finset.pred_card_le_card_erase (s := freePos) (a := pZero)
    dsimp only [freePosPos]
    omega
  have hfreePP_ne : freePosPos.Nonempty := Finset.card_pos.mp (by omega)
  let pStar : Fin k := hfreePP_ne.choose
  have hpStar_mem : pStar ∈ freePosPos := hfreePP_ne.choose_spec
  have hpStar_ne0 : pStar ≠ pZero := (Finset.mem_erase.mp hpStar_mem).1
  have hpStar_notC : pStar ∉ constrPos := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hpStar_mem).2).2
  let freeRest : Finset (Fin k) := freePosPos.erase pStar
  have hfreeRest_card : r ≤ freeRest.card := by
    have h1 := Finset.card_erase_add_one hpStar_mem
    dsimp only [freeRest]
    omega
  let digitAtPos : (freeRest → Fin 10) → Fin k → ℕ := fun g p =>
    if h : constrPred p then
      let t := Classical.choose h
      (digits (aSeq (t + 1))).head (digits_ne_nil (aSeq_pos (t + 1)))
    else if p = pStar then dstar
    else if hp : p ∈ freeRest then (g ⟨p, hp⟩).val
    else 1
  let dsOf : (freeRest → Fin 10) → List ℕ := fun g => List.ofFn (digitAtPos g)
  let numOf : (freeRest → Fin 10) → ℕ := fun g => fromDigits (dsOf g)
  have hds_ne : ∀ g, dsOf g ≠ [] := by
    intro g h
    have := congrArg List.length h
    simp only [dsOf, List.length_ofFn, List.length_nil] at this
    omega
  have hds_valid : ∀ g, ∀ d ∈ dsOf g, d < 10 := by
    intro g d hd
    simp only [dsOf, List.mem_ofFn] at hd
    rcases hd with ⟨p, rfl⟩
    dsimp only [digitAtPos]
    split_ifs with h1 h2 h3
    · exact digits_lt_ten (List.head_mem _)
    · exact hd10
    · exact (g ⟨p, h3⟩).isLt
    · omega
  have hds_head : ∀ g, (dsOf g).head (hds_ne g) ≠ 0 := by
    intro g
    have h0 : (dsOf g).head (hds_ne g) = digitAtPos g pZero := by
      rw [List.head_eq_getElem]
      simp only [dsOf, List.getElem_ofFn, pZero]
    rw [h0]
    dsimp only [digitAtPos]
    split_ifs with h1 h2 h3
    · exact digits_head_ne_zero (aSeq_pos _)
    · exact False.elim (hpStar_ne0 h2.symm)
    · exact False.elim ((Finset.mem_erase.mp (Finset.mem_erase.mp h3).2).1 rfl)
    · omega
  have hdigits_num : ∀ g, digits (numOf g) = dsOf g := fun g =>
    digits_fromDigits (dsOf g) (hds_ne g) (hds_head g) (hds_valid g)
  have hnum_pos : ∀ g, 0 < numOf g := fun g =>
    fromDigits_pos (dsOf g) (hds_ne g) (hds_head g) (hds_valid g)
  have hnum_lt : ∀ g, numOf g < 10 ^ k := fun g => by
    have h := fromDigits_lt_pow (dsOf g) (hds_valid g)
    simpa [dsOf] using h
  have hnum_inj : Function.Injective numOf := by
    intro g1 g2 h
    have hd : dsOf g1 = dsOf g2 := by rw [← hdigits_num g1, ← hdigits_num g2, h]
    funext ⟨p, hp⟩
    have hget : (dsOf g1)[p.val]'(by simp [dsOf]) = (dsOf g2)[p.val]'(by simp [dsOf]) := by
      congr 1
    simp only [dsOf, List.getElem_ofFn] at hget
    have hp_notStar : p ≠ pStar := (Finset.mem_erase.mp hp).1
    have hp_notC : ¬ constrPred p := by
      have hmemF : p ∈ freePos := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
      have hnotMemC : p ∉ constrPos := (Finset.mem_sdiff.mp hmemF).2
      intro hcp
      exact hnotMemC (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hcp⟩)
    dsimp only [digitAtPos] at hget
    rw [dif_neg hp_notC, if_neg hp_notStar, dif_pos hp,
      dif_neg hp_notC, if_neg hp_notStar, dif_pos hp] at hget
    exact Fin.ext hget
  have hex_g : ∃ g : freeRest → Fin 10, numOf g ∉ pref n := by
    by_contra hall
    push Not at hall
    have hcard : (Finset.univ : Finset (freeRest → Fin 10)).card ≤ (pref n).toFinset.card := by
      refine Finset.card_le_card_of_injOn numOf ?_ ?_
      · intro g _
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hall g))
      · intro g1 _ g2 _ h
        exact hnum_inj h
    have htofin : (pref n).toFinset.card ≤ n := by
      have h1 := List.toFinset_card_le (pref n)
      rw [pref_length] at h1
      exact h1
    have hcard_univ : (Finset.univ : Finset (freeRest → Fin 10)).card = 10 ^ freeRest.card := by
      simp [Fintype.card_fin]
    have hpow_le : 10 ^ r ≤ 10 ^ freeRest.card := Nat.pow_le_pow_right (by norm_num) hfreeRest_card
    omega
  obtain ⟨g, hgnot⟩ := hex_g
  have hdg_star : dstar ∈ digits (numOf g) := by
    rw [hdigits_num g]
    have hmem : digitAtPos g pStar ∈ dsOf g := by
      simp only [dsOf, List.mem_ofFn]
      exact ⟨pStar, rfl⟩
    have hnc : ¬ constrPred pStar := by
      intro hcp
      exact hpStar_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ pStar, hcp⟩)
    have hval : digitAtPos g pStar = dstar := by
      dsimp only [digitAtPos]
      rw [dif_neg hnc, if_pos rfl]
    rwa [hval] at hmem
  have hVsnoc : ValidPrefix (pref n ++ [numOf g]) := by
    refine validPrefix_snoc_of_conds (pref_valid n) (hnum_pos g) hgnot
      (hcondA_d (numOf g) hdg_star) ?_
    intro i hi1 j heq
    rw [pref_length] at hi1 heq
    rw [listStart_pref n n le_rfl, pref_getD n i (by omega)] at heq
    rw [pref_getD n (i + 1) hi1]
    have hlen_g : (digits (numOf g)).length = k := by rw [hdigits_num g]; exact List.length_ofFn
    have hjlt : j.val < k := by rw [← hlen_g]; exact j.isLt
    have hgetd : (digits (numOf g)).get j = digitAtPos g ⟨j.val, hjlt⟩ := by
      rw [list_get_congr (hdigits_num g) j]
      simp only [dsOf, List.get_eq_getElem, List.getElem_ofFn]
    rw [hgetd]
    have hcp : constrPred ⟨j.val, hjlt⟩ := ⟨i, hi1, heq.symm⟩
    dsimp only [digitAtPos]
    rw [dif_pos hcp]
    have hcs := Classical.choose_spec hcp
    have hieq : Classical.choose hcp = i := by
      have hp1 := aSeq_pos (Classical.choose hcp)
      have hp2 := aSeq_pos i
      have hval : aSeq (Classical.choose hcp) = aSeq i := by
        have h1 := hcs.2
        dsimp at h1
        omega
      exact aSeq_inj hval
    rw [hieq]
    exact List.head_mem _
  have hle_a : aSeq n ≤ numOf g := aSeq_le_of_valid n (numOf g) hVsnoc
  have hlt_pow : aSeq n < 10 ^ k := lt_of_le_of_lt hle_a (hnum_lt g)
  have hpow_eq : 10 ^ k ≤ 10 ^ (C + 3) * (n + 1) := by
    have h1 : 10 ^ k = 10 ^ (C + 2) * 10 ^ r := by
      dsimp only [k]
      rw [pow_add]
    have h2 : 10 ^ (C + 2) * 10 ^ r ≤ 10 ^ (C + 2) * (10 * (n + 1)) :=
      Nat.mul_le_mul_left _ hr_le
    have h3 : 10 ^ (C + 2) * (10 * (n + 1)) = 10 ^ (C + 3) * (n + 1) := by
      rw [pow_succ]
      ring
    omega
  omega

private lemma activeSet_eventually_empty : ∃ Nz : ℕ, ∀ n ≥ Nz, activeSet n = ∅ := by
  obtain ⟨N10, hN10⟩ := startOf_superlinear 10
  let N0 := max 1 N10
  let C := (activeSet N0).card
  have hC_bound : ∀ n ≥ N0, (activeSet n).card ≤ C := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simp [C]
    | succ d ih =>
      have hstep := activeSet_card_step (n := N0 + d) (by omega) (hN10 (N0 + d) (by omega))
      rw [← Nat.add_assoc]
      exact le_trans hstep (ih (by omega))
  let D := 10 ^ (C + 3)
  obtain ⟨ND, hND⟩ := startOf_superlinear D
  let Nbig := max N0 ND
  have hno_new : ∀ t ≥ Nbig, aSeq t - 1 < startOf aSeq (t + 1) := by
    intro t ht
    have h1 : aSeq t < D * (t + 1) := aSeq_bound_of_active_card (hC_bound t (by omega))
    have h2 : D * (t + 1) + 20 ≤ startOf aSeq (t + 1) := hND (t + 1) (by omega)
    omega
  let Nz := max Nbig ((Finset.range Nbig).sup aSeq + 1)
  refine ⟨Nz, ?_⟩
  intro n hn
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨htr, htge⟩
  have htlt : t < n := Finset.mem_range.mp htr
  by_cases htb : t < Nbig
  · have h1 : aSeq t ≤ (Finset.range Nbig).sup aSeq :=
      Finset.le_sup (f := aSeq) (Finset.mem_range.mpr htb)
    have h2 : n ≤ startOf aSeq n := (startOf_strictMono aSeq_pos).id_le n
    omega
  · have h1 : aSeq t - 1 < startOf aSeq (t + 1) := hno_new t (by omega)
    have h2 : startOf aSeq (t + 1) ≤ startOf aSeq n := startOf_mono aSeq (by omega)
    omega

private lemma card_no_digit_le (d : ℕ) (hd : d < 10) :
    ∀ s : ℕ, ((Finset.range (10 ^ s)).filter fun x => d ∉ digits x).card + 1 ≤ 2 * 9 ^ s := by
  intro s
  induction s with
  | zero =>
    have hle : ((Finset.range (10 ^ 0)).filter fun x => d ∉ digits x).card ≤ 1 := by
      have := Finset.card_filter_le (Finset.range 1) (fun x => d ∉ digits x)
      simpa using this
    omega
  | succ s ih =>
    let S_all := (Finset.range (10 ^ (s + 1))).filter fun x => d ∉ digits x
    let S_small := S_all.filter fun x => x < 10
    let S_big := S_all.filter fun x => 10 ≤ x
    have hsplit : S_all.card = S_small.card + S_big.card := by
      have hdisj : Disjoint S_small S_big := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        omega
      have hunion : S_small ∪ S_big = S_all := by
        ext x
        simp only [S_small, S_big, Finset.mem_union, Finset.mem_filter]
        have := Nat.lt_or_ge x 10
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsmall : S_small.card ≤ 10 := by
      have hsub : S_small ⊆ Finset.range 10 := by
        intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      have := Finset.card_le_card hsub
      simpa using this
    let Q := ((Finset.range (10 ^ s)).filter fun q => d ∉ digits q).erase 0
    let R := (Finset.range 10).erase d
    have hbig : S_big.card ≤ Q.card * R.card := by
      have hcard : S_big.card ≤ (Q ×ˢ R).card := by
        refine Finset.card_le_card_of_injOn (fun x => (x / 10, x % 10)) ?_ ?_
        · intro x hx
          have hmemA := (Finset.mem_filter.mp hx).1
          have hx10 := (Finset.mem_filter.mp hx).2
          have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hmemA).1
          have hnotd := (Finset.mem_filter.mp hmemA).2
          have hqpos : 0 < x / 10 := by omega
          have hqlt : x / 10 < 10 ^ s := by
            rw [pow_succ'] at hxlt
            omega
          have hrmod : x % 10 < 10 := Nat.mod_lt x (by norm_num)
          have hxeq : x = 10 * (x / 10) + x % 10 := by omega
          have hdig : digits x = digits (x / 10) ++ [x % 10] := by
            conv_lhs => rw [hxeq]
            exact digits_ten_mul_add hqpos hrmod
          rw [hdig, List.mem_append, List.mem_singleton] at hnotd
          push Not at hnotd
          refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
          · exact Finset.mem_erase.mpr ⟨ne_of_gt hqpos, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqlt, hnotd.1⟩⟩
          · exact Finset.mem_erase.mpr ⟨Ne.symm hnotd.2, Finset.mem_range.mpr hrmod⟩
        · intro x1 _ x2 _ heq
          simp only [Prod.mk.injEq] at heq
          omega
      simpa [Finset.card_product] using hcard
    have h0mem : 0 ∈ (Finset.range (10 ^ s)).filter fun q => d ∉ digits q := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by positivity), ?_⟩
      simp [digits]
    have hQ : Q.card + 1 = ((Finset.range (10 ^ s)).filter fun q => d ∉ digits q).card :=
      Finset.card_erase_add_one h0mem
    have hR : R.card = 9 := by
      have hdmem : d ∈ Finset.range 10 := Finset.mem_range.mpr hd
      have h1 := Finset.card_erase_add_one hdmem
      simp only [Finset.card_range] at h1
      dsimp only [R]
      omega
    have hmul : Q.card * R.card ≤ (2 * 9 ^ s - 2) * 9 := by
      rw [hR]
      exact Nat.mul_le_mul_right 9 (by omega)
    rw [Nat.mul_sub_right_distrib] at hmul
    have h9succ : 9 ^ (s + 1) = 9 ^ s * 9 := pow_succ 9 s
    have h9pos : 1 ≤ 9 ^ s := Nat.one_le_pow _ _ (by norm_num)
    dsimp only [S_all] at hsplit
    omega

private lemma sq_lt_two_pow : ∀ m : ℕ, 5 ≤ m → m ^ 2 < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h5 : m < 5
    · have hm5 : m + 1 = 5 := by omega
      rw [hm5]
      norm_num
    · have hih := ih (by omega)
      have hstep : (m + 1) ^ 2 < 2 * m ^ 2 := by nlinarith
      calc (m + 1) ^ 2 < 2 * m ^ 2 := hstep
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left hih (by norm_num)
        _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm

private lemma exists_s_large (A : ℕ) :
    ∃ s : ℕ, 10 ≤ s ∧ (4 * 9 ^ s + A) * (2 * s) + 2 * s < 10 ^ s ∧ A < 10 ^ s / (2 * s) := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = 32 * (A + 10) + 10 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 8 * u := ⟨_, rfl⟩
  have h2u : u ^ 2 < 2 ^ u := sq_lt_two_pow u (by omega)
  have hbase : 2 * 9 ^ 8 < 10 ^ 8 := by norm_num
  have hpow : 2 ^ u * 9 ^ s < 10 ^ s := by
    have h1 : (2 * 9 ^ 8) ^ u < (10 ^ 8) ^ u := Nat.pow_lt_pow_left hbase (by omega)
    have h2 : (2 * 9 ^ 8) ^ u = 2 ^ u * 9 ^ s := by rw [hs, mul_pow, ← pow_mul]
    have h3 : (10 ^ 8) ^ u = 10 ^ s := by rw [hs, ← pow_mul]
    omega
  have h9pos : 1 ≤ 9 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have hmain : (4 * 9 ^ s + A) * (2 * s) + 2 * s < 10 ^ s := by
    have hcoef : (4 + A + 1) * (2 * s) ≤ u ^ 2 := by
      have h1 : 2 * s = 16 * u := by omega
      have h3 : (4 + A + 1) * 16 ≤ u := by omega
      have h4 : (4 + A + 1) * (16 * u) = ((4 + A + 1) * 16) * u := by ring
      rw [h1, h4, sq]
      exact Nat.mul_le_mul_right u h3
    have h1 : (4 * 9 ^ s + A) * (2 * s) + 2 * s ≤ (4 + A + 1) * (2 * s) * 9 ^ s := by
      have hA : A ≤ A * 9 ^ s := Nat.le_mul_of_pos_right A h9pos
      have hsub1 : (4 * 9 ^ s + A) * (2 * s) ≤ (4 * 9 ^ s + A * 9 ^ s) * (2 * s) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left hA _)
      have hs1 : 2 * s ≤ 2 * s * 9 ^ s := Nat.le_mul_of_pos_right (2 * s) h9pos
      have hring : (4 * 9 ^ s + A * 9 ^ s) * (2 * s) + 2 * s * 9 ^ s =
          (4 + A + 1) * (2 * s) * 9 ^ s := by ring
      omega
    have h2 : (4 + A + 1) * (2 * s) * 9 ^ s ≤ u ^ 2 * 9 ^ s := Nat.mul_le_mul_right _ hcoef
    have h3 : u ^ 2 * 9 ^ s < 2 ^ u * 9 ^ s := Nat.mul_lt_mul_of_pos_right h2u h9pos
    omega
  refine ⟨s, by omega, hmain, ?_⟩
  have hmul : (A + 1) * (2 * s) ≤ 10 ^ s := by
    have h1 : A * (2 * s) ≤ (4 * 9 ^ s + A) * (2 * s) :=
      Nat.mul_le_mul_right _ (Nat.le_add_left A _)
    have h2 : (A + 1) * (2 * s) = A * (2 * s) + 2 * s := by ring
    omega
  have hdiv : A + 1 ≤ 10 ^ s / (2 * s) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * s)).mpr hmul
  omega

private lemma aSeq_surj : ∀ m : ℕ, 0 < m → ∃ i, aSeq i = m := by
  by_contra hnot
  push Not at hnot
  classical
  let m := Nat.find hnot
  have hm_spec : 0 < m ∧ ∀ i, aSeq i ≠ m := Nat.find_spec hnot
  have hm_pos : 0 < m := hm_spec.1
  have hm_miss : ∀ i, aSeq i ≠ m := hm_spec.2
  have hlt_hit : ∀ y, 0 < y → y < m → ∃ i, aSeq i = y := by
    intro y hypos hylt
    by_contra hmiss
    push Not at hmiss
    exact Nat.find_min hnot hylt ⟨hypos, hmiss⟩
  have hex_N0 : ∃ N0 : ℕ, ∀ y, 0 < y → y < m → ∃ i < N0, aSeq i = y := by
    let idxOf : ℕ → ℕ := fun y =>
      if h : 0 < y ∧ y < m then Classical.choose (hlt_hit y h.1 h.2) else 0
    refine ⟨(Finset.range m).sup (fun y => idxOf y + 1), ?_⟩
    intro y hypos hylt
    refine ⟨idxOf y, ?_, ?_⟩
    · have hle : idxOf y + 1 ≤ (Finset.range m).sup (fun t => idxOf t + 1) :=
        Finset.le_sup (f := fun t => idxOf t + 1) (Finset.mem_range.mpr hylt)
      omega
    · have hy : 0 < y ∧ y < m := ⟨hypos, hylt⟩
      simp only [idxOf, dif_pos hy]
      exact Classical.choose_spec (hlt_hit y hy.1 hy.2)
  obtain ⟨N0, hN0⟩ := hex_N0
  obtain ⟨Nz, hNz⟩ := activeSet_eventually_empty
  let Nfin := max (max N0 Nz) 1
  have hcondB_empty : ∀ n ≥ Nfin, ∀ x : ℕ,
      ∀ i, i + 1 < (pref n).length → ∀ j : Fin (digits x).length,
        listStart (pref n) (pref n).length + j.val = (pref n).getD i 0 - 1 →
        (digits x).get j ∈ digits ((pref n).getD (i + 1) 0) := by
    intro n hn x i hi1 j heq
    rw [pref_length] at hi1 heq
    rw [listStart_pref n n le_rfl, pref_getD n i (by omega)] at heq
    have hemp : activeSet n = ∅ := hNz n (by omega)
    have hmem : i ∈ activeSet n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      omega
    rw [hemp] at hmem
    exact False.elim (Finset.notMem_empty i hmem)
  let d0 := (digits m).head (digits_ne_nil hm_pos)
  have hd0_mem : d0 ∈ digits m := List.head_mem _
  have hd0_lt : d0 < 10 := digits_lt_ten hd0_mem
  have hno_d0 : ∀ n ≥ Nfin, ¬ DigitAt aSeq (aSeq (n - 1) - 1) d0 := by
    intro n hn hAt
    have hnotV : ¬ ValidPrefix (pref n ++ [m]) := by
      intro hV
      have hle : aSeq n ≤ m := aSeq_le_of_valid n m hV
      have hlt : aSeq n < m := lt_of_le_of_ne hle (hm_miss n)
      obtain ⟨i, hiN0, heq⟩ := hN0 (aSeq n) (aSeq_pos n) hlt
      have hij : i = n := aSeq_inj heq
      omega
    have hm_not_in : m ∉ pref n := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := (mem_iff_exists_getD (pref n) m).mp hmem
      rw [pref_length] at hi
      rw [pref_getD n i hi] at heq
      exact hm_miss i heq
    have hV : ValidPrefix (pref n ++ [m]) := by
      refine validPrefix_snoc_of_conds (pref_valid n) hm_pos hm_not_in ?_ (hcondB_empty n hn m)
      intro _ r hr j heq
      rw [pref_length] at hr heq
      have hgetr : (pref n).getD r 0 = aSeq r := pref_getD n r hr
      have hgetn1 : (pref n).getD (n - 1) 0 = aSeq (n - 1) := pref_getD n (n - 1) (by omega)
      rw [listStart_pref n r (by omega), hgetn1] at heq
      have hdg : digits ((pref n).getD r 0) = digits (aSeq r) := congrArg digits hgetr
      have hAt2 : DigitAt aSeq (aSeq (n - 1) - 1) ((digits ((pref n).getD r 0)).get j) :=
        ⟨r, ⟨j.val, hdg ▸ j.isLt⟩, heq, (list_get_congr hdg j).symm⟩
      have hdeq : d0 = (digits ((pref n).getD r 0)).get j := digitAt_unique hAt hAt2
      rwa [← hdeq]
    exact hnotV hV
  let A := 2 * Nfin + startOf aSeq Nfin + 10
  obtain ⟨s, hs10, hs_ineq, hs_T⟩ := exists_s_large A
  let N := 10 ^ s - 2 * 9 ^ s - 2
  let T := 10 ^ s / (2 * s)
  have hT_le_N : T ≤ N := by
    have h1 : T * (2 * s) ≤ 10 ^ s := Nat.div_mul_le_self (10 ^ s) (2 * s)
    have h2 : 2 * 9 ^ s + 2 + T ≤ 10 ^ s := by
      have h3 : 2 * 9 ^ s + 2 ≤ 10 ^ s / 2 := by
        have : (2 * 9 ^ s + 2) * 2 ≤ 10 ^ s := by
          have hA_ge : 4 ≤ A := by dsimp only [A]; omega
          have hsub : 4 * 9 ^ s + 4 ≤ (4 * 9 ^ s + A) * (2 * s) := by
            have hle1 : 4 * 9 ^ s + 4 ≤ 4 * 9 ^ s + A := by omega
            exact le_trans hle1 (Nat.le_mul_of_pos_right _ (by omega : 0 < 2 * s))
          omega
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr this
      have h4 : T ≤ 10 ^ s / 2 := Nat.div_le_div_left (by omega) (by norm_num)
      omega
    omega
  have hNfin_lt_T : Nfin < T := by
    dsimp only [A] at hs_T
    omega
  have ha_lt_pow : ∀ n, Nfin ≤ n → n < N → aSeq n < 10 ^ s := by
    intro n hn1 hn2
    obtain ⟨dstar, hd10, hcondA_d⟩ := exists_reqDigit_at_step n
    let goodSet := (Finset.Icc 1 (10 ^ s - 1)).filter fun x => dstar ∈ digits x
    let badSet := (Finset.range (10 ^ s)).filter fun x => dstar ∉ digits x
    have hbad_le : badSet.card + 1 ≤ 2 * 9 ^ s := card_no_digit_le dstar hd10 s
    have hgood_ge : 10 ^ s - 1 - badSet.card ≤ goodSet.card := by
      have hsub : Finset.Icc 1 (10 ^ s - 1) ⊆ goodSet ∪ badSet := by
        intro x hx
        rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
        have hxlt : x < 10 ^ s := by
          have hp : 1 ≤ 10 ^ s := Nat.one_le_pow _ _ (by norm_num)
          omega
        by_cases hd : dstar ∈ digits x
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hd⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, hd⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le goodSet badSet
      simp only [Nat.card_Icc] at h1
      have hp : 1 ≤ 10 ^ s := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hex_x : ∃ x ∈ goodSet, x ∉ pref n := by
      by_contra hall
      push Not at hall
      have hsub : goodSet ⊆ (pref n).toFinset := fun x hx => List.mem_toFinset.mpr (hall x hx)
      have h1 := Finset.card_le_card hsub
      have h2 : (pref n).toFinset.card ≤ n := by
        have := List.toFinset_card_le (pref n)
        rw [pref_length] at this
        exact this
      omega
    obtain ⟨x, hxgood, hxnot⟩ := hex_x
    rcases Finset.mem_filter.mp hxgood with ⟨hxIcc, hdx⟩
    rcases Finset.mem_Icc.mp hxIcc with ⟨hx1, hx2⟩
    have hV : ValidPrefix (pref n ++ [x]) :=
      validPrefix_snoc_of_conds (pref_valid n) (by omega) hxnot
        (hcondA_d x hdx) (hcondB_empty n hn1 x)
    have hle := aSeq_le_of_valid n x hV
    have hp : 1 ≤ 10 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  let d0Pos : Finset ℕ := (Finset.range (10 ^ s)).filter fun k => DigitAt aSeq k d0
  have hd0Pos_upper : d0Pos.card ≤ 2 * 9 ^ s + 2 + Nfin := by
    let E : Finset ℕ := (Finset.Ico Nfin N).image fun j => aSeq j - 1
    have hE_card : E.card = N - Nfin := by
      rw [Finset.card_image_of_injOn]
      · simp [Nat.card_Ico]
      · intro j1 _ j2 _ heq
        dsimp only at heq
        have hp1 := aSeq_pos j1
        have hp2 := aSeq_pos j2
        exact aSeq_inj (by omega)
    have hE_sub : E ⊆ Finset.range (10 ^ s) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
      have hlt := ha_lt_pow j hj1 hj2
      exact Finset.mem_range.mpr (by omega)
    have hdisj : Disjoint d0Pos E := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have hAt := (Finset.mem_filter.mp hk1).2
      rcases Finset.mem_image.mp hk2 with ⟨j, hj, rfl⟩
      rcases Finset.mem_Ico.mp hj with ⟨hj1, _⟩
      have hno := hno_d0 (j + 1) (by omega)
      simpa using hno hAt
    have hunion : d0Pos ∪ E ⊆ Finset.range (10 ^ s) := by
      intro k hk
      rcases Finset.mem_union.mp hk with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact hE_sub h2
    have hcard := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, hE_card] at hcard
    omega
  have hstart_T : startOf aSeq T ≤ 10 ^ s := by
    have hsum_eq : startOf aSeq T =
        startOf aSeq Nfin + ∑ i ∈ Finset.Ico Nfin T, (digits (aSeq i)).length := by
      unfold startOf
      have hdisj : Disjoint (Finset.range Nfin) (Finset.Ico Nfin T) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := Finset.mem_range.mp hx1
        have h2 := (Finset.mem_Ico.mp hx2).1
        omega
      have hunion : Finset.range Nfin ∪ Finset.Ico Nfin T = Finset.range T := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [← hunion, Finset.sum_union hdisj]
    have hbound : ∑ i ∈ Finset.Ico Nfin T, (digits (aSeq i)).length ≤
        ∑ _i ∈ Finset.Ico Nfin T, s := by
      refine Finset.sum_le_sum fun i hi => ?_
      rcases Finset.mem_Ico.mp hi with ⟨hi1, hi2⟩
      exact digits_length_le_of_lt (ha_lt_pow i hi1 (lt_of_lt_of_le hi2 hT_le_N))
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hbound
    have hTs : T * s ≤ 10 ^ s / 2 := by
      have h1 : T * (2 * s) ≤ 10 ^ s := Nat.div_mul_le_self (10 ^ s) (2 * s)
      have h2 : T * s * 2 = T * (2 * s) := by ring
      omega
    have hA_le : startOf aSeq Nfin ≤ 10 ^ s / 2 := by
      have h1 : A < T := hs_T
      have h2 : T ≤ 10 ^ s / 2 := Nat.div_le_div_left (by omega) (by norm_num)
      dsimp only [A] at h1
      omega
    have hmul_le : (T - Nfin) * s ≤ T * s := Nat.mul_le_mul_right s (Nat.sub_le T Nfin)
    omega
  have hd0Pos_lower : T - Nfin - 2 * 9 ^ s ≤ d0Pos.card := by
    let hasD0 : Finset ℕ := (Finset.Ico Nfin T).filter fun i => d0 ∈ digits (aSeq i)
    let noD0 : Finset ℕ := (Finset.Ico Nfin T).filter fun i => d0 ∉ digits (aSeq i)
    have hnoD0_card : noD0.card ≤ 2 * 9 ^ s := by
      let badSet := (Finset.range (10 ^ s)).filter fun x => d0 ∉ digits x
      have h1 : noD0.card ≤ badSet.card := by
        refine Finset.card_le_card_of_injOn aSeq ?_ ?_
        · intro i hi
          simp only [noD0, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi
          have hlt := ha_lt_pow i hi.1.1 (lt_of_lt_of_le hi.1.2 hT_le_N)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hi.2⟩)
        · intro i1 _ i2 _ h
          exact aSeq_inj h
      have h2 := card_no_digit_le d0 hd0_lt s
      dsimp only [badSet] at h1
      omega
    have hsplit : hasD0.card + noD0.card = T - Nfin := by
      have hdisj : Disjoint hasD0 noD0 := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
      have hunion : hasD0 ∪ noD0 = Finset.Ico Nfin T := by
        ext i
        simp only [hasD0, noD0, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Ico]
    have hex_j : ∀ i ∈ hasD0, ∃ j : Fin (digits (aSeq i)).length, (digits (aSeq i)).get j = d0 := by
      intro i hi
      have hmem := (Finset.mem_filter.mp hi).2
      exact List.mem_iff_get.mp hmem
    let posOf : ℕ → ℕ := fun i =>
      if h : i ∈ hasD0 then startOf aSeq i + (Classical.choose (hex_j i h)).val else 0
    have hcard : hasD0.card ≤ d0Pos.card := by
      refine Finset.card_le_card_of_injOn posOf ?_ ?_
      · intro i hi
        have hi' : i ∈ hasD0 := hi
        have hjspec := Classical.choose_spec (hex_j i hi')
        let j := Classical.choose (hex_j i hi')
        have hpeq : posOf i = startOf aSeq i + j.val := dif_pos hi'
        have hiT : i < T := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi').1).2
        have hlt_s : posOf i < 10 ^ s := by
          rw [hpeq]
          have h1 : startOf aSeq i + j.val < startOf aSeq (i + 1) := by
            rw [startOf_succ]
            have := j.isLt
            omega
          have h2 : startOf aSeq (i + 1) ≤ startOf aSeq T := startOf_mono aSeq (by omega)
          omega
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_s, ?_⟩)
        exact ⟨i, j, hpeq.symm, hjspec⟩
      · intro i1 hi1 i2 hi2 heq
        have hi1' : i1 ∈ hasD0 := hi1
        have hi2' : i2 ∈ hasD0 := hi2
        let j1 := Classical.choose (hex_j i1 hi1')
        let j2 := Classical.choose (hex_j i2 hi2')
        have hp1 : posOf i1 = startOf aSeq i1 + j1.val := dif_pos hi1'
        have hp2 : posOf i2 = startOf aSeq i2 + j2.val := dif_pos hi2'
        rw [hp1, hp2] at heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : startOf aSeq (i1 + 1) ≤ startOf aSeq i2 := startOf_mono aSeq (by omega)
          rw [startOf_succ] at h1
          have := j1.isLt
          omega
        · have h1 : startOf aSeq (i2 + 1) ≤ startOf aSeq i1 := startOf_mono aSeq (by omega)
          rw [startOf_succ] at h1
          have := j2.isLt
          omega
    omega
  have hT_bound : T ≤ 4 * 9 ^ s + 2 * Nfin + 2 := by omega
  have hT_mul : 10 ^ s < (T + 1) * (2 * s) := by
    have hmod := Nat.div_add_mod (10 ^ s) (2 * s)
    have hlt := Nat.mod_lt (10 ^ s) (by omega : 0 < 2 * s)
    dsimp only [T]
    have hmul : (10 ^ s / (2 * s) + 1) * (2 * s) = 2 * s * (10 ^ s / (2 * s)) + 2 * s := by ring
    omega
  have hcontra : (T + 1) * (2 * s) ≤ (4 * 9 ^ s + A) * (2 * s) + 2 * s := by
    have h1 : T ≤ 4 * 9 ^ s + A := by
      dsimp only [A]
      omega
    have h2 : T * (2 * s) ≤ (4 * 9 ^ s + A) * (2 * s) := Nat.mul_le_mul_right _ h1
    have h3 : (T + 1) * (2 * s) = T * (2 * s) + 2 * s := by ring
    omega
  omega

theorem main_proof :
    ∃ a : ℕ → ℕ, Allowed a ∧ (∀ b, Allowed b → a = b ∨ Earlier a b) ∧
      ∀ m : ℕ, 0 < m → ∃ i, a i = m :=
  ⟨aSeq, aSeq_allowed, aSeq_lex_least, aSeq_surj⟩

end OMA.A341816Proof

open OMA.A341816Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a341816.main := main_proof
