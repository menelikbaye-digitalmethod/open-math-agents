import OMAStatements.S_oeis_a322466
import Mathlib

namespace OMA.A322466Proof

open OMA.S_oeis_a322466

/-! ### Basic properties of `digits` and `startOf` -/

lemma digits_length_eq (n : ℕ) : (digits n).length = (Nat.digits 10 n).length := by
  simp [digits]

lemma digits_length_pos {n : ℕ} (hn : 0 < n) : 0 < (digits n).length := by
  rw [digits_length_eq]
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)
  exact List.length_pos_iff.mpr hne

lemma digits_length_eq_log {n : ℕ} (hn : 0 < n) : (digits n).length = Nat.log 10 n + 1 := by
  rw [digits_length_eq]
  exact Nat.length_digits 10 n (by norm_num) (Nat.ne_of_gt hn)

lemma digits_length_mono {x y : ℕ} (hxy : x ≤ y) : (digits x).length ≤ (digits y).length := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [digits]
  · have hy : 0 < y := lt_of_lt_of_le hx hxy
    rw [digits_length_eq_log hx, digits_length_eq_log hy]
    exact Nat.add_le_add_right (Nat.log_mono_right hxy) 1

lemma digits_length_ge_of_pow_le {W n : ℕ} (h : 10 ^ W ≤ n) : W + 1 ≤ (digits n).length := by
  have hn : 0 < n := lt_of_lt_of_le (pow_pos (by norm_num) W) h
  rw [digits_length_eq_log hn]
  exact Nat.add_le_add_right (Nat.le_log_of_pow_le (by norm_num) h) 1

lemma startOf_succ (a : ℕ → ℕ) (i : ℕ) :
    startOf a (i + 1) = startOf a i + (digits (a i)).length := by
  simp [startOf, Finset.sum_range_succ]

lemma startOf_mono (a : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) : startOf a i ≤ startOf a j := by
  unfold startOf
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

lemma startOf_add_sum_Ico (a : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    startOf a j = startOf a i + ∑ u ∈ Finset.Ico i j, (digits (a u)).length := by
  unfold startOf
  exact (Finset.sum_range_add_sum_Ico (fun u => (digits (a u)).length) hij).symm

lemma ge_of_startOf {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i) (k : ℕ) : k ≤ startOf a k := by
  induction k with
  | zero => simp [startOf]
  | succ k ih =>
    rw [startOf_succ]
    have h1 := digits_length_pos (hpos k)
    omega

lemma exists_digitAt_of_lt_startOf (a : ℕ → ℕ) :
    ∀ K k, k < startOf a K →
      ∃ j < K, ∃ idx : Fin (digits (a j)).length, startOf a j + idx.val = k := by
  intro K
  induction K with
  | zero =>
    intro k hk
    simp [startOf] at hk
  | succ K ih =>
    intro k hk
    rw [startOf_succ] at hk
    by_cases hlt : k < startOf a K
    · obtain ⟨j, hj, idx, hidx⟩ := ih k hlt
      exact ⟨j, Nat.lt_succ_of_lt hj, idx, hidx⟩
    · refine ⟨K, Nat.lt_succ_self K, ⟨k - startOf a K, by omega⟩, by dsimp; omega⟩

lemma digitAt_unique (a : ℕ → ℕ) {k d₁ d₂ : ℕ}
    (h₁ : DigitAt a k d₁) (h₂ : DigitAt a k d₂) : d₁ = d₂ := by
  obtain ⟨i₁, j₁, hk₁, hd₁⟩ := h₁
  obtain ⟨i₂, j₂, hk₂, hd₂⟩ := h₂
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : startOf a (i₁ + 1) ≤ startOf a i₂ := startOf_mono a hlt
      rw [startOf_succ] at hle
      have := j₁.isLt
      omega
    · have hle : startOf a (i₂ + 1) ≤ startOf a i₁ := startOf_mono a hgt
      rw [startOf_succ] at hle
      have := j₂.isLt
      omega
  subst hi
  have hj : j₁ = j₂ := Fin.ext (by omega)
  subst hj
  rw [← hd₁, ← hd₂]

/-! ### Step 1: Finite valid prefixes -/

def startList (p : List ℕ) (i : ℕ) : ℕ :=
  (Finset.range i).sum fun j => (digits (p.getD j 0)).length

def targetList (p : List ℕ) (i : ℕ) : ℕ :=
  startList p (i + 1) + p.getD i 0 - 1

def ValidPrefix (p : List ℕ) : Prop :=
  p.Nodup ∧
  (∀ x ∈ p, 0 < x) ∧
  (∀ i < p.length, ∀ j < p.length, ∀ idx : Fin (digits (p.getD j 0)).length,
    startList p j + idx.val = targetList p i →
    (digits (p.getD j 0)).get idx % 2 = p.getD i 0 % 2) ∧
  (∀ i₁ < p.length, ∀ i₂ < p.length,
    targetList p i₁ = targetList p i₂ →
    p.getD i₁ 0 % 2 = p.getD i₂ 0 % 2)

lemma validPrefix_nil : ValidPrefix [] := by
  refine ⟨List.nodup_nil, by simp, ?_, ?_⟩
  · intro i hi; simp at hi
  · intro i₁ hi₁; simp at hi₁

lemma startList_succ (p : List ℕ) (i : ℕ) :
    startList p (i + 1) = startList p i + (digits (p.getD i 0)).length := by
  simp [startList, Finset.sum_range_succ]

lemma startList_mono (p : List ℕ) {i j : ℕ} (hij : i ≤ j) : startList p i ≤ startList p j := by
  unfold startList
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

lemma getD_append_left {p q : List ℕ} {i : ℕ} (hi : i < p.length) :
    (p ++ q).getD i 0 = p.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_singleton_eq {p : List ℕ} {v : ℕ} :
    (p ++ [v]).getD p.length 0 = v := by
  simp [List.getD_eq_getElem?_getD]

lemma startList_append_singleton {p : List ℕ} {v i : ℕ} (hi : i ≤ p.length) :
    startList (p ++ [v]) i = startList p i := by
  unfold startList
  apply Finset.sum_congr rfl
  intro j hj
  have hlt : j < p.length := lt_of_lt_of_le (Finset.mem_range.mp hj) hi
  rw [getD_append_left hlt]

lemma targetList_append_singleton_lt {p : List ℕ} {v i : ℕ} (hi : i < p.length) :
    targetList (p ++ [v]) i = targetList p i := by
  unfold targetList
  rw [startList_append_singleton (Nat.succ_le_of_lt hi), getD_append_left hi]

lemma targetList_append_singleton_eq {p : List ℕ} {v : ℕ} :
    targetList (p ++ [v]) p.length = startList p p.length + (digits v).length + v - 1 := by
  unfold targetList
  rw [startList_succ, startList_append_singleton le_rfl, getD_append_singleton_eq]

lemma validPrefix_append_singleton {p : List ℕ} (hp : ValidPrefix p) {v : ℕ}
    (hv_pos : 0 < v) (hv_mem : v ∉ p)
    (hmatch : ∀ i < p.length, ∀ idx : Fin (digits v).length,
      startList p p.length + idx.val = targetList p i →
      (digits v).get idx % 2 = p.getD i 0 % 2)
    (hcol : ∀ i < p.length,
      targetList p i ≠ startList p p.length + (digits v).length + v - 1) :
    ValidPrefix (p ++ [v]) := by
  rcases hp with ⟨hnodup, hpos, hcond3, hcond4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnodup, List.nodup_singleton v, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy
    subst hxy
    exact hv_mem hx
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hpos x hx
    · exact hv_pos
  · intro i hi j hj idx hEq
    simp only [List.length_append, List.length_singleton] at hi hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [targetList_append_singleton_lt hi'] at hEq
      rw [getD_append_left hi']
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · have hgj : (p ++ [v]).getD j 0 = p.getD j 0 := getD_append_left hj'
        rw [startList_append_singleton (le_of_lt hj')] at hEq
        let idx' : Fin (digits (p.getD j 0)).length := ⟨idx.val, by rw [← hgj]; exact idx.isLt⟩
        have hget : (digits ((p ++ [v]).getD j 0)).get idx = (digits (p.getD j 0)).get idx' := by
          simp only [List.get_eq_getElem, idx']
          congr 1
          rw [hgj]
        rw [hget]
        exact hcond3 i hi' j hj' idx' hEq
      · have hgj : (p ++ [v]).getD p.length 0 = v := getD_append_singleton_eq
        rw [startList_append_singleton le_rfl] at hEq
        let idx' : Fin (digits v).length :=
          ⟨idx.val, lt_of_lt_of_eq idx.isLt (congrArg (fun x => (digits x).length) hgj)⟩
        have hget : (digits ((p ++ [v]).getD p.length 0)).get idx = (digits v).get idx' := by
          simp only [List.get_eq_getElem, idx']
          congr 1
          rw [hgj]
        rw [hget]
        exact hmatch i hi' idx' hEq
    · rw [targetList_append_singleton_eq] at hEq
      have hle : startList (p ++ [v]) (j + 1) ≤ startList (p ++ [v]) (p.length + 1) :=
        startList_mono (p ++ [v]) (Nat.succ_le_of_lt hj)
      rw [startList_succ (p ++ [v]) j, startList_succ (p ++ [v]) p.length,
        startList_append_singleton le_rfl, getD_append_singleton_eq] at hle
      have hidx := idx.isLt
      omega
  · intro i₁ hi₁ i₂ hi₂ hEq
    simp only [List.length_append, List.length_singleton] at hi₁ hi₂
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi₁ with h1 | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi₂ with h2 | rfl
      · rw [targetList_append_singleton_lt h1, targetList_append_singleton_lt h2] at hEq
        rw [getD_append_left h1, getD_append_left h2]
        exact hcond4 i₁ h1 i₂ h2 hEq
      · rw [targetList_append_singleton_lt h1, targetList_append_singleton_eq] at hEq
        exact absurd hEq (hcol i₁ h1)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi₂ with h2 | rfl
      · rw [targetList_append_singleton_eq, targetList_append_singleton_lt h2] at hEq
        exact absurd hEq.symm (hcol i₂ h2)
      · rfl

/-! ### Step 2: Bounded-length valid extension -/

noncomputable def reqParity (p : List ℕ) (d : ℕ) : ℕ :=
  if h : ∃ i < p.length, targetList p i = startList p p.length + d then
    p.getD (Classical.choose h) 0 % 2
  else 0

lemma reqParity_eq_zero_or_one (p : List ℕ) (d : ℕ) :
    reqParity p d = 0 ∨ reqParity p d = 1 := by
  unfold reqParity
  split_ifs with h
  · exact Nat.mod_two_eq_zero_or_one _
  · exact Or.inl rfl

lemma reqParity_spec {p : List ℕ} (hp : ValidPrefix p) {i d : ℕ}
    (hi : i < p.length) (ht : targetList p i = startList p p.length + d) :
    reqParity p d = p.getD i 0 % 2 := by
  have hex : ∃ i' < p.length, targetList p i' = startList p p.length + d := ⟨i, hi, ht⟩
  unfold reqParity
  rw [dif_pos hex]
  obtain ⟨hi', ht'⟩ := Classical.choose_spec hex
  exact hp.2.2.2 _ hi' _ hi (ht'.trans ht.symm)

noncomputable def digitOf (p : List ℕ) {L : ℕ} (f : Fin L → Bool) (d : Fin L) : ℕ :=
  if reqParity p d.val = 0 then (if f d then 2 else 4) else (if f d then 1 else 3)

lemma digitOf_lt_ten (p : List ℕ) {L : ℕ} (f : Fin L → Bool) (d : Fin L) :
    digitOf p f d < 10 := by
  unfold digitOf
  split_ifs <;> omega

lemma digitOf_ne_zero (p : List ℕ) {L : ℕ} (f : Fin L → Bool) (d : Fin L) :
    digitOf p f d ≠ 0 := by
  unfold digitOf
  split_ifs <;> omega

lemma digitOf_mod_two (p : List ℕ) {L : ℕ} (f : Fin L → Bool) (d : Fin L) :
    digitOf p f d % 2 = reqParity p d.val := by
  rcases reqParity_eq_zero_or_one p d.val with h0 | h1
  · unfold digitOf; rw [if_pos h0, h0]; split_ifs <;> norm_num
  · unfold digitOf; rw [h1]; norm_num; split_ifs <;> norm_num

lemma digitOf_inj (p : List ℕ) {L : ℕ} {f g : Fin L → Bool}
    (h : ∀ d, digitOf p f d = digitOf p g d) : f = g := by
  funext d
  have hd := h d
  unfold digitOf at hd
  split_ifs at hd with h0 h1 h2 h3 h4 <;> simp_all

noncomputable def numOf (p : List ℕ) {L : ℕ} (f : Fin L → Bool) : ℕ :=
  Nat.ofDigits 10 (List.ofFn (digitOf p f)).reverse

lemma digits_numOf (p : List ℕ) {L : ℕ} (f : Fin L → Bool) :
    digits (numOf p f) = List.ofFn (digitOf p f) := by
  unfold digits numOf
  have hdigits : Nat.digits 10 (Nat.ofDigits 10 (List.ofFn (digitOf p f)).reverse) =
      (List.ofFn (digitOf p f)).reverse := by
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro x hx
      rw [List.mem_reverse, List.mem_ofFn] at hx
      obtain ⟨d, rfl⟩ := hx
      exact digitOf_lt_ten p f d
    · intro hne
      have hmem : (List.ofFn (digitOf p f)).reverse.getLast hne ∈
          (List.ofFn (digitOf p f)).reverse := List.getLast_mem hne
      rw [List.mem_reverse, List.mem_ofFn] at hmem
      obtain ⟨d, hd⟩ := hmem
      rw [← hd]
      exact digitOf_ne_zero p f d
  rw [hdigits, List.reverse_reverse]

lemma numOf_pos (p : List ℕ) {L : ℕ} (hL : 0 < L) (f : Fin L → Bool) : 0 < numOf p f := by
  by_contra h0
  have hzero : numOf p f = 0 := by omega
  have hlen : (digits (numOf p f)).length = L := by
    rw [digits_numOf, List.length_ofFn]
  rw [hzero] at hlen
  simp [digits] at hlen
  omega

lemma numOf_injective (p : List ℕ) {L : ℕ} : Function.Injective (@numOf p L) := by
  intro f g hfg
  have hdig : List.ofFn (digitOf p f) = List.ofFn (digitOf p g) := by
    rw [← digits_numOf p f, ← digits_numOf p g, hfg]
  apply digitOf_inj p
  intro d
  have h := congrArg (fun l => l[d.val]?) hdig
  simpa using h

lemma exists_valid_ext (p : List ℕ) (hp : ValidPrefix p) :
    ∃ v, ValidPrefix (p ++ [v]) ∧ (digits v).length = Nat.log 2 (2 * p.length) + 1 := by
  set n := p.length
  set L := Nat.log 2 (2 * n) + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have h2L : 2 * n < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) (2 * n)
  let S : Finset ℕ := Finset.univ.image (@numOf p L)
  have hS_card : S.card = 2 ^ L := by
    rw [Finset.card_image_of_injective _ (numOf_injective p), Finset.card_univ]
    simp
  let B₁ : Finset ℕ := p.toFinset
  let B₂ : Finset ℕ :=
    (Finset.range n).image (fun i => targetList p i + 1 - (startList p n + L))
  have hB1 : B₁.card ≤ n := List.toFinset_card_le p
  have hB2 : B₂.card ≤ n := (Finset.card_image_le).trans (by simp)
  have hB_card : (B₁ ∪ B₂).card < S.card := by
    have hu : (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le B₁ B₂
    omega
  have hne : (S \ (B₁ ∪ B₂)).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨v, hv⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_union] at hv
  rcases hv with ⟨hvS, hvNot⟩
  rw [Finset.mem_image] at hvS
  obtain ⟨f, _, rfl⟩ := hvS
  have hv_len : (digits (numOf p f)).length = L := by
    rw [digits_numOf, List.length_ofFn]
  have hv_pos : 0 < numOf p f := numOf_pos p hL_pos f
  have hv_mem : numOf p f ∉ p := by
    intro hmem
    exact hvNot (Or.inl (List.mem_toFinset.mpr hmem))
  refine ⟨numOf p f, ?_, hv_len⟩
  apply validPrefix_append_singleton hp hv_pos hv_mem
  · intro i hi idx hEq
    have hidxL : idx.val < L := by
      have := idx.isLt
      omega
    let d : Fin L := ⟨idx.val, hidxL⟩
    have hget : (digits (numOf p f)).get idx = digitOf p f d := by
      simp only [List.get_eq_getElem]
      have h1 : (digits (numOf p f))[idx.val] =
          (List.ofFn (digitOf p f))[idx.val]'(by rw [List.length_ofFn]; exact hidxL) := by
        congr 1
        exact digits_numOf p f
      rw [h1, List.getElem_ofFn]
    rw [hget, digitOf_mod_two]
    exact reqParity_spec hp hi hEq.symm
  · intro i hi hEq
    apply hvNot
    right
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
    rw [hv_len] at hEq
    dsimp only [n] at *
    omega

lemma exists_valid_ext_prop (p : List ℕ) (hp : ValidPrefix p) :
    ∃ v, ValidPrefix (p ++ [v]) :=
  let ⟨v, hv, _⟩ := exists_valid_ext p hp
  ⟨v, hv⟩

/-! ### Step 3: Greedy sequence, `Allowed`, and lexicographic minimality -/

section Greedy

open scoped Classical

noncomputable def prefixRec : (n : ℕ) → { p : List ℕ // p.length = n ∧ ValidPrefix p }
  | 0 => ⟨[], rfl, validPrefix_nil⟩
  | n + 1 =>
    let prev := prefixRec n
    ⟨prev.1 ++ [Nat.find (exists_valid_ext_prop prev.1 prev.2.2)],
      by simp [prev.2.1], Nat.find_spec (exists_valid_ext_prop prev.1 prev.2.2)⟩

noncomputable def greedyA (n : ℕ) : ℕ :=
  Nat.find (exists_valid_ext_prop (prefixRec n).1 (prefixRec n).2.2)

lemma prefixRec_succ (n : ℕ) : (prefixRec (n + 1)).1 = (prefixRec n).1 ++ [greedyA n] := rfl

lemma prefixRec_length (n : ℕ) : (prefixRec n).1.length = n := (prefixRec n).2.1

lemma prefixRec_valid (n : ℕ) : ValidPrefix (prefixRec n).1 := (prefixRec n).2.2

lemma greedyA_min {n v : ℕ} (hv : ValidPrefix ((prefixRec n).1 ++ [v])) : greedyA n ≤ v :=
  Nat.find_min' (exists_valid_ext_prop (prefixRec n).1 (prefixRec n).2.2) hv

end Greedy

lemma greedyA_digits_le (n : ℕ) : (digits (greedyA n)).length ≤ Nat.log 2 (2 * n) + 1 := by
  obtain ⟨v, hv, hlen⟩ := exists_valid_ext (prefixRec n).1 (prefixRec n).2.2
  rw [prefixRec_length] at hlen
  have hle : greedyA n ≤ v := greedyA_min hv
  exact (digits_length_mono hle).trans (le_of_eq hlen)

lemma prefixRec_getD {k i : ℕ} (hi : i < k) : (prefixRec k).1.getD i 0 = greedyA i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [prefixRec_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [getD_append_left (by rw [prefixRec_length]; exact hi')]
      exact ih hi'
    · have hlen := prefixRec_length i
      simp [List.getD_eq_getElem?_getD, hlen]

lemma startList_prefixRec {k i : ℕ} (hi : i ≤ k) :
    startList (prefixRec k).1 i = startOf greedyA i := by
  unfold startList startOf
  apply Finset.sum_congr rfl
  intro j hj
  rw [prefixRec_getD (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)]

lemma targetList_prefixRec {k i : ℕ} (hi : i < k) :
    targetList (prefixRec k).1 i = startOf greedyA (i + 1) + greedyA i - 1 := by
  unfold targetList
  rw [startList_prefixRec (Nat.succ_le_of_lt hi), prefixRec_getD hi]

lemma greedyA_pos (i : ℕ) : 0 < greedyA i := by
  have hv := prefixRec_valid (i + 1)
  apply hv.2.1
  rw [prefixRec_succ]
  simp

lemma greedyA_injective : Function.Injective greedyA := by
  intro i j hij
  let k := max i j + 1
  have hi : i < (prefixRec k).1.length := by rw [prefixRec_length]; omega
  have hj : j < (prefixRec k).1.length := by rw [prefixRec_length]; omega
  have hnodup := (prefixRec_valid k).1
  have hgi : (prefixRec k).1[i]'hi = greedyA i := by
    rw [← prefixRec_getD (by omega : i < k), List.getD_eq_getElem _ _ hi]
  have hgj : (prefixRec k).1[j]'hj = greedyA j := by
    rw [← prefixRec_getD (by omega : j < k), List.getD_eq_getElem _ _ hj]
  have heq : (prefixRec k).1[i]'hi = (prefixRec k).1[j]'hj := by rw [hgi, hgj, hij]
  exact (List.Nodup.getElem_inj_iff hnodup).mp heq

lemma greedyA_allowed : Allowed greedyA := by
  refine ⟨greedyA_injective, greedyA_pos, ?_⟩
  intro i
  set t := startOf greedyA (i + 1) + greedyA i - 1
  let K := max (i + 1) (t + 1)
  have hiK : i < K := by omega
  have htK : t < startOf greedyA K := lt_of_lt_of_le (by omega : t < K) (ge_of_startOf greedyA_pos K)
  obtain ⟨j, hjK, idx, hidx⟩ := exists_digitAt_of_lt_startOf greedyA K t htK
  refine ⟨(digits (greedyA j)).get idx, ⟨j, idx, hidx, rfl⟩, ?_⟩
  have hv := (prefixRec_valid K).2.2.1
  have hlenK := prefixRec_length K
  have hgj : (prefixRec K).1.getD j 0 = greedyA j := prefixRec_getD hjK
  have hgi : (prefixRec K).1.getD i 0 = greedyA i := prefixRec_getD hiK
  let idx' : Fin (digits ((prefixRec K).1.getD j 0)).length := ⟨idx.val, by rw [hgj]; exact idx.isLt⟩
  have hEq : startList (prefixRec K).1 j + idx'.val = targetList (prefixRec K).1 i := by
    rw [startList_prefixRec (le_of_lt hjK), targetList_prefixRec hiK]
    exact hidx
  have hmod := hv i (by omega) j (by omega) idx' hEq
  rw [hgi] at hmod
  have hget : (digits ((prefixRec K).1.getD j 0)).get idx' = (digits (greedyA j)).get idx := by
    simp only [List.get_eq_getElem, idx']
    congr 1
    rw [hgj]
  rwa [hget] at hmod

lemma validPrefix_of_allowed {b : ℕ → ℕ} (hb : Allowed b) (n : ℕ) :
    ValidPrefix (List.ofFn (fun i : Fin n => b i)) := by
  set p := List.ofFn (fun i : Fin n => b i)
  have hplen : p.length = n := List.length_ofFn
  have hpget : ∀ i < n, p.getD i 0 = b i := by
    intro i hi
    simp [p, List.getD_eq_getElem?_getD, hi]
  have hpstart : ∀ i ≤ n, startList p i = startOf b i := by
    intro i hi
    unfold startList startOf
    apply Finset.sum_congr rfl
    intro j hj
    rw [hpget j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)]
  have hptarget : ∀ i < n, targetList p i = startOf b (i + 1) + b i - 1 := by
    intro i hi
    unfold targetList
    rw [hpstart (i + 1) (Nat.succ_le_of_lt hi), hpget i hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_ofFn]
    intro i j hij
    exact Fin.ext (hb.1 hij)
  · intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hb.2.1 i.val
  · intro i hi j hj idx hEq
    rw [hplen] at hi hj
    rw [hpstart j (le_of_lt hj), hptarget i hi] at hEq
    have hgj := hpget j hj
    have hgi := hpget i hi
    let idx' : Fin (digits (b j)).length := ⟨idx.val, by rw [← hgj]; exact idx.isLt⟩
    have hget : (digits (p.getD j 0)).get idx = (digits (b j)).get idx' := by
      simp only [List.get_eq_getElem, idx']
      congr 1
      rw [hgj]
    have hdat : DigitAt b (startOf b (i + 1) + b i - 1) ((digits (b j)).get idx') :=
      ⟨j, idx', hEq, rfl⟩
    obtain ⟨d, hd_at, hd_mod⟩ := hb.2.2 i
    have hdeq := digitAt_unique b hdat hd_at
    rw [hget, hgi, hdeq, hd_mod]
  · intro i₁ hi₁ i₂ hi₂ hEq
    rw [hplen] at hi₁ hi₂
    rw [hptarget i₁ hi₁, hptarget i₂ hi₂] at hEq
    rw [hpget i₁ hi₁, hpget i₂ hi₂]
    obtain ⟨d₁, h1_at, h1_mod⟩ := hb.2.2 i₁
    obtain ⟨d₂, h2_at, h2_mod⟩ := hb.2.2 i₂
    rw [hEq] at h1_at
    have hdeq := digitAt_unique b h1_at h2_at
    rw [← h1_mod, ← h2_mod, hdeq]

lemma greedyA_lex_min (b : ℕ → ℕ) (hb : Allowed b) : greedyA = b ∨ Earlier greedyA b := by
  classical
  by_cases heq : greedyA = b
  · exact Or.inl heq
  · right
    have hne : ∃ i, greedyA i ≠ b i := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    let i := Nat.find hne
    have hi_ne : greedyA i ≠ b i := Nat.find_spec hne
    have hlt_eq : ∀ j < i, greedyA j = b j := by
      intro j hj
      by_contra hneq
      exact Nat.find_min hne hj hneq
    have hpref : (prefixRec i).1 ++ [b i] = List.ofFn (fun k : Fin (i + 1) => b k) := by
      apply List.ext_getElem
      · simp [prefixRec_length]
      · intro j hj1 hj2
        simp only [List.length_ofFn] at hj2
        rw [List.getElem_ofFn]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj' | rfl
        · have hjlen : j < (prefixRec i).1.length := by rw [prefixRec_length]; exact hj'
          rw [List.getElem_append_left hjlen, ← List.getD_eq_getElem _ 0 hjlen,
            prefixRec_getD hj', hlt_eq j hj']
        · have hlen := prefixRec_length i
          rw [List.getElem_append_right (by omega)]
          simp [hlen]
    have hval : ValidPrefix ((prefixRec i).1 ++ [b i]) := by
      rw [hpref]
      exact validPrefix_of_allowed hb (i + 1)
    have hle : greedyA i ≤ b i := greedyA_min hval
    exact ⟨i, hlt_eq, lt_of_le_of_ne hle hi_ne⟩

/-! ### Step 4: Surjectivity via block pigeonhole -/

lemma exists_gt_of_injective {f : ℕ → ℕ} (hf : Function.Injective f) (B : ℕ) :
    ∃ N, ∀ j ≥ N, B < f j := by
  have hfin : (f ⁻¹' Set.Iic B).Finite := (Set.finite_Iic B).preimage hf.injOn
  let F := hfin.toFinset
  refine ⟨F.sup id + 1, ?_⟩
  intro j hj
  by_contra hle
  push Not at hle
  have hjF : j ∈ F := hfin.mem_toFinset.mpr hle
  have hsup : j ≤ F.sup id := Finset.le_sup (f := id) hjF
  omega

lemma sq_le_two_pow : ∀ n ≥ 4, n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hn with h4 | hgt
    · have hk : k = 3 := by omega
      subst hk; norm_num
    · have hk4 : 4 ≤ k := by omega
      have hih := ih hk4
      have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hstep
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (k + 1) := by ring

lemma greedyA_surjective (m : ℕ) (hm : 0 < m) : ∃ i, greedyA i = m := by
  classical
  by_contra hmiss
  push Not at hmiss
  set Lm := (digits m).length
  set W := Lm + m
  have hW_pos : 0 < W := by omega
  obtain ⟨N₁, hN₁⟩ := exists_gt_of_injective greedyA_injective (max m (10 ^ W))
  have hgt_m : ∀ j ≥ N₁, m < greedyA j := fun j hj =>
    lt_of_le_of_lt (le_max_left _ _) (hN₁ j hj)
  have hlen_gt : ∀ j ≥ N₁, W + 1 ≤ (digits (greedyA j)).length := fun j hj =>
    digits_length_ge_of_pow_le (le_of_lt (lt_of_le_of_lt (le_max_right _ _) (hN₁ j hj)))
  let target : ℕ → ℕ := fun r => startOf greedyA (r + 1) + greedyA r - 1
  -- Every index i ≥ N₁ must have some r < i whose target falls in [startOf i, startOf i + W)
  have hhit : ∀ i ≥ N₁, ∃ r < i, startOf greedyA i ≤ target r ∧ target r < startOf greedyA i + W := by
    intro i hi
    by_contra hno
    push Not at hno
    have hnotmem : m ∉ (prefixRec i).1 := by
      intro hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨j, hj, hgj⟩ := hmem
      have hji : j < i := by rwa [prefixRec_length] at hj
      have h1 : (prefixRec i).1.getD j 0 = m := by
        rw [List.getD_eq_getElem _ _ hj, hgj]
      rw [prefixRec_getD hji] at h1
      exact hmiss j h1
    have hval : ValidPrefix ((prefixRec i).1 ++ [m]) := by
      apply validPrefix_append_singleton (prefixRec_valid i) hm hnotmem
      · intro r hr idx hEq
        rw [prefixRec_length] at hr hEq
        rw [startList_prefixRec le_rfl, targetList_prefixRec hr] at hEq
        have hlt := idx.isLt
        have hbad := hno r hr (by dsimp only [target]; omega)
        dsimp only [target, W, Lm] at hbad ⊢
        omega
      · intro r hr hEq
        rw [prefixRec_length] at hr hEq
        rw [startList_prefixRec le_rfl, targetList_prefixRec hr] at hEq
        have hbad := hno r hr (by dsimp only [target]; omega)
        dsimp only [target, W, Lm] at hbad ⊢
        omega
    have hle := greedyA_min hval
    have hgt := hgt_m i hi
    omega
  -- Block pigeonhole setup
  set M := N₁ + 1
  have hM_pos : 0 < M := Nat.succ_pos N₁
  set A := M * M
  set C := N₁ + 2 * M * M + 2 * M
  set E := max 4 (A + C)
  have hE4 : 4 ≤ E := le_max_left _ _
  have hEAC : A + C ≤ E := le_max_right _ _
  set K := 2 ^ E
  set D := E + 2
  set B_cnt := M * D + 2
  have hKB : N₁ + B_cnt * M ≤ K := by
    have hsq : E ^ 2 ≤ K := sq_le_two_pow E hE4
    have hlhs : N₁ + B_cnt * M = A * E + C := by
      dsimp only [B_cnt, D, A, C]
      ring
    rw [hlhs]
    have h1 : A * E + C ≤ (A + C) * E := by nlinarith
    have h2 : (A + C) * E ≤ E ^ 2 := by nlinarith
    exact le_trans (le_trans h1 h2) hsq
  have hdigK : ∀ u < K, (digits (greedyA u)).length ≤ D := by
    intro u hu
    have h1 := greedyA_digits_le u
    have h2 : 2 * u ≤ 2 ^ (E + 1) := by
      have : 2 * K = 2 ^ (E + 1) := by dsimp only [K]; ring
      omega
    have h3 : Nat.log 2 (2 * u) ≤ E + 1 := by
      calc Nat.log 2 (2 * u) ≤ Nat.log 2 (2 ^ (E + 1)) := Nat.log_mono_right h2
        _ = E + 1 := Nat.log_pow (by norm_num) (E + 1)
    omega
  let Small : Finset ℕ := (Finset.range K).filter (fun j => greedyA j ≤ M * D)
  have hSmall_card : Small.card ≤ M * D + 1 := by
    have hle := Finset.card_le_card_of_injOn greedyA
      (s := Small) (t := Finset.range (M * D + 1))
      (fun j hj => by
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)))
      greedyA_injective.injOn
    simpa using hle
  -- Find a block of length M containing no elements of Small
  have hblock : ∃ t < B_cnt, ∀ j ∈ Finset.Ico (N₁ + t * M) (N₁ + (t + 1) * M),
      M * D < greedyA j := by
    by_contra hall
    push Not at hall
    have hpick : ∀ t : ℕ, t < B_cnt →
        ∃ j ∈ Finset.Ico (N₁ + t * M) (N₁ + (t + 1) * M), greedyA j ≤ M * D := hall
    let f : ℕ → ℕ := fun t =>
      if h : t < B_cnt then Classical.choose (hpick t h) else 0
    have hf_mem : Set.MapsTo f (Finset.range B_cnt : Set ℕ) (Small : Set ℕ) := by
      intro t ht
      have ht' : t < B_cnt := Finset.mem_range.mp (Finset.mem_coe.mp ht)
      have hspec := Classical.choose_spec (hpick t ht')
      rw [Finset.mem_coe]
      dsimp only [f]
      rw [dif_pos ht']
      rw [Finset.mem_Ico] at hspec
      rw [Finset.mem_filter, Finset.mem_range]
      have hltK : Classical.choose (hpick t ht') < K := by
        have htm : (t + 1) * M ≤ B_cnt * M := Nat.mul_le_mul_right M ht'
        omega
      exact ⟨hltK, hspec.2⟩
    have hf_inj : Set.InjOn f (Finset.range B_cnt) := by
      intro t₁ ht₁ t₂ ht₂ hfeq
      have ht₁' : t₁ < B_cnt := Finset.mem_range.mp (Finset.mem_coe.mp ht₁)
      have ht₂' : t₂ < B_cnt := Finset.mem_range.mp (Finset.mem_coe.mp ht₂)
      dsimp only [f] at hfeq
      rw [dif_pos ht₁', dif_pos ht₂'] at hfeq
      have h1 := Finset.mem_Ico.mp (Classical.choose_spec (hpick t₁ ht₁')).1
      have h2 := Finset.mem_Ico.mp (Classical.choose_spec (hpick t₂ ht₂')).1
      rw [hfeq] at h1
      have hlt1 : t₁ * M < (t₂ + 1) * M := by omega
      have hlt2 : t₂ * M < (t₁ + 1) * M := by omega
      have h1' : t₁ < t₂ + 1 := Nat.lt_of_mul_lt_mul_right hlt1
      have h2' : t₂ < t₁ + 1 := Nat.lt_of_mul_lt_mul_right hlt2
      omega
    have hcard := Finset.card_le_card_of_injOn f hf_mem hf_inj
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨t, ht, hgood⟩ := hblock
  set L' := N₁ + t * M
  set K' := N₁ + (t + 1) * M
  have hK'K : K' ≤ K := by
    have htm : (t + 1) * M ≤ B_cnt * M := Nat.mul_le_mul_right M ht
    omega
  -- Every j ∈ [L', K') has target j ≥ startOf greedyA K'
  have hbig_target : ∀ j, L' ≤ j → j < K' → startOf greedyA K' ≤ target j := by
    intro j hj1 hj2
    have hgt : M * D < greedyA j := hgood j (Finset.mem_Ico.mpr ⟨hj1, hj2⟩)
    rw [startOf_add_sum_Ico greedyA (by omega : j + 1 ≤ K')]
    have hsum : ∑ u ∈ Finset.Ico (j + 1) K', (digits (greedyA u)).length ≤
        (Finset.Ico (j + 1) K').card * D := by
      calc ∑ u ∈ Finset.Ico (j + 1) K', (digits (greedyA u)).length
          ≤ ∑ _u ∈ Finset.Ico (j + 1) K', D := by
            apply Finset.sum_le_sum
            intro u hu
            exact hdigK u (lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 hK'K)
        _ = (Finset.Ico (j + 1) K').card * D := by simp
    rw [Nat.card_Ico] at hsum
    have hlen_le : K' - (j + 1) ≤ M := by
      dsimp only [K', L'] at *
      have : (t + 1) * M = t * M + M := by ring
      omega
    have hmul : (K' - (j + 1)) * D ≤ M * D := Nat.mul_le_mul_right D hlen_le
    dsimp only [target]
    have hpos_aj : 0 < greedyA j := greedyA_pos j
    omega
  -- Map each i ∈ [N₁, K') injectively to r_i ∈ [0, L')
  let rOf : ℕ → ℕ := fun i =>
    if h : N₁ ≤ i then Classical.choose (hhit i h) else 0
  have hr_maps : Set.MapsTo rOf (Finset.Ico N₁ K' : Set ℕ) (Finset.range L' : Set ℕ) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_Ico] at hi
    rw [Finset.mem_coe]
    dsimp only [rOf]
    rw [dif_pos hi.1]
    obtain ⟨hrlt, _, hrt_lt⟩ := Classical.choose_spec (hhit i hi.1)
    have hltK' : Classical.choose (hhit i hi.1) < K' := lt_trans hrlt hi.2
    have hst_lt : target (Classical.choose (hhit i hi.1)) < startOf greedyA K' := by
      have hle1 : startOf greedyA (i + 1) ≤ startOf greedyA K' :=
        startOf_mono greedyA (Nat.succ_le_of_lt hi.2)
      rw [startOf_succ] at hle1
      have hlen_i := hlen_gt i hi.1
      omega
    rw [Finset.mem_range]
    by_contra hge
    push Not at hge
    have hbig := hbig_target _ hge hltK'
    omega
  have hr_inj : Set.InjOn rOf (Finset.Ico N₁ K') := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂
    dsimp only [rOf] at heq
    rw [dif_pos hi₁.1, dif_pos hi₂.1] at heq
    obtain ⟨_, h1_lo, h1_hi⟩ := Classical.choose_spec (hhit i₁ hi₁.1)
    obtain ⟨_, h2_lo, h2_hi⟩ := Classical.choose_spec (hhit i₂ hi₂.1)
    rw [heq] at h1_lo h1_hi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : startOf greedyA (i₁ + 1) ≤ startOf greedyA i₂ := startOf_mono greedyA hlt
      rw [startOf_succ] at hle
      have := hlen_gt i₁ hi₁.1
      omega
    · have hle : startOf greedyA (i₂ + 1) ≤ startOf greedyA i₁ := startOf_mono greedyA hgt
      rw [startOf_succ] at hle
      have := hlen_gt i₂ hi₂.1
      omega
  have hcontra := Finset.card_le_card_of_injOn rOf hr_maps hr_inj
  rw [Nat.card_Ico, Finset.card_range] at hcontra
  have hK'L' : K' - N₁ = L' + 1 := by
    dsimp only [K', L', M]
    have : (t + 1) * (N₁ + 1) = t * (N₁ + 1) + (N₁ + 1) := by ring
    omega
  omega

end OMA.A322466Proof

open OMA.A322466Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a322466.main :=
  ⟨greedyA, greedyA_allowed, greedyA_lex_min, greedyA_surjective⟩
