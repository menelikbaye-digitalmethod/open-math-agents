import OMAStatements.S_oeis_a202272

open OMA.S_oeis_a202272
open scoped BigOperators List

namespace A202272

private theorem core_digits (fuel n : ℕ) (a : List Char)
    (hn : 0 < n) (hf : n < fuel) :
    Nat.toDigitsCore 10 fuel n a = (Nat.digits 10 n).reverse.map Nat.digitChar ++ a := by
  induction fuel generalizing n a with
  | zero => omega
  | succ f ih =>
    rw [Nat.toDigitsCore, Nat.digits_def' (by decide : 1 < 10) hn]
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    split
    · rename_i h
      simp [h]
    · rename_i h
      apply ih
      · omega
      · omega

private theorem toDigits_eq (n : ℕ) (hn : 0 < n) :
    Nat.toDigits 10 n = (Nat.digits 10 n).reverse.map Nat.digitChar := by
  unfold Nat.toDigits
  rw [core_digits _ _ _ hn (by omega), List.append_nil]

private theorem char_inj (a b : ℕ) (ha : a < 10) (hb : b < 10)
    (h : Nat.digitChar a = Nat.digitChar b) : a = b := by
  interval_cases a <;> interval_cases b <;> first | rfl | contradiction

private theorem unmap_infix {u v : List ℕ} (hu : ∀ x ∈ u, x < 10)
    (hv : ∀ x ∈ v, x < 10) (h : u.map Nat.digitChar <:+: v.map Nat.digitChar) :
    u <:+: v := by
  rcases List.infix_iff_getElem?.mp h with ⟨i, hi, he⟩
  simp only [List.length_map] at hi
  refine List.infix_iff_getElem?.mpr ⟨i, hi, ?_⟩
  intro j hj
  have hj' : j < u.length := by simpa using hj
  have hij : j + i < v.length := by omega
  have hh := he j (by simpa)
  simp only [List.getElem?_map, List.getElem_map,
    List.getElem?_eq_getElem hij, Option.map_some, Option.some.injEq] at hh
  rw [List.getElem?_eq_getElem hij]
  exact congrArg some (char_inj v[j+i] u[j] (hv _ (List.getElem_mem _))
    (hu _ (List.getElem_mem _)) hh)

private theorem positions {u v : List ℕ} (h : u <+ v) :
    ∃ S : Finset (Fin v.length), (∑ i ∈ S, v[i]) = u.sum := by
  induction h with
  | slnil => exact ⟨∅, by simp⟩
  | @cons u v a h ih =>
    obtain ⟨S, hS⟩ := ih
    let e : Fin v.length ↪ Fin (a :: v).length :=
      ⟨Fin.succ, Fin.succ_injective _⟩
    exact ⟨S.map e, by simpa [e, Finset.sum_map] using hS⟩
  | @cons_cons u v a h ih =>
    obtain ⟨S, hS⟩ := ih
    let e : Fin v.length ↪ Fin (a :: v).length :=
      ⟨Fin.succ, Fin.succ_injective _⟩
    have hz : (0 : Fin (a :: v).length) ∉ S.map e := by
      simp [e, Fin.succ_ne_zero]
    refine ⟨insert 0 (S.map e), ?_⟩
    simpa [Finset.sum_insert hz, Finset.sum_map, e] using congrArg (a + ·) hS

private theorem digits_infix {n : ℕ} (hn : 0 < n) (hp : P n)
    {u : List ℕ} (hu : u <+ Nat.digits 10 n) (hs : 0 < u.sum) :
    (Nat.digits 10 u.sum).reverse <:+: (Nat.digits 10 n).reverse := by
  obtain ⟨S, hS⟩ := positions hu
  have hne : S.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hS
    omega
  have h := hp S hne
  rw [hS, toDigits_eq _ hs, toDigits_eq _ hn] at h
  apply unmap_infix _ _ h <;> intro x hx <;> exact Nat.digits_lt_base (by decide) (by simpa using hx)


/-- The distinct positive digits must contain every nonzero digit of each of their subset sums. -/
private def allowed (s : List ℕ) : Bool :=
  s.sublists.all fun t => (Nat.digits 10 t.sum).all fun d => d == 0 || s.contains d

private def alphabet : List ℕ := [1,2,3,4,5,6,7,8,9]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem finite_support :
    (alphabet.sublists.all fun s =>
      !(allowed s) || (s.length ≤ 1) || s == [1,9] || s == alphabet) = true := by
  decide

private theorem support_options {s : List ℕ} (h : s <+ alphabet) (ha : allowed s = true) :
    (s.length ≤ 1 ∨ s = [1,9]) ∨ s = alphabet := by
  have hh := List.all_eq_true.mp finite_support s (List.mem_sublists.mpr h)
  simpa [ha] using hh

private theorem complete_extend {l : List ℕ} (h : ∀ m ≤ l.sum, ∃ t, t <+ l ∧ t.sum = m)
    {a : ℕ} (ha : a ≤ l.sum + 1) :
    ∀ m ≤ (a :: l).sum, ∃ t, t <+ a :: l ∧ t.sum = m := by
  intro m hm
  by_cases hm' : m ≤ l.sum
  · obtain ⟨t, ht, rfl⟩ := h m hm'
    exact ⟨t, ht.cons a, rfl⟩
  · obtain ⟨t, ht, hts⟩ := h (m-a) (by simp at hm; omega)
    exact ⟨a :: t, ht.cons_cons a, by simp; omega⟩

private theorem complete_alphabet :
    ∀ m ≤ alphabet.sum, ∃ t, t <+ alphabet.reverse ∧ t.sum = m := by
  change ∀ m ≤ 45, ∃ t, t <+ [9,8,7,6,5,4,3,2,1] ∧ t.sum = m
  have h : ∀ m ≤ ([] : List ℕ).sum, ∃ t, t <+ [] ∧ t.sum = m := by
    intro m hm
    exact ⟨[], .slnil, by simp at hm; simp [hm]⟩
  exact complete_extend (complete_extend (complete_extend (complete_extend
    (complete_extend (complete_extend (complete_extend (complete_extend
      (complete_extend h (a := 1) (by decide)) (a := 2) (by decide))
      (a := 3) (by decide)) (a := 4) (by decide)) (a := 5) (by decide))
      (a := 6) (by decide)) (a := 7) (by decide)) (a := 8) (by decide))
      (a := 9) (by decide)

private theorem complete_tail {l : List ℕ} (hl : ∀ a ∈ l, a < 10) :
    ∀ m ≤ (l ++ alphabet.reverse).sum, ∃ t, t <+ l ++ alphabet.reverse ∧ t.sum = m := by
  induction l with
  | nil => exact complete_alphabet
  | cons a l ih =>
    apply complete_extend (ih fun x hx => hl x (by simp [hx]))
    have ha := hl a (by simp)
    simp [alphabet]
    omega


/-- At each starting position, at most one word of the given length can occur. -/
private def windows (k : ℕ) : List ℕ → Finset (List ℕ)
  | [] => ∅
  | a :: l => insert ((a :: l).take (k + 1)) (windows k l)

private theorem mem_windows {k : ℕ} {u v : List ℕ}
    (h : u <:+: v) (hl : u.length = k + 1) : u ∈ windows k v := by
  obtain ⟨p, s, rfl⟩ := h
  induction p with
  | nil =>
    simp only [List.nil_append]
    cases u with
    | nil => simp at hl
    | cons a u =>
      simp only [List.cons_append, windows, Finset.mem_insert]
      left
      rw [← hl, ← List.cons_append, List.take_left]
  | cons a p ih =>
    exact Finset.mem_insert_of_mem ih

private theorem windows_cost (k : ℕ) (v : List ℕ) :
    (∑ u ∈ windows k v, u.headD 0) ≤ v.sum := by
  induction v with
  | nil => simp [windows]
  | cons a v ih =>
    simp only [windows, List.take_succ_cons, List.sum_cons]
    by_cases h : a :: v.take k ∈ windows k v
    · rw [Finset.insert_eq_of_mem h]
      omega
    · rw [Finset.sum_insert h, List.headD_cons]
      omega

private theorem block_cost (k d : ℕ) (v : List ℕ) (hd : d < 10)
    (h : ∀ m, 0 < m → m < (d+1)*10^k → (Nat.digits 10 m).reverse <:+: v) :
    (∑ a ∈ Finset.Icc 1 d, a) * 10^k ≤ v.sum := by
  let q := 10^k
  have hq : 0 < q := by dsimp [q]; positivity
  let I := Finset.Icc 1 d ×ˢ Finset.range q
  let f : ℕ × ℕ → List ℕ := fun p => (Nat.digits 10 (p.1*q+p.2)).reverse
  have bounds (p : ℕ × ℕ) (hp : p ∈ I) :
      q ≤ p.1*q+p.2 ∧ p.1*q+p.2 < (d+1)*q ∧ p.2 < q := by
    simp only [I, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    refine ⟨?_, ?_, hp.2⟩
    · have := Nat.mul_le_mul_right q hp.1.1
      omega
    · have := Nat.mul_le_mul_right q hp.1.2
      rw [Nat.add_mul, one_mul]
      omega
  have hlen (p : ℕ × ℕ) (hp : p ∈ I) : (f p).length = k+1 := by
    obtain ⟨hlo, hhi, -⟩ := bounds p hp
    have hh : p.1*q+p.2 < 10^(k+1) := by
      rw [pow_succ]
      simpa only [q, Nat.mul_comm] using hhi.trans_le (Nat.mul_le_mul_right q (show d+1 ≤ 10 by omega))
    simp only [f, List.length_reverse]
    have lb := (Nat.lt_digits_length_iff (by decide : 1 < 10) (p.1*q+p.2)).2 hlo
    have ub := (Nat.digits_length_le_iff (by decide : 1 < 10) (p.1*q+p.2)).2 hh
    omega
  have hhead (p : ℕ × ℕ) (hp : p ∈ I) : (f p).headD 0 = p.1 := by
    have hl := hlen p hp
    have hd' : (Nat.digits 10 (p.1*q+p.2)).length = k+1 := by simpa [f] using hl
    have hget : (f p)[0]'(by omega) = p.1 := by
      dsimp [f]
      rw [List.getElem_reverse]
      have hidx : (Nat.digits 10 (p.1*q+p.2)).length - 1 - 0 = k := by omega
      rw [← List.getD_eq_getElem, hidx, Nat.getD_digits _ _ (by decide : 2 ≤ 10)]
      change (p.1*q+p.2) / q % 10 = p.1
      rw [Nat.mul_comm p.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt (bounds p hp).2.2, add_zero, Nat.mod_eq_of_lt]
      exact lt_of_le_of_lt (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).2 hd
    cases he : f p with
    | nil => simp [he] at hl
    | cons a l => simpa [he] using hget
  have hsub : I.image f ⊆ windows k v := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact mem_windows (h _ (lt_of_lt_of_le hq (bounds p hp).1) (bounds p hp).2.1) (hlen p hp)
  have hinj : Set.InjOn f I := by
    intro a ha b hb hab
    have hfirst : a.1 = b.1 := (hhead a ha).symm.trans ((congrArg (·.headD 0) hab).trans (hhead b hb))
    have hnum : a.1*q+a.2 = b.1*q+b.2 := by
      have hh := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) hab
      simpa [f, Nat.ofDigits_digits] using hh
    exact Prod.ext hfirst (by rw [hfirst] at hnum; omega)
  calc
    _ = ∑ p ∈ I, p.1 := by
      simp only [I, Finset.sum_product, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      change _ = ∑ x ∈ Finset.Icc 1 d, q * x
      rw [← Finset.mul_sum]
      exact Nat.mul_comm _ _
    _ = ∑ u ∈ I.image f, u.headD 0 := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun p hp => (hhead p hp).symm)
    _ ≤ ∑ u ∈ windows k v, u.headD 0 := Finset.sum_le_sum_of_subset hsub
    _ ≤ v.sum := windows_cost _ _


/-- Complete coverage forces the digit sum to exceed every power of ten. -/
private theorem full_impossible {v : List ℕ}
    (hs : ∀ m, 0 < m → m ≤ v.sum → (Nat.digits 10 m).reverse <:+: v)
    (hb : 45 ≤ v.sum) : False := by
  have h : ∀ k : ℕ, 45*10^k ≤ v.sum := by
    intro k
    induction k with
    | zero => simpa using hb
    | succ k ih =>
      let q := 10^k
      change 45*q ≤ v.sum at ih
      have he : 10^(k+1) = 10*q := by simp [q, pow_succ, Nat.mul_comm]
      have b3 := block_cost (k+1) 3 v (by decide) (fun m hm hlt => hs m hm (by rw [he] at hlt; omega))
      have b3' : 60*q ≤ v.sum := by
        rw [he] at b3
        change 6*(10*q) ≤ v.sum at b3
        omega
      have b5 := block_cost (k+1) 5 v (by decide) (fun m hm hlt => hs m hm (by rw [he] at hlt; omega))
      have b5' : 150*q ≤ v.sum := by
        rw [he] at b5
        change 15*(10*q) ≤ v.sum at b5
        omega
      exact block_cost (k+1) 9 v (by decide) (fun m hm hlt => hs m hm (by rw [he] at hlt; omega))
  have hh := h (Nat.log 10 v.sum + 1)
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 10) v.sum
  omega

private theorem subperm_infix {n : ℕ} (hn : 0 < n) (hp : P n)
    {u : List ℕ} (hu : u <+~ Nat.digits 10 n) (hs : 0 < u.sum) :
    Nat.digits 10 u.sum <:+: Nat.digits 10 n := by
  obtain ⟨t, htu, htn⟩ := hu
  have h := digits_infix hn hp htn (htu.sum_eq.symm ▸ hs)
  rw [htu.sum_eq] at h
  exact List.reverse_infix.mp h

private theorem support_valid {n : ℕ} (hn : 0 < n) (hp : P n)
    {s : List ℕ} (hs : s.Nodup) (he : ∀ d, d ∈ s ↔ d ∈ Nat.digits 10 n ∧ d ≠ 0) :
    allowed s = true := by
  apply List.all_eq_true.mpr
  intro t ht
  apply List.all_eq_true.mpr
  intro d hd
  by_cases hz : d = 0
  · simp [hz]
  have ht' := (List.mem_sublists.mp ht).subperm.trans (hs.subperm fun d hd => ((he d).mp hd).1)
  have hpos : 0 < t.sum := by
    by_contra h
    have hz' : t.sum = 0 := by omega
    simp [hz'] at hd
  have hm := (subperm_infix hn hp ht' hpos).subset hd
  simp [(he d).mpr ⟨hm, hz⟩]

private theorem zeros {l : List ℕ} (h : l.filter (· != 0) = []) :
    ∃ j, l = List.replicate j 0 := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons a l ih =>
    by_cases ha : a = 0
    · subst a
      obtain ⟨j, rfl⟩ := ih (by simpa using h)
      exact ⟨j+1, rfl⟩
    · simp [ha] at h

private theorem one_digit {l : List ℕ} {a : ℕ} (h : l.filter (· != 0) = [a]) :
    ∃ i j, l = List.replicate i 0 ++ [a] ++ List.replicate j 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : b = 0
    · subst b
      obtain ⟨i, j, rfl⟩ := ih (by simpa using h)
      exact ⟨i+1, j, rfl⟩
    · simp [hb] at h
      obtain ⟨j, rfl⟩ := zeros (l := l) (by simpa using h.2)
      exact ⟨0, j, by simp [h.1]⟩

private theorem repeated {l : List ℕ} {a : ℕ} (h : 2 ≤ l.count a) : [a,a] <+~ l := by
  apply List.subperm_iff_count.mpr
  intro b
  by_cases hb : b = a
  · simpa [hb] using h
  · simp [Ne.symm hb]

private theorem no_repeat {n a : ℕ} (hn : 0 < n) (hp : P n)
    (ha : 0 < a) {s : List ℕ} (he : ∀ d, d ∈ s ↔ d ∈ Nat.digits 10 n ∧ d ≠ 0)
    (hbad : ∃ d ∈ Nat.digits 10 (a+a), d ≠ 0 ∧ d ∉ s) :
    (Nat.digits 10 n).count a ≤ 1 := by
  by_contra h
  obtain ⟨d, hd, hdz, hds⟩ := hbad
  have hi := subperm_infix hn hp (repeated (show 2 ≤ _ by omega)) (show 0 < [a,a].sum by simpa)
  exact hds ((he d).mpr ⟨hi.subset (by simpa using hd), hdz⟩)


private theorem length_one {l : List ℕ} (h : l.length ≤ 1) :
    l = [] ∨ ∃ a, l = [a] := by
  cases l with
  | nil => exact Or.inl rfl
  | cons a l =>
    cases l with
    | nil => exact Or.inr ⟨a, rfl⟩
    | cons b l => simp at h

private theorem single_form {n : ℕ} {s : List ℕ} (hn : 0 < n) (hp : P n)
    (he : ∀ d, d ∈ s ↔ d ∈ Nat.digits 10 n ∧ d ≠ 0) (hs : s.length ≤ 1) :
    Form n := by
  let l := Nat.digits 10 n
  have hf (d : ℕ) : d ∈ l.filter (· != 0) ↔ d ∈ s := by
    simp [l, he]
  have hz : l.filter (· != 0) ≠ [] := by
    intro h
    obtain ⟨j, hj⟩ := zeros h
    have hv := Nat.ofDigits_digits 10 n
    change Nat.ofDigits 10 l = n at hv
    rw [hj, Nat.ofDigits_replicate_zero] at hv
    omega
  rcases length_one hs with rfl | ⟨a, rfl⟩
  · exact False.elim (hz (List.eq_nil_iff_forall_not_mem.mpr (by simp [hf])))
  have ha := (he a).mp (by simp)
  have hab := Nat.digits_lt_base (by decide : 1 < 10) ha.1
  have haa : 0 < a := by omega
  have hbad : ∃ d ∈ Nat.digits 10 (a+a), d ≠ 0 ∧ d ∉ [a] := by
    interval_cases a <;> decide
  have hcnt := no_repeat hn hp haa he hbad
  have hperm : (l.filter (· != 0)) <+~ [a] := by
    apply List.subperm_iff_count.mpr
    intro b
    by_cases hb : b = a
    · subst b
      simpa using (List.filter_sublist.count_le a).trans hcnt
    · have hm : b ∉ l.filter (· != 0) := by simp [hf, hb]
      simp [List.count_eq_zero_of_not_mem hm]
  rcases List.subperm_singleton_iff.mp hperm with hh | hh
  · exact False.elim (hz hh)
  obtain ⟨i,j,h⟩ := one_digit hh
  refine Or.inl ⟨a,i,hab,?_⟩
  have hv := Nat.ofDigits_digits 10 n
  change Nat.ofDigits 10 l = n at hv
  rw [h, List.append_assoc, Nat.ofDigits_append, List.length_replicate,
    Nat.ofDigits_replicate_zero, zero_add, Nat.ofDigits_append_replicate_zero,
    Nat.ofDigits_singleton, Nat.mul_comm] at hv
  exact hv.symm

private theorem pair_form {n : ℕ} (hn : 0 < n) (hp : P n)
    (he : ∀ d, d ∈ [1,9] ↔ d ∈ Nat.digits 10 n ∧ d ≠ 0) : Form n := by
  let l := Nat.digits 10 n
  have h1 := no_repeat hn hp (a := 1) (by decide) he (by decide)
  have h9 := no_repeat hn hp (a := 9) (by decide) he (by decide)
  have hr : (l.filter (· != 0)).Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro d
    by_cases hd : d ∈ l.filter (· != 0)
    · have hh : d ∈ [1,9] := (he d).mpr (by simpa [l] using hd)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
      rcases hh with rfl | rfl
      · exact (List.filter_sublist.count_le _).trans h1
      · exact (List.filter_sublist.count_le _).trans h9
    · simp [List.count_eq_zero_of_not_mem hd]
  have hsub : [1,9] <+~ l := (by decide : ([1,9] : List ℕ).Nodup).subperm
    (fun d hd => ((he d).mp hd).1)
  have hin : [0,1] <:+: l :=
    subperm_infix hn hp hsub (by decide)
  obtain ⟨p,s,hl⟩ := hin
  have hfilter : (l.filter (· != 0)) = p.filter (· != 0) ++ 1 :: s.filter (· != 0) := by
    rw [← hl]
    simp
  have hlength : (l.filter (· != 0)).length = 2 := by
    have hmem (d : ℕ) : d ∈ l.filter (· != 0) ↔ d ∈ [1,9] := by simp [l, he]
    exact ((List.perm_ext_iff_of_nodup hr (by decide : ([1,9] : List ℕ).Nodup)).mpr hmem).length_eq
  have h9mem : 9 ∈ l.filter (· != 0) := by
    have hh := (he 9).mp (by simp)
    simpa [l] using hh.1
  rw [hfilter] at hlength h9mem
  have hcases :
      (p.filter (· != 0) = [9] ∧ s.filter (· != 0) = []) ∨
      (p.filter (· != 0) = [] ∧ s.filter (· != 0) = [9]) := by
    cases hpf : p.filter (· != 0) with
    | nil =>
      right
      refine ⟨rfl, ?_⟩
      cases hsf : s.filter (· != 0) with
      | nil => simp [hpf, hsf] at hlength
      | cons d t =>
        simp [hpf, hsf] at hlength h9mem
        simpa [hlength, eq_comm] using h9mem
    | cons d t =>
      left
      simp only [hpf, List.length_append, List.length_cons] at hlength
      have hh : t = [] ∧ s.filter (· != 0) = [] := by
        exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
      simpa [hpf, hh.1, hh.2, eq_comm] using h9mem
  have hv := Nat.ofDigits_digits 10 n
  change Nat.ofDigits 10 l = n at hv
  rcases hcases with ⟨hpa,hsa⟩ | ⟨hpa,hsa⟩
  · obtain ⟨i,j,hp'⟩ := one_digit hpa
    obtain ⟨t,hs'⟩ := zeros hsa
    refine Or.inr (Or.inl ⟨i+j+1,i,by omega,by omega,?_⟩)
    rw [← hl, hp', hs'] at hv
    simp [Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_replicate_zero,
      pow_succ, pow_add] at hv ⊢
    rw [← hv]
    ring
  · obtain ⟨z,hp'⟩ := zeros hpa
    obtain ⟨i,j,hs'⟩ := one_digit hsa
    refine Or.inr (Or.inr ⟨i,z,?_⟩)
    rw [← hl, hp', hs'] at hv
    simp [Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_replicate_zero,
      pow_succ] at hv ⊢
    rw [← hv]
    ring


private theorem classify (n : ℕ) (hp : P n) : Form n := by
  by_cases hn : n = 0
  · exact Or.inl ⟨0,0,by decide,by simp [hn]⟩
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  let l := Nat.digits 10 n
  let s := alphabet.filter l.contains
  have he (d : ℕ) : d ∈ s ↔ d ∈ l ∧ d ≠ 0 := by
    simp only [s, List.mem_filter, List.contains_iff_mem]
    constructor
    · rintro ⟨ha,hd⟩
      exact ⟨hd, fun h => by subst d; exact (by decide : 0 ∉ alphabet) ha⟩
    · rintro ⟨hd,hz⟩
      have hb := Nat.digits_lt_base (by decide : 1 < 10) hd
      refine ⟨?_,hd⟩
      interval_cases d <;> first | contradiction | decide
  have hsn : s.Nodup := (by decide : alphabet.Nodup).filter _
  rcases support_options (List.filter_sublist : s <+ alphabet) (support_valid hn' hp hsn he)
    with (hs | hs) | hs
  · exact single_form hn' hp he hs
  · apply pair_form hn' hp
    intro d
    rw [← hs]
    exact he d
  · exfalso
    have hsub : alphabet.reverse <+~ l := (by decide : alphabet.reverse.Nodup).subperm
      (fun d hd => ((he d).mp (by change d ∈ alphabet.filter l.contains; rw [hs]; exact List.mem_reverse.mp hd)).1)
    obtain ⟨w, hwp, hw⟩ := List.subperm_iff.mp hsub
    obtain ⟨r, hr⟩ := hw.exists_perm_append
    have hperm : r ++ alphabet.reverse ~ l :=
      List.perm_append_comm.trans (hr.symm.trans hwp)
    have hsum := hperm.sum_eq
    have hbound : 45 ≤ l.sum := by
      rw [← hsum, List.sum_append]
      change 45 ≤ r.sum + 45
      omega
    apply full_impossible (v := l.reverse) _ (by simpa using hbound)
    intro m hm hml
    obtain ⟨t, ht, hts⟩ := complete_tail
      (fun d hd => Nat.digits_lt_base (by decide : 1 < 10)
        (hperm.subset (List.mem_append.mpr (Or.inl hd)))) m
      (by simpa [hsum] using hml)
    have hi := subperm_infix hn' hp (ht.subperm.trans hperm.subperm) (by omega)
    rw [hts] at hi
    exact hi.reverse

end A202272

theorem OMA.solution : type_of% @OMA.S_oeis_a202272.main := A202272.classify
