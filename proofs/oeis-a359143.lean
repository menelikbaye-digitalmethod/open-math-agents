import OMAStatements.S_oeis_a359143
import Mathlib

/-!
For `B = 10^m` with `m ≥ 5`, a nonzero word of length at most `2 * B^2`
appends at most `21 * B * (2 * m + 2)` digits through its first erasure.
Each erasure removes a distinct digit from the surviving prefix of the
starting word. The total budget for ten erasures is at most `B^2`, so a
word of length at most `B^2` returns to that length bound at a later time.
-/

open Function

namespace OMA.SumAndErase

open OMA.S_oeis_a359143 (decimal step)

private def word (z : ℤ) : List ℕ :=
  if z < 0 then 0 :: decimal z.natAbs else decimal z.natAbs

private def value (l : List ℕ) : ℕ := Nat.ofDigits 10 l.reverse

private def encode (l : List ℕ) : ℤ :=
  if l.headD 0 = 0 then -(value l : ℤ) else (value l : ℤ)

private theorem step_eq (z : ℤ) :
    step z = encode
      (if (word z).headD 0 ∈ decimal (word z).sum then
        ((word z) ++ decimal (word z).sum).filter (· != (word z).headD 0)
      else (word z) ++ decimal (word z).sum) := by
  have h : ((10 : ℕ) : ℤ) = (10 : ℤ) := by norm_num
  simp only [step, word, encode, value, Nat.coe_ofDigits, h]
  split_ifs <;> rfl

private theorem decimal_lt {n d : ℕ} (h : d ∈ decimal n) : d < 10 := by
  by_cases hn : n = 0
  · subst n
    simp [decimal] at h
    omega
  · simp only [decimal, hn, if_false, List.mem_reverse] at h
    exact Nat.digits_lt_base (by decide) h

private theorem word_lt {z : ℤ} {d : ℕ} (h : d ∈ word z) : d < 10 := by
  by_cases hz : z < 0
  · simp only [word, if_pos hz, List.mem_cons] at h
    rcases h with rfl | h
    · decide
    · exact decimal_lt h
  · exact decimal_lt (by simpa only [word, if_neg hz] using h)

private theorem value_decimal (n : ℕ) : value (decimal n) = n := by
  by_cases h : n = 0
  · subst n
    decide
  · simp [value, decimal, h, Nat.ofDigits_digits]

private theorem value_zero_cons (l : List ℕ) : value (0 :: l) = value l :=
  Nat.ofDigits_reverse_zero_cons l

private theorem value_word (z : ℤ) : value (word z) = z.natAbs := by
  by_cases h : z < 0 <;> simp [word, h, value_zero_cons, value_decimal]

private theorem natAbs_encode (l : List ℕ) : (encode l).natAbs = value l := by
  unfold encode
  split <;> simp

private theorem value_cons_ne_zero {d : ℕ} (hd : d ≠ 0) (l : List ℕ) :
    value (d :: l) ≠ 0 := by
  unfold value
  rw [Nat.ofDigits_reverse_cons]
  exact Nat.ne_of_gt (by positivity)

private theorem digits_value_cons {d : ℕ} {l : List ℕ} (hd : d ≠ 0)
    (hl : ∀ a ∈ d :: l, a < 10) :
    (Nat.digits 10 (value (d :: l))).reverse = d :: l := by
  unfold value
  rw [Nat.digits_ofDigits 10 (by decide), List.reverse_reverse]
  · simpa only [List.mem_reverse] using hl
  · intro hn
    simpa [List.reverse_cons] using hd

private theorem decimal_value_cons {d : ℕ} {l : List ℕ} (hd : d ≠ 0)
    (hl : ∀ a ∈ d :: l, a < 10) : decimal (value (d :: l)) = d :: l := by
  simpa only [decimal, if_neg (value_cons_ne_zero hd l)] using digits_value_cons hd hl

private theorem decimal_value_suffix {l : List ℕ} (hl : ∀ a ∈ l, a < 10)
    (hv : value l ≠ 0) : 0 :: decimal (value l) <:+ 0 :: l := by
  induction l with
  | nil => exact False.elim (hv rfl)
  | cons d l ih =>
    by_cases hd : d = 0
    · subst d
      rw [value_zero_cons] at hv ⊢
      exact (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) hv).trans (List.suffix_cons _ _)
    · rw [decimal_value_cons hd hl]

private theorem word_encode_suffix {l : List ℕ} (hl : ∀ a ∈ l, a < 10)
    (hz : encode l ≠ 0) : word (encode l) <:+ l := by
  have hv : value l ≠ 0 := by
    intro h
    apply hz
    simp [encode, h]
  cases l with
  | nil => exact False.elim (hv rfl)
  | cons d l =>
    by_cases hd : d = 0
    · subst d
      have hneg : encode (0 :: l) < 0 := by
        simp [encode, show 0 < value (0 :: l) from Nat.pos_of_ne_zero hv]
      simp only [word, if_pos hneg, natAbs_encode, value_zero_cons] at *
      exact decimal_value_suffix (fun a ha => hl a (List.mem_cons_of_mem _ ha)) hv
    · have hpos : ¬ encode (d :: l) < 0 := by simp [encode, hd]
      simp [word, hpos, natAbs_encode, decimal_value_cons hd hl]

private theorem decimal_cons {n : ℕ} (hn : n ≠ 0) :
    ∃ d l, d ≠ 0 ∧ decimal n = d :: l := by
  have hd : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have h : (Nat.digits 10 n).reverse ≠ [] := by simpa using hd
  have hh := Nat.getLast_digit_ne_zero 10 hn
  rw [List.getLast_eq_head_reverse] at hh
  cases he : (Nat.digits 10 n).reverse with
  | nil => exact False.elim (h he)
  | cons d l => exact ⟨d, l, by simpa [he] using hh, by simp [decimal, hn, he]⟩

private theorem word_encode_append {z : ℤ} (hz : z ≠ 0) {r : List ℕ}
    (hr : ∀ a ∈ r, a < 10) :
    encode (word z ++ r) ≠ 0 ∧ word (encode (word z ++ r)) = word z ++ r := by
  have hn : z.natAbs ≠ 0 := by simpa using hz
  obtain ⟨d, l, hd, he⟩ := decimal_cons hn
  have hl (a : ℕ) (ha : a ∈ d :: (l ++ r)) : a < 10 := by
    rw [← List.cons_append, List.mem_append] at ha
    rcases ha with ha | ha
    · exact decimal_lt (he ▸ ha)
    · exact hr a ha
  have hv : 0 < value (d :: (l ++ r)) := Nat.pos_of_ne_zero (value_cons_ne_zero hd _)
  have hc := decimal_value_cons hd hl
  by_cases h : z < 0
  · have hg : word z ++ r = 0 :: d :: (l ++ r) := by simp [word, h, he]
    rw [hg]
    have hneg : encode (0 :: d :: (l ++ r)) < 0 := by
      simp [encode, value_zero_cons, hv]
    exact ⟨ne_of_lt hneg, by simp [word, hneg, natAbs_encode, value_zero_cons, hc]⟩
  · have hg : word z ++ r = d :: (l ++ r) := by simp [word, h, he]
    rw [hg]
    have hpos : 0 < encode (d :: (l ++ r)) := by simp [encode, hd, hv]
    exact ⟨ne_of_gt hpos, by simp [word, not_lt_of_gt hpos, natAbs_encode, hc]⟩

private theorem sum_bound {l : List ℕ} (hl : ∀ a ∈ l, a < 10) : l.sum ≤ 9 * l.length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd := hl d List.mem_cons_self
    have ht := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem word_sum_pos {z : ℤ} (hz : z ≠ 0) : 0 < (word z).sum := by
  have hn : z.natAbs ≠ 0 := by simpa using hz
  obtain ⟨d, l, hd, he⟩ := decimal_cons hn
  by_cases h : z < 0 <;> simp [word, h, he, Nat.pos_of_ne_zero hd]

private theorem decimal_sum_pos {n : ℕ} (hn : 0 < n) : 0 < (decimal n).sum := by
  obtain ⟨d, l, hd, he⟩ := decimal_cons (Nat.ne_of_gt hn)
  simp [he, Nat.pos_of_ne_zero hd]

private theorem decimal_length {n w : ℕ} (hn : n ≠ 0) (hw : n < 10 ^ w) :
    (decimal n).length ≤ w := by
  simpa [decimal, hn] using (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hw

/-- As long as no digit is erased, the sum follows this scalar recurrence. -/
private def advance (s : ℕ) : ℕ := s + (decimal s).sum

private def width (m : ℕ) : ℕ := 2 * m + 2
private def place (m : ℕ) : ℕ := 10 ^ m
private def limit (m : ℕ) : ℕ := place m ^ 2
private def cost (m : ℕ) : ℕ := 21 * place m * width m

private theorem place_pos (m : ℕ) : 0 < place m := by unfold place; positivity

private theorem place_large {m : ℕ} (hm : 5 ≤ m) : 1000 * width m ≤ place m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 5 ≤ m
    · have hi := ih h
      unfold place at hi ⊢
      unfold width at hi ⊢
      rw [pow_succ]
      omega
    · have : m = 4 := by omega
      subst m
      decide

private theorem cost_bound {m : ℕ} (hm : 5 ≤ m) : 10 * cost m ≤ limit m := by
  have hb := place_large hm
  have h : 210 * width m ≤ place m := by omega
  unfold cost limit
  calc
    10 * (21 * place m * width m) = (210 * width m) * place m := by ring
    _ ≤ place m * place m := Nat.mul_le_mul_right _ h
    _ = place m ^ 2 := by ring

/-- A window in which the digit at place `10^m` is fixed cannot be skipped
when each increment is at most `10^m`. -/
private theorem digit_hit {m s d : ℕ} (hm : 5 ≤ m) (hs : 0 < s)
    (hs' : s ≤ 18 * limit m) (hd : d < 10) :
    ∃ i ≤ 20 * place m,
      d ∈ decimal ((advance^[i]) s) ∧
        ∀ j ≤ i, (decimal ((advance^[j]) s)).length ≤ width m := by
  let B := place m
  let k := (s / (10 * B) + 1) * 10 + d
  let L := k * B
  let v (i : ℕ) := (advance^[i]) s
  have hB : 0 < B := place_pos m
  have hstep (i : ℕ) : v (i + 1) = v i + (decimal (v i)).sum := by
    exact iterate_succ_apply' advance i s
  have hv (i : ℕ) : s + i ≤ v i := by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      have h := decimal_sum_pos (show 0 < v i by omega)
      rw [hstep]
      omega
  have hdiv : s < (s / (10 * B) + 1) * (10 * B) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hlo : s < L := by
    dsimp [L, k]
    calc
      s < (s / (10 * B) + 1) * (10 * B) := hdiv
      _ = ((s / (10 * B) + 1) * 10) * B := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hhi : L ≤ s + 20 * B := by
    have hc : s / (10 * B) * (10 * B) ≤ s := Nat.div_mul_le_self _ _
    dsimp [L, k]
    nlinarith
  have hlim : L + B ≤ 10 ^ width m := by
    have hBB : B ≤ B ^ 2 := by
      simpa only [one_mul, pow_two] using Nat.mul_le_mul_right B (Nat.one_le_of_lt hB)
    have hpow : 10 ^ width m = 100 * B ^ 2 := by
      unfold width B place
      rw [pow_add, show 2 * m = m * 2 by omega, pow_mul]
      ring
    change s ≤ 18 * B ^ 2 at hs'
    omega
  have hex : ∃ i, L ≤ v i := ⟨20 * B, by have := hv (20 * B); omega⟩
  let i := Nat.find hex
  have hi : L ≤ v i := Nat.find_spec hex
  have hmin {j : ℕ} (hj : j < i) : v j < L :=
    Nat.lt_of_not_ge (Nat.find_min hex hj)
  have hib : i ≤ 20 * B := Nat.find_min' hex (by have := hv (20 * B); omega)
  have hin : i ≠ 0 := by
    intro he
    rw [he] at hi
    exact (Nat.not_le_of_lt hlo) hi
  have hlast : v i < L + B := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hin
    have hjL : v j < L := hmin (by omega)
    have hjlen : (decimal (v j)).length ≤ width m :=
      decimal_length (by have := hv j; omega) (by omega)
    have hjinc := (sum_bound (fun a ha => decimal_lt ha)).trans (Nat.mul_le_mul_left 9 hjlen)
    have hbig : 1000 * width m ≤ B := place_large hm
    rw [hj, hstep]
    omega
  have hk : v i / B = k := by
    apply Nat.div_eq_of_lt_le hi
    simpa only [Nat.add_mul, one_mul] using hlast
  have hki : v i / 10 ^ m % 10 = d := by
    change v i / B % 10 = d
    rw [hk]
    simp [k, Nat.add_mod, Nat.mod_eq_of_lt hd]
  have hvi : v i ≠ 0 := by have := hv i; omega
  have hindex : m < (Nat.digits 10 (v i)).length := by
    apply (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
    have hkB : B ≤ k * B := by
      have hkpos : 1 ≤ k := Nat.succ_le_of_lt (by dsimp [k]; positivity)
      simpa using Nat.mul_le_mul_right B hkpos
    exact hkB.trans hi
  have hdigit : d ∈ decimal (v i) := by
    simp only [decimal, if_neg hvi, List.mem_reverse]
    have hget := Nat.getD_digits (v i) m (by decide : 2 ≤ 10)
    rw [hki, List.getD_eq_getElem _ _ hindex] at hget
    exact hget ▸ List.getElem_mem hindex
  refine ⟨i, hib, hdigit, ?_⟩
  intro j hj
  change (decimal (v j)).length ≤ width m
  apply decimal_length (by have := hv j; omega)
  by_cases he : j = i
  · subst j
    omega
  · have := hmin (show j < i by omega)
    omega

private theorem word_nonempty (z : ℤ) : word z ≠ [] := by
  by_cases hz : z.natAbs = 0
  · have h : z = 0 := by simpa using hz
    subst z
    decide
  · obtain ⟨d, l, _, he⟩ := decimal_cons hz
    by_cases h : z < 0 <;> simp [word, h, he]

private theorem headD_append {p q : List ℕ} (h : p ≠ []) :
    (p ++ q).headD 0 = p.headD 0 := by
  cases p <;> simp_all

private theorem append_until {z : ℤ} (hz : z ≠ 0) {i w d : ℕ}
    (hd : (word z).headD 0 = d)
    (havoid : ∀ j < i, d ∉ decimal ((advance^[j]) (word z).sum))
    (hwidth : ∀ j < i, (decimal ((advance^[j]) (word z).sum)).length ≤ w) :
    ∃ r, (step^[i]) z ≠ 0 ∧ word ((step^[i]) z) = word z ++ r ∧
      (word ((step^[i]) z)).sum = (advance^[i]) (word z).sum ∧ r.length ≤ i * w := by
  induction i with
  | zero => exact ⟨[], by simpa using hz, by simp, rfl, by simp⟩
  | succ i ih =>
    obtain ⟨r, hn, he, hs, hr⟩ :=
      ih (fun j hj => havoid j (by omega)) (fun j hj => hwidth j (by omega))
    let l := decimal ((advance^[i]) (word z).sum)
    have hhead : (word ((step^[i]) z)).headD 0 = d := by
      rw [he, headD_append (word_nonempty z), hd]
    have hstep : (step^[i + 1]) z = encode (word ((step^[i]) z) ++ l) := by
      rw [iterate_succ_apply', step_eq, hhead, hs, if_neg (havoid i (by omega))]
    obtain ⟨hzn, hw⟩ := word_encode_append hn (fun a ha => decimal_lt ha)
    refine ⟨r ++ l, ?_, ?_, ?_, ?_⟩
    · rwa [hstep]
    · rw [hstep, hw, he, List.append_assoc]
    · rw [hstep, hw, List.sum_append, hs, iterate_succ_apply']
      rfl
    · have hlen : l.length ≤ w := hwidth i (by omega)
      rw [List.length_append, Nat.add_mul, one_mul]
      omega

private theorem split_suffix {l p q : List ℕ} (hl : l <:+ p ++ q) :
    ∃ p' q', l = p' ++ q' ∧ p' <:+ p ∧ q' <:+ q := by
  induction p with
  | nil => exact ⟨[], l, rfl, List.suffix_refl _, hl⟩
  | cons a p ih =>
    rw [List.cons_append, List.suffix_cons_iff] at hl
    rcases hl with h | h
    · exact ⟨a :: p, q, h, List.suffix_refl _, List.suffix_refl _⟩
    · obtain ⟨p', q', he, hp', hq'⟩ := ih h
      exact ⟨p', q', he, hp'.trans (List.suffix_cons _ _), hq'⟩

/-- While the original prefix is nonempty, its leading digit is erased in
one phase. Both filtering and dropping excess leading zeros can only shorten
the surviving prefix and suffix. -/
private theorem erase_phase {m : ℕ} (hm : 5 ≤ m) {z : ℤ} (hz : z ≠ 0)
    {p q : List ℕ} (he : word z = p ++ q) (hp : p ≠ [])
    (hlen : (word z).length ≤ 2 * limit m) :
    ∃ t > 0, (step^[t]) z = 0 ∨
      ∃ p' q', word ((step^[t]) z) = p' ++ q' ∧
        p'.length ≤ p.length ∧ p'.toFinset.card < p.toFinset.card ∧
        q'.length ≤ q.length + cost m := by
  let d := p.headD 0
  have hd : (word z).headD 0 = d := by rw [he, headD_append hp]
  have hdp : d ∈ p := by
    cases p with
    | nil => exact False.elim (hp rfl)
    | cons a p => exact List.mem_cons_self
  have hdz : d ∈ word z := he.symm ▸ List.mem_append_left _ hdp
  have hsum : (word z).sum ≤ 18 * limit m := by
    have hs := sum_bound (fun a ha => word_lt ha : ∀ a ∈ word z, a < 10)
    omega
  obtain ⟨j, hjb, hjd, hjwidth⟩ := digit_hit hm (word_sum_pos hz) hsum (word_lt hdz)
  have hex : ∃ i, d ∈ decimal ((advance^[i]) (word z).sum) := ⟨j, hjd⟩
  let i := Nat.find hex
  have hib : i ≤ j := Nat.find_min' hex hjd
  have hid : d ∈ decimal ((advance^[i]) (word z).sum) := Nat.find_spec hex
  obtain ⟨r, _, hword, hsum', hr⟩ :=
    append_until hz hd (fun k hk => Nat.find_min hex hk)
      (fun k hk => hjwidth k (by omega))
  let l := decimal ((advance^[i]) (word z).sum)
  let f : ℕ → Bool := (· != d)
  let u := (step^[i + 1]) z
  have hhead : (word ((step^[i]) z)).headD 0 = d := by
    rw [hword, headD_append (word_nonempty z), hd]
  have hu : u = encode ((p.filter f) ++ ((q ++ r ++ l).filter f)) := by
    dsimp only [u]
    rw [iterate_succ_apply', step_eq, hhead, hsum', if_pos hid, hword]
    change encode ((word z ++ r ++ l).filter f) = _
    calc
      _ = encode ((p ++ q ++ r ++ l).filter f) :=
        congrArg (fun w => encode ((w ++ r ++ l).filter f)) he
      _ = _ := by simp only [List.filter_append, List.append_assoc]
  refine ⟨i + 1, by omega, ?_⟩
  by_cases hzero : u = 0
  · exact Or.inl hzero
  · right
    have hkeep {a : ℕ} (ha : a ∈ p.filter f ++ (q ++ r ++ l).filter f) : a < 10 := by
      simp only [List.mem_append, List.mem_filter] at ha
      rcases ha with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact word_lt (he.symm ▸ List.mem_append_left q ha)
      · rcases ha with (ha | ha) | ha
        · exact word_lt (he.symm ▸ List.mem_append_right p ha)
        · exact word_lt (hword.symm ▸ List.mem_append_right (word z) ha)
        · exact decimal_lt ha
    have hsuf : word u <:+ p.filter f ++ (q ++ r ++ l).filter f := by
      rw [hu]
      exact word_encode_suffix (fun _ ha => hkeep ha) (hu ▸ hzero)
    obtain ⟨p', q', he', hp', hq'⟩ := split_suffix hsuf
    refine ⟨p', q', he', hp'.length_le.trans (List.length_filter_le _ _), ?_, ?_⟩
    · apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro a ha
        rw [List.mem_toFinset] at ha ⊢
        exact (List.mem_filter.mp (hp'.subset ha)).1
      · intro h
        have hd' : d ∈ p' := List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr hdp)
        have hf := (List.mem_filter.mp (hp'.subset hd')).2
        simp [f] at hf
    · have hq := hq'.length_le.trans (List.length_filter_le _ _)
      simp only [List.length_append] at hq
      have hl : l.length ≤ width m := hjwidth i hib
      have hB := place_pos m
      have hi : i + 1 ≤ 21 * place m := by omega
      have hb := Nat.mul_le_mul_right (width m) hi
      rw [Nat.add_mul, one_mul] at hb
      change r.length ≤ i * width m at hr
      unfold cost
      omega

private theorem step_zero : step 0 = 0 := by decide

private theorem word_zero : word 0 = [0] := by decide

/-- The suffix budget reserves one phase's cost for each distinct digit
still present in the original prefix. -/
private theorem erase_prefix {m : ℕ} (hm : 5 ≤ m) (k : ℕ) {z : ℤ} {p q : List ℕ}
    (he : word z = p ++ q) (hk : p.toFinset.card = k) (hp : p.length ≤ limit m)
    (hq : q.length + k * cost m ≤ limit m) :
    ∃ t, (p ≠ [] → 0 < t) ∧ (word ((step^[t]) z)).length ≤ limit m := by
  induction k using Nat.strong_induction_on generalizing z p q with
  | h k ih =>
    have hlim : 1 ≤ limit m := Nat.succ_le_of_lt (pow_pos (place_pos m) 2)
    by_cases hz : z = 0
    · subst z
      refine ⟨1, fun _ => by decide, ?_⟩
      simpa only [iterate_one, step_zero, word_zero, List.length_cons, List.length_nil] using hlim
    by_cases hp0 : p = []
    · subst p
      refine ⟨0, by simp, ?_⟩
      simp only [iterate_zero_apply, he, List.nil_append]
      omega
    have hlen : (word z).length ≤ 2 * limit m := by
      rw [he, List.length_append]
      omega
    obtain ⟨t, ht, hzero | ⟨p', q', he', hp', hk', hq'⟩⟩ := erase_phase hm hz he hp0 hlen
    · exact ⟨t, fun _ => ht, by simpa [hzero, word_zero] using hlim⟩
    · let k' := p'.toFinset.card
      have hklt : k' < k := hk ▸ hk'
      have hbudget : q'.length + k' * cost m ≤ limit m := by
        have hmul := Nat.mul_le_mul_right (cost m) (Nat.succ_le_of_lt hklt)
        rw [Nat.succ_mul] at hmul
        omega
      obtain ⟨u, _, hu⟩ := ih k' hklt he' rfl (hp'.trans hp) hbudget
      exact ⟨u + t, fun _ => by omega, by rwa [iterate_add_apply]⟩

private theorem returns_below {m : ℕ} (hm : 5 ≤ m) {z : ℤ}
    (hz : (word z).length ≤ limit m) :
    ∃ t > 0, (word ((step^[t]) z)).length ≤ limit m := by
  have hd : (word z).toFinset ⊆ Finset.range 10 := by
    intro d hd
    exact Finset.mem_range.mpr (word_lt (List.mem_toFinset.mp hd))
  have hc : (word z).toFinset.card ≤ 10 := by
    simpa using Finset.card_le_card hd
  have hb : ([] : List ℕ).length + (word z).toFinset.card * cost m ≤ limit m := by
    simpa using (Nat.mul_le_mul_right (cost m) hc).trans (cost_bound hm)
  obtain ⟨t, ht, hlen⟩ := erase_prefix hm (word z).toFinset.card
    (List.append_nil _).symm rfl hz hb
  exact ⟨t, ht (word_nonempty z), hlen⟩

private theorem finite_short_words (m : ℕ) :
    {z : ℤ | (word z).length ≤ limit m}.Finite := by
  let bound : ℤ := (10 ^ limit m : ℕ)
  refine (Set.finite_Icc (-bound) bound).subset ?_
  intro z hz
  change (word z).length ≤ limit m at hz
  have hv : z.natAbs < (10 : ℕ) ^ limit m := by
    rw [← value_word z]
    unfold value
    have h := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide)
      (l := (word z).reverse) (fun _ hd => word_lt (List.mem_reverse.mp hd))
    rw [List.length_reverse] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) hz)
  have hc : (z.natAbs : ℤ) ≤ bound := by
    dsimp only [bound]
    exact_mod_cast hv.le
  have hp : z ≤ bound := Int.le_natAbs.trans hc
  have hn : -z ≤ bound := by
    have h := Int.le_natAbs (a := -z)
    rw [Int.natAbs_neg] at h
    exact h.trans hc
  exact ⟨by omega, hp⟩

/-- The orbit returns to a finite set at arbitrarily late times. -/
private theorem repeats (z : ℤ) : ∃ i j : ℕ, i < j ∧ (step^[i]) z = (step^[j]) z := by
  let m := max 5 (word z).length
  have hm : 5 ≤ m := le_max_left _ _
  have hz : (word z).length ≤ limit m := by
    have h : m < place m := Nat.lt_pow_self (by decide)
    have h' : place m ≤ limit m := by
      simpa only [one_mul, limit, pow_two] using
        Nat.mul_le_mul_right (place m) (Nat.one_le_of_lt (place_pos m))
    exact (le_max_right _ _).trans (h.le.trans h')
  let orbit (i : ℕ) := (step^[i]) z
  let bounded : Set ℤ := {w | (word w).length ≤ limit m}
  have returns (k : ℕ) : ∃ i ≥ k, orbit i ∈ bounded := by
    induction k with
    | zero => exact ⟨0, le_rfl, hz⟩
    | succ k ih =>
      obtain ⟨i, hi, hbi⟩ := ih
      obtain ⟨t, ht, hbt⟩ := returns_below hm hbi
      refine ⟨t + i, by omega, ?_⟩
      change (word (orbit (t + i))).length ≤ limit m
      simpa only [orbit, iterate_add_apply] using hbt
  by_contra! h
  have hinj : Injective orbit := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim (h i j hij he)
    · exact hij
    · exact False.elim (h j i hij he.symm)
  have hfinite : (orbit ⁻¹' bounded).Finite := Set.Finite.preimage hinj.injOn (finite_short_words m)
  obtain ⟨k, hk⟩ := hfinite.bddAbove
  obtain ⟨i, hi, hbi⟩ := returns (k + 1)
  have hib : i ≤ k := hk hbi
  omega

end OMA.SumAndErase

theorem OMA.solution : type_of% @OMA.S_oeis_a359143.main := by
  intro n
  exact OMA.SumAndErase.repeats (n : ℤ)
