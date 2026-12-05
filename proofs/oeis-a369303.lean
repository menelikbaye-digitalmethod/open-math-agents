import OMAStatements.S_oeis_a369303

/-! A kernel proof of the permutation assertion in OEIS A369303.
The finite fixed-point assertion is a separate conjunct in the Left to Solve statement. -/

namespace CommaPrefix
open OMA.S_oeis_a369303

def query (L : List ℕ) : ℕ :=
  ct (L.getD (L.length - 2) 0) (L.getLastD 0)

def hasWord (n w : ℕ) : Bool :=
  decide (Nat.digits 10 w <:+: Nat.digits 10 n)

theorem hasWord_iff (n w : ℕ) : hasWord n w = true ↔ Contains n w := by
  simp [hasWord, Contains]

/-- Every positive eligible value below the cursor has already been used. -/
def CursorValid (L : List ℕ) (w lo : ℕ) : Prop :=
  ∀ x : ℕ, 1 ≤ x → x < lo → Contains x w → x ∈ L

/-- Check only the as yet unverified window, with the upper endpoint excluded. -/
def window (L : List ℕ) (w lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun i => ! hasWord (lo+i) w || L.contains (lo+i))

lemma window_sound {L : List ℕ} {w lo hi : ℕ}
    (h : window L w lo hi = true) {x : ℕ} (hlo : lo ≤ x) (hhi : x < hi)
    (hw : Contains x w) : x ∈ L := by
  have hx : x-lo ∈ List.range (hi-lo) := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp h (x-lo) hx
  have he : lo+(x-lo)=x := by omega
  rw [he, (hasWord_iff x w).2 hw] at hh
  simpa using hh

lemma cursor_initial (L : List ℕ) (w : ℕ) : CursorValid L w 1 := by
  intro x hx hlt
  omega

lemma cursor_monotone {L L' : List ℕ} {w lo : ℕ}
    (h : CursorValid L w lo) (hs : L ⊆ L') : CursorValid L' w lo := by
  intro x hx hlt hw
  exact hs (h x hx hlt hw)

lemma cursor_advance {L : List ℕ} {w lo hi : ℕ}
    (hc : CursorValid L w lo) (hw : window L w lo hi = true) :
    CursorValid (L ++ [hi]) w (hi+1) := by
  intro x hx hlt hm
  by_cases he : x=hi
  · simp [he]
  apply List.mem_append_left
  by_cases hlo : x < lo
  · exact hc x hx hlo hm
  · exact window_sound hw (by omega) (by omega) hm

/-- An accepted candidate and a checked gap above a valid cursor prove the
exact minimum in the official noncomputable sequence rule. -/
theorem next_eq_of_witness {L : List ℕ} {lo m : ℕ} (hc : CursorValid L (query L) lo)
    (hh : window L (query L) lo m = true) (hp : 1 ≤ m)
    (hn : m ∉ L) (hm : Contains m (query L)) : next L = m := by
  let S : Set ℕ := {x | 1 ≤ x ∧ x ∉ L ∧ Contains x (query L)}
  have hS : m ∈ S := ⟨hp, hn, hm⟩
  change sInf S = m
  apply le_antisymm (Nat.sInf_le hS)
  by_contra! hlt
  obtain ⟨hx, hnot, hword⟩ := Nat.sInf_mem ⟨m, hS⟩
  apply hnot
  by_cases hbelow : sInf S < lo
  · exact hc _ hx hbelow hword
  · exact window_sound hh (by omega) hlt hword

theorem witness_step {L : List ℕ} {lo m : ℕ}
    (hc : CursorValid L (query L) lo)
    (hh : window L (query L) lo m = true) (hp : 1 ≤ m)
    (hnew : L.contains m = false) (hmatch : hasWord m (query L) = true) :
    next L = m :=
  next_eq_of_witness hc hh hp (by simpa using hnew) ((hasWord_iff _ _).1 hmatch)

example : next [1,2] = 12 :=
  witness_step (L := [1,2]) (m := 12) (cursor_initial _ _) (by decide) (by decide) (by decide) (by decide)

example : next [1,2,12] = 21 :=
  witness_step (L := [1,2,12]) (m := 21) (cursor_initial _ _) (by decide) (by decide) (by decide) (by decide)

example : next [1,2,12,21,22] = 112 :=
  witness_step (L := [1,2,12,21,22]) (m := 112) (cursor_initial _ _) (by decide) (by decide) (by decide) (by decide)

lemma terms_length (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms, List.length_append, ih]
    simp only [List.length_singleton]

lemma terms_prefix {i j : ℕ} (h : i ≤ j) : terms i <+: terms j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact List.prefix_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le h with he | hlt
    · subst i
      exact List.prefix_rfl
    · rw [terms]
      exact (ih (by omega)).trans (List.prefix_append _ _)

lemma prefix_getD {l l' : List ℕ} (hpre : l <+: l') {i : ℕ} (hi : i < l.length) :
    l'.getD i 0 = l.getD i 0 := by
  obtain ⟨s, h⟩ := hpre
  rw [← h]
  exact List.getD_append l s 0 i hi

/-- A verified list of k+2 terms suffices to identify every positive
official a(n) in its index range, including the last two entries. -/
theorem value_of_prefix {k n : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k+2) :
    a n = (terms k).getD (n-1) 0 := by
  unfold a
  rcases le_total k n with h | h
  · exact prefix_getD (terms_prefix h) (by rw [terms_length]; omega)
  · exact (prefix_getD (terms_prefix h) (by rw [terms_length]; omega)).symm

/-- A checked occurrence timestamp in a full data table may testify that a
value was already used, without testing membership by scanning the prefix. -/
theorem used_of_time {pref data : List ℕ} (hp : pref <+: data) {i x : ℕ}
    (hi : i < pref.length) (hx : data.getD i 0 = x) : x ∈ pref := by
  rw [prefix_getD hp hi, List.getD_eq_getElem _ _ hi] at hx
  exact hx ▸ List.getElem_mem hi

/-- The finite part of the official conjecture reduces to an exact check of
the first 7052 values; no extra lookahead steps are needed. -/
theorem fixed_set_of_prefix {L : List ℕ} (hL : terms 7050 = L) :
    {n : ℕ | 1 ≤ n ∧ n ≤ 7052 ∧ a n = n} =
      (((Finset.Icc 1 7052).filter fun n => L.getD (n-1) 0 = n) : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hn, hb, he⟩
    have hv := value_of_prefix (k := 7050) hn hb
    exact ⟨⟨hn,hb⟩, (hv.trans (congrArg (fun T : List ℕ => T.getD (n-1) 0) hL)).symm.trans he⟩
  · rintro ⟨⟨hn,hb⟩,he⟩
    have hv := value_of_prefix (k := 7050) hn hb
    exact ⟨hn,hb,hv.trans ((congrArg (fun T : List ℕ => T.getD (n-1) 0) hL).trans he)⟩


end CommaPrefix

namespace CommaLeading
open OMA.S_oeis_a369303

private theorem lead_as_last {x : ℕ} (hx : 0 < x) :
    lead x = (Nat.digits 10 x).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne') := by
  simp [lead, List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne')]

/-- The official first digit of a positive input is a nonzero decimal digit. -/
theorem lead_bounds {x : ℕ} (hx : 0 < x) : 1 ≤ lead x ∧ lead x ≤ 9 := by
  rw [lead_as_last hx]
  exact ⟨Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hx.ne'),
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) (List.getLast_mem _))⟩

/-- The first digit, read as its own decimal word, occurs in the input. -/
theorem contains_lead {x : ℕ} (hx : 0 < x) : Contains x (lead x) := by
  obtain ⟨hpos, hbound⟩ := lead_bounds hx
  unfold Contains
  rw [Nat.digits_of_lt 10 _ (by omega) (by omega), List.singleton_infix_iff, lead_as_last hx]
  exact List.getLast_mem _

/-- Each half-open decimal block of length 10^r has its indicated leading digit. -/
theorem lead_of_interval {h v r : ℕ} (hh : 1 ≤ h) (hd : h ≤ 9)
    (hlo : h*10^r ≤ v) (hhi : v < (h+1)*10^r) : lead v = h := by
  induction r generalizing v with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hlo hhi
    have he : v = h := by omega
    subst v
    simp [lead, Nat.digits_of_lt 10 h (by omega) (by omega)]
  | succ r ih =>
    rw [pow_succ, ← Nat.mul_assoc] at hlo hhi
    have hpow : 0 < (10:ℕ)^r := by positivity
    have hmul : 0 < h*10^r := Nat.mul_pos hh hpow
    have hv : 0 < v := by omega
    have hdiv : 0 < v/10 := by omega
    rw [lead_as_last hv, Nat.digits_getLast v (by decide) _ (Nat.digits_ne_nil_iff_ne_zero.mpr hdiv.ne'),
        ← lead_as_last hdiv]
    exact ih (by omega) (by omega)

/-- A trailing zero followed by a value in the block of m's leading digit
produces a one-digit official query contained in m. -/
theorem contains_ct_of_interval {m x v r : ℕ} (hm : 0 < m) (hx : x % 10 = 0)
    (hlo : lead m * 10^r ≤ v) (hhi : v < (lead m+1)*10^r) : Contains m (ct x v) := by
  obtain ⟨hl, hu⟩ := lead_bounds hm
  simpa [ct, hx, lead_of_interval hl hu hlo hhi] using contains_lead hm

/-- All queries with positive second input are positive and at most two digits. -/
theorem ct_bounds (x : ℕ) {v : ℕ} (hv : 0 < v) : 0 < ct x v ∧ ct x v < 100 := by
  obtain ⟨h₁, h₂⟩ := lead_bounds hv
  have hx : x%10 < 10 := Nat.mod_lt _ (by decide)
  unfold ct
  omega

/-- Every positive one- or two-digit word can be covered by a two-digit block.
For a single digit w, the number 10+w has low-order digit w. -/
theorem two_digit_cover {w : ℕ} (hp : 0 < w) (hw : w < 100) :
    ∃ p, 10 ≤ p ∧ p < 100 ∧ Contains p w := by
  by_cases ht : w < 10
  · refine ⟨w+10, by omega, by omega, ?_⟩
    have hd := Nat.digits_append_digits (b := 10) (n := w) (m := 1) (by decide)
    rw [Nat.digits_of_lt 10 w hp.ne' ht] at hd
    simp only [List.length_singleton, pow_one, Nat.mul_one] at hd
    unfold Contains
    rw [← hd, Nat.digits_of_lt 10 w hp.ne' ht]
    exact List.infix_append_left
  · exact ⟨w, by omega, hw, List.infix_rfl⟩

end CommaLeading

namespace CommaCoverage
open OMA.S_oeis_a369303 CommaPrefix

/-- Appending enough digits above a prescribed word gives an eligible fresh positive integer. -/
theorem fresh_word (L : List ℕ) (w : ℕ) :
    ∃ x, 1 ≤ x ∧ x ∉ L ∧ Contains x w := by
  let t := L.sum + 1
  let b := 10 ^ (Nat.digits 10 w).length
  have hb : 0 < b := by dsimp [b]; positivity
  have ht : t ≤ b*t := Nat.le_mul_of_pos_left t hb
  refine ⟨w + b*t, by dsimp [t] at *; omega, ?_, ?_⟩
  · intro hm
    have h := List.le_sum_of_mem hm
    dsimp [t] at *
    omega
  · unfold Contains
    rw [← Nat.digits_append_digits (b := 10) (m := t) (n := w) (by decide)]
    exact List.infix_append_left

/-- The actual infimum is attained at every step, even off the canonical sequence. -/
theorem next_spec (L : List ℕ) :
    1 ≤ next L ∧ next L ∉ L ∧ Contains (next L) (query L) := by
  let S : Set ℕ := {x | 1 ≤ x ∧ x ∉ L ∧ Contains x (query L)}
  exact Nat.sInf_mem (s := S) (fresh_word L (query L))

theorem terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [terms, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy hxy
    simp at hy
    exact (next_spec _).2.1 (hy ▸ hxy ▸ hx)

theorem terms_positive (k : ℕ) {x : ℕ} (hx : x ∈ terms k) : 1 ≤ x := by
  induction k with
  | zero => simp [terms] at hx; omega
  | succ k ih =>
    rw [terms, List.mem_append] at hx
    obtain h | h := hx
    · exact ih h
    · simpa [List.mem_singleton.mp h] using (next_spec (terms k)).1

theorem positive : Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  intro n hn
  rw [value_of_prefix (k := n) hn (by omega), List.getD_eq_getElem _ _ (by rw [terms_length]; omega)]
  exact terms_positive _ (List.getElem_mem _)

theorem injective_on_positive : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := max i j
  have h₁ : i ≤ k := le_max_left _ _
  have h₂ : j ≤ k := le_max_right _ _
  rw [value_of_prefix (k := k) hi (by omega), value_of_prefix (k := k) hj (by omega),
      List.getD_eq_getElem _ _ (by rw [terms_length]; omega),
      List.getD_eq_getElem _ _ (by rw [terms_length]; omega)] at he
  have := (terms_nodup k).getElem_inj_iff.mp he
  omega

theorem value_next (k : ℕ) : a (k+3) = next (terms k) := by
  rw [value_of_prefix (k := k+1) (by omega) (by omega), terms,
    List.getD_append_right _ _ _ _ (by rw [terms_length]; omega)]
  simp [terms_length]

private theorem last_value (k : ℕ) : (terms k).getLastD 0 = (terms k).getD (k+1) 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [terms, List.getD_append_right _ _ _ _ (by rw [terms_length])]
    simp [terms_length]

theorem query_at (k : ℕ) : query (terms k) = ct (a (k+1)) (a (k+2)) := by
  rw [value_of_prefix (k := k) (show 1 ≤ k+1 by omega) (by omega),
      value_of_prefix (k := k) (show 1 ≤ k+2 by omega) (by omega)]
  unfold query
  rw [last_value]
  simp [terms_length]

/-- At least m eligible queries in the indicated horizon force an occurrence of m
by the last selected output. Step k uses inputs a(k+1),a(k+2) and produces a(k+3). -/
theorem occurs_by_of_many_queries {m N : ℕ} (hm : 1 ≤ m) (S : Finset ℕ)
    (hs : ∀ k ∈ S, k < N ∧ Contains m (ct (a (k+1)) (a (k+2))))
    (hc : m ≤ S.card) : ∃ n, 1 ≤ n ∧ n ≤ N+2 ∧ a n = m := by
  classical
  by_contra h
  have absent (k : ℕ) (hk : k ≤ N) : m ∉ terms k := by
    intro hx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
    have hil := hi
    rw [terms_length] at hil
    apply h
    refine ⟨i+1, by omega, by omega, ?_⟩
    rw [value_of_prefix (k := k) (by omega) (by omega)]
    change (terms k).getD i 0 = m
    rwa [List.getD_eq_getElem _ _ hi]
  let f := fun k => a (k+3)
  have hf : Set.MapsTo f (S : Set ℕ) (Finset.Icc 1 (m-1) : Finset ℕ) := by
    intro k hk
    obtain ⟨hkN, hw⟩ := hs k hk
    have hel : m ∈ {x | 1 ≤ x ∧ x ∉ terms k ∧ Contains x (query (terms k))} :=
      ⟨hm, absent k (by omega), by rwa [query_at]⟩
    have hle : next (terms k) ≤ m := Nat.sInf_le hel
    have hv := value_next k
    have hne : a (k+3) ≠ m := fun e => h ⟨k+3, by omega, by omega, e⟩
    apply Finset.mem_Icc.mpr
    exact ⟨positive (show 1 ≤ k+3 by omega), by dsimp [f]; omega⟩
  have hi : Set.InjOn f S := by
    intro i _ j _ hij
    have eq := injective_on_positive (show 1 ≤ i+3 by omega) (show 1 ≤ j+3 by omega) hij
    omega
  have hcard := Finset.card_le_card_of_injOn f hf hi
  rw [Nat.card_Icc] at hcard
  omega

/-- To prove the permutation clause of the parent it suffices to produce
sufficiently many matching queries, with no assumption on injectivity or positivity. -/
theorem bijOn_of_many_queries
    (h : ∀ m : ℕ, 1 ≤ m → ∃ (N : ℕ) (S : Finset ℕ), m ≤ S.card ∧
      ∀ k ∈ S, k < N ∧ Contains m (ct (a (k+1)) (a (k+2)))) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨positive, injective_on_positive, ?_⟩
  intro m hm
  obtain ⟨N, S, hs, hq⟩ := h m hm
  obtain ⟨n, hn, _, he⟩ := occurs_by_of_many_queries hm S hq hs
  exact ⟨n, hn, he⟩

/-- A uniform exception-count bound converts directly into an upper bound on a
canonical term. The exception set may include values outside the test interval. -/
theorem value_le_of_few_exceptions (k D : ℕ) (E : Finset ℕ) (hE : E.card ≤ D)
    (hcover : ∀ x : ℕ, 1 ≤ x → x ≤ k+3+D →
      Contains x (ct (a (k+1)) (a (k+2))) ∨ x ∈ E) :
    a (k+3) ≤ k+3+D := by
  classical
  by_contra! hlarge
  rw [value_next] at hlarge
  have sub : Finset.Icc 1 (k+3+D) ⊆ (terms k).toFinset ∪ E := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp hx
    rcases hcover x hx₁ hx₂ with hw | hbad
    · by_cases used : x ∈ terms k
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr used)
      · have hel : x ∈ {t | 1 ≤ t ∧ t ∉ terms k ∧ Contains t (query (terms k))} :=
          ⟨hx₁, used, by rwa [query_at]⟩
        have hle : next (terms k) ≤ x := Nat.sInf_le hel
        omega
    · exact Finset.mem_union_right _ hbad
  have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc, List.toFinset_card_of_nodup (terms_nodup k), terms_length] at hcard
  omega

end CommaCoverage

namespace CommaBlocks
open OMA.S_oeis_a369303

private lemma div10_suffix (n : ℕ) : Nat.digits 10 (n / 10) <:+ Nat.digits 10 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.digits_def' (n := n) (by decide : 1 < 10) (Nat.pos_of_ne_zero hn)]
    exact ⟨[n % 10], rfl⟩

theorem lift_word {n w : ℕ} (h : Contains (n / 100) w) : Contains n w := by
  have hs := (div10_suffix (n / 10)).trans (div10_suffix n)
  rw [Nat.div_div_eq_div_mul] at hs
  exact h.trans hs.isInfix

theorem low_pair {n p : ℕ} (hp : 10 ≤ p) (he : n % 100 = p) : Contains n p := by
  have hp' : p < 100 := he ▸ Nat.mod_lt _ (by decide)
  unfold Contains
  rw [Nat.digits_def' (n := p) (by decide) (by omega),
      Nat.digits_of_lt 10 (p / 10) (by omega) (by omega),
      Nat.digits_def' (n := n) (by decide) (by omega),
      Nat.digits_def' (n := n / 10) (by decide) (by omega)]
  have h₁ : p % 10 = n % 10 := by omega
  have h₂ : p / 10 = n / 10 % 10 := by omega
  exact ⟨[], Nat.digits 10 (n / 10 / 10), by simp [h₁,h₂]⟩

def avoiding (p start : ℕ) : ℕ → Finset ℕ
  | 0 => {start}
  | k + 1 =>
    (((avoiding p start k).product ((Finset.range 100).erase p)).image
      (fun qr => 100 * qr.1 + qr.2))

theorem avoiding_bound {p : ℕ} (hp : p < 100) (start k : ℕ) :
    (avoiding p start k).card ≤ 99 ^ k := by
  induction k with
  | zero => simp [avoiding]
  | succ k ih =>
    have hd : ((Finset.range 100).erase p).card = 99 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp), Finset.card_range]
    unfold avoiding
    exact Finset.card_image_le.trans (by rw [Finset.product_eq_sprod, Finset.card_product,hd,pow_succ]; exact Nat.mul_le_mul_right _ ih)

theorem mem_avoiding {p w : ℕ} (hp : 10 ≤ p) (hw : Contains p w)
    (start k n : ℕ) (hblock : n / 100 ^ k = start) (hmiss : ¬ Contains n w) :
    n ∈ avoiding p start k := by
  induction k generalizing n with
  | zero => simpa [avoiding] using hblock
  | succ k ih =>
    have hq : n / 100 / 100 ^ k = start := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hblock
    have hhi := ih (n/100) hq (fun h => hmiss (lift_word h))
    have hlo : n % 100 ≠ p := fun he => hmiss (hw.trans (low_pair hp he))
    apply Finset.mem_image.mpr
    exact ⟨(n / 100,n % 100), Finset.mem_product.mpr
      ⟨hhi, Finset.mem_erase.mpr ⟨hlo, Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩,
      by dsimp; omega⟩

theorem block_bound {p w : ℕ} (hp : 10 ≤ p) (hq : p < 100) (hw : Contains p w)
    (S : Finset ℕ) (start k : ℕ) (hill : ∀ n ∈ S, n / 100 ^ k = start)
    (hm : ∀ n ∈ S, ¬ Contains n w) : S.card ≤ 99 ^ k :=
  (Finset.card_le_card (fun n hn => mem_avoiding hp hw start k n (hill n hn) (hm n hn))).trans
    (avoiding_bound hq start k)

theorem covering_pair {w : ℕ} (hw₀ : 0 < w) (hw₁ : w < 100) :
    ∃ p, 10 ≤ p ∧ p < 100 ∧ Contains p w := by
  by_cases h : 10 ≤ w
  · exact ⟨w, h, hw₁, List.infix_refl _⟩
  · refine ⟨w + 10, by omega, by omega, ?_⟩
    unfold Contains
    rw [Nat.digits_of_lt 10 w (by omega) (by omega),
      Nat.digits_def' (n := w + 10) (by decide) (by omega)]
    have h₁ : (w + 10) % 10 = w := by omega
    exact ⟨[], Nat.digits 10 ((w+10)/10), by simp [h₁]⟩

/-- For any word of one or two decimal digits, bound all missing integers
in an interval made up of B complete blocks of length 100^k. -/
theorem interval_bound {w : ℕ} (hw₀ : 0 < w) (hw₁ : w < 100)
    (S : Finset ℕ) (B k : ℕ) (ht : ∀ n ∈ S, n < B * 100 ^ k)
    (hm : ∀ n ∈ S, ¬ Contains n w) : S.card ≤ B * 99 ^ k := by
  obtain ⟨p, hp, hq, hw⟩ := covering_pair hw₀ hw₁
  have hsub : S ⊆ (Finset.range B).biUnion (fun i => avoiding p i k) := by
    intro n hn
    apply Finset.mem_biUnion.mpr
    refine ⟨n / 100^k, Finset.mem_range.mpr ?_, mem_avoiding hp hw _ k n rfl (hm n hn)⟩
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (ht n hn)
  calc
    S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range B, (avoiding p i k).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range B, 99 ^ k := Finset.sum_le_sum (fun i _ => avoiding_bound hq i k)
    _ = B * 99 ^ k := by simp

set_option maxRecDepth 2048 in
theorem explicit_ratio : 10000 * 99 ^ 1000 ≤ (100 : ℕ) ^ 1000 := by
  have repeated (x y : ℕ) (k : ℕ) (h : 7*x^k ≤ y^k) :
      10000*x^(k*5) ≤ y^(k*5) := by
    rw [pow_mul,pow_mul]
    calc
      _ ≤ 7^5 * (x^k)^5 := Nat.mul_le_mul_right _ (by decide)
      _ = (7*x^k)^5 := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left h 5
  have h := repeated 99 100 200 (by decide)
  rw [show 200 * 5 = 1000 by decide] at h
  exact h

end CommaBlocks

namespace CommaWindow
open Finset

/-- The first n-1 positive indices omit at most D of the first n-1 positive values. -/
theorem prefix_missing (a : ℕ → ℕ) (n D : ℕ)
    (hp : Set.MapsTo a (Set.Ici 1) (Set.Ici 1)) (hj : Set.InjOn a (Set.Ici 1))
    (hb : ∀ i, 1 ≤ i → i < n → a i ≤ i+D) :
    ((Ico 1 n) \ (Ico 1 n).image a).card ≤ D := by
  classical
  let P := Ico 1 n
  have hjP : Set.InjOn a (P : Set ℕ) := by
    intro i hi j hj' h
    exact hj (mem_Ico.mp hi).1 (mem_Ico.mp hj').1 h
  have heq := card_image_of_injOn hjP
  have hsub : P.image a \ P ⊆ Ico n (n+D) := by
    intro x hx
    obtain ⟨himage, hnot⟩ := mem_sdiff.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp himage
    obtain ⟨hi₀, hi₁⟩ := mem_Ico.mp hi
    have pos : 1 ≤ a i := hp hi₀
    have bd := hb i hi₀ hi₁
    have low : n ≤ a i := by
      by_contra! h
      exact hnot (mem_Ico.mpr ⟨pos,h⟩)
    exact mem_Ico.mpr ⟨low, by omega⟩
  change (P \ P.image a).card ≤ D
  rw [card_sdiff_comm heq.symm]
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

/-- Either direction of the set difference on a window costs at most 2D. -/
theorem window_errors (a : ℕ → ℕ) (l u D : ℕ) (hl : 1 ≤ l) (hlu : l ≤ u)
    (hp : Set.MapsTo a (Set.Ici 1) (Set.Ici 1)) (hj : Set.InjOn a (Set.Ici 1))
    (hb : ∀ i, 1 ≤ i → i < u → a i ≤ i+D) :
    (((Ico l u).image a) \ Ico l u).card ≤ 2*D ∧
      (Ico l u \ (Ico l u).image a).card ≤ 2*D := by
  classical
  let I := Ico l u
  let P := Ico 1 l
  have hpre : (P \ P.image a).card ≤ D :=
    prefix_missing a l D hp hj (fun i hi h => hb i hi (lt_of_lt_of_le h hlu))
  have hsub : I.image a \ I ⊆ (P \ P.image a) ∪ Ico u (u+D) := by
    intro x hx
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨hil, hiu⟩ := mem_Ico.mp hi
    have p : 1 ≤ i := hl.trans hil
    have p' : 1 ≤ a i := hp p
    have bound := hb i p hiu
    by_cases h : a i < l
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨mem_Ico.mpr ⟨p',h⟩,?_⟩
      rintro hh
      obtain ⟨j,hj',he⟩ := mem_image.mp hh
      obtain ⟨hj1,hjl⟩ := mem_Ico.mp hj'
      have same : j=i := hj hj1 p he
      omega
    · apply mem_union_right
      apply mem_Ico.mpr
      exact ⟨by by_contra! hu; exact hn (mem_Ico.mpr ⟨by omega,hu⟩),by omega⟩
  have hbad : (I.image a \ I).card ≤ 2*D := by
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ico] at hh
    omega
  have hc : (I.image a).card = I.card := card_image_of_injOn (by
    intro i hi j hj' h
    exact hj (hl.trans (mem_Ico.mp hi).1) (hl.trans (mem_Ico.mp hj').1) h)
  exact ⟨hbad, (card_sdiff_comm hc.symm).le.trans hbad⟩

/-- A finite target set in [l,u) loses at most 4D+1 indices when the
next value is also required to lie in the same window. -/
theorem transitions (a : ℕ → ℕ) (l u D : ℕ) (hl : 1 ≤ l) (hlu : l ≤ u)
    (hp : Set.MapsTo a (Set.Ici 1) (Set.Ici 1)) (hj : Set.InjOn a (Set.Ici 1))
    (hb : ∀ i, 1 ≤ i → i < u → a i ≤ i+D)
    (C : Finset ℕ) (hC : C ⊆ Ico l u) :
    C.card ≤ ((Ico l u).filter (fun i => a i ∈ C ∧ a (i+1) ∈ Ico l u)).card + 4*D+1 := by
  classical
  let I := Ico l u
  let G := I.filter (fun i => a i ∈ C ∧ a (i+1) ∈ I)
  let B := I.filter (fun i => i+1 < u ∧ a (i+1) ∉ I)
  obtain ⟨hhigh, hlow⟩ := window_errors a l u D hl hlu hp hj hb
  have hB : B.card ≤ 2*D := by
    refine le_trans (card_le_card_of_injOn (s := B) (t := I.image a \ I)
      (fun i => a (i+1)) ?_ ?_) hhigh
    · intro i hi
      obtain ⟨hI,hu,hn⟩ := mem_filter.mp hi
      have hsucc : i+1 ∈ I := mem_Ico.mpr ⟨by have := (mem_Ico.mp hI).1; omega, hu⟩
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ hsucc,hn⟩
    · intro i _ j _ h
      have he : i+1=j+1 := hj (by change 1 ≤ i+1; omega)
        (by change 1 ≤ j+1; omega) h
      omega
  have hcover : C ⊆ ((I \ I.image a) ∪ G.image a) ∪ (B.image a ∪ {a (u-1)}) := by
    intro x hx
    by_cases h : x ∈ I.image a
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      by_cases hg : a (i+1) ∈ I
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hx,hg⟩)))
      · apply mem_union_right
        by_cases hu : i+1 < u
        · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hu,hg⟩))
        · have he : i = u-1 := by have := (mem_Ico.mp hi).2; omega
          exact mem_union_right _ (mem_singleton.mpr (congrArg a he))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hC hx,h⟩))
  have h := (card_le_card hcover).trans (card_union_le _ _)
  have h₁ := card_union_le (I \ I.image a) (G.image a)
  have h₂ := card_union_le (B.image a) {a (u-1)}
  rw [card_singleton] at h₂
  have h₃ := card_image_le (s := B) (f := a)
  have h₄ := card_image_le (s := G) (f := a)
  change (I \ I.image a).card ≤ 2*D at hlow
  change C.card ≤ G.card + 4*D+1
  omega

/-- In the positive-index convention, the required index is i and its
successor is i+1; i is restricted to the exact half-open window. -/
theorem multiples_window (a : ℕ → ℕ) (h T D : ℕ) (hh : 1 ≤ h) (hh' : h ≤ 9)
    (hT : 10 ∣ T)
    (hp : Set.MapsTo a (Set.Ici 1) (Set.Ici 1)) (hj : Set.InjOn a (Set.Ici 1))
    (hb : ∀ i, 1 ≤ i → i ≤ 10*T → a i ≤ i+D) :
    T/10 - 4*D - 1 ≤
      ((Ico (h*T) ((h+1)*T)).filter
        (fun i => a i % 10 = 0 ∧ a (i+1) ∈ Ico (h*T) ((h+1)*T))).card := by
  classical
  by_cases hzero : T = 0
  · simp [hzero]
  have hl : 1 ≤ h*T := Nat.mul_pos hh (by omega)
  have hlu : h*T ≤ (h+1)*T := Nat.mul_le_mul_right T (by omega)
  have hupper : (h+1)*T ≤ 10*T := Nat.mul_le_mul_right T (by omega)
  let C := (range (T/10)).image (fun j => h*T + 10*j)
  have hC : C ⊆ Ico (h*T) ((h+1)*T) := by
    intro x hx
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hx
    have hj₀ := mem_range.mp hj'
    rw [Nat.add_mul, Nat.one_mul]
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hc : C.card = T/10 := by
    change ((range (T/10)).image _).card = _
    rw [card_image_of_injOn (by
      intro i _ j _ he
      change h*T+10*i = h*T+10*j at he
      omega), card_range]
  have hdiv {x : ℕ} (hx : x ∈ C) : x % 10 = 0 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact Nat.mod_eq_zero_of_dvd (dvd_add (dvd_mul_of_dvd_right hT h) (dvd_mul_right _ _))
  have hcount := transitions a (h*T) ((h+1)*T) D hl hlu hp hj
    (fun i hi hb' => hb i hi (le_of_lt (lt_of_lt_of_le hb' hupper))) C hC
  rw [hc] at hcount
  have hsubset := card_le_card (s := (Ico (h*T) ((h+1)*T)).filter
    (fun i => a i ∈ C ∧ a (i+1) ∈ Ico (h*T) ((h+1)*T)))
    (t := (Ico (h*T) ((h+1)*T)).filter
    (fun i => a i % 10 = 0 ∧ a (i+1) ∈ Ico (h*T) ((h+1)*T))) (by
      intro i hi
      obtain ⟨hm, hc', hs⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hm,hdiv hc',hs⟩)
  omega

end CommaWindow

namespace CommaBound
open OMA.S_oeis_a369303

def blockLength : ℕ := 100 ^ 1000
def errorSize (m : ℕ) := 100 ^ m * blockLength
def scale (m : ℕ) := 100 * errorSize m

theorem error_pos (m : ℕ) : 0 < errorSize m := by
  unfold errorSize blockLength
  positivity

theorem error_large (m : ℕ) : m + 1 ≤ errorSize m := by
  have small : m + 1 ≤ 100 ^ m := by
    induction m with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  have h : 0 < blockLength := by unfold blockLength; positivity
  exact small.trans (Nat.le_mul_of_pos_right _ h)

theorem scale_pow (m : ℕ) : scale m = 10 ^ (2*(m+1001)) := by
  unfold scale errorSize blockLength
  rw [pow_mul, show (10:ℕ)^2=100 by decide]
  calc
    _ = (100 ^ m * 100 ^ 1000) * 100 := Nat.mul_comm _ _
    _ = 100 ^ (m+1000) * 100 := by rw [pow_add (100:ℕ) m 1000]
    _ = 100 ^ ((m+1000)+1) := (pow_succ _ _).symm
    _ = _ := rfl

theorem term_bound (m i : ℕ) (hi : 1 ≤ i) (hicut : i ≤ 10 * scale m) :
    a i ≤ i + errorSize m := by
  classical
  rcases i with _ | _ | _ | k
  · omega
  · have h : a 1 = 1 := CommaPrefix.value_of_prefix (k:=0) (by decide) (by decide)
    change a 1 ≤ 1 + errorSize m
    rw [h]
    omega
  · have h : a 2 = 2 := CommaPrefix.value_of_prefix (k:=0) (by decide) (by decide)
    change a 2 ≤ 2 + errorSize m
    rw [h]
    omega
  · let w := ct (a (k+1)) (a (k+2))
    let E := (Finset.Icc 1 (k+3+errorSize m)).filter (fun x => ¬Contains x w)
    have hw := CommaLeading.ct_bounds (a (k+1)) (CommaCoverage.positive (show 1≤k+2 by omega))
    have es : E.card ≤ errorSize m := by
      apply (CommaBlocks.interval_bound hw.1 hw.2 E (10000*100^m) 1000 ?_ ?_).trans
      · change (10000*100^m)*99^1000 ≤ 100^m*blockLength
        calc
          _ = 100^m*(10000*99^1000) := by rw [mul_comm 10000 (100^m), mul_assoc]
          _ ≤ _ := Nat.mul_le_mul_left _ CommaBlocks.explicit_ratio
      · intro n hn
        have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        change n < (10000*100^m)*blockLength
        rw [mul_assoc]
        change n < 10000*errorSize m
        change k+3 ≤ 10*(100*errorSize m) at hicut
        have := error_pos m
        omega
      · intro n hn
        exact (Finset.mem_filter.mp hn).2
    apply CommaCoverage.value_le_of_few_exceptions k (errorSize m) E es
    intro x hx hx'
    by_cases h : Contains x w
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx,hx'⟩,h⟩)

end CommaBound

namespace ShannonPermutation
open OMA.S_oeis_a369303 CommaBound

/-- The permutation half of the project's exact conjunction. -/
theorem bijOn : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  classical
  apply CommaCoverage.bijOn_of_many_queries
  intro m hm
  let T := scale m
  let D := errorSize m
  let h := lead m
  have hh := CommaLeading.lead_bounds hm
  have hT : 10 ∣ T := ⟨10*D, by change 100*D=10*(10*D); omega⟩
  let I := Finset.Ico (h*T) ((h+1)*T)
  let good := I.filter (fun i => a i % 10 = 0 ∧ a (i+1) ∈ I)
  have window : T/10 - 4*D - 1 ≤ good.card :=
    CommaWindow.multiples_window a h T D hh.1 hh.2 hT CommaCoverage.positive
      CommaCoverage.injective_on_positive (term_bound m)
  have hD : m+1 ≤ D := error_large m
  have T_eq : T = 100*D := rfl
  have enough : m ≤ good.card := by omega
  have low (i : ℕ) (hi : i ∈ good) : 1 ≤ i := by
    have hl := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
    have hpos : 0 < h*T := Nat.mul_pos hh.1 (by omega)
    omega
  let S := good.image (fun i => i-1)
  refine ⟨(h+1)*T, S, ?_, ?_⟩
  · have hs : S.card = good.card := by
      apply Finset.card_image_iff.mpr
      intro i hi j hj hij
      change i-1 = j-1 at hij
      have := low i hi
      have := low j hj
      omega
    omega
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hiI, hx, hv⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, htop⟩ := Finset.mem_Ico.mp hiI
    have hip := low i hi
    refine ⟨by omega, ?_⟩
    have ht₁ : i-1+1 = i := by omega
    have ht₂ : i-1+2 = i+1 := by omega
    rw [ht₁,ht₂]
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hv
    have ht : T = 10 ^ (2*(m+1001)) := scale_pow m
    change lead m*T ≤ a (i+1) at hlo
    change a (i+1) < (lead m+1)*T at hhi
    rw [ht] at hlo hhi
    exact CommaLeading.contains_ct_of_interval hm hx hlo hhi

end ShannonPermutation


namespace CommaTable
open OMA.S_oeis_a369303 CommaPrefix

/-- Chunkable binary interval verification, with logarithmic stack depth. -/
def allBlock (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => f lo
  | d+1 => allBlock f lo d && allBlock f (lo+2^d) d

theorem allBlock_sound {f : ℕ → Bool} {lo d : ℕ} (h : allBlock f lo d = true) :
    ∀ i, lo ≤ i → i < lo+2^d → f i = true := by
  induction d generalizing lo with
  | zero =>
    intro i ha hb
    have : i=lo := by simp only [pow_zero] at hb; omega
    simpa [this, allBlock] using h
  | succ d ih =>
    simp only [allBlock, Bool.and_eq_true] at h
    intro i ha hb
    rw [pow_succ] at hb
    by_cases hx : i < lo+2^d
    · exact ih h.1 i ha hx
    · exact ih h.2 i (by omega) (by omega)

/-- Exact n-point window, read in reverse without creating lists of integers. -/
def allWindow (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (lo+n) && allWindow f lo n

theorem allWindow_sound {f : ℕ → Bool} {lo n : ℕ} (h : allWindow f lo n = true)
    {x : ℕ} (hx : lo ≤ x) (hy : x < lo+n) : f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allWindow, Bool.and_eq_true] at h
    by_cases hl : x=lo+n
    · simpa only [hl] using h.1
    · exact ih h.2 (by omega)

structure Tables where
  val : ℕ → ℕ
  time : ℕ → ℕ
  pred : ℕ → ℕ

def word (D : Tables) (i : ℕ) := ct (D.val (i-2)) (D.val (i-1))
def start (D : Tables) (i : ℕ) :=
  if D.pred i = 0 then 1 else D.val (D.pred i-1)+1

def used (D : Tables) (i x : ℕ) : Bool :=
  decide (0 < D.time x ∧ D.time x ≤ i ∧ D.val (D.time x-1) = x)

def step (D : Tables) (i : ℕ) : Bool :=
  let m := D.val i
  let w := word D i
  let p := D.pred i
  let lo := start D i
  decide (0 < m ∧ D.time m = i+1) &&
    (if i < 2 then decide (m = i+1) else
      decide ((p = 0 ∨ (2 ≤ p-1 ∧ p ≤ i ∧ word D (p-1) = w)) ∧ lo ≤ m) &&
      hasWord m w &&
      allWindow (fun x => used D i x || !hasWord x w) lo (m-lo))

theorem basic {D : Tables} {i : ℕ} (h : step D i = true) :
    0 < D.val i ∧ D.time (D.val i) = i+1 := by
  have hh := ((Bool.and_eq_true_iff).mp h).1
  exact of_decide_eq_true hh

theorem small {D : Tables} {i : ℕ} (h : step D i = true) (hi : i < 2) :
    D.val i=i+1 := by
  have hh := ((Bool.and_eq_true_iff).mp h).2
  simp only [hi, ↓reduceIte, decide_eq_true_eq] at hh
  exact hh

theorem large {D : Tables} {i : ℕ} (h : step D i = true) (hi : 2 ≤ i) :
    (D.pred i = 0 ∨ (2 ≤ D.pred i-1 ∧ D.pred i ≤ i ∧ word D (D.pred i-1) = word D i)) ∧
    start D i ≤ D.val i ∧ Contains (D.val i) (word D i) ∧
    ∀ x, start D i ≤ x → x < D.val i → Contains x (word D i) →
      ∃ j, j < i ∧ D.val j=x := by
  have hh := ((Bool.and_eq_true_iff).mp h).2
  simp only [show ¬i < 2 by omega, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hh
  refine ⟨hh.1.1.1, hh.1.1.2, (hasWord_iff _ _).mp hh.1.2, ?_⟩
  intro x hx hy he
  have hv := allWindow_sound hh.2 hx (by omega : x < start D i + (D.val i-start D i))
  simp only [(hasWord_iff _ _).mpr he, Bool.not_true, Bool.or_false, used, decide_eq_true_eq] at hv
  exact ⟨D.time x - 1, by omega, hv.2.2⟩

theorem covered {D : Tables} {N : ℕ} (h : ∀ i < N, step D i = true)
    (i : ℕ) (hi : i < N) (hi2 : 2 ≤ i) (x : ℕ) (hx : 0 < x) (hm : x ≤ D.val i)
    (hw : Contains x (word D i)) : ∃ j, j ≤ i ∧ D.val j=x := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨hp,_,_,hwin⟩ := large (h i hi) hi2
    by_cases he : x=D.val i
    · exact ⟨i, le_rfl, he.symm⟩
    by_cases hl : start D i ≤ x
    · obtain ⟨j,hj,hxj⟩ := hwin x hl (by omega) hw
      exact ⟨j, hj.le, hxj⟩
    rcases hp with hz | ⟨ha,hb,hc⟩
    · simp [start, hz] at hl
      omega
    have hp : D.pred i ≠ 0 := by omega
    simp only [start, hp, ↓reduceIte] at hl
    obtain ⟨j,hj,hv⟩ := ih (D.pred i-1) (by omega) (by omega) ha (by omega) (hc ▸ hw)
    exact ⟨j, by omega, hv⟩

def dataPrefix (D : Tables) (n : ℕ) := (List.range n).map D.val

theorem query_prefix (D : Tables) (i : ℕ) :
    query (dataPrefix D (i+2)) = word D (i+2) := by
  simp [query, dataPrefix, word, List.getD, List.range_succ]

theorem verified {D : Tables} {N : ℕ} (h : ∀ i < N, step D i = true) (hN : 2 ≤ N) :
    ∀ k, k+2 ≤ N → terms k = dataPrefix D (k+2) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 := small (h 0 (by omega)) (by decide)
    have h1 := small (h 1 (by omega)) (by decide)
    simp [terms, dataPrefix, List.range_succ, h0, h1]
  | succ k ih =>
    intro hk
    have hlen : k+2 < N := by omega
    have hprev := ih (by omega)
    have hb := basic (h (k+2) hlen)
    have hgood := large (h (k+2) hlen) (by omega)
    have matchWord : Contains (D.val (k+2)) (query (dataPrefix D (k+2))) := by
      simpa only [query_prefix] using hgood.2.2.1
    have fresh : D.val (k+2) ∉ dataPrefix D (k+2) := by
      intro hm
      obtain ⟨j,hj,hv⟩ := List.mem_map.mp hm
      have hji := List.mem_range.mp hj
      have ht := (basic (h j (by omega))).2
      rw [hv] at ht
      omega
    have lower (x : ℕ) (hx : 0 < x) (hlt : x < D.val (k+2))
        (hw : Contains x (query (dataPrefix D (k+2)))) : x ∈ dataPrefix D (k+2) := by
      rw [query_prefix] at hw
      obtain ⟨j,hj,hv⟩ := covered h (k+2) hlen (by omega) x hx hlt.le hw
      have hji : j < k+2 := by
        by_contra! he
        have hjk : j = k+2 := by omega
        rw [hjk] at hv
        omega
      exact List.mem_map.mpr ⟨j,List.mem_range.mpr hji,hv⟩
    have hv := next_eq_of_witness (L := dataPrefix D (k+2)) (lo := D.val (k+2))
      (m := D.val (k+2)) lower (by simp [window]) hb.1 fresh matchWord
    rw [terms, hprev, hv]
    change dataPrefix D (k+2) ++ [D.val (k+2)] = dataPrefix D ((k+2)+1)
    simp [dataPrefix, List.range_succ]

theorem values_verified {D : Tables} {N : ℕ} (h : ∀ i < N, step D i = true) (hN : 2 ≤ N)
    {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ N) : a n = D.val (n-1) := by
  have he := verified h hN (N-2) (by omega)
  have hN' : N-2+2=N := by omega
  rw [hN'] at he
  rw [value_of_prefix (k := N-2) hn (by omega), he]
  simp [dataPrefix, List.getD, show n-1 < N by omega]
end CommaTable


namespace CommaTable
open OMA.S_oeis_a369303 CommaPrefix

def digitSlice : ℕ → ℕ → List ℕ
  | 0, n => Nat.digits 10 n
  | k+1, n => if n=0 then [] else n%10 :: digitSlice k (n/10)

theorem digitSlice_eq (k n : ℕ) : digitSlice k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hn : n=0
    · simp [digitSlice, hn]
    · simp only [digitSlice, hn, ↓reduceIte, ih]
      exact (Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn)).symm

def prefixTest : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys => x == y && prefixTest xs ys

theorem prefixTest_iff (xs ys : List ℕ) : prefixTest xs ys = true ↔ xs <+: ys := by
  induction xs generalizing ys with
  | nil => simp [prefixTest]
  | cons x xs ih =>
    cases ys with
    | nil => simp [prefixTest]
    | cons y ys => simp [prefixTest, List.cons_prefix_cons, ih]

def infixTest (xs : List ℕ) : List ℕ → Bool
  | [] => xs.isEmpty
  | y::ys => prefixTest xs (y::ys) || infixTest xs ys

theorem infixTest_iff (xs ys : List ℕ) : infixTest xs ys = true ↔ xs <:+: ys := by
  induction ys with
  | nil => simp [infixTest]
  | cons y ys ih => simp only [infixTest, Bool.or_eq_true, prefixTest_iff, ih, List.infix_cons_iff]

def fastHas (x w : ℕ) := infixTest (digitSlice 2 w) (digitSlice 5 x)
theorem fastHas_eq (x w : ℕ) : fastHas x w = hasWord x w := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastHas, infixTest_iff, digitSlice_eq, hasWord_iff, Contains]

def fastQ (D : Tables) (i : ℕ) :=
  10*(D.val (i-2)%10)+(digitSlice 5 (D.val (i-1))).getLastD 0

theorem fastQ_eq (D : Tables) (i : ℕ) : fastQ D i = word D i := by
  simp [fastQ, word, ct, lead, digitSlice_eq]

def fastStep (D : Tables) (i : ℕ) : Bool :=
  let m := D.val i
  let w := fastQ D i
  let p := D.pred i
  let lo := start D i
  decide (0 < m ∧ D.time m = i+1) &&
    (if i < 2 then decide (m = i+1) else
      decide ((p = 0 ∨ (2 ≤ p-1 ∧ p ≤ i ∧ fastQ D (p-1) = w)) ∧ lo ≤ m) &&
      fastHas m w &&
      allWindow (fun x => used D i x || !fastHas x w) lo (m-lo))

theorem fastStep_eq (D : Tables) (i : ℕ) : fastStep D i = step D i := by
  simp only [fastStep, step,fastQ_eq,fastHas_eq]
end CommaTable


namespace CommaTable
open OMA.S_oeis_a369303 CommaPrefix

def radix (w : ℕ) := if w < 10 then 10 else 100

theorem residue_of_prefix {x w : ℕ} (hw : 0 < w) (hb : w < 100)
    (h : Nat.digits 10 w <+: Nat.digits 10 x) : x % radix w = w := by
  have hx : 0 < x := by
    by_contra! hn
    have he : x=0 := by omega
    rw [he,Nat.digits_zero] at h
    have hn' := List.prefix_nil.mp h
    rw [Nat.digits_def' (by decide) hw] at hn'
    contradiction
  rw [Nat.digits_def' (by decide) hx, Nat.digits_def' (by decide) hw,
    List.cons_prefix_cons] at h
  by_cases h1 : w < 10
  · simp [radix,h1,← h.1,Nat.mod_eq_of_lt h1]
  · have hd : 0 < w/10 := by omega
    rw [Nat.digits_def' (by decide) hd] at h
    have hx' : 0 < x/10 := by
      by_contra! hn
      have hz : x/10=0 := by omega
      rw [hz,Nat.digits_zero] at h
      have he := List.prefix_nil.mp h.2
      contradiction
    rw [Nat.digits_def' (by decide) hx', List.cons_prefix_cons] at h
    simp only [radix,h1,↓reduceIte]
    omega

theorem exists_pos {x w k : ℕ} (hw : 0 < w) (hb : w < 100) (hbound : x < 10^k)
    (h : Contains x w) : ∃ j < k, (x / 10^j) % radix w = w := by
  induction k generalizing x with
  | zero =>
    have hz : x=0 := by simpa using hbound
    unfold Contains at h
    rw [hz,Nat.digits_zero, Nat.digits_def' (by decide) hw] at h
    simp at h
  | succ k ih =>
    by_cases hx : x=0
    · unfold Contains at h
      rw [hx,Nat.digits_zero,Nat.digits_def' (by decide) hw] at h
      simp at h
    have hx' : 0 < x := Nat.pos_of_ne_zero hx
    unfold Contains at h
    rw [Nat.digits_def' (by decide) hx', List.infix_cons_iff] at h
    rcases h with hp | ht
    · rw [← Nat.digits_def' (by decide) hx'] at hp
      exact ⟨0, by omega, by simpa using residue_of_prefix hw hb hp⟩
    · have hbd : x/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hbound)
      obtain ⟨j,hj,he⟩ := ih hbd ht
      exact ⟨j+1,by omega,by simpa only [pow_succ',Nat.div_div_eq_div_mul] using he⟩

theorem allWindow_complete {f : ℕ → Bool} {lo n : ℕ}
    (h : ∀ x, lo ≤ x → x < lo+n → f x = true) : allWindow f lo n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allWindow,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih (fun x hx hy => h x hx (by omega))⟩

def stride (f : ℕ → Bool) (lo hi s b w : ℕ) : Bool :=
  let low := lo/s/b
  let high := hi/s/b
  allWindow (fun k =>
    let base := (k*b+w)*s
    let left := max lo base
    allWindow f left (min hi (base+s)-left)) low (high+1-low)

theorem stride_sound {f : ℕ → Bool} {lo hi s b w : ℕ}
    (hs : 0<s) (h : stride f lo hi s b w = true)
    {x : ℕ} (hx : lo ≤ x) (hy : x < hi) (he : (x/s)%b=w) : f x = true := by
  let k := x/s/b
  have hk : lo/s/b ≤ k := Nat.div_le_div_right (Nat.div_le_div_right hx)
  have ht : k ≤ hi/s/b := Nat.div_le_div_right (Nat.div_le_div_right hy.le)
  have hc := allWindow_sound (f := fun k =>
    allWindow f (max lo ((k*b+w)*s)) (min hi ((k*b+w)*s+s)-max lo ((k*b+w)*s))) h hk (by omega)
  have he' : k*b+w = x/s := by
    have hd := Nat.mod_add_div (x/s) b
    dsimp [k]
    rw [← he, Nat.mul_comm]
    omega
  rw [he'] at hc
  have hlow := Nat.div_mul_le_self x s
  have htop : x < x/s*s+s := by
    have hmod := Nat.mod_lt x hs
    have heq := Nat.mod_add_div x s
    rw [Nat.mul_comm s] at heq
    omega
  apply allWindow_sound hc (max_le hx hlow)
  omega

def strideStep (D : Tables) (i : ℕ) : Bool :=
  let m := D.val i
  let w := fastQ D i
  let p := D.pred i
  let lo := start D i
  decide (0 < m ∧ D.time m = i+1) &&
    (if i < 2 then decide (m = i+1) else
      decide ((p = 0 ∨ (2 ≤ p-1 ∧ p ≤ i ∧ fastQ D (p-1) = w)) ∧ lo ≤ m) &&
      fastHas m w && decide (0 < w ∧ w < 100 ∧ m ≤ 100000) &&
      allWindow (fun j => stride (used D i) lo m (10^j) (radix w) w) 0 5)

theorem strideStep_sound {D : Tables} {i : ℕ} (h : strideStep D i = true) : step D i = true := by
  rw [←fastStep_eq]
  unfold fastStep strideStep at *
  dsimp only at *
  by_cases hi : i < 2
  · simpa only [hi, ↓reduceIte] using h
  simp only [hi,↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at *
  refine ⟨h.1, h.2.1.1, allWindow_complete ?_⟩
  intro x hx hxm
  have hle := h.2.1.1.1.2
  have hlim := h.2.1.2.2.2
  have hh : x < D.val i := by omega
  by_cases hmatch : fastHas x (fastQ D i) = true
  · have hcontains := (hasWord_iff _ _).mp ((fastHas_eq _ _) ▸ hmatch)
    obtain ⟨j,hj,he⟩ := exists_pos (k:=5) h.2.1.2.1 h.2.1.2.2.1 (by omega) hcontains
    have hs := allWindow_sound h.2.2 (Nat.zero_le j) hj
    have hu := stride_sound (by positivity) hs hx hh he
    simp only [hu, Bool.true_or]
  · simp_all
end CommaTable


namespace CommaTable
open OMA.S_oeis_a369303

def Band (f : ℕ → Bool) (lo hi : ℕ) := ∀ x, lo ≤ x → x < hi → f x = true

theorem band_block {f : ℕ → Bool} {lo d : ℕ} (h : allBlock f lo d = true) :
    Band f lo (lo+2^d) := allBlock_sound h

theorem band_merge {f : ℕ → Bool} {a b c : ℕ} (hl : Band f a b) (hr : Band f b c) :
    Band f a c := by
  intro x hx hy
  by_cases h : x < b
  · exact hl x hx h
  · exact hr x (by omega) hy

def listed (n : ℕ) : Bool := [1,2,10,11,2863,3164,3545,3947,6835,6947,7052].contains n

def verifyFixed (D : Tables) (i : ℕ) :=
  (D.val i == i+1) == listed (i+1)

theorem final_set {D : Tables} (hr : Band (strideStep D) 0 7052)
    (hf : Band (verifyFixed D) 0 7052) :
    {n : ℕ | 1 ≤ n ∧ n ≤ 7052 ∧ a n = n} =
      {1,2,10,11,2863,3164,3545,3947,6835,6947,7052} := by
  have hv {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ 7052) : a n = D.val (n-1) :=
    values_verified (fun i hi => strideStep_sound (hr i (Nat.zero_le _) hi)) (by decide) hn hb
  have hl {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ 7052) : (a n = n ↔ listed n = true) := by
    have h := hf (n-1) (Nat.zero_le _) (by omega)
    simp only [verifyFixed, show n-1+1=n by omega, beq_iff_eq] at h
    rw [hv hn hb]
    rw [← h]
    simp
  ext n
  change (1 ≤ n ∧ n ≤ 7052 ∧ a n = n) ↔ _
  have members : listed n = true ↔ n ∈ ({1,2,10,11,2863,3164,3545,3947,6835,6947,7052} : Set ℕ) := by
    simp [listed]
  constructor
  · rintro ⟨hn,hb,he⟩
    exact members.mp ((hl hn hb).mp he)
  · intro hm
    have range : 1 ≤ n ∧ n ≤ 7052 := by
      simp at hm
      omega
    exact ⟨range.1,range.2,(hl range.1 range.2).mpr (members.mpr hm)⟩
end CommaTable

namespace CheckTable
open CommaTable OMA.S_oeis_a369303
def valuesNode1_3 (i : ℕ) : ℕ := if i < 64 then 0xa80d4003808400500df0078020037001704e00be0174137004c05b02d4077004805102ac07600440470284075004003d025c074003c033 else 0x3f4024008c14a05000d5026415603840e003780e803c80e904e808500841390258035057c07d00640fb023002d07fc07c066c08e0374018
def valuesNode0_3 (i : ℕ) : ℕ := if i < 32 then 0x2340730218029023c022001002b04d807201ec0d301bc07a039c08301c4003007c06e003400b0028078034807901c0016005400c0008001 else valuesNode1_3 i
def valuesNode4_6 (i : ℕ) : ℕ := if i < 160 then 0x12c20003640bf026003b0e3c087055406502e01a40390054067001c04640aa013832b02242c7030416902040ec098c0a3052c13c02dc161 else 0x53014e0674067024002800b019a0268036069409108280ea069812505080db01980c00488063017001d039411801480fc03680af00d00e3
def valuesNode3_6 (i : ℕ) : ℕ := if i < 128 then 0x9813b02d005305cc080006c10f0208025050410400fc16a00680d801900ac03e803901200d701fc106041407e03880f102880d6022003e else valuesNode4_6 i
def valuesNode0_6 (i : ℕ) : ℕ := if i < 96 then valuesNode0_3 i else valuesNode3_6 i
def valuesNode7_9 (i : ℕ) : ℕ := if i < 256 then 0x32c16307f80ad05641b807b415800c405e067808b05881cd01a409206b817d01a008a05a026c041c04209900f6070c0b603d40300cd80f4 else 0x82c15b0b2011206bc13d02b81a703dc04a071802f067c0a001001e101a809407082130510113080409306f4231030806009b40ef05681c4
def valuesNode6_9 (i : ℕ) : ℕ := if i < 224 then 0x76011a015c2d203b817404400ed001c0490578212062414f009c14d05501c5050c0eb055c16003f800508c80f000b81ce039815009b80f3 else valuesNode7_9 i
def valuesNode9_11 (i : ℕ) : ℕ := if i < 320 then 0x2982650270006010403200e0262030c204027c05f080c095071c21c06a00ff080809b00dc24502e403a002005508200f8076c2140544177 else 0x42826606f827702901cf05c804c09bc147049011104fc09d0b24181082409e0cb010908741a00294216051811d0854152051411b05ac13e
def valuesNode11_13 (i : ℕ) : ℕ := if i < 384 then 0x10c270032010000f026711300b00b443f311881230ff80f90e6812606c015d07401b1059025105fc153057032d05b01b9072020c04201a9 else 0x75c3f50594227087c1e5085c148049c39105f80c9040822608781b305b42a206ec1c908f81da06ac10108d01ba06a80cc06c812c05d81cc
def valuesNode9_13 (i : ℕ) : ℕ := if i < 352 then valuesNode9_11 i else valuesNode11_13 i
def valuesNode6_13 (i : ℕ) : ℕ := if i < 288 then valuesNode6_9 i else valuesNode9_13 i
def valuesNode0_13 (i : ℕ) : ℕ := if i < 192 then valuesNode0_6 i else valuesNode6_13 i
def valuesNode14_16 (i : ℕ) : ℕ := if i < 480 then 0xa041b405e02ca076412d05bc280078c16e011005609d816608601750b5423306201280024390043830d11380a80aa444d02c833502ec2e6 else 0x9c81200cc006c02f0050016032a03180620cfc0b30b4c187116010d0a7c3f404542db03142e707040610b781cb091c18006b010c0cb81d2
def valuesNode13_16 (i : ℕ) : ℕ := if i < 448 then 0x72820f047032f08f02e507442050310271040c20e03280cd08e82ee083410b0a8c22808b42cb08fc23b01ac0b1011804d0b901a1029c27a else valuesNode14_16 i
def valuesNode16_18 (i : ℕ) : ℕ := if i < 544 then 0x11439309002ef092421905c028508a42200654221091034207bc23d059c2370aac18b08b80590ce423009e013108b028a08d423609a00ba else 0x7c026a02f433a0a502a003381290b180a909a4460047828b086818c09ec149045027905e42d60a6c2f008881d30adc22a08e42ad094c238
def valuesNode18_20 (i : ℕ) : ℕ := if i < 608 then 0x7582cc10281bf0c3c18a06880c70e981eb11641710a5428307702900a942df09042f1088c1dd0ba41b506342e806b411f0b501d40a081e4 else 0xec01f10bc821b060c31108901de0c6c24806dc1840d301c007b81bc07542980a782ea065827d061839e0a5c29609f01820a181b604c8284
def valuesNode16_20 (i : ℕ) : ℕ := if i < 576 then valuesNode16_18 i else valuesNode18_20 i
def valuesNode13_20 (i : ℕ) : ℕ := if i < 512 then valuesNode13_16 i else valuesNode16_20 i
def valuesNode21_23 (i : ℕ) : ℕ := if i < 704 then 0xb400d00cc44c404a834a045c392079c2f909d00cf0c482580a70352095027e05f034e0ad4130068c4880ac83a3117028d093c3f80a743b7 else 0xe742100d0012e063833e05ec30a0d983130bb01e80cec31a07881210cc846a05e83030b681330b5c3020be82af0bd42420b342f307d424b
def valuesNode20_23 (i : ℕ) : ℕ := if i < 672 then 0x7e82a70be02ae09cc1160bd028c08ac24a0a642a60b802a40a842eb079828707a83940ad819101b405a0ed81f408941e00dfc252077c04f else valuesNode21_23 i
def valuesNode23_25 (i : ℕ) : ℕ := if i < 768 then 0xfe42fb0acc3950bf82590a682a80d602b80a3c207116c24e0f543f7081837112242ba0d4c22f093034d095837e07a433311b81f20d54185 else 0xfec38e131412b0ee024d0e5c3960d2446b114044f14044930b8837b122c26b0e6449d12282880d9c3f6065c31712482cf10e445d0b38407
def valuesNode25_27 (i : ℕ) : ℕ := if i < 832 then 0x7b03ad11684a60e1445711584a7172445511504cf15944950b60321125030c0d74453114841b110c451117c3df11840d10f2c47e09542bd else 0x11bc520147c4bd11b44bc142c46c11a469110bc468119c42511fc46611944bb10443ea119051e0fa44630fa062d12e845e12a03c10ff4474
def valuesNode23_27 (i : ℕ) : ℕ := if i < 800 then valuesNode23_25 i else valuesNode25_27 i
def valuesNode20_27 (i : ℕ) : ℕ := if i < 736 then valuesNode20_23 i else valuesNode23_27 i
def valuesNode13_27 (i : ℕ) : ℕ := if i < 640 then valuesNode13_20 i else valuesNode20_27 i
def valuesNode0_27 (i : ℕ) : ℕ := if i < 416 then valuesNode0_13 i else valuesNode13_27 i
def valuesNode28_30 (i : ℕ) : ℕ := if i < 928 then 0x13085e9161048d12306371c4c4871218623192c4850fb85bf19284c112105e8160c4831208619179c5240fb448116085b50fb04c01798480 else 0x14cc64e19345ec16205eb17a8497161c763161852712585851bfc71612445261abc7150fbc4901ab8529123c64c1a6c48e130c6871c50525
def valuesNode27_30 (i : ℕ) : ℕ := if i < 896 then 0x148c5d30fac47d1c4855b11f047b15445ab11e847914f44d911e0522151c52112fc47711d856f1bd447311c84f713b447111c0475138c4be else valuesNode28_30 i
def valuesNode30_32 (i : ℕ) : ℕ := if i < 992 then 0xfc4778127049b1ddc7591c6c3f01c6877619485ef1ad06b3194471919405ee1c60717126858a165c6b21ac449917b458d193c6b01260589 else 0x22146c30fe84a90fc86b9177025020844a512907bd19cc6b61dec6b5194c4a312885a1183c77a128458b197c4a0127c65517ec49e1de45f1
def valuesNode32_34 (i : ℕ) : ℕ := if i < 1056 then 0x177421120fc40112c483e1c746410ad07db12bc6691bac4001df464009d48e91df04ae1adc67d12b44ac1b5c72712ac3ff18143fc12a84b0 else 0xe7c2ff0c1031c0ae42ed07cc3b30c4036a0b8431e0da42d90e803680c3833c0d3c2dc21084b31f9478b12c88411cec7811324246210077e
def valuesNode30_34 (i : ℕ) : ℕ := if i < 1024 then valuesNode30_32 i else valuesNode32_34 i
def valuesNode27_34 (i : ℕ) : ℕ := if i < 960 then valuesNode27_30 i else valuesNode30_34 i
def valuesNode35_37 (i : ℕ) : ℕ := if i < 1152 then 0x1db43cc228c4cb20ac412211c4c8285442621184b6200c74f12d48451f1c6e11dfc4ca0aec3ae21104b41fbc79f131c843131883519082aa else 0xdb03160ed03810bf027f0ea431904bc18f0f5035f0ac43500d102ac0dcc3800a4833d0ec41f620e06a40c60907133485310c083712dc836
def valuesNode34_37 (i : ℕ) : ℕ := if i < 1120 then 0x26c44cc0d183720d2c1340ce019006488341db03c2253440210103700d782b00db83820d1430b0ee41fb0c5435c0a443140dac31d0bd8243 else valuesNode35_37 i
def valuesNode37_39 (i : ℕ) : ℕ := if i < 1216 then 0x103431f0f5c3790e843d20c8883b1c2037c25ac4b929e474512e083a1a942be23cc4e2095c3a420e4643096888f14003510f583600a24198 else 0x1570add100c4180de83ba07f036f0f0025f0b8c3ac064c13530984ce22dc7090cdcbc31ae8b5f1958afb17c8a971638a3314a89cf13e0957
def valuesNode39_41 (i : ℕ) : ℕ := if i < 1280 then 0x1e0890913901f730a04061b3450a0e7090811043cd0b103470f783af06643dd0f283000e0c3a8098037d0e6083c101471e241876e0e6cc27 else 0x13b889b2430408212c4d122688491c28354226490b1340c2911109bb14243b50ea83240c8c3200cd0898212050c0f8084a20f44da1f9890a
def valuesNode37_41 (i : ℕ) : ℕ := if i < 1248 then valuesNode37_39 i else valuesNode39_41 i
def valuesNode34_41 (i : ℕ) : ℕ := if i < 1184 then valuesNode34_37 i else valuesNode37_41 i
def valuesNode27_41 (i : ℕ) : ℕ := if i < 1088 then valuesNode27_34 i else valuesNode34_41 i
def valuesNode42_44 (i : ℕ) : ℕ := if i < 1376 then 0x18e08c1103c3d80d04c2f136c8d5136084e1ecc548227c84d1750afc135cc2e10e8871135889e2a0c624243c5390c142dd30b44d520347a9 else 0x1378fab14d0f47163cee316b0ae713748a1278c53e2bf44dc228097f1a982bf39fc532386c40936dc413354c52c246c76f0e94cef14acc8b
def valuesNode41_44 (i : ℕ) : ℕ := if i < 1344 then 0x1350c2c1070a1f13b02930e1889d2be857024384190f843ce0c043ab0ef025b30ac528217441d30a84d31fe4795134884c1cc45c0227090d else valuesNode42_44 i
def valuesNode44_46 (i : ℕ) : ℕ := if i < 1440 then 0x4048502219c5440d0c1f8404458c205c5f4213c52d25b05f32bf840b138096a13d830640404df2494578065100f17c0b4b10541fd0f1100e else 0x2d786bc405c68824bc5932bfc428405859221ec658405456624e45a80d8828e4050591232c590404c5522aac40c13948a2291c69c25b44e1
def valuesNode46_48 (i : ℕ) : ℕ := if i < 1504 then 0x27384e9229ca01186897013a08a6264c5b625bc52e25b870b0d5907317d4b0f139c8a5237c7002c0459521404e6229099d1728b001038594 else 0x1681203150119f1c8113b18b8b7314c0b61195c85117d8b601af4b0314bcb021aec972105c70c0d210d713a89431950971105841410406b8
def valuesNode44_48 (i : ℕ) : ℕ := if i < 1472 then valuesNode44_46 i else valuesNode46_48 i
def valuesNode41_48 (i : ℕ) : ℕ := if i < 1408 then valuesNode41_44 i else valuesNode44_48 i
def valuesNode49_51 (i : ℕ) : ℕ := if i < 1600 then 0x21505ad30787710e1cc1d1068549307041f4fe44f122b48ac28d06ce2d904f022ac98916609d2140c3574fe05374fdc4312f5c5f72744659 else 0xf3c2bc0bdc3a230845f928d47854ff06922e944360d683594fec5f829447214fe86c427b4535308071f307c73222bc85619808ae21545fc
def valuesNode48_51 (i : ℕ) : ℕ := if i < 1568 then 0x2d8c42009843bb4fd85312d044ef22a885219a89d01dc03a74e4c5a34cbc7844b2c764269c4eb22a4a3218188a82d885a225cc6440971267 else valuesNode49_51 i
def valuesNode51_53 (i : ℕ) : ℕ := if i < 1664 then 0x16a43d90dd035b0ef81f94ffc5fa30244334ff86bf2ad465b28d865a27506be274c4210c1c2fd4ff44f2282c7802d945450f4c3e20ef42c5 else 0x57ac78c296c6a70b055871c709f713d08b12c646f622c0b6618409d7191425d548c54652fc43b31b46c027584f31fa545b1ca0a6f1e0c9d5
def valuesNode53_55 (i : ℕ) : ℕ := if i < 1728 then 0xf683640ca43c65f7854c5dec54b5c5c5415acc54a593c53f33444fa22d0a961b608b3215c6741fc0a3713e48b22ebc7962d9c41e13d48ca else 0xd943c330885505f845c13664723216878822e08b52a6467e216442a5f805385f7c55d34d478728e865d21607222a6065c28e478628e056d
def valuesNode51_55 (i : ℕ) : ℕ := if i < 1696 then valuesNode51_53 i else valuesNode53_55 i
def valuesNode48_55 (i : ℕ) : ℕ := if i < 1632 then valuesNode48_51 i else valuesNode51_55 i
def valuesNode41_55 (i : ℕ) : ℕ := if i < 1536 then valuesNode41_48 i else valuesNode48_55 i
def valuesNode27_55 (i : ℕ) : ℕ := if i < 1312 then valuesNode27_41 i else valuesNode41_55 i
def valuesNode0_55 (i : ℕ) : ℕ := if i < 864 then valuesNode0_27 i else valuesNode27_55 i
def valuesNode56_58 (i : ℕ) : ℕ := if i < 1824 then 0x2b2464609799d319f196f187990b16e98a7155984317f4cdb15557e71894be113f48ba299475a1fa97e61cf09112a6c427308c4fc22e48b6 else 0x10a45436f185fe31146a90b01b631450e611658c2414107e734fc7c8216c4ff2308b2d1aa03086bfc5576a6c50d37f442413f88d468dc6e2
def valuesNode55_58 (i : ℕ) : ℕ := if i < 1792 then 0x21787fa2a685545f9444531dc78928ec4230f903e30efc3c90f157e41c94b2315383615f8c7242afc42213ec9102df45535f88567304c53a else valuesNode56_58 i
def valuesNode59_61 (i : ℕ) : ℕ := if i < 1920 then 0x143c86110b87aa2379bcc1458beb16f9bcb1668d0d1579bca1664ca914388601454c321569bc91754c3110b462f30c042c172cee214208be else 0x23348cc23d08e023248631ef887c23208c7235886823188c5249891223108c321c880e218851022408c022fc82c2060a9f1535bcd17fcc4f
def valuesNode58_61 (i : ℕ) : ℕ := if i < 1888 then 0x3b147b42a7850722f4bf51d408bc2a746ec1fac3096f205a76f1c536368c57130946c1217c42b1d1885c14188042e1c50522ecb911e80a9c else valuesNode59_61 i
def valuesNode55_61 (i : ℕ) : ℕ := if i < 1856 then valuesNode55_58 i else valuesNode58_61 i
def valuesNode62_64 (i : ℕ) : ℕ := if i < 2016 then 0x381c434144ca3c27608e4238ca7025d891723888e128808ea23748dc2830a02236c8da26f09a821946013b9055f6f3869332cc5122364975 else 0x32f47720f41d5714ecd171bdcc352398b3715e88e523f0bc41f709d92b4c70d0db5cf31585c8f1984c591aa82c270ac65e39ac5606f3c61b
def valuesNode61_64 (i : ℕ) : ℕ := if i < 1984 then 0x26788d82458958235c8d3221894423488d124e899423408cf24c0822245486416dcd541800c34166cc3310c868935485112450974244c8ce else valuesNode62_64 i
def valuesNode64_66 (i : ℕ) : ℕ := if i < 2080 then 0x21986167ec06632ffc70e0c9dfaf1c98d8516c83260c95fae1591f4b1b14d21145cc362a80b9b1dcc3d17b9c5b17a0c5c3787c5c276ec662 else 0x7ec86c230ec4351ca4c3a1589fb11994ecf1990c391670ee51460c382a848fd30dcae81f449191f408eb23a09b22a10918239c869177894e
def valuesNode66_68 (i : ℕ) : ℕ := if i < 2144 then 0x2858aa323c08ef2a88a3e25ec8ee277098021ac78d32309db28f48ed25e89da23b0979247097825dc86a1ca8c3c1808d551464ee61720328 else 0x2da88fe33c0b062da4ade23ec8fa2c4098a1f4caa42da08f925f4aac2900a3f27788f82774a7a23dc97c29208f623d47d22d308f223c49e4
def valuesNode64_68 (i : ℕ) : ℕ := if i < 2112 then valuesNode64_66 i else valuesNode66_68 i
def valuesNode61_68 (i : ℕ) : ℕ := if i < 2048 then valuesNode61_64 i else valuesNode64_68 i
def valuesNode55_68 (i : ℕ) : ℕ := if i < 1952 then valuesNode55_61 i else valuesNode61_68 i
def valuesNode69_71 (i : ℕ) : ℕ := if i < 2240 then 0x355c6c6355872d30f866630f451a325cb052b50a441f5c7d62468db61c04ee7153c3c80dd5fb41678d7b15a1fb31a74de910dc72c320086e else 0x1cb8e1d1470c4010e061138686c7356051b36e878a3264a452ad89023260ac02948b6d2db086f180ce1c2404c81297091d30fc76536e459f
def valuesNode68_71 (i : ℕ) : ℕ := if i < 2208 then 0x18e4c962aa49f821b472b2f60aa82dacaa72784a431f54a422c10aa627809df2904aa521b059d36e090032549ee2dd07d41fc4c9423fcbce else valuesNode69_71 i
def valuesNode71_73 (i : ℕ) : ℕ := if i < 2304 then 0x1e3cc9d2414be22c90b08247cc9c2c1cb9c2410c9b2ce0a66240cc9a2df8b1a2478e1e19d4ee815a5fb6181ccc71731fb51e38c631cbcc41 else 0x21d475b37089223118b2e21d06c8357892133e8b882b28b092480c4219fcc832db88731474c8221c066b3d2043c199cf4615a9fb71b64f33
def valuesNode73_75 (i : ℕ) : ℕ := if i < 2368 then 0x1e44c5a21e45423ed8aad3d48a493bb89e53a289812fb082332148781efcc641f6087714f0e262490bf62e488761e40c00248cd591cf4c84 else 0x3ba843e1e48c441b2cca1321c8873d246ca310c6c92f64ee91e84d5a10f45a441f07f24068b753140b11387c6e33218b0a21f4558332087a
def valuesNode71_75 (i : ℕ) : ℕ := if i < 2336 then valuesNode71_73 i else valuesNode73_75 i
def valuesNode68_75 (i : ℕ) : ℕ := if i < 2272 then valuesNode68_71 i else valuesNode71_75 i
def valuesNode76_78 (i : ℕ) : ℕ := if i < 2464 then 0x3eb092a41f48193460b6f24a4ced3a009bd3e3456333b0d2b1e5cceb323895932347d92014c8a21fc73332f892833a8cb4249cce932a8891 else 0x370097e36ec572312456e33c4d5c1fecc4818c107f24b107e253cd902c30b0b220856c34b07da24accee35f0945323c8811eacd0e22005b8
def valuesNode75_78 (i : ℕ) : ℕ := if i < 2432 then 0x33a0c8920b4c471564ce73ca46cf322087e1ed4ce63884751388070f0dda0db171a07715ae0131f24ce5356c6ed3d2843f1e4cce43bac747 else valuesNode76_78 i
def valuesNode78_80 (i : ℕ) : ℕ := if i < 2528 then 0x33d8dc12654d61260cd6027990802a14dea220c57437d092e33d4d8624c4cf433ccd5f1f749824060a21357492d33c8d2226ccdbc1100573 else 0x203ce252610d622ab901c29ecd711dd0388415444215d8e242788c4a169501b2929019285cd8f1c40363881c62c868c5cd84fc6263fc4575
def valuesNode80_82 (i : ℕ) : ℕ := if i < 2592 then 0x16f43b24078b7237cc7750f6e26b15dccf93a20b4d358c9873710b764204adf396098632447de2ba4cf833dce2726a4c902614dc32c4901d else 0x395c5df33fcc9e267ce8133f8e892834dc72de4cfd324c9ef2f14bda42e457b3590b0e33f0c92262ccfb38a093b3718b783714b0d2ddce22
def valuesNode78_82 (i : ℕ) : ℕ := if i < 2560 then valuesNode78_80 i else valuesNode80_82 i
def valuesNode75_82 (i : ℕ) : ℕ := if i < 2496 then valuesNode75_78 i else valuesNode78_82 i
def valuesNode68_82 (i : ℕ) : ℕ := if i < 2400 then valuesNode68_75 i else valuesNode75_82 i
def valuesNode55_82 (i : ℕ) : ℕ := if i < 2176 then valuesNode55_68 i else valuesNode68_82 i
def valuesNode83_85 (i : ℕ) : ℕ := if i < 2688 then 0x8e5c579460466842109e839109e73d2c447171c3840f96396174633316f22cf169911d1a2902024d4d0335c8a713289083280cca01f80b1b else 0x2aa8e292c54ca424d8be338e888815f11462918dd62c50e8c1f887e122106cc43889e93410ca32dfcc1534190852ec4ea81fb43898e60794
def valuesNode82_85 (i : ℕ) : ℕ := if i < 2656 then 0x39f861c407c934327cbb02adce2311190822decde02dc4b133724b7024ccd652e989323720b421f7cb7a3408d013a2ca53312c6943eb4d00 else valuesNode83_85 i
def valuesNode85_87 (i : ℕ) : ℕ := if i < 2752 then 0x4ce8a4d31b8a4c3298ab03374ca524dcc7930287e322306044b58aaf3c0888b16b9272292ce9e22286f848389ea3dc088915f51aa1fb8f0c else 0x225466c3f288941821038224c5b950087f433487e42c58ca82938cab38a889215f8fd422385d74e789eb30507f3329c9383504f6622346d0
def valuesNode87_89 (i : ℕ) : ℕ := if i < 2816 then 0x34d87f61fb09604088d682f347344400ab232b4ab13694e2b293cf4c1b490211fd4d673598cac24f0d0f31e07e8225c73042708961b4502e else 0x4094d6a3d447984090d10408cd693bb463a41d0ab3375444917591a81fdc93d34311642b2cd0732b89f93414e8d299cdbd112063b5190b17
def valuesNode85_89 (i : ℕ) : ℕ := if i < 2784 then valuesNode85_87 i else valuesNode87_89 i
def valuesNode82_89 (i : ℕ) : ℕ := if i < 2720 then valuesNode82_85 i else valuesNode85_89 i
def valuesNode90_92 (i : ℕ) : ℕ := if i < 2912 then 0x39b4d163454c6f302cd143a40ba73a3c94a344cda42e74cb12524bf73500948342cec62e4cdbe18290272f6d4652b04eb2251cd6c3988946 else 0x3480f5a34dcd1f3478f35316ce912548d1d5198b893c589513470e082c94d6f346cd1a3464cd33004d6e35b4cb62540cb52530ed132c894b
def valuesNode89_92 (i : ℕ) : ℕ := if i < 2880 then 0x32c09423824dfe2504d0a3938b433a389403424cdc2ce4e2d24fcd083668b2f38b093e34490d82974e39182502634451a92b54d6b32bc7fc else valuesNode90_92 i
def valuesNode92_94 (i : ℕ) : ℕ := if i < 2976 then 0x32dc95534b4d4840a4cc9393457f40a0d2a3d6cdff34a4d283194cbf349cd263144d733494d24348cd9b2fb4c4c18c54672550ebc1fe0953 else 0x37d4e9f34c4f5e3d74c4d18ae399182d1e519b502a34c0dcb38ecd2f34b8e63361ccba2570d913728cb9256cdd73de895a32e095635f4f5c
def valuesNode94_96 (i : ℕ) : ℕ := if i < 3040 then 0x258ccbc26210d934e0ef72f3cf623c8095f3d84ef632ec95e37acc4e19b90753d80d4940acdcd3a7462751a095d3730d343d7cec734ccd32 else 0x34f8dd13be4c53183102f330498c3f2cc521a78fb734f4ef83964d3c34ecf533bbcd4a3f789c73740e2e373cd3a34e4f673c0cdce33007fd
def valuesNode92_96 (i : ℕ) : ℕ := if i < 3008 then valuesNode92_94 i else valuesNode94_96 i
def valuesNode89_96 (i : ℕ) : ℕ := if i < 2944 then valuesNode89_92 i else valuesNode92_96 i
def valuesNode82_96 (i : ℕ) : ℕ := if i < 2848 then valuesNode82_89 i else valuesNode89_96 i
def valuesNode97_99 (i : ℕ) : ℕ := if i < 3136 then 0x353d13c2d5cf65174a39a19d90cd3a5ce963514efd3a54c5619bcffd38d0dd33bf0efb3748cc426352693be8f0111286124330e3338c8d44 else 0x3a60cc5263d18d317058144a4bb93bfcbb83bf8c5816010c5377c44b1cd507219c11a02638fb51d990ce315c7024184dbf18d639b1b51087
def valuesNode96_99 (i : ℕ) : ℕ := if i < 3104 then 0x35391ab2bccd4d41a0a8f35310863e64e943d8cc551835093350cd42352d20538c4e9331506d34684cc3258513d38c0e2f33087fe28ace92 else valuesNode97_99 i
def valuesNode99_101 (i : ℕ) : ℕ := if i < 3200 then 0x16bd0d131886ee4c74e3531847364224d504220f2b2ee8c6016a92b93ac45b38e707993f246d54340c5f1a010cf31786da4954c5d19c51f1 else 0x26412491e890d43a0c73e434cbbd2ef0cc6264939535d13432eecd4735c13313e3cf151ce10d238d8e8216c07374d08d4635452cd3784e43
def valuesNode101_103 (i : ℕ) : ℕ := if i < 3264 then 0x2e010a62c711ae2ae11ad2659469295104227c10781d490061e6d1ac26450771d213443a1068f8e745bb40145b41b910041e690761ce5204 else 0x3a9c5c5187540a35d9069204100817107ac4358bbe33289ec3f04d754d14be44354c661d710071e7108a38dcf84266146b201910a265d46a
def valuesNode99_103 (i : ℕ) : ℕ := if i < 3232 then valuesNode99_101 i else valuesNode101_103 i
def valuesNode96_103 (i : ℕ) : ℕ := if i < 3168 then valuesNode96_99 i else valuesNode99_103 i
def valuesNode104_106 (i : ℕ) : ℕ := if i < 3360 then 0x281108e36010ec3c34f2135fd0dd3accd7e4370ebd3c1108d3a8126826a90eb2efcea935e90db393ce3c4230dd83fa081a402c5cf4368f0b else 0x27c509441b4a7c41b080028610e0360903041ac82e3f3108f3da11d229c934836050df3e14ef0266546c283906a1ffc9b44b285d04378eec
def valuesNode103_106 (i : ℕ) : ℕ := if i < 3328 then 0x1f293473a6cd7946bc824422cd7845b89a040285ce1f010ea3a68e4535dd0091ed93463d346990f9c3e68e7c79d4ab46178e7868b502ce99 else valuesNode104_106 i
def valuesNode106_108 (i : ℕ) : ℕ := if i < 3424 then 0x46c0a554394ccc26f90ed360cfe93c5ce85176106f2c610e43d385e051b4ab44b309f34384ccb2b810e32f00e6c2008801294120c27c906e else 0x4b385d941e86725648aba4cc0a574834a564398ef2259107025890f842c0a5e41e469554b899a53289fa4130ab94d24ccd27d4ff33bc49f4
def valuesNode108_110 (i : ℕ) : ℕ := if i < 3488 then 0x25990e83cd0ac241ec6f957d8a584450b1e439cef4288934a333cabd3f54ef32c7500c17690ee36110bb3dc4cce25950573b40abc41c4abb else 0x5af8b815030bee4514703596899b4e50b8a44c50ef3350b264274c671a7d3e53d3c5db43a4cd02a190392f04d8944c1381362134b3decef5
def valuesNode106_110 (i : ℕ) : ℕ := if i < 3456 then valuesNode106_108 i else valuesNode108_110 i
def valuesNode103_110 (i : ℕ) : ℕ := if i < 3392 then valuesNode103_106 i else valuesNode106_110 i
def valuesNode96_110 (i : ℕ) : ℕ := if i < 3296 then valuesNode96_103 i else valuesNode103_110 i
def valuesNode82_110 (i : ℕ) : ℕ := if i < 3072 then valuesNode82_96 i else valuesNode96_110 i
def valuesNode55_110 (i : ℕ) : ℕ := if i < 2624 then valuesNode55_82 i else valuesNode82_110 i
def valuesNode0_110 (i : ℕ) : ℕ := if i < 1760 then valuesNode0_55 i else valuesNode55_110 i
def valuesNode111_113 (i : ℕ) : ℕ := if i < 3584 then 0x184d40126850f53368aea45e4cd92c7d15137711832f1ccd826711152f08ddb42408072ce90f4335cad64404c6919dd4493358969447cf50 else 0x362d135429cbf843e8ce02d3916537750f9337cb9443dcd8a44d104333789a244cd0f63d50b3040346785038bc83de479e0e2a45f18da3fb
def valuesNode110_113 (i : ℕ) : ℕ := if i < 3552 then 0x25a10f33ca8acc43c8dda42c4dd943c4cd529a104d31a05e35034dd44b547675c88a5944c90f02f18fdf3dbc5e217846d6500096749c460e else valuesNode111_113 i
def valuesNode114_116 (i : ℕ) : ℕ := if i < 3680 then 0x364d139483cdf642488092d1127a3a186795044e3e4ce463c5fa89a545e0b540f1d7862c85150269114738e0fc02e09241338c9a34abcd8e else 0x31ac61551c4f054ea4eaa4b84ea155d4e5a46c4b834b3c5e5179061861309ab48609c45444f8e202c80a269913a46d0ba8474cc6a18514ad
def valuesNode113_116 (i : ℕ) : ℕ := if i < 3648 then 0x44e127d364924b2f24ce22df11dd36351374864c02479cce12c8116f363113646d4e46442ce3d5040de246ccbe5503cdec42448082e791b2 else valuesNode114_116 i
def valuesNode110_116 (i : ℕ) : ℕ := if i < 3616 then valuesNode110_113 i else valuesNode113_116 i
def valuesNode117_119 (i : ℕ) : ℕ := if i < 3776 then 0x4410c1640e9143440cd9c3f5914249fce5045051404408f723eb913f43fcbd031c10fe3a9127e3a8d1b93654fcd5764f0e43f4f695010bb2 else 0x48449b04a00f00452d1ba3b210315048e64485cd9645292d736991c826bd1494858e0042589ae45212e031e91063a9509e4414bd13ad1144
def valuesNode116_119 (i : ℕ) : ℕ := if i < 3744 then 0x4b7ce4143f0d9444f9273303127c39010fb3a8921026b51b83a711b738fd09526b11b62f30f552030b854b78bcb2f28c6c1ce94032e1127b else valuesNode117_119 i
def valuesNode119_121 (i : ℕ) : ℕ := if i < 3840 then 0x453d1bc3f812e33c192822f50bd336611625a84e6e46ecd97457563d3df11072f48e0a453914d4b88ebe45312813c6109726d916648b09b5 else 0x4a409c04704ff226fd09826e91c04420d9d41111bf4551153454921a3b4921226e503246f8fdd1cfd40626e102d40b11bd3f4c6db50149b7
def valuesNode121_123 (i : ℕ) : ℕ := if i < 3904 then 0x367d1574724f36486cf094438f0845c1156470904e4434f073fa903445551093e1910c40cd2e43e5c67a504cd9e458d7053c8909927050a8 else 0x3a1c740501c9c23fee77e188671b1f1a6b71dae6531c1e5ef1a8e58b18fe5271bf64c3188172b2f58bd53d9115840d50b2410461f1b7172a
def valuesNode119_123 (i : ℕ) : ℕ := if i < 3872 then valuesNode119_121 i else valuesNode121_123 i
def valuesNode116_123 (i : ℕ) : ℕ := if i < 3808 then valuesNode116_119 i else valuesNode119_123 i
def valuesNode110_123 (i : ℕ) : ℕ := if i < 3712 then valuesNode110_116 i else valuesNode116_123 i
def valuesNode124_126 (i : ℕ) : ℕ := if i < 4000 then 0x471117245c533249a916d426ca2c418916c45ad058481916a4a14ff445a540827212214a11168470cfb8459d72c3e4116145812423ff915f else 0x45f52244cf117c4158b584440da248b922345ed0a02bd11ca40d87a34e591c545dd09f2a410c645d91754b611204a1917445cd27442f1222
def valuesNode123_126 (i : ℕ) : ℕ := if i < 3968 then 0x4b9cf9a4b98f6d4878da145792a53cb110f368115c456d1de45e92e52f74f6c48812832f70f6b42689c3468915a4565116475121d3da921c else valuesNode124_126 i
def valuesNode126_128 (i : ℕ) : ℕ := if i < 4064 then 0x4bd081127ed414489511336a12884c24be742849f64e8118546091f247a121f2f78be64448be0463918045fd12a4a49111369d1844a1d17e else 0x4b4063218a94d23aee78118a5479429678018a139d1889416417e77f19ed41546191954ef935a4a2511736a52564c4cbdf2fa119451e12f6
def valuesNode128_130 (i : ℕ) : ℕ := if i < 4128 then 0x3f092384db4c721e9545d36ad2e94a6cdaa4460dac508923731c47a45cb4be946252e84ac128c462128b4ae918748a524c4a29228489d226 else 0x4a350c318cc74351687a651e90a327194d6463119751c931e4ddcc751d0943531d06dd4f44c731d0541742889c54ea91965304db0462d18a
def valuesNode126_130 (i : ℕ) : ℕ := if i < 4096 then valuesNode126_128 i else valuesNode128_130 i
def valuesNode123_130 (i : ℕ) : ℕ := if i < 4032 then valuesNode123_126 i else valuesNode126_130 i
def valuesNode131_133 (i : ℕ) : ℕ := if i < 4224 then 0x51ed3644d390aa27fd436468c6471b9551840f068153a92ee42a49fe52192ed40ec63e4f490a427f547c46653b44d4136e466141b4bb11d1 else 0x46927831bbd51942acb8b51787ad51c0a06613ca056138b274ea0ac3537cfaf4f6cdad507134f449c6df5024a006134a5f5170749537919a
def valuesNode130_133 (i : ℕ) : ℕ := if i < 4192 then 0x1b7941a4464f1f9e0863d537534d4bad193464930a4c0119146412a64a7121320489fc537118f4cece144ba919e18d14194d310371e9d418 else valuesNode131_133 i
def valuesNode133_135 (i : ℕ) : ℕ := if i < 4288 then 0x209551f485081b54791a51f0551d41007cb538103f54711ef1edd41d466d4d339e122d31d875d546d03e1d4d49a4bbd03d1921850296951a else 0x46714d43b712912fa8bef55013514c512f14bc10ac27314fe4900813272d5224d60a1951f511a36b93c84bfcf56272952142e89c954811dc
def valuesNode135_137 (i : ℕ) : ℕ := if i < 4352 then 0x378d4202bad4e1446cdaf57193632fc4bf037794c82a1d52542b4a23558919d51fd37848d8a086148a0f4ef0a07614482f549121529f547e else 0x5624de555052075308fa142bca0a58a8fa04d4d0ae27355264a68ae153891a64f1cf404d49270282585329cd4c029854c929814d5379139f
def valuesNode133_137 (i : ℕ) : ℕ := if i < 4320 then valuesNode133_135 i else valuesNode135_137 i
def valuesNode130_137 (i : ℕ) : ℕ := if i < 4256 then valuesNode130_133 i else valuesNode133_137 i
def valuesNode123_137 (i : ℕ) : ℕ := if i < 4160 then valuesNode123_130 i else valuesNode130_137 i
def valuesNode110_137 (i : ℕ) : ℕ := if i < 3936 then valuesNode110_123 i else valuesNode123_137 i
def valuesNode138_140 (i : ℕ) : ℕ := if i < 4448 then 0x51bcf7357b0b4f5144a13549d11e3c3d4a449d4b2a538d3544bd4bf33aad46e391d54249ad490494c68c6154b2959b90b62b1542c4b44682 else 0x36c55293e8d0bd28795584798b8c52013554d88a1d54a10b82b3550849d8a1c533cb8659bd0b7286d4f44bf8a1a5338a14550d1c65628fd7
def valuesNode137_140 (i : ℕ) : ℕ := if i < 4416 then 0x6150b285620a1259b4fa242d4b225cb8bf2379d45029a54cd2b1143f3d5c814298d66c42d0a11510111c37993dc42cca625330a10532cabe else valuesNode138_140 i
def valuesNode140_142 (i : ℕ) : ℕ := if i < 4512 then 0x469d5304e092ae2b1d52a42fcb9556f10be28916704928b8d5340b2b528cf582b1948147354522cc55454731544472d56c4ccd4e4471d499 else 0x59c52f7551d293565122f50a8bb35cc0f592054b8f54b11cf5cbcc0d54ad0c02ea53e647394d12b5d453289547337a18b22d153c62e39546
def valuesNode142_144 (i : ℕ) : ℕ := if i < 4576 then 0x36cd6084d64db2560552f4484c1751290c1289d58054e0b3b55fd4752fe557e51d0e015940a2655f557c553d4eb521d4234e5d3bf54b535b else 0x5584e42563558c562d4d737b53bd2fe8c035619731399558556114552bd55314308a9151508162e7d41e560d6093ee55825670a2d53f4bf4
def valuesNode140_144 (i : ℕ) : ℕ := if i < 4544 then valuesNode140_142 i else valuesNode142_144 i
def valuesNode137_144 (i : ℕ) : ℕ := if i < 4480 then valuesNode137_140 i else valuesNode140_144 i
def valuesNode145_147 (i : ℕ) : ℕ := if i < 4672 then 0x62e8f746164e515714c7c1a0d7f53c417913b4d6c937c56653c294f337c15965804e6f5674e4b54e4eac5084def56555cf3b2573239294db else 0x31f46a062f4f1358a4f1254cd1243c655f83f618bc3ad563337e147637c960a480a7841a598bb3ab95573ab5672448cf1154492d21924684
def valuesNode144_147 (i : ℕ) : ℕ := if i < 4640 then 0x37b959355ace0b5368db557b4ea656454d9396d5072fecdb4564148f37dd4d8392542b39215324488c7b52b91d0563d5d04b6558e5800b59 else valuesNode145_147 i
def valuesNode147_149 (i : ℕ) : ℕ := if i < 4736 then 0x5b18f2355211d75830fa4475959a55d8ff55cccdfa56656973e4559854d11d562fcf2d5214bfc3afd66237e5597582d0451c118be3abd5bb else 0x3010dfc52d0bfe3e6d5fe3ddd5a053951e95ad4f76598cbfd3dd5536476559f5768fa54494f6e5679535416560d47618c03cdd65137ed59b
def valuesNode149_151 (i : ℕ) : ℕ := if i < 4800 then 0x507d652476d5a557b8fe154dcfa6418d5a4552524d5998e0459cd126380d63e47695a358d0fff56894773df566438095a15c64f8757fcc05 else 0x5a6104f59d1231583d230509160e48ad5aa54f12b154ed1e256a57383fad53a47855a75b5133d5a8912838155a848a965c47815a65ad91df
def valuesNode147_151 (i : ℕ) : ℕ := if i < 4768 then valuesNode147_149 i else valuesNode149_151 i
def valuesNode144_151 (i : ℕ) : ℕ := if i < 4704 then valuesNode144_147 i else valuesNode147_151 i
def valuesNode137_151 (i : ℕ) : ℕ := if i < 4608 then valuesNode137_144 i else valuesNode144_151 i
def valuesNode152_154 (i : ℕ) : ℕ := if i < 4896 then 0x412068d63212f35bc91ec50956ca4a3d65b38357364a39611411c6e661912f860011f35a38fa947ad5ae580923957dce0c5b492f25840fa8 else 0x9e1874a64a535c5e492575b4d0491a617ba3f9c6979e147445ff52fa56bd426580cf831be98c138397373ea92d31a4068e1b819284be5756
def valuesNode151_154 (i : ℕ) : ℕ := if i < 4864 then 0x48206861da17fc48cd73541186855e712945df92435b44fa748c973447a95ad5c6912b5b1cc073018e065b411e456b1706431d675478d5ab else valuesNode152_154 i
def valuesNode154_156 (i : ℕ) : ℕ := if i < 4960 then 0x58811ed52217f64c7d5b154fd3014e853c064a92bb5b012fb56c153e4a7545f1eb97fe3ec104b1a69882412874b607929654f52955b55209 else 0x3ec51f452096e847c14ec6398fc356d56bf385554c47b94c35a1135756d142756cd54b4d9573944b0e0f56c954a4c5566731f86a164ad356
def valuesNode156_158 (i : ℕ) : ℕ := if i < 5024 then 0x55353794f255b659a0e795b5d0541ba18dc4d7573a414c74d65290521b9d87847d555060512a75b590511d317b03ec90501ea192c4a5d74c else 0x4e0d5534d7d50957056d84dbd5c056fd42d5add5be520d5bd56e965357bd5b952d4edd52955b8554930b510555147d93dd553935e4ead5b7
def valuesNode154_158 (i : ℕ) : ℕ := if i < 4992 then valuesNode154_156 i else valuesNode156_158 i
def valuesNode151_158 (i : ℕ) : ℕ := if i < 4928 then valuesNode151_154 i else valuesNode154_158 i
def valuesNode159_161 (i : ℕ) : ℕ := if i < 5120 then 0x47f55e1601963f5554fdb576d55447dd6995c90fda57615e05dfd5774eec6e96004fd9575d5d6544d63557555d453fd4f5574d5d257e54af else 0x5d0d6df579579d4ed55e461693295c8ce1060215e3601d67b5b6d6175cf12c5577d6da5b055de5559261558d61257755dc59755595789802
def valuesNode158_161 (i : ℕ) : ℕ := if i < 5088 then 0x573948b512d6c831fc6a25ffcfd257355cc4f9d5d1572d5ca526d49157255c855b55c7522943757114895c6d484570d4b63d053d3570973b else valuesNode159_161 i
def valuesNode161_163 (i : ℕ) : ℕ := if i < 5184 then 0x29ad92d3f3980a58593ed1d517ed539938a58553ec1bc186f579d7895c95614523881c29a98c449b18094e256134e21456299180b57997a7 else 0x3ecd33469512b71aac7b164011f8603176a4c467871ec186b5cf50c429b5a1241687af66b92d42074a6c61a96184fb875e634d67658ad457
def valuesNode163_165 (i : ℕ) : ℕ := if i < 5248 then 0x39499044b68a746039669384580d4e2d4e750a19033efc7b85e1ce4c6778b9665e8b326458ace61b1398640923f1f09803482a7e31f31901 else 0x2b4186e58656b429f9a554b70acf60112db28a58c2384986d5b754f2207882666595e864dd6a34e3545928a18655b7138c5160ac8641512d
def valuesNode161_165 (i : ℕ) : ℕ := if i < 5216 then valuesNode161_163 i else valuesNode163_165 i
def valuesNode158_165 (i : ℕ) : ℕ := if i < 5152 then valuesNode158_161 i else valuesNode161_165 i
def valuesNode151_165 (i : ℕ) : ℕ := if i < 5056 then valuesNode151_158 i else valuesNode158_165 i
def valuesNode137_165 (i : ℕ) : ℕ := if i < 4832 then valuesNode137_151 i else valuesNode151_165 i
def valuesNode110_165 (i : ℕ) : ℕ := if i < 4384 then valuesNode110_137 i else valuesNode137_165 i
def valuesNode166_168 (i : ℕ) : ℕ := if i < 5344 then 0x615cf7e5fd0b5066656e35a156e24e396063020f1a6158eb65e40aec5face556a98a886908ad169590c928bd78847e999859e96215184a2e else 0x60a55f061c974d5d015fa28c599c57a97c55d853905188b90666d5e9643d6e957d4ae264190ca2b6199a4e3d6fd57d0a3064b92346118fe2
def valuesNode165_168 (i : ℕ) : ℕ := if i < 5312 then 0x62ad4e85cfd679586d6e15b8166a39518715180a2a611d67859dd605394d8705810f9820c180f5cf942960151f9665d6de5c1d61a5b650c8 else valuesNode166_168 i
def valuesNode168_170 (i : ℕ) : ℕ := if i < 5408 then 0x4e493b229b97ce3ed10cb2cb17ec48f18582e81a5748ed99d50b988d5234b9861e539159f148c2e5d815518cb3c5ec555b48e99735569235 else 0x5bf12dd2cd199e59f94b93add8c94e654b83ac195559f54ee53b54e952dce1363c5741557123d616ce5c6c28b335e68a766960ffc29d5873
def valuesNode170_172 (i : ℕ) : ℕ := if i < 5472 then 0x2e659b95d1d4942cd5ac75d1968f59fd745524ca77698d61c67fd4f66375744524999f4f29a594d9992f4c098aa4a798c53ee91fb64c9742 else 0x65956073038ec06180fbb4180820207ca7865914962d1983352f0eb965054bb3859a814fbc6ac6e3d61d68754ba3ae1b2b57c57cf5dad495
def valuesNode168_172 (i : ℕ) : ℕ := if i < 5440 then valuesNode168_170 i else valuesNode170_172 i
def valuesNode165_172 (i : ℕ) : ℕ := if i < 5376 then valuesNode165_168 i else valuesNode168_172 i
def valuesNode173_175 (i : ℕ) : ℕ := if i < 5568 then 0x4e8949c2a0995f5260a815e4d39c587d7f23ce193355751fc5eed3f01bedc5757f18b55b2d61e5df4f246b0d5fb2a0196a52f8ed465a566b else 0x6f48a8b6b116822a29a5a4c48a8965b155e47f9a3b5d8131b1bc86ad1d39d7e58918e74fc8705747d5fd620d3f11bc5cbb588d81f588996b
def valuesNode172_175 (i : ℕ) : ℕ := if i < 5536 then 0x399990744b8e7065a14bd30618fb4e6d5f36b097574f083776fcd5f2625d6f353bd42f659d4972ea99d74e696591ba9b6e29fd9665c60bb4 else valuesNode173_175 i
def valuesNode175_177 (i : ℕ) : ℕ := if i < 5632 then 0x5ba997d5a198c63fb1ac55314e1866bd68d303ce1765b97693e2196d4e8d4c43de191958958622a4990e499a8471d55d7f50c194b5af4769 else 0x3979ac65bc4f80696d12f3dfd972531ceca684d4c639759c35a0ce1960598b02d6997158997b26a7d74e618533e65c16e62bd985c3959d80
def valuesNode177_179 (i : ℕ) : ℕ := if i < 5696 then 0x3e7179b39a58284a6190847fd87a5f112446b294f739a1aef4e9943169794f1399da8b5d54f816b253a54e914f03981a275b9ce5f6b213b3 else 0x6ac4f1d6934f1c67a4e726614f145ee4c1039c59c863396b8631d2996484f1b76056545fdd3a75d2ce6a669990a4191942642500063798c3
def valuesNode175_179 (i : ℕ) : ℕ := if i < 5664 then valuesNode175_177 i else valuesNode177_179 i
def valuesNode172_179 (i : ℕ) : ℕ := if i < 5600 then valuesNode172_175 i else valuesNode175_179 i
def valuesNode165_179 (i : ℕ) : ℕ := if i < 5504 then valuesNode165_172 i else valuesNode172_179 i
def valuesNode180_182 (i : ℕ) : ℕ := if i < 5792 then 0x676d8f04c319da67659104aa19d8619cff664d14f867598d14eb19d5643532061992a1675185d3e4990c3ef0fc467497cd39e99d16478f2e else 0x4da193653e59e064d53d46259367697520b605d9544d858cc48059df68e937067759755b30ede69713606444fbd4ac99dc64c124e60c9200
def valuesNode179_182 (i : ℕ) : ℕ := if i < 5760 then 0x62312a067419cf65d16c267398d059798136049811697d55f4a7d9cd632d2bc618ce7367318105e018cf589d9cb678571c67299c96329258 else valuesNode180_182 i
def valuesNode182_184 (i : ℕ) : ℕ := if i < 5856 then 0x679dacb58b19764eb5564679993954019c24c0d9e5679193850e19f43f8d9903f7195e48f981969d92fd678d818678991f3d098fa4bf1931 else 0x5a1db2655952476eb53e86449305612193a5a059b8416c7566e113046c8124676097266d255603f91ae55a0186849159e86af13846a79369
def valuesNode184_186 (i : ℕ) : ℕ := if i < 5920 then 0x5e29a6158a1d855451a455a25b284fcc757704568867b99ed67b1a3c62b1b274f146f376113cb760d4b067ad93b51319ea61a531669813ae else 0x6af53de69893f41d7dc7558b9d865a4199158b5be84de9b2a5598fe567d58d85fb99f367c9aa05fe19f16ca564065dd3af55e19f067bd794
def valuesNode182_186 (i : ℕ) : ℕ := if i < 5888 then valuesNode182_184 i else valuesNode184_186 i
def valuesNode179_186 (i : ℕ) : ℕ := if i < 5824 then valuesNode179_182 i else valuesNode182_186 i
def valuesNode187_189 (i : ℕ) : ℕ := if i < 6016 then 0x3f1526d1bf838b0b0dd104949a263ef905d1ec9cb049459fe634956e67f5a665d61a654edd3c16fe1aa958c59fc6c0d3b65b946f46da19fb else 0x699d49d2b65de75d3db855c218b43f1d2b82b49d875badb6758d9915496982068710651bf1c0641787c36e88fc6496587464512545ef1b3e
def valuesNode186_189 (i : ℕ) : ℕ := if i < 5984 then 0x6365b0465ed3b15bd19fa6cb550a67e59f86cb14a6644d250699163067ddb215109ada41707b9713124f6c0924865e53b05a9197858bd9f6 else valuesNode187_189 i
def valuesNode189_191 (i : ℕ) : ℕ := if i < 6080 then 0x6fe597e5d25a006335262645ca8c71a9376209cada6fb963761d5a7758c97b36fa569a6a010661c19b664dd68ab1ee9d11496d97c5d21884 else 0x66c177c2b8dbef5278a8d792d74a6b6d3f51f35cd95b91a0261f194c6369a0161dd8e861d98df74492c66a2932e1c447bb70d0adb6fe987b
def valuesNode191_193 (i : ℕ) : ℕ := if i < 6144 then 0x2a39ccf55a133571ad4a12cf5c0758e19436e8d76c65fd5674ca9b3f52808317abd7516d4d6ed6cbd3b8527cb3674f56ec6cb9750680d87d else 0x4f35a145fa0b5175354a92a4de054f688282cf9d4c52a0ba174cd4a72bb5da14ee53cc66093c460d1a0466056fe5f4198058e58b66c354a2
def valuesNode189_193 (i : ℕ) : ℕ := if i < 6112 then valuesNode189_191 i else valuesNode191_193 i
def valuesNode186_193 (i : ℕ) : ℕ := if i < 6048 then valuesNode186_189 i else valuesNode189_193 i
def valuesNode179_193 (i : ℕ) : ℕ := if i < 5952 then valuesNode179_186 i else valuesNode186_193 i
def valuesNode165_193 (i : ℕ) : ℕ := if i < 5728 then valuesNode165_179 i else valuesNode179_193 i
def valuesNode194_196 (i : ℕ) : ℕ := if i < 6240 then 0x3ae9cce3f3dbff6821a696351641681da0e6ff996062c4aef753d63c682dbfd63f17e92cfdc352bb9d4e4ee94b12b99bb752b0ae56dc5434 else 0x6491a156845b0e5f19a1070017a8683dc1b5d89a0d6831a0a6aa9a2866116436711a096385a4669ada6a646cbab75414b22d1dbd55909920
def valuesNode193_196 (i : ℕ) : ℕ := if i < 6208 then 0x6fc14337aad4ab2b91f1350c9c4d58ed9182b71bfc6819a055e7991a6bb931c20a4a957aa94aa2a51e6958e98e069a18db669dbfb6261983 else valuesNode194_196 i
def valuesNode196_198 (i : ℕ) : ℕ := if i < 6304 then 0x7251a6e5dc59895911b7269b57ae2bddc305dc1a196cc19884f0d7126681a18661d6ae6bc1a2c7005a8c64f5a17661964a60a993c6859a6c else 0x2d6dc3a688993e6ad17745ebce746f597735dc98382e69d5c6885b316559a716881a1f6879a5063c9a1b69c188e69bd91c49ddcf86869a2d
def valuesNode198_200 (i : ℕ) : ℕ := if i < 6368 then 0x68a9a296a099ba662943a78917f339d5c5d6895a246c61adc6c54ec170dcbb570d8ba37ab14b32e89d514f394397171a2368b9dc069e1839 else 0x7a21acd6274e7c6df1b3360c4c113b0dca23b2dc413b09bdd39edb7939ddc5f6270e7675494fa3065c3950edc5e6685b325dd5a2b6b31b40
def valuesNode196_200 (i : ℕ) : ℕ := if i < 6336 then valuesNode196_198 i else valuesNode198_200 i
def valuesNode193_200 (i : ℕ) : ℕ := if i < 6272 then valuesNode193_196 i else valuesNode196_200 i
def valuesNode201_203 (i : ℕ) : ℕ := if i < 6464 then 0x5915cc16b458953068ecd6f90fc84975cc06b41acf6290ecc72a177a6074c123e25db05de58a33c79b9a5de18a23b11d98663165f74d19a2 else 0x76d58d75c75ead53ecf8a7ddd6c372c564676d1b356b4d8a53c99eec6359569497dc61693925e76cda443fb5db25fe4f2576c58d55ae5bf1
def valuesNode200_203 (i : ℕ) : ℕ := if i < 6432 then 0x5ddd8a13e09c446515a2f7181b366b39ad26511776648925c6f8194064fdb346280e7d734189f3ce5c6c647533f702189e3b55ba4662d655 else valuesNode201_203 i
def valuesNode203_205 (i : ℕ) : ℕ := if i < 6528 then 0x6ce1b225e0daa84a89cc26cdd8813c9ddb75e097816298ece73199a36af99234981c6268c1db6664978b7ab956a3fb9fdb5c9dc7f53f0f8b else 0x76f9ab2498ddbd6c30ff776f17fa3e75ca33b5dcc361f9d134a91bf255bd2a3738d6cd306ced676e98f93e4ddb96b517ef76e18a83cbdd2a
def valuesNode205_207 (i : ℕ) : ℕ := if i < 6592 then 0x6ce5ae66b557b40de1f506069ce94c1ddc164990017ac15714aa9dbf6494f4373117846394ed83b7dce84c19d5355c12a974552b37451264 else 0x4da9c645e35880771181c718d87f6f993086f94fd07f859a4606dd474f647610e303dc7f8178c5e15b1c3f99dc36ae132177099274af5d8e
def valuesNode203_207 (i : ℕ) : ℕ := if i < 6560 then valuesNode203_205 i else valuesNode205_207 i
def valuesNode200_207 (i : ℕ) : ℕ := if i < 6496 then valuesNode200_203 i else valuesNode203_207 i
def valuesNode193_207 (i : ℕ) : ℕ := if i < 6400 then valuesNode193_200 i else valuesNode200_207 i
def valuesNode208_210 (i : ℕ) : ℕ := if i < 6688 then 0x5a2ddf06125c1c651d26f7049b164c39def6219bae6c7926e71959464db1b86608db704daddee66a5b4a6695822783d5734995dab5a29d55 else 0x5bd5cda664d502739198f5a4ddf262ddc7666396927201795621dc524f415744ab203f5a45df16a85d02663568c7279a3d771978f62b5d1a
def valuesNode207_210 (i : ℕ) : ℕ := if i < 6656 then 0x5405bf5591ddc5693d3d56f9d37177b58856ee1aba3fbdd5455c930d73159a87f8db546c74fd14aaddec6085bf44f3d7211d61fe25e39ab9 else valuesNode208_210 i
def valuesNode210_212 (i : ℕ) : ℕ := if i < 6752 then 0x66a9503768994949e1d3e69c9df466c5dca6535df363a5b905ef5e7355e537377259955d65bea691ddc8652131774593726de930f771d994 else 0x7ac56487731a316da5e7465452b578199504ad1f1e6389eba69d5e566aade1069d1df56c15d6669cdcea4e15dcb653d37b76b194e49e5d48
def valuesNode212_214 (i : ℕ) : ℕ := if i < 6816 then 0x77359524b1de6a5f507c47f997965eb47627e098e37b61abb4afdeb250f07607f95a7a714d44374713d67f91a79746d3df6f792be73ad2b6 else 0x715151575613d8542dd565931ba57b5d64b6fdd649773dab35135d1d4f5dcec3fc132b77397986d05eb46b75bf64fa5f195e5da7b7c61b0f
def valuesNode210_214 (i : ℕ) : ℕ := if i < 6784 then valuesNode210_212 i else valuesNode212_214 i
def valuesNode207_214 (i : ℕ) : ℕ := if i < 6720 then valuesNode207_210 i else valuesNode210_214 i
def valuesNode215_217 (i : ℕ) : ℕ := if i < 6912 then 0x7029bdf5bbdeb75fc0b52859d6577b3565820c9fe763adc677015eb65e658ea7199dd16391c3b785dc046f5dc037859eb56afd3361f387c5 else 0x66b169c7869e19731d79f71a5e1871a1d215a59bd44ce0af27fa57a42bc5f9550f9fe866ad6957481752747966170e0af085a16f07cc5660
def valuesNode214_217 (i : ℕ) : ℕ := if i < 6880 then 0x1ef21665bb9b7b5959c555939dd06c5d69b75653e05c25c027acd43d1daa1075a520a35a95c2f5935e157851dfd7665d357345c6d6dcdc09 else valuesNode215_217 i
def valuesNode217_219 (i : ℕ) : ℕ := if i < 6976 then 0x77497a06945e1e7c456ff7875e1c6e1dc31715969f7c4169e71bdc935d51f0f4f856f77c396f6702dd225d4dd5a5a75e1b7ae5b2371b9eb8 else 0x60add5d5a99c9f756d6a06fade237889ebb68cdcc868c9e217a49ab57c699ad5d6de2e5e8583a2d020ae5efa04a5f1dc585d69e20748d763
def valuesNode219_221 (i : ℕ) : ℕ := if i < 7040 then 0x77559b35abddd45e8983578a1cc963cdf1b68d1e277b397d17899ebd6c65ebc60ecaf885d9a7c844988f72f19b27fe576d75796a77895dd3 else 0x6e30af981753e251121d469f6018655de297759899
def valuesNode217_221 (i : ℕ) : ℕ := if i < 7008 then valuesNode217_219 i else valuesNode219_221 i
def valuesNode214_221 (i : ℕ) : ℕ := if i < 6944 then valuesNode214_217 i else valuesNode217_221 i
def valuesNode207_221 (i : ℕ) : ℕ := if i < 6848 then valuesNode207_214 i else valuesNode214_221 i
def valuesNode193_221 (i : ℕ) : ℕ := if i < 6624 then valuesNode193_207 i else valuesNode207_221 i
def valuesNode165_221 (i : ℕ) : ℕ := if i < 6176 then valuesNode165_193 i else valuesNode193_221 i
def valuesNode110_221 (i : ℕ) : ℕ := if i < 5280 then valuesNode110_165 i else valuesNode165_221 i
def valuesNode0_221 (i : ℕ) : ℕ := if i < 3520 then valuesNode0_110 i else valuesNode110_221 i
def values (i : ℕ) : ℕ := (valuesNode0_221 i >>> (14*(i%32))) % 16384
def timesNode0_2 (i : ℕ) : ℕ := if i < 32 then 0x3803a02a409101e8072012804100dc005001003c00c802e00a8026008803e0030003002c00a0730128036013d032401a003c0020004000 else 0x1d0061009417c026c12901b413a04b00b701340a2008413b03e00e304540c6011c0ba006404000740bb034808001dc05f017801b0140039
def timesNode3_5 (i : ℕ) : ℕ := if i < 128 then 0x1a8067012c0450058013001c00900bc02b009c023007c0170040006005000d0a281fd06a011003c80ee02f40ae025c07002ac1f707a4105 else 0x4d814f054c13e04b40b8016809c009004e04cc10f04240f102d40bc0070043008004803d40ed0230062026401e014403d0044078022007b
def timesNode2_5 (i : ℕ) : ℕ := if i < 96 then 0x4d40f700d00aa00c4289082c1fa03781d5049c09301f40a600b41fb0a0408e06941590280117035c06c00a41a608801d606000e904f0112 else timesNode3_5 i
def timesNode0_5 (i : ℕ) : ℕ := if i < 64 then timesNode0_2 i else timesNode2_5 i
def timesNode5_7 (i : ℕ) : ℕ := if i < 192 then 0x27403508f81fc070820104a809602080e500c007e07d41c4069c179028c11a03f406f00b008f08dc1c70688140052815c021406400a0113 else 0xec056010803802bc0a4027807101ac063016c03f00540080c942bf0ad423a06cc18504001b4065417e09641f807b01b804e010602280ad
def timesNode8_10 (i : ℕ) : ℕ := if i < 288 then 0x914234051c1be050c0df02400a70ae829b07b822e042c11d05540da01e41ca07c41e306bc160053416203a806901a007506d8194062417d else 0x550141046c08301fc052013c03600cc018134c45b0b2c262081c2ab12602dd076c1830c742bc08e41cd066017102c415605d40ac0b441ff
def timesNode7_10 (i : ℕ) : ℕ := if i < 256 then 0x4bc0ca01800a5012406e05cc12504600e703900e1030405401940c7040c0dc036408703340b3014c05500480c402a009402840660160057 else timesNode8_10 i
def timesNode5_10 (i : ℕ) : ℕ := if i < 224 then timesNode5_7 i else timesNode7_10 i
def timesNode0_10 (i : ℕ) : ℕ := if i < 160 then timesNode0_5 i else timesNode5_10 i
def timesNode10_12 (i : ℕ) : ℕ := if i < 352 then 0x1300d605bc168047c10203f00f9033005902600d005a414504880c3034c0bf03440c0021005d08bc199055c148051010c03380b001d805c else 0x5a819603bc2ae0b682ce08b01de048418207440db01f015a095421a07681d70640166050807302240ec08401d3067816c03fc0f402040cb
def timesNode13_15 (i : ℕ) : ℕ := if i < 448 then 0x97415e0420271063818705940fb09d826309241df064418405b417004700f009181e40628186058413004640b202d80950aa825a068c14b else 0xa08279092c252049018b07700e0068026009c0243089c1e106e816e056c0c503cc181079c1c0063416404c8116033c101039810e07a8273
def timesNode12_15 (i : ℕ) : ℕ := if i < 416 then 0x4500f602f809201100b913c04a10c2026c085858813504580a2c459125c2dc0920231083425b03501ce07cc26a0b8427509f026505441e5 else timesNode13_15 i
def timesNode10_15 (i : ℕ) : ℕ := if i < 384 then timesNode10_12 i else timesNode12_15 i
def timesNode15_17 (i : ℕ) : ℕ := if i < 512 then 0x1180fe160c4da11242a019ec59b13f448b0b0828710e82e309fc240084827203e8340095c28e0b982d50ae0290066c24107602d20444285 else 0x670192053013109f4232086c1d20668149051812304340d5107c2df06fc1b506c016304800b405401260bd42f006e413704d012e042809f
def timesNode18_20 (i : ℕ) : ℕ := if i < 608 then 0x135c71e1a3c60214bc4a80bec2b312b02e80c882b0088828305ac3f90a902f30c6c2ea0b042970870277079842304ac21411042c5093821e else 0x126c2af09ac26608c01a108b420805741d410402b60a7020006dc17f05600c204100eb0c3c23f08d820205ec15f04fc0e8021813918784ea
def timesNode17_20 (i : ℕ) : ℕ := if i < 576 then 0x6a818c08441bc06a41b20890221083c2030810188073c0c8041c2090bac20c06b02060a6022508601ad06741930a1827a09302280854217 else timesNode18_20 i
def timesNode15_20 (i : ℕ) : ℕ := if i < 544 then timesNode15_17 i else timesNode17_20 i
def timesNode10_20 (i : ℕ) : ℕ := if i < 480 then timesNode10_15 i else timesNode15_20 i
def timesNode0_20 (i : ℕ) : ℕ := if i < 320 then timesNode0_10 i else timesNode10_20 i
def timesNode20_22 (i : ℕ) : ℕ := if i < 672 then 0x7c026e0a882b208a82fa0a5826f09a0267095023c14ec48e11182510bd85af0a9429908cc205128830b0a3c2640864261094c24207801d9 else 0x15bc4af0c8465f11b02ed10f02f7089828c0ab04180bf82a8125044f0b1c29d088c491083846107182f90a7c295094029306b818f0a4823b
def timesNode23_25 (i : ℕ) : ℕ := if i < 768 then 0x10fc2fc19ac49c0bfc2c80adc29e19784420b1829a0b0c27e093422908741b110ec2d60a4426d092824707ac1c106ec1a4135831210d8294 else 0x12fc435110c43d09e02d312644880c1c49f11204450b5c2b409ec4380970430072432f112c2d91d5472b19b058d151843e0b342c914c84ed
def timesNode22_25 (i : ℕ) : ℕ := if i < 736 then 0x93c1e8151442d07b42cc10cc3320b2822b074024407d00dd05e02c00c143020b1025f06ac1dd054811e022c23819844f45df07e71a7073a else timesNode23_25 i
def timesNode20_25 (i : ℕ) : ℕ := if i < 704 then timesNode20_22 i else timesNode22_25 i
def timesNode25_27 (i : ℕ) : ℕ := if i < 832 then 0x7d82db123442f0b5023d082845a13380e2070c50a0b942d00af81fe06f41e2059c14e02341f91af88412068815205050d14304ba0cc450b else 0x12544500cb844719f4654194c2f818a45d20b885170bb02b1129449310b82ad0ba427411702bb0c605ea13cc45e1130492167021315702de
def timesNode28_30 (i : ℕ) : ℕ := if i < 928 then 0x11002690b804f813881720c384e80c683190bf428d087c2b9065c1cb026831f00019ce5df4e042a0c9f718f053a0cf0a7513b044d127448f else 0x1bd067c198853018744db112831c0a84288143c49e10e4a1f123028013c446b0cfc4d514c450e12684eb184c25815904ab0a9c65d12f0432
def timesNode27_30 (i : ℕ) : ℕ := if i < 896 then 0xa102e713a44b70c444dc12f59bc564c97022b067e124045d0bbc451136444e1fb84a0111043710d04310c282d81b806bf27a45b01bb44a3 else timesNode28_30 i
def timesNode25_30 (i : ℕ) : ℕ := if i < 864 then timesNode25_27 i else timesNode27_30 i
def timesNode20_30 (i : ℕ) : ℕ := if i < 800 then timesNode20_25 i else timesNode25_30 i
def timesNode30_32 (i : ℕ) : ℕ := if i < 992 then 0xc9c4f213bd9cd28686c019fc55d12f84a40bc849619904bb20247fe198053313d447f0c904ee1bcc8ad39386bd1bc85821b7c4550d0c4d8 else 0x10141740d084030c803fe0c002a30bc4309067c1ef05dc3fc0f803d90eb03940e203840df834d0d2834833a8ce929d06f61bd466314d0506
def timesNode33_35 (i : ℕ) : ℕ := if i < 1088 then 0x259495f25409071a2c54e0c108dc229065520f47df19dc7a818944840d5877e1da07651d2c6d11d005b91c144770d4c7251bdc6e919b461f else 0xca03450c0c2a60bd033e09581f20cec33a0cdc3360cb432c0ca43160c541c8071417a3144c262c4cb0429dca581bec5120ca89f513d89c2
def timesNode32_35 (i : ℕ) : ℕ := if i < 1056 then 0x18dc6a314ac53e0cac63a14d44dd17b05e416105e315a447b0d385e215785c213005a7164425e15ac51d0c044fb139845213784531074413 else timesNode33_35 i
def timesNode30_35 (i : ℕ) : ℕ := if i < 1024 then timesNode30_32 i else timesNode32_35 i
def timesNode35_37 (i : ℕ) : ℕ := if i < 1152 then 0xd483230df437a0de43760dd43720db436c0d8c3410da43680d943640d802e40d703590c5c2cf0d603550d503510d4034c0d241760c98235 else 0xf983e30c343de0f743cc0f1c3c20ee43b40ccc3300c4c3060ec03ab0ea03a50e7439c0c4030c0bb82a90e643980e543900e3438c0e1c381
def timesNode38_40 (i : ℕ) : ℕ := if i < 1248 then 0x162c58015e057315685030dcc558154054c150c54014a4526146c5140cd44d1121845f11f446d109047911984640c782bd0e903a00e44383 else 0x1cbc7241c387031ba06b11aa04c20d9c58e1a886981a1c66918d462f18645200d9853c182c5e8177c5da17385c716984fe0d884ad1684590
def timesNode37_40 (i : ℕ) : ℕ := if i < 1216 then 0xdb83610d7435b0d3c34612d44b2120847511c846910ac4281070401105840d102840910184020ff43440ce433d0fdc3f60fbc3ee0fa83e7 else timesNode38_40 i
def timesNode35_40 (i : ℕ) : ℕ := if i < 1184 then timesNode35_37 i else timesNode37_40 i
def timesNode30_40 (i : ℕ) : ℕ := if i < 1120 then timesNode30_35 i else timesNode35_40 i
def timesNode20_40 (i : ℕ) : ℕ := if i < 960 then timesNode20_30 i else timesNode30_40 i
def timesNode0_40 (i : ℕ) : ℕ := if i < 640 then timesNode0_20 i else timesNode20_40 i
def timesNode40_42 (i : ℕ) : ℕ := if i < 1312 then 0xd7834b24308de235c8b92110832203877a1db87381f787c31e9478b1e007701c9c5070d684f914407621d747481d1473418a859f0c504a6 else 0x1acc5750dd092c1ff06e1151c6cf189c751192c57e0f0056d186c5f817c05d5165456715884c40ea452d0ed43af0e843890e003710dbc35f
def timesNode43_45 (i : ℕ) : ℕ := if i < 1408 then 0x2e64ace2a90a9828bc7f629fc58928609f427849d527049bd1d3c5370dac9bb1b049ad25b090423a88a81b8c5b30cd0812265483a1fb07e3 else 0x23048aa222c8341ea87761dc862c0f2873617245c116ec5b716b45ab15f04c60f145990fa43cb0f043bc0ee03b60ecc39e0e38386316cc54
def timesNode42_45 (i : ℕ) : ℕ := if i < 1376 then 0x1f1c7741b344e00dec76c25f09431ca47161c486fd1b945a90de06dd22b86ee1e106bb1ae46b518e45550dc068d199459d1cfc93d1adc5fe else timesNode43_45 i
def timesNode40_45 (i : ℕ) : ℕ := if i < 1344 then timesNode40_42 i else timesNode42_45 i
def timesNode45_47 (i : ℕ) : ℕ := if i < 1472 then 0xe4c7782880a7032a47182b649a11eb85d70e14ca731bc816201cc883200aae18fc57a0ddcc721a005b11d4ca6e27c094f18446050fb4600 else 0x28fc82210803fa36b4d8c35fcd562b2cb121da85520dfcc3c29c8d23340ccf527948e61d905c40ce084229d896e337ccd820148031b6c523
def timesNode48_50 (i : ℕ) : ℕ := if i < 1568 then 0x3d0c71a3378a5f1f845dc0e2ce71339481f39fce623800c25236c6920fb0dc13050bfc2ee0b4a2ca0adc23a06081010ab323288461f247ac else 0x3d4106d416ce532c0cb1722805600e6ce02311104640f8fff2e189b61d9c5fa0d1c9e72ee8ffe3fe8ff62f249e31c405490e5cff43d68f4c
def timesNode47_50 (i : ℕ) : ℕ := if i < 1536 then 0x1e0873d1c506410f90679196c651188c5f41740597164c4c80f845860f543cf0f183bd0eec3ba0e7c38f0e2838239cce72374cdc73718d51 else timesNode48_50 i
def timesNode45_50 (i : ℕ) : ℕ := if i < 1504 then timesNode45_47 i else timesNode47_50 i
def timesNode40_50 (i : ℕ) : ℕ := if i < 1440 then timesNode40_45 i else timesNode45_50 i
def timesNode50_52 (i : ℕ) : ℕ := if i < 1632 then 0xfa07e51b246c519cc67118845b517d84ca0f945e60fc03d60f483d00f103bf0ef83a70e5839249090a441e471f1a4060312a44621064411 else 0x24406d3102c71c3fc0f29395ce093798c3a23b06ab0fd0d7d3188c4e30c8bd02ed8adf24246161054a7d24188bb20e083620748011fa8644
def timesNode53_55 (i : ℕ) : ℕ := if i < 1728 then 0x19d466f17c85bf17b84cc0fec5e110303f30fc43d40f4c3c90f203c30eb83aa574556b51707e81cec72c1a7457012c04893d493db4d8d25f else 0x422506040b4f423c0cc6524086ae1020dc531acc42302caf02b88ac125e463113e8a8f2570957255491923648bf204064d0ffc83f1d34689
def timesNode52_55 (i : ℕ) : ℕ := if i < 1696 then 0x36c0bf622985a30e9934a33ad3384cd524c35b4a431f146570d5d32632ad3254c7d149338ca6c1e9c5bd0e8d2ff4be524148e914141d4c68 else timesNode53_55 i
def timesNode50_55 (i : ℕ) : ℕ := if i < 1664 then timesNode50_52 i else timesNode52_55 i
def timesNode55_57 (i : ℕ) : ℕ := if i < 1792 then 0xec977e3d3978c56c132c366caa91fe86950da97635c355d257194344278c7d259c75710515864fbd3984e4131141e0ca6251c72111bd324 else 0x19244e5106869a0f683d80f443ce0f343b10eb43a20e6837c5f189ea25c481b1fbc5eb174c518133c4b83d517aa572d26436ecc4722c05cb
def timesNode58_60 (i : ℕ) : ℕ := if i < 1888 then 0x5cf144542acccc247c70b0f6d9e45c5d6f3579943a42a0cb425cc75a11cd5d04e4d3884d1d33f420ccae258474a12cd33340f503040a8f5f else 0x11b8421104840e0fc83eb0f883df0f703d7286c9f820287ff18f461415944e312004563d59ad057852fe373cc4a230c60d0edda97673da8f
def timesNode57_60 (i : ℕ) : ℕ := if i < 1856 then 0x3c28c9b24887081098e843288c8c321cc793140af926246471490ae523888e022f48a3226c84820f0684101c8181bc06eb1b646c7193c5fc else timesNode58_60 i
def timesNode55_60 (i : ℕ) : ℕ := if i < 1824 then timesNode55_57 i else timesNode57_60 i
def timesNode50_60 (i : ℕ) : ℕ := if i < 1760 then timesNode50_55 i else timesNode55_60 i
def timesNode40_60 (i : ℕ) : ℕ := if i < 1600 then timesNode40_50 i else timesNode50_60 i
def timesNode60_62 (i : ℕ) : ℕ := if i < 1952 then 0x119ce05339ccca32c8ca431b4b1d26486a5149ca81259095e250092624008e4215469f10a48d51be46d71b2c6c3196460f1a085001094667 else 0x24c079a0fd5ae05f157a65d2d47342c8cee25d875f1559776516d454513534e4264cd7269077d1505384410903b40710113ec4c9e2548742
def timesNode63_65 (i : ℕ) : ℕ := if i < 2048 then 0x3498c032f84b2126e06ff14a0b822c40aff2bb8ad72b1c94d22106aa11a0aa22a10afe1d5870a1a18ae71ccc50210a8ad52ad4a922a44a62 else 0x55e1490512942d42f4d05267478616611eb46d912f434504e3f7ccda280078d1508e8a39a8e69396ce2337b4cc4263074711d0d463514d3b
def timesNode62_65 (i : ℕ) : ℕ := if i < 2016 then 0x2928a0b27307f2105c9ab263492e22d08b3225088521d886520b082a0001ae25f5946242dcd0025a873111c0f586b85a9b5e2546642e8cf4 else timesNode63_65 i
def timesNode60_65 (i : ℕ) : ℕ := if i < 1984 then timesNode60_62 i else timesNode62_65 i
def timesNode65_67 (i : ℕ) : ℕ := if i < 2112 then 0x107841b14104e712e44b112a848a120c481118c4570001af65fbd4ac4394d3525f878711f000060b98175ed948f4300cfb24cc7b10fe1579 else 0x1d3070014b07491cc06d81b486c81ab06451908640121461717d45c81658557154c5251470505146450811e847611c446a119442c109c422
def timesNode68_70 (i : ℕ) : ℕ := if i < 2208 then 0x155054b14e4522147c51a14585092b98ae32b80add2b68acf260478a129cacc2b08ab42abcaaa2a94a9925647ba1000a9027589ae26949a2 else 0x1e207611d707591d1070d1c086d613407011b546b01ab46a71a5c694191864318d063318b8618182860717785d917345c611f85a515dc572
def timesNode67_70 (i : ℕ) : ℕ := if i < 2176 then 0x2628977251079916d894124f893124b4927248091a243478e153490a232c8a1227088c2158849208c79516788201f287af1e6c78c1dfc76f else timesNode68_70 i
def timesNode65_70 (i : ℕ) : ℕ := if i < 2144 then timesNode65_67 i else timesNode67_70 i
def timesNode60_70 (i : ℕ) : ℕ := if i < 2080 then timesNode60_65 i else timesNode65_70 i
def timesNode70_72 (i : ℕ) : ℕ := if i < 2272 then 0x173077c1f487d11f387cd1f087bf1ef079615647231eec7b81edc7b41ecc7a11e8079f16b06a11e707981e5c7941e4c7901e3c72e157c789 else 0x220887f20bc7f421e887921cc86d21a8867219879e12b8863218885e2174859214484e20a47d3103c82820907f81fd47db1f687d61f5479d
def timesNode73_75 (i : ℕ) : ℕ := if i < 2368 then 0x2cc8b2d2c3caea289c7b616c8ac52ae0a9c29a8a5d2940a4d27407b216f09d3271c9b426a899f26689872610792162892a249091d245c912 else 0x2f5cbd32f1cbac2ea0ba5263c7bd1304ba32e7cb842e04b782dccb6626c88211150b642d84b572d48b4f2d10b41269c7b9179cb3f2cf0b37
def timesNode72_75 (i : ℕ) : ℕ := if i < 2336 then 0x23e88ee231484c15988b220ac8251f5c7be1ec07a41e887911c1c6e71520536148451e145450113fc4f7121c4e423f88f623c88d12320889 else timesNode73_75 i
def timesNode70_75 (i : ℕ) : ℕ := if i < 2304 then timesNode70_72 i else timesNode72_75 i
def timesNode76_78 (i : ℕ) : ℕ := if i < 2464 then 0x28f07c01714df236e4d6b34a8cc63308cba27787b51760c9632c0ca03178c4c30a8bf928a887718b4bde284ca0d28109fe27709cb24d4857 else 0x3c70d5c265c7cc1444f1a3c38f083c04ee43b84d2527108271180edf3b40ecb3a50e8e39bcd1028187cb1830e683944e4a390ce0f37f8cf7
def timesNode75_78 (i : ℕ) : ℕ := if i < 2432 then 0x15c49bf21c88692168850213484b21287d81f047a318105ed17945db17585d4168859412d858f378cde0370cda03618d742f80d723020afd else timesNode76_78 i
def timesNode79_81 (i : ℕ) : ℕ := if i < 2560 then 0x41f107141a904d3f78d692c2489d1a64fd53590d613534d423500cb628cc8871930cd32b24aa72a34a7b29e49da24dc86115d89f22258890 else 0x14f517c45d516f45a91674334d3a27b086011e1165456d13d44ad12343a4d2828e07d019a111944290eb439d0974254d2029907cf1775087
def timesNode78_81 (i : ℕ) : ℕ := if i < 2528 then 0x223c86e21b0858214c84f1fc47dc1a446881a0467019b862b1888615130c5e044510d443410c6430cf8e2fad038409ce6d3da4f5d3c88f1f else timesNode79_81 i
def timesNode75_81 (i : ℕ) : ℕ := if i < 2496 then timesNode75_78 i else timesNode78_81 i
def timesNode70_81 (i : ℕ) : ℕ := if i < 2400 then timesNode70_75 i else timesNode75_81 i
def timesNode60_81 (i : ℕ) : ℕ := if i < 2240 then timesNode60_70 i else timesNode70_81 i
def timesNode40_81 (i : ℕ) : ℕ := if i < 1920 then timesNode40_60 i else timesNode60_81 i
def timesNode0_81 (i : ℕ) : ℕ := if i < 1280 then timesNode0_40 i else timesNode40_81 i
def timesNode81_83 (i : ℕ) : ℕ := if i < 2624 then 0x21bc85b21487dd1be06ca1b106c21aa46721968632131460953e94e553214c1478cf9930094b5525948847591cb46a119643c4d9427247d4 else 0x4214d6f2ca88c61a790a23734d9935e4d77357ccb829148ce1940d442bc8ad22afcabd2ab09ee24e48681690a96234c8b522548932238870
def timesNode84_86 (i : ℕ) : ℕ := if i < 2720 then 0x1e1475e1d607411c186fe1b506c6131c6af60b582a60695ea47b4fac306d8005f6d7b9577d5dc57654cd43d0daa276082615295be56ed5a6 else 0x1ba91213644d833604d7b359ccbc29688d219d0d4f2c54af72bd4abb2ac49fc24ec87116a0aa02278899225c8912234875217c85c20c080c
def timesNode83_86 (i : ℕ) : ℕ := if i < 2688 then 0x561149c4388d3d27e886b12d15775555525548947d4420d30299c7d91a0d51e5141449510142c44d0dd62c188f31c3142444b91254419104 else timesNode84_86 i
def timesNode81_86 (i : ℕ) : ℕ := if i < 2656 then timesNode81_83 i else timesNode83_86 i
def timesNode86_88 (i : ℕ) : ℕ := if i < 2784 then 0x283c87b137d8365f0d7b55e794ea46a8de92c908b61fc1796532d4a0526546b45c8ddd2c309141c81483467118e45111324244d9d2d188cf else 0x16e859215d055113245386e2db6d626160447c0fb43079b136c41b05614d84a60414d143f8dfb282882d15e5846610d83c5f794ed4444d4a
def timesNode89_91 (i : ℕ) : ℕ := if i < 2880 then 0x61318165fe9507474cdec2cd08f41fdd7e7557153e549d46d4628e0b2cbc91b1cb551a4645155451d13f424cdb32dc08fc1bbd1393930e32 else 0x132c5c00000000630160e4804fbb30f80000000e4f0001afb60754dd4574e1a28548641614000000000061915744690e5a2ce4a4b1869b4a
def timesNode88_91 (i : ℕ) : ℕ := if i < 2848 then 0x37e0d973638cbe29848ef1a58d542c04ad42a78a94294ca022524878173ca2d288c9b026bc945244c8fb23e087d22dc89217c45ef17285c3 else timesNode89_91 i
def timesNode86_91 (i : ℕ) : ℕ := if i < 2816 then timesNode86_88 i else timesNode88_91 i
def timesNode81_91 (i : ℕ) : ℕ := if i < 2752 then timesNode81_86 i else timesNode86_91 i
def timesNode91_93 (i : ℕ) : ℕ := if i < 2944 then 0x2a288f01b98e3a2958a4928d8a252888a11252c88617e4a1d2950a51266c90e23348cc226088021f08741a906931998630188060617dc5f3 else 0x47a8e222d508f7202d8b4558150f542946f4664e152d309281d0d4f346d51a2464d179426cdb72dd49151d1916d3a24e8239d4e4636fccc0
def timesNode94_96 (i : ℕ) : ℕ := if i < 3040 then 0x3f94fce3dc0f6c2d20a31255089a1890f4a3d24efa3be4eee3b0ceaf2f688812be8e8c3a1ce8638f0e0737d0dca28c87f31334df036a0d48 else 0x207129d4a4d26b48511f84740e1d2d449291d6d1e1454513743e10f7436cdbd2e209341de50dc403cfe43f5cfcd389cccf2a6c8fd1c3cfcb
def timesNode93_96 (i : ℕ) : ℕ := if i < 3008 then 0x3438cd53264c983248c743164c570000000633d58146e4ea12a18a5b1a980000000000619d58a46b8e652d64a4e195800063358ca604d516 else timesNode94_96 i
def timesNode91_96 (i : ℕ) : ℕ := if i < 2976 then timesNode91_93 i else timesNode93_96 i
def timesNode96_98 (i : ℕ) : ℕ := if i < 3104 then 0x192063e18ec638663193c63a959a4764ebf2a24ac81b8992f63e565757d957e46c4e9a2d70ab619e14d64bad2ea4a852a047dce352da8925 else 0x23108bc22e884720f883b20d483120b880d1fe47ab1ea476d1da4766156c54f151053f14b852a144c4fc13844d21d387351c106de197064a
def timesNode99_101 (i : ℕ) : ℕ := if i < 3200 then 0x4f71364498123b4824ec82adcae81be90ac40c502e40ad01d4048eae2d74abe1a28e853a00e63379cdd436c4ccd2e4892f238cc7e31e8c73 else 0x2970a3d23fc8f923d48f123508d022e089f222088328d0a2b2830a0526989902638854158498b25fc978256894624c8921243c90b231c8a2
def timesNode98_101 (i : ℕ) : ℕ := if i < 3168 then 0x31a4c66318cc5c2de893f1fa4c553120c333054c0c2ff4bf72e3894a1e04bd12eecb8729109f126f09b725f491c1cf095d255891123848dd else timesNode99_101 i
def timesNode96_101 (i : ℕ) : ℕ := if i < 3136 then timesNode96_98 i else timesNode98_101 i
def timesNode91_101 (i : ℕ) : ℕ := if i < 3072 then timesNode91_96 i else timesNode96_101 i
def timesNode81_101 (i : ℕ) : ℕ := if i < 2912 then timesNode81_91 i else timesNode91_101 i
def timesNode101_103 (i : ℕ) : ℕ := if i < 3264 then 0x2e449882000bdf2f50bad2ea4ba42e80b672d949851f10b622d4cb402c88b0a2bd8aeb2b449821dc4ad32b18abc2ae4a9d2a2ca66256ca63 else 0x3858e102ae8b351c4cdfc37e4df337a8de4375cdb42dacad61ac8dab3648d873594d5d352ccd42e6c942239cc97317cc2b3024c042fe8be2
def timesNode104_106 (i : ℕ) : ℕ := if i < 3360 then 0x2df4b7c2ddcb722db8b6d2db099c1fecb5f2d78b5b2d58b2c2c98b1b2ba49a31dd4b0e2d38b3b2cd8b312c2ca882c20a8c29a4a48291ca41 else 0x1cc8c002fd0bf12fc0be72f98bdc2df8b001b30bc52f08bc12ef8bb42ec4bb02e789ac264cb972e50b932e40b8f2e30b8b2e289c5203cb80
def timesNode103_106 (i : ℕ) : ℕ := if i < 3328 then 0x28f8a3a28d4a2c28a4916285ca0928209e027489cf27389c626e887e158c9a926649942644986260c98025ec97525a49633910e3b38cce1b else timesNode104_106 i
def timesNode101_106 (i : ℕ) : ℕ := if i < 3296 then timesNode101_103 i else timesNode103_106 i
def timesNode106_108 (i : ℕ) : ℕ := if i < 3424 then 0x273491827209b925a0951248c8d823008be21147ad15a07a63210c773100c203074c1a3040bed2f34b9d3244c8530d8c213048c112b10b50 else 0x3468d172e889a822a4d0c33f4cf933c0cdc3344c942e34a6827e4c902dbcb692da0b432c8cb1f2c64afb2bb4aec293ca2e28509fd27749db
def timesNode109_111 (i : ℕ) : ℕ := if i < 3520 then 0x3114b4b2c149c326f88d6230888a15a88b1486d21347811dd460102343ed0ca423501540690173fa0fda3f10ed22bd0b551d40fb93decf76 else 0x31490f63860df637bcddb3764d072e9ca952c50dd130bcc2c2ffcbea2fa0be32f2cbc62eccbaa2948a4c28dca262890a12280c91e277c9c0
def timesNode108_111 (i : ℕ) : ℕ := if i < 3488 then 0x3d00f273c5cebb2e24b301b68ef83bcced53aa0e9d3980e3e2eac9b127ace4138e0e303880e13369cda42eb89d1205cd8a3568d3834b8d1e else timesNode109_111 i
def timesNode106_111 (i : ℕ) : ℕ := if i < 3456 then timesNode106_108 i else timesNode108_111 i
def timesNode101_111 (i : ℕ) : ℕ := if i < 3392 then timesNode101_106 i else timesNode106_111 i
def timesNode111_113 (i : ℕ) : ℕ := if i < 3584 then 0x2e54b3d1c9929f4a0927549a12524840e5d2f009d4287125048d1230489d22047e8e252f489d722951a644d9128447d1024400e293208a55 else 0x25208ed237c8c915b08da58455f957d556e4dd904954bd49451e94174da532a4c593054874eed2cf8b711f812e94b212b34ac12a64734ecd
def timesNode114_116 (i : ℕ) : ℕ := if i < 3680 then 0x588d62058515294858e772fc8a0e2901602533d4b852c148048f4eb73428b3a2e6947148ad222483920c4538e2d33c4a7a32051ff3a7ce98 else 0x15b8a6064358fd63c96844e6d0ae63c18ed63618b959b565b595959d48b4ef52d80d471f9164958f963458b95a047d0ed72ebcb421cdd626
def timesNode113_116 (i : ℕ) : ℕ := if i < 3648 then 0x3a40e5538acd092ec8a9a2ca4e483320c8a31ecc30308cc223038c063014be92cccb2e2bccad02a7ca28281c92b27fc9f32964a2125d0972 else timesNode114_116 i
def timesNode111_116 (i : ℕ) : ℕ := if i < 3616 then timesNode111_113 i else timesNode113_116 i
def timesNode117_119 (i : ℕ) : ℕ := if i < 3776 then 0x49a8ee93454b833ff186055c556654e94d34950ec23460b4531c1536498924a49212294540e7b3434a8533812193b18eac3aa8e9639e4d12 else 0x66a96ab4eb50de000000000019ab665998b64115a348d8f102d8cd8420dd97364ed93363d96174890eda2f0cb4d1d8192663e18f4634557d
def timesNode116_119 (i : ℕ) : ℕ := if i < 3744 then 0x2efcaab2f28e9233f8cf23384c6030e0c3730d0c173034c012de4b5a2d60b382c1ca93291893628e4a163d80e58355ccac3270c8928ec998 else timesNode117_119 i
def timesNode120_122 (i : ℕ) : ℕ := if i < 3872 then 0x417592a597d65d593d4d54960ee63560b743235659497525b49152384560ea53470aa134052323cecf393cccefc39f4d142f90ab0309cedd else 0x64295b64a10f3d2decd9e24040000000000660968149b4f7831d4dde25e800065e195265155a949fcf24346cbd8
def timesNode119_122 (i : ℕ) : ℕ := if i < 3840 then 0x3160c5630d4c2e30b4c282ff8bf32f6cbd53684d95363cd753588d2b2fb89382c60d212588960254c8eb22bc84320cc7c815ec7630000000 else timesNode120_122 i
def timesNode116_122 (i : ℕ) : ℕ := if i < 3808 then timesNode116_119 i else timesNode119_122 i
def timesNode111_122 (i : ℕ) : ℕ := if i < 3712 then timesNode111_116 i else timesNode116_122 i
def timesNode101_122 (i : ℕ) : ℕ := if i < 3552 then timesNode101_111 i else timesNode111_122 i
def timesNode81_122 (i : ℕ) : ℕ := if i < 3232 then timesNode81_101 i else timesNode101_122 i
def timesNode122_124 (i : ℕ) : ℕ := if i < 3936 then 0x2f10bbd2ef0ba12e58b7f46dd18f44c10c73a2ce0c2fbc93a2c78de136b8d5233b0af129e0966256090815f4905000000066bd6c44f1110d else 0x58694df4aa0ef03688ba638195ee4a692954a4923f457ceb33620aa6372128b3df4f6f3dacf623a8cd322f94ac330f4f483058bd92f58bce
def timesNode125_127 (i : ℕ) : ℕ := if i < 4032 then 0x51d17785a9d68855ed5444798f892fd493c312d51c51813864e0134c423ceb229089a015fd3284c2d3014bcd2b94a3527b45f913b446d117 else 0x3724bec3c2d6ce4fed3f54fb52564584eba3640acd3c113d967ad9d5617943e3a9cd342fe0ade31b19395e617875e016874de50203348e47
def timesNode124_127 (i : ℕ) : ℕ := if i < 4000 then 0x66616404a70f7f30614ad3ca80000000000662168a49c8f863238e6b2658000658595b64b95f24a8cf2e34b0cc74cb591e58ad61d else timesNode125_127 i
def timesNode122_127 (i : ℕ) : ℕ := if i < 3968 then timesNode122_124 i else timesNode124_127 i
def timesNode127_129 (i : ℕ) : ℕ := if i < 4096 then 0x4aacf8230c55233d700000000000666d69749dcf91358cf1d2789aae67d196665215fc4b40f323564d064cd99c85cc56ea5b414e14aecefe else 0x2978a1e28049fb27bc94c27b49ca16f85b816d05ae16a85a0166858c161c5813828d8d3410cf633bccd9332ccb332a0ca5000000066d5643
def timesNode130_132 (i : ℕ) : ℕ := if i < 4192 then 0x3fc978a5ddd74c5bd144e4a20f953614fbc27d93994e513914e253854b7cf353754d684d2d3484ce53204c492fa4994f163844cb73d110b8 else 0x26d49b3267894e3670d7e35b8cb532bcca32f3cb161744c4f3608d733554d4134f8d3c34d8d27336cc1c00017ab5e356464ae0f98311957a
def timesNode129_132 (i : ℕ) : ℕ := if i < 4160 then 0x42d50a9429507641b8ebe36a4adb410cfb23d18f313cb0f0d3b64d372fecae13c1cf062f30bb52e70b982d24b272c80b1c2c68afc2bbca6b else timesNode130_132 i
def timesNode127_132 (i : ℕ) : ℕ := if i < 4128 then timesNode127_129 i else timesNode129_132 i
def timesNode122_132 (i : ℕ) : ℕ := if i < 4064 then timesNode122_127 i else timesNode127_132 i
def timesNode132_134 (i : ℕ) : ℕ := if i < 4256 then 0x3eb4ec536c8ae43e68f6a3c8cf1b3b94ecc3a3cd3f304ce5c3890dee34ccd1f344cd0833e8cc931e0c763104c192a1ca7c2994a5728409d9 else 0x466919745f4fa236250c428c117345ad14544e912c4498f453768d70446911543c90d5427107d41c8f213878cbf3fe106b40e50283f58fb5
def timesNode135_137 (i : ℕ) : ℕ := if i < 4352 then 0x3ac0ead3a90e9e3a5ce1c385cd713850e0d37f4deb377cddc3760dcb36d4d8b356cd1d343ccf336b0d9f3658d763578d533524a8e3530d39 else 0x378915929b512943f10cb41790163fa4f6537c4d983f6cfcc3f14fba3ddcf3a3cd0f2d38b0cc33cbcf183bbcec73b10ec03af0eb437a0af8
def timesNode134_137 (i : ℕ) : ℕ := if i < 4320 then 0x34b4d223464d16342cd022f74b2b17a4cd63338c9d3268c8b31fcc6a319cc4930e4c24546d4eb53254a14b90fab314d45140fd1ee475d1af else timesNode135_137 i
def timesNode132_137 (i : ℕ) : ℕ := if i < 4288 then timesNode132_134 i else timesNode134_137 i
def timesNode137_139 (i : ℕ) : ℕ := if i < 4416 then 0x3ac4e9c301cc3f17ece67397ce4038dce2f387ce123838dcc36d8da6586d59e520536a4bb4fc731692c942292b14a31259491920a4768fa7 else 0x3e04f7a3bc8f753dd0f673d98f473cfcf373cc0f143c4cf1237dce4b3c00eec3bacee83b70ed43b3ceca3924a9736f0ec13af4eb93ad8eb5
def timesNode140_142 (i : ℕ) : ℕ := if i < 4512 then 0x17f504743bd0e042c108141a106440d50253fb4fe3415d056414d052412cfca31750364089021403900a401cfee3f4cfc337d4fd229f8fc9 else 0x3c54f0c3c14eff3bd0edb3aa4e933a44e8d38b8e6638a0e2139d8d6033f0cbd32eccb1307caa32c94b11468110f42ed0a041e8f683028c4d
def timesNode139_142 (i : ℕ) : ℕ := if i < 4480 then 0x3f20fc13f00fbd3ed8f7237e8e503eb8faa3ea4fa53e90f9f3e78f3838c4cf83e6cf973e58f933e40f8b3e20ee33864b0d3c98ef73e14f84 else timesNode140_142 i
def timesNode137_142 (i : ℕ) : ℕ := if i < 4448 then timesNode137_139 i else timesNode139_142 i
def timesNode132_142 (i : ℕ) : ℕ := if i < 4384 then timesNode132_137 i else timesNode137_142 i
def timesNode122_142 (i : ℕ) : ℕ := if i < 4224 then timesNode122_132 i else timesNode132_142 i
def timesNode142_144 (i : ℕ) : ℕ := if i < 4576 then 0x4b04f7338e50c14af92ae4a4128649f527a49bcf643990d31418520746cd1ac46311884618fb33cf8ed146091633ebcfa03e28f363c78f19 else 0x58e95d650015b3550d4c6529d4594fe13a64e3937f4c34fd1318537c42cd3744d7d31b4c292f04a5cfd038d117a2edd2e74b892d34b392c4
def timesNode145_147 (i : ℕ) : ℕ := if i < 4672 then 0x519d6cc54ad51854515044c1d01f404d0ec54054e34bf12f24b752db46ecfb842b4ee24b612c6401900340090013f70fbf3edcfa13e34f6e else 0x653994b64e19135e917905e196614cecfe73191783452977a5dd17535d256a34ad500538f5194327d7475bf56ef5b996374bd4f8339150d2
def timesNode144_147 (i : ℕ) : ℕ := if i < 4640 then 0x3f3cf7c3d8cf613cf0f1138d8e6e3b58ece438d0be413cf0f3b80e953978aa835e0d435add4644d053004474f94303cca117fd24e5ac96a1 else timesNode145_147 i
def timesNode142_147 (i : ℕ) : ℕ := if i < 4608 then timesNode142_144 i else timesNode144_147 i
def timesNode147_149 (i : ℕ) : ℕ := if i < 4736 then 0x3ae0eab38fce993a04e596989a5c62911704558fa33a6caad370910b686da135dfd42a4530f9c30a4d1118055e868119a166797bb502596e else 0x59c95464d410504061112594563c4e093454d0d2f746f4fc64374f204c61314410100b40250043fa8fd93f08fa63e48f8c3db4efb3b9cede
def timesNode150_152 (i : ℕ) : ℕ := if i < 4832 then 0x3a80e8854fd49a525d47e4810fa83b4cab2374144b4c9d243450900039d0d80320cd4e1838d2400000006a797c9503c00000000000000000 else 0x43211685b256c24d4d3314c8930f46fcfe14548fe04c75303435d0d6429907341bd0624161048406500d3e00f7e3dc4f2b3bf4eea39e8ec9
def timesNode149_152 (i : ℕ) : ℕ := if i < 4800 then 0x6a49a83670966f4d5500831c57975175a8169e5a76668d6a64b5500c390919d3399a2e67a99b2669569a4e2d0513de5992663d97c5a3567f else timesNode150_152 i
def timesNode147_152 (i : ℕ) : ℕ := if i < 4768 then timesNode147_149 i else timesNode149_152 i
def timesNode142_152 (i : ℕ) : ℕ := if i < 4704 then timesNode142_147 i else timesNode147_152 i
def timesNode152_154 (i : ℕ) : ℕ := if i < 4896 then 0x4d7103331f182f574c0000000000691d7034d990d83f995da5158000690da1867c569e4ea50553f619d766e19a85be56f15b595484d65054 else 0x641d6074b2cfbe4128ac03951b140001ae35ff545f4610f9d323cd7a18417c700000006ab57f25064000000000000000000000000671568f
def timesNode155_157 (i : ℕ) : ℕ := if i < 4992 then 0x69957344e7d0ed40c97b75ea0000693da4567e56af4ee90654079a1068319e05b856c05ae554a4db107f43e51765ad16a9 else 0x4404aca3fd55b9566158854e14694710fb03254db8184952054354f553a14d8522948551e143750a1426000000069a16e34f0119e3694000
def timesNode154_157 (i : ℕ) : ℕ := if i < 4960 then 0x4ef93a34e5933d4704feb47790ce4dc536145dd153445910c4365066422d07e4165044368cd933598d2f33fcced3340cad324cc860000000 else timesNode155_157 i
def timesNode152_157 (i : ℕ) : ℕ := if i < 4928 then timesNode152_154 i else timesNode154_157 i
def timesNode158_160 (i : ℕ) : ℕ := if i < 5088 then 0x6a1573f4e9512742398186741abd6ac1a8967ed6bb4f0d06c40b1a3067998c8608180d5c2d54c4e790c944391a35c3980b62495945dad357 else 0x19e867619a8658194864e18d8628189861c5f5d73d5c615cc571d5b155b144650ed43500000006a996fb4f591ad36bc0000001b896cb9ad5
def timesNode157_160 (i : ℕ) : ℕ := if i < 5056 then 0x470cfec47e50e84fc184860397e95db17655071067588551f5d757455c957015b716924e8902639f1092592d63258a562857c15c04d60fd4 else timesNode158_160 i
def timesNode161_163 (i : ℕ) : ℕ := if i < 5184 then 0x44c5b0e6b45a9063a18db631d6d24f2d07b40bd84160fd83a58c55e456355124edd14348351ba52a54764dbd32f4c692da471501448a10ff else 0x4d3d09a406d0841a1503c5225484510542547c51ec46a518b457113500000006ac97064f791d8379400000000000001b886a2d74e4ea112a
def timesNode160_163 (i : ℕ) : ℕ := if i < 5152 then 0x4b011e942c508c418d05f411504140a4ff33fbcfdd3ca0ed83958e2a3898e083748dbe3388cdd4220f8f3d78f093c08ea23a0cad837fcdc4 else timesNode161_163 i
def timesNode157_163 (i : ℕ) : ℕ := if i < 5120 then timesNode157_160 i else timesNode160_163 i
def timesNode152_163 (i : ℕ) : ℕ := if i < 5024 then timesNode152_157 i else timesNode157_163 i
def timesNode142_163 (i : ℕ) : ℕ := if i < 4864 then timesNode142_152 i else timesNode152_163 i
def timesNode122_163 (i : ℕ) : ℕ := if i < 4544 then timesNode122_142 i else timesNode142_163 i
def timesNode81_163 (i : ℕ) : ℕ := if i < 3904 then timesNode81_122 i else timesNode122_163 i
def timesNode0_163 (i : ℕ) : ℕ := if i < 2592 then timesNode0_81 i else timesNode81_163 i
def timesNode163_165 (i : ℕ) : ℕ := if i < 5248 then 0x43b90e14331069420103a3fe4fe24aa525147451ce469d03439f9098458114f3540d293314cc132e4bc82e14b762d1cb0254214f453094b6 else 0x5fa17dc5e7d5bf4f490a746055bc562d575558555d555954e4f4514b484542e544150b4f7d3cc4f2535e471907049b13c74ed137e4635178
def timesNode166_168 (i : ℕ) : ℕ := if i < 5344 then 0x4241082416904c488521c485d20f47ed037440d0df42bcffd46ad19245b916644cd1244488d6a44150f5586161557e95ef4dcd11c4091107 else 0x4f990d3478996265718eb5af969558d55514f9516948c549158bd627563953354c937b471d07454c54bf51dd4384a61183455111043f50b6
def timesNode165_168 (i : ℕ) : ℕ := if i < 5312 then 0x1a315a4566d57255bd56754ed53754c13c54eb929e632d865611d7094f85208398584460f582b606d81460457554eb115746418015fed7f0 else timesNode166_168 i
def timesNode163_168 (i : ℕ) : ℕ := if i < 5280 then timesNode163_165 i else timesNode165_168 i
def timesNode168_170 (i : ℕ) : ℕ := if i < 5408 then 0x42fd0bc42e50b442a90a1427507700000006afd71c4fa924439b0000000000000000006af17594ef517148540000000000697da3d68016d8 else 0x4d693514d112d64b512cf48a91d44ae92914a25270496920b47bd19f476cd6c47091b446c119b45fd174456911343cd0e41a390cf43150c2
def timesNode171_173 (i : ℕ) : ℕ := if i < 5504 then 0x47491cf47291c9000000069417244fc527839e1a2f68159f266cd9a666417714f391854879967653d7fe5fcd7325bf96db50210f048016eb else 0x4a3d28a48b11e44a0527949d1271499d22f48991bc487cd7c4861212481920347f91fd47f1162448113e1a6d1f647cd1f247a11e547711d5
def timesNode170_173 (i : ℕ) : ℕ := if i < 5472 then 0x59cd5d756d152c5415502500d17b492540a4ff13f94efd3aa4e9d38d47213a44e813754db53674ad927e46f91a14625187459114d44790da else timesNode171_173 i
def timesNode168_173 (i : ℕ) : ℕ := if i < 5440 then timesNode168_170 i else timesNode170_173 i
def timesNode163_173 (i : ℕ) : ℕ := if i < 5376 then timesNode163_168 i else timesNode168_173 i
def timesNode173_175 (i : ℕ) : ℕ := if i < 5568 then 0x4ee13b54ecd19849853b24ebd3ab4e8539d4de13704db93684d6d3524cc13094bbd2e64b852d74b492c74b352c34af52b74ab52aa4a95299 else 0x503940b50194054fe928e3a993f44fb13eb4fa13e74f913e34f5520548953e04f613d74f513d34f413cf4f350fa48f13ca4f193c24ef13b9
def timesNode176_178 (i : ℕ) : ℕ := if i < 5664 then 0x56e15ab55a555352f14a35279447504543c50d942f509d4074c4d3024b712d94a1d27c499924f479d1df55fd4d752c54ae4cb930848b9202 else 0x4ff52af3bc585160e182860117f85ecd7924fa52ac494d7b05da17515d0973a5cd96de5109118497171e59a160c57b15ce57115c2530d360
def timesNode175_178 (i : ℕ) : ℕ := if i < 5632 then 0x4a8929b57255ae569d4fb4f892574c18d9a53b94e6565d59155914ff4ec12bc486915e1a814f853c548d50c9422507941b50554024ffd3f3 else timesNode176_178 i
def timesNode173_178 (i : ℕ) : ℕ := if i < 5600 then timesNode173_175 i else timesNode175_178 i
def timesNode178_180 (i : ℕ) : ℕ := if i < 5728 then 0x648d67850112c54c5cdba561daf76be5adc640564d4ec52bf4a0d1cc1ad1ada6b29aba6add8856ad5a7f67f9957650189c61bd8626165727 else 0x556153c54d150c504d4c452f54b352c94434b8d2de4ac9247470119545b114644f112d56854b951ed39c4d952b448cd2a74a512696c1db01
def timesNode181_183 (i : ℕ) : ℕ := if i < 5824 then 0x4ddcdc05788000000000065096534ed92c24a5949d1ad800000000006df988d0000000000000000000006d8db5e6b31744522d2ca3bd9b5b else 0x507d4a55249486504940d52893bb4e6938a4d092cc4ce93044bd12e8000000066356ac56b131948d53dd4bb12800000000656567b5031354
def timesNode180_183 (i : ℕ) : ℕ := if i < 5792 then 0x6cd5b336c99b1f6b5d7ad4fdd2e049cdb166c2dace68e9a3568b1738556530c57dda276881a025c697155c015fe536937258495dd5bd96e8 else timesNode181_183 i
def timesNode178_183 (i : ℕ) : ℕ := if i < 5760 then timesNode178_180 i else timesNode180_183 i
def timesNode173_183 (i : ℕ) : ℕ := if i < 5696 then timesNode173_178 i else timesNode178_183 i
def timesNode163_183 (i : ℕ) : ℕ := if i < 5536 then timesNode163_173 i else timesNode173_183 i
def timesNode183_185 (i : ℕ) : ℕ := if i < 5888 then 0x6ced807539d540000000000000006cb5b2b690175c563d31c5879b036bf9ade5fad7e55e5160053bd37d58916055d917d4536d4d952ed4ba else 0x65796654f212ee4a915821ae00000000000000189100000000000000000000000000006b5179a52912e53c9400000000000000000
def timesNode186_188 (i : ℕ) : ℕ := if i < 5984 then 0x6d39b44693176e565532158b1b306ca1b095fb57e35e7160953f538159297d95ef97a2557955a555d54f508154154b54fc else 0x4fc92f656a97df1ae993164b1928648191563918bb62dd8b6627989600000006d957f5558945757cc000000000000000006d0587653d95d4
def timesNode185_188 (i : ℕ) : ℕ := if i < 5952 then 0x52f94aa51494104f053954dad2d14ca53154bed2f149d922347d51b846c91384040f873d2cf41000000065916ed50c13f65060dce6794000 else timesNode186_188 i
def timesNode183_188 (i : ℕ) : ℕ := if i < 5920 then timesNode183_185 i else timesNode185_188 i
def timesNode188_190 (i : ℕ) : ℕ := if i < 6048 then 0x6c6d83250752f858fd5266bc1aab6a91a9968cd72156e933c48dd4d2688d9e267799cb65a572050c54c751c8e4d67299ad65f997665d566a else 0x1b48694978256c93375960000000000000019bd5ebd60b541938762e98996a600000000000000187950840000001b110001b7c6d31b3f
def timesNode191_193 (i : ℕ) : ℕ := if i < 6144 then 0x4f6934d4cc92fd0001999651972a593135d48e54de63655b70001afc661572e50e55195340e52613581e1c447091bf06f11bb06e41b706d0 else 0x570d34664c19db67499ba5b2d6c75ad9610542538c59dd67659d566b52ad47c51e5458508d43d50a541650513fe52a149851954014fb930e
def timesNode190_193 (i : ℕ) : ℕ := if i < 6112 then 0x1b386bc00000000000000000000000000000001a9c00000006dcd806558d51d5a14000000000000000006d1987c53dd63800000000000000 else timesNode191_193 i
def timesNode188_193 (i : ℕ) : ℕ := if i < 6080 then timesNode188_190 i else timesNode190_193 i
def timesNode183_193 (i : ℕ) : ℕ := if i < 6016 then timesNode183_188 i else timesNode188_193 i
def timesNode193_195 (i : ℕ) : ℕ := if i < 6208 then 0x6db9b4b63058b500000006ded80a55cd6a263e8000000000000000006d81884540163d000000000000006839a0767a178f else 0x5a2d60354a941a48f951753814d4452114044250ea43990a342590944218e70000000068796f852d14e200000001c540000000000
def timesNode196_198 (i : ℕ) : ℕ := if i < 6304 then 0x642d90563f98ee00000006e0582256416ba64f4000000000000000006da58a754456800000000000000068c9a1667dd7a1572134965e59dd else 0x49b92634979255492d240000000068e180356b579900011a5615160f00000006889710530154700019831c5d974654d93464ad927647d90e
def timesNode195_198 (i : ℕ) : ℕ := if i < 6272 then 0x67659945f857d25f05639543938f5f397cc5ec978554854fe52dd4af50cd49f524d46a514d4485c116e75a6168e521d31059b95eb582157c else timesNode196_198 i
def timesNode193_198 (i : ℕ) : ℕ := if i < 6240 then timesNode193_195 i else timesNode195_198 i
def timesNode198_200 (i : ℕ) : ℕ := if i < 6368 then 0x5f2d642554139760957d05d8172f657d950650d85a51117725a4d67959a56545ef16b359c166254e531e59495fd551542b59054954cad285 else 0x184e56656c36624000000000000000006de18aa54b969f000000000000006bd1aef69517cd573537a66b1aec6a55a7461b1827
def timesNode201_203 (i : ℕ) : ℕ := if i < 6464 then 0x64418bd62218835c1d6f75b656d352316bf5af169656d55425b056a455254e450fd3834d893564cf9323670d9b666c188065bd9145941861 else 0x56f56cd0000000000000000000006e118b054d56b50001a9f69e9a776999a6369597d1578d3926975a486871a1164719165fdd64555c1911
def timesNode200_203 (i : ℕ) : ℕ := if i < 6432 then 0x5b1568264218a561a183157b58375ee946c5e457845d516fa5aa169b53c15e95a416891c65647591163b567d4ec520947f51d5468518545a else timesNode201_203 i
def timesNode198_203 (i : ℕ) : ℕ := if i < 6400 then timesNode198_200 i else timesNode200_203 i
def timesNode193_203 (i : ℕ) : ℕ := if i < 6336 then timesNode193_198 i else timesNode198_203 i
def timesNode183_203 (i : ℕ) : ℕ := if i < 6176 then timesNode183_193 i else timesNode193_203 i
def timesNode163_203 (i : ℕ) : ℕ := if i < 5856 then timesNode163_183 i else timesNode183_203 i
def timesNode203_205 (i : ℕ) : ℕ := if i < 6528 then 0x5fd17bf57fd7a35d7946e5d197435c996dd5ab567c540d61958356061c6d5f457c55d857055a5568959c5631583560157600000000001855 else 0x553553d544d4f953c94e953714c5529948e6935a4168f996a5cdd6cf68eda3668a192464098dc627589362398865969870608580c6021805
def timesNode206_208 (i : ℕ) : ℕ := if i < 6624 then 0x5ac54705ab96a55a8169d5a7169956256945a4568c1c756865a0d67e59f567a59c566c599d664598d6550000000000186e584d6d70000000 else 0x55497735dc17675d8575b5d617575d417415cc16d15cb572c5ca57235c897145c4d7125c2170559716e55b816da5b556d45b216c659996bd
def timesNode205_208 (i : ℕ) : ℕ := if i < 6592 then 0x18dd557d6f5000000000000006dfdb6769617e057e144c6d3db206c31a6068299ef609164868219d365c59216399890 else timesNode206_208 i
def timesNode203_208 (i : ℕ) : ℕ := if i < 6560 then timesNode203_205 i else timesNode205_208 i
def timesNode208_210 (i : ℕ) : ℕ := if i < 6688 then 0x62b58ac55a178e62a58a2625588f621d88261fd81f585944f61f987b61e185761d5874614187361b585c616183460cd8095f897d35f3d7bd else 0x689571157556b000000001c880000001b766d59b5469f596c646d8c4628588b638d8e0637d871589577963598d563158be62c98ae
def timesNode211_213 (i : ℕ) : ℕ := if i < 6784 then 0x6e19b6b6a8da8d6a1d8c25ec56ca69c9a6e69a9a5a62bd8a8629989f626988161a9869616d8265e8176f5db5752555173e5c7d702 else 0x58296e200000001ca0000000000000000000000000000000000000000000000000188958b57c800000000000000000000000018de55b57ac
def timesNode210_213 (i : ℕ) : ℕ := if i < 6752 then 0x59d16305ae16aa58715db552d52454554ca526d45e00000006cf98ab67f194c597800000000000000000692986b5c6d94900014cc0000000 else timesNode211_213 i
def timesNode208_213 (i : ℕ) : ℕ := if i < 6720 then timesNode208_210 i else timesNode210_213 i
def timesNode203_213 (i : ℕ) : ℕ := if i < 6656 then timesNode203_208 i else timesNode208_213 i
def timesNode213_215 (i : ℕ) : ℕ := if i < 6848 then 0x6b919705d016e46a4d9f567859c600000006d458bc6acd99f59800000000000000000069c18725da597d00014ce0000000000000068a972b else 0x6aa18d35f6174d0000000000000066f9986655191764f993664d591863fd8e25b7d63658a9622556d61f57ed5de56a15960000000
def timesNode216_218 (i : ℕ) : ℕ := if i < 6944 then 0x1a1467b19c900000006dc18d46b61a196348000000000000000006a8587d600999c00015280000000000000069b175f5d997480000000 else 0x5fc578100000000000000670198065e9919655590f63ed8e562c58945fa97e45d6975655957335ca17195c3d6ff00000006c8d97f5d3d6f0
def timesNode215_218 (i : ℕ) : ℕ := if i < 6912 then 0x1ca8000000000000000000000000000000000000000000000000188c58cd83000000000000000000000000019bf5ba400000000000000000 else timesNode216_218 i
def timesNode213_218 (i : ℕ) : ℕ := if i < 6880 then timesNode213_215 i else timesNode215_218 i
def timesNode218_220 (i : ℕ) : ℕ := if i < 7008 then 0x19ed5fb00000000000000000000000000001a095bb00000000000000000000000006aa98e1 else 0x18fc6b75a4463c4000000000000000006b0989b6109a0d00015850000000000000069f17625e4d7a900000001ce40000000000
def timesNode221_223 (i : ℕ) : ℕ := if i < 7104 then 0x19f661140000000000000000000000000001a155bf00000000000000000000000006ae59035fd97880000000 else 0x6bfda8463cc000000000000000006ba18b8618db1500015e000000001f887c61e0c77b1ddc7731dac7541d4873e000000000000000000000
def timesNode220_223 (i : ℕ) : ℕ := if i < 7072 then 0x192900000000000000000000000000000001a5355a80000001b8c000000000000006ce1a0f5e6d6f200000000000000 else timesNode221_223 i
def timesNode218_223 (i : ℕ) : ℕ := if i < 7040 then timesNode218_220 i else timesNode220_223 i
def timesNode213_223 (i : ℕ) : ℕ := if i < 6976 then timesNode213_218 i else timesNode218_223 i
def timesNode203_223 (i : ℕ) : ℕ := if i < 6816 then timesNode203_213 i else timesNode213_223 i
def timesNode223_225 (i : ℕ) : ℕ := if i < 7168 then 0x6175856613d835608d7c25f0176a6ad9aa767fd9e7564999165058405f757b400000006d69a4b5eb973567e99d8675993a00000000001912 else 0x1a1d61dc0000000000000000000000000001a1a5c58000000000000000006ca9b006b059065fe578b6bc9ae96b9dad3622987a
def timesNode226_228 (i : ℕ) : ℕ := if i < 7264 then 0x63bd8e7635d8c600000000001b4556bdb366b6dac06a31a310000000000000060e574a000000000000000000000000191d000000063d4000 else 0x658c0000000000000000000000000001a375cec000000000000000006cc9b226b0d9095ff17b86c69b186bcdaee68499df676996d653591a
def timesNode225_228 (i : ℕ) : ℕ := if i < 7232 then 0x6bad8bf63a5b0663418ce612d7c400000006cdd8976b2c00000000001f9800000000000000000000000000000000000000 else timesNode226_228 i
def timesNode223_228 (i : ℕ) : ℕ := if i < 7200 then timesNode223_225 i else timesNode225_228 i
def timesNode228_230 (i : ℕ) : ℕ := if i < 7328 then 0x6d75a26000000000000000000000000000000018a06cc400000000001fac0000000000000000000000000000000000000000000000001a34 else 0x1b68571400000000000000000000000000000006561775000000000000000000000000193200000000000000665d8f70000000
def timesNode231_233 (i : ℕ) : ℕ := if i < 7424 then 0x18a3000000000000001fb4000000000000000000001aaf6a09a6966e59a900000000001a3c66380000000000 else 0x5729b086ac5a8a6a19a2100000000001a4666919a2664d7ca5e9577b0000000000000000000000000000000000000000000001a290000000
def timesNode230_233 (i : ℕ) : ℕ := if i < 7392 then 0x1a3f5f540000000000000000000000006b1190c5ffd85f000000000000006de5b556c7197267c19ae665597b64fd937 else timesNode231_233 i
def timesNode228_233 (i : ℕ) : ℕ := if i < 7360 then timesNode228_230 i else timesNode230_233 i
def timesNode223_233 (i : ℕ) : ℕ := if i < 7296 then timesNode223_228 i else timesNode228_233 i
def timesNode233_235 (i : ℕ) : ℕ := if i < 7488 then 0x1a5b5f980000000000000000000000006b15922604800000000000000000000000000019810000000000000000000006d09b296c5db0a else 0x1b646d7d8b36d71b276b59abe1ff5abb68059f3669d8ec63258666149849607181500000000001a616744000000000000000000000000
def timesNode236_238 (i : ℕ) : ℕ := if i < 7584 then 0x6b19925000000000000000000000000000000019c10000000000000000000005e557395c7570c5c296ee5939601 else 0x66c59a0667599a200998a661d98465dd96b65819566529947651192d00000000001a64680c0000000000000000000000000001a5e603c000
def timesNode235_238 (i : ℕ) : ℕ := if i < 7552 then 0x57955cf000000000000000000000000000000000000000000000000000000000000000000000000000000001a6b000000000000000000000 else timesNode236_238 i
def timesNode233_238 (i : ℕ) : ℕ := if i < 7520 then timesNode233_235 i else timesNode235_238 i
def timesNode239_241 (i : ℕ) : ℕ := if i < 7680 then 0x6b1c00000000000000000000000069b5a596955a3968ada1f685da0b67e19e9000000000000005e74000000000000000000000000 else 0x2011b3d6ce9b396c95b1e6c75b196ba9ae66b25ac800000000001a6f68180000000000000000000000000001a78606400000000000000000
def timesNode238_241 (i : ℕ) : ℕ := if i < 7648 then 0x1b826e01b7d6d85b406bb5ad96ad1aac6a81a7e699da576939a496909a2467f59dc671d9c466dd8c3 else timesNode239_241 i
def timesNode242_244 (i : ℕ) : ℕ := if i < 7776 then 0x1a71000000000000000000000000000000000005f6800000000000000000000000000000000000000 else 0x1a7b69440000000000000000000000000001a9d60a40000000000000000000000000000000
def timesNode241_244 (i : ℕ) : ℕ := if i < 7744 then 0x1b4d000000000000006e0db7a6dd5b726d898da6d65b586d4db43 else timesNode242_244 i
def timesNode238_244 (i : ℕ) : ℕ := if i < 7712 then timesNode238_241 i else timesNode241_244 i
def timesNode233_244 (i : ℕ) : ℕ := if i < 7616 then timesNode233_238 i else timesNode238_244 i
def timesNode223_244 (i : ℕ) : ℕ := if i < 7456 then timesNode223_233 i else timesNode233_244 i
def timesNode203_244 (i : ℕ) : ℕ := if i < 7136 then timesNode203_223 i else timesNode223_244 i
def timesNode163_244 (i : ℕ) : ℕ := if i < 6496 then timesNode163_203 i else timesNode203_244 i
def timesNode244_246 (i : ℕ) : ℕ := if i < 7840 then 0x1b52000000000000000000000000000000019000000000000000020180000000000 else 0x6dc5b6f6d5da736c91b216bf5af16b95aa96b49a916a019b45fb996865758cc60f982c00000000000000000000000000000000000
def timesNode247_249 (i : ℕ) : ℕ := if i < 7936 then 0x1951000000000000002020000000000000000000000000 else 0x1a7500000006dddb506a95aa20000000000000060ec0006cf1b346cbdb2c0000000000000000000000000000000000000000000000000
def timesNode246_249 (i : ℕ) : ℕ := if i < 7904 then 0x1a946ae00000000000000000000000000001b746be0000000000000000000000000000000000000000000000 else timesNode247_249 i
def timesNode244_249 (i : ℕ) : ℕ := if i < 7872 then timesNode244_246 i else timesNode246_249 i
def timesNode249_251 (i : ℕ) : ℕ := if i < 8000 then 0x6c0800000000000000000000000000000000000000000000000000000000000 else 0x19bb00000000000000204400000000000000000000000000000000000000
def timesNode252_254 (i : ℕ) : ℕ := if i < 8096 then 0x6c3c000000000000000000000000000000000000000000000000000000000000001a960000000 else 0x240c8e923948ab229c84020e481e20648130000000000000000000000000000000000000000000000000
def timesNode251_254 (i : ℕ) : ℕ := if i < 8064 then 0x656800000000000000000000000000000000000000000000000000000000000000000000000000000000 else timesNode252_254 i
def timesNode249_254 (i : ℕ) : ℕ := if i < 8032 then timesNode249_251 i else timesNode251_254 i
def timesNode244_254 (i : ℕ) : ℕ := if i < 7968 then timesNode244_249 i else timesNode249_254 i
def timesNode254_256 (i : ℕ) : ℕ := if i < 8160 then 0x65940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x6d9800000000000000000000000000000000000000000000000000006c49b0d6bd5a9a6a39a8867b99e367519cc
def timesNode257_259 (i : ℕ) : ℕ := if i < 8256 then 0x68b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x6e28000000000000000000000000000000000000000000000000000000000000001b4700000000000000000000000000000000000
def timesNode256_259 (i : ℕ) : ℕ := if i < 8224 then 0x1b850000000000000025ac000000000000000000000000000000000000000000000000000000000000000000 else timesNode257_259 i
def timesNode254_259 (i : ℕ) : ℕ := if i < 8192 then timesNode254_256 i else timesNode256_259 i
def timesNode259_261 (i : ℕ) : ℕ := if i < 8320 then 0x25b400000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x0
def timesNode262_264 (i : ℕ) : ℕ := if i < 8416 then 0x25bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x0
def timesNode261_264 (i : ℕ) : ℕ := if i < 8384 then 0x1b49000000000000000000000000000000000006b340000000000 else timesNode262_264 i
def timesNode259_264 (i : ℕ) : ℕ := if i < 8352 then timesNode259_261 i else timesNode261_264 i
def timesNode254_264 (i : ℕ) : ℕ := if i < 8288 then timesNode254_259 i else timesNode259_264 i
def timesNode244_264 (i : ℕ) : ℕ := if i < 8128 then timesNode244_254 i else timesNode254_264 i
def timesNode264_266 (i : ℕ) : ℕ := if i < 8480 then 0x1b6a000000000000000000000000000000000006b3c000000000000000000000000 else 0x2790000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def timesNode267_269 (i : ℕ) : ℕ := if i < 8576 then 0x1b6c0000000000000000000000000000000000000000000001b046be9adf000000000000000000000 else 0x0
def timesNode266_269 (i : ℕ) : ℕ := if i < 8544 then 0x0 else timesNode267_269 i
def timesNode264_269 (i : ℕ) : ℕ := if i < 8512 then timesNode264_266 i else timesNode266_269 i
def timesNode269_271 (i : ℕ) : ℕ := if i < 8640 then 0x27980000000000 else 0x1b870000000000000000000000000000000000000000000000000000000000000000000000
def timesNode272_274 (i : ℕ) : ℕ := if i < 8736 then 0x27a0000000000000000000000000 else 0x0
def timesNode271_274 (i : ℕ) : ℕ := if i < 8704 then 0x0 else timesNode272_274 i
def timesNode269_274 (i : ℕ) : ℕ := if i < 8672 then timesNode269_271 i else timesNode271_274 i
def timesNode264_274 (i : ℕ) : ℕ := if i < 8608 then timesNode264_269 i else timesNode269_274 i
def timesNode274_276 (i : ℕ) : ℕ := if i < 8800 then 0x0 else 0x286400000000000000000000000000000000000000
def timesNode277_279 (i : ℕ) : ℕ := if i < 8896 then 0x0 else 0x29bc0000000000000000000000000000000000000000000000000000
def timesNode276_279 (i : ℕ) : ℕ := if i < 8864 then 0x0 else timesNode277_279 i
def timesNode274_279 (i : ℕ) : ℕ := if i < 8832 then timesNode274_276 i else timesNode276_279 i
def timesNode280_282 (i : ℕ) : ℕ := if i < 8992 then 0x0 else 0x29c4000000000000000000000000000000000000000000000000000000000000000000
def timesNode279_282 (i : ℕ) : ℕ := if i < 8960 then 0x0 else timesNode280_282 i
def timesNode283_285 (i : ℕ) : ℕ := if i < 9088 then 0x0 else 0x33a0ce432a8c6e310cc3b2ee4a822a00a7300000000000000000000000000000000000000000000000000000000000000000000000000000
def timesNode282_285 (i : ℕ) : ℕ := if i < 9056 then 0x0 else timesNode283_285 i
def timesNode279_285 (i : ℕ) : ℕ := if i < 9024 then timesNode279_282 i else timesNode282_285 i
def timesNode274_285 (i : ℕ) : ℕ := if i < 8928 then timesNode274_279 i else timesNode279_285 i
def timesNode264_285 (i : ℕ) : ℕ := if i < 8768 then timesNode264_274 i else timesNode274_285 i
def timesNode244_285 (i : ℕ) : ℕ := if i < 8448 then timesNode244_264 i else timesNode264_285 i
def timesNode285_287 (i : ℕ) : ℕ := if i < 9152 then 0x0 else 0x0
def timesNode288_290 (i : ℕ) : ℕ := if i < 9248 then 0x0 else 0x0
def timesNode287_290 (i : ℕ) : ℕ := if i < 9216 then 0x38040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else timesNode288_290 i
def timesNode285_290 (i : ℕ) : ℕ := if i < 9184 then timesNode285_287 i else timesNode287_290 i
def timesNode290_292 (i : ℕ) : ℕ := if i < 9312 then 0x380c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x0
def timesNode293_295 (i : ℕ) : ℕ := if i < 9408 then 0x0 else 0x3d340000000000
def timesNode292_295 (i : ℕ) : ℕ := if i < 9376 then 0x0 else timesNode293_295 i
def timesNode290_295 (i : ℕ) : ℕ := if i < 9344 then timesNode290_292 i else timesNode292_295 i
def timesNode285_295 (i : ℕ) : ℕ := if i < 9280 then timesNode285_290 i else timesNode290_295 i
def timesNode295_297 (i : ℕ) : ℕ := if i < 9472 then 0x0 else 0x0
def timesNode298_300 (i : ℕ) : ℕ := if i < 9568 then 0x0 else 0x0
def timesNode297_300 (i : ℕ) : ℕ := if i < 9536 then 0x3d3c000000000000000000000000 else timesNode298_300 i
def timesNode295_300 (i : ℕ) : ℕ := if i < 9504 then timesNode295_297 i else timesNode297_300 i
def timesNode300_302 (i : ℕ) : ℕ := if i < 9632 then 0x3d4400000000000000000000000000000000000000 else 0x0
def timesNode303_305 (i : ℕ) : ℕ := if i < 9728 then 0x3d4c0000000000000000000000000000000000000000000000000000 else 0x0
def timesNode302_305 (i : ℕ) : ℕ := if i < 9696 then 0x0 else timesNode303_305 i
def timesNode300_305 (i : ℕ) : ℕ := if i < 9664 then timesNode300_302 i else timesNode302_305 i
def timesNode295_305 (i : ℕ) : ℕ := if i < 9600 then timesNode295_300 i else timesNode300_305 i
def timesNode285_305 (i : ℕ) : ℕ := if i < 9440 then timesNode285_295 i else timesNode295_305 i
def timesNode305_307 (i : ℕ) : ℕ := if i < 9792 then 0x0 else 0x3d54000000000000000000000000000000000000000000000000000000000000000000
def timesNode308_310 (i : ℕ) : ℕ := if i < 9888 then 0x0 else 0x3d5c00000000000000000000000000000000000000000000000000000000000000000000000000000000
def timesNode307_310 (i : ℕ) : ℕ := if i < 9856 then 0x0 else timesNode308_310 i
def timesNode305_310 (i : ℕ) : ℕ := if i < 9824 then timesNode305_307 i else timesNode307_310 i
def timesNode310_312 (i : ℕ) : ℕ := if i < 9952 then 0x0 else 0x0
def timesNode313_315 (i : ℕ) : ℕ := if i < 10048 then 0x0 else 0x0
def timesNode312_315 (i : ℕ) : ℕ := if i < 10016 then 0x3d640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else timesNode313_315 i
def timesNode310_315 (i : ℕ) : ℕ := if i < 9984 then timesNode310_312 i else timesNode312_315 i
def timesNode305_315 (i : ℕ) : ℕ := if i < 9920 then timesNode305_310 i else timesNode310_315 i
def timesNode315_317 (i : ℕ) : ℕ := if i < 10112 then 0x3fc4f5b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x51553404cd124d427d05c3fecff7
def timesNode318_320 (i : ℕ) : ℕ := if i < 10208 then 0x0 else 0x518c0000000000
def timesNode317_320 (i : ℕ) : ℕ := if i < 10176 then 0x0 else timesNode318_320 i
def timesNode315_320 (i : ℕ) : ℕ := if i < 10144 then timesNode315_317 i else timesNode317_320 i
def timesNode321_323 (i : ℕ) : ℕ := if i < 10304 then 0x0 else 0x579c000000000000000000000000
def timesNode320_323 (i : ℕ) : ℕ := if i < 10272 then 0x0 else timesNode321_323 i
def timesNode324_326 (i : ℕ) : ℕ := if i < 10400 then 0x0 else 0x5e9c00000000000000000000000000000000000000
def timesNode323_326 (i : ℕ) : ℕ := if i < 10368 then 0x0 else timesNode324_326 i
def timesNode320_326 (i : ℕ) : ℕ := if i < 10336 then timesNode320_323 i else timesNode323_326 i
def timesNode315_326 (i : ℕ) : ℕ := if i < 10240 then timesNode315_320 i else timesNode320_326 i
def timesNode305_326 (i : ℕ) : ℕ := if i < 10080 then timesNode305_315 i else timesNode315_326 i
def timesNode285_326 (i : ℕ) : ℕ := if i < 9760 then timesNode285_305 i else timesNode305_326 i
def timesNode244_326 (i : ℕ) : ℕ := if i < 9120 then timesNode244_285 i else timesNode285_326 i
def timesNode163_326 (i : ℕ) : ℕ := if i < 7808 then timesNode163_244 i else timesNode244_326 i
def timesNode0_326 (i : ℕ) : ℕ := if i < 5216 then timesNode0_163 i else timesNode163_326 i
def times (i : ℕ) : ℕ := (timesNode0_326 i >>> (14*(i%32))) % 16384
def predsNode1_3 (i : ℕ) : ℕ := if i < 64 then 0x150030039000000000dc000001400f0060032000002f000000000b402b000000000a4027000000000940230000000008401f0000000 else 0x16805e0140053015403f0134054015c056010803d010c051013c00000e80360088000012401600f00240000000011004100cc04000e0000
def predsNode0_3 (i : ℕ) : ℕ := if i < 32 then 0x74017006c000006400000000000048014004c0080034009004400e00000000000000002c00a0000006001c004000c00000000000000000 else predsNode1_3 i
def predsNode4_6 (i : ℕ) : ℕ := if i < 160 then 0x9201c4031013800002340780194070024c0590000000022007a00c002a000008b000008600d006801ec0620118074017407f01f4060 else 0x2100b302e40ae02e801a0000098027000002bc04702c801e02c008a02a00a4025c0aa00000000000091019809400000a202780a00000000
def predsNode3_6 (i : ℕ) : ℕ := if i < 128 then 0x1dc05200b800001e406a01c802c004005f01700000000069012806b00f806c00000000000063019c06400a004b0160020018405b0000000 else predsNode4_6 i
def predsNode0_6 (i : ℕ) : ℕ := if i < 96 then predsNode0_3 i else predsNode3_6 i
def predsNode7_9 (i : ℕ) : ℕ := if i < 256 then 0x3f40d603980ed03400f903500bc000000002f809902dc08903b8048033009002f40d7030c0c801d4000027c0e401300a6038400003740c7 else 0x40c11803a011a03c0083045c095000000003d00c603d802600000ef03c810904200d503380a303f80f102d40f300d400003ac0dc03f00cb
def predsNode6_9 (i : ℕ) : ℕ := if i < 224 then 0x36c0a700000c203340da01bc08c00000d200000cf02c40d102000c002fc08101d80c403040a501b8000031404502ec07300ec08702d001c else predsNode7_9 i
def predsNode9_11 (i : ℕ) : ℕ := if i < 320 then 0x3a413904e800000000c9000010704d4134026c00004b81150438116046412c04280b80000111049c000000000004040e7048410d034c10b else 0x50010f000015404cc1420364000048014802b4000050406d03d414702d8129047814a04c411404f0146051012a048c1220430082021411b
def predsNode11_13 (i : ℕ) : ℕ := if i < 384 then 0x5f010402a413e04f413f05dc08f054009a05d009d05c80f803880f70470102059816903fc0fa050c145038c15205880fb04c81260448130 else 0x1f019705b01930648151052415702b0167039417e062412f053018403b018c061c164062c18206180ca05b8165058415c05c0100047415e
def predsNode9_13 (i : ℕ) : ℕ := if i < 352 then predsNode9_11 i else predsNode11_13 i
def predsNode6_13 (i : ℕ) : ℕ := if i < 288 then predsNode6_9 i else predsNode9_13 i
def predsNode0_13 (i : ℕ) : ℕ := if i < 192 then predsNode0_6 i else predsNode6_13 i
def predsNode14_16 (i : ℕ) : ℕ := if i < 480 then 0x764191074415f0554183064018805a816004a0000073c19e066815a06d815b0558198000014e02841c607141a204ac17a023817803781bb else 0x6dc1fc07e41a807e81d600001c9041800007b4179056017507bc1af06a41cb069c15d07a41c105cc00006841c00760096062800007741d7
def predsNode13_16 (i : ℕ) : ℕ := if i < 448 then 0x6341b5037c1ab06c81a40534137041417f06501b0065413b06b01ae058c0ea06a819d054c12d04901a004401a50360000063c14b044c16f else predsNode14_16 i
def predsNode16_18 (i : ℕ) : ℕ := if i < 544 then 0x1bd06f01b1066c1d2076821506b419c081c1e708301e808341dc074c2090798138053c1fb074020607501b305f420406e81e105ec1d5 else 0x8c4236082c22b080c0e006d01ec07c018008081f20804205086c1b808b4199056420807b81f1000021d085c1810888218088421c084820f
def predsNode18_20 (i : ℕ) : ℕ := if i < 608 then 0x974238096011f0838171068c1f8084c1f3067c21a08f024208b82240938210092c22908a022c091c1df08e41eb07901c2049422707801e5 else 0x9d02480934232091422309302600898241098c1ff09cc271096c18e09b026808a824a0988266000023d099c25408c0234098424908dc253
def predsNode16_20 (i : ℕ) : ℕ := if i < 576 then predsNode16_18 i else predsNode18_20 i
def predsNode13_20 (i : ℕ) : ℕ := if i < 512 then predsNode13_16 i else predsNode16_20 i
def predsNode21_23 (i : ℕ) : ℕ := if i < 704 then 0x8ec23e07f817607dc2460a041e209f029e0a701a60a742b0078c27b0a8026b000024305ac1850a2c2a60a881f60a8c299095c28d0880288 else 0x8281be0b6c1db0af025c0b381c40b5c2c70a442850b2828c06582bf0af82560b2c2c908442b50a6c2500adc2c10b0c21e07d427e0a1c2b8
def predsNode20_23 (i : ℕ) : ℕ := if i < 672 then 0xa402950a4c29708001ca0944233089426509bc292095425209b826d09c026407a81c70a0c1fd0a241cc0a1021609e816809e027209e4000 else predsNode21_23 i
def predsNode23_25 (i : ℕ) : ℕ := if i < 768 then 0xbf42c80aa02c40be82b30a582b20a682400bac2aa0bc41360bbc21f01f82e50aa42e80ac429809d42190b8c2d30b542d009782dc09f4000 else 0xc683110af40ab0a842e10c3c2f009683010c541c80c343060ab83070c30259070c3040bb82e60c142b90b682a40c0c3020bc8300097c2a7
def predsNode25_27 (i : ℕ) : ℕ := if i < 832 then 0xa3833c0cec3280cc433a0cdc32a0cd03360cb43170c503300b7c3210c4c2d908fc32c0ca41b90c9c3160c8031f08d428a0c282f409fc2f5 else 0xd7035e0d2c35b0d6434f0ce43580d543470c903540d4432e0cac3500d303460c6034a0d243350d203450d0c3380d0833e0cf433f0c38309
def predsNode23_27 (i : ℕ) : ℕ := if i < 800 then predsNode23_25 i else predsNode25_27 i
def predsNode20_27 (i : ℕ) : ℕ := if i < 736 then predsNode20_23 i else predsNode23_27 i
def predsNode13_27 (i : ℕ) : ℕ := if i < 640 then predsNode13_20 i else predsNode20_27 i
def predsNode0_27 (i : ℕ) : ℕ := if i < 416 then predsNode0_13 i else predsNode13_27 i
def predsNode28_30 (i : ℕ) : ℕ := if i < 928 then 0xe4438f0e3839c0e6437f0df03980e543930e483900e2037b0e2c3830e3438a0e1838c0e1c3850e083800e103810dd03780df836e0ddc37d else 0xed43be0e9c3bb0ee03ba0e7c3b40ed83b20ecc3af0ec039e0e983ad0eac3a10ea83a20e503a80e8c3a40e943960e6c39d0e803970e68389
def predsNode27_30 (i : ℕ) : ℕ := if i < 896 then 0xdc436b0d3437a0da83670de43760d983700dd43720dcc3630db436f0d8835f0d8436c0da435a0d5c3680d943560d4c3640d8034e0d4835d else predsNode28_30 i
def predsNode30_32 (i : ℕ) : ℕ := if i < 992 then 0xf643dc0f743cc0f5c3da0f603ac0f443b70f483cf0f4c3c90f403ce0f103c60f343b10f1c3c10f003c80f0c3c20ef43a90efc3ae0ee43bc else 0xfe03e80ff03f70f803e50c8c1ce0fd43f60fbc3db0fb03f10fac3d40f583ee0fa83e90f543e20f9c3cb0f903e60f8c3e10f283de0f7c3c5
def predsNode32_34 (i : ℕ) : ℕ := if i < 1056 then 0xfe81bf106c41310044170fec4110fe44161034404103040510383100ad84000fc840a0fcc3f010244060fd03ff10084030fb43fe0ff4326 else 0xb5029f0b342f70c882d60d0042e10c043407782ed10c41cd10bc2d80cbc3320a0822f109c42810944071070422102041a0b802d21078412
def predsNode30_34 (i : ℕ) : ℕ := if i < 1024 then predsNode30_32 i else predsNode32_34 i
def predsNode27_34 (i : ℕ) : ℕ := if i < 960 then predsNode27_30 i else predsNode30_34 i
def predsNode35_37 (i : ℕ) : ℕ := if i < 1152 then 0x11582c011e847911c046b11d8466118045511c4472119c41411a446a11b840b10842690bf82bb119442b10a4426119042c0c784571064423 else 0x111044b124c4430bfc49711302ac0b7426a1134450124430b0a502f9117443d08504330ba4458120c333106047e11f446811fc48111d4463
def predsNode34_37 (i : ℕ) : ℕ := if i < 1120 then 0x11504520c4845109d82d109102ab08e842a0d10410103c41d10c844f111c2ea112043510d84410c7030811142b40b1443810dc43c0b182ba else predsNode35_37 i
def predsNode37_39 (i : ℕ) : ℕ := if i < 1216 then 0x126831d129031b123444e12bc4b10c64488121c4b211e046f12084aa12244a8129c4240bcc42d1228462122c47c117c43a12584950a3c45b else 0x13084b4114c49e12f444a128449f123c449126c2e7134c49813344b512144b807d04cb13284c913204c713184c513104c312184b612104ae
def predsNode39_41 (i : ℕ) : ℕ := if i < 1280 then 0x13944f712b44d413844e610544bc13a04e413bc4ee13a84d612fc4d50c944ec127449413a449213684dc12dc4b913784cc134048013384d2 else 0x11dc51a14544ab14644d11458508133c41f142450113884fc14184c113d84a5117850c142c4f412e850514104f913e0502139c47b14004ff
def predsNode37_41 (i : ℕ) : ℕ := if i < 1248 then predsNode37_39 i else predsNode39_41 i
def predsNode34_41 (i : ℕ) : ℕ := if i < 1184 then predsNode34_37 i else predsNode37_41 i
def predsNode27_41 (i : ℕ) : ℕ := if i < 1088 then predsNode27_34 i else predsNode34_41 i
def predsNode42_44 (i : ℕ) : ℕ := if i < 1376 then 0x154852c14c44be05b454f14f854d153055311cc517152c52514dc53815005441184542150c53914f452314d84c010f82cc14fc52915044b3 else 0x116857d15b457b158856e155454a15cc57215c45031544558155056612c052f15b056b15a856415a045c158c52d15204e31570561154055b
def predsNode41_44 (i : ℕ) : ℕ := if i < 1344 then 0x145052e14e851111b44ac1428522137c512148450f13c84f511b04f30be04fd14a851d14a02e2144c526149c524146c51c13e84e0147c51e else predsNode42_44 i
def predsNode44_46 (i : ℕ) : ℕ := if i < 1440 then 0x166854e11d04dd093c58816305751558593155c567163c58615d04fb162c58a110043b161c55a157c341116458115e857912304f0128857f else 0x16145b516e054916b05b7164858216d05ad16605ab16b859f156459d0bf028616a859916785a11680520169059115e057715d85601650580
def predsNode46_48 (i : ℕ) : ℕ := if i < 1504 then 0x17605da17645c5175c5d617385cd16f05a91750595168851816bc5be165c5a8171c5c616d85a3170c5c116585a616945b216cc5ba169c5bb else 0x17f85fd0a005fb16fc5e917105cf17c05f317985c817405c017b85ef17545ca17845e517905d309dc5d116405cc17705db178c5e217085bd
def predsNode44_48 (i : ℕ) : ℕ := if i < 1472 then predsNode44_46 i else predsNode46_48 i
def predsNode41_48 (i : ℕ) : ℕ := if i < 1408 then predsNode41_44 i else predsNode44_48 i
def predsNode49_51 (i : ℕ) : ℕ := if i < 1600 then 0x185c63918ec61415bc63817b052b189062918a061918cc62e182461618805df1860604186c62212982f61898613187054517e45f418545f6 else 0x14cc4d714ec499192865118c864f19485fa18684bb12382ec193862319304fe18d864418b457e192057c18f8631190c6421904634190062c
def predsNode48_51 (i : ℕ) : ℕ := if i < 1568 then 0x1818530160c4db18485f817c460b18285f518205e0159459c184060018385fc18045cb179c5e8181c5dd18145de17dc5c917b44a9166c5ff else predsNode49_51 i
def predsNode51_53 (i : ℕ) : ℕ := if i < 1664 then 0x199455d124065e18742c219d863f195844219a866f1940671196862119b85f218ac66215182a51960635183060d18c05351364534111861e else 0x1a6c6841a645701a3c68e1a546911a1c69419d06571918666196c688180c67b1a306271a142de19e06751a0462f196467a1934668199c670
def predsNode53_55 (i : ℕ) : ℕ := if i < 1728 then 0x19fc4ed19845b01ae861f1ae06371ad85841ad068d1a805691a286691ab46831aac6a719146921a7c6721a886971a906471a4c63a1a60686 else 0x14c863c19706cf1b406cd1b306c71b486cb1aa86b01b186c91b206bd1b384eb1af06251ac86c31b106c51ab069a1abc6731b086821aa4510
def predsNode51_55 (i : ℕ) : ℕ := if i < 1696 then predsNode51_53 i else predsNode53_55 i
def predsNode48_55 (i : ℕ) : ℕ := if i < 1632 then predsNode48_51 i else predsNode51_55 i
def predsNode41_55 (i : ℕ) : ℕ := if i < 1536 then predsNode41_48 i else predsNode48_55 i
def predsNode27_55 (i : ℕ) : ℕ := if i < 1312 then predsNode27_41 i else predsNode41_55 i
def predsNode0_55 (i : ℕ) : ℕ := if i < 864 then predsNode0_27 i else predsNode27_55 i
def predsNode56_58 (i : ℕ) : ℕ := if i < 1824 then 0x1c306900bec71b1c687191c607171b447151c4871119e46fa1bf47091b6c6e61ba07021be06f014f06fc1ab86e71bf82af1b786b11c046d5 else 0x1c944391ce47141c3c72c197c72a1c9c7261acc7041cbc6491c4c6f91b607241c007201a7449c1ca07161c886df1b686e91c3870a1c746d3
def predsNode55_58 (i : ℕ) : ℕ := if i < 1792 then 0x1bfc6a51b506e51bc465d1b886d71b286f41bd466319f46e013606ec1bac6ea19504a31b906d91a786a31aa06d61a586dd1b7068b1a9850e else predsNode56_58 i
def predsNode59_61 (i : ℕ) : ℕ := if i < 1920 then 0x1c0c76f1da074a1d587771db87461d4c7731dc87711db076b1cd873c1d8874c1ce0769151c7541d3c7661d947641d3874b1b8c7601d7475c else 0x1e7c79c1e287991e6078c1c2c7861e5c7941e387471e4c7901cb87071e3c7891e3477d1dfc7801e1c7881d647311d7c75e19b477b1cf4779
def predsNode58_61 (i : ℕ) : ℕ := if i < 1888 then 0x1cdc75a1d607481ccc7431d5c7441d0474d163866c1d4873f1cf864b1cc86fb1cd46891d247401c847301d147421bbc7341c3472d1c20706 else predsNode59_61 i
def predsNode55_61 (i : ℕ) : ℕ := if i < 1856 then predsNode55_58 i else predsNode58_61 i
def predsNode62_64 (i : ℕ) : ℕ := if i < 2016 then 0x1d407a81e947cf1ed47da1f587d01f047be1f547d21f307ba1f447ce1f2c7c01f347c21ef47b91ebc7ac1d8c7741e0c7671e047701efc7a3 else 0x1fa463d19807ed1d447c41f147f31fd47f01f787db1d847f21f0c7dc1e145eb1d547eb1f8c7e61f9475b1cec73a1f887e11f807c71f187ae
def predsNode61_64 (i : ℕ) : ℕ := if i < 1984 then 0x1ed87bc1ec079e1eec7b81ec479d1edc7b41e587b21ecc7a11e5479a1e9079b1c147a61e087a91dd876d1df87101dd478b1e887921e447a0 else predsNode62_64 i
def predsNode64_66 (i : ℕ) : ℕ := if i < 2080 then 0x1f288162064801202c7ef20548131fe880f1bb881414348111b848081ff08001de87f91f647f71ffc7ee2018784201080320087781ff47ea else 0x20e47a720ec7df2060835195481e20d87e420747ab1ea87c80b3c82e20307f4203482620a8825208882820908211f507d71fe08201fd87d3
def predsNode66_68 (i : ℕ) : ℕ := if i < 2144 then 0x209c85c217485920c08522140851214c84c212481020c484f1f7484e21347f120a484b20ac84a1f6082320f083e1f247ad203883316c481a else 0x21f482f215087a21d086b21e487321c4872219485f219086d21a486821bc85b21b086a2160860219c85a2184866218c82c20b48622178857
def predsNode64_68 (i : ℕ) : ℕ := if i < 2112 then predsNode64_66 i else predsNode66_68 i
def predsNode61_68 (i : ℕ) : ℕ := if i < 2048 then predsNode61_64 i else predsNode64_68 i
def predsNode55_68 (i : ℕ) : ℕ := if i < 1952 then predsNode55_61 i else predsNode61_68 i
def predsNode69_71 (i : ℕ) : ℕ := if i < 2240 then 0x22f883f21148a322e8838211c832227c892227889522cc89422108a922988431bdc6bf19f88a7222c7fb2048840228081720f489b226889c else 0x22f48da235c8c422908ca22948bf230084423088c323408b523388c822e08c6221c8cc22608a1211888a22248a222748b222f08b022c48aa
def predsNode68_71 (i : ℕ) : ℕ := if i < 2208 then 0x1da888822648962230848221889721f08912240893221488e21ec88d223c86e21c0875215883421f8882220c87721e0876215488121fc880 else predsNode69_71 i
def predsNode71_73 (i : ℕ) : ℕ := if i < 2304 then 0x23908f923d88f0233c8f823b88f522dc8f423c88f122d88d323448d423bc8d223148df236c8af22a08e523048e321088ab235481c23808dd else 0x24688e2246091723f491424348d924588fe23fc8fc23cc8fb23e88e1241890b233490a23788c7232c8e824148dc22ec90123a88e923b0837
def predsNode73_75 (i : ℕ) : ℕ := if i < 2368 then 0x249892924c42e424e893924e093724d893524ac9242454930248492d247c92522d0927243091e2474928246c92024008f724488d8240890f else 0x254c9502500956255c954251893324209552444919252c8eb2488923241c611253093d24f094924d093b23b491024c8913250492c24bc93e
def predsNode71_75 (i : ℕ) : ℕ := if i < 2336 then predsNode71_73 i else predsNode73_75 i
def predsNode68_75 (i : ℕ) : ℕ := if i < 2272 then predsNode68_71 i else predsNode71_75 i
def predsNode76_78 (i : ℕ) : ℕ := if i < 2464 then 0x266094d2538976261490e261c994232498f25e897c26448e726249862638981262c92e254897f25dc97924fc984260c94a24a8980247097e else 0x26a09b823589bb26dc9ad26a49a3264897d17a89b3267c99e25649ac26bc9452694943250898d2668999267099d26409a2258498226285b9
def predsNode75_78 (i : ℕ) : ℕ := if i < 2432 then 0x25ec97825a895d22e49752588909256894425cc96925c8967252081b22b096d20e896b24109032590963254495c256095f257895b2580947 else predsNode76_78 i
def predsNode78_80 (i : ℕ) : ℕ := if i < 2528 then 0x27489c027409db26fc9cd272c9b527249d126b89c126c49c7273c9c526309ce27189c826ac9b4268099726e49aa26e898826c89be25949bd else 0x26909f327709dd27b89ef27b0968202860227889c227549d727789bc253c9ed27689ca271099325c4841279881f27908e625bc58d2658995
def predsNode80_82 (i : ℕ) : ℕ := if i < 2592 then 0x1bcc9f72804a1527ac9f81b009e827d0a092838a0a27f4a0d280ca0227649fa2750a0428149cc2760a0827809ff269c9a627f89df27f09fb else 0x2870a2f28e8a34289ca3228d4a162818a262894a2c28aca2a2784a1127d8a182850a0f28a4a0c284ca17281ca002890a2228489b02874974
def predsNode78_82 (i : ℕ) : ℕ := if i < 2560 then predsNode78_80 i else predsNode80_82 i
def predsNode75_82 (i : ℕ) : ℕ := if i < 2496 then predsNode75_78 i else predsNode78_82 i
def predsNode68_82 (i : ℕ) : ℕ := if i < 2400 then predsNode68_75 i else predsNode75_82 i
def predsNode55_82 (i : ℕ) : ℕ := if i < 2176 then predsNode55_68 i else predsNode68_82 i
def predsNode83_85 (i : ℕ) : ℕ := if i < 2688 then 0x29cca1f29b4a5f2994a7929549f225989f519906be1bd8a711b04a6f22b4a1927c0a30278ca5e2974a48293ca3828c4a5728f0a5c2928a5a else 0x299ca282a50a8b29a8a8a2a54a9029fca8e2990a68294ca462a44a622758a6c2a1ca7b29a4a632984a862998a7c2958a7a141ca752a00a1b
def predsNode82_85 (i : ℕ) : ℕ := if i < 2656 then 0x29009a12878a5028f4a542914a2113c4a102924a522944a2d293099b2934a2e292c9d328dca23282ca36291ca4128e4a3327c49b628eca3e else predsNode83_85 i
def predsNode85_87 (i : ℕ) : ℕ := if i < 2752 then 0x2ac8abd2ad8aac2ae4ab12adca9d2a70a892938a922abcaae2ab4aa02aacaaa1748aa82a58a9a2a94a432a8ca8d2a84a992a60a9728fca85 else 0x2b74a7d2b0cada2accacd2b3c66b2b28ac72af8ab52a78ac62afca9b2a7cacc2a90aa62b0867c2b00aa7296caa22af0ab82ae8ab02ad0a8f
def predsNode87_89 (i : ℕ) : ℕ := if i < 2816 then 0x2b58afe2b9c60f2908aed2b98ae52b90af52bacabb2b10ad02b48a782b88a6b2b5caec2ba4ad32b14ad12b20ad52b8caa92b6cae02b04ade else 0x2c70b192c60a6e2c68b0e2bf0afb2be8b122bbcaf727e4b042960b0d2bfcaea2a20af82c18b082bd8ac92a30a932bc89c329dcacb2b60ad4
def predsNode85_89 (i : ℕ) : ℕ := if i < 2784 then predsNode85_87 i else predsNode87_89 i
def predsNode82_89 (i : ℕ) : ℕ := if i < 2720 then predsNode82_85 i else predsNode85_89 i
def predsNode90_92 (i : ℕ) : ℕ := if i < 2912 then 0x2cf8b5e2d6cb5c2d64b562d60b392ce0b522d38b502cd0b402d3cb4c2cd4b442cecb422cbcb052ca0b271ad4b022ca8b3a2cfcb232cf4aee else 0x2df4b7b2dacb7c2dc8b632d44b5a2dccb482d1cb702d14b572db8b552d18b692db4b6c2d7cb5d2d50b682d0cb652d90b622d84b602d4cb41
def predsNode89_92 (i : ℕ) : ℕ := if i < 2880 then 0x2c88b3c2bd0b302cdcb362cccb012c1cb322cc4ae82c90b2e2cb4b0b2c00b0c2bccb0f2c98b162c24b142b70b202c6cb112c54b1f2c28b1d else predsNode90_92 i
def predsNode92_94 (i : ℕ) : ℕ := if i < 2976 then 0x2d9cb842e6cb2c2e60b922964ace2d24b942dfcb892e4cb902da8b7a2e3cb8c2e20b6f2e2cb8a2e00b7e2dd4a44194cb762e04b792c40b66 else 0x2eacbb22ed0bbc2e84b8729d8a822d28a7e2b7cb9c2ec4baa2e9cbb02e5cb952e44ba92e94b9e2e88ba42e8cb8d2dd0b9f2e80b782e38b96
def predsNode94_96 (i : ℕ) : ℕ := if i < 3040 then 0x2f5cbd42c84bcf2f14bd52ea0bd62e0cbd32f38bc32eb4bc72eb8bbb2ed8bcc2f10b9d2ed4bc62ca46772e14bac2eccbc22ef4baf2f04bbe else 0x2fd0bea2fccbf72ee0bf82f88bde2f94bd12c5cbef2fc4bdb2f00bf02f9cbee2f68bcd2e98be02fa0bd22f8cbe62f70be42efcbcb2f7cb82
def predsNode92_96 (i : ℕ) : ℕ := if i < 3008 then predsNode92_94 i else predsNode94_96 i
def predsNode89_96 (i : ℕ) : ℕ := if i < 2944 then predsNode89_92 i else predsNode92_96 i
def predsNode82_96 (i : ℕ) : ℕ := if i < 2848 then predsNode82_89 i else predsNode89_96 i
def predsNode97_99 (i : ℕ) : ℕ := if i < 3136 then 0x3080b2b3078c271a00bb93094c2430dcc343084c2e305cc152f40c18308cc2c30b4c282ffcc092fe4c0f2ff8bca2c4cc14304cc223038c12 else 0x30e0c2b3130c5a3154c54314cc573158c3e30d4c481624c463114c262be4c4b30c8c3f30a8b1e311cc3930ccbf630c4b4b29c8c3b302cc19
def predsNode96_99 (i : ℕ) : ℕ := if i < 3104 then 0x3074b25306cc1a2b84c023040bf53058c0d2f64c0c2ff0bfb3044c002fb4c0a3018c012ff4af0301cc042bf4bdd3014be92fe8be12facbf2 else predsNode97_99 i
def predsNode99_101 (i : ℕ) : ℕ := if i < 3200 then 0x2e64c6a31e8c6b31c4c3031ccc5031d8c403104c583164c69316cc642e688ae310cc4a30f4c42319cc663188c49318cc3a3184c5c3138c5d else 0x3178bb7326cc9a3224c65322cc983248c5f1adcc8f3240c8631d0c853210c8331d4c70321cc7f31eca603144c7931f0c3631dcc2930bcc52
def predsNode101_103 (i : ℕ) : ℕ := if i < 3264 then 0x32f8cb732f0cbb32e0cb13258bc832d8bec32c0caf31f4ca83290c1f3280ca33298c933270bba31b8c803294c8831a0c6c31b4c4f3230c4d else 0x3204cd82b64c953344c1c335cccb329ccae3338c99325ccc43244ccf32b4cc03274c7e3288cb332c8c783228bd83308cc13278cbf32e8cb9
def predsNode99_103 (i : ℕ) : ℕ := if i < 3232 then predsNode99_101 i else predsNode101_103 i
def predsNode96_103 (i : ℕ) : ℕ := if i < 3168 then predsNode96_99 i else predsNode99_103 i
def predsNode104_106 (i : ℕ) : ℕ := if i < 3360 then 0x33dcd133468d0f3434d15345cd163428d0c342ccfe3448d083424ca13414cf33354cf13250d023320d0733e8cfd331ccee33d8c723358ce0 else 0x334cd3734f0d3a34d8d263494d2d34b8d34349cd0034c8d1f3450cf834a0cff3478d22346cd213318cc53440cdb300ccfb3398ca93464b4d
def predsNode103_106 (i : ℕ) : ℕ := if i < 3328 then 0x339cced33c8cf932f4cf43324cf0330ccda33bccdf3330cd23384c823370cd932d0cd02bc4c4433a4a743390cca327cc6f32a8bc93374c60 else predsNode104_106 i
def predsNode106_108 (i : ℕ) : ℕ := if i < 3424 then 0x33f0d44354cd4b34d4d1d34e0d2c3460cac348cd413528d4c33b069c34a4d303444d4234e4cd434f4d333438b713514d3b3480d313500d3e else 0x3490d5635b8cde35b0d673538d77350cd5f3578d6235c8d553020d3f35a0d6932d4b8635a8d2a3540d643418d4f34bcd5d3584c8e34acd4d
def predsNode108_110 (i : ℕ) : ℕ := if i < 3488 then 0x3618d963610d6f35f8d6d35f0d7935c0d8e35d8d8f3570d66361cd833620d753550d0435fcd5b3568d853470d6535d0d63351cd8135ccd7b else 0x36e8db93388db73670db03668d6b35e8db33698dac36acd9d36a4ccd2c0cda53548d8c367cd923650d903520da435c4da33628d933560d95
def predsNode106_110 (i : ℕ) : ℕ := if i < 3456 then predsNode106_108 i else predsNode108_110 i
def predsNode103_110 (i : ℕ) : ℕ := if i < 3392 then predsNode103_106 i else predsNode106_110 i
def predsNode96_110 (i : ℕ) : ℕ := if i < 3296 then predsNode96_103 i else predsNode103_110 i
def predsNode82_110 (i : ℕ) : ℕ := if i < 3072 then predsNode82_96 i else predsNode96_110 i
def predsNode55_110 (i : ℕ) : ℕ := if i < 2624 then predsNode55_82 i else predsNode82_110 i
def predsNode0_110 (i : ℕ) : ℕ := if i < 1760 then predsNode0_55 i else predsNode55_110 i
def predsNode111_113 (i : ℕ) : ℕ := if i < 3584 then 0x3704dc437c8deb37e4daa37c4df3365cddc37bcde237c0dea378cdda36a0ddb3608d4637a4ddf3790d9136c8dd435f4daf375cdc33624d9e else 0x384ce123844e15385ce1637ecde837d8e143840e0b3834da73838dc937f0de03730dfd3784ddd3634de63748df43234a812a0ce013394ce8
def predsNode110_113 (i : ℕ) : ℕ := if i < 3552 then 0x3680dd83684dd6372cdd93754dd136d4db43734d5936c4d5136f8dbd3708dbb3700d9936d8d8b340cda23404dc633d4ce336e0dad36f06b9 else predsNode111_113 i
def predsNode114_116 (i : ℕ) : ℕ := if i < 3680 then 0x3904e403924e3e3890e233930e45355ce0938a8e483740e4e3934e4a3660a841bc8dce38c8e47390cd493894e4438e8e3938ecdfe38f4e38 else 0x398ce6239f0e7939e8e2d38fce2b39b0e5d3580e463600e72371c6bb3948e5139986a13984dde39a4e5b383ce5f392ce5a38c4de73800de5
def predsNode113_116 (i : ℕ) : ℕ := if i < 3648 then 0x38dce3638d4e34381ce333868dfa38c0e2f38b8e2237d4e1b37e0e2c3880e1f37dce293878e273898e183884dbf3820e1d37b8ded37b0e19 else predsNode114_116 i
def predsNode110_116 (i : ℕ) : ℕ := if i < 3616 then predsNode110_113 i else predsNode113_116 i
def predsNode117_119 (i : ℕ) : ℕ := if i < 3776 then 0x3af0ea13ae8eb93ad0eae3acceb63aace9f3ad4eb13ac0ea53728e9c3ab4e8c3a68ea43aa8e993a58e933a74ea339e0e7b3a78e7d3a0ce89 else 0x3a54ed03ae0eda3b50ea93b5cea73958ecd3b38ea83b3ce9b3b20e763a50eca3990ebb3a3ce683b04ea03afcec43ab0ebe3b00eaf3adcebd
def predsNode116_119 (i : ℕ) : ℕ := if i < 3744 then 0x3a20e983a5ce60399ce5e3994e813a40e1c3a48d783a38e9139dce8d3954e5c39bce283a1ce0c39a8e823908e8638f0e80366cdff39d4e59 else predsNode117_119 i
def predsNode119_121 (i : ℕ) : ℕ := if i < 3840 then 0x3bb0ee33bc0eea3b74ee73be4eee3bccef23bc4eed3b6ced53b64ea63b98ec73b0ced23bacee83b24ec63b70ede3b08ecc3b2cec53b44edf else 0x3b88f0e3c64e6b3c68ee53c20f153bbcef83bf8f0c3c4cf123c00ed63bd4ee03b90f073c14e063a10f023c04f063ac8eff3720dc53a88ee1
def predsNode121_123 (i : ℕ) : ℕ := if i < 3904 then 0x3c9cf373bd0f103c44f393cd0f333cb4f303c78f323cbcefc3cb8f2c3c50f183c90f213c34efd36b8e573b60f173bdcef63ba4f1b3c7cf16 else 0x3960f0a3c24f1c3ca8f593d0cf573d58f553d50f533d48f513d40f4f33a8f4d33ace03374cf413d24efa3cf4f3f3cc4f353c2ce733c0cf25
def predsNode119_123 (i : ℕ) : ℕ := if i < 3872 then predsNode119_121 i else predsNode121_123 i
def predsNode116_123 (i : ℕ) : ℕ := if i < 3808 then predsNode116_119 i else predsNode119_123 i
def predsNode110_123 (i : ℕ) : ℕ := if i < 3712 then predsNode110_116 i else predsNode116_123 i
def predsNode124_126 (i : ℕ) : ℕ := if i < 4000 then 0x3e28f9e3e6cf9c3e50f973da8f8e3e08f963e4cf913da0f8b3e30f863e20f5e3d74f6e3e0cf853cd8f693c98f4b3de0f843e04f733dfcf7a else 0x3ef4fb73ea0fb63c74fb43ddcf7b3eccfa13eb8fad3eb0faf3828dcf3e74fa03ea8f9a3e64f983ea4fa53e8cfa23e48fa43e7cf893e54f8d
def predsNode123_126 (i : ℕ) : ℕ := if i < 3968 then 0x3df8f7d3dc4f6f3d8cf763dd4f6d3cecf3a3d00f743d9cf723d94f2b3db0f6b3d90efb3d28f623c8cf223d18f663d1cf453ce0f613d20f3c else predsNode124_126 i
def predsNode126_128 (i : ℕ) : ℕ := if i < 4064 then 0x3c80e8a3f54fb03efcfcc3f10fc23de4fcd3ed4e7f3ef8fd23f24fca3f0cf7c3dc0fcb3f14fbb3f1cfc83f04fab3ee0fba3ee4fa73e98fc0 else 0x39d0f5a3fe8e7e3d80ff73fd0fe23d10ff13d30e541080fef3d70f5b3ca4fdd3f4cfe33facfe13f64fdb3f68fd13e00fce3f5cf903f50fc6
def predsNode128_130 (i : ℕ) : ℕ := if i < 4128 then 0x40690063f610124044f283fa100d404d00f3fa4b773fb0fcf3a14fb13e1cfe4402900c4015009401d0043f9cfee400cfd03fa90024004fdc else 0x402cff23ffd0303fd501c3fe5028409d034408902540990083f9902e40a902c40acf42407901d3d7cff33f58e6d4080fed406d017408500e
def predsNode126_130 (i : ℕ) : ℕ := if i < 4096 then predsNode126_128 i else predsNode128_130 i
def predsNode123_130 (i : ℕ) : ℕ := if i < 4032 then predsNode123_126 i else predsNode126_130 i
def predsNode131_133 (i : ℕ) : ℕ := if i < 4224 then 0x40e9054416507241c506c411d03e41d507441b8ff041c106f41ad06a4051062410d046419503941350674191066415d05540d505f4160ff8 else 0x41e905c418107741f5093421108342490954251087421909139b9085420905b40c9015418d07e40fd06d3e3ce7139c107c40f10784169068
def predsNode130_133 (i : ℕ) : ℕ := if i < 4192 then 0x40b50454058ffc3fecffe41310444121056414d0514141052412d040407cf0f3f7cfde40dd0363b4d0234064f043fd904140ccfb240ed029 else predsNode131_133 i
def predsNode133_135 (i : ℕ) : ℕ := if i < 4288 then 0x42ad0bc413d0b242e50a042250b442a504241a508f42a908a42a108c4204ffd4124f3e40c503d42850a5427907b41cd0761c79096426509d else 0x42c10af42b90ad3f9509b42d908b435d0d6429909c43410a7430504e43190c53f810c0420105e423507f4060e8b430d0c23ef103842fce50
def predsNode135_137 (i : ℕ) : ℕ := if i < 4352 then 0x43d90e843d1090432d0ca43c10c843dd0dc436d09843c50e443550e5434d0e043850d8438d0e743990bd4339097428d0b7433d0be43350cc else 0x409110243690b542c511744550ba43e910d44310f243510f343b10e243f50ef43e50de43650d243ad0ea43a508844110f542890df440104a
def predsNode133_137 (i : ℕ) : ℕ := if i < 4320 then predsNode133_135 i else predsNode135_137 i
def predsNode130_137 (i : ℕ) : ℕ := if i < 4256 then predsNode130_133 i else predsNode133_137 i
def predsNode123_137 (i : ℕ) : ℕ := if i < 4160 then predsNode123_130 i else predsNode130_137 i
def predsNode110_137 (i : ℕ) : ℕ := if i < 3936 then predsNode110_123 i else predsNode123_137 i
def predsNode138_140 (i : ℕ) : ℕ := if i < 4448 then 0x453d15844f90fe44d513d444d129454112a442d14744411164375137453910144d911e447514342cc72b450113f44f113a44c90c9400071c else 0x43ed17444ed17345a9169431116d43b915345a116f456916b44d11574559167459915d4519145456d14b444916544cd12b4535161447115f
def predsNode137_140 (i : ℕ) : ℕ := if i < 4416 then 0x4425139441d11444b511b44b111140410f844a10ff44b9124448508e431d0d144951184499123449d0fc447d0ed446910644891194415108 else predsNode138_140 i
def predsNode140_142 (i : ℕ) : ℕ := if i < 4512 then 0x443d18d45dd194463917f465d18a45ed17d45f116c45e917945b915544c51304511178462115c45c9187461916446091714531154458d02f else 0x46551bd46851bb467d1b3468d1b546c918f44bd1a246c11ac44e11ae466d19a469119e4631192467118b45d516044291484645176464d189
def predsNode142_144 (i : ℕ) : ℕ := if i < 4576 then 0x4775198454918047551c245651b946b51af46591d246ad1aa473d1ce46651ca469d1b145791a847251c8471d1c647151c346111c146d11bf else 0x47891fa47f51fc47d910347411de47851ea47cd1b847351f247a11ec47b51db475d1e346a51b6474d1c447951df47591dc47511cb4605151
def predsNode140_144 (i : ℕ) : ℕ := if i < 4544 then predsNode140_142 i else predsNode142_144 i
def predsNode137_144 (i : ℕ) : ℕ := if i < 4480 then predsNode137_140 i else predsNode140_144 i
def predsNode145_147 (i : ℕ) : ℕ := if i < 4672 then 0x48f923848e522b48010ac4505237469923548b5233486d22e4891211489d22648b121d48a9222488521947e5220487d21e47d11f5483921c else 0x48ece53495525b48f1245482d24649511bc48fd24b48f522549411d148d11e7418509f1bb5240492123148a51c04829232482114241e523a
def predsNode144_147 (i : ℕ) : ℕ := if i < 4640 then 0x484d21848551d9485d2094481216484920f484119047e11e0481920d47dd1fb483110e47fd1ef476920147611a0480d18547991fe47911f0 else predsNode145_147 i
def predsNode147_149 (i : ℕ) : ℕ := if i < 4736 then 0x49cd26a46f927a499917e481d2744911272488d26849c525349b52674969256498d25d48a1214498925c48c122f493d0b8497d25e4929249 else 0x4a7528249b12934a692614a5528f460d2884a0d29249a526b4a2d28949f528a49e127b49652844a0527049dd27c49bd26e48d921a4949279
def predsNode149_151 (i : ℕ) : ℕ := if i < 4800 then 0x47a52bc4ab92b745892a84a4528d4aad2ad49f92974a9d2b0491d28c4a7d28e4a412aa481529c4a95251496129449d52994a5927f4a6d2a0 else 0x4ab12d04ac92db4b652d84b012874b192d24b512b54ae92ce4b352cc4a8d2984b112c34b1d2044abd2b14acd2b64aed2574b052bd4afd2be
def predsNode147_151 (i : ℕ) : ℕ := if i < 4768 then predsNode147_149 i else predsNode149_151 i
def predsNode144_151 (i : ℕ) : ℕ := if i < 4704 then predsNode144_147 i else predsNode147_151 i
def predsNode137_151 (i : ℕ) : ℕ := if i < 4608 then predsNode137_144 i else predsNode144_151 i
def predsNode152_154 (i : ℕ) : ℕ := if i < 4896 then 0x4c4871f4c413034c3130a4b693084c513064c152fb4bd53024be92f94c392f74be12ed4b8d3014bc12ef4b3d2fc4aa52e94bd12d54b712f3 else 0x4cd13114c8d30f4c6530d4c113204c7d3214cb5326493532c4bf53224c2531a4a8905d49312854c593154c2d2434c952ff452531e4c7531c
def predsNode151_154 (i : ℕ) : ℕ := if i < 4864 then 0x493924249912f64bc92f149952414b452864bb92df4ba12b94b752e54b9d2e64b092e44a012ea4a852c84b812e24b852ca4ae12de4b4d2d7 else predsNode152_154 i
def predsNode154_156 (i : ℕ) : ℕ := if i < 4960 then 0x4c4d31b4d5d33c4d553524d453504b2d33d4cf933b4b153314cc13444c1d09a4cfd3324ca134842913464ce53334cdd3434b593184ce9300 else 0x4d3137c4d613724dd135e4d252a64dc13174da536d4d7d36f4d813614db932f4da13674d653294b2532a4d6d35a4d4d2b4498134a4d5935c
def predsNode156_158 (i : ℕ) : ℕ := if i < 5024 then 0x4dd53664db13784d953764e293944e4138f4dc536b4e453884de93894c9138c4dfd37b4e1d3824d093854d1d3814e0134b4bf93624d1537d else 0x4ef93aa4e8d3ac4ee539a4ea53b84ed539e4ec53b34df93b24ebd3b04dcd3ab4a7939b4ea13a14e9d38b4e953a44e3939f4e813964de539d
def predsNode154_158 (i : ℕ) : ℕ := if i < 4992 then predsNode154_156 i else predsNode156_158 i
def predsNode151_158 (i : ℕ) : ℕ := if i < 4928 then predsNode151_154 i else predsNode154_158 i
def predsNode159_161 (i : ℕ) : ℕ := if i < 5120 then 0x4fed3f34fc93fa4fe53f54fc53bf4e993e94d513ed4fb138d4f213ea42ed3984f693d94fad3e84f853d54f9d3e44f493d14f8d3e04f7d3de else 0x507d413506d41c4fe14154d7540f4ddc72950514024ff9411503540e4f05409502d3f750114064ff14004f9940350153f44f893e54ffd3ee
def predsNode158_161 (i : ℕ) : ℕ := if i < 5088 then 0x4f613cc4f592ec4d913634d353c44f5d3d44f013ce4f4d3d04f2d3b74f3d3cd4ef53ca4f253c34f193c74ed93b44f093ae4eb53ba4ef1395 else predsNode159_161 i
def predsNode161_163 (i : ℕ) : ℕ := if i < 5184 then 0x50b13830ab542950d94354f6d4314e8942850bd3f04fbd4235089430503142746e91eb509141a4ce1416509940750651f14d394215079420 else 0x4e1942a513d14a4cd544d4e5d43e50f54524c9d3404e1144850411ee512544c4e654454e4919d50b544050e543c50ed43a50cd4425021425
def predsNode163_165 (i : ℕ) : ℕ := if i < 5248 then 0x51c5475512d43451e539c505d45850dd43851a54684f7145b506146f51b946d51b146b4695450514d45f51853364e4d4014d05455515145a else 0x5265493511d1cc523d45e525d483519547e522132b51e946a521942e5129466523143251113fd52154841c8d41d5049478510547d51fd36a
def predsNode161_165 (i : ℕ) : ℕ := if i < 5216 then predsNode161_163 i else predsNode163_165 i
def predsNode158_165 (i : ℕ) : ℕ := if i < 5152 then predsNode158_161 i else predsNode161_165 i
def predsNode151_165 (i : ℕ) : ℕ := if i < 5056 then predsNode151_158 i else predsNode158_165 i
def predsNode137_165 (i : ℕ) : ℕ := if i < 4832 then predsNode137_151 i else predsNode151_165 i
def predsNode110_165 (i : ℕ) : ℕ := if i < 4384 then predsNode110_137 i else predsNode137_165 i
def predsNode166_168 (i : ℕ) : ℕ := if i < 5344 then 0x53514d553494d153154d9530d4bb52294b14bad4d353414cf48094cd51c94b8533146251c14a0526d4a153053f6529d4a652f54bc52d94b5 else 0x53dd4f852dd4ef52f94ee53954f253c54f6539d4e853094dd53a548d53014da539949c52094c9532d4dc53614db52454ac50fd4e152a14df
def predsNode165_168 (i : ℕ) : ℕ := if i < 5312 then 0x52d147752a94b3528d4ba529547b52c14af522549652ad4b2510d4ae520149f4cb91b751cd47c529147652614595239492522d49e4eed451 else predsNode166_168 i
def predsNode168_170 (i : ℕ) : ℕ := if i < 5408 then 0x543551b53e945751814eb53b54c754514de541d4ca54114f952a5500542d50a54254f5531150853cd50653d14ea53f550254054f050294e3 else 0x528949a549d51354d153754d9487548153054a552e543153254c54bf4f1549454454fc54155185381516533951a547d4c854554ad54794fe
def predsNode170_172 (i : ℕ) : ℕ := if i < 5472 then 0x543d535556955654f9554555d55854f154f54415225549551553554e5439541553153d552952455214e455194e254ad42b54714c654e552d else 0x55d94d753595715465544548d578524155555c1561557156355bd566554156754bd56851187e85595553557d53b54e955b53fd562557955d
def predsNode168_172 (i : ℕ) : ℕ := if i < 5440 then predsNode168_170 i else predsNode170_172 i
def predsNode165_172 (i : ℕ) : ℕ := if i < 5376 then predsNode165_168 i else predsNode168_172 i
def predsNode173_175 (i : ℕ) : ℕ := if i < 5568 then 0x56e55bc5611599562d5a656b159856ad5aa568d54254b1543565556c564d592565d52156395694a9157d56594fb55dd5a2566d59d56714b9 else 0x56155dc56a15a756f954b54fd5bb57055b456cd589550145d574545c56c15ca57115c8571c7fe57155ae570d5b156195af57095b256e15a5
def predsNode172_175 (i : ℕ) : ℕ := if i < 5536 then 0x56294ec520559a56315725605590562159155b558f279c4a055a956455cd55954cd512560d57555d150354e134f202552854955805275560 else predsNode173_175 i
def predsNode175_177 (i : ℕ) : ℕ := if i < 5632 then 0x57f95ed57b154557c95de57bd5f5578d5a155f956e57c527656a55d857015a456d95ad57395265765547519d46357415cf56355cd561d5cb else 0x58515fb57dd61a576d59e57b960d58555a057e15fa57e55bd55fd60e582d51758116065725609575560055f15df57d15dd57a952a10fd5e5
def predsNode177_179 (i : ℕ) : ℕ := if i < 5696 then 0x58ad62158d163858dd59f575961057515fc58a962f584562d58a55e458596275899625587961d588962857c1618588d6135849620587d61b else 0x597965d59716595969656594161758b15f65925648593164d57f563c5905602580563156e9632589163e5915644590d64258ed64058e5495
def predsNode175_179 (i : ℕ) : ℕ := if i < 5664 then predsNode175_177 i else predsNode177_179 i
def predsNode172_179 (i : ℕ) : ℕ := if i < 5600 then predsNode172_175 i else predsNode175_179 i
def predsNode165_179 (i : ℕ) : ℕ := if i < 5504 then predsNode165_172 i else predsNode172_179 i
def predsNode180_182 (i : ℕ) : ℕ := if i < 5792 then 0x5a756805a6969c5a656905a356945a3968a56d56925a456795a1d68c5a2566f582167f5a196035a0564755ed62e5a0d5f359b567e59b965f else 0x5ae56bc5a556b15a596af5a896b45aa96b259dd69f5aa56705a856ae57a569e5a9567c4f75684587168f5a6d6885a8d6a05525697547563a
def predsNode179_182 (i : ℕ) : ℕ := if i < 5760 then 0x58f567259f567a586567859c5669581d67659d566b58c15d7594566c598966158fd65b599d66a5995654583166457fd653598d6555949646 else predsNode180_182 i
def predsNode182_184 (i : ℕ) : ℕ := if i < 5856 then 0x5b696365b6d6ad592d6d85b556d35b496cd5b256d45b216bf5aed6cf5b396c15b116c35add6c75ae16c25b196b65af56825aad6ba5a996a4 else 0x5bd96335bad6ef5bb16e35aa16f15b2d6d95ba16b551395e65bc16d65b9164f593967b5ba56735b416df5b796985b316e05b456e15ac16c0
def predsNode184_186 (i : ℕ) : ℕ := if i < 5920 then 0x5bb57025c2d70c5c256665c5570f57316f35bf17005c4d7125c217105be16ff51915c65c296fd5bb97065c156f75bed6e55b9d6f959d16dc else 0x5cdd7345c7d7185c5d7165cd971d5c697075c796f25c0d7285bf96ea5cb572a5c8172c5ca57115c857235c657245b757015c717225c516be
def predsNode182_186 (i : ℕ) : ℕ := if i < 5888 then predsNode182_184 i else predsNode184_186 i
def predsNode179_186 (i : ℕ) : ℕ := if i < 5824 then predsNode179_182 i else predsNode182_186 i
def predsNode187_189 (i : ℕ) : ℕ := if i < 6016 then 0x5de15e832ad77c1f9d7755d4d6d75a9d74c578574a5b997705a4d7595d9d76d5d717525d948075d8971b5d45761582975d5c3956b5d7d75b else 0x5dbd5bf5e597955e5174f5d117045e1d57a5d2d7395ce97665dc57845e0d7825bd578a5df57885ddd73c5e057805de972e5d517745db974d
def predsNode186_189 (i : ℕ) : ℕ := if i < 5984 then 0x5cbd72b5d197455ce17585d597555d5d7505ccd74e5be97495cf97425d057405cfd6ca5bd170d5cd57475b897315d0d7255c9d72659a1730 else predsNode187_189 i
def predsNode189_191 (i : ℕ) : ℕ := if i < 6080 then 0x5da97a35e897735acd7a457ac77c5e2d5da55e579e5e4d7b05e157a05da179c5e6d7925e3978d5d8d74851595e75dd977b5e1975e5e6978f else 0x5f455825e257b45e7d7b95e757be5ec573d5e3173b5eb57cf5f397cd5d817bd5f317a15ec97c15e957bb5de55d357497a657817b55f017af
def predsNode191_193 (i : ℕ) : ℕ := if i < 6144 then 0x5f597fc5fcd7aa5fe57f05f9d7f65ecd7cb5fc57ed5efd7325f257d85fa17c55f697e35fa97e55f9176c5f717de5f557d45d697d95f4d7d2 else 0x60357e05f7d81060558145f6d80f5edd7b65fe981260457c35ffd8015fbd7e65fa580b60217f260197e260157eb5fd57f45fe17e15da57fb
def predsNode189_193 (i : ℕ) : ℕ := if i < 6112 then predsNode189_191 i else predsNode191_193 i
def predsNode186_193 (i : ℕ) : ℕ := if i < 6048 then predsNode186_189 i else predsNode189_193 i
def predsNode179_193 (i : ℕ) : ℕ := if i < 5952 then predsNode179_186 i else predsNode186_193 i
def predsNode165_193 (i : ℕ) : ℕ := if i < 5728 then predsNode165_179 i else predsNode179_193 i
def predsNode194_196 (i : ℕ) : ℕ := if i < 6240 then 0x604d7b8201585661618265dc983860d1850613d84e583d84661258046091835608981e60597c460f181c6039844610d7ec60f5836600983f else 0x61b187e61d587261d9878617586f615d845601d87461cd86d61ad86e6085851615585c609d83161a585b60dd8646149847613184261656c5
def predsNode193_196 (i : ℕ) : ℕ := if i < 6208 then 0x5f7583a60b182b60b57ee5ff57ae60a17ba606982360cd8095e418035f21797605d82a60a581b60018196081825607d7d05fdd7c2602980c else predsNode194_196 i
def predsNode196_198 (i : ℕ) : ℕ := if i < 6304 then 0x625d89a62598935dad87d6205605612988a624588f623188e612188d61e58876219885622587b61e9871620d88261c186261f183261fd86a else 0x62618b862c988862ad8b759287ec626d8b6627989960758a362b989462a98a862b58ac62a5880629d8a26299884627d791614d8a0625588b
def predsNode198_200 (i : ℕ) : ℕ := if i < 6368 then 0x637d8d663758b062758c7630d5b762e58c663558c562f18c2598186063398cd612d8b460f98656301866624984162fd8be62858b362bd8b5 else 0x63698e263b98f263518e55a1565763d18f5619d8f363458f163618d263b58e762e98ca6325635633d863636d8d762418b162ed8e063798d3
def predsNode196_200 (i : ℕ) : ℕ := if i < 6336 then predsNode196_198 i else predsNode198_200 i
def predsNode193_200 (i : ℕ) : ℕ := if i < 6272 then predsNode193_196 i else predsNode196_200 i
def predsNode201_203 (i : ℕ) : ℕ := if i < 6464 then 0x627193764d98fa64bd9335ea5798644d93264d591864ad926647592c59618f9647992564a192763d9919648191f63c1922640990764318e6 else 0x655995065098cc63ac96e60ed92360e5940652990f64f993464a9900650d7fe652d91a5ef1938651d799651594463658f864b585a6405840
def predsNode200_203 (i : ℕ) : ℕ := if i < 6432 then 0x645590e642991264598c463bd91763fd8e364458e4642185e63f191062f58fb642d8fd6425905641190662958a4640d8fe63a98e163718e8 else predsNode201_203 i
def predsNode203_205 (i : ℕ) : ℕ := if i < 6528 then 0x65e997065d9949652193f6555930654996b65d5931654d90d65b592165a99146539929646d9606471964657594f656d95a6565877657192e else 0x667594c65b999a65f5988662994665858f764ed97b66157ca663d941659d97c658d6ac64f1973661d93d6609984655196965dd97465e1972
def predsNode205_207 (i : ℕ) : ℕ := if i < 6592 then 0x66019be6618a7027a595165799a966a19b165bd99865a19a666959a061859aa665597e65e598c665985f668d8ec6641992668999b664d99e else 0x67159da672d9d9671d9d2653599467599b864e89e5673197166e998e5ea0f4e381097066ed9ca66b583066bd9c45eb19c266dd9b666d5981
def predsNode203_207 (i : ℕ) : ℕ := if i < 6560 then predsNode203_205 i else predsNode205_207 i
def predsNode200_207 (i : ℕ) : ℕ := if i < 6496 then predsNode200_203 i else predsNode203_207 i
def predsNode193_207 (i : ℕ) : ℕ := if i < 6400 then predsNode193_200 i else predsNode200_207 i
def predsNode208_210 (i : ℕ) : ℕ := if i < 6688 then 0x6809a1768399f668459a1685599f67c5a0b67dda0967b1a04677d9c3683197f681d99c67819f868219bf674d9e8680d9f267d19d167ed9f3 else 0x68e9a3768eda0068d1a3668d5a2b68c9a1a68a1a2c6875a2368598e96799a056599965689da1f6895a266491a206849a2267f59e26879958
def predsNode207_210 (i : ℕ) : ℕ := if i < 6656 then 0x662d9e7655d9dc657d9f967619ea67a59dd67b59e167219a766cd9d766b99bd678d9c0672593966c99c1676d99163215e266f19d467799c6 else predsNode208_210 i
def predsNode210_212 (i : ℕ) : ℕ := if i < 6752 then 0x6935a3d696da48684da3f6961a556959a4e6951a396949a0a6931a0668bda456925a416901a0f68e1a426871a436691a106865a186891a3e else 0x66d19fe699d96c69b1a6f69dda766979a666989a73697da7169b9a6d6929a6469a9a5968a9a2969699b9693da57698da476985a5d6971a3c
def predsNode212_214 (i : ℕ) : ℕ := if i < 6816 then 0x69f9a7a6a49a786a61a8f6a39a335d909ea69d5a7469ed9f56a0da805f5d9cd6a21a8768c5a856a19a2e67b9a726885a656911a7969a5a1b else 0x6a31ab06aeda306a2da016addaaa6945ab56a9da7f6ab19fc6a99a8a6ab5a8267ada9e6a81aa46aa1a9d6a8d9ff69a1aa26a65a8d6a51a70
def predsNode210_214 (i : ℕ) : ℕ := if i < 6784 then predsNode210_212 i else predsNode212_214 i
def predsNode207_214 (i : ℕ) : ℕ := if i < 6720 then predsNode207_210 i else predsNode210_214 i
def predsNode215_217 (i : ℕ) : ℕ := if i < 6912 then 0x6bc9add6b79af16135af66b7dadc6b491702869a9a6bbdaee6ba5ae56aadaec6badad96a55ae86b99ae76b09ad36b25aa96a4d7c76b857c6 else 0x6c31b016c75b1967c1a816c61aea6bcdb0a6c2da0d60bdb106c358cb6c15b026a5daf56981b076c21ad46ac5af9634062a6be9afe6be1ada
def predsNode214_217 (i : ℕ) : ℕ := if i < 6880 then 0x6b41acf6b5dad86b29ac06ae9ab46acdabc6af9abd6b31a7c6a45a906791acd6a25a2d6ac9ab66afdac86b1dac66b15ac46b0dac16a85ab9 else predsNode215_217 i
def predsNode217_219 (i : ℕ) : ℕ := if i < 6976 then 0x6bb5af06bd1b3a6cd1b2d6ce5b256c8db2a6b6db166cbdb266c89acb6ca1b2c6b55b2b6ae1b036c01b176c25ad66c7db1e6c85b1b6c69afd else 0x6d19b5c6d6db326c9db336ce1b586d4db246d51b1c69f5b436d35b3e6a95b206d11a6b6cfd8c16a6db476b39a966d05b366cc1b3d6ca5b3b
def predsNode219_221 (i : ℕ) : ℕ := if i < 7040 then 0x6df5b4f6cd5b616d31b736dd5b556da5b506d59b726dc5b656d89b6f6d45b576d2dae06da9b676d25b60694db486c3db4e6d7db5e6d65b40 else 0x6c45b6d6d99b2e6c39b6c6dadb126de1b7a6e01b7b
def predsNode217_221 (i : ℕ) : ℕ := if i < 7008 then predsNode217_219 i else predsNode219_221 i
def predsNode214_221 (i : ℕ) : ℕ := if i < 6944 then predsNode214_217 i else predsNode217_221 i
def predsNode207_221 (i : ℕ) : ℕ := if i < 6848 then predsNode207_214 i else predsNode214_221 i
def predsNode193_221 (i : ℕ) : ℕ := if i < 6624 then predsNode193_207 i else predsNode207_221 i
def predsNode165_221 (i : ℕ) : ℕ := if i < 6176 then predsNode165_193 i else predsNode193_221 i
def predsNode110_221 (i : ℕ) : ℕ := if i < 5280 then predsNode110_165 i else predsNode165_221 i
def predsNode0_221 (i : ℕ) : ℕ := if i < 3520 then predsNode0_110 i else predsNode110_221 i
def preds (i : ℕ) : ℕ := (predsNode0_221 i >>> (14*(i%32))) % 16384
def D : Tables := ⟨values,times,preds⟩
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule0 : allBlock (strideStep D) 0 3 = true := by decide +kernel
private theorem fixed0 : allBlock (verifyFixed D) 0 3 = true := by decide +kernel
private theorem rule8 : allBlock (strideStep D) 8 3 = true := by decide +kernel
private theorem fixed8 : allBlock (verifyFixed D) 8 3 = true := by decide +kernel
private theorem rule16 : allBlock (strideStep D) 16 3 = true := by decide +kernel
private theorem fixed16 : allBlock (verifyFixed D) 16 3 = true := by decide +kernel
private theorem rule24 : allBlock (strideStep D) 24 3 = true := by decide +kernel
private theorem fixed24 : allBlock (verifyFixed D) 24 3 = true := by decide +kernel
private theorem rule32 : allBlock (strideStep D) 32 3 = true := by decide +kernel
private theorem fixed32 : allBlock (verifyFixed D) 32 3 = true := by decide +kernel
private theorem rule40 : allBlock (strideStep D) 40 3 = true := by decide +kernel
private theorem fixed40 : allBlock (verifyFixed D) 40 3 = true := by decide +kernel
private theorem rule48 : allBlock (strideStep D) 48 3 = true := by decide +kernel
private theorem fixed48 : allBlock (verifyFixed D) 48 3 = true := by decide +kernel
private theorem rule56 : allBlock (strideStep D) 56 3 = true := by decide +kernel
private theorem fixed56 : allBlock (verifyFixed D) 56 3 = true := by decide +kernel
private theorem rule64 : allBlock (strideStep D) 64 3 = true := by decide +kernel
private theorem fixed64 : allBlock (verifyFixed D) 64 3 = true := by decide +kernel
private theorem rule72 : allBlock (strideStep D) 72 3 = true := by decide +kernel
private theorem fixed72 : allBlock (verifyFixed D) 72 3 = true := by decide +kernel
private theorem rule80 : allBlock (strideStep D) 80 3 = true := by decide +kernel
private theorem fixed80 : allBlock (verifyFixed D) 80 3 = true := by decide +kernel
private theorem rule88 : allBlock (strideStep D) 88 3 = true := by decide +kernel
private theorem fixed88 : allBlock (verifyFixed D) 88 3 = true := by decide +kernel
private theorem rule96 : allBlock (strideStep D) 96 3 = true := by decide +kernel
private theorem fixed96 : allBlock (verifyFixed D) 96 3 = true := by decide +kernel
private theorem rule104 : allBlock (strideStep D) 104 3 = true := by decide +kernel
private theorem fixed104 : allBlock (verifyFixed D) 104 3 = true := by decide +kernel
private theorem rule112 : allBlock (strideStep D) 112 3 = true := by decide +kernel
private theorem fixed112 : allBlock (verifyFixed D) 112 3 = true := by decide +kernel
private theorem rule120 : allBlock (strideStep D) 120 3 = true := by decide +kernel
private theorem fixed120 : allBlock (verifyFixed D) 120 3 = true := by decide +kernel
private theorem rule128 : allBlock (strideStep D) 128 3 = true := by decide +kernel
private theorem fixed128 : allBlock (verifyFixed D) 128 3 = true := by decide +kernel
private theorem rule136 : allBlock (strideStep D) 136 3 = true := by decide +kernel
private theorem fixed136 : allBlock (verifyFixed D) 136 3 = true := by decide +kernel
private theorem rule144 : allBlock (strideStep D) 144 3 = true := by decide +kernel
private theorem fixed144 : allBlock (verifyFixed D) 144 3 = true := by decide +kernel
private theorem rule152 : allBlock (strideStep D) 152 3 = true := by decide +kernel
private theorem fixed152 : allBlock (verifyFixed D) 152 3 = true := by decide +kernel
private theorem rule160 : allBlock (strideStep D) 160 3 = true := by decide +kernel
private theorem fixed160 : allBlock (verifyFixed D) 160 3 = true := by decide +kernel
private theorem rule168 : allBlock (strideStep D) 168 3 = true := by decide +kernel
private theorem fixed168 : allBlock (verifyFixed D) 168 3 = true := by decide +kernel
private theorem rule176 : allBlock (strideStep D) 176 3 = true := by decide +kernel
private theorem fixed176 : allBlock (verifyFixed D) 176 3 = true := by decide +kernel
private theorem rule184 : allBlock (strideStep D) 184 3 = true := by decide +kernel
private theorem fixed184 : allBlock (verifyFixed D) 184 3 = true := by decide +kernel
private theorem rule192 : allBlock (strideStep D) 192 3 = true := by decide +kernel
private theorem fixed192 : allBlock (verifyFixed D) 192 3 = true := by decide +kernel
private theorem rule200 : allBlock (strideStep D) 200 3 = true := by decide +kernel
private theorem fixed200 : allBlock (verifyFixed D) 200 3 = true := by decide +kernel
private theorem rule208 : allBlock (strideStep D) 208 3 = true := by decide +kernel
private theorem fixed208 : allBlock (verifyFixed D) 208 3 = true := by decide +kernel
private theorem rule216 : allBlock (strideStep D) 216 3 = true := by decide +kernel
private theorem fixed216 : allBlock (verifyFixed D) 216 3 = true := by decide +kernel
private theorem rule224 : allBlock (strideStep D) 224 3 = true := by decide +kernel
private theorem fixed224 : allBlock (verifyFixed D) 224 3 = true := by decide +kernel
private theorem rule232 : allBlock (strideStep D) 232 3 = true := by decide +kernel
private theorem fixed232 : allBlock (verifyFixed D) 232 3 = true := by decide +kernel
private theorem rule240 : allBlock (strideStep D) 240 3 = true := by decide +kernel
private theorem fixed240 : allBlock (verifyFixed D) 240 3 = true := by decide +kernel
private theorem rule248 : allBlock (strideStep D) 248 3 = true := by decide +kernel
private theorem fixed248 : allBlock (verifyFixed D) 248 3 = true := by decide +kernel
private theorem rule256 : allBlock (strideStep D) 256 3 = true := by decide +kernel
private theorem fixed256 : allBlock (verifyFixed D) 256 3 = true := by decide +kernel
private theorem rule264 : allBlock (strideStep D) 264 3 = true := by decide +kernel
private theorem fixed264 : allBlock (verifyFixed D) 264 3 = true := by decide +kernel
private theorem rule272 : allBlock (strideStep D) 272 3 = true := by decide +kernel
private theorem fixed272 : allBlock (verifyFixed D) 272 3 = true := by decide +kernel
private theorem rule280 : allBlock (strideStep D) 280 3 = true := by decide +kernel
private theorem fixed280 : allBlock (verifyFixed D) 280 3 = true := by decide +kernel
private theorem rule288 : allBlock (strideStep D) 288 3 = true := by decide +kernel
private theorem fixed288 : allBlock (verifyFixed D) 288 3 = true := by decide +kernel
private theorem rule296 : allBlock (strideStep D) 296 3 = true := by decide +kernel
private theorem fixed296 : allBlock (verifyFixed D) 296 3 = true := by decide +kernel
private theorem rule304 : allBlock (strideStep D) 304 3 = true := by decide +kernel
private theorem fixed304 : allBlock (verifyFixed D) 304 3 = true := by decide +kernel
private theorem rule312 : allBlock (strideStep D) 312 3 = true := by decide +kernel
private theorem fixed312 : allBlock (verifyFixed D) 312 3 = true := by decide +kernel
private theorem rule320 : allBlock (strideStep D) 320 3 = true := by decide +kernel
private theorem fixed320 : allBlock (verifyFixed D) 320 3 = true := by decide +kernel
private theorem rule328 : allBlock (strideStep D) 328 3 = true := by decide +kernel
private theorem fixed328 : allBlock (verifyFixed D) 328 3 = true := by decide +kernel
private theorem rule336 : allBlock (strideStep D) 336 3 = true := by decide +kernel
private theorem fixed336 : allBlock (verifyFixed D) 336 3 = true := by decide +kernel
private theorem rule344 : allBlock (strideStep D) 344 3 = true := by decide +kernel
private theorem fixed344 : allBlock (verifyFixed D) 344 3 = true := by decide +kernel
private theorem rule352 : allBlock (strideStep D) 352 3 = true := by decide +kernel
private theorem fixed352 : allBlock (verifyFixed D) 352 3 = true := by decide +kernel
private theorem rule360 : allBlock (strideStep D) 360 3 = true := by decide +kernel
private theorem fixed360 : allBlock (verifyFixed D) 360 3 = true := by decide +kernel
private theorem rule368 : allBlock (strideStep D) 368 3 = true := by decide +kernel
private theorem fixed368 : allBlock (verifyFixed D) 368 3 = true := by decide +kernel
private theorem rule376 : allBlock (strideStep D) 376 3 = true := by decide +kernel
private theorem fixed376 : allBlock (verifyFixed D) 376 3 = true := by decide +kernel
private theorem rule384 : allBlock (strideStep D) 384 3 = true := by decide +kernel
private theorem fixed384 : allBlock (verifyFixed D) 384 3 = true := by decide +kernel
private theorem rule392 : allBlock (strideStep D) 392 3 = true := by decide +kernel
private theorem fixed392 : allBlock (verifyFixed D) 392 3 = true := by decide +kernel
private theorem rule400 : allBlock (strideStep D) 400 3 = true := by decide +kernel
private theorem fixed400 : allBlock (verifyFixed D) 400 3 = true := by decide +kernel
private theorem rule408 : allBlock (strideStep D) 408 3 = true := by decide +kernel
private theorem fixed408 : allBlock (verifyFixed D) 408 3 = true := by decide +kernel
private theorem rule416 : allBlock (strideStep D) 416 3 = true := by decide +kernel
private theorem fixed416 : allBlock (verifyFixed D) 416 3 = true := by decide +kernel
private theorem rule424 : allBlock (strideStep D) 424 3 = true := by decide +kernel
private theorem fixed424 : allBlock (verifyFixed D) 424 3 = true := by decide +kernel
private theorem rule432 : allBlock (strideStep D) 432 3 = true := by decide +kernel
private theorem fixed432 : allBlock (verifyFixed D) 432 3 = true := by decide +kernel
private theorem rule440 : allBlock (strideStep D) 440 3 = true := by decide +kernel
private theorem fixed440 : allBlock (verifyFixed D) 440 3 = true := by decide +kernel
private theorem rule448 : allBlock (strideStep D) 448 3 = true := by decide +kernel
private theorem fixed448 : allBlock (verifyFixed D) 448 3 = true := by decide +kernel
private theorem rule456 : allBlock (strideStep D) 456 3 = true := by decide +kernel
private theorem fixed456 : allBlock (verifyFixed D) 456 3 = true := by decide +kernel
private theorem rule464 : allBlock (strideStep D) 464 3 = true := by decide +kernel
private theorem fixed464 : allBlock (verifyFixed D) 464 3 = true := by decide +kernel
private theorem rule472 : allBlock (strideStep D) 472 3 = true := by decide +kernel
private theorem fixed472 : allBlock (verifyFixed D) 472 3 = true := by decide +kernel
private theorem rule480 : allBlock (strideStep D) 480 3 = true := by decide +kernel
private theorem fixed480 : allBlock (verifyFixed D) 480 3 = true := by decide +kernel
private theorem rule488 : allBlock (strideStep D) 488 3 = true := by decide +kernel
private theorem fixed488 : allBlock (verifyFixed D) 488 3 = true := by decide +kernel
private theorem rule496 : allBlock (strideStep D) 496 3 = true := by decide +kernel
private theorem fixed496 : allBlock (verifyFixed D) 496 3 = true := by decide +kernel
private theorem rule504 : allBlock (strideStep D) 504 3 = true := by decide +kernel
private theorem fixed504 : allBlock (verifyFixed D) 504 3 = true := by decide +kernel
theorem rules0 : Band (strideStep D) 0 512 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule0) (band_block rule8)) (band_merge (band_block rule16) (band_block rule24))) (band_merge (band_merge (band_block rule32) (band_block rule40)) (band_merge (band_block rule48) (band_block rule56)))) (band_merge (band_merge (band_merge (band_block rule64) (band_block rule72)) (band_merge (band_block rule80) (band_block rule88))) (band_merge (band_merge (band_block rule96) (band_block rule104)) (band_merge (band_block rule112) (band_block rule120))))) (band_merge (band_merge (band_merge (band_merge (band_block rule128) (band_block rule136)) (band_merge (band_block rule144) (band_block rule152))) (band_merge (band_merge (band_block rule160) (band_block rule168)) (band_merge (band_block rule176) (band_block rule184)))) (band_merge (band_merge (band_merge (band_block rule192) (band_block rule200)) (band_merge (band_block rule208) (band_block rule216))) (band_merge (band_merge (band_block rule224) (band_block rule232)) (band_merge (band_block rule240) (band_block rule248)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule256) (band_block rule264)) (band_merge (band_block rule272) (band_block rule280))) (band_merge (band_merge (band_block rule288) (band_block rule296)) (band_merge (band_block rule304) (band_block rule312)))) (band_merge (band_merge (band_merge (band_block rule320) (band_block rule328)) (band_merge (band_block rule336) (band_block rule344))) (band_merge (band_merge (band_block rule352) (band_block rule360)) (band_merge (band_block rule368) (band_block rule376))))) (band_merge (band_merge (band_merge (band_merge (band_block rule384) (band_block rule392)) (band_merge (band_block rule400) (band_block rule408))) (band_merge (band_merge (band_block rule416) (band_block rule424)) (band_merge (band_block rule432) (band_block rule440)))) (band_merge (band_merge (band_merge (band_block rule448) (band_block rule456)) (band_merge (band_block rule464) (band_block rule472))) (band_merge (band_merge (band_block rule480) (band_block rule488)) (band_merge (band_block rule496) (band_block rule504)))))))
theorem fixeds0 : Band (verifyFixed D) 0 512 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed0) (band_block fixed8)) (band_merge (band_block fixed16) (band_block fixed24))) (band_merge (band_merge (band_block fixed32) (band_block fixed40)) (band_merge (band_block fixed48) (band_block fixed56)))) (band_merge (band_merge (band_merge (band_block fixed64) (band_block fixed72)) (band_merge (band_block fixed80) (band_block fixed88))) (band_merge (band_merge (band_block fixed96) (band_block fixed104)) (band_merge (band_block fixed112) (band_block fixed120))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed128) (band_block fixed136)) (band_merge (band_block fixed144) (band_block fixed152))) (band_merge (band_merge (band_block fixed160) (band_block fixed168)) (band_merge (band_block fixed176) (band_block fixed184)))) (band_merge (band_merge (band_merge (band_block fixed192) (band_block fixed200)) (band_merge (band_block fixed208) (band_block fixed216))) (band_merge (band_merge (band_block fixed224) (band_block fixed232)) (band_merge (band_block fixed240) (band_block fixed248)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed256) (band_block fixed264)) (band_merge (band_block fixed272) (band_block fixed280))) (band_merge (band_merge (band_block fixed288) (band_block fixed296)) (band_merge (band_block fixed304) (band_block fixed312)))) (band_merge (band_merge (band_merge (band_block fixed320) (band_block fixed328)) (band_merge (band_block fixed336) (band_block fixed344))) (band_merge (band_merge (band_block fixed352) (band_block fixed360)) (band_merge (band_block fixed368) (band_block fixed376))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed384) (band_block fixed392)) (band_merge (band_block fixed400) (band_block fixed408))) (band_merge (band_merge (band_block fixed416) (band_block fixed424)) (band_merge (band_block fixed432) (band_block fixed440)))) (band_merge (band_merge (band_merge (band_block fixed448) (band_block fixed456)) (band_merge (band_block fixed464) (band_block fixed472))) (band_merge (band_merge (band_block fixed480) (band_block fixed488)) (band_merge (band_block fixed496) (band_block fixed504)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule512 : allBlock (strideStep D) 512 3 = true := by decide +kernel
private theorem fixed512 : allBlock (verifyFixed D) 512 3 = true := by decide +kernel
private theorem rule520 : allBlock (strideStep D) 520 3 = true := by decide +kernel
private theorem fixed520 : allBlock (verifyFixed D) 520 3 = true := by decide +kernel
private theorem rule528 : allBlock (strideStep D) 528 3 = true := by decide +kernel
private theorem fixed528 : allBlock (verifyFixed D) 528 3 = true := by decide +kernel
private theorem rule536 : allBlock (strideStep D) 536 3 = true := by decide +kernel
private theorem fixed536 : allBlock (verifyFixed D) 536 3 = true := by decide +kernel
private theorem rule544 : allBlock (strideStep D) 544 3 = true := by decide +kernel
private theorem fixed544 : allBlock (verifyFixed D) 544 3 = true := by decide +kernel
private theorem rule552 : allBlock (strideStep D) 552 3 = true := by decide +kernel
private theorem fixed552 : allBlock (verifyFixed D) 552 3 = true := by decide +kernel
private theorem rule560 : allBlock (strideStep D) 560 3 = true := by decide +kernel
private theorem fixed560 : allBlock (verifyFixed D) 560 3 = true := by decide +kernel
private theorem rule568 : allBlock (strideStep D) 568 3 = true := by decide +kernel
private theorem fixed568 : allBlock (verifyFixed D) 568 3 = true := by decide +kernel
private theorem rule576 : allBlock (strideStep D) 576 3 = true := by decide +kernel
private theorem fixed576 : allBlock (verifyFixed D) 576 3 = true := by decide +kernel
private theorem rule584 : allBlock (strideStep D) 584 3 = true := by decide +kernel
private theorem fixed584 : allBlock (verifyFixed D) 584 3 = true := by decide +kernel
private theorem rule592 : allBlock (strideStep D) 592 3 = true := by decide +kernel
private theorem fixed592 : allBlock (verifyFixed D) 592 3 = true := by decide +kernel
private theorem rule600 : allBlock (strideStep D) 600 3 = true := by decide +kernel
private theorem fixed600 : allBlock (verifyFixed D) 600 3 = true := by decide +kernel
private theorem rule608 : allBlock (strideStep D) 608 3 = true := by decide +kernel
private theorem fixed608 : allBlock (verifyFixed D) 608 3 = true := by decide +kernel
private theorem rule616 : allBlock (strideStep D) 616 3 = true := by decide +kernel
private theorem fixed616 : allBlock (verifyFixed D) 616 3 = true := by decide +kernel
private theorem rule624 : allBlock (strideStep D) 624 3 = true := by decide +kernel
private theorem fixed624 : allBlock (verifyFixed D) 624 3 = true := by decide +kernel
private theorem rule632 : allBlock (strideStep D) 632 3 = true := by decide +kernel
private theorem fixed632 : allBlock (verifyFixed D) 632 3 = true := by decide +kernel
private theorem rule640 : allBlock (strideStep D) 640 3 = true := by decide +kernel
private theorem fixed640 : allBlock (verifyFixed D) 640 3 = true := by decide +kernel
private theorem rule648 : allBlock (strideStep D) 648 3 = true := by decide +kernel
private theorem fixed648 : allBlock (verifyFixed D) 648 3 = true := by decide +kernel
private theorem rule656 : allBlock (strideStep D) 656 3 = true := by decide +kernel
private theorem fixed656 : allBlock (verifyFixed D) 656 3 = true := by decide +kernel
private theorem rule664 : allBlock (strideStep D) 664 3 = true := by decide +kernel
private theorem fixed664 : allBlock (verifyFixed D) 664 3 = true := by decide +kernel
private theorem rule672 : allBlock (strideStep D) 672 3 = true := by decide +kernel
private theorem fixed672 : allBlock (verifyFixed D) 672 3 = true := by decide +kernel
private theorem rule680 : allBlock (strideStep D) 680 3 = true := by decide +kernel
private theorem fixed680 : allBlock (verifyFixed D) 680 3 = true := by decide +kernel
private theorem rule688 : allBlock (strideStep D) 688 3 = true := by decide +kernel
private theorem fixed688 : allBlock (verifyFixed D) 688 3 = true := by decide +kernel
private theorem rule696 : allBlock (strideStep D) 696 3 = true := by decide +kernel
private theorem fixed696 : allBlock (verifyFixed D) 696 3 = true := by decide +kernel
private theorem rule704 : allBlock (strideStep D) 704 3 = true := by decide +kernel
private theorem fixed704 : allBlock (verifyFixed D) 704 3 = true := by decide +kernel
private theorem rule712 : allBlock (strideStep D) 712 3 = true := by decide +kernel
private theorem fixed712 : allBlock (verifyFixed D) 712 3 = true := by decide +kernel
private theorem rule720 : allBlock (strideStep D) 720 3 = true := by decide +kernel
private theorem fixed720 : allBlock (verifyFixed D) 720 3 = true := by decide +kernel
private theorem rule728 : allBlock (strideStep D) 728 3 = true := by decide +kernel
private theorem fixed728 : allBlock (verifyFixed D) 728 3 = true := by decide +kernel
private theorem rule736 : allBlock (strideStep D) 736 3 = true := by decide +kernel
private theorem fixed736 : allBlock (verifyFixed D) 736 3 = true := by decide +kernel
private theorem rule744 : allBlock (strideStep D) 744 3 = true := by decide +kernel
private theorem fixed744 : allBlock (verifyFixed D) 744 3 = true := by decide +kernel
private theorem rule752 : allBlock (strideStep D) 752 3 = true := by decide +kernel
private theorem fixed752 : allBlock (verifyFixed D) 752 3 = true := by decide +kernel
private theorem rule760 : allBlock (strideStep D) 760 3 = true := by decide +kernel
private theorem fixed760 : allBlock (verifyFixed D) 760 3 = true := by decide +kernel
private theorem rule768 : allBlock (strideStep D) 768 3 = true := by decide +kernel
private theorem fixed768 : allBlock (verifyFixed D) 768 3 = true := by decide +kernel
private theorem rule776 : allBlock (strideStep D) 776 3 = true := by decide +kernel
private theorem fixed776 : allBlock (verifyFixed D) 776 3 = true := by decide +kernel
private theorem rule784 : allBlock (strideStep D) 784 3 = true := by decide +kernel
private theorem fixed784 : allBlock (verifyFixed D) 784 3 = true := by decide +kernel
private theorem rule792 : allBlock (strideStep D) 792 3 = true := by decide +kernel
private theorem fixed792 : allBlock (verifyFixed D) 792 3 = true := by decide +kernel
private theorem rule800 : allBlock (strideStep D) 800 3 = true := by decide +kernel
private theorem fixed800 : allBlock (verifyFixed D) 800 3 = true := by decide +kernel
private theorem rule808 : allBlock (strideStep D) 808 3 = true := by decide +kernel
private theorem fixed808 : allBlock (verifyFixed D) 808 3 = true := by decide +kernel
private theorem rule816 : allBlock (strideStep D) 816 3 = true := by decide +kernel
private theorem fixed816 : allBlock (verifyFixed D) 816 3 = true := by decide +kernel
private theorem rule824 : allBlock (strideStep D) 824 3 = true := by decide +kernel
private theorem fixed824 : allBlock (verifyFixed D) 824 3 = true := by decide +kernel
private theorem rule832 : allBlock (strideStep D) 832 3 = true := by decide +kernel
private theorem fixed832 : allBlock (verifyFixed D) 832 3 = true := by decide +kernel
private theorem rule840 : allBlock (strideStep D) 840 3 = true := by decide +kernel
private theorem fixed840 : allBlock (verifyFixed D) 840 3 = true := by decide +kernel
private theorem rule848 : allBlock (strideStep D) 848 3 = true := by decide +kernel
private theorem fixed848 : allBlock (verifyFixed D) 848 3 = true := by decide +kernel
private theorem rule856 : allBlock (strideStep D) 856 3 = true := by decide +kernel
private theorem fixed856 : allBlock (verifyFixed D) 856 3 = true := by decide +kernel
private theorem rule864 : allBlock (strideStep D) 864 3 = true := by decide +kernel
private theorem fixed864 : allBlock (verifyFixed D) 864 3 = true := by decide +kernel
private theorem rule872 : allBlock (strideStep D) 872 3 = true := by decide +kernel
private theorem fixed872 : allBlock (verifyFixed D) 872 3 = true := by decide +kernel
private theorem rule880 : allBlock (strideStep D) 880 3 = true := by decide +kernel
private theorem fixed880 : allBlock (verifyFixed D) 880 3 = true := by decide +kernel
private theorem rule888 : allBlock (strideStep D) 888 3 = true := by decide +kernel
private theorem fixed888 : allBlock (verifyFixed D) 888 3 = true := by decide +kernel
private theorem rule896 : allBlock (strideStep D) 896 3 = true := by decide +kernel
private theorem fixed896 : allBlock (verifyFixed D) 896 3 = true := by decide +kernel
private theorem rule904 : allBlock (strideStep D) 904 3 = true := by decide +kernel
private theorem fixed904 : allBlock (verifyFixed D) 904 3 = true := by decide +kernel
private theorem rule912 : allBlock (strideStep D) 912 3 = true := by decide +kernel
private theorem fixed912 : allBlock (verifyFixed D) 912 3 = true := by decide +kernel
private theorem rule920 : allBlock (strideStep D) 920 3 = true := by decide +kernel
private theorem fixed920 : allBlock (verifyFixed D) 920 3 = true := by decide +kernel
private theorem rule928 : allBlock (strideStep D) 928 3 = true := by decide +kernel
private theorem fixed928 : allBlock (verifyFixed D) 928 3 = true := by decide +kernel
private theorem rule936 : allBlock (strideStep D) 936 3 = true := by decide +kernel
private theorem fixed936 : allBlock (verifyFixed D) 936 3 = true := by decide +kernel
private theorem rule944 : allBlock (strideStep D) 944 3 = true := by decide +kernel
private theorem fixed944 : allBlock (verifyFixed D) 944 3 = true := by decide +kernel
private theorem rule952 : allBlock (strideStep D) 952 3 = true := by decide +kernel
private theorem fixed952 : allBlock (verifyFixed D) 952 3 = true := by decide +kernel
private theorem rule960 : allBlock (strideStep D) 960 3 = true := by decide +kernel
private theorem fixed960 : allBlock (verifyFixed D) 960 3 = true := by decide +kernel
private theorem rule968 : allBlock (strideStep D) 968 3 = true := by decide +kernel
private theorem fixed968 : allBlock (verifyFixed D) 968 3 = true := by decide +kernel
private theorem rule976 : allBlock (strideStep D) 976 3 = true := by decide +kernel
private theorem fixed976 : allBlock (verifyFixed D) 976 3 = true := by decide +kernel
private theorem rule984 : allBlock (strideStep D) 984 3 = true := by decide +kernel
private theorem fixed984 : allBlock (verifyFixed D) 984 3 = true := by decide +kernel
private theorem rule992 : allBlock (strideStep D) 992 3 = true := by decide +kernel
private theorem fixed992 : allBlock (verifyFixed D) 992 3 = true := by decide +kernel
private theorem rule1000 : allBlock (strideStep D) 1000 3 = true := by decide +kernel
private theorem fixed1000 : allBlock (verifyFixed D) 1000 3 = true := by decide +kernel
private theorem rule1008 : allBlock (strideStep D) 1008 3 = true := by decide +kernel
private theorem fixed1008 : allBlock (verifyFixed D) 1008 3 = true := by decide +kernel
private theorem rule1016 : allBlock (strideStep D) 1016 3 = true := by decide +kernel
private theorem fixed1016 : allBlock (verifyFixed D) 1016 3 = true := by decide +kernel
theorem rules512 : Band (strideStep D) 512 1024 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule512) (band_block rule520)) (band_merge (band_block rule528) (band_block rule536))) (band_merge (band_merge (band_block rule544) (band_block rule552)) (band_merge (band_block rule560) (band_block rule568)))) (band_merge (band_merge (band_merge (band_block rule576) (band_block rule584)) (band_merge (band_block rule592) (band_block rule600))) (band_merge (band_merge (band_block rule608) (band_block rule616)) (band_merge (band_block rule624) (band_block rule632))))) (band_merge (band_merge (band_merge (band_merge (band_block rule640) (band_block rule648)) (band_merge (band_block rule656) (band_block rule664))) (band_merge (band_merge (band_block rule672) (band_block rule680)) (band_merge (band_block rule688) (band_block rule696)))) (band_merge (band_merge (band_merge (band_block rule704) (band_block rule712)) (band_merge (band_block rule720) (band_block rule728))) (band_merge (band_merge (band_block rule736) (band_block rule744)) (band_merge (band_block rule752) (band_block rule760)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule768) (band_block rule776)) (band_merge (band_block rule784) (band_block rule792))) (band_merge (band_merge (band_block rule800) (band_block rule808)) (band_merge (band_block rule816) (band_block rule824)))) (band_merge (band_merge (band_merge (band_block rule832) (band_block rule840)) (band_merge (band_block rule848) (band_block rule856))) (band_merge (band_merge (band_block rule864) (band_block rule872)) (band_merge (band_block rule880) (band_block rule888))))) (band_merge (band_merge (band_merge (band_merge (band_block rule896) (band_block rule904)) (band_merge (band_block rule912) (band_block rule920))) (band_merge (band_merge (band_block rule928) (band_block rule936)) (band_merge (band_block rule944) (band_block rule952)))) (band_merge (band_merge (band_merge (band_block rule960) (band_block rule968)) (band_merge (band_block rule976) (band_block rule984))) (band_merge (band_merge (band_block rule992) (band_block rule1000)) (band_merge (band_block rule1008) (band_block rule1016)))))))
theorem fixeds512 : Band (verifyFixed D) 512 1024 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed512) (band_block fixed520)) (band_merge (band_block fixed528) (band_block fixed536))) (band_merge (band_merge (band_block fixed544) (band_block fixed552)) (band_merge (band_block fixed560) (band_block fixed568)))) (band_merge (band_merge (band_merge (band_block fixed576) (band_block fixed584)) (band_merge (band_block fixed592) (band_block fixed600))) (band_merge (band_merge (band_block fixed608) (band_block fixed616)) (band_merge (band_block fixed624) (band_block fixed632))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed640) (band_block fixed648)) (band_merge (band_block fixed656) (band_block fixed664))) (band_merge (band_merge (band_block fixed672) (band_block fixed680)) (band_merge (band_block fixed688) (band_block fixed696)))) (band_merge (band_merge (band_merge (band_block fixed704) (band_block fixed712)) (band_merge (band_block fixed720) (band_block fixed728))) (band_merge (band_merge (band_block fixed736) (band_block fixed744)) (band_merge (band_block fixed752) (band_block fixed760)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed768) (band_block fixed776)) (band_merge (band_block fixed784) (band_block fixed792))) (band_merge (band_merge (band_block fixed800) (band_block fixed808)) (band_merge (band_block fixed816) (band_block fixed824)))) (band_merge (band_merge (band_merge (band_block fixed832) (band_block fixed840)) (band_merge (band_block fixed848) (band_block fixed856))) (band_merge (band_merge (band_block fixed864) (band_block fixed872)) (band_merge (band_block fixed880) (band_block fixed888))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed896) (band_block fixed904)) (band_merge (band_block fixed912) (band_block fixed920))) (band_merge (band_merge (band_block fixed928) (band_block fixed936)) (band_merge (band_block fixed944) (band_block fixed952)))) (band_merge (band_merge (band_merge (band_block fixed960) (band_block fixed968)) (band_merge (band_block fixed976) (band_block fixed984))) (band_merge (band_merge (band_block fixed992) (band_block fixed1000)) (band_merge (band_block fixed1008) (band_block fixed1016)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule1024 : allBlock (strideStep D) 1024 3 = true := by decide +kernel
private theorem fixed1024 : allBlock (verifyFixed D) 1024 3 = true := by decide +kernel
private theorem rule1032 : allBlock (strideStep D) 1032 3 = true := by decide +kernel
private theorem fixed1032 : allBlock (verifyFixed D) 1032 3 = true := by decide +kernel
private theorem rule1040 : allBlock (strideStep D) 1040 3 = true := by decide +kernel
private theorem fixed1040 : allBlock (verifyFixed D) 1040 3 = true := by decide +kernel
private theorem rule1048 : allBlock (strideStep D) 1048 3 = true := by decide +kernel
private theorem fixed1048 : allBlock (verifyFixed D) 1048 3 = true := by decide +kernel
private theorem rule1056 : allBlock (strideStep D) 1056 3 = true := by decide +kernel
private theorem fixed1056 : allBlock (verifyFixed D) 1056 3 = true := by decide +kernel
private theorem rule1064 : allBlock (strideStep D) 1064 3 = true := by decide +kernel
private theorem fixed1064 : allBlock (verifyFixed D) 1064 3 = true := by decide +kernel
private theorem rule1072 : allBlock (strideStep D) 1072 3 = true := by decide +kernel
private theorem fixed1072 : allBlock (verifyFixed D) 1072 3 = true := by decide +kernel
private theorem rule1080 : allBlock (strideStep D) 1080 3 = true := by decide +kernel
private theorem fixed1080 : allBlock (verifyFixed D) 1080 3 = true := by decide +kernel
private theorem rule1088 : allBlock (strideStep D) 1088 3 = true := by decide +kernel
private theorem fixed1088 : allBlock (verifyFixed D) 1088 3 = true := by decide +kernel
private theorem rule1096 : allBlock (strideStep D) 1096 3 = true := by decide +kernel
private theorem fixed1096 : allBlock (verifyFixed D) 1096 3 = true := by decide +kernel
private theorem rule1104 : allBlock (strideStep D) 1104 3 = true := by decide +kernel
private theorem fixed1104 : allBlock (verifyFixed D) 1104 3 = true := by decide +kernel
private theorem rule1112 : allBlock (strideStep D) 1112 3 = true := by decide +kernel
private theorem fixed1112 : allBlock (verifyFixed D) 1112 3 = true := by decide +kernel
private theorem rule1120 : allBlock (strideStep D) 1120 3 = true := by decide +kernel
private theorem fixed1120 : allBlock (verifyFixed D) 1120 3 = true := by decide +kernel
private theorem rule1128 : allBlock (strideStep D) 1128 3 = true := by decide +kernel
private theorem fixed1128 : allBlock (verifyFixed D) 1128 3 = true := by decide +kernel
private theorem rule1136 : allBlock (strideStep D) 1136 3 = true := by decide +kernel
private theorem fixed1136 : allBlock (verifyFixed D) 1136 3 = true := by decide +kernel
private theorem rule1144 : allBlock (strideStep D) 1144 3 = true := by decide +kernel
private theorem fixed1144 : allBlock (verifyFixed D) 1144 3 = true := by decide +kernel
private theorem rule1152 : allBlock (strideStep D) 1152 3 = true := by decide +kernel
private theorem fixed1152 : allBlock (verifyFixed D) 1152 3 = true := by decide +kernel
private theorem rule1160 : allBlock (strideStep D) 1160 3 = true := by decide +kernel
private theorem fixed1160 : allBlock (verifyFixed D) 1160 3 = true := by decide +kernel
private theorem rule1168 : allBlock (strideStep D) 1168 3 = true := by decide +kernel
private theorem fixed1168 : allBlock (verifyFixed D) 1168 3 = true := by decide +kernel
private theorem rule1176 : allBlock (strideStep D) 1176 3 = true := by decide +kernel
private theorem fixed1176 : allBlock (verifyFixed D) 1176 3 = true := by decide +kernel
private theorem rule1184 : allBlock (strideStep D) 1184 3 = true := by decide +kernel
private theorem fixed1184 : allBlock (verifyFixed D) 1184 3 = true := by decide +kernel
private theorem rule1192 : allBlock (strideStep D) 1192 3 = true := by decide +kernel
private theorem fixed1192 : allBlock (verifyFixed D) 1192 3 = true := by decide +kernel
private theorem rule1200 : allBlock (strideStep D) 1200 3 = true := by decide +kernel
private theorem fixed1200 : allBlock (verifyFixed D) 1200 3 = true := by decide +kernel
private theorem rule1208 : allBlock (strideStep D) 1208 3 = true := by decide +kernel
private theorem fixed1208 : allBlock (verifyFixed D) 1208 3 = true := by decide +kernel
private theorem rule1216 : allBlock (strideStep D) 1216 3 = true := by decide +kernel
private theorem fixed1216 : allBlock (verifyFixed D) 1216 3 = true := by decide +kernel
private theorem rule1224 : allBlock (strideStep D) 1224 3 = true := by decide +kernel
private theorem fixed1224 : allBlock (verifyFixed D) 1224 3 = true := by decide +kernel
private theorem rule1232 : allBlock (strideStep D) 1232 3 = true := by decide +kernel
private theorem fixed1232 : allBlock (verifyFixed D) 1232 3 = true := by decide +kernel
private theorem rule1240 : allBlock (strideStep D) 1240 3 = true := by decide +kernel
private theorem fixed1240 : allBlock (verifyFixed D) 1240 3 = true := by decide +kernel
private theorem rule1248 : allBlock (strideStep D) 1248 3 = true := by decide +kernel
private theorem fixed1248 : allBlock (verifyFixed D) 1248 3 = true := by decide +kernel
private theorem rule1256 : allBlock (strideStep D) 1256 3 = true := by decide +kernel
private theorem fixed1256 : allBlock (verifyFixed D) 1256 3 = true := by decide +kernel
private theorem rule1264 : allBlock (strideStep D) 1264 3 = true := by decide +kernel
private theorem fixed1264 : allBlock (verifyFixed D) 1264 3 = true := by decide +kernel
private theorem rule1272 : allBlock (strideStep D) 1272 3 = true := by decide +kernel
private theorem fixed1272 : allBlock (verifyFixed D) 1272 3 = true := by decide +kernel
private theorem rule1280 : allBlock (strideStep D) 1280 3 = true := by decide +kernel
private theorem fixed1280 : allBlock (verifyFixed D) 1280 3 = true := by decide +kernel
private theorem rule1288 : allBlock (strideStep D) 1288 3 = true := by decide +kernel
private theorem fixed1288 : allBlock (verifyFixed D) 1288 3 = true := by decide +kernel
private theorem rule1296 : allBlock (strideStep D) 1296 3 = true := by decide +kernel
private theorem fixed1296 : allBlock (verifyFixed D) 1296 3 = true := by decide +kernel
private theorem rule1304 : allBlock (strideStep D) 1304 3 = true := by decide +kernel
private theorem fixed1304 : allBlock (verifyFixed D) 1304 3 = true := by decide +kernel
private theorem rule1312 : allBlock (strideStep D) 1312 3 = true := by decide +kernel
private theorem fixed1312 : allBlock (verifyFixed D) 1312 3 = true := by decide +kernel
private theorem rule1320 : allBlock (strideStep D) 1320 3 = true := by decide +kernel
private theorem fixed1320 : allBlock (verifyFixed D) 1320 3 = true := by decide +kernel
private theorem rule1328 : allBlock (strideStep D) 1328 3 = true := by decide +kernel
private theorem fixed1328 : allBlock (verifyFixed D) 1328 3 = true := by decide +kernel
private theorem rule1336 : allBlock (strideStep D) 1336 3 = true := by decide +kernel
private theorem fixed1336 : allBlock (verifyFixed D) 1336 3 = true := by decide +kernel
private theorem rule1344 : allBlock (strideStep D) 1344 3 = true := by decide +kernel
private theorem fixed1344 : allBlock (verifyFixed D) 1344 3 = true := by decide +kernel
private theorem rule1352 : allBlock (strideStep D) 1352 3 = true := by decide +kernel
private theorem fixed1352 : allBlock (verifyFixed D) 1352 3 = true := by decide +kernel
private theorem rule1360 : allBlock (strideStep D) 1360 3 = true := by decide +kernel
private theorem fixed1360 : allBlock (verifyFixed D) 1360 3 = true := by decide +kernel
private theorem rule1368 : allBlock (strideStep D) 1368 3 = true := by decide +kernel
private theorem fixed1368 : allBlock (verifyFixed D) 1368 3 = true := by decide +kernel
private theorem rule1376 : allBlock (strideStep D) 1376 3 = true := by decide +kernel
private theorem fixed1376 : allBlock (verifyFixed D) 1376 3 = true := by decide +kernel
private theorem rule1384 : allBlock (strideStep D) 1384 3 = true := by decide +kernel
private theorem fixed1384 : allBlock (verifyFixed D) 1384 3 = true := by decide +kernel
private theorem rule1392 : allBlock (strideStep D) 1392 3 = true := by decide +kernel
private theorem fixed1392 : allBlock (verifyFixed D) 1392 3 = true := by decide +kernel
private theorem rule1400 : allBlock (strideStep D) 1400 3 = true := by decide +kernel
private theorem fixed1400 : allBlock (verifyFixed D) 1400 3 = true := by decide +kernel
private theorem rule1408 : allBlock (strideStep D) 1408 3 = true := by decide +kernel
private theorem fixed1408 : allBlock (verifyFixed D) 1408 3 = true := by decide +kernel
private theorem rule1416 : allBlock (strideStep D) 1416 3 = true := by decide +kernel
private theorem fixed1416 : allBlock (verifyFixed D) 1416 3 = true := by decide +kernel
private theorem rule1424 : allBlock (strideStep D) 1424 3 = true := by decide +kernel
private theorem fixed1424 : allBlock (verifyFixed D) 1424 3 = true := by decide +kernel
private theorem rule1432 : allBlock (strideStep D) 1432 3 = true := by decide +kernel
private theorem fixed1432 : allBlock (verifyFixed D) 1432 3 = true := by decide +kernel
private theorem rule1440 : allBlock (strideStep D) 1440 3 = true := by decide +kernel
private theorem fixed1440 : allBlock (verifyFixed D) 1440 3 = true := by decide +kernel
private theorem rule1448 : allBlock (strideStep D) 1448 3 = true := by decide +kernel
private theorem fixed1448 : allBlock (verifyFixed D) 1448 3 = true := by decide +kernel
private theorem rule1456 : allBlock (strideStep D) 1456 3 = true := by decide +kernel
private theorem fixed1456 : allBlock (verifyFixed D) 1456 3 = true := by decide +kernel
private theorem rule1464 : allBlock (strideStep D) 1464 3 = true := by decide +kernel
private theorem fixed1464 : allBlock (verifyFixed D) 1464 3 = true := by decide +kernel
private theorem rule1472 : allBlock (strideStep D) 1472 3 = true := by decide +kernel
private theorem fixed1472 : allBlock (verifyFixed D) 1472 3 = true := by decide +kernel
private theorem rule1480 : allBlock (strideStep D) 1480 3 = true := by decide +kernel
private theorem fixed1480 : allBlock (verifyFixed D) 1480 3 = true := by decide +kernel
private theorem rule1488 : allBlock (strideStep D) 1488 3 = true := by decide +kernel
private theorem fixed1488 : allBlock (verifyFixed D) 1488 3 = true := by decide +kernel
private theorem rule1496 : allBlock (strideStep D) 1496 3 = true := by decide +kernel
private theorem fixed1496 : allBlock (verifyFixed D) 1496 3 = true := by decide +kernel
private theorem rule1504 : allBlock (strideStep D) 1504 3 = true := by decide +kernel
private theorem fixed1504 : allBlock (verifyFixed D) 1504 3 = true := by decide +kernel
private theorem rule1512 : allBlock (strideStep D) 1512 3 = true := by decide +kernel
private theorem fixed1512 : allBlock (verifyFixed D) 1512 3 = true := by decide +kernel
private theorem rule1520 : allBlock (strideStep D) 1520 3 = true := by decide +kernel
private theorem fixed1520 : allBlock (verifyFixed D) 1520 3 = true := by decide +kernel
private theorem rule1528 : allBlock (strideStep D) 1528 3 = true := by decide +kernel
private theorem fixed1528 : allBlock (verifyFixed D) 1528 3 = true := by decide +kernel
theorem rules1024 : Band (strideStep D) 1024 1536 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule1024) (band_block rule1032)) (band_merge (band_block rule1040) (band_block rule1048))) (band_merge (band_merge (band_block rule1056) (band_block rule1064)) (band_merge (band_block rule1072) (band_block rule1080)))) (band_merge (band_merge (band_merge (band_block rule1088) (band_block rule1096)) (band_merge (band_block rule1104) (band_block rule1112))) (band_merge (band_merge (band_block rule1120) (band_block rule1128)) (band_merge (band_block rule1136) (band_block rule1144))))) (band_merge (band_merge (band_merge (band_merge (band_block rule1152) (band_block rule1160)) (band_merge (band_block rule1168) (band_block rule1176))) (band_merge (band_merge (band_block rule1184) (band_block rule1192)) (band_merge (band_block rule1200) (band_block rule1208)))) (band_merge (band_merge (band_merge (band_block rule1216) (band_block rule1224)) (band_merge (band_block rule1232) (band_block rule1240))) (band_merge (band_merge (band_block rule1248) (band_block rule1256)) (band_merge (band_block rule1264) (band_block rule1272)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule1280) (band_block rule1288)) (band_merge (band_block rule1296) (band_block rule1304))) (band_merge (band_merge (band_block rule1312) (band_block rule1320)) (band_merge (band_block rule1328) (band_block rule1336)))) (band_merge (band_merge (band_merge (band_block rule1344) (band_block rule1352)) (band_merge (band_block rule1360) (band_block rule1368))) (band_merge (band_merge (band_block rule1376) (band_block rule1384)) (band_merge (band_block rule1392) (band_block rule1400))))) (band_merge (band_merge (band_merge (band_merge (band_block rule1408) (band_block rule1416)) (band_merge (band_block rule1424) (band_block rule1432))) (band_merge (band_merge (band_block rule1440) (band_block rule1448)) (band_merge (band_block rule1456) (band_block rule1464)))) (band_merge (band_merge (band_merge (band_block rule1472) (band_block rule1480)) (band_merge (band_block rule1488) (band_block rule1496))) (band_merge (band_merge (band_block rule1504) (band_block rule1512)) (band_merge (band_block rule1520) (band_block rule1528)))))))
theorem fixeds1024 : Band (verifyFixed D) 1024 1536 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed1024) (band_block fixed1032)) (band_merge (band_block fixed1040) (band_block fixed1048))) (band_merge (band_merge (band_block fixed1056) (band_block fixed1064)) (band_merge (band_block fixed1072) (band_block fixed1080)))) (band_merge (band_merge (band_merge (band_block fixed1088) (band_block fixed1096)) (band_merge (band_block fixed1104) (band_block fixed1112))) (band_merge (band_merge (band_block fixed1120) (band_block fixed1128)) (band_merge (band_block fixed1136) (band_block fixed1144))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed1152) (band_block fixed1160)) (band_merge (band_block fixed1168) (band_block fixed1176))) (band_merge (band_merge (band_block fixed1184) (band_block fixed1192)) (band_merge (band_block fixed1200) (band_block fixed1208)))) (band_merge (band_merge (band_merge (band_block fixed1216) (band_block fixed1224)) (band_merge (band_block fixed1232) (band_block fixed1240))) (band_merge (band_merge (band_block fixed1248) (band_block fixed1256)) (band_merge (band_block fixed1264) (band_block fixed1272)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed1280) (band_block fixed1288)) (band_merge (band_block fixed1296) (band_block fixed1304))) (band_merge (band_merge (band_block fixed1312) (band_block fixed1320)) (band_merge (band_block fixed1328) (band_block fixed1336)))) (band_merge (band_merge (band_merge (band_block fixed1344) (band_block fixed1352)) (band_merge (band_block fixed1360) (band_block fixed1368))) (band_merge (band_merge (band_block fixed1376) (band_block fixed1384)) (band_merge (band_block fixed1392) (band_block fixed1400))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed1408) (band_block fixed1416)) (band_merge (band_block fixed1424) (band_block fixed1432))) (band_merge (band_merge (band_block fixed1440) (band_block fixed1448)) (band_merge (band_block fixed1456) (band_block fixed1464)))) (band_merge (band_merge (band_merge (band_block fixed1472) (band_block fixed1480)) (band_merge (band_block fixed1488) (band_block fixed1496))) (band_merge (band_merge (band_block fixed1504) (band_block fixed1512)) (band_merge (band_block fixed1520) (band_block fixed1528)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule1536 : allBlock (strideStep D) 1536 3 = true := by decide +kernel
private theorem fixed1536 : allBlock (verifyFixed D) 1536 3 = true := by decide +kernel
private theorem rule1544 : allBlock (strideStep D) 1544 3 = true := by decide +kernel
private theorem fixed1544 : allBlock (verifyFixed D) 1544 3 = true := by decide +kernel
private theorem rule1552 : allBlock (strideStep D) 1552 3 = true := by decide +kernel
private theorem fixed1552 : allBlock (verifyFixed D) 1552 3 = true := by decide +kernel
private theorem rule1560 : allBlock (strideStep D) 1560 3 = true := by decide +kernel
private theorem fixed1560 : allBlock (verifyFixed D) 1560 3 = true := by decide +kernel
private theorem rule1568 : allBlock (strideStep D) 1568 3 = true := by decide +kernel
private theorem fixed1568 : allBlock (verifyFixed D) 1568 3 = true := by decide +kernel
private theorem rule1576 : allBlock (strideStep D) 1576 3 = true := by decide +kernel
private theorem fixed1576 : allBlock (verifyFixed D) 1576 3 = true := by decide +kernel
private theorem rule1584 : allBlock (strideStep D) 1584 3 = true := by decide +kernel
private theorem fixed1584 : allBlock (verifyFixed D) 1584 3 = true := by decide +kernel
private theorem rule1592 : allBlock (strideStep D) 1592 3 = true := by decide +kernel
private theorem fixed1592 : allBlock (verifyFixed D) 1592 3 = true := by decide +kernel
private theorem rule1600 : allBlock (strideStep D) 1600 3 = true := by decide +kernel
private theorem fixed1600 : allBlock (verifyFixed D) 1600 3 = true := by decide +kernel
private theorem rule1608 : allBlock (strideStep D) 1608 3 = true := by decide +kernel
private theorem fixed1608 : allBlock (verifyFixed D) 1608 3 = true := by decide +kernel
private theorem rule1616 : allBlock (strideStep D) 1616 3 = true := by decide +kernel
private theorem fixed1616 : allBlock (verifyFixed D) 1616 3 = true := by decide +kernel
private theorem rule1624 : allBlock (strideStep D) 1624 3 = true := by decide +kernel
private theorem fixed1624 : allBlock (verifyFixed D) 1624 3 = true := by decide +kernel
private theorem rule1632 : allBlock (strideStep D) 1632 3 = true := by decide +kernel
private theorem fixed1632 : allBlock (verifyFixed D) 1632 3 = true := by decide +kernel
private theorem rule1640 : allBlock (strideStep D) 1640 3 = true := by decide +kernel
private theorem fixed1640 : allBlock (verifyFixed D) 1640 3 = true := by decide +kernel
private theorem rule1648 : allBlock (strideStep D) 1648 3 = true := by decide +kernel
private theorem fixed1648 : allBlock (verifyFixed D) 1648 3 = true := by decide +kernel
private theorem rule1656 : allBlock (strideStep D) 1656 3 = true := by decide +kernel
private theorem fixed1656 : allBlock (verifyFixed D) 1656 3 = true := by decide +kernel
private theorem rule1664 : allBlock (strideStep D) 1664 3 = true := by decide +kernel
private theorem fixed1664 : allBlock (verifyFixed D) 1664 3 = true := by decide +kernel
private theorem rule1672 : allBlock (strideStep D) 1672 3 = true := by decide +kernel
private theorem fixed1672 : allBlock (verifyFixed D) 1672 3 = true := by decide +kernel
private theorem rule1680 : allBlock (strideStep D) 1680 3 = true := by decide +kernel
private theorem fixed1680 : allBlock (verifyFixed D) 1680 3 = true := by decide +kernel
private theorem rule1688 : allBlock (strideStep D) 1688 3 = true := by decide +kernel
private theorem fixed1688 : allBlock (verifyFixed D) 1688 3 = true := by decide +kernel
private theorem rule1696 : allBlock (strideStep D) 1696 3 = true := by decide +kernel
private theorem fixed1696 : allBlock (verifyFixed D) 1696 3 = true := by decide +kernel
private theorem rule1704 : allBlock (strideStep D) 1704 3 = true := by decide +kernel
private theorem fixed1704 : allBlock (verifyFixed D) 1704 3 = true := by decide +kernel
private theorem rule1712 : allBlock (strideStep D) 1712 3 = true := by decide +kernel
private theorem fixed1712 : allBlock (verifyFixed D) 1712 3 = true := by decide +kernel
private theorem rule1720 : allBlock (strideStep D) 1720 3 = true := by decide +kernel
private theorem fixed1720 : allBlock (verifyFixed D) 1720 3 = true := by decide +kernel
private theorem rule1728 : allBlock (strideStep D) 1728 3 = true := by decide +kernel
private theorem fixed1728 : allBlock (verifyFixed D) 1728 3 = true := by decide +kernel
private theorem rule1736 : allBlock (strideStep D) 1736 3 = true := by decide +kernel
private theorem fixed1736 : allBlock (verifyFixed D) 1736 3 = true := by decide +kernel
private theorem rule1744 : allBlock (strideStep D) 1744 3 = true := by decide +kernel
private theorem fixed1744 : allBlock (verifyFixed D) 1744 3 = true := by decide +kernel
private theorem rule1752 : allBlock (strideStep D) 1752 3 = true := by decide +kernel
private theorem fixed1752 : allBlock (verifyFixed D) 1752 3 = true := by decide +kernel
private theorem rule1760 : allBlock (strideStep D) 1760 3 = true := by decide +kernel
private theorem fixed1760 : allBlock (verifyFixed D) 1760 3 = true := by decide +kernel
private theorem rule1768 : allBlock (strideStep D) 1768 3 = true := by decide +kernel
private theorem fixed1768 : allBlock (verifyFixed D) 1768 3 = true := by decide +kernel
private theorem rule1776 : allBlock (strideStep D) 1776 3 = true := by decide +kernel
private theorem fixed1776 : allBlock (verifyFixed D) 1776 3 = true := by decide +kernel
private theorem rule1784 : allBlock (strideStep D) 1784 3 = true := by decide +kernel
private theorem fixed1784 : allBlock (verifyFixed D) 1784 3 = true := by decide +kernel
private theorem rule1792 : allBlock (strideStep D) 1792 3 = true := by decide +kernel
private theorem fixed1792 : allBlock (verifyFixed D) 1792 3 = true := by decide +kernel
private theorem rule1800 : allBlock (strideStep D) 1800 3 = true := by decide +kernel
private theorem fixed1800 : allBlock (verifyFixed D) 1800 3 = true := by decide +kernel
private theorem rule1808 : allBlock (strideStep D) 1808 3 = true := by decide +kernel
private theorem fixed1808 : allBlock (verifyFixed D) 1808 3 = true := by decide +kernel
private theorem rule1816 : allBlock (strideStep D) 1816 3 = true := by decide +kernel
private theorem fixed1816 : allBlock (verifyFixed D) 1816 3 = true := by decide +kernel
private theorem rule1824 : allBlock (strideStep D) 1824 3 = true := by decide +kernel
private theorem fixed1824 : allBlock (verifyFixed D) 1824 3 = true := by decide +kernel
private theorem rule1832 : allBlock (strideStep D) 1832 3 = true := by decide +kernel
private theorem fixed1832 : allBlock (verifyFixed D) 1832 3 = true := by decide +kernel
private theorem rule1840 : allBlock (strideStep D) 1840 3 = true := by decide +kernel
private theorem fixed1840 : allBlock (verifyFixed D) 1840 3 = true := by decide +kernel
private theorem rule1848 : allBlock (strideStep D) 1848 3 = true := by decide +kernel
private theorem fixed1848 : allBlock (verifyFixed D) 1848 3 = true := by decide +kernel
private theorem rule1856 : allBlock (strideStep D) 1856 3 = true := by decide +kernel
private theorem fixed1856 : allBlock (verifyFixed D) 1856 3 = true := by decide +kernel
private theorem rule1864 : allBlock (strideStep D) 1864 3 = true := by decide +kernel
private theorem fixed1864 : allBlock (verifyFixed D) 1864 3 = true := by decide +kernel
private theorem rule1872 : allBlock (strideStep D) 1872 3 = true := by decide +kernel
private theorem fixed1872 : allBlock (verifyFixed D) 1872 3 = true := by decide +kernel
private theorem rule1880 : allBlock (strideStep D) 1880 3 = true := by decide +kernel
private theorem fixed1880 : allBlock (verifyFixed D) 1880 3 = true := by decide +kernel
private theorem rule1888 : allBlock (strideStep D) 1888 3 = true := by decide +kernel
private theorem fixed1888 : allBlock (verifyFixed D) 1888 3 = true := by decide +kernel
private theorem rule1896 : allBlock (strideStep D) 1896 3 = true := by decide +kernel
private theorem fixed1896 : allBlock (verifyFixed D) 1896 3 = true := by decide +kernel
private theorem rule1904 : allBlock (strideStep D) 1904 3 = true := by decide +kernel
private theorem fixed1904 : allBlock (verifyFixed D) 1904 3 = true := by decide +kernel
private theorem rule1912 : allBlock (strideStep D) 1912 3 = true := by decide +kernel
private theorem fixed1912 : allBlock (verifyFixed D) 1912 3 = true := by decide +kernel
private theorem rule1920 : allBlock (strideStep D) 1920 3 = true := by decide +kernel
private theorem fixed1920 : allBlock (verifyFixed D) 1920 3 = true := by decide +kernel
private theorem rule1928 : allBlock (strideStep D) 1928 3 = true := by decide +kernel
private theorem fixed1928 : allBlock (verifyFixed D) 1928 3 = true := by decide +kernel
private theorem rule1936 : allBlock (strideStep D) 1936 3 = true := by decide +kernel
private theorem fixed1936 : allBlock (verifyFixed D) 1936 3 = true := by decide +kernel
private theorem rule1944 : allBlock (strideStep D) 1944 3 = true := by decide +kernel
private theorem fixed1944 : allBlock (verifyFixed D) 1944 3 = true := by decide +kernel
private theorem rule1952 : allBlock (strideStep D) 1952 3 = true := by decide +kernel
private theorem fixed1952 : allBlock (verifyFixed D) 1952 3 = true := by decide +kernel
private theorem rule1960 : allBlock (strideStep D) 1960 3 = true := by decide +kernel
private theorem fixed1960 : allBlock (verifyFixed D) 1960 3 = true := by decide +kernel
private theorem rule1968 : allBlock (strideStep D) 1968 3 = true := by decide +kernel
private theorem fixed1968 : allBlock (verifyFixed D) 1968 3 = true := by decide +kernel
private theorem rule1976 : allBlock (strideStep D) 1976 3 = true := by decide +kernel
private theorem fixed1976 : allBlock (verifyFixed D) 1976 3 = true := by decide +kernel
private theorem rule1984 : allBlock (strideStep D) 1984 3 = true := by decide +kernel
private theorem fixed1984 : allBlock (verifyFixed D) 1984 3 = true := by decide +kernel
private theorem rule1992 : allBlock (strideStep D) 1992 3 = true := by decide +kernel
private theorem fixed1992 : allBlock (verifyFixed D) 1992 3 = true := by decide +kernel
private theorem rule2000 : allBlock (strideStep D) 2000 3 = true := by decide +kernel
private theorem fixed2000 : allBlock (verifyFixed D) 2000 3 = true := by decide +kernel
private theorem rule2008 : allBlock (strideStep D) 2008 3 = true := by decide +kernel
private theorem fixed2008 : allBlock (verifyFixed D) 2008 3 = true := by decide +kernel
private theorem rule2016 : allBlock (strideStep D) 2016 3 = true := by decide +kernel
private theorem fixed2016 : allBlock (verifyFixed D) 2016 3 = true := by decide +kernel
private theorem rule2024 : allBlock (strideStep D) 2024 3 = true := by decide +kernel
private theorem fixed2024 : allBlock (verifyFixed D) 2024 3 = true := by decide +kernel
private theorem rule2032 : allBlock (strideStep D) 2032 3 = true := by decide +kernel
private theorem fixed2032 : allBlock (verifyFixed D) 2032 3 = true := by decide +kernel
private theorem rule2040 : allBlock (strideStep D) 2040 3 = true := by decide +kernel
private theorem fixed2040 : allBlock (verifyFixed D) 2040 3 = true := by decide +kernel
theorem rules1536 : Band (strideStep D) 1536 2048 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule1536) (band_block rule1544)) (band_merge (band_block rule1552) (band_block rule1560))) (band_merge (band_merge (band_block rule1568) (band_block rule1576)) (band_merge (band_block rule1584) (band_block rule1592)))) (band_merge (band_merge (band_merge (band_block rule1600) (band_block rule1608)) (band_merge (band_block rule1616) (band_block rule1624))) (band_merge (band_merge (band_block rule1632) (band_block rule1640)) (band_merge (band_block rule1648) (band_block rule1656))))) (band_merge (band_merge (band_merge (band_merge (band_block rule1664) (band_block rule1672)) (band_merge (band_block rule1680) (band_block rule1688))) (band_merge (band_merge (band_block rule1696) (band_block rule1704)) (band_merge (band_block rule1712) (band_block rule1720)))) (band_merge (band_merge (band_merge (band_block rule1728) (band_block rule1736)) (band_merge (band_block rule1744) (band_block rule1752))) (band_merge (band_merge (band_block rule1760) (band_block rule1768)) (band_merge (band_block rule1776) (band_block rule1784)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule1792) (band_block rule1800)) (band_merge (band_block rule1808) (band_block rule1816))) (band_merge (band_merge (band_block rule1824) (band_block rule1832)) (band_merge (band_block rule1840) (band_block rule1848)))) (band_merge (band_merge (band_merge (band_block rule1856) (band_block rule1864)) (band_merge (band_block rule1872) (band_block rule1880))) (band_merge (band_merge (band_block rule1888) (band_block rule1896)) (band_merge (band_block rule1904) (band_block rule1912))))) (band_merge (band_merge (band_merge (band_merge (band_block rule1920) (band_block rule1928)) (band_merge (band_block rule1936) (band_block rule1944))) (band_merge (band_merge (band_block rule1952) (band_block rule1960)) (band_merge (band_block rule1968) (band_block rule1976)))) (band_merge (band_merge (band_merge (band_block rule1984) (band_block rule1992)) (band_merge (band_block rule2000) (band_block rule2008))) (band_merge (band_merge (band_block rule2016) (band_block rule2024)) (band_merge (band_block rule2032) (band_block rule2040)))))))
theorem fixeds1536 : Band (verifyFixed D) 1536 2048 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed1536) (band_block fixed1544)) (band_merge (band_block fixed1552) (band_block fixed1560))) (band_merge (band_merge (band_block fixed1568) (band_block fixed1576)) (band_merge (band_block fixed1584) (band_block fixed1592)))) (band_merge (band_merge (band_merge (band_block fixed1600) (band_block fixed1608)) (band_merge (band_block fixed1616) (band_block fixed1624))) (band_merge (band_merge (band_block fixed1632) (band_block fixed1640)) (band_merge (band_block fixed1648) (band_block fixed1656))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed1664) (band_block fixed1672)) (band_merge (band_block fixed1680) (band_block fixed1688))) (band_merge (band_merge (band_block fixed1696) (band_block fixed1704)) (band_merge (band_block fixed1712) (band_block fixed1720)))) (band_merge (band_merge (band_merge (band_block fixed1728) (band_block fixed1736)) (band_merge (band_block fixed1744) (band_block fixed1752))) (band_merge (band_merge (band_block fixed1760) (band_block fixed1768)) (band_merge (band_block fixed1776) (band_block fixed1784)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed1792) (band_block fixed1800)) (band_merge (band_block fixed1808) (band_block fixed1816))) (band_merge (band_merge (band_block fixed1824) (band_block fixed1832)) (band_merge (band_block fixed1840) (band_block fixed1848)))) (band_merge (band_merge (band_merge (band_block fixed1856) (band_block fixed1864)) (band_merge (band_block fixed1872) (band_block fixed1880))) (band_merge (band_merge (band_block fixed1888) (band_block fixed1896)) (band_merge (band_block fixed1904) (band_block fixed1912))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed1920) (band_block fixed1928)) (band_merge (band_block fixed1936) (band_block fixed1944))) (band_merge (band_merge (band_block fixed1952) (band_block fixed1960)) (band_merge (band_block fixed1968) (band_block fixed1976)))) (band_merge (band_merge (band_merge (band_block fixed1984) (band_block fixed1992)) (band_merge (band_block fixed2000) (band_block fixed2008))) (band_merge (band_merge (band_block fixed2016) (band_block fixed2024)) (band_merge (band_block fixed2032) (band_block fixed2040)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule2048 : allBlock (strideStep D) 2048 3 = true := by decide +kernel
private theorem fixed2048 : allBlock (verifyFixed D) 2048 3 = true := by decide +kernel
private theorem rule2056 : allBlock (strideStep D) 2056 3 = true := by decide +kernel
private theorem fixed2056 : allBlock (verifyFixed D) 2056 3 = true := by decide +kernel
private theorem rule2064 : allBlock (strideStep D) 2064 3 = true := by decide +kernel
private theorem fixed2064 : allBlock (verifyFixed D) 2064 3 = true := by decide +kernel
private theorem rule2072 : allBlock (strideStep D) 2072 3 = true := by decide +kernel
private theorem fixed2072 : allBlock (verifyFixed D) 2072 3 = true := by decide +kernel
private theorem rule2080 : allBlock (strideStep D) 2080 3 = true := by decide +kernel
private theorem fixed2080 : allBlock (verifyFixed D) 2080 3 = true := by decide +kernel
private theorem rule2088 : allBlock (strideStep D) 2088 3 = true := by decide +kernel
private theorem fixed2088 : allBlock (verifyFixed D) 2088 3 = true := by decide +kernel
private theorem rule2096 : allBlock (strideStep D) 2096 3 = true := by decide +kernel
private theorem fixed2096 : allBlock (verifyFixed D) 2096 3 = true := by decide +kernel
private theorem rule2104 : allBlock (strideStep D) 2104 3 = true := by decide +kernel
private theorem fixed2104 : allBlock (verifyFixed D) 2104 3 = true := by decide +kernel
private theorem rule2112 : allBlock (strideStep D) 2112 3 = true := by decide +kernel
private theorem fixed2112 : allBlock (verifyFixed D) 2112 3 = true := by decide +kernel
private theorem rule2120 : allBlock (strideStep D) 2120 3 = true := by decide +kernel
private theorem fixed2120 : allBlock (verifyFixed D) 2120 3 = true := by decide +kernel
private theorem rule2128 : allBlock (strideStep D) 2128 3 = true := by decide +kernel
private theorem fixed2128 : allBlock (verifyFixed D) 2128 3 = true := by decide +kernel
private theorem rule2136 : allBlock (strideStep D) 2136 3 = true := by decide +kernel
private theorem fixed2136 : allBlock (verifyFixed D) 2136 3 = true := by decide +kernel
private theorem rule2144 : allBlock (strideStep D) 2144 3 = true := by decide +kernel
private theorem fixed2144 : allBlock (verifyFixed D) 2144 3 = true := by decide +kernel
private theorem rule2152 : allBlock (strideStep D) 2152 3 = true := by decide +kernel
private theorem fixed2152 : allBlock (verifyFixed D) 2152 3 = true := by decide +kernel
private theorem rule2160 : allBlock (strideStep D) 2160 3 = true := by decide +kernel
private theorem fixed2160 : allBlock (verifyFixed D) 2160 3 = true := by decide +kernel
private theorem rule2168 : allBlock (strideStep D) 2168 3 = true := by decide +kernel
private theorem fixed2168 : allBlock (verifyFixed D) 2168 3 = true := by decide +kernel
private theorem rule2176 : allBlock (strideStep D) 2176 3 = true := by decide +kernel
private theorem fixed2176 : allBlock (verifyFixed D) 2176 3 = true := by decide +kernel
private theorem rule2184 : allBlock (strideStep D) 2184 3 = true := by decide +kernel
private theorem fixed2184 : allBlock (verifyFixed D) 2184 3 = true := by decide +kernel
private theorem rule2192 : allBlock (strideStep D) 2192 3 = true := by decide +kernel
private theorem fixed2192 : allBlock (verifyFixed D) 2192 3 = true := by decide +kernel
private theorem rule2200 : allBlock (strideStep D) 2200 3 = true := by decide +kernel
private theorem fixed2200 : allBlock (verifyFixed D) 2200 3 = true := by decide +kernel
private theorem rule2208 : allBlock (strideStep D) 2208 3 = true := by decide +kernel
private theorem fixed2208 : allBlock (verifyFixed D) 2208 3 = true := by decide +kernel
private theorem rule2216 : allBlock (strideStep D) 2216 3 = true := by decide +kernel
private theorem fixed2216 : allBlock (verifyFixed D) 2216 3 = true := by decide +kernel
private theorem rule2224 : allBlock (strideStep D) 2224 3 = true := by decide +kernel
private theorem fixed2224 : allBlock (verifyFixed D) 2224 3 = true := by decide +kernel
private theorem rule2232 : allBlock (strideStep D) 2232 3 = true := by decide +kernel
private theorem fixed2232 : allBlock (verifyFixed D) 2232 3 = true := by decide +kernel
private theorem rule2240 : allBlock (strideStep D) 2240 3 = true := by decide +kernel
private theorem fixed2240 : allBlock (verifyFixed D) 2240 3 = true := by decide +kernel
private theorem rule2248 : allBlock (strideStep D) 2248 3 = true := by decide +kernel
private theorem fixed2248 : allBlock (verifyFixed D) 2248 3 = true := by decide +kernel
private theorem rule2256 : allBlock (strideStep D) 2256 3 = true := by decide +kernel
private theorem fixed2256 : allBlock (verifyFixed D) 2256 3 = true := by decide +kernel
private theorem rule2264 : allBlock (strideStep D) 2264 3 = true := by decide +kernel
private theorem fixed2264 : allBlock (verifyFixed D) 2264 3 = true := by decide +kernel
private theorem rule2272 : allBlock (strideStep D) 2272 3 = true := by decide +kernel
private theorem fixed2272 : allBlock (verifyFixed D) 2272 3 = true := by decide +kernel
private theorem rule2280 : allBlock (strideStep D) 2280 3 = true := by decide +kernel
private theorem fixed2280 : allBlock (verifyFixed D) 2280 3 = true := by decide +kernel
private theorem rule2288 : allBlock (strideStep D) 2288 3 = true := by decide +kernel
private theorem fixed2288 : allBlock (verifyFixed D) 2288 3 = true := by decide +kernel
private theorem rule2296 : allBlock (strideStep D) 2296 3 = true := by decide +kernel
private theorem fixed2296 : allBlock (verifyFixed D) 2296 3 = true := by decide +kernel
private theorem rule2304 : allBlock (strideStep D) 2304 3 = true := by decide +kernel
private theorem fixed2304 : allBlock (verifyFixed D) 2304 3 = true := by decide +kernel
private theorem rule2312 : allBlock (strideStep D) 2312 3 = true := by decide +kernel
private theorem fixed2312 : allBlock (verifyFixed D) 2312 3 = true := by decide +kernel
private theorem rule2320 : allBlock (strideStep D) 2320 3 = true := by decide +kernel
private theorem fixed2320 : allBlock (verifyFixed D) 2320 3 = true := by decide +kernel
private theorem rule2328 : allBlock (strideStep D) 2328 3 = true := by decide +kernel
private theorem fixed2328 : allBlock (verifyFixed D) 2328 3 = true := by decide +kernel
private theorem rule2336 : allBlock (strideStep D) 2336 3 = true := by decide +kernel
private theorem fixed2336 : allBlock (verifyFixed D) 2336 3 = true := by decide +kernel
private theorem rule2344 : allBlock (strideStep D) 2344 3 = true := by decide +kernel
private theorem fixed2344 : allBlock (verifyFixed D) 2344 3 = true := by decide +kernel
private theorem rule2352 : allBlock (strideStep D) 2352 3 = true := by decide +kernel
private theorem fixed2352 : allBlock (verifyFixed D) 2352 3 = true := by decide +kernel
private theorem rule2360 : allBlock (strideStep D) 2360 3 = true := by decide +kernel
private theorem fixed2360 : allBlock (verifyFixed D) 2360 3 = true := by decide +kernel
private theorem rule2368 : allBlock (strideStep D) 2368 3 = true := by decide +kernel
private theorem fixed2368 : allBlock (verifyFixed D) 2368 3 = true := by decide +kernel
private theorem rule2376 : allBlock (strideStep D) 2376 3 = true := by decide +kernel
private theorem fixed2376 : allBlock (verifyFixed D) 2376 3 = true := by decide +kernel
private theorem rule2384 : allBlock (strideStep D) 2384 3 = true := by decide +kernel
private theorem fixed2384 : allBlock (verifyFixed D) 2384 3 = true := by decide +kernel
private theorem rule2392 : allBlock (strideStep D) 2392 3 = true := by decide +kernel
private theorem fixed2392 : allBlock (verifyFixed D) 2392 3 = true := by decide +kernel
private theorem rule2400 : allBlock (strideStep D) 2400 3 = true := by decide +kernel
private theorem fixed2400 : allBlock (verifyFixed D) 2400 3 = true := by decide +kernel
private theorem rule2408 : allBlock (strideStep D) 2408 3 = true := by decide +kernel
private theorem fixed2408 : allBlock (verifyFixed D) 2408 3 = true := by decide +kernel
private theorem rule2416 : allBlock (strideStep D) 2416 3 = true := by decide +kernel
private theorem fixed2416 : allBlock (verifyFixed D) 2416 3 = true := by decide +kernel
private theorem rule2424 : allBlock (strideStep D) 2424 3 = true := by decide +kernel
private theorem fixed2424 : allBlock (verifyFixed D) 2424 3 = true := by decide +kernel
private theorem rule2432 : allBlock (strideStep D) 2432 3 = true := by decide +kernel
private theorem fixed2432 : allBlock (verifyFixed D) 2432 3 = true := by decide +kernel
private theorem rule2440 : allBlock (strideStep D) 2440 3 = true := by decide +kernel
private theorem fixed2440 : allBlock (verifyFixed D) 2440 3 = true := by decide +kernel
private theorem rule2448 : allBlock (strideStep D) 2448 3 = true := by decide +kernel
private theorem fixed2448 : allBlock (verifyFixed D) 2448 3 = true := by decide +kernel
private theorem rule2456 : allBlock (strideStep D) 2456 3 = true := by decide +kernel
private theorem fixed2456 : allBlock (verifyFixed D) 2456 3 = true := by decide +kernel
private theorem rule2464 : allBlock (strideStep D) 2464 3 = true := by decide +kernel
private theorem fixed2464 : allBlock (verifyFixed D) 2464 3 = true := by decide +kernel
private theorem rule2472 : allBlock (strideStep D) 2472 3 = true := by decide +kernel
private theorem fixed2472 : allBlock (verifyFixed D) 2472 3 = true := by decide +kernel
private theorem rule2480 : allBlock (strideStep D) 2480 3 = true := by decide +kernel
private theorem fixed2480 : allBlock (verifyFixed D) 2480 3 = true := by decide +kernel
private theorem rule2488 : allBlock (strideStep D) 2488 3 = true := by decide +kernel
private theorem fixed2488 : allBlock (verifyFixed D) 2488 3 = true := by decide +kernel
private theorem rule2496 : allBlock (strideStep D) 2496 3 = true := by decide +kernel
private theorem fixed2496 : allBlock (verifyFixed D) 2496 3 = true := by decide +kernel
private theorem rule2504 : allBlock (strideStep D) 2504 3 = true := by decide +kernel
private theorem fixed2504 : allBlock (verifyFixed D) 2504 3 = true := by decide +kernel
private theorem rule2512 : allBlock (strideStep D) 2512 3 = true := by decide +kernel
private theorem fixed2512 : allBlock (verifyFixed D) 2512 3 = true := by decide +kernel
private theorem rule2520 : allBlock (strideStep D) 2520 3 = true := by decide +kernel
private theorem fixed2520 : allBlock (verifyFixed D) 2520 3 = true := by decide +kernel
private theorem rule2528 : allBlock (strideStep D) 2528 3 = true := by decide +kernel
private theorem fixed2528 : allBlock (verifyFixed D) 2528 3 = true := by decide +kernel
private theorem rule2536 : allBlock (strideStep D) 2536 3 = true := by decide +kernel
private theorem fixed2536 : allBlock (verifyFixed D) 2536 3 = true := by decide +kernel
private theorem rule2544 : allBlock (strideStep D) 2544 3 = true := by decide +kernel
private theorem fixed2544 : allBlock (verifyFixed D) 2544 3 = true := by decide +kernel
private theorem rule2552 : allBlock (strideStep D) 2552 3 = true := by decide +kernel
private theorem fixed2552 : allBlock (verifyFixed D) 2552 3 = true := by decide +kernel
theorem rules2048 : Band (strideStep D) 2048 2560 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule2048) (band_block rule2056)) (band_merge (band_block rule2064) (band_block rule2072))) (band_merge (band_merge (band_block rule2080) (band_block rule2088)) (band_merge (band_block rule2096) (band_block rule2104)))) (band_merge (band_merge (band_merge (band_block rule2112) (band_block rule2120)) (band_merge (band_block rule2128) (band_block rule2136))) (band_merge (band_merge (band_block rule2144) (band_block rule2152)) (band_merge (band_block rule2160) (band_block rule2168))))) (band_merge (band_merge (band_merge (band_merge (band_block rule2176) (band_block rule2184)) (band_merge (band_block rule2192) (band_block rule2200))) (band_merge (band_merge (band_block rule2208) (band_block rule2216)) (band_merge (band_block rule2224) (band_block rule2232)))) (band_merge (band_merge (band_merge (band_block rule2240) (band_block rule2248)) (band_merge (band_block rule2256) (band_block rule2264))) (band_merge (band_merge (band_block rule2272) (band_block rule2280)) (band_merge (band_block rule2288) (band_block rule2296)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule2304) (band_block rule2312)) (band_merge (band_block rule2320) (band_block rule2328))) (band_merge (band_merge (band_block rule2336) (band_block rule2344)) (band_merge (band_block rule2352) (band_block rule2360)))) (band_merge (band_merge (band_merge (band_block rule2368) (band_block rule2376)) (band_merge (band_block rule2384) (band_block rule2392))) (band_merge (band_merge (band_block rule2400) (band_block rule2408)) (band_merge (band_block rule2416) (band_block rule2424))))) (band_merge (band_merge (band_merge (band_merge (band_block rule2432) (band_block rule2440)) (band_merge (band_block rule2448) (band_block rule2456))) (band_merge (band_merge (band_block rule2464) (band_block rule2472)) (band_merge (band_block rule2480) (band_block rule2488)))) (band_merge (band_merge (band_merge (band_block rule2496) (band_block rule2504)) (band_merge (band_block rule2512) (band_block rule2520))) (band_merge (band_merge (band_block rule2528) (band_block rule2536)) (band_merge (band_block rule2544) (band_block rule2552)))))))
theorem fixeds2048 : Band (verifyFixed D) 2048 2560 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed2048) (band_block fixed2056)) (band_merge (band_block fixed2064) (band_block fixed2072))) (band_merge (band_merge (band_block fixed2080) (band_block fixed2088)) (band_merge (band_block fixed2096) (band_block fixed2104)))) (band_merge (band_merge (band_merge (band_block fixed2112) (band_block fixed2120)) (band_merge (band_block fixed2128) (band_block fixed2136))) (band_merge (band_merge (band_block fixed2144) (band_block fixed2152)) (band_merge (band_block fixed2160) (band_block fixed2168))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed2176) (band_block fixed2184)) (band_merge (band_block fixed2192) (band_block fixed2200))) (band_merge (band_merge (band_block fixed2208) (band_block fixed2216)) (band_merge (band_block fixed2224) (band_block fixed2232)))) (band_merge (band_merge (band_merge (band_block fixed2240) (band_block fixed2248)) (band_merge (band_block fixed2256) (band_block fixed2264))) (band_merge (band_merge (band_block fixed2272) (band_block fixed2280)) (band_merge (band_block fixed2288) (band_block fixed2296)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed2304) (band_block fixed2312)) (band_merge (band_block fixed2320) (band_block fixed2328))) (band_merge (band_merge (band_block fixed2336) (band_block fixed2344)) (band_merge (band_block fixed2352) (band_block fixed2360)))) (band_merge (band_merge (band_merge (band_block fixed2368) (band_block fixed2376)) (band_merge (band_block fixed2384) (band_block fixed2392))) (band_merge (band_merge (band_block fixed2400) (band_block fixed2408)) (band_merge (band_block fixed2416) (band_block fixed2424))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed2432) (band_block fixed2440)) (band_merge (band_block fixed2448) (band_block fixed2456))) (band_merge (band_merge (band_block fixed2464) (band_block fixed2472)) (band_merge (band_block fixed2480) (band_block fixed2488)))) (band_merge (band_merge (band_merge (band_block fixed2496) (band_block fixed2504)) (band_merge (band_block fixed2512) (band_block fixed2520))) (band_merge (band_merge (band_block fixed2528) (band_block fixed2536)) (band_merge (band_block fixed2544) (band_block fixed2552)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule2560 : allBlock (strideStep D) 2560 3 = true := by decide +kernel
private theorem fixed2560 : allBlock (verifyFixed D) 2560 3 = true := by decide +kernel
private theorem rule2568 : allBlock (strideStep D) 2568 3 = true := by decide +kernel
private theorem fixed2568 : allBlock (verifyFixed D) 2568 3 = true := by decide +kernel
private theorem rule2576 : allBlock (strideStep D) 2576 3 = true := by decide +kernel
private theorem fixed2576 : allBlock (verifyFixed D) 2576 3 = true := by decide +kernel
private theorem rule2584 : allBlock (strideStep D) 2584 3 = true := by decide +kernel
private theorem fixed2584 : allBlock (verifyFixed D) 2584 3 = true := by decide +kernel
private theorem rule2592 : allBlock (strideStep D) 2592 3 = true := by decide +kernel
private theorem fixed2592 : allBlock (verifyFixed D) 2592 3 = true := by decide +kernel
private theorem rule2600 : allBlock (strideStep D) 2600 3 = true := by decide +kernel
private theorem fixed2600 : allBlock (verifyFixed D) 2600 3 = true := by decide +kernel
private theorem rule2608 : allBlock (strideStep D) 2608 3 = true := by decide +kernel
private theorem fixed2608 : allBlock (verifyFixed D) 2608 3 = true := by decide +kernel
private theorem rule2616 : allBlock (strideStep D) 2616 3 = true := by decide +kernel
private theorem fixed2616 : allBlock (verifyFixed D) 2616 3 = true := by decide +kernel
private theorem rule2624 : allBlock (strideStep D) 2624 3 = true := by decide +kernel
private theorem fixed2624 : allBlock (verifyFixed D) 2624 3 = true := by decide +kernel
private theorem rule2632 : allBlock (strideStep D) 2632 3 = true := by decide +kernel
private theorem fixed2632 : allBlock (verifyFixed D) 2632 3 = true := by decide +kernel
private theorem rule2640 : allBlock (strideStep D) 2640 3 = true := by decide +kernel
private theorem fixed2640 : allBlock (verifyFixed D) 2640 3 = true := by decide +kernel
private theorem rule2648 : allBlock (strideStep D) 2648 3 = true := by decide +kernel
private theorem fixed2648 : allBlock (verifyFixed D) 2648 3 = true := by decide +kernel
private theorem rule2656 : allBlock (strideStep D) 2656 3 = true := by decide +kernel
private theorem fixed2656 : allBlock (verifyFixed D) 2656 3 = true := by decide +kernel
private theorem rule2664 : allBlock (strideStep D) 2664 3 = true := by decide +kernel
private theorem fixed2664 : allBlock (verifyFixed D) 2664 3 = true := by decide +kernel
private theorem rule2672 : allBlock (strideStep D) 2672 3 = true := by decide +kernel
private theorem fixed2672 : allBlock (verifyFixed D) 2672 3 = true := by decide +kernel
private theorem rule2680 : allBlock (strideStep D) 2680 3 = true := by decide +kernel
private theorem fixed2680 : allBlock (verifyFixed D) 2680 3 = true := by decide +kernel
private theorem rule2688 : allBlock (strideStep D) 2688 3 = true := by decide +kernel
private theorem fixed2688 : allBlock (verifyFixed D) 2688 3 = true := by decide +kernel
private theorem rule2696 : allBlock (strideStep D) 2696 3 = true := by decide +kernel
private theorem fixed2696 : allBlock (verifyFixed D) 2696 3 = true := by decide +kernel
private theorem rule2704 : allBlock (strideStep D) 2704 3 = true := by decide +kernel
private theorem fixed2704 : allBlock (verifyFixed D) 2704 3 = true := by decide +kernel
private theorem rule2712 : allBlock (strideStep D) 2712 3 = true := by decide +kernel
private theorem fixed2712 : allBlock (verifyFixed D) 2712 3 = true := by decide +kernel
private theorem rule2720 : allBlock (strideStep D) 2720 3 = true := by decide +kernel
private theorem fixed2720 : allBlock (verifyFixed D) 2720 3 = true := by decide +kernel
private theorem rule2728 : allBlock (strideStep D) 2728 3 = true := by decide +kernel
private theorem fixed2728 : allBlock (verifyFixed D) 2728 3 = true := by decide +kernel
private theorem rule2736 : allBlock (strideStep D) 2736 3 = true := by decide +kernel
private theorem fixed2736 : allBlock (verifyFixed D) 2736 3 = true := by decide +kernel
private theorem rule2744 : allBlock (strideStep D) 2744 3 = true := by decide +kernel
private theorem fixed2744 : allBlock (verifyFixed D) 2744 3 = true := by decide +kernel
private theorem rule2752 : allBlock (strideStep D) 2752 3 = true := by decide +kernel
private theorem fixed2752 : allBlock (verifyFixed D) 2752 3 = true := by decide +kernel
private theorem rule2760 : allBlock (strideStep D) 2760 3 = true := by decide +kernel
private theorem fixed2760 : allBlock (verifyFixed D) 2760 3 = true := by decide +kernel
private theorem rule2768 : allBlock (strideStep D) 2768 3 = true := by decide +kernel
private theorem fixed2768 : allBlock (verifyFixed D) 2768 3 = true := by decide +kernel
private theorem rule2776 : allBlock (strideStep D) 2776 3 = true := by decide +kernel
private theorem fixed2776 : allBlock (verifyFixed D) 2776 3 = true := by decide +kernel
private theorem rule2784 : allBlock (strideStep D) 2784 3 = true := by decide +kernel
private theorem fixed2784 : allBlock (verifyFixed D) 2784 3 = true := by decide +kernel
private theorem rule2792 : allBlock (strideStep D) 2792 3 = true := by decide +kernel
private theorem fixed2792 : allBlock (verifyFixed D) 2792 3 = true := by decide +kernel
private theorem rule2800 : allBlock (strideStep D) 2800 3 = true := by decide +kernel
private theorem fixed2800 : allBlock (verifyFixed D) 2800 3 = true := by decide +kernel
private theorem rule2808 : allBlock (strideStep D) 2808 3 = true := by decide +kernel
private theorem fixed2808 : allBlock (verifyFixed D) 2808 3 = true := by decide +kernel
private theorem rule2816 : allBlock (strideStep D) 2816 3 = true := by decide +kernel
private theorem fixed2816 : allBlock (verifyFixed D) 2816 3 = true := by decide +kernel
private theorem rule2824 : allBlock (strideStep D) 2824 3 = true := by decide +kernel
private theorem fixed2824 : allBlock (verifyFixed D) 2824 3 = true := by decide +kernel
private theorem rule2832 : allBlock (strideStep D) 2832 3 = true := by decide +kernel
private theorem fixed2832 : allBlock (verifyFixed D) 2832 3 = true := by decide +kernel
private theorem rule2840 : allBlock (strideStep D) 2840 3 = true := by decide +kernel
private theorem fixed2840 : allBlock (verifyFixed D) 2840 3 = true := by decide +kernel
private theorem rule2848 : allBlock (strideStep D) 2848 3 = true := by decide +kernel
private theorem fixed2848 : allBlock (verifyFixed D) 2848 3 = true := by decide +kernel
private theorem rule2856 : allBlock (strideStep D) 2856 3 = true := by decide +kernel
private theorem fixed2856 : allBlock (verifyFixed D) 2856 3 = true := by decide +kernel
private theorem rule2864 : allBlock (strideStep D) 2864 3 = true := by decide +kernel
private theorem fixed2864 : allBlock (verifyFixed D) 2864 3 = true := by decide +kernel
private theorem rule2872 : allBlock (strideStep D) 2872 3 = true := by decide +kernel
private theorem fixed2872 : allBlock (verifyFixed D) 2872 3 = true := by decide +kernel
private theorem rule2880 : allBlock (strideStep D) 2880 3 = true := by decide +kernel
private theorem fixed2880 : allBlock (verifyFixed D) 2880 3 = true := by decide +kernel
private theorem rule2888 : allBlock (strideStep D) 2888 3 = true := by decide +kernel
private theorem fixed2888 : allBlock (verifyFixed D) 2888 3 = true := by decide +kernel
private theorem rule2896 : allBlock (strideStep D) 2896 3 = true := by decide +kernel
private theorem fixed2896 : allBlock (verifyFixed D) 2896 3 = true := by decide +kernel
private theorem rule2904 : allBlock (strideStep D) 2904 3 = true := by decide +kernel
private theorem fixed2904 : allBlock (verifyFixed D) 2904 3 = true := by decide +kernel
private theorem rule2912 : allBlock (strideStep D) 2912 3 = true := by decide +kernel
private theorem fixed2912 : allBlock (verifyFixed D) 2912 3 = true := by decide +kernel
private theorem rule2920 : allBlock (strideStep D) 2920 3 = true := by decide +kernel
private theorem fixed2920 : allBlock (verifyFixed D) 2920 3 = true := by decide +kernel
private theorem rule2928 : allBlock (strideStep D) 2928 3 = true := by decide +kernel
private theorem fixed2928 : allBlock (verifyFixed D) 2928 3 = true := by decide +kernel
private theorem rule2936 : allBlock (strideStep D) 2936 3 = true := by decide +kernel
private theorem fixed2936 : allBlock (verifyFixed D) 2936 3 = true := by decide +kernel
private theorem rule2944 : allBlock (strideStep D) 2944 3 = true := by decide +kernel
private theorem fixed2944 : allBlock (verifyFixed D) 2944 3 = true := by decide +kernel
private theorem rule2952 : allBlock (strideStep D) 2952 3 = true := by decide +kernel
private theorem fixed2952 : allBlock (verifyFixed D) 2952 3 = true := by decide +kernel
private theorem rule2960 : allBlock (strideStep D) 2960 3 = true := by decide +kernel
private theorem fixed2960 : allBlock (verifyFixed D) 2960 3 = true := by decide +kernel
private theorem rule2968 : allBlock (strideStep D) 2968 3 = true := by decide +kernel
private theorem fixed2968 : allBlock (verifyFixed D) 2968 3 = true := by decide +kernel
private theorem rule2976 : allBlock (strideStep D) 2976 3 = true := by decide +kernel
private theorem fixed2976 : allBlock (verifyFixed D) 2976 3 = true := by decide +kernel
private theorem rule2984 : allBlock (strideStep D) 2984 3 = true := by decide +kernel
private theorem fixed2984 : allBlock (verifyFixed D) 2984 3 = true := by decide +kernel
private theorem rule2992 : allBlock (strideStep D) 2992 3 = true := by decide +kernel
private theorem fixed2992 : allBlock (verifyFixed D) 2992 3 = true := by decide +kernel
private theorem rule3000 : allBlock (strideStep D) 3000 3 = true := by decide +kernel
private theorem fixed3000 : allBlock (verifyFixed D) 3000 3 = true := by decide +kernel
private theorem rule3008 : allBlock (strideStep D) 3008 3 = true := by decide +kernel
private theorem fixed3008 : allBlock (verifyFixed D) 3008 3 = true := by decide +kernel
private theorem rule3016 : allBlock (strideStep D) 3016 3 = true := by decide +kernel
private theorem fixed3016 : allBlock (verifyFixed D) 3016 3 = true := by decide +kernel
private theorem rule3024 : allBlock (strideStep D) 3024 3 = true := by decide +kernel
private theorem fixed3024 : allBlock (verifyFixed D) 3024 3 = true := by decide +kernel
private theorem rule3032 : allBlock (strideStep D) 3032 3 = true := by decide +kernel
private theorem fixed3032 : allBlock (verifyFixed D) 3032 3 = true := by decide +kernel
private theorem rule3040 : allBlock (strideStep D) 3040 3 = true := by decide +kernel
private theorem fixed3040 : allBlock (verifyFixed D) 3040 3 = true := by decide +kernel
private theorem rule3048 : allBlock (strideStep D) 3048 3 = true := by decide +kernel
private theorem fixed3048 : allBlock (verifyFixed D) 3048 3 = true := by decide +kernel
private theorem rule3056 : allBlock (strideStep D) 3056 3 = true := by decide +kernel
private theorem fixed3056 : allBlock (verifyFixed D) 3056 3 = true := by decide +kernel
private theorem rule3064 : allBlock (strideStep D) 3064 3 = true := by decide +kernel
private theorem fixed3064 : allBlock (verifyFixed D) 3064 3 = true := by decide +kernel
theorem rules2560 : Band (strideStep D) 2560 3072 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule2560) (band_block rule2568)) (band_merge (band_block rule2576) (band_block rule2584))) (band_merge (band_merge (band_block rule2592) (band_block rule2600)) (band_merge (band_block rule2608) (band_block rule2616)))) (band_merge (band_merge (band_merge (band_block rule2624) (band_block rule2632)) (band_merge (band_block rule2640) (band_block rule2648))) (band_merge (band_merge (band_block rule2656) (band_block rule2664)) (band_merge (band_block rule2672) (band_block rule2680))))) (band_merge (band_merge (band_merge (band_merge (band_block rule2688) (band_block rule2696)) (band_merge (band_block rule2704) (band_block rule2712))) (band_merge (band_merge (band_block rule2720) (band_block rule2728)) (band_merge (band_block rule2736) (band_block rule2744)))) (band_merge (band_merge (band_merge (band_block rule2752) (band_block rule2760)) (band_merge (band_block rule2768) (band_block rule2776))) (band_merge (band_merge (band_block rule2784) (band_block rule2792)) (band_merge (band_block rule2800) (band_block rule2808)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule2816) (band_block rule2824)) (band_merge (band_block rule2832) (band_block rule2840))) (band_merge (band_merge (band_block rule2848) (band_block rule2856)) (band_merge (band_block rule2864) (band_block rule2872)))) (band_merge (band_merge (band_merge (band_block rule2880) (band_block rule2888)) (band_merge (band_block rule2896) (band_block rule2904))) (band_merge (band_merge (band_block rule2912) (band_block rule2920)) (band_merge (band_block rule2928) (band_block rule2936))))) (band_merge (band_merge (band_merge (band_merge (band_block rule2944) (band_block rule2952)) (band_merge (band_block rule2960) (band_block rule2968))) (band_merge (band_merge (band_block rule2976) (band_block rule2984)) (band_merge (band_block rule2992) (band_block rule3000)))) (band_merge (band_merge (band_merge (band_block rule3008) (band_block rule3016)) (band_merge (band_block rule3024) (band_block rule3032))) (band_merge (band_merge (band_block rule3040) (band_block rule3048)) (band_merge (band_block rule3056) (band_block rule3064)))))))
theorem fixeds2560 : Band (verifyFixed D) 2560 3072 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed2560) (band_block fixed2568)) (band_merge (band_block fixed2576) (band_block fixed2584))) (band_merge (band_merge (band_block fixed2592) (band_block fixed2600)) (band_merge (band_block fixed2608) (band_block fixed2616)))) (band_merge (band_merge (band_merge (band_block fixed2624) (band_block fixed2632)) (band_merge (band_block fixed2640) (band_block fixed2648))) (band_merge (band_merge (band_block fixed2656) (band_block fixed2664)) (band_merge (band_block fixed2672) (band_block fixed2680))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed2688) (band_block fixed2696)) (band_merge (band_block fixed2704) (band_block fixed2712))) (band_merge (band_merge (band_block fixed2720) (band_block fixed2728)) (band_merge (band_block fixed2736) (band_block fixed2744)))) (band_merge (band_merge (band_merge (band_block fixed2752) (band_block fixed2760)) (band_merge (band_block fixed2768) (band_block fixed2776))) (band_merge (band_merge (band_block fixed2784) (band_block fixed2792)) (band_merge (band_block fixed2800) (band_block fixed2808)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed2816) (band_block fixed2824)) (band_merge (band_block fixed2832) (band_block fixed2840))) (band_merge (band_merge (band_block fixed2848) (band_block fixed2856)) (band_merge (band_block fixed2864) (band_block fixed2872)))) (band_merge (band_merge (band_merge (band_block fixed2880) (band_block fixed2888)) (band_merge (band_block fixed2896) (band_block fixed2904))) (band_merge (band_merge (band_block fixed2912) (band_block fixed2920)) (band_merge (band_block fixed2928) (band_block fixed2936))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed2944) (band_block fixed2952)) (band_merge (band_block fixed2960) (band_block fixed2968))) (band_merge (band_merge (band_block fixed2976) (band_block fixed2984)) (band_merge (band_block fixed2992) (band_block fixed3000)))) (band_merge (band_merge (band_merge (band_block fixed3008) (band_block fixed3016)) (band_merge (band_block fixed3024) (band_block fixed3032))) (band_merge (band_merge (band_block fixed3040) (band_block fixed3048)) (band_merge (band_block fixed3056) (band_block fixed3064)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule3072 : allBlock (strideStep D) 3072 3 = true := by decide +kernel
private theorem fixed3072 : allBlock (verifyFixed D) 3072 3 = true := by decide +kernel
private theorem rule3080 : allBlock (strideStep D) 3080 3 = true := by decide +kernel
private theorem fixed3080 : allBlock (verifyFixed D) 3080 3 = true := by decide +kernel
private theorem rule3088 : allBlock (strideStep D) 3088 3 = true := by decide +kernel
private theorem fixed3088 : allBlock (verifyFixed D) 3088 3 = true := by decide +kernel
private theorem rule3096 : allBlock (strideStep D) 3096 3 = true := by decide +kernel
private theorem fixed3096 : allBlock (verifyFixed D) 3096 3 = true := by decide +kernel
private theorem rule3104 : allBlock (strideStep D) 3104 3 = true := by decide +kernel
private theorem fixed3104 : allBlock (verifyFixed D) 3104 3 = true := by decide +kernel
private theorem rule3112 : allBlock (strideStep D) 3112 3 = true := by decide +kernel
private theorem fixed3112 : allBlock (verifyFixed D) 3112 3 = true := by decide +kernel
private theorem rule3120 : allBlock (strideStep D) 3120 3 = true := by decide +kernel
private theorem fixed3120 : allBlock (verifyFixed D) 3120 3 = true := by decide +kernel
private theorem rule3128 : allBlock (strideStep D) 3128 3 = true := by decide +kernel
private theorem fixed3128 : allBlock (verifyFixed D) 3128 3 = true := by decide +kernel
private theorem rule3136 : allBlock (strideStep D) 3136 3 = true := by decide +kernel
private theorem fixed3136 : allBlock (verifyFixed D) 3136 3 = true := by decide +kernel
private theorem rule3144 : allBlock (strideStep D) 3144 3 = true := by decide +kernel
private theorem fixed3144 : allBlock (verifyFixed D) 3144 3 = true := by decide +kernel
private theorem rule3152 : allBlock (strideStep D) 3152 3 = true := by decide +kernel
private theorem fixed3152 : allBlock (verifyFixed D) 3152 3 = true := by decide +kernel
private theorem rule3160 : allBlock (strideStep D) 3160 3 = true := by decide +kernel
private theorem fixed3160 : allBlock (verifyFixed D) 3160 3 = true := by decide +kernel
private theorem rule3168 : allBlock (strideStep D) 3168 3 = true := by decide +kernel
private theorem fixed3168 : allBlock (verifyFixed D) 3168 3 = true := by decide +kernel
private theorem rule3176 : allBlock (strideStep D) 3176 3 = true := by decide +kernel
private theorem fixed3176 : allBlock (verifyFixed D) 3176 3 = true := by decide +kernel
private theorem rule3184 : allBlock (strideStep D) 3184 3 = true := by decide +kernel
private theorem fixed3184 : allBlock (verifyFixed D) 3184 3 = true := by decide +kernel
private theorem rule3192 : allBlock (strideStep D) 3192 3 = true := by decide +kernel
private theorem fixed3192 : allBlock (verifyFixed D) 3192 3 = true := by decide +kernel
private theorem rule3200 : allBlock (strideStep D) 3200 3 = true := by decide +kernel
private theorem fixed3200 : allBlock (verifyFixed D) 3200 3 = true := by decide +kernel
private theorem rule3208 : allBlock (strideStep D) 3208 3 = true := by decide +kernel
private theorem fixed3208 : allBlock (verifyFixed D) 3208 3 = true := by decide +kernel
private theorem rule3216 : allBlock (strideStep D) 3216 3 = true := by decide +kernel
private theorem fixed3216 : allBlock (verifyFixed D) 3216 3 = true := by decide +kernel
private theorem rule3224 : allBlock (strideStep D) 3224 3 = true := by decide +kernel
private theorem fixed3224 : allBlock (verifyFixed D) 3224 3 = true := by decide +kernel
private theorem rule3232 : allBlock (strideStep D) 3232 3 = true := by decide +kernel
private theorem fixed3232 : allBlock (verifyFixed D) 3232 3 = true := by decide +kernel
private theorem rule3240 : allBlock (strideStep D) 3240 3 = true := by decide +kernel
private theorem fixed3240 : allBlock (verifyFixed D) 3240 3 = true := by decide +kernel
private theorem rule3248 : allBlock (strideStep D) 3248 3 = true := by decide +kernel
private theorem fixed3248 : allBlock (verifyFixed D) 3248 3 = true := by decide +kernel
private theorem rule3256 : allBlock (strideStep D) 3256 3 = true := by decide +kernel
private theorem fixed3256 : allBlock (verifyFixed D) 3256 3 = true := by decide +kernel
private theorem rule3264 : allBlock (strideStep D) 3264 3 = true := by decide +kernel
private theorem fixed3264 : allBlock (verifyFixed D) 3264 3 = true := by decide +kernel
private theorem rule3272 : allBlock (strideStep D) 3272 3 = true := by decide +kernel
private theorem fixed3272 : allBlock (verifyFixed D) 3272 3 = true := by decide +kernel
private theorem rule3280 : allBlock (strideStep D) 3280 3 = true := by decide +kernel
private theorem fixed3280 : allBlock (verifyFixed D) 3280 3 = true := by decide +kernel
private theorem rule3288 : allBlock (strideStep D) 3288 3 = true := by decide +kernel
private theorem fixed3288 : allBlock (verifyFixed D) 3288 3 = true := by decide +kernel
private theorem rule3296 : allBlock (strideStep D) 3296 3 = true := by decide +kernel
private theorem fixed3296 : allBlock (verifyFixed D) 3296 3 = true := by decide +kernel
private theorem rule3304 : allBlock (strideStep D) 3304 3 = true := by decide +kernel
private theorem fixed3304 : allBlock (verifyFixed D) 3304 3 = true := by decide +kernel
private theorem rule3312 : allBlock (strideStep D) 3312 3 = true := by decide +kernel
private theorem fixed3312 : allBlock (verifyFixed D) 3312 3 = true := by decide +kernel
private theorem rule3320 : allBlock (strideStep D) 3320 3 = true := by decide +kernel
private theorem fixed3320 : allBlock (verifyFixed D) 3320 3 = true := by decide +kernel
private theorem rule3328 : allBlock (strideStep D) 3328 3 = true := by decide +kernel
private theorem fixed3328 : allBlock (verifyFixed D) 3328 3 = true := by decide +kernel
private theorem rule3336 : allBlock (strideStep D) 3336 3 = true := by decide +kernel
private theorem fixed3336 : allBlock (verifyFixed D) 3336 3 = true := by decide +kernel
private theorem rule3344 : allBlock (strideStep D) 3344 3 = true := by decide +kernel
private theorem fixed3344 : allBlock (verifyFixed D) 3344 3 = true := by decide +kernel
private theorem rule3352 : allBlock (strideStep D) 3352 3 = true := by decide +kernel
private theorem fixed3352 : allBlock (verifyFixed D) 3352 3 = true := by decide +kernel
private theorem rule3360 : allBlock (strideStep D) 3360 3 = true := by decide +kernel
private theorem fixed3360 : allBlock (verifyFixed D) 3360 3 = true := by decide +kernel
private theorem rule3368 : allBlock (strideStep D) 3368 3 = true := by decide +kernel
private theorem fixed3368 : allBlock (verifyFixed D) 3368 3 = true := by decide +kernel
private theorem rule3376 : allBlock (strideStep D) 3376 3 = true := by decide +kernel
private theorem fixed3376 : allBlock (verifyFixed D) 3376 3 = true := by decide +kernel
private theorem rule3384 : allBlock (strideStep D) 3384 3 = true := by decide +kernel
private theorem fixed3384 : allBlock (verifyFixed D) 3384 3 = true := by decide +kernel
private theorem rule3392 : allBlock (strideStep D) 3392 3 = true := by decide +kernel
private theorem fixed3392 : allBlock (verifyFixed D) 3392 3 = true := by decide +kernel
private theorem rule3400 : allBlock (strideStep D) 3400 3 = true := by decide +kernel
private theorem fixed3400 : allBlock (verifyFixed D) 3400 3 = true := by decide +kernel
private theorem rule3408 : allBlock (strideStep D) 3408 3 = true := by decide +kernel
private theorem fixed3408 : allBlock (verifyFixed D) 3408 3 = true := by decide +kernel
private theorem rule3416 : allBlock (strideStep D) 3416 3 = true := by decide +kernel
private theorem fixed3416 : allBlock (verifyFixed D) 3416 3 = true := by decide +kernel
private theorem rule3424 : allBlock (strideStep D) 3424 3 = true := by decide +kernel
private theorem fixed3424 : allBlock (verifyFixed D) 3424 3 = true := by decide +kernel
private theorem rule3432 : allBlock (strideStep D) 3432 3 = true := by decide +kernel
private theorem fixed3432 : allBlock (verifyFixed D) 3432 3 = true := by decide +kernel
private theorem rule3440 : allBlock (strideStep D) 3440 3 = true := by decide +kernel
private theorem fixed3440 : allBlock (verifyFixed D) 3440 3 = true := by decide +kernel
private theorem rule3448 : allBlock (strideStep D) 3448 3 = true := by decide +kernel
private theorem fixed3448 : allBlock (verifyFixed D) 3448 3 = true := by decide +kernel
private theorem rule3456 : allBlock (strideStep D) 3456 3 = true := by decide +kernel
private theorem fixed3456 : allBlock (verifyFixed D) 3456 3 = true := by decide +kernel
private theorem rule3464 : allBlock (strideStep D) 3464 3 = true := by decide +kernel
private theorem fixed3464 : allBlock (verifyFixed D) 3464 3 = true := by decide +kernel
private theorem rule3472 : allBlock (strideStep D) 3472 3 = true := by decide +kernel
private theorem fixed3472 : allBlock (verifyFixed D) 3472 3 = true := by decide +kernel
private theorem rule3480 : allBlock (strideStep D) 3480 3 = true := by decide +kernel
private theorem fixed3480 : allBlock (verifyFixed D) 3480 3 = true := by decide +kernel
private theorem rule3488 : allBlock (strideStep D) 3488 3 = true := by decide +kernel
private theorem fixed3488 : allBlock (verifyFixed D) 3488 3 = true := by decide +kernel
private theorem rule3496 : allBlock (strideStep D) 3496 3 = true := by decide +kernel
private theorem fixed3496 : allBlock (verifyFixed D) 3496 3 = true := by decide +kernel
private theorem rule3504 : allBlock (strideStep D) 3504 3 = true := by decide +kernel
private theorem fixed3504 : allBlock (verifyFixed D) 3504 3 = true := by decide +kernel
private theorem rule3512 : allBlock (strideStep D) 3512 3 = true := by decide +kernel
private theorem fixed3512 : allBlock (verifyFixed D) 3512 3 = true := by decide +kernel
private theorem rule3520 : allBlock (strideStep D) 3520 3 = true := by decide +kernel
private theorem fixed3520 : allBlock (verifyFixed D) 3520 3 = true := by decide +kernel
private theorem rule3528 : allBlock (strideStep D) 3528 3 = true := by decide +kernel
private theorem fixed3528 : allBlock (verifyFixed D) 3528 3 = true := by decide +kernel
private theorem rule3536 : allBlock (strideStep D) 3536 3 = true := by decide +kernel
private theorem fixed3536 : allBlock (verifyFixed D) 3536 3 = true := by decide +kernel
private theorem rule3544 : allBlock (strideStep D) 3544 3 = true := by decide +kernel
private theorem fixed3544 : allBlock (verifyFixed D) 3544 3 = true := by decide +kernel
private theorem rule3552 : allBlock (strideStep D) 3552 3 = true := by decide +kernel
private theorem fixed3552 : allBlock (verifyFixed D) 3552 3 = true := by decide +kernel
private theorem rule3560 : allBlock (strideStep D) 3560 3 = true := by decide +kernel
private theorem fixed3560 : allBlock (verifyFixed D) 3560 3 = true := by decide +kernel
private theorem rule3568 : allBlock (strideStep D) 3568 3 = true := by decide +kernel
private theorem fixed3568 : allBlock (verifyFixed D) 3568 3 = true := by decide +kernel
private theorem rule3576 : allBlock (strideStep D) 3576 3 = true := by decide +kernel
private theorem fixed3576 : allBlock (verifyFixed D) 3576 3 = true := by decide +kernel
theorem rules3072 : Band (strideStep D) 3072 3584 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule3072) (band_block rule3080)) (band_merge (band_block rule3088) (band_block rule3096))) (band_merge (band_merge (band_block rule3104) (band_block rule3112)) (band_merge (band_block rule3120) (band_block rule3128)))) (band_merge (band_merge (band_merge (band_block rule3136) (band_block rule3144)) (band_merge (band_block rule3152) (band_block rule3160))) (band_merge (band_merge (band_block rule3168) (band_block rule3176)) (band_merge (band_block rule3184) (band_block rule3192))))) (band_merge (band_merge (band_merge (band_merge (band_block rule3200) (band_block rule3208)) (band_merge (band_block rule3216) (band_block rule3224))) (band_merge (band_merge (band_block rule3232) (band_block rule3240)) (band_merge (band_block rule3248) (band_block rule3256)))) (band_merge (band_merge (band_merge (band_block rule3264) (band_block rule3272)) (band_merge (band_block rule3280) (band_block rule3288))) (band_merge (band_merge (band_block rule3296) (band_block rule3304)) (band_merge (band_block rule3312) (band_block rule3320)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule3328) (band_block rule3336)) (band_merge (band_block rule3344) (band_block rule3352))) (band_merge (band_merge (band_block rule3360) (band_block rule3368)) (band_merge (band_block rule3376) (band_block rule3384)))) (band_merge (band_merge (band_merge (band_block rule3392) (band_block rule3400)) (band_merge (band_block rule3408) (band_block rule3416))) (band_merge (band_merge (band_block rule3424) (band_block rule3432)) (band_merge (band_block rule3440) (band_block rule3448))))) (band_merge (band_merge (band_merge (band_merge (band_block rule3456) (band_block rule3464)) (band_merge (band_block rule3472) (band_block rule3480))) (band_merge (band_merge (band_block rule3488) (band_block rule3496)) (band_merge (band_block rule3504) (band_block rule3512)))) (band_merge (band_merge (band_merge (band_block rule3520) (band_block rule3528)) (band_merge (band_block rule3536) (band_block rule3544))) (band_merge (band_merge (band_block rule3552) (band_block rule3560)) (band_merge (band_block rule3568) (band_block rule3576)))))))
theorem fixeds3072 : Band (verifyFixed D) 3072 3584 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed3072) (band_block fixed3080)) (band_merge (band_block fixed3088) (band_block fixed3096))) (band_merge (band_merge (band_block fixed3104) (band_block fixed3112)) (band_merge (band_block fixed3120) (band_block fixed3128)))) (band_merge (band_merge (band_merge (band_block fixed3136) (band_block fixed3144)) (band_merge (band_block fixed3152) (band_block fixed3160))) (band_merge (band_merge (band_block fixed3168) (band_block fixed3176)) (band_merge (band_block fixed3184) (band_block fixed3192))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed3200) (band_block fixed3208)) (band_merge (band_block fixed3216) (band_block fixed3224))) (band_merge (band_merge (band_block fixed3232) (band_block fixed3240)) (band_merge (band_block fixed3248) (band_block fixed3256)))) (band_merge (band_merge (band_merge (band_block fixed3264) (band_block fixed3272)) (band_merge (band_block fixed3280) (band_block fixed3288))) (band_merge (band_merge (band_block fixed3296) (band_block fixed3304)) (band_merge (band_block fixed3312) (band_block fixed3320)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed3328) (band_block fixed3336)) (band_merge (band_block fixed3344) (band_block fixed3352))) (band_merge (band_merge (band_block fixed3360) (band_block fixed3368)) (band_merge (band_block fixed3376) (band_block fixed3384)))) (band_merge (band_merge (band_merge (band_block fixed3392) (band_block fixed3400)) (band_merge (band_block fixed3408) (band_block fixed3416))) (band_merge (band_merge (band_block fixed3424) (band_block fixed3432)) (band_merge (band_block fixed3440) (band_block fixed3448))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed3456) (band_block fixed3464)) (band_merge (band_block fixed3472) (band_block fixed3480))) (band_merge (band_merge (band_block fixed3488) (band_block fixed3496)) (band_merge (band_block fixed3504) (band_block fixed3512)))) (band_merge (band_merge (band_merge (band_block fixed3520) (band_block fixed3528)) (band_merge (band_block fixed3536) (band_block fixed3544))) (band_merge (band_merge (band_block fixed3552) (band_block fixed3560)) (band_merge (band_block fixed3568) (band_block fixed3576)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule3584 : allBlock (strideStep D) 3584 3 = true := by decide +kernel
private theorem fixed3584 : allBlock (verifyFixed D) 3584 3 = true := by decide +kernel
private theorem rule3592 : allBlock (strideStep D) 3592 3 = true := by decide +kernel
private theorem fixed3592 : allBlock (verifyFixed D) 3592 3 = true := by decide +kernel
private theorem rule3600 : allBlock (strideStep D) 3600 3 = true := by decide +kernel
private theorem fixed3600 : allBlock (verifyFixed D) 3600 3 = true := by decide +kernel
private theorem rule3608 : allBlock (strideStep D) 3608 3 = true := by decide +kernel
private theorem fixed3608 : allBlock (verifyFixed D) 3608 3 = true := by decide +kernel
private theorem rule3616 : allBlock (strideStep D) 3616 3 = true := by decide +kernel
private theorem fixed3616 : allBlock (verifyFixed D) 3616 3 = true := by decide +kernel
private theorem rule3624 : allBlock (strideStep D) 3624 3 = true := by decide +kernel
private theorem fixed3624 : allBlock (verifyFixed D) 3624 3 = true := by decide +kernel
private theorem rule3632 : allBlock (strideStep D) 3632 3 = true := by decide +kernel
private theorem fixed3632 : allBlock (verifyFixed D) 3632 3 = true := by decide +kernel
private theorem rule3640 : allBlock (strideStep D) 3640 3 = true := by decide +kernel
private theorem fixed3640 : allBlock (verifyFixed D) 3640 3 = true := by decide +kernel
private theorem rule3648 : allBlock (strideStep D) 3648 3 = true := by decide +kernel
private theorem fixed3648 : allBlock (verifyFixed D) 3648 3 = true := by decide +kernel
private theorem rule3656 : allBlock (strideStep D) 3656 3 = true := by decide +kernel
private theorem fixed3656 : allBlock (verifyFixed D) 3656 3 = true := by decide +kernel
private theorem rule3664 : allBlock (strideStep D) 3664 3 = true := by decide +kernel
private theorem fixed3664 : allBlock (verifyFixed D) 3664 3 = true := by decide +kernel
private theorem rule3672 : allBlock (strideStep D) 3672 3 = true := by decide +kernel
private theorem fixed3672 : allBlock (verifyFixed D) 3672 3 = true := by decide +kernel
private theorem rule3680 : allBlock (strideStep D) 3680 3 = true := by decide +kernel
private theorem fixed3680 : allBlock (verifyFixed D) 3680 3 = true := by decide +kernel
private theorem rule3688 : allBlock (strideStep D) 3688 3 = true := by decide +kernel
private theorem fixed3688 : allBlock (verifyFixed D) 3688 3 = true := by decide +kernel
private theorem rule3696 : allBlock (strideStep D) 3696 3 = true := by decide +kernel
private theorem fixed3696 : allBlock (verifyFixed D) 3696 3 = true := by decide +kernel
private theorem rule3704 : allBlock (strideStep D) 3704 3 = true := by decide +kernel
private theorem fixed3704 : allBlock (verifyFixed D) 3704 3 = true := by decide +kernel
private theorem rule3712 : allBlock (strideStep D) 3712 3 = true := by decide +kernel
private theorem fixed3712 : allBlock (verifyFixed D) 3712 3 = true := by decide +kernel
private theorem rule3720 : allBlock (strideStep D) 3720 3 = true := by decide +kernel
private theorem fixed3720 : allBlock (verifyFixed D) 3720 3 = true := by decide +kernel
private theorem rule3728 : allBlock (strideStep D) 3728 3 = true := by decide +kernel
private theorem fixed3728 : allBlock (verifyFixed D) 3728 3 = true := by decide +kernel
private theorem rule3736 : allBlock (strideStep D) 3736 3 = true := by decide +kernel
private theorem fixed3736 : allBlock (verifyFixed D) 3736 3 = true := by decide +kernel
private theorem rule3744 : allBlock (strideStep D) 3744 3 = true := by decide +kernel
private theorem fixed3744 : allBlock (verifyFixed D) 3744 3 = true := by decide +kernel
private theorem rule3752 : allBlock (strideStep D) 3752 3 = true := by decide +kernel
private theorem fixed3752 : allBlock (verifyFixed D) 3752 3 = true := by decide +kernel
private theorem rule3760 : allBlock (strideStep D) 3760 3 = true := by decide +kernel
private theorem fixed3760 : allBlock (verifyFixed D) 3760 3 = true := by decide +kernel
private theorem rule3768 : allBlock (strideStep D) 3768 3 = true := by decide +kernel
private theorem fixed3768 : allBlock (verifyFixed D) 3768 3 = true := by decide +kernel
private theorem rule3776 : allBlock (strideStep D) 3776 3 = true := by decide +kernel
private theorem fixed3776 : allBlock (verifyFixed D) 3776 3 = true := by decide +kernel
private theorem rule3784 : allBlock (strideStep D) 3784 3 = true := by decide +kernel
private theorem fixed3784 : allBlock (verifyFixed D) 3784 3 = true := by decide +kernel
private theorem rule3792 : allBlock (strideStep D) 3792 3 = true := by decide +kernel
private theorem fixed3792 : allBlock (verifyFixed D) 3792 3 = true := by decide +kernel
private theorem rule3800 : allBlock (strideStep D) 3800 3 = true := by decide +kernel
private theorem fixed3800 : allBlock (verifyFixed D) 3800 3 = true := by decide +kernel
private theorem rule3808 : allBlock (strideStep D) 3808 3 = true := by decide +kernel
private theorem fixed3808 : allBlock (verifyFixed D) 3808 3 = true := by decide +kernel
private theorem rule3816 : allBlock (strideStep D) 3816 3 = true := by decide +kernel
private theorem fixed3816 : allBlock (verifyFixed D) 3816 3 = true := by decide +kernel
private theorem rule3824 : allBlock (strideStep D) 3824 3 = true := by decide +kernel
private theorem fixed3824 : allBlock (verifyFixed D) 3824 3 = true := by decide +kernel
private theorem rule3832 : allBlock (strideStep D) 3832 3 = true := by decide +kernel
private theorem fixed3832 : allBlock (verifyFixed D) 3832 3 = true := by decide +kernel
private theorem rule3840 : allBlock (strideStep D) 3840 3 = true := by decide +kernel
private theorem fixed3840 : allBlock (verifyFixed D) 3840 3 = true := by decide +kernel
private theorem rule3848 : allBlock (strideStep D) 3848 3 = true := by decide +kernel
private theorem fixed3848 : allBlock (verifyFixed D) 3848 3 = true := by decide +kernel
private theorem rule3856 : allBlock (strideStep D) 3856 3 = true := by decide +kernel
private theorem fixed3856 : allBlock (verifyFixed D) 3856 3 = true := by decide +kernel
private theorem rule3864 : allBlock (strideStep D) 3864 3 = true := by decide +kernel
private theorem fixed3864 : allBlock (verifyFixed D) 3864 3 = true := by decide +kernel
private theorem rule3872 : allBlock (strideStep D) 3872 3 = true := by decide +kernel
private theorem fixed3872 : allBlock (verifyFixed D) 3872 3 = true := by decide +kernel
private theorem rule3880 : allBlock (strideStep D) 3880 3 = true := by decide +kernel
private theorem fixed3880 : allBlock (verifyFixed D) 3880 3 = true := by decide +kernel
private theorem rule3888 : allBlock (strideStep D) 3888 3 = true := by decide +kernel
private theorem fixed3888 : allBlock (verifyFixed D) 3888 3 = true := by decide +kernel
private theorem rule3896 : allBlock (strideStep D) 3896 3 = true := by decide +kernel
private theorem fixed3896 : allBlock (verifyFixed D) 3896 3 = true := by decide +kernel
private theorem rule3904 : allBlock (strideStep D) 3904 3 = true := by decide +kernel
private theorem fixed3904 : allBlock (verifyFixed D) 3904 3 = true := by decide +kernel
private theorem rule3912 : allBlock (strideStep D) 3912 3 = true := by decide +kernel
private theorem fixed3912 : allBlock (verifyFixed D) 3912 3 = true := by decide +kernel
private theorem rule3920 : allBlock (strideStep D) 3920 3 = true := by decide +kernel
private theorem fixed3920 : allBlock (verifyFixed D) 3920 3 = true := by decide +kernel
private theorem rule3928 : allBlock (strideStep D) 3928 3 = true := by decide +kernel
private theorem fixed3928 : allBlock (verifyFixed D) 3928 3 = true := by decide +kernel
private theorem rule3936 : allBlock (strideStep D) 3936 3 = true := by decide +kernel
private theorem fixed3936 : allBlock (verifyFixed D) 3936 3 = true := by decide +kernel
private theorem rule3944 : allBlock (strideStep D) 3944 3 = true := by decide +kernel
private theorem fixed3944 : allBlock (verifyFixed D) 3944 3 = true := by decide +kernel
private theorem rule3952 : allBlock (strideStep D) 3952 3 = true := by decide +kernel
private theorem fixed3952 : allBlock (verifyFixed D) 3952 3 = true := by decide +kernel
private theorem rule3960 : allBlock (strideStep D) 3960 3 = true := by decide +kernel
private theorem fixed3960 : allBlock (verifyFixed D) 3960 3 = true := by decide +kernel
private theorem rule3968 : allBlock (strideStep D) 3968 3 = true := by decide +kernel
private theorem fixed3968 : allBlock (verifyFixed D) 3968 3 = true := by decide +kernel
private theorem rule3976 : allBlock (strideStep D) 3976 3 = true := by decide +kernel
private theorem fixed3976 : allBlock (verifyFixed D) 3976 3 = true := by decide +kernel
private theorem rule3984 : allBlock (strideStep D) 3984 3 = true := by decide +kernel
private theorem fixed3984 : allBlock (verifyFixed D) 3984 3 = true := by decide +kernel
private theorem rule3992 : allBlock (strideStep D) 3992 3 = true := by decide +kernel
private theorem fixed3992 : allBlock (verifyFixed D) 3992 3 = true := by decide +kernel
private theorem rule4000 : allBlock (strideStep D) 4000 3 = true := by decide +kernel
private theorem fixed4000 : allBlock (verifyFixed D) 4000 3 = true := by decide +kernel
private theorem rule4008 : allBlock (strideStep D) 4008 3 = true := by decide +kernel
private theorem fixed4008 : allBlock (verifyFixed D) 4008 3 = true := by decide +kernel
private theorem rule4016 : allBlock (strideStep D) 4016 3 = true := by decide +kernel
private theorem fixed4016 : allBlock (verifyFixed D) 4016 3 = true := by decide +kernel
private theorem rule4024 : allBlock (strideStep D) 4024 3 = true := by decide +kernel
private theorem fixed4024 : allBlock (verifyFixed D) 4024 3 = true := by decide +kernel
private theorem rule4032 : allBlock (strideStep D) 4032 3 = true := by decide +kernel
private theorem fixed4032 : allBlock (verifyFixed D) 4032 3 = true := by decide +kernel
private theorem rule4040 : allBlock (strideStep D) 4040 3 = true := by decide +kernel
private theorem fixed4040 : allBlock (verifyFixed D) 4040 3 = true := by decide +kernel
private theorem rule4048 : allBlock (strideStep D) 4048 3 = true := by decide +kernel
private theorem fixed4048 : allBlock (verifyFixed D) 4048 3 = true := by decide +kernel
private theorem rule4056 : allBlock (strideStep D) 4056 3 = true := by decide +kernel
private theorem fixed4056 : allBlock (verifyFixed D) 4056 3 = true := by decide +kernel
private theorem rule4064 : allBlock (strideStep D) 4064 3 = true := by decide +kernel
private theorem fixed4064 : allBlock (verifyFixed D) 4064 3 = true := by decide +kernel
private theorem rule4072 : allBlock (strideStep D) 4072 3 = true := by decide +kernel
private theorem fixed4072 : allBlock (verifyFixed D) 4072 3 = true := by decide +kernel
private theorem rule4080 : allBlock (strideStep D) 4080 3 = true := by decide +kernel
private theorem fixed4080 : allBlock (verifyFixed D) 4080 3 = true := by decide +kernel
private theorem rule4088 : allBlock (strideStep D) 4088 3 = true := by decide +kernel
private theorem fixed4088 : allBlock (verifyFixed D) 4088 3 = true := by decide +kernel
theorem rules3584 : Band (strideStep D) 3584 4096 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule3584) (band_block rule3592)) (band_merge (band_block rule3600) (band_block rule3608))) (band_merge (band_merge (band_block rule3616) (band_block rule3624)) (band_merge (band_block rule3632) (band_block rule3640)))) (band_merge (band_merge (band_merge (band_block rule3648) (band_block rule3656)) (band_merge (band_block rule3664) (band_block rule3672))) (band_merge (band_merge (band_block rule3680) (band_block rule3688)) (band_merge (band_block rule3696) (band_block rule3704))))) (band_merge (band_merge (band_merge (band_merge (band_block rule3712) (band_block rule3720)) (band_merge (band_block rule3728) (band_block rule3736))) (band_merge (band_merge (band_block rule3744) (band_block rule3752)) (band_merge (band_block rule3760) (band_block rule3768)))) (band_merge (band_merge (band_merge (band_block rule3776) (band_block rule3784)) (band_merge (band_block rule3792) (band_block rule3800))) (band_merge (band_merge (band_block rule3808) (band_block rule3816)) (band_merge (band_block rule3824) (band_block rule3832)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule3840) (band_block rule3848)) (band_merge (band_block rule3856) (band_block rule3864))) (band_merge (band_merge (band_block rule3872) (band_block rule3880)) (band_merge (band_block rule3888) (band_block rule3896)))) (band_merge (band_merge (band_merge (band_block rule3904) (band_block rule3912)) (band_merge (band_block rule3920) (band_block rule3928))) (band_merge (band_merge (band_block rule3936) (band_block rule3944)) (band_merge (band_block rule3952) (band_block rule3960))))) (band_merge (band_merge (band_merge (band_merge (band_block rule3968) (band_block rule3976)) (band_merge (band_block rule3984) (band_block rule3992))) (band_merge (band_merge (band_block rule4000) (band_block rule4008)) (band_merge (band_block rule4016) (band_block rule4024)))) (band_merge (band_merge (band_merge (band_block rule4032) (band_block rule4040)) (band_merge (band_block rule4048) (band_block rule4056))) (band_merge (band_merge (band_block rule4064) (band_block rule4072)) (band_merge (band_block rule4080) (band_block rule4088)))))))
theorem fixeds3584 : Band (verifyFixed D) 3584 4096 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed3584) (band_block fixed3592)) (band_merge (band_block fixed3600) (band_block fixed3608))) (band_merge (band_merge (band_block fixed3616) (band_block fixed3624)) (band_merge (band_block fixed3632) (band_block fixed3640)))) (band_merge (band_merge (band_merge (band_block fixed3648) (band_block fixed3656)) (band_merge (band_block fixed3664) (band_block fixed3672))) (band_merge (band_merge (band_block fixed3680) (band_block fixed3688)) (band_merge (band_block fixed3696) (band_block fixed3704))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed3712) (band_block fixed3720)) (band_merge (band_block fixed3728) (band_block fixed3736))) (band_merge (band_merge (band_block fixed3744) (band_block fixed3752)) (band_merge (band_block fixed3760) (band_block fixed3768)))) (band_merge (band_merge (band_merge (band_block fixed3776) (band_block fixed3784)) (band_merge (band_block fixed3792) (band_block fixed3800))) (band_merge (band_merge (band_block fixed3808) (band_block fixed3816)) (band_merge (band_block fixed3824) (band_block fixed3832)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed3840) (band_block fixed3848)) (band_merge (band_block fixed3856) (band_block fixed3864))) (band_merge (band_merge (band_block fixed3872) (band_block fixed3880)) (band_merge (band_block fixed3888) (band_block fixed3896)))) (band_merge (band_merge (band_merge (band_block fixed3904) (band_block fixed3912)) (band_merge (band_block fixed3920) (band_block fixed3928))) (band_merge (band_merge (band_block fixed3936) (band_block fixed3944)) (band_merge (band_block fixed3952) (band_block fixed3960))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed3968) (band_block fixed3976)) (band_merge (band_block fixed3984) (band_block fixed3992))) (band_merge (band_merge (band_block fixed4000) (band_block fixed4008)) (band_merge (band_block fixed4016) (band_block fixed4024)))) (band_merge (band_merge (band_merge (band_block fixed4032) (band_block fixed4040)) (band_merge (band_block fixed4048) (band_block fixed4056))) (band_merge (band_merge (band_block fixed4064) (band_block fixed4072)) (band_merge (band_block fixed4080) (band_block fixed4088)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule4096 : allBlock (strideStep D) 4096 3 = true := by decide +kernel
private theorem fixed4096 : allBlock (verifyFixed D) 4096 3 = true := by decide +kernel
private theorem rule4104 : allBlock (strideStep D) 4104 3 = true := by decide +kernel
private theorem fixed4104 : allBlock (verifyFixed D) 4104 3 = true := by decide +kernel
private theorem rule4112 : allBlock (strideStep D) 4112 3 = true := by decide +kernel
private theorem fixed4112 : allBlock (verifyFixed D) 4112 3 = true := by decide +kernel
private theorem rule4120 : allBlock (strideStep D) 4120 3 = true := by decide +kernel
private theorem fixed4120 : allBlock (verifyFixed D) 4120 3 = true := by decide +kernel
private theorem rule4128 : allBlock (strideStep D) 4128 3 = true := by decide +kernel
private theorem fixed4128 : allBlock (verifyFixed D) 4128 3 = true := by decide +kernel
private theorem rule4136 : allBlock (strideStep D) 4136 3 = true := by decide +kernel
private theorem fixed4136 : allBlock (verifyFixed D) 4136 3 = true := by decide +kernel
private theorem rule4144 : allBlock (strideStep D) 4144 3 = true := by decide +kernel
private theorem fixed4144 : allBlock (verifyFixed D) 4144 3 = true := by decide +kernel
private theorem rule4152 : allBlock (strideStep D) 4152 3 = true := by decide +kernel
private theorem fixed4152 : allBlock (verifyFixed D) 4152 3 = true := by decide +kernel
private theorem rule4160 : allBlock (strideStep D) 4160 3 = true := by decide +kernel
private theorem fixed4160 : allBlock (verifyFixed D) 4160 3 = true := by decide +kernel
private theorem rule4168 : allBlock (strideStep D) 4168 3 = true := by decide +kernel
private theorem fixed4168 : allBlock (verifyFixed D) 4168 3 = true := by decide +kernel
private theorem rule4176 : allBlock (strideStep D) 4176 3 = true := by decide +kernel
private theorem fixed4176 : allBlock (verifyFixed D) 4176 3 = true := by decide +kernel
private theorem rule4184 : allBlock (strideStep D) 4184 3 = true := by decide +kernel
private theorem fixed4184 : allBlock (verifyFixed D) 4184 3 = true := by decide +kernel
private theorem rule4192 : allBlock (strideStep D) 4192 3 = true := by decide +kernel
private theorem fixed4192 : allBlock (verifyFixed D) 4192 3 = true := by decide +kernel
private theorem rule4200 : allBlock (strideStep D) 4200 3 = true := by decide +kernel
private theorem fixed4200 : allBlock (verifyFixed D) 4200 3 = true := by decide +kernel
private theorem rule4208 : allBlock (strideStep D) 4208 3 = true := by decide +kernel
private theorem fixed4208 : allBlock (verifyFixed D) 4208 3 = true := by decide +kernel
private theorem rule4216 : allBlock (strideStep D) 4216 3 = true := by decide +kernel
private theorem fixed4216 : allBlock (verifyFixed D) 4216 3 = true := by decide +kernel
private theorem rule4224 : allBlock (strideStep D) 4224 3 = true := by decide +kernel
private theorem fixed4224 : allBlock (verifyFixed D) 4224 3 = true := by decide +kernel
private theorem rule4232 : allBlock (strideStep D) 4232 3 = true := by decide +kernel
private theorem fixed4232 : allBlock (verifyFixed D) 4232 3 = true := by decide +kernel
private theorem rule4240 : allBlock (strideStep D) 4240 3 = true := by decide +kernel
private theorem fixed4240 : allBlock (verifyFixed D) 4240 3 = true := by decide +kernel
private theorem rule4248 : allBlock (strideStep D) 4248 3 = true := by decide +kernel
private theorem fixed4248 : allBlock (verifyFixed D) 4248 3 = true := by decide +kernel
private theorem rule4256 : allBlock (strideStep D) 4256 3 = true := by decide +kernel
private theorem fixed4256 : allBlock (verifyFixed D) 4256 3 = true := by decide +kernel
private theorem rule4264 : allBlock (strideStep D) 4264 3 = true := by decide +kernel
private theorem fixed4264 : allBlock (verifyFixed D) 4264 3 = true := by decide +kernel
private theorem rule4272 : allBlock (strideStep D) 4272 3 = true := by decide +kernel
private theorem fixed4272 : allBlock (verifyFixed D) 4272 3 = true := by decide +kernel
private theorem rule4280 : allBlock (strideStep D) 4280 3 = true := by decide +kernel
private theorem fixed4280 : allBlock (verifyFixed D) 4280 3 = true := by decide +kernel
private theorem rule4288 : allBlock (strideStep D) 4288 3 = true := by decide +kernel
private theorem fixed4288 : allBlock (verifyFixed D) 4288 3 = true := by decide +kernel
private theorem rule4296 : allBlock (strideStep D) 4296 3 = true := by decide +kernel
private theorem fixed4296 : allBlock (verifyFixed D) 4296 3 = true := by decide +kernel
private theorem rule4304 : allBlock (strideStep D) 4304 3 = true := by decide +kernel
private theorem fixed4304 : allBlock (verifyFixed D) 4304 3 = true := by decide +kernel
private theorem rule4312 : allBlock (strideStep D) 4312 3 = true := by decide +kernel
private theorem fixed4312 : allBlock (verifyFixed D) 4312 3 = true := by decide +kernel
private theorem rule4320 : allBlock (strideStep D) 4320 3 = true := by decide +kernel
private theorem fixed4320 : allBlock (verifyFixed D) 4320 3 = true := by decide +kernel
private theorem rule4328 : allBlock (strideStep D) 4328 3 = true := by decide +kernel
private theorem fixed4328 : allBlock (verifyFixed D) 4328 3 = true := by decide +kernel
private theorem rule4336 : allBlock (strideStep D) 4336 3 = true := by decide +kernel
private theorem fixed4336 : allBlock (verifyFixed D) 4336 3 = true := by decide +kernel
private theorem rule4344 : allBlock (strideStep D) 4344 3 = true := by decide +kernel
private theorem fixed4344 : allBlock (verifyFixed D) 4344 3 = true := by decide +kernel
private theorem rule4352 : allBlock (strideStep D) 4352 3 = true := by decide +kernel
private theorem fixed4352 : allBlock (verifyFixed D) 4352 3 = true := by decide +kernel
private theorem rule4360 : allBlock (strideStep D) 4360 3 = true := by decide +kernel
private theorem fixed4360 : allBlock (verifyFixed D) 4360 3 = true := by decide +kernel
private theorem rule4368 : allBlock (strideStep D) 4368 3 = true := by decide +kernel
private theorem fixed4368 : allBlock (verifyFixed D) 4368 3 = true := by decide +kernel
private theorem rule4376 : allBlock (strideStep D) 4376 3 = true := by decide +kernel
private theorem fixed4376 : allBlock (verifyFixed D) 4376 3 = true := by decide +kernel
private theorem rule4384 : allBlock (strideStep D) 4384 3 = true := by decide +kernel
private theorem fixed4384 : allBlock (verifyFixed D) 4384 3 = true := by decide +kernel
private theorem rule4392 : allBlock (strideStep D) 4392 3 = true := by decide +kernel
private theorem fixed4392 : allBlock (verifyFixed D) 4392 3 = true := by decide +kernel
private theorem rule4400 : allBlock (strideStep D) 4400 3 = true := by decide +kernel
private theorem fixed4400 : allBlock (verifyFixed D) 4400 3 = true := by decide +kernel
private theorem rule4408 : allBlock (strideStep D) 4408 3 = true := by decide +kernel
private theorem fixed4408 : allBlock (verifyFixed D) 4408 3 = true := by decide +kernel
private theorem rule4416 : allBlock (strideStep D) 4416 3 = true := by decide +kernel
private theorem fixed4416 : allBlock (verifyFixed D) 4416 3 = true := by decide +kernel
private theorem rule4424 : allBlock (strideStep D) 4424 3 = true := by decide +kernel
private theorem fixed4424 : allBlock (verifyFixed D) 4424 3 = true := by decide +kernel
private theorem rule4432 : allBlock (strideStep D) 4432 3 = true := by decide +kernel
private theorem fixed4432 : allBlock (verifyFixed D) 4432 3 = true := by decide +kernel
private theorem rule4440 : allBlock (strideStep D) 4440 3 = true := by decide +kernel
private theorem fixed4440 : allBlock (verifyFixed D) 4440 3 = true := by decide +kernel
private theorem rule4448 : allBlock (strideStep D) 4448 3 = true := by decide +kernel
private theorem fixed4448 : allBlock (verifyFixed D) 4448 3 = true := by decide +kernel
private theorem rule4456 : allBlock (strideStep D) 4456 3 = true := by decide +kernel
private theorem fixed4456 : allBlock (verifyFixed D) 4456 3 = true := by decide +kernel
private theorem rule4464 : allBlock (strideStep D) 4464 3 = true := by decide +kernel
private theorem fixed4464 : allBlock (verifyFixed D) 4464 3 = true := by decide +kernel
private theorem rule4472 : allBlock (strideStep D) 4472 3 = true := by decide +kernel
private theorem fixed4472 : allBlock (verifyFixed D) 4472 3 = true := by decide +kernel
private theorem rule4480 : allBlock (strideStep D) 4480 3 = true := by decide +kernel
private theorem fixed4480 : allBlock (verifyFixed D) 4480 3 = true := by decide +kernel
private theorem rule4488 : allBlock (strideStep D) 4488 3 = true := by decide +kernel
private theorem fixed4488 : allBlock (verifyFixed D) 4488 3 = true := by decide +kernel
private theorem rule4496 : allBlock (strideStep D) 4496 3 = true := by decide +kernel
private theorem fixed4496 : allBlock (verifyFixed D) 4496 3 = true := by decide +kernel
private theorem rule4504 : allBlock (strideStep D) 4504 3 = true := by decide +kernel
private theorem fixed4504 : allBlock (verifyFixed D) 4504 3 = true := by decide +kernel
private theorem rule4512 : allBlock (strideStep D) 4512 3 = true := by decide +kernel
private theorem fixed4512 : allBlock (verifyFixed D) 4512 3 = true := by decide +kernel
private theorem rule4520 : allBlock (strideStep D) 4520 3 = true := by decide +kernel
private theorem fixed4520 : allBlock (verifyFixed D) 4520 3 = true := by decide +kernel
private theorem rule4528 : allBlock (strideStep D) 4528 3 = true := by decide +kernel
private theorem fixed4528 : allBlock (verifyFixed D) 4528 3 = true := by decide +kernel
private theorem rule4536 : allBlock (strideStep D) 4536 3 = true := by decide +kernel
private theorem fixed4536 : allBlock (verifyFixed D) 4536 3 = true := by decide +kernel
private theorem rule4544 : allBlock (strideStep D) 4544 3 = true := by decide +kernel
private theorem fixed4544 : allBlock (verifyFixed D) 4544 3 = true := by decide +kernel
private theorem rule4552 : allBlock (strideStep D) 4552 3 = true := by decide +kernel
private theorem fixed4552 : allBlock (verifyFixed D) 4552 3 = true := by decide +kernel
private theorem rule4560 : allBlock (strideStep D) 4560 3 = true := by decide +kernel
private theorem fixed4560 : allBlock (verifyFixed D) 4560 3 = true := by decide +kernel
private theorem rule4568 : allBlock (strideStep D) 4568 3 = true := by decide +kernel
private theorem fixed4568 : allBlock (verifyFixed D) 4568 3 = true := by decide +kernel
private theorem rule4576 : allBlock (strideStep D) 4576 3 = true := by decide +kernel
private theorem fixed4576 : allBlock (verifyFixed D) 4576 3 = true := by decide +kernel
private theorem rule4584 : allBlock (strideStep D) 4584 3 = true := by decide +kernel
private theorem fixed4584 : allBlock (verifyFixed D) 4584 3 = true := by decide +kernel
private theorem rule4592 : allBlock (strideStep D) 4592 3 = true := by decide +kernel
private theorem fixed4592 : allBlock (verifyFixed D) 4592 3 = true := by decide +kernel
private theorem rule4600 : allBlock (strideStep D) 4600 3 = true := by decide +kernel
private theorem fixed4600 : allBlock (verifyFixed D) 4600 3 = true := by decide +kernel
theorem rules4096 : Band (strideStep D) 4096 4608 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule4096) (band_block rule4104)) (band_merge (band_block rule4112) (band_block rule4120))) (band_merge (band_merge (band_block rule4128) (band_block rule4136)) (band_merge (band_block rule4144) (band_block rule4152)))) (band_merge (band_merge (band_merge (band_block rule4160) (band_block rule4168)) (band_merge (band_block rule4176) (band_block rule4184))) (band_merge (band_merge (band_block rule4192) (band_block rule4200)) (band_merge (band_block rule4208) (band_block rule4216))))) (band_merge (band_merge (band_merge (band_merge (band_block rule4224) (band_block rule4232)) (band_merge (band_block rule4240) (band_block rule4248))) (band_merge (band_merge (band_block rule4256) (band_block rule4264)) (band_merge (band_block rule4272) (band_block rule4280)))) (band_merge (band_merge (band_merge (band_block rule4288) (band_block rule4296)) (band_merge (band_block rule4304) (band_block rule4312))) (band_merge (band_merge (band_block rule4320) (band_block rule4328)) (band_merge (band_block rule4336) (band_block rule4344)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule4352) (band_block rule4360)) (band_merge (band_block rule4368) (band_block rule4376))) (band_merge (band_merge (band_block rule4384) (band_block rule4392)) (band_merge (band_block rule4400) (band_block rule4408)))) (band_merge (band_merge (band_merge (band_block rule4416) (band_block rule4424)) (band_merge (band_block rule4432) (band_block rule4440))) (band_merge (band_merge (band_block rule4448) (band_block rule4456)) (band_merge (band_block rule4464) (band_block rule4472))))) (band_merge (band_merge (band_merge (band_merge (band_block rule4480) (band_block rule4488)) (band_merge (band_block rule4496) (band_block rule4504))) (band_merge (band_merge (band_block rule4512) (band_block rule4520)) (band_merge (band_block rule4528) (band_block rule4536)))) (band_merge (band_merge (band_merge (band_block rule4544) (band_block rule4552)) (band_merge (band_block rule4560) (band_block rule4568))) (band_merge (band_merge (band_block rule4576) (band_block rule4584)) (band_merge (band_block rule4592) (band_block rule4600)))))))
theorem fixeds4096 : Band (verifyFixed D) 4096 4608 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed4096) (band_block fixed4104)) (band_merge (band_block fixed4112) (band_block fixed4120))) (band_merge (band_merge (band_block fixed4128) (band_block fixed4136)) (band_merge (band_block fixed4144) (band_block fixed4152)))) (band_merge (band_merge (band_merge (band_block fixed4160) (band_block fixed4168)) (band_merge (band_block fixed4176) (band_block fixed4184))) (band_merge (band_merge (band_block fixed4192) (band_block fixed4200)) (band_merge (band_block fixed4208) (band_block fixed4216))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed4224) (band_block fixed4232)) (band_merge (band_block fixed4240) (band_block fixed4248))) (band_merge (band_merge (band_block fixed4256) (band_block fixed4264)) (band_merge (band_block fixed4272) (band_block fixed4280)))) (band_merge (band_merge (band_merge (band_block fixed4288) (band_block fixed4296)) (band_merge (band_block fixed4304) (band_block fixed4312))) (band_merge (band_merge (band_block fixed4320) (band_block fixed4328)) (band_merge (band_block fixed4336) (band_block fixed4344)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed4352) (band_block fixed4360)) (band_merge (band_block fixed4368) (band_block fixed4376))) (band_merge (band_merge (band_block fixed4384) (band_block fixed4392)) (band_merge (band_block fixed4400) (band_block fixed4408)))) (band_merge (band_merge (band_merge (band_block fixed4416) (band_block fixed4424)) (band_merge (band_block fixed4432) (band_block fixed4440))) (band_merge (band_merge (band_block fixed4448) (band_block fixed4456)) (band_merge (band_block fixed4464) (band_block fixed4472))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed4480) (band_block fixed4488)) (band_merge (band_block fixed4496) (band_block fixed4504))) (band_merge (band_merge (band_block fixed4512) (band_block fixed4520)) (band_merge (band_block fixed4528) (band_block fixed4536)))) (band_merge (band_merge (band_merge (band_block fixed4544) (band_block fixed4552)) (band_merge (band_block fixed4560) (band_block fixed4568))) (band_merge (band_merge (band_block fixed4576) (band_block fixed4584)) (band_merge (band_block fixed4592) (band_block fixed4600)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule4608 : allBlock (strideStep D) 4608 3 = true := by decide +kernel
private theorem fixed4608 : allBlock (verifyFixed D) 4608 3 = true := by decide +kernel
private theorem rule4616 : allBlock (strideStep D) 4616 3 = true := by decide +kernel
private theorem fixed4616 : allBlock (verifyFixed D) 4616 3 = true := by decide +kernel
private theorem rule4624 : allBlock (strideStep D) 4624 3 = true := by decide +kernel
private theorem fixed4624 : allBlock (verifyFixed D) 4624 3 = true := by decide +kernel
private theorem rule4632 : allBlock (strideStep D) 4632 3 = true := by decide +kernel
private theorem fixed4632 : allBlock (verifyFixed D) 4632 3 = true := by decide +kernel
private theorem rule4640 : allBlock (strideStep D) 4640 3 = true := by decide +kernel
private theorem fixed4640 : allBlock (verifyFixed D) 4640 3 = true := by decide +kernel
private theorem rule4648 : allBlock (strideStep D) 4648 3 = true := by decide +kernel
private theorem fixed4648 : allBlock (verifyFixed D) 4648 3 = true := by decide +kernel
private theorem rule4656 : allBlock (strideStep D) 4656 3 = true := by decide +kernel
private theorem fixed4656 : allBlock (verifyFixed D) 4656 3 = true := by decide +kernel
private theorem rule4664 : allBlock (strideStep D) 4664 3 = true := by decide +kernel
private theorem fixed4664 : allBlock (verifyFixed D) 4664 3 = true := by decide +kernel
private theorem rule4672 : allBlock (strideStep D) 4672 3 = true := by decide +kernel
private theorem fixed4672 : allBlock (verifyFixed D) 4672 3 = true := by decide +kernel
private theorem rule4680 : allBlock (strideStep D) 4680 3 = true := by decide +kernel
private theorem fixed4680 : allBlock (verifyFixed D) 4680 3 = true := by decide +kernel
private theorem rule4688 : allBlock (strideStep D) 4688 3 = true := by decide +kernel
private theorem fixed4688 : allBlock (verifyFixed D) 4688 3 = true := by decide +kernel
private theorem rule4696 : allBlock (strideStep D) 4696 3 = true := by decide +kernel
private theorem fixed4696 : allBlock (verifyFixed D) 4696 3 = true := by decide +kernel
private theorem rule4704 : allBlock (strideStep D) 4704 3 = true := by decide +kernel
private theorem fixed4704 : allBlock (verifyFixed D) 4704 3 = true := by decide +kernel
private theorem rule4712 : allBlock (strideStep D) 4712 3 = true := by decide +kernel
private theorem fixed4712 : allBlock (verifyFixed D) 4712 3 = true := by decide +kernel
private theorem rule4720 : allBlock (strideStep D) 4720 3 = true := by decide +kernel
private theorem fixed4720 : allBlock (verifyFixed D) 4720 3 = true := by decide +kernel
private theorem rule4728 : allBlock (strideStep D) 4728 3 = true := by decide +kernel
private theorem fixed4728 : allBlock (verifyFixed D) 4728 3 = true := by decide +kernel
private theorem rule4736 : allBlock (strideStep D) 4736 3 = true := by decide +kernel
private theorem fixed4736 : allBlock (verifyFixed D) 4736 3 = true := by decide +kernel
private theorem rule4744 : allBlock (strideStep D) 4744 3 = true := by decide +kernel
private theorem fixed4744 : allBlock (verifyFixed D) 4744 3 = true := by decide +kernel
private theorem rule4752 : allBlock (strideStep D) 4752 3 = true := by decide +kernel
private theorem fixed4752 : allBlock (verifyFixed D) 4752 3 = true := by decide +kernel
private theorem rule4760 : allBlock (strideStep D) 4760 3 = true := by decide +kernel
private theorem fixed4760 : allBlock (verifyFixed D) 4760 3 = true := by decide +kernel
private theorem rule4768 : allBlock (strideStep D) 4768 3 = true := by decide +kernel
private theorem fixed4768 : allBlock (verifyFixed D) 4768 3 = true := by decide +kernel
private theorem rule4776 : allBlock (strideStep D) 4776 3 = true := by decide +kernel
private theorem fixed4776 : allBlock (verifyFixed D) 4776 3 = true := by decide +kernel
private theorem rule4784 : allBlock (strideStep D) 4784 3 = true := by decide +kernel
private theorem fixed4784 : allBlock (verifyFixed D) 4784 3 = true := by decide +kernel
private theorem rule4792 : allBlock (strideStep D) 4792 3 = true := by decide +kernel
private theorem fixed4792 : allBlock (verifyFixed D) 4792 3 = true := by decide +kernel
private theorem rule4800 : allBlock (strideStep D) 4800 3 = true := by decide +kernel
private theorem fixed4800 : allBlock (verifyFixed D) 4800 3 = true := by decide +kernel
private theorem rule4808 : allBlock (strideStep D) 4808 3 = true := by decide +kernel
private theorem fixed4808 : allBlock (verifyFixed D) 4808 3 = true := by decide +kernel
private theorem rule4816 : allBlock (strideStep D) 4816 3 = true := by decide +kernel
private theorem fixed4816 : allBlock (verifyFixed D) 4816 3 = true := by decide +kernel
private theorem rule4824 : allBlock (strideStep D) 4824 3 = true := by decide +kernel
private theorem fixed4824 : allBlock (verifyFixed D) 4824 3 = true := by decide +kernel
private theorem rule4832 : allBlock (strideStep D) 4832 3 = true := by decide +kernel
private theorem fixed4832 : allBlock (verifyFixed D) 4832 3 = true := by decide +kernel
private theorem rule4840 : allBlock (strideStep D) 4840 3 = true := by decide +kernel
private theorem fixed4840 : allBlock (verifyFixed D) 4840 3 = true := by decide +kernel
private theorem rule4848 : allBlock (strideStep D) 4848 3 = true := by decide +kernel
private theorem fixed4848 : allBlock (verifyFixed D) 4848 3 = true := by decide +kernel
private theorem rule4856 : allBlock (strideStep D) 4856 3 = true := by decide +kernel
private theorem fixed4856 : allBlock (verifyFixed D) 4856 3 = true := by decide +kernel
private theorem rule4864 : allBlock (strideStep D) 4864 3 = true := by decide +kernel
private theorem fixed4864 : allBlock (verifyFixed D) 4864 3 = true := by decide +kernel
private theorem rule4872 : allBlock (strideStep D) 4872 3 = true := by decide +kernel
private theorem fixed4872 : allBlock (verifyFixed D) 4872 3 = true := by decide +kernel
private theorem rule4880 : allBlock (strideStep D) 4880 3 = true := by decide +kernel
private theorem fixed4880 : allBlock (verifyFixed D) 4880 3 = true := by decide +kernel
private theorem rule4888 : allBlock (strideStep D) 4888 3 = true := by decide +kernel
private theorem fixed4888 : allBlock (verifyFixed D) 4888 3 = true := by decide +kernel
private theorem rule4896 : allBlock (strideStep D) 4896 3 = true := by decide +kernel
private theorem fixed4896 : allBlock (verifyFixed D) 4896 3 = true := by decide +kernel
private theorem rule4904 : allBlock (strideStep D) 4904 3 = true := by decide +kernel
private theorem fixed4904 : allBlock (verifyFixed D) 4904 3 = true := by decide +kernel
private theorem rule4912 : allBlock (strideStep D) 4912 3 = true := by decide +kernel
private theorem fixed4912 : allBlock (verifyFixed D) 4912 3 = true := by decide +kernel
private theorem rule4920 : allBlock (strideStep D) 4920 3 = true := by decide +kernel
private theorem fixed4920 : allBlock (verifyFixed D) 4920 3 = true := by decide +kernel
private theorem rule4928 : allBlock (strideStep D) 4928 3 = true := by decide +kernel
private theorem fixed4928 : allBlock (verifyFixed D) 4928 3 = true := by decide +kernel
private theorem rule4936 : allBlock (strideStep D) 4936 3 = true := by decide +kernel
private theorem fixed4936 : allBlock (verifyFixed D) 4936 3 = true := by decide +kernel
private theorem rule4944 : allBlock (strideStep D) 4944 3 = true := by decide +kernel
private theorem fixed4944 : allBlock (verifyFixed D) 4944 3 = true := by decide +kernel
private theorem rule4952 : allBlock (strideStep D) 4952 3 = true := by decide +kernel
private theorem fixed4952 : allBlock (verifyFixed D) 4952 3 = true := by decide +kernel
private theorem rule4960 : allBlock (strideStep D) 4960 3 = true := by decide +kernel
private theorem fixed4960 : allBlock (verifyFixed D) 4960 3 = true := by decide +kernel
private theorem rule4968 : allBlock (strideStep D) 4968 3 = true := by decide +kernel
private theorem fixed4968 : allBlock (verifyFixed D) 4968 3 = true := by decide +kernel
private theorem rule4976 : allBlock (strideStep D) 4976 3 = true := by decide +kernel
private theorem fixed4976 : allBlock (verifyFixed D) 4976 3 = true := by decide +kernel
private theorem rule4984 : allBlock (strideStep D) 4984 3 = true := by decide +kernel
private theorem fixed4984 : allBlock (verifyFixed D) 4984 3 = true := by decide +kernel
private theorem rule4992 : allBlock (strideStep D) 4992 3 = true := by decide +kernel
private theorem fixed4992 : allBlock (verifyFixed D) 4992 3 = true := by decide +kernel
private theorem rule5000 : allBlock (strideStep D) 5000 3 = true := by decide +kernel
private theorem fixed5000 : allBlock (verifyFixed D) 5000 3 = true := by decide +kernel
private theorem rule5008 : allBlock (strideStep D) 5008 3 = true := by decide +kernel
private theorem fixed5008 : allBlock (verifyFixed D) 5008 3 = true := by decide +kernel
private theorem rule5016 : allBlock (strideStep D) 5016 3 = true := by decide +kernel
private theorem fixed5016 : allBlock (verifyFixed D) 5016 3 = true := by decide +kernel
private theorem rule5024 : allBlock (strideStep D) 5024 3 = true := by decide +kernel
private theorem fixed5024 : allBlock (verifyFixed D) 5024 3 = true := by decide +kernel
private theorem rule5032 : allBlock (strideStep D) 5032 3 = true := by decide +kernel
private theorem fixed5032 : allBlock (verifyFixed D) 5032 3 = true := by decide +kernel
private theorem rule5040 : allBlock (strideStep D) 5040 3 = true := by decide +kernel
private theorem fixed5040 : allBlock (verifyFixed D) 5040 3 = true := by decide +kernel
private theorem rule5048 : allBlock (strideStep D) 5048 3 = true := by decide +kernel
private theorem fixed5048 : allBlock (verifyFixed D) 5048 3 = true := by decide +kernel
private theorem rule5056 : allBlock (strideStep D) 5056 3 = true := by decide +kernel
private theorem fixed5056 : allBlock (verifyFixed D) 5056 3 = true := by decide +kernel
private theorem rule5064 : allBlock (strideStep D) 5064 3 = true := by decide +kernel
private theorem fixed5064 : allBlock (verifyFixed D) 5064 3 = true := by decide +kernel
private theorem rule5072 : allBlock (strideStep D) 5072 3 = true := by decide +kernel
private theorem fixed5072 : allBlock (verifyFixed D) 5072 3 = true := by decide +kernel
private theorem rule5080 : allBlock (strideStep D) 5080 3 = true := by decide +kernel
private theorem fixed5080 : allBlock (verifyFixed D) 5080 3 = true := by decide +kernel
private theorem rule5088 : allBlock (strideStep D) 5088 3 = true := by decide +kernel
private theorem fixed5088 : allBlock (verifyFixed D) 5088 3 = true := by decide +kernel
private theorem rule5096 : allBlock (strideStep D) 5096 3 = true := by decide +kernel
private theorem fixed5096 : allBlock (verifyFixed D) 5096 3 = true := by decide +kernel
private theorem rule5104 : allBlock (strideStep D) 5104 3 = true := by decide +kernel
private theorem fixed5104 : allBlock (verifyFixed D) 5104 3 = true := by decide +kernel
private theorem rule5112 : allBlock (strideStep D) 5112 3 = true := by decide +kernel
private theorem fixed5112 : allBlock (verifyFixed D) 5112 3 = true := by decide +kernel
theorem rules4608 : Band (strideStep D) 4608 5120 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule4608) (band_block rule4616)) (band_merge (band_block rule4624) (band_block rule4632))) (band_merge (band_merge (band_block rule4640) (band_block rule4648)) (band_merge (band_block rule4656) (band_block rule4664)))) (band_merge (band_merge (band_merge (band_block rule4672) (band_block rule4680)) (band_merge (band_block rule4688) (band_block rule4696))) (band_merge (band_merge (band_block rule4704) (band_block rule4712)) (band_merge (band_block rule4720) (band_block rule4728))))) (band_merge (band_merge (band_merge (band_merge (band_block rule4736) (band_block rule4744)) (band_merge (band_block rule4752) (band_block rule4760))) (band_merge (band_merge (band_block rule4768) (band_block rule4776)) (band_merge (band_block rule4784) (band_block rule4792)))) (band_merge (band_merge (band_merge (band_block rule4800) (band_block rule4808)) (band_merge (band_block rule4816) (band_block rule4824))) (band_merge (band_merge (band_block rule4832) (band_block rule4840)) (band_merge (band_block rule4848) (band_block rule4856)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule4864) (band_block rule4872)) (band_merge (band_block rule4880) (band_block rule4888))) (band_merge (band_merge (band_block rule4896) (band_block rule4904)) (band_merge (band_block rule4912) (band_block rule4920)))) (band_merge (band_merge (band_merge (band_block rule4928) (band_block rule4936)) (band_merge (band_block rule4944) (band_block rule4952))) (band_merge (band_merge (band_block rule4960) (band_block rule4968)) (band_merge (band_block rule4976) (band_block rule4984))))) (band_merge (band_merge (band_merge (band_merge (band_block rule4992) (band_block rule5000)) (band_merge (band_block rule5008) (band_block rule5016))) (band_merge (band_merge (band_block rule5024) (band_block rule5032)) (band_merge (band_block rule5040) (band_block rule5048)))) (band_merge (band_merge (band_merge (band_block rule5056) (band_block rule5064)) (band_merge (band_block rule5072) (band_block rule5080))) (band_merge (band_merge (band_block rule5088) (band_block rule5096)) (band_merge (band_block rule5104) (band_block rule5112)))))))
theorem fixeds4608 : Band (verifyFixed D) 4608 5120 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed4608) (band_block fixed4616)) (band_merge (band_block fixed4624) (band_block fixed4632))) (band_merge (band_merge (band_block fixed4640) (band_block fixed4648)) (band_merge (band_block fixed4656) (band_block fixed4664)))) (band_merge (band_merge (band_merge (band_block fixed4672) (band_block fixed4680)) (band_merge (band_block fixed4688) (band_block fixed4696))) (band_merge (band_merge (band_block fixed4704) (band_block fixed4712)) (band_merge (band_block fixed4720) (band_block fixed4728))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed4736) (band_block fixed4744)) (band_merge (band_block fixed4752) (band_block fixed4760))) (band_merge (band_merge (band_block fixed4768) (band_block fixed4776)) (band_merge (band_block fixed4784) (band_block fixed4792)))) (band_merge (band_merge (band_merge (band_block fixed4800) (band_block fixed4808)) (band_merge (band_block fixed4816) (band_block fixed4824))) (band_merge (band_merge (band_block fixed4832) (band_block fixed4840)) (band_merge (band_block fixed4848) (band_block fixed4856)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed4864) (band_block fixed4872)) (band_merge (band_block fixed4880) (band_block fixed4888))) (band_merge (band_merge (band_block fixed4896) (band_block fixed4904)) (band_merge (band_block fixed4912) (band_block fixed4920)))) (band_merge (band_merge (band_merge (band_block fixed4928) (band_block fixed4936)) (band_merge (band_block fixed4944) (band_block fixed4952))) (band_merge (band_merge (band_block fixed4960) (band_block fixed4968)) (band_merge (band_block fixed4976) (band_block fixed4984))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed4992) (band_block fixed5000)) (band_merge (band_block fixed5008) (band_block fixed5016))) (band_merge (band_merge (band_block fixed5024) (band_block fixed5032)) (band_merge (band_block fixed5040) (band_block fixed5048)))) (band_merge (band_merge (band_merge (band_block fixed5056) (band_block fixed5064)) (band_merge (band_block fixed5072) (band_block fixed5080))) (band_merge (band_merge (band_block fixed5088) (band_block fixed5096)) (band_merge (band_block fixed5104) (band_block fixed5112)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule5120 : allBlock (strideStep D) 5120 3 = true := by decide +kernel
private theorem fixed5120 : allBlock (verifyFixed D) 5120 3 = true := by decide +kernel
private theorem rule5128 : allBlock (strideStep D) 5128 3 = true := by decide +kernel
private theorem fixed5128 : allBlock (verifyFixed D) 5128 3 = true := by decide +kernel
private theorem rule5136 : allBlock (strideStep D) 5136 3 = true := by decide +kernel
private theorem fixed5136 : allBlock (verifyFixed D) 5136 3 = true := by decide +kernel
private theorem rule5144 : allBlock (strideStep D) 5144 3 = true := by decide +kernel
private theorem fixed5144 : allBlock (verifyFixed D) 5144 3 = true := by decide +kernel
private theorem rule5152 : allBlock (strideStep D) 5152 3 = true := by decide +kernel
private theorem fixed5152 : allBlock (verifyFixed D) 5152 3 = true := by decide +kernel
private theorem rule5160 : allBlock (strideStep D) 5160 3 = true := by decide +kernel
private theorem fixed5160 : allBlock (verifyFixed D) 5160 3 = true := by decide +kernel
private theorem rule5168 : allBlock (strideStep D) 5168 3 = true := by decide +kernel
private theorem fixed5168 : allBlock (verifyFixed D) 5168 3 = true := by decide +kernel
private theorem rule5176 : allBlock (strideStep D) 5176 3 = true := by decide +kernel
private theorem fixed5176 : allBlock (verifyFixed D) 5176 3 = true := by decide +kernel
private theorem rule5184 : allBlock (strideStep D) 5184 3 = true := by decide +kernel
private theorem fixed5184 : allBlock (verifyFixed D) 5184 3 = true := by decide +kernel
private theorem rule5192 : allBlock (strideStep D) 5192 3 = true := by decide +kernel
private theorem fixed5192 : allBlock (verifyFixed D) 5192 3 = true := by decide +kernel
private theorem rule5200 : allBlock (strideStep D) 5200 3 = true := by decide +kernel
private theorem fixed5200 : allBlock (verifyFixed D) 5200 3 = true := by decide +kernel
private theorem rule5208 : allBlock (strideStep D) 5208 3 = true := by decide +kernel
private theorem fixed5208 : allBlock (verifyFixed D) 5208 3 = true := by decide +kernel
private theorem rule5216 : allBlock (strideStep D) 5216 3 = true := by decide +kernel
private theorem fixed5216 : allBlock (verifyFixed D) 5216 3 = true := by decide +kernel
private theorem rule5224 : allBlock (strideStep D) 5224 3 = true := by decide +kernel
private theorem fixed5224 : allBlock (verifyFixed D) 5224 3 = true := by decide +kernel
private theorem rule5232 : allBlock (strideStep D) 5232 3 = true := by decide +kernel
private theorem fixed5232 : allBlock (verifyFixed D) 5232 3 = true := by decide +kernel
private theorem rule5240 : allBlock (strideStep D) 5240 3 = true := by decide +kernel
private theorem fixed5240 : allBlock (verifyFixed D) 5240 3 = true := by decide +kernel
private theorem rule5248 : allBlock (strideStep D) 5248 3 = true := by decide +kernel
private theorem fixed5248 : allBlock (verifyFixed D) 5248 3 = true := by decide +kernel
private theorem rule5256 : allBlock (strideStep D) 5256 3 = true := by decide +kernel
private theorem fixed5256 : allBlock (verifyFixed D) 5256 3 = true := by decide +kernel
private theorem rule5264 : allBlock (strideStep D) 5264 3 = true := by decide +kernel
private theorem fixed5264 : allBlock (verifyFixed D) 5264 3 = true := by decide +kernel
private theorem rule5272 : allBlock (strideStep D) 5272 3 = true := by decide +kernel
private theorem fixed5272 : allBlock (verifyFixed D) 5272 3 = true := by decide +kernel
private theorem rule5280 : allBlock (strideStep D) 5280 3 = true := by decide +kernel
private theorem fixed5280 : allBlock (verifyFixed D) 5280 3 = true := by decide +kernel
private theorem rule5288 : allBlock (strideStep D) 5288 3 = true := by decide +kernel
private theorem fixed5288 : allBlock (verifyFixed D) 5288 3 = true := by decide +kernel
private theorem rule5296 : allBlock (strideStep D) 5296 3 = true := by decide +kernel
private theorem fixed5296 : allBlock (verifyFixed D) 5296 3 = true := by decide +kernel
private theorem rule5304 : allBlock (strideStep D) 5304 3 = true := by decide +kernel
private theorem fixed5304 : allBlock (verifyFixed D) 5304 3 = true := by decide +kernel
private theorem rule5312 : allBlock (strideStep D) 5312 3 = true := by decide +kernel
private theorem fixed5312 : allBlock (verifyFixed D) 5312 3 = true := by decide +kernel
private theorem rule5320 : allBlock (strideStep D) 5320 3 = true := by decide +kernel
private theorem fixed5320 : allBlock (verifyFixed D) 5320 3 = true := by decide +kernel
private theorem rule5328 : allBlock (strideStep D) 5328 3 = true := by decide +kernel
private theorem fixed5328 : allBlock (verifyFixed D) 5328 3 = true := by decide +kernel
private theorem rule5336 : allBlock (strideStep D) 5336 3 = true := by decide +kernel
private theorem fixed5336 : allBlock (verifyFixed D) 5336 3 = true := by decide +kernel
private theorem rule5344 : allBlock (strideStep D) 5344 3 = true := by decide +kernel
private theorem fixed5344 : allBlock (verifyFixed D) 5344 3 = true := by decide +kernel
private theorem rule5352 : allBlock (strideStep D) 5352 3 = true := by decide +kernel
private theorem fixed5352 : allBlock (verifyFixed D) 5352 3 = true := by decide +kernel
private theorem rule5360 : allBlock (strideStep D) 5360 3 = true := by decide +kernel
private theorem fixed5360 : allBlock (verifyFixed D) 5360 3 = true := by decide +kernel
private theorem rule5368 : allBlock (strideStep D) 5368 3 = true := by decide +kernel
private theorem fixed5368 : allBlock (verifyFixed D) 5368 3 = true := by decide +kernel
private theorem rule5376 : allBlock (strideStep D) 5376 3 = true := by decide +kernel
private theorem fixed5376 : allBlock (verifyFixed D) 5376 3 = true := by decide +kernel
private theorem rule5384 : allBlock (strideStep D) 5384 3 = true := by decide +kernel
private theorem fixed5384 : allBlock (verifyFixed D) 5384 3 = true := by decide +kernel
private theorem rule5392 : allBlock (strideStep D) 5392 3 = true := by decide +kernel
private theorem fixed5392 : allBlock (verifyFixed D) 5392 3 = true := by decide +kernel
private theorem rule5400 : allBlock (strideStep D) 5400 3 = true := by decide +kernel
private theorem fixed5400 : allBlock (verifyFixed D) 5400 3 = true := by decide +kernel
private theorem rule5408 : allBlock (strideStep D) 5408 3 = true := by decide +kernel
private theorem fixed5408 : allBlock (verifyFixed D) 5408 3 = true := by decide +kernel
private theorem rule5416 : allBlock (strideStep D) 5416 3 = true := by decide +kernel
private theorem fixed5416 : allBlock (verifyFixed D) 5416 3 = true := by decide +kernel
private theorem rule5424 : allBlock (strideStep D) 5424 3 = true := by decide +kernel
private theorem fixed5424 : allBlock (verifyFixed D) 5424 3 = true := by decide +kernel
private theorem rule5432 : allBlock (strideStep D) 5432 3 = true := by decide +kernel
private theorem fixed5432 : allBlock (verifyFixed D) 5432 3 = true := by decide +kernel
private theorem rule5440 : allBlock (strideStep D) 5440 3 = true := by decide +kernel
private theorem fixed5440 : allBlock (verifyFixed D) 5440 3 = true := by decide +kernel
private theorem rule5448 : allBlock (strideStep D) 5448 3 = true := by decide +kernel
private theorem fixed5448 : allBlock (verifyFixed D) 5448 3 = true := by decide +kernel
private theorem rule5456 : allBlock (strideStep D) 5456 3 = true := by decide +kernel
private theorem fixed5456 : allBlock (verifyFixed D) 5456 3 = true := by decide +kernel
private theorem rule5464 : allBlock (strideStep D) 5464 3 = true := by decide +kernel
private theorem fixed5464 : allBlock (verifyFixed D) 5464 3 = true := by decide +kernel
private theorem rule5472 : allBlock (strideStep D) 5472 3 = true := by decide +kernel
private theorem fixed5472 : allBlock (verifyFixed D) 5472 3 = true := by decide +kernel
private theorem rule5480 : allBlock (strideStep D) 5480 3 = true := by decide +kernel
private theorem fixed5480 : allBlock (verifyFixed D) 5480 3 = true := by decide +kernel
private theorem rule5488 : allBlock (strideStep D) 5488 3 = true := by decide +kernel
private theorem fixed5488 : allBlock (verifyFixed D) 5488 3 = true := by decide +kernel
private theorem rule5496 : allBlock (strideStep D) 5496 3 = true := by decide +kernel
private theorem fixed5496 : allBlock (verifyFixed D) 5496 3 = true := by decide +kernel
private theorem rule5504 : allBlock (strideStep D) 5504 3 = true := by decide +kernel
private theorem fixed5504 : allBlock (verifyFixed D) 5504 3 = true := by decide +kernel
private theorem rule5512 : allBlock (strideStep D) 5512 3 = true := by decide +kernel
private theorem fixed5512 : allBlock (verifyFixed D) 5512 3 = true := by decide +kernel
private theorem rule5520 : allBlock (strideStep D) 5520 3 = true := by decide +kernel
private theorem fixed5520 : allBlock (verifyFixed D) 5520 3 = true := by decide +kernel
private theorem rule5528 : allBlock (strideStep D) 5528 3 = true := by decide +kernel
private theorem fixed5528 : allBlock (verifyFixed D) 5528 3 = true := by decide +kernel
private theorem rule5536 : allBlock (strideStep D) 5536 3 = true := by decide +kernel
private theorem fixed5536 : allBlock (verifyFixed D) 5536 3 = true := by decide +kernel
private theorem rule5544 : allBlock (strideStep D) 5544 3 = true := by decide +kernel
private theorem fixed5544 : allBlock (verifyFixed D) 5544 3 = true := by decide +kernel
private theorem rule5552 : allBlock (strideStep D) 5552 3 = true := by decide +kernel
private theorem fixed5552 : allBlock (verifyFixed D) 5552 3 = true := by decide +kernel
private theorem rule5560 : allBlock (strideStep D) 5560 3 = true := by decide +kernel
private theorem fixed5560 : allBlock (verifyFixed D) 5560 3 = true := by decide +kernel
private theorem rule5568 : allBlock (strideStep D) 5568 3 = true := by decide +kernel
private theorem fixed5568 : allBlock (verifyFixed D) 5568 3 = true := by decide +kernel
private theorem rule5576 : allBlock (strideStep D) 5576 3 = true := by decide +kernel
private theorem fixed5576 : allBlock (verifyFixed D) 5576 3 = true := by decide +kernel
private theorem rule5584 : allBlock (strideStep D) 5584 3 = true := by decide +kernel
private theorem fixed5584 : allBlock (verifyFixed D) 5584 3 = true := by decide +kernel
private theorem rule5592 : allBlock (strideStep D) 5592 3 = true := by decide +kernel
private theorem fixed5592 : allBlock (verifyFixed D) 5592 3 = true := by decide +kernel
private theorem rule5600 : allBlock (strideStep D) 5600 3 = true := by decide +kernel
private theorem fixed5600 : allBlock (verifyFixed D) 5600 3 = true := by decide +kernel
private theorem rule5608 : allBlock (strideStep D) 5608 3 = true := by decide +kernel
private theorem fixed5608 : allBlock (verifyFixed D) 5608 3 = true := by decide +kernel
private theorem rule5616 : allBlock (strideStep D) 5616 3 = true := by decide +kernel
private theorem fixed5616 : allBlock (verifyFixed D) 5616 3 = true := by decide +kernel
private theorem rule5624 : allBlock (strideStep D) 5624 3 = true := by decide +kernel
private theorem fixed5624 : allBlock (verifyFixed D) 5624 3 = true := by decide +kernel
theorem rules5120 : Band (strideStep D) 5120 5632 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule5120) (band_block rule5128)) (band_merge (band_block rule5136) (band_block rule5144))) (band_merge (band_merge (band_block rule5152) (band_block rule5160)) (band_merge (band_block rule5168) (band_block rule5176)))) (band_merge (band_merge (band_merge (band_block rule5184) (band_block rule5192)) (band_merge (band_block rule5200) (band_block rule5208))) (band_merge (band_merge (band_block rule5216) (band_block rule5224)) (band_merge (band_block rule5232) (band_block rule5240))))) (band_merge (band_merge (band_merge (band_merge (band_block rule5248) (band_block rule5256)) (band_merge (band_block rule5264) (band_block rule5272))) (band_merge (band_merge (band_block rule5280) (band_block rule5288)) (band_merge (band_block rule5296) (band_block rule5304)))) (band_merge (band_merge (band_merge (band_block rule5312) (band_block rule5320)) (band_merge (band_block rule5328) (band_block rule5336))) (band_merge (band_merge (band_block rule5344) (band_block rule5352)) (band_merge (band_block rule5360) (band_block rule5368)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule5376) (band_block rule5384)) (band_merge (band_block rule5392) (band_block rule5400))) (band_merge (band_merge (band_block rule5408) (band_block rule5416)) (band_merge (band_block rule5424) (band_block rule5432)))) (band_merge (band_merge (band_merge (band_block rule5440) (band_block rule5448)) (band_merge (band_block rule5456) (band_block rule5464))) (band_merge (band_merge (band_block rule5472) (band_block rule5480)) (band_merge (band_block rule5488) (band_block rule5496))))) (band_merge (band_merge (band_merge (band_merge (band_block rule5504) (band_block rule5512)) (band_merge (band_block rule5520) (band_block rule5528))) (band_merge (band_merge (band_block rule5536) (band_block rule5544)) (band_merge (band_block rule5552) (band_block rule5560)))) (band_merge (band_merge (band_merge (band_block rule5568) (band_block rule5576)) (band_merge (band_block rule5584) (band_block rule5592))) (band_merge (band_merge (band_block rule5600) (band_block rule5608)) (band_merge (band_block rule5616) (band_block rule5624)))))))
theorem fixeds5120 : Band (verifyFixed D) 5120 5632 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed5120) (band_block fixed5128)) (band_merge (band_block fixed5136) (band_block fixed5144))) (band_merge (band_merge (band_block fixed5152) (band_block fixed5160)) (band_merge (band_block fixed5168) (band_block fixed5176)))) (band_merge (band_merge (band_merge (band_block fixed5184) (band_block fixed5192)) (band_merge (band_block fixed5200) (band_block fixed5208))) (band_merge (band_merge (band_block fixed5216) (band_block fixed5224)) (band_merge (band_block fixed5232) (band_block fixed5240))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed5248) (band_block fixed5256)) (band_merge (band_block fixed5264) (band_block fixed5272))) (band_merge (band_merge (band_block fixed5280) (band_block fixed5288)) (band_merge (band_block fixed5296) (band_block fixed5304)))) (band_merge (band_merge (band_merge (band_block fixed5312) (band_block fixed5320)) (band_merge (band_block fixed5328) (band_block fixed5336))) (band_merge (band_merge (band_block fixed5344) (band_block fixed5352)) (band_merge (band_block fixed5360) (band_block fixed5368)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed5376) (band_block fixed5384)) (band_merge (band_block fixed5392) (band_block fixed5400))) (band_merge (band_merge (band_block fixed5408) (band_block fixed5416)) (band_merge (band_block fixed5424) (band_block fixed5432)))) (band_merge (band_merge (band_merge (band_block fixed5440) (band_block fixed5448)) (band_merge (band_block fixed5456) (band_block fixed5464))) (band_merge (band_merge (band_block fixed5472) (band_block fixed5480)) (band_merge (band_block fixed5488) (band_block fixed5496))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed5504) (band_block fixed5512)) (band_merge (band_block fixed5520) (band_block fixed5528))) (band_merge (band_merge (band_block fixed5536) (band_block fixed5544)) (band_merge (band_block fixed5552) (band_block fixed5560)))) (band_merge (band_merge (band_merge (band_block fixed5568) (band_block fixed5576)) (band_merge (band_block fixed5584) (band_block fixed5592))) (band_merge (band_merge (band_block fixed5600) (band_block fixed5608)) (band_merge (band_block fixed5616) (band_block fixed5624)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule5632 : allBlock (strideStep D) 5632 3 = true := by decide +kernel
private theorem fixed5632 : allBlock (verifyFixed D) 5632 3 = true := by decide +kernel
private theorem rule5640 : allBlock (strideStep D) 5640 3 = true := by decide +kernel
private theorem fixed5640 : allBlock (verifyFixed D) 5640 3 = true := by decide +kernel
private theorem rule5648 : allBlock (strideStep D) 5648 3 = true := by decide +kernel
private theorem fixed5648 : allBlock (verifyFixed D) 5648 3 = true := by decide +kernel
private theorem rule5656 : allBlock (strideStep D) 5656 3 = true := by decide +kernel
private theorem fixed5656 : allBlock (verifyFixed D) 5656 3 = true := by decide +kernel
private theorem rule5664 : allBlock (strideStep D) 5664 3 = true := by decide +kernel
private theorem fixed5664 : allBlock (verifyFixed D) 5664 3 = true := by decide +kernel
private theorem rule5672 : allBlock (strideStep D) 5672 3 = true := by decide +kernel
private theorem fixed5672 : allBlock (verifyFixed D) 5672 3 = true := by decide +kernel
private theorem rule5680 : allBlock (strideStep D) 5680 3 = true := by decide +kernel
private theorem fixed5680 : allBlock (verifyFixed D) 5680 3 = true := by decide +kernel
private theorem rule5688 : allBlock (strideStep D) 5688 3 = true := by decide +kernel
private theorem fixed5688 : allBlock (verifyFixed D) 5688 3 = true := by decide +kernel
private theorem rule5696 : allBlock (strideStep D) 5696 3 = true := by decide +kernel
private theorem fixed5696 : allBlock (verifyFixed D) 5696 3 = true := by decide +kernel
private theorem rule5704 : allBlock (strideStep D) 5704 3 = true := by decide +kernel
private theorem fixed5704 : allBlock (verifyFixed D) 5704 3 = true := by decide +kernel
private theorem rule5712 : allBlock (strideStep D) 5712 3 = true := by decide +kernel
private theorem fixed5712 : allBlock (verifyFixed D) 5712 3 = true := by decide +kernel
private theorem rule5720 : allBlock (strideStep D) 5720 3 = true := by decide +kernel
private theorem fixed5720 : allBlock (verifyFixed D) 5720 3 = true := by decide +kernel
private theorem rule5728 : allBlock (strideStep D) 5728 3 = true := by decide +kernel
private theorem fixed5728 : allBlock (verifyFixed D) 5728 3 = true := by decide +kernel
private theorem rule5736 : allBlock (strideStep D) 5736 3 = true := by decide +kernel
private theorem fixed5736 : allBlock (verifyFixed D) 5736 3 = true := by decide +kernel
private theorem rule5744 : allBlock (strideStep D) 5744 3 = true := by decide +kernel
private theorem fixed5744 : allBlock (verifyFixed D) 5744 3 = true := by decide +kernel
private theorem rule5752 : allBlock (strideStep D) 5752 3 = true := by decide +kernel
private theorem fixed5752 : allBlock (verifyFixed D) 5752 3 = true := by decide +kernel
private theorem rule5760 : allBlock (strideStep D) 5760 3 = true := by decide +kernel
private theorem fixed5760 : allBlock (verifyFixed D) 5760 3 = true := by decide +kernel
private theorem rule5768 : allBlock (strideStep D) 5768 3 = true := by decide +kernel
private theorem fixed5768 : allBlock (verifyFixed D) 5768 3 = true := by decide +kernel
private theorem rule5776 : allBlock (strideStep D) 5776 3 = true := by decide +kernel
private theorem fixed5776 : allBlock (verifyFixed D) 5776 3 = true := by decide +kernel
private theorem rule5784 : allBlock (strideStep D) 5784 3 = true := by decide +kernel
private theorem fixed5784 : allBlock (verifyFixed D) 5784 3 = true := by decide +kernel
private theorem rule5792 : allBlock (strideStep D) 5792 3 = true := by decide +kernel
private theorem fixed5792 : allBlock (verifyFixed D) 5792 3 = true := by decide +kernel
private theorem rule5800 : allBlock (strideStep D) 5800 3 = true := by decide +kernel
private theorem fixed5800 : allBlock (verifyFixed D) 5800 3 = true := by decide +kernel
private theorem rule5808 : allBlock (strideStep D) 5808 3 = true := by decide +kernel
private theorem fixed5808 : allBlock (verifyFixed D) 5808 3 = true := by decide +kernel
private theorem rule5816 : allBlock (strideStep D) 5816 3 = true := by decide +kernel
private theorem fixed5816 : allBlock (verifyFixed D) 5816 3 = true := by decide +kernel
private theorem rule5824 : allBlock (strideStep D) 5824 3 = true := by decide +kernel
private theorem fixed5824 : allBlock (verifyFixed D) 5824 3 = true := by decide +kernel
private theorem rule5832 : allBlock (strideStep D) 5832 3 = true := by decide +kernel
private theorem fixed5832 : allBlock (verifyFixed D) 5832 3 = true := by decide +kernel
private theorem rule5840 : allBlock (strideStep D) 5840 3 = true := by decide +kernel
private theorem fixed5840 : allBlock (verifyFixed D) 5840 3 = true := by decide +kernel
private theorem rule5848 : allBlock (strideStep D) 5848 3 = true := by decide +kernel
private theorem fixed5848 : allBlock (verifyFixed D) 5848 3 = true := by decide +kernel
private theorem rule5856 : allBlock (strideStep D) 5856 3 = true := by decide +kernel
private theorem fixed5856 : allBlock (verifyFixed D) 5856 3 = true := by decide +kernel
private theorem rule5864 : allBlock (strideStep D) 5864 3 = true := by decide +kernel
private theorem fixed5864 : allBlock (verifyFixed D) 5864 3 = true := by decide +kernel
private theorem rule5872 : allBlock (strideStep D) 5872 3 = true := by decide +kernel
private theorem fixed5872 : allBlock (verifyFixed D) 5872 3 = true := by decide +kernel
private theorem rule5880 : allBlock (strideStep D) 5880 3 = true := by decide +kernel
private theorem fixed5880 : allBlock (verifyFixed D) 5880 3 = true := by decide +kernel
private theorem rule5888 : allBlock (strideStep D) 5888 3 = true := by decide +kernel
private theorem fixed5888 : allBlock (verifyFixed D) 5888 3 = true := by decide +kernel
private theorem rule5896 : allBlock (strideStep D) 5896 3 = true := by decide +kernel
private theorem fixed5896 : allBlock (verifyFixed D) 5896 3 = true := by decide +kernel
private theorem rule5904 : allBlock (strideStep D) 5904 3 = true := by decide +kernel
private theorem fixed5904 : allBlock (verifyFixed D) 5904 3 = true := by decide +kernel
private theorem rule5912 : allBlock (strideStep D) 5912 3 = true := by decide +kernel
private theorem fixed5912 : allBlock (verifyFixed D) 5912 3 = true := by decide +kernel
private theorem rule5920 : allBlock (strideStep D) 5920 3 = true := by decide +kernel
private theorem fixed5920 : allBlock (verifyFixed D) 5920 3 = true := by decide +kernel
private theorem rule5928 : allBlock (strideStep D) 5928 3 = true := by decide +kernel
private theorem fixed5928 : allBlock (verifyFixed D) 5928 3 = true := by decide +kernel
private theorem rule5936 : allBlock (strideStep D) 5936 3 = true := by decide +kernel
private theorem fixed5936 : allBlock (verifyFixed D) 5936 3 = true := by decide +kernel
private theorem rule5944 : allBlock (strideStep D) 5944 3 = true := by decide +kernel
private theorem fixed5944 : allBlock (verifyFixed D) 5944 3 = true := by decide +kernel
private theorem rule5952 : allBlock (strideStep D) 5952 3 = true := by decide +kernel
private theorem fixed5952 : allBlock (verifyFixed D) 5952 3 = true := by decide +kernel
private theorem rule5960 : allBlock (strideStep D) 5960 3 = true := by decide +kernel
private theorem fixed5960 : allBlock (verifyFixed D) 5960 3 = true := by decide +kernel
private theorem rule5968 : allBlock (strideStep D) 5968 3 = true := by decide +kernel
private theorem fixed5968 : allBlock (verifyFixed D) 5968 3 = true := by decide +kernel
private theorem rule5976 : allBlock (strideStep D) 5976 3 = true := by decide +kernel
private theorem fixed5976 : allBlock (verifyFixed D) 5976 3 = true := by decide +kernel
private theorem rule5984 : allBlock (strideStep D) 5984 3 = true := by decide +kernel
private theorem fixed5984 : allBlock (verifyFixed D) 5984 3 = true := by decide +kernel
private theorem rule5992 : allBlock (strideStep D) 5992 3 = true := by decide +kernel
private theorem fixed5992 : allBlock (verifyFixed D) 5992 3 = true := by decide +kernel
private theorem rule6000 : allBlock (strideStep D) 6000 3 = true := by decide +kernel
private theorem fixed6000 : allBlock (verifyFixed D) 6000 3 = true := by decide +kernel
private theorem rule6008 : allBlock (strideStep D) 6008 3 = true := by decide +kernel
private theorem fixed6008 : allBlock (verifyFixed D) 6008 3 = true := by decide +kernel
private theorem rule6016 : allBlock (strideStep D) 6016 3 = true := by decide +kernel
private theorem fixed6016 : allBlock (verifyFixed D) 6016 3 = true := by decide +kernel
private theorem rule6024 : allBlock (strideStep D) 6024 3 = true := by decide +kernel
private theorem fixed6024 : allBlock (verifyFixed D) 6024 3 = true := by decide +kernel
private theorem rule6032 : allBlock (strideStep D) 6032 3 = true := by decide +kernel
private theorem fixed6032 : allBlock (verifyFixed D) 6032 3 = true := by decide +kernel
private theorem rule6040 : allBlock (strideStep D) 6040 3 = true := by decide +kernel
private theorem fixed6040 : allBlock (verifyFixed D) 6040 3 = true := by decide +kernel
private theorem rule6048 : allBlock (strideStep D) 6048 3 = true := by decide +kernel
private theorem fixed6048 : allBlock (verifyFixed D) 6048 3 = true := by decide +kernel
private theorem rule6056 : allBlock (strideStep D) 6056 3 = true := by decide +kernel
private theorem fixed6056 : allBlock (verifyFixed D) 6056 3 = true := by decide +kernel
private theorem rule6064 : allBlock (strideStep D) 6064 3 = true := by decide +kernel
private theorem fixed6064 : allBlock (verifyFixed D) 6064 3 = true := by decide +kernel
private theorem rule6072 : allBlock (strideStep D) 6072 3 = true := by decide +kernel
private theorem fixed6072 : allBlock (verifyFixed D) 6072 3 = true := by decide +kernel
private theorem rule6080 : allBlock (strideStep D) 6080 3 = true := by decide +kernel
private theorem fixed6080 : allBlock (verifyFixed D) 6080 3 = true := by decide +kernel
private theorem rule6088 : allBlock (strideStep D) 6088 3 = true := by decide +kernel
private theorem fixed6088 : allBlock (verifyFixed D) 6088 3 = true := by decide +kernel
private theorem rule6096 : allBlock (strideStep D) 6096 3 = true := by decide +kernel
private theorem fixed6096 : allBlock (verifyFixed D) 6096 3 = true := by decide +kernel
private theorem rule6104 : allBlock (strideStep D) 6104 3 = true := by decide +kernel
private theorem fixed6104 : allBlock (verifyFixed D) 6104 3 = true := by decide +kernel
private theorem rule6112 : allBlock (strideStep D) 6112 3 = true := by decide +kernel
private theorem fixed6112 : allBlock (verifyFixed D) 6112 3 = true := by decide +kernel
private theorem rule6120 : allBlock (strideStep D) 6120 3 = true := by decide +kernel
private theorem fixed6120 : allBlock (verifyFixed D) 6120 3 = true := by decide +kernel
private theorem rule6128 : allBlock (strideStep D) 6128 3 = true := by decide +kernel
private theorem fixed6128 : allBlock (verifyFixed D) 6128 3 = true := by decide +kernel
private theorem rule6136 : allBlock (strideStep D) 6136 3 = true := by decide +kernel
private theorem fixed6136 : allBlock (verifyFixed D) 6136 3 = true := by decide +kernel
theorem rules5632 : Band (strideStep D) 5632 6144 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule5632) (band_block rule5640)) (band_merge (band_block rule5648) (band_block rule5656))) (band_merge (band_merge (band_block rule5664) (band_block rule5672)) (band_merge (band_block rule5680) (band_block rule5688)))) (band_merge (band_merge (band_merge (band_block rule5696) (band_block rule5704)) (band_merge (band_block rule5712) (band_block rule5720))) (band_merge (band_merge (band_block rule5728) (band_block rule5736)) (band_merge (band_block rule5744) (band_block rule5752))))) (band_merge (band_merge (band_merge (band_merge (band_block rule5760) (band_block rule5768)) (band_merge (band_block rule5776) (band_block rule5784))) (band_merge (band_merge (band_block rule5792) (band_block rule5800)) (band_merge (band_block rule5808) (band_block rule5816)))) (band_merge (band_merge (band_merge (band_block rule5824) (band_block rule5832)) (band_merge (band_block rule5840) (band_block rule5848))) (band_merge (band_merge (band_block rule5856) (band_block rule5864)) (band_merge (band_block rule5872) (band_block rule5880)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule5888) (band_block rule5896)) (band_merge (band_block rule5904) (band_block rule5912))) (band_merge (band_merge (band_block rule5920) (band_block rule5928)) (band_merge (band_block rule5936) (band_block rule5944)))) (band_merge (band_merge (band_merge (band_block rule5952) (band_block rule5960)) (band_merge (band_block rule5968) (band_block rule5976))) (band_merge (band_merge (band_block rule5984) (band_block rule5992)) (band_merge (band_block rule6000) (band_block rule6008))))) (band_merge (band_merge (band_merge (band_merge (band_block rule6016) (band_block rule6024)) (band_merge (band_block rule6032) (band_block rule6040))) (band_merge (band_merge (band_block rule6048) (band_block rule6056)) (band_merge (band_block rule6064) (band_block rule6072)))) (band_merge (band_merge (band_merge (band_block rule6080) (band_block rule6088)) (band_merge (band_block rule6096) (band_block rule6104))) (band_merge (band_merge (band_block rule6112) (band_block rule6120)) (band_merge (band_block rule6128) (band_block rule6136)))))))
theorem fixeds5632 : Band (verifyFixed D) 5632 6144 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed5632) (band_block fixed5640)) (band_merge (band_block fixed5648) (band_block fixed5656))) (band_merge (band_merge (band_block fixed5664) (band_block fixed5672)) (band_merge (band_block fixed5680) (band_block fixed5688)))) (band_merge (band_merge (band_merge (band_block fixed5696) (band_block fixed5704)) (band_merge (band_block fixed5712) (band_block fixed5720))) (band_merge (band_merge (band_block fixed5728) (band_block fixed5736)) (band_merge (band_block fixed5744) (band_block fixed5752))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed5760) (band_block fixed5768)) (band_merge (band_block fixed5776) (band_block fixed5784))) (band_merge (band_merge (band_block fixed5792) (band_block fixed5800)) (band_merge (band_block fixed5808) (band_block fixed5816)))) (band_merge (band_merge (band_merge (band_block fixed5824) (band_block fixed5832)) (band_merge (band_block fixed5840) (band_block fixed5848))) (band_merge (band_merge (band_block fixed5856) (band_block fixed5864)) (band_merge (band_block fixed5872) (band_block fixed5880)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed5888) (band_block fixed5896)) (band_merge (band_block fixed5904) (band_block fixed5912))) (band_merge (band_merge (band_block fixed5920) (band_block fixed5928)) (band_merge (band_block fixed5936) (band_block fixed5944)))) (band_merge (band_merge (band_merge (band_block fixed5952) (band_block fixed5960)) (band_merge (band_block fixed5968) (band_block fixed5976))) (band_merge (band_merge (band_block fixed5984) (band_block fixed5992)) (band_merge (band_block fixed6000) (band_block fixed6008))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed6016) (band_block fixed6024)) (band_merge (band_block fixed6032) (band_block fixed6040))) (band_merge (band_merge (band_block fixed6048) (band_block fixed6056)) (band_merge (band_block fixed6064) (band_block fixed6072)))) (band_merge (band_merge (band_merge (band_block fixed6080) (band_block fixed6088)) (band_merge (band_block fixed6096) (band_block fixed6104))) (band_merge (band_merge (band_block fixed6112) (band_block fixed6120)) (band_merge (band_block fixed6128) (band_block fixed6136)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule6144 : allBlock (strideStep D) 6144 3 = true := by decide +kernel
private theorem fixed6144 : allBlock (verifyFixed D) 6144 3 = true := by decide +kernel
private theorem rule6152 : allBlock (strideStep D) 6152 3 = true := by decide +kernel
private theorem fixed6152 : allBlock (verifyFixed D) 6152 3 = true := by decide +kernel
private theorem rule6160 : allBlock (strideStep D) 6160 3 = true := by decide +kernel
private theorem fixed6160 : allBlock (verifyFixed D) 6160 3 = true := by decide +kernel
private theorem rule6168 : allBlock (strideStep D) 6168 3 = true := by decide +kernel
private theorem fixed6168 : allBlock (verifyFixed D) 6168 3 = true := by decide +kernel
private theorem rule6176 : allBlock (strideStep D) 6176 3 = true := by decide +kernel
private theorem fixed6176 : allBlock (verifyFixed D) 6176 3 = true := by decide +kernel
private theorem rule6184 : allBlock (strideStep D) 6184 3 = true := by decide +kernel
private theorem fixed6184 : allBlock (verifyFixed D) 6184 3 = true := by decide +kernel
private theorem rule6192 : allBlock (strideStep D) 6192 3 = true := by decide +kernel
private theorem fixed6192 : allBlock (verifyFixed D) 6192 3 = true := by decide +kernel
private theorem rule6200 : allBlock (strideStep D) 6200 3 = true := by decide +kernel
private theorem fixed6200 : allBlock (verifyFixed D) 6200 3 = true := by decide +kernel
private theorem rule6208 : allBlock (strideStep D) 6208 3 = true := by decide +kernel
private theorem fixed6208 : allBlock (verifyFixed D) 6208 3 = true := by decide +kernel
private theorem rule6216 : allBlock (strideStep D) 6216 3 = true := by decide +kernel
private theorem fixed6216 : allBlock (verifyFixed D) 6216 3 = true := by decide +kernel
private theorem rule6224 : allBlock (strideStep D) 6224 3 = true := by decide +kernel
private theorem fixed6224 : allBlock (verifyFixed D) 6224 3 = true := by decide +kernel
private theorem rule6232 : allBlock (strideStep D) 6232 3 = true := by decide +kernel
private theorem fixed6232 : allBlock (verifyFixed D) 6232 3 = true := by decide +kernel
private theorem rule6240 : allBlock (strideStep D) 6240 3 = true := by decide +kernel
private theorem fixed6240 : allBlock (verifyFixed D) 6240 3 = true := by decide +kernel
private theorem rule6248 : allBlock (strideStep D) 6248 3 = true := by decide +kernel
private theorem fixed6248 : allBlock (verifyFixed D) 6248 3 = true := by decide +kernel
private theorem rule6256 : allBlock (strideStep D) 6256 3 = true := by decide +kernel
private theorem fixed6256 : allBlock (verifyFixed D) 6256 3 = true := by decide +kernel
private theorem rule6264 : allBlock (strideStep D) 6264 3 = true := by decide +kernel
private theorem fixed6264 : allBlock (verifyFixed D) 6264 3 = true := by decide +kernel
private theorem rule6272 : allBlock (strideStep D) 6272 3 = true := by decide +kernel
private theorem fixed6272 : allBlock (verifyFixed D) 6272 3 = true := by decide +kernel
private theorem rule6280 : allBlock (strideStep D) 6280 3 = true := by decide +kernel
private theorem fixed6280 : allBlock (verifyFixed D) 6280 3 = true := by decide +kernel
private theorem rule6288 : allBlock (strideStep D) 6288 3 = true := by decide +kernel
private theorem fixed6288 : allBlock (verifyFixed D) 6288 3 = true := by decide +kernel
private theorem rule6296 : allBlock (strideStep D) 6296 3 = true := by decide +kernel
private theorem fixed6296 : allBlock (verifyFixed D) 6296 3 = true := by decide +kernel
private theorem rule6304 : allBlock (strideStep D) 6304 3 = true := by decide +kernel
private theorem fixed6304 : allBlock (verifyFixed D) 6304 3 = true := by decide +kernel
private theorem rule6312 : allBlock (strideStep D) 6312 3 = true := by decide +kernel
private theorem fixed6312 : allBlock (verifyFixed D) 6312 3 = true := by decide +kernel
private theorem rule6320 : allBlock (strideStep D) 6320 3 = true := by decide +kernel
private theorem fixed6320 : allBlock (verifyFixed D) 6320 3 = true := by decide +kernel
private theorem rule6328 : allBlock (strideStep D) 6328 3 = true := by decide +kernel
private theorem fixed6328 : allBlock (verifyFixed D) 6328 3 = true := by decide +kernel
private theorem rule6336 : allBlock (strideStep D) 6336 3 = true := by decide +kernel
private theorem fixed6336 : allBlock (verifyFixed D) 6336 3 = true := by decide +kernel
private theorem rule6344 : allBlock (strideStep D) 6344 3 = true := by decide +kernel
private theorem fixed6344 : allBlock (verifyFixed D) 6344 3 = true := by decide +kernel
private theorem rule6352 : allBlock (strideStep D) 6352 3 = true := by decide +kernel
private theorem fixed6352 : allBlock (verifyFixed D) 6352 3 = true := by decide +kernel
private theorem rule6360 : allBlock (strideStep D) 6360 3 = true := by decide +kernel
private theorem fixed6360 : allBlock (verifyFixed D) 6360 3 = true := by decide +kernel
private theorem rule6368 : allBlock (strideStep D) 6368 3 = true := by decide +kernel
private theorem fixed6368 : allBlock (verifyFixed D) 6368 3 = true := by decide +kernel
private theorem rule6376 : allBlock (strideStep D) 6376 3 = true := by decide +kernel
private theorem fixed6376 : allBlock (verifyFixed D) 6376 3 = true := by decide +kernel
private theorem rule6384 : allBlock (strideStep D) 6384 3 = true := by decide +kernel
private theorem fixed6384 : allBlock (verifyFixed D) 6384 3 = true := by decide +kernel
private theorem rule6392 : allBlock (strideStep D) 6392 3 = true := by decide +kernel
private theorem fixed6392 : allBlock (verifyFixed D) 6392 3 = true := by decide +kernel
private theorem rule6400 : allBlock (strideStep D) 6400 3 = true := by decide +kernel
private theorem fixed6400 : allBlock (verifyFixed D) 6400 3 = true := by decide +kernel
private theorem rule6408 : allBlock (strideStep D) 6408 3 = true := by decide +kernel
private theorem fixed6408 : allBlock (verifyFixed D) 6408 3 = true := by decide +kernel
private theorem rule6416 : allBlock (strideStep D) 6416 3 = true := by decide +kernel
private theorem fixed6416 : allBlock (verifyFixed D) 6416 3 = true := by decide +kernel
private theorem rule6424 : allBlock (strideStep D) 6424 3 = true := by decide +kernel
private theorem fixed6424 : allBlock (verifyFixed D) 6424 3 = true := by decide +kernel
private theorem rule6432 : allBlock (strideStep D) 6432 3 = true := by decide +kernel
private theorem fixed6432 : allBlock (verifyFixed D) 6432 3 = true := by decide +kernel
private theorem rule6440 : allBlock (strideStep D) 6440 3 = true := by decide +kernel
private theorem fixed6440 : allBlock (verifyFixed D) 6440 3 = true := by decide +kernel
private theorem rule6448 : allBlock (strideStep D) 6448 3 = true := by decide +kernel
private theorem fixed6448 : allBlock (verifyFixed D) 6448 3 = true := by decide +kernel
private theorem rule6456 : allBlock (strideStep D) 6456 3 = true := by decide +kernel
private theorem fixed6456 : allBlock (verifyFixed D) 6456 3 = true := by decide +kernel
private theorem rule6464 : allBlock (strideStep D) 6464 3 = true := by decide +kernel
private theorem fixed6464 : allBlock (verifyFixed D) 6464 3 = true := by decide +kernel
private theorem rule6472 : allBlock (strideStep D) 6472 3 = true := by decide +kernel
private theorem fixed6472 : allBlock (verifyFixed D) 6472 3 = true := by decide +kernel
private theorem rule6480 : allBlock (strideStep D) 6480 3 = true := by decide +kernel
private theorem fixed6480 : allBlock (verifyFixed D) 6480 3 = true := by decide +kernel
private theorem rule6488 : allBlock (strideStep D) 6488 3 = true := by decide +kernel
private theorem fixed6488 : allBlock (verifyFixed D) 6488 3 = true := by decide +kernel
private theorem rule6496 : allBlock (strideStep D) 6496 3 = true := by decide +kernel
private theorem fixed6496 : allBlock (verifyFixed D) 6496 3 = true := by decide +kernel
private theorem rule6504 : allBlock (strideStep D) 6504 3 = true := by decide +kernel
private theorem fixed6504 : allBlock (verifyFixed D) 6504 3 = true := by decide +kernel
private theorem rule6512 : allBlock (strideStep D) 6512 3 = true := by decide +kernel
private theorem fixed6512 : allBlock (verifyFixed D) 6512 3 = true := by decide +kernel
private theorem rule6520 : allBlock (strideStep D) 6520 3 = true := by decide +kernel
private theorem fixed6520 : allBlock (verifyFixed D) 6520 3 = true := by decide +kernel
private theorem rule6528 : allBlock (strideStep D) 6528 3 = true := by decide +kernel
private theorem fixed6528 : allBlock (verifyFixed D) 6528 3 = true := by decide +kernel
private theorem rule6536 : allBlock (strideStep D) 6536 3 = true := by decide +kernel
private theorem fixed6536 : allBlock (verifyFixed D) 6536 3 = true := by decide +kernel
private theorem rule6544 : allBlock (strideStep D) 6544 3 = true := by decide +kernel
private theorem fixed6544 : allBlock (verifyFixed D) 6544 3 = true := by decide +kernel
private theorem rule6552 : allBlock (strideStep D) 6552 3 = true := by decide +kernel
private theorem fixed6552 : allBlock (verifyFixed D) 6552 3 = true := by decide +kernel
private theorem rule6560 : allBlock (strideStep D) 6560 3 = true := by decide +kernel
private theorem fixed6560 : allBlock (verifyFixed D) 6560 3 = true := by decide +kernel
private theorem rule6568 : allBlock (strideStep D) 6568 3 = true := by decide +kernel
private theorem fixed6568 : allBlock (verifyFixed D) 6568 3 = true := by decide +kernel
private theorem rule6576 : allBlock (strideStep D) 6576 3 = true := by decide +kernel
private theorem fixed6576 : allBlock (verifyFixed D) 6576 3 = true := by decide +kernel
private theorem rule6584 : allBlock (strideStep D) 6584 3 = true := by decide +kernel
private theorem fixed6584 : allBlock (verifyFixed D) 6584 3 = true := by decide +kernel
private theorem rule6592 : allBlock (strideStep D) 6592 3 = true := by decide +kernel
private theorem fixed6592 : allBlock (verifyFixed D) 6592 3 = true := by decide +kernel
private theorem rule6600 : allBlock (strideStep D) 6600 3 = true := by decide +kernel
private theorem fixed6600 : allBlock (verifyFixed D) 6600 3 = true := by decide +kernel
private theorem rule6608 : allBlock (strideStep D) 6608 3 = true := by decide +kernel
private theorem fixed6608 : allBlock (verifyFixed D) 6608 3 = true := by decide +kernel
private theorem rule6616 : allBlock (strideStep D) 6616 3 = true := by decide +kernel
private theorem fixed6616 : allBlock (verifyFixed D) 6616 3 = true := by decide +kernel
private theorem rule6624 : allBlock (strideStep D) 6624 3 = true := by decide +kernel
private theorem fixed6624 : allBlock (verifyFixed D) 6624 3 = true := by decide +kernel
private theorem rule6632 : allBlock (strideStep D) 6632 3 = true := by decide +kernel
private theorem fixed6632 : allBlock (verifyFixed D) 6632 3 = true := by decide +kernel
private theorem rule6640 : allBlock (strideStep D) 6640 3 = true := by decide +kernel
private theorem fixed6640 : allBlock (verifyFixed D) 6640 3 = true := by decide +kernel
private theorem rule6648 : allBlock (strideStep D) 6648 3 = true := by decide +kernel
private theorem fixed6648 : allBlock (verifyFixed D) 6648 3 = true := by decide +kernel
theorem rules6144 : Band (strideStep D) 6144 6656 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule6144) (band_block rule6152)) (band_merge (band_block rule6160) (band_block rule6168))) (band_merge (band_merge (band_block rule6176) (band_block rule6184)) (band_merge (band_block rule6192) (band_block rule6200)))) (band_merge (band_merge (band_merge (band_block rule6208) (band_block rule6216)) (band_merge (band_block rule6224) (band_block rule6232))) (band_merge (band_merge (band_block rule6240) (band_block rule6248)) (band_merge (band_block rule6256) (band_block rule6264))))) (band_merge (band_merge (band_merge (band_merge (band_block rule6272) (band_block rule6280)) (band_merge (band_block rule6288) (band_block rule6296))) (band_merge (band_merge (band_block rule6304) (band_block rule6312)) (band_merge (band_block rule6320) (band_block rule6328)))) (band_merge (band_merge (band_merge (band_block rule6336) (band_block rule6344)) (band_merge (band_block rule6352) (band_block rule6360))) (band_merge (band_merge (band_block rule6368) (band_block rule6376)) (band_merge (band_block rule6384) (band_block rule6392)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule6400) (band_block rule6408)) (band_merge (band_block rule6416) (band_block rule6424))) (band_merge (band_merge (band_block rule6432) (band_block rule6440)) (band_merge (band_block rule6448) (band_block rule6456)))) (band_merge (band_merge (band_merge (band_block rule6464) (band_block rule6472)) (band_merge (band_block rule6480) (band_block rule6488))) (band_merge (band_merge (band_block rule6496) (band_block rule6504)) (band_merge (band_block rule6512) (band_block rule6520))))) (band_merge (band_merge (band_merge (band_merge (band_block rule6528) (band_block rule6536)) (band_merge (band_block rule6544) (band_block rule6552))) (band_merge (band_merge (band_block rule6560) (band_block rule6568)) (band_merge (band_block rule6576) (band_block rule6584)))) (band_merge (band_merge (band_merge (band_block rule6592) (band_block rule6600)) (band_merge (band_block rule6608) (band_block rule6616))) (band_merge (band_merge (band_block rule6624) (band_block rule6632)) (band_merge (band_block rule6640) (band_block rule6648)))))))
theorem fixeds6144 : Band (verifyFixed D) 6144 6656 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed6144) (band_block fixed6152)) (band_merge (band_block fixed6160) (band_block fixed6168))) (band_merge (band_merge (band_block fixed6176) (band_block fixed6184)) (band_merge (band_block fixed6192) (band_block fixed6200)))) (band_merge (band_merge (band_merge (band_block fixed6208) (band_block fixed6216)) (band_merge (band_block fixed6224) (band_block fixed6232))) (band_merge (band_merge (band_block fixed6240) (band_block fixed6248)) (band_merge (band_block fixed6256) (band_block fixed6264))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed6272) (band_block fixed6280)) (band_merge (band_block fixed6288) (band_block fixed6296))) (band_merge (band_merge (band_block fixed6304) (band_block fixed6312)) (band_merge (band_block fixed6320) (band_block fixed6328)))) (band_merge (band_merge (band_merge (band_block fixed6336) (band_block fixed6344)) (band_merge (band_block fixed6352) (band_block fixed6360))) (band_merge (band_merge (band_block fixed6368) (band_block fixed6376)) (band_merge (band_block fixed6384) (band_block fixed6392)))))) (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed6400) (band_block fixed6408)) (band_merge (band_block fixed6416) (band_block fixed6424))) (band_merge (band_merge (band_block fixed6432) (band_block fixed6440)) (band_merge (band_block fixed6448) (band_block fixed6456)))) (band_merge (band_merge (band_merge (band_block fixed6464) (band_block fixed6472)) (band_merge (band_block fixed6480) (band_block fixed6488))) (band_merge (band_merge (band_block fixed6496) (band_block fixed6504)) (band_merge (band_block fixed6512) (band_block fixed6520))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed6528) (band_block fixed6536)) (band_merge (band_block fixed6544) (band_block fixed6552))) (band_merge (band_merge (band_block fixed6560) (band_block fixed6568)) (band_merge (band_block fixed6576) (band_block fixed6584)))) (band_merge (band_merge (band_merge (band_block fixed6592) (band_block fixed6600)) (band_merge (band_block fixed6608) (band_block fixed6616))) (band_merge (band_merge (band_block fixed6624) (band_block fixed6632)) (band_merge (band_block fixed6640) (band_block fixed6648)))))))
end CheckTable

namespace CheckTable
open CommaTable
private theorem rule6656 : allBlock (strideStep D) 6656 3 = true := by decide +kernel
private theorem fixed6656 : allBlock (verifyFixed D) 6656 3 = true := by decide +kernel
private theorem rule6664 : allBlock (strideStep D) 6664 3 = true := by decide +kernel
private theorem fixed6664 : allBlock (verifyFixed D) 6664 3 = true := by decide +kernel
private theorem rule6672 : allBlock (strideStep D) 6672 3 = true := by decide +kernel
private theorem fixed6672 : allBlock (verifyFixed D) 6672 3 = true := by decide +kernel
private theorem rule6680 : allBlock (strideStep D) 6680 3 = true := by decide +kernel
private theorem fixed6680 : allBlock (verifyFixed D) 6680 3 = true := by decide +kernel
private theorem rule6688 : allBlock (strideStep D) 6688 3 = true := by decide +kernel
private theorem fixed6688 : allBlock (verifyFixed D) 6688 3 = true := by decide +kernel
private theorem rule6696 : allBlock (strideStep D) 6696 3 = true := by decide +kernel
private theorem fixed6696 : allBlock (verifyFixed D) 6696 3 = true := by decide +kernel
private theorem rule6704 : allBlock (strideStep D) 6704 3 = true := by decide +kernel
private theorem fixed6704 : allBlock (verifyFixed D) 6704 3 = true := by decide +kernel
private theorem rule6712 : allBlock (strideStep D) 6712 3 = true := by decide +kernel
private theorem fixed6712 : allBlock (verifyFixed D) 6712 3 = true := by decide +kernel
private theorem rule6720 : allBlock (strideStep D) 6720 3 = true := by decide +kernel
private theorem fixed6720 : allBlock (verifyFixed D) 6720 3 = true := by decide +kernel
private theorem rule6728 : allBlock (strideStep D) 6728 3 = true := by decide +kernel
private theorem fixed6728 : allBlock (verifyFixed D) 6728 3 = true := by decide +kernel
private theorem rule6736 : allBlock (strideStep D) 6736 3 = true := by decide +kernel
private theorem fixed6736 : allBlock (verifyFixed D) 6736 3 = true := by decide +kernel
private theorem rule6744 : allBlock (strideStep D) 6744 3 = true := by decide +kernel
private theorem fixed6744 : allBlock (verifyFixed D) 6744 3 = true := by decide +kernel
private theorem rule6752 : allBlock (strideStep D) 6752 3 = true := by decide +kernel
private theorem fixed6752 : allBlock (verifyFixed D) 6752 3 = true := by decide +kernel
private theorem rule6760 : allBlock (strideStep D) 6760 3 = true := by decide +kernel
private theorem fixed6760 : allBlock (verifyFixed D) 6760 3 = true := by decide +kernel
private theorem rule6768 : allBlock (strideStep D) 6768 3 = true := by decide +kernel
private theorem fixed6768 : allBlock (verifyFixed D) 6768 3 = true := by decide +kernel
private theorem rule6776 : allBlock (strideStep D) 6776 3 = true := by decide +kernel
private theorem fixed6776 : allBlock (verifyFixed D) 6776 3 = true := by decide +kernel
private theorem rule6784 : allBlock (strideStep D) 6784 3 = true := by decide +kernel
private theorem fixed6784 : allBlock (verifyFixed D) 6784 3 = true := by decide +kernel
private theorem rule6792 : allBlock (strideStep D) 6792 3 = true := by decide +kernel
private theorem fixed6792 : allBlock (verifyFixed D) 6792 3 = true := by decide +kernel
private theorem rule6800 : allBlock (strideStep D) 6800 3 = true := by decide +kernel
private theorem fixed6800 : allBlock (verifyFixed D) 6800 3 = true := by decide +kernel
private theorem rule6808 : allBlock (strideStep D) 6808 3 = true := by decide +kernel
private theorem fixed6808 : allBlock (verifyFixed D) 6808 3 = true := by decide +kernel
private theorem rule6816 : allBlock (strideStep D) 6816 3 = true := by decide +kernel
private theorem fixed6816 : allBlock (verifyFixed D) 6816 3 = true := by decide +kernel
private theorem rule6824 : allBlock (strideStep D) 6824 3 = true := by decide +kernel
private theorem fixed6824 : allBlock (verifyFixed D) 6824 3 = true := by decide +kernel
private theorem rule6832 : allBlock (strideStep D) 6832 3 = true := by decide +kernel
private theorem fixed6832 : allBlock (verifyFixed D) 6832 3 = true := by decide +kernel
private theorem rule6840 : allBlock (strideStep D) 6840 3 = true := by decide +kernel
private theorem fixed6840 : allBlock (verifyFixed D) 6840 3 = true := by decide +kernel
private theorem rule6848 : allBlock (strideStep D) 6848 3 = true := by decide +kernel
private theorem fixed6848 : allBlock (verifyFixed D) 6848 3 = true := by decide +kernel
private theorem rule6856 : allBlock (strideStep D) 6856 3 = true := by decide +kernel
private theorem fixed6856 : allBlock (verifyFixed D) 6856 3 = true := by decide +kernel
private theorem rule6864 : allBlock (strideStep D) 6864 3 = true := by decide +kernel
private theorem fixed6864 : allBlock (verifyFixed D) 6864 3 = true := by decide +kernel
private theorem rule6872 : allBlock (strideStep D) 6872 3 = true := by decide +kernel
private theorem fixed6872 : allBlock (verifyFixed D) 6872 3 = true := by decide +kernel
private theorem rule6880 : allBlock (strideStep D) 6880 3 = true := by decide +kernel
private theorem fixed6880 : allBlock (verifyFixed D) 6880 3 = true := by decide +kernel
private theorem rule6888 : allBlock (strideStep D) 6888 3 = true := by decide +kernel
private theorem fixed6888 : allBlock (verifyFixed D) 6888 3 = true := by decide +kernel
private theorem rule6896 : allBlock (strideStep D) 6896 3 = true := by decide +kernel
private theorem fixed6896 : allBlock (verifyFixed D) 6896 3 = true := by decide +kernel
private theorem rule6904 : allBlock (strideStep D) 6904 3 = true := by decide +kernel
private theorem fixed6904 : allBlock (verifyFixed D) 6904 3 = true := by decide +kernel
private theorem rule6912 : allBlock (strideStep D) 6912 3 = true := by decide +kernel
private theorem fixed6912 : allBlock (verifyFixed D) 6912 3 = true := by decide +kernel
private theorem rule6920 : allBlock (strideStep D) 6920 3 = true := by decide +kernel
private theorem fixed6920 : allBlock (verifyFixed D) 6920 3 = true := by decide +kernel
private theorem rule6928 : allBlock (strideStep D) 6928 3 = true := by decide +kernel
private theorem fixed6928 : allBlock (verifyFixed D) 6928 3 = true := by decide +kernel
private theorem rule6936 : allBlock (strideStep D) 6936 3 = true := by decide +kernel
private theorem fixed6936 : allBlock (verifyFixed D) 6936 3 = true := by decide +kernel
private theorem rule6944 : allBlock (strideStep D) 6944 3 = true := by decide +kernel
private theorem fixed6944 : allBlock (verifyFixed D) 6944 3 = true := by decide +kernel
private theorem rule6952 : allBlock (strideStep D) 6952 3 = true := by decide +kernel
private theorem fixed6952 : allBlock (verifyFixed D) 6952 3 = true := by decide +kernel
private theorem rule6960 : allBlock (strideStep D) 6960 3 = true := by decide +kernel
private theorem fixed6960 : allBlock (verifyFixed D) 6960 3 = true := by decide +kernel
private theorem rule6968 : allBlock (strideStep D) 6968 3 = true := by decide +kernel
private theorem fixed6968 : allBlock (verifyFixed D) 6968 3 = true := by decide +kernel
private theorem rule6976 : allBlock (strideStep D) 6976 3 = true := by decide +kernel
private theorem fixed6976 : allBlock (verifyFixed D) 6976 3 = true := by decide +kernel
private theorem rule6984 : allBlock (strideStep D) 6984 3 = true := by decide +kernel
private theorem fixed6984 : allBlock (verifyFixed D) 6984 3 = true := by decide +kernel
private theorem rule6992 : allBlock (strideStep D) 6992 3 = true := by decide +kernel
private theorem fixed6992 : allBlock (verifyFixed D) 6992 3 = true := by decide +kernel
private theorem rule7000 : allBlock (strideStep D) 7000 3 = true := by decide +kernel
private theorem fixed7000 : allBlock (verifyFixed D) 7000 3 = true := by decide +kernel
private theorem rule7008 : allBlock (strideStep D) 7008 3 = true := by decide +kernel
private theorem fixed7008 : allBlock (verifyFixed D) 7008 3 = true := by decide +kernel
private theorem rule7016 : allBlock (strideStep D) 7016 3 = true := by decide +kernel
private theorem fixed7016 : allBlock (verifyFixed D) 7016 3 = true := by decide +kernel
private theorem rule7024 : allBlock (strideStep D) 7024 3 = true := by decide +kernel
private theorem fixed7024 : allBlock (verifyFixed D) 7024 3 = true := by decide +kernel
private theorem rule7032 : allBlock (strideStep D) 7032 3 = true := by decide +kernel
private theorem fixed7032 : allBlock (verifyFixed D) 7032 3 = true := by decide +kernel
private theorem rule7040 : allBlock (strideStep D) 7040 3 = true := by decide +kernel
private theorem fixed7040 : allBlock (verifyFixed D) 7040 3 = true := by decide +kernel
private theorem rule7048 : allBlock (strideStep D) 7048 2 = true := by decide +kernel
private theorem fixed7048 : allBlock (verifyFixed D) 7048 2 = true := by decide +kernel
theorem rules6656 : Band (strideStep D) 6656 7052 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_block rule6656) (band_merge (band_block rule6664) (band_block rule6672))) (band_merge (band_block rule6680) (band_merge (band_block rule6688) (band_block rule6696)))) (band_merge (band_merge (band_block rule6704) (band_merge (band_block rule6712) (band_block rule6720))) (band_merge (band_block rule6728) (band_merge (band_block rule6736) (band_block rule6744))))) (band_merge (band_merge (band_merge (band_block rule6752) (band_merge (band_block rule6760) (band_block rule6768))) (band_merge (band_block rule6776) (band_merge (band_block rule6784) (band_block rule6792)))) (band_merge (band_merge (band_block rule6800) (band_merge (band_block rule6808) (band_block rule6816))) (band_merge (band_merge (band_block rule6824) (band_block rule6832)) (band_merge (band_block rule6840) (band_block rule6848)))))) (band_merge (band_merge (band_merge (band_merge (band_block rule6856) (band_merge (band_block rule6864) (band_block rule6872))) (band_merge (band_block rule6880) (band_merge (band_block rule6888) (band_block rule6896)))) (band_merge (band_merge (band_block rule6904) (band_merge (band_block rule6912) (band_block rule6920))) (band_merge (band_block rule6928) (band_merge (band_block rule6936) (band_block rule6944))))) (band_merge (band_merge (band_merge (band_block rule6952) (band_merge (band_block rule6960) (band_block rule6968))) (band_merge (band_block rule6976) (band_merge (band_block rule6984) (band_block rule6992)))) (band_merge (band_merge (band_block rule7000) (band_merge (band_block rule7008) (band_block rule7016))) (band_merge (band_merge (band_block rule7024) (band_block rule7032)) (band_merge (band_block rule7040) (band_block rule7048)))))))
theorem fixeds6656 : Band (verifyFixed D) 6656 7052 := (band_merge (band_merge (band_merge (band_merge (band_merge (band_block fixed6656) (band_merge (band_block fixed6664) (band_block fixed6672))) (band_merge (band_block fixed6680) (band_merge (band_block fixed6688) (band_block fixed6696)))) (band_merge (band_merge (band_block fixed6704) (band_merge (band_block fixed6712) (band_block fixed6720))) (band_merge (band_block fixed6728) (band_merge (band_block fixed6736) (band_block fixed6744))))) (band_merge (band_merge (band_merge (band_block fixed6752) (band_merge (band_block fixed6760) (band_block fixed6768))) (band_merge (band_block fixed6776) (band_merge (band_block fixed6784) (band_block fixed6792)))) (band_merge (band_merge (band_block fixed6800) (band_merge (band_block fixed6808) (band_block fixed6816))) (band_merge (band_merge (band_block fixed6824) (band_block fixed6832)) (band_merge (band_block fixed6840) (band_block fixed6848)))))) (band_merge (band_merge (band_merge (band_merge (band_block fixed6856) (band_merge (band_block fixed6864) (band_block fixed6872))) (band_merge (band_block fixed6880) (band_merge (band_block fixed6888) (band_block fixed6896)))) (band_merge (band_merge (band_block fixed6904) (band_merge (band_block fixed6912) (band_block fixed6920))) (band_merge (band_block fixed6928) (band_merge (band_block fixed6936) (band_block fixed6944))))) (band_merge (band_merge (band_merge (band_block fixed6952) (band_merge (band_block fixed6960) (band_block fixed6968))) (band_merge (band_block fixed6976) (band_merge (band_block fixed6984) (band_block fixed6992)))) (band_merge (band_merge (band_block fixed7000) (band_merge (band_block fixed7008) (band_block fixed7016))) (band_merge (band_merge (band_block fixed7024) (band_block fixed7032)) (band_merge (band_block fixed7040) (band_block fixed7048)))))))
end CheckTable

namespace CheckTable
open CommaTable OMA.S_oeis_a369303
theorem allRules : Band (strideStep D) 0 7052 := (band_merge (band_merge (band_merge rules0 (band_merge rules512 rules1024)) (band_merge (band_merge rules1536 rules2048) (band_merge rules2560 rules3072))) (band_merge (band_merge rules3584 (band_merge rules4096 rules4608)) (band_merge (band_merge rules5120 rules5632) (band_merge rules6144 rules6656))))
theorem allFixed : Band (verifyFixed D) 0 7052 := (band_merge (band_merge (band_merge fixeds0 (band_merge fixeds512 fixeds1024)) (band_merge (band_merge fixeds1536 fixeds2048) (band_merge fixeds2560 fixeds3072))) (band_merge (band_merge fixeds3584 (band_merge fixeds4096 fixeds4608)) (band_merge (band_merge fixeds5120 fixeds5632) (band_merge fixeds6144 fixeds6656))))
theorem official_values {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ 7052) : a n = values (n-1) :=
  values_verified (fun i hi => strideStep_sound (allRules i (Nat.zero_le _) hi)) (by decide) hn hb

theorem official_fixed_points :
    {n : ℕ | 1 ≤ n ∧ n ≤ 7052 ∧ a n = n} =
      {1,2,10,11,2863,3164,3545,3947,6835,6947,7052} :=
  final_set allRules allFixed

end CheckTable


theorem OMA.solution : type_of% @OMA.S_oeis_a369303.main :=
  ⟨ShannonPermutation.bijOn, CheckTable.official_fixed_points⟩
