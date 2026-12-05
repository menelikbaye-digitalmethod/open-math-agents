import OMAStatements.S_oeis_a357993

/-!
# Positions of powers of two in A357961

For `e ≥ 5`, write `x = 2 ^ e`. A hole at time `n` is an unused positive integer at most
`x`. There are exactly `e` holes at time `x - e`. Above `x`, the entries in
the relevant window have the form `x + j` with `j ≤ 3 * e`. Their binary
weights are at most `b`, one plus the binary length of `3 * e`. As long as
there are more than `b` holes, every pair of selections fills at least one.
This gives the cutoff `c` in the two hypotheses.

If the weight requested at some position equals the number of holes while
`x` is still unused, the next entry is `x`. For the remaining case, H1 asks
for a weight of at most two. H2 asks for earlier weights low enough to fill
all but two holes before the last such weight. This leaves at most one hole
by the strict deadline. Strong induction on earlier powers shows that a
missing `x` cannot be that sole hole.

Credit @thehalvo
-/

namespace OMA.R_oeis_a357993_R1

open OMA.S_oeis_a357993

/-- If the power is still unused and no rank of at least three is matched,
two or more holes at the cutoff require a later selection whose predecessor
has at most two nonzero binary digits. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum) →
    ∀ e : ℕ, 5 ≤ e →
      let x := 2 ^ e
      let b := (Nat.digits 2 (3 * e)).length + 1
      let c := x - e + 2 * (e - b)
      Unused a c x →
      (∀ n, c ≤ n → n + 1 < x + 2 * e → 3 ≤ unusedBelow a n (x + 1) →
        (Nat.digits 2 (a n)).sum ≠ unusedBelow a n (x + 1)) →
      2 ≤ unusedBelow a c (x + 1) →
      ∃ t, c ≤ t ∧ t + 1 < x + 2 * e ∧ (Nat.digits 2 (a t)).sum ≤ 2

/-- Before the last such predecessor, the binary weights attain the successively
tighter rank bounds in time order, starting at m and ending at three. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum) →
    ∀ e : ℕ, 5 ≤ e →
      let x := 2 ^ e
      let b := (Nat.digits 2 (3 * e)).length + 1
      let c := x - e + 2 * (e - b)
      let m := unusedBelow a c (x + 1)
      Unused a c x →
      (∀ n, c ≤ n → n + 1 < x + 2 * e → 3 ≤ unusedBelow a n (x + 1) →
        (Nat.digits 2 (a n)).sum ≠ unusedBelow a n (x + 1)) →
      3 ≤ m → m ≤ b →
      ∀ t, c ≤ t → t + 1 < x + 2 * e → (Nat.digits 2 (a t)).sum ≤ 2 →
        (∀ s, t < s → s + 1 < x + 2 * e → 2 < (Nat.digits 2 (a s)).sum) →
        ∃ f : ℕ → ℕ,
          (∀ j, j + 2 < m → c ≤ f j ∧ f j < t ∧ (Nat.digits 2 (a (f j))).sum ≤ m - j) ∧
          (∀ j, j + 3 < m → f j < f (j + 1))

lemma unused_succ (a : ℕ → ℕ) (n m : ℕ) :
    Unused a (n + 1) m ↔ Unused a n m ∧ a (n + 1) ≠ m := by
  unfold Unused
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨h, ha⟩
    exact ⟨⟨h, fun i hi => ha i ⟨hi.1, by omega⟩⟩, ha _ ⟨by omega, le_rfl⟩⟩
  · rintro ⟨⟨h, ha⟩, hlast⟩
    refine ⟨h, fun i hi => ?_⟩
    rcases Nat.lt_or_ge n i with hni | hin
    · simpa [show i = n + 1 by omega] using hlast
    · exact ha i ⟨hi.1, hin⟩

lemma free_set (a : ℕ → ℕ) (n x : ℕ) :
    unusedBelow a n (x + 1) = ((Finset.Icc 1 x) \ ((Finset.Icc 1 n).image a)).card := by
  classical
  unfold unusedBelow
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Unused, Finset.mem_sdiff,
    Finset.mem_Icc, Finset.mem_image]
  aesop

lemma hole_lower (a : ℕ → ℕ) (n x : ℕ) : x ≤ unusedBelow a n (x + 1) + n := by
  classical
  rw [free_set]
  have h := Finset.le_card_sdiff ((Finset.Icc 1 n).image a) (Finset.Icc 1 x)
  have hc := Finset.card_image_le (s := Finset.Icc 1 n) (f := a)
  simp at h hc
  omega

lemma holes_mono_value (a : ℕ → ℕ) (n : ℕ) : Monotone (unusedBelow a n) := by
  classical
  intro i j hij
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono hij)

lemma holes_mono_time (a : ℕ → ℕ) (x : ℕ) : Antitone (fun n => unusedBelow a n x) := by
  classical
  intro j k hjk
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hx, hp, hu⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hx, hp, fun i hi => hu i (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hjk⟩)⟩

lemma hole_step (a : ℕ → ℕ) (n x : ℕ) (hu : Unused a n (a (n + 1))) :
    unusedBelow a n (x + 1) = unusedBelow a (n + 1) (x + 1) + if a (n + 1) ≤ x then 1 else 0 := by
  classical
  unfold unusedBelow
  have he : (Finset.range (x + 1)).filter (Unused a (n + 1)) =
      ((Finset.range (x + 1)).filter (Unused a n)).erase (a (n + 1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, unused_succ, Finset.mem_erase]
    tauto
  rw [he]
  split_ifs with hx
  · have hm := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx), hu⟩
    exact (Finset.card_erase_add_one hm).symm
  · have hm : a (n + 1) ∉ (Finset.range (x + 1)).filter (Unused a n) := by
      simp [hu, hx]
    simp [Finset.erase_eq_of_notMem hm]

lemma binary_weight_bound (m k : ℕ) (hm : m < 2 ^ k) : (Nat.digits 2 m).sum ≤ k := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, d < 2) : l.sum ≤ l.length := by
    induction l with
    | nil => simp
    | cons h t ih =>
      have hh := hl h (by simp)
      have ht := ih (fun i hi => hl i (by simp [hi]))
      simp only [List.sum_cons, List.length_cons]
      omega
  exact (aux _ (fun _ hi => Nat.digits_lt_base (by decide) hi)).trans
    ((Nat.digits_length_le_iff (by decide) _).2 hm)

lemma positive_weight {x : ℕ} (hx : 0 < x) : 0 < (Nat.digits 2 x).sum := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [Nat.digits_eq_cons_digits_div (by decide) hx.ne', List.sum_cons]
    by_cases h : x / 2 = 0
    · have : x = 1 := by omega
      subst x; decide
    · have hlt : x / 2 < x := Nat.div_lt_self hx (by decide)
      have hi := ih _ hlt (by omega)
      change 0 < x % 2 + (Nat.digits 2 (x / 2)).sum
      omega

lemma one_bit {m : ℕ} (hm : (Nat.digits 2 m).sum = 1) : ∃ t : ℕ, m = 2 ^ t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hm
    rw [Nat.digits_eq_cons_digits_div (by decide) hp.ne', List.sum_cons] at hm
    by_cases h : m / 2 = 0
    · exact ⟨0, by simp; omega⟩
    · have hd : 0 < (Nat.digits 2 (m/2)).sum := by
        exact positive_weight (Nat.pos_of_ne_zero h)
      obtain ⟨t, ht⟩ := ih (m/2) (Nat.div_lt_self hp (by decide)) (by omega)
      exact ⟨t + 1, by rw [pow_succ, ← ht]; omega⟩

section

variable {a : ℕ → ℕ}
lemma entry_pos (first : a 1 = 1) (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    {n : ℕ} (hn : 0 < n) : 0 < a n := by
  rcases n with _ | n
  · omega
  cases n with
  | zero => simp [first]
  | succ n => exact (rule (n + 1) (by omega)).1.1

lemma distinct_entries (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    {i j : ℕ} (hi : 0 < i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact (rule k (by omega)).1.2 i (Finset.mem_Icc.mpr ⟨hi, by omega⟩)

lemma index_bound (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    {n : ℕ} (hn : 0 < n) : a (n + 1) ≤ n + (Nat.digits 2 (a n)).sum := by
  obtain ⟨hu, hw⟩ := rule n hn
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hu.1.ne'
  have hl := hole_lower a n v
  rw [← hw, hv]
  change v + 1 ≤ n + (unusedBelow a n (v + 1) + 1)
  omega

lemma prefix_bound (first : a 1 = 1) (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    (k n : ℕ) (hn : 0 < n) (hi : n + k ≤ 2 ^ k) (hk : 0 < k) :
    a n < 2 ^ k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · rw [show (0:ℕ) + 1 = 1 by rfl, first]
      exact one_lt_pow₀ (by decide) hk.ne'
    · have hb := binary_weight_bound _ k (ih hp (by omega))
      have hv := index_bound rule hp
      omega

lemma confined_count (first : a 1 = 1) (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    (n x : ℕ) (ha : ∀ i, 0 < i → i ≤ n → a i ≤ x) :
    unusedBelow a n (x + 1) + n = x := by
  classical
  have hs : (Finset.Icc 1 n).image a ⊆ Finset.Icc 1 x := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hp, hi⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨entry_pos first rule hp, ha i hp hi⟩
  have hinj : Set.InjOn a (Finset.Icc 1 n) := by
    intro i hi j hj he
    obtain ⟨hi, _⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj, _⟩ := Finset.mem_Icc.mp hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (distinct_entries rule hi hij he).elim
    · exact hij
    · exact (distinct_entries rule hj hij he.symm).elim
  rw [free_set, Finset.card_sdiff_of_subset hs, Finset.card_image_of_injOn hinj]
  simpa using (Nat.sub_add_cancel (by simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_card hs : n ≤ x))

lemma pick_low (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    {n x : ℕ} (hn : 0 < n) (hw : (Nat.digits 2 (a n)).sum ≤ unusedBelow a n (x + 1)) :
    a (n + 1) ≤ x := by
  by_contra! hh
  have h := holes_mono_value a n (show x + 1 ≤ a (n + 1) by omega)
  have hs := (rule n hn).2
  omega

end

/-- Keep the previous entry and an increasing enumeration of the unused values.
Each step deletes one rank from that enumeration. -/
lemma construct_sequence : ∃ a : ℕ → ℕ, a 1 = 1 ∧
    (∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
       unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum) ∧
    a 2 = 2 ∧ a 9 = 4 ∧ a 8 = 8 ∧ a 17 = 16 := by
  let weight (x : ℕ) := (Nat.digits 2 x).sum
  let skip (r j : ℕ) := if j < r then j else j + 1
  let state : ℕ → ℕ × (ℕ → ℕ) := Nat.rec (1, fun j => j + 2) (fun _ s =>
    let r := weight s.1 - 1
    (s.2 r, fun j => s.2 (skip r j)))
  let value (n : ℕ) := (state (n - 1)).1
  have first : value 1 = 1 := rfl

  have step_value (n : ℕ) :
      value (n + 2) = (state n).2 (weight (value (n + 1)) - 1) := rfl

  have skip_strict (r : ℕ) : StrictMono (skip r) := by
    intro i j hij
    simp only [skip]
    split_ifs <;> omega

  have skip_range (r i : ℕ) : (∃ j, skip r j = i) ↔ i ≠ r := by
    constructor
    · rintro ⟨j, rfl⟩
      dsimp only [skip]
      split <;> omega
    · intro h
      by_cases hi : i < r
      · exact ⟨i, if_pos hi⟩
      · refine ⟨i - 1, ?_⟩
        simp only [skip]
        split <;> omega

  have ordered (n : ℕ) : StrictMono (state n).2 := by
    induction n with
    | zero => exact fun _ _ h => Nat.add_lt_add_right h 2
    | succ n ih => exact ih.comp (skip_strict _)

  have remaining (n m : ℕ) : Unused value (n + 1) m ↔ ∃ j, (state n).2 j = m := by
    induction n generalizing m with
    | zero =>
      simp only [Unused, Finset.Icc_self, Finset.mem_singleton, forall_eq, first]
      change (0 < m ∧ 1 ≠ m) ↔ ∃ j, j + 2 = m
      constructor
      · intro h; exact ⟨m - 2, by omega⟩
      · rintro ⟨j, rfl⟩; omega
    | succ n ih =>
      rw [unused_succ, ih, step_value]
      let r := weight (value (n + 1)) - 1
      change ((∃ i, (state n).2 i = m) ∧ (state n).2 r ≠ m) ↔
        ∃ j, (state n).2 (skip r j) = m
      constructor
      · rintro ⟨⟨i, rfl⟩, hne⟩
        obtain ⟨j, hj⟩ := (skip_range r i).2 (by rintro rfl; exact hne rfl)
        exact ⟨j, congrArg _ hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨⟨_, rfl⟩, fun he => (skip_range r _).1 ⟨j, rfl⟩ ((ordered n).injective he).symm⟩

  have value_pos (n : ℕ) : 0 < value (n + 1) := by
    cases n with
    | zero => decide
    | succ n =>
      have hm := (remaining n _).2 ⟨weight (value (n + 1)) - 1, (step_value n).symm⟩
      exact hm.1

  have rank (n j : ℕ) : unusedBelow value (n + 1) ((state n).2 j) = j := by
    classical
    unfold unusedBelow
    have eq : (Finset.range ((state n).2 j)).filter (Unused value (n + 1)) =
        (Finset.range j).image (state n).2 := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, remaining, Finset.mem_image]
      constructor
      · rintro ⟨hlt, i, rfl⟩
        exact ⟨i, (ordered n).lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨ordered n hi, i, rfl⟩
    rw [eq, Finset.card_image_of_injective _ (ordered n).injective, Finset.card_range]

  have follows_rule (n : ℕ) (hn : 0 < n) :
      Unused value n (value (n + 1)) ∧
        unusedBelow value n (value (n + 1)) + 1 = (Nat.digits 2 (value n)).sum := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [step_value]
    refine ⟨(remaining k _).2 ⟨_, rfl⟩, ?_⟩
    rw [rank]
    change weight (value (k + 1)) - 1 + 1 = weight (value (k + 1))
    exact Nat.sub_add_cancel (positive_weight (value_pos k))
  exact ⟨value, first, follows_rule, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

lemma exponent_room {e : ℕ} (he : 4 ≤ e) : 3 * e + 1 ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e he ih => rw [pow_succ]; omega

lemma separate_powers {e : ℕ} (he : 3 ≤ e) : 2 * e + 2 ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e he ih => rw [pow_succ]; omega

lemma weight_offset {e j : ℕ} (hj : j < 2 ^ e) :
    (Nat.digits 2 (2 ^ e + j)).sum = (Nat.digits 2 j).sum + 1 := by
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) j).2 hj
  have hd := Nat.digits_append_zeroes_append_digits (b := 2) (n := j) (m := 1)
    (k := e - (Nat.digits 2 j).length) (by decide) (by decide)
  rw [Nat.add_sub_of_le hlen, Nat.mul_one, Nat.add_comm j] at hd
  rw [← hd]
  simp

lemma in_window {a : ℕ → ℕ} (first : a 1 = 1)
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    {e n : ℕ} (he : 5 ≤ e) (hn : 0 < n) (hu : n ≤ 2 ^ e + 2 * e) :
    a n < 2 ^ (e + 1) ∧ a n ≤ 2 ^ e + 3 * e := by
  have hx := exponent_room (by omega : 4 ≤ e)
  have bound (i : ℕ) (hip : 0 < i) (hil : i ≤ n) : a i < 2 ^ (e + 1) := by
    apply prefix_bound first rule _ _ hip _ (by omega)
    rw [pow_succ]
    omega
  refine ⟨bound n hn le_rfl, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rcases Nat.eq_zero_or_pos k with rfl | hkp
  · simp [first]; omega
  · change a (k + 1) ≤ 2 ^ e + 3 * e
    have hs := index_bound rule hkp
    have hw := binary_weight_bound _ (e + 1) (bound k hkp (by omega))
    omega

/-- An upper entry has a short offset above the power of two. While more holes are
left than its binary weight, the next entry must fill a hole. Pairing successive
positions gives an explicit index by which the logarithmic bound holds. -/
theorem window_bound :
  ∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum) →
    ∀ e : ℕ, 5 ≤ e →
      let b := (Nat.digits 2 (3 * e)).length + 1
      unusedBelow a (2 ^ e - e + 2 * (e - b)) (2 ^ e + 1) ≤ b := by
  intro a first rule e he
  let x := 2 ^ e
  let b := (Nat.digits 2 (3 * e)).length + 1
  let start := x - e
  let holes (n : ℕ) := unusedBelow a n (x + 1)
  have room : 3 * e + 1 ≤ x := exponent_room (by omega)
  have start_pos : 0 < start := by dsimp [start]; omega
  have initial : holes start = e := by
    have h := confined_count first rule start x (fun i hi hit =>
      (prefix_bound first rule e i hi (by dsimp [start, x] at *; omega) (by omega)).le)
    change holes start + start = x at h
    dsimp [start] at h ⊢
    omega
  have mono : Antitone holes := holes_mono_time a (x + 1)
  have upper_weight (n : ℕ) (hn : 0 < n) (hlim : n ≤ x + 2 * e) (hx : x < a n) :
      (Nat.digits 2 (a n)).sum ≤ b := by
    have hu := (in_window first rule he hn hlim).2
    change a n ≤ x + 3 * e at hu
    let j := a n - x
    have hj : j ≤ 3 * e := by dsimp [j]; omega
    have hje : j < x := by omega
    have hjlen := Nat.le_length_digits_le 2 j (3 * e) hj
    have hweight := binary_weight_bound j _ ((Nat.digits_length_le_iff (by decide) j).1 hjlen)
    have hsum := weight_offset (e := e) (j := j) hje
    have heq : x + j = a n := by dsimp [j]; omega
    change (Nat.digits 2 (x + j)).sum = _ at hsum
    rw [heq] at hsum
    dsimp [b]; omega
  have pair (n : ℕ) (hn : 0 < n) (hlim : n + 2 ≤ x + e) (hbig : b < holes (n + 2)) :
      holes (n + 2) + 1 ≤ holes n := by
    have h0 := hole_step a n x (rule n hn).1
    have h1 := hole_step a (n + 1) x (rule (n + 1) (by omega)).1
    change holes n = holes (n + 1) + _ at h0
    change holes (n + 1) = holes (n + 2) + _ at h1
    by_cases hlow : a (n + 1) ≤ x
    · rw [if_pos hlow] at h0
      have hm := mono (show n + 1 ≤ n + 2 by omega)
      omega
    · have hw := upper_weight (n + 1) (by omega) (by omega) (by omega)
      have hm := mono (show n + 1 ≤ n + 2 by omega)
      have hlow' := pick_low rule (n := n + 1) (x := x) (by omega) (hw.trans (by
        change b ≤ holes (n + 1); omega))
      rw [if_pos hlow'] at h1
      have hm' := mono (show n ≤ n + 1 by omega)
      omega
  have descend : ∀ k : ℕ, k ≤ e → b < holes (start + 2 * k) → holes (start + 2 * k) + k ≤ e := by
    intro k
    induction k with
    | zero => simp [initial]
    | succ k ih =>
      intro hke hh
      have heq : start + 2 * (k + 1) = (start + 2 * k) + 2 := by omega
      rw [heq] at hh ⊢
      have hlim : start + 2 * k + 2 ≤ x + e := by dsimp [start]; omega
      have hd := pair (start + 2 * k) (by omega) hlim hh
      have hi := ih (by omega) (by omega)
      omega
  change holes (start + 2 * (e - b)) ≤ b
  by_cases small : e ≤ b
  · simpa [Nat.sub_eq_zero_of_le small, initial] using small
  · by_contra! hf
    have hh := descend (e - b) (by omega) hf
    omega

lemma lower_rank {a : ℕ → ℕ}
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    {n x s : ℕ} (hn : 0 < n) (hc : unusedBelow a n (x + 1) ≤ s)
    (hw : (Nat.digits 2 (a n)).sum ≤ s) : unusedBelow a (n + 1) (x + 1) < s := by
  by_cases he : unusedBelow a n (x + 1) = s
  · have hl := pick_low rule hn (he.symm ▸ hw : (Nat.digits 2 (a n)).sum ≤ unusedBelow a n (x + 1))
    have ht := hole_step a n x (rule n hn).1
    rw [if_pos hl] at ht
    omega
  · have hm := holes_mono_time a (x + 1) (show n ≤ n + 1 by omega)
    change unusedBelow a (n + 1) (x + 1) ≤ unusedBelow a n (x + 1) at hm
    omega

lemma final_count (h₁ : H1) (h₂ : H2) {a : ℕ → ℕ} (first : a 1 = 1)
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    {e : ℕ} (he : 5 ≤ e) :
    let x := 2 ^ e
    let b := (Nat.digits 2 (3 * e)).length + 1
    let c := x - e + 2 * (e - b)
    Unused a c x →
    (∀ n, c ≤ n → n + 1 < x + 2 * e → 3 ≤ unusedBelow a n (x + 1) →
      (Nat.digits 2 (a n)).sum ≠ unusedBelow a n (x + 1)) →
    unusedBelow a (x + 2 * e - 1) (x + 1) ≤ 1 := by
  classical
  intro x b c available unmatched
  let holes (i : ℕ) := unusedBelow a i (x + 1)
  let m := holes c
  have mono : Antitone holes := holes_mono_time a (x + 1)
  have room : 3 * e + 1 ≤ x := exponent_room (by omega)
  have pos_cut : 0 < c := by dsimp [c]; omega
  change holes (x + 2 * e - 1) ≤ 1
  by_cases few : m ≤ 1
  · exact (mono (by dsimp [c]; omega : c ≤ x + 2 * e - 1)).trans few
  obtain ⟨u, uhl, uhh, uw⟩ := h₁ a first rule e he available unmatched (by change 2 ≤ m; omega)
  let candidates := (Finset.Ico c (x + 2 * e - 1)).filter (fun s => (Nat.digits 2 (a s)).sum ≤ 2)
  have membership (s : ℕ) : s ∈ candidates ↔
      c ≤ s ∧ s + 1 < x + 2 * e ∧ (Nat.digits 2 (a s)).sum ≤ 2 := by
    simp only [candidates, Finset.mem_filter, Finset.mem_Ico]
    omega
  have nonempty : candidates.Nonempty := ⟨u, (membership u).2 ⟨uhl, uhh, uw⟩⟩
  let t := candidates.max' nonempty
  obtain ⟨tl, th, tw⟩ := (membership t).1 (candidates.max'_mem nonempty)
  have last (s : ℕ) (h₁ : t < s) (h₂ : s + 1 < x + 2 * e) : 2 < (Nat.digits 2 (a s)).sum := by
    by_contra! small
    have mem := (membership s).2 ⟨by omega, h₂, small⟩
    exact h₁.not_ge (candidates.le_max' _ mem)
  have at_last : holes t ≤ 2 := by
    by_cases small : m ≤ 2
    · exact (mono tl).trans small
    have hm : 3 ≤ m := by omega
    obtain ⟨f, hf, ho⟩ := h₂ a first rule e he available unmatched hm (window_bound a first rule e he) t tl th tw last
    change (∀ j, j + 2 < m → c ≤ f j ∧ f j < t ∧ (Nat.digits 2 (a (f j))).sum ≤ m - j) at hf
    change (∀ j, j + 3 < m → f j < f (j + 1)) at ho
    have bound (j : ℕ) (hj : j + 2 < m) : holes (f j + 1) + j + 1 ≤ m := by
      induction j with
      | zero =>
        obtain ⟨hl, _, hw⟩ := hf 0 hj
        have hstart : holes (f 0) ≤ m := mono hl
        have hd := lower_rank rule (x := x) (pos_cut.trans_le hl) hstart (by simpa using hw)
        change holes (f 0 + 1) < m at hd
        omega
      | succ j ih =>
        obtain ⟨hl, _, hw⟩ := hf (j + 1) hj
        have hh := ih (by omega)
        have htime := mono (show f j + 1 ≤ f (j + 1) from ho j (by omega))
        have hd := lower_rank rule (x := x) (pos_cut.trans_le hl)
          (by change holes (f (j + 1)) ≤ m - (j + 1); omega) hw
        change holes (f (j + 1) + 1) < m - (j + 1) at hd
        omega
    have hj : (m - 3) + 2 < m := by omega
    have hh := bound (m - 3) hj
    have ht := mono (show f (m - 3) + 1 ≤ t from (hf (m - 3) hj).2.1)
    omega
  have hd := lower_rank rule (x := x) (pos_cut.trans_le tl) at_last tw
  change holes (t + 1) < 2 at hd
  exact (mono (show t + 1 ≤ x + 2 * e - 1 by omega)).trans (by omega)

lemma rank_gap {a : ℕ → ℕ} {n y x : ℕ} (hy : Unused a n y) (hx : Unused a n x) (hlt : y < x) :
    unusedBelow a n y + 2 ≤ unusedBelow a n (x + 1) := by
  classical
  have bump (v : ℕ) (hv : Unused a n v) : unusedBelow a n (v + 1) = unusedBelow a n v + 1 := by
    unfold unusedBelow
    rw [Finset.range_add_one, Finset.filter_insert]
    simp [hv]
  have hm := holes_mono_value a n (show y + 1 ≤ x by omega)
  rw [bump y hy] at hm
  rw [bump x hx]
  omega

/-- The power itself is the last unused positive integer at most x. Equality
between its rank and the requested weight therefore selects it. -/
lemma matched_rank {a : ℕ → ℕ}
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    {n x : ℕ} (hn : 0 < n) (hx : Unused a n x)
    (hm : (Nat.digits 2 (a n)).sum = unusedBelow a n (x + 1)) : a (n + 1) = x := by
  have hl := pick_low rule hn hm.le
  by_contra hne
  obtain ⟨hu, hw⟩ := rule n hn
  have hgap := rank_gap hu hx (by omega)
  omega

/-- To leave only the largest of two holes, the rule must select the smaller one
at rank one. Excluding weight one prevents this transition. -/
lemma two_holes_persist {a : ℕ → ℕ}
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    {x start finish : ℕ} (hs : 0 < start) (ht : start ≤ finish)
    (hi : 2 ≤ unusedBelow a start (x + 1)) (hu : Unused a finish x)
    (hn : ∀ n, start ≤ n → n < finish → (Nat.digits 2 (a n)).sum ≠ 1) :
    2 ≤ unusedBelow a finish (x + 1) := by
  have present (n : ℕ) (h : n ≤ finish) : Unused a n x :=
    ⟨hu.1, fun i hmem => hu.2 i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hmem).1, (Finset.mem_Icc.mp hmem).2.trans h⟩)⟩
  have induction_step (n : ℕ) (hn₀ : start ≤ n) (hn₁ : n < finish)
      (hprev : 2 ≤ unusedBelow a n (x + 1)) : 2 ≤ unusedBelow a (n + 1) (x + 1) := by
    obtain ⟨hz, hrank⟩ := rule n (by omega)
    have h := hole_step a n x hz
    by_cases hlow : a (n + 1) ≤ x
    · rw [if_pos hlow] at h
      have hne := hu.2 (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hg := rank_gap hz (present n (by omega)) (by omega)
      have hw := hn n hn₀ hn₁
      omega
    · rw [if_neg hlow] at h
      omega
  have all_steps : ∀ n, start ≤ n → n ≤ finish → 2 ≤ unusedBelow a n (x + 1) := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => exact fun _ => hi
    | succ n h ih => exact fun hn' => induction_step n h (by omega) (ih (by omega))
  exact all_steps finish ht le_rfl

lemma earlier_power {e d : ℕ} (hd : 3 ≤ d) (hde : d < e) :
    2 ^ d + 2 * d + 2 ≤ 2 ^ e := by
  have a := separate_powers hd
  have b : (2 : ℕ) ^ (d + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hde
  rw [pow_succ] at b
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357993.main := by
  intro h₁ h₂
  obtain ⟨a, first, rule, at_two, at_four, at_eight, at_sixteen⟩ := construct_sequence
  refine ⟨a, first, rule, ?_⟩
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro he
    by_cases large : 5 ≤ e
    · let x := 2 ^ e
      let finish := x + 2 * e - 1
      have room : 3 * e + 1 ≤ x := exponent_room (by omega)
      have hx : 32 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) large
      by_contra absent
      have hu : Unused a finish x := by
        refine ⟨by omega, fun i hi hai => absent ⟨i, (Finset.mem_Icc.mp hi).1, hai, ?_⟩⟩
        have hi' := (Finset.mem_Icc.mp hi).2
        change i < x + 2 * e
        dsimp [finish] at hi'
        omega
      have sparse (n : ℕ) (hl : x - 2 ≤ n) (hh : n < finish) :
          (Nat.digits 2 (a n)).sum ≠ 1 := by
        intro hone
        obtain ⟨d, hd⟩ := one_bit hone
        have hn : 0 < n := by omega
        have ha := (in_window first rule large hn (by change n ≤ x + 2 * e; dsimp [finish] at hh; omega)).1
        have hde : d < e := by
          by_contra! h
          rcases eq_or_lt_of_le h with rfl | hd'
          · exact hu.2 n (Finset.mem_Icc.mpr ⟨hn, hh.le⟩) hd
          · have hpow : (2 : ℕ) ^ (e + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd'
            omega
        have found : ∃ i : ℕ, 0 < i ∧ i < n ∧ a i = 2 ^ d := by
          by_cases hsmall : 3 ≤ d
          · obtain ⟨i, hip, hieq, hil⟩ := ih d hde (by omega)
            have hg := earlier_power hsmall hde
            change 2 ^ d + 2 * d + 2 ≤ x at hg
            exact ⟨i, hip, by omega, hieq⟩
          · interval_cases d
            · exact ⟨1, by decide, by omega, by simpa using first⟩
            · exact ⟨2, by decide, by omega, by simpa using at_two⟩
            · exact ⟨9, by decide, by omega, at_four⟩
        obtain ⟨i, hip, hin, hi⟩ := found
        exact distinct_entries rule hip hin (hi.trans hd.symm)
      have hi := hole_lower a (x - 2) x
      have hl := two_holes_persist rule (x := x) (start := x - 2) (finish := finish)
        (by omega) (by dsimp [finish]; omega) (by omega) hu sparse
      let b := (Nat.digits 2 (3 * e)).length + 1
      let c := x - e + 2 * (e - b)
      have cut_positive : 0 < c := by dsimp [c]; omega
      have cut_before : c ≤ finish := by dsimp [c, finish]; omega
      have unused_earlier (n : ℕ) (hn : n ≤ finish) : Unused a n x :=
        ⟨hu.1, fun i hi => hu.2 i (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hn⟩)⟩
      have unmatched (n : ℕ) (hc : c ≤ n) (ht : n + 1 < x + 2 * e) :
          (Nat.digits 2 (a n)).sum ≠ unusedBelow a n (x + 1) := by
        intro match_found
        have htime : n + 1 ≤ finish := by dsimp [finish]; omega
        have hit := matched_rank rule (cut_positive.trans_le hc) (unused_earlier n (by omega)) match_found
        exact hu.2 (n + 1) (Finset.mem_Icc.mpr ⟨by omega, htime⟩) hit
      have hf := final_count h₁ h₂ first rule large (unused_earlier c cut_before)
        (fun n hc ht _ => unmatched n hc ht)
      change unusedBelow a finish (x + 1) ≤ 1 at hf
      omega
    · interval_cases e
      · exact ⟨8, by decide, at_eight, by decide⟩
      · exact ⟨17, by decide, at_sixteen, by decide⟩

end OMA.R_oeis_a357993_R1
