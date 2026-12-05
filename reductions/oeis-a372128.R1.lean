import OMAStatements.S_oeis_a372128

/-!
Rémy Sigrist's permutation conjecture for OEIS A372128 reduces to finding a fresh OR
partner for the least unused positive integer. Powers of two occur unconditionally.
-/

namespace OMA.R_oeis_a372128_R1

open OMA.S_oeis_a372128

theorem history_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih, Nat.mul_succ, Nat.add_assoc]

theorem parent_mem (k : ℕ) : (terms k).reverse.getD k 0 ∈ terms k := by
  have h : k < (terms k).reverse.length := by simp [history_length]; omega
  rw [List.getD_eq_getElem _ _ h, ← List.mem_reverse]
  exact List.getElem_mem _

theorem dyadic_candidate {l : List ℕ} {x r : ℕ} (hx : x ∈ l) (hp : 0 < x)
    (hl : ∀ y ∈ l, y < 2 ^ r) :
    0 < 2 ^ r ∧ 2 ^ r ∉ l ∧ (2 ^ r ||| x) ∉ l ∧ (2 ^ r ||| x) ≠ 2 ^ r := by
  have hor : 2 ^ r ||| x = x + 2 ^ r := by
    rw [Nat.or_comm, Nat.or_two_pow_eq_add_of_lt (hl x hx)]
  rw [hor]
  exact ⟨by positivity, fun h => (Nat.lt_irrefl _) (hl _ h),
    fun h => by have := hl _ h; omega, by omega⟩

theorem pick_least {l : List ℕ} {x : ℕ} (hx : x ∈ l) (hp : 0 < x) :
    IsLeast {v : ℕ | 0 < v ∧ v ∉ l ∧ (v ||| x) ∉ l ∧ (v ||| x) ≠ v} (pick l x) := by
  apply isLeast_csInf
  refine ⟨_, dyadic_candidate (r := (l.max?.getD 0) + 1) hx hp ?_⟩
  intro y hy
  have h : y ≤ l.max?.getD 0 := List.le_max?_getD_of_mem hy
  have hpow : l.max?.getD 0 + 1 < 2 ^ (l.max?.getD 0 + 1) := Nat.lt_two_pow_self
  omega

theorem history_valid (k : ℕ) :
    (terms k).Nodup ∧ ∀ y ∈ terms k, 0 < y := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    let l := terms k
    let x := l.reverse.getD k 0
    let v := pick l x
    have hx : x ∈ l := parent_mem k
    have h := (pick_least hx (ih.2 x hx)).1
    change 0 < v ∧ v ∉ l ∧ (v ||| x) ∉ l ∧ (v ||| x) ≠ v at h
    change ((v ||| x) :: v :: l).Nodup ∧ _
    constructor
    · simpa only [List.nodup_cons, List.mem_cons, not_or] using
        And.intro (And.intro h.2.2.2 h.2.2.1) (And.intro h.2.1 ih.1)
    · intro y hy
      change y ∈ (v ||| x) :: v :: l at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact lt_of_lt_of_le h.1 Nat.left_le_or
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact ih.2 y hy

theorem history_stable {k s i : ℕ} (hks : k ≤ s) (hi : i < 2 * k + 1) :
    (terms s).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction s, hks using Nat.le_induction with
  | base => rfl
  | succ s hks ih =>
    simp only [terms, List.reverse_cons, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by simp [history_length]; omega)]
    exact ih

theorem value_at {i k : ℕ} (hi : i < 2 * k + 1) :
    a (i + 1) = (terms k).reverse.getD i 0 := by
  unfold a
  rw [Nat.add_sub_cancel]
  exact (history_stable (s := k + (i + 1)) (k := i + 1) (by omega) (by omega)).symm.trans
    (history_stable (by omega) hi)

theorem history_mem {m k : ℕ} :
    m ∈ terms k ↔ ∃ i < 2 * k + 1, a (i + 1) = m := by
  rw [← List.mem_reverse]
  constructor
  · intro h
    obtain ⟨i, hi, hm⟩ := List.mem_iff_getElem.mp h
    have hi' : i < 2 * k + 1 := by simpa [history_length] using hi
    exact ⟨i, hi', (value_at hi').trans ((List.getD_eq_getElem _ _ hi).trans hm)⟩
  · rintro ⟨i, hi, rfl⟩
    rw [value_at hi, List.getD_eq_getElem _ _ (by simpa [history_length] using hi)]
    exact List.getElem_mem _

theorem seq_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (history_valid (i + 1)).2 _ (history_mem.mpr ⟨i, by omega, rfl⟩)

theorem seq_injective : Set.InjOn a {n | 1 ≤ n} := by
  intro n hn m hm h
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let k := i + j
  have hi : i < (terms k).reverse.length := by simp [history_length, k]; omega
  have hj : j < (terms k).reverse.length := by simp [history_length, k]; omega
  rw [value_at (k := k) (i := i) (by dsimp [k]; omega),
      value_at (k := k) (i := j) (by dsimp [k]; omega),
      List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  have h' := ((List.nodup_reverse.mpr (history_valid k).1).getElem_inj_iff).mp h
  omega

/-- Crossing a power of two for the first time inserts that very power as the left child. -/
theorem first_crossing {k r : ℕ} (hl : ∀ y ∈ terms k, y < 2 ^ r)
    (cross : ∃ y ∈ terms (k + 1), 2 ^ r ≤ y) :
    pick (terms k) ((terms k).reverse.getD k 0) = 2 ^ r := by
  let x := (terms k).reverse.getD k 0
  let v := pick (terms k) x
  have hx : x ∈ terms k := parent_mem k
  have hp := (history_valid k).2 _ hx
  have hv : v ≤ 2 ^ r := (pick_least hx hp).2 (dyadic_candidate hx hp hl)
  apply Nat.le_antisymm hv
  by_contra! h
  obtain ⟨y, hy, hbig⟩ := cross
  change y ∈ (v ||| x) :: v :: terms k at hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact (Nat.not_lt_of_ge hbig) (Nat.or_lt_two_pow h (hl _ hx))
  rcases List.mem_cons.mp hy with rfl | hy
  · omega
  · exact (Nat.not_lt_of_ge hbig) (hl _ hy)

theorem power_mem_of_large {k r : ℕ} (h : ∃ y ∈ terms k, 2 ^ r ≤ y) :
    2 ^ r ∈ terms k := by
  induction k with
  | zero =>
    have hle : 2 ^ r ≤ 1 := by simpa [terms] using h
    have hp : 0 < 2 ^ r := pow_pos (by decide) _
    have heq : 2 ^ r = 1 := by omega
    simp [terms, heq]
  | succ k ih =>
    by_cases past : ∃ y ∈ terms k, 2 ^ r ≤ y
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih past))
    · have small : ∀ y ∈ terms k, y < 2 ^ r := by
        intro y hy
        by_contra! hge
        exact past ⟨y, hy, hge⟩
      have hleft := first_crossing small h
      exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl hleft.symm))

theorem left_value (k : ℕ) :
    a (2 * k + 2) = pick (terms k) ((terms k).reverse.getD k 0) := by
  have h := value_at (i := 2 * k + 1) (k := k + 1) (by omega)
  rw [h]
  simp only [terms, List.reverse_cons, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp [history_length])]
  simp [history_length]

/-- The power with exponent r+1 first appears at a positive even index at most 2^(r+1). -/
theorem dyadic_index_bound (r : ℕ) :
    ∃ n, 0 < n ∧ n ≤ 2 ^ (r + 1) ∧ Even n ∧ a n = 2 ^ (r + 1) := by
  classical
  let p := 2 ^ (r + 1)
  let L := 2 ^ r
  have hpow : p = 2 * L := by simp [p, L, pow_succ, Nat.mul_comm]
  have hL : 0 < L := pow_pos (by decide) _
  have large : ∃ y ∈ terms L, p ≤ y := by
    by_contra! small
    have sub : terms L ⊆ List.range p := fun y hy => List.mem_range.mpr (small y hy)
    have hlen := (history_valid L).1.length_le_of_subset sub
    rw [history_length, List.length_range] at hlen
    omega
  have exists_stage : ∃ j, ∃ y ∈ terms j, p ≤ y := ⟨L, large⟩
  let t := Nat.find exists_stage
  have ht := Nat.find_spec exists_stage
  have htL : t ≤ L := Nat.find_min' exists_stage large
  have ht0 : t ≠ 0 := by
    intro h
    change ∃ y ∈ terms t, p ≤ y at ht
    rw [h] at ht
    have : p ≤ 1 := by simpa [terms] using ht
    omega
  obtain ⟨k, heq⟩ := Nat.exists_eq_succ_of_ne_zero ht0
  have no_old := Nat.find_min exists_stage (show k < t by omega)
  have small : ∀ y ∈ terms k, y < p := by
    intro y hy
    by_contra! hy'
    exact no_old ⟨y, hy, hy'⟩
  change ∃ y ∈ terms t, p ≤ y at ht
  rw [heq] at ht
  exact ⟨2 * k + 2, by omega, by omega, ⟨k + 1, by omega⟩,
    (left_value k).trans (first_crossing small ht)⟩

theorem dyadic_coverage (r : ℕ) : ∃ n, 1 ≤ n ∧ n ≤ 2 ^ r ∧ a n = 2 ^ r := by
  cases r with
  | zero =>
    refine ⟨1, by decide, by decide, ?_⟩
    exact value_at (k := 0) (i := 0) (by decide)
  | succ r =>
    obtain ⟨n, hn, bound, _, h⟩ := dyadic_index_bound r
    exact ⟨n, hn, bound, h⟩

theorem history_mono {k j : ℕ} (h : k ≤ j) : terms k ⊆ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ hm => hm
  | succ j _ ih => exact fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hm))

theorem parent_eq_value (k : ℕ) : (terms k).reverse.getD k 0 = a (k + 1) :=
  (value_at (k := k) (by omega)).symm

theorem right_value (k : ℕ) :
    a (2 * k + 3) = a (2 * k + 2) ||| a (k + 1) := by
  have h := value_at (i := 2 * k + 2) (k := k + 1) (by omega)
  rw [h, left_value, ← parent_eq_value]
  simp only [terms, List.reverse_cons, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp [history_length])]
  simp [history_length]

theorem parent_lt_left_power {k r : ℕ} (hleft : a (2 * k + 2) = 2 ^ r) :
    a (k + 1) < 2 ^ r := by
  rw [left_value] at hleft
  rw [← parent_eq_value]
  have hx := parent_mem k
  have hv := (pick_least hx ((history_valid k).2 _ hx)).1.2.1
  rw [hleft] at hv
  by_contra! hge
  exact hv (power_mem_of_large ⟨_, hx, hge⟩)

/-- A nonempty proper operand of a two-bit OR is one of the two individual bits. -/
theorem operand_two_bits {u v r s : ℕ} (hrs : r < s) (hpos : 0 < u)
    (hu : u ≠ 2 ^ r ||| 2 ^ s) (h : u ||| v = 2 ^ r ||| 2 ^ s) :
    u = 2 ^ r ∨ u = 2 ^ s := by
  have outside (i : ℕ) (hr : r ≠ i) (hs : s ≠ i) : u.testBit i = false := by
    have e := congrArg (fun z : ℕ => z.testBit i) h
    simp [hr, hs] at e
    exact e.1
  have decomp : u = (if u.testBit r then 2 ^ r else 0) |||
      (if u.testBit s then 2 ^ s else 0) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : r = i
    · subst i
      cases h₁ : u.testBit r <;> cases h₂ : u.testBit s <;>
        simp [Nat.ne_of_gt hrs]
    by_cases hj : s = i
    · subst i
      cases h₁ : u.testBit r <;> cases h₂ : u.testBit s <;>
        simp [hi]
    cases h₁ : u.testBit r <;> cases h₂ : u.testBit s <;>
      simp [hi, hj, outside i hi hj]
  cases h₁ : u.testBit r <;> cases h₂ : u.testBit s <;>
    simp [h₁, h₂] at decomp <;> grind

/-- A two-bit right child can only be born at the first appearance of its higher bit.
Its parent must be the lower power, and its left sibling must be the higher power. -/
theorem right_two_bits_iff {k r s : ℕ} (hrs : r < s) :
    a (2 * k + 3) = 2 ^ r + 2 ^ s ↔
      a (2 * k + 2) = 2 ^ s ∧ a (k + 1) = 2 ^ r := by
  let v := a (2 * k + 2)
  let x := a (k + 1)
  have hpow : (2 : ℕ) ^ r < 2 ^ s := Nat.pow_lt_pow_right (by decide) hrs
  have merge : (2 : ℕ) ^ r ||| 2 ^ s = 2 ^ r + 2 ^ s :=
    Nat.or_two_pow_eq_add_of_lt hpow
  rw [right_value, ← merge]
  change v ||| x = 2 ^ r ||| 2 ^ s ↔ v = 2 ^ s ∧ x = 2 ^ r
  constructor
  · intro h
    have hproperV : v ≠ 2 ^ r ||| 2 ^ s := by
      rw [← h]
      intro heq
      have eqv : a (2 * k + 2) = a (2 * k + 3) := heq.trans (right_value k).symm
      have := seq_injective (x₁ := 2 * k + 2) (x₂ := 2 * k + 3)
        (show 1 ≤ 2 * k + 2 by omega) (show 1 ≤ 2 * k + 3 by omega) eqv
      omega
    have hproperX : x ≠ 2 ^ r ||| 2 ^ s := by
      rw [← h]
      intro heq
      have eqx : a (k + 1) = a (2 * k + 3) := heq.trans (right_value k).symm
      have := seq_injective (x₁ := k + 1) (x₂ := 2 * k + 3)
        (show 1 ≤ k + 1 by omega) (show 1 ≤ 2 * k + 3 by omega) eqx
      omega
    have vv := operand_two_bits hrs (seq_pos _ (show 1 ≤ 2*k+2 by omega)) hproperV h
    have xx := operand_two_bits hrs (seq_pos _ (show 1 ≤ k+1 by omega)) hproperX
      ((Nat.or_comm x v).trans h)
    rcases vv with hv | hv
    · have hp := parent_lt_left_power hv
      change x < 2 ^ r at hp
      omega
    · refine ⟨hv, ?_⟩
      have hp := parent_lt_left_power hv
      change x < 2 ^ s at hp
      omega
  · rintro ⟨hv, hx⟩
    rw [hv, hx, Nat.or_comm]

/-- Once every smaller positive integer is present, the first later insertion of a missing
value must be a left child. A new right child is strictly larger than its new left sibling. -/
theorem gap_iff_fresh_or {m K : ℕ} (hm : 0 < m) (missing : m ∉ terms K)
    (below : ∀ u, 0 < u → u < m → u ∈ terms K) :
    (∃ t, m ∈ terms t) ↔
      ∃ k, K ≤ k ∧ (m ||| a (k + 1)) ≠ m ∧ (m ||| a (k + 1)) ∉ terms k := by
  classical
  constructor
  · intro happens
    let first := Nat.find happens
    have hfirst : m ∈ terms first := Nat.find_spec happens
    have hklt : K < first := by
      by_contra! h
      exact missing (history_mono h hfirst)
    obtain ⟨k, heq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : first ≠ 0)
    have old : m ∉ terms k := by
      exact Nat.find_min happens (by omega : k < first)
    have hK : K ≤ k := by omega
    let x := (terms k).reverse.getD k 0
    let v := pick (terms k) x
    have hx := parent_mem k
    have hv := (pick_least hx ((history_valid k).2 _ hx)).1
    change 0 < v ∧ v ∉ terms k ∧ (v ||| x) ∉ terms k ∧ (v ||| x) ≠ v at hv
    rw [heq] at hfirst
    change m ∈ (v ||| x) :: v :: terms k at hfirst
    have hmv : m = v := by
      rcases List.mem_cons.mp hfirst with hright | htail
      · have hlt : v < m := hright ▸ lt_of_le_of_ne Nat.left_le_or (Ne.symm hv.2.2.2)
        exact False.elim (hv.2.1 (history_mono hK (below _ hv.1 hlt)))
      · exact (List.mem_cons.mp htail).resolve_right old
    refine ⟨k, hK, ?_⟩
    rw [← parent_eq_value, hmv]
    exact ⟨hv.2.2.2, hv.2.2.1⟩
  · rintro ⟨k, hK, hne, hfresh⟩
    by_cases seen : m ∈ terms k
    · exact ⟨k, seen⟩
    rw [← parent_eq_value] at hne hfresh
    let x := (terms k).reverse.getD k 0
    let v := pick (terms k) x
    have hx := parent_mem k
    have hp := pick_least hx ((history_valid k).2 _ hx)
    have hv : 0 < v ∧ v ∉ terms k := ⟨hp.1.1, hp.1.2.1⟩
    have hle : v ≤ m := hp.2 ⟨hm, seen, hfresh, hne⟩
    have heq : v = m := by
      by_contra! h
      exact hv.2 (history_mono hK (below _ hv.1 (by omega)))
    exact ⟨k + 1, List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl heq.symm))⟩

theorem common_history (m : ℕ) (small : ∀ u < m, 0 < u → ∃ k, u ∈ terms k) :
    ∃ K, ∀ u, 0 < u → u < m → u ∈ terms K := by
  induction m with
  | zero => exact ⟨0, by omega⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih (fun u hu => small u (by omega))
    by_cases hzero : m = 0
    · exact ⟨k, by omega⟩
    obtain ⟨j, hj⟩ := small m (by omega) (by omega)
    refine ⟨max k j, ?_⟩
    intro u hu hlt
    rcases Nat.lt_or_eq_of_le (by omega : u ≤ m) with h | rfl
    · exact history_mono (le_max_left _ _) (hk u hu h)
    · exact history_mono (le_max_right _ _) hj

/-- A two-bit number which is missed at the unique possible right-child position
eventually occurs as a left child. -/
def H1 : Prop :=
  ∀ r s : ℕ, r < s →
    (∀ k : ℕ, a (2 * k + 2) = 2 ^ s → a (k + 1) ≠ 2 ^ r) →
    ∃ k : ℕ, a (2 * k + 2) = 2 ^ r + 2 ^ s

/-- Fresh partners for least gaps with three or more set bits. -/
def H2 : Prop :=
  ∀ m K : ℕ, 0 < m → (∀ r : ℕ, m ≠ 2 ^ r) →
    (∀ r s : ℕ, r < s → m ≠ 2 ^ r + 2 ^ s) →
    m ∉ terms K → (∀ u, 0 < u → u < m → u ∈ terms K) →
    ∃ k, K ≤ k ∧ (m ||| a (k + 1)) ≠ m ∧ (m ||| a (k + 1)) ∉ terms k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372128.main := by
  intro htwo hmany
  have occurs (m : ℕ) : 0 < m → ∃ k, m ∈ terms k := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases one : ∃ r : ℕ, m = 2 ^ r
      · obtain ⟨r, rfl⟩ := one
        obtain ⟨n, hn, _, ha⟩ := dyadic_coverage r
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact ⟨i + 1, history_mem.mpr ⟨i, by omega, ha⟩⟩
      by_cases two : ∃ r s : ℕ, r < s ∧ m = 2 ^ r + 2 ^ s
      · obtain ⟨r, s, hrs, rfl⟩ := two
        by_cases pair : ∃ k, a (2 * k + 2) = 2 ^ s ∧ a (k + 1) = 2 ^ r
        · obtain ⟨k, hk⟩ := pair
          exact ⟨k + 1, history_mem.mpr ⟨2 * k + 2, by omega, (right_two_bits_iff hrs).mpr hk⟩⟩
        · obtain ⟨k, hk⟩ := htwo r s hrs (fun k hv hx => pair ⟨k, hv, hx⟩)
          exact ⟨k + 1, history_mem.mpr ⟨2 * k + 1, by omega, hk⟩⟩
      obtain ⟨K, hK⟩ := common_history m ih
      by_cases seen : m ∈ terms K
      · exact ⟨K, seen⟩
      exact (gap_iff_fresh_or hm seen hK).mpr (hmany m K hm (fun r hr => one ⟨r, hr⟩)
        (fun r s hrs heq => two ⟨r, s, hrs, heq⟩) seen hK)
  refine ⟨fun n hn => seq_pos n hn, seq_injective, ?_⟩
  intro m hm
  obtain ⟨k, hk⟩ := occurs m hm
  obtain ⟨i, _, hi⟩ := history_mem.mp hk
  exact ⟨i + 1, Nat.succ_pos i, hi⟩

end OMA.R_oeis_a372128_R1
