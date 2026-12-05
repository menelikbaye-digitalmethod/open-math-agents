import OMAStatements.S_oeis_a277154
import Mathlib

namespace OMA.P_oeis_a277154

def PN : Nat := 0x40100401004010040100501001010010110100101001021010010100101101001010010410000114404004040040440400404004044040040400404404004040040440400404004044040040400404404004040040440400404004044040040400404404004040041040000

def UN : Nat := 0x100101101000

def PT (i : ℕ) : ℕ := (PN >>> (2 * i)) % 4

def U (r : ℕ) : ℕ := (UN >>> (2 * r)) % 4

def T (i : ℕ) : ℕ :=
  if i < 430 then PT i
  else if (i - 428) % 26 = 0 then PT ((i - 428) / 26) + 1
  else U ((i - 428) % 26)

def W (i : ℕ) : ℕ :=
  if i < 430 then PT i
  else if (i - 428) % 26 = 0 then W ((i - 428) / 26) + 1
  else U ((i - 428) % 26)
termination_by i
decreasing_by omega

def findD (m : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | top, cnt + 1 => if T top != T (top + 7 * m) then some top else findD m (top - 1) cnt

def scan (m B : ℕ) : ℕ → ℕ → Bool
  | 0, prev => decide (B < prev)
  | f + 1, prev =>
    if B < prev then true
    else
      match findD m (prev + 3 * m - 1) (3 * m) with
      | none => false
      | some i => scan m B f (i + 1)

def allM : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => scan m (min 429 (455 - 3 * m)) 435 0 && allM f (m + 1)

theorem K1 : allM 151 1 = true := by decide +kernel

def eqr (m n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (T (n - (k + 1)) == T (n - (k + 1) - 7 * m)) && eqr m n k

def witOK (m n c : ℕ) : Bool :=
  decide (10 * m + (if n < 10 then 0 else 2) ≤ n + 1) &&
    (T (n - 7 * m) == c) && eqr m n (3 * m - 1)

def findW (n c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, m => witOK m n c || findW n c f (m + 1)

def allC (n : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => findW n c ((n + 1) / 10) 1 && allC n c

def allN : ℕ → Bool
  | 0 => true
  | n + 1 => allC n (T n) && allN n

theorem K3 : allN 663 = true := by decide +kernel

def V (r : ℕ) : Option ℕ := if r % 26 = 0 then none else some (U (r % 26))

def dm (a b : ℕ) : Bool :=
  match V a, V b with
  | none, none => false
  | none, some y => decide (y < 1)
  | some x, none => decide (x < 1)
  | some x, some y => x != y

def de (a b : ℕ) : Bool :=
  match V a, V b with
  | some x, some y => x == y
  | _, _ => false

def chk1 : Bool :=
  (List.range 26).all fun d => d == 0 || (List.range 26).any fun r => dm r (r + d)

def chk2 : Bool :=
  (List.range 9).all fun m => (List.range 26).all fun ρ =>
    m == 0 || (List.range (3 * m)).any fun j => dm (ρ + j) (ρ + j + 7 * m)

def loc (r c : ℕ) : Bool :=
  (V (r + 19) == some c && de (r + 25) (r + 18) && de (r + 24) (r + 17)) ||
  (V (r + 38) == some c && de (r + 51) (r + 37) && de (r + 50) (r + 36) &&
    de (r + 49) (r + 35) && de (r + 48) (r + 34) && de (r + 47) (r + 33))

def chk4 : Bool :=
  (List.range 26).all fun r =>
    if r = 0 then loc r 0 else (List.range (U r)).all fun c => loc r c

theorem K2a : chk1 = true := by decide +kernel
theorem K2b : chk2 = true := by decide +kernel
theorem K4 : chk4 = true := by decide +kernel

theorem W_lt {i : ℕ} (h : i < 430) : W i = PT i := by
  rw [W]; simp [h]

theorem W_spec {q : ℕ} (hq : 1 ≤ q) : W (428 + 26 * q) = W q + 1 := by
  rw [W]
  have h1 : ¬ (428 + 26 * q < 430) := by omega
  have h2 : (428 + 26 * q - 428) % 26 = 0 := by omega
  have h3 : (428 + 26 * q - 428) / 26 = q := by omega
  simp only [h1, h2, h3, if_true, if_false]

theorem W_ns {i : ℕ} (h : 430 ≤ i) (h2 : (i - 428) % 26 ≠ 0) : W i = U ((i - 428) % 26) := by
  rw [W]
  have h1 : ¬ (i < 430) := by omega
  simp only [h1, h2, if_false]

theorem T_spec {q : ℕ} (hq : 1 ≤ q) : T (428 + 26 * q) = PT q + 1 := by
  unfold T
  have h1 : ¬ (428 + 26 * q < 430) := by omega
  have h2 : (428 + 26 * q - 428) % 26 = 0 := by omega
  have h3 : (428 + 26 * q - 428) / 26 = q := by omega
  simp only [h1, h2, h3, if_true, if_false]

theorem W_eq_T : ∀ i, i < 11608 → W i = T i := by
  intro i hi
  by_cases h : i < 430
  · rw [W_lt h]; simp [T, h]
  · by_cases h2 : (i - 428) % 26 = 0
    · obtain ⟨q, hq1, hq2, e⟩ : ∃ q, 1 ≤ q ∧ q < 430 ∧ i = 428 + 26 * q :=
        ⟨(i - 428) / 26, by omega, by omega, by omega⟩
      subst e
      rw [W_spec hq1, W_lt hq2, T_spec hq1]
    · rw [W_ns (by omega) h2]; simp [T, h, h2]

theorem findD_some (m : ℕ) : ∀ cnt top i, findD m top cnt = some i →
    i ≤ top ∧ top < i + cnt ∧ T i ≠ T (i + 7 * m) := by
  intro cnt
  induction cnt with
  | zero => intro top i h; simp [findD] at h
  | succ cnt ih =>
    intro top i h
    unfold findD at h
    split_ifs at h with hc
    · have : top = i := by simpa using h
      subst this
      refine ⟨le_refl _, by omega, by simpa using hc⟩
    · obtain ⟨a, b, c⟩ := ih _ _ h
      exact ⟨by omega, by omega, c⟩

theorem scan_sound (m B : ℕ) : ∀ f prev, scan m B f prev = true → ∀ s, prev ≤ s → s ≤ B →
    ∃ j, j < 3 * m ∧ T (s + j) ≠ T (s + j + 7 * m) := by
  intro f
  induction f with
  | zero => intro prev h s h1 h2; simp [scan] at h; omega
  | succ f ih =>
    intro prev h s h1 h2
    unfold scan at h
    have hB : ¬ (B < prev) := by omega
    simp only [hB, if_false] at h
    cases hf : findD m (prev + 3 * m - 1) (3 * m) with
    | none => rw [hf] at h; simp at h
    | some i =>
      rw [hf] at h
      simp only at h
      obtain ⟨a, b, c⟩ := findD_some m _ _ _ hf
      by_cases hs : s ≤ i
      · refine ⟨i - s, by omega, ?_⟩
        have : s + (i - s) = i := by omega
        rw [this]; exact c
      · exact ih _ h s (by omega) h2

theorem allM_sound : ∀ f m0, allM f m0 = true → ∀ m, m0 ≤ m → m < m0 + f →
    ∀ s, s ≤ min 429 (455 - 3 * m) → ∃ j, j < 3 * m ∧ T (s + j) ≠ T (s + j + 7 * m) := by
  intro f
  induction f with
  | zero => intro m0 _ m h1 h2; omega
  | succ f ih =>
    intro m0 h m h1 h2 s hs
    unfold allM at h
    rw [Bool.and_eq_true] at h
    by_cases hm : m = m0
    · subst hm
      exact scan_sound _ _ _ _ h.1 s (Nat.zero_le _) hs
    · exact ih _ h.2 m (by omega) (by omega) s hs

/-- Finite region of (A) for T. -/
theorem finT (m s : ℕ) (hm : 0 < m) (h1 : s < 430) (h2 : s + 3 * m ≤ 455) :
    ∃ j, j < 3 * m ∧ T (s + j) ≠ T (s + j + 7 * m) := by
  have := allM_sound 151 1 K1 m (by omega) (by omega) s
  apply this
  simp only [le_min_iff]; omega

theorem finW (m s : ℕ) (hm : 0 < m) (h1 : s < 430) (h2 : s + 3 * m ≤ 455) :
    ∃ j, j < 3 * m ∧ W (s + j) ≠ W (s + j + 7 * m) := by
  obtain ⟨j, hj, h⟩ := finT m s hm h1 h2
  refine ⟨j, hj, ?_⟩
  rw [W_eq_T _ (by omega), W_eq_T _ (by omega)]; exact h

def Wit (f : ℕ → ℕ) (n c m : ℕ) : Prop :=
  0 < m ∧ 10 * m ≤ n + 1 ∧ f (n - 7 * m) = c ∧
    ∀ j, 1 ≤ j → j < 3 * m → f (n - j) = f (n - j - 7 * m)

theorem eqr_sound (m n : ℕ) : ∀ k, eqr m n k = true → ∀ j, 1 ≤ j → j ≤ k →
    T (n - j) = T (n - j - 7 * m) := by
  intro k
  induction k with
  | zero => intro _ j h1 h2; omega
  | succ k ih =>
    intro h j h1 h2
    unfold eqr at h
    rw [Bool.and_eq_true] at h
    by_cases hj : j = k + 1
    · subst hj; simpa using h.1
    · exact ih h.2 j h1 (by omega)

theorem findW_sound (n c : ℕ) : ∀ f m, findW n c f m = true → 1 ≤ m →
    ∃ m', Wit T n c m' ∧ (10 ≤ n → 10 * m' + 1 ≤ n) := by
  intro f
  induction f with
  | zero => intro m h; simp [findW] at h
  | succ f ih =>
    intro m h hm
    unfold findW at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · unfold witOK at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨a, b⟩, c'⟩ := h
      refine ⟨m, ⟨hm, by split_ifs at a <;> omega, b,
        fun j h1 h2 => eqr_sound m n _ c' j h1 (by omega)⟩, ?_⟩
      intro hn
      split_ifs at a <;> omega
    · exact ih _ h (by omega)

theorem allC_sound (n : ℕ) : ∀ k, allC n k = true → ∀ c, c < k →
    ∃ m, Wit T n c m ∧ (10 ≤ n → 10 * m + 1 ≤ n) := by
  intro k
  induction k with
  | zero => intro _ c h; omega
  | succ k ih =>
    intro h c hc
    unfold allC at h
    rw [Bool.and_eq_true] at h
    by_cases hk : c = k
    · subst hk; exact findW_sound n c _ _ h.1 (le_refl _)
    · exact ih h.2 c (by omega)

theorem allN_sound : ∀ N, allN N = true → ∀ n, n < N → ∀ c, c < T n →
    ∃ m, Wit T n c m ∧ (10 ≤ n → 10 * m + 1 ≤ n) := by
  intro N
  induction N with
  | zero => intro _ n h; omega
  | succ N ih =>
    intro h n hn c hc
    unfold allN at h
    rw [Bool.and_eq_true] at h
    by_cases hk : n = N
    · subst hk; exact allC_sound n _ h.1 c hc
    · exact ih h.2 n (by omega) c hc

theorem finB (n c : ℕ) (hn : n < 663) (hc : c < W n) :
    ∃ m, Wit W n c m ∧ (10 ≤ n → 10 * m + 1 ≤ n) := by
  rw [W_eq_T _ (by omega)] at hc
  obtain ⟨m, ⟨h0, h1, h2, h3⟩, hstrong⟩ := allN_sound 663 K3 n hn c hc
  refine ⟨m, ⟨h0, h1, ?_, ?_⟩, hstrong⟩
  · rw [W_eq_T _ (by omega)]; exact h2
  · intro j hj1 hj2
    rw [W_eq_T _ (by omega), W_eq_T _ (by omega)]; exact h3 j hj1 hj2

theorem W_of_V_some {i ρ x : ℕ} (hi : 430 ≤ i) (hρ : ρ % 26 = (i - 428) % 26)
    (h : V ρ = some x) : W i = x := by
  unfold V at h
  split_ifs at h with h1
  rw [W_ns hi (by omega), ← hρ]
  simpa using h

theorem W_of_V_none {i ρ : ℕ} (hi : 430 ≤ i) (hρ : ρ % 26 = (i - 428) % 26)
    (h : V ρ = none) : 1 ≤ W i := by
  unfold V at h
  split_ifs at h with h1
  have hq : 1 ≤ (i - 428) / 26 := by omega
  have e : i = 428 + 26 * ((i - 428) / 26) := by omega
  rw [e, W_spec hq]; omega

theorem dm_sound {i1 i2 a b : ℕ} (h1 : 430 ≤ i1) (h2 : 430 ≤ i2)
    (ha : a % 26 = (i1 - 428) % 26) (hb : b % 26 = (i2 - 428) % 26)
    (h : dm a b = true) : W i1 ≠ W i2 := by
  unfold dm at h
  cases hA : V a with
  | none =>
    cases hB : V b with
    | none => rw [hA, hB] at h; simp at h
    | some y =>
      rw [hA, hB] at h
      have := W_of_V_none h1 ha hA
      have := W_of_V_some h2 hb hB
      simp at h; omega
  | some x =>
    cases hB : V b with
    | none =>
      rw [hA, hB] at h
      have := W_of_V_none h2 hb hB
      have := W_of_V_some h1 ha hA
      simp at h; omega
    | some y =>
      rw [hA, hB] at h
      have := W_of_V_some h2 hb hB
      have := W_of_V_some h1 ha hA
      simp at h; omega

theorem de_sound {i1 i2 a b : ℕ} (h1 : 430 ≤ i1) (h2 : 430 ≤ i2)
    (ha : a % 26 = (i1 - 428) % 26) (hb : b % 26 = (i2 - 428) % 26)
    (h : de a b = true) : W i1 = W i2 := by
  unfold de at h
  cases hA : V a with
  | none => rw [hA] at h; simp at h
  | some x =>
    cases hB : V b with
    | none => rw [hA, hB] at h; simp at h
    | some y =>
      rw [hA, hB] at h
      have := W_of_V_some h2 hb hB
      have := W_of_V_some h1 ha hA
      simp at h; omega

theorem chk1_spec (d : ℕ) (hd : d < 26) (hd0 : d ≠ 0) : ∃ r, r < 26 ∧ dm r (r + d) = true := by
  have h := K2a
  unfold chk1 at h
  rw [List.all_eq_true] at h
  have h' := h d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, beq_iff_eq, hd0, false_or, List.any_eq_true, List.mem_range] at h'
  exact h'

theorem chk2_spec (m ρ : ℕ) (hm : m < 9) (hm0 : m ≠ 0) (hρ : ρ < 26) :
    ∃ j, j < 3 * m ∧ dm (ρ + j) (ρ + j + 7 * m) = true := by
  have h := K2b
  unfold chk2 at h
  rw [List.all_eq_true] at h
  have h' := h m (List.mem_range.mpr hm)
  rw [List.all_eq_true] at h'
  have h'' := h' ρ (List.mem_range.mpr hρ)
  simp only [Bool.or_eq_true, beq_iff_eq, hm0, false_or, List.any_eq_true, List.mem_range] at h''
  exact h''

theorem chk4_spec (r : ℕ) (hr : r < 26) :
    (r = 0 → loc r 0 = true) ∧ (r ≠ 0 → ∀ c, c < U r → loc r c = true) := by
  have h := K4
  unfold chk4 at h
  rw [List.all_eq_true] at h
  have h' := h r (List.mem_range.mpr hr)
  constructor
  · intro e
    simp only [e, if_true] at h'
    rw [e]; exact h'
  · intro e c hc
    simp only [e, if_false] at h'
    rw [List.all_eq_true] at h'
    exact h' c (List.mem_range.mpr hc)

theorem W428 : W 428 = 0 := by
  rw [W_eq_T _ (by norm_num)]; decide +kernel

/-- (A): W contains no 10/7-power. -/
theorem noPow : ∀ m, 0 < m → ∀ s, ∃ j, j < 3 * m ∧ W (s + j) ≠ W (s + j + 7 * m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm s
  by_cases h26 : m % 26 = 0
  · obtain ⟨m', rfl⟩ : ∃ m', m = 26 * m' := ⟨m / 26, by omega⟩
    have hm' : 0 < m' := by omega
    by_cases hs : 429 ≤ s
    · obtain ⟨q0, hq0, hq1, hq2⟩ : ∃ q0, 1 ≤ q0 ∧ s ≤ 428 + 26 * q0 ∧ 428 + 26 * q0 ≤ s + 25 :=
        ⟨(s - 429) / 26 + 1, by omega, by omega, by omega⟩
      obtain ⟨j', hj', hne⟩ := ih m' (by omega) hm' q0
      refine ⟨428 + 26 * (q0 + j') - s, by omega, ?_⟩
      have e1 : s + (428 + 26 * (q0 + j') - s) = 428 + 26 * (q0 + j') := by omega
      have e2 : 428 + 26 * (q0 + j') + 7 * (26 * m') = 428 + 26 * (q0 + j' + 7 * m') := by ring
      rw [e1, e2, W_spec (by omega), W_spec (by omega)]
      omega
    · by_cases hs2 : 429 ≤ s + 3 * (26 * m')
      · refine ⟨428 - s, by omega, ?_⟩
        have e1 : s + (428 - s) = 428 := by omega
        have e2 : 428 + 7 * (26 * m') = 428 + 26 * (7 * m') := by ring
        rw [e1, e2, W_spec (by omega), W428]
        omega
      · exact finW _ s hm (by omega) (by omega)
  · have hd : (7 * m) % 26 ≠ 0 := by omega
    by_cases hs : 430 ≤ s
    · by_cases hbig : 9 ≤ m
      · obtain ⟨r, hr, hdm⟩ := chk1_spec ((7 * m) % 26) (Nat.mod_lt _ (by norm_num)) hd
        refine ⟨(r + 26 - (s - 428) % 26) % 26, by omega,
          dm_sound (by omega) (by omega) ?_ ?_ hdm⟩
        · omega
        · omega
      · obtain ⟨j, hj, hdm⟩ := chk2_spec m ((s - 428) % 26) (by omega) (by omega)
          (Nat.mod_lt _ (by norm_num))
        refine ⟨j, hj, dm_sound (by omega) (by omega) ?_ ?_ hdm⟩
        · omega
        · omega
    · by_cases hs2 : 456 ≤ s + 3 * m
      · obtain ⟨r, hr, hdm⟩ := chk1_spec ((7 * m) % 26) (Nat.mod_lt _ (by norm_num)) hd
        refine ⟨430 - s + (r + 24) % 26, by omega, dm_sound (by omega) (by omega) ?_ ?_ hdm⟩
        · omega
        · omega
      · exact finW m s hm (by omega) (by omega)

theorem loc_wit (n c : ℕ) (hn : 450 ≤ n) (h : loc ((n - 428) % 26) c = true) :
    ∃ m, Wit W n c m ∧ (10 ≤ n → 10 * m + 1 ≤ n) := by
  unfold loc at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hv, hd1⟩, hd2⟩ | ⟨⟨⟨⟨⟨hv, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩
  · refine ⟨1, ⟨by norm_num, by omega, W_of_V_some (by omega) (by omega) hv, ?_⟩, fun _ => by omega⟩
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl
    · exact de_sound (by omega) (by omega) (by omega) (by omega) hd1
    · exact de_sound (by omega) (by omega) (by omega) (by omega) hd2
  · refine ⟨2, ⟨by norm_num, by omega, W_of_V_some (by omega) (by omega) hv, ?_⟩, fun _ => by omega⟩
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact de_sound (by omega) (by omega) (by omega) (by omega) hd1
    · exact de_sound (by omega) (by omega) (by omega) (by omega) hd2
    · exact de_sound (by omega) (by omega) (by omega) (by omega) hd3
    · exact de_sound (by omega) (by omega) (by omega) (by omega) hd4
    · exact de_sound (by omega) (by omega) (by omega) (by omega) hd5

set_option maxRecDepth 8000 in
/-- (B): every smaller letter at position n closes a 10/7-power ending at n. -/
theorem wit_all : ∀ n c, c < W n → ∃ m, Wit W n c m ∧ (10 ≤ n → 10 * m + 1 ≤ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hc
  by_cases hn : n < 663
  · exact finB n c hn hc
  by_cases hr : (n - 428) % 26 = 0
  · obtain ⟨q, hq10, e⟩ : ∃ q, 10 ≤ q ∧ n = 428 + 26 * q := ⟨(n - 428) / 26, by omega, by omega⟩
    subst e
    rw [W_spec (by omega)] at hc
    by_cases hc0 : c = 0
    · subst hc0
      have h0 := (chk4_spec 0 (by norm_num)).1 rfl
      have e0 : (428 + 26 * q - 428) % 26 = 0 := by omega
      have hl : loc ((428 + 26 * q - 428) % 26) 0 = true := by rw [e0]; exact h0
      exact loc_wit _ 0 (by omega) hl
    · obtain ⟨m', ⟨h0, h1, h2, h3⟩, hstrong⟩ := ih q (by omega) (c - 1) (by omega)
      have h10' : 10 * m' + 1 ≤ q := hstrong hq10
      refine ⟨26 * m', ⟨by omega, by omega, ?_, ?_⟩, fun _ => by omega⟩
      · have e : 428 + 26 * q - 7 * (26 * m') = 428 + 26 * (q - 7 * m') := by omega
        rw [e, W_spec (by omega), h2]; omega
      · intro j hj1 hj2
        by_cases hj : j % 26 = 0
        · obtain ⟨j', rfl⟩ : ∃ j', j = 26 * j' := ⟨j / 26, by omega⟩
          have e1 : 428 + 26 * q - 26 * j' = 428 + 26 * (q - j') := by omega
          have e2 : 428 + 26 * q - 26 * j' - 7 * (26 * m') = 428 + 26 * (q - j' - 7 * m') := by omega
          rw [e2, e1, W_spec (by omega), W_spec (by omega), h3 j' (by omega) (by omega)]
        · have ha := W_ns (i := 428 + 26 * q - j) (by omega) (by omega)
          have hb := W_ns (i := 428 + 26 * q - j - 7 * (26 * m')) (by omega) (by omega)
          have e : (428 + 26 * q - j - 7 * (26 * m') - 428) % 26 =
              (428 + 26 * q - j - 428) % 26 := by omega
          rw [ha, hb, e]
  · have hc' : c < U ((n - 428) % 26) := by rwa [W_ns (by omega) hr] at hc
    have hl := (chk4_spec ((n - 428) % 26) (Nat.mod_lt _ (by norm_num))).2 hr c hc'
    exact loc_wit n c (by omega) hl

theorem W_rec (n : ℕ) (hn : 1 ≤ n) : W (26 * n + 428) = W n + 1 := by
  have : 26 * n + 428 = 428 + 26 * n := by omega
  rw [this, W_spec hn]

theorem getD_lt (n c i : ℕ) (h : i < n) : ((List.range n).map W ++ [c]).getD i 0 = W i := by
  rw [List.getD_append _ _ _ _ (by simpa using h)]
  simp [List.getD_eq_getElem, h]

theorem getD_n (n c : ℕ) : ((List.range n).map W ++ [c]).getD n 0 = c := by
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

open OMA.S_oeis_a277154 in
theorem avoids_W (n : ℕ) : Avoids ((List.range n).map W ++ [W n]) := by
  intro s m hm hlen h
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hlen
  obtain ⟨j, hj, hne⟩ := noPow m hm s
  have h' := h j hj
  have e : ∀ t, t < n + 1 → ((List.range n).map W ++ [W n]).getD t 0 = W t := by
    intro t ht
    by_cases htn : t < n
    · exact getD_lt n _ t htn
    · have : t = n := by omega
      subst this; exact getD_n _ _
  rw [e _ (by omega), e _ (by omega)] at h'
  exact hne h'

open OMA.S_oeis_a277154 in
theorem not_avoids_of_lt (n c : ℕ) (hc : c < W n) : ¬ Avoids ((List.range n).map W ++ [c]) := by
  intro hav
  obtain ⟨m, ⟨h0, h10, hw, hrun⟩, _⟩ := wit_all n c hc
  apply hav (n + 1 - 10 * m) m h0 (by simp; omega)
  intro j hj
  rw [getD_lt n c _ (by omega)]
  by_cases hjl : j = 3 * m - 1
  · have e2 : n + 1 - 10 * m + j + 7 * m = n := by omega
    have e1 : n + 1 - 10 * m + j = n - 7 * m := by omega
    rw [e2, getD_n, e1, hw]
  · rw [getD_lt n c _ (by omega)]
    have e2 : n + 1 - 10 * m + j + 7 * m = n - (3 * m - 1 - j) := by omega
    have e1 : n + 1 - 10 * m + j = n - (3 * m - 1 - j) - 7 * m := by omega
    rw [e2, e1]
    exact (hrun _ (by omega) (by omega)).symm

open OMA.S_oeis_a277154 in
theorem sInf_eq (n : ℕ) : sInf {c : ℕ | Avoids ((List.range n).map W ++ [c])} = W n := by
  apply le_antisymm
  · exact Nat.sInf_le (avoids_W n)
  · apply le_csInf ⟨W n, avoids_W n⟩
    intro c hc
    by_contra hlt
    exact not_avoids_of_lt n c (by omega) hc

open OMA.S_oeis_a277154 in
theorem terms_eq : ∀ n, terms n = (List.range n).map W := by
  intro n
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms, ih, sInf_eq, List.range_succ, List.map_append]
    simp

open OMA.S_oeis_a277154 in
theorem a_eq (n : ℕ) : a n = W n := by
  unfold a
  rw [terms_eq]
  simp [List.getD_eq_getElem]

end OMA.P_oeis_a277154

theorem OMA.solution : type_of% @OMA.S_oeis_a277154.main := by
  intro n hn
  rw [OMA.P_oeis_a277154.a_eq, OMA.P_oeis_a277154.a_eq, OMA.P_oeis_a277154.W_rec n hn]
