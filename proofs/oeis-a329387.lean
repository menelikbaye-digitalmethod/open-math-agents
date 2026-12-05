import OMAStatements.S_oeis_a329387
-- oeis-a329387: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace OMA.P_oeis_a329387

open OMA.S_oeis_a329387

private noncomputable def U : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 => (state n).2.2

private lemma leastNew_set_nonempty (s : Finset ℕ) :
    {k : ℕ | 0 < k ∧ k ∉ s}.Nonempty := by
  by_cases hne : s.Nonempty
  · refine ⟨s.max' hne + 1, by omega, fun hm => ?_⟩
    have := Finset.le_max' s _ hm
    omega
  · exact ⟨1, by omega, by rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp⟩

private lemma leastNew_pos (s : Finset ℕ) : 0 < leastNew s :=
  (Nat.sInf_mem (leastNew_set_nonempty s)).1

private lemma leastNew_not_mem (s : Finset ℕ) : leastNew s ∉ s :=
  (Nat.sInf_mem (leastNew_set_nonempty s)).2

private lemma leastNew_le (s : Finset ℕ) {k : ℕ} (hk : 0 < k) (hmem : k ∉ s) :
    leastNew s ≤ k :=
  Nat.sInf_le ⟨hk, hmem⟩

private lemma lt_leastNew_mem (s : Finset ℕ) {k : ℕ} (hk : 0 < k) (hlt : k < leastNew s) :
    k ∈ s := by
  by_contra hnot
  have := leastNew_le s hk hnot
  omega

private lemma leastNew_eq (s : Finset ℕ) (k : ℕ) (hk : 0 < k) (hnot : k ∉ s)
    (hbelow : ∀ j : ℕ, 0 < j → j < k → j ∈ s) : leastNew s = k := by
  apply le_antisymm
  · exact leastNew_le s hk hnot
  · by_contra hlt
    push Not at hlt
    exact leastNew_not_mem s (hbelow (leastNew s) (leastNew_pos s) hlt)

private lemma b_succ (n : ℕ) : b (n + 1) = leastNew (U n) := by
  cases n <;> rfl

private lemma a_eq (n : ℕ) : a n = 4 * b (n + 1) - b n := by
  cases n <;> rfl

private lemma U_succ (n : ℕ) : U (n + 1) = insert (a n) (insert (b (n + 1)) (U n)) := by
  cases n <;> rfl

private lemma mem_U_iff (n x : ℕ) :
    x ∈ U n ↔ (∃ k ≤ n, b k = x) ∨ (∃ k < n, a k = x) := by
  induction n with
  | zero =>
    simp [U, b, eq_comm]
  | succ n ih =>
    rw [U_succ, Finset.mem_insert, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · right; exact ⟨n, by omega, rfl⟩
      · left; exact ⟨n + 1, le_refl _, rfl⟩
      · left; exact ⟨k, by omega, rfl⟩
      · right; exact ⟨k, by omega, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · by_cases hkn : k = n + 1
        · subst hkn; right; left; rfl
        · right; right; left; exact ⟨k, by omega, rfl⟩
      · by_cases hkn : k = n
        · subst hkn; left; rfl
        · right; right; right; exact ⟨k, by omega, rfl⟩

private lemma b_zero : b 0 = 1 := rfl

private lemma b_one : b 1 = 2 := by
  rw [b_succ 0]
  apply leastNew_eq
  · omega
  · simp [U]
  · intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    simp [U]

private lemma a_zero : a 0 = 7 := by
  rw [a_eq 0, b_zero, b_one]

/-- Simultaneous inductive invariants:
1. `b (k + 1) - b k ∈ {1, 2}` for all `k ≤ n`,
2. `a k + 2 ≤ a (k + 1)` for all `k < n`,
3. `b k < a k` for all `k ≤ n`, and `∀ j ≤ k, b j < a k`. -/
private lemma main_inv (n : ℕ) :
    (∀ k ≤ n, b k + 1 ≤ b (k + 1) ∧ b (k + 1) ≤ b k + 2) ∧
    (∀ k < n, a k + 2 ≤ a (k + 1)) := by
  induction n with
  | zero =>
    refine ⟨fun k hk => ?_, fun k hk => by omega⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [b_zero, b_one]; omega
  | succ n ih =>
    obtain ⟨hb_step, ha_step⟩ := ih
    -- First deduce b is strictly monotone on 0..n+1 and b k <= b (n+1)
    have hb_mono : ∀ i j, i ≤ j → j ≤ n + 1 → b i ≤ b j := by
      intro i j hij hj
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0
        exact le_refl _
      | succ j ihj =>
        by_cases heq : i = j + 1
        · subst heq; exact le_refl _
        · have h1 := ihj (by omega) (by omega)
          have h2 := (hb_step j (by omega)).1
          omega
    -- All positive integers <= b (n + 1) are in U (n + 1)
    have hcov : ∀ x, 0 < x → x ≤ b (n + 1) → x ∈ U (n + 1) := by
      intro x hx0 hxle
      rw [U_succ, Finset.mem_insert, Finset.mem_insert]
      by_cases heq : x = b (n + 1)
      · right; left; exact heq
      · right; right
        have hlt : x < b (n + 1) := by omega
        rw [b_succ n] at hlt
        exact lt_leastNew_mem (U n) hx0 hlt
    -- Therefore b (n + 2) >= b (n + 1) + 1
    have hb_ge : b (n + 1) + 1 ≤ b (n + 2) := by
      rw [b_succ (n + 1)]
      by_contra hlt
      push Not at hlt
      have hpos := leastNew_pos (U (n + 1))
      exact leastNew_not_mem (U (n + 1)) (hcov _ hpos (by omega))
    -- Show b (n + 2) <= b (n + 1) + 2
    have hb_le : b (n + 2) ≤ b (n + 1) + 2 := by
      rw [b_succ (n + 1)]
      by_contra hgt
      push Not at hgt
      have h1_mem : b (n + 1) + 1 ∈ U (n + 1) :=
        lt_leastNew_mem (U (n + 1)) (by omega) (by omega)
      have h2_mem : b (n + 1) + 2 ∈ U (n + 1) :=
        lt_leastNew_mem (U (n + 1)) (by omega) (by omega)
      rw [mem_U_iff] at h1_mem h2_mem
      have ha1 : ∃ i < n + 1, a i = b (n + 1) + 1 := by
        rcases h1_mem with ⟨k, hk, hbk⟩ | h
        · exfalso; have := hb_mono k (n + 1) hk (le_refl _); omega
        · exact h
      have ha2 : ∃ j < n + 1, a j = b (n + 1) + 2 := by
        rcases h2_mem with ⟨k, hk, hbk⟩ | h
        · exfalso; have := hb_mono k (n + 1) hk (le_refl _); omega
        · exact h
      obtain ⟨i, hi, hai⟩ := ha1
      obtain ⟨j, hj, haj⟩ := ha2
      -- Any two distinct indices <= n have |a i - a j| >= 2
      have ha_gap : ∀ p q, p < q → q ≤ n → a p + 2 ≤ a q := by
        intro p q hpq hqn
        induction q with
        | zero => omega
        | succ q ihq =>
          by_cases hp : p = q
          · rw [hp]; exact ha_step q (by omega)
          · have h1 := ihq (by omega) (by omega)
            have h2 := ha_step q (by omega)
            omega
      by_cases hij : i < j
      · have := ha_gap i j hij (by omega); omega
      · by_cases hji : j < i
        · have := ha_gap j i hji (by omega); omega
        · have heq : i = j := by omega
          rw [heq] at hai
          omega
    -- Show a n + 2 <= a (n + 1)
    have ha_next : a n + 2 ≤ a (n + 1) := by
      have han := a_eq n
      have han1 : a (n + 1) = 4 * b (n + 2) - b (n + 1) := a_eq (n + 1)
      have hbn := hb_step n (le_refl _)
      have hbn0 : 1 ≤ b n := by
        have := hb_mono 0 n (Nat.zero_le _) (by omega)
        rw [b_zero] at this; exact this
      omega
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · by_cases hkn : k = n + 1
      · subst hkn; exact ⟨hb_ge, hb_le⟩
      · exact hb_step k (by omega)
    · by_cases hkn : k = n
      · subst hkn; exact ha_next
      · exact ha_step k (by omega)

private lemma b_step (n : ℕ) : b n + 1 ≤ b (n + 1) ∧ b (n + 1) ≤ b n + 2 :=
  (main_inv n).1 n (le_refl _)

private lemma a_step (n : ℕ) : a n + 2 ≤ a (n + 1) :=
  (main_inv (n + 1)).2 n (by omega)

private lemma b_strictMono : StrictMono b :=
  strictMono_nat_of_lt_succ fun n => by have := (b_step n).1; omega

private lemma a_strictMono : StrictMono a :=
  strictMono_nat_of_lt_succ fun n => by have := a_step n; omega

private lemma b_pos (n : ℕ) : 1 ≤ b n := by
  have := b_strictMono.monotone (Nat.zero_le n)
  rw [b_zero] at this; exact this

private lemma a_gt_b (n : ℕ) : b (n + 1) < a n := by
  have := a_eq n
  have := (b_step n).1
  have := b_pos n
  omega

private lemma a_disjoint_b (i j : ℕ) : a i ≠ b j := by
  intro heq
  by_cases hj : j = 0
  · subst hj
    have h0 := a_strictMono.monotone (Nat.zero_le i)
    rw [a_zero, b_zero] at *; omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    by_cases hik : i < k
    · have hmem : a i ∈ U k := (mem_U_iff k (a i)).2 (Or.inr ⟨i, hik, rfl⟩)
      have hnot : b (k + 1) ∉ U k := by rw [b_succ k]; exact leastNew_not_mem (U k)
      rw [heq] at hmem; exact hnot hmem
    · have h1 := a_strictMono.monotone (show k ≤ i by omega)
      have h2 := a_gt_b k
      omega

private lemma a_or_b (x : ℕ) (hx : 1 ≤ x) : (∃ i, a i = x) ∨ (∃ j, b j = x) := by
  have hle : x ≤ b x := by
    induction x with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; rw [b_one]; omega
      · have := ih (by omega)
        have := (b_step k).1
        omega
  have hmem : x ∈ U x := by
    by_cases heq : x = b x
    · exact (mem_U_iff x x).2 (Or.inl ⟨x, le_refl _, heq.symm⟩)
    · have hlt : x < b x := by omega
      cases hx' : x with
      | zero => omega
      | succ k =>
        rw [hx'] at hlt
        rw [b_succ k] at hlt
        have hm := lt_leastNew_mem (U k) (by omega) hlt
        rw [U_succ, Finset.mem_insert, Finset.mem_insert]
        right; right; exact hm
  rw [mem_U_iff] at hmem
  rcases hmem with ⟨j, _, hbj⟩ | ⟨i, _, hai⟩
  · right; exact ⟨j, hbj⟩
  · left; exact ⟨i, hai⟩

/-- For every `m`, `a m - 1 = b n` and `a m + 1 = b (n + 1)` where `n = a m - m - 2`. -/
private lemma b_around_a (m : ℕ) :
    m + 2 ≤ a m ∧ b (a m - m - 2) = a m - 1 ∧ b (a m - m - 2 + 1) = a m + 1 := by
  have ham_ge : 7 ≤ a m := by
    have := a_strictMono.monotone (Nat.zero_le m)
    rw [a_zero] at this; exact this
  -- First show a m - 1 is not in range a
  have hnot_a_minus : ∀ i, a i ≠ a m - 1 := by
    intro i hi
    by_cases him : i < m
    · have h1 := a_strictMono.monotone (show i + 1 ≤ m by omega)
      have h2 := a_step i
      omega
    · by_cases hmi : m < i
      · have h1 := a_strictMono.monotone (show m + 1 ≤ i by omega)
        have h2 := a_step m
        omega
      · have heq : i = m := by omega
        rw [heq] at hi
        omega
  have hnot_a_plus : ∀ i, a i ≠ a m + 1 := by
    intro i hi
    by_cases him : i ≤ m
    · have h1 := a_strictMono.monotone him
      omega
    · have h1 := a_strictMono.monotone (show m + 1 ≤ i by omega)
      have h2 := a_step m
      omega
  obtain ⟨n, hbn⟩ : ∃ n, b n = a m - 1 := by
    rcases a_or_b (a m - 1) (by omega) with ⟨i, hi⟩ | h
    · exact absurd hi (hnot_a_minus i)
    · exact h
  -- Count elements of Icc 1 (a m - 1) via partition into a (range m) and b (range (n + 1))
  have hpart : Finset.Icc 1 (a m - 1) =
      (Finset.range m).image a ∪ (Finset.range (n + 1)).image b := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases a_or_b x hx1 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · left; refine ⟨i, ?_, rfl⟩
        by_contra hge
        push Not at hge
        have := a_strictMono.monotone hge
        omega
      · right; refine ⟨j, ?_, rfl⟩
        by_contra hge
        push Not at hge
        have := b_strictMono (show n < j by omega)
        omega
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · have h1 := a_strictMono.monotone (Nat.zero_le i)
        have h2 := a_strictMono hi
        rw [a_zero] at h1
        omega
      · have h1 := b_pos j
        have h2 := b_strictMono.monotone (show j ≤ n by omega)
        omega
  have hdisj : Disjoint ((Finset.range m).image a) ((Finset.range (n + 1)).image b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    obtain ⟨i, _, rfl⟩ := hx1
    obtain ⟨j, _, heq⟩ := hx2
    exact a_disjoint_b i j heq.symm
  have hcard := congrArg Finset.card hpart
  rw [Nat.card_Icc, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ a_strictMono.injective,
      Finset.card_image_of_injective _ b_strictMono.injective,
      Finset.card_range, Finset.card_range] at hcard
  have hbn1 : b (n + 1) = a m + 1 := by
    have hstep := b_step n
    have hne : b (n + 1) ≠ a m := fun h => a_disjoint_b m (n + 1) h.symm
    omega
  have hn_eq : n = a m - m - 2 := by omega
  subst hn_eq
  exact ⟨by omega, hbn, hbn1⟩

private noncomputable def e (n : ℕ) : ℤ := (3 : ℤ) * (b n : ℤ) - (4 : ℤ) * (n : ℤ)

private noncomputable def d (n : ℕ) : ℤ := (b (n + 1) : ℤ) - (b n : ℤ)

private lemma d_bounds (n : ℕ) : d n = 1 ∨ d n = 2 := by
  have := b_step n
  unfold d
  omega

private lemma e_step (n : ℕ) : e (n + 1) = e n + (3 : ℤ) * d n - (4 : ℤ) := by
  unfold e d
  push_cast
  ring

private lemma a_sub_Hn (n : ℕ) : (a n : ℤ) - (4 : ℤ) * (n : ℤ) = e n + (4 : ℤ) * d n := by
  have ha := a_eq n
  have hbn := (b_step n).1
  have hle : b n ≤ 4 * b (n + 1) := by omega
  have ha_z : (a n : ℤ) = (4 : ℤ) * (b (n + 1) : ℤ) - (b n : ℤ) := by
    omega
  unfold e d
  linarith

private lemma e_mirror (m : ℕ) :
    e (a m - m - 2) = -e m + 1 - (4 : ℤ) * (d m - 1) ∧
    e (a m - m - 2 + 1) = -e m + (3 : ℤ) - (4 : ℤ) * (d m - 1) := by
  obtain ⟨hle, hbn, hbn1⟩ := b_around_a m
  have ha := a_sub_Hn m
  have h1 : e (a m - m - 2) = -e m + 1 - (4 : ℤ) * (d m - 1) := by
    unfold e at ha ⊢
    rw [hbn]
    have hm1 : 1 ≤ a m := by omega
    have hcast1 : ((a m - 1 : ℕ) : ℤ) = (a m : ℤ) - 1 := by omega
    have hcast2 : ((a m - m - 2 : ℕ) : ℤ) = (a m : ℤ) - (m : ℤ) - 2 := by omega
    rw [hcast1, hcast2]
    linarith
  have h2 : e (a m - m - 2 + 1) = -e m + (3 : ℤ) - (4 : ℤ) * (d m - 1) := by
    have hd : d (a m - m - 2) = 2 := by
      unfold d
      rw [hbn, hbn1]
      have hm1 : 1 ≤ a m := by omega
      omega
    have hst := e_step (a m - m - 2)
    rw [hd, h1] at hst
    linarith
  exact ⟨h1, h2⟩

private lemma e_not_bounded (L U : ℤ) (hL : ∀ n, L ≤ e n) (hU : ∀ n, e n ≤ U) : False := by
  -- Attain maximum of e via Nat.find on gap U - e n
  have hex_max : ∃ gap : ℕ, ∃ m : ℕ, (U - e m) = (gap : ℤ) :=
    ⟨(U - e 0).toNat, 0, by have := hU 0; omega⟩
  classical
  let gMax := Nat.find hex_max
  obtain ⟨mMax, hmMax⟩ := Nat.find_spec hex_max
  have hmax : ∀ n, e n ≤ e mMax := by
    intro n
    by_contra hlt
    push Not at hlt
    have hle := hU n
    have hgap_lt : (U - e n).toNat < gMax := by omega
    exact Nat.find_min hex_max hgap_lt ⟨n, by omega⟩
  -- Attain minimum of e via Nat.find on gap e n - L
  have hex_min : ∃ gap : ℕ, ∃ m : ℕ, (e m - L) = (gap : ℤ) :=
    ⟨(e 0 - L).toNat, 0, by have := hL 0; omega⟩
  let gMin := Nat.find hex_min
  obtain ⟨mMin, hmMin⟩ := Nat.find_spec hex_min
  have hmin : ∀ n, e mMin ≤ e n := by
    intro n
    by_contra hlt
    push Not at hlt
    have hge := hL n
    have hgap_lt : (e n - L).toNat < gMin := by omega
    exact Nat.find_min hex_min hgap_lt ⟨n, by omega⟩
  -- At mMax, d mMax must be 1
  have hd_max : d mMax = 1 := by
    rcases d_bounds mMax with h1 | h2
    · exact h1
    · exfalso
      have hst := e_step mMax
      have hle := hmax (mMax + 1)
      rw [h2] at hst
      omega
  have hsum_le : e mMax + e mMin ≤ 1 := by
    have hmir := (e_mirror mMax).1
    rw [hd_max] at hmir
    have hle := hmin (a mMax - mMax - 2)
    omega
  -- mMin cannot be 0 because e 1 < e 0
  have hmMin_ne : mMin ≠ 0 := by
    intro h0
    subst h0
    have he0 : e 0 = (3 : ℤ) := by unfold e; rw [b_zero]; norm_num
    have he1 : e 1 = (4 : ℤ) - 2 := by unfold e; rw [b_one]; norm_num
    have hle := hmin 1
    omega
  obtain ⟨k, rfl⟩ : ∃ k, mMin = k + 1 := ⟨mMin - 1, by omega⟩
  -- d k must be 1
  have hd_min : d k = 1 := by
    rcases d_bounds k with h1 | h2
    · exact h1
    · exfalso
      have hst := e_step k
      have hle := hmin k
      rw [h2] at hst
      omega
  have hek : e k = e (k + 1) + 1 := by
    have hst := e_step k
    rw [hd_min] at hst
    omega
  have hsum_ge : (4 : ℤ) - 2 ≤ e mMax + e (k + 1) := by
    have hmir := (e_mirror k).2
    rw [hd_min, hek] at hmir
    have hle := hmax (a k - k - 2 + 1)
    omega
  omega

private lemma e_unbounded_below : ∀ M : ℤ, ∃ n : ℕ, e n < M := by
  intro M
  by_contra h
  push Not at h
  have hU : ∀ k : ℕ, e k ≤ 1 - M := by
    intro k
    have hmir := (e_mirror k).1
    have hle := h (a k - k - 2)
    rcases d_bounds k with h1 | h2 <;> omega
  exact e_not_bounded M (1 - M) h hU

private lemma e_unbounded_above : ∀ M : ℤ, ∃ n : ℕ, M < e n := by
  intro M
  by_contra h
  push Not at h
  have hL : ∀ k : ℕ, -M - 1 ≤ e k := by
    intro k
    have hmir := (e_mirror k).2
    have hle := h (a k - k - 2 + 1)
    rcases d_bounds k with h1 | h2 <;> omega
  exact e_not_bounded (-M - 1) M hL h

-- Control checks matching OEIS A329387: 7, 10, 13, 16, 19, 26, 28
private lemma main_proof :
    (∀ M : ℤ, ∃ n : ℕ, (a n : ℤ) - 4 * (n : ℤ) < M) ∧
    (∀ M : ℤ, ∃ n : ℕ, M < (a n : ℤ) - 4 * (n : ℤ)) := by
  constructor
  · intro M
    obtain ⟨n, hn⟩ := e_unbounded_below (M - 2 * (4 : ℤ))
    refine ⟨n, ?_⟩
    have ha := a_sub_Hn n
    rcases d_bounds n with h1 | h2 <;> omega
  · intro M
    obtain ⟨n, hn⟩ := e_unbounded_above (M - (4 : ℤ))
    refine ⟨n, ?_⟩
    have ha := a_sub_Hn n
    rcases d_bounds n with h1 | h2 <;> omega

end OMA.P_oeis_a329387

theorem OMA.solution : type_of% @OMA.S_oeis_a329387.main :=
  OMA.P_oeis_a329387.main_proof
