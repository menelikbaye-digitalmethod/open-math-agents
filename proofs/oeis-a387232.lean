import OMAStatements.S_oeis_a387232

namespace UpDownProof

open OMA.S_oeis_a387232

theorem cop_lt_prime {x p : ℕ} (hp : p.Prime) (h0 : 0 < x) (hx : x < p) : Nat.Coprime x p :=
  Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt h0 hx))

/-- A prefix of length `J` satisfying all the conditions that only involve indices below `J`. -/
def LocalValid (pre : ℕ → ℕ) (J : ℕ) : Prop :=
  (∀ i, i < J → 0 < pre i) ∧
  (∀ i i', i < J → i' < J → pre i = pre i' → i = i') ∧
  (∀ i, 2 * i + 1 < J → pre (2 * i) < pre (2 * i + 1)) ∧
  (∀ i, 2 * i + 2 < J → pre (2 * i + 2) < pre (2 * i + 1)) ∧
  (∀ n, n + 1 < J → Nat.Coprime (pre n) (pre (n + 1)))

/-- Primes used to continue a prefix: each at least two more than the previous one. -/
noncomputable def qseq (M : ℕ) : ℕ → ℕ
  | 0 => Classical.choose (Nat.exists_infinite_primes (M + 3))
  | (t + 1) => Classical.choose (Nat.exists_infinite_primes (qseq M t + 2))

theorem q_prime (M t : ℕ) : (qseq M t).Prime := by
  cases t with
  | zero => exact (Classical.choose_spec (Nat.exists_infinite_primes (M + 3))).2
  | succ t => exact (Classical.choose_spec (Nat.exists_infinite_primes (qseq M t + 2))).2

theorem q_zero (M : ℕ) : M + 3 ≤ qseq M 0 :=
  (Classical.choose_spec (Nat.exists_infinite_primes (M + 3))).1

theorem q_succ (M t : ℕ) : qseq M t + 2 ≤ qseq M (t + 1) :=
  (Classical.choose_spec (Nat.exists_infinite_primes (qseq M t + 2))).1

theorem q_ge (M t : ℕ) : M + 3 ≤ qseq M t := by
  induction t with
  | zero => exact q_zero M
  | succ t ih => have := q_succ M t; omega

theorem q_lt (M : ℕ) {t s : ℕ} (h : t < s) : qseq M t + 2 ≤ qseq M s := by
  induction s with
  | zero => omega
  | succ s ih =>
    have h1 := q_succ M s
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h2 | h2
    · have := ih h2
      omega
    · subst h2
      exact h1

/-- Every odd-length locally valid prefix extends to a valid sequence. -/
theorem ext_valid (pre : ℕ → ℕ) (J : ℕ) (hJ : J % 2 = 1) (hpre : LocalValid pre J) :
    ∃ b, Valid b ∧ ∀ i, i < J → b i = pre i := by
  obtain ⟨hpos, hinj, hpk, hvl, hcop⟩ := hpre
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ i ∈ Finset.range J, pre i := ⟨_, rfl⟩
  have hle : ∀ i, i < J → pre i ≤ M := by
    intro i hi
    rw [hM]
    exact Finset.single_le_sum (f := fun t => pre t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hi)
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun n => if n < J then pre n else
      if (n - J) % 2 = 0 then qseq M ((n - J) / 2) else qseq M ((n - J) / 2) - 1 := ⟨_, rfl⟩
  have b_lt : ∀ n, n < J → b n = pre n := by
    intro n hn
    rw [hb]
    simp only
    rw [if_pos hn]
  have b_even : ∀ t, b (J + 2 * t) = qseq M t := by
    intro t
    rw [hb]
    simp only
    rw [if_neg (by omega)]
    have e1 : J + 2 * t - J = 2 * t := by omega
    rw [e1, if_pos (by omega)]
    congr 1
    omega
  have b_odd : ∀ t, b (J + 2 * t + 1) = qseq M t - 1 := by
    intro t
    rw [hb]
    simp only
    rw [if_neg (by omega)]
    have e1 : J + 2 * t + 1 - J = 2 * t + 1 := by omega
    rw [e1, if_neg (by omega)]
    congr 2
    omega
  have decomp : ∀ n, J ≤ n → (∃ t, n = J + 2 * t) ∨ (∃ t, n = J + 2 * t + 1) := by
    intro n hn
    rcases Nat.even_or_odd' (n - J) with ⟨t, ht | ht⟩
    · exact Or.inl ⟨t, by omega⟩
    · exact Or.inr ⟨t, by omega⟩
  -- values beyond the prefix are large
  have big : ∀ n, J ≤ n → M + 2 ≤ b n := by
    intro n hn
    rcases decomp n hn with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [b_even]
      have := q_ge M t
      omega
    · rw [b_odd]
      have := q_ge M t
      omega
  -- distinctness beyond the prefix
  have ne_tail : ∀ n n', J ≤ n → n < n' → b n ≠ b n' := by
    intro n n' hn hlt
    rcases decomp n hn with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
      rcases decomp n' (by omega) with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [b_even, b_even]
      have := q_lt M (show t < s by omega)
      omega
    · rw [b_even, b_odd]
      have h3 := q_ge M t
      rcases Nat.lt_or_ge t s with h1 | h1
      · have := q_lt M h1
        omega
      · have h2 : t = s := by omega
        subst h2
        omega
    · rw [b_odd, b_even]
      have := q_lt M (show t < s by omega)
      omega
    · rw [b_odd, b_odd]
      have := q_lt M (show t < s by omega)
      have := q_ge M t
      omega
  refine ⟨b, ⟨?_, ?_, ?_, ?_⟩, b_lt⟩
  · intro n
    rcases Nat.lt_or_ge n J with h | h
    · rw [b_lt n h]
      exact hpos n h
    · have := big n h
      omega
  · intro n n' h
    by_contra hne
    have key : ∀ x y, x < y → b x = b y → False := by
      intro x y hxy hxyb
      rcases Nat.lt_or_ge y J with hy | hy
      · rw [b_lt x (by omega), b_lt y hy] at hxyb
        have := hinj x y (by omega) hy hxyb
        omega
      · rcases Nat.lt_or_ge x J with hx | hx
        · have h1 := big y hy
          rw [b_lt x hx] at hxyb
          have h2 := hle x hx
          omega
        · exact ne_tail x y hx hxy hxyb
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact key n n' h1 h
    · exact key n' n h1 h.symm
  · intro i
    rcases Nat.lt_or_ge (2 * i + 1) J with h | h
    · have h2 : 2 * i + 2 < J := by omega
      rw [b_lt _ h, b_lt _ h2, b_lt (2 * i) (by omega)]
      exact ⟨hpk i h, hvl i h2⟩
    · obtain ⟨t, ht⟩ : ∃ t, 2 * i + 1 = J + 2 * t := ⟨(2 * i + 1 - J) / 2, by omega⟩
      have e2 : 2 * i + 2 = J + 2 * t + 1 := by omega
      rw [ht, e2, b_even, b_odd]
      have hq := q_ge M t
      refine ⟨?_, by omega⟩
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0
        have e3 : 2 * i = J - 1 := by omega
        rw [e3, b_lt _ (by omega)]
        have := hle (J - 1) (by omega)
        omega
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        have e3 : 2 * i = J + 2 * s + 1 := by omega
        rw [e3, b_odd]
        have := q_succ M s
        omega
  · intro n
    rcases Nat.lt_or_ge (n + 1) J with h | h
    · rw [b_lt _ h, b_lt n (by omega)]
      exact hcop n h
    · rcases Nat.lt_or_ge n J with h1 | h1
      · have e : n + 1 = J + 2 * 0 := by omega
        rw [e, b_even, b_lt n h1]
        have := hle n h1
        have := q_zero M
        exact cop_lt_prime (q_prime M 0) (hpos n h1) (by omega)
      · rcases decomp n h1 with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rw [b_even, b_odd]
          have := q_ge M t
          exact (cop_lt_prime (q_prime M t) (by omega) (by omega)).symm
        · have e : J + 2 * t + 1 + 1 = J + 2 * (t + 1) := by ring
          rw [e, b_even, b_odd]
          have := q_ge M t
          have := q_succ M t
          exact cop_lt_prime (q_prime M (t + 1)) (by omega) (by omega)

theorem exists_valid_one : ∃ b, Valid b ∧ b 0 = 1 := by
  obtain ⟨b, hb, hag⟩ := ext_valid (fun _ => 1) 1 (by norm_num)
    ⟨fun _ _ => by norm_num, fun i i' hi hi' _ => by omega, fun i hi => by omega,
      fun i hi => by omega, fun n hn => by omega⟩
  exact ⟨b, hb, hag 0 (by norm_num)⟩

/-- Among the valid sequences agreeing with `c` below `n`, one with least value at `n`. -/
theorem step_exists (c : ℕ → ℕ) (hc : Valid c) (n : ℕ) :
    ∃ b, Valid b ∧ (∀ i, i < n → b i = c i) ∧
      ∀ b', Valid b' → (∀ i, i < n → b' i = c i) → b n ≤ b' n := by
  classical
  have hP : ∃ x, ∃ b, Valid b ∧ (∀ i, i < n → b i = c i) ∧ b n = x :=
    ⟨c n, c, hc, fun _ _ => rfl, rfl⟩
  obtain ⟨b, hb, hag, hbn⟩ := Nat.find_spec hP
  refine ⟨b, hb, hag, fun b' hb' hag' => ?_⟩
  rw [hbn]
  exact Nat.find_min' hP ⟨b', hb', hag', rfl⟩

noncomputable def gseq (c0 : ℕ → ℕ) (h0 : Valid c0) : ℕ → {b : ℕ → ℕ // Valid b}
  | 0 => ⟨c0, h0⟩
  | (n + 1) => ⟨Classical.choose (step_exists (gseq c0 h0 n).1 (gseq c0 h0 n).2 n),
      (Classical.choose_spec (step_exists (gseq c0 h0 n).1 (gseq c0 h0 n).2 n)).1⟩

theorem exists_lex : ∃ a, LexEarliest a := by
  obtain ⟨c0, h0, _⟩ := exists_valid_one
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℕ, g = fun n => (gseq c0 h0 n).1 := ⟨_, rfl⟩
  have gvalid : ∀ n, Valid (g n) := by
    intro n
    rw [hg]
    exact (gseq c0 h0 n).2
  have gagree : ∀ n i, i < n → g (n + 1) i = g n i := by
    intro n i hi
    rw [hg]
    exact (Classical.choose_spec (step_exists (gseq c0 h0 n).1 (gseq c0 h0 n).2 n)).2.1 i hi
  have gmin : ∀ n b', Valid b' → (∀ i, i < n → b' i = g n i) → g (n + 1) n ≤ b' n := by
    intro n b' hb' hag
    rw [hg]
    rw [hg] at hag
    exact (Classical.choose_spec (step_exists (gseq c0 h0 n).1 (gseq c0 h0 n).2 n)).2.2 b' hb' hag
  have stab : ∀ k n i, i < n → g (n + k) i = g n i := by
    intro k
    induction k with
    | zero => intro n i _; rfl
    | succ k ih =>
      intro n i hi
      have e : n + (k + 1) = (n + k) + 1 := by ring
      rw [e, gagree (n + k) i (by omega)]
      exact ih n i hi
  have hall : ∀ m i, i < m → g m i = g (i + 1) i := by
    intro m i hi
    obtain ⟨k, rfl⟩ : ∃ k, m = (i + 1) + k := ⟨m - (i + 1), by omega⟩
    exact stab k (i + 1) i (by omega)
  refine ⟨fun n => g (n + 1) n, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    exact (gvalid (n + 1)).1 n
  · intro i j hij
    have hij' : g (i + 1) i = g (j + 1) j := hij
    rw [← hall (i + j + 1) i (by omega), ← hall (i + j + 1) j (by omega)] at hij'
    exact (gvalid (i + j + 1)).2.1 hij'
  · intro i
    show g (2 * i + 1) (2 * i) < g (2 * i + 1 + 1) (2 * i + 1) ∧
      g (2 * i + 2 + 1) (2 * i + 2) < g (2 * i + 1 + 1) (2 * i + 1)
    rw [← hall (2 * i + 3) (2 * i) (by omega), ← hall (2 * i + 3) (2 * i + 1) (by omega)]
    exact (gvalid (2 * i + 3)).2.2.1 i
  · intro n
    show Nat.Coprime (g (n + 1) n) (g (n + 1 + 1) (n + 1))
    rw [← hall (n + 2) n (by omega)]
    exact (gvalid (n + 2)).2.2.2 n
  · intro b hb hne
    classical
    have hex : ∃ n, g (n + 1) n ≠ b n := by
      by_contra hcon
      push Not at hcon
      apply hne
      funext n
      exact (hcon n).symm
    have hmin : ∀ i, i < Nat.find hex → g (i + 1) i = b i := by
      intro i hi
      have := Nat.find_min hex hi
      push Not at this
      exact this
    refine ⟨Nat.find hex, hmin, ?_⟩
    have h1 := gmin (Nat.find hex) b hb (by
      intro i hi
      rw [hall (Nat.find hex) i hi]
      exact (hmin i hi).symm)
    have h2 := Nat.find_spec hex
    show g (Nat.find hex + 1) (Nat.find hex) < b (Nat.find hex)
    omega

theorem unbounded (a : ℕ → ℕ) (ha : Function.Injective a) (p : ℕ) : ∃ j, p ≤ a j := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.range (p + 1)).image a ⊆ Finset.range p := by
    intro y hy
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_range.2 (hcon n)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ ha, Finset.card_range, Finset.card_range] at h1
  omega

theorem surj (a : ℕ → ℕ) (hlexa : LexEarliest a) : ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  classical
  obtain ⟨hval, hlex⟩ := hlexa
  obtain ⟨hpos, hinj, hpkvl, hcop⟩ := hval
  by_contra hcon
  push Not at hcon
  have hmiss : ∃ m, 0 < m ∧ ∀ n, a n ≠ m := hcon
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = Nat.find hmiss := ⟨_, rfl⟩
  have hm0pos : 0 < m0 := by rw [hm0]; exact (Nat.find_spec hmiss).1
  have hm0miss : ∀ n, a n ≠ m0 := by rw [hm0]; exact (Nat.find_spec hmiss).2
  have hbelow : ∀ x, 0 < x → x < m0 → ∃ n, a n = x := by
    intro x hx hxm
    by_contra hc
    push Not at hc
    have := Nat.find_min hmiss (m := x) (by rw [← hm0]; exact hxm)
    exact this ⟨hx, hc⟩
  have hL : ∀ k, k ≤ m0 → ∃ L, ∀ x, 0 < x → x < k → ∃ n, n < L ∧ a n = x := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, fun x _ hx => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨L, hL⟩ := ih (by omega)
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact ⟨0, fun x hx hxk => by omega⟩
      · obtain ⟨n, hn⟩ := hbelow k h0 (by omega)
        refine ⟨max L (n + 1), fun x hx hxk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hxk with h1 | h1
        · obtain ⟨n', hn', hx'⟩ := hL x hx h1
          exact ⟨n', lt_of_lt_of_le hn' (le_max_left _ _), hx'⟩
        · subst h1
          exact ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _), hn⟩
  obtain ⟨L, hLs⟩ := hL m0 (le_refl _)
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (m0 + 2 + ∑ i ∈ Finset.range L, a i)
  have hpL : ∀ i, i < L → a i < p := by
    intro i hi
    have := Finset.single_le_sum (f := fun t => a t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hi)
    have h2 : a i ≤ ∑ i ∈ Finset.range L, a i := this
    omega
  have hub := unbounded a hinj p
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.find hub := ⟨_, rfl⟩
  have hjp : p ≤ a j := by rw [hj]; exact Nat.find_spec hub
  have hjmin : ∀ i, i < j → a i < p := by
    intro i hi
    have := Nat.find_min hub (m := i) (by rw [← hj]; exact hi)
    omega
  have hLj : L ≤ j := by
    by_contra hc
    have := hpL j (by omega)
    omega
  -- j is odd
  have hjodd : j % 2 = 1 := by
    by_contra hc
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · obtain ⟨b, hb, hb0⟩ := exists_valid_one
      have hne : b ≠ a := by
        intro h
        rw [h] at hb0
        rw [h0] at hjp
        have := hpp.two_le
        omega
      obtain ⟨n, hn1, hn2⟩ := hlex b hb hne
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · rw [hn0, hb0] at hn2
        have := hpos 0
        omega
      · have := hn1 0 hn0
        rw [hb0] at this
        rw [h0] at hjp
        have := hpp.two_le
        omega
    · obtain ⟨i, hi⟩ : ∃ i, j = 2 * i + 2 := ⟨(j - 2) / 2, by omega⟩
      have h1 := (hpkvl i).2
      have h2 := hjmin (2 * i + 1) (by omega)
      rw [← hi] at h1
      omega
  -- the competing sequence
  obtain ⟨pre, hpre⟩ : ∃ pre : ℕ → ℕ,
      pre = fun i => if i < j then a i else if i = j then p else m0 := ⟨_, rfl⟩
  have pre_lt : ∀ i, i < j → pre i = a i := by
    intro i hi
    rw [hpre]
    simp only
    rw [if_pos hi]
  have pre_j : pre j = p := by
    rw [hpre]
    simp
  have pre_j1 : pre (j + 1) = m0 := by
    rw [hpre]
    simp
  have hjpos : 0 < j := by omega
  have hm0p : m0 < p := by omega
  have hloc : LocalValid pre (j + 2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_ge i j with h | h
      · rw [pre_lt i h]
        exact hpos i
      · rcases Nat.eq_or_lt_of_le h with h1 | h1
        · rw [← h1, pre_j]
          exact hpp.pos
        · have e : i = j + 1 := by omega
          rw [e, pre_j1]
          exact hm0pos
    · have key : ∀ x y, x < y → y < j + 2 → pre x = pre y → False := by
        intro x y hxy hy hxyp
        rcases Nat.lt_or_ge y j with h | h
        · rw [pre_lt x (by omega), pre_lt y h] at hxyp
          have := hinj hxyp
          omega
        · rcases Nat.eq_or_lt_of_le h with h1 | h1
          · rw [← h1, pre_j, pre_lt x (by omega)] at hxyp
            have := hjmin x (by omega)
            omega
          · have e : y = j + 1 := by omega
            rw [e, pre_j1] at hxyp
            rcases Nat.lt_or_ge x j with h2 | h2
            · rw [pre_lt x h2] at hxyp
              exact hm0miss x hxyp
            · have e2 : x = j := by omega
              rw [e2, pre_j] at hxyp
              omega
      intro i i' hi hi' h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h1
      · exact key i i' h1 hi' h
      · exact key i' i h1 hi h.symm
    · intro i hi
      rcases Nat.lt_or_ge (2 * i + 1) j with h | h
      · rw [pre_lt _ h, pre_lt (2 * i) (by omega)]
        exact (hpkvl i).1
      · have e : 2 * i + 1 = j := by omega
        rw [e, pre_j, pre_lt (2 * i) (by omega)]
        exact hjmin (2 * i) (by omega)
    · intro i hi
      rcases Nat.lt_or_ge (2 * i + 2) j with h | h
      · rw [pre_lt _ h, pre_lt (2 * i + 1) (by omega)]
        exact (hpkvl i).2
      · have e : 2 * i + 1 = j := by omega
        have e2 : 2 * i + 2 = j + 1 := by omega
        rw [e2, e, pre_j, pre_j1]
        exact hm0p
    · intro n hn
      rcases Nat.lt_or_ge (n + 1) j with h | h
      · rw [pre_lt _ h, pre_lt n (by omega)]
        exact hcop n
      · rcases Nat.eq_or_lt_of_le h with h1 | h1
        · rw [← h1, pre_j, pre_lt n (by omega)]
          exact cop_lt_prime hpp (hpos n) (hjmin n (by omega))
        · have e : n = j := by omega
          rw [e, pre_j, pre_j1]
          exact (cop_lt_prime hpp hm0pos hm0p).symm
  obtain ⟨b, hb, hag⟩ := ext_valid pre (j + 2) (by omega) hloc
  have hbj : b j = p := by rw [hag j (by omega), pre_j]
  have hbj1 : b (j + 1) = m0 := by rw [hag (j + 1) (by omega), pre_j1]
  have hne : b ≠ a := by
    intro h
    rw [h] at hbj1
    exact hm0miss (j + 1) hbj1
  obtain ⟨n, hn1, hn2⟩ := hlex b hb hne
  rcases Nat.lt_or_ge n j with h | h
  · rw [hag n (by omega), pre_lt n h] at hn2
    omega
  · rcases Nat.eq_or_lt_of_le h with h1 | h1
    · rw [← h1, hbj] at hn2
      omega
    · rcases Nat.eq_or_lt_of_le (show j + 1 ≤ n by omega) with h2 | h2
      · rw [← h2, hbj1] at hn2
        obtain ⟨n', hn', hx'⟩ := hLs (a (j + 1)) (hpos _) hn2
        have := hinj hx'
        omega
      · have := hn1 (j + 1) (by omega)
        rw [hbj1] at this
        exact hm0miss (j + 1) this

end UpDownProof

theorem OMA.solution : type_of% @OMA.S_oeis_a387232.main :=
  ⟨UpDownProof.exists_lex, UpDownProof.surj⟩
