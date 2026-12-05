import OMAStatements.S_oeis_a297999

-- Proof. With a(0) = 1, a(1) = 2, a(n+2) = 2 b(n+2) + (n+2) - b(n+1), the state is
-- st k = (b k, b (k+1), {a 0, ..., a (k+1)}). Every integer strictly between b k and b (k+1) is an
-- a-value of index <= k, b (k+1) is not, and a (n+1) - a n = 2 D n - D (n-1) + 1 for n >= 2, where
-- D k = b (k+1) - b k. Three consecutive a-values are impossible, which gives D <= 3.
-- So 0 <= a-gap <= 6, and a-gap d at index p + 1 (p >= 1) comes from the pair (D p, D (p+1)) with
-- 2 D (p+1) + 1 - D p = d. A window of D determines the a-values above it and hence the b-gaps
-- strictly between them (der). If a window occurs infinitely often, so do its derived windows,
-- its factors, and one of its three one-letter extensions. The factors 3 3 and 1 1 1 1 1 never
-- occur. A finite search over extensions of the empty window, checked by decide, then shows that
-- every pair needed for d = 0, ..., 6 occurs infinitely often.

namespace P297999

open OMA.S_oeis_a297999

theorem b0 : b 0 = 3 := rfl

theorem b1 : b 1 = 4 := rfl

theorem a0 : a 0 = 1 := rfl

theorem a1 : a 1 = 2 := rfl

theorem a_ss (n : ℕ) : a (n + 2) = 2 * b (n + 2) + (n + 2) - b (n + 1) := rfl

theorem A_mem (k m : ℕ) : m ∈ (st k).2.2 ↔ ∃ i, i < k + 2 ∧ a i = m := by
  induction k generalizing m with
  | zero =>
    show m ∈ ({1, 2} : Finset ℕ) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · left; rfl
      · right; rfl
  | succ k ih =>
    have e : (st (k + 1)).2.2 = insert (a (k + 2)) (st k).2.2 := rfl
    rw [e, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k + 2, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (k + 2) with h | h
      · exact Or.inr ⟨i, h, rfl⟩
      · left
        obtain rfl : i = k + 2 := by omega
        rfl

theorem b_sInf (k : ℕ) :
    b (k + 2) = sInf {m : ℕ | b (k + 1) < m ∧ m ∉ (st k).2.2} := rfl

theorem char (k : ℕ) : b k < b (k + 1) ∧ (∀ i, i < k + 1 → a i ≠ b (k + 1)) ∧
    (∀ m, b k < m → m < b (k + 1) → ∃ i, i < k + 1 ∧ a i = m) := by
  cases k with
  | zero =>
    rw [b0, b1]
    refine ⟨by norm_num, fun i hi => ?_, fun m h1 h2 => by omega⟩
    interval_cases i
    rw [a0]
    norm_num
  | succ k =>
    have hne : {m : ℕ | b (k + 1) < m ∧ m ∉ (st k).2.2}.Nonempty := by
      refine ⟨b (k + 1) + (st k).2.2.sup id + 1, ?_⟩
      simp only [Set.mem_setOf_eq]
      refine ⟨by omega, fun h => ?_⟩
      have := Finset.le_sup (f := id) h
      simp only [id] at this
      omega
    have hmem := Nat.sInf_mem hne
    rw [← b_sInf] at hmem
    simp only [Set.mem_setOf_eq] at hmem
    obtain ⟨h1, h2⟩ := hmem
    refine ⟨h1, fun i hi hai => h2 ((A_mem k _).2 ⟨i, hi, hai⟩), fun m hm1 hm2 => ?_⟩
    have hm : m ∉ {m : ℕ | b (k + 1) < m ∧ m ∉ (st k).2.2} :=
      Nat.notMem_of_lt_sInf (by rw [← b_sInf]; exact hm2)
    by_contra hcon
    apply hm
    simp only [Set.mem_setOf_eq]
    exact ⟨hm1, fun hT => hcon ((A_mem k m).1 hT)⟩

theorem hlt (k : ℕ) : b k < b (k + 1) := (char k).1

theorem hnot (k i : ℕ) (hi : i < k + 1) : a i ≠ b (k + 1) := (char k).2.1 i hi

theorem hcov (k m : ℕ) (h1 : b k < m) (h2 : m < b (k + 1)) : ∃ i, i < k + 1 ∧ a i = m :=
  (char k).2.2 m h1 h2

theorem bmono : StrictMono b := strictMono_nat_of_lt_succ hlt

theorem b_ge (k : ℕ) : k + 3 ≤ b k := by
  induction k with
  | zero => rw [b0]
  | succ k ih => have := hlt k; omega

theorem aZ (n : ℕ) : (a (n + 2) : ℤ) = 2 * b (n + 2) + (n + 2) - b (n + 1) := by
  have : b (n + 1) < b (n + 2) := hlt (n + 1)
  rw [a_ss, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem ltI (k k1 : ℕ) (h : k1 = k + 1) : b k < b k1 := by
  subst h
  exact hlt k

theorem aI (n1 n2 : ℕ) (h : n2 = n1 + 1) (hn : 2 ≤ n2) :
    (a n2 : ℤ) = 2 * b n2 + n2 - b n1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n1 = m + 1 := ⟨n1 - 1, by omega⟩
  subst h
  have e := aZ m
  rw [show m + 2 = m + 1 + 1 from rfl] at e
  push_cast at e ⊢
  linarith

theorem gapI (n1 n2 n3 : ℕ) (h2 : n2 = n1 + 1) (h3 : n3 = n2 + 1) (hn : 2 ≤ n2) :
    (a n3 : ℤ) = a n2 + 2 * (b n3 : ℤ) - 3 * b n2 + b n1 + 1 := by
  have e1 := aI n1 n2 h2 hn
  have e2 := aI n2 n3 h3 (by omega)
  have e3 : (n3 : ℤ) = n2 + 1 := by rw [h3]; push_cast; ring
  rw [e1, e2, e3]
  ring

theorem D3 (k : ℕ) : b (k + 1) ≤ b k + 3 := by
  suffices H : ∀ K, ∀ k ≤ K, b (k + 1) ≤ b k + 3 from H k k le_rfl
  intro K
  induction K with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [b0, b1]
    norm_num
  | succ K ih =>
    intro k hk
    rcases Nat.lt_or_ge k (K + 1) with hk' | hk'
    · exact ih k (by omega)
    obtain rfl : k = K + 1 := by omega
    by_contra hcon
    push_neg at hcon
    have ihI : ∀ k k1, k1 = k + 1 → k ≤ K → b k1 ≤ b k + 3 := by
      intro k k1 e hk
      subst e
      exact ih k hk
    have G1 : ∀ n, 2 ≤ n → n + 1 ≤ K + 1 → a n ≤ a (n + 1) := by
      intro n hn hK
      have g := gapI (n - 1) n (n + 1) (by omega) (by omega) hn
      have d0 := ihI (n - 1) n (by omega) (by omega)
      have d1 := ltI n (n + 1) (by omega)
      have d2 := ltI (n - 1) n (by omega)
      omega
    have G2 : ∀ n, 2 ≤ n → n + 2 ≤ K + 1 → a n + 2 ≤ a (n + 2) := by
      intro n hn hK
      have g1 := gapI (n - 1) n (n + 1) (by omega) (by omega) hn
      have g2 := gapI n (n + 1) (n + 2) (by omega) (by omega) (by omega)
      have d0 := ihI (n - 1) n (by omega) (by omega)
      have d1 := ltI n (n + 1) (by omega)
      have d2 := ltI (n - 1) n (by omega)
      have d3 := ltI (n + 1) (n + 2) (by omega)
      omega
    have G11 : ∀ n, 2 ≤ n → n + 2 ≤ K + 1 → a (n + 1) = a n + 1 →
        a (n + 2) = a (n + 1) + 1 → False := by
      intro n hn hK e1 e2
      have g1 := gapI (n - 1) n (n + 1) (by omega) (by omega) hn
      have g2 := gapI n (n + 1) (n + 2) (by omega) (by omega) (by omega)
      have d0 := ihI (n - 1) n (by omega) (by omega)
      have d1 := ltI n (n + 1) (by omega)
      have d2 := ltI (n - 1) n (by omega)
      have d3 := ltI (n + 1) (n + 2) (by omega)
      omega
    have MR : ∀ p q, 2 ≤ p → p ≤ q → q ≤ K + 1 → a p ≤ a q := by
      intro p q hp hpq
      induction q, hpq using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ q hq ih' =>
        intro hq2
        exact le_trans (ih' (by omega)) (G1 q (by omega) (by omega))
    have hb := b_ge (K + 1)
    obtain ⟨i, hi, hai⟩ := hcov (K + 1) (b (K + 1) + 1) (by omega) (by omega)
    obtain ⟨j, hj, haj⟩ := hcov (K + 1) (b (K + 1) + 2) (by omega) (by omega)
    obtain ⟨l, hl, hal⟩ := hcov (K + 1) (b (K + 1) + 3) (by omega) (by omega)
    have two : ∀ p, 5 ≤ a p → 2 ≤ p := by
      intro p hp
      by_contra hlt2
      interval_cases p
      · rw [a0] at hp; omega
      · rw [a1] at hp; omega
    have hi2 := two i (by omega)
    have hj2 := two j (by omega)
    have hl2 := two l (by omega)
    have hij : i < j := by
      by_contra hc
      have := MR j i hj2 (by omega) (by omega)
      omega
    have hjl : j < l := by
      by_contra hc
      have := MR l j hl2 (by omega) (by omega)
      omega
    have hj' : j = i + 1 := by
      by_contra hc
      have h1 := MR (i + 2) j (by omega) (by omega) (by omega)
      have h2 := G2 i hi2 (by omega)
      omega
    have hl' : l = j + 1 := by
      by_contra hc
      have h1 := MR (j + 2) l (by omega) (by omega) (by omega)
      have h2 := G2 j hj2 (by omega)
      omega
    subst hj' hl'
    have hal' : a (i + 2) = b (K + 1) + 3 := hal
    exact G11 i hi2 (by omega) (by omega) (by omega)

theorem D3I (k k1 : ℕ) (h : k1 = k + 1) : b k1 ≤ b k + 3 := by
  subst h
  exact D3 k

theorem astep (n : ℕ) (hn : 1 ≤ n) : a n ≤ a (n + 1) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · show a 1 ≤ a 2
    have e : a 2 = 2 * b 2 + 2 - b 1 := rfl
    have := ltI 1 2 rfl
    rw [a1, e]
    omega
  · have g := gapI (n - 1) n (n + 1) (by omega) (by omega) hn2
    have d0 := D3I (n - 1) n (by omega)
    have d1 := ltI n (n + 1) (by omega)
    omega

theorem amono (p q : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q) : a p ≤ a q := by
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih => exact le_trans ih (astep q (by omega))

theorem ab (n : ℕ) (hn : 2 ≤ n) : b n + n ≤ a n := by
  have e := aI (n - 1) n (by omega) hn
  have d1 := ltI (n - 1) n (by omega)
  omega

theorem apos (n : ℕ) : 1 ≤ a n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · rw [a0]
    · rw [a1]; norm_num
  · have := ab n h
    omega

theorem idx (M i : ℕ) (h : a M < a i) : M < i := by
  by_contra hle
  push_neg at hle
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have := apos M
    rw [a0] at h
    omega
  · have := amono i M hpos hle
    omega

theorem disj (n j : ℕ) : a n ≠ b j := by
  intro h
  have hbj := b_ge j
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [a0] at h; omega
    · rw [a1] at h; omega
  · rcases j with _ | j
    · have := ab n hn
      have := b_ge n
      rw [b0] at h
      omega
    · rcases Nat.lt_or_ge n (j + 1) with hnj | hnj
      · exact hnot j n hnj h
      · have h1 := ab n hn
        have h2 : b (j + 1) ≤ b n := bmono.monotone (by omega)
        omega


/-- The gaps of b. -/
noncomputable def D (k : ℕ) : ℕ := b (k + 1) - b k

theorem D_eqI (k k1 : ℕ) (h : k1 = k + 1) : b k1 = b k + D k := by
  subst h
  unfold D
  have := hlt k
  omega

theorem D_ge (k : ℕ) : 1 ≤ D k := by
  unfold D
  have := hlt k
  omega

theorem D_le (k : ℕ) : D k ≤ 3 := by
  unfold D
  have := D3 k
  omega

theorem b2 : b 2 = 5 := by
  have h12 : b 1 < b 2 := hlt 1
  rw [b1] at h12
  by_contra hne
  obtain ⟨i, hi, hai⟩ := hcov 1 5 (by rw [b1]; norm_num) (by show 5 < b 2; omega)
  interval_cases i
  · rw [a0] at hai; omega
  · rw [a1] at hai; omega

theorem agap (p : ℕ) (hp : 1 ≤ p) : a (p + 2) = a (p + 1) + (2 * D (p + 1) + 1 - D p) := by
  have g := gapI p (p + 1) (p + 2) rfl rfl (by omega)
  have e1 := D_eqI p (p + 1) rfl
  have e2 := D_eqI (p + 1) (p + 2) rfl
  have h1 := D_le p
  have h2 := D_ge (p + 1)
  omega

theorem agapI (p p1 n1 n2 : ℕ) (h1 : p1 = p + 1) (h2 : n1 = p + 1) (h3 : n2 = p + 2)
    (hp : 1 ≤ p) : a n2 = a n1 + (2 * D p1 + 1 - D p) := by
  subst h1 h2 h3
  exact agap p hp

theorem agap_le6 (n : ℕ) : a (n + 1) ≤ a n + 6 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · show a 1 ≤ a 0 + 6
      rw [a0, a1]
      norm_num
    · show 2 * b 2 + 2 - b 1 ≤ a 1 + 6
      rw [a1, b1, b2]
  · have e := agapI (n - 1) n n (n + 1) (by omega) (by omega) (by omega) (by omega)
    have h1 := D_le n
    have h2 := D_ge (n - 1)
    omega

/-- The window of length L of D starting at p. -/
noncomputable def win (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | L + 1 => D p :: win (p + 1) L

theorem win_len (p L : ℕ) : (win p L).length = L := by
  induction L generalizing p with
  | zero => rfl
  | succ L ih => simp [win, ih]

theorem win_add (p m l : ℕ) : win p (m + l) = win p m ++ win (p + m) l := by
  induction m generalizing p with
  | zero => simp [win]
  | succ m ih =>
    rw [show m + 1 + l = (m + l) + 1 by omega]
    simp only [win, List.cons_append]
    rw [ih (p + 1), show p + 1 + m = p + (m + 1) by omega]

theorem win_rep (q c n : ℕ) (h : ∀ j, j < n → D (q + j) = c) : win q n = List.replicate n c := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [win, List.replicate_succ]
    rw [ih (q + 1) (fun j hj => by rw [show q + 1 + j = q + (j + 1) by omega]; exact h (j + 1) (by omega))]
    have := h 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this]

/-- The a-gaps determined by a window of D. -/
def gl : List ℕ → List ℕ
  | x :: y :: r => (2 * y + 1 - x) :: gl (y :: r)
  | _ => []

/-- The gaps between the b-values strictly inside the a-range, computed from the a-gaps;
`pd` is the distance from the last b-value seen to the current a-value. -/
def dv : Option ℕ → List ℕ → List ℕ
  | _, [] => []
  | pd, g :: r =>
    if g = 0 then dv pd r
    else if g = 1 then dv (pd.map (· + 1)) r
    else pd.elim [] (fun d => [d + 1]) ++ List.replicate (g - 2) 1 ++ dv (some 1) r

/-- The derived window. -/
def der (w : List ℕ) : List ℕ := dv none (gl w)

theorem gl_win (p L : ℕ) :
    gl (win p (L + 2)) = (2 * D (p + 1) + 1 - D p) :: gl (win (p + 1) (L + 1)) := rfl

theorem dv_zero (pd : Option ℕ) (r : List ℕ) : dv pd (0 :: r) = dv pd r := by
  simp [dv]

theorem dv_one_some (d : ℕ) (r : List ℕ) : dv (some d) (1 :: r) = dv (some (d + 1)) r := by
  simp [dv]

theorem dv_one_none (r : List ℕ) : dv none (1 :: r) = dv none r := by
  simp [dv]

theorem dv_big_some (d g : ℕ) (r : List ℕ) (hg : 2 ≤ g) :
    dv (some d) (g :: r) = (d + 1) :: (List.replicate (g - 2) 1 ++ dv (some 1) r) := by
  simp [dv, show g ≠ 0 by omega, show g ≠ 1 by omega]

theorem dv_big_none (g : ℕ) (r : List ℕ) (hg : 2 ≤ g) :
    dv none (g :: r) = List.replicate (g - 2) 1 ++ dv (some 1) r := by
  simp [dv, show g ≠ 0 by omega, show g ≠ 1 by omega]

theorem cover (m : ℕ) (hm : 3 ≤ m) (h : ∀ i, a i ≠ m) : ∃ j, b j = m := by
  have hex : ∃ k, m < b (k + 1) := ⟨m, by have := b_ge (m + 1); omega⟩
  obtain ⟨k0, hk0, hmin⟩ : ∃ k0, m < b (k0 + 1) ∧ ∀ k, k < k0 → ¬ m < b (k + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hk0' : b k0 ≤ m := by
    rcases Nat.eq_zero_or_pos k0 with h0 | hpos
    · rw [h0, b0]
      omega
    · have := hmin (k0 - 1) (by omega)
      rw [show k0 - 1 + 1 = k0 by omega] at this
      omega
  rcases Nat.eq_or_lt_of_le hk0' with e | hlt'
  · exact ⟨k0, e⟩
  · obtain ⟨i, -, hi⟩ := hcov k0 m hlt' hk0
    exact absurd hi (h i)

theorem bv (p m : ℕ) (hp : 1 ≤ p) (h1 : a (p + 1) < m) (h2 : m < a (p + 2)) :
    ∃ j, b j = m := by
  have hab := ab (p + 1) (by omega)
  have hbg := b_ge (p + 1)
  apply cover m (by omega)
  intro i hi
  rcases Nat.lt_or_ge i (p + 2) with h | h
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [a0] at hi
      omega
    · have := amono i (p + 1) hpos (by omega)
      omega
  · have := amono (p + 2) i (by omega) h
    omega

theorem nextb (k v : ℕ) (h1 : b k < v) (hv : ∃ j, b j = v)
    (h2 : ∀ m, b k < m → m < v → ∀ j, b j ≠ m) : b (k + 1) = v := by
  obtain ⟨i, rfl⟩ := hv
  have hki : k < i := bmono.lt_iff_lt.1 h1
  have := bmono.monotone (show k + 1 ≤ i by omega)
  by_contra hne
  exact h2 (b (k + 1)) (hlt k) (by omega) (k + 1) rfl

theorem consec (k u g : ℕ) (hk : b k = u) (h : ∀ j, j ≤ g → ∃ i, b i = u + j) :
    ∀ j, j ≤ g → b (k + j) = u + j := by
  intro j
  induction j with
  | zero => intro _; simpa using hk
  | succ j ih =>
    intro hj
    have e := ih (by omega)
    rw [← Nat.add_assoc]
    apply nextb (k + j) (u + (j + 1)) (by omega) (h (j + 1) hj)
    intro m hm1 hm2 i hi
    omega

/-- The run of b-values between a (p+1) and a (p+2), starting at the b-index k. -/
theorem run (p k g : ℕ) (hp : 1 ≤ p) (hg : a (p + 2) = a (p + 1) + g) (hg2 : 2 ≤ g)
    (hk : b k = a (p + 1) + 1) :
    (∀ j, j ≤ g - 2 → b (k + j) = a (p + 1) + 1 + j) ∧
      win k (g - 2) = List.replicate (g - 2) 1 := by
  have hc := consec k (a (p + 1) + 1) (g - 2) hk (fun j hj => bv p _ hp (by omega) (by omega))
  refine ⟨hc, win_rep k 1 (g - 2) (fun j hj => ?_)⟩
  have e1 := hc j (by omega)
  have e2 := hc (j + 1) (by omega)
  have e3 := D_eqI (k + j) (k + (j + 1)) (by omega)
  omega

theorem DVs (L : ℕ) : ∀ p d k, 1 ≤ p → b k + d = a (p + 1) →
    (∀ m, b k < m → m ≤ a (p + 1) → ∀ j, b j ≠ m) →
    dv (some d) (gl (win p (L + 1))) = win k (dv (some d) (gl (win p (L + 1)))).length := by
  induction L with
  | zero => intro p d k _ _ _; rfl
  | succ L ih =>
    intro p d k hp hk hno
    rw [gl_win]
    have hg := agap p hp
    generalize 2 * D (p + 1) + 1 - D p = g at hg ⊢
    have e3 : p + 1 + 1 = p + 2 := rfl
    rcases Nat.lt_or_ge g 2 with hg2 | hg2
    · interval_cases g
      · rw [dv_zero]
        apply ih (p + 1) d k (by omega)
        · rw [e3]; omega
        · intro m hm1 hm2
          rw [e3] at hm2
          exact hno m hm1 (by omega)
      · rw [dv_one_some]
        apply ih (p + 1) (d + 1) k (by omega)
        · rw [e3]; omega
        · intro m hm1 hm2 j hj
          rw [e3] at hm2
          rcases Nat.lt_or_ge m (a (p + 1) + 1) with h | h
          · exact hno m hm1 (by omega) j hj
          · exact disj (p + 2) j (by omega)
    · rw [dv_big_some d g _ hg2]
      have hb1 : b (k + 1) = a (p + 1) + 1 :=
        nextb k _ (by omega) (bv p _ hp (by omega) (by omega)) (fun m h1 h2 => hno m h1 (by omega))
      obtain ⟨hr1, hr2⟩ := run p (k + 1) g hp hg hg2 hb1
      have hlast := hr1 (g - 2) le_rfl
      have hR := ih (p + 1) 1 (k + 1 + (g - 2)) (by omega) (by rw [e3]; omega) (by
        intro m hm1 hm2 j hj
        rw [e3] at hm2
        exact disj (p + 2) j (by omega))
      have hDk : D k = d + 1 := by
        have := D_eqI k (k + 1) rfl
        omega
      simp only [List.length_cons, List.length_append, List.length_replicate]
      rw [show g - 2 + (dv (some 1) (gl (win (p + 1) (L + 1)))).length + 1 =
        ((g - 2) + (dv (some 1) (gl (win (p + 1) (L + 1)))).length) + 1 by omega]
      show (d + 1) :: (List.replicate (g - 2) 1 ++ dv (some 1) (gl (win (p + 1) (L + 1)))) =
        D k :: win (k + 1) ((g - 2) + (dv (some 1) (gl (win (p + 1) (L + 1)))).length)
      rw [win_add (k + 1) (g - 2) _, hr2, ← hR, hDk]

theorem DVn (L : ℕ) : ∀ p, 1 ≤ p → ∃ k, p < k ∧
    dv none (gl (win p (L + 1))) = win k (dv none (gl (win p (L + 1)))).length := by
  induction L with
  | zero => intro p _; exact ⟨p + 1, by omega, rfl⟩
  | succ L ih =>
    intro p hp
    rw [gl_win]
    have hg := agap p hp
    generalize 2 * D (p + 1) + 1 - D p = g at hg ⊢
    have e3 : p + 1 + 1 = p + 2 := rfl
    rcases Nat.lt_or_ge g 2 with hg2 | hg2
    · interval_cases g
      · rw [dv_zero]
        obtain ⟨k, hk, e⟩ := ih (p + 1) (by omega)
        exact ⟨k, by omega, e⟩
      · rw [dv_one_none]
        obtain ⟨k, hk, e⟩ := ih (p + 1) (by omega)
        exact ⟨k, by omega, e⟩
    · rw [dv_big_none g _ hg2]
      obtain ⟨k0, hk0⟩ := bv p (a (p + 1) + 1) hp (by omega) (by omega)
      have hk0p : p < k0 := by
        have h1 := ab (p + 1) (by omega)
        by_contra hc
        have := bmono.monotone (show k0 ≤ p + 1 by omega)
        omega
      obtain ⟨hr1, hr2⟩ := run p k0 g hp hg hg2 hk0
      have hlast := hr1 (g - 2) le_rfl
      have hR := DVs L (p + 1) 1 (k0 + (g - 2)) (by omega) (by rw [e3]; omega) (by
        intro m hm1 hm2 j hj
        rw [e3] at hm2
        exact disj (p + 2) j (by omega))
      refine ⟨k0, hk0p, ?_⟩
      simp only [List.length_append, List.length_replicate]
      rw [win_add k0 (g - 2) _, hr2, ← hR]

theorem DC (p L : ℕ) (hp : 1 ≤ p) :
    ∃ k, p < k ∧ der (win p L) = win k (der (win p L)).length := by
  cases L with
  | zero => exact ⟨p + 1, by omega, rfl⟩
  | succ L => exact DVn L p hp

/-- The pattern P occurs at arbitrarily large positions. -/
def Occ (P : List ℕ) : Prop := ∀ N, ∃ p, N ≤ p ∧ win p P.length = P

theorem Occ_nil : Occ [] := fun N => ⟨N, le_rfl, rfl⟩

theorem Occ_der (P : List ℕ) (h : Occ P) : Occ (der P) := by
  intro N
  obtain ⟨p, hp, e⟩ := h (N + 1)
  obtain ⟨k, hk, e2⟩ := DC p P.length (by omega)
  rw [e] at e2
  exact ⟨k, by omega, e2.symm⟩

theorem Occ_infix (u v : List ℕ) (h : Occ u) (hv : v <:+: u) : Occ v := by
  obtain ⟨s, t, rfl⟩ := hv
  intro N
  obtain ⟨p, hp, e⟩ := h N
  refine ⟨p + s.length, by omega, ?_⟩
  rw [List.length_append, List.length_append, win_add p (s.length + v.length) t.length,
    win_add p s.length v.length] at e
  have h1 := (List.append_inj e (by simp [win_len])).1
  exact (List.append_inj h1 (by simp [win_len])).2

theorem Occ_ext (P : List ℕ) (h : Occ P) : Occ (P ++ [1]) ∨ Occ (P ++ [2]) ∨ Occ (P ++ [3]) := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  simp only [Occ, not_forall, not_exists, not_and] at h1 h2 h3
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  obtain ⟨N3, hN3⟩ := h3
  obtain ⟨p, hp, e⟩ := h (N1 + N2 + N3)
  have hw : ∀ x, D (p + P.length) = x → win p (P ++ [x]).length = P ++ [x] := by
    intro x hx
    rw [List.length_append, win_add, e, ← hx]
    rfl
  have hd1 := D_ge (p + P.length)
  have hd3 := D_le (p + P.length)
  rcases (show D (p + P.length) = 1 ∨ D (p + P.length) = 2 ∨ D (p + P.length) = 3 by omega)
    with hx | hx | hx
  · exact hN1 p (by omega) (hw 1 hx)
  · exact hN2 p (by omega) (hw 2 hx)
  · exact hN3 p (by omega) (hw 3 hx)

theorem no33 (p : ℕ) (h1 : D p = 3) (h2 : D (p + 1) = 3) : False := by
  have e1 := D_eqI p (p + 1) rfl
  have e2 := D_eqI (p + 1) (p + 1 + 1) rfl
  have hbp := b_ge p
  obtain ⟨i, -, hi⟩ := hcov p (b p + 1) (by omega) (by omega)
  obtain ⟨i', -, hi'⟩ := hcov p (b p + 2) (by omega) (by omega)
  obtain ⟨l, -, hl⟩ := hcov (p + 1) (b p + 4) (by omega) (by omega)
  obtain ⟨m, -, hm⟩ := hcov (p + 1) (b p + 5) (by omega) (by omega)
  have hi2 : 2 ≤ i := by
    by_contra hc
    interval_cases i
    · rw [a0] at hi; omega
    · rw [a1] at hi; omega
  obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
  have g0 := agapI q (q + 1) (q + 1) (q + 2) rfl rfl rfl (by omega)
  have g1 := agapI (q + 1) (q + 2) (q + 2) (q + 3) rfl rfl rfl (by omega)
  have g2 := agapI (q + 2) (q + 3) (q + 3) (q + 4) rfl rfl rfl (by omega)
  have d0 := D_ge q
  have d1 := D_le q
  have d2 := D_ge (q + 1)
  have d3 := D_le (q + 1)
  have d4 := D_ge (q + 2)
  have d5 := D_le (q + 2)
  have d6 := D_ge (q + 3)
  have d7 := D_le (q + 3)
  have hb3 := disj (q + 2) (p + 1)
  have hb4 := disj (q + 3) (p + 1)
  have hi'3 : q + 2 ≤ i' := by
    have := idx (q + 1) i' (by omega)
    omega
  have hm3 := amono (q + 2) i' (by omega) hi'3
  have e3 : a (q + 2) = b p + 2 := by
    rcases Nat.eq_or_lt_of_le hi'3 with h | h
    · subst h
      omega
    · have := amono (q + 3) i' (by omega) h
      omega
  have hl4 : q + 3 ≤ l := by
    have := idx (q + 2) l (by omega)
    omega
  have hl5 := amono (q + 3) l (by omega) hl4
  have e4 : a (q + 3) = b p + 4 := by omega
  have hm5 : q + 4 ≤ m := by
    have := idx (q + 3) m (by omega)
    omega
  have := amono (q + 4) m (by omega) hm5
  omega

theorem no1s (p : ℕ) (h0 : D p = 1) (h1 : D (p + 1) = 1) (h2 : D (p + 2) = 1)
    (h3 : D (p + 3) = 1) (h4 : D (p + 4) = 1) : False := by
  have e0 := D_eqI p (p + 1) rfl
  have e1 := D_eqI (p + 1) (p + 2) rfl
  have e2 := D_eqI (p + 2) (p + 3) rfl
  have e3 := D_eqI (p + 3) (p + 4) rfl
  have e4 := D_eqI (p + 4) (p + 5) rfl
  have hbp := b_ge p
  have hex : ∃ m, b p ≤ a m := ⟨b p, by have := ab (b p) (by omega); have := b_ge (b p); omega⟩
  obtain ⟨m0, hm0, hmin⟩ : ∃ m0, b p ≤ a m0 ∧ ∀ m, m < m0 → ¬ b p ≤ a m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hpos : 1 ≤ m0 := by
    by_contra hc
    have : m0 = 0 := by omega
    rw [this, a0] at hm0
    omega
  have hlow := hmin (m0 - 1) (by omega)
  have hle := agap_le6 (m0 - 1)
  rw [show m0 - 1 + 1 = m0 by omega] at hle
  have n0 := disj m0 p
  have n1 := disj m0 (p + 1)
  have n2 := disj m0 (p + 2)
  have n3 := disj m0 (p + 3)
  have n4 := disj m0 (p + 4)
  have n5 := disj m0 (p + 5)
  omega

theorem Occ_forb (P : List ℕ) (h : Occ P) : ¬ ([3, 3] <:+: P) ∧ ¬ ([1, 1, 1, 1, 1] <:+: P) := by
  constructor
  · intro hi
    obtain ⟨p, -, e⟩ := Occ_infix P _ h hi 0
    have e' : [D p, D (p + 1)] = [3, 3] := e
    simp only [List.cons.injEq] at e'
    exact no33 p e'.1 e'.2.1
  · intro hi
    obtain ⟨p, -, e⟩ := Occ_infix P _ h hi 0
    have e' : [D p, D (p + 1), D (p + 1 + 1), D (p + 1 + 1 + 1), D (p + 1 + 1 + 1 + 1)] =
        [1, 1, 1, 1, 1] := e
    simp only [List.cons.injEq] at e'
    exact no1s p e'.1 e'.2.1 e'.2.2.1 e'.2.2.2.1 e'.2.2.2.2.1

/-- Does the pair x, y occur in the list? -/
def hasPair (x y : ℕ) : List ℕ → Bool
  | u :: v :: r => (u == x && v == y) || hasPair x y (v :: r)
  | _ => false

/-- Do five consecutive 1 occur in the list? -/
def has1s : List ℕ → Bool
  | u1 :: u2 :: u3 :: u4 :: u5 :: r =>
      (u1 == 1 && u2 == 1 && u3 == 1 && u4 == 1 && u5 == 1) || has1s (u2 :: u3 :: u4 :: u5 :: r)
  | _ => false

theorem hasPair_sound (x y : ℕ) : ∀ P, hasPair x y P = true → [x, y] <:+: P
  | u :: v :: r, h => by
    simp only [hasPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨[], r, rfl⟩
    · exact (hasPair_sound x y (v :: r) h).trans (List.suffix_cons u _).isInfix
  | [], h => by simp [hasPair] at h
  | [_], h => by simp [hasPair] at h

theorem has1s_sound : ∀ P, has1s P = true → [1, 1, 1, 1, 1] <:+: P
  | u1 :: u2 :: u3 :: u4 :: u5 :: r, h => by
    simp only [has1s, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ | h
    · exact ⟨[], r, rfl⟩
    · exact (has1s_sound (u2 :: u3 :: u4 :: u5 :: r) h).trans (List.suffix_cons u1 _).isInfix
  | [], h => by simp [has1s] at h
  | [_], h => by simp [has1s] at h
  | [_, _], h => by simp [has1s] at h
  | [_, _, _], h => by simp [has1s] at h
  | [_, _, _, _], h => by simp [has1s] at h

/-- Forbidden factors. -/
def forb (P : List ℕ) : Bool := hasPair 3 3 P || has1s P

/-- The pair x, y occurs in one of the first j derived windows of P. -/
def reachT (x y : ℕ) : ℕ → List ℕ → Bool
  | 0, P => hasPair x y P
  | j + 1, P => hasPair x y P || reachT x y j (der P)

/-- Search tree over right extensions of P. -/
def good (x y J : ℕ) : ℕ → List ℕ → Bool
  | 0, P => forb P || reachT x y J P
  | f + 1, P => forb P || reachT x y J P ||
      (good x y J f (P ++ [1]) && good x y J f (P ++ [2]) && good x y J f (P ++ [3]))

theorem forb_sound (P : List ℕ) (h : Occ P) (hf : forb P = true) : False := by
  simp only [forb, Bool.or_eq_true] at hf
  rcases hf with hf | hf
  · exact (Occ_forb P h).1 (hasPair_sound 3 3 P hf)
  · exact (Occ_forb P h).2 (has1s_sound P hf)

theorem reach_sound (x y : ℕ) : ∀ j P, Occ P → reachT x y j P = true → Occ [x, y] := by
  intro j
  induction j with
  | zero =>
    intro P hP h
    simp only [reachT] at h
    exact Occ_infix P _ hP (hasPair_sound x y P h)
  | succ j ih =>
    intro P hP h
    simp only [reachT, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Occ_infix P _ hP (hasPair_sound x y P h)
    · exact ih (der P) (Occ_der P hP) h

theorem good_sound (x y J : ℕ) : ∀ f P, Occ P → good x y J f P = true → Occ [x, y] := by
  intro f
  induction f with
  | zero =>
    intro P hP h
    simp only [good, Bool.or_eq_true] at h
    rcases h with h | h
    · exact (forb_sound P hP h).elim
    · exact reach_sound x y J P hP h
  | succ f ih =>
    intro P hP h
    simp only [good, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨⟨h1, h2⟩, h3⟩
    · exact (forb_sound P hP h).elim
    · exact reach_sound x y J P hP h
    · rcases Occ_ext P hP with e | e | e
      · exact ih _ e h1
      · exact ih _ e h2
      · exact ih _ e h3

theorem pairIO (x y J f : ℕ) (h : good x y J f [] = true) :
    ∀ N, ∃ p, N ≤ p ∧ 1 ≤ p ∧ a (p + 2) = a (p + 1) + (2 * y + 1 - x) := by
  intro N
  obtain ⟨p, hp, e⟩ := good_sound x y J f [] Occ_nil h (N + 1)
  have e' : [D p, D (p + 1)] = [x, y] := e
  simp only [List.cons.injEq] at e'
  refine ⟨p, by omega, by omega, ?_⟩
  rw [agap p (by omega), e'.1, e'.2.1]

theorem g0 : good 3 1 7 8 [] = true := by decide +kernel
theorem g1 : good 2 1 2 6 [] = true := by decide +kernel
theorem g2 : good 1 1 2 5 [] = true := by decide +kernel
theorem g3 : good 2 2 4 7 [] = true := by decide +kernel
theorem g4 : good 1 2 3 7 [] = true := by decide +kernel
theorem g5 : good 2 3 7 9 [] = true := by decide +kernel
theorem g6 : good 1 3 3 8 [] = true := by decide +kernel

end P297999

open OMA.S_oeis_a297999 in
theorem OMA.solution : type_of% @OMA.S_oeis_a297999.main := by
  refine ⟨fun k hk => ?_, fun d hd => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    refine ⟨?_, P297999.agap_le6 k⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · show a 0 ≤ a 1
      rw [P297999.a0, P297999.a1]
      norm_num
    · exact P297999.astep k hk1
  · have key : ∀ N, ∃ p, N ≤ p ∧ 1 ≤ p ∧ a (p + 2) = a (p + 1) + d := by
      simp only [Finset.mem_range] at hd
      interval_cases d
      · exact P297999.pairIO 3 1 7 8 P297999.g0
      · exact P297999.pairIO 2 1 2 6 P297999.g1
      · exact P297999.pairIO 1 1 2 5 P297999.g2
      · exact P297999.pairIO 2 2 4 7 P297999.g3
      · exact P297999.pairIO 1 2 3 7 P297999.g4
      · exact P297999.pairIO 2 3 7 9 P297999.g5
      · exact P297999.pairIO 1 3 3 8 P297999.g6
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨p, hp, -, e⟩ := key N
    refine ⟨p + 2, ?_, by omega⟩
    simp only [Set.mem_setOf_eq]
    exact ⟨by omega, by simpa using e⟩
