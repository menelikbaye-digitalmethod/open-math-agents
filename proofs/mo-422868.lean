import OMAStatements.S_mo_422868

open OMA.S_mo_422868

namespace OMA.P_mo_422868

theorem wt_zero : wt 0 = 0 := by simp [wt]

theorem wt_rec (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wt]
  · unfold wt
    rw [Nat.digits_def' (by norm_num) hn]
    simp

theorem wt_even (x : ℕ) : wt (2 * x) = wt x := by
  rw [wt_rec]
  have h1 : 2 * x % 2 = 0 := by omega
  have h2 : 2 * x / 2 = x := by omega
  rw [h1, h2]; ring

theorem wt_odd (x : ℕ) : wt (2 * x + 1) = wt x + 1 := by
  rw [wt_rec]
  have h1 : (2 * x + 1) % 2 = 1 := by omega
  have h2 : (2 * x + 1) / 2 = x := by omega
  rw [h1, h2]; ring

theorem wt_two_pow_add (L : ℕ) : ∀ r, r < 2 ^ L → wt (2 ^ L + r) = wt r + 1 := by
  induction L with
  | zero =>
    intro r hr
    have : r = 0 := by simpa using hr
    subst this
    rw [wt_rec]; simp [wt_zero]
  | succ L ih =>
    intro r hr
    rw [pow_succ] at hr ⊢
    rw [wt_rec, wt_rec r]
    have h1 : (2 ^ L * 2 + r) % 2 = r % 2 := by omega
    have h2 : (2 ^ L * 2 + r) / 2 = 2 ^ L + r / 2 := by omega
    rw [h1, h2, ih (r / 2) (by omega)]
    ring

theorem log_two_pow_add (L r : ℕ) (hr : r < 2 ^ L) : Nat.log 2 (2 ^ L + r) = L :=
  Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)

theorem size_half (r : ℕ) (hr : 1 ≤ r) : Nat.size r = Nat.size (r / 2) + 1 := by
  apply le_antisymm
  · rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self (r / 2)
    omega
  · rw [Nat.succ_le_iff, Nat.lt_size]
    rcases Nat.eq_zero_or_pos (r / 2) with h | h
    · rw [h]; simp; omega
    · have hs := Nat.size_pos.2 h
      have h3 : Nat.size (r / 2) - 1 < Nat.size (r / 2) := by omega
      rw [Nat.lt_size] at h3
      have h4 : 2 ^ Nat.size (r / 2) = 2 * 2 ^ (Nat.size (r / 2) - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega

theorem wt_le_size : ∀ r : ℕ, wt r ≤ Nat.size r
  | 0 => by simp [wt_zero]
  | r + 1 => by
    rw [wt_rec, size_half (r + 1) (by omega)]
    have := wt_le_size ((r + 1) / 2)
    omega

/-- g(r) = size(r) + wt(r). -/
def g (r : ℕ) : ℕ := Nat.size r + wt r

theorem g_zero : g 0 = 0 := by simp [g, wt_zero]

theorem g_half (r : ℕ) (hr : 1 ≤ r) : g r = g (r / 2) + 1 + r % 2 := by
  unfold g
  rw [size_half r hr, wt_rec r]
  ring

theorem g_even (x : ℕ) (hx : 1 ≤ x) : g (2 * x) = g x + 1 := by
  rw [g_half (2 * x) (by omega)]
  have h1 : 2 * x % 2 = 0 := by omega
  have h2 : 2 * x / 2 = x := by omega
  rw [h1, h2]

theorem g_odd (x : ℕ) : g (2 * x + 1) = g x + 2 := by
  rw [g_half (2 * x + 1) (by omega)]
  have h1 : (2 * x + 1) % 2 = 1 := by omega
  have h2 : (2 * x + 1) / 2 = x := by omega
  rw [h1, h2]

theorem g_one : g 1 = 2 := by
  have := g_odd 0
  simpa [g_zero] using this

theorem wt_pos (x : ℕ) (hx : 1 ≤ x) : 1 ≤ wt x := by
  have h1 := Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) x
  have : x = 2 ^ Nat.log 2 x + (x - 2 ^ Nat.log 2 x) := by omega
  rw [this, wt_two_pow_add _ _ (by rw [pow_succ] at h2; omega)]
  omega

theorem g_pos (x : ℕ) (hx : 1 ≤ x) : 2 ≤ g x := by
  have h1 := Nat.size_pos.2 (show 0 < x by omega)
  have h2 := wt_pos x hx
  unfold g; omega

theorem g_ge_three (x : ℕ) (hx : 2 ≤ x) : 3 ≤ g x := by
  rw [g_half x (by omega)]
  have := g_pos (x / 2) (by omega)
  omega

theorem g_succ_le : ∀ s : ℕ, 1 ≤ s → g (s + 1) ≤ g s + 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' s
    · rw [g_odd, g_even x (by omega)]
    · rw [show 2 * x + 1 + 1 = 2 * (x + 1) by ring, g_even (x + 1) (by omega), g_odd]
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · rw [g_one, g_zero]
      · have := ih x (by omega) hx
        omega

theorem g_pow_sub_one (n : ℕ) : g (2 ^ n - 1) = 2 * n := by
  induction n with
  | zero => simp [g_zero]
  | succ n ih =>
    have h := Nat.one_le_two_pow (n := n)
    rw [show 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 by rw [pow_succ]; omega, g_odd, ih]
    ring

theorem lt_two_pow_g (s : ℕ) : s < 2 ^ g s :=
  lt_of_lt_of_le (Nat.lt_size_self s) (Nat.pow_le_pow_right (by norm_num) (by unfold g; omega))

theorem T_odd (n j : ℕ) : T (2 * n + 1) (j + 1) = T n j := by
  unfold T
  rw [pow_succ', ← Nat.div_div_eq_div_mul]
  have : (2 * n + 1) / 2 = n := by omega
  rw [this]

theorem T_two_pow_add (L r j : ℕ) (hj : j < L) : T (2 ^ L + r) j = T r j := by
  unfold T
  have h : 2 ^ L = 2 ^ j * (2 * 2 ^ (L - j - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [h, Nat.mul_add_div (by positivity)]
  omega

theorem T_top (L r : ℕ) (hr : r < 2 ^ L) : T (2 ^ L + r) L = 1 := by
  unfold T
  rw [add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hr]

theorem T_log (r : ℕ) (hr : r ≠ 0) : T r (Nat.log 2 r) = 1 := by
  unfold T
  have h1 := Nat.pow_log_le_self 2 hr
  have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) r
  rw [pow_succ] at h2
  have : r / 2 ^ Nat.log 2 r = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [this]

theorem wt_le_of_lt (L r : ℕ) (hr : r < 2 ^ L) : wt r ≤ L :=
  le_trans (wt_le_size r) (Nat.size_le.2 hr)

theorem b_eq (L r : ℕ) (hr : r < 2 ^ L) :
    b (2 ^ L + r) = sInf {m : ℕ | 1 ≤ m ∧ T (2 ^ L + r) (L + m - 1 - wt r) = 1} := by
  have hw := wt_le_of_lt L r hr
  have hl : ell (2 * (2 ^ L + r) + 1) = L + 1 := by
    unfold ell
    rw [show 2 * (2 ^ L + r) + 1 = 2 ^ (L + 1) + (2 * r + 1) by rw [pow_succ]; ring]
    exact log_two_pow_add _ _ (by rw [pow_succ]; omega)
  have hwt : wt (2 * (2 ^ L + r) + 1) = wt r + 2 := by
    rw [wt_odd, wt_two_pow_add L r hr]
  unfold b a
  rw [hl, hwt]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    rw [show L + 1 + m + 1 - (wt r + 2) = (L + m - 1 - wt r) + 1 by omega, T_odd] at h
    exact h
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    rw [show L + 1 + m + 1 - (wt r + 2) = (L + m - 1 - wt r) + 1 by omega, T_odd]
    exact h

theorem cA (L r : ℕ) (hr : r < 2 ^ L) (h : g r ≤ L) : c (2 ^ L + r) = 0 := by
  have hw := wt_le_of_lt L r hr
  have hsz : r < 2 ^ (L - wt r) := Nat.size_le.1 (by unfold g at h; omega)
  have hmem : wt r + 1 ∈ {m : ℕ | 1 ≤ m ∧ T (2 ^ L + r) (L + m - 1 - wt r) = 1} := by
    refine ⟨by omega, ?_⟩
    rw [show L + (wt r + 1) - 1 - wt r = L by omega]
    exact T_top L r hr
  have hinf : sInf {m : ℕ | 1 ≤ m ∧ T (2 ^ L + r) (L + m - 1 - wt r) = 1} = wt r + 1 := by
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨_, hmem⟩
    rintro m ⟨hm, hT⟩
    by_contra hlt
    rw [not_le] at hlt
    rw [T_two_pow_add L r _ (by omega)] at hT
    unfold T at hT
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hsz (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hT
    simp at hT
  unfold c
  rw [b_eq L r hr, hinf, wt_two_pow_add L r hr]
  push_cast; ring

theorem cB (L r : ℕ) (hr : r < 2 ^ L) (h : L < g r) : 0 < c (2 ^ L + r) := by
  have hw := wt_le_of_lt L r hr
  have hr0 : r ≠ 0 := by rintro rfl; rw [g_zero] at h; omega
  have hge : 2 ^ (L - wt r) ≤ r := by
    by_contra hlt
    rw [not_le] at hlt
    have := Nat.size_le.2 hlt
    unfold g at h; omega
  have hj1 : L - wt r ≤ Nat.log 2 r := Nat.le_log_of_pow_le (by norm_num) hge
  have hj2 : Nat.log 2 r < L := Nat.log_lt_of_lt_pow hr0 hr
  have hmem : Nat.log 2 r + 1 + wt r - L ∈
      {m : ℕ | 1 ≤ m ∧ T (2 ^ L + r) (L + m - 1 - wt r) = 1} := by
    refine ⟨by omega, ?_⟩
    rw [show L + (Nat.log 2 r + 1 + wt r - L) - 1 - wt r = Nat.log 2 r by omega,
      T_two_pow_add L r _ hj2]
    exact T_log r hr0
  have hle := Nat.sInf_le hmem
  unfold c
  rw [b_eq L r hr, wt_two_pow_add L r hr]
  push_cast
  omega

theorem arith (L r : ℕ) (hr : r < 2 ^ L) (h1 : 1 ≤ r) :
    (L < g r ∧ g (r - 1) ≤ L ∧ (r + 1 < 2 ^ L → g (r + 1) ≤ L)) ↔
      (L = 1 ∧ r = 1) ∨ ∃ s, 1 ≤ s ∧ r = 4 * s + 3 ∧ L = g s + 3 := by
  constructor
  · rintro ⟨ha, hb, hc⟩
    obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' r
    · exfalso
      have hx : 1 ≤ x := by omega
      by_cases h2 : 2 * x + 1 < 2 ^ L
      · have := hc h2
        rw [g_odd] at this
        rw [g_even x hx] at ha
        omega
      · have hL : L ≠ 0 := by rintro rfl; simp at hr; omega
        have : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
        omega
    · rw [show 2 * x + 1 - 1 = 2 * x by omega] at hb
      rw [g_odd] at ha
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · left
        refine ⟨?_, rfl⟩
        rw [g_zero] at ha
        have hL : L ≠ 0 := by rintro rfl; simp at hr
        omega
      · rw [g_even x hx] at hb
        by_cases h2 : 2 * x + 1 + 1 < 2 ^ L
        · have hc' := hc h2
          obtain ⟨y, rfl | rfl⟩ := Nat.even_or_odd' x
          · rw [show 2 * (2 * y) + 1 + 1 = 2 * (2 * y + 1) by ring, g_even _ (by omega),
              g_odd] at hc'
            rw [g_even y (by omega)] at hb ha
            omega
          · rw [show 2 * (2 * y + 1) + 1 + 1 = 2 * (2 * (y + 1)) by ring, g_even _ (by omega),
              g_even _ (by omega)] at hc'
            rw [g_odd] at hb ha
            rcases Nat.eq_zero_or_pos y with rfl | hy
            · rw [g_one] at hc'
              rw [g_zero] at hb ha
              omega
            · right
              exact ⟨y, hy, by ring, by omega⟩
        · exfalso
          have hr' : 2 * x + 1 = 2 ^ L - 1 := by omega
          have h3 := g_pow_sub_one L
          rw [← hr', g_odd] at h3
          have := g_pos x hx
          omega
  · rintro (⟨rfl, rfl⟩ | ⟨s, hs, rfl, rfl⟩)
    · refine ⟨by rw [g_one]; norm_num, by simp [g_zero], fun h => by norm_num at h⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [show 4 * s + 3 = 2 * (2 * s + 1) + 1 by ring, g_odd, g_odd]; omega
      · rw [show 4 * s + 3 - 1 = 2 * (2 * s + 1) by omega, g_even _ (by omega), g_odd]
      · intro _
        rw [show 4 * s + 3 + 1 = 2 * (2 * (s + 1)) by ring, g_even _ (by omega),
          g_even _ (by omega)]
        have := g_succ_le s hs
        omega

theorem isD_iff (L r : ℕ) (hr : r < 2 ^ L) (hk : 2 ≤ 2 ^ L + r) :
    IsD (2 ^ L + r) ↔ (L = 1 ∧ r = 1) ∨ ∃ s, 1 ≤ s ∧ r = 4 * s + 3 ∧ L = g s + 3 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · constructor
    · rintro ⟨_, h, _, _⟩
      rw [cA L 0 hr (by rw [g_zero]; omega)] at h
      exact absurd h (lt_irrefl 0)
    · rintro (⟨_, h⟩ | ⟨s, _, h, _⟩) <;> omega
  · rw [← arith L r hr hr1]
    have e1 : 2 ^ L + r - 1 = 2 ^ L + (r - 1) := by omega
    have e2 : 2 ^ L + r + 1 = 2 ^ L + (r + 1) := by ring
    unfold IsD
    rw [e1, e2]
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · by_contra h
        rw [not_lt] at h
        rw [cA L r hr h] at h1
        exact lt_irrefl 0 h1
      · by_contra h
        rw [not_le] at h
        have := cB L (r - 1) (by omega) h
        rw [h2] at this
        exact lt_irrefl 0 this
      · intro hr2
        by_contra h
        rw [not_le] at h
        have := cB L (r + 1) hr2 h
        rw [h3] at this
        exact lt_irrefl 0 this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨hk, cB L r hr h1, cA L (r - 1) (by omega) h2, ?_⟩
      by_cases hr2 : r + 1 < 2 ^ L
      · exact cA L (r + 1) hr2 (h3 hr2)
      · have : 2 ^ L + (r + 1) = 2 ^ (L + 1) + 0 := by rw [pow_succ]; omega
        rw [this]
        exact cA (L + 1) 0 (by positivity) (by rw [g_zero]; omega)

/-- The elements of D other than 3. -/
def phi (s : ℕ) : ℕ := 2 ^ (g s + 3) + 4 * s + 3

theorem phi_lt (s : ℕ) : 4 * s + 3 < 2 ^ (g s + 3) := by
  have := lt_two_pow_g s
  rw [pow_add]
  norm_num
  omega

theorem log_phi (s : ℕ) : Nat.log 2 (phi s) = g s + 3 := by
  unfold phi
  rw [add_assoc]
  exact log_two_pow_add _ _ (phi_lt s)

theorem phi_inj : Function.Injective phi := by
  intro s t h
  have h1 := log_phi s
  rw [h, log_phi t] at h1
  unfold phi at h
  have hg : g s = g t := by omega
  rw [hg] at h
  omega

theorem phi_gt (s : ℕ) : 8 ≤ phi s := by
  have : 2 ^ 3 ≤ 2 ^ (g s + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold phi
  norm_num at this
  omega

theorem isD_char (k : ℕ) : IsD k ↔ k = 3 ∨ ∃ s, 1 ≤ s ∧ k = phi s := by
  constructor
  · intro hk
    have h2 : 2 ≤ k := hk.1
    have h1 := Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
    have h3 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) k
    rw [pow_succ] at h3
    have hkr : k = 2 ^ Nat.log 2 k + (k - 2 ^ Nat.log 2 k) := by omega
    have hk' : IsD (2 ^ Nat.log 2 k + (k - 2 ^ Nat.log 2 k)) := by rwa [← hkr]
    rcases (isD_iff _ _ (by omega) (by omega)).1 hk' with ⟨hL, hr⟩ | ⟨s, hs, hr, hL⟩
    · left
      rw [hL, pow_one] at hr
      omega
    · right
      refine ⟨s, hs, ?_⟩
      unfold phi
      rw [hL] at hr h1
      omega
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · have := (isD_iff 1 1 (by norm_num) (by norm_num)).2 (Or.inl ⟨rfl, rfl⟩)
      norm_num at this
      exact this
    · have := (isD_iff (g s + 3) (4 * s + 3) (phi_lt s)
        (le_trans (by omega : 2 ≤ 4 * s + 3) (Nat.le_add_left _ _))).2 (Or.inr ⟨s, hs, rfl, rfl⟩)
      unfold phi
      rw [← add_assoc] at this
      exact this

theorem isD_inf : (Set.ofPred IsD).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun s => phi (s + 1))
  · intro a b h
    have := phi_inj h
    omega
  · intro s
    exact (isD_char _).2 (Or.inr ⟨s + 1, by omega, rfl⟩)

theorem isD_three : IsD 3 := (isD_char 3).2 (Or.inl rfl)

theorem log_three : Nat.log 2 3 = 1 := by
  have := log_two_pow_add 1 1 (by norm_num)
  rwa [show 2 ^ 1 + 1 = 3 by norm_num] at this

theorem nth_zero_eq : Nat.nth IsD 0 = 3 := by
  rw [Nat.nth_zero]
  apply le_antisymm (Nat.sInf_le isD_three)
  apply le_csInf ⟨3, isD_three⟩
  intro k hk
  rcases (isD_char k).1 hk with rfl | ⟨s, _, rfl⟩
  · exact le_refl 3
  · have := phi_gt s
    omega

theorem d_spec (n : ℕ) (hn : 2 ≤ n) : ∃ s, 1 ≤ s ∧ d n = phi s := by
  have hD := Nat.nth_mem_of_infinite isD_inf (n - 1)
  rcases (isD_char _).1 hD with h | h
  · exfalso
    have h' : Nat.nth IsD (n - 1) = Nat.nth IsD 0 := by rw [h, nth_zero_eq]
    have := Nat.nth_injective isD_inf h'
    omega
  · exact h

theorem f_of (n s : ℕ) (hn : 2 ≤ n) (h : d n = phi s) :
    f n = s + 1 ∧ d n - 2 ^ e n + 1 = 4 * (s + 1) := by
  have he : e n = g s + 3 := by
    unfold e ell
    rw [h, log_phi]
  have h2 : d n - 2 ^ e n + 1 = 4 * (s + 1) := by
    rw [he, h]
    unfold phi
    omega
  refine ⟨?_, h2⟩
  unfold f
  rw [if_neg (by omega), h2]
  omega

theorem part2 : Set.BijOn f {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [Set.mem_ofPred_eq] at hn ⊢
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · simp [f]
    · obtain ⟨s, hs, h⟩ := d_spec n h2
      rw [(f_of n s h2 h).1]
      omega
  · intro n hn m hm hnm
    simp only [Set.mem_ofPred_eq] at hn hm
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2 <;>
      rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h3
    · rfl
    · obtain ⟨s, hs, h⟩ := d_spec m h3
      rw [(f_of m s h3 h).1] at hnm
      simp [f] at hnm
      omega
    · obtain ⟨s, hs, h⟩ := d_spec n h2
      rw [(f_of n s h2 h).1] at hnm
      simp [f] at hnm
      omega
    · obtain ⟨s, hs, h⟩ := d_spec n h2
      obtain ⟨t, ht, h'⟩ := d_spec m h3
      rw [(f_of n s h2 h).1, (f_of m t h3 h').1] at hnm
      have hst : s = t := by omega
      subst hst
      have h'' : Nat.nth IsD (n - 1) = Nat.nth IsD (m - 1) := by
        change d n = d m
        rw [h, h']
      have := Nat.nth_injective isD_inf h''
      omega
  · intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    rcases (show t = 1 ∨ 2 ≤ t by omega) with rfl | h2
    · exact ⟨1, by simp, by simp [f]⟩
    · have hmem : phi (t - 1) ∈ Set.range (Nat.nth IsD) := by
        rw [Nat.range_nth_of_infinite isD_inf]
        exact (isD_char _).2 (Or.inr ⟨t - 1, by omega, rfl⟩)
      obtain ⟨i, hi⟩ := hmem
      have hi0 : i ≠ 0 := by
        rintro rfl
        rw [nth_zero_eq] at hi
        have := phi_gt (t - 1)
        omega
      have hd : d (i + 1) = phi (t - 1) := by
        show Nat.nth IsD (i + 1 - 1) = _
        simpa using hi
      refine ⟨i + 1, by simp, ?_⟩
      rw [(f_of (i + 1) (t - 1) (by omega) hd).1]
      omega

theorem S_rec (N : ℕ) :
    {s : ℕ | 1 ≤ s ∧ g s = N + 3} =
      (fun x => 2 * x) '' {s : ℕ | 1 ≤ s ∧ g s = N + 2} ∪
        (fun x => 2 * x + 1) '' {s : ℕ | 1 ≤ s ∧ g s = N + 1} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨hs, hg⟩
    obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' s
    · left
      refine ⟨x, ⟨by omega, ?_⟩, rfl⟩
      rw [g_even x (by omega)] at hg
      omega
    · right
      rw [g_odd] at hg
      have hx : x ≠ 0 := by rintro rfl; rw [g_zero] at hg; omega
      exact ⟨x, ⟨by omega, by omega⟩, rfl⟩
  · rintro (⟨x, ⟨hx, hg⟩, rfl⟩ | ⟨x, ⟨hx, hg⟩, rfl⟩)
    · exact ⟨by omega, by rw [g_even x hx]; omega⟩
    · exact ⟨by omega, by rw [g_odd]; omega⟩

theorem cnt : ∀ N : ℕ, {s : ℕ | 1 ≤ s ∧ g s = N}.encard = (Nat.fib (N - 1) : ℕ∞)
  | 0 => by
    have : {s : ℕ | 1 ≤ s ∧ g s = 0} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hs
      have := g_pos s hs
      omega
    rw [this]
    simp
  | 1 => by
    have : {s : ℕ | 1 ≤ s ∧ g s = 1} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hs
      have := g_pos s hs
      omega
    rw [this]
    simp
  | 2 => by
    have : {s : ℕ | 1 ≤ s ∧ g s = 2} = {1} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs, hg⟩
        by_contra h
        have := g_ge_three s (by omega)
        omega
      · rintro rfl
        exact ⟨le_refl 1, g_one⟩
    rw [this]
    simp
  | N + 3 => by
    have i1 : Function.Injective (fun x : ℕ => 2 * x) := by
      intro a b h
      have : 2 * a = 2 * b := h
      omega
    have i2 : Function.Injective (fun x : ℕ => 2 * x + 1) := by
      intro a b h
      have : 2 * a + 1 = 2 * b + 1 := h
      omega
    rw [S_rec, Set.encard_union_eq, i1.encard_image, i2.encard_image, cnt (N + 2), cnt (N + 1)]
    · show (Nat.fib (N + 1) : ℕ∞) + Nat.fib N = Nat.fib (N + 2)
      rw [Nat.fib_add_two]
      push_cast
      ring
    · rw [Set.disjoint_left]
      rintro a ⟨x, _, rfl⟩ ⟨y, _, hy⟩
      have : 2 * y + 1 = 2 * x := hy
      omega

theorem part1 (L : ℕ) : {n : ℕ | 1 ≤ n ∧ e n = L}.encard =
    ((if L = 1 then 1 else Nat.fib (L - 4) : ℕ) : ℕ∞) := by
  have himg : d '' {n : ℕ | 1 ≤ n ∧ e n = L} = {k : ℕ | IsD k ∧ Nat.log 2 k = L} := by
    ext k
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, ⟨hn, he⟩, rfl⟩
      exact ⟨Nat.nth_mem_of_infinite isD_inf _, he⟩
    · rintro ⟨hk, hL⟩
      have : k ∈ Set.range (Nat.nth IsD) := by
        rw [Nat.range_nth_of_infinite isD_inf]
        exact hk
      obtain ⟨i, rfl⟩ := this
      exact ⟨i + 1, ⟨by omega, by simpa [e, ell, d] using hL⟩, by simp [d]⟩
  have hinj : Set.InjOn d {n : ℕ | 1 ≤ n ∧ e n = L} := by
    intro n hn m hm h
    simp only [Set.mem_ofPred_eq] at hn hm
    have h' : Nat.nth IsD (n - 1) = Nat.nth IsD (m - 1) := h
    have := Nat.nth_injective isD_inf h'
    omega
  rw [← hinj.encard_image, himg]
  split_ifs with hL
  · subst hL
    have : {k : ℕ | IsD k ∧ Nat.log 2 k = 1} = {3} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hk, hL⟩
        rcases (isD_char k).1 hk with h | ⟨s, _, rfl⟩
        · exact h
        · rw [log_phi] at hL
          omega
      · rintro rfl
        exact ⟨isD_three, log_three⟩
    rw [this]
    simp
  · have : {k : ℕ | IsD k ∧ Nat.log 2 k = L} = phi '' {s : ℕ | 1 ≤ s ∧ g s = L - 3} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hk, hk2⟩
        rcases (isD_char k).1 hk with rfl | ⟨s, hs, rfl⟩
        · exact absurd (hk2.symm.trans log_three) hL
        · rw [log_phi] at hk2
          exact ⟨s, ⟨hs, by omega⟩, rfl⟩
      · rintro ⟨s, ⟨hs, hg⟩, rfl⟩
        refine ⟨(isD_char _).2 (Or.inr ⟨s, hs, rfl⟩), ?_⟩
        rw [log_phi]
        have := g_pos s hs
        omega
    rw [this, phi_inj.encard_image, cnt, show L - 3 - 1 = L - 4 by omega]

end OMA.P_mo_422868

theorem OMA.solution : type_of% @OMA.S_mo_422868.main := by
  refine ⟨OMA.P_mo_422868.part1, ?_, OMA.P_mo_422868.part2⟩
  intro n hn
  obtain ⟨s, _, h⟩ := OMA.P_mo_422868.d_spec n hn
  rw [(OMA.P_mo_422868.f_of n s hn h).2]
  exact Dvd.intro _ rfl
