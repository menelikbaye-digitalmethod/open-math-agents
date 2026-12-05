import OMAStatements.S_mo_515386
import Mathlib

open OMA.S_mo_515386

theorem OMA.h0 (a b : ℕ) : hyper a 0 b = a ^ b := rfl
theorem OMA.hs0 (a r : ℕ) : hyper a (r + 1) 0 = 1 := rfl
theorem OMA.hss (a r b : ℕ) : hyper a (r + 1) (b + 1) = hyper a r (hyper a (r + 1) b) := rfl
theorem OMA.t_succ (a k : ℕ) : hyper a 1 (k + 1) = a ^ hyper a 1 k := rfl
theorem OMA.t_zero (a : ℕ) : hyper a 1 0 = 1 := rfl
theorem OMA.p_succ (a k : ℕ) : hyper a 2 (k + 1) = hyper a 1 (hyper a 2 k) := rfl

theorem OMA.hge (a : ℕ) (ha : 2 ≤ a) : ∀ r k : ℕ, k + 1 ≤ hyper a r k := by
  intro r
  induction r with
  | zero =>
    intro k
    rw [OMA.h0]
    exact Nat.lt_pow_self (by omega)
  | succ r ih =>
    intro k
    induction k with
    | zero => rw [OMA.hs0]
    | succ k ihk =>
      rw [OMA.hss]
      have := ih (hyper a (r + 1) k)
      omega

theorem OMA.hlt (a : ℕ) (ha : 2 ≤ a) (r k : ℕ) : hyper a r k < hyper a r (k + 1) := by
  cases r with
  | zero =>
    rw [OMA.h0, OMA.h0]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  | succ r =>
    rw [OMA.hss]
    have := OMA.hge a ha r (hyper a (r + 1) k)
    omega

theorem OMA.hmonob (a : ℕ) (ha : 2 ≤ a) (r : ℕ) : StrictMono (hyper a r) :=
  strictMono_nat_of_lt_succ (OMA.hlt a ha r)

theorem OMA.hmono (a c : ℕ) (ha : 2 ≤ a) (hac : a ≤ c) :
    ∀ r b d : ℕ, b ≤ d → hyper a r b ≤ hyper c r d := by
  intro r
  induction r with
  | zero =>
    intro b d hbd
    rw [OMA.h0, OMA.h0]
    exact le_trans (Nat.pow_le_pow_left hac b) (Nat.pow_le_pow_right (by omega) hbd)
  | succ r ih =>
    have hbase : ∀ k, hyper a (r + 1) k ≤ hyper c (r + 1) k := by
      intro k
      induction k with
      | zero => rw [OMA.hs0, OMA.hs0]
      | succ k ihk =>
        rw [OMA.hss, OMA.hss]
        exact ih _ _ ihk
    intro b d hbd
    exact le_trans (hbase b) ((OMA.hmonob c (by omega) (r + 1)).monotone hbd)

theorem OMA.hone (a : ℕ) : ∀ r : ℕ, hyper a r 1 = a := by
  intro r
  induction r with
  | zero => rw [OMA.h0, pow_one]
  | succ r ih =>
    have e : hyper a (r + 1) 1 = hyper a r (hyper a (r + 1) 0) := rfl
    rw [e, OMA.hs0, ih]

theorem OMA.h22 : ∀ r : ℕ, hyper 2 r 2 = 4 := by
  intro r
  induction r with
  | zero => rw [OMA.h0]; norm_num
  | succ r ih =>
    have e : hyper 2 (r + 1) 2 = hyper 2 r (hyper 2 (r + 1) 1) := rfl
    rw [e, OMA.hone, ih]

theorem OMA.lt_two_pow (t : ℕ) : t < 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih => rw [pow_succ]; omega

theorem OMA.two_mul_le (t : ℕ) : 2 * t ≤ 2 ^ t := by
  cases t with
  | zero => simp
  | succ t =>
    have := OMA.lt_two_pow t
    rw [pow_succ]
    omega

theorem OMA.t_double (a : ℕ) (ha : 2 ≤ a) (k : ℕ) : 2 * hyper a 1 k ≤ hyper a 1 (k + 1) := by
  rw [OMA.t_succ]
  calc 2 * hyper a 1 k ≤ 2 ^ hyper a 1 k := OMA.two_mul_le _
    _ ≤ a ^ hyper a 1 k := Nat.pow_le_pow_left ha _

theorem OMA.t_ge (a : ℕ) (ha : 2 ≤ a) (k : ℕ) : 2 * k ≤ hyper a 1 k := by
  cases k with
  | zero => omega
  | succ k =>
    have h1 := OMA.t_double a ha k
    have h2 := OMA.hge a ha 1 k
    omega

theorem OMA.bern (a : ℕ) : ∀ t : ℕ, a ^ t * (a + t) ≤ (a + 1) ^ t * a := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : a ^ (t + 1) ≤ (a + 1) ^ t * a := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) t)
    calc a ^ (t + 1) * (a + (t + 1)) = a * (a ^ t * (a + t)) + a ^ (t + 1) := by ring
      _ ≤ a * ((a + 1) ^ t * a) + (a + 1) ^ t * a :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) h1
      _ = (a + 1) ^ (t + 1) * a := by ring

theorem OMA.pow_succ_base (a t : ℕ) (ha : 1 ≤ a) (hat : a ≤ t) : 2 * a ^ t ≤ (a + 1) ^ t := by
  have h := OMA.bern a t
  have h2 : a ^ t * (2 * a) ≤ a ^ t * (a + t) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (2 * a ^ t) * a ≤ (a + 1) ^ t * a := by
    calc (2 * a ^ t) * a = a ^ t * (2 * a) := by ring
      _ ≤ a ^ t * (a + t) := h2
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

theorem OMA.step2 (a c s t : ℕ) (ha : 2 ≤ a) (hac : a < c) (has : a ≤ s) (hst : s ≤ t) :
    2 * a ^ s ≤ c ^ t := by
  calc 2 * a ^ s ≤ (a + 1) ^ s := OMA.pow_succ_base a s (by omega) has
    _ ≤ c ^ s := Nat.pow_le_pow_left (by omega) s
    _ ≤ c ^ t := Nat.pow_le_pow_right (by omega) hst

theorem OMA.t_ge_base (a : ℕ) (ha : 2 ≤ a) (k : ℕ) (hk : 1 ≤ k) : a ≤ hyper a 1 k := by
  have h1 : hyper a 1 1 ≤ hyper a 1 k := (OMA.hmonob a ha 1).monotone hk
  rw [OMA.hone] at h1
  exact h1

theorem OMA.p_ge_base (a : ℕ) (ha : 2 ≤ a) (k : ℕ) (hk : 1 ≤ k) : a ≤ hyper a 2 k := by
  have h1 : hyper a 2 1 ≤ hyper a 2 k := (OMA.hmonob a ha 2).monotone hk
  rw [OMA.hone] at h1
  exact h1

theorem OMA.t_base (a c m : ℕ) (ha : 2 ≤ a) (hac : a < c) (hm : 2 ≤ m) :
    2 * hyper a 1 m ≤ hyper c 1 m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [OMA.t_succ, OMA.t_succ]
  apply OMA.step2 a c _ _ ha hac
  · exact OMA.t_ge_base a ha k (by omega)
  · exact OMA.hmono a c ha (by omega) 1 k k le_rfl

theorem OMA.sq_le_two_pow : ∀ K : ℕ, 4 ≤ K → K * K ≤ 2 ^ K := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    rw [pow_succ]
    nlinarith

theorem OMA.big (a c j : ℕ) (ha : 2 ≤ a) (hc2 : 2 ≤ c) (hc : c ≤ hyper a 1 j)
    (h4 : 4 ≤ hyper a 1 j) :
    ∀ n : ℕ, hyper a 1 j * hyper c 1 n ≤ hyper a 1 (n + j) := by
  intro n
  induction n with
  | zero => rw [OMA.t_zero, Nat.zero_add, Nat.mul_one]
  | succ n ih =>
    have e : n + 1 + j = (n + j) + 1 := by omega
    rw [e, OMA.t_succ, OMA.t_succ]
    have ht1 : 1 ≤ hyper c 1 n := by
      have := OMA.hge c hc2 1 n
      omega
    have hKc : hyper a 1 j * c ≤ a ^ hyper a 1 j := by
      calc hyper a 1 j * c ≤ hyper a 1 j * hyper a 1 j := Nat.mul_le_mul_left _ hc
        _ ≤ 2 ^ hyper a 1 j := OMA.sq_le_two_pow _ h4
        _ ≤ a ^ hyper a 1 j := Nat.pow_le_pow_left ha _
    calc hyper a 1 j * c ^ hyper c 1 n
        ≤ (hyper a 1 j) ^ hyper c 1 n * c ^ hyper c 1 n :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = (hyper a 1 j * c) ^ hyper c 1 n := (Nat.mul_pow _ _ _).symm
      _ ≤ (a ^ hyper a 1 j) ^ hyper c 1 n := Nat.pow_le_pow_left hKc _
      _ = a ^ (hyper a 1 j * hyper c 1 n) := (pow_mul a _ _).symm
      _ ≤ a ^ hyper a 1 (n + j) := Nat.pow_le_pow_right (by omega) ih

theorem OMA.t_big3 (a : ℕ) (ha : 2 ≤ a) : ∀ k : ℕ, 3 ≤ k → a * a + k ≤ hyper a 1 k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h2 : 2 * 2 ≤ hyper a 1 2 := OMA.t_ge a ha 2
    have e : hyper a 1 3 = a ^ hyper a 1 2 := rfl
    have h4 : 4 ≤ a * a := by nlinarith
    have e4 : a ^ 4 = (a * a) * (a * a) := by ring
    rw [e]
    calc a * a + 3 ≤ a ^ 4 := by rw [e4]; nlinarith
      _ ≤ a ^ hyper a 1 2 := Nat.pow_le_pow_right (by omega) h2
  | succ k hk ih =>
    have := OMA.t_double a ha k
    omega

theorem OMA.t_big2 (a : ℕ) (ha : 3 ≤ a) : ∀ k : ℕ, 2 ≤ k → a * a + k ≤ hyper a 1 k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have e : hyper a 1 2 = a ^ (a ^ 1) := rfl
    have e3 : a ^ 3 = a * (a * a) := by ring
    have h9 : 9 ≤ a * a := by nlinarith
    rw [e, pow_one]
    calc a * a + 2 ≤ a ^ 3 := by rw [e3]; nlinarith
      _ ≤ a ^ a := Nat.pow_le_pow_right (by omega) ha
  | succ k hk ih =>
    have := OMA.t_double a (by omega) k
    omega

theorem OMA.beta (a c j m' : ℕ) (ha : 2 ≤ a) (hac : a < c) (hm'a : a ≤ m') (hj1 : 1 ≤ j)
    (hjm : j + 1 ≤ m') (hm : hyper a 1 m' = c + j) :
    2 * hyper a 1 (c + j) ≤ hyper c 1 c := by
  have h2m : 2 * m' ≤ hyper a 1 m' := OMA.t_ge a ha m'
  by_cases hex : a = 2 ∧ m' = 2
  · obtain ⟨rfl, rfl⟩ := hex
    have e : hyper 2 1 2 = 4 := OMA.h22 1
    rw [e] at hm
    have hc3 : c = 3 := by omega
    have hj' : j = 1 := by omega
    subst hc3; subst hj'
    decide +kernel
  · have hbig : a * a + m' ≤ hyper a 1 m' := by
      rcases Nat.lt_or_ge a 3 with h3 | h3
      · have ha2 : a = 2 := by omega
        have hm3 : 3 ≤ m' := by
          by_contra hcon
          exact hex ⟨ha2, by omega⟩
        exact OMA.t_big3 a ha m' hm3
      · exact OMA.t_big2 a h3 m' (by omega)
    have hca : a * a ≤ c := by omega
    have hkey : a ^ (c + j) ≤ c ^ c := by
      calc a ^ (c + j) ≤ a ^ (2 * c) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = (a * a) ^ c := by rw [pow_mul, pow_two]
        _ ≤ c ^ c := Nat.pow_le_pow_left hca c
    have chain : ∀ i : ℕ, 2 ≤ i → hyper a 1 (j + i) ≤ hyper c 1 i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        have e1 : hyper a 1 (j + 2) ≤ hyper a 1 (m' + 1) :=
          (OMA.hmonob a ha 1).monotone (by omega)
        have e2 : hyper a 1 (m' + 1) = a ^ (c + j) := by rw [OMA.t_succ, hm]
        have e3 : hyper c 1 2 = c ^ c := by
          have : hyper c 1 2 = c ^ (c ^ 1) := rfl
          rw [this, pow_one]
        rw [e3]; rw [e2] at e1; exact le_trans e1 hkey
      | succ i hi ih =>
        have e : j + (i + 1) = (j + i) + 1 := by omega
        rw [e, OMA.t_succ, OMA.t_succ]
        exact le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) ih)
    obtain ⟨c0, hc0⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
    have hch := chain c0 (by omega)
    have e : c + j = (j + c0) + 1 := by omega
    have e' : hyper c 1 c = c ^ hyper c 1 c0 := by
      have : hyper c 1 (c0 + 1) = c ^ hyper c 1 c0 := rfl
      rw [← hc0] at this
      exact this
    rw [e, OMA.t_succ, e']
    exact OMA.step2 a c _ _ ha hac (OMA.t_ge_base a ha _ (by omega)) hch

theorem OMA.core (a c b d : ℕ) (ha : 2 ≤ a) (hac : a < c) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (ih : 3 ≤ b → 3 ≤ d → (hyper a 2 (b - 1) = hyper c 2 (d - 1) ∨
        2 * hyper a 2 (b - 1) ≤ hyper c 2 (d - 1) ∨ 2 * hyper c 2 (d - 1) ≤ hyper a 2 (b - 1))) :
    2 * hyper a 2 b ≤ hyper c 2 d ∨ 2 * hyper c 2 d ≤ hyper a 2 b := by
  obtain ⟨b0, rfl⟩ : ∃ b0, b = b0 + 1 := ⟨b - 1, by omega⟩
  obtain ⟨d0, rfl⟩ : ∃ d0, d = d0 + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ih
  rw [OMA.p_succ, OMA.p_succ]
  have hc2 : 2 ≤ c := by omega
  have hma : a ≤ hyper a 2 b0 := OMA.p_ge_base a ha b0 (by omega)
  have hnc : c ≤ hyper c 2 d0 := OMA.p_ge_base c hc2 d0 (by omega)
  by_cases hmn : hyper a 2 b0 ≤ hyper c 2 d0
  · left
    calc 2 * hyper a 1 (hyper a 2 b0) ≤ hyper c 1 (hyper a 2 b0) :=
          OMA.t_base a c _ ha hac (by omega)
      _ ≤ hyper c 1 (hyper c 2 d0) := (OMA.hmonob c hc2 1).monotone hmn
  · have hnm : hyper c 2 d0 < hyper a 2 b0 := by omega
    have hb0 : 2 ≤ b0 := by
      by_contra h
      have hb1 : b0 = 1 := by omega
      rw [hb1, OMA.hone] at hnm
      omega
    obtain ⟨b1, rfl⟩ : ∃ b1, b0 = b1 + 1 := ⟨b0 - 1, by omega⟩
    have hm'a : a ≤ hyper a 2 b1 := OMA.p_ge_base a ha b1 (by omega)
    have hmeq : hyper a 2 (b1 + 1) = hyper a 1 (hyper a 2 b1) := rfl
    by_cases hd0 : 2 ≤ d0
    · have h := ih (by omega) (by omega)
      have h2 : 2 * hyper c 2 d0 ≤ hyper a 2 (b1 + 1) := by omega
      right
      obtain ⟨j, hj⟩ : ∃ j, hyper a 2 (b1 + 1) = hyper c 2 d0 + j :=
        ⟨hyper a 2 (b1 + 1) - hyper c 2 d0, by omega⟩
      have hjc : c ≤ j := by omega
      have hK1 : j + 1 ≤ hyper a 1 j := OMA.hge a ha 1 j
      have hbig := OMA.big a c j ha hc2 (by omega) (by omega) (hyper c 2 d0)
      rw [hj]
      calc 2 * hyper c 1 (hyper c 2 d0) ≤ hyper a 1 j * hyper c 1 (hyper c 2 d0) :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ hyper a 1 (hyper c 2 d0 + j) := hbig
    · have hd1 : d0 = 1 := by omega
      subst hd1
      rw [OMA.hone] at hnm hnc ⊢
      obtain ⟨j, hj⟩ : ∃ j, hyper a 2 (b1 + 1) = c + j := ⟨hyper a 2 (b1 + 1) - c, by omega⟩
      by_cases hjm : hyper a 2 b1 ≤ j
      · right
        have hK : hyper a 2 (b1 + 1) ≤ hyper a 1 j := by
          rw [hmeq]; exact (OMA.hmonob a ha 1).monotone hjm
        have hbig := OMA.big a c j ha hc2 (by omega) (by omega) c
        rw [hj]
        calc 2 * hyper c 1 c ≤ hyper a 1 j * hyper c 1 c := Nat.mul_le_mul_right _ (by omega)
          _ ≤ hyper a 1 (c + j) := hbig
      · left
        rw [hj]
        exact OMA.beta a c j (hyper a 2 b1) ha hac hm'a (by omega) (by omega)
          (by rw [← hmeq, hj])

theorem OMA.same (a : ℕ) (ha : 2 ≤ a) (b d : ℕ) (hbd : b < d) :
    2 * hyper a 2 b ≤ hyper a 2 d := by
  calc 2 * hyper a 2 b ≤ hyper a 1 (hyper a 2 b) := OMA.t_ge a ha _
    _ = hyper a 2 (b + 1) := rfl
    _ ≤ hyper a 2 d := (OMA.hmonob a ha 2).monotone hbd

theorem OMA.trich : ∀ b : ℕ, 2 ≤ b → ∀ a c d : ℕ, 2 ≤ a → 2 ≤ c → 2 ≤ d →
    (hyper a 2 b = hyper c 2 d ∨ 2 * hyper a 2 b ≤ hyper c 2 d ∨
      2 * hyper c 2 d ≤ hyper a 2 b) := by
  intro b
  induction b with
  | zero => intro h; omega
  | succ b ih =>
    intro hb a c d ha hc hd
    rcases Nat.lt_trichotomy a c with h | h | h
    · have h1 := OMA.core a c (b + 1) d ha h hb hd (by
        intro h3 h3'
        simp only [Nat.add_sub_cancel]
        exact ih (by omega) a c (d - 1) ha hc (by omega))
      exact Or.inr h1
    · subst h
      rcases Nat.lt_trichotomy (b + 1) d with h' | h' | h'
      · right; left; exact OMA.same a ha _ _ h'
      · left; rw [h']
      · right; right; exact OMA.same a ha _ _ h'
    · have h1 := OMA.core c a d (b + 1) hc h hd hb (by
        intro h3 h3'
        simp only [Nat.add_sub_cancel]
        rcases ih (by omega) a c (d - 1) ha hc (by omega) with e | e | e
        · exact Or.inl e.symm
        · exact Or.inr (Or.inr e)
        · exact Or.inr (Or.inl e))
      rcases h1 with e | e
      · exact Or.inr (Or.inr e)
      · exact Or.inr (Or.inl e)

theorem OMA.reduce : ∀ r : ℕ, 2 ≤ r → ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
    ∃ b', 2 ≤ b' ∧ hyper a r b = hyper a 2 b' := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => intro a b ha hb; exact ⟨b, hb, rfl⟩
  | succ r hr ih =>
    intro a b ha hb
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    have hB : 2 ≤ hyper a (r + 1) k := by
      have := OMA.hge a ha (r + 1) k
      omega
    obtain ⟨b', hb', e⟩ := ih a (hyper a (r + 1) k) ha hB
    exact ⟨b', hb', by rw [OMA.hss, e]⟩

theorem OMA.h24 : ∀ s : ℕ, 1 ≤ s → hyper 2 s 4 ≤ hyper 3 s 3 := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => decide +kernel
  | succ s hs ih =>
    have e1 : hyper 2 (s + 1) 4 = hyper 2 s (hyper 2 s (hyper 2 (s + 1) 2)) := rfl
    have e2 : hyper 3 (s + 1) 3 = hyper 3 s (hyper 3 s (hyper 3 (s + 1) 1)) := rfl
    rw [e1, e2, OMA.h22, OMA.hone]
    exact OMA.hmono 2 3 (by norm_num) (by norm_num) s _ _ ih

theorem OMA.h23 (r : ℕ) (hr : 2 ≤ r) : hyper 2 r 3 ≤ hyper 3 r 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have e1 : hyper 2 (s + 1) 3 = hyper 2 s (hyper 2 (s + 1) 2) := rfl
  have e2 : hyper 3 (s + 1) 2 = hyper 3 s (hyper 3 (s + 1) 1) := rfl
  rw [e1, e2, OMA.h22, OMA.hone]
  exact OMA.h24 s (by omega)

theorem OMA.small_or_big (r a b : ℕ) (hr : 2 ≤ r) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    hyper a r b = 4 ∨ hyper 2 r 3 ≤ hyper a r b := by
  rcases Nat.lt_or_ge b 3 with h | h
  · have hb2 : b = 2 := by omega
    subst hb2
    rcases Nat.lt_or_ge a 3 with h' | h'
    · have ha2 : a = 2 := by omega
      subst ha2
      left; exact OMA.h22 r
    · right
      exact le_trans (OMA.h23 r hr) (OMA.hmono 3 a (by norm_num) h' r 2 2 le_rfl)
  · right
    exact OMA.hmono 2 a (by norm_num) ha r 3 b h

theorem OMA.u_big (r : ℕ) : 5 ≤ hyper 2 r 3 := by
  have h := OMA.hlt 2 (by norm_num) r 2
  rw [OMA.h22] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_515386.main := by
  intro r hr a b c d ha hb hc hd x y u hxy
  have key : ∀ x y u : ℕ, (x = 4 ∨ u ≤ x) → (y = 4 ∨ u ≤ y) →
      (x = y ∨ 2 * x ≤ y ∨ 2 * y ≤ x) → 5 ≤ u → x ≠ y →
      (u - 4 ≤ Nat.dist x y ∧
        (Nat.dist x y = u - 4 ↔ (x = 4 ∧ y = u) ∨ (x = u ∧ y = 4))) := by
    intro x y u h1 h2 h3 h4 h5
    unfold Nat.dist
    omega
  obtain ⟨b', hb', eb⟩ := OMA.reduce r hr a b ha hb
  obtain ⟨d', hd', ed⟩ := OMA.reduce r hr c d hc hd
  have h3 : hyper a r b = hyper c r d ∨ 2 * hyper a r b ≤ hyper c r d ∨
      2 * hyper c r d ≤ hyper a r b := by
    rw [eb, ed]; exact OMA.trich b' hb' a c d' ha hc hd'
  exact key x y u (OMA.small_or_big r a b hr ha hb) (OMA.small_or_big r c d hr hc hd) h3
    (OMA.u_big r) hxy
