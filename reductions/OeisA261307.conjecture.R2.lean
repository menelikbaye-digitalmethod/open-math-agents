import FormalConjectures.OEIS.«261307»

-- Reduction OeisA261307.conjecture.R2 of Prime values in recurrence $a(n+1) = |a(n) - \gcd(a(n), 7n+6)|$
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! The first nonunit jump after a restart has an elementary bound. The
remaining hypothesis concerns later jumps on excursions from a prime restart. -/

namespace OMA.R_OeisA261307_conjecture_R2

open OeisA261307

-- The first nonunit jump at height x starts from the potential 8*q+7.
-- Its remaining height bounds the square root of the new potential.
-- The elementary bound uses Mathlib's Nat.minFac_sq_le_self and Nat.mod_add_div.
def H1 : Prop :=
  ∀ q x : ℕ, 797 ≤ q → 0 < x → x ≤ q →
    (∀ z : ℕ, x < z → z ≤ q → Nat.gcd z (8 * q + 7) = 1) →
    1 < Nat.gcd x (8 * q + 7) →
    let g := Nat.gcd x (8 * q + 7)
    ∀ p : ℕ, p ^ 2 ≤ 8 * q + 7 - 7 * (g - 1) → p ≤ x - g

-- At a second or later nonunit jump in an excursion from a prime restart,
-- the new least factor, when at most the square root, fits in the remaining countdown.
def H2 : Prop :=
  ∀ m i : ℕ, 113 ≤ m → m < i → a m = 0 → Nat.Prime (7 * m + 6) →
    (∀ j : ℕ, m < j → j ≤ i → 0 < a j) →
    (∃ j : ℕ, m < j ∧ j < i ∧ 1 < Nat.gcd (a j) (7 * j + 6)) →
    1 < Nat.gcd (a i) (7 * i + 6) →
    let y := a i - Nat.gcd (a i) (7 * i + 6)
    let B := 7 * (i + 1 + y) + 6
    B.minFac ^ 2 ≤ B → B.minFac ≤ y


-- The recurrence identities are adapted from OeisA261307.conjecture.R1.
theorem recurrence_step (n : ℕ) (hn : 0 < n) :
    a (n + 1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (7 * n + 6) : ℤ)) := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem restart_value (n : ℕ) (hn : 0 < n) (hz : a n = 0) :
    a (n + 1) = 7 * n + 6 := by
  rw [recurrence_step n hn, hz, Nat.gcd_zero_left]
  change Int.natAbs (-(Int.ofNat (7 * n + 6))) = 7 * n + 6
  rw [Int.natAbs_neg]
  rfl

theorem positive_step (n : ℕ) (hn : 0 < n) (ha : 0 < a n) :
    a (n + 1) = a n - Nat.gcd (a n) (7 * n + 6) := by
  rw [recurrence_step n hn, ← Int.ofNat_sub (Nat.gcd_le_left _ ha)]
  rfl

theorem gcd_potential (n : ℕ) :
    Nat.gcd (a n) (7 * (n + a n) + 6) = Nat.gcd (a n) (7 * n + 6) := by
  rw [show 7 * (n + a n) + 6 = (7 * n + 6) + 7 * a n by omega]
  exact Nat.gcd_add_mul_right_right _ _ _

theorem unit_run (n k : ℕ) (hn : 0 < n) (hk : k ≤ a n)
    (hfree : ∀ x : ℕ, a n - k < x → x ≤ a n →
      Nat.gcd x (7 * (n + a n) + 6) = 1) :
    a (n + k) = a n - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ a n := by omega
    have hx : a (n + k) = a n - k :=
      ih hk' fun x hlo hhi => hfree x (by omega) hhi
    have hsum : n + k + a (n + k) = n + a n := by omega
    have hg : Nat.gcd (a (n + k)) (7 * (n + k) + 6) = 1 := by
      rw [← gcd_potential, hsum, hx]
      exact hfree _ (by omega) (by omega)
    rw [show n + (k + 1) = n + k + 1 by omega,
      positive_step (n + k) (by omega) (by omega), hg, hx]
    omega

theorem prime_run (n k : ℕ) (hn : 0 < n) (hk : k ≤ a n)
    (hp : Nat.Prime (7 * (n + a n) + 6)) :
    a (n + k) = a n - k := by
  apply unit_run n k hn hk
  intro x hlo hhi
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right x _) with heq | heq
  · exact heq
  · have := Nat.gcd_le_left (7 * (n + a n) + 6) (by omega : 0 < x)
    omega

theorem early_zeros : a 113 = 0 ∧
    (∀ n : ℕ, 2 < n → n ≤ 113 → a n = 0 → n = 23 ∨ n = 113) := by
  have hprime167 : Nat.Prime 167 := by norm_num
  have hprime797 : Nat.Prime 797 := by norm_num
  have hfirst (k : ℕ) (hk : k ≤ 20) : a (3 + k) = 20 - k := by
    rw [← a_3]
    exact prime_run 3 k (by omega) (a_3.symm ▸ hk)
      (by simpa only [a_3] using hprime167)
  have h23 : a 23 = 0 := hfirst 20 (by omega)
  have h24 : a 24 = 167 := restart_value 23 (by omega) h23
  have hsecond (k : ℕ) (hk : k ≤ 9) : a (24 + k) = 167 - k := by
    rw [← h24]
    apply unit_run 24 k (by omega) (by omega)
    rw [h24]
    intro x hlo hhi
    have hx : 159 ≤ x := by omega
    interval_cases x <;> rfl
  have h33 : a 33 = 158 := hsecond 9 (by omega)
  have h34 : a 34 = 79 := by
    rw [positive_step 33 (by omega) (by omega), h33]
    rfl
  have hthird (k : ℕ) (hk : k ≤ 79) : a (34 + k) = 79 - k := by
    rw [← h34]
    exact prime_run 34 k (by omega) (h34.symm ▸ hk)
      (by simpa only [h34] using hprime797)
  refine ⟨hthird 79 (by omega), ?_⟩
  intro n hn hn' hz
  by_cases h : n ≤ 23
  · have he := hfirst (n - 3) (by omega)
    rw [show 3 + (n - 3) = n by omega, hz] at he
    omega
  by_cases h' : n ≤ 33
  · have he := hsecond (n - 24) (by omega)
    rw [show 24 + (n - 24) = n by omega, hz] at he
    omega
  · have he := hthird (n - 34) (by omega)
    rw [show 34 + (n - 34) = n by omega, hz] at he
    omega

theorem unit_history (m i : ℕ) (hm : 0 < m) (hz : a m = 0) (hmi : m < i)
    (hpos : ∀ j : ℕ, m < j → j < i → 0 < a j)
    (hunit : ∀ j : ℕ, m < j → j < i → Nat.gcd (a j) (7 * j + 6) = 1) :
    i + a i = m + 1 + (7 * m + 6) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases heq : m = i
    · subst i
      rw [restart_value m hm hz]
    · have hmi' : m < i := by omega
      have hsum := ih hmi'
        (fun j hj hj' => hpos j hj (by omega))
        (fun j hj hj' => hunit j hj (by omega))
      rw [positive_step i (by omega) (hpos i hmi' (by omega)),
        hunit i hmi' (by omega)]
      have := hpos i hmi' (by omega)
      omega

theorem main : H1 → H2 → type_of% @OeisA261307.conjecture := by
  intro first later n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hz
    by_cases hsmall : n ≤ 113
    · rcases early_zeros.2 n hn hsmall hz with rfl | rfl <;> norm_num
    let m := Nat.findGreatest (fun j => a j = 0) (n - 1)
    have hm113 : 113 ≤ m :=
      Nat.le_findGreatest (P := fun j => a j = 0) (by omega) early_zeros.1
    have hmn' : m ≤ n - 1 := Nat.findGreatest_le _
    have hmn : m < n := by omega
    have hmz : a m = 0 :=
      Nat.findGreatest_of_ne_zero (P := fun j => a j = 0) rfl (by omega)
    have hmp := ih m hmn (by omega) hmz
    have hpos (j : ℕ) (hmj : m < j) (hjn : j < n) : 0 < a j := by
      have hnonzero := Nat.findGreatest_is_greatest (P := fun j => a j = 0)
        hmj (by omega : j ≤ n - 1)
      omega
    let q := 7 * m + 6
    let b (j : ℕ) := 7 * (j + a j) + 6
    have hq : 797 ≤ q := by dsimp [q]; omega
    have safe (j : ℕ) (hmj : m < j) (hjn : j ≤ n) :
        (b j).Prime ∨ (b j).minFac ≤ a j := by
      induction j with
      | zero => omega
      | succ i safePrev =>
        by_cases hi : i = m
        · subst i
          have ha : a (m + 1) = q := restart_value m (by omega) hmz
          have hb : b (m + 1) = 8 * q + 7 := by
            dsimp [b, q] at ha ⊢
            omega
          rw [hb, ha]
          by_cases hp : (8 * q + 7).Prime
          · exact Or.inl hp
          right
          have hsquare := Nat.minFac_sq_le_self (by omega : 0 < 8 * q + 7) hp
          have hbound : 8 * q + 7 ≤ q ^ 2 := by
            rw [pow_two]
            calc
              _ ≤ 9 * q := by omega
              _ ≤ q * q := Nat.mul_le_mul_right q (by omega)
          by_contra! h
          have hlt := Nat.pow_lt_pow_left h (by omega : (2 : ℕ) ≠ 0)
          exact (not_lt_of_ge (hsquare.trans hbound)) hlt
        have hmi : m < i := by omega
        have hin : i < n := by omega
        have hai := hpos i hmi hin
        let g := Nat.gcd (a i) (7 * i + 6)
        have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hai
        have hgle : g ≤ a i := Nat.gcd_le_left _ hai
        have hstep : a (i + 1) = a i - g := positive_step i (by omega) hai
        by_cases hg : g = 1
        · have hb : b (i + 1) = b i := by dsimp [b]; omega
          rw [hb]
          rcases safePrev hmi (by omega) with hp | hf
          · exact Or.inl hp
          right
          have hne : a i ≠ (b i).minFac := by
            intro he
            have hd := Nat.dvd_gcd (show (b i).minFac ∣ a i by rw [he])
              (Nat.minFac_dvd (b i))
            change (b i).minFac ∣ Nat.gcd (a i) (7 * (i + a i) + 6) at hd
            rw [gcd_potential, show Nat.gcd (a i) (7 * i + 6) = 1 from hg] at hd
            have hb1 : b i ≠ 1 := by dsimp [b]; omega
            exact (Nat.minFac_prime hb1).not_dvd_one hd
          omega
        by_cases hp : (b (i + 1)).Prime
        · exact Or.inl hp
        right
        have hsquare := Nat.minFac_sq_le_self
          (show 0 < b (i + 1) by dsimp [b]; omega) hp
        have hg' : 1 < Nat.gcd (a i) (7 * i + 6) := by change 1 < g; omega
        by_cases hprev : ∃ j : ℕ, m < j ∧ j < i ∧ 1 < Nat.gcd (a j) (7 * j + 6)
        · dsimp [b] at hsquare ⊢
          rw [hstep] at hsquare ⊢
          exact later m i hm113 hmi hmz hmp
            (fun j hj hji => hpos j hj (by omega)) hprev hg' hsquare
        have hunit (j : ℕ) (hmj : m < j) (hji : j < i) : Nat.gcd (a j) (7 * j + 6) = 1 := by
          have hd := Nat.gcd_pos_of_pos_left (7 * j + 6) (hpos j hmj (by omega))
          by_contra! hne
          exact hprev ⟨j, hmj, hji, by omega⟩
        have hsum := unit_history m i (by omega) hmz hmi
          (fun j hj hji => hpos j hj (by omega)) hunit
        change i + a i = m + 1 + q at hsum
        have hC : b i = 8 * q + 7 := by dsimp [b, q] at hsum ⊢; omega
        have hgC : Nat.gcd (a i) (8 * q + 7) = g := by
          rw [← hC]
          exact gcd_potential i
        have hfree (z : ℕ) (hxz : a i < z) (hzq : z ≤ q) :
            Nat.gcd z (8 * q + 7) = 1 := by
          let j := m + 1 + (q - z)
          have hmj : m < j := by dsimp [j]; omega
          have hji : j < i := by dsimp [j]; omega
          have hjsum := unit_history m j (by omega) hmz hmj
            (fun k hk hkj => hpos k hk (by omega))
            (fun k hk hkj => hunit k hk (by omega))
          change j + a j = m + 1 + q at hjsum
          have hjz : j + z = m + 1 + q := by dsimp [j]; omega
          have haj : a j = z := by omega
          have hbj : b j = 8 * q + 7 := by dsimp [b, q] at hjsum ⊢; omega
          rw [← haj, ← hbj]
          exact (gcd_potential j).trans (hunit j hmj hji)
        have hB : b (i + 1) = 8 * q + 7 - 7 * (g - 1) := by
          dsimp [b] at hC ⊢
          omega
        have hbound := first q (a i) hq hai (by omega) hfree (by rw [hgC]; omega)
          (b (i + 1)).minFac
        rw [hgC] at hbound
        rw [hstep]
        exact hbound (by rwa [← hB])
    rcases safe n hmn le_rfl with hp | hf
    · simpa only [b, hz, Nat.add_zero] using hp
    · have := Nat.minFac_pos (b n)
      omega

end OMA.R_OeisA261307_conjecture_R2
