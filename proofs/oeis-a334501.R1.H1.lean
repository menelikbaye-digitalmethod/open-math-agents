import OMAReductions.R_oeis_a334501_R1

theorem L1_aux1 (x y i j : Nat)
    (h : (x / 2 ^ i) % 2 = (y / 2 ^ j) % 2) :
    Nat.testBit x i = Nat.testBit y j := by
  first
  | simpa only [Nat.testBit_to_div_mod, h]
  | simpa only [Nat.testBit_eq_decide_div_mod_eq, h]
  | simpa only [Nat.testBit, Nat.shiftRight_eq_div_pow, h]
  | simpa only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, h]
  | have ht (a b : Nat) :
        Nat.testBit a b = decide ((a / 2 ^ b) % 2 = 1) := by exact?
    simpa only [ht, h]

theorem L1 : ∀ (n s : Nat), 0 < n → s < 2 ^ n → ((2 * s) % (2 ^ n) + s / (2 ^ (n - 1)) < 2 ^ n) ∧ (s / 2 + (s % 2) * (2 ^ (n - 1)) < 2 ^ n) ∧ (∀ (i : Nat), i < n → (Nat.testBit ((2 * s) % (2 ^ n) + s / (2 ^ (n - 1))) i = Nat.testBit s ((i + n - 1) % n)) ∧ (Nat.testBit (s / 2 + (s % 2) * (2 ^ (n - 1))) i = Nat.testBit s ((i + 1) % n))) := by
  intro n s hn hs
  have hn' : ∃ k : Nat, n = k.succ := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ := hn'
  have hk : k.succ - 1 = k := by omega
  have hp (i : Nat) : 0 < (2 : Nat) ^ i := by
    first
    | exact Nat.pow_pos (by decide)
    | exact Nat.pow_pos (by decide) _
    | exact?
  have hpow : 2 ^ k.succ = 2 * 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  have hmod (a b d : Nat) : (a + b * d) % d = a % d := by
    rw [Nat.add_mod, Nat.mul_mod]
    simp
  have hadddiv (a b d : Nat) (hd : 0 < d) :
      (a + b * d) / d = a / d + b := by
    first
    | exact Nat.add_mul_div_right a b hd
    | exact Nat.add_mul_div_left a b hd
    | rw [Nat.mul_comm b d]
      exact Nat.add_mul_div_left a b hd
    | exact?
  have hdiv (a b c : Nat) : (a / b) / c = a / (b * c) := by
    first
    | exact Nat.div_div_eq_div_mul a b c
    | exact Nat.div_div a b c
    | exact?
  have hperiod (a b i : Nat) :
      ((a + b * 2 ^ (i + 1)) / 2 ^ i) % 2 = (a / 2 ^ i) % 2 := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.mul_assoc,
      hadddiv a (b * 2) (2 ^ i) (hp i), hmod]
  have hhigh (a b i t : Nat) (hit : i < t) :
      ((a + b * 2 ^ t) / 2 ^ i) % 2 = (a / 2 ^ i) % 2 := by
    have he : t - (i + 1) + (i + 1) = t := by omega
    have he' : 2 ^ t = 2 ^ (t - (i + 1)) * 2 ^ (i + 1) := by
      rw [← Nat.pow_add, he]
    rw [he', ← Nat.mul_assoc, hperiod]
  have hshift (a b j : Nat) (hb : b < 2) :
      (2 * a + b) / 2 ^ (j + 1) = a / 2 ^ j := by
    have hd : (2 * a + b) / 2 = a := by
      rw [Nat.mul_comm 2 a, Nat.add_comm (a * 2) b,
        hadddiv b a 2 (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← hdiv, hd]
  rw [hpow] at hs
  have hq : s / 2 ^ k < 2 := by
    apply (Nat.div_lt_iff_lt_mul (hp k)).2
    simpa only [Nat.mul_comm] using hs
  have hs2 : s / 2 < 2 ^ k := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : Nat))).2
    simpa only [Nat.mul_comm] using hs
  have hr : s % 2 ^ k < 2 ^ k := Nat.mod_lt _ (hp k)
  have hr2 : s % 2 < 2 := Nat.mod_lt _ (by decide)
  have hsplit : s % 2 ^ k + (s / 2 ^ k) * 2 ^ k = s := by
    simpa only [Nat.add_comm, Nat.mul_comm] using (Nat.div_add_mod s (2 ^ k))
  have hleftmod : (2 * s) % (2 * 2 ^ k) = 2 * (s % 2 ^ k) := by
    have he : 2 * s = 2 * (s % 2 ^ k) + (s / 2 ^ k) * (2 * 2 ^ k) := calc
      2 * s = 2 * (s % 2 ^ k + (s / 2 ^ k) * 2 ^ k) :=
        congrArg (fun a : Nat => 2 * a) hsplit.symm
      _ = _ := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (s / 2 ^ k), Nat.mul_assoc]
    rw [he, hmod, Nat.mod_eq_of_lt (show 2 * (s % 2 ^ k) < 2 * 2 ^ k by omega)]
  rw [hk, hpow, hleftmod]
  refine ⟨by omega, ?_, ?_⟩
  · have hb : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hb with hb | hb <;>
      simp only [hb, Nat.zero_mul, Nat.one_mul, Nat.add_zero] <;> omega
  · intro i hi
    constructor
    · apply L1_aux1
      cases i with
      | zero =>
        have hidx : (0 + k.succ - 1) % k.succ = k := by
          rw [Nat.zero_add, hk, Nat.mod_eq_of_lt (Nat.lt_succ_self k)]
        rw [hidx]
        simp only [Nat.pow_zero, Nat.div_one]
        rw [Nat.mul_comm 2 (s % 2 ^ k),
          Nat.add_comm ((s % 2 ^ k) * 2) (s / 2 ^ k), hmod]
      | succ j =>
        have hj : j < k := by omega
        have hidx : (j.succ + k.succ - 1) % k.succ = j := by
          have he : j.succ + k.succ - 1 = j + 1 * k.succ := by omega
          rw [he, hmod, Nat.mod_eq_of_lt (show j < k.succ by omega)]
        rw [hidx, hshift _ _ _ hq]
        have hh := hhigh (s % 2 ^ k) (s / 2 ^ k) j k hj
        rw [hsplit] at hh
        exact hh.symm
    · apply L1_aux1
      by_cases h : i = k
      · subst i
        have hidx : (k + 1) % k.succ = 0 := Nat.mod_self _
        rw [hidx, hadddiv _ _ _ (hp k), Nat.div_eq_of_lt hs2, Nat.zero_add]
        simp only [Nat.pow_zero, Nat.div_one, Nat.mod_mod]
      · have hik : i < k := by omega
        have hidx : (i + 1) % k.succ = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hidx, hhigh _ _ _ _ hik, hdiv, Nat.pow_succ, Nat.mul_comm (2 ^ i) 2]

theorem L2 : ∀ (n s : Nat), 0 < n → s < 2 ^ n → OMA.S_oeis_a334501.step n s < 2 ^ n ∧ (∀ (i : Nat), i < n → Nat.testBit (OMA.S_oeis_a334501.step n s) i = ((Nat.testBit s ((i + n - 1) % n) != Nat.testBit s i) || Nat.testBit s ((i + 1) % n))) := by
  intro n s hn hs
  rcases L1 n s hn hs with ⟨hleft, hright, hbits⟩
  constructor
  · have hxor : (((2 * s) % (2 ^ n) + s / (2 ^ (n - 1))) ^^^ s) < 2 ^ n := by
      first
      | apply Nat.xor_lt_two_pow <;> assumption
      | exact?
    unfold OMA.S_oeis_a334501.step
    first
    | apply Nat.or_lt_two_pow <;> assumption
    | exact?
  · intro i hi
    rcases hbits i hi with ⟨hl, hr⟩
    simp only [OMA.S_oeis_a334501.step, Nat.testBit_or, Nat.testBit_xor, hl, hr] <;>
      cases Nat.testBit s ((i + n - 1) % n) <;>
      cases Nat.testBit s i <;> rfl

theorem L3 : ∀ (n t j : Nat), 0 < n → j < n →
    (let f : Nat → Nat → Bool := fun u k =>
      decide (k % 4 ≠ 3 ∧ 2 * (k / 4) + (if k % 4 = 0 then 0 else 1) ≤ u)
     f (t + 1) j =
       ((f t ((j + n - 2) % n) != f t ((j + n - 1) % n)) || f t j)) := by
  intro n t j hn hj
  let f : Nat → Nat → Bool := fun u k =>
    decide (k % 4 ≠ 3 ∧ 2 * (k / 4) + (if k % 4 = 0 then 0 else 1) ≤ u)
  change f (t + 1) j =
    ((f t ((j + n - 2) % n) != f t ((j + n - 1) % n)) || f t j)

  have f0 (u k : Nat) (hk : k % 4 = 0) :
      f u k = decide (2 * (k / 4) ≤ u) := by
    simp [f, hk]
  have f1 (u k : Nat) (hk : k % 4 = 1) :
      f u k = decide (2 * (k / 4) + 1 ≤ u) := by
    simp [f, hk]
  have f2 (u k : Nat) (hk : k % 4 = 2) :
      f u k = decide (2 * (k / 4) + 1 ≤ u) := by
    simp [f, hk]
  have f3 (u k : Nat) (hk : k % 4 = 3) : f u k = false := by
    simp [f, hk]
  have hz (u : Nat) : f u 0 = true := by
    rw [f0 u 0 (by decide)] <;> simp

  by_cases hj0 : j = 0
  · subst j
    simp [hz]
  by_cases hj1 : j = 1
  · subst j
    have hon (u : Nat) (hu : 1 ≤ u) : f u 1 = true := by
      rw [f1 u 1 (by decide)]
      change decide (1 ≤ u) = true
      simp [hu]
    have hnew : f (t + 1) 1 = true := hon _ (by omega)
    by_cases ht : 1 ≤ t
    · simp [hnew, hon t ht]
    · have ht0 : t = 0 := by omega
      subst t
      have hidx2 : (1 + n - 2) % n = n - 1 := by
        rw [show 1 + n - 2 = n - 1 by omega,
          Nat.mod_eq_of_lt (show n - 1 < n by omega)]
      have hidx1 : (1 + n - 1) % n = 0 := by
        rw [show 1 + n - 1 = n by omega, Nat.mod_self]
      have hoff : f 0 (n - 1) = false := by
        have hnot : ¬ (2 * ((n - 1) / 4) +
            (if (n - 1) % 4 = 0 then 0 else 1) ≤ 0) := by
          intro h
          split at h <;> omega
        simp only [f, hnot, and_false] <;> rfl
      rw [hidx2, hidx1, hnew, hoff, hz 0] <;> rfl

  have hidx (d : Nat) (hd : d ≤ j) : (j + n - d) % n = j - d := by
    have hlt : j - d < n := by omega
    rw [show j + n - d = (j - d) + n by omega,
      Nat.add_mod, Nat.mod_self, Nat.add_zero]
    simp only [Nat.mod_eq_of_lt hlt]
  rw [hidx 2 (by omega), hidx 1 (by omega)]

  by_cases h0 : j % 4 = 0
  · have hr2 : (j - 2) % 4 = 2 := by omega
    have hr1 : (j - 1) % 4 = 3 := by omega
    have hq2 : (j - 2) / 4 = j / 4 - 1 := by omega
    have hq : 1 ≤ j / 4 := by omega
    rw [f0 (t + 1) j h0, f2 t (j - 2) hr2, f3 t (j - 1) hr1,
      f0 t j h0, hq2]
    by_cases ht : 2 * (j / 4) ≤ t + 1
    · have ha : 2 * (j / 4 - 1) + 1 ≤ t := by omega
      simp [ht, ha]
    · have ha : ¬ (2 * (j / 4 - 1) + 1 ≤ t) := by omega
      have hc : ¬ (2 * (j / 4) ≤ t) := by omega
      simp [ht, ha, hc]

  by_cases h1 : j % 4 = 1
  · have hr2 : (j - 2) % 4 = 3 := by omega
    have hr1 : (j - 1) % 4 = 0 := by omega
    have hq1 : (j - 1) / 4 = j / 4 := by omega
    rw [f1 (t + 1) j h1, f3 t (j - 2) hr2, f0 t (j - 1) hr1,
      f1 t j h1, hq1]
    by_cases ht : 2 * (j / 4) ≤ t
    · have ha : 2 * (j / 4) + 1 ≤ t + 1 := by omega
      simp [ht, ha]
    · have ha : ¬ (2 * (j / 4) + 1 ≤ t + 1) := by omega
      have hc : ¬ (2 * (j / 4) + 1 ≤ t) := by omega
      simp [ht, ha, hc]

  by_cases h2 : j % 4 = 2
  · have hr2 : (j - 2) % 4 = 0 := by omega
    have hr1 : (j - 1) % 4 = 1 := by omega
    have hq2 : (j - 2) / 4 = j / 4 := by omega
    have hq1 : (j - 1) / 4 = j / 4 := by omega
    rw [f2 (t + 1) j h2, f0 t (j - 2) hr2, f1 t (j - 1) hr1,
      f2 t j h2, hq2, hq1]
    by_cases ht : 2 * (j / 4) ≤ t
    · have ha : 2 * (j / 4) + 1 ≤ t + 1 := by omega
      by_cases hc : 2 * (j / 4) + 1 ≤ t <;> simp [ht, ha, hc]
    · have ha : ¬ (2 * (j / 4) + 1 ≤ t + 1) := by omega
      have hc : ¬ (2 * (j / 4) + 1 ≤ t) := by omega
      simp [ht, ha, hc]

  have h3 : j % 4 = 3 := by omega
  have hr2 : (j - 2) % 4 = 1 := by omega
  have hr1 : (j - 1) % 4 = 2 := by omega
  have hq2 : (j - 2) / 4 = j / 4 := by omega
  have hq1 : (j - 1) / 4 = j / 4 := by omega
  rw [f3 (t + 1) j h3, f1 t (j - 2) hr2, f2 t (j - 1) hr1,
    f3 t j h3, hq2, hq1] <;>
    (by_cases hc : 2 * (j / 4) + 1 ≤ t <;> simp [hc])

theorem L4 : ∀ (n t : Nat), 0 < n → OMA.S_oeis_a334501.state n t < 2 ^ n ∧ (∀ (i : Nat), i < n → Nat.testBit (OMA.S_oeis_a334501.state n t) i = (let j := (i + t) % n; decide (j % 4 ≠ 3 ∧ 2 * (j / 4) + (if j % 4 = 0 then 0 else 1) ≤ t))) := by
  intro n t hn
  have hpow (k : Nat) : 1 < (2 : Nat) ^ (k + 1) := by
    induction k with
    | zero => decide
    | succ k ih =>
        rw [Nat.pow_succ]
        omega
  have hadd (a b : Nat) : (a % n + b) % n = (a + b) % n := by
    calc
      (a % n + b) % n = (a % n + b % n) % n := by
        simpa only [Nat.mod_mod] using (Nat.add_mod (a % n) b n)
      _ = (a + b) % n := (Nat.add_mod a b n).symm
  have hdrop (a : Nat) : (a + n) % n = a % n := by
    simpa only [Nat.mod_self, Nat.add_zero, Nat.mod_mod] using (Nat.add_mod a n n)
  induction t with
  | zero =>
      constructor
      · cases n with
        | zero => omega
        | succ k => exact hpow k
      · intro i hi
        change Nat.testBit 1 i =
          decide (((i + 0) % n) % 4 ≠ 3 ∧
            2 * (((i + 0) % n) / 4) +
              (if ((i + 0) % n) % 4 = 0 then 0 else 1) ≤ 0)
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hi]
        cases i with
        | zero => rfl
        | succ k =>
            have hf : ¬ ((k + 1) % 4 ≠ 3 ∧
                2 * ((k + 1) / 4) + (if (k + 1) % 4 = 0 then 0 else 1) ≤ 0) := by
              intro h
              have hh := h.2
              by_cases hm : (k + 1) % 4 = 0
              · rw [if_pos hm] at hh
                have he := Nat.mod_add_div (k + 1) 4
                omega
              · rw [if_neg hm] at hh
                omega
            have hb : Nat.testBit 1 (k + 1) = false := by
              first
              | exact Nat.testBit_eq_false_of_lt (hpow k)
              | (simp [Nat.testBit_succ] <;> rfl)
              | (simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
                  Nat.div_eq_of_lt (hpow k)] <;> rfl)
            simp only [hb, hf] <;> rfl
  | succ t ih =>
      rcases L2 n (OMA.S_oeis_a334501.state n t) hn ih.1 with ⟨hs, hbits⟩
      refine ⟨hs, ?_⟩
      intro i hi
      let f : Nat → Nat → Bool := fun u k =>
        decide (k % 4 ≠ 3 ∧ 2 * (k / 4) + (if k % 4 = 0 then 0 else 1) ≤ u)
      let j : Nat := (i + (t + 1)) % n
      have hj : j < n := Nat.mod_lt _ hn
      have hl : ((i + n - 1) % n + t) % n = (j + n - 2) % n := by
        by_cases hn1 : n = 1
        · have hz (a : Nat) : a % n = 0 := by
            have ha := Nat.mod_lt a hn
            omega
          simp only [hz]
        · have h2 : 2 ≤ n := by omega
          have he : j + n - 2 = j + (n - 2) := by omega
          rw [he]
          dsimp only [j]
          rw [hadd (i + n - 1) t, hadd (i + (t + 1)) (n - 2)]
          exact congrArg (fun a : Nat => a % n) (by omega)
      have hc : (i + t) % n = (j + n - 1) % n := by
        have he : j + n - 1 = j + (n - 1) := by omega
        rw [he]
        dsimp only [j]
        rw [hadd (i + (t + 1)) (n - 1)]
        have he' : i + (t + 1) + (n - 1) = (i + t) + n := by omega
        rw [he', hdrop (i + t)]
      have hr : ((i + 1) % n + t) % n = j := by
        dsimp only [j]
        rw [hadd (i + 1) t]
        exact congrArg (fun a : Nat => a % n) (by omega)
      change Nat.testBit
        (OMA.S_oeis_a334501.step n (OMA.S_oeis_a334501.state n t)) i = f (t + 1) j
      rw [hbits i hi,
        ih.2 ((i + n - 1) % n) (Nat.mod_lt _ hn),
        ih.2 i hi,
        ih.2 ((i + 1) % n) (Nat.mod_lt _ hn)]
      change ((f t (((i + n - 1) % n + t) % n) != f t ((i + t) % n)) ||
        f t (((i + 1) % n + t) % n)) = f (t + 1) j
      rw [hl, hc, hr]
      exact (L3 n t j hn hj).symm

theorem L5 : ∀ (n t : Nat), 0 < n → n ≤ t →
    (OMA.S_oeis_a334501.bit n t = 0 ↔ (t % n) % 4 = 3) := by
  intro n t hn hnt
  have hj : t % n < n := Nat.mod_lt t hn
  have hbound : 2 * (t % n / 4) + 1 ≤ t := by omega
  have hactive :
      2 * (t % n / 4) + (if (t % n) % 4 = 0 then 0 else 1) ≤ t := by
    split <;> omega
  have hzero (s : Nat) : Nat.testBit s 0 = true ↔ s % 2 = 1 := by
    first
    | (simp [Nat.testBit_eq_decide_div_mod_eq] <;> omega)
    | (simp [Nat.testBit_zero] <;> omega)
    | (simp [Nat.testBit, Nat.and_one_is_mod] <;> omega)
    | exact?
  have hone : OMA.S_oeis_a334501.state n t % 2 = 1 ↔ (t % n) % 4 ≠ 3 := by
    rw [← hzero, (L4 n t hn).2 0 hn]
    simp [hactive]
  unfold OMA.S_oeis_a334501.bit
  constructor
  · intro h
    by_cases h3 : (t % n) % 4 = 3
    · exact h3
    · have h1 := hone.mpr h3
      omega
  · intro h3
    have hne : OMA.S_oeis_a334501.state n t % 2 ≠ 1 :=
      fun h1 => (hone.mp h1) h3
    have hlt : OMA.S_oeis_a334501.state n t % 2 < 2 :=
      Nat.mod_lt _ (by decide)
    omega

theorem L6 : ∀ (n j : Nat), 4 ≤ n → n % 4 ≠ 0 → j < n → ((j % 4 = 3 ∧ ((j + 4) % n) % 4 ≠ 3) ↔ j = 4 * (n / 4) - 1) := by
  intro n j hn hnmod hj
  by_cases h : j + 4 < n
  · rw [Nat.mod_eq_of_lt h]
    have hres : (j + 4) % 4 = j % 4 := by
      simpa using (Nat.add_mod j 4 4)
    constructor
    · intro hp
      exact (hp.2 (hres.trans hp.1)).elim
    · intro he
      exfalso
      omega
  · have hle : n ≤ j + 4 := by omega
    have hlt : j + 4 - n < n := by omega
    have hwrap : (j + 4) % n = j + 4 - n := calc
      (j + 4) % n = (j + 4 - n) % n := Nat.mod_eq_sub_mod hle
      _ = j + 4 - n := Nat.mod_eq_of_lt hlt
    rw [hwrap]
    constructor
    · intro hp
      have hr : j % 4 = 3 := hp.1
      have hlo : j / 4 < n / 4 := by omega
      have hhi : n / 4 ≤ j / 4 + 1 := by omega
      omega
    · intro he
      have hrepr : j = 4 * (n / 4 - 1) + 3 := by omega
      have hr : j % 4 = 3 := by
        rw [hrepr, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul] <;> decide
      have hsmall : j + 4 - n < 3 := by omega
      have hsmall' : j + 4 - n < 4 := by omega
      refine ⟨hr, ?_⟩
      rw [Nat.mod_eq_of_lt hsmall']
      omega

theorem L7 : ∀ (n : Nat), 0 < n → OMA.S_oeis_a334501.Eventual n (if n < 4 then 1 else if n % 4 = 0 then 4 else n) := by
  intro n hn
  let p := if n < 4 then 1 else if n % 4 = 0 then 4 else n
  change 0 < p ∧ ∃ start, ∀ t, start ≤ t →
    OMA.S_oeis_a334501.bit n (t + p) = OMA.S_oeis_a334501.bit n t
  refine ⟨?_, n, ?_⟩
  · by_cases hs : n < 4
    · simp [p, hs]
    · by_cases hd : n % 4 = 0 <;> simp [p, hs, hd, hn]
  · intro t ht
    have htp : n ≤ t + p := by omega
    have hadd (m : Nat) : (t + m) % m = t % m := by
      simpa only [Nat.mod_self, Nat.add_zero, Nat.mod_mod] using
        (Nat.add_mod t m m)
    have hres : ((t + p) % n) % 4 = 3 ↔ (t % n) % 4 = 3 := by
      by_cases hs : n < 4
      · simp only [p, if_pos hs]
        have hne (u : Nat) : (u % n) % 4 ≠ 3 := by
          have hu := Nat.mod_lt u hn
          rw [Nat.mod_eq_of_lt (Nat.lt_trans hu hs)]
          omega
        exact ⟨fun h => (hne (t + 1) h).elim, fun h => (hne t h).elim⟩
      · by_cases hd : n % 4 = 0
        · simp only [p, if_neg hs, if_pos hd]
          have hdvd : 4 ∣ n := Nat.dvd_of_mod_eq_zero hd
          have hm (u : Nat) : (u % n) % 4 = u % 4 := by
            apply Nat.mod_mod_of_dvd
            exact hdvd
          rw [hm (t + 4), hm t, hadd 4]
        · simp only [p, if_neg hs, if_neg hd, hadd n]
    have hz : OMA.S_oeis_a334501.bit n (t + p) = 0 ↔
        OMA.S_oeis_a334501.bit n t = 0 :=
      (L5 n (t + p) hn htp).trans (hres.trans (L5 n t hn ht).symm)
    have hbound (u : Nat) : OMA.S_oeis_a334501.bit n u < 2 := by
      unfold OMA.S_oeis_a334501.bit
      exact Nat.mod_lt _ (by decide)
    by_cases hzero : OMA.S_oeis_a334501.bit n (t + p) = 0
    · exact hzero.trans (hz.mp hzero).symm
    · have hnonzero : OMA.S_oeis_a334501.bit n t ≠ 0 :=
        fun h => hzero (hz.mpr h)
      have hl := hbound (t + p)
      have hr := hbound t
      omega

theorem L8_aux1 (m r p : Nat) (hm : 0 < m) (hr : r < m) (hp : 0 < p)
    (h : (r + p % m) % m = r) : m ≤ p := by
  have hpm : p % m < m := Nat.mod_lt _ hm
  have hz : p % m = 0 := by
    by_cases hs : r + p % m < m
    · rw [Nat.mod_eq_of_lt hs] at h
      omega
    · have hle : m ≤ r + p % m := by omega
      have hlt : r + p % m - m < m := by omega
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt] at h
      omega
  by_cases hlt : p < m
  · rw [Nat.mod_eq_of_lt hlt] at hz
    omega
  · omega

theorem L8 : ∀ (n p : Nat), 0 < n → OMA.S_oeis_a334501.Eventual n p →
    (if n < 4 then 1 else if n % 4 = 0 then 4 else n) ≤ p := by
  intro n p hn he
  unfold OMA.S_oeis_a334501.Eventual at he
  obtain ⟨hp, start, hper⟩ := he
  by_cases hsmall : n < 4
  · rw [if_pos hsmall]
    omega
  rw [if_neg hsmall]
  have hn4 : 4 ≤ n := by omega
  let r := if n % 4 = 0 then 3 else 4 * (n / 4) - 1
  have hr : r < n := by
    dsimp only [r]
    split <;> omega
  let t := (n + start) * n + r
  have htr : t % n = r := by
    have hm : ((n + start) * n) % n = 0 := by
      rw [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
    calc
      t % n = (((n + start) * n) % n + r % n) % n := Nat.add_mod _ _ _
      _ = r := by simp only [hm, Nat.zero_add, Nat.mod_eq_of_lt hr]
  have hmul : n + start ≤ (n + start) * n := by
    calc
      n + start = (n + start) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + start) * n := Nat.mul_le_mul_left _ (by omega)
  have ht : n + start ≤ t := by
    change n + start ≤ (n + start) * n + r
    omega
  have hnt : n ≤ t := by omega
  have hst : start ≤ t := by omega
  by_cases hd : n % 4 = 0
  · rw [if_pos hd]
    have hdown (u : Nat) : (u % n) % 4 = u % 4 := by
      apply Nat.mod_mod_of_dvd
      exact Nat.dvd_of_mod_eq_zero hd
    have htres : t % n = 3 := htr.trans (by simp only [r, if_pos hd])
    have htzel : (t % n) % 4 = 3 := by
      rw [htres] <;> decide
    have hz := (L5 n t hn hnt).2 htzel
    have hzp := (hper t hst).trans hz
    have htp : (t + p) % 4 = 3 :=
      (hdown (t + p)).symm.trans ((L5 n (t + p) hn (by omega)).1 hzp)
    have ht4 : t % 4 = 3 := (hdown t).symm.trans htzel
    apply L8_aux1 4 3 p (by decide) (by decide) hp
    calc
      (3 + p % 4) % 4 = (t + p) % 4 := by rw [Nat.add_mod t p 4, ht4]
      _ = 3 := htp
  · rw [if_neg hd]
    have hre : r = 4 * (n / 4) - 1 := by simp only [r, if_neg hd]
    have hmarker (u : Nat) (hu : n ≤ u) :
        (OMA.S_oeis_a334501.bit n u = 0 ∧
          OMA.S_oeis_a334501.bit n (u + 4) ≠ 0) ↔ u % n = r := by
      have hu4 : n ≤ u + 4 := by omega
      have hshift : (u + 4) % n = (u % n + 4) % n := by
        calc
          (u + 4) % n = (u % n + 4 % n) % n := Nat.add_mod _ _ _
          _ = (u % n + 4) % n := by
            rw [Nat.add_mod (u % n) 4 n, Nat.mod_mod]
      have hnonzero :
          OMA.S_oeis_a334501.bit n (u + 4) ≠ 0 ↔ ((u + 4) % n) % 4 ≠ 3 :=
        not_congr (L5 n (u + 4) hn hu4)
      rw [L5 n u hn hu, hnonzero, hshift, hre]
      exact L6 n (u % n) hn4 hd (Nat.mod_lt _ hn)
    have hmark := (hmarker t hnt).2 htr
    have hmarkp :
        OMA.S_oeis_a334501.bit n (t + p) = 0 ∧
          OMA.S_oeis_a334501.bit n (t + p + 4) ≠ 0 := by
      have heq : t + p + 4 = t + 4 + p := by omega
      rw [heq, hper (t + 4) (by omega), hper t hst]
      exact hmark
    have htpr := (hmarker (t + p) (by omega)).1 hmarkp
    apply L8_aux1 n r p hn hr hp
    calc
      (r + p % n) % n = (t + p) % n := by rw [Nat.add_mod t p n, htr]
      _ = r := htpr

theorem L9 : ∀ (n : Nat), OMA.S_oeis_a334501.a n = (if n = 0 then 0 else if n < 4 then 1 else if n % 4 = 0 then 4 else n) := by
  intro n
  classical
  by_cases hn : n = 0
  · simp [OMA.S_oeis_a334501.a, hn]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let p : Nat := if n < 4 then 1 else if n % 4 = 0 then 4 else n
    have hp : OMA.S_oeis_a334501.Fundamental n p :=
      ⟨L7 n hnpos, fun q hq => L8 n q hnpos hq⟩
    have hex : ∃ q, OMA.S_oeis_a334501.Fundamental n q := ⟨p, hp⟩
    have hc : OMA.S_oeis_a334501.Fundamental n (Classical.choose hex) :=
      Classical.choose_spec hex
    unfold OMA.S_oeis_a334501.a
    simp only [if_neg hn, dif_pos hex]
    change Classical.choose hex = p
    have hcp : Classical.choose hex ≤ p := hc.2 p hp.1
    have hpc : p ≤ Classical.choose hex := hp.2 (Classical.choose hex) hc.1
    omega

theorem L10 : OMA.S_oeis_a334501.generatingFunction := by
  unfold OMA.S_oeis_a334501.generatingFunction
  intro n
  by_cases hn : n < 12
  · have hs : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
        n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by
      omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [L9] <;> decide
  · have h4 : 4 ≤ n := by omega
    have h8 : 8 ≤ n := by omega
    have hnum : OMA.S_oeis_a334501.numerator n = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 12 := ⟨n - 12, by omega⟩
      rfl
    have hz : n ≠ 0 := by omega
    have hz4 : n - 4 ≠ 0 := by omega
    have hz8 : n - 8 ≠ 0 := by omega
    have hs : ¬ n < 4 := by omega
    have hs4 : ¬ n - 4 < 4 := by omega
    have hs8 : ¬ n - 8 < 4 := by omega
    have hm4 : (n - 4) % 4 = n % 4 := by omega
    have hm8 : (n - 8) % 4 = n % 4 := by omega
    simp only [if_pos h4, if_pos h8, L9, if_neg hz, if_neg hz4, if_neg hz8,
      if_neg hs, if_neg hs4, if_neg hs8, hm4, hm8, hnum]
    by_cases h : n % 4 = 0
    · simp only [if_pos h] <;> decide
    · simp only [if_neg h] <;> omega

theorem OMA.solution : OMA.R_oeis_a334501_R1.H1 := by
  exact L10
