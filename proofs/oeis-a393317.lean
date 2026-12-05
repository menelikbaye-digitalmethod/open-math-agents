import OMAStatements.S_oeis_a393317

/-!
# Proof of OEIS A393317 (Worst-case halting times of all 4,096 Wolfram (2,2) Turing machines)

We prove M. F. Hasler's 2026 conjecture for all 4,096 two-state, two-symbol Wolfram Turing
machines on one-sided n-bit binary inputs (n >= 1):
1. Machines 378 and 1351 attain exact worst-case runtime 2^(n+2) - 3 on all-ones inputs 2^n - 1.
2. Machine 1447 attains exact worst-case runtime 2*(n+2)^2 - 1 on all-ones inputs 2^n - 1.
3. Across all 4,096 rules, the maximum halting time on n-bit inputs is 2*(n+2)^2 - 1 for
   1 <= n <= 4 and 2^(n+2) - 3 for n >= 5.

## Proof Architecture
- **Sections 1-2 (2,620 rules)**: Five O(1) symbolic machine classes proved universally
  (1-step halters, no-outward divergers, single-state A machines, absorbing-state B machines
  including exact allOnesWorst for rule 1447, and Mechanism-A quadratic machines via W1).
- **Sections 3-5 (19 special rules)**: Exact proofs for the 8 exponential binary counters
  (including exact allOnesWorst for 378 and 1351), 5 linear machines, and 6 Mechanism-B
  quadratic machines (shared Phase-1 potential + Phase-2 bounce recurrences + small-n checks).
- **Sections 6-7 (1,457 rules)**: Sound abstract-interpretation certificate engine over
  32-, 144-, and 624-state finite tape abstractions with monotonic multi-phase linear
  potentials, verified in Lean's kernel via split balanced BSTs (`decide`, no `native_decide`).
-/

namespace A393317Proof

open OMA.S_oeis_a393317

/-! ## Section 1: Bounds, Runs, and Tape Measures -/

def bound (n : ℕ) : ℕ :=
  if n < 5 then 2 * (n + 2) ^ 2 - 1 else 2 ^ (n + 2) - 3

lemma le_quad_sub_one {X n : ℕ} (h : X + 1 ≤ 2 * (n + 2) * (n + 2)) :
    X ≤ 2 * (n + 2) ^ 2 - 1 := by
  have hsq : 2 * (n + 2) ^ 2 = 2 * (n + 2) * (n + 2) := by ring
  omega

lemma quad_le_exp_five {n : ℕ} (hn : 5 ≤ n) : 2 * (n + 2) ^ 2 - 1 ≤ 2 ^ (n + 2) - 3 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 4 * k + 10 ≤ 2 ^ (k + 2) := by
      clear ih
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ihm =>
        have h1 : 4 ≤ 2 ^ (m + 2) := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ m + 2 by omega)
          omega
        calc 4 * (m + 1) + 10 = (4 * m + 10) + 4 := by ring
          _ ≤ 2 ^ (m + 2) + 2 ^ (m + 2) := by omega
          _ = 2 ^ (m + 1 + 2) := by ring
    have hge : 3 ≤ 2 ^ (k + 2) := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ k + 2 by omega)
      omega
    have hexp : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) + 2 ^ (k + 2) := by ring
    have hq : 2 * (k + 1 + 2) ^ 2 = 2 * (k + 2) ^ 2 + (4 * k + 10) := by ring
    omega

lemma le_bound_of_quad {n k : ℕ} (hk : k ≤ 2 * (n + 2) ^ 2 - 1) : k ≤ bound n := by
  unfold bound
  split_ifs with h
  · exact hk
  · exact hk.trans (quad_le_exp_five (by omega))

lemma le_bound_of_exp {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2 ^ (n + 2) - 3) : k ≤ bound n := by
  unfold bound
  split_ifs with h
  · interval_cases n <;> omega
  · exact hk

lemma le_bound_of_linear5 {c s n : ℕ} (h5 : c + 5 * s ≤ 125) (hs : s ≤ 128) (hn : 5 ≤ n) :
    c + s * n ≤ bound n := by
  have hge : c + s * n ≤ 2 ^ (n + 2) - 3 := by
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      have h128 : 128 ≤ 2 ^ (k + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 7 ≤ k + 2 by omega)
        simpa using this
      have hexp : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) + 2 ^ (k + 2) := by ring
      have hmul : s * (k + 1) = s * k + s := by ring
      omega
  unfold bound
  split_ifs with h
  · omega
  · exact hge

lemma le_bound_of_linear1 {c s n : ℕ}
    (h1 : c + s ≤ 17) (h2 : c + 2 * s ≤ 31) (h3 : c + 3 * s ≤ 49)
    (h4 : c + 4 * s ≤ 71) (h5 : c + 5 * s ≤ 125) (hs : s ≤ 128) (hn : 0 < n) :
    c + s * n ≤ bound n := by
  by_cases hlt : n < 5
  · unfold bound
    rw [if_pos hlt]
    interval_cases n <;> omega
  · exact le_bound_of_linear5 h5 hs (by omega)

/-! ### Runs lemmas -/

lemma Runs.trans' {r : ℕ} {c d : Config} {t s : ℕ} {z : Option Config}
    (h1 : Runs r c t (some d)) (h2 : Runs r d s z) : Runs r c (t + s) z := by
  generalize hz : (some d : Option Config) = w at h1
  induction h1 generalizing d with
  | one c' =>
    rw [Nat.one_add]
    exact Runs.more hz.symm h2
  | more hs _ ih =>
    rw [Nat.add_right_comm]
    exact Runs.more hs (ih h2 hz)

lemma Runs.inv_halt_aux {r : ℕ} {c : Config} {k : ℕ} {z : Option Config}
    (h : Runs r c k z) (hz : z = none) :
    (k = 1 ∧ step r c = none) ∨ (∃ d t, k = t + 1 ∧ step r c = some d ∧ Runs r d t none) := by
  cases h with
  | one => exact Or.inl ⟨rfl, hz⟩
  | more hs hr => exact Or.inr ⟨_, _, rfl, hs, hz ▸ hr⟩

lemma Runs.inv_halt {r : ℕ} {c : Config} {k : ℕ} (h : Runs r c k none) :
    (k = 1 ∧ step r c = none) ∨ (∃ d t, k = t + 1 ∧ step r c = some d ∧ Runs r d t none) :=
  Runs.inv_halt_aux h rfl

lemma Runs.split {r : ℕ} {c d : Config} {t k : ℕ}
    (h1 : Runs r c t (some d)) (h2 : Runs r c k none) :
    ∃ k', k = t + k' ∧ Runs r d k' none := by
  generalize hz : (some d : Option Config) = w at h1
  induction h1 generalizing d k with
  | one c' =>
    rcases Runs.inv_halt h2 with ⟨_, hnone⟩ | ⟨d', t', hk, hs, hr⟩
    · rw [← hz] at hnone; cases hnone
    · rw [← hz] at hs; injection hs with hdd; subst hdd
      exact ⟨t', by omega, hr⟩
  | more hs _ ih =>
    rcases Runs.inv_halt h2 with ⟨_, hnone⟩ | ⟨d', t', hk, hs', hr⟩
    · rw [hs] at hnone; cases hnone
    · rw [hs] at hs'; injection hs' with hdd; subst hdd
      obtain ⟨k', hk', hrem⟩ := ih hr hz
      exact ⟨k', by omega, hrem⟩

lemma Runs.det_halt {r : ℕ} {c : Config} {k1 k2 : ℕ}
    (h1 : Runs r c k1 none) (h2 : Runs r c k2 none) : k1 = k2 := by
  generalize hz1 : (none : Option Config) = z1 at h1
  induction h1 generalizing k2 with
  | one c' =>
    rcases Runs.inv_halt h2 with ⟨hk2, _⟩ | ⟨_, _, _, hs, _⟩
    · exact hk2.symm
    · rw [← hz1] at hs; cases hs
  | more hs _ ih =>
    rcases Runs.inv_halt h2 with ⟨_, hnone⟩ | ⟨d', t', hk2, hs', hr⟩
    · rw [hs] at hnone; cases hnone
    · rw [hs] at hs'; injection hs' with hdd; subst hdd
      rw [ih hr hz1, hk2]

lemma Runs.never_halts {r : ℕ} (I : Config → Prop)
    (hstep : ∀ c, I c → ∃ d, step r c = some d ∧ I d)
    {c : Config} {k : ℕ} (hc : I c) (hrun : Runs r c k none) : False := by
  generalize hz : (none : Option Config) = z at hrun
  induction hrun with
  | one c' =>
    obtain ⟨d, hd, _⟩ := hstep c' hc
    rw [hd] at hz
    cases hz
  | more hs _ ih =>
    obtain ⟨d, hd, hId⟩ := hstep _ hc
    rw [hs] at hd
    injection hd with hdd
    subst hdd
    exact ih hId hz

lemma Runs.potential {r : ℕ} (P D : Config → Prop) (Φ : Config → ℕ)
    (hD : ∀ c, D c → ∃ d, step r c = some d ∧ D d)
    (hstep : ∀ c, P c → ¬ D c →
      (step r c = none → 1 ≤ Φ c) ∧
      (∀ d, step r c = some d → P d ∧ (D d ∨ Φ d + 1 ≤ Φ c)))
    {c : Config} {k : ℕ} (hP : P c) (hrun : Runs r c k none) : k ≤ Φ c := by
  generalize hz : (none : Option Config) = z at hrun
  induction hrun with
  | one c' =>
    by_cases hDc : D c'
    · exact False.elim (Runs.never_halts D hD hDc (hz ▸ Runs.one c'))
    · exact (hstep c' hP hDc).1 hz.symm
  | more hs hr ih =>
    rename_i c' d' t' _
    by_cases hDc : D c'
    · exact False.elim (Runs.never_halts D hD hDc (Runs.more hs (hz ▸ hr)))
    · obtain ⟨hPd, hdec⟩ := (hstep c' hP hDc).2 d' hs
      rcases hdec with hDd | hle
      · exact False.elim (Runs.never_halts D hD hDd (hz ▸ hr))
      · have := ih hPd hz
        omega

lemma replicate_append_cons {α : Type*} (k : ℕ) (w : α) (L : List α) :
    List.replicate k w ++ (w :: L) = List.replicate (k + 1) w ++ L := by
  induction k with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

/-! ### Tape Measures -/

def hLen : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => hLen ((n + 2) / 2) + 1

def popc : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popc ((n + 1) / 2)

def hZeros (h : ℕ) : ℕ := hLen h - popc h

def bitlen : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitlen ((n + 1) / 2) + 1

def hZStrict (h : ℕ) : ℕ := bitlen h - popc h

def c0 (L : List Bool) : ℕ := L.count false
def c1 (L : List Bool) : ℕ := L.count true

lemma hLen_ge_one (h : ℕ) : 1 ≤ hLen h := by
  match h with
  | 0 => simp [hLen]
  | 1 => simp [hLen]
  | n + 2 => simp [hLen]

lemma hLen_div2 {h : ℕ} (hh : 2 ≤ h) : hLen h = hLen (h / 2) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [hLen]

lemma hLen_two_mul_add {h b : ℕ} (hh : 1 ≤ h) (hb : b < 2) :
    hLen (2 * h + b) = hLen h + 1 := by
  have hge : 2 ≤ 2 * h + b := by omega
  rw [hLen_div2 hge]
  have hdiv : (2 * h + b) / 2 = h := by omega
  rw [hdiv]

lemma popc_two_mul_add (h : ℕ) {b : ℕ} (hb : b < 2) :
    popc (2 * h + b) = b + popc h := by
  by_cases hz : 2 * h + b = 0
  · have hh : h = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hh; subst hb0; simp [popc]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [Nat.succ_eq_add_one] at hm
    rw [hm, popc, ← hm]
    have hmod : (2 * h + b) % 2 = b := by omega
    have hdiv : (2 * h + b) / 2 = h := by omega
    rw [hmod, hdiv]

lemma popc_div2 (h : ℕ) : popc h = h % 2 + popc (h / 2) := by
  have h1 := popc_two_mul_add (h / 2) (Nat.mod_lt h (by norm_num))
  have h2 : 2 * (h / 2) + h % 2 = h := Nat.div_add_mod h 2
  rw [h2] at h1
  exact h1

lemma popc_le_bitlen (h : ℕ) : popc h ≤ bitlen h := by
  induction h using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [popc, bitlen]
    | m + 1 =>
      rw [popc, bitlen]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by norm_num)
      have := ih _ hlt
      omega

lemma bitlen_le_hLen (h : ℕ) : bitlen h ≤ hLen h := by
  induction h using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [bitlen, hLen]
    | 1 => simp [bitlen, hLen]
    | m + 2 =>
      rw [hLen, show m + 2 = (m + 1) + 1 from rfl, bitlen]
      have hlt : (m + 1 + 1) / 2 < m + 2 := Nat.div_lt_self (by omega) (by norm_num)
      have := ih _ hlt
      have heq : m + 1 + 1 = m + 2 := rfl
      rw [heq] at this ⊢
      omega

lemma popc_le_hLen (h : ℕ) : popc h ≤ hLen h :=
  (popc_le_bitlen h).trans (bitlen_le_hLen h)

lemma hZeros_add_popc (h : ℕ) : hZeros h + popc h = hLen h :=
  Nat.sub_add_cancel (popc_le_hLen h)

lemma bitlen_eq_hLen {h : ℕ} (hh : 0 < h) : bitlen h = hLen h := by
  induction h using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => simp [bitlen, hLen]
    | m + 2 =>
      rw [bitlen, hLen]
      have hlt : (m + 2) / 2 < m + 2 := Nat.div_lt_self (by omega) (by norm_num)
      have hpos : 0 < (m + 2) / 2 := by omega
      rw [ih _ hlt hpos]

lemma bitlen_two_mul_add {h b : ℕ} (hb : b < 2) (hpos : 0 < 2 * h + b) :
    bitlen (2 * h + b) = bitlen h + 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * h + b ≠ 0)
  rw [Nat.succ_eq_add_one] at hm
  rw [hm, bitlen, ← hm]
  have hdiv : (2 * h + b) / 2 = h := by omega
  rw [hdiv]

lemma bitlen_le_of_lt_pow {h n : ℕ} (hh : h < 2 ^ n) : bitlen h ≤ n := by
  induction n generalizing h with
  | zero =>
    have : h = 0 := by omega
    subst this; simp [bitlen]
  | succ m ih =>
    match h with
    | 0 => simp [bitlen]
    | k + 1 =>
      rw [bitlen]
      have hdiv : (k + 1) / 2 < 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      have := ih hdiv
      omega

lemma lt_two_pow_bitlen (q : ℕ) : q < 2 ^ bitlen q := by
  induction q using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [bitlen]
    | m' + 1 =>
      rw [bitlen]
      have hlt : (m' + 1) / 2 < m' + 1 := Nat.div_lt_self (by omega) (by norm_num)
      have := ih _ hlt
      have : 2 ^ (bitlen ((m' + 1) / 2) + 1) = 2 * 2 ^ bitlen ((m' + 1) / 2) := by ring
      omega

lemma hLen_le_of_lt_pow {h n : ℕ} (hn : 0 < n) (hh : h < 2 ^ n) : hLen h ≤ n := by
  by_cases h0 : h = 0
  · subst h0; simp [hLen]; omega
  · rw [← bitlen_eq_hLen (by omega)]
    exact bitlen_le_of_lt_pow hh

lemma c0_add_c1 (L : List Bool) : c0 L + c1 L = L.length := by
  induction L with
  | nil => simp [c0, c1]
  | cons b L ih =>
    cases b
    · simp only [c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true), List.length_cons] at ih ⊢; omega
    · simp only [c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false), List.length_cons] at ih ⊢; omega

lemma hLen_out_ge2 {h : ℕ} (hh : 2 ≤ h) (w b : Bool) :
    hLen (2 * (2 * (h / 2) + w.toNat) + b.toNat) = hLen h + 1 := by
  have h1 : 1 ≤ h / 2 := by omega
  have h2 : 1 ≤ 2 * (h / 2) + w.toNat := by omega
  rw [hLen_two_mul_add h2 (by cases b <;> decide)]
  rw [hLen_two_mul_add h1 (by cases w <;> decide)]
  rw [hLen_div2 hh]

lemma hLen_out_le (h : ℕ) (w b : Bool) :
    hLen (2 * (2 * (h / 2) + w.toNat) + b.toNat) ≤ hLen h + 1 := by
  by_cases hh : 2 ≤ h
  · rw [hLen_out_ge2 hh w b]
  · interval_cases h <;> cases w <;> cases b <;> simp [hLen]

lemma popc_out (h : ℕ) (w b : Bool) :
    popc (2 * (2 * (h / 2) + w.toNat) + b.toNat) + h % 2 = popc h + w.toNat + b.toNat := by
  rw [popc_two_mul_add _ (by cases b <;> decide)]
  rw [popc_two_mul_add _ (by cases w <;> decide)]
  have := popc_div2 h
  omega

/-! ### Weighted 1-bit potential `W1` for Mechanism A and B46 -/

def W1aux (o : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (if (n + 1) % 2 = 1 then o else 0) + W1aux (o + 1) ((n + 1) / 2)

def W1 (L : List Bool) (h : ℕ) : ℕ := W1aux (L.length + 1) h

lemma W1aux_two_mul_add (o h : ℕ) {b : ℕ} (hb : b < 2) :
    W1aux o (2 * h + b) = (if b = 1 then o else 0) + W1aux (o + 1) h := by
  by_cases hz : 2 * h + b = 0
  · have hh : h = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hh; subst hb0; simp [W1aux]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [Nat.succ_eq_add_one] at hm
    rw [hm, W1aux, ← hm]
    have hmod : (2 * h + b) % 2 = b := by omega
    have hdiv : (2 * h + b) / 2 = h := by omega
    rw [hmod, hdiv]

lemma W1aux_div2 (o h : ℕ) :
    W1aux o h = (if h % 2 = 1 then o else 0) + W1aux (o + 1) (h / 2) := by
  have h1 := W1aux_two_mul_add o (h / 2) (Nat.mod_lt h (by norm_num))
  have h2 : 2 * (h / 2) + h % 2 = h := Nat.div_add_mod h 2
  rw [h2] at h1
  exact h1

lemma W1_in (L : List Bool) (w : Bool) (h : ℕ) :
    W1 (w :: L) (h / 2) + (if h % 2 = 1 then L.length + 1 else 0) = W1 L h := by
  simp only [W1, List.length_cons]
  have := W1aux_div2 (L.length + 1) h
  omega

lemma W1_out_write0 (L : List Bool) (b : Bool) {h : ℕ} (hodd : h % 2 = 1) :
    W1 L (2 * (2 * (h / 2) + 0) + b.toNat) + 1 ≤ W1 (b :: L) h := by
  simp only [W1, List.length_cons]
  rw [W1aux_two_mul_add _ _ (by cases b <;> decide)]
  rw [W1aux_two_mul_add _ _ (by norm_num : 0 < 2)]
  have h1 := W1aux_div2 (L.length + 1 + 1) h
  rw [hodd] at h1
  simp only [↓reduceIte] at h1
  cases b <;> simp <;> omega

lemma W1_out_any (L : List Bool) (w b : Bool) (h : ℕ) :
    W1 L (2 * (2 * (h / 2) + w.toNat) + b.toNat) ≤ W1 (b :: L) h + (L.length + 2) + (L.length + 1) := by
  simp only [W1, List.length_cons]
  rw [W1aux_two_mul_add _ _ (by cases b <;> decide)]
  rw [W1aux_two_mul_add _ _ (by cases w <;> decide)]
  have h1 := W1aux_div2 (L.length + 1 + 1) h
  cases w <;> cases b <;> simp at h1 ⊢ <;> omega

lemma two_mul_W1aux_le {o h n : ℕ} (hh : h < 2 ^ n) :
    2 * W1aux o h ≤ n * (2 * o + n - 1) := by
  induction n generalizing o h with
  | zero =>
    have : h = 0 := by omega
    subst this; simp [W1aux]
  | succ m ih =>
    rw [W1aux_div2 o h]
    have hdiv : h / 2 < 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have hih := ih (o := o + 1) hdiv
    have hbit : (if h % 2 = 1 then o else 0) ≤ o := by split_ifs <;> omega
    have hcalc : (m + 1) * (2 * o + (m + 1) - 1) = 2 * o + m * (2 * (o + 1) + m - 1) := by
      cases m with
      | zero => simp
      | succ k =>
        have h1 : 2 * (o + 1) + (k + 1) - 1 = 2 * o + k + 2 := by omega
        have h2 : 2 * o + (k + 1 + 1) - 1 = 2 * o + k + 1 := by omega
        rw [h1, h2]; ring
    omega

lemma two_mul_W1_nil_le {h n : ℕ} (hh : h < 2 ^ n) :
    2 * W1 [] h ≤ n * (n + 1) := by
  have := two_mul_W1aux_le (o := 1) hh
  simp only [W1, List.length_nil]
  cases n with
  | zero => simp at this ⊢; exact this
  | succ m =>
    have h1 : 2 * 1 + (m + 1) - 1 = m + 2 := by omega
    rw [h1] at this
    exact this

/-! ## Section 2: O(1) Symbolic Classes (2,620 / 4,096 rules) -/

def trDigit (rule : ℕ) (sb : Bool) (rd : ℕ) : ℕ :=
  rule / 8 ^ ((if sb then 0 else 2) + rd) % 8

def trStateB (rule : ℕ) (sb : Bool) (rd : ℕ) : Bool :=
  decide (4 ≤ trDigit rule sb rd)

def trWrite (rule : ℕ) (sb : Bool) (rd : ℕ) : Bool :=
  decide (2 ≤ trDigit rule sb rd % 4)

def trOut (rule : ℕ) (sb : Bool) (rd : ℕ) : Bool :=
  decide (trDigit rule sb rd % 2 = 1)

lemma step_eq_if (rule : ℕ) (c : Config) :
    step rule c =
      if trOut rule c.stateB (c.high % 2) then
        outward (trStateB rule c.stateB (c.high % 2))
          (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) c.lower
      else
        some ⟨trStateB rule c.stateB (c.high % 2),
          trWrite rule c.stateB (c.high % 2) :: c.lower, c.high / 2⟩ := by
  unfold step trOut trStateB trWrite trDigit
  simp only [decide_eq_true_eq]

/-! ### Class 0a: 1-step halters (A0.out ∧ A1.out, 1,024 rules) -/

def is1Step (rule : ℕ) : Bool :=
  trOut rule false 0 && trOut rule false 1

lemma bound_of_is1Step {rule n input k : ℕ}
    (h1 : is1Step rule = true) (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ bound n := by
  simp only [is1Step, Bool.and_eq_true] at h1
  have hstep : step rule ⟨false, [], input⟩ = none := by
    rw [step_eq_if]
    have hmod : input % 2 = 0 ∨ input % 2 = 1 := by omega
    rcases hmod with hm | hm <;> simp [hm, h1.1, h1.2, outward]
  have heq : k = 1 := Runs.det_halt hrun (hstep ▸ Runs.one _)
  subst heq
  exact le_bound_of_quad (le_quad_sub_one (by nlinarith))

/-! ### Class 0b: No reachable outward transitions (448 rules) -/

def isNoOut (rule : ℕ) : Bool :=
  !trOut rule false 0 && !trOut rule false 1 &&
  ((!trStateB rule false 0 && !trStateB rule false 1) ||
   (!trOut rule true 0 && !trOut rule true 1))

lemma never_of_isNoOut {rule input k : ℕ}
    (hno : isNoOut rule = true) (hrun : Runs rule ⟨false, [], input⟩ k none) : False := by
  simp only [isNoOut, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hno
  obtain ⟨⟨ha0, ha1⟩, hrest⟩ := hno
  rcases hrest with ⟨hsa0, hsa1⟩ | ⟨hb0, hb1⟩
  · refine Runs.never_halts (fun c => c.stateB = false) ?_ rfl hrun
    intro c hc
    rw [step_eq_if, hc]
    have hmod : c.high % 2 = 0 ∨ c.high % 2 = 1 := by omega
    rcases hmod with hm | hm <;> simp [hm, ha0, ha1, hsa0, hsa1]
  · refine Runs.never_halts (fun _ => True) ?_ trivial hrun
    intro c _
    rw [step_eq_if]
    have hmod : c.high % 2 = 0 ∨ c.high % 2 = 1 := by omega
    cases hc : c.stateB <;> rcases hmod with hm | hm <;> simp [hm, ha0, ha1, hb0, hb1]

/-! ### Class 0e: Mechanism A (¬A0.out ∧ ¬B0.out ∧ ¬A1.w ∧ ¬B1.w, 256 rules) -/

def isMechA (rule : ℕ) : Bool :=
  !trOut rule false 0 && !trOut rule true 0 &&
  !trWrite rule false 1 && !trWrite rule true 1

lemma bound_of_isMechA {rule n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hm : isMechA rule = true) (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ bound n := by
  simp only [isMechA, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨⟨⟨h0a, h0b⟩, hw1a⟩, hw1b⟩ := hm
  have hpot : k ≤ 2 * W1 [] input + hLen input := by
    refine Runs.potential (fun _ => True) (fun c => c.high = 0)
      (fun c => 2 * W1 c.lower c.high + hLen c.high) ?_ ?_ trivial hrun
    · intro c hc
      rw [step_eq_if, hc]
      cases c.stateB <;> simp [h0a, h0b]
    · intro c _ hnz
      have hpos : 0 < c.high := by omega
      constructor
      · intro _
        have := hLen_ge_one c.high
        omega
      · intro d hd
        refine ⟨trivial, ?_⟩
        by_cases hd0 : d.high = 0
        · exact Or.inl hd0
        · right
          rw [step_eq_if] at hd
          by_cases hmod : c.high % 2 = 0
          · have hout : trOut rule c.stateB (c.high % 2) = false := by
              rw [hmod]; cases c.stateB <;> simp [h0a, h0b]
            rw [hout] at hd
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
            subst hd
            dsimp only at hd0 ⊢
            have hge2 : 2 ≤ c.high := by omega
            have hw := W1_in c.lower (trWrite rule c.stateB (c.high % 2)) c.high
            have hl := hLen_div2 hge2
            simp [hmod] at hw ⊢
            omega
          · have hodd : c.high % 2 = 1 := by omega
            have hwr : trWrite rule c.stateB (c.high % 2) = false := by
              rw [hodd]; cases c.stateB <;> simp [hw1a, hw1b]
            by_cases hout : trOut rule c.stateB (c.high % 2) = true
            · rw [hout] at hd
              simp only [↓reduceIte, hwr, Bool.toNat_false] at hd
              cases hL : c.lower with
              | nil => rw [hL] at hd; simp [outward] at hd
              | cons b L' =>
                rw [hL] at hd
                simp only [outward, Option.some.injEq] at hd
                subst hd
                dsimp only at hd0 ⊢
                have hw := W1_out_write0 L' b hodd
                have hl := hLen_out_le c.high false b
                simp only [Bool.toNat_false] at hl
                omega
            · simp only [Bool.not_eq_true] at hout
              rw [hout] at hd
              simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
              subst hd
              dsimp only at hd0 ⊢
              have hge2 : 2 ≤ c.high := by
                by_contra hlt
                have : c.high = 1 := by omega
                simp [this] at hd0
              have hw := W1_in c.lower (trWrite rule c.stateB (c.high % 2)) c.high
              have hl := hLen_div2 hge2
              omega
  have hw := two_mul_W1_nil_le hf.2
  have hl := hLen_le_of_lt_pow hn hf.2
  exact le_bound_of_quad (le_quad_sub_one (by nlinarith))

/-! ### Universal 1-State Machine Theorem (covers ALL 1state_A AND ALL absorbing_B including 1447!) -/

lemma absState_bothOut {rule : ℕ} {st : Bool}
    (hs0 : trStateB rule st 0 = st) (hs1 : trStateB rule st 1 = st)
    (ho0 : trOut rule st 0 = true) (ho1 : trOut rule st 1 = true)
    (L : List Bool) (h : ℕ) :
    Runs rule ⟨st, L, h⟩ (L.length + 1) none := by
  induction L generalizing h with
  | nil =>
    have hstep : step rule ⟨st, [], h⟩ = none := by
      rw [step_eq_if]
      have hm : h % 2 = 0 ∨ h % 2 = 1 := by omega
      rcases hm with hm | hm <;> simp [hm, ho0, ho1, outward]
    exact hstep ▸ Runs.one _
  | cons b L' ih =>
    have hstep : step rule ⟨st, b :: L', h⟩ =
        some ⟨st, L', 2 * (2 * (h / 2) + (trWrite rule st (h % 2)).toNat) + b.toNat⟩ := by
      rw [step_eq_if]
      have hm : h % 2 = 0 ∨ h % 2 = 1 := by omega
      rcases hm with hm | hm <;> simp [hm, ho0, ho1, hs0, hs1, outward]
    exact Runs.more hstep (ih _)

lemma absState_bothIn {rule : ℕ} {st : Bool}
    (hs0 : trStateB rule st 0 = st) (hs1 : trStateB rule st 1 = st)
    (ho0 : trOut rule st 0 = false) (ho1 : trOut rule st 1 = false)
    {L : List Bool} {h k : ℕ} (hrun : Runs rule ⟨st, L, h⟩ k none) : False := by
  refine Runs.never_halts (fun c => c.stateB = st) ?_ rfl hrun
  intro c hc
  rw [step_eq_if, hc]
  have hm : c.high % 2 = 0 ∨ c.high % 2 = 1 := by omega
  rcases hm with hm | hm <;> simp [hm, ho0, ho1, hs0, hs1]

lemma absState_0in0_1out {rule : ℕ} {st : Bool}
    (hs0 : trStateB rule st 0 = st) (hs1 : trStateB rule st 1 = st)
    (hw0 : trWrite rule st 0 = false) (ho0 : trOut rule st 0 = false) (ho1 : trOut rule st 1 = true)
    {L : List Bool} {h k : ℕ} (hrun : Runs rule ⟨st, L, h⟩ k none) :
    k ≤ L.length + 1 := by
  refine Runs.potential (fun c => c.stateB = st)
    (fun c => c.stateB = st ∧ (c.high % 2 = 0 ∨ ∃ L', c.lower = false :: L'))
    (fun c => c.lower.length + 1) ?_ ?_ rfl hrun
  · intro c ⟨hst, hcond⟩
    rw [step_eq_if, hst]
    by_cases hm : c.high % 2 = 0
    · simp only [hm, ho0, Bool.false_eq_true, ↓reduceIte, hs0, hw0]
      exact ⟨_, rfl, rfl, Or.inr ⟨c.lower, rfl⟩⟩
    · have h1 : c.high % 2 = 1 := by omega
      rcases hcond with h0 | ⟨L', hL⟩
      · omega
      · simp only [h1, ho1, ↓reduceIte, hs1, hL, outward, Bool.toNat_false]
        exact ⟨_, rfl, rfl, Or.inl (by dsimp only; omega)⟩
  · intro c hst hnotD
    refine ⟨fun _ => by omega, fun d hd => ?_⟩
    have h1 : c.high % 2 = 1 := by
      by_contra hne
      exact hnotD ⟨hst, Or.inl (by omega)⟩
    rw [step_eq_if, hst, h1, ho1, hs1] at hd
    simp only [↓reduceIte] at hd
    cases hL : c.lower with
    | nil => rw [hL] at hd; simp [outward] at hd
    | cons b L' =>
      rw [hL] at hd; simp only [outward, Option.some.injEq] at hd
      subst hd
      refine ⟨rfl, Or.inr ?_⟩
      dsimp only; simp

lemma absState_0out_1in1 {rule : ℕ} {st : Bool}
    (hs0 : trStateB rule st 0 = st) (hs1 : trStateB rule st 1 = st)
    (ho0 : trOut rule st 0 = true) (hw1 : trWrite rule st 1 = true) (ho1 : trOut rule st 1 = false)
    {L : List Bool} {h k : ℕ} (hrun : Runs rule ⟨st, L, h⟩ k none) :
    k ≤ L.length + 1 := by
  refine Runs.potential (fun c => c.stateB = st)
    (fun c => c.stateB = st ∧ (c.high % 2 = 1 ∨ ∃ L', c.lower = true :: L'))
    (fun c => c.lower.length + 1) ?_ ?_ rfl hrun
  · intro c ⟨hst, hcond⟩
    rw [step_eq_if, hst]
    by_cases hm : c.high % 2 = 1
    · simp only [hm, ho1, Bool.false_eq_true, ↓reduceIte, hs1, hw1]
      exact ⟨_, rfl, rfl, Or.inr ⟨c.lower, rfl⟩⟩
    · have h0 : c.high % 2 = 0 := by omega
      rcases hcond with h1 | ⟨L', hL⟩
      · omega
      · simp only [h0, ho0, ↓reduceIte, hs0, hL, outward, Bool.toNat_true]
        exact ⟨_, rfl, rfl, Or.inl (by dsimp only; omega)⟩
  · intro c hst hnotD
    refine ⟨fun _ => by omega, fun d hd => ?_⟩
    have h0 : c.high % 2 = 0 := by
      by_contra hne
      exact hnotD ⟨hst, Or.inl (by omega)⟩
    rw [step_eq_if, hst, h0, ho0, hs0] at hd
    simp only [↓reduceIte] at hd
    cases hL : c.lower with
    | nil => rw [hL] at hd; simp [outward] at hd
    | cons b L' =>
      rw [hL] at hd; simp only [outward, Option.some.injEq] at hd
      subst hd
      refine ⟨rfl, Or.inr ?_⟩
      dsimp only; simp

lemma absState_B37 {rule : ℕ} {st : Bool}
    (hs0 : trStateB rule st 0 = st) (hs1 : trStateB rule st 1 = st)
    (hw0 : trWrite rule st 0 = false) (ho0 : trOut rule st 0 = true)
    (hw1 : trWrite rule st 1 = false) (ho1 : trOut rule st 1 = false)
    {L : List Bool} {h k : ℕ} (hrun : Runs rule ⟨st, L, h⟩ k none) :
    k ≤ 2 * popc h + 3 * c1 L + c0 L + 1 := by
  refine Runs.potential (fun c => c.stateB = st) (fun _ => False)
    (fun c => 2 * popc c.high + 3 * c1 c.lower + c0 c.lower + 1)
    (fun _ h => h.elim) ?_ rfl hrun
  intro c hst _
  refine ⟨fun _ => by omega, fun d hd => ?_⟩
  rw [step_eq_if, hst] at hd
  by_cases hmod : c.high % 2 = 0
  · simp only [hmod, ho0, ↓reduceIte, hs0, hw0, Bool.toNat_false] at hd
    cases hL : c.lower with
    | nil => rw [hL] at hd; simp [outward] at hd
    | cons b L' =>
      rw [hL] at hd; simp only [outward, Option.some.injEq] at hd
      subst hd
      refine ⟨rfl, Or.inr ?_⟩
      dsimp only
      have hp := popc_out c.high false b
      simp only [hmod, Bool.toNat_false] at hp
      cases b
      · simp only [c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true), Bool.toNat_false] at hp ⊢; omega
      · simp only [c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false), Bool.toNat_true] at hp ⊢; omega
  · have hodd : c.high % 2 = 1 := by omega
    simp only [hodd, ho1, Bool.false_eq_true, ↓reduceIte, hs1, hw1, Option.some.injEq] at hd
    subst hd
    refine ⟨rfl, Or.inr ?_⟩
    dsimp only
    have hp := popc_div2 c.high
    rw [hodd] at hp
    simp only [c0, c1, List.count_cons, beq_self_eq_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
    omega

lemma hZStrict_div2_even {h : ℕ} (hpos : 0 < h) (heven : h % 2 = 0) :
    hZStrict (h / 2) + 1 = hZStrict h := by
  unfold hZStrict
  have hb := bitlen_two_mul_add (h := h / 2) (b := 0) (by norm_num) (by omega)
  have h2 : 2 * (h / 2) + 0 = h := by omega
  rw [h2] at hb
  have hp := popc_div2 h
  rw [heven] at hp
  have hle1 := popc_le_bitlen (h / 2)
  have hle2 := popc_le_bitlen h
  omega

lemma hZStrict_out_write1 {h : ℕ} (hodd : h % 2 = 1) (b : Bool) :
    hZStrict (2 * (2 * (h / 2) + 1) + b.toNat) = hZStrict h + (if b then 0 else 1) := by
  unfold hZStrict
  have hpos1 : 0 < 2 * (h / 2) + 1 := by omega
  have hpos2 : 0 < 2 * (2 * (h / 2) + 1) + b.toNat := by omega
  have hb2 := bitlen_two_mul_add (h := 2 * (h / 2) + 1) (b := b.toNat) (by cases b <;> decide) hpos2
  have hb1 := bitlen_two_mul_add (h := h / 2) (b := 1) (by norm_num) hpos1
  have hbh : bitlen h = bitlen (h / 2) + 1 := by
    have := bitlen_two_mul_add (h := h / 2) (b := 1) (by norm_num) (by omega)
    have h2 : 2 * (h / 2) + 1 = h := by omega
    rwa [h2] at this
  have hp := popc_out h true b
  rw [hodd] at hp
  simp only [Bool.toNat_true] at hp
  have hle1 := popc_le_bitlen h
  have hle2 := popc_le_bitlen (2 * (2 * (h / 2) + 1) + b.toNat)
  cases b <;> simp at hp hb2 ⊢ <;> omega

lemma absState_B62 {rule : ℕ} {st : Bool}
    (hs0 : trStateB rule st 0 = st) (hs1 : trStateB rule st 1 = st)
    (hw0 : trWrite rule st 0 = true) (ho0 : trOut rule st 0 = false)
    (hw1 : trWrite rule st 1 = true) (ho1 : trOut rule st 1 = true)
    {L : List Bool} {h k : ℕ} (hrun : Runs rule ⟨st, L, h⟩ k none) :
    k ≤ 2 * hZStrict h + 3 * c0 L + c1 L + 1 := by
  refine Runs.potential (fun c => c.stateB = st) (fun c => c.stateB = st ∧ c.high = 0)
    (fun c => 2 * hZStrict c.high + 3 * c0 c.lower + c1 c.lower + 1) ?_ ?_ rfl hrun
  · intro c ⟨hst, hz⟩
    rw [step_eq_if, hst, hz]
    simp [ho0, hs0]
  · intro c hst hnotD
    have hpos : 0 < c.high := by
      by_contra hle; exact hnotD ⟨hst, by omega⟩
    refine ⟨fun _ => by omega, fun d hd => ?_⟩
    rw [step_eq_if, hst] at hd
    by_cases hmod : c.high % 2 = 0
    · simp only [hmod, ho0, Bool.false_eq_true, ↓reduceIte, hs0, hw0, Option.some.injEq] at hd
      subst hd
      refine ⟨rfl, Or.inr ?_⟩
      dsimp only
      have hz := hZStrict_div2_even hpos hmod
      simp only [c0, c1, List.count_cons, beq_self_eq_true, beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
      omega
    · have hodd : c.high % 2 = 1 := by omega
      simp only [hodd, ho1, ↓reduceIte, hs1, hw1, Bool.toNat_true] at hd
      cases hL : c.lower with
      | nil => rw [hL] at hd; simp [outward] at hd
      | cons b L' =>
        rw [hL] at hd; simp only [outward, Option.some.injEq] at hd
        subst hd
        refine ⟨rfl, Or.inr ?_⟩
        dsimp only
        have hz := hZStrict_out_write1 hodd b
        cases b
        · simp only [c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true), Bool.toNat_false, Bool.false_eq_true, ↓reduceIte] at hz ⊢; omega
        · simp only [c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false), Bool.toNat_true, ↓reduceIte] at hz ⊢; omega

lemma absState_B46 {rule : ℕ} {st : Bool}
    (hs0 : trStateB rule st 0 = st) (hs1 : trStateB rule st 1 = st)
    (ho0 : trOut rule st 0 = false) (hw1 : trWrite rule st 1 = false) (ho1 : trOut rule st 1 = true)
    {L : List Bool} {h k : ℕ} (hrun : Runs rule ⟨st, L, h⟩ k none) :
    k ≤ 2 * W1 L h + hLen h := by
  refine Runs.potential (fun c => c.stateB = st) (fun c => c.stateB = st ∧ c.high = 0)
    (fun c => 2 * W1 c.lower c.high + hLen c.high) ?_ ?_ rfl hrun
  · intro c ⟨hst, hz⟩
    rw [step_eq_if, hst, hz]
    simp [ho0, hs0]
  · intro c hst hnotD
    have hpos : 0 < c.high := by
      by_contra hle; exact hnotD ⟨hst, by omega⟩
    refine ⟨fun _ => by have := hLen_ge_one c.high; omega, fun d hd => ?_⟩
    rw [step_eq_if, hst] at hd
    by_cases hmod : c.high % 2 = 0
    · simp only [hmod, ho0, Bool.false_eq_true, ↓reduceIte, hs0, Option.some.injEq] at hd
      subst hd
      refine ⟨rfl, Or.inr ?_⟩
      dsimp only
      have hge2 : 2 ≤ c.high := by omega
      have hw := W1_in c.lower (trWrite rule st 0) c.high
      have hl := hLen_div2 hge2
      simp only [hmod] at hw
      omega
    · have hodd : c.high % 2 = 1 := by omega
      simp only [hodd, ho1, ↓reduceIte, hs1, hw1, Bool.toNat_false] at hd
      cases hL : c.lower with
      | nil => rw [hL] at hd; simp [outward] at hd
      | cons b L' =>
        rw [hL] at hd; simp only [outward, Option.some.injEq] at hd
        subst hd
        refine ⟨rfl, Or.inr ?_⟩
        dsimp only
        have hw := W1_out_write0 L' b hodd
        have hl := hLen_out_le c.high false b
        simp only [Bool.toNat_false] at hl
        omega

lemma in_ones_run {rule : ℕ} {st w : Bool}
    (hs1 : trStateB rule st 1 = st) (hw1 : trWrite rule st 1 = w) (ho1 : trOut rule st 1 = false) :
    ∀ (m : ℕ) (L : List Bool) (q : ℕ),
      0 < m →
      Runs rule ⟨st, L, 2 ^ m * (2 * q) + (2 ^ m - 1)⟩ m
        (some ⟨st, List.replicate m w ++ L, 2 * q⟩) := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h2q : 2 ^ (k + 1) * (2 * q) = 2 * (2 ^ k * (2 * q)) := by ring
    have hodd : (2 ^ (k + 1) * (2 * q) + (2 ^ (k + 1) - 1)) % 2 = 1 := by omega
    have hdiv : (2 ^ (k + 1) * (2 * q) + (2 ^ (k + 1) - 1)) / 2 = 2 ^ k * (2 * q) + (2 ^ k - 1) := by omega
    have hstep : step rule ⟨st, L, 2 ^ (k + 1) * (2 * q) + (2 ^ (k + 1) - 1)⟩ =
        some ⟨st, w :: L, 2 ^ k * (2 * q) + (2 ^ k - 1)⟩ := by
      rw [step_eq_if]
      simp only [hodd, ho1, Bool.false_eq_true, ↓reduceIte, hs1, hw1, hdiv]
    cases k with
    | zero =>
      simp only [pow_zero, one_mul, Nat.sub_self, add_zero] at hstep ⊢
      exact hstep ▸ Runs.one _
    | succ k' =>
      have hrem := ih (w :: L) q (by omega)
      rw [replicate_append_cons] at hrem
      exact Runs.more hstep hrem

lemma b39_out_zeros {rule : ℕ} {st : Bool}
    (hs0 : trStateB rule st 0 = st) (hw0 : trWrite rule st 0 = true) (ho0 : trOut rule st 0 = true) :
    ∀ (r : ℕ) (L : List Bool) (q : ℕ),
      0 < r →
      Runs rule ⟨st, List.replicate r false ++ L, 2 * q⟩ r
        (some ⟨st, L, 2 ^ r * (2 * q) + (2 ^ (r + 1) - 2)⟩) := by
  intro r
  induction r with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    have hstep : step rule ⟨st, false :: (List.replicate k false ++ L), 2 * q⟩ =
        some ⟨st, List.replicate k false ++ L, 2 * (2 * q + 1)⟩ := by
      rw [step_eq_if]
      have hm : (2 * q) % 2 = 0 := by omega
      have hd : (2 * q) / 2 = q := by omega
      simp only [hm, ho0, ↓reduceIte, hs0, hw0, hd, Bool.toNat_true, outward, Bool.toNat_false, add_zero]
    cases k with
    | zero =>
      simp only [List.replicate_zero, List.nil_append] at hstep ⊢
      have heq : 2 * (2 * q + 1) = 2 ^ 1 * (2 * q) + (2 ^ 2 - 2) := by omega
      rw [heq] at hstep
      exact hstep ▸ Runs.one _
    | succ k' =>
      have hrem := ih L (2 * q + 1) (by omega)
      have hpow : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow (k' + 1) 2 (by norm_num)
      have h1 : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
      have h2 : 2 ^ (k' + 2 + 1) = 4 * 2 ^ (k' + 1) := by ring
      have h3 : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by ring
      have heq : 2 ^ (k' + 1) * (2 * (2 * q + 1)) + (2 ^ (k' + 1 + 1) - 2) =
          2 ^ (k' + 2) * (2 * q) + (2 ^ (k' + 2 + 1) - 2) := by
        have hmul : 2 ^ (k' + 1) * (2 * (2 * q + 1)) = 2 ^ (k' + 2) * (2 * q) + 2 * 2 ^ (k' + 1) := by
          rw [h1]; ring
        omega
      rw [heq] at hrem
      have hrep : false :: (List.replicate (k' + 1) false ++ L) = List.replicate (k' + 2) false ++ L := rfl
      rw [hrep] at hstep
      exact Runs.more hstep hrem

lemma exists_trailing_ones (h : ℕ) :
    ∃ m q : ℕ, h = 2 ^ m * (2 * q) + (2 ^ m - 1) ∧ m ≤ bitlen h ∧
      (q = 0 → bitlen h = m) ∧ (0 < q → bitlen h = m + 1 + bitlen q) := by
  induction h using Nat.strong_induction_on with
  | h n ih =>
    by_cases hmod : n % 2 = 0
    · refine ⟨0, n / 2, by omega, by omega, ?_, ?_⟩
      · intro hq
        have : n = 0 := by omega
        subst this; simp [bitlen]
      · intro hq
        have hb := bitlen_two_mul_add (h := n / 2) (b := 0) (by norm_num) (by omega)
        have h2 : 2 * (n / 2) + 0 = n := by omega
        rw [h2] at hb
        omega
    · have hodd : n % 2 = 1 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
      obtain ⟨m, q, heq, hm, hq0, hqp⟩ := ih (n / 2) hlt
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      have hb : bitlen n = bitlen (n / 2) + 1 := by
        have := bitlen_two_mul_add (h := n / 2) (b := 1) (by norm_num) (by omega)
        have h2 : 2 * (n / 2) + 1 = n := by omega
        rwa [h2] at this
      have h2p : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have h2q : 2 ^ (m + 1) * (2 * q) = 2 * (2 ^ m * (2 * q)) := by ring
      refine ⟨m + 1, q, by omega, by omega, ?_, ?_⟩
      · intro h0; have := hq0 h0; omega
      · intro hp; have := hqp hp; omega

lemma list_split_first_true (L : List Bool) :
    (L = List.replicate L.length false ∧ c1 L = 0) ∨
    (∃ r L', L = List.replicate r false ++ (true :: L') ∧ c1 L = c1 L' + 1 ∧ L.length = r + 1 + L'.length) := by
  induction L with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons b L ih =>
    cases b with
    | true =>
      right
      refine ⟨0, L, rfl, ?_, by simp; omega⟩
      simp [c1, List.count_cons_self]
    | false =>
      rcases ih with ⟨hrep, hc⟩ | ⟨r, L', hrep, hc, hlen⟩
      · left
        refine ⟨?_, ?_⟩
        · simp only [List.length_cons, List.replicate_succ]; exact congrArg (false :: ·) hrep
        · simp only [c1, List.count_cons_of_ne (by decide : false ≠ true)] at hc ⊢; exact hc
      · right
        refine ⟨r + 1, L', ?_, ?_, ?_⟩
        · rw [List.replicate_succ, List.cons_append]; exact congrArg (false :: ·) hrep
        · simp only [c1, List.count_cons_of_ne (by decide : false ≠ true)] at hc ⊢; exact hc
        · simp [hlen]; omega

lemma bitlen_b39_next (q k : ℕ) :
    bitlen (2 ^ k * (2 * q) + (2 ^ (k + 1) - 1)) ≤ bitlen q + k + 1 := by
  have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have h1 : 2 ^ k * (2 * q) + (2 ^ (k + 1) - 1) = 2 ^ (k + 1) * q + (2 ^ (k + 1) - 1) := by
    have : 2 ^ k * (2 * q) = 2 ^ (k + 1) * q := by rw [h2p]; ring
    omega
  rw [h1]
  apply bitlen_le_of_lt_pow
  have hq : q + 1 ≤ 2 ^ bitlen q := lt_two_pow_bitlen q
  have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
  have hexp : 2 ^ (bitlen q + k + 1) = 2 ^ (k + 1) * 2 ^ bitlen q := by
    rw [← pow_add]; ring_nf
  rw [hexp]
  have hmul : 2 ^ (k + 1) * q + 2 ^ (k + 1) ≤ 2 ^ (k + 1) * 2 ^ bitlen q := by
    have : 2 ^ (k + 1) * q + 2 ^ (k + 1) = 2 ^ (k + 1) * (q + 1) := by ring
    rw [this]; exact Nat.mul_le_mul_left _ hq
  omega

lemma absState_B39 {rule : ℕ} {st : Bool}
    (hs0 : trStateB rule st 0 = st) (hs1 : trStateB rule st 1 = st)
    (hw0 : trWrite rule st 0 = true) (ho0 : trOut rule st 0 = true)
    (hw1 : trWrite rule st 1 = false) (ho1 : trOut rule st 1 = false) :
    ∀ (c : ℕ) (L : List Bool) (h k : ℕ), c1 L = c →
      Runs rule ⟨st, L, h⟩ k none →
      k ≤ 2 * (c + 1) * bitlen h + (2 * c + 1) * (L.length + 1) := by
  intro c
  induction c with
  | zero =>
    intro L h k hc hrun
    obtain ⟨m, q, heq, hm, _, _⟩ := exists_trailing_ones h
    rcases list_split_first_true L with ⟨hrep, _⟩ | ⟨r, L', _, hc1, _⟩
    · have hafter_in : ∃ k1, k = m + k1 ∧ Runs rule ⟨st, List.replicate (m + L.length) false, 2 * q⟩ k1 none := by
        by_cases hm0 : m = 0
        · subst hm0
          simp only [pow_zero, one_mul, Nat.sub_self, add_zero, zero_add] at heq ⊢
          rw [heq, hrep] at hrun
          exact ⟨k, rfl, hrun⟩
        · have hin := in_ones_run hs1 hw1 ho1 m L q (by omega)
          rw [← heq] at hin
          obtain ⟨k1, hk1, hr1⟩ := Runs.split hin hrun
          rw [hrep, ← List.replicate_add] at hr1
          exact ⟨k1, hk1, hr1⟩
      obtain ⟨k1, hk1, hr1⟩ := hafter_in
      have hhalt : Runs rule ⟨st, List.replicate (m + L.length) false, 2 * q⟩ (m + L.length + 1) none := by
        by_cases hml : m + L.length = 0
        · rw [hml, List.replicate_zero]
          have hstep : step rule ⟨st, [], 2 * q⟩ = none := by
            rw [step_eq_if]
            have : (2 * q) % 2 = 0 := by omega
            simp [this, ho0, outward]
          exact hstep ▸ Runs.one _
        · have hout := b39_out_zeros hs0 hw0 ho0 (m + L.length) [] q (by omega)
          rw [List.append_nil] at hout
          have hlast : step rule ⟨st, [], 2 ^ (m + L.length) * (2 * q) + (2 ^ (m + L.length + 1) - 2)⟩ = none := by
            rw [step_eq_if]
            have hpow : 1 ≤ 2 ^ (m + L.length) := Nat.one_le_pow _ 2 (by norm_num)
            have h2 : 2 ^ (m + L.length + 1) = 2 * 2 ^ (m + L.length) := by ring
            have h2q : 2 ^ (m + L.length) * (2 * q) = 2 * (2 ^ (m + L.length) * q) := by ring
            have hm2 : (2 ^ (m + L.length) * (2 * q) + (2 ^ (m + L.length + 1) - 2)) % 2 = 0 := by omega
            simp [hm2, ho0, outward]
          exact Runs.trans' hout (hlast ▸ Runs.one _)
      have heq1 := Runs.det_halt hr1 hhalt
      omega
    · omega
  | succ c' ih =>
    intro L h k hc hrun
    obtain ⟨m, q, heq, hm, hq0, hqp⟩ := exists_trailing_ones h
    rcases list_split_first_true L with ⟨_, hc0⟩ | ⟨r, L', hrep, hc1, hlen⟩
    · omega
    · have hafter_in : ∃ k1, k = m + k1 ∧
          Runs rule ⟨st, List.replicate (m + r) false ++ (true :: L'), 2 * q⟩ k1 none := by
        by_cases hm0 : m = 0
        · subst hm0
          simp only [pow_zero, one_mul, Nat.sub_self, add_zero, zero_add] at heq ⊢
          rw [heq, hrep] at hrun
          exact ⟨k, rfl, hrun⟩
        · have hin := in_ones_run hs1 hw1 ho1 m L q (by omega)
          rw [← heq] at hin
          obtain ⟨k1, hk1, hr1⟩ := Runs.split hin hrun
          rw [hrep, ← List.append_assoc, ← List.replicate_add] at hr1
          exact ⟨k1, hk1, hr1⟩
      obtain ⟨k1, hk1, hr1⟩ := hafter_in
      set hnext := 2 ^ (m + r + 1) * (2 * q) + (2 ^ (m + r + 2) - 1)
      have hto_next : Runs rule ⟨st, List.replicate (m + r) false ++ (true :: L'), 2 * q⟩ (m + r + 1)
          (some ⟨st, L', hnext⟩) := by
        by_cases hmr : m + r = 0
        · rw [hmr, List.replicate_zero, List.nil_append]
          have hstep : step rule ⟨st, true :: L', 2 * q⟩ = some ⟨st, L', hnext⟩ := by
            rw [step_eq_if]
            have h1 : (2 * q) % 2 = 0 := by omega
            have h2 : (2 * q) / 2 = q := by omega
            have h3 : 2 * (2 * q + 1) + 1 = hnext := by simp [hnext, hmr]; ring
            simp only [h1, ho0, ↓reduceIte, hs0, hw0, h2, Bool.toNat_true, outward, h3]
          exact hstep ▸ Runs.one _
        · have hout := b39_out_zeros hs0 hw0 ho0 (m + r) (true :: L') q (by omega)
          have hpop : step rule ⟨st, true :: L', 2 ^ (m + r) * (2 * q) + (2 ^ (m + r + 1) - 2)⟩ =
              some ⟨st, L', hnext⟩ := by
            rw [step_eq_if]
            have hpow : 1 ≤ 2 ^ (m + r) := Nat.one_le_pow (m + r) 2 (by norm_num)
            have h2 : 2 ^ (m + r + 1) = 2 * 2 ^ (m + r) := by ring
            have h4 : 2 ^ (m + r + 2) = 4 * 2 ^ (m + r) := by ring
            have h2q : 2 ^ (m + r) * (2 * q) = 2 * (2 ^ (m + r) * q) := by ring
            have h4q : 2 ^ (m + r + 1) * (2 * q) = 4 * (2 ^ (m + r) * q) := by rw [h2]; ring
            have hmod : (2 ^ (m + r) * (2 * q) + (2 ^ (m + r + 1) - 2)) % 2 = 0 := by omega
            have hdiv : (2 ^ (m + r) * (2 * q) + (2 ^ (m + r + 1) - 2)) / 2 =
                2 ^ (m + r) * q + (2 ^ (m + r) - 1) := by omega
            have hval : 2 * (2 * (2 ^ (m + r) * q + (2 ^ (m + r) - 1)) + 1) + 1 = hnext := by
              have hdef : hnext = 2 ^ (m + r + 1) * (2 * q) + (2 ^ (m + r + 2) - 1) := rfl
              omega
            simp only [hmod, ho0, ↓reduceIte, hs0, hw0, hdiv, Bool.toNat_true, outward, hval]
          exact Runs.trans' hout (hpop ▸ Runs.one _)
      obtain ⟨k2, hk2, hr2⟩ := Runs.split hto_next hr1
      have hih := ih L' hnext k2 (by omega) hr2
      have hbh_next : bitlen hnext ≤ bitlen h + r + 2 := by
        have hbl : bitlen hnext ≤ bitlen q + (m + r + 1) + 1 := bitlen_b39_next q (m + r + 1)
        by_cases hq : q = 0
        · have hbm := hq0 hq
          subst hq
          simp only [bitlen, zero_add] at hbl
          omega
        · have hbm := hqp (by omega)
          omega
      have hcL' : c' ≤ L'.length := by
        have := c0_add_c1 L'
        omega
      nlinarith

lemma absState_B39_exact_ones {rule : ℕ} {st : Bool}
    (hs0 : trStateB rule st 0 = st) (hs1 : trStateB rule st 1 = st)
    (hw0 : trWrite rule st 0 = true) (ho0 : trOut rule st 0 = true)
    (hw1 : trWrite rule st 1 = false) (ho1 : trOut rule st 1 = false) :
    ∀ (k m : ℕ),
      Runs rule ⟨st, List.replicate k true, 2 ^ m - 1⟩
        (2 * k ^ 2 + (2 * m + 3) * k + 2 * m + 1) none := by
  intro k
  induction k with
  | zero =>
    intro m
    simp only [List.replicate_zero, mul_zero, add_zero, sq]
    by_cases hm : m = 0
    · subst hm
      have hstep : step rule ⟨st, [], 0⟩ = none := by
        rw [step_eq_if]; simp [ho0, outward]
      exact hstep ▸ Runs.one _
    · have hin := in_ones_run hs1 hw1 ho1 m [] 0 (by omega)
      simp only [mul_zero, zero_add, List.append_nil] at hin
      have hout := b39_out_zeros hs0 hw0 ho0 m [] 0 (by omega)
      simp only [mul_zero, zero_add, List.append_nil] at hout
      have hlast : step rule ⟨st, [], 2 ^ (m + 1) - 2⟩ = none := by
        rw [step_eq_if]
        have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have hmod : (2 ^ (m + 1) - 2) % 2 = 0 := by omega
        simp [hmod, ho0, outward]
      have htot := Runs.trans' (Runs.trans' hin hout) (hlast ▸ Runs.one _)
      convert htot using 1; omega
  | succ k' ih =>
    intro m
    have hmacro : Runs rule ⟨st, List.replicate (k' + 1) true, 2 ^ m - 1⟩ (2 * m + 1)
        (some ⟨st, List.replicate k' true, 2 ^ (m + 2) - 1⟩) := by
      by_cases hm : m = 0
      · subst hm
        simp only [pow_zero, Nat.sub_self, zero_add, mul_zero, Nat.reducePow, Nat.reduceSub, List.replicate_succ]
        have hstep : step rule ⟨st, true :: List.replicate k' true, 0⟩ =
            some ⟨st, List.replicate k' true, 3⟩ := by
          rw [step_eq_if]; simp [ho0, hs0, hw0, outward]
        exact hstep ▸ Runs.one _
      · have hin := in_ones_run hs1 hw1 ho1 m (true :: List.replicate k' true) 0 (by omega)
        simp only [mul_zero, zero_add] at hin
        have hout := b39_out_zeros hs0 hw0 ho0 m (true :: List.replicate k' true) 0 (by omega)
        simp only [mul_zero, zero_add] at hout
        have hpop : step rule ⟨st, true :: List.replicate k' true, 2 ^ (m + 1) - 2⟩ =
            some ⟨st, List.replicate k' true, 2 ^ (m + 2) - 1⟩ := by
          rw [step_eq_if]
          have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
          have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
          have hmod : (2 ^ (m + 1) - 2) % 2 = 0 := by omega
          have hdiv : (2 ^ (m + 1) - 2) / 2 = 2 ^ m - 1 := by omega
          have hval : 2 * (2 * (2 ^ m - 1) + 1) + 1 = 2 ^ (m + 2) - 1 := by omega
          simp only [hmod, ho0, ↓reduceIte, hs0, hw0, hdiv, Bool.toNat_true, outward, hval]
        have htot := Runs.trans' (Runs.trans' hin hout) (hpop ▸ Runs.one _)
        have heq : m + m + 1 = 2 * m + 1 := by omega
        rwa [heq] at htot
    have hrem := ih (m + 2)
    have htot := Runs.trans' hmacro hrem
    have heq : 2 * m + 1 + (2 * k' ^ 2 + (2 * (m + 2) + 3) * k' + 2 * (m + 2) + 1) =
        2 * (k' + 1) ^ 2 + (2 * m + 3) * (k' + 1) + 2 * m + 1 := by ring
    rwa [heq] at htot

lemma absState_bound {rule : ℕ} {st : Bool}
    (hs0 : trStateB rule st 0 = st) (hs1 : trStateB rule st 1 = st)
    {L : List Bool} {h k : ℕ} (hrun : Runs rule ⟨st, L, h⟩ k none) :
    (k ≤ 2 * (c1 L + 1) * bitlen h + (2 * c1 L + 1) * (L.length + 1)) ∨
    (k ≤ 2 * bitlen h + 3 * L.length + 1) ∨
    (k ≤ 2 * W1 L h + hLen h) := by
  cases ho0 : trOut rule st 0 <;> cases ho1 : trOut rule st 1
  · exact False.elim (absState_bothIn hs0 hs1 ho0 ho1 hrun)
  · cases hw0 : trWrite rule st 0
    · right; left
      have := absState_0in0_1out hs0 hs1 hw0 ho0 ho1 hrun
      omega
    · cases hw1 : trWrite rule st 1
      · right; right
        exact absState_B46 hs0 hs1 ho0 hw1 ho1 hrun
      · right; left
        have := absState_B62 hs0 hs1 hw0 ho0 hw1 ho1 hrun
        have hzs : hZStrict h ≤ bitlen h := Nat.sub_le _ _
        have hcs := c0_add_c1 L
        omega
  · cases hw1 : trWrite rule st 1
    · cases hw0 : trWrite rule st 0
      · right; left
        have := absState_B37 hs0 hs1 hw0 ho0 hw1 ho1 hrun
        have hp := popc_le_bitlen h
        have hcs := c0_add_c1 L
        omega
      · left
        exact absState_B39 hs0 hs1 hw0 ho0 hw1 ho1 (c1 L) L h k rfl hrun
    · right; left
      have := absState_0out_1in1 hs0 hs1 ho0 hw1 ho1 hrun
      omega
  · right; left
    have hdet := Runs.det_halt hrun (absState_bothOut hs0 hs1 ho0 ho1 L h)
    omega

/-! ### Class 0c: 1-State A-only (¬A0.s ∧ ¬A1.s, 512 remaining rules) -/

def is1StateA (rule : ℕ) : Bool :=
  !trStateB rule false 0 && !trStateB rule false 1

lemma bound_of_is1StateA {rule n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hA : is1StateA rule = true) (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ bound n := by
  simp only [is1StateA, Bool.and_eq_true, Bool.not_eq_true'] at hA
  have hbl := bitlen_le_of_lt_pow hf.2
  have hhl := hLen_le_of_lt_pow hn hf.2
  have hw1 := two_mul_W1_nil_le hf.2
  rcases absState_bound hA.1 hA.2 hrun with h1 | h2 | h3
  · simp only [c1, List.count_nil, List.length_nil] at h1
    exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
  · simp only [List.length_nil] at h2
    exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
  · exact le_bound_of_quad (le_quad_sub_one (by nlinarith))

/-! ### Class 0d: Absorbing B (B0.s ∧ B1.s, 528 remaining rules, INCLUDES 1447!) -/

def isAbsB (rule : ℕ) : Bool :=
  trStateB rule true 0 && trStateB rule true 1

lemma phaseA_in_zeros {rule : ℕ} {w : Bool}
    (hs0 : trStateB rule false 0 = false) (hw0 : trWrite rule false 0 = w) (ho0 : trOut rule false 0 = false) :
    ∀ (z : ℕ) (L : List Bool) (q : ℕ),
      0 < z →
      Runs rule ⟨false, L, 2 ^ z * (2 * q + 1)⟩ z
        (some ⟨false, List.replicate z w ++ L, 2 * q + 1⟩) := by
  intro z
  induction z with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    have h2 : 2 ^ (k + 1) * (2 * q + 1) = 2 * (2 ^ k * (2 * q + 1)) := by ring
    have hmod : (2 ^ (k + 1) * (2 * q + 1)) % 2 = 0 := by omega
    have hdiv : (2 ^ (k + 1) * (2 * q + 1)) / 2 = 2 ^ k * (2 * q + 1) := by omega
    have hstep : step rule ⟨false, L, 2 ^ (k + 1) * (2 * q + 1)⟩ =
        some ⟨false, w :: L, 2 ^ k * (2 * q + 1)⟩ := by
      rw [step_eq_if]
      simp only [hmod, ho0, Bool.false_eq_true, ↓reduceIte, hs0, hw0, hdiv]
    cases k with
    | zero =>
      simp only [pow_zero, one_mul] at hstep ⊢
      exact hstep ▸ Runs.one _
    | succ k' =>
      have hrem := ih (w :: L) q (by omega)
      rw [replicate_append_cons] at hrem
      exact Runs.more hstep hrem

lemma exists_trailing_zeros {h : ℕ} (hpos : 0 < h) :
    ∃ z q : ℕ, h = 2 ^ z * (2 * q + 1) ∧ bitlen h = z + 1 + bitlen q := by
  induction h using Nat.strong_induction_on with
  | h n ih =>
    by_cases hmod : n % 2 = 1
    · refine ⟨0, n / 2, by omega, ?_⟩
      have hb := bitlen_two_mul_add (h := n / 2) (b := 1) (by norm_num) (by omega)
      have h2 : 2 * (n / 2) + 1 = n := by omega
      rw [h2] at hb; omega
    · have hev : n % 2 = 0 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self hpos (by norm_num)
      have hdp : 0 < n / 2 := by omega
      obtain ⟨z, q, heq, hbl⟩ := ih (n / 2) hlt hdp
      have hb := bitlen_two_mul_add (h := n / 2) (b := 0) (by norm_num) (by omega)
      have h2 : 2 * (n / 2) + 0 = n := by omega
      rw [h2] at hb
      have h2p : 2 ^ (z + 1) * (2 * q + 1) = 2 * (2 ^ z * (2 * q + 1)) := by ring
      refine ⟨z + 1, q, by omega, by omega⟩

lemma W1_in_replicate (m : ℕ) (w : Bool) (L : List Bool) (h : ℕ) :
    W1 (List.replicate m w ++ L) (h / 2 ^ m) ≤ W1 L h := by
  induction m generalizing L h with
  | zero => simp
  | succ k ih =>
    have h1 := W1_in L w h
    have h2 := ih (w :: L) (h / 2)
    have hdiv : h / 2 / 2 ^ k = h / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hdiv, replicate_append_cons] at h2
    omega

lemma bitlen_out_bound (q : ℕ) (w b : Bool) :
    bitlen (2 * (2 * q + w.toNat) + b.toNat) ≤ bitlen q + 2 := by
  apply bitlen_le_of_lt_pow
  have hq := lt_two_pow_bitlen q
  have hexp : 2 ^ (bitlen q + 2) = 4 * 2 ^ bitlen q := by ring
  have hlt4 : 2 * w.toNat + b.toNat < 4 := by cases w <;> cases b <;> decide
  omega

lemma hLen_le_of_bitlen_le {H M : ℕ} (hM : 1 ≤ M) (hbl : bitlen H ≤ M) : hLen H ≤ M := by
  by_cases h0 : H = 0
  · subst h0; simp [hLen]; exact hM
  · rw [← bitlen_eq_hLen (by omega)]; exact hbl

lemma absB_finish {rule n t_pre k_rem : ℕ} {L : List Bool} {H : ℕ}
    (hn : 0 < n) (hb0 : trStateB rule true 0 = true) (hb1 : trStateB rule true 1 = true)
    (ht : t_pre ≤ n + 1) (hL : L.length ≤ n + 1)
    (hB39 : t_pre + 2 * (L.length + 1) * bitlen H + (2 * L.length + 1) * (L.length + 1) + 1 ≤ 2 * (n + 2) * (n + 2))
    (hbl : bitlen H ≤ n + 1) (hhl : hLen H ≤ n + 1)
    (hw1 : 2 * W1 L H ≤ n * (n + 1) + 4 * n + 6)
    (hrem : Runs rule ⟨true, L, H⟩ k_rem none) :
    t_pre + k_rem ≤ 2 * (n + 2) ^ 2 - 1 := by
  have hc1 : c1 L ≤ L.length := by have := c0_add_c1 L; omega
  rcases absState_bound hb0 hb1 hrem with h1 | h2 | h3
  · have hmono : 2 * (c1 L + 1) * bitlen H + (2 * c1 L + 1) * (L.length + 1) ≤
        2 * (L.length + 1) * bitlen H + (2 * L.length + 1) * (L.length + 1) := by nlinarith
    exact le_quad_sub_one (by omega)
  · exact le_quad_sub_one (by nlinarith)
  · exact le_quad_sub_one (by nlinarith)

lemma absB_case_A0A {rule n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hb0 : trStateB rule true 0 = true) (hb1 : trStateB rule true 1 = true)
    (hsa0 : trStateB rule false 0 = false) (hsa1 : trStateB rule false 1 = true)
    (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ 2 * (n + 2) ^ 2 - 1 := by
  have hbl_in : bitlen input ≤ n := bitlen_le_of_lt_pow hf.2
  have hw1_in : 2 * W1 [] input ≤ n * (n + 1) := two_mul_W1_nil_le hf.2
  cases ho0 : trOut rule false 0
  · by_cases hin0 : input = 0
    · subst hin0
      exact False.elim (Runs.never_halts (fun c => c.stateB = false ∧ c.high = 0)
        (fun c ⟨hc, hz⟩ => by rw [step_eq_if, hc, hz]; simp [ho0, hsa0]) ⟨rfl, rfl⟩ hrun)
    · obtain ⟨z, q, heq, hblq⟩ := exists_trailing_zeros (by omega : 0 < input)
      have hto_odd : ∃ k1, k = z + k1 ∧
          Runs rule ⟨false, List.replicate z (trWrite rule false 0), 2 * q + 1⟩ k1 none := by
        by_cases hz0 : z = 0
        · subst hz0; simp only [pow_zero, one_mul, zero_add, List.replicate_zero] at heq ⊢
          rw [heq] at hrun; exact ⟨k, rfl, hrun⟩
        · have hin := phaseA_in_zeros hsa0 rfl ho0 z [] q (by omega)
          rw [List.append_nil, ← heq] at hin
          exact Runs.split hin hrun
      obtain ⟨k1, hk1, hr1⟩ := hto_odd
      have hodd : (2 * q + 1) % 2 = 1 := by omega
      have hdiv : (2 * q + 1) / 2 = q := by omega
      have hW1_z : W1 (List.replicate z (trWrite rule false 0)) (2 * q + 1) ≤ W1 [] input := by
        have := W1_in_replicate z (trWrite rule false 0) [] input
        have hd : input / 2 ^ z = 2 * q + 1 := by rw [heq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos z)]
        rwa [List.append_nil, hd] at this
      cases ho1 : trOut rule false 1
      · have hstep : step rule ⟨false, List.replicate z (trWrite rule false 0), 2 * q + 1⟩ =
            some ⟨true, trWrite rule false 1 :: List.replicate z (trWrite rule false 0), q⟩ := by
          rw [step_eq_if]; simp [hodd, ho1, hsa1, hdiv]
        obtain ⟨k2, hk2, hr2⟩ := Runs.split (hstep ▸ Runs.one _) hr1
        have hW1_q : W1 (trWrite rule false 1 :: List.replicate z (trWrite rule false 0)) q ≤ W1 [] input := by
          have := W1_in (List.replicate z (trWrite rule false 0)) (trWrite rule false 1) (2 * q + 1)
          rw [hdiv] at this; omega
        have hres := absB_finish (n := n) (t_pre := z + 1) hn hb0 hb1 (by omega) (by simp; omega)
          (by simp; nlinarith) (by omega) (hLen_le_of_bitlen_le (by omega) (by omega)) (by omega) hr2
        omega
      · cases z with
        | zero =>
          have hstep : step rule ⟨false, [], 2 * q + 1⟩ = none := by
            rw [step_eq_if]; simp [hodd, ho1, outward]
          have := Runs.det_halt hr1 (hstep ▸ Runs.one _)
          exact le_quad_sub_one (by nlinarith)
        | succ z' =>
          have hstep : step rule ⟨false, trWrite rule false 0 :: List.replicate z' (trWrite rule false 0), 2 * q + 1⟩ =
              some ⟨true, List.replicate z' (trWrite rule false 0),
                2 * (2 * q + (trWrite rule false 1).toNat) + (trWrite rule false 0).toNat⟩ := by
            rw [step_eq_if]; simp [hodd, ho1, hsa1, hdiv, outward]
          obtain ⟨k2, hk2, hr2⟩ := Runs.split (hstep ▸ Runs.one _) hr1
          set H2 := 2 * (2 * q + (trWrite rule false 1).toNat) + (trWrite rule false 0).toNat
          have hbl_H2 : bitlen H2 ≤ bitlen q + 2 := bitlen_out_bound q _ _
          have hW1_H2 : W1 (List.replicate z' (trWrite rule false 0)) H2 ≤ W1 [] input + 2 * n + 3 := by
            have h1 := W1_out_any (List.replicate z' (trWrite rule false 0)) (trWrite rule false 1) (trWrite rule false 0) (2 * q + 1)
            rw [hdiv] at h1
            simp only [List.length_replicate] at h1
            have hrep : trWrite rule false 0 :: List.replicate z' (trWrite rule false 0) =
                List.replicate (z' + 1) (trWrite rule false 0) := rfl
            rw [hrep] at h1
            change W1 _ (2 * (2 * q + (trWrite rule false 1).toNat) + (trWrite rule false 0).toNat) ≤ _
            omega
          have hres := absB_finish (n := n) (t_pre := z' + 2) hn hb0 hb1 (by omega) (by simp; omega)
            (by simp; nlinarith) (by omega) (hLen_le_of_bitlen_le (by omega) (by omega)) (by omega) hr2
          omega
  · by_cases hev : input % 2 = 0
    · have hstep : step rule ⟨false, [], input⟩ = none := by
        rw [step_eq_if]; simp [hev, ho0, outward]
      have := Runs.det_halt hrun (hstep ▸ Runs.one _)
      exact le_quad_sub_one (by nlinarith)
    · have hodd : input % 2 = 1 := by omega
      cases ho1 : trOut rule false 1
      · have hstep : step rule ⟨false, [], input⟩ = some ⟨true, [trWrite rule false 1], input / 2⟩ := by
          rw [step_eq_if]; simp [hodd, ho1, hsa1]
        obtain ⟨k1, hk1, hr1⟩ := Runs.split (hstep ▸ Runs.one _) hrun
        have hbl1 : bitlen (input / 2) ≤ n - 1 := by
          apply bitlen_le_of_lt_pow
          have hlt := hf.2
          have : 2 ^ n = 2 * 2 ^ (n - 1) := by
            cases n with | zero => omega | succ m => simp [pow_succ']
          omega
        have hbl1' : bitlen (input / 2) + 1 ≤ n := by omega
        have hW1_1 : W1 [trWrite rule false 1] (input / 2) ≤ W1 [] input := by
          have := W1_in [] (trWrite rule false 1) input; omega
        have hres := absB_finish (n := n) (t_pre := 1) hn hb0 hb1 (by omega) (by simp)
          (by simp; nlinarith) (by omega) (hLen_le_of_bitlen_le (by omega) (by omega)) (by omega) hr1
        omega
      · have hstep : step rule ⟨false, [], input⟩ = none := by
          rw [step_eq_if]; simp [hodd, ho1, outward]
        have := Runs.det_halt hrun (hstep ▸ Runs.one _)
        exact le_quad_sub_one (by nlinarith)

lemma absB_case_A1A {rule n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hb0 : trStateB rule true 0 = true) (hb1 : trStateB rule true 1 = true)
    (hsa0 : trStateB rule false 0 = true) (hsa1 : trStateB rule false 1 = false)
    (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ 2 * (n + 2) ^ 2 - 1 := by
  have hbl_in : bitlen input ≤ n := bitlen_le_of_lt_pow hf.2
  have hw1_in : 2 * W1 [] input ≤ n * (n + 1) := two_mul_W1_nil_le hf.2
  cases ho1 : trOut rule false 1
  · obtain ⟨m, q, heq, hm, hq0, hqp⟩ := exists_trailing_ones input
    have hto_even : ∃ k1, k = m + k1 ∧
        Runs rule ⟨false, List.replicate m (trWrite rule false 1), 2 * q⟩ k1 none := by
      by_cases hm0 : m = 0
      · subst hm0; simp only [pow_zero, one_mul, Nat.sub_self, add_zero, zero_add, List.replicate_zero] at heq ⊢
        rw [heq] at hrun; exact ⟨k, rfl, hrun⟩
      · have hin := in_ones_run hsa1 rfl ho1 m [] q (by omega)
        rw [List.append_nil, ← heq] at hin
        exact Runs.split hin hrun
    obtain ⟨k1, hk1, hr1⟩ := hto_even
    have hev : (2 * q) % 2 = 0 := by omega
    have hdiv : (2 * q) / 2 = q := by omega
    have hW1_m : W1 (List.replicate m (trWrite rule false 1)) (2 * q) ≤ W1 [] input := by
      have := W1_in_replicate m (trWrite rule false 1) [] input
      have hd : input / 2 ^ m = 2 * q := by
        rw [heq]
        have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        have hlt : 2 ^ m - 1 < 2 ^ m := by omega
        rw [Nat.mul_add_div (by omega : 0 < 2 ^ m), Nat.div_eq_of_lt hlt, add_zero]
      rwa [List.append_nil, hd] at this
    cases ho0 : trOut rule false 0
    · have hstep : step rule ⟨false, List.replicate m (trWrite rule false 1), 2 * q⟩ =
          some ⟨true, trWrite rule false 0 :: List.replicate m (trWrite rule false 1), q⟩ := by
        rw [step_eq_if]; simp [hev, ho0, hsa0, hdiv]
      obtain ⟨k2, hk2, hr2⟩ := Runs.split (hstep ▸ Runs.one _) hr1
      have hW1_q : W1 (trWrite rule false 0 :: List.replicate m (trWrite rule false 1)) q ≤ W1 [] input := by
        have := W1_in (List.replicate m (trWrite rule false 1)) (trWrite rule false 0) (2 * q)
        rw [hdiv] at this; omega
      have hB39_bnd : (m + 1) + 2 * (m + 1 + 1) * bitlen q + (2 * (m + 1) + 1) * (m + 1 + 1) + 1 ≤
          2 * (n + 2) * (n + 2) := by
        by_cases hq : q = 0
        · subst hq; simp only [bitlen, mul_zero, add_zero]; nlinarith
        · have hbm := hqp (by omega)
          have hq_bl : 1 ≤ bitlen q := by
            cases q with | zero => omega | succ q' => simp [bitlen]
          nlinarith
      have hbl_q : bitlen q ≤ n := by
        by_cases hq : q = 0
        · subst hq; simp [bitlen]
        · have := hqp (by omega); omega
      have hres := absB_finish (n := n) (t_pre := m + 1) hn hb0 hb1 (by omega) (by simp; omega)
        (by simp; exact hB39_bnd) (by omega) (hLen_le_of_bitlen_le (by omega) (by omega)) (by omega) hr2
      omega
    · cases m with
      | zero =>
        have hstep : step rule ⟨false, [], 2 * q⟩ = none := by
          rw [step_eq_if]; simp [hev, ho0, outward]
        have := Runs.det_halt hr1 (hstep ▸ Runs.one _)
        exact le_quad_sub_one (by nlinarith)
      | succ m' =>
        have hstep : step rule ⟨false, trWrite rule false 1 :: List.replicate m' (trWrite rule false 1), 2 * q⟩ =
            some ⟨true, List.replicate m' (trWrite rule false 1),
              2 * (2 * q + (trWrite rule false 0).toNat) + (trWrite rule false 1).toNat⟩ := by
          rw [step_eq_if]; simp [hev, ho0, hsa0, hdiv, outward]
        obtain ⟨k2, hk2, hr2⟩ := Runs.split (hstep ▸ Runs.one _) hr1
        set H2 := 2 * (2 * q + (trWrite rule false 0).toNat) + (trWrite rule false 1).toNat
        have hbl_H2 : bitlen H2 ≤ bitlen q + 2 := bitlen_out_bound q _ _
        have hB39_bnd : (m' + 2) + 2 * (m' + 1) * bitlen H2 + (2 * m' + 1) * (m' + 1) + 1 ≤
            2 * (n + 2) * (n + 2) := by
          by_cases hq : q = 0
          · subst hq; simp only [bitlen, zero_add] at hbl_H2; nlinarith
          · have hbm := hqp (by omega); nlinarith
        have hbl_H2_n : bitlen H2 ≤ n + 1 := by
          by_cases hq : q = 0
          · subst hq; simp only [bitlen, zero_add] at hbl_H2; omega
          · have hbm := hqp (by omega); omega
        have hW1_H2 : W1 (List.replicate m' (trWrite rule false 1)) H2 ≤ W1 [] input + 2 * n + 3 := by
          have h1 := W1_out_any (List.replicate m' (trWrite rule false 1)) (trWrite rule false 0) (trWrite rule false 1) (2 * q)
          rw [hdiv] at h1
          simp only [List.length_replicate] at h1
          have hrep : trWrite rule false 1 :: List.replicate m' (trWrite rule false 1) =
              List.replicate (m' + 1) (trWrite rule false 1) := rfl
          rw [hrep] at h1
          change W1 _ (2 * (2 * q + (trWrite rule false 0).toNat) + (trWrite rule false 1).toNat) ≤ _
          omega
        have hres := absB_finish (n := n) (t_pre := m' + 2) hn hb0 hb1 (by omega) (by simp; omega)
          (by simp; exact hB39_bnd) hbl_H2_n (hLen_le_of_bitlen_le (by omega) hbl_H2_n) (by omega) hr2
        omega
  · by_cases hodd : input % 2 = 1
    · have hstep : step rule ⟨false, [], input⟩ = none := by
        rw [step_eq_if]; simp [hodd, ho1, outward]
      have := Runs.det_halt hrun (hstep ▸ Runs.one _)
      exact le_quad_sub_one (by nlinarith)
    · have hev : input % 2 = 0 := by omega
      cases ho0 : trOut rule false 0
      · have hstep : step rule ⟨false, [], input⟩ = some ⟨true, [trWrite rule false 0], input / 2⟩ := by
          rw [step_eq_if]; simp [hev, ho0, hsa0]
        obtain ⟨k1, hk1, hr1⟩ := Runs.split (hstep ▸ Runs.one _) hrun
        have hbl1 : bitlen (input / 2) ≤ n - 1 := by
          apply bitlen_le_of_lt_pow
          have hlt := hf.2
          have : 2 ^ n = 2 * 2 ^ (n - 1) := by
            cases n with | zero => omega | succ m => simp [pow_succ']
          omega
        have hbl1' : bitlen (input / 2) + 1 ≤ n := by omega
        have hW1_1 : W1 [trWrite rule false 0] (input / 2) ≤ W1 [] input := by
          have := W1_in [] (trWrite rule false 0) input; omega
        have hres := absB_finish (n := n) (t_pre := 1) hn hb0 hb1 (by omega) (by simp)
          (by simp; nlinarith) (by omega) (hLen_le_of_bitlen_le (by omega) (by omega)) (by omega) hr1
        omega
      · have hstep : step rule ⟨false, [], input⟩ = none := by
          rw [step_eq_if]; simp [hev, ho0, outward]
        have := Runs.det_halt hrun (hstep ▸ Runs.one _)
        exact le_quad_sub_one (by nlinarith)

lemma bound_of_isAbsB {rule n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hB : isAbsB rule = true) (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ 2 * (n + 2) ^ 2 - 1 := by
  simp only [isAbsB, Bool.and_eq_true] at hB
  obtain ⟨hb0, hb1⟩ := hB
  cases hsa0 : trStateB rule false 0 <;> cases hsa1 : trStateB rule false 1
  · have hbl_in : bitlen input ≤ n := bitlen_le_of_lt_pow hf.2
    have hhl_in : hLen input ≤ n := hLen_le_of_lt_pow hn hf.2
    have hw1_in : 2 * W1 [] input ≤ n * (n + 1) := two_mul_W1_nil_le hf.2
    rcases absState_bound hsa0 hsa1 hrun with h1 | h2 | h3
    · simp only [c1, List.count_nil, List.length_nil] at h1; exact le_quad_sub_one (by nlinarith)
    · simp only [List.length_nil] at h2; exact le_quad_sub_one (by nlinarith)
    · exact le_quad_sub_one (by nlinarith)
  · exact absB_case_A0A hn hf hb0 hb1 hsa0 hsa1 hrun
  · exact absB_case_A1A hn hf hb0 hb1 hsa0 hsa1 hrun
  · have hw1_in : 2 * W1 [] input ≤ n * (n + 1) := two_mul_W1_nil_le hf.2
    cases hout : trOut rule false (input % 2)
    · have hst : trStateB rule false (input % 2) = true := by
        have hm : input % 2 = 0 ∨ input % 2 = 1 := by omega
        rcases hm with hm | hm <;> simp [hm, hsa0, hsa1]
      have hstep : step rule ⟨false, [], input⟩ = some ⟨true, [trWrite rule false (input % 2)], input / 2⟩ := by
        rw [step_eq_if]; simp [hout, hst]
      obtain ⟨k1, hk1, hr1⟩ := Runs.split (hstep ▸ Runs.one _) hrun
      have hbl1 : bitlen (input / 2) ≤ n - 1 := by
        apply bitlen_le_of_lt_pow
        have hlt := hf.2
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by
          cases n with | zero => omega | succ m => simp [pow_succ']
        omega
      have hbl1' : bitlen (input / 2) + 1 ≤ n := by omega
      have hW1_1 : W1 [trWrite rule false (input % 2)] (input / 2) ≤ W1 [] input := by
        have := W1_in [] (trWrite rule false (input % 2)) input; omega
      have hres := absB_finish (n := n) (t_pre := 1) hn hb0 hb1 (by omega) (by simp)
        (by simp; nlinarith) (by omega) (hLen_le_of_bitlen_le (by omega) (by omega)) (by omega) hr1
      omega
    · have hstep : step rule ⟨false, [], input⟩ = none := by
        rw [step_eq_if]; simp [hout, outward]
      have := Runs.det_halt hrun (hstep ▸ Runs.one _)
      exact le_quad_sub_one (by nlinarith)

/-! ### Exact `allOnesWorst 1447 n (2*(n+2)^2 - 1)`! -/

lemma allOnesWorst_1447 {n : ℕ} (hn : 0 < n) :
    allOnesWorst 1447 n (2 * (n + 2) ^ 2 - 1) := by
  constructor
  · have hin := in_ones_run (rule := 1447) (st := false) (w := true)
      (by decide) (by decide) (by decide) n [] 0 hn
    simp only [mul_zero, zero_add, List.append_nil] at hin
    have hsw : step 1447 ⟨false, List.replicate n true, 0⟩ =
        some ⟨true, List.replicate (n + 1) true, 0⟩ := by
      rw [step_eq_if]
      have h1 : trOut 1447 false 0 = false := by decide
      have h2 : trStateB 1447 false 0 = true := by decide
      have h3 : trWrite 1447 false 0 = true := by decide
      simp [h1, h2, h3, List.replicate_succ]
    have hB := absState_B39_exact_ones (rule := 1447) (st := true)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (n + 1) 0
    simp only [pow_zero, Nat.sub_self, mul_zero, zero_add] at hB
    have htot := Runs.trans' (Runs.trans' hin (hsw ▸ Runs.one _)) hB
    convert htot using 1
    have hadd : n + 1 + (2 * (n + 1) ^ 2 + 3 * (n + 1) + 0 + 1) + 1 = 2 * (n + 2) ^ 2 := by ring
    omega
  · intro input hf k hrun
    exact bound_of_isAbsB hn hf (by decide) hrun

def isSymbolic (rule : ℕ) : Bool :=
  is1Step rule || isNoOut rule || is1StateA rule || isAbsB rule || isMechA rule

lemma bound_of_isSymbolic {rule n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hs : isSymbolic rule = true) (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ bound n := by
  simp only [isSymbolic, Bool.or_eq_true] at hs
  rcases hs with (((h1 | h2) | h3) | h4) | h5
  · exact bound_of_is1Step h1 hrun
  · exact False.elim (never_of_isNoOut h2 hrun)
  · exact bound_of_is1StateA hn hf h3 hrun
  · exact le_bound_of_quad (bound_of_isAbsB hn hf h4 hrun)
  · exact bound_of_isMechA hn hf h5 hrun

/-! ## Section 3: The 8 Exponential Binary Counters (378, 1351, 2289, 1953, 3626, 3717, 924, 2142) -/

lemma step_concrete_in {rule : ℕ} {sb nsb w : Bool} {rd : ℕ} {L : List Bool} {h : ℕ}
    (hm : h % 2 = rd) (ho : trOut rule sb rd = false)
    (hs : trStateB rule sb rd = nsb) (hw : trWrite rule sb rd = w) :
    step rule ⟨sb, L, h⟩ = some ⟨nsb, w :: L, h / 2⟩ := by
  rw [step_eq_if]; simp [hm, ho, hs, hw]

lemma step_concrete_out_cons {rule : ℕ} {sb nsb w b : Bool} {rd : ℕ} {L : List Bool} {h : ℕ}
    (hm : h % 2 = rd) (ho : trOut rule sb rd = true)
    (hs : trStateB rule sb rd = nsb) (hw : trWrite rule sb rd = w) :
    step rule ⟨sb, b :: L, h⟩ = some ⟨nsb, L, 2 * (2 * (h / 2) + w.toNat) + b.toNat⟩ := by
  rw [step_eq_if]; simp [hm, ho, hs, hw, outward]

lemma step_concrete_out_nil {rule : ℕ} {sb : Bool} {rd : ℕ} {h : ℕ}
    (hm : h % 2 = rd) (ho : trOut rule sb rd = true) :
    step rule ⟨sb, [], h⟩ = none := by
  rw [step_eq_if]; simp [hm, ho, outward]

lemma step_in_eq {rule : ℕ} {sb nsb w : Bool} {rd : ℕ} {L : List Bool} {h h' : ℕ}
    (hm : h % 2 = rd) (hd : h / 2 = h')
    (ho : trOut rule sb rd = false) (hs : trStateB rule sb rd = nsb) (hw : trWrite rule sb rd = w) :
    step rule ⟨sb, L, h⟩ = some ⟨nsb, w :: L, h'⟩ := by
  rw [step_eq_if]; simp [hm, hd, ho, hs, hw]

lemma step_out_cons_eq {rule : ℕ} {sb nsb w b : Bool} {rd : ℕ} {L : List Bool} {h h' : ℕ}
    (hm : h % 2 = rd) (hh : 2 * (2 * (h / 2) + w.toNat) + b.toNat = h')
    (ho : trOut rule sb rd = true) (hs : trStateB rule sb rd = nsb) (hw : trWrite rule sb rd = w) :
    step rule ⟨sb, b :: L, h⟩ = some ⟨nsb, L, h'⟩ := by
  rw [step_eq_if]; simp [hm, ho, hs, hw, outward, hh]

/-! ### Rule 378: A0=(B,0,O) A1=(A,0,I) B0=(A,1,I) B1=(B,1,O) -/

lemma run_378_aux : ∀ (m : ℕ) (L : List Bool) (q : ℕ), 0 < m →
    Runs 378 ⟨false, L, 2 ^ m * (2 * q) + (2 ^ m - 1)⟩ (2 ^ (m + 2) - 4)
      (some ⟨true, L, 2 ^ m * (2 * q) + (2 ^ m - 1)⟩) := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    cases k with
    | zero =>
      simp only [pow_one, Nat.reduceSub, Nat.reduceAdd]
      have h1 : step 378 ⟨false, L, 2 * (2 * q) + 1⟩ = some ⟨false, false :: L, 2 * q⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h2 : step 378 ⟨false, false :: L, 2 * q⟩ = some ⟨true, L, 4 * q⟩ := by
        exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have h3 : step 378 ⟨true, L, 4 * q⟩ = some ⟨false, true :: L, 2 * q⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h4 : step 378 ⟨false, true :: L, 2 * q⟩ = some ⟨true, L, 2 * (2 * q) + 1⟩ := by
        exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      exact Runs.more h1 (Runs.more h2 (Runs.more h3 (h4 ▸ Runs.one _)))
    | succ k' =>
      set m := k' + 1
      set Hm := 2 ^ m * (2 * q) + (2 ^ m - 1)
      have hpow : 2 ≤ 2 ^ m := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ m by omega); omega
      have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have h2q : 2 ^ (m + 1) * (2 * q) = 2 * (2 ^ m * (2 * q)) := by ring
      have hH : 2 ^ (m + 1) * (2 * q) + (2 ^ (m + 1) - 1) = 2 * Hm + 1 := by omega
      have hHm_odd : Hm % 2 = 1 := by
        have : 2 ^ m * (2 * q) = 2 * (2 ^ m * q) := by ring
        have : 2 ^ m = 2 * 2 ^ k' := by ring
        omega
      rw [hH]
      have s1 : step 378 ⟨false, L, 2 * Hm + 1⟩ = some ⟨false, false :: L, Hm⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r1 := ih (false :: L) q (by omega)
      have s2 : step 378 ⟨true, false :: L, Hm⟩ = some ⟨true, L, 2 * Hm⟩ := by
        exact step_out_cons_eq (rd := 1) (w := true) hHm_odd (by simp; try omega) (by decide) (by decide) (by decide)
      have s3 : step 378 ⟨true, L, 2 * Hm⟩ = some ⟨false, true :: L, Hm⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r2 := ih (true :: L) q (by omega)
      have s4 : step 378 ⟨true, true :: L, Hm⟩ = some ⟨true, L, 2 * Hm + 1⟩ := by
        exact step_out_cons_eq (rd := 1) (w := true) hHm_odd (by simp; try omega) (by decide) (by decide) (by decide)
      have htot := Runs.trans' (Runs.more s1 r1)
        (Runs.trans' (Runs.more s2 (Runs.more s3 r2)) (s4 ▸ Runs.one _))
      have h4 : 4 ≤ 2 ^ (m + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ m + 2 by omega); omega
      have heq : 2 ^ (m + 2) - 4 + 1 + (2 ^ (m + 2) - 4 + 1 + 1 + 1) = 2 ^ (m + 1 + 2) - 4 := by
        have : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
        omega
      rwa [heq] at htot

lemma allOnesWorst_378 {n : ℕ} (hn : 0 < n) :
    allOnesWorst 378 n (2 ^ (n + 2) - 3) := by
  constructor
  · have haux := run_378_aux n [] 0 hn
    simp only [mul_zero, zero_add] at haux
    have hpow : 2 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn; omega
    have hodd : (2 ^ n - 1) % 2 = 1 := by
      cases n with | zero => omega | succ m =>
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        omega
    have hlast : step 378 ⟨true, [], 2 ^ n - 1⟩ = none := step_concrete_out_nil hodd (by decide)
    have htot := Runs.trans' haux (hlast ▸ Runs.one _)
    have h4 : 4 ≤ 2 ^ (n + 2) := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ n + 2 by omega); omega
    have heq : 2 ^ (n + 2) - 4 + 1 = 2 ^ (n + 2) - 3 := by omega
    rwa [heq] at htot
  · intro input hf k hrun
    obtain ⟨m, q, heq, hm, _, _⟩ := exists_trailing_ones input
    have hbl := bitlen_le_of_lt_pow hf.2
    have hmn : m ≤ n := hm.trans hbl
    have hpow_le : 2 ^ (m + 2) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    cases m with
    | zero =>
      simp only [pow_zero, one_mul, Nat.sub_self, add_zero] at heq
      rw [heq] at hrun
      have hlast : step 378 ⟨false, [], 2 * q⟩ = none := step_concrete_out_nil (rd := 0) (by omega) (by decide)
      have := Runs.det_halt hrun (hlast ▸ Runs.one _)
      omega
    | succ m' =>
      have haux := run_378_aux (m' + 1) [] q (by omega)
      rw [← heq] at haux
      have hodd : input % 2 = 1 := by
        rw [heq]
        have : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
        have : 2 ^ (m' + 1) * (2 * q) = 2 * (2 ^ (m' + 1) * q) := by ring
        have : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by norm_num)
        omega
      have hlast : step 378 ⟨true, [], input⟩ = none := step_concrete_out_nil hodd (by decide)
      have htot := Runs.trans' haux (hlast ▸ Runs.one _)
      have hdet := Runs.det_halt hrun htot
      have h4 : 4 ≤ 2 ^ (m' + 1 + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ m' + 1 + 2 by omega); omega
      omega

/-! ### Rule 1351: A0=(B,0,O) A1=(A,1,I) B0=(B,1,O) B1=(A,0,I) -/

lemma run_1351_aux : ∀ (m : ℕ) (L : List Bool) (q : ℕ), 0 < m →
    Runs 1351 ⟨false, L, 2 ^ m * (2 * q) + (2 ^ m - 1)⟩ (2 ^ (m + 2) - 4)
      (some ⟨true, L, 2 ^ m * (2 * q) + (2 ^ m - 2)⟩) := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    cases k with
    | zero =>
      simp only [pow_one, Nat.reduceSub, Nat.reduceAdd, add_zero]
      have h1 : step 1351 ⟨false, L, 2 * (2 * q) + 1⟩ = some ⟨false, true :: L, 2 * q⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h2 : step 1351 ⟨false, true :: L, 2 * q⟩ = some ⟨true, L, 4 * q + 1⟩ := by
        exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have h3 : step 1351 ⟨true, L, 4 * q + 1⟩ = some ⟨false, false :: L, 2 * q⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h4 : step 1351 ⟨false, false :: L, 2 * q⟩ = some ⟨true, L, 2 * (2 * q)⟩ := by
        exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      exact Runs.more h1 (Runs.more h2 (Runs.more h3 (h4 ▸ Runs.one _)))
    | succ k' =>
      set m := k' + 1
      set Hm := 2 ^ m * (2 * q) + (2 ^ m - 1)
      have hpow : 2 ≤ 2 ^ m := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ m by omega); omega
      have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have h2q : 2 ^ (m + 1) * (2 * q) = 2 * (2 ^ m * (2 * q)) := by ring
      have hH : 2 ^ (m + 1) * (2 * q) + (2 ^ (m + 1) - 1) = 2 * Hm + 1 := by omega
      have hHev : 2 ^ (m + 1) * (2 * q) + (2 ^ (m + 1) - 2) = 2 * Hm := by omega
      have hHm1 : 2 ^ m * (2 * q) + (2 ^ m - 2) = Hm - 1 := by omega
      have hHm_odd : Hm % 2 = 1 := by
        have : 2 ^ m * (2 * q) = 2 * (2 ^ m * q) := by ring
        have : 2 ^ m = 2 * 2 ^ k' := by ring
        omega
      rw [hH, hHev]
      have s1 : step 1351 ⟨false, L, 2 * Hm + 1⟩ = some ⟨false, true :: L, Hm⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r1 := ih (true :: L) q (by omega)
      rw [hHm1] at r1
      have s2 : step 1351 ⟨true, true :: L, Hm - 1⟩ = some ⟨true, L, 2 * Hm + 1⟩ := by
        exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have s3 : step 1351 ⟨true, L, 2 * Hm + 1⟩ = some ⟨false, false :: L, Hm⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r2 := ih (false :: L) q (by omega)
      rw [hHm1] at r2
      have s4 : step 1351 ⟨true, false :: L, Hm - 1⟩ = some ⟨true, L, 2 * Hm⟩ := by
        exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have htot := Runs.trans' (Runs.more s1 r1)
        (Runs.trans' (Runs.more s2 (Runs.more s3 r2)) (s4 ▸ Runs.one _))
      have h4 : 4 ≤ 2 ^ (m + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ m + 2 by omega); omega
      have heq : 2 ^ (m + 2) - 4 + 1 + (2 ^ (m + 2) - 4 + 1 + 1 + 1) = 2 ^ (m + 1 + 2) - 4 := by
        have : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
        omega
      rwa [heq] at htot

lemma allOnesWorst_1351 {n : ℕ} (hn : 0 < n) :
    allOnesWorst 1351 n (2 ^ (n + 2) - 3) := by
  constructor
  · have haux := run_1351_aux n [] 0 hn
    simp only [mul_zero, zero_add] at haux
    have hev : (2 ^ n - 2) % 2 = 0 := by
      cases n with | zero => omega | succ m =>
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        omega
    have hlast : step 1351 ⟨true, [], 2 ^ n - 2⟩ = none := step_concrete_out_nil hev (by decide)
    have htot := Runs.trans' haux (hlast ▸ Runs.one _)
    have h4 : 4 ≤ 2 ^ (n + 2) := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ n + 2 by omega); omega
    have heq : 2 ^ (n + 2) - 4 + 1 = 2 ^ (n + 2) - 3 := by omega
    rwa [heq] at htot
  · intro input hf k hrun
    obtain ⟨m, q, heq, hm, _, _⟩ := exists_trailing_ones input
    have hbl := bitlen_le_of_lt_pow hf.2
    have hmn : m ≤ n := hm.trans hbl
    have hpow_le : 2 ^ (m + 2) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    cases m with
    | zero =>
      simp only [pow_zero, one_mul, Nat.sub_self, add_zero] at heq
      rw [heq] at hrun
      have hlast : step 1351 ⟨false, [], 2 * q⟩ = none := step_concrete_out_nil (rd := 0) (by omega) (by decide)
      have := Runs.det_halt hrun (hlast ▸ Runs.one _)
      omega
    | succ m' =>
      have haux := run_1351_aux (m' + 1) [] q (by omega)
      rw [← heq] at haux
      have hev : (2 ^ (m' + 1) * (2 * q) + (2 ^ (m' + 1) - 2)) % 2 = 0 := by
        have : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
        have : 2 ^ (m' + 1) * (2 * q) = 2 * (2 ^ (m' + 1) * q) := by ring
        have : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by norm_num)
        omega
      have hlast : step 1351 ⟨true, [], 2 ^ (m' + 1) * (2 * q) + (2 ^ (m' + 1) - 2)⟩ = none :=
        step_concrete_out_nil hev (by decide)
      have htot := Runs.trans' haux (hlast ▸ Runs.one _)
      have hdet := Runs.det_halt hrun htot
      have h4 : 4 ≤ 2 ^ (m' + 1 + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ m' + 1 + 2 by omega); omega
      omega

/-! ### Rule 2289: A0=(A,1,O) A1=(B,0,I) B0=(A,0,O) B1=(B,1,I) -/

lemma run_2289_aux : ∀ (m : ℕ) (L : List Bool) (q : ℕ), 0 < m →
    Runs 2289 ⟨false, L, 2 ^ m * (2 * q) + (2 ^ m - 1)⟩ (2 ^ (m + 1) - 2)
      (some ⟨false, L, 2 ^ m * (2 * q) + (2 ^ m - 2)⟩) ∧
    Runs 2289 ⟨true, L, 2 ^ m * (2 * q) + (2 ^ m - 1)⟩ (2 ^ (m + 1) - 2)
      (some ⟨false, L, 2 ^ m * (2 * q) + (2 ^ m - 1)⟩) := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    cases k with
    | zero =>
      simp only [pow_one, Nat.reduceSub, Nat.reduceAdd, add_zero]
      constructor
      · have h1 : step 2289 ⟨false, L, 2 * (2 * q) + 1⟩ = some ⟨true, false :: L, 2 * q⟩ := by
          exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
        have h2 : step 2289 ⟨true, false :: L, 2 * q⟩ = some ⟨false, L, 2 * (2 * q)⟩ := by
          exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        exact Runs.more h1 (h2 ▸ Runs.one _)
      · have h1 : step 2289 ⟨true, L, 2 * (2 * q) + 1⟩ = some ⟨true, true :: L, 2 * q⟩ := by
          exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
        have h2 : step 2289 ⟨true, true :: L, 2 * q⟩ = some ⟨false, L, 2 * (2 * q) + 1⟩ := by
          exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        exact Runs.more h1 (h2 ▸ Runs.one _)
    | succ k' =>
      set m := k' + 1
      set Hm := 2 ^ m * (2 * q) + (2 ^ m - 1)
      have hpow : 2 ≤ 2 ^ m := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ m by omega); omega
      have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have h2q : 2 ^ (m + 1) * (2 * q) = 2 * (2 ^ m * (2 * q)) := by ring
      have hH : 2 ^ (m + 1) * (2 * q) + (2 ^ (m + 1) - 1) = 2 * Hm + 1 := by omega
      have hHev : 2 ^ (m + 1) * (2 * q) + (2 ^ (m + 1) - 2) = 2 * Hm := by omega
      have hHm1 : 2 ^ m * (2 * q) + (2 ^ m - 2) = Hm - 1 := by omega
      have hHm_odd : Hm % 2 = 1 := by
        have : 2 ^ m * (2 * q) = 2 * (2 ^ m * q) := by ring
        have : 2 ^ m = 2 * 2 ^ k' := by ring
        omega
      have h2ge : 2 ≤ 2 ^ (m + 1) := by omega
      have heq_t : 2 ^ (m + 1) - 2 + 1 + (2 ^ (m + 1) - 2 + 1) = 2 ^ (m + 1 + 1) - 2 := by
        have : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
        omega
      rw [hH, hHev]
      constructor
      · have s1 : step 2289 ⟨false, L, 2 * Hm + 1⟩ = some ⟨true, false :: L, Hm⟩ := by
          exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
        obtain ⟨rA, rB⟩ := ih (false :: L) q (by omega)
        rw [hHm1] at rA
        have s2 : step 2289 ⟨false, false :: L, Hm - 1⟩ = some ⟨false, L, 2 * Hm⟩ := by
          exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        have htot := Runs.trans' (Runs.more s1 rB) (Runs.trans' rA (s2 ▸ Runs.one _))
        rwa [heq_t] at htot
      · have s1 : step 2289 ⟨true, L, 2 * Hm + 1⟩ = some ⟨true, true :: L, Hm⟩ := by
          exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
        obtain ⟨rA, rB⟩ := ih (true :: L) q (by omega)
        rw [hHm1] at rA
        have s2 : step 2289 ⟨false, true :: L, Hm - 1⟩ = some ⟨false, L, 2 * Hm + 1⟩ := by
          exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        have htot := Runs.trans' (Runs.more s1 rB) (Runs.trans' rA (s2 ▸ Runs.one _))
        rwa [heq_t] at htot

lemma bound_2289 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 2289 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  obtain ⟨m, q, heq, hm, _, _⟩ := exists_trailing_ones input
  have hmn : m ≤ n := hm.trans (bitlen_le_of_lt_pow hf.2)
  have hpow : 2 ^ (m + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have hge4 : 4 ≤ 2 ^ (n + 1) := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ n + 1 by omega); omega
  cases m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.sub_self, add_zero] at heq
    rw [heq] at hrun
    have hlast : step 2289 ⟨false, [], 2 * q⟩ = none := step_concrete_out_nil (rd := 0) (by omega) (by decide)
    have := Runs.det_halt hrun (hlast ▸ Runs.one _)
    exact le_bound_of_exp hn (by omega)
  | succ m' =>
    have haux := (run_2289_aux (m' + 1) [] q (by omega)).1
    rw [← heq] at haux
    have hev : (2 ^ (m' + 1) * (2 * q) + (2 ^ (m' + 1) - 2)) % 2 = 0 := by
      have : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
      have : 2 ^ (m' + 1) * (2 * q) = 2 * (2 ^ (m' + 1) * q) := by ring
      have : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by norm_num)
      omega
    have hlast : step 2289 ⟨false, [], 2 ^ (m' + 1) * (2 * q) + (2 ^ (m' + 1) - 2)⟩ = none :=
      step_concrete_out_nil hev (by decide)
    have hdet := Runs.det_halt hrun (Runs.trans' haux (hlast ▸ Runs.one _))
    have h2ge : 2 ≤ 2 ^ (m' + 1 + 1) := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ m' + 1 + 1 by omega); omega
    exact le_bound_of_exp hn (by omega)

/-! ### Rule 1953: A0=(B,1,I) A1=(A,1,O) B0=(A,0,O) B1=(B,0,I) -/

lemma run_1953_aux : ∀ (m : ℕ) (L : List Bool) (q : ℕ), 0 < m →
    Runs 1953 ⟨true, L, 2 ^ m * (2 * q) + (2 ^ m - 1)⟩ (2 ^ (m + 2) - 4)
      (some ⟨false, L, 2 ^ m * (2 * q) + (2 ^ m - 1)⟩) := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    cases k with
    | zero =>
      simp only [pow_one, Nat.reduceSub, Nat.reduceAdd]
      have h1 : step 1953 ⟨true, L, 2 * (2 * q) + 1⟩ = some ⟨true, false :: L, 2 * q⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h2 : step 1953 ⟨true, false :: L, 2 * q⟩ = some ⟨false, L, 4 * q⟩ := by
        exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have h3 : step 1953 ⟨false, L, 4 * q⟩ = some ⟨true, true :: L, 2 * q⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h4 : step 1953 ⟨true, true :: L, 2 * q⟩ = some ⟨false, L, 2 * (2 * q) + 1⟩ := by
        exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      exact Runs.more h1 (Runs.more h2 (Runs.more h3 (h4 ▸ Runs.one _)))
    | succ k' =>
      set m := k' + 1
      set Hm := 2 ^ m * (2 * q) + (2 ^ m - 1)
      have hpow : 2 ≤ 2 ^ m := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ m by omega); omega
      have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have h2q : 2 ^ (m + 1) * (2 * q) = 2 * (2 ^ m * (2 * q)) := by ring
      have hH : 2 ^ (m + 1) * (2 * q) + (2 ^ (m + 1) - 1) = 2 * Hm + 1 := by omega
      have hHm_odd : Hm % 2 = 1 := by
        have : 2 ^ m * (2 * q) = 2 * (2 ^ m * q) := by ring
        have : 2 ^ m = 2 * 2 ^ k' := by ring
        omega
      rw [hH]
      have s1 : step 1953 ⟨true, L, 2 * Hm + 1⟩ = some ⟨true, false :: L, Hm⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r1 := ih (false :: L) q (by omega)
      have s2 : step 1953 ⟨false, false :: L, Hm⟩ = some ⟨false, L, 2 * Hm⟩ := by
        exact step_out_cons_eq (rd := 1) (w := true) hHm_odd (by simp; try omega) (by decide) (by decide) (by decide)
      have s3 : step 1953 ⟨false, L, 2 * Hm⟩ = some ⟨true, true :: L, Hm⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r2 := ih (true :: L) q (by omega)
      have s4 : step 1953 ⟨false, true :: L, Hm⟩ = some ⟨false, L, 2 * Hm + 1⟩ := by
        exact step_out_cons_eq (rd := 1) (w := true) hHm_odd (by simp; try omega) (by decide) (by decide) (by decide)
      have htot := Runs.trans' (Runs.more s1 r1)
        (Runs.trans' (Runs.more s2 (Runs.more s3 r2)) (s4 ▸ Runs.one _))
      have h4 : 4 ≤ 2 ^ (m + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ m + 2 by omega); omega
      have heq : 2 ^ (m + 2) - 4 + 1 + (2 ^ (m + 2) - 4 + 1 + 1 + 1) = 2 ^ (m + 1 + 2) - 4 := by
        have : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
        omega
      rwa [heq] at htot

lemma bound_1953 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 1953 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  by_cases hodd : input % 2 = 1
  · have hlast : step 1953 ⟨false, [], input⟩ = none := step_concrete_out_nil hodd (by decide)
    have := Runs.det_halt hrun (hlast ▸ Runs.one _)
    exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
  · have hev : input % 2 = 0 := by omega
    have hstep : step 1953 ⟨false, [], input⟩ = some ⟨true, [true], input / 2⟩ :=
      step_concrete_in hev (by decide) (by decide) (by decide)
    obtain ⟨m, q, heq, hm, _, _⟩ := exists_trailing_ones (input / 2)
    have hdiv_lt : input / 2 < 2 ^ (n - 1) := by
      have hlt := hf.2
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by
        cases n with | zero => omega | succ u => simp [pow_succ']
      omega
    have hmn : m ≤ n - 1 := hm.trans (bitlen_le_of_lt_pow hdiv_lt)
    cases m with
    | zero =>
      simp only [pow_zero, one_mul, Nat.sub_self, add_zero] at heq
      rw [heq] at hstep
      have s2 : step 1953 ⟨true, [true], 2 * q⟩ = some ⟨false, [], 4 * q + 1⟩ := by
        exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have s3 : step 1953 ⟨false, [], 4 * q + 1⟩ = none := step_concrete_out_nil (rd := 1) (by omega) (by decide)
      have := Runs.det_halt hrun (Runs.more hstep (Runs.more s2 (s3 ▸ Runs.one _)))
      exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
    | succ m' =>
      have haux := run_1953_aux (m' + 1) [true] q (by omega)
      rw [← heq] at haux
      have hodd2 : (input / 2) % 2 = 1 := by
        rw [heq]
        have : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
        have : 2 ^ (m' + 1) * (2 * q) = 2 * (2 ^ (m' + 1) * q) := by ring
        have : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by norm_num)
        omega
      have s2 : step 1953 ⟨false, [true], input / 2⟩ = some ⟨false, [], 2 * (input / 2) + 1⟩ := by
        exact step_out_cons_eq (rd := 1) (w := true) hodd2 (by simp; try omega) (by decide) (by decide) (by decide)
      have s3 : step 1953 ⟨false, [], 2 * (input / 2) + 1⟩ = none :=
        step_concrete_out_nil (rd := 1) (by omega) (by decide)
      have hdet := Runs.det_halt hrun (Runs.trans' (Runs.more hstep haux) (Runs.more s2 (s3 ▸ Runs.one _)))
      have h4 : 4 ≤ 2 ^ (m' + 1 + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ m' + 1 + 2 by omega); omega
      have hpow : 2 ^ (m' + 1 + 2) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
      have hge4 : 4 ≤ 2 ^ (n + 1) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ n + 1 by omega); omega
      exact le_bound_of_exp hn (by omega)

/-! ### Rule 3626: A0=(A,0,I) A1=(B,1,O) B0=(A,1,I) B1=(B,0,O) -/

lemma run_3626_aux : ∀ (z : ℕ) (L : List Bool) (q : ℕ), 0 < z →
    Runs 3626 ⟨false, L, 2 ^ z * (2 * q + 1)⟩ (2 ^ (z + 2) - 4)
      (some ⟨true, L, 2 ^ z * (2 * q + 1) + 1⟩) := by
  intro z
  induction z with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    cases k with
    | zero =>
      norm_num only
      have h1 : step 3626 ⟨false, L, 2 * (2 * q + 1)⟩ = some ⟨false, false :: L, 2 * q + 1⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h2 : step 3626 ⟨false, false :: L, 2 * q + 1⟩ = some ⟨true, L, 4 * q + 2⟩ := by
        exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have h3 : step 3626 ⟨true, L, 4 * q + 2⟩ = some ⟨false, true :: L, 2 * q + 1⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h4 : step 3626 ⟨false, true :: L, 2 * q + 1⟩ = some ⟨true, L, 2 * (2 * q + 1) + 1⟩ := by
        exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      exact Runs.more h1 (Runs.more h2 (Runs.more h3 (h4 ▸ Runs.one _)))
    | succ k' =>
      set z := k' + 1
      set Hz := 2 ^ z * (2 * q + 1)
      have h2z : 2 ^ (z + 1) * (2 * q + 1) = 2 * Hz := by ring
      have hHz_ev : Hz % 2 = 0 := by
        have : Hz = 2 * (2 ^ k' * (2 * q + 1)) := by change 2 ^ (k' + 1) * (2 * q + 1) = _; ring
        omega
      rw [h2z]
      have s1 : step 3626 ⟨false, L, 2 * Hz⟩ = some ⟨false, false :: L, Hz⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r1 := ih (false :: L) q (by omega)
      have s2 : step 3626 ⟨true, false :: L, Hz + 1⟩ = some ⟨true, L, 2 * Hz⟩ := by
        exact step_out_cons_eq (rd := 1) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have s3 : step 3626 ⟨true, L, 2 * Hz⟩ = some ⟨false, true :: L, Hz⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r2 := ih (true :: L) q (by omega)
      have s4 : step 3626 ⟨true, true :: L, Hz + 1⟩ = some ⟨true, L, 2 * Hz + 1⟩ := by
        exact step_out_cons_eq (rd := 1) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have htot := Runs.trans' (Runs.more s1 r1)
        (Runs.trans' (Runs.more s2 (Runs.more s3 r2)) (s4 ▸ Runs.one _))
      have h4 : 4 ≤ 2 ^ (z + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ z + 2 by omega); omega
      have heq : 2 ^ (z + 2) - 4 + 1 + (2 ^ (z + 2) - 4 + 1 + 1 + 1) = 2 ^ (z + 1 + 2) - 4 := by
        have : 2 ^ (z + 1 + 2) = 2 * 2 ^ (z + 2) := by ring
        omega
      rwa [heq] at htot

lemma bound_3626 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 3626 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  by_cases h0 : input = 0
  · subst h0
    exact False.elim (Runs.never_halts (fun c => c.stateB = false ∧ c.high = 0)
      (fun c ⟨hs, hz⟩ => by
      have hst : step 3626 c = some ⟨false, false :: c.lower, 0⟩ := by
        rw [step_eq_if, hs, hz]
        have h1 : trOut 3626 false 0 = false := by decide
        have h2 : trStateB 3626 false 0 = false := by decide
        have h3 : trWrite 3626 false 0 = false := by decide
        simp [h1, h2, h3]
      exact ⟨_, hst, rfl, rfl⟩) ⟨rfl, rfl⟩ hrun)
  · obtain ⟨z, q, heq, hbl⟩ := exists_trailing_zeros (by omega : 0 < input)
    have hzn : z ≤ n - 1 := by have := bitlen_le_of_lt_pow hf.2; omega
    have hpow : 2 ^ (z + 2) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    cases z with
    | zero =>
      simp only [pow_zero, one_mul] at heq
      rw [heq] at hrun
      have hlast : step 3626 ⟨false, [], 2 * q + 1⟩ = none := step_concrete_out_nil (rd := 1) (by omega) (by decide)
      have := Runs.det_halt hrun (hlast ▸ Runs.one _)
      exact le_bound_of_exp hn (by omega)
    | succ z' =>
      have haux := run_3626_aux (z' + 1) [] q (by omega)
      rw [← heq] at haux
      have hodd : (input + 1) % 2 = 1 := by
        rw [heq]
        have : 2 ^ (z' + 1) * (2 * q + 1) = 2 * (2 ^ z' * (2 * q + 1)) := by ring
        omega
      have hlast : step 3626 ⟨true, [], input + 1⟩ = none := step_concrete_out_nil hodd (by decide)
      have hdet := Runs.det_halt hrun (Runs.trans' haux (hlast ▸ Runs.one _))
      have h4 : 4 ≤ 2 ^ (z' + 1 + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ z' + 1 + 2 by omega); omega
      exact le_bound_of_exp hn (by omega)

/-! ### Rule 3717: A0=(A,1,I) A1=(B,1,O) B0=(B,0,O) B1=(A,0,I) -/

lemma run_3717_aux : ∀ (z : ℕ) (L : List Bool) (q : ℕ), 0 < z →
    Runs 3717 ⟨false, L, 2 ^ z * (2 * q + 1)⟩ (2 ^ (z + 2) - 4)
      (some ⟨true, L, 2 ^ z * (2 * q + 1)⟩) := by
  intro z
  induction z with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    cases k with
    | zero =>
      norm_num only
      have h1 : step 3717 ⟨false, L, 2 * (2 * q + 1)⟩ = some ⟨false, true :: L, 2 * q + 1⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h2 : step 3717 ⟨false, true :: L, 2 * q + 1⟩ = some ⟨true, L, 4 * q + 3⟩ := by
        exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have h3 : step 3717 ⟨true, L, 4 * q + 3⟩ = some ⟨false, false :: L, 2 * q + 1⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h4 : step 3717 ⟨false, false :: L, 2 * q + 1⟩ = some ⟨true, L, 2 * (2 * q + 1)⟩ := by
        exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      exact Runs.more h1 (Runs.more h2 (Runs.more h3 (h4 ▸ Runs.one _)))
    | succ k' =>
      set z := k' + 1
      set Hz := 2 ^ z * (2 * q + 1)
      have h2z : 2 ^ (z + 1) * (2 * q + 1) = 2 * Hz := by ring
      have hHz_ev : Hz % 2 = 0 := by
        have : Hz = 2 * (2 ^ k' * (2 * q + 1)) := by change 2 ^ (k' + 1) * (2 * q + 1) = _; ring
        omega
      rw [h2z]
      have s1 : step 3717 ⟨false, L, 2 * Hz⟩ = some ⟨false, true :: L, Hz⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r1 := ih (true :: L) q (by omega)
      have s2 : step 3717 ⟨true, true :: L, Hz⟩ = some ⟨true, L, 2 * Hz + 1⟩ := by
        exact step_out_cons_eq (rd := 0) (w := false) hHz_ev (by simp; try omega) (by decide) (by decide) (by decide)
      have s3 : step 3717 ⟨true, L, 2 * Hz + 1⟩ = some ⟨false, false :: L, Hz⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r2 := ih (false :: L) q (by omega)
      have s4 : step 3717 ⟨true, false :: L, Hz⟩ = some ⟨true, L, 2 * Hz⟩ := by
        exact step_out_cons_eq (rd := 0) (w := false) hHz_ev (by simp; try omega) (by decide) (by decide) (by decide)
      have htot := Runs.trans' (Runs.more s1 r1)
        (Runs.trans' (Runs.more s2 (Runs.more s3 r2)) (s4 ▸ Runs.one _))
      have h4 : 4 ≤ 2 ^ (z + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ z + 2 by omega); omega
      have heq : 2 ^ (z + 2) - 4 + 1 + (2 ^ (z + 2) - 4 + 1 + 1 + 1) = 2 ^ (z + 1 + 2) - 4 := by
        have : 2 ^ (z + 1 + 2) = 2 * 2 ^ (z + 2) := by ring
        omega
      rwa [heq] at htot

lemma bound_3717 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 3717 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  by_cases h0 : input = 0
  · subst h0
    exact False.elim (Runs.never_halts (fun c => c.stateB = false ∧ c.high = 0)
      (fun c ⟨hs, hz⟩ => by
      have hst : step 3717 c = some ⟨false, true :: c.lower, 0⟩ := by
        rw [step_eq_if, hs, hz]
        have h1 : trOut 3717 false 0 = false := by decide
        have h2 : trStateB 3717 false 0 = false := by decide
        have h3 : trWrite 3717 false 0 = true := by decide
        simp [h1, h2, h3]
      exact ⟨_, hst, rfl, rfl⟩) ⟨rfl, rfl⟩ hrun)
  · obtain ⟨z, q, heq, hbl⟩ := exists_trailing_zeros (by omega : 0 < input)
    have hzn : z ≤ n - 1 := by have := bitlen_le_of_lt_pow hf.2; omega
    have hpow : 2 ^ (z + 2) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    cases z with
    | zero =>
      simp only [pow_zero, one_mul] at heq
      rw [heq] at hrun
      have hlast : step 3717 ⟨false, [], 2 * q + 1⟩ = none := step_concrete_out_nil (rd := 1) (by omega) (by decide)
      have := Runs.det_halt hrun (hlast ▸ Runs.one _)
      exact le_bound_of_exp hn (by omega)
    | succ z' =>
      have haux := run_3717_aux (z' + 1) [] q (by omega)
      rw [← heq] at haux
      have hev : input % 2 = 0 := by
        rw [heq]
        have : 2 ^ (z' + 1) * (2 * q + 1) = 2 * (2 ^ z' * (2 * q + 1)) := by ring
        omega
      have hlast : step 3717 ⟨true, [], input⟩ = none := step_concrete_out_nil hev (by decide)
      have hdet := Runs.det_halt hrun (Runs.trans' haux (hlast ▸ Runs.one _))
      have h4 : 4 ≤ 2 ^ (z' + 1 + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ z' + 1 + 2 by omega); omega
      exact le_bound_of_exp hn (by omega)

/-! ### Rule 924: A0=(B,1,I) A1=(A,0,O) B0=(B,0,I) B1=(A,1,O) -/

lemma run_924_aux : ∀ (z : ℕ) (L : List Bool) (q : ℕ), 0 < z →
    Runs 924 ⟨false, L, 2 ^ z * (2 * q + 1)⟩ (2 ^ (z + 1) - 2)
      (some ⟨false, L, 2 ^ z * (2 * q + 1) + 1⟩) ∧
    Runs 924 ⟨true, L, 2 ^ z * (2 * q + 1)⟩ (2 ^ (z + 1) - 2)
      (some ⟨false, L, 2 ^ z * (2 * q + 1)⟩) := by
  intro z
  induction z with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    cases k with
    | zero =>
      norm_num only
      constructor
      · have h1 : step 924 ⟨false, L, 2 * (2 * q + 1)⟩ = some ⟨true, true :: L, 2 * q + 1⟩ := by
          exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
        have h2 : step 924 ⟨true, true :: L, 2 * q + 1⟩ = some ⟨false, L, 2 * (2 * q + 1) + 1⟩ := by
          exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        exact Runs.more h1 (h2 ▸ Runs.one _)
      · have h1 : step 924 ⟨true, L, 2 * (2 * q + 1)⟩ = some ⟨true, false :: L, 2 * q + 1⟩ := by
          exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
        have h2 : step 924 ⟨true, false :: L, 2 * q + 1⟩ = some ⟨false, L, 2 * (2 * q + 1)⟩ := by
          exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        exact Runs.more h1 (h2 ▸ Runs.one _)
    | succ k' =>
      set z := k' + 1
      set Hz := 2 ^ z * (2 * q + 1)
      have h2z : 2 ^ (z + 1) * (2 * q + 1) = 2 * Hz := by ring
      have hHz_ev : Hz % 2 = 0 := by
        have : Hz = 2 * (2 ^ k' * (2 * q + 1)) := by change 2 ^ (k' + 1) * (2 * q + 1) = _; ring
        omega
      have h2ge : 2 ≤ 2 ^ (z + 1) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ z + 1 by omega); omega
      have heq_t : 2 ^ (z + 1) - 2 + 1 + (2 ^ (z + 1) - 2 + 1) = 2 ^ (z + 1 + 1) - 2 := by
        have : 2 ^ (z + 1 + 1) = 2 * 2 ^ (z + 1) := by ring
        omega
      rw [h2z]
      constructor
      · have s1 : step 924 ⟨false, L, 2 * Hz⟩ = some ⟨true, true :: L, Hz⟩ := by
          exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
        obtain ⟨rA, rB⟩ := ih (true :: L) q (by omega)
        have s2 : step 924 ⟨false, true :: L, Hz + 1⟩ = some ⟨false, L, 2 * Hz + 1⟩ := by
          exact step_out_cons_eq (rd := 1) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        have htot := Runs.trans' (Runs.more s1 rB) (Runs.trans' rA (s2 ▸ Runs.one _))
        rwa [heq_t] at htot
      · have s1 : step 924 ⟨true, L, 2 * Hz⟩ = some ⟨true, false :: L, Hz⟩ := by
          exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
        obtain ⟨rA, rB⟩ := ih (false :: L) q (by omega)
        have s2 : step 924 ⟨false, false :: L, Hz + 1⟩ = some ⟨false, L, 2 * Hz⟩ := by
          exact step_out_cons_eq (rd := 1) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        have htot := Runs.trans' (Runs.more s1 rB) (Runs.trans' rA (s2 ▸ Runs.one _))
        rwa [heq_t] at htot

lemma bound_924 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 924 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  by_cases h0 : input = 0
  · subst h0
    exact False.elim (Runs.never_halts (fun c => c.high = 0)
      (fun c hz => by
      cases hs : c.stateB
      · have hst : step 924 c = some ⟨true, true :: c.lower, 0⟩ := by
          rw [step_eq_if, hs, hz]
          have h1 : trOut 924 false 0 = false := by decide
          have h2 : trStateB 924 false 0 = true := by decide
          have h3 : trWrite 924 false 0 = true := by decide
          simp [h1, h2, h3]
        exact ⟨_, hst, rfl⟩
      · have hst : step 924 c = some ⟨true, false :: c.lower, 0⟩ := by
          rw [step_eq_if, hs, hz]
          have h1 : trOut 924 true 0 = false := by decide
          have h2 : trStateB 924 true 0 = true := by decide
          have h3 : trWrite 924 true 0 = false := by decide
          simp [h1, h2, h3]
        exact ⟨_, hst, rfl⟩) rfl hrun)
  · obtain ⟨z, q, heq, hbl⟩ := exists_trailing_zeros (by omega : 0 < input)
    have hzn : z ≤ n - 1 := by have := bitlen_le_of_lt_pow hf.2; omega
    have hpow : 2 ^ (z + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
    have hge2 : 2 ≤ 2 ^ n := by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hn; simpa using this
    cases z with
    | zero =>
      simp only [pow_zero, one_mul] at heq
      rw [heq] at hrun
      have hlast : step 924 ⟨false, [], 2 * q + 1⟩ = none := step_concrete_out_nil (rd := 1) (by omega) (by decide)
      have := Runs.det_halt hrun (hlast ▸ Runs.one _)
      exact le_bound_of_exp hn (by omega)
    | succ z' =>
      have haux := (run_924_aux (z' + 1) [] q (by omega)).1
      rw [← heq] at haux
      have hodd : (input + 1) % 2 = 1 := by
        rw [heq]
        have : 2 ^ (z' + 1) * (2 * q + 1) = 2 * (2 ^ z' * (2 * q + 1)) := by ring
        omega
      have hlast : step 924 ⟨false, [], input + 1⟩ = none := step_concrete_out_nil hodd (by decide)
      have hdet := Runs.det_halt hrun (Runs.trans' haux (hlast ▸ Runs.one _))
      have h2ge : 2 ≤ 2 ^ (z' + 1 + 1) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ z' + 1 + 1 by omega); omega
      exact le_bound_of_exp hn (by omega)

/-! ### Rule 2142: A0=(A,0,O) A1=(B,0,I) B0=(B,1,I) B1=(A,1,O) -/

lemma run_2142_aux : ∀ (z : ℕ) (L : List Bool) (q : ℕ), 0 < z →
    Runs 2142 ⟨true, L, 2 ^ z * (2 * q + 1)⟩ (2 ^ (z + 2) - 4)
      (some ⟨false, L, 2 ^ z * (2 * q + 1)⟩) := by
  intro z
  induction z with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    cases k with
    | zero =>
      norm_num only
      have h1 : step 2142 ⟨true, L, 2 * (2 * q + 1)⟩ = some ⟨true, true :: L, 2 * q + 1⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h2 : step 2142 ⟨true, true :: L, 2 * q + 1⟩ = some ⟨false, L, 4 * q + 3⟩ := by
        exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have h3 : step 2142 ⟨false, L, 4 * q + 3⟩ = some ⟨true, false :: L, 2 * q + 1⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have h4 : step 2142 ⟨true, false :: L, 2 * q + 1⟩ = some ⟨false, L, 2 * (2 * q + 1)⟩ := by
        exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      exact Runs.more h1 (Runs.more h2 (Runs.more h3 (h4 ▸ Runs.one _)))
    | succ k' =>
      set z := k' + 1
      set Hz := 2 ^ z * (2 * q + 1)
      have h2z : 2 ^ (z + 1) * (2 * q + 1) = 2 * Hz := by ring
      have hHz_ev : Hz % 2 = 0 := by
        have : Hz = 2 * (2 ^ k' * (2 * q + 1)) := by change 2 ^ (k' + 1) * (2 * q + 1) = _; ring
        omega
      rw [h2z]
      have s1 : step 2142 ⟨true, L, 2 * Hz⟩ = some ⟨true, true :: L, Hz⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r1 := ih (true :: L) q (by omega)
      have s2 : step 2142 ⟨false, true :: L, Hz⟩ = some ⟨false, L, 2 * Hz + 1⟩ := by
        exact step_out_cons_eq (rd := 0) (w := false) hHz_ev (by simp; try omega) (by decide) (by decide) (by decide)
      have s3 : step 2142 ⟨false, L, 2 * Hz + 1⟩ = some ⟨true, false :: L, Hz⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have r2 := ih (false :: L) q (by omega)
      have s4 : step 2142 ⟨false, false :: L, Hz⟩ = some ⟨false, L, 2 * Hz⟩ := by
        exact step_out_cons_eq (rd := 0) (w := false) hHz_ev (by simp; try omega) (by decide) (by decide) (by decide)
      have htot := Runs.trans' (Runs.more s1 r1)
        (Runs.trans' (Runs.more s2 (Runs.more s3 r2)) (s4 ▸ Runs.one _))
      have h4 : 4 ≤ 2 ^ (z + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ z + 2 by omega); omega
      have heq : 2 ^ (z + 2) - 4 + 1 + (2 ^ (z + 2) - 4 + 1 + 1 + 1) = 2 ^ (z + 1 + 2) - 4 := by
        have : 2 ^ (z + 1 + 2) = 2 * 2 ^ (z + 2) := by ring
        omega
      rwa [heq] at htot

lemma bound_2142 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 2142 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  by_cases hev : input % 2 = 0
  · have hlast : step 2142 ⟨false, [], input⟩ = none := step_concrete_out_nil hev (by decide)
    have := Runs.det_halt hrun (hlast ▸ Runs.one _)
    exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
  · have hodd : input % 2 = 1 := by omega
    have hstep : step 2142 ⟨false, [], input⟩ = some ⟨true, [false], input / 2⟩ :=
      step_concrete_in hodd (by decide) (by decide) (by decide)
    by_cases hd0 : input / 2 = 0
    · rw [hd0] at hstep
      obtain ⟨k1, _, hr1⟩ := Runs.split (hstep ▸ Runs.one _) hrun
      exact False.elim (Runs.never_halts (fun c => c.stateB = true ∧ c.high = 0)
        (fun c ⟨hs, hz⟩ => by
      have hst : step 2142 c = some ⟨true, true :: c.lower, 0⟩ := by
        rw [step_eq_if, hs, hz]
        have h1 : trOut 2142 true 0 = false := by decide
        have h2 : trStateB 2142 true 0 = true := by decide
        have h3 : trWrite 2142 true 0 = true := by decide
        simp [h1, h2, h3]
      exact ⟨_, hst, rfl, rfl⟩) ⟨rfl, rfl⟩ hr1)
    · obtain ⟨z, q, heq, hbl⟩ := exists_trailing_zeros (by omega : 0 < input / 2)
      have hdiv_lt : input / 2 < 2 ^ (n - 1) := by
        have hlt := hf.2
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by
          cases n with | zero => omega | succ u => simp [pow_succ']
        omega
      have hzn : z + 1 ≤ n - 1 := by have := bitlen_le_of_lt_pow hdiv_lt; omega
      cases z with
      | zero =>
        simp only [pow_zero, one_mul] at heq
        rw [heq] at hstep
        have s2 : step 2142 ⟨true, [false], 2 * q + 1⟩ = some ⟨false, [], 4 * q + 2⟩ := by
          exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        have s3 : step 2142 ⟨false, [], 4 * q + 2⟩ = none := step_concrete_out_nil (rd := 0) (by omega) (by decide)
        have := Runs.det_halt hrun (Runs.more hstep (Runs.more s2 (s3 ▸ Runs.one _)))
        exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
      | succ z' =>
        have haux := run_2142_aux (z' + 1) [false] q (by omega)
        rw [← heq] at haux
        have hev2 : (input / 2) % 2 = 0 := by
          rw [heq]
          have : 2 ^ (z' + 1) * (2 * q + 1) = 2 * (2 ^ z' * (2 * q + 1)) := by ring
          omega
        have s2 : step 2142 ⟨false, [false], input / 2⟩ = some ⟨false, [], 2 * (input / 2)⟩ := by
          exact step_out_cons_eq (rd := 0) (w := false) hev2 (by simp; try omega) (by decide) (by decide) (by decide)
        have s3 : step 2142 ⟨false, [], 2 * (input / 2)⟩ = none :=
          step_concrete_out_nil (rd := 0) (by omega) (by decide)
        have hdet := Runs.det_halt hrun (Runs.trans' (Runs.more hstep haux) (Runs.more s2 (s3 ▸ Runs.one _)))
        have h4 : 4 ≤ 2 ^ (z' + 1 + 2) := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ z' + 1 + 2 by omega); omega
        have hpow : 2 ^ (z' + 1 + 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpow2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
        have hge2 : 2 ≤ 2 ^ n := by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hn; simpa using this
        exact le_bound_of_exp hn (by omega)

/-! ## Section 4: The 5 Linear Special Rules (2207, 2506, 2947, 3427, 3854) -/

/-! ### Rule 2207: A0=(A,1,I) A1=(B,0,I) B0=(B,1,O) B1=(A,1,O) -> ≤ 7 -/

def endsTT : List Bool → Prop
  | [true, true] => True
  | _ :: rest => endsTT rest
  | _ => False

lemma endsTT_cons (b : Bool) {L : List Bool} (h : endsTT L) : endsTT (b :: L) := by
  cases L with
  | nil => exact h.elim
  | cons x xs =>
    cases xs with
    | nil => cases x <;> exact h.elim
    | cons y ys => simp only [endsTT]; exact h

def inv2207 (c : Config) : Prop :=
  (c.stateB = false ∧ c.lower = [] ∧ (c.high % 8 = 0 ∨ c.high % 8 = 4 ∨ c.high % 8 = 6 ∨ c.high % 8 = 7)) ∨
  (c.stateB = false ∧ c.lower = [true] ∧ (c.high % 4 = 0 ∨ c.high % 4 = 2 ∨ c.high % 4 = 3)) ∨
  (c.stateB = true ∧ c.lower = [false] ∧ c.high % 4 = 3) ∨
  (c.stateB = true ∧ c.lower = [true] ∧ c.high % 4 = 3) ∨
  (c.stateB = true ∧ c.lower = [false, true] ∧ c.high % 2 = 1) ∨
  endsTT c.lower

lemma inv2207_step (c : Config) (hc : inv2207 c) : ∃ d, step 2207 c = some d ∧ inv2207 d := by
  have stepA0 (c' : Config) (hs : c'.stateB = false) (hm : c'.high % 2 = 0) :
      step 2207 c' = some ⟨false, true :: c'.lower, c'.high / 2⟩ := by
    rw [step_eq_if, hs, hm]
    have h1 : trOut 2207 false 0 = false := by decide
    have h2 : trStateB 2207 false 0 = false := by decide
    have h3 : trWrite 2207 false 0 = true := by decide
    simp [h1, h2, h3]
  have stepA1 (c' : Config) (hs : c'.stateB = false) (hm : c'.high % 2 = 1) :
      step 2207 c' = some ⟨true, false :: c'.lower, c'.high / 2⟩ := by
    rw [step_eq_if, hs, hm]
    have h1 : trOut 2207 false 1 = false := by decide
    have h2 : trStateB 2207 false 1 = true := by decide
    have h3 : trWrite 2207 false 1 = false := by decide
    simp [h1, h2, h3]
  have stepB0 (c' : Config) (b : Bool) (L : List Bool) (hs : c'.stateB = true) (hL : c'.lower = b :: L) (hm : c'.high % 2 = 0) :
      step 2207 c' = some ⟨true, L, 2 * (2 * (c'.high / 2) + 1) + b.toNat⟩ := by
    rw [step_eq_if, hs, hL, hm]
    have h1 : trOut 2207 true 0 = true := by decide
    have h2 : trStateB 2207 true 0 = true := by decide
    have h3 : trWrite 2207 true 0 = true := by decide
    simp [h1, h2, h3, outward]
  have stepB1 (c' : Config) (b : Bool) (L : List Bool) (hs : c'.stateB = true) (hL : c'.lower = b :: L) (hm : c'.high % 2 = 1) :
      step 2207 c' = some ⟨false, L, 2 * (2 * (c'.high / 2) + 1) + b.toNat⟩ := by
    rw [step_eq_if, hs, hL, hm]
    have h1 : trOut 2207 true 1 = true := by decide
    have h2 : trStateB 2207 true 1 = false := by decide
    have h3 : trWrite 2207 true 1 = true := by decide
    simp [h1, h2, h3, outward]
  rcases hc with ⟨hs, hL, hm⟩ | ⟨hs, hL, hm⟩ | ⟨hs, hL, hm⟩ | ⟨hs, hL, hm⟩ | ⟨hs, hL, hm⟩ | hett
  · rcases hm with hm | hm | hm | hm
    · exact ⟨_, hL ▸ stepA0 c hs (by omega), Or.inr (Or.inl ⟨rfl, rfl, Or.inl (by dsimp only; omega)⟩)⟩
    · exact ⟨_, hL ▸ stepA0 c hs (by omega), Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inl (by dsimp only; omega))⟩)⟩
    · exact ⟨_, hL ▸ stepA0 c hs (by omega), Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (by dsimp only; omega))⟩)⟩
    · exact ⟨_, hL ▸ stepA1 c hs (by omega), Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by dsimp only; omega⟩))⟩
  · rcases hm with hm | hm | hm
    · exact ⟨⟨false, [true, true], c.high / 2⟩, hL ▸ stepA0 c hs (by omega), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr trivial))))⟩
    · exact ⟨⟨false, [true, true], c.high / 2⟩, hL ▸ stepA0 c hs (by omega), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr trivial))))⟩
    · exact ⟨_, hL ▸ stepA1 c hs (by omega), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by dsimp only; omega⟩))))⟩
  · exact ⟨_, stepB1 c false [] hs hL (by omega), Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inl (by dsimp only; simp; omega)))⟩⟩
  · exact ⟨_, stepB1 c true [] hs hL (by omega), Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inr (by dsimp only; simp; omega)))⟩⟩
  · exact ⟨_, stepB1 c false [true] hs hL hm, Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inl (by dsimp only; simp; omega))⟩)⟩
  · cases hsb : c.stateB
    · have hm : c.high % 2 = 0 ∨ c.high % 2 = 1 := by omega
      rcases hm with hm | hm
      · exact ⟨_, stepA0 c hsb hm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (endsTT_cons true hett)))))⟩
      · exact ⟨_, stepA1 c hsb hm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (endsTT_cons false hett)))))⟩
    · cases hL : c.lower with
      | nil => rw [hL] at hett; exact hett.elim
      | cons b rest =>
        cases hrest : rest with
        | nil => rw [hL, hrest] at hett; cases b <;> exact hett.elim
        | cons b2 rest2 =>
          cases hrest2 : rest2 with
          | nil =>
            rw [hL, hrest, hrest2] at hett
            cases b <;> cases b2
            · exact hett.elim
            · exact hett.elim
            · exact hett.elim
            · have hm : c.high % 2 = 0 ∨ c.high % 2 = 1 := by omega
              rcases hm with hm | hm
              · exact ⟨_, stepB0 c true [true] hsb (by rw [hL, hrest, hrest2]) hm, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by dsimp only; simp; omega⟩)))⟩
              · exact ⟨_, stepB1 c true [true] hsb (by rw [hL, hrest, hrest2]) hm, Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (by dsimp only; simp; omega))⟩)⟩
          | cons b3 rest3 =>
            rw [hL, hrest, hrest2] at hett
            have hett' : endsTT (b2 :: b3 :: rest3) := by simp only [endsTT] at hett; exact hett
            have hm : c.high % 2 = 0 ∨ c.high % 2 = 1 := by omega
            rcases hm with hm | hm
            · exact ⟨_, stepB0 c b (b2 :: b3 :: rest3) hsb (by rw [hL, hrest, hrest2]) hm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hett'))))⟩
            · exact ⟨_, stepB1 c b (b2 :: b3 :: rest3) hsb (by rw [hL, hrest, hrest2]) hm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hett'))))⟩

lemma bound_2207 {n input k : ℕ} (hrun : Runs 2207 ⟨false, [], input⟩ k none) :
    k ≤ bound n := by
  have hm : input % 8 = 0 ∨ input % 8 = 1 ∨ input % 8 = 2 ∨ input % 8 = 3 ∨
      input % 8 = 4 ∨ input % 8 = 5 ∨ input % 8 = 6 ∨ input % 8 = 7 := by omega
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm
  · exact False.elim (Runs.never_halts inv2207 inv2207_step (Or.inl ⟨rfl, rfl, Or.inl hm⟩) hrun)
  · set q := input / 8; have hq : input = 8 * q + 1 := by omega
    rw [hq] at hrun
    have s1 : step 2207 ⟨false, [], 8 * q + 1⟩ = some ⟨true, [false], 4 * q⟩ :=
      step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
    have s2 : step 2207 ⟨true, [false], 4 * q⟩ = some ⟨true, [], 8 * q + 2⟩ :=
      step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; omega) (by decide) (by decide) (by decide)
    have s3 : step 2207 ⟨true, [], 8 * q + 2⟩ = none :=
      step_concrete_out_nil (rd := 0) (by omega) (by decide)
    have := Runs.det_halt hrun (Runs.more s1 (Runs.more s2 (s3 ▸ Runs.one _)))
    exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
  · set q := input / 8; have hq : input = 8 * q + 2 := by omega
    rw [hq] at hrun
    have s1 : step 2207 ⟨false, [], 8 * q + 2⟩ = some ⟨false, [true], 4 * q + 1⟩ :=
      step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
    have s2 : step 2207 ⟨false, [true], 4 * q + 1⟩ = some ⟨true, [false, true], 2 * q⟩ :=
      step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
    have s3 : step 2207 ⟨true, [false, true], 2 * q⟩ = some ⟨true, [true], 4 * q + 2⟩ :=
      step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; omega) (by decide) (by decide) (by decide)
    have s4 : step 2207 ⟨true, [true], 4 * q + 2⟩ = some ⟨true, [], 8 * q + 7⟩ :=
      step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; omega) (by decide) (by decide) (by decide)
    have s5 : step 2207 ⟨true, [], 8 * q + 7⟩ = none :=
      step_concrete_out_nil (rd := 1) (by omega) (by decide)
    have := Runs.det_halt hrun (Runs.more s1 (Runs.more s2 (Runs.more s3 (Runs.more s4 (s5 ▸ Runs.one _)))))
    exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
  · -- input % 8 = 3 -> 7 steps
    set q := input / 8
    have hq : input = 8 * q + 3 := by omega
    rw [hq] at hrun
    have s1 : step 2207 ⟨false, [], 8 * q + 3⟩ = some ⟨true, [false], 4 * q + 1⟩ := by
      exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
    have s2 : step 2207 ⟨true, [false], 4 * q + 1⟩ = some ⟨false, [], 8 * q + 2⟩ := by
      exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
    have s3 : step 2207 ⟨false, [], 8 * q + 2⟩ = some ⟨false, [true], 4 * q + 1⟩ := by
      exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
    have s4 : step 2207 ⟨false, [true], 4 * q + 1⟩ = some ⟨true, [false, true], 2 * q⟩ := by
      exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
    have s5 : step 2207 ⟨true, [false, true], 2 * q⟩ = some ⟨true, [true], 4 * q + 2⟩ := by
      exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
    have s6 : step 2207 ⟨true, [true], 4 * q + 2⟩ = some ⟨true, [], 8 * q + 7⟩ := by
      exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
    have s7 : step 2207 ⟨true, [], 8 * q + 7⟩ = none := step_concrete_out_nil (rd := 1) (by omega) (by decide)
    have := Runs.det_halt hrun (Runs.more s1 (Runs.more s2 (Runs.more s3 (Runs.more s4 (Runs.more s5 (Runs.more s6 (s7 ▸ Runs.one _)))))))
    exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
  · exact False.elim (Runs.never_halts inv2207 inv2207_step (Or.inl ⟨rfl, rfl, Or.inr (Or.inl hm)⟩) hrun)
  · set q := input / 8; have hq : input = 8 * q + 5 := by omega
    rw [hq] at hrun
    have s1 : step 2207 ⟨false, [], 8 * q + 5⟩ = some ⟨true, [false], 4 * q + 2⟩ :=
      step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
    have s2 : step 2207 ⟨true, [false], 4 * q + 2⟩ = some ⟨true, [], 8 * q + 6⟩ :=
      step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; omega) (by decide) (by decide) (by decide)
    have s3 : step 2207 ⟨true, [], 8 * q + 6⟩ = none :=
      step_concrete_out_nil (rd := 0) (by omega) (by decide)
    have := Runs.det_halt hrun (Runs.more s1 (Runs.more s2 (s3 ▸ Runs.one _)))
    exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
  · exact False.elim (Runs.never_halts inv2207 inv2207_step (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inl hm))⟩) hrun)
  · exact False.elim (Runs.never_halts inv2207 inv2207_step (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inr hm))⟩) hrun)

/-! ### Rules 2506 & 2947: Alternating-L 2-phase (≤ 2n + 3) -/

def alt2506 : Bool → List Bool → Prop
  | _, [] => True
  | true, false :: L => alt2506 false L
  | false, true :: L => alt2506 true L
  | _, _ => False

lemma run_2506_out : ∀ (L : List Bool) (sb : Bool) (h : ℕ),
    alt2506 sb L → ((sb = false ∧ h % 2 = 0) ∨ (sb = true ∧ h % 2 = 1)) →
    Runs 2506 ⟨sb, L, h⟩ (L.length + 1) none := by
  intro L
  induction L with
  | nil =>
    intro sb h _ hcond
    rcases hcond with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact (step_concrete_out_nil (rule := 2506) (sb := false) hm (by decide)) ▸ Runs.one _
    · exact (step_concrete_out_nil (rule := 2506) (sb := true) hm (by decide)) ▸ Runs.one _
  | cons b L' ih =>
    intro sb h halt hcond
    rcases hcond with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · cases b with
      | false => exact halt.elim
      | true =>
        have hs : step 2506 ⟨false, true :: L', h⟩ = some ⟨true, L', 2 * (2 * (h / 2) + 1) + 1⟩ :=
          step_out_cons_eq (rd := 0) (w := true) hm rfl (by decide) (by decide) (by decide)
        exact Runs.more hs (ih true _ halt (Or.inr ⟨rfl, by omega⟩))
    · cases b with
      | true => exact halt.elim
      | false =>
        have hs : step 2506 ⟨true, false :: L', h⟩ = some ⟨false, L', 2 * (2 * (h / 2) + 0) + 0⟩ :=
          step_out_cons_eq (rd := 1) (w := false) hm rfl (by decide) (by decide) (by decide)
        exact Runs.more hs (ih false _ halt (Or.inl ⟨rfl, by omega⟩))

lemma bound_2506_gen : ∀ (bl : ℕ) (sb : Bool) (L : List Bool) (h k : ℕ),
    bitlen h ≤ bl → alt2506 sb L → Runs 2506 ⟨sb, L, h⟩ k none →
    k ≤ 2 * bl + L.length + 3 := by
  intro bl
  induction bl with
  | zero =>
    intro sb L h k hbl halt hrun
    have hh0 : h = 0 := by cases h with | zero => rfl | succ m => simp [bitlen] at hbl
    subst hh0
    cases sb with
    | false =>
      have := Runs.det_halt hrun (run_2506_out L false 0 halt (Or.inl ⟨rfl, rfl⟩))
      omega
    | true =>
      have hs : step 2506 ⟨true, L, 0⟩ = some ⟨false, true :: L, 0⟩ :=
        step_concrete_in (rd := 0) rfl (by decide) (by decide) (by decide)
      have hout := run_2506_out (true :: L) false 0 halt (Or.inl ⟨rfl, rfl⟩)
      have := Runs.det_halt hrun (Runs.more hs hout)
      simp at this; omega
  | succ m ih =>
    intro sb L h k hbl halt hrun
    cases sb with
    | false =>
      by_cases hm : h % 2 = 0
      · have := Runs.det_halt hrun (run_2506_out L false h halt (Or.inl ⟨rfl, hm⟩))
        omega
      · have hs : step 2506 ⟨false, L, h⟩ = some ⟨true, false :: L, h / 2⟩ :=
          step_in_eq (rd := 1) (by omega) rfl (by decide) (by decide) (by decide)
        obtain ⟨k', hk', hr'⟩ := Runs.split (hs ▸ Runs.one _) hrun
        have hbl' : bitlen (h / 2) ≤ m := by
          have := bitlen_two_mul_add (h := h / 2) (b := 1) (by norm_num) (by omega)
          have h2 : 2 * (h / 2) + 1 = h := by omega
          rw [h2] at this; omega
        have := ih true (false :: L) (h / 2) k' hbl' halt hr'
        simp at this; omega
    | true =>
      by_cases hm : h % 2 = 1
      · have := Runs.det_halt hrun (run_2506_out L true h halt (Or.inr ⟨rfl, hm⟩))
        omega
      · have hs : step 2506 ⟨true, L, h⟩ = some ⟨false, true :: L, h / 2⟩ :=
          step_in_eq (rd := 0) (by omega) rfl (by decide) (by decide) (by decide)
        obtain ⟨k', hk', hr'⟩ := Runs.split (hs ▸ Runs.one _) hrun
        have hbl' : bitlen (h / 2) ≤ m := by
          by_cases h0 : h = 0
          · subst h0; simp [bitlen]
          · have := bitlen_two_mul_add (h := h / 2) (b := 0) (by norm_num) (by omega)
            have h2 : 2 * (h / 2) + 0 = h := by omega
            rw [h2] at this; omega
        have := ih false (true :: L) (h / 2) k' hbl' halt hr'
        simp at this; omega

lemma bound_2506 {n input k : ℕ} (hf : fits n input)
    (hrun : Runs 2506 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  have := bound_2506_gen n false [] input k (bitlen_le_of_lt_pow hf.2) trivial hrun
  exact le_bound_of_quad (le_quad_sub_one (by simp at this; nlinarith))

def alt2947 : Bool → List Bool → Prop
  | _, [] => True
  | true, true :: L => alt2947 false L
  | false, false :: L => alt2947 true L
  | _, _ => False

lemma run_2947_out : ∀ (L : List Bool) (sb : Bool) (h : ℕ),
    alt2947 sb L → ((sb = false ∧ h % 2 = 1) ∨ (sb = true ∧ h % 2 = 0)) →
    Runs 2947 ⟨sb, L, h⟩ (L.length + 1) none := by
  intro L
  induction L with
  | nil =>
    intro sb h _ hcond
    rcases hcond with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact (step_concrete_out_nil (rule := 2947) (sb := false) hm (by decide)) ▸ Runs.one _
    · exact (step_concrete_out_nil (rule := 2947) (sb := true) hm (by decide)) ▸ Runs.one _
  | cons b L' ih =>
    intro sb h halt hcond
    rcases hcond with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · cases b with
      | true => exact halt.elim
      | false =>
        have hs : step 2947 ⟨false, false :: L', h⟩ = some ⟨true, L', 2 * (2 * (h / 2) + 0) + 0⟩ :=
          step_out_cons_eq (rd := 1) (w := false) hm rfl (by decide) (by decide) (by decide)
        exact Runs.more hs (ih true _ halt (Or.inr ⟨rfl, by omega⟩))
    · cases b with
      | false => exact halt.elim
      | true =>
        have hs : step 2947 ⟨true, true :: L', h⟩ = some ⟨false, L', 2 * (2 * (h / 2) + 1) + 1⟩ :=
          step_out_cons_eq (rd := 0) (w := true) hm rfl (by decide) (by decide) (by decide)
        exact Runs.more hs (ih false _ halt (Or.inl ⟨rfl, by omega⟩))

lemma bound_2947_gen : ∀ (bl : ℕ) (sb : Bool) (L : List Bool) (h k : ℕ),
    bitlen h ≤ bl → alt2947 sb L → Runs 2947 ⟨sb, L, h⟩ k none →
    k ≤ 2 * bl + L.length + 3 := by
  intro bl
  induction bl with
  | zero =>
    intro sb L h k hbl halt hrun
    have hh0 : h = 0 := by cases h with | zero => rfl | succ m => simp [bitlen] at hbl
    subst hh0
    cases sb with
    | true =>
      have := Runs.det_halt hrun (run_2947_out L true 0 halt (Or.inr ⟨rfl, rfl⟩))
      omega
    | false =>
      have hs : step 2947 ⟨false, L, 0⟩ = some ⟨true, true :: L, 0⟩ :=
        step_concrete_in (rd := 0) rfl (by decide) (by decide) (by decide)
      have hout := run_2947_out (true :: L) true 0 halt (Or.inr ⟨rfl, rfl⟩)
      have := Runs.det_halt hrun (Runs.more hs hout)
      simp at this; omega
  | succ m ih =>
    intro sb L h k hbl halt hrun
    cases sb with
    | false =>
      by_cases hm : h % 2 = 1
      · have := Runs.det_halt hrun (run_2947_out L false h halt (Or.inl ⟨rfl, hm⟩))
        omega
      · have hs : step 2947 ⟨false, L, h⟩ = some ⟨true, true :: L, h / 2⟩ :=
          step_in_eq (rd := 0) (by omega) rfl (by decide) (by decide) (by decide)
        obtain ⟨k', hk', hr'⟩ := Runs.split (hs ▸ Runs.one _) hrun
        have hbl' : bitlen (h / 2) ≤ m := by
          by_cases h0 : h = 0
          · subst h0; simp [bitlen]
          · have := bitlen_two_mul_add (h := h / 2) (b := 0) (by norm_num) (by omega)
            have h2 : 2 * (h / 2) + 0 = h := by omega
            rw [h2] at this; omega
        have := ih true (true :: L) (h / 2) k' hbl' halt hr'
        simp at this; omega
    | true =>
      by_cases hm : h % 2 = 0
      · have := Runs.det_halt hrun (run_2947_out L true h halt (Or.inr ⟨rfl, hm⟩))
        omega
      · have hs : step 2947 ⟨true, L, h⟩ = some ⟨false, false :: L, h / 2⟩ :=
          step_in_eq (rd := 1) (by omega) rfl (by decide) (by decide) (by decide)
        obtain ⟨k', hk', hr'⟩ := Runs.split (hs ▸ Runs.one _) hrun
        have hbl' : bitlen (h / 2) ≤ m := by
          have := bitlen_two_mul_add (h := h / 2) (b := 1) (by norm_num) (by omega)
          have h2 : 2 * (h / 2) + 1 = h := by omega
          rw [h2] at this; omega
        have := ih false (false :: L) (h / 2) k' hbl' halt hr'
        simp at this; omega

lemma bound_2947 {n input k : ℕ} (hf : fits n input)
    (hrun : Runs 2947 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  have := bound_2947_gen n false [] input k (bitlen_le_of_lt_pow hf.2) trivial hrun
  exact le_bound_of_quad (le_quad_sub_one (by simp at this; nlinarith))

/-! ### Rule 3427: A0=(B,0,O) A1=(B,1,I) B0=(A,1,O) B1=(B,0,I) -> ≤ 2n + 9 -/

lemma out_3427_pairs : ∀ (j : ℕ) (L : List Bool) (q : ℕ), 0 < j →
    ∃ u, Runs 3427 ⟨true, List.replicate (2 * j) false ++ L, 2 * q⟩ (2 * j)
      (some ⟨true, L, 4 * u⟩) := by
  intro j
  induction j with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    have hrep : List.replicate (2 * (k + 1)) false ++ L = false :: false :: (List.replicate (2 * k) false ++ L) := by
      have : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      rw [this, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    rw [hrep]
    have s1 : step 3427 ⟨true, false :: false :: (List.replicate (2 * k) false ++ L), 2 * q⟩ =
        some ⟨false, false :: (List.replicate (2 * k) false ++ L), 4 * q + 2⟩ := by
      exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
    have s2 : step 3427 ⟨false, false :: (List.replicate (2 * k) false ++ L), 4 * q + 2⟩ =
        some ⟨true, List.replicate (2 * k) false ++ L, 4 * (2 * q + 1)⟩ := by
      exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
    cases k with
    | zero =>
      simp only [mul_zero, List.replicate_zero, List.nil_append] at s1 s2 ⊢
      exact ⟨2 * q + 1, Runs.more s1 (s2 ▸ Runs.one _)⟩
    | succ k' =>
      obtain ⟨u, hrem⟩ := ih L (2 * (2 * q + 1)) (by omega)
      have h4 : 2 * (2 * (2 * q + 1)) = 4 * (2 * q + 1) := by ring
      rw [h4] at hrem
      exact ⟨u, Runs.more s1 (Runs.more s2 hrem)⟩

lemma finish_3427_B_4v1 (v : ℕ) : Runs 3427 ⟨true, [], 4 * v + 1⟩ 3 none := by
  have s1 : step 3427 ⟨true, [], 4 * v + 1⟩ = some ⟨true, [false], 2 * v⟩ := by
    exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
  have s2 : step 3427 ⟨true, [false], 2 * v⟩ = some ⟨false, [], 4 * v + 2⟩ := by
    exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
  have s3 : step 3427 ⟨false, [], 4 * v + 2⟩ = none := step_concrete_out_nil (rd := 0) (by omega) (by decide)
  exact Runs.more s1 (Runs.more s2 (s3 ▸ Runs.one _))

lemma finish_3427_A_8v3 (v : ℕ) : Runs 3427 ⟨false, [], 8 * v + 3⟩ 7 none := by
  have s1 : step 3427 ⟨false, [], 8 * v + 3⟩ = some ⟨true, [true], 4 * v + 1⟩ := by
    exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
  have s2 : step 3427 ⟨true, [true], 4 * v + 1⟩ = some ⟨true, [false, true], 2 * v⟩ := by
    exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
  have s3 : step 3427 ⟨true, [false, true], 2 * v⟩ = some ⟨false, [true], 4 * v + 2⟩ := by
    exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
  have s4 : step 3427 ⟨false, [true], 4 * v + 2⟩ = some ⟨true, [], 4 * (2 * v + 1) + 1⟩ := by
    exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
  exact Runs.more s1 (Runs.more s2 (Runs.more s3 (Runs.more s4 (finish_3427_B_4v1 (2 * v + 1)))))

lemma bound_3427_from_4q3 {x k : ℕ} (hx : x % 4 = 3) (hrun : Runs 3427 ⟨false, [], x⟩ k none) :
    k ≤ 2 * bitlen x + 7 := by
  obtain ⟨m, q, heq, hm, _, _⟩ := exists_trailing_ones x
  have hm2 : 2 ≤ m := by
    cases m with
    | zero => simp at heq; omega
    | succ m' =>
      cases m' with
      | zero => simp at heq; omega
      | succ _ => omega
  have s1 : step 3427 ⟨false, [], x⟩ = some ⟨true, [true], x / 2⟩ :=
    step_in_eq (rd := 1) (by omega) rfl (by decide) (by decide) (by decide)
  have hxdiv : x / 2 = 2 ^ (m - 1) * (2 * q) + (2 ^ (m - 1) - 1) := by
    cases m with | zero => omega | succ m' =>
      have hpow : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by norm_num)
      have h2 : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
      have h2q : 2 ^ (m' + 1) * (2 * q) = 2 * (2 ^ m' * (2 * q)) := by ring
      simp only [Nat.add_sub_cancel]; omega
  have hin := in_ones_run (rule := 3427) (st := true) (w := false) (by decide) (by decide) (by decide) (m - 1) [true] q (by omega)
  rw [← hxdiv] at hin
  obtain ⟨k1, hk1, hr1⟩ := Runs.split (Runs.more s1 hin) hrun
  by_cases hpar : (m - 1) % 2 = 1
  · -- m - 1 = 2*j + 1
    set j := (m - 1) / 2
    have hmr : m - 1 = 2 * j + 1 := by omega
    have hto : ∃ v, Runs 3427 ⟨true, List.replicate (m - 1) false ++ [true], 2 * q⟩ (2 * j + 2)
        (some ⟨true, [], 4 * v + 1⟩) := by
      rw [hmr]
      by_cases hj : j = 0
      · rw [hj]; simp only [mul_zero, zero_add, List.replicate_one, List.singleton_append]
        have r1 : step 3427 ⟨true, [false, true], 2 * q⟩ = some ⟨false, [true], 4 * q + 2⟩ := by
          exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        have r2 : step 3427 ⟨false, [true], 4 * q + 2⟩ = some ⟨true, [], 4 * (2 * q + 1) + 1⟩ := by
          exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        exact ⟨2 * q + 1, Runs.more r1 (r2 ▸ Runs.one _)⟩
      · obtain ⟨u, hpairs⟩ := out_3427_pairs j [false, true] q (by omega)
        have hrep : List.replicate (2 * j) false ++ [false, true] = List.replicate (2 * j + 1) false ++ [true] := by
          rw [← replicate_append_cons]
        rw [hrep] at hpairs
        have r1 : step 3427 ⟨true, [false, true], 4 * u⟩ = some ⟨false, [true], 8 * u + 2⟩ := by
          exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        have r2 : step 3427 ⟨false, [true], 8 * u + 2⟩ = some ⟨true, [], 4 * (4 * u + 1) + 1⟩ := by
          exact step_out_cons_eq (rd := 0) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
        exact ⟨4 * u + 1, Runs.trans' hpairs (Runs.more r1 (r2 ▸ Runs.one _))⟩
    obtain ⟨v, hto⟩ := hto
    have hdet := Runs.det_halt hr1 (Runs.trans' hto (finish_3427_B_4v1 v))
    omega
  · -- m - 1 = 2*j (with j ≥ 1 since m ≥ 2 and m-1 even!)
    set j := (m - 1) / 2
    have hmr : m - 1 = 2 * j := by omega
    have hj : 0 < j := by omega
    obtain ⟨u, hpairs⟩ := out_3427_pairs j [true] q hj
    rw [← hmr] at hpairs
    have r1 : step 3427 ⟨true, [true], 4 * u⟩ = some ⟨false, [], 8 * u + 3⟩ := by
      exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
    have hdet := Runs.det_halt hr1 (Runs.trans' (Runs.trans' hpairs (r1 ▸ Runs.one _)) (finish_3427_A_8v3 u))
    omega

lemma bound_3427 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 3427 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  have hbl := bitlen_le_of_lt_pow hf.2
  by_cases hev : input % 2 = 0
  · have hlast : step 3427 ⟨false, [], input⟩ = none := step_concrete_out_nil hev (by decide)
    have := Runs.det_halt hrun (hlast ▸ Runs.one _)
    exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
  · by_cases hm4 : input % 4 = 3
    · have := bound_3427_from_4q3 hm4 hrun
      exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
    · -- input = 4*q + 1 -> 2 steps to (false, [], 4*q + 3)
      set q := input / 4
      have hq : input = 4 * q + 1 := by omega
      have s1 : step 3427 ⟨false, [], 4 * q + 1⟩ = some ⟨true, [true], 2 * q⟩ := by
        exact step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
      have s2 : step 3427 ⟨true, [true], 2 * q⟩ = some ⟨false, [], 4 * q + 3⟩ := by
        exact step_out_cons_eq (rd := 0) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      rw [hq] at hrun
      obtain ⟨k1, hk1, hr1⟩ := Runs.split (Runs.more s1 (s2 ▸ Runs.one _)) hrun
      have hbl3 : bitlen (4 * q + 3) ≤ n + 1 := by
        apply bitlen_le_of_lt_pow
        have : 4 * q + 1 < 2 ^ n := hq ▸ hf.2
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
        omega
      have := bound_3427_from_4q3 (by omega) hr1
      exact le_bound_of_quad (le_quad_sub_one (by nlinarith))

/-! ### Rule 3854: A0=(B,0,I) A1=(B,1,O) B0=(B,1,I) B1=(A,0,O) -> ≤ 2n + 9 -/

lemma out_3854_pairs : ∀ (j : ℕ) (L : List Bool) (q : ℕ), 0 < j →
    ∃ u, Runs 3854 ⟨true, List.replicate (2 * j) true ++ L, 2 * q + 1⟩ (2 * j)
      (some ⟨true, L, 4 * u + 3⟩) := by
  intro j
  induction j with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    have hrep : List.replicate (2 * (k + 1)) true ++ L = true :: true :: (List.replicate (2 * k) true ++ L) := by
      have : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      rw [this, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    rw [hrep]
    have s1 : step 3854 ⟨true, true :: true :: (List.replicate (2 * k) true ++ L), 2 * q + 1⟩ =
        some ⟨false, true :: (List.replicate (2 * k) true ++ L), 4 * q + 1⟩ := by
      exact step_out_cons_eq (rd := 1) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
    have s2 : step 3854 ⟨false, true :: (List.replicate (2 * k) true ++ L), 4 * q + 1⟩ =
        some ⟨true, List.replicate (2 * k) true ++ L, 4 * (2 * q) + 3⟩ := by
      exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
    cases k with
    | zero =>
      simp only [mul_zero, List.replicate_zero, List.nil_append] at s1 s2 ⊢
      exact ⟨2 * q, Runs.more s1 (s2 ▸ Runs.one _)⟩
    | succ k' =>
      obtain ⟨u, hrem⟩ := ih L (4 * q + 1) (by omega)
      have h4 : 2 * (4 * q + 1) + 1 = 4 * (2 * q) + 3 := by ring
      rw [h4] at hrem
      exact ⟨u, Runs.more s1 (Runs.more s2 hrem)⟩

lemma finish_3854_B_4v2 (v : ℕ) : Runs 3854 ⟨true, [], 4 * v + 2⟩ 3 none := by
  have s1 : step 3854 ⟨true, [], 4 * v + 2⟩ = some ⟨true, [true], 2 * v + 1⟩ := by
    exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
  have s2 : step 3854 ⟨true, [true], 2 * v + 1⟩ = some ⟨false, [], 4 * v + 1⟩ := by
    exact step_out_cons_eq (rd := 1) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
  have s3 : step 3854 ⟨false, [], 4 * v + 1⟩ = none := step_concrete_out_nil (rd := 1) (by omega) (by decide)
  exact Runs.more s1 (Runs.more s2 (s3 ▸ Runs.one _))

lemma finish_3854_A_8v4 (v : ℕ) : Runs 3854 ⟨false, [], 8 * v + 4⟩ 7 none := by
  have s1 : step 3854 ⟨false, [], 8 * v + 4⟩ = some ⟨true, [false], 4 * v + 2⟩ := by
    exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
  have s2 : step 3854 ⟨true, [false], 4 * v + 2⟩ = some ⟨true, [true, false], 2 * v + 1⟩ := by
    exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
  have s3 : step 3854 ⟨true, [true, false], 2 * v + 1⟩ = some ⟨false, [false], 4 * v + 1⟩ := by
    exact step_out_cons_eq (rd := 1) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
  have s4 : step 3854 ⟨false, [false], 4 * v + 1⟩ = some ⟨true, [], 4 * (2 * v) + 2⟩ := by
    exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
  exact Runs.more s1 (Runs.more s2 (Runs.more s3 (Runs.more s4 (finish_3854_B_4v2 (2 * v)))))

lemma in_zeros_run_B3854 : ∀ (z : ℕ) (L : List Bool) (q : ℕ), 0 < z →
    Runs 3854 ⟨true, L, 2 ^ z * (2 * q + 1)⟩ z
      (some ⟨true, List.replicate z true ++ L, 2 * q + 1⟩) := by
  intro z
  induction z with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro L q _
    have h2 : 2 ^ (k + 1) * (2 * q + 1) = 2 * (2 ^ k * (2 * q + 1)) := by ring
    have hstep : step 3854 ⟨true, L, 2 ^ (k + 1) * (2 * q + 1)⟩ =
        some ⟨true, true :: L, 2 ^ k * (2 * q + 1)⟩ := by
      exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
    cases k with
    | zero =>
      simp only [pow_zero, one_mul] at hstep ⊢
      exact hstep ▸ Runs.one _
    | succ k' =>
      have hrem := ih (true :: L) q (by omega)
      rw [replicate_append_cons] at hrem
      exact Runs.more hstep hrem

lemma bound_3854_from_4q {x k : ℕ} (hx : x % 4 = 0) (hrun : Runs 3854 ⟨false, [], x⟩ k none) :
    k ≤ 2 * bitlen x + 7 := by
  by_cases hx0 : x = 0
  · subst hx0
    exact False.elim (Runs.never_halts (fun c => c.high = 0)
      (fun c hz => by
      cases hs : c.stateB
      · have hst : step 3854 c = some ⟨true, false :: c.lower, 0⟩ := by
          rw [step_eq_if, hs, hz]
          have h1 : trOut 3854 false 0 = false := by decide
          have h2 : trStateB 3854 false 0 = true := by decide
          have h3 : trWrite 3854 false 0 = false := by decide
          simp [h1, h2, h3]
        exact ⟨_, hst, rfl⟩
      · have hst : step 3854 c = some ⟨true, true :: c.lower, 0⟩ := by
          rw [step_eq_if, hs, hz]
          have h1 : trOut 3854 true 0 = false := by decide
          have h2 : trStateB 3854 true 0 = true := by decide
          have h3 : trWrite 3854 true 0 = true := by decide
          simp [h1, h2, h3]
        exact ⟨_, hst, rfl⟩) rfl hrun)
  · obtain ⟨z, q, heq, hbl⟩ := exists_trailing_zeros (by omega : 0 < x)
    have hz2 : 2 ≤ z := by
      cases z with
      | zero => simp at heq; omega
      | succ z' =>
        cases z' with
        | zero => simp at heq; omega
        | succ _ => omega
    have s1 : step 3854 ⟨false, [], x⟩ = some ⟨true, [false], x / 2⟩ :=
      step_in_eq (rd := 0) (by omega) rfl (by decide) (by decide) (by decide)
    have hxdiv : x / 2 = 2 ^ (z - 1) * (2 * q + 1) := by
      cases z with | zero => omega | succ z' =>
        have : 2 ^ (z' + 1) * (2 * q + 1) = 2 * (2 ^ z' * (2 * q + 1)) := by ring
        simp only [Nat.add_sub_cancel]; omega
    have hin := in_zeros_run_B3854 (z - 1) [false] q (by omega)
    rw [← hxdiv] at hin
    obtain ⟨k1, hk1, hr1⟩ := Runs.split (Runs.more s1 hin) hrun
    by_cases hpar : (z - 1) % 2 = 1
    · set j := (z - 1) / 2
      have hzr : z - 1 = 2 * j + 1 := by omega
      have hto : ∃ v, Runs 3854 ⟨true, List.replicate (z - 1) true ++ [false], 2 * q + 1⟩ (2 * j + 2)
          (some ⟨true, [], 4 * v + 2⟩) := by
        rw [hzr]
        by_cases hj : j = 0
        · rw [hj]; simp only [mul_zero, zero_add, List.replicate_one, List.singleton_append]
          have r1 : step 3854 ⟨true, [true, false], 2 * q + 1⟩ = some ⟨false, [false], 4 * q + 1⟩ := by
            exact step_out_cons_eq (rd := 1) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
          have r2 : step 3854 ⟨false, [false], 4 * q + 1⟩ = some ⟨true, [], 4 * (2 * q) + 2⟩ := by
            exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
          exact ⟨2 * q, Runs.more r1 (r2 ▸ Runs.one _)⟩
        · obtain ⟨u, hpairs⟩ := out_3854_pairs j [true, false] q (by omega)
          have hrep : List.replicate (2 * j) true ++ [true, false] = List.replicate (2 * j + 1) true ++ [false] := by
            rw [← replicate_append_cons]
          rw [hrep] at hpairs
          have r1 : step 3854 ⟨true, [true, false], 4 * u + 3⟩ = some ⟨false, [false], 8 * u + 5⟩ := by
            exact step_out_cons_eq (rd := 1) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
          have r2 : step 3854 ⟨false, [false], 8 * u + 5⟩ = some ⟨true, [], 4 * (4 * u + 2) + 2⟩ := by
            exact step_out_cons_eq (rd := 1) (w := true) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
          exact ⟨4 * u + 2, Runs.trans' hpairs (Runs.more r1 (r2 ▸ Runs.one _))⟩
      obtain ⟨v, hto⟩ := hto
      have hdet := Runs.det_halt hr1 (Runs.trans' hto (finish_3854_B_4v2 v))
      omega
    · set j := (z - 1) / 2
      have hzr : z - 1 = 2 * j := by omega
      have hj : 0 < j := by omega
      obtain ⟨u, hpairs⟩ := out_3854_pairs j [false] q hj
      rw [← hzr] at hpairs
      have r1 : step 3854 ⟨true, [false], 4 * u + 3⟩ = some ⟨false, [], 8 * u + 4⟩ := by
        exact step_out_cons_eq (rd := 1) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      have hdet := Runs.det_halt hr1 (Runs.trans' (Runs.trans' hpairs (r1 ▸ Runs.one _)) (finish_3854_A_8v4 u))
      omega

lemma bound_3854 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 3854 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  have hbl := bitlen_le_of_lt_pow hf.2
  by_cases hodd : input % 2 = 1
  · have hlast : step 3854 ⟨false, [], input⟩ = none := step_concrete_out_nil hodd (by decide)
    have := Runs.det_halt hrun (hlast ▸ Runs.one _)
    exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
  · by_cases hm4 : input % 4 = 0
    · have := bound_3854_from_4q hm4 hrun
      exact le_bound_of_quad (le_quad_sub_one (by nlinarith))
    · set q := input / 4
      have hq : input = 4 * q + 2 := by omega
      have s1 : step 3854 ⟨false, [], 4 * q + 2⟩ = some ⟨true, [false], 2 * q + 1⟩ := by
        exact step_in_eq (rd := 0) (by omega) (by omega) (by decide) (by decide) (by decide)
      have s2 : step 3854 ⟨true, [false], 2 * q + 1⟩ = some ⟨false, [], 4 * q⟩ := by
        exact step_out_cons_eq (rd := 1) (w := false) (by omega) (by simp; try omega) (by decide) (by decide) (by decide)
      rw [hq] at hrun
      obtain ⟨k1, hk1, hr1⟩ := Runs.split (Runs.more s1 (s2 ▸ Runs.one _)) hrun
      have hbl0 : bitlen (4 * q) ≤ n := by
        apply bitlen_le_of_lt_pow
        have : 4 * q + 2 < 2 ^ n := hq ▸ hf.2
        omega
      have := bound_3854_from_4q (by omega) hr1
      exact le_bound_of_quad (le_quad_sub_one (by nlinarith))

/-! ## Section 5: The 6 Mechanism-B Quadratic Rules (1507, 3555, 2183, 2439, 2242, 2246) -/

def checkSimTrap (rule : ℕ) (isTrap : Config → Bool) : ℕ → Config → Bool
  | 0, c => isTrap c
  | f + 1, c =>
    if isTrap c then true
    else match step rule c with
      | none => true
      | some d => checkSimTrap rule isTrap f d

lemma checkSimTrap_sound {rule : ℕ} {isTrap : Config → Bool}
    (htrap : ∀ c, isTrap c = true → ∀ k, ¬ Runs rule c k none) :
    ∀ (f : ℕ) (c : Config) (k : ℕ),
      checkSimTrap rule isTrap f c = true → Runs rule c k none → k ≤ f := by
  intro f
  induction f with
  | zero =>
    intro c k hchk hrun
    exact False.elim (htrap c hchk k hrun)
  | succ f' ih =>
    intro c k hchk hrun
    unfold checkSimTrap at hchk
    by_cases ht : isTrap c = true
    · exact False.elim (htrap c ht k hrun)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hs : step rule c with
      | none =>
        have := Runs.det_halt hrun (hs ▸ Runs.one _)
        omega
      | some d =>
        rw [hs] at hchk
        obtain ⟨k', hk', hr'⟩ := Runs.split (hs ▸ Runs.one _) hrun
        have := ih d k' hchk hr'
        omega

def checkRange (rule : ℕ) (isTrap : Config → Bool) (lo bnd : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => checkSimTrap rule isTrap bnd ⟨false, [], lo + j⟩ && checkRange rule isTrap lo bnd j

lemma checkRange_sound {rule : ℕ} {isTrap : Config → Bool}
    (htrap : ∀ c, isTrap c = true → ∀ k, ¬ Runs rule c k none)
    {lo m bnd x k : ℕ} (hlo : lo ≤ x) (hhi : x < lo + m)
    (hchk : checkRange rule isTrap lo bnd m = true)
    (hrun : Runs rule ⟨false, [], x⟩ k none) : k ≤ bnd := by
  have hmem : ∀ u, checkRange rule isTrap lo bnd u = true →
      ∀ j < u, checkSimTrap rule isTrap bnd ⟨false, [], lo + j⟩ = true := by
    intro u
    induction u with
    | zero => intro _ _ hj; omega
    | succ u' ih =>
      intro h j hj
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases heq : j = u'
      · subst heq; exact h.1
      · exact ih h.2 j (by omega)
  have hsim := hmem m hchk (x - lo) (by omega)
  have hx : lo + (x - lo) = x := by omega
  rw [hx] at hsim
  exact checkSimTrap_sound htrap bnd _ k hsim hrun

def checkSmall6 (rule : ℕ) (isTrap : Config → Bool) : Bool :=
  checkRange rule isTrap 0 17 2 && checkRange rule isTrap 2 31 2 &&
  checkRange rule isTrap 4 49 4 && checkRange rule isTrap 8 71 8 &&
  checkRange rule isTrap 16 125 16 && checkRange rule isTrap 32 253 32

lemma checkSmall6_sound {rule : ℕ} {isTrap : Config → Bool}
    (htrap : ∀ c, isTrap c = true → ∀ k, ¬ Runs rule c k none)
    (hchk : checkSmall6 rule isTrap = true)
    {n input k : ℕ} (hn : 0 < n) (hn6 : n ≤ 6) (hf : fits n input)
    (hrun : Runs rule ⟨false, [], input⟩ k none) : k ≤ bound n := by
  unfold checkSmall6 at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hchk
  rcases hf with ⟨hlo, hhi⟩
  interval_cases n
  · simpa [bound] using checkRange_sound htrap (by omega) (by omega) h1 hrun
  · have : 2 ≤ input := by rcases hlo with h | h <;> omega
    simpa [bound] using checkRange_sound htrap this (by omega) h2 hrun
  · have : 4 ≤ input := by rcases hlo with h | h <;> omega
    simpa [bound] using checkRange_sound htrap this (by omega) h3 hrun
  · have : 8 ≤ input := by rcases hlo with h | h <;> omega
    simpa [bound] using checkRange_sound htrap this (by omega) h4 hrun
  · have : 16 ≤ input := by rcases hlo with h | h <;> omega
    simpa [bound] using checkRange_sound htrap this (by omega) h5 hrun
  · have : 32 ≤ input := by rcases hlo with h | h <;> omega
    simpa [bound] using checkRange_sound htrap this (by omega) h6 hrun

def checkSmall7 (rule : ℕ) (isTrap : Config → Bool) : Bool :=
  checkSmall6 rule isTrap && checkRange rule isTrap 64 509 64

lemma checkSmall7_sound {rule : ℕ} {isTrap : Config → Bool}
    (htrap : ∀ c, isTrap c = true → ∀ k, ¬ Runs rule c k none)
    (hchk : checkSmall7 rule isTrap = true)
    {n input k : ℕ} (hn : 0 < n) (hn7 : n ≤ 7) (hf : fits n input)
    (hrun : Runs rule ⟨false, [], input⟩ k none) : k ≤ bound n := by
  unfold checkSmall7 at hchk
  simp only [Bool.and_eq_true] at hchk
  by_cases hn6 : n ≤ 6
  · exact checkSmall6_sound htrap hchk.1 hn hn6 hf hrun
  · have hn7eq : n = 7 := by omega
    subst hn7eq
    rcases hf with ⟨hlo, hhi⟩
    have h64 : 64 ≤ input := by rcases hlo with h | h <;> omega
    simpa [bound] using checkRange_sound htrap h64 (by omega) hchk.2 hrun

lemma hZStrict_div2_odd {h : ℕ} (hodd : h % 2 = 1) :
    hZStrict (h / 2) = hZStrict h := by
  unfold hZStrict
  have hb := bitlen_two_mul_add (h := h / 2) (b := 1) (by norm_num) (by omega)
  have h2 : 2 * (h / 2) + 1 = h := by omega
  rw [h2] at hb
  have hp := popc_div2 h
  rw [hodd] at hp
  have hle1 := popc_le_bitlen (h / 2)
  have hle2 := popc_le_bitlen h
  omega

lemma hZStrict_out_even_write1 {h : ℕ} (hpos : 0 < h) (heven : h % 2 = 0) (b : Bool) :
    hZStrict (2 * (2 * (h / 2) + 1) + b.toNat) + (if b then 1 else 0) = hZStrict h := by
  unfold hZStrict
  have hge2 : 2 ≤ h := by omega
  have hb1 := bitlen_two_mul_add (h := h / 2) (b := 1) (by norm_num) (by omega)
  have hb2 := bitlen_two_mul_add (h := 2 * (h / 2) + 1) (b := b.toNat) (by cases b <;> decide) (by omega)
  have hbh : bitlen h = bitlen (h / 2) + 1 := by
    have := bitlen_two_mul_add (h := h / 2) (b := 0) (by norm_num) (by omega)
    have h2 : 2 * (h / 2) + 0 = h := by omega
    rwa [h2] at this
  have hp := popc_out h true b
  rw [heven] at hp
  simp only [Bool.toNat_true] at hp
  have hle1 := popc_le_bitlen h
  have hle2 := popc_le_bitlen (2 * (2 * (h / 2) + 1) + b.toNat)
  cases b <;> simp at hp hb2 hle2 ⊢ <;> omega

lemma mechB_phase1 {rule : ℕ} (outCond : Bool → ℕ → Bool)
    (hout_eq : ∀ sb h, trOut rule sb (h % 2) = outCond sb h)
    (hout_props : ∀ sb h, outCond sb h = true →
      h % 2 = 0 ∧ trWrite rule sb 0 = true ∧
      outCond (trStateB rule sb 0) (2 * (2 * (h / 2) + 1) + 0) = true)
    (S : ℕ) :
    ∀ (c : Config) (k : ℕ),
      c.lower.length + bitlen c.high = S →
      Runs rule c k none →
      k ≤ (2 * S + 1) * hZStrict c.high +
          (if outCond c.stateB c.high then c.lower.length + 1 else bitlen c.high + S) ∨
      ∃ t sb L k', k = t + k' ∧ L.length = S ∧
        t ≤ (2 * S + 1) * hZStrict c.high +
            (if outCond c.stateB c.high then c.lower.length + 1 else bitlen c.high + S) ∧
        Runs rule ⟨sb, L, 0⟩ k' none := by
  let Φ (c : Config) : ℕ :=
    (2 * S + 1) * hZStrict c.high +
    (if outCond c.stateB c.high then c.lower.length + 1 else bitlen c.high + S)
  intro c k hS hrun
  generalize hz : (none : Option Config) = z at hrun
  induction hrun with
  | one c' =>
    left
    by_cases hoc : outCond c'.stateB c'.high = true
    · simp only [hoc, ↓reduceIte]; omega
    · have hstep_in : step rule c' ≠ none := by
        rw [step_eq_if, hout_eq, if_neg hoc]; exact Option.some_ne_none _
      exact False.elim (hstep_in hz.symm)
  | more hs hr ih =>
    rename_i c' d' t' _
    by_cases h0 : c'.high = 0
    · right
      have hlen : c'.lower.length = S := by rw [h0] at hS; simp [bitlen] at hS; exact hS
      exact ⟨0, c'.stateB, c'.lower, t' + 1, by omega, hlen, by omega,
        by rw [← h0]; exact Runs.more hs (hz ▸ hr)⟩
    · have hpos : 0 < c'.high := by omega
      have hbl_pos : 1 ≤ bitlen c'.high := by
        cases hc : c'.high with | zero => omega | succ m => simp [bitlen]
      by_cases hd0 : d'.high = 0
      · -- Must have moved IN from c'.high = 1, so d'.lower.length = S!
        have hS' : d'.lower.length = S := by
          rw [step_eq_if, hout_eq] at hs
          cases hoc : outCond c'.stateB c'.high
          · simp only [hoc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
            subst hs; dsimp only at hd0 ⊢
            have hc1 : c'.high = 1 := by omega
            rw [hc1] at hS; simp [bitlen] at hS; omega
          · obtain ⟨hev, hw1, _⟩ := hout_props c'.stateB c'.high hoc
            simp only [hoc, ↓reduceIte, hev, hw1, Bool.toNat_true] at hs
            cases hL : c'.lower with
            | nil => rw [hL] at hs; simp [outward] at hs
            | cons b L' =>
              rw [hL] at hs; simp only [outward, Option.some.injEq] at hs
              subst hs; dsimp only at hd0; omega
        right
        refine ⟨1, d'.stateB, d'.lower, t', by omega, hS', ?_, by rw [← hd0]; exact hz ▸ hr⟩
        split_ifs <;> omega
      · -- 0 < d'.high: prove span conserved and Φ d' + 1 ≤ Φ c'
        have hd_pos : 0 < d'.high := by omega
        have hstep_ok : d'.lower.length + bitlen d'.high = S ∧ Φ d' + 1 ≤ Φ c' := by
          rw [step_eq_if, hout_eq] at hs
          cases hoc : outCond c'.stateB c'.high
          · -- Moving IN!
            simp only [hoc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
            subst hs; dsimp only at hd_pos ⊢
            have hge2 : 2 ≤ c'.high := by omega
            have hbl_div : bitlen (c'.high / 2) + 1 = bitlen c'.high := by
              have := bitlen_two_mul_add (h := c'.high / 2) (b := c'.high % 2) (Nat.mod_lt _ (by norm_num)) (by omega)
              rw [Nat.div_add_mod] at this; omega
            refine ⟨by simp; omega, ?_⟩
            simp only [Φ, hoc, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            by_cases hm : c'.high % 2 = 0
            · have hz_dec := hZStrict_div2_even hpos hm
              have hmul : (2 * S + 1) * hZStrict (c'.high / 2) + (2 * S + 1) = (2 * S + 1) * hZStrict c'.high := by rw [← hz_dec]; ring
              have hle1 : bitlen (c'.high / 2) + S ≤ 2 * S := by omega
              have hle2 : c'.lower.length + 1 + 1 ≤ 2 * S := by omega
              split_ifs <;> omega
            · have hodd : c'.high % 2 = 1 := by omega
              have hz_eq := hZStrict_div2_odd hodd
              rw [hz_eq]
              have hbl_dpos : 1 ≤ bitlen (c'.high / 2) := by
                cases hx : c'.high / 2 with | zero => omega | succ m => simp [bitlen]
              split_ifs <;> omega
          · -- Moving OUT!
            obtain ⟨hev, hw1, hnext_out⟩ := hout_props c'.stateB c'.high hoc
            simp only [hoc, ↓reduceIte, hev, hw1, Bool.toNat_true] at hs
            cases hL : c'.lower with
            | nil => rw [hL] at hs; simp [outward] at hs
            | cons b L' =>
              rw [hL] at hs; simp only [outward, Option.some.injEq] at hs
              subst hs; dsimp only
              have hbl_out : bitlen (2 * (2 * (c'.high / 2) + 1) + b.toNat) = bitlen c'.high + 1 := by
                have hb1 := bitlen_two_mul_add (h := c'.high / 2) (b := 1) (by norm_num) (by omega)
                have hb2 := bitlen_two_mul_add (h := 2 * (c'.high / 2) + 1) (b := b.toNat) (by cases b <;> decide) (by omega)
                have hbh := bitlen_two_mul_add (h := c'.high / 2) (b := 0) (by norm_num) (by omega)
                have h2 : 2 * (c'.high / 2) + 0 = c'.high := by omega
                rw [h2] at hbh; omega
              have hS_out : L'.length + bitlen (2 * (2 * (c'.high / 2) + 1) + b.toNat) = S := by
                rw [hL] at hS; simp at hS; omega
              refine ⟨hS_out, ?_⟩
              have hz_out := hZStrict_out_even_write1 hpos hev b
              simp only [Φ, hoc, ↓reduceIte]
              rw [hL]
              cases b with
              | false =>
                simp only [Bool.toNat_false, ↓reduceIte, Bool.false_eq_true] at hz_out ⊢
                have hz0 : hZStrict (2 * (2 * (c'.high / 2) + 1) + 0) = hZStrict c'.high := by omega
                rw [hz0, hnext_out]; simp only [↓reduceIte, List.length_cons]; omega
              | true =>
                simp only [Bool.toNat_true, ↓reduceIte] at hz_out hbl_out hS_out ⊢
                have hmul : (2 * S + 1) * hZStrict (2 * (2 * (c'.high / 2) + 1) + 1) + (2 * S + 1) = (2 * S + 1) * hZStrict c'.high := by rw [← hz_out]; ring
                have hle1 : bitlen (2 * (2 * (c'.high / 2) + 1) + 1) + S ≤ 2 * S := by omega
                have hle2 : L'.length + 1 ≤ 2 * S := by omega
                split_ifs <;> omega
        dsimp only [Φ] at hstep_ok
        rcases ih hstep_ok.1 hz with hle | ⟨t2, sb2, L2, k2, hk2, hL2, ht2, hr2⟩
        · left; omega
        · right; exact ⟨t2 + 1, sb2, L2, k2, by omega, hL2, by omega, hr2⟩

lemma mechB_quad_le_bound {n k : ℕ} (hn : 7 ≤ n) (hk : k ≤ 6 * n * n + 15 * n + 15) :
    k ≤ bound n := by
  have hge : 6 * n * n + 15 * n + 15 ≤ 2 ^ (n + 2) - 3 := by
    clear hk
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hlin : 12 * m + 21 ≤ 2 ^ (m + 2) := by
        clear ih
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ u hu ihu =>
          have h12 : 12 ≤ 2 ^ (u + 2) := by
            have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 4 ≤ u + 2 by omega); norm_num at this; omega
          calc 12 * (u + 1) + 21 = (12 * u + 21) + 12 := by ring
            _ ≤ 2 ^ (u + 2) + 2 ^ (u + 2) := Nat.add_le_add ihu h12
            _ = 2 ^ (u + 1 + 2) := by ring
      have h3 : 3 ≤ 2 ^ (m + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 2 ≤ m + 2 by omega); norm_num at this; omega
      have h1 : 6 * (m + 1) * (m + 1) + 15 * (m + 1) + 15 + 3 ≤ 2 ^ (m + 1 + 2) := by
        calc 6 * (m + 1) * (m + 1) + 15 * (m + 1) + 15 + 3
            = (6 * m * m + 15 * m + 15 + 3) + (12 * m + 21) := by ring
          _ ≤ 2 ^ (m + 2) + 2 ^ (m + 2) := Nat.add_le_add (by omega) hlin
          _ = 2 ^ (m + 1 + 2) := by ring
      omega
  unfold bound; split_ifs with h
  · omega
  · omega

lemma mechB_quad12_le_bound {n k : ℕ} (hn : 8 ≤ n) (hk : k ≤ 12 * n * n + 25 * n + 25) :
    k ≤ bound n := by
  have hge : 12 * n * n + 25 * n + 25 ≤ 2 ^ (n + 2) - 3 := by
    clear hk
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hlin : 24 * m + 37 ≤ 2 ^ (m + 2) := by
        clear ih
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ u hu ihu =>
          have h24 : 24 ≤ 2 ^ (u + 2) := by
            have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 5 ≤ u + 2 by omega); norm_num at this; omega
          calc 24 * (u + 1) + 37 = (24 * u + 37) + 24 := by ring
            _ ≤ 2 ^ (u + 2) + 2 ^ (u + 2) := Nat.add_le_add ihu h24
            _ = 2 ^ (u + 1 + 2) := by ring
      have h3 : 3 ≤ 2 ^ (m + 2) := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 2 ≤ m + 2 by omega); norm_num at this; omega
      have h1 : 12 * (m + 1) * (m + 1) + 25 * (m + 1) + 25 + 3 ≤ 2 ^ (m + 1 + 2) := by
        calc 12 * (m + 1) * (m + 1) + 25 * (m + 1) + 25 + 3
            = (12 * m * m + 25 * m + 25 + 3) + (24 * m + 37) := by ring
          _ ≤ 2 ^ (m + 2) + 2 ^ (m + 2) := Nat.add_le_add (by omega) hlin
          _ = 2 ^ (m + 1 + 2) := by ring
      omega
  unfold bound; split_ifs with h
  · omega
  · omega

lemma mechB_phase1_init {rule : ℕ} (outCond : Bool → ℕ → Bool)
    (hout_eq : ∀ sb h, trOut rule sb (h % 2) = outCond sb h)
    (hout_props : ∀ sb h, outCond sb h = true →
      h % 2 = 0 ∧ trWrite rule sb 0 = true ∧
      outCond (trStateB rule sb 0) (2 * (2 * (h / 2) + 1) + 0) = true)
    {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ 2 * n * n + n ∨
    ∃ t sb L k', k = t + k' ∧ L.length ≤ n ∧ t ≤ 2 * n * n + n ∧ Runs rule ⟨sb, L, 0⟩ k' none := by
  by_cases h0 : input = 0
  · subst h0; right; exact ⟨0, false, [], k, by omega, by simp, by omega, hrun⟩
  · set S := bitlen input
    have hSn : S ≤ n := bitlen_le_of_lt_pow hf.2
    have hSpos : 1 ≤ S := by cases input with | zero => omega | succ m => simp [S, bitlen]
    have hpop : 1 ≤ popc input := by
      clear hrun hSn hSpos S hf hn
      induction input using Nat.strong_induction_on with
      | h m ih =>
        match m with
        | 0 => omega
        | u + 1 =>
          rw [popc]
          by_cases hm : (u + 1) % 2 = 1
          · omega
          · have hdp : 0 < (u + 1) / 2 := by omega
            have := ih ((u + 1) / 2) (Nat.div_lt_self (by omega) (by norm_num)) (by omega)
            omega
    have hzle : hZStrict input ≤ S - 1 := by unfold hZStrict; omega
    have hPhi : (2 * S + 1) * hZStrict input +
        (if outCond false input then 0 + 1 else S + S) ≤ 2 * n * n + n := by
      have h1 : (2 * S + 1) * hZStrict input ≤ (2 * S + 1) * (S - 1) := Nat.mul_le_mul_left _ hzle
      have h2 : (2 * S + 1) * (S - 1) + 2 * S = 2 * S * S + S - 1 := by
        obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
        rw [Nat.succ_eq_add_one] at hu; rw [hu]
        have : (2 * (u + 1) + 1) * u + 2 * (u + 1) + 1 = 2 * (u + 1) * (u + 1) + (u + 1) := by ring
        simp only [Nat.add_sub_cancel]; omega
      have hS2 : 2 * S * S + S ≤ 2 * n * n + n := by nlinarith
      split_ifs <;> omega
    rcases mechB_phase1 outCond hout_eq hout_props S ⟨false, [], input⟩ k (by simp [S]) hrun with hle | ⟨t, sb, L, k', hk, hL, ht, hr⟩
    · left; simp only [List.length_nil] at hle; exact hle.trans hPhi
    · right; simp only [List.length_nil] at ht; exact ⟨t, sb, L, k', hk, by omega, ht.trans hPhi, hr⟩

/-! ### Phase 2 (H = 0) for Rules 1507 and 3555 -/

lemma alt_out_zeros {rule : ℕ}
    (hA0s : trStateB rule false 0 = true) (hA0w : trWrite rule false 0 = true) (hA0o : trOut rule false 0 = true)
    (hB0s : trStateB rule true 0 = false) (hB0w : trWrite rule true 0 = true) (hB0o : trOut rule true 0 = true) :
    ∀ (r : ℕ) (sb : Bool) (L : List Bool) (q : ℕ), 0 < r →
      Runs rule ⟨sb, List.replicate r false ++ L, 2 * q⟩ r
        (some ⟨xor sb (decide (r % 2 = 1)), L, 2 ^ r * (2 * q) + (2 ^ (r + 1) - 2)⟩) := by
  intro r
  induction r with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro sb L q _
    have hstep : step rule ⟨sb, false :: (List.replicate k false ++ L), 2 * q⟩ =
        some ⟨!sb, List.replicate k false ++ L, 2 * (2 * q + 1)⟩ := by
      rw [step_eq_if]
      have hm : (2 * q) % 2 = 0 := by omega
      have hd : (2 * q) / 2 = q := by omega
      cases sb <;> simp [hm, hd, hA0s, hA0w, hA0o, hB0s, hB0w, hB0o, outward]
    cases k with
    | zero =>
      simp only [List.replicate_zero, List.nil_append] at hstep ⊢
      have heq : 2 * (2 * q + 1) = 2 ^ 1 * (2 * q) + (2 ^ 2 - 2) := by omega
      have hsb : xor sb (decide (1 % 2 = 1)) = !sb := by cases sb <;> decide
      rw [heq, ← hsb] at hstep
      exact hstep ▸ Runs.one _
    | succ k' =>
      have hrem := ih (!sb) L (2 * q + 1) (by omega)
      have hpow : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow (k' + 1) 2 (by norm_num)
      have h1 : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
      have h2 : 2 ^ (k' + 2 + 1) = 4 * 2 ^ (k' + 1) := by ring
      have h3 : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by ring
      have heq : 2 ^ (k' + 1) * (2 * (2 * q + 1)) + (2 ^ (k' + 1 + 1) - 2) =
          2 ^ (k' + 2) * (2 * q) + (2 ^ (k' + 2 + 1) - 2) := by
        have hmul : 2 ^ (k' + 1) * (2 * (2 * q + 1)) = 2 ^ (k' + 2) * (2 * q) + 2 * 2 ^ (k' + 1) := by
          rw [h1]; ring
        omega
      have hsb : xor (!sb) (decide ((k' + 1) % 2 = 1)) = xor sb (decide ((k' + 2) % 2 = 1)) := by
        have hp : (k' + 1) % 2 = 0 ∨ (k' + 1) % 2 = 1 := by omega
        rcases hp with hp | hp
        · have hp2 : (k' + 2) % 2 = 1 := by omega
          cases sb <;> simp [hp, hp2]
        · have hp2 : (k' + 2) % 2 = 0 := by omega
          cases sb <;> simp [hp, hp2]
      rw [heq, hsb] at hrem
      have hrep : false :: (List.replicate (k' + 1) false ++ L) = List.replicate (k' + 2) false ++ L := rfl
      rw [hrep] at hstep
      exact Runs.more hstep hrem

def isTrap1507 : Config → Bool
  | ⟨false, true :: true :: _, 0⟩ => true
  | _ => false

lemma trap1507_step10 (rest : List Bool) :
    Runs 1507 ⟨false, true :: true :: rest, 0⟩ 10 (some ⟨false, true :: true :: true :: true :: rest, 0⟩) := by
  have s1 : step 1507 ⟨false, true :: true :: rest, 0⟩ = some ⟨true, true :: rest, 3⟩ := by
    exact step_out_cons_eq (rd := 0) (w := true) rfl rfl (by decide) (by decide) (by decide)
  have s2 : step 1507 ⟨true, true :: rest, 3⟩ = some ⟨true, false :: true :: rest, 1⟩ := by
    exact step_in_eq (rd := 1) rfl rfl (by decide) (by decide) (by decide)
  have s3 : step 1507 ⟨true, false :: true :: rest, 1⟩ = some ⟨true, false :: false :: true :: rest, 0⟩ := by
    exact step_in_eq (rd := 1) rfl rfl (by decide) (by decide) (by decide)
  have s4 : step 1507 ⟨true, false :: false :: true :: rest, 0⟩ = some ⟨false, false :: true :: rest, 2⟩ := by
    exact step_out_cons_eq (rd := 0) (w := true) rfl rfl (by decide) (by decide) (by decide)
  have s5 : step 1507 ⟨false, false :: true :: rest, 2⟩ = some ⟨true, true :: rest, 6⟩ := by
    exact step_out_cons_eq (rd := 0) (w := true) rfl rfl (by decide) (by decide) (by decide)
  have s6 : step 1507 ⟨true, true :: rest, 6⟩ = some ⟨false, rest, 15⟩ := by
    exact step_out_cons_eq (rd := 0) (w := true) rfl rfl (by decide) (by decide) (by decide)
  have s7 : step 1507 ⟨false, rest, 15⟩ = some ⟨false, true :: rest, 7⟩ := by
    exact step_in_eq (rd := 1) rfl rfl (by decide) (by decide) (by decide)
  have s8 : step 1507 ⟨false, true :: rest, 7⟩ = some ⟨false, true :: true :: rest, 3⟩ := by
    exact step_in_eq (rd := 1) rfl rfl (by decide) (by decide) (by decide)
  have s9 : step 1507 ⟨false, true :: true :: rest, 3⟩ = some ⟨false, true :: true :: true :: rest, 1⟩ := by
    exact step_in_eq (rd := 1) rfl rfl (by decide) (by decide) (by decide)
  have s10 : step 1507 ⟨false, true :: true :: true :: rest, 1⟩ = some ⟨false, true :: true :: true :: true :: rest, 0⟩ := by
    exact step_in_eq (rd := 1) rfl rfl (by decide) (by decide) (by decide)
  exact Runs.more s1 (Runs.more s2 (Runs.more s3 (Runs.more s4 (Runs.more s5
    (Runs.more s6 (Runs.more s7 (Runs.more s8 (Runs.more s9 (s10 ▸ Runs.one _)))))))))

lemma trap1507_never : ∀ (k : ℕ) (rest : List Bool), ¬ Runs 1507 ⟨false, true :: true :: rest, 0⟩ k none := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro rest hrun
    obtain ⟨k', hk', hr'⟩ := Runs.split (trap1507_step10 rest) hrun
    exact ih k' (by omega) (true :: true :: rest) hr'

lemma trap1507_sound : ∀ c, isTrap1507 c = true → ∀ k, ¬ Runs 1507 c k none := by
  intro c hc k hrun
  match c with
  | ⟨false, true :: true :: rest, 0⟩ => exact trap1507_never k rest hrun

lemma phase2_1507 : ∀ (c : ℕ) (sb : Bool) (L : List Bool) (k : ℕ), c1 L = c →
    Runs 1507 ⟨sb, L, 0⟩ k none →
    k ≤ 2 * (c + 1) * (L.length + 1) + 2 * c * c + 5 := by
  intro c
  induction c with
  | zero =>
    intro sb L k hc hrun
    rcases list_split_first_true L with ⟨hrep, _⟩ | ⟨_, _, _, hc1, _⟩
    · rw [hrep] at hrun
      cases hL : L.length with
      | zero =>
        rw [hL, List.replicate_zero] at hrun
        have hs : step 1507 ⟨sb, [], 0⟩ = none := by
          cases sb <;> exact step_concrete_out_nil rfl (by decide)
        have := Runs.det_halt hrun (hs ▸ Runs.one _)
        omega
      | succ r' =>
        rw [hL] at hrun
        have hout := alt_out_zeros (rule := 1507) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (r' + 1) sb [] 0 (by omega)
        simp only [List.append_nil, mul_zero, zero_add] at hout
        have hev : (2 ^ (r' + 2) - 2) % 2 = 0 := by
          have : 2 ^ (r' + 2) = 2 * 2 ^ (r' + 1) := by ring
          have : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by norm_num)
          omega
        have hlast : step 1507 ⟨xor sb (decide ((r' + 1) % 2 = 1)), [], 2 ^ (r' + 2) - 2⟩ = none := by
          cases xor sb (decide ((r' + 1) % 2 = 1)) <;> exact step_concrete_out_nil hev (by decide)
        have := Runs.det_halt hrun (Runs.trans' hout (hlast ▸ Runs.one _))
        omega
    · omega
  | succ c' ih =>
    intro sb L k hc hrun
    rcases list_split_first_true L with ⟨_, hc0⟩ | ⟨r, L', hrep, hc1, hlen⟩
    · omega
    · rw [hrep] at hrun
      let sb' := xor sb (decide ((r + 1) % 2 = 1))
      have hto : Runs 1507 ⟨sb, List.replicate r false ++ (true :: L'), 0⟩ (r + 1)
          (some ⟨sb', L', 2 ^ (r + 2) - 1⟩) := by
        cases r with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, zero_add, Nat.reducePow, Nat.reduceSub]
          have hsb : sb' = !sb := by simp only [sb']; cases sb <;> decide
          rw [hsb]
          cases sb with
          | false => exact (step_out_cons_eq (rule := 1507) (sb := false) (nsb := true) (rd := 0) (w := true) (b := true) (L := L') (h := 0) rfl rfl (by decide) (by decide) (by decide)) ▸ Runs.one _
          | true => exact (step_out_cons_eq (rule := 1507) (sb := true) (nsb := false) (rd := 0) (w := true) (b := true) (L := L') (h := 0) rfl rfl (by decide) (by decide) (by decide)) ▸ Runs.one _
        | succ r' =>
          have hout := alt_out_zeros (rule := 1507) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (r' + 1) sb (true :: L') 0 (by omega)
          simp only [mul_zero, zero_add] at hout
          have hpow : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by norm_num)
          have h2 : 2 ^ (r' + 2) = 2 * 2 ^ (r' + 1) := by ring
          have h4 : 2 ^ (r' + 3) = 4 * 2 ^ (r' + 1) := by ring
          have hev : (2 ^ (r' + 2) - 2) % 2 = 0 := by omega
          have hdiv : (2 ^ (r' + 2) - 2) / 2 = 2 ^ (r' + 1) - 1 := by omega
          have hval : 2 * (2 * (2 ^ (r' + 1) - 1) + 1) + 1 = 2 ^ (r' + 3) - 1 := by omega
          have hsb_flip : (!(xor sb (decide ((r' + 1) % 2 = 1)))) = sb' := by
            simp only [sb']
            have hp : (r' + 1) % 2 = 0 ∨ (r' + 1) % 2 = 1 := by omega
            rcases hp with hp | hp
            · have hp2 : (r' + 2) % 2 = 1 := by omega
              cases sb <;> simp [hp, hp2]
            · have hp2 : (r' + 2) % 2 = 0 := by omega
              cases sb <;> simp [hp, hp2]
          have hpop : step 1507 ⟨xor sb (decide ((r' + 1) % 2 = 1)), true :: L', 2 ^ (r' + 2) - 2⟩ =
              some ⟨sb', L', 2 ^ (r' + 3) - 1⟩ := by
            rw [← hsb_flip]
            cases xor sb (decide ((r' + 1) % 2 = 1)) <;>
              exact step_out_cons_eq (w := true) hev (by simp [hdiv, hval]) (by decide) (by decide) (by decide)
          exact Runs.trans' hout (hpop ▸ Runs.one _)
      obtain ⟨k1, hk1, hr1⟩ := Runs.split hto hrun
      cases hsb' : sb' with
      | false =>
        rw [hsb'] at hr1
        have hin := in_ones_run (rule := 1507) (st := false) (w := true)
          (by decide) (by decide) (by decide) (r + 2) L' 0 (by omega)
        simp only [mul_zero, zero_add] at hin
        obtain ⟨k2, _, hr2⟩ := Runs.split hin hr1
        have hrep2 : List.replicate (r + 2) true ++ L' = true :: true :: (List.replicate r true ++ L') := by
          rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
        rw [hrep2] at hr2
        exact False.elim (trap1507_never k2 (List.replicate r true ++ L') hr2)
      | true =>
        rw [hsb'] at hr1
        have hin := in_ones_run (rule := 1507) (st := true) (w := false)
          (by decide) (by decide) (by decide) (r + 2) L' 0 (by omega)
        simp only [mul_zero, zero_add] at hin
        obtain ⟨k2, hk2, hr2⟩ := Runs.split hin hr1
        have hc_new : c1 (List.replicate (r + 2) false ++ L') = c' := by
          have : c1 (List.replicate (r + 2) false ++ L') = c1 (List.replicate (r + 2) false) + c1 L' := by
            simp [c1, List.count_append]
          have hz : c1 (List.replicate (r + 2) false) = 0 := by simp [c1, List.count_replicate]
          omega
        have hih := ih true (List.replicate (r + 2) false ++ L') k2 hc_new hr2
        simp only [List.length_append, List.length_replicate] at hih
        nlinarith

lemma bound_1507 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 1507 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  by_cases hn6 : n ≤ 6
  · exact checkSmall6_sound trap1507_sound (by decide) hn hn6 hf hrun
  · rcases mechB_phase1_init (rule := 1507) (fun _ h => decide (h % 2 = 0))
      (fun sb h => by cases sb <;> ((have : h % 2 = 0 ∨ h % 2 = 1 := by omega); rcases this with hm | hm <;> simp [hm] <;> decide))
      (fun sb h hh => by
        simp only [decide_eq_true_eq] at hh
        refine ⟨hh, by cases sb <;> decide, by simp [Nat.mul_mod_right]⟩)
      hn hf hrun with hle | ⟨t, sb, L, k', hk, hL, ht, hr⟩
    · exact mechB_quad_le_bound (by omega) (by nlinarith)
    · have hc : c1 L ≤ L.length := by have := c0_add_c1 L; omega
      have hp2 := phase2_1507 (c1 L) sb L k' rfl hr
      exact mechB_quad_le_bound (by omega) (by nlinarith)

/-! ### Phase 2 (H = 0) for Rule 3555: A0=(B,1,O) A1=(B,1,I) B0=(A,1,O) B1=(B,0,I) -/

lemma bounce_3555 (sb0 : Bool) (r0 : ℕ) (L' : List Bool) :
    Runs 3555 ⟨sb0, List.replicate r0 false ++ (true :: L'), 0⟩ (r0 + 1)
      (some ⟨xor sb0 (decide ((r0 + 1) % 2 = 1)), L', 2 ^ (r0 + 2) - 1⟩) := by
  cases r0 with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, zero_add, Nat.reducePow, Nat.reduceSub]
    have hsb : xor sb0 (decide True) = !sb0 := by cases sb0 <;> decide
    rw [hsb]
    cases sb0 with
    | false => exact (step_out_cons_eq (rule := 3555) (sb := false) (nsb := true) (rd := 0) (w := true) (b := true) (L := L') (h := 0) rfl rfl (by decide) (by decide) (by decide)) ▸ Runs.one _
    | true => exact (step_out_cons_eq (rule := 3555) (sb := true) (nsb := false) (rd := 0) (w := true) (b := true) (L := L') (h := 0) rfl rfl (by decide) (by decide) (by decide)) ▸ Runs.one _
  | succ r' =>
    have hout := alt_out_zeros (rule := 3555) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (r' + 1) sb0 (true :: L') 0 (by omega)
    simp only [mul_zero, zero_add] at hout
    have hpow : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by norm_num)
    have h2 : 2 ^ (r' + 2) = 2 * 2 ^ (r' + 1) := by ring
    have h4 : 2 ^ (r' + 3) = 4 * 2 ^ (r' + 1) := by ring
    have hev : (2 ^ (r' + 2) - 2) % 2 = 0 := by omega
    have hdiv : (2 ^ (r' + 2) - 2) / 2 = 2 ^ (r' + 1) - 1 := by omega
    have hval : 2 * (2 * ((2 ^ (r' + 2) - 2) / 2) + 1) + 1 = 2 ^ (r' + 3) - 1 := by omega
    have hsb_flip : (!(xor sb0 (decide ((r' + 1) % 2 = 1)))) = xor sb0 (decide ((r' + 2) % 2 = 1)) := by
      have hp : (r' + 1) % 2 = 0 ∨ (r' + 1) % 2 = 1 := by omega
      rcases hp with hp | hp
      · have hp2 : (r' + 2) % 2 = 1 := by omega
        cases sb0 <;> simp [hp, hp2]
      · have hp2 : (r' + 2) % 2 = 0 := by omega
        cases sb0 <;> simp [hp, hp2]
    have hpop : step 3555 ⟨xor sb0 (decide ((r' + 1) % 2 = 1)), true :: L', 2 ^ (r' + 2) - 2⟩ =
        some ⟨xor sb0 (decide ((r' + 2) % 2 = 1)), L', 2 ^ (r' + 3) - 1⟩ := by
      rw [← hsb_flip]
      cases xor sb0 (decide ((r' + 1) % 2 = 1)) <;>
        exact step_out_cons_eq (w := true) hev (by simp [hval]) (by decide) (by decide) (by decide)
    exact Runs.trans' hout (hpop ▸ Runs.one _)

lemma phase2_3555_B : ∀ (c : ℕ) (L : List Bool) (k : ℕ), c1 L = c →
    Runs 3555 ⟨true, L, 0⟩ k none →
    k ≤ 4 * (c + 1) * (L.length + 2) + 4 * c * c + 1 := by
  intro c
  induction c with
  | zero =>
    intro L k hc hrun
    rcases list_split_first_true L with ⟨hrep, _⟩ | ⟨_, _, _, hc1, _⟩
    · rw [hrep] at hrun
      cases hL : L.length with
      | zero =>
        rw [hL, List.replicate_zero] at hrun
        have := Runs.det_halt hrun ((step_concrete_out_nil (rule := 3555) (sb := true) (h := 0) rfl (by decide)) ▸ Runs.one _)
        omega
      | succ r' =>
        rw [hL] at hrun
        have hout := alt_out_zeros (rule := 3555) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (r' + 1) true [] 0 (by omega)
        simp only [List.append_nil, mul_zero, zero_add] at hout
        have hev : (2 ^ (r' + 2) - 2) % 2 = 0 := by
          have : 2 ^ (r' + 2) = 2 * 2 ^ (r' + 1) := by ring
          have : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by norm_num)
          omega
        have hlast : step 3555 ⟨xor true (decide ((r' + 1) % 2 = 1)), [], 2 ^ (r' + 2) - 2⟩ = none := by
          cases xor true (decide ((r' + 1) % 2 = 1)) <;> exact step_concrete_out_nil hev (by decide)
        have := Runs.det_halt hrun (Runs.trans' hout (hlast ▸ Runs.one _))
        omega
    · omega
  | succ c' ih =>
    intro L k hc hrun
    rcases list_split_first_true L with ⟨_, hc0⟩ | ⟨r, L', hrep, hc1, hlen⟩
    · omega
    · rw [hrep] at hrun
      obtain ⟨k1, hk1, hr1⟩ := Runs.split (bounce_3555 true r L') hrun
      cases hsb : xor true (decide ((r + 1) % 2 = 1)) with
      | true =>
        rw [hsb] at hr1
        have hin := in_ones_run (rule := 3555) (st := true) (w := false)
          (by decide) (by decide) (by decide) (r + 2) L' 0 (by omega)
        simp only [mul_zero, zero_add] at hin
        obtain ⟨k2, hk2, hr2⟩ := Runs.split hin hr1
        have hc_new : c1 (List.replicate (r + 2) false ++ L') = c' := by
          have : c1 (List.replicate (r + 2) false ++ L') = c1 (List.replicate (r + 2) false) + c1 L' := by
            simp [c1, List.count_append]
          have hz : c1 (List.replicate (r + 2) false) = 0 := by simp [c1, List.count_replicate]
          omega
        have hih := ih (List.replicate (r + 2) false ++ L') k2 hc_new hr2
        simp only [List.length_append, List.length_replicate] at hih
        nlinarith
      | false =>
        rw [hsb] at hr1
        have hpow : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ 2 (by norm_num)
        have h2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
        have sA1 : step 3555 ⟨false, L', 2 ^ (r + 2) - 1⟩ = some ⟨true, true :: L', 2 ^ (r + 1) - 1⟩ :=
          step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
        have hin1 := in_ones_run (rule := 3555) (st := true) (w := false)
          (by decide) (by decide) (by decide) (r + 1) (true :: L') 0 (by omega)
        simp only [mul_zero, zero_add] at hin1
        have hpar2 : xor true (decide ((r + 1 + 1) % 2 = 1)) = true := by
          have hr1odd : (r + 1) % 2 = 1 := by
            by_contra hne; have : (r + 1) % 2 = 0 := by omega
            simp [this] at hsb
          have : (r + 1 + 1) % 2 = 0 := by omega
          simp [this]
        have hb2 := bounce_3555 true (r + 1) L'
        rw [hpar2] at hb2
        have hin2 := in_ones_run (rule := 3555) (st := true) (w := false)
          (by decide) (by decide) (by decide) (r + 3) L' 0 (by omega)
        simp only [mul_zero, zero_add] at hin2
        obtain ⟨k2, hk2, hr2⟩ := Runs.split (Runs.trans' (Runs.more sA1 hin1) (Runs.trans' hb2 hin2)) hr1
        have hc_new : c1 (List.replicate (r + 3) false ++ L') = c' := by
          have : c1 (List.replicate (r + 3) false ++ L') = c1 (List.replicate (r + 3) false) + c1 L' := by
            simp [c1, List.count_append]
          have hz : c1 (List.replicate (r + 3) false) = 0 := by simp [c1, List.count_replicate]
          omega
        have hih := ih (List.replicate (r + 3) false ++ L') k2 hc_new hr2
        simp only [List.length_append, List.length_replicate] at hih
        nlinarith

lemma phase2_3555 (sb : Bool) (L : List Bool) (k : ℕ) (hrun : Runs 3555 ⟨sb, L, 0⟩ k none) :
    k ≤ 4 * (c1 L + 1) * (L.length + 3) + 4 * (c1 L) * (c1 L) + 2 * L.length + 6 := by
  cases sb with
  | true =>
    have := phase2_3555_B (c1 L) L k rfl hrun
    nlinarith
  | false =>
    rcases list_split_first_true L with ⟨hrep, _⟩ | ⟨r, L', hrep, hc1, hlen⟩
    · rw [hrep] at hrun
      cases hL : L.length with
      | zero =>
        rw [hL, List.replicate_zero] at hrun
        have := Runs.det_halt hrun ((step_concrete_out_nil (rule := 3555) (sb := false) (h := 0) rfl (by decide)) ▸ Runs.one _)
        omega
      | succ r' =>
        rw [hL] at hrun
        have hout := alt_out_zeros (rule := 3555) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (r' + 1) false [] 0 (by omega)
        simp only [List.append_nil, mul_zero, zero_add] at hout
        have hev : (2 ^ (r' + 2) - 2) % 2 = 0 := by
          have : 2 ^ (r' + 2) = 2 * 2 ^ (r' + 1) := by ring
          have : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by norm_num)
          omega
        have hlast : step 3555 ⟨xor false (decide ((r' + 1) % 2 = 1)), [], 2 ^ (r' + 2) - 2⟩ = none := by
          cases xor false (decide ((r' + 1) % 2 = 1)) <;> exact step_concrete_out_nil hev (by decide)
        have := Runs.det_halt hrun (Runs.trans' hout (hlast ▸ Runs.one _))
        omega
    · rw [hrep] at hrun
      obtain ⟨k1, hk1, hr1⟩ := Runs.split (bounce_3555 false r L') hrun
      cases hsb : xor false (decide ((r + 1) % 2 = 1)) with
      | true =>
        rw [hsb] at hr1
        have hin := in_ones_run (rule := 3555) (st := true) (w := false)
          (by decide) (by decide) (by decide) (r + 2) L' 0 (by omega)
        simp only [mul_zero, zero_add] at hin
        obtain ⟨k2, hk2, hr2⟩ := Runs.split hin hr1
        have hc_new : c1 (List.replicate (r + 2) false ++ L') = c1 L' := by
          simp [c1, List.count_append, List.count_replicate]
        have hB := phase2_3555_B (c1 L') (List.replicate (r + 2) false ++ L') k2 hc_new hr2
        simp only [List.length_append, List.length_replicate] at hB
        nlinarith
      | false =>
        rw [hsb] at hr1
        have hpow : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ 2 (by norm_num)
        have h2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
        have sA1 : step 3555 ⟨false, L', 2 ^ (r + 2) - 1⟩ = some ⟨true, true :: L', 2 ^ (r + 1) - 1⟩ :=
          step_in_eq (rd := 1) (by omega) (by omega) (by decide) (by decide) (by decide)
        have hin1 := in_ones_run (rule := 3555) (st := true) (w := false)
          (by decide) (by decide) (by decide) (r + 1) (true :: L') 0 (by omega)
        simp only [mul_zero, zero_add] at hin1
        obtain ⟨k2, hk2, hr2⟩ := Runs.split (Runs.more sA1 hin1) hr1
        have hc_new : c1 (List.replicate (r + 1) false ++ (true :: L')) = c1 L := by
          have : c1 (List.replicate (r + 1) false ++ (true :: L')) = c1 L' + 1 := by
            simp [c1, List.count_append, List.count_replicate, List.count_cons_self]
          omega
        have hB := phase2_3555_B (c1 L) (List.replicate (r + 1) false ++ (true :: L')) k2 hc_new hr2
        simp only [List.length_append, List.length_replicate, List.length_cons] at hB
        nlinarith

lemma bound_3555 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 3555 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  by_cases hn7 : n ≤ 7
  · exact checkSmall7_sound (isTrap := fun _ => false) (fun _ h => by cases h) (by decide) hn hn7 hf hrun
  · rcases mechB_phase1_init (rule := 3555) (fun _ h => decide (h % 2 = 0))
      (fun sb h => by cases sb <;> ((have : h % 2 = 0 ∨ h % 2 = 1 := by omega); rcases this with hm | hm <;> simp [hm] <;> decide))
      (fun sb h hh => by
        simp only [decide_eq_true_eq] at hh
        refine ⟨hh, by cases sb <;> decide, by simp [Nat.mul_mod_right]⟩)
      hn hf hrun with hle | ⟨t, sb, L, k', hk, hL, ht, hr⟩
    · exact mechB_quad12_le_bound (by omega) (by nlinarith)
    · have hc : c1 L ≤ L.length := by have := c0_add_c1 L; omega
      have hp2 := phase2_3555 sb L k' hr
      exact mechB_quad12_le_bound (by omega) (by nlinarith)

/-! ### Phase 2 (H = 0) for Rules 2183, 2246, 2439, 2242 -/

lemma runs_swap_state {r1 r2 : ℕ}
    (hswap : ∀ sb rd, rd < 2 →
                      trStateB r2 (!sb) rd = !(trStateB r1 sb rd) ∧
                      trWrite r2 (!sb) rd = trWrite r1 sb rd ∧
                      trOut r2 (!sb) rd = trOut r1 sb rd) :
    ∀ {c : Config} {k : ℕ},
      Runs r2 ⟨!c.stateB, c.lower, c.high⟩ k none → Runs r1 c k none := by
  intro c k hrun
  generalize hc : (⟨!c.stateB, c.lower, c.high⟩ : Config) = c2 at hrun
  generalize hz : (none : Option Config) = z at hrun
  induction hrun generalizing c with
  | one c' =>
    subst hc
    have hstep1 : step r1 c = none := by
      rw [step_eq_if] at hz ⊢
      obtain ⟨_, _, ho⟩ := hswap c.stateB (c.high % 2) (Nat.mod_lt _ (by norm_num))
      simp only [ho] at hz
      cases hoo : trOut r1 c.stateB (c.high % 2)
      · rw [hoo] at hz; simp at hz
      · rw [hoo] at hz; simp only [↓reduceIte] at hz ⊢
        cases hL : c.lower with
        | nil => rfl
        | cons b L' => rw [hL] at hz; simp [outward] at hz
    rw [← hz, ← hstep1]; exact Runs.one c
  | more hs hr ih =>
    rename_i c' d' t' _
    subst hc
    obtain ⟨hsb, hw, ho⟩ := hswap c.stateB (c.high % 2) (Nat.mod_lt _ (by norm_num))
    have hstep1 : step r1 c = some ⟨!d'.stateB, d'.lower, d'.high⟩ := by
      rw [step_eq_if] at hs ⊢
      simp only [hsb, hw, ho] at hs
      cases hoo : trOut r1 c.stateB (c.high % 2)
      · rw [hoo] at hs; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs ⊢
        rw [← hs]; simp
      · rw [hoo] at hs; simp only [↓reduceIte] at hs ⊢
        cases hL : c.lower with
        | nil => rw [hL] at hs; simp [outward] at hs
        | cons b L' =>
          rw [hL] at hs; simp only [outward, Option.some.injEq] at hs ⊢
          rw [← hs]; simp
    exact Runs.more hstep1 (ih (c := ⟨!d'.stateB, d'.lower, d'.high⟩) (by simp) hz)

lemma alt_in_ones {rule : ℕ}
    (hA1s : trStateB rule false 1 = true) (hA1w : trWrite rule false 1 = false) (hA1o : trOut rule false 1 = false)
    (hB1s : trStateB rule true 1 = false) (hB1w : trWrite rule true 1 = false) (hB1o : trOut rule true 1 = false) :
    ∀ (m : ℕ) (sb : Bool) (L : List Bool), 0 < m →
      Runs rule ⟨sb, L, 2 ^ m - 1⟩ m
        (some ⟨xor sb (decide (m % 2 = 1)), List.replicate m false ++ L, 0⟩) := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro sb L _
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by omega
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by omega
    have hstep : step rule ⟨sb, L, 2 ^ (k + 1) - 1⟩ = some ⟨!sb, false :: L, 2 ^ k - 1⟩ := by
      rw [step_eq_if]
      cases sb <;> simp [hodd, hdiv, hA1s, hA1w, hA1o, hB1s, hB1w, hB1o]
    cases k with
    | zero =>
      simp only [pow_zero, Nat.sub_self] at hstep ⊢
      have hsb : xor sb (decide True) = !sb := by cases sb <;> decide
      rw [hsb]; exact hstep ▸ Runs.one _
    | succ k' =>
      have hrem := ih (!sb) (false :: L) (by omega)
      have hsb : xor (!sb) (decide ((k' + 1) % 2 = 1)) = xor sb (decide ((k' + 2) % 2 = 1)) := by
        have hp : (k' + 1) % 2 = 0 ∨ (k' + 1) % 2 = 1 := by omega
        rcases hp with hp | hp
        · have hp2 : (k' + 2) % 2 = 1 := by omega
          cases sb <;> simp [hp, hp2]
        · have hp2 : (k' + 2) % 2 = 0 := by omega
          cases sb <;> simp [hp, hp2]
      rw [hsb, replicate_append_cons] at hrem
      exact Runs.more hstep hrem

def isTrap2183 : Config → Bool
  | ⟨false, _, 0⟩ => true
  | _ => false

lemma trap2183_sound : ∀ c, isTrap2183 c = true → ∀ k, ¬ Runs 2183 c k none := by
  intro c hc k hrun
  match c with
  | ⟨false, L, 0⟩ =>
    exact Runs.never_halts (fun x => x.stateB = false ∧ x.high = 0)
      (fun c ⟨hs, hz⟩ => by
      have hst : step 2183 c = some ⟨false, true :: c.lower, 0⟩ := by
        rw [step_eq_if, hs, hz]
        have h1 : trOut 2183 false 0 = false := by decide
        have h2 : trStateB 2183 false 0 = false := by decide
        have h3 : trWrite 2183 false 0 = true := by decide
        simp [h1, h2, h3]
      exact ⟨_, hst, rfl, rfl⟩) ⟨rfl, rfl⟩ hrun

lemma phase2_2183 : ∀ (c : ℕ) (sb : Bool) (L : List Bool) (k : ℕ), c1 L = c →
    Runs 2183 ⟨sb, L, 0⟩ k none →
    k ≤ 2 * (c + 1) * (L.length + 1) + 2 * c * c + 1 := by
  intro c
  induction c with
  | zero =>
    intro sb L k hc hrun
    cases sb with
    | false => exact False.elim (trap2183_sound ⟨false, L, 0⟩ rfl k hrun)
    | true =>
      rcases list_split_first_true L with ⟨hrep, _⟩ | ⟨_, _, _, hc1, _⟩
      · rw [hrep] at hrun
        cases hL : L.length with
        | zero =>
          rw [hL, List.replicate_zero] at hrun
          have := Runs.det_halt hrun ((step_concrete_out_nil (rule := 2183) (sb := true) (h := 0) rfl (by decide)) ▸ Runs.one _)
          omega
        | succ r' =>
          rw [hL] at hrun
          have hout := b39_out_zeros (rule := 2183) (st := true) (by decide) (by decide) (by decide) (r' + 1) [] 0 (by omega)
          simp only [List.append_nil, mul_zero, zero_add] at hout
          have hev : (2 ^ (r' + 2) - 2) % 2 = 0 := by
            have : 2 ^ (r' + 2) = 2 * 2 ^ (r' + 1) := by ring
            have : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by norm_num)
            omega
          have hlast : step 2183 ⟨true, [], 2 ^ (r' + 2) - 2⟩ = none := step_concrete_out_nil hev (by decide)
          have := Runs.det_halt hrun (Runs.trans' hout (hlast ▸ Runs.one _))
          omega
      · omega
  | succ c' ih =>
    intro sb L k hc hrun
    cases sb with
    | false => exact False.elim (trap2183_sound ⟨false, L, 0⟩ rfl k hrun)
    | true =>
      rcases list_split_first_true L with ⟨_, hc0⟩ | ⟨r, L', hrep, hc1, hlen⟩
      · omega
      · rw [hrep] at hrun
        have hto : Runs 2183 ⟨true, List.replicate r false ++ (true :: L'), 0⟩ (r + 1)
            (some ⟨true, L', 2 ^ (r + 2) - 1⟩) := by
          cases r with
          | zero =>
            simp only [List.replicate_zero, List.nil_append, zero_add, Nat.reducePow, Nat.reduceSub]
            have hstep_tmp : step 2183 ⟨true, true :: L', 0⟩ = some ⟨true, L', 3⟩ := step_out_cons_eq (rd := 0) (w := true) rfl rfl (by decide) (by decide) (by decide)
            exact hstep_tmp ▸ Runs.one _
          | succ r' =>
            have hout := b39_out_zeros (rule := 2183) (st := true) (by decide) (by decide) (by decide) (r' + 1) (true :: L') 0 (by omega)
            simp only [mul_zero, zero_add] at hout
            have hpow : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by norm_num)
            have h2 : 2 ^ (r' + 2) = 2 * 2 ^ (r' + 1) := by ring
            have h4 : 2 ^ (r' + 3) = 4 * 2 ^ (r' + 1) := by ring
            have hev : (2 ^ (r' + 2) - 2) % 2 = 0 := by omega
            have hdiv : (2 ^ (r' + 2) - 2) / 2 = 2 ^ (r' + 1) - 1 := by omega
            have hval : 2 * (2 * (2 ^ (r' + 1) - 1) + 1) + 1 = 2 ^ (r' + 3) - 1 := by omega
            have hpop : step 2183 ⟨true, true :: L', 2 ^ (r' + 2) - 2⟩ = some ⟨true, L', 2 ^ (r' + 3) - 1⟩ := by
              exact step_out_cons_eq (w := true) hev (by simp [hdiv, hval]) (by decide) (by decide) (by decide)
            exact Runs.trans' hout (hpop ▸ Runs.one _)
        have hin := alt_in_ones (rule := 2183) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (r + 2) true L' (by omega)
        obtain ⟨k2, hk2, hr2⟩ := Runs.split (Runs.trans' hto hin) hrun
        have hc_new : c1 (List.replicate (r + 2) false ++ L') = c' := by
          have : c1 (List.replicate (r + 2) false ++ L') = c1 (List.replicate (r + 2) false) + c1 L' := by
            simp [c1, List.count_append]
          have hz : c1 (List.replicate (r + 2) false) = 0 := by simp [c1, List.count_replicate]
          omega
        have hih := ih _ (List.replicate (r + 2) false ++ L') k2 hc_new hr2
        simp only [List.length_append, List.length_replicate] at hih
        nlinarith

lemma bound_2183 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 2183 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  by_cases hn6 : n ≤ 6
  · exact checkSmall6_sound trap2183_sound (by decide) hn hn6 hf hrun
  · rcases mechB_phase1_init (rule := 2183) (fun sb h => sb && decide (h % 2 = 0))
      (fun sb h => by cases sb <;> ((have : h % 2 = 0 ∨ h % 2 = 1 := by omega); rcases this with hm | hm <;> simp [hm] <;> decide))
      (fun sb h hh => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        obtain ⟨rfl, hm⟩ := hh
        refine ⟨hm, by decide, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by decide, by omega⟩⟩)
      hn hf hrun with hle | ⟨t, sb, L, k', hk, hL, ht, hr⟩
    · exact mechB_quad_le_bound (by omega) (by nlinarith)
    · have hc : c1 L ≤ L.length := by have := c0_add_c1 L; omega
      have hp2 := phase2_2183 (c1 L) sb L k' rfl hr
      exact mechB_quad_le_bound (by omega) (by nlinarith)

def isTrap2246 : Config → Bool
  | ⟨true, _, 0⟩ => true
  | _ => false

lemma trap2246_sound : ∀ c, isTrap2246 c = true → ∀ k, ¬ Runs 2246 c k none := by
  intro c hc k hrun
  match c with
  | ⟨true, L, 0⟩ =>
    exact Runs.never_halts (fun x => x.stateB = true ∧ x.high = 0)
      (fun c ⟨hs, hz⟩ => by
      have hst : step 2246 c = some ⟨true, true :: c.lower, 0⟩ := by
        rw [step_eq_if, hs, hz]
        have h1 : trOut 2246 true 0 = false := by decide
        have h2 : trStateB 2246 true 0 = true := by decide
        have h3 : trWrite 2246 true 0 = true := by decide
        simp [h1, h2, h3]
      exact ⟨_, hst, rfl, rfl⟩) ⟨rfl, rfl⟩ hrun

lemma swap_2183_2246 : ∀ sb rd, rd < 2 →
    trStateB 2246 (!sb) rd = !(trStateB 2183 sb rd) ∧
    trWrite 2246 (!sb) rd = trWrite 2183 sb rd ∧
    trOut 2246 (!sb) rd = trOut 2183 sb rd := by
  intro sb rd hrd
  have hmod : rd = 0 ∨ rd = 1 := by omega
  rcases hmod with rfl | rfl <;> cases sb <;> decide

lemma bound_2246 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 2246 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  by_cases hn6 : n ≤ 6
  · exact checkSmall6_sound trap2246_sound (by decide) hn hn6 hf hrun
  · rcases mechB_phase1_init (rule := 2246) (fun sb h => !sb && decide (h % 2 = 0))
      (fun sb h => by cases sb <;> ((have : h % 2 = 0 ∨ h % 2 = 1 := by omega); rcases this with hm | hm <;> simp [hm] <;> decide))
      (fun sb h hh => by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hh
        obtain ⟨rfl, hm⟩ := hh
        refine ⟨hm, by decide, by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]; exact ⟨by decide, by omega⟩⟩)
      hn hf hrun with hle | ⟨t, sb, L, k', hk, hL, ht, hr⟩
    · exact mechB_quad_le_bound (by omega) (by nlinarith)
    · have hr2183 : Runs 2183 ⟨!sb, L, 0⟩ k' none := by
        have h1 : Runs 2246 ⟨!(!sb), L, 0⟩ k' none := by simpa using hr
        exact runs_swap_state swap_2183_2246 h1
      have hc : c1 L ≤ L.length := by have := c0_add_c1 L; omega
      have hp2 := phase2_2183 (c1 L) (!sb) L k' rfl hr2183
      exact mechB_quad_le_bound (by omega) (by nlinarith)

lemma step4_2439_A0 (L : List Bool) :
    Runs 2439 ⟨false, L, 0⟩ 4 (some ⟨true, false :: false :: L, 0⟩) := by
  have s1 : step 2439 ⟨false, L, 0⟩ = some ⟨true, true :: L, 0⟩ :=
    step_concrete_in (rd := 0) rfl (by decide) (by decide) (by decide)
  have s2 : step 2439 ⟨true, true :: L, 0⟩ = some ⟨true, L, 3⟩ := by
    exact step_out_cons_eq (rd := 0) (w := true) rfl rfl (by decide) (by decide) (by decide)
  have s3 : step 2439 ⟨true, L, 3⟩ = some ⟨false, false :: L, 1⟩ :=
    step_concrete_in (rd := 1) rfl (by decide) (by decide) (by decide)
  have s4 : step 2439 ⟨false, false :: L, 1⟩ = some ⟨true, false :: false :: L, 0⟩ :=
    step_concrete_in (rd := 1) rfl (by decide) (by decide) (by decide)
  exact Runs.more s1 (Runs.more s2 (Runs.more s3 (s4 ▸ Runs.one _)))

lemma phase2_2439_B : ∀ (c : ℕ) (L : List Bool) (k : ℕ), c1 L = c →
    Runs 2439 ⟨true, L, 0⟩ k none →
    k ≤ 4 * (c + 1) * (L.length + 3) + 6 * c * c + 1 := by
  intro c
  induction c with
  | zero =>
    intro L k hc hrun
    rcases list_split_first_true L with ⟨hrep, _⟩ | ⟨_, _, _, hc1, _⟩
    · rw [hrep] at hrun
      cases hL : L.length with
      | zero =>
        rw [hL, List.replicate_zero] at hrun
        have := Runs.det_halt hrun ((step_concrete_out_nil (rule := 2439) (sb := true) (h := 0) rfl (by decide)) ▸ Runs.one _)
        omega
      | succ r' =>
        rw [hL] at hrun
        have hout := b39_out_zeros (rule := 2439) (st := true) (by decide) (by decide) (by decide) (r' + 1) [] 0 (by omega)
        simp only [List.append_nil, mul_zero, zero_add] at hout
        have hev : (2 ^ (r' + 2) - 2) % 2 = 0 := by
          have : 2 ^ (r' + 2) = 2 * 2 ^ (r' + 1) := by ring
          have : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by norm_num)
          omega
        have hlast : step 2439 ⟨true, [], 2 ^ (r' + 2) - 2⟩ = none := step_concrete_out_nil hev (by decide)
        have := Runs.det_halt hrun (Runs.trans' hout (hlast ▸ Runs.one _))
        omega
    · omega
  | succ c' ih =>
    intro L k hc hrun
    rcases list_split_first_true L with ⟨_, hc0⟩ | ⟨r, L', hrep, hc1, hlen⟩
    · omega
    · rw [hrep] at hrun
      have hto : Runs 2439 ⟨true, List.replicate r false ++ (true :: L'), 0⟩ (r + 1)
          (some ⟨true, L', 2 ^ (r + 2) - 1⟩) := by
        cases r with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, zero_add, Nat.reducePow, Nat.reduceSub]
          have hstep_tmp : step 2439 ⟨true, true :: L', 0⟩ = some ⟨true, L', 3⟩ := step_out_cons_eq (rd := 0) (w := true) rfl rfl (by decide) (by decide) (by decide)
          exact hstep_tmp ▸ Runs.one _
        | succ r' =>
          have hout := b39_out_zeros (rule := 2439) (st := true) (by decide) (by decide) (by decide) (r' + 1) (true :: L') 0 (by omega)
          simp only [mul_zero, zero_add] at hout
          have hpow : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by norm_num)
          have h2 : 2 ^ (r' + 2) = 2 * 2 ^ (r' + 1) := by ring
          have h4 : 2 ^ (r' + 3) = 4 * 2 ^ (r' + 1) := by ring
          have hev : (2 ^ (r' + 2) - 2) % 2 = 0 := by omega
          have hdiv : (2 ^ (r' + 2) - 2) / 2 = 2 ^ (r' + 1) - 1 := by omega
          have hval : 2 * (2 * (2 ^ (r' + 1) - 1) + 1) + 1 = 2 ^ (r' + 3) - 1 := by omega
          have hpop : step 2439 ⟨true, true :: L', 2 ^ (r' + 2) - 2⟩ = some ⟨true, L', 2 ^ (r' + 3) - 1⟩ := by
            exact step_out_cons_eq (w := true) hev (by simp [hdiv, hval]) (by decide) (by decide) (by decide)
          exact Runs.trans' hout (hpop ▸ Runs.one _)
      have hin := alt_in_ones (rule := 2439) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (r + 2) true L' (by omega)
      obtain ⟨k2, hk2, hr2⟩ := Runs.split (Runs.trans' hto hin) hrun
      cases hsb : xor true (decide ((r + 2) % 2 = 1)) with
      | true =>
        rw [hsb] at hr2
        have hc_new : c1 (List.replicate (r + 2) false ++ L') = c' := by
          have : c1 (List.replicate (r + 2) false ++ L') = c1 (List.replicate (r + 2) false) + c1 L' := by
            simp [c1, List.count_append]
          have hz : c1 (List.replicate (r + 2) false) = 0 := by simp [c1, List.count_replicate]
          omega
        have hih := ih (List.replicate (r + 2) false ++ L') k2 hc_new hr2
        simp only [List.length_append, List.length_replicate] at hih
        nlinarith
      | false =>
        rw [hsb] at hr2
        obtain ⟨k3, hk3, hr3⟩ := Runs.split (step4_2439_A0 (List.replicate (r + 2) false ++ L')) hr2
        have hc_new : c1 (false :: false :: (List.replicate (r + 2) false ++ L')) = c' := by
          have : c1 (false :: false :: (List.replicate (r + 2) false ++ L')) = c1 (List.replicate (r + 2) false) + c1 L' := by
            simp [c1, List.count_append, List.count_cons_of_ne (by decide : false ≠ true)]
          have hz : c1 (List.replicate (r + 2) false) = 0 := by simp [c1, List.count_replicate]
          omega
        have hih := ih (false :: false :: (List.replicate (r + 2) false ++ L')) k3 hc_new hr3
        simp only [List.length_cons, List.length_append, List.length_replicate] at hih
        nlinarith

lemma phase2_2439 (sb : Bool) (L : List Bool) (k : ℕ) (hrun : Runs 2439 ⟨sb, L, 0⟩ k none) :
    k ≤ 4 * (c1 L + 1) * (L.length + 5) + 6 * (c1 L) * (c1 L) + 5 := by
  cases sb with
  | true =>
    have := phase2_2439_B (c1 L) L k rfl hrun
    nlinarith
  | false =>
    obtain ⟨k1, hk1, hr1⟩ := Runs.split (step4_2439_A0 L) hrun
    have hc : c1 (false :: false :: L) = c1 L := by
      simp [c1, List.count_cons_of_ne (by decide : false ≠ true)]
    have hB := phase2_2439_B (c1 L) (false :: false :: L) k1 hc hr1
    simp only [List.length_cons] at hB
    nlinarith

lemma bound_2439 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 2439 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  by_cases hn7 : n ≤ 7
  · exact checkSmall7_sound (isTrap := fun _ => false) (fun _ h => by cases h) (by decide) hn hn7 hf hrun
  · rcases mechB_phase1_init (rule := 2439) (fun sb h => sb && decide (h % 2 = 0))
      (fun sb h => by cases sb <;> ((have : h % 2 = 0 ∨ h % 2 = 1 := by omega); rcases this with hm | hm <;> simp [hm] <;> decide))
      (fun sb h hh => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        obtain ⟨rfl, hm⟩ := hh
        refine ⟨hm, by decide, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by decide, by omega⟩⟩)
      hn hf hrun with hle | ⟨t, sb, L, k', hk, hL, ht, hr⟩
    · exact mechB_quad12_le_bound (by omega) (by nlinarith)
    · have hc : c1 L ≤ L.length := by have := c0_add_c1 L; omega
      have hp2 := phase2_2439 sb L k' hr
      exact mechB_quad12_le_bound (by omega) (by nlinarith)

lemma swap_2439_2242 : ∀ sb rd, rd < 2 →
    trStateB 2242 (!sb) rd = !(trStateB 2439 sb rd) ∧
    trWrite 2242 (!sb) rd = trWrite 2439 sb rd ∧
    trOut 2242 (!sb) rd = trOut 2439 sb rd := by
  intro sb rd hrd
  have hmod : rd = 0 ∨ rd = 1 := by omega
  rcases hmod with rfl | rfl <;> cases sb <;> decide

lemma bound_2242 {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs 2242 ⟨false, [], input⟩ k none) : k ≤ bound n := by
  by_cases hn7 : n ≤ 7
  · exact checkSmall7_sound (isTrap := fun _ => false) (fun _ h => by cases h) (by decide) hn hn7 hf hrun
  · rcases mechB_phase1_init (rule := 2242) (fun sb h => !sb && decide (h % 2 = 0))
      (fun sb h => by cases sb <;> ((have : h % 2 = 0 ∨ h % 2 = 1 := by omega); rcases this with hm | hm <;> simp [hm] <;> decide))
      (fun sb h hh => by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hh
        obtain ⟨rfl, hm⟩ := hh
        refine ⟨hm, by decide, by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]; exact ⟨by decide, by omega⟩⟩)
      hn hf hrun with hle | ⟨t, sb, L, k', hk, hL, ht, hr⟩
    · exact mechB_quad12_le_bound (by omega) (by nlinarith)
    · have hr2439 : Runs 2439 ⟨!sb, L, 0⟩ k' none := by
        have h1 : Runs 2242 ⟨!(!sb), L, 0⟩ k' none := by simpa using hr
        exact runs_swap_state swap_2439_2242 h1
      have hc : c1 L ≤ L.length := by have := c0_add_c1 L; omega
      have hp2 := phase2_2439 (!sb) L k' hr2439
      exact mechB_quad12_le_bound (by omega) (by nlinarith)

def isSpecial19 (rule : ℕ) : Bool :=
  rule == 378 || rule == 1351 || rule == 2289 || rule == 1953 ||
  rule == 3626 || rule == 3717 || rule == 924 || rule == 2142 ||
  rule == 2207 || rule == 2506 || rule == 2947 || rule == 3427 || rule == 3854 ||
  rule == 1507 || rule == 3555 || rule == 2183 || rule == 2439 || rule == 2242 || rule == 2246

lemma bound_of_isSpecial19 {rule n input k : ℕ} (hs : isSpecial19 rule = true)
    (hn : 0 < n) (hf : fits n input) (hrun : Runs rule ⟨false, [], input⟩ k none) :
    k ≤ bound n := by
  unfold isSpecial19 at hs
  simp only [Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with (((((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · exact le_bound_of_exp hn ((allOnesWorst_378 hn).2 input hf k hrun)
  · exact le_bound_of_exp hn ((allOnesWorst_1351 hn).2 input hf k hrun)
  · exact bound_2289 hn hf hrun
  · exact bound_1953 hn hf hrun
  · exact bound_3626 hn hf hrun
  · exact bound_3717 hn hf hrun
  · exact bound_924 hn hf hrun
  · exact bound_2142 hn hf hrun
  · exact bound_2207 hrun
  · exact bound_2506 hf hrun
  · exact bound_2947 hf hrun
  · exact bound_3427 hn hf hrun
  · exact bound_3854 hn hf hrun
  · exact bound_1507 hn hf hrun
  · exact bound_3555 hn hf hrun
  · exact bound_2183 hn hf hrun
  · exact bound_2439 hn hf hrun
  · exact bound_2242 hn hf hrun
  · exact bound_2246 hn hf hrun

/-! ## Section 6: Abstract Interpretation Certificate Engine & Soundness Proofs -/

inductive BST (α : Type) where
  | e
  | nd (x : α) (l r : BST α)

def BST.all {α : Type} (p : α → Bool) : BST α → Bool
  | .e => true
  | .nd x l r => p x && l.all p && r.all p

def BST.find {α : Type} (key : α → ℕ) (k : ℕ) : BST α → Option α
  | .e => none
  | .nd x l r =>
    let kx := key x
    if k == kx then some x
    else if k < kx then l.find key k
    else r.find key k

lemma BST.find_all {α : Type} {key : α → ℕ} {p : α → Bool} {t : BST α} {k : ℕ} {x : α}
    (hall : t.all p = true) (hfind : t.find key k = some x) : p x = true ∧ key x = k := by
  induction t with
  | e => simp [BST.find] at hfind
  | nd y l r ihl ihr =>
    simp only [BST.all, Bool.and_eq_true] at hall
    simp only [BST.find] at hfind
    by_cases heq : k == key y
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hfind
      subst hfind
      simp only [beq_iff_eq] at heq
      exact ⟨hall.1.1, heq.symm⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hfind
      split_ifs at hfind
      · exact ihl hall.1.2 hfind
      · exact ihr hall.2 hfind

inductive CTree where
  | z
  | v (x : ℕ)
  | b (l r : CTree)

def pow256 : ℕ → ℕ
  | 0 => 1 | 1 => 256 | 2 => 65536 | 3 => 16777216 | 4 => 4294967296
  | 5 => 1099511627776 | 6 => 281474976710656 | 7 => 72057594037927936
  | 8 => 18446744073709551616 | 9 => 4722366482869645213696
  | 10 => 1208925819614629174706176 | 11 => 309485009821345068724781056
  | 12 => 79228162514264337593543950336 | 13 => 20282409603651670423947251286016
  | 14 => 5192296858534827628530496329220096 | 15 => 1329227995784915872903807060280344576
  | _ => 1

def pow2_16 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384 | 15 => 32768
  | _ => 1

def bit32 (m0 m1 s : ℕ) : Bool :=
  if s < 16 then (m0 / pow2_16 s) % 2 == 1 else (m1 / pow2_16 (s - 16)) % 2 == 1

def getByte (chunk j : ℕ) : ℕ := (chunk / pow256 j) % 256

def CTree.getChunk : CTree → ℕ → ℕ → ℕ
  | .z, _, _ => 0
  | .v x, _, _ => x
  | .b l r, w, idx =>
    let h := w / 2
    if idx < h then l.getChunk h idx else r.getChunk h (idx - h)

def CTree.get (t : CTree) (w s : ℕ) : ℕ :=
  getByte (t.getChunk w (s / 16)) (s % 16)

def get32Code (c0 c1 s : ℕ) : ℕ :=
  if s < 16 then getByte c0 s else getByte c1 (s - 16)

def CTree.allStatesInner (p : ℕ → ℕ → Bool) (chunk base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let code := getByte chunk j
    (if code == 0 then true else p (base + j) code) && CTree.allStatesInner p chunk base j

def CTree.allStates (p : ℕ → ℕ → Bool) : CTree → ℕ → ℕ → Bool
  | .z, _, _ => true
  | .v chunk, base, w => (w == 1) && CTree.allStatesInner p chunk base 16
  | .b l r, base, w =>
    let h := w / 2
    (2 * h == w) && l.allStates p base h && r.allStates p (base + h * 16) h

lemma CTree.allStatesInner_sound {p : ℕ → ℕ → Bool} {chunk base : ℕ} :
    ∀ (m : ℕ), CTree.allStatesInner p chunk base m = true →
      ∀ j < m, getByte chunk j ≠ 0 → p (base + j) (getByte chunk j) = true := by
  intro m
  induction m with
  | zero => intro _ _ hj; omega
  | succ m' ih =>
    intro h j hj hnz
    simp only [CTree.allStatesInner, Bool.and_eq_true] at h
    by_cases heq : j = m'
    · subst heq
      have h1 := h.1
      have hbeq : (getByte chunk j == 0) = false := beq_false_of_ne hnz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
    · exact ih h.2 j (by omega) hnz

lemma CTree.allStates_sound_aux {p : ℕ → ℕ → Bool} :
    ∀ (t : CTree) (base w idx j : ℕ),
      idx < w → j < 16 → t.allStates p base w = true →
      getByte (t.getChunk w idx) j ≠ 0 →
      p (base + idx * 16 + j) (getByte (t.getChunk w idx) j) = true := by
  intro t
  induction t with
  | z =>
    intro base w idx j _ _ _ hnz
    simp [CTree.getChunk, getByte] at hnz
  | v chunk =>
    intro base w idx j hidx hj hall hnz
    simp only [CTree.allStates, Bool.and_eq_true, beq_iff_eq] at hall
    have hidx0 : idx = 0 := by omega
    subst hidx0
    simp only [CTree.getChunk, zero_mul, add_zero] at hnz ⊢
    exact CTree.allStatesInner_sound 16 hall.2 j hj hnz
  | b l r ihl ihr =>
    intro base w idx j hidx hj hall hnz
    simp only [CTree.allStates, Bool.and_eq_true, beq_iff_eq] at hall
    obtain ⟨⟨h2h, hl⟩, hr⟩ := hall
    simp only [CTree.getChunk] at hnz ⊢
    by_cases hlt : idx < w / 2
    · simp only [hlt, ↓reduceIte] at hnz ⊢
      exact ihl base (w / 2) idx j hlt hj hl hnz
    · simp only [hlt, ↓reduceIte] at hnz ⊢
      have hres := ihr (base + w / 2 * 16) (w / 2) (idx - w / 2) j (by omega) hj hr hnz
      have haddr : base + w / 2 * 16 + (idx - w / 2) * 16 + j = base + idx * 16 + j := by
        have : w / 2 * 16 + (idx - w / 2) * 16 = idx * 16 := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      rwa [haddr] at hres

lemma CTree.allStates_sound {p : ℕ → ℕ → Bool} {t : CTree} {w s : ℕ}
    (hs : s < w * 16) (hall : t.allStates p 0 w = true) (hnz : t.get w s ≠ 0) :
    p s (t.get w s) = true := by
  have h1 := CTree.allStates_sound_aux t 0 w (s / 16) (s % 16) (by omega) (Nat.mod_lt _ (by norm_num)) hall hnz
  have haddr : 0 + s / 16 * 16 + s % 16 = s := by omega
  rwa [haddr] at h1

/-! ### Weights, Deltas, and Edge Soundness -/

def getW (ws : List (ℕ × ℕ × ℕ × ℕ)) (p : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match ws, p with
  | [], _ => (0, 0, 0, 0)
  | w :: _, 0 => w
  | _ :: rest, p + 1 => getW rest p

def checkWsMono : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | [_] => true
  | (a0, a1, a2, a3) :: (b0, b1, b2, b3) :: rest =>
    (b0 ≤ a0) && (b1 ≤ a1) && (b2 ≤ a2) && (b3 ≤ a3) && checkWsMono ((b0, b1, b2, b3) :: rest)

lemma checkWsMono_step {ws : List (ℕ × ℕ × ℕ × ℕ)} (h : checkWsMono ws = true) (p : ℕ) :
    (getW ws (p + 1)).1 ≤ (getW ws p).1 ∧
    (getW ws (p + 1)).2.1 ≤ (getW ws p).2.1 ∧
    (getW ws (p + 1)).2.2.1 ≤ (getW ws p).2.2.1 ∧
    (getW ws (p + 1)).2.2.2 ≤ (getW ws p).2.2.2 := by
  induction ws generalizing p with
  | nil => simp [checkWsMono] at h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases p with
      | zero => simp [getW]
      | succ p' => simp [getW]
    | cons b rest' =>
      rcases a with ⟨a0, a1, a2, a3⟩
      rcases b with ⟨b0, b1, b2, b3⟩
      simp only [checkWsMono, Bool.and_eq_true, decide_eq_true_eq] at h
      cases p with
      | zero => simp [getW]; exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
      | succ p' => exact ih h.2 p'

lemma checkWsMono_le {ws : List (ℕ × ℕ × ℕ × ℕ)} (h : checkWsMono ws = true) {p1 p2 : ℕ} (hle : p1 ≤ p2) :
    (getW ws p2).1 ≤ (getW ws p1).1 ∧
    (getW ws p2).2.1 ≤ (getW ws p1).2.1 ∧
    (getW ws p2).2.2.1 ≤ (getW ws p1).2.2.1 ∧
    (getW ws p2).2.2.2 ≤ (getW ws p1).2.2.2 := by
  induction p2, hle using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ k _ ih =>
    have hs := checkWsMono_step h k
    exact ⟨hs.1.trans ih.1, hs.2.1.trans ih.2.1, hs.2.2.1.trans ih.2.2.1, hs.2.2.2.trans ih.2.2.2⟩

def addDelta (w ds lhs rhs : ℕ) : ℕ × ℕ :=
  if ds == 0 then (lhs + w, rhs)
  else if ds == 1 then (lhs, rhs)
  else (lhs, rhs + (ds - 1) * w)

def deltaRel (old new ds : ℕ) : Prop :=
  new + (if ds = 0 then 1 else 0) = old + (if 1 < ds then ds - 1 else 0)

lemma addDelta_eq {w ds old new lhs rhs : ℕ} (hd : deltaRel old new ds) :
    (addDelta w ds lhs rhs).2 + w * old + lhs = (addDelta w ds lhs rhs).1 + w * new + rhs := by
  unfold deltaRel at hd
  unfold addDelta
  by_cases h0 : ds = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Nat.not_lt_zero, add_zero] at hd ⊢
    have : w * old = w * new + w := by rw [← hd]; ring
    omega
  · have h0b : (ds == 0) = false := beq_false_of_ne h0
    by_cases h1 : ds = 1
    · subst h1; simp only [h0, h0b, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false, add_zero] at hd ⊢
      rw [hd]; omega
    · have h1b : (ds == 1) = false := beq_false_of_ne h1
      have hgt : 1 < ds := by omega
      simp only [h0, h0b, h1b, hgt, Bool.false_eq_true, ↓reduceIte, add_zero] at hd ⊢
      have : w * new = w * old + (ds - 1) * w := by rw [hd]; ring
      omega

def checkEdge (ws : List (ℕ × ℕ × ℕ × ℕ)) (codeS codeT d0 d1 d2 d3 : ℕ) : Bool :=
  if codeT == 0 then false
  else if codeS == 1 then (codeT == 1)
  else if codeT == 1 then true
  else
    let pS := (codeS - 2) % 8; let cS := (codeS - 2) / 8
    let pT := (codeT - 2) % 8; let cT := (codeT - 2) / 8
    if pT < pS then false
    else
      let (w0, w1, w2, w3) := getW ws pT
      let (l0, r0) := addDelta w0 d0 cS (cT + 1)
      let (l1, r1) := addDelta w1 d1 l0 r0
      let (l2, r2) := addDelta w2 d2 l1 r1
      let (l3, r3) := addDelta w3 d3 l2 r2
      r3 ≤ l3

def potOf (ws : List (ℕ × ℕ × ℕ × ℕ)) (code : ℕ) (c : Config) : ℕ :=
  let p := (code - 2) % 8
  let cs := (code - 2) / 8
  let (w0, w1, w2, w3) := getW ws p
  cs + w0 * hZeros c.high + w1 * popc c.high + w2 * c0 c.lower + w3 * c1 c.lower

lemma checkEdge_sound {ws : List (ℕ × ℕ × ℕ × ℕ)} (hmono : checkWsMono ws = true)
    {c d : Config} {codeS codeT d0 d1 d2 d3 : ℕ}
    (hchk : checkEdge ws codeS codeT d0 d1 d2 d3 = true)
    (hd0 : deltaRel (hZeros c.high) (hZeros d.high) d0)
    (hd1 : deltaRel (popc c.high) (popc d.high) d1)
    (hd2 : deltaRel (c0 c.lower) (c0 d.lower) d2)
    (hd3 : deltaRel (c1 c.lower) (c1 d.lower) d3) :
    codeT ≠ 0 ∧ (codeS = 1 → codeT = 1) ∧ (codeS ≠ 1 → codeT ≠ 1 → potOf ws codeT d + 1 ≤ potOf ws codeS c) := by
  unfold checkEdge at hchk
  by_cases hT0 : codeT = 0
  · subst hT0; simp at hchk
  · have hT0b : (codeT == 0) = false := beq_false_of_ne hT0
    simp only [hT0b, Bool.false_eq_true, ↓reduceIte] at hchk
    refine ⟨hT0, ?_, ?_⟩
    · intro hS1
      subst hS1; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hchk; exact hchk
    · intro hS1 hT1
      have hS1b : (codeS == 1) = false := beq_false_of_ne hS1
      have hT1b : (codeT == 1) = false := beq_false_of_ne hT1
      simp only [hS1b, hT1b, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hplt : (codeT - 2) % 8 < (codeS - 2) % 8
      · simp only [hplt, ↓reduceIte] at hchk; cases hchk
      · simp only [hplt, ↓reduceIte, decide_eq_true_eq] at hchk
        have hple : (codeS - 2) % 8 ≤ (codeT - 2) % 8 := by omega
        have hwle := checkWsMono_le hmono hple
        set wS := getW ws ((codeS - 2) % 8)
        set wT := getW ws ((codeT - 2) % 8)
        set p0 := addDelta wT.1 d0 ((codeS - 2) / 8) ((codeT - 2) / 8 + 1)
        set p1 := addDelta wT.2.1 d1 p0.1 p0.2
        set p2 := addDelta wT.2.2.1 d2 p1.1 p1.2
        set p3 := addDelta wT.2.2.2 d3 p2.1 p2.2
        have e0 : p0.2 + wT.1 * hZeros c.high + (codeS - 2) / 8 =
            p0.1 + wT.1 * hZeros d.high + ((codeT - 2) / 8 + 1) := addDelta_eq hd0
        have e1 : p1.2 + wT.2.1 * popc c.high + p0.1 =
            p1.1 + wT.2.1 * popc d.high + p0.2 := addDelta_eq hd1
        have e2 : p2.2 + wT.2.2.1 * c0 c.lower + p1.1 =
            p2.1 + wT.2.2.1 * c0 d.lower + p1.2 := addDelta_eq hd2
        have e3 : p3.2 + wT.2.2.2 * c1 c.lower + p2.1 =
            p3.1 + wT.2.2.2 * c1 d.lower + p2.2 := addDelta_eq hd3
        have hr3 : p3.2 ≤ p3.1 := hchk
        have hT_ineq : (codeT - 2) / 8 + wT.1 * hZeros d.high + wT.2.1 * popc d.high +
            wT.2.2.1 * c0 d.lower + wT.2.2.2 * c1 d.lower + 1 ≤
            (codeS - 2) / 8 + wT.1 * hZeros c.high + wT.2.1 * popc c.high +
            wT.2.2.1 * c0 c.lower + wT.2.2.2 * c1 c.lower := by omega
        have hm0 : wT.1 * hZeros c.high ≤ wS.1 * hZeros c.high := Nat.mul_le_mul_right _ hwle.1
        have hm1 : wT.2.1 * popc c.high ≤ wS.2.1 * popc c.high := Nat.mul_le_mul_right _ hwle.2.1
        have hm2 : wT.2.2.1 * c0 c.lower ≤ wS.2.2.1 * c0 c.lower := Nat.mul_le_mul_right _ hwle.2.2.1
        have hm3 : wT.2.2.2 * c1 c.lower ≤ wS.2.2.2 * c1 c.lower := Nat.mul_le_mul_right _ hwle.2.2.2
        unfold potOf
        change (codeT - 2) / 8 + wT.1 * hZeros d.high + wT.2.1 * popc d.high +
            wT.2.2.1 * c0 d.lower + wT.2.2.2 * c1 d.lower + 1 ≤
            (codeS - 2) / 8 + wS.1 * hZeros c.high + wS.2.1 * popc c.high +
            wS.2.2.1 * c0 c.lower + wS.2.2.2 * c1 c.lower
        omega

/-! ### Exact Step Delta Lemmas for H and L -/

def hOut4N (hc w b : ℕ) : ℕ :=
  if hc < 2 then (if w == 1 then 2 + b else b) else 2 + b

def hOut4 (hc w b : ℕ) : ℕ × ℕ × ℕ :=
  let rd := hc % 2
  let nhc := if hc < 2 then (if w == 1 then 2 + b else b) else 2 + b
  let d0 := if hc < 2 then 1 + rd - b else 2 + rd - w - b
  let d1 := 1 + w + b - rd
  (nhc, d0, d1)

def hOut8 (hc w b : ℕ) : ℕ × ℕ × ℕ :=
  let rd := hc % 2
  let nhc := if hc < 2 then 2 * w + b else 4 + 2 * w + b
  let d0 := if hc < 2 then 1 + rd - b else 2 + rd - w - b
  let d1 := 1 + w + b - rd
  (nhc, d0, d1)

def hClass4 (h : ℕ) : ℕ := if h < 2 then h else 2 + h % 2
def hClass8 (h : ℕ) : ℕ := if h < 4 then h else 4 + h % 4

lemma hClass4_mod2 (h : ℕ) : hClass4 h % 2 = h % 2 := by
  unfold hClass4; split_ifs <;> omega

lemma hClass8_mod2 (h : ℕ) : hClass8 h % 2 = h % 2 := by
  unfold hClass8; split_ifs <;> omega

lemma hOut_deltas (h : ℕ) (w b : Bool) :
    let hc4 := hClass4 h
    let hc8 := hClass8 h
    (hOut4 hc4 w.toNat b.toNat).1 = hClass4 (2 * (2 * (h / 2) + w.toNat) + b.toNat) ∧
    (hOut8 hc8 w.toNat b.toNat).1 = hClass8 (2 * (2 * (h / 2) + w.toNat) + b.toNat) ∧
    deltaRel (hZeros h) (hZeros (2 * (2 * (h / 2) + w.toNat) + b.toNat)) (hOut4 hc4 w.toNat b.toNat).2.1 ∧
    deltaRel (popc h) (popc (2 * (2 * (h / 2) + w.toNat) + b.toNat)) (hOut4 hc4 w.toNat b.toNat).2.2 ∧
    (hOut8 hc8 w.toNat b.toNat).2 = (hOut4 hc4 w.toNat b.toNat).2 := by
  have hlt2 : (hClass4 h < 2 ↔ h < 2) := by unfold hClass4; split_ifs <;> omega
  have hlt2_8 : (hClass8 h < 2 ↔ h < 2) := by unfold hClass8; split_ifs <;> omega
  have hmd4 := hClass4_mod2 h
  have hmd8 := hClass8_mod2 h
  by_cases hh : h < 2
  · interval_cases h <;> cases w <;> cases b <;>
      simp [hOut4, hOut8, hClass4, hClass8, deltaRel, hZeros, hLen, popc]
  · have hge2 : 2 ≤ h := by omega
    have hhl := hLen_out_ge2 hge2 w b
    have hpc := popc_out h w b
    have hz1 := hZeros_add_popc h
    have hz2 := hZeros_add_popc (2 * (2 * (h / 2) + w.toNat) + b.toNat)
    have h4ge : 4 ≤ 2 * (2 * (h / 2) + w.toNat) + b.toNat := by omega
    have h2ge : 2 ≤ 2 * (2 * (h / 2) + w.toNat) + b.toNat := by omega
    have hnh4 : hClass4 (2 * (2 * (h / 2) + w.toNat) + b.toNat) = 2 + b.toNat := by
      unfold hClass4; rw [if_neg (by omega)]; cases b <;> simp
    have hnh8 : hClass8 (2 * (2 * (h / 2) + w.toNat) + b.toNat) = 4 + 2 * w.toNat + b.toNat := by
      unfold hClass8; rw [if_neg (by omega)]; cases w <;> cases b <;> simp <;> omega
    have hhc4_not : ¬ hClass4 h < 2 := by omega
    have hhc8_not : ¬ hClass8 h < 2 := by omega
    simp only [hOut4, hOut8, hhc4_not, hhc8_not, ↓reduceIte, hmd4, hmd8, hnh4, hnh8]
    refine ⟨trivial, trivial, ?_, ?_, trivial⟩
    · unfold deltaRel
      have hm : h % 2 = 0 ∨ h % 2 = 1 := by omega
      rcases hm with hm | hm <;> cases w <;> cases b <;> simp [hm] at hpc hz2 hhl ⊢ <;> omega
    · unfold deltaRel
      have hm : h % 2 = 0 ∨ h % 2 = 1 := by omega
      rcases hm with hm | hm <;> cases w <;> cases b <;> simp [hm] at hpc hz2 hhl ⊢ <;> omega

lemma hIn_deltas (h : ℕ) :
    let d0 := if h < 2 then (if h = 0 then 1 else 2) else h % 2
    let d1 := 1 - h % 2
    deltaRel (hZeros h) (hZeros (h / 2)) d0 ∧
    deltaRel (popc h) (popc (h / 2)) d1 := by
  by_cases hh : h < 2
  · interval_cases h <;> simp [deltaRel, hZeros, hLen, popc]
  · have hge2 : 2 ≤ h := by omega
    have hhl := hLen_div2 hge2
    have hpc := popc_div2 h
    have hz1 := hZeros_add_popc h
    have hz2 := hZeros_add_popc (h / 2)
    have hm : h % 2 = 0 ∨ h % 2 = 1 := by omega
    rcases hm with hm | hm <;> simp [deltaRel, hh, hm] at hpc ⊢ <;> omega

lemma lIn_deltas (L : List Bool) (w : Bool) :
    deltaRel (c0 L) (c0 (w :: L)) (1 + (1 - w.toNat)) ∧
    deltaRel (c1 L) (c1 (w :: L)) (1 + w.toNat) := by
  cases w
  · simp [deltaRel, c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
  · simp [deltaRel, c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false)]

lemma lOut_deltas (L : List Bool) (b : Bool) :
    deltaRel (c0 (b :: L)) (c0 L) b.toNat ∧
    deltaRel (c1 (b :: L)) (c1 L) (1 - b.toNat) := by
  cases b
  · simp [deltaRel, c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
  · simp [deltaRel, c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false)]

/-! ### List Abstractions: `lClass4`, `lClass9`, `lClass39` -/

def lClass4 (L : List Bool) : ℕ :=
  if L.isEmpty then 0 else if c1 L == 0 then 1 else if c0 L == 0 then 2 else 3

lemma lClass4_lt4 (L : List Bool) : lClass4 L < 4 := by
  unfold lClass4; split_ifs <;> omega

lemma lClass4_eq0_iff (L : List Bool) : lClass4 L = 0 ↔ L = [] := by
  cases L with
  | nil => simp [lClass4]
  | cons _ _ => simp only [lClass4, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, iff_false]; split_ifs <;> decide

lemma lClass4_push (L : List Bool) (w : Bool) :
    lClass4 (w :: L) =
      let lc := lClass4 L
      if lc == 0 then (if w.toNat == 1 then 2 else 1)
      else if lc == 1 then (if w.toNat == 1 then 3 else 1)
      else if lc == 2 then (if w.toNat == 1 then 2 else 3)
      else 3 := by
  cases L with
  | nil => cases w <;> simp [lClass4, c0, c1]
  | cons x xs =>
    have hlen : 0 < (x :: xs).length := by simp
    have hsum := c0_add_c1 (x :: xs)
    cases w
    · simp only [lClass4, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
        c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)] at hsum ⊢
      by_cases h1 : List.count true (x :: xs) = 0
      · simp [h1]
      · have h1b : (List.count true (x :: xs) == 0) = false := beq_false_of_ne h1
        by_cases h0 : List.count false (x :: xs) = 0
        · simp [h1b, h0]
        · simp [h1b, beq_false_of_ne h0]
    · simp only [lClass4, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.toNat_true,
        c0, c1, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false)] at hsum ⊢
      by_cases h1 : List.count true (x :: xs) = 0
      · have h0 : List.count false (x :: xs) ≠ 0 := by omega
        simp [h1, beq_false_of_ne h0]
      · have h1b : (List.count true (x :: xs) == 0) = false := beq_false_of_ne h1
        by_cases h0 : List.count false (x :: xs) = 0
        · simp [h1b, h0]
        · simp [h1b, beq_false_of_ne h0]

lemma lClass4_pop (b : Bool) (L : List Bool) :
    (lClass4 (b :: L) = 1 → b = false ∧ (lClass4 L = 0 ∨ lClass4 L = 1)) ∧
    (lClass4 (b :: L) = 2 → b = true ∧ (lClass4 L = 0 ∨ lClass4 L = 2)) ∧
    (lClass4 (b :: L) = 3 → (b = false ∧ (lClass4 L = 2 ∨ lClass4 L = 3)) ∨
                            (b = true ∧ (lClass4 L = 1 ∨ lClass4 L = 3))) := by
  have hpush := lClass4_push L b
  have hlt := lClass4_lt4 L
  cases b <;> (interval_cases h : lClass4 L <;> simp at hpush <;> simp [hpush])

def lClass9 : List Bool → ℕ
  | [] => 0
  | b :: rest => 1 + 4 * b.toNat + lClass4 rest

lemma lClass9_lt9 (L : List Bool) : lClass9 L < 9 := by
  cases L with
  | nil => simp [lClass9]
  | cons b rest =>
    have := lClass4_lt4 rest
    cases b <;> simp [lClass9] <;> omega

lemma lClass9_push (L : List Bool) (w : Bool) :
    lClass9 (w :: L) =
      let lc := lClass9 L
      if lc == 0 then 1 + 4 * w.toNat
      else
        let b := (lc - 1) / 4; let tail := (lc - 1) % 4
        let nt := if tail == 0 then (if b == 1 then 2 else 1)
                  else if tail == 1 then (if b == 1 then 3 else 1)
                  else if tail == 2 then (if b == 1 then 2 else 3)
                  else 3
        1 + 4 * w.toNat + nt := by
  cases L with
  | nil => simp [lClass9, lClass4]
  | cons x xs =>
    simp only [lClass9]
    have hlt := lClass4_lt4 xs
    have hpush := lClass4_push xs x
    rw [hpush]; clear hpush
    have hc : lClass4 xs = 0 ∨ lClass4 xs = 1 ∨ lClass4 xs = 2 ∨ lClass4 xs = 3 := by omega
    cases x <;> (rcases hc with ht | ht | ht | ht <;> simp [ht])

def splitLast : Bool → List Bool → List Bool × Bool
  | x, [] => ([], x)
  | x, y :: ys =>
    let p := splitLast y ys
    (x :: p.1, p.2)

def lClass39 : List Bool → ℕ
  | [] => 0
  | [b] => 1 + b.toNat
  | [b1, b2] => 3 + b1.toNat * 2 + b2.toNat
  | b1 :: b2 :: b3 :: rest =>
    let (mid, bot) := splitLast b3 rest
    7 + b1.toNat * 16 + b2.toNat * 8 + lClass4 mid * 2 + bot.toNat

lemma lClass39_lt39 (L : List Bool) : lClass39 L < 39 := by
  match L with
  | [] => simp [lClass39]
  | [b] => cases b <;> simp [lClass39]
  | [b1, b2] => cases b1 <;> cases b2 <;> simp [lClass39]
  | b1 :: b2 :: b3 :: rest =>
    simp only [lClass39]
    have := lClass4_lt4 (splitLast b3 rest).1
    cases b1 <;> cases b2 <;> cases (splitLast b3 rest).2 <;> simp <;> omega

lemma lClass39_push_step (w b1 b2 bot : Bool) (midL : List Bool) :
    7 + w.toNat * 16 + b1.toNat * 8 + lClass4 (b2 :: midL) * 2 + bot.toNat =
      let lc := 7 + b1.toNat * 16 + b2.toNat * 8 + lClass4 midL * 2 + bot.toNat
      if lc == 0 then 1 + w.toNat
      else if lc ≤ 2 then 3 + w.toNat * 2 + (lc - 1)
      else if lc ≤ 6 then 7 + w.toNat * 16 + ((lc - 3) / 2) * 8 + (lc - 3) % 2
      else
        let y := lc - 7; let t1 := y / 16; let t2 := (y / 8) % 2; let mid := (y / 2) % 4; let bot' := y % 2
        let nmid := if mid == 0 then (if t2 == 1 then 2 else 1)
                    else if mid == 1 then (if t2 == 1 then 3 else 1)
                    else if mid == 2 then (if t2 == 1 then 2 else 3)
                    else 3
        7 + w.toNat * 16 + t1 * 8 + nmid * 2 + bot' := by
  have hlt := lClass4_lt4 midL
  rw [lClass4_push]
  have hc : lClass4 midL = 0 ∨ lClass4 midL = 1 ∨ lClass4 midL = 2 ∨ lClass4 midL = 3 := by omega
  cases b1 <;> cases b2 <;> cases bot <;> (rcases hc with hm | hm | hm | hm <;> simp [hm])

lemma lClass39_push (L : List Bool) (w : Bool) :
    lClass39 (w :: L) =
      let lc := lClass39 L
      if lc == 0 then 1 + w.toNat
      else if lc ≤ 2 then 3 + w.toNat * 2 + (lc - 1)
      else if lc ≤ 6 then 7 + w.toNat * 16 + ((lc - 3) / 2) * 8 + (lc - 3) % 2
      else
        let y := lc - 7; let t1 := y / 16; let t2 := (y / 8) % 2; let mid := (y / 2) % 4; let bot := y % 2
        let nmid := if mid == 0 then (if t2 == 1 then 2 else 1)
                    else if mid == 1 then (if t2 == 1 then 3 else 1)
                    else if mid == 2 then (if t2 == 1 then 2 else 3)
                    else 3
        7 + w.toNat * 16 + t1 * 8 + nmid * 2 + bot := by
  match L with
  | [] => simp [lClass39]
  | [b] => cases b <;> simp [lClass39]
  | [b1, b2] => cases b1 <;> cases b2 <;> simp [lClass39, splitLast, lClass4]
  | b1 :: b2 :: b3 :: rest =>
    simp only [lClass39, splitLast]
    exact lClass39_push_step w b1 b2 (splitLast b3 rest).2 (splitLast b3 rest).1

/-! ### Abstract State Encodings and Init / Small4 Bound Helpers -/

def α32 (c : Config) : ℕ :=
  (if c.stateB then 16 else 0) + lClass4 c.lower * 4 + hClass4 c.high

def α144 (c : Config) : ℕ :=
  (if c.stateB then 72 else 0) + lClass9 c.lower * 8 + hClass8 c.high

def α624 (c : Config) : ℕ :=
  (if c.stateB then 312 else 0) + lClass39 c.lower * 8 + hClass8 c.high

def checkBound1 (c s : ℕ) : Bool :=
  (c + s ≤ 17) && (c + 2 * s ≤ 31) && (c + 3 * s ≤ 49) && (c + 4 * s ≤ 71) && (c + 5 * s ≤ 125) && (s ≤ 128)

def checkBound5 (c s : ℕ) : Bool :=
  (c + 5 * s ≤ 125) && (s ≤ 128)

def checkInitCode (ok5 : Bool) (ws : List (ℕ × ℕ × ℕ × ℕ)) (code : ℕ) : Bool :=
  if code == 0 then false
  else if code == 1 then true
  else
    let p := (code - 2) % 8; let c := (code - 2) / 8
    let (w0, w1, _, _) := getW ws p
    let sl := max w0 w1
    if ok5 then checkBound5 c sl else checkBound1 c sl

lemma checkInitCode_sound {ok5 : Bool} {ws : List (ℕ × ℕ × ℕ × ℕ)} {code n input : ℕ}
    (hn : 0 < n) (h5 : ok5 = true → 5 ≤ n) (hf : fits n input)
    (hchk : checkInitCode ok5 ws code = true) :
    code ≠ 0 ∧ (code ≠ 1 → potOf ws code ⟨false, [], input⟩ ≤ bound n) := by
  unfold checkInitCode at hchk
  by_cases h0 : code = 0
  · subst h0; simp at hchk
  · have h0b : (code == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hchk
    refine ⟨h0, fun h1 => ?_⟩
    have h1b : (code == 1) = false := beq_false_of_ne h1
    simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hchk
    set p := (code - 2) % 8
    set cs := (code - 2) / 8
    set w := getW ws p
    have hhl : hLen input ≤ n := hLen_le_of_lt_pow hn hf.2
    have hsum : hZeros input + popc input = hLen input := hZeros_add_popc input
    have hpot_le : potOf ws code ⟨false, [], input⟩ ≤ cs + max w.1 w.2.1 * n := by
      unfold potOf
      simp only [c0, c1, List.count_nil, mul_zero, add_zero]
      have h1 : w.1 * hZeros input ≤ max w.1 w.2.1 * hZeros input := Nat.mul_le_mul_right _ (le_max_left _ _)
      have h2 : w.2.1 * popc input ≤ max w.1 w.2.1 * popc input := Nat.mul_le_mul_right _ (le_max_right _ _)
      have h3 : max w.1 w.2.1 * hZeros input + max w.1 w.2.1 * popc input = max w.1 w.2.1 * hLen input := by
        rw [← Nat.mul_add, hsum]
      have h4 : max w.1 w.2.1 * hLen input ≤ max w.1 w.2.1 * n := Nat.mul_le_mul_left _ hhl
      change cs + w.1 * hZeros input + w.2.1 * popc input ≤ cs + max w.1 w.2.1 * n
      omega
    cases hok : ok5
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, checkBound1, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hcs⟩ := hchk
      exact hpot_le.trans (le_bound_of_linear1
        (by simpa [cs, w, p] using hc1) (by simpa [cs, w, p] using hc2)
        (by simpa [cs, w, p] using hc3) (by simpa [cs, w, p] using hc4)
        (by simpa [cs, w, p] using hc5) (by simpa [cs, w, p] using hcs) hn)
    · simp only [hok, ↓reduceIte, checkBound5, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨hc5, hcs⟩ := hchk
      exact hpot_le.trans (le_bound_of_linear5
        (by simpa [cs, w, p] using hc5) (by simpa [cs, w, p] using hcs) (h5 hok))

def hLenF : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, h => if h < 2 then 1 else hLenF m (h / 2) + 1

def popcF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, h => if h == 0 then 0 else h % 2 + popcF m (h / 2)

lemma hLenF_eq : ∀ m h, h < 2 ^ m → hLenF m h = hLen h := by
  intro m
  induction m with
  | zero =>
    intro h hh
    have h0 : h = 0 := by omega
    subst h0; simp [hLenF, hLen]
  | succ m' ih =>
    intro h hh
    unfold hLenF
    by_cases hlt : h < 2
    · interval_cases h <;> simp [hLen]
    · simp only [hlt, ↓reduceIte]
      have hdiv : h / 2 < 2 ^ m' := by
        have : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
        omega
      rw [ih (h / 2) hdiv, ← hLen_div2 (by omega)]

lemma popcF_eq : ∀ m h, h < 2 ^ m → popcF m h = popc h := by
  intro m
  induction m with
  | zero =>
    intro h hh
    have h0 : h = 0 := by omega
    subst h0; simp [popcF, popc]
  | succ m' ih =>
    intro h hh
    unfold popcF
    by_cases h0 : h = 0
    · subst h0; simp [popc]
    · have h0b : (h == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hdiv : h / 2 < 2 ^ m' := by
        have : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
        omega
      rw [ih (h / 2) hdiv, ← popc_div2 h]

def potOfF (ws : List (ℕ × ℕ × ℕ × ℕ)) (code : ℕ) (c : Config) : ℕ :=
  let p := (code - 2) % 8
  let cs := (code - 2) / 8
  let (w0, w1, w2, w3) := getW ws p
  let hl := hLenF 16 c.high
  let pc := popcF 16 c.high
  cs + w0 * (hl - pc) + w1 * pc + w2 * c0 c.lower + w3 * c1 c.lower

lemma potOfF_eq (ws : List (ℕ × ℕ × ℕ × ℕ)) (code : ℕ) {c : Config} (hh : c.high < 65536) :
    potOfF ws code c = potOf ws code c := by
  unfold potOfF potOf hZeros
  have h1 : hLenF 16 c.high = hLen c.high := hLenF_eq 16 c.high (by omega)
  have h2 : popcF 16 c.high = popc c.high := popcF_eq 16 c.high (by omega)
  rw [h1, h2]

def checkSimPot (rule : ℕ) (α : Config → ℕ) (getCode : ℕ → ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ))
    (bnd : ℕ) : ℕ → ℕ → Config → Bool
  | 0, taken, c =>
    let code := getCode (α c)
    (code == 1) || (code ≠ 0 && c.high < 65536 && taken + potOfF ws code c ≤ bnd)
  | f + 1, taken, c =>
    let code := getCode (α c)
    if code == 1 then true
    else if code ≠ 0 && c.high < 65536 && taken + potOfF ws code c ≤ bnd then true
    else match step rule c with
      | none => taken + 1 ≤ bnd
      | some d => checkSimPot rule α getCode ws bnd f (taken + 1) d

lemma checkSimPot_sound {rule : ℕ} {α : Config → ℕ} {getCode : ℕ → ℕ} {ws : List (ℕ × ℕ × ℕ × ℕ)}
    (hD : ∀ c, getCode (α c) = 1 → ∀ k, ¬ Runs rule c k none)
    (hPot : ∀ c, getCode (α c) ≠ 0 → ∀ k, Runs rule c k none → k ≤ potOf ws (getCode (α c)) c)
    {bnd : ℕ} :
    ∀ (f taken : ℕ) (c : Config) (k : ℕ),
      checkSimPot rule α getCode ws bnd f taken c = true →
      Runs rule c k none → taken + k ≤ bnd := by
  intro f
  induction f with
  | zero =>
    intro taken c k hchk hrun
    simp only [checkSimPot, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with h1 | ⟨⟨hnz, hlt⟩, hle⟩
    · exact False.elim (hD c h1 k hrun)
    · rw [potOfF_eq ws _ hlt] at hle
      have := hPot c hnz k hrun; omega
  | succ f' ih =>
    intro taken c k hchk hrun
    unfold checkSimPot at hchk
    by_cases h1 : getCode (α c) = 1
    · exact False.elim (hD c h1 k hrun)
    · have h1b : (getCode (α c) == 1) = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hok : (decide (getCode (α c) ≠ 0) && decide (c.high < 65536) &&
          decide (taken + potOfF ws (getCode (α c)) c ≤ bnd)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rw [potOfF_eq ws _ hok.1.2] at hok
        have := hPot c hok.1.1 k hrun; omega
      · simp only [Bool.not_eq_true] at hok
        simp only [hok, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hs : step rule c with
        | none =>
          rw [hs] at hchk
          simp only [decide_eq_true_eq] at hchk
          have := Runs.det_halt hrun (hs ▸ Runs.one _); omega
        | some d =>
          rw [hs] at hchk
          obtain ⟨k', hk', hr'⟩ := Runs.split (hs ▸ Runs.one _) hrun
          have := ih (taken + 1) d k' hchk hr'
          omega

def checkSmall4Pot (rule : ℕ) (α : Config → ℕ) (getCode : ℕ → ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let chk (x bnd : ℕ) : Bool := checkSimPot rule α getCode ws bnd 5 0 ⟨false, [], x⟩
  chk 0 17 && chk 1 17 && chk 2 31 && chk 3 31 &&
  chk 4 49 && chk 5 49 && chk 6 49 && chk 7 49 &&
  chk 8 71 && chk 9 71 && chk 10 71 && chk 11 71 &&
  chk 12 71 && chk 13 71 && chk 14 71 && chk 15 71

lemma checkSmall4Pot_sound {rule : ℕ} {α : Config → ℕ} {getCode : ℕ → ℕ} {ws : List (ℕ × ℕ × ℕ × ℕ)}
    (hD : ∀ c, getCode (α c) = 1 → ∀ k, ¬ Runs rule c k none)
    (hPot : ∀ c, getCode (α c) ≠ 0 → ∀ k, Runs rule c k none → k ≤ potOf ws (getCode (α c)) c)
    (hchk : checkSmall4Pot rule α getCode ws = true)
    {n input k : ℕ} (hn : 0 < n) (hn4 : n < 5) (hf : fits n input)
    (hrun : Runs rule ⟨false, [], input⟩ k none) : k ≤ bound n := by
  unfold checkSmall4Pot at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, c15⟩ := hchk
  rcases hf with ⟨hlo, hhi⟩
  interval_cases n
  · interval_cases input
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 0⟩ k c0 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 1⟩ k c1 hrun
  · have : 2 ≤ input := by rcases hlo with h | h <;> omega
    interval_cases input
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 2⟩ k c2 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 3⟩ k c3 hrun
  · have : 4 ≤ input := by rcases hlo with h | h <;> omega
    interval_cases input
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 4⟩ k c4 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 5⟩ k c5 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 6⟩ k c6 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 7⟩ k c7 hrun
  · have : 8 ≤ input := by rcases hlo with h | h <;> omega
    interval_cases input
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 8⟩ k c8 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 9⟩ k c9 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 10⟩ k c10 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 11⟩ k c11 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 12⟩ k c12 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 13⟩ k c13 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 14⟩ k c14 hrun
    · simpa [bound] using checkSimPot_sound hD hPot 5 0 ⟨false, [], 15⟩ k c15 hrun

/-! ### Decoding, `hClass`, and Pop Lemmas -/

lemma trDigit_eq_predec (rule : ℕ) (sb : Bool) (rd : ℕ) (hrd : rd < 2) :
    trDigit rule sb rd =
      if sb then (if rd == 0 then rule % 8 else (rule / 8) % 8)
      else (if rd == 0 then (rule / 64) % 8 else (rule / 512) % 8) := by
  cases sb <;> interval_cases rd <;> simp [trDigit]

lemma trWrite_toNat_eq (rule : ℕ) (sb : Bool) (rd : ℕ) :
    (trWrite rule sb rd).toNat = if 2 ≤ trDigit rule sb rd % 4 then 1 else 0 := by
  unfold trWrite; by_cases h : 2 ≤ trDigit rule sb rd % 4 <;> simp [h]

lemma trStateB_if_eq (rule : ℕ) (sb : Bool) (rd M : ℕ) :
    (if trStateB rule sb rd then M else 0) = if 4 ≤ trDigit rule sb rd then M else 0 := by
  unfold trStateB; by_cases h : 4 ≤ trDigit rule sb rd <;> simp [h]

lemma hClass4_lt4 (h : ℕ) : hClass4 h < 4 := by
  unfold hClass4; split_ifs <;> omega

lemma hClass8_lt8 (h : ℕ) : hClass8 h < 8 := by
  unfold hClass8; split_ifs <;> omega

lemma hClass4_div2 (h : ℕ) :
    (hClass4 h < 2 → hClass4 (h / 2) = 0) ∧
    (¬ hClass4 h < 2 → hClass4 (h / 2) = 1 ∨ hClass4 (h / 2) = 2 ∨ hClass4 (h / 2) = 3) := by
  unfold hClass4
  constructor
  · intro hlt; split_ifs at hlt ⊢ <;> omega
  · intro hge; split_ifs at hge ⊢ <;> omega

lemma hClass8_div2 (h : ℕ) :
    (hClass8 h < 2 → hClass8 (h / 2) = 0) ∧
    (¬ hClass8 h < 2 → hClass8 h < 4 → hClass8 (h / 2) = 1) ∧
    (¬ hClass8 h < 4 →
      let q := (hClass8 h - 4) / 2
      hClass8 (h / 2) = 2 + q ∨ hClass8 (h / 2) = 4 + q ∨ hClass8 (h / 2) = 6 + q) := by
  unfold hClass8
  refine ⟨?_, ?_, ?_⟩
  · intro hlt; split_ifs at hlt ⊢ <;> omega
  · intro h1 h2; split_ifs at h1 h2 ⊢ <;> omega
  · intro h4
    have hh4 : 4 ≤ h := by split_ifs at h4 <;> omega
    have hhc : (if h < 4 then h else 4 + h % 4) = 4 + h % 4 := if_neg (by omega)
    rw [hhc]
    have hq : (4 + h % 4 - 4) / 2 = (h / 2) % 2 := by omega
    rw [hq]
    by_cases hd : h / 2 < 4
    · rw [if_pos hd]; left; omega
    · rw [if_neg hd]; right; omega

lemma hIn_d0_eq4 (h : ℕ) :
    (if hClass4 h == 0 then 1 else if hClass4 h == 1 then 2 else hClass4 h % 2) =
    (if h < 2 then (if h = 0 then 1 else 2) else h % 2) := by
  unfold hClass4; simp only [beq_iff_eq]; split_ifs <;> omega

lemma hIn_d0_eq8 (h : ℕ) :
    (if hClass8 h == 0 then 1 else if hClass8 h == 1 then 2 else hClass8 h % 2) =
    (if h < 2 then (if h = 0 then 1 else 2) else h % 2) := by
  unfold hClass8; simp only [beq_iff_eq]; split_ifs <;> omega

lemma lClass9_eq0_iff (L : List Bool) : lClass9 L = 0 ↔ L = [] := by
  cases L <;> simp [lClass9]

lemma lClass9_pop (b : Bool) (L : List Bool) :
    let lc := lClass9 (b :: L)
    lc ≠ 0 ∧ (lc - 1) / 4 = b.toNat ∧ (lc - 1) % 4 = lClass4 L ∧
    (lClass4 L = 0 → lClass9 L = 0) ∧
    (lClass4 L = 1 → lClass9 L = 1 ∨ lClass9 L = 2) ∧
    (lClass4 L = 2 → lClass9 L = 5 ∨ lClass9 L = 7) ∧
    (lClass4 L = 3 → lClass9 L = 3 ∨ lClass9 L = 4 ∨ lClass9 L = 6 ∨ lClass9 L = 8) := by
  have hlt := lClass4_lt4 L
  simp only [lClass9]
  refine ⟨by omega, by cases b <;> simp <;> omega, by cases b <;> simp <;> omega, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [lClass4_eq0_iff] at h0; subst h0; rfl
  · intro h1
    cases L with
    | nil => simp [lClass4] at h1
    | cons x xs =>
      have ⟨hx, hxs⟩ := (lClass4_pop x xs).1 h1
      subst hx; simp only [Bool.toNat_false, mul_zero, add_zero]; omega
  · intro h2
    cases L with
    | nil => simp [lClass4] at h2
    | cons x xs =>
      have ⟨hx, hxs⟩ := (lClass4_pop x xs).2.1 h2
      subst hx; simp only [Bool.toNat_true, mul_one]; omega
  · intro h3
    cases L with
    | nil => simp [lClass4] at h3
    | cons x xs =>
      rcases (lClass4_pop x xs).2.2 h3 with ⟨hx, hxs⟩ | ⟨hx, hxs⟩
      · subst hx; simp only [Bool.toNat_false, mul_zero, add_zero]; omega
      · subst hx; simp only [Bool.toNat_true, mul_one]; omega

lemma lClass39_eq0_iff (L : List Bool) : lClass39 L = 0 ↔ L = [] := by
  match L with
  | [] => simp [lClass39]
  | [_] => simp [lClass39]
  | [_, _] => simp [lClass39]
  | _ :: _ :: _ :: _ => simp [lClass39]

lemma lClass39_pop (b : Bool) (L : List Bool) :
    let lc := lClass39 (b :: L)
    lc ≠ 0 ∧
    (lc ≤ 2 → lc - 1 = b.toNat ∧ lClass39 L = 0) ∧
    (¬ lc ≤ 2 → lc ≤ 6 → (lc - 3) / 2 = b.toNat ∧ lClass39 L = 1 + (lc - 3) % 2) ∧
    (¬ lc ≤ 6 →
      let y := lc - 7; let t1 := y / 16; let t2 := (y / 8) % 2; let mid := (y / 2) % 4; let bot := y % 2
      t1 = b.toNat ∧
      (mid = 0 → lClass39 L = 3 + t2 * 2 + bot) ∧
      (mid = 1 → lClass39 L = 7 + t2 * 16 + bot ∨ lClass39 L = 7 + t2 * 16 + 2 + bot) ∧
      (mid = 2 → lClass39 L = 7 + t2 * 16 + 8 + bot ∨ lClass39 L = 7 + t2 * 16 + 12 + bot) ∧
      (mid = 3 → lClass39 L = 7 + t2 * 16 + 4 + bot ∨ lClass39 L = 7 + t2 * 16 + 6 + bot ∨
                 lClass39 L = 7 + t2 * 16 + 10 + bot ∨ lClass39 L = 7 + t2 * 16 + 14 + bot)) := by
  match L with
  | [] =>
    cases b <;> simp [lClass39]
  | [b2] =>
    cases b <;> cases b2 <;> simp [lClass39]
  | [b2, b3] =>
    cases b <;> cases b2 <;> cases b3 <;> simp [lClass39, splitLast, lClass4]
  | b2 :: b3 :: b4 :: rest =>
    simp only [lClass39, splitLast]
    set p := splitLast b4 rest
    have hlt := lClass4_lt4 (b3 :: p.1)
    have hlt2 := lClass4_lt4 p.1
    have hnz : lClass4 (b3 :: p.1) ≠ 0 := by intro h0; rw [lClass4_eq0_iff] at h0; cases h0
    have hpop := lClass4_pop b3 p.1
    have hbig : ¬ (7 + b.toNat * 16 + b2.toNat * 8 + lClass4 (b3 :: p.1) * 2 + p.2.toNat ≤ 6) := by omega
    refine ⟨by omega, fun h => by omega, fun _ h => by omega, fun _ => ?_⟩
    have hy : 7 + b.toNat * 16 + b2.toNat * 8 + lClass4 (b3 :: p.1) * 2 + p.2.toNat - 7 =
        b.toNat * 16 + b2.toNat * 8 + lClass4 (b3 :: p.1) * 2 + p.2.toNat := by omega
    have ht1 : (b.toNat * 16 + b2.toNat * 8 + lClass4 (b3 :: p.1) * 2 + p.2.toNat) / 16 = b.toNat := by
      cases b <;> cases b2 <;> cases p.2 <;> simp <;> omega
    have ht2 : (b.toNat * 16 + b2.toNat * 8 + lClass4 (b3 :: p.1) * 2 + p.2.toNat) / 8 % 2 = b2.toNat := by
      cases b <;> cases b2 <;> cases p.2 <;> simp <;> omega
    have hmid : (b.toNat * 16 + b2.toNat * 8 + lClass4 (b3 :: p.1) * 2 + p.2.toNat) / 2 % 4 = lClass4 (b3 :: p.1) := by
      cases b <;> cases b2 <;> cases p.2 <;> simp <;> omega
    have hbot : (b.toNat * 16 + b2.toNat * 8 + lClass4 (b3 :: p.1) * 2 + p.2.toNat) % 2 = p.2.toNat := by
      cases b <;> cases b2 <;> cases p.2 <;> simp <;> omega
    rw [hy, ht1, ht2, hmid, hbot]
    refine ⟨rfl, fun h0 => False.elim (hnz h0), ?_, ?_, ?_⟩
    · intro h1
      have ⟨hb3, hp1⟩ := hpop.1 h1; subst hb3
      simp only [Bool.toNat_false, zero_mul, add_zero]
      rcases hp1 with h | h <;> simp [h]
    · intro h2
      have ⟨hb3, hp1⟩ := hpop.2.1 h2; subst hb3
      simp only [Bool.toNat_true, one_mul]
      rcases hp1 with h | h <;> simp [h]
    · intro h3
      rcases hpop.2.2 h3 with ⟨hb3, hp1⟩ | ⟨hb3, hp1⟩
      · subst hb3; simp only [Bool.toNat_false, zero_mul, add_zero]
        rcases hp1 with h | h <;> simp [h]
      · subst hb3; simp only [Bool.toNat_true, one_mul]
        rcases hp1 with h | h <;> simp [h]

/-! ### Checker 1: `checkNever32` (248 rules) -/

def checkNever32State (dB0 dB1 dA0 dA1 m0 m1 s : ℕ) : Bool :=
  if !bit32 m0 m1 s then true else
  let sb := 16 ≤ s; let lc := (s / 4) % 4; let hc := s % 4
  let d := if sb then (if hc % 2 == 0 then dB0 else dB1) else (if hc % 2 == 0 then dA0 else dA1)
  let nb := if 4 ≤ d then 16 else 0
  let w := if 2 ≤ d % 4 then 1 else 0
  if d % 2 == 1 then
    if lc == 0 then false
    else if lc == 1 then
      let nh := hOut4N hc w 0
      bit32 m0 m1 (nb + nh) && bit32 m0 m1 (nb + 4 + nh)
    else if lc == 2 then
      let nh := hOut4N hc w 1
      bit32 m0 m1 (nb + nh) && bit32 m0 m1 (nb + 8 + nh)
    else
      let nh0 := hOut4N hc w 0; let nh1 := hOut4N hc w 1
      bit32 m0 m1 (nb + 8 + nh0) && bit32 m0 m1 (nb + 12 + nh0) &&
      bit32 m0 m1 (nb + 4 + nh1) && bit32 m0 m1 (nb + 12 + nh1)
  else
    let nlc := if lc == 0 then (if w == 1 then 2 else 1) else if lc == 1 then (if w == 1 then 3 else 1) else if lc == 2 then (if w == 1 then 2 else 3) else 3
    if hc < 2 then bit32 m0 m1 (nb + nlc * 4)
    else bit32 m0 m1 (nb + nlc * 4 + 1) && bit32 m0 m1 (nb + nlc * 4 + 2) && bit32 m0 m1 (nb + nlc * 4 + 3)

def checkNever32Loop (dB0 dB1 dA0 dA1 m0 m1 : ℕ) : ℕ → Bool
  | 0 => true
  | s + 1 => checkNever32State dB0 dB1 dA0 dA1 m0 m1 s && checkNever32Loop dB0 dB1 dA0 dA1 m0 m1 s

def checkNever32 (p : ℕ × ℕ × ℕ) : Bool :=
  let (rule, m0, m1) := p
  let dB0 := rule % 8; let dB1 := (rule / 8) % 8; let dA0 := (rule / 64) % 8; let dA1 := (rule / 512) % 8
  bit32 m0 m1 0 && bit32 m0 m1 1 && bit32 m0 m1 2 && bit32 m0 m1 3 &&
  checkNever32Loop dB0 dB1 dA0 dA1 m0 m1 32

lemma checkNever32Loop_sound {dB0 dB1 dA0 dA1 m0 m1 : ℕ} :
    ∀ k, checkNever32Loop dB0 dB1 dA0 dA1 m0 m1 k = true →
      ∀ s < k, checkNever32State dB0 dB1 dA0 dA1 m0 m1 s = true := by
  intro k
  induction k with
  | zero => intro _ _ hs; omega
  | succ k' ih =>
    intro h s hs
    simp only [checkNever32Loop, Bool.and_eq_true] at h
    by_cases heq : s = k'
    · subst heq; exact h.1
    · exact ih h.2 s (by omega)

lemma α32_parts (c : Config) :
    α32 c < 32 ∧
    (16 ≤ α32 c ↔ c.stateB = true) ∧
    (α32 c / 4) % 4 = lClass4 c.lower ∧
    α32 c % 4 = hClass4 c.high := by
  have h1 := lClass4_lt4 c.lower
  have h2 := hClass4_lt4 c.high
  unfold α32
  cases c.stateB <;> simp <;> omega

lemma checkNever32_sound {rule m0 m1 : ℕ} (hchk : checkNever32 (rule, m0, m1) = true)
    {input k : ℕ} (hrun : Runs rule ⟨false, [], input⟩ k none) : False := by
  simp only [checkNever32, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hloop⟩ := hchk
  refine Runs.never_halts (fun c => bit32 m0 m1 (α32 c) = true) ?_ ?_ hrun
  · intro c hc
    have ⟨hlt, hsb, hlc, hhc⟩ := α32_parts c
    have hst := checkNever32Loop_sound 32 hloop (α32 c) hlt
    unfold checkNever32State at hst
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
    have hsb' : decide (16 ≤ α32 c) = c.stateB := by
      cases hs : c.stateB <;> simp [hs] at hsb ⊢ <;> omega
    have hmod2 : α32 c % 4 % 2 = c.high % 2 := by rw [hhc, hClass4_mod2]
    have hd : (if 16 ≤ α32 c then (if α32 c % 4 % 2 == 0 then rule % 8 else rule / 8 % 8)
               else (if α32 c % 4 % 2 == 0 then rule / 64 % 8 else rule / 512 % 8)) =
               trDigit rule c.stateB (c.high % 2) := by
      rw [trDigit_eq_predec rule c.stateB (c.high % 2) (Nat.mod_lt _ (by norm_num)), hmod2]
      cases hs : c.stateB <;> simp [hs] at hsb ⊢ <;> omega
    simp only [hlc, hhc] at hst
    have hd' : (if 16 ≤ α32 c then (if hClass4 c.high % 2 == 0 then rule % 8 else rule / 8 % 8)
                else (if hClass4 c.high % 2 == 0 then rule / 64 % 8 else rule / 512 % 8)) =
                trDigit rule c.stateB (c.high % 2) := by rwa [← hhc]
    have hnb : (if 4 ≤ trDigit rule c.stateB (c.high % 2) then 16 else 0) =
               (if trStateB rule c.stateB (c.high % 2) then 16 else 0) :=
      (trStateB_if_eq rule c.stateB (c.high % 2) 16).symm
    have hw : (if 2 ≤ trDigit rule c.stateB (c.high % 2) % 4 then 1 else 0) =
              (trWrite rule c.stateB (c.high % 2)).toNat :=
      (trWrite_toNat_eq rule c.stateB (c.high % 2)).symm
    rw [step_eq_if]
    by_cases hout : trOut rule c.stateB (c.high % 2) = true
    · have hd1 : (trDigit rule c.stateB (c.high % 2) % 2 == 1) = true := by
        unfold trOut at hout; simpa using hout
      rw [if_pos hout]
      simp only [hd', hd1, ↓reduceIte, hnb, hw] at hst
      cases hL : c.lower with
      | nil =>
        rw [hL] at hst; simp [lClass4] at hst
      | cons b L =>
        refine ⟨⟨trStateB rule c.stateB (c.high % 2), L,
          2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat⟩, rfl, ?_⟩
        rw [hL] at hst
        have hpop := lClass4_pop b L
        have hnz : lClass4 (b :: L) ≠ 0 := by intro h0; rw [lClass4_eq0_iff] at h0; cases h0
        have hltL := lClass4_lt4 (b :: L)
        have hnh := (hOut_deltas c.high (trWrite rule c.stateB (c.high % 2)) b).1
        have hnhN : hOut4N (hClass4 c.high) (trWrite rule c.stateB (c.high % 2)).toNat b.toNat =
            hClass4 (2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat) := by
          simpa [hOut4N, hOut4] using hnh
        have hαd : α32 ⟨trStateB rule c.stateB (c.high % 2), L,
            2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat⟩ =
            (if trStateB rule c.stateB (c.high % 2) then 16 else 0) + lClass4 L * 4 +
            hClass4 (2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat) := rfl
        rw [hαd, ← hnhN]
        have hlc_cases : lClass4 (b :: L) = 0 ∨ lClass4 (b :: L) = 1 ∨ lClass4 (b :: L) = 2 ∨ lClass4 (b :: L) = 3 := by omega
        rcases hlc_cases with hlc_v | hlc_v | hlc_v | hlc_v
        · exact False.elim (hnz hlc_v)
        · have ⟨hb, hL'⟩ := hpop.1 hlc_v; subst hb
          simp only [hlc_v, Bool.toNat_false, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst ⊢
          rcases hL' with h | h
          · rw [h]; simpa using hst.1
          · rw [h]; simpa using hst.2
        · have ⟨hb, hL'⟩ := hpop.2.1 hlc_v; subst hb
          simp only [hlc_v, Bool.toNat_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst ⊢
          rcases hL' with h | h
          · rw [h]; simpa using hst.1
          · rw [h]; simpa using hst.2
        · simp only [hlc_v, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
          rcases hpop.2.2 hlc_v with ⟨hb, hL'⟩ | ⟨hb, hL'⟩
          · subst hb; simp only [Bool.toNat_false]
            rcases hL' with h | h
            · rw [h]; simpa using hst.1.1.1
            · rw [h]; simpa using hst.1.1.2
          · subst hb; simp only [Bool.toNat_true]
            rcases hL' with h | h
            · rw [h]; simpa using hst.1.2
            · rw [h]; simpa using hst.2
    · have hd0 : (trDigit rule c.stateB (c.high % 2) % 2 == 1) = false := by
        unfold trOut at hout; simp at hout ⊢; omega
      rw [if_neg hout]
      simp only [hd', hd0, Bool.false_eq_true, ↓reduceIte, hnb, hw] at hst
      refine ⟨_, rfl, ?_⟩
      unfold α32; simp only [lClass4_push]
      have hdiv := hClass4_div2 c.high
      by_cases hhlt : hClass4 c.high < 2
      · simp only [hhlt, ↓reduceIte] at hst
        rw [hdiv.1 hhlt, add_zero]; exact hst
      · simp only [hhlt, ↓reduceIte, Bool.and_eq_true] at hst
        rcases hdiv.2 hhlt with h1 | h2 | h3
        · rw [h1]; exact hst.1.1
        · rw [h2]; exact hst.1.2
        · rw [h3]; exact hst.2
  · unfold α32; simp only [Bool.false_eq_true, ↓reduceIte, lClass4, List.isEmpty_nil, zero_mul, zero_add]
    have := hClass4_lt4 input
    interval_cases hClass4 input <;> assumption

/-! ### Generic Potential Soundness + Checkers 2, 3, 4 (`checkPot32`, `checkPot144`, `checkPot624`) -/

lemma potOf_ge_cs (ws : List (ℕ × ℕ × ℕ × ℕ)) (code : ℕ) (c : Config) :
    (code - 2) / 8 ≤ potOf ws code c := by
  unfold potOf; dsimp only; omega

lemma checkPot_generic_sound {rule : ℕ} {α : Config → ℕ} {getCode : ℕ → ℕ}
    {ok5 : Bool} {ws : List (ℕ × ℕ × ℕ × ℕ)}
    (hstep : ∀ c, getCode (α c) ≠ 0 →
      (step rule c = none → getCode (α c) ≠ 1 ∧ 1 ≤ potOf ws (getCode (α c)) c) ∧
      (∀ d, step rule c = some d →
        getCode (α d) ≠ 0 ∧
        (getCode (α c) = 1 → getCode (α d) = 1) ∧
        (getCode (α c) ≠ 1 → getCode (α d) ≠ 1 →
          potOf ws (getCode (α d)) d + 1 ≤ potOf ws (getCode (α c)) c)))
    (hinit : ∀ input, checkInitCode ok5 ws (getCode (α ⟨false, [], input⟩)) = true)
    (hsmall : ok5 = true → checkSmall4Pot rule α getCode ws = true)
    {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs rule ⟨false, [], input⟩ k none) : k ≤ bound n := by
  have hD_step : ∀ c, getCode (α c) = 1 → ∃ d, step rule c = some d ∧ getCode (α d) = 1 := by
    intro c hc1
    have hnz : getCode (α c) ≠ 0 := by omega
    cases hs : step rule c with
    | none => exact False.elim (((hstep c hnz).1 hs).1 hc1)
    | some d => exact ⟨d, rfl, ((hstep c hnz).2 d hs).2.1 hc1⟩
  have hD : ∀ c, getCode (α c) = 1 → ∀ t, ¬ Runs rule c t none :=
    fun c hc1 t hr => Runs.never_halts (fun x => getCode (α x) = 1) hD_step hc1 hr
  have hPot : ∀ c, getCode (α c) ≠ 0 → ∀ t, Runs rule c t none → t ≤ potOf ws (getCode (α c)) c := by
    intro c hnz t hr
    refine Runs.potential (fun x => getCode (α x) ≠ 0) (fun x => getCode (α x) = 1)
      (fun x => potOf ws (getCode (α x)) x) hD_step ?_ hnz hr
    intro x hx hnot1
    refine ⟨fun hnone => ((hstep x hx).1 hnone).2, fun d hd => ?_⟩
    obtain ⟨hdnz, _, hdec⟩ := (hstep x hx).2 d hd
    refine ⟨hdnz, ?_⟩
    by_cases hd1 : getCode (α d) = 1
    · exact Or.inl hd1
    · exact Or.inr (hdec hnot1 hd1)
  by_cases h5 : ok5 = true ∧ n < 5
  · exact checkSmall4Pot_sound hD hPot (hsmall h5.1) hn h5.2 hf hrun
  · have hge5 : ok5 = true → 5 ≤ n := by intro hok; by_contra h; exact h5 ⟨hok, by omega⟩
    obtain ⟨hnz, hle⟩ := checkInitCode_sound hn hge5 hf (hinit input)
    by_cases h1 : getCode (α ⟨false, [], input⟩) = 1
    · exact False.elim (hD _ h1 k hrun)
    · exact (hPot _ hnz k hrun).trans (hle h1)

/-! ### Checker 2: `checkPot32` (925 rules) -/

def checkPot32State (dB0 dB1 dA0 dA1 : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ)) (c0 c1 s : ℕ) : Bool :=
  let code := get32Code c0 c1 s
  if code == 0 then true else
  let sb := 16 ≤ s; let lc := (s / 4) % 4; let hc := s % 4
  let d := if sb then (if hc % 2 == 0 then dB0 else dB1) else (if hc % 2 == 0 then dA0 else dA1)
  let nb := if 4 ≤ d then 16 else 0
  let w := if 2 ≤ d % 4 then 1 else 0
  if d % 2 == 1 then
    if lc == 0 then (code ≠ 1) && (1 ≤ (code - 2) / 8)
    else if lc == 1 then
      let (nhc, d0, d1) := hOut4 hc w 0
      checkEdge ws code (get32Code c0 c1 (nb + nhc)) d0 d1 0 1 &&
      checkEdge ws code (get32Code c0 c1 (nb + 4 + nhc)) d0 d1 0 1
    else if lc == 2 then
      let (nhc, d0, d1) := hOut4 hc w 1
      checkEdge ws code (get32Code c0 c1 (nb + nhc)) d0 d1 1 0 &&
      checkEdge ws code (get32Code c0 c1 (nb + 8 + nhc)) d0 d1 1 0
    else
      let (nh0, d00, d01) := hOut4 hc w 0; let (nh1, d10, d11) := hOut4 hc w 1
      checkEdge ws code (get32Code c0 c1 (nb + 8 + nh0)) d00 d01 0 1 &&
      checkEdge ws code (get32Code c0 c1 (nb + 12 + nh0)) d00 d01 0 1 &&
      checkEdge ws code (get32Code c0 c1 (nb + 4 + nh1)) d10 d11 1 0 &&
      checkEdge ws code (get32Code c0 c1 (nb + 12 + nh1)) d10 d11 1 0
  else
    let nlc := if lc == 0 then (if w == 1 then 2 else 1) else if lc == 1 then (if w == 1 then 3 else 1) else if lc == 2 then (if w == 1 then 2 else 3) else 3
    let d0 := if hc == 0 then 1 else if hc == 1 then 2 else hc % 2
    let d1 := 1 - hc % 2; let d2 := 1 + (1 - w); let d3 := 1 + w
    if hc < 2 then checkEdge ws code (get32Code c0 c1 (nb + nlc * 4)) d0 d1 d2 d3
    else
      checkEdge ws code (get32Code c0 c1 (nb + nlc * 4 + 1)) d0 d1 d2 d3 &&
      checkEdge ws code (get32Code c0 c1 (nb + nlc * 4 + 2)) d0 d1 d2 d3 &&
      checkEdge ws code (get32Code c0 c1 (nb + nlc * 4 + 3)) d0 d1 d2 d3

def checkPot32Loop (dB0 dB1 dA0 dA1 : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ)) (c0 c1 : ℕ) : ℕ → Bool
  | 0 => true
  | s + 1 => checkPot32State dB0 dB1 dA0 dA1 ws c0 c1 s && checkPot32Loop dB0 dB1 dA0 dA1 ws c0 c1 s

def checkPot32 (p : ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) : Bool :=
  let (rule, ok5, ws, c0, c1) := p
  let dB0 := rule % 8; let dB1 := (rule / 8) % 8; let dA0 := (rule / 64) % 8; let dA1 := (rule / 512) % 8
  checkWsMono ws &&
  checkInitCode ok5 ws (get32Code c0 c1 0) && checkInitCode ok5 ws (get32Code c0 c1 1) &&
  checkInitCode ok5 ws (get32Code c0 c1 2) && checkInitCode ok5 ws (get32Code c0 c1 3) &&
  checkPot32Loop dB0 dB1 dA0 dA1 ws c0 c1 32 &&
  (if ok5 then checkSmall4Pot rule α32 (get32Code c0 c1) ws else true)

lemma checkPot32Loop_sound {dB0 dB1 dA0 dA1 : ℕ} {ws : List (ℕ × ℕ × ℕ × ℕ)} {c0 c1 : ℕ} :
    ∀ k, checkPot32Loop dB0 dB1 dA0 dA1 ws c0 c1 k = true →
      ∀ s < k, checkPot32State dB0 dB1 dA0 dA1 ws c0 c1 s = true := by
  intro k
  induction k with
  | zero => intro _ _ hs; omega
  | succ k' ih =>
    intro h s hs
    simp only [checkPot32Loop, Bool.and_eq_true] at h
    by_cases heq : s = k'
    · subst heq; exact h.1
    · exact ih h.2 s (by omega)

lemma checkPot32_sound {rule : ℕ} {ok5 : Bool} {ws : List (ℕ × ℕ × ℕ × ℕ)} {c0 c1 : ℕ}
    (hchk : checkPot32 (rule, ok5, ws, c0, c1) = true)
    {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs rule ⟨false, [], input⟩ k none) : k ≤ bound n := by
  simp only [checkPot32, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hmono, hi0⟩, hi1⟩, hi2⟩, hi3⟩, hloop⟩, hsmall⟩ := hchk
  refine checkPot_generic_sound (α := α32) (getCode := get32Code c0 c1) (ok5 := ok5) (ws := ws) ?_ ?_ ?_ hn hf hrun
  · intro c hnz
    have ⟨hlt, hsb, hlc, hhc⟩ := α32_parts c
    have hst := checkPot32Loop_sound 32 hloop (α32 c) hlt
    unfold checkPot32State at hst
    have hnzb : (get32Code c0 c1 (α32 c) == 0) = false := beq_false_of_ne hnz
    simp only [hnzb, Bool.false_eq_true, ↓reduceIte] at hst
    have hmod2 : α32 c % 4 % 2 = c.high % 2 := by rw [hhc, hClass4_mod2]
    have hd : (if 16 ≤ α32 c then (if α32 c % 4 % 2 == 0 then rule % 8 else rule / 8 % 8)
               else (if α32 c % 4 % 2 == 0 then rule / 64 % 8 else rule / 512 % 8)) =
               trDigit rule c.stateB (c.high % 2) := by
      rw [trDigit_eq_predec rule c.stateB (c.high % 2) (Nat.mod_lt _ (by norm_num)), hmod2]
      cases hs : c.stateB <;> simp [hs] at hsb ⊢ <;> omega
    simp only [hlc, hhc] at hst
    have hd' : (if 16 ≤ α32 c then (if hClass4 c.high % 2 == 0 then rule % 8 else rule / 8 % 8)
                else (if hClass4 c.high % 2 == 0 then rule / 64 % 8 else rule / 512 % 8)) =
                trDigit rule c.stateB (c.high % 2) := by rwa [← hhc]
    have hnb : (if 4 ≤ trDigit rule c.stateB (c.high % 2) then 16 else 0) =
               (if trStateB rule c.stateB (c.high % 2) then 16 else 0) :=
      (trStateB_if_eq rule c.stateB (c.high % 2) 16).symm
    have hw : (if 2 ≤ trDigit rule c.stateB (c.high % 2) % 4 then 1 else 0) =
              (trWrite rule c.stateB (c.high % 2)).toNat :=
      (trWrite_toNat_eq rule c.stateB (c.high % 2)).symm
    by_cases hout : trOut rule c.stateB (c.high % 2) = true
    · have hd1 : (trDigit rule c.stateB (c.high % 2) % 2 == 1) = true := by
        unfold trOut at hout; simpa using hout
      simp only [hd', hd1, ↓reduceIte, hnb, hw] at hst
      cases hL : c.lower with
      | nil =>
        have hstep_none : step rule c = none := by rw [step_eq_if, hout, hL]; rfl
        rw [hL] at hst; simp only [lClass4, List.isEmpty_nil, ↓reduceIte, beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
        refine ⟨fun _ => ⟨hst.1, (potOf_ge_cs ws _ c).trans' hst.2⟩, fun d hd_eq => by rw [hstep_none] at hd_eq; cases hd_eq⟩
      | cons b L =>
        have hstep_some : step rule c = some ⟨trStateB rule c.stateB (c.high % 2), L,
            2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat⟩ := by
          rw [step_eq_if, hout, hL]; rfl
        refine ⟨(fun hn => by rw [hstep_some] at hn; cases hn), fun d hd_eq => ?_⟩
        rw [hstep_some] at hd_eq; injection hd_eq with hd_eq; subst hd_eq
        rw [hL] at hst
        have hpop := lClass4_pop b L
        have hnzL : lClass4 (b :: L) ≠ 0 := by intro h0; rw [lClass4_eq0_iff] at h0; cases h0
        have hltL := lClass4_lt4 (b :: L)
        have ⟨hnh, _, hd0, hd1', _⟩ := hOut_deltas c.high (trWrite rule c.stateB (c.high % 2)) b
        have ⟨hd2, hd3⟩ := lOut_deltas L b
        have hedge : checkEdge ws (get32Code c0 c1 (α32 c))
            (get32Code c0 c1 (α32 ⟨trStateB rule c.stateB (c.high % 2), L,
              2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat⟩))
            (hOut4 (hClass4 c.high) (trWrite rule c.stateB (c.high % 2)).toNat b.toNat).2.1
            (hOut4 (hClass4 c.high) (trWrite rule c.stateB (c.high % 2)).toNat b.toNat).2.2
            b.toNat (1 - b.toNat) = true := by
          have hαd : α32 ⟨trStateB rule c.stateB (c.high % 2), L,
              2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat⟩ =
              (if trStateB rule c.stateB (c.high % 2) then 16 else 0) + lClass4 L * 4 +
              hClass4 (2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat) := rfl
          rw [hαd, ← hnh]
          have hlc_cases : lClass4 (b :: L) = 0 ∨ lClass4 (b :: L) = 1 ∨ lClass4 (b :: L) = 2 ∨ lClass4 (b :: L) = 3 := by omega
          rcases hlc_cases with hlc_v | hlc_v | hlc_v | hlc_v
          · exact False.elim (hnzL hlc_v)
          · have ⟨hb, hL'⟩ := hpop.1 hlc_v; subst hb
            simp only [hlc_v, Bool.toNat_false, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst ⊢
            rcases hL' with h | h
            · rw [h]; simpa using hst.1
            · rw [h]; simpa using hst.2
          · have ⟨hb, hL'⟩ := hpop.2.1 hlc_v; subst hb
            simp only [hlc_v, Bool.toNat_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst ⊢
            rcases hL' with h | h
            · rw [h]; simpa using hst.1
            · rw [h]; simpa using hst.2
          · simp only [hlc_v, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
            rcases hpop.2.2 hlc_v with ⟨hb, hL'⟩ | ⟨hb, hL'⟩
            · subst hb; simp only [Bool.toNat_false]
              rcases hL' with h | h
              · rw [h]; simpa using hst.1.1.1
              · rw [h]; simpa using hst.1.1.2
            · subst hb; simp only [Bool.toNat_true]
              rcases hL' with h | h
              · rw [h]; simpa using hst.1.2
              · rw [h]; simpa using hst.2
        rw [← hL] at hd2 hd3
        exact checkEdge_sound hmono hedge hd0 hd1' hd2 hd3
    · have hd0b : (trDigit rule c.stateB (c.high % 2) % 2 == 1) = false := by
        unfold trOut at hout; simp at hout ⊢; omega
      simp only [hd', hd0b, Bool.false_eq_true, ↓reduceIte, hnb, hw] at hst
      have hstep_some : step rule c = some ⟨trStateB rule c.stateB (c.high % 2),
          trWrite rule c.stateB (c.high % 2) :: c.lower, c.high / 2⟩ := by
        rw [step_eq_if, if_neg hout]
      refine ⟨(fun hn => by rw [hstep_some] at hn; cases hn), fun d hd_eq => ?_⟩
      rw [hstep_some] at hd_eq; injection hd_eq with hd_eq; subst hd_eq
      have ⟨hd0, hd1'⟩ := hIn_deltas c.high
      have ⟨hd2, hd3⟩ := lIn_deltas c.lower (trWrite rule c.stateB (c.high % 2))
      have hd0eq := hIn_d0_eq4 c.high
      have hdiv := hClass4_div2 c.high
      have hedge : checkEdge ws (get32Code c0 c1 (α32 c))
          (get32Code c0 c1 (α32 ⟨trStateB rule c.stateB (c.high % 2),
            trWrite rule c.stateB (c.high % 2) :: c.lower, c.high / 2⟩))
          (if c.high < 2 then (if c.high = 0 then 1 else 2) else c.high % 2)
          (1 - c.high % 2)
          (1 + (1 - (trWrite rule c.stateB (c.high % 2)).toNat))
          (1 + (trWrite rule c.stateB (c.high % 2)).toNat) = true := by
        have hαd : α32 ⟨trStateB rule c.stateB (c.high % 2),
            trWrite rule c.stateB (c.high % 2) :: c.lower, c.high / 2⟩ =
            (if trStateB rule c.stateB (c.high % 2) then 16 else 0) +
            lClass4 (trWrite rule c.stateB (c.high % 2) :: c.lower) * 4 + hClass4 (c.high / 2) := rfl
        rw [hαd, lClass4_push]
        rw [hd0eq, hClass4_mod2 c.high] at hst
        by_cases hhlt : hClass4 c.high < 2
        · simp only [hhlt, ↓reduceIte] at hst
          rw [hdiv.1 hhlt, add_zero]; exact hst
        · simp only [hhlt, ↓reduceIte, Bool.and_eq_true] at hst
          rcases hdiv.2 hhlt with h1 | h2 | h3
          · rw [h1]; exact hst.1.1
          · rw [h2]; exact hst.1.2
          · rw [h3]; exact hst.2
      exact checkEdge_sound hmono hedge hd0 hd1' hd2 hd3
  · intro input
    unfold α32; simp only [Bool.false_eq_true, ↓reduceIte, lClass4, List.isEmpty_nil, zero_mul, zero_add]
    have := hClass4_lt4 input
    interval_cases hClass4 input <;> assumption
  · intro hok; simpa [hok] using hsmall

/-! ### Checker 3: `checkPot144` (266 rules) -/

def checkState144 (dB0 dB1 dA0 dA1 : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ)) (t : CTree) (s code : ℕ) : Bool :=
  let sb := 72 ≤ s; let lc := (s / 8) % 9; let hc := s % 8
  let d := if sb then (if hc % 2 == 0 then dB0 else dB1) else (if hc % 2 == 0 then dA0 else dA1)
  let nb := if 4 ≤ d then 72 else 0
  let w := if 2 ≤ d % 4 then 1 else 0
  if d % 2 == 1 then
    if lc == 0 then (code ≠ 1) && (1 ≤ (code - 2) / 8)
    else
      let b := (lc - 1) / 4; let tail := (lc - 1) % 4
      let (nhc, d0, d1) := hOut8 hc w b
      let d2 := b; let d3 := 1 - b
      if tail == 0 then checkEdge ws code (t.get 16 (nb + nhc)) d0 d1 d2 d3
      else if tail == 1 then
        checkEdge ws code (t.get 16 (nb + 8 + nhc)) d0 d1 d2 d3 &&
        checkEdge ws code (t.get 16 (nb + 16 + nhc)) d0 d1 d2 d3
      else if tail == 2 then
        checkEdge ws code (t.get 16 (nb + 40 + nhc)) d0 d1 d2 d3 &&
        checkEdge ws code (t.get 16 (nb + 56 + nhc)) d0 d1 d2 d3
      else
        checkEdge ws code (t.get 16 (nb + 24 + nhc)) d0 d1 d2 d3 &&
        checkEdge ws code (t.get 16 (nb + 32 + nhc)) d0 d1 d2 d3 &&
        checkEdge ws code (t.get 16 (nb + 48 + nhc)) d0 d1 d2 d3 &&
        checkEdge ws code (t.get 16 (nb + 64 + nhc)) d0 d1 d2 d3
  else
    let nlc := if lc == 0 then 1 + 4 * w else
      let b := (lc - 1) / 4; let tail := (lc - 1) % 4
      let nt := if tail == 0 then (if b == 1 then 2 else 1) else if tail == 1 then (if b == 1 then 3 else 1) else if tail == 2 then (if b == 1 then 2 else 3) else 3
      1 + 4 * w + nt
    let d0 := if hc == 0 then 1 else if hc == 1 then 2 else hc % 2
    let d1 := 1 - hc % 2; let d2 := 1 + (1 - w); let d3 := 1 + w
    if hc < 2 then checkEdge ws code (t.get 16 (nb + nlc * 8)) d0 d1 d2 d3
    else if hc < 4 then checkEdge ws code (t.get 16 (nb + nlc * 8 + 1)) d0 d1 d2 d3
    else
      let q := (hc - 4) / 2
      checkEdge ws code (t.get 16 (nb + nlc * 8 + 2 + q)) d0 d1 d2 d3 &&
      checkEdge ws code (t.get 16 (nb + nlc * 8 + 4 + q)) d0 d1 d2 d3 &&
      checkEdge ws code (t.get 16 (nb + nlc * 8 + 6 + q)) d0 d1 d2 d3

def checkPot144 (p : ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) : Bool :=
  let (rule, ok5, ws, t) := p
  let dB0 := rule % 8; let dB1 := (rule / 8) % 8; let dA0 := (rule / 64) % 8; let dA1 := (rule / 512) % 8
  checkWsMono ws &&
  checkInitCode ok5 ws (t.get 16 0) && checkInitCode ok5 ws (t.get 16 1) &&
  checkInitCode ok5 ws (t.get 16 2) && checkInitCode ok5 ws (t.get 16 3) &&
  checkInitCode ok5 ws (t.get 16 4) && checkInitCode ok5 ws (t.get 16 5) &&
  checkInitCode ok5 ws (t.get 16 6) && checkInitCode ok5 ws (t.get 16 7) &&
  t.allStates (checkState144 dB0 dB1 dA0 dA1 ws t) 0 16 &&
  (if ok5 then checkSmall4Pot rule α144 (t.get 16) ws else true)

lemma α144_parts (c : Config) :
    α144 c < 144 ∧
    (72 ≤ α144 c ↔ c.stateB = true) ∧
    (α144 c / 8) % 9 = lClass9 c.lower ∧
    α144 c % 8 = hClass8 c.high := by
  have h1 := lClass9_lt9 c.lower
  have h2 := hClass8_lt8 c.high
  unfold α144
  cases c.stateB <;> simp <;> omega

lemma checkPot144_sound {rule : ℕ} {ok5 : Bool} {ws : List (ℕ × ℕ × ℕ × ℕ)} {t : CTree}
    (hchk : checkPot144 (rule, ok5, ws, t) = true)
    {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs rule ⟨false, [], input⟩ k none) : k ≤ bound n := by
  simp only [checkPot144, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmono, hi0⟩, hi1⟩, hi2⟩, hi3⟩, hi4⟩, hi5⟩, hi6⟩, hi7⟩, hall⟩, hsmall⟩ := hchk
  refine checkPot_generic_sound (α := α144) (getCode := t.get 16) (ok5 := ok5) (ws := ws) ?_ ?_ ?_ hn hf hrun
  · intro c hnz
    have ⟨hlt, hsb, hlc, hhc⟩ := α144_parts c
    have hst := CTree.allStates_sound (by omega : α144 c < 16 * 16) hall hnz
    unfold checkState144 at hst
    have hmod2 : α144 c % 8 % 2 = c.high % 2 := by rw [hhc, hClass8_mod2]
    have hd : (if 72 ≤ α144 c then (if α144 c % 8 % 2 == 0 then rule % 8 else rule / 8 % 8)
               else (if α144 c % 8 % 2 == 0 then rule / 64 % 8 else rule / 512 % 8)) =
               trDigit rule c.stateB (c.high % 2) := by
      rw [trDigit_eq_predec rule c.stateB (c.high % 2) (Nat.mod_lt _ (by norm_num)), hmod2]
      cases hs : c.stateB <;> simp [hs] at hsb ⊢ <;> omega
    dsimp only at hst
    simp only [hlc, hhc] at hst
    have hd' : (if 72 ≤ α144 c then (if hClass8 c.high % 2 == 0 then rule % 8 else rule / 8 % 8)
                else (if hClass8 c.high % 2 == 0 then rule / 64 % 8 else rule / 512 % 8)) =
                trDigit rule c.stateB (c.high % 2) := by rwa [← hhc]
    have hnb : (if 4 ≤ trDigit rule c.stateB (c.high % 2) then 72 else 0) =
               (if trStateB rule c.stateB (c.high % 2) then 72 else 0) :=
      (trStateB_if_eq rule c.stateB (c.high % 2) 72).symm
    have hw : (if 2 ≤ trDigit rule c.stateB (c.high % 2) % 4 then 1 else 0) =
              (trWrite rule c.stateB (c.high % 2)).toNat :=
      (trWrite_toNat_eq rule c.stateB (c.high % 2)).symm
    by_cases hout : trOut rule c.stateB (c.high % 2) = true
    · have hd1 : (trDigit rule c.stateB (c.high % 2) % 2 == 1) = true := by
        unfold trOut at hout; simpa using hout
      simp only [hd', hd1, ↓reduceIte, hnb, hw] at hst
      cases hL : c.lower with
      | nil =>
        have hstep_none : step rule c = none := by rw [step_eq_if, hout, hL]; rfl
        rw [hL] at hst; simp only [lClass9, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst
        refine ⟨fun _ => ⟨hst.1, (potOf_ge_cs ws _ c).trans' hst.2⟩, fun d hd_eq => by rw [hstep_none] at hd_eq; cases hd_eq⟩
      | cons b L =>
        have hstep_some : step rule c = some ⟨trStateB rule c.stateB (c.high % 2), L,
            2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat⟩ := by
          rw [step_eq_if, hout, hL]; rfl
        refine ⟨(fun hn => by rw [hstep_some] at hn; cases hn), fun d hd_eq => ?_⟩
        rw [hstep_some] at hd_eq; injection hd_eq with hd_eq; subst hd_eq
        rw [hL] at hst
        obtain ⟨hnz9, hb_eq, ht_eq, hp0, hp1, hp2, hp3⟩ := lClass9_pop b L
        have hnz9b : (lClass9 (b :: L) == 0) = false := beq_false_of_ne hnz9
        simp only [hnz9b, Bool.false_eq_true, ↓reduceIte, hb_eq, ht_eq] at hst
        have ⟨_, hnh8, hd0, hd1', h84⟩ := hOut_deltas c.high (trWrite rule c.stateB (c.high % 2)) b
        have hd0' : deltaRel (hZeros c.high) (hZeros (2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat))
            (hOut8 (hClass8 c.high) (trWrite rule c.stateB (c.high % 2)).toNat b.toNat).2.1 := by rw [h84]; exact hd0
        have hd1'' : deltaRel (popc c.high) (popc (2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat))
            (hOut8 (hClass8 c.high) (trWrite rule c.stateB (c.high % 2)).toNat b.toNat).2.2 := by rw [h84]; exact hd1'
        have ⟨hd2, hd3⟩ := lOut_deltas L b
        have hedge : checkEdge ws (t.get 16 (α144 c))
            (t.get 16 (α144 ⟨trStateB rule c.stateB (c.high % 2), L,
              2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat⟩))
            (hOut8 (hClass8 c.high) (trWrite rule c.stateB (c.high % 2)).toNat b.toNat).2.1
            (hOut8 (hClass8 c.high) (trWrite rule c.stateB (c.high % 2)).toNat b.toNat).2.2
            b.toNat (1 - b.toNat) = true := by
          have hαd : α144 ⟨trStateB rule c.stateB (c.high % 2), L,
              2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat⟩ =
              (if trStateB rule c.stateB (c.high % 2) then 72 else 0) + lClass9 L * 8 +
              hClass8 (2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat) := rfl
          rw [hαd, ← hnh8]
          have hlt4 := lClass4_lt4 L
          have ht_cases : lClass4 L = 0 ∨ lClass4 L = 1 ∨ lClass4 L = 2 ∨ lClass4 L = 3 := by omega
          rcases ht_cases with ht | ht | ht | ht
          · simp only [ht, Nat.reduceBEq, ↓reduceIte] at hst
            rw [hp0 ht]; simpa using hst
          · simp only [ht, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
            rcases hp1 ht with h | h
            · rw [h]; exact hst.1
            · rw [h]; exact hst.2
          · simp only [ht, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
            rcases hp2 ht with h | h
            · rw [h]; exact hst.1
            · rw [h]; exact hst.2
          · simp only [ht, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
            rcases hp3 ht with h | h | h | h
            · rw [h]; exact hst.1.1.1
            · rw [h]; exact hst.1.1.2
            · rw [h]; exact hst.1.2
            · rw [h]; exact hst.2
        rw [← hL] at hd2 hd3
        exact checkEdge_sound hmono hedge hd0' hd1'' hd2 hd3
    · have hd0b : (trDigit rule c.stateB (c.high % 2) % 2 == 1) = false := by
        unfold trOut at hout; simp at hout ⊢; omega
      simp only [hd', hd0b, Bool.false_eq_true, ↓reduceIte, hnb, hw] at hst
      have hstep_some : step rule c = some ⟨trStateB rule c.stateB (c.high % 2),
          trWrite rule c.stateB (c.high % 2) :: c.lower, c.high / 2⟩ := by
        rw [step_eq_if, if_neg hout]
      refine ⟨(fun hn => by rw [hstep_some] at hn; cases hn), fun d hd_eq => ?_⟩
      rw [hstep_some] at hd_eq; injection hd_eq with hd_eq; subst hd_eq
      have ⟨hd0, hd1'⟩ := hIn_deltas c.high
      have ⟨hd2, hd3⟩ := lIn_deltas c.lower (trWrite rule c.stateB (c.high % 2))
      have hd0eq := hIn_d0_eq8 c.high
      have hdiv := hClass8_div2 c.high
      have hedge : checkEdge ws (t.get 16 (α144 c))
          (t.get 16 (α144 ⟨trStateB rule c.stateB (c.high % 2),
            trWrite rule c.stateB (c.high % 2) :: c.lower, c.high / 2⟩))
          (if c.high < 2 then (if c.high = 0 then 1 else 2) else c.high % 2)
          (1 - c.high % 2)
          (1 + (1 - (trWrite rule c.stateB (c.high % 2)).toNat))
          (1 + (trWrite rule c.stateB (c.high % 2)).toNat) = true := by
        have hαd : α144 ⟨trStateB rule c.stateB (c.high % 2),
            trWrite rule c.stateB (c.high % 2) :: c.lower, c.high / 2⟩ =
            (if trStateB rule c.stateB (c.high % 2) then 72 else 0) +
            lClass9 (trWrite rule c.stateB (c.high % 2) :: c.lower) * 8 + hClass8 (c.high / 2) := rfl
        rw [hαd, lClass9_push]
        rw [hd0eq, hClass8_mod2 c.high] at hst
        by_cases hh2 : hClass8 c.high < 2
        · simp only [hh2, ↓reduceIte] at hst
          rw [hdiv.1 hh2, add_zero]; exact hst
        · by_cases hh4 : hClass8 c.high < 4
          · simp only [hh2, hh4, ↓reduceIte] at hst
            rw [hdiv.2.1 hh2 hh4]; exact hst
          · simp only [hh2, hh4, ↓reduceIte, Bool.and_eq_true] at hst
            rcases hdiv.2.2 hh4 with h2 | h4 | h6
            · rw [h2]; simpa [add_assoc] using hst.1.1
            · rw [h4]; simpa [add_assoc] using hst.1.2
            · rw [h6]; simpa [add_assoc] using hst.2
      exact checkEdge_sound hmono hedge hd0 hd1' hd2 hd3
  · intro input
    unfold α144; simp only [Bool.false_eq_true, ↓reduceIte, lClass9, zero_mul, zero_add]
    have := hClass8_lt8 input
    interval_cases hClass8 input <;> assumption
  · intro hok; simpa [hok] using hsmall

/-! ### Checker 4: `checkPot624` (18 rules) -/

def checkState624 (dB0 dB1 dA0 dA1 : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ)) (t : CTree) (s code : ℕ) : Bool :=
  let sb := 312 ≤ s; let lc := (s / 8) % 39; let hc := s % 8
  let d := if sb then (if hc % 2 == 0 then dB0 else dB1) else (if hc % 2 == 0 then dA0 else dA1)
  let nb := if 4 ≤ d then 312 else 0
  let w := if 2 ≤ d % 4 then 1 else 0
  if d % 2 == 1 then
    if lc == 0 then (code ≠ 1) && (1 ≤ (code - 2) / 8)
    else if lc ≤ 2 then
      let b := lc - 1; let (nhc, d0, d1) := hOut8 hc w b
      checkEdge ws code (t.get 64 (nb + nhc)) d0 d1 b (1 - b)
    else if lc ≤ 6 then
      let b := (lc - 3) / 2; let b2 := (lc - 3) % 2
      let (nhc, d0, d1) := hOut8 hc w b
      checkEdge ws code (t.get 64 (nb + (1 + b2) * 8 + nhc)) d0 d1 b (1 - b)
    else
      let y := lc - 7; let t1 := y / 16; let t2 := (y / 8) % 2; let mid := (y / 2) % 4; let bot := y % 2
      let (nhc, d0, d1) := hOut8 hc w t1; let d2 := t1; let d3 := 1 - t1
      if mid == 0 then
        checkEdge ws code (t.get 64 (nb + (3 + t2 * 2 + bot) * 8 + nhc)) d0 d1 d2 d3
      else if mid == 1 then
        checkEdge ws code (t.get 64 (nb + (7 + t2 * 16 + bot) * 8 + nhc)) d0 d1 d2 d3 &&
        checkEdge ws code (t.get 64 (nb + (7 + t2 * 16 + 2 + bot) * 8 + nhc)) d0 d1 d2 d3
      else if mid == 2 then
        checkEdge ws code (t.get 64 (nb + (7 + t2 * 16 + 8 + bot) * 8 + nhc)) d0 d1 d2 d3 &&
        checkEdge ws code (t.get 64 (nb + (7 + t2 * 16 + 12 + bot) * 8 + nhc)) d0 d1 d2 d3
      else
        checkEdge ws code (t.get 64 (nb + (7 + t2 * 16 + 4 + bot) * 8 + nhc)) d0 d1 d2 d3 &&
        checkEdge ws code (t.get 64 (nb + (7 + t2 * 16 + 6 + bot) * 8 + nhc)) d0 d1 d2 d3 &&
        checkEdge ws code (t.get 64 (nb + (7 + t2 * 16 + 10 + bot) * 8 + nhc)) d0 d1 d2 d3 &&
        checkEdge ws code (t.get 64 (nb + (7 + t2 * 16 + 14 + bot) * 8 + nhc)) d0 d1 d2 d3
  else
    let nlc := if lc == 0 then 1 + w
      else if lc ≤ 2 then 3 + w * 2 + (lc - 1)
      else if lc ≤ 6 then 7 + w * 16 + ((lc - 3) / 2) * 8 + (lc - 3) % 2
      else
        let y := lc - 7; let t1 := y / 16; let t2 := (y / 8) % 2; let mid := (y / 2) % 4; let bot := y % 2
        let nmid := if mid == 0 then (if t2 == 1 then 2 else 1) else if mid == 1 then (if t2 == 1 then 3 else 1) else if mid == 2 then (if t2 == 1 then 2 else 3) else 3
        7 + w * 16 + t1 * 8 + nmid * 2 + bot
    let d0 := if hc == 0 then 1 else if hc == 1 then 2 else hc % 2
    let d1 := 1 - hc % 2; let d2 := 1 + (1 - w); let d3 := 1 + w
    if hc < 2 then checkEdge ws code (t.get 64 (nb + nlc * 8)) d0 d1 d2 d3
    else if hc < 4 then checkEdge ws code (t.get 64 (nb + nlc * 8 + 1)) d0 d1 d2 d3
    else
      let q := (hc - 4) / 2
      checkEdge ws code (t.get 64 (nb + nlc * 8 + 2 + q)) d0 d1 d2 d3 &&
      checkEdge ws code (t.get 64 (nb + nlc * 8 + 4 + q)) d0 d1 d2 d3 &&
      checkEdge ws code (t.get 64 (nb + nlc * 8 + 6 + q)) d0 d1 d2 d3

def checkPot624 (p : ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) : Bool :=
  let (rule, ok5, ws, t) := p
  let dB0 := rule % 8; let dB1 := (rule / 8) % 8; let dA0 := (rule / 64) % 8; let dA1 := (rule / 512) % 8
  checkWsMono ws &&
  checkInitCode ok5 ws (t.get 64 0) && checkInitCode ok5 ws (t.get 64 1) &&
  checkInitCode ok5 ws (t.get 64 2) && checkInitCode ok5 ws (t.get 64 3) &&
  checkInitCode ok5 ws (t.get 64 4) && checkInitCode ok5 ws (t.get 64 5) &&
  checkInitCode ok5 ws (t.get 64 6) && checkInitCode ok5 ws (t.get 64 7) &&
  t.allStates (checkState624 dB0 dB1 dA0 dA1 ws t) 0 64 &&
  (if ok5 then checkSmall4Pot rule α624 (t.get 64) ws else true)

lemma α624_parts (c : Config) :
    α624 c < 624 ∧
    (312 ≤ α624 c ↔ c.stateB = true) ∧
    (α624 c / 8) % 39 = lClass39 c.lower ∧
    α624 c % 8 = hClass8 c.high := by
  have h1 := lClass39_lt39 c.lower
  have h2 := hClass8_lt8 c.high
  unfold α624
  cases c.stateB <;> simp <;> omega

lemma checkPot624_sound {rule : ℕ} {ok5 : Bool} {ws : List (ℕ × ℕ × ℕ × ℕ)} {t : CTree}
    (hchk : checkPot624 (rule, ok5, ws, t) = true)
    {n input k : ℕ} (hn : 0 < n) (hf : fits n input)
    (hrun : Runs rule ⟨false, [], input⟩ k none) : k ≤ bound n := by
  simp only [checkPot624, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmono, hi0⟩, hi1⟩, hi2⟩, hi3⟩, hi4⟩, hi5⟩, hi6⟩, hi7⟩, hall⟩, hsmall⟩ := hchk
  refine checkPot_generic_sound (α := α624) (getCode := t.get 64) (ok5 := ok5) (ws := ws) ?_ ?_ ?_ hn hf hrun
  · intro c hnz
    have ⟨hlt, hsb, hlc, hhc⟩ := α624_parts c
    have hst := CTree.allStates_sound (by omega : α624 c < 64 * 16) hall hnz
    unfold checkState624 at hst
    have hmod2 : α624 c % 8 % 2 = c.high % 2 := by rw [hhc, hClass8_mod2]
    have hd : (if 312 ≤ α624 c then (if α624 c % 8 % 2 == 0 then rule % 8 else rule / 8 % 8)
               else (if α624 c % 8 % 2 == 0 then rule / 64 % 8 else rule / 512 % 8)) =
               trDigit rule c.stateB (c.high % 2) := by
      rw [trDigit_eq_predec rule c.stateB (c.high % 2) (Nat.mod_lt _ (by norm_num)), hmod2]
      cases hs : c.stateB <;> simp [hs] at hsb ⊢ <;> omega
    dsimp only at hst
    simp only [hlc, hhc] at hst
    have hd' : (if 312 ≤ α624 c then (if hClass8 c.high % 2 == 0 then rule % 8 else rule / 8 % 8)
                else (if hClass8 c.high % 2 == 0 then rule / 64 % 8 else rule / 512 % 8)) =
                trDigit rule c.stateB (c.high % 2) := by rwa [← hhc]
    have hnb : (if 4 ≤ trDigit rule c.stateB (c.high % 2) then 312 else 0) =
               (if trStateB rule c.stateB (c.high % 2) then 312 else 0) :=
      (trStateB_if_eq rule c.stateB (c.high % 2) 312).symm
    have hw : (if 2 ≤ trDigit rule c.stateB (c.high % 2) % 4 then 1 else 0) =
              (trWrite rule c.stateB (c.high % 2)).toNat :=
      (trWrite_toNat_eq rule c.stateB (c.high % 2)).symm
    by_cases hout : trOut rule c.stateB (c.high % 2) = true
    · have hd1 : (trDigit rule c.stateB (c.high % 2) % 2 == 1) = true := by
        unfold trOut at hout; simpa using hout
      simp only [hd', hd1, ↓reduceIte, hnb, hw] at hst
      cases hL : c.lower with
      | nil =>
        have hstep_none : step rule c = none := by rw [step_eq_if, hout, hL]; rfl
        rw [hL] at hst; simp only [lClass39, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst
        refine ⟨fun _ => ⟨hst.1, (potOf_ge_cs ws _ c).trans' hst.2⟩, fun d hd_eq => by rw [hstep_none] at hd_eq; cases hd_eq⟩
      | cons b L =>
        have hstep_some : step rule c = some ⟨trStateB rule c.stateB (c.high % 2), L,
            2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat⟩ := by
          rw [step_eq_if, hout, hL]; rfl
        refine ⟨(fun hn => by rw [hstep_some] at hn; cases hn), fun d hd_eq => ?_⟩
        rw [hstep_some] at hd_eq; injection hd_eq with hd_eq; subst hd_eq
        rw [hL] at hst
        obtain ⟨hnz39, hle2, hle6, hgt6⟩ := lClass39_pop b L
        have hnz39b : (lClass39 (b :: L) == 0) = false := beq_false_of_ne hnz39
        simp only [hnz39b, Bool.false_eq_true, ↓reduceIte] at hst
        have ⟨_, hnh8, hd0, hd1', h84⟩ := hOut_deltas c.high (trWrite rule c.stateB (c.high % 2)) b
        have hd0' : deltaRel (hZeros c.high) (hZeros (2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat))
            (hOut8 (hClass8 c.high) (trWrite rule c.stateB (c.high % 2)).toNat b.toNat).2.1 := by rw [h84]; exact hd0
        have hd1'' : deltaRel (popc c.high) (popc (2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat))
            (hOut8 (hClass8 c.high) (trWrite rule c.stateB (c.high % 2)).toNat b.toNat).2.2 := by rw [h84]; exact hd1'
        have ⟨hd2, hd3⟩ := lOut_deltas L b
        have hedge : checkEdge ws (t.get 64 (α624 c))
            (t.get 64 (α624 ⟨trStateB rule c.stateB (c.high % 2), L,
              2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat⟩))
            (hOut8 (hClass8 c.high) (trWrite rule c.stateB (c.high % 2)).toNat b.toNat).2.1
            (hOut8 (hClass8 c.high) (trWrite rule c.stateB (c.high % 2)).toNat b.toNat).2.2
            b.toNat (1 - b.toNat) = true := by
          have hαd : α624 ⟨trStateB rule c.stateB (c.high % 2), L,
              2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat⟩ =
              (if trStateB rule c.stateB (c.high % 2) then 312 else 0) + lClass39 L * 8 +
              hClass8 (2 * (2 * (c.high / 2) + (trWrite rule c.stateB (c.high % 2)).toNat) + b.toNat) := rfl
          rw [hαd, ← hnh8]
          by_cases hc2 : lClass39 (b :: L) ≤ 2
          · obtain ⟨hb_eq, hL0⟩ := hle2 hc2
            simp only [hc2, ↓reduceIte, hb_eq] at hst
            rw [hL0]; simpa using hst
          · by_cases hc6 : lClass39 (b :: L) ≤ 6
            · obtain ⟨hb_eq, hL1⟩ := hle6 hc2 hc6
              simp only [hc2, hc6, ↓reduceIte, hb_eq] at hst
              rw [hL1]; exact hst
            · obtain ⟨ht1, hm0, hm1, hm2, hm3⟩ := hgt6 hc6
              simp only [hc2, hc6, ↓reduceIte, ht1] at hst
              have hmlt : (lClass39 (b :: L) - 7) / 2 % 4 < 4 := Nat.mod_lt _ (by norm_num)
              have hm_cases : (lClass39 (b :: L) - 7) / 2 % 4 = 0 ∨ (lClass39 (b :: L) - 7) / 2 % 4 = 1 ∨
                              (lClass39 (b :: L) - 7) / 2 % 4 = 2 ∨ (lClass39 (b :: L) - 7) / 2 % 4 = 3 := by omega
              rcases hm_cases with hmv | hmv | hmv | hmv
              · simp only [hmv, Nat.reduceBEq, ↓reduceIte] at hst
                rw [hm0 hmv]; exact hst
              · simp only [hmv, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
                rcases hm1 hmv with h | h
                · rw [h]; exact hst.1
                · rw [h]; exact hst.2
              · simp only [hmv, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
                rcases hm2 hmv with h | h
                · rw [h]; exact hst.1
                · rw [h]; exact hst.2
              · simp only [hmv, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
                rcases hm3 hmv with h | h | h | h
                · rw [h]; exact hst.1.1.1
                · rw [h]; exact hst.1.1.2
                · rw [h]; exact hst.1.2
                · rw [h]; exact hst.2
        rw [← hL] at hd2 hd3
        exact checkEdge_sound hmono hedge hd0' hd1'' hd2 hd3
    · have hd0b : (trDigit rule c.stateB (c.high % 2) % 2 == 1) = false := by
        unfold trOut at hout; simp at hout ⊢; omega
      simp only [hd', hd0b, Bool.false_eq_true, ↓reduceIte, hnb, hw] at hst
      have hstep_some : step rule c = some ⟨trStateB rule c.stateB (c.high % 2),
          trWrite rule c.stateB (c.high % 2) :: c.lower, c.high / 2⟩ := by
        rw [step_eq_if, if_neg hout]
      refine ⟨(fun hn => by rw [hstep_some] at hn; cases hn), fun d hd_eq => ?_⟩
      rw [hstep_some] at hd_eq; injection hd_eq with hd_eq; subst hd_eq
      have ⟨hd0, hd1'⟩ := hIn_deltas c.high
      have ⟨hd2, hd3⟩ := lIn_deltas c.lower (trWrite rule c.stateB (c.high % 2))
      have hd0eq := hIn_d0_eq8 c.high
      have hdiv := hClass8_div2 c.high
      have hedge : checkEdge ws (t.get 64 (α624 c))
          (t.get 64 (α624 ⟨trStateB rule c.stateB (c.high % 2),
            trWrite rule c.stateB (c.high % 2) :: c.lower, c.high / 2⟩))
          (if c.high < 2 then (if c.high = 0 then 1 else 2) else c.high % 2)
          (1 - c.high % 2)
          (1 + (1 - (trWrite rule c.stateB (c.high % 2)).toNat))
          (1 + (trWrite rule c.stateB (c.high % 2)).toNat) = true := by
        have hαd : α624 ⟨trStateB rule c.stateB (c.high % 2),
            trWrite rule c.stateB (c.high % 2) :: c.lower, c.high / 2⟩ =
            (if trStateB rule c.stateB (c.high % 2) then 312 else 0) +
            lClass39 (trWrite rule c.stateB (c.high % 2) :: c.lower) * 8 + hClass8 (c.high / 2) := rfl
        rw [hαd, lClass39_push]
        rw [hd0eq, hClass8_mod2 c.high] at hst
        by_cases hh2 : hClass8 c.high < 2
        · simp only [hh2, ↓reduceIte] at hst
          rw [hdiv.1 hh2, add_zero]; exact hst
        · by_cases hh4 : hClass8 c.high < 4
          · simp only [hh2, hh4, ↓reduceIte] at hst
            rw [hdiv.2.1 hh2 hh4]; exact hst
          · simp only [hh2, hh4, ↓reduceIte, Bool.and_eq_true] at hst
            rcases hdiv.2.2 hh4 with h2 | h4 | h6
            · rw [h2]; simpa [add_assoc] using hst.1.1
            · rw [h4]; simpa [add_assoc] using hst.1.2
            · rw [h6]; simpa [add_assoc] using hst.2
      exact checkEdge_sound hmono hedge hd0 hd1' hd2 hd3
  · intro input
    unfold α624; simp only [Bool.false_eq_true, ↓reduceIte, lClass39, zero_mul, zero_add]
    have := hClass8_lt8 input
    interval_cases hClass8 input <;> assumption
  · intro hok; simpa [hok] using hsmall

/-! ## Section 7: Certified Split-BST Tables (1,457 rules) & 4,096-Rule Coverage -/
def cns0 : BST (ℕ × ℕ × ℕ) := .nd (411,64767,65280) (.nd (307,62719,61680) (.nd (281,255,240) (.nd (267,255,240) (.nd (259,255,240) (.nd (257,255,240) .e .e) (.nd (265,255,240) .e .e)) (.nd (275,62719,61680) (.nd (273,62975,61680) .e .e) (.nd (280,255,240) .e .e))) (.nd (286,62719,61680) (.nd (283,255,240) (.nd (282,62719,61680) .e .e) (.nd (284,255,240) .e .e)) (.nd (291,255,240) (.nd (289,255,240) .e .e) (.nd (305,62975,61680) .e .e)))) (.nd (395,65535,65280) (.nd (387,64767,65280) (.nd (314,65279,62708) (.nd (312,255,244) .e .e) (.nd (385,65535,65280) .e .e)) (.nd (391,61695,65416) (.nd (389,61695,65450) .e .e) (.nd (393,65535,65280) .e .e))) (.nd (407,65535,65416) (.nd (403,65535,65280) (.nd (401,65535,65280) .e .e) (.nd (405,65535,65450) .e .e)) (.nd (409,65535,65280) (.nd (408,64767,65280) .e .e) (.nd (410,65535,65280) .e .e))))) (.nd (1299,65487,61680) (.nd (1283,65535,61680) (.nd (419,64767,65280) (.nd (414,64767,65280) (.nd (412,64767,65280) .e .e) (.nd (417,65535,65280) .e .e)) (.nd (435,64767,65280) (.nd (433,65535,65280) .e .e) (.nd (1281,65535,61680) .e .e))) (.nd (1291,65535,61680) (.nd (1289,65535,61680) (.nd (1288,65535,61680) .e .e) (.nd (1290,65535,61680) .e .e)) (.nd (1294,65535,61680) (.nd (1292,65535,61680) .e .e) (.nd (1297,65535,61680) .e .e)))) (.nd (1315,65487,61680) (.nd (1307,65487,61680) (.nd (1305,65535,61680) (.nd (1304,65535,61680) .e .e) (.nd (1306,65487,61680) .e .e)) (.nd (1310,65487,61680) (.nd (1308,65487,61680) .e .e) (.nd (1313,65535,61680) .e .e))) (.nd (1331,65487,61680) (.nd (1322,65295,62965) (.nd (1320,65535,62965) .e .e) (.nd (1329,65535,61680) .e .e)) (.nd (1338,65295,62708) (.nd (1336,65535,62708) .e .e) .e))))
def cns1 : BST (ℕ × ℕ × ℕ) := .nd (2073,255,240) (.nd (1434,3855,3840) (.nd (1420,65455,65280) (.nd (1416,65455,65280) (.nd (1413,65535,65450) (.nd (1411,65423,65280) .e .e) (.nd (1415,65519,65416) .e .e)) (.nd (1418,3855,3840) (.nd (1417,3855,3840) .e .e) (.nd (1419,3855,3840) .e .e))) (.nd (1429,3855,3850) (.nd (1425,3855,3840) (.nd (1422,3855,3840) .e .e) (.nd (1427,3855,3840) .e .e)) (.nd (1432,65423,65280) (.nd (1431,3855,3848) .e .e) (.nd (1433,3855,3840) .e .e)))) (.nd (2049,255,240) (.nd (1441,65455,65280) (.nd (1436,65423,65280) (.nd (1435,3855,3840) .e .e) (.nd (1438,3855,3840) .e .e)) (.nd (1457,3855,3840) (.nd (1443,65423,65280) .e .e) (.nd (1459,3855,3840) .e .e))) (.nd (2065,62975,61680) (.nd (2057,255,240) (.nd (2051,255,240) .e .e) (.nd (2059,255,240) .e .e)) (.nd (2072,255,240) (.nd (2067,62719,61680) .e .e) .e)))) (.nd (2195,65487,61680) (.nd (2099,58623,61680) (.nd (2078,58623,61680) (.nd (2075,255,240) (.nd (2074,62719,61680) .e .e) (.nd (2076,255,240) .e .e)) (.nd (2083,255,240) (.nd (2081,255,240) .e .e) (.nd (2097,62975,61680) .e .e))) (.nd (2179,65535,61680) (.nd (2106,65279,62708) (.nd (2104,255,244) .e .e) (.nd (2177,65535,61680) .e .e)) (.nd (2187,65535,61680) (.nd (2185,65535,61680) .e .e) (.nd (2193,65535,61680) .e .e)))) (.nd (2211,61391,61680) (.nd (2203,61391,61680) (.nd (2201,65535,61680) (.nd (2200,65535,61680) .e .e) (.nd (2202,65487,61680) .e .e)) (.nd (2206,61391,61680) (.nd (2204,61391,61680) .e .e) (.nd (2209,65535,61680) .e .e))) (.nd (2234,65295,62708) (.nd (2227,61391,61680) (.nd (2225,65535,61680) .e .e) (.nd (2232,65535,62708) .e .e)) (.nd (2307,255,240) (.nd (2305,255,240) .e .e) .e))))
def cnm2 : BST (ℕ × ℕ × ℕ) := .nd (1409,65455,65280) cns0 cns1
def cns3 : BST (ℕ × ℕ × ℕ) := .nd (2483,52431,65520) (.nd (2433,65535,65520) (.nd (2332,79,240) (.nd (2328,255,240) (.nd (2321,62975,61680) (.nd (2315,95,240) .e .e) (.nd (2323,62671,61680) .e .e)) (.nd (2330,62671,61680) (.nd (2329,95,240) .e .e) (.nd (2331,79,240) .e .e))) (.nd (2353,62975,61680) (.nd (2337,95,240) (.nd (2334,50383,61680) .e .e) (.nd (2339,79,240) .e .e)) (.nd (2360,255,244) (.nd (2355,50383,61680) .e .e) (.nd (2362,65039,62708) .e .e)))) (.nd (2458,65487,65520) (.nd (2449,65535,65520) (.nd (2441,65535,65520) (.nd (2435,64767,65520) .e .e) (.nd (2443,65535,65520) .e .e)) (.nd (2456,64767,65520) (.nd (2451,65487,65520) .e .e) (.nd (2457,65535,65520) .e .e))) (.nd (2465,65535,65520) (.nd (2460,52431,65520) (.nd (2459,52431,61424) .e .e) (.nd (2462,52431,65520) .e .e)) (.nd (2481,65535,65520) (.nd (2467,52431,65520) .e .e) .e)))) (.nd (3097,65535,65280) (.nd (3083,65535,65280) (.nd (3079,61695,65416) (.nd (3075,64767,65280) (.nd (3073,65535,65280) .e .e) (.nd (3077,61695,65450) .e .e)) (.nd (3081,65535,65280) (.nd (3080,65535,65280) .e .e) (.nd (3082,65535,65280) .e .e))) (.nd (3091,65535,65280) (.nd (3086,65535,65280) (.nd (3084,65535,65280) .e .e) (.nd (3089,65535,65280) .e .e)) (.nd (3095,65535,65416) (.nd (3093,65535,65450) .e .e) (.nd (3096,64767,65280) .e .e)))) (.nd (3123,60671,65280) (.nd (3102,60671,65280) (.nd (3099,60671,65280) (.nd (3098,65535,65280) .e .e) (.nd (3100,60671,65280) .e .e)) (.nd (3107,60671,65280) (.nd (3105,65535,65280) .e .e) (.nd (3121,65535,65280) .e .e))) (.nd (3207,65519,65416) (.nd (3203,65423,65280) (.nd (3201,65455,65280) .e .e) (.nd (3205,65535,65450) .e .e)) (.nd (3209,3855,3840) (.nd (3208,65455,65280) .e .e) .e))))
def cns4 : BST (ℕ × ℕ × ℕ) := .nd (3355,2127,4080) (.nd (3249,3855,3840) (.nd (3224,65423,65280) (.nd (3217,3855,3840) (.nd (3212,65455,65280) (.nd (3211,3855,3840) .e .e) (.nd (3214,3855,3840) .e .e)) (.nd (3221,3855,3850) (.nd (3219,3855,3840) .e .e) (.nd (3223,3855,3848) .e .e))) (.nd (3228,61327,65280) (.nd (3226,3855,3840) (.nd (3225,3855,3840) .e .e) (.nd (3227,3855,3840) .e .e)) (.nd (3233,65455,65280) (.nd (3230,3855,3840) .e .e) (.nd (3235,61327,65280) .e .e)))) (.nd (3340,65535,65520) (.nd (3336,65535,65520) (.nd (3329,65535,65520) (.nd (3251,3855,3840) .e .e) (.nd (3331,64767,65520) .e .e)) (.nd (3338,65535,65520) (.nd (3337,2655,4080) .e .e) (.nd (3339,2655,4080) .e .e))) (.nd (3352,64767,65520) (.nd (3345,65535,65520) (.nd (3342,65535,65520) .e .e) (.nd (3347,65487,65520) .e .e)) (.nd (3354,65487,65520) (.nd (3353,2655,4080) .e .e) .e)))) (.nd (3470,2575,3840) (.nd (3459,64655,65280) (.nd (3363,52431,65520) (.nd (3358,52431,65520) (.nd (3356,52431,65520) .e .e) (.nd (3361,65535,65520) .e .e)) (.nd (3379,52431,65520) (.nd (3377,65535,65520) .e .e) (.nd (3457,65455,65280) .e .e))) (.nd (3465,2575,3840) (.nd (3463,61679,65416) (.nd (3461,61695,65450) .e .e) (.nd (3464,65455,65280) .e .e)) (.nd (3467,2575,3840) (.nd (3466,3855,3840) .e .e) (.nd (3468,65455,65280) .e .e)))) (.nd (3483,2063,3840) (.nd (3479,3855,3848) (.nd (3475,3855,3840) (.nd (3473,3855,3840) .e .e) (.nd (3477,3855,3850) .e .e)) (.nd (3481,2575,3840) (.nd (3480,64655,65280) .e .e) (.nd (3482,3855,3840) .e .e))) (.nd (3491,52367,65280) (.nd (3486,2063,3840) (.nd (3484,52367,65280) .e .e) (.nd (3489,65455,65280) .e .e)) (.nd (3507,2063,3840) (.nd (3505,2575,3840) .e .e) .e))))
def cnm5 : BST (ℕ × ℕ × ℕ) := .nd (3210,3855,3840) cns3 cns4
def cnm6 : BST (ℕ × ℕ × ℕ) := .nd (2313,95,240) cnm2 cnm5
abbrev bstNever32 := cnm6
theorem ok_cns0 : cns0.all checkNever32 = true := by decide
theorem ok_cns1 : cns1.all checkNever32 = true := by decide
theorem ok_cnm2 : cnm2.all checkNever32 = true := by simp only [cnm2, BST.all, ok_cns0, ok_cns1, Bool.and_true]; decide
theorem ok_cns3 : cns3.all checkNever32 = true := by decide
theorem ok_cns4 : cns4.all checkNever32 = true := by decide
theorem ok_cnm5 : cnm5.all checkNever32 = true := by simp only [cnm5, BST.all, ok_cns3, ok_cns4, Bool.and_true]; decide
theorem ok_cnm6 : cnm6.all checkNever32 = true := by simp only [cnm6, BST.all, ok_cnm2, ok_cnm5, Bool.and_true]; decide
theorem ok_bstNever32 : bstNever32.all checkNever32 = true := ok_cnm6
def cps0 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (341,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) (.nd (326,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101010101010101010100010001) (.nd (315,true,[(2,4,3,0),(2,0,3,0),(0,0,2,0)],0x7213532372135323,0x3030303000c0000) (.nd (271,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x3a2b2c1c3a2b2c1c,0x1b0c1c0c000d0000) (.nd (263,false,[(2,2,1,0),(0,0,1,0),(0,0,1,0)],0x3a3a2b1b3a3a2b1b,0x3a0b2b0b000c0000) (.nd (261,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0xa1a0b1b0a1a0b1b,0xa0b0b0b000c000c) .e .e) (.nd (269,false,[(0,2,1,0),(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a1b1c1c1a1b1c1c,0xb0c0c0c000d000d) .e .e)) (.nd (279,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x1010101010101003a1b2b1b3a1b2b1b,0x101010101010000010b010b010c0000) (.nd (277,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1010101010101011a1b1b1b1a1b1b1b,0x101010101010101010b010b010c010c) .e .e) (.nd (299,true,[(2,6,5,0),(2,0,5,0),(0,0,2,0)],0xa2237333a2237333,0x3030303000c000c) .e .e))) (.nd (323,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) (.nd (321,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) (.nd (320,false,[(0,0,0,0)],0x1010101010a010a,0x1000100010001) .e .e) (.nd (322,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) .e .e)) (.nd (325,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) (.nd (324,false,[(0,0,0,0)],0x1010101010a010a,0x101010100010001) .e .e) .e))) (.nd (333,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) (.nd (330,false,[(0,8,7,5),(0,8,7,5),(0,0,2,0)],0x222223232222232322222323220c230c,0x252035302520353025203530c520c53) (.nd (328,false,[(0,0,0,0)],0x1010101010a010a,0x1000100010001) (.nd (327,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) .e .e) (.nd (329,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) .e .e)) (.nd (332,false,[(1,5,0,0),(1,5,0,0),(0,0,0,0)],0xa2b01010a0c010c,0x1b1b1401001b0001) (.nd (331,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) .e .e) .e)) (.nd (338,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) (.nd (336,false,[(0,0,0,0)],0x1010101010a010a,0x1000100010001) (.nd (335,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) .e .e) (.nd (337,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) .e .e)) (.nd (340,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101000100010101010100010001) (.nd (339,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) .e .e) .e)))) (.nd (363,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) (.nd (352,false,[(0,0,0,0)],0x1010101010a010a,0x1000100010001) (.nd (345,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) (.nd (343,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) (.nd (342,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) .e .e) (.nd (344,false,[(0,0,0,0)],0x1010101010a010a,0x1000100010001) .e .e)) (.nd (349,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) (.nd (347,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) .e .e) (.nd (351,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) .e .e))) (.nd (360,false,[(0,0,0,0)],0x1010101010a010a,0x1000100010001) (.nd (354,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) (.nd (353,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) .e .e) (.nd (355,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) .e .e)) (.nd (362,false,[(0,4,3,1),(0,4,3,1),(0,4,3,1),(0,0,3,1),(0,0,0,1)],0x2b2b2c2c2b0d2c0d2a2b2c2c2a0e2c0e,0xb3b0c3c0d3b0d1d0b3b0c3c0e3b0e1d) (.nd (361,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) .e .e) .e))) (.nd (379,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) (.nd (371,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb000b000c000c) (.nd (369,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) (.nd (368,false,[(0,0,0,0)],0x1010101010a010a,0x1000100010001) .e .e) (.nd (370,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) .e .e)) (.nd (377,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb000b000c000c) (.nd (376,false,[(0,0,0,0)],0x1010101010a010a,0x1000100010001) .e .e) .e)) (.nd (448,false,[(0,0,0,0)],0x1010101010a010a,0x1000000010000) (.nd (440,false,[(0,0,0,1),(0,0,0,1)],0x10101010000000001010101011a0101,0x10101010a010a01010100000b010000) (.nd (397,false,[(0,6,3,7),(0,6,3,7),(0,0,0,2)],0x32423343324233433242334332423343,0x202030302020303020003000c000c00) .e .e) (.nd (442,false,[(7,1,0,2),(7,1,0,2),(0,0,0,1),(0,0,0,0)],0x23230101232301012223010122230101,0x4303430114031401430300000d030000) .e .e)) (.nd (450,false,[(0,0,0,0)],0x10101010101010001010101010a010a,0x1010000010100000101000001010000) (.nd (449,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e) .e))))
def cps1 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (489,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) (.nd (469,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a1b1b1b1a0c1b0c,0xb0000000c0000) (.nd (461,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a1b1b1b1a0c1b0c,0xb0000000c0000) (.nd (455,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) (.nd (453,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a1b1b1b1a0c1b0c,0xb0000000c0000) (.nd (452,false,[(0,0,0,0)],0x1010101010a010a,0x101010000010000) .e .e) (.nd (454,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010100010101000101000000010000) .e .e)) (.nd (457,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) (.nd (456,false,[(0,0,0,0)],0x1010101010a010a,0x1000000010000) .e .e) (.nd (459,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e))) (.nd (466,false,[(0,0,0,0)],0x10101010101010001010101010a010a,0x1010000010100000101000001010000) (.nd (464,false,[(0,0,0,0)],0x1010101010a010a,0x1000000010000) (.nd (463,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e) (.nd (465,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e)) (.nd (468,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010100000100000101010000010000) (.nd (467,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e) .e))) (.nd (477,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a1b1b1b1a0c1b0c,0xb0000000c0000) (.nd (473,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) (.nd (471,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) (.nd (470,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010100010101000101000001010000) .e .e) (.nd (472,false,[(0,0,0,0)],0x1010101010a010a,0x1000000010000) .e .e)) (.nd (476,false,[(4,4,3,0),(4,0,3,0),(0,0,0,0)],0x62034303620c430c,0x1313130000130000) (.nd (475,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e) .e)) (.nd (482,false,[(0,0,0,0)],0x10101010101010001010101010a010a,0x1010101010100000101010101010000) (.nd (480,false,[(0,0,0,0)],0x1010101010a010a,0x1000000010000) (.nd (479,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e) (.nd (481,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e)) (.nd (488,false,[(0,0,0,0)],0x1010101010a010a,0x1000000010000) (.nd (483,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e) .e)))) (.nd (781,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a001b0c1a0c1b,0xa0b0b0b000c000c) (.nd (507,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) (.nd (498,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101000001010000) (.nd (496,false,[(0,0,0,0)],0x1010101010a010a,0x1000000010000) (.nd (491,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e) (.nd (497,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e)) (.nd (504,false,[(0,0,0,0)],0x1010101010a010a,0x1000000010000) (.nd (499,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e) (.nd (505,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) .e .e))) (.nd (775,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],0x1a3a1b1b0c3a0c1b,0x2a0b2b0b000c0000) (.nd (771,false,[(0,0,0,0)],0x10101010a010a01,0x101010100000000) (.nd (769,false,[(0,0,0,0)],0x10101010a010a01,0x101010100000000) .e .e) (.nd (773,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0x21a031b0c1a0c1b,0xa0b0b0b000c000c) .e .e)) (.nd (779,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) (.nd (777,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) .e .e) .e))) (.nd (790,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) (.nd (786,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) (.nd (784,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) (.nd (783,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a001b0c2a0c1b,0x1a0b1b0b000c0000) .e .e) (.nd (785,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) .e .e)) (.nd (788,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) (.nd (787,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) .e .e) .e)) (.nd (795,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) (.nd (793,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) (.nd (792,false,[(0,0,0,0)],0x10101010a010a01,0x101010100000000) .e .e) (.nd (794,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) .e .e)) (.nd (798,false,[(0,0,0,0)],0x101000000010000010100000a010a01,0x1010101000000000101010100000000) (.nd (796,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) .e .e) .e))))
def cpm2 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (451,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0xb0000000c0000) cps0 cps1
def cps3 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (927,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000000) (.nd (911,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000000) (.nd (827,false,[(2,0,3,0),(0,0,2,0)],0x1200000b120b22,0x2020202000b0000) (.nd (817,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) (.nd (811,false,[(2,0,5,0),(0,0,2,0)],0x2200000b220b32,0x2020202000b000b) (.nd (803,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) .e .e) (.nd (816,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) .e .e)) (.nd (819,false,[(0,0,0,0)],0x101000000010000010100000a010a01,0x1010101000000000101010100000000) (.nd (818,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) .e .e) (.nd (824,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010000) .e .e))) (.nd (905,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a0000000000000000) (.nd (901,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101010101010100010001000100) (.nd (897,false,[(0,6,3,1),(0,0,3,1),(0,0,3,1),(0,0,0,1)],0xa4a0b1b0c4a0c1c0a4a0b1b0d4a0d1c,0x3a3a3b0b3a0c3b0c0000000000000000) .e .e) (.nd (903,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101010101010100000001000000) .e .e)) (.nd (909,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) (.nd (907,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a0000000000000000) .e .e) .e))) (.nd (918,false,[(4,0,0,1),(0,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0x1a0a01010000000000000000) (.nd (915,false,[(0,4,0,1),(0,0,0,1),(0,0,0,1)],0xb3a0b1b000000000c3a0c1b,0x2a0b2b0b0000000000000000) (.nd (913,false,[(0,4,0,1),(0,0,0,1),(0,0,0,1)],0xb3a0b1b000000000c3a0c1b,0x2a0b2b0b0000000000000000) (.nd (912,false,[(3,7,0,4),(0,3,0,1),(0,0,0,1)],0x121201010b120b01121201010c120c01,0x2020101020201010000000000000000) .e .e) (.nd (914,false,[(4,0,0,1),(0,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0x1a1a01010000000000000000) .e .e)) (.nd (917,false,[(4,0,0,1),(0,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0x1a1a0101000000001a000100) (.nd (916,false,[(1,5,0,2),(0,3,0,1),(0,0,0,1)],0x21201010b120b01021201010c120c01,0x2020101020201010000000000000000) .e .e) .e)) (.nd (923,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a0000000000000000) (.nd (921,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a0000000000000000) (.nd (919,false,[(8,0,0,1),(0,0,0,1),(0,0,0,0)],0x13321312000000000c320c12,0x420262020000000042000000) .e .e) (.nd (922,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb1a0b010000000000000000) .e .e)) (.nd (926,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb000000000000000c1a0c01,0xb1a0b010000000000000000) (.nd (925,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000b00) .e .e) .e)))) (.nd (1344,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) (.nd (953,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000000) (.nd (944,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101010101010000000000000000) (.nd (937,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) (.nd (929,false,[(0,4,3,1),(0,4,3,1),(0,0,3,1),(0,0,0,1)],0xa3a0b3b0c3a0c1c0a3a0b3b0d3a0d1c,0x2a2a2b2b2a0c2b0c0000000000000000) .e .e) (.nd (939,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000b00) .e .e)) (.nd (946,false,[(2,2,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0x1a1a01010000000000000000) (.nd (945,false,[(0,2,0,1),(0,2,0,1),(0,0,0,1)],0xb000b00000000000c2a0c2b,0x1a1b1b1b0000000000000000) .e .e) (.nd (947,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0xb000000000000000c3a0c1b,0x2a0b1b0b0000000000000000) .e .e))) (.nd (1293,false,[(0,6,1,5),(0,6,1,5),(0,0,1,1),(0,0,1,0)],0x2a2a2b2b2a2a2b2b2a2b2b1c2a2b2b1c,0xa1a0b1b0a1a0b1b030c1c0c0d0d0d0d) (.nd (955,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000000) (.nd (954,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb1a0b01000000000c000000) .e .e) (.nd (1285,false,[(0,6,1,5),(0,6,1,5),(0,6,1,5),(0,0,1,1),(0,0,1,0)],0x3b3b3c3c3a3b3c3c3b3b3c1d3a3b3c1d,0x1b2b1c2c1b2b1c2c1b0d2d0d1b0e2d0e) .e .e)) (.nd (1303,false,[(0,0,1,0),(0,0,1,0)],0x10101010101010100000000011a011a,0x101010101010000010a010a010b0000) (.nd (1301,false,[(0,0,1,0),(0,0,1,0)],0x10101010101010100000000011a011a,0x101010101010101010a010a010b010b) .e .e) .e))) (.nd (1353,false,[(0,4,0,3),(0,4,0,3),(0,0,0,0)],0x1212131300000000120c130c,0x2000300000000000c000c00) (.nd (1349,false,[(0,4,1,3),(0,4,1,3),(0,4,1,3),(0,0,1,0),(0,0,1,0)],0x2b2b24242a2b24242b0d240d2a0e240e,0x1b2b14241b2b14241b0d1d0d1b0e1d0e) (.nd (1346,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) (.nd (1345,false,[(0,6,3,5),(0,6,3,5),(0,0,1,0),(0,0,1,0)],0x2a2a23232a2a23232a0c230c2a0d230d,0x1a3a13331a3a13331a0c1c0c1a0d1c0d) .e .e) (.nd (1348,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) .e .e)) (.nd (1352,false,[(0,4,0,3),(0,4,0,3),(0,0,0,0)],0x1212131300000000120c130c,0x2000300000000000c000c00) (.nd (1350,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) .e .e) .e)) (.nd (1357,false,[(0,4,0,3),(0,4,0,3),(0,0,0,0)],0x1212131300000000120c130c,0x2000300000000000c000c00) (.nd (1355,false,[(0,4,0,3),(0,4,0,3),(0,0,0,0)],0x1212131300000000120c130c,0x2000300000000000c000c00) (.nd (1354,false,[(0,4,0,3),(0,4,0,3),(0,0,0,0)],0x1212131300000000120c130c,0x2000300000000000c000c00) .e .e) (.nd (1356,false,[(0,4,0,3),(0,4,0,3),(0,0,0,0)],0x1212131300000000120c130c,0x2000300000000000c000c00) .e .e)) (.nd (1359,false,[(0,4,0,3),(0,4,0,3),(0,0,0,0)],0x1212131300000000120c130c,0x2000300000000000c000c00) (.nd (1358,false,[(0,4,0,3),(0,4,0,3),(0,0,0,0)],0x1212131300000000120c130c,0x2000300000000000c000c00) .e .e) .e))))
def cps4 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (1472,false,[(0,0,0,0)],0x10101010101010101010100010a010a,0x1010000010100000101000001010000) (.nd (1392,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010100010001000100) (.nd (1376,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) (.nd (1364,false,[(0,0,0,0)],0x101010100000000010a010a,0x10001000000000001000100) (.nd (1362,false,[(0,0,0,0)],0x101010100000000010a010a,0x10001000000000001000100) (.nd (1361,false,[(0,0,0,0)],0x101010100000000010a010a,0x10001000000000001000100) .e .e) (.nd (1363,false,[(0,0,0,0)],0x101010100000000010a010a,0x10001000000000001000100) .e .e)) (.nd (1366,false,[(0,0,0,0)],0x101010100000000010a010a,0x10001000000000001000100) (.nd (1365,false,[(0,0,0,0)],0x101010100000000010a010a,0x10001000000000001000100) .e .e) (.nd (1367,false,[(0,0,0,0)],0x101010100000000010a010a,0x10001000000000001000100) .e .e))) (.nd (1385,false,[(0,2,0,1),(0,2,0,1),(0,0,0,1)],0x1a1b1b1b000000001a0c1b0c,0xb000b00000000000c000c00) (.nd (1378,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010101010101000100) (.nd (1377,false,[(0,8,3,7),(0,7,3,7),(0,0,1,0),(0,0,1,0)],0x32322b2332322b23320c2b0c320d2b0d,0x22421b3322421b332b0c1c0c2b0d1c0d) .e .e) (.nd (1384,false,[(0,2,0,1),(0,2,0,1),(0,0,0,1)],0x1a1b1b1b000000001a0c1b0c,0xb000b00000000000c000c00) .e .e)) (.nd (1387,false,[(0,2,0,1),(0,2,0,1),(0,0,0,1)],0x1a1b1b1b000000001a0c1b0c,0xb000b00000000000c000c00) (.nd (1386,false,[(0,2,0,1),(0,2,0,1),(0,0,0,1)],0x1a1b1b1b000000001a0c1b0c,0xb000b00000000000c000c00) .e .e) .e))) (.nd (1403,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000b00000000000c000c00) (.nd (1400,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000b00000000000c000c00) (.nd (1394,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) (.nd (1393,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) .e .e) (.nd (1395,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) .e .e)) (.nd (1402,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000b00000000000c000c00) (.nd (1401,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000b00000000000c000c00) .e .e) .e)) (.nd (1464,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x10101012a1b0101010101002a1b0101,0x10101010b010b01010100000c010000) (.nd (1449,false,[(4,2,0,1),(0,0,0,1),(0,0,0,1)],0x1a1a0101000000001a1a0101,0xb2a0b01000000000c000c00) (.nd (1448,false,[(0,2,0,1),(0,2,0,1),(0,0,0,1)],0x10101011a1b0101010101011a1b0101,0x10101010b010b01010101010c010c01) .e .e) (.nd (1450,false,[(2,2,0,1),(0,0,0,1),(0,0,0,1)],0x1a1a0101000000001a1a0101,0xb1a0b01000000000c000c00) .e .e)) (.nd (1466,false,[(2,2,0,1),(2,0,0,1),(0,0,0,1)],0xa0a0101000000000a0a0101,0xb0a0b01000000000c000000) (.nd (1465,false,[(4,2,0,1),(3,0,0,1),(0,0,0,1)],0x20201010000000002020101,0xb120b01000000000c000000) .e .e) .e)))) (.nd (1513,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000000000000000c000000) (.nd (1492,false,[(0,0,0,0)],0x101010100000000010a010a,0x10000000000000001000000) (.nd (1488,false,[(0,0,0,0)],0x101010100000000010a010a,0x10000000000000001000000) (.nd (1476,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010100010100000101010001010000) (.nd (1474,false,[(0,0,0,0)],0x10101010101010101010100010a010a,0x1010000010100000101000001010000) .e .e) (.nd (1478,false,[(0,0,0,0)],0x10101010101010101010100010a010a,0x1010100010101000101000001010000) .e .e)) (.nd (1490,false,[(0,0,0,0)],0x101010100000000010a010a,0x10000000000000001000000) (.nd (1489,false,[(0,0,0,0)],0x101010100000000010a010a,0x10000000000000001000000) .e .e) (.nd (1491,false,[(0,0,0,0)],0x101010100000000010a010a,0x10000000000000001000000) .e .e))) (.nd (1504,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010100000101010101010000) (.nd (1494,false,[(0,0,0,0)],0x101010100000000010a010a,0x10000000000000001000000) (.nd (1493,false,[(0,0,0,0)],0x101010100000000010a010a,0x10000000000000001000000) .e .e) (.nd (1495,false,[(0,0,0,0)],0x101010100000000010a010a,0x10000000000000001000000) .e .e)) (.nd (1512,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000000000000000c000000) (.nd (1506,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010100000101010101000000) .e .e) .e))) (.nd (1528,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000000000000000c000000) (.nd (1521,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000000) (.nd (1515,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000000000000000c000000) (.nd (1514,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000000000000000c000000) .e .e) (.nd (1520,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010100000001000000) .e .e)) (.nd (1523,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000000) (.nd (1522,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000000) .e .e) .e)) (.nd (1792,false,[(0,0,0,0)],0x10101010a010a01,0x101010100000000) (.nd (1530,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000000000000000c000000) (.nd (1529,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000000000000000c000000) .e .e) (.nd (1531,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b1b0b000000002a0c1b0c,0xb000000000000000c000000) .e .e)) (.nd (1794,false,[(0,0,0,0)],0x101010100010000010101010a010a01,0x1010101000000000101010100000000) (.nd (1793,false,[(0,0,0,0)],0x10101010a010a01,0x101010100000000) .e .e) .e))))
def cpm5 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (1360,false,[(0,0,0,0)],0x101010100000000010a010a,0x10001000000000001000100) cps3 cps4
def cpm6 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (801,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) cpm2 cpm5
def cps7 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (1832,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010001) (.nd (1810,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101000000000101010100000000) (.nd (1803,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) (.nd (1799,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],0x3a3a3a1b0c3a0c1b,0x2a0b2b0b000c0000) (.nd (1797,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0x1a1a1a1b0c1a0c1b,0xa0b0b0b000c000c) (.nd (1796,false,[(0,0,0,0)],0x10101010a010a01,0x101010100000000) .e .e) (.nd (1798,false,[(0,0,0,0)],0x101010100010000010101010a010a01,0x1010101000000000101010100000000) .e .e)) (.nd (1801,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) (.nd (1800,false,[(0,0,0,0)],0x10101010a010a01,0x101010100000000) .e .e) (.nd (1802,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) .e .e))) (.nd (1807,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a001b0c2a0c1b,0x1a0b1b0b000c0000) (.nd (1805,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a001b0c1a0c1b,0xa0b0b0b000c000c) (.nd (1804,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) .e .e) (.nd (1806,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) .e .e)) (.nd (1809,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) (.nd (1808,false,[(0,0,0,0)],0x101010100010000010101010a010a01,0x1010101000000000101010100000000) .e .e) .e))) (.nd (1819,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) (.nd (1816,false,[(0,0,0,0)],0x10101010a010a01,0x101010100000000) (.nd (1812,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101000000000101010100000000) (.nd (1811,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101000000000101010100000000) .e .e) (.nd (1814,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101000000000101010100000000) .e .e)) (.nd (1818,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101000000000101010100000000) (.nd (1817,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) .e .e) .e)) (.nd (1825,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) (.nd (1822,false,[(0,0,0,0)],0x101000000010000010100000a010a01,0x1010101000000000101010100000000) (.nd (1820,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) .e .e) (.nd (1824,false,[(0,0,0,0)],0x10101010a010a01,0x101010100000000) .e .e)) (.nd (1827,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) (.nd (1826,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101000000000101010100000000) .e .e) .e)))) (.nd (1929,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a0000000000000000) (.nd (1851,false,[(2,0,3,0),(0,0,2,0)],0x1200000b120b22,0x2020202000b0000) (.nd (1842,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101000000000101010100000000) (.nd (1840,false,[(0,0,0,0)],0x101010100010000010101010a010a01,0x1010101000000000101010100000000) (.nd (1835,false,[(2,0,5,0),(0,0,2,0)],0x2200000b220b32,0x2020202000b000b) .e .e) (.nd (1841,false,[(0,0,0,0)],0x101010100010001010101010a010a01,0x1010101000000000101010100000000) .e .e)) (.nd (1848,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010000) (.nd (1843,false,[(0,0,0,0)],0x101000000010000010100000a010a01,0x1010101000000000101010100000000) .e .e) (.nd (1850,false,[(4,0,5,1),(3,0,0,1),(0,0,0,1)],0x121212010b120b00121200000c120c01,0x2020201000200000202020100020000) .e .e))) (.nd (1926,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101010101010000000000000000) (.nd (1924,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101010101010000000000000000) (.nd (1920,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101010101010000000000000000) .e .e) (.nd (1925,false,[(0,0,0,0)],0x101010100010000010101010a010a01,0x1010101010101010100010001000100) .e .e)) (.nd (1928,false,[(6,0,9,1),(0,0,0,1),(0,0,0,1)],0xa1a0a010b1a0b010a1a0a000c1a0c01,0x3a3a0a010b3a0b010000000000000000) (.nd (1927,false,[(0,0,0,0)],0x101010100010000010101000a010a01,0x1010101010101010100000001000000) .e .e) .e))) (.nd (1937,false,[(0,4,0,1),(0,0,0,1),(0,0,0,1)],0xb3a0b1b000000000c3a0c1b,0x2a0b2b0b0000000000000000) (.nd (1934,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb000b00000000000c1a0c01,0xb1a0b010000000000000000) (.nd (1931,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a0000000000000000) (.nd (1930,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb1a0b010000000000000000) .e .e) (.nd (1933,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) .e .e)) (.nd (1936,false,[(4,0,5,1),(0,0,0,1),(0,0,0,1)],0xa0a0a010b0a0b010a0a00000c0a0c01,0x1a1a01011a1a01010000000000000000) (.nd (1935,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000000) .e .e) .e)) (.nd (1941,false,[(4,0,0,1),(0,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0x1a1a0101000000001a000100) (.nd (1939,false,[(0,4,0,1),(0,0,0,1),(0,0,0,1)],0xb3a0b1b000000000c3a0c1b,0x2a0b2b0b0000000000000000) (.nd (1938,false,[(4,0,0,1),(0,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0x1a1a01010000000000000000) .e .e) (.nd (1940,false,[(6,0,5,1),(0,0,0,1),(0,0,0,0)],0x1202120113021301120200000c020c01,0x22220101222201010000000000000000) .e .e)) (.nd (1943,false,[(8,0,0,1),(0,0,0,1),(0,0,0,0)],0x13321312000000000c320c12,0x420262020000000042000000) (.nd (1942,false,[(4,0,0,1),(0,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0x1a0a01010000000000000000) .e .e) .e))))
def cps8 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (2089,false,[(1,3,0,0),(0,2,0,0)],0x202010102020101,0x12120301000b000b) (.nd (1970,false,[(2,2,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xa0a01010000000000000000) (.nd (1952,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101010101010000000000000000) (.nd (1948,false,[(4,0,3,1),(2,0,0,1),(0,0,0,1)],0x1a0a00000b0a00001a0a00000c0a0c01,0x1a1a1a010b1a0b010000000000000000) (.nd (1946,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb0a0b010000000000000000) (.nd (1945,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a0000000000000000) .e .e) (.nd (1947,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a0000000000000000) .e .e)) (.nd (1950,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb000000000000000c0a0c01,0xb0a0b010000000000000000) (.nd (1949,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000b00) .e .e) (.nd (1951,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000000) .e .e))) (.nd (1963,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000b00) (.nd (1961,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) (.nd (1954,false,[(7,1,0,2),(0,0,0,1),(0,0,0,0)],0x4202420113021301420200000c020c01,0x22220101222201010000000000000000) .e .e) (.nd (1962,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb1a0b01000000000c000c00) .e .e)) (.nd (1969,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0xb000b00000000000c3a0c1b,0x2a0b1b0b0000000000000000) (.nd (1968,false,[(0,0,0,0)],0x101010100010000010100000a010a01,0x1010101010101010000000000000000) .e .e) .e))) (.nd (2055,false,[(2,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a2a1b012a2a1b01,0x2a0b010b000c0000) (.nd (1978,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb0a0b01000000000c000000) (.nd (1976,false,[(4,0,5,1),(2,0,0,1),(0,0,0,1)],0xa0a0a01000a00000a0a0a000c0a0c01,0x1a1a1a010b1a0b011a1a00000c1a0000) (.nd (1971,false,[(0,2,0,1),(0,0,0,1),(0,0,0,1)],0xb000000000000000c3a0c1b,0x2a0b1b0b0000000000000000) .e .e) (.nd (1977,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000000) .e .e)) (.nd (2053,false,[(2,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a1a0b011a1a0b01,0x1a0b010b000c000c) (.nd (1979,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000000) .e .e) .e)) (.nd (2071,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0x1010101010101001b2a1b011b2a1b01,0x101010101010000010b010b010c0000) (.nd (2063,false,[(2,3,1,0),(0,0,1,0),(0,0,1,0)],0x2a2a1b012a2a1b01,0x320b010b000c0000) (.nd (2061,false,[(2,3,1,0),(0,3,1,0),(0,0,1,0)],0x1212030112120301,0x1a0b010b000c000c) .e .e) (.nd (2069,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0x1010101010101011b2a1b011b2a1b01,0x101010101010101010b010b010c010c) .e .e)) (.nd (2079,false,[(2,4,1,0),(0,0,1,0),(0,0,1,0)],0x2a2a1b012a2a1b01,0x3a0b3a0b000c0000) (.nd (2077,false,[(2,4,1,0),(0,3,1,0),(0,0,1,0)],0x1212030112120301,0x220b220b000c000c) .e .e) .e)))) (.nd (2127,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b0000) (.nd (2119,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0x2a0b1b0b000c0000) (.nd (2115,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a0b1b0b1a0c1b0c,0x1a1b0b1b00000000) (.nd (2112,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0x21a031b00000000) (.nd (2105,false,[(1,5,0,0),(0,0,0,0)],0x202010102020101,0x22122201000b0000) .e .e) (.nd (2113,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xa0b0b0b00000000) .e .e)) (.nd (2117,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xa0b0b0b000c000c) (.nd (2116,false,[(2,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a0b010b1a0c010c,0x1a1a0b0100000000) .e .e) (.nd (2118,false,[(1,7,2,0),(0,2,1,0),(0,0,0,0)],0x125201011252010112130113120c010c,0x32320101000000001232130100000000) .e .e))) (.nd (2124,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb000b2a0c010c,0xb1a0b0100000000) (.nd (2121,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a00000000) (.nd (2120,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb1a0b1b00000000) .e .e) (.nd (2123,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a00000000) .e .e)) (.nd (2126,false,[(1,5,2,0),(0,1,1,0),(0,1,1,0)],0xa3a01010a3a01010a0b010b0a0c010c,0x1a1a010100000000031a030100000000) (.nd (2125,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) .e .e) .e))) (.nd (2134,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101000000000101010100000000) (.nd (2131,false,[(0,6,1,9),(0,0,1,1),(0,0,1,0)],0x1a0a1a1a1a0a1a1a1a0b1b001a0c1b0c,0x3a3a3a3a000000003a0b3a0b00000000) (.nd (2129,false,[(0,4,1,3),(0,4,1,3),(0,0,1,0),(0,0,1,0)],0x1a2a13231a2a13231a0c1c0c1a0d1c0d,0x2a2a2323000000002a0c230c00000000) (.nd (2128,false,[(0,4,1,5),(0,4,1,5),(0,0,1,1),(0,0,1,0)],0x2a2a2b2b2a2a2b2b2a0c2c0c2a0d2c0d,0x3a3a3b3b000000003a3a3b1c00000000) .e .e) (.nd (2130,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101000000000101010100000000) .e .e)) (.nd (2133,false,[(0,4,1,5),(0,4,1,5),(0,0,1,1),(0,0,1,0)],0x1a1a1b1b1a1a1b1b1a001c001a0d1c0d,0x2a2a2b2b2a2a2b2b2a0c2b0c2a0d2b0d) (.nd (2132,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101000000000101010100000000) .e .e) .e)) (.nd (2140,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb00002a0c010c,0xb1a0b0100000000) (.nd (2137,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a00000000) (.nd (2136,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xb1a0b1b00000000) .e .e) (.nd (2139,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a00000000) .e .e)) (.nd (2143,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b0000) (.nd (2141,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b000b) .e .e) .e))))
def cpm9 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (1944,false,[(4,0,3,1),(2,0,0,1),(0,0,0,1)],0x1a0a1a010b0a00001a0a00000c0a0c01,0x1a1a1a010b1a0b010000000000000000) cps7 cps8
def cps10 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (2255,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b0000) (.nd (2181,false,[(1,7,2,0),(1,7,2,0),(0,3,1,0),(0,0,0,0)],0x23230101232201010b230c010b220c01,0x34301010343010103140114030d010d) (.nd (2160,false,[(0,6,1,5),(0,6,1,5),(0,0,1,0),(0,0,1,0)],0x2232233322322333220c2c0c220d2c0d,0x4242434300000000423a431c00000000) (.nd (2152,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0x21a031b001a001b) (.nd (2146,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101000000000101010100000000) (.nd (2145,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xb000b0a0c0b0c,0xa0b0b0b00000000) .e .e) (.nd (2147,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xb00001a0c1b0c,0x1a1b1b1b00000000) .e .e)) (.nd (2154,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101000100010101010100010001) (.nd (2153,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) .e .e) (.nd (2155,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b000b) .e .e))) (.nd (2169,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b0000) (.nd (2162,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101000000000101010100000000) (.nd (2161,false,[(0,4,1,3),(0,4,1,3),(0,0,1,0),(0,0,1,0)],0x1a2a13231a2a13231a0c1c0c1a0d1c0d,0x2a2a2323000000002a0c230c00000000) .e .e) (.nd (2168,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0x1a1a1a1b001a0000) .e .e)) (.nd (2171,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b0000) (.nd (2170,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101000100000101010100010000) .e .e) .e))) (.nd (2245,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0x2a0b1b0b000c000c) (.nd (2241,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0x2a0b1b0b00000000) (.nd (2199,false,[(0,0,1,0),(0,0,1,0)],0x101010101010101000000001a011a01,0x101010101010000010a010a010b0000) (.nd (2197,false,[(0,0,1,0),(0,0,0,0)],0x1010101010101010000000022012201,0x10101010101010101120112010b010b) .e .e) (.nd (2240,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b2b0b2a0c2b0c,0x3a3a1b1b00000000) .e .e)) (.nd (2244,false,[(2,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b010b2a0c010c,0x2a2a1b0100000000) (.nd (2243,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0x2a0b1b0b00000000) .e .e) .e)) (.nd (2251,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a00000000) (.nd (2248,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b2b0b2a0c2b0c,0xb3a0b1b00000000) (.nd (2247,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0x2a0b1b0b000c0000) .e .e) (.nd (2249,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a00000000) .e .e)) (.nd (2253,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) (.nd (2252,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb000b2a0c010c,0xb1a0b0100000000) .e .e) .e)))) (.nd (2275,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0xb00002a0c1b0c,0x2a0b1b0b00000000) (.nd (2268,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb00002a0c010c,0xb1a0b0100000000) (.nd (2264,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b2b0b2a0c2b0c,0xb3a0b1b00000000) (.nd (2260,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101000000000101010100000000) (.nd (2258,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101000000000101010100000000) .e .e) (.nd (2262,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101000000000101010100000000) .e .e)) (.nd (2266,true,[(10,0,1,3),(0,0,1,0),(0,0,0,0)],0x620282026202000062130000620c820c,0x52525222000000001352132200000000) (.nd (2265,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a00000000) .e .e) (.nd (2267,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a00000000) .e .e))) (.nd (2272,false,[(2,2,1,0),(0,0,1,0),(0,0,1,0)],0x3a0b2b0b3a0c2b0c,0x3a3a2b1b00000000) (.nd (2270,false,[(4,0,1,3),(0,0,1,0),(0,0,0,0)],0x320200003202000032130000320c010c,0x22222201000000001322130100000000) (.nd (2269,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b000b) .e .e) (.nd (2271,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b0000) .e .e)) (.nd (2274,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101000000000101010100000000) (.nd (2273,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0xb000b2a0c1b0c,0x2a0b1b0b00000000) .e .e) .e))) (.nd (2297,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b0000) (.nd (2283,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b000b) (.nd (2281,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) (.nd (2280,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b2b0b2a0c2b0c,0x1a3a1b1b003a001b) .e .e) (.nd (2282,false,[(0,0,0,0)],0x10101010101010101000000010a010a,0x1010101000100010101010100010001) .e .e)) (.nd (2296,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b2b0b2a0c2b0c,0x3a3a3a1b003a0000) (.nd (2290,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101000000000101010100000000) .e .e) .e)) (.nd (2311,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],0x3a3a1b1b3a3a1b1b,0x2a0b2b0b000c0000) (.nd (2299,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b0000) (.nd (2298,false,[(0,0,0,0)],0x10101010101010001000000010a010a,0x1010101000100000101010100010000) .e .e) (.nd (2309,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0x21a031b021a031b,0xa0b0b0b000c000c) .e .e)) (.nd (2319,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a001b2a2a1b1b,0x1a0b1b0b000c0000) (.nd (2317,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a001b0a1a0b1b,0xa0b0b0b000c000c) .e .e) .e))))
def cps11 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (2401,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xb000b0a0c0b0c,0xa0b0b0b000c000c) (.nd (2381,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) (.nd (2372,false,[(0,0,0,0)],0x1010101010a010a,0x101010100010001) (.nd (2368,false,[(0,0,0,0)],0x1010101010a010a,0x101010100010001) (.nd (2347,false,[(2,0,5,0),(0,0,2,0)],0x22000032224232,0x2020202000b000b) (.nd (2327,false,[(0,0,1,0),(0,0,1,0)],0x101010101010100000000001a1a1a1a,0x101010101010000010a010a010b0000) .e .e) (.nd (2363,false,[(2,0,3,0),(0,0,2,0)],0x12000022123222,0x2020202000b0000) .e .e)) (.nd (2370,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) (.nd (2369,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xa0b0b0b000c000c) .e .e) (.nd (2371,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0x2a0b1b0b000c000c) .e .e))) (.nd (2377,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) (.nd (2374,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101010101010101010100010001) (.nd (2373,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xa0b0b0b000c000c) .e .e) (.nd (2375,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0x2a0b1b0b000c000c) .e .e)) (.nd (2380,false,[(1,5,0,0),(0,1,0,0)],0x2200010a0b010b,0x12120b0100120001) (.nd (2379,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) .e .e) .e))) (.nd (2390,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010101010101000100) (.nd (2386,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010101010101000100) (.nd (2383,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) (.nd (2382,false,[(1,7,4,0),(0,1,2,0),(0,0,2,0)],0x1a6a011b1a6a01141a1a01011a0c010c,0x2a2a0b012a2a0101022a04010c2a0c01) .e .e) (.nd (2384,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101000100010101010100010001) .e .e)) (.nd (2389,false,[(0,0,1,0),(0,0,1,0)],0x101010101010101000000001a0b1a0b,0x101010101010101010a010a010b010b) (.nd (2388,false,[(0,0,0,0)],0x10101010000000000000000010a010a,0x1010101000100010101010100000000) .e .e) .e)) (.nd (2397,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b000b) (.nd (2393,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) (.nd (2391,false,[(0,0,1,0),(0,0,1,0)],0x101010101010100000000001a0b1a0b,0x101010101010001010a010a010b0000) .e .e) (.nd (2395,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b0000) .e .e)) (.nd (2400,false,[(0,0,0,0)],0x1010101010a010a,0x101010100010001) (.nd (2399,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b0000) .e .e) .e)))) (.nd (2447,false,[(0,2,5,5),(0,0,1,2),(0,0,1,0)],0x324232423242324232421b4232421b42,0x1212121212121212120b120b0c0c0000) (.nd (2416,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101000100010101010100010001) (.nd (2409,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) (.nd (2403,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0xb00002a0c1b0c,0x2a0b1b0b000c0000) (.nd (2402,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010101010101000100) .e .e) (.nd (2408,false,[(0,0,0,0)],0x1010101010a010a,0x101010100010001) .e .e)) (.nd (2411,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b000b) (.nd (2410,false,[(0,6,3,1),(0,0,3,1),(0,0,3,1),(0,0,0,1)],0x3a3a3b0b3a0c3b0c000000003a0d3b0d,0xa4a0b1b0c4a0c1c0a4a0b1b0d4a0d1c) .e .e) .e)) (.nd (2425,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) (.nd (2418,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010101010101000100) (.nd (2417,false,[(0,6,3,5),(0,6,3,5),(0,0,1,0),(0,0,1,0)],0x1a3a13331a3a13331a0c1c0c1a0d1c0d,0x2a2a23232a2a23232a0c230c2a0d230d) .e .e) (.nd (2424,false,[(0,0,0,0)],0x1010101010a010a,0x101010100010001) .e .e)) (.nd (2445,false,[(0,2,3,3),(0,2,3,3),(0,2,1,0),(0,0,1,0)],0x223223332232233322320c3322320c33,0x1212131312121313120c130c0d0d0d0d) (.nd (2427,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b0000) .e .e) .e))) (.nd (2497,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0x2a0b1b0b000c0000) (.nd (2488,false,[(0,0,0,1),(0,0,0,1)],0x10101010000000001010101011a0101,0x10101010a010a01010101010b010000) (.nd (2455,false,[(0,0,1,0),(0,0,1,0)],0x101010101010101000000001a011a01,0x101010101010101010a010a010b0000) (.nd (2453,false,[(0,0,1,0),(0,0,0,0)],0x1010101010101010000000022012201,0x10101010101010101120112010b010b) .e .e) (.nd (2475,false,[(2,0,5,5),(0,0,0,1),(0,0,0,0)],0x42320000423200004232000042325242,0x1212021213121312121212120c0c0c0c) .e .e)) (.nd (2496,false,[(0,0,0,0)],0x1010101010a010a,0x101010100010000) (.nd (2491,false,[(2,0,3,3),(0,0,0,1),(0,0,0,0)],0x32220000322200003222000032224232,0x1212120013121312121212120c0c0000) .e .e) .e)) (.nd (2501,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a1b0b1b1a0c0b0c,0x1a0b1b0b000c000c) (.nd (2499,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0x2a0b1b0b000c0000) (.nd (2498,false,[(0,0,0,0)],0x10101010101010001010101010a010a,0x1010101010100000101010101010000) .e .e) (.nd (2500,false,[(0,0,0,0)],0x1010101010a010a,0x101010100010000) .e .e)) (.nd (2503,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a0b1b0b2a0c1b0c,0x2a0b1b0b000c0000) (.nd (2502,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101010101000101010100010000) .e .e) .e))))
def cpm12 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (2325,false,[(0,0,1,0),(0,0,1,0)],0x101010101010101000000001a1a1a1a,0x101010101010101010a010a010b010b) cps10 cps11
def cpm13 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (2144,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0xa0b0b0b0a0c0b0c,0xa1a0b1b00000000) cpm9 cpm12
def cpm14 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (1795,false,[(0,0,0,0)],0x10101010a010a01,0x101010100000000) cpm6 cpm13
def cps15 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (2565,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb000b000c000c) (.nd (2527,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b0000) (.nd (2518,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101000101010101000000) (.nd (2512,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101000100000101010100010000) (.nd (2509,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) (.nd (2507,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b0000) .e .e) (.nd (2511,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b0000) .e .e)) (.nd (2516,false,[(0,0,0,0)],0x10101010000000000000000010a010a,0x1010101000100000101010100000000) (.nd (2514,false,[(0,0,0,0)],0x10101010101010000000000010a010a,0x1010101010100000101010101000000) .e .e) (.nd (2517,false,[(0,0,1,0),(0,0,1,0)],0x101010101010101000000001a0b1a0b,0x101010101010101010a010a010b010b) .e .e))) (.nd (2524,false,[(4,0,3,0),(0,0,0,0)],0x20000320b010b,0x1212120100120000) (.nd (2521,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b0000) (.nd (2519,false,[(0,0,1,0),(0,0,1,0)],0x101010101010100000000001a0b1a0b,0x101010101010000010a010a010b0000) .e .e) (.nd (2523,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b0000) .e .e)) (.nd (2526,true,[(8,0,5,7),(0,0,0,2)],0x520200005202000052020000520b010b,0x2222220122222200222222010b220000) (.nd (2525,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b000b) .e .e) .e))) (.nd (2539,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b000b) (.nd (2531,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0xb00002a0c1b0c,0x2a0b1b0b000c0000) (.nd (2529,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0xb000b2a0c1b0c,0x2a0b1b0b000c0000) (.nd (2528,false,[(0,0,0,0)],0x1010101010a010a,0x101010100010000) .e .e) (.nd (2530,false,[(0,0,0,0)],0x10101010101010000000000010a010a,0x1010101010100000101010101000000) .e .e)) (.nd (2537,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b000b) (.nd (2536,false,[(0,0,0,0)],0x1010101010a010a,0x101010100010001) .e .e) .e)) (.nd (2553,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b0000) (.nd (2546,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010101010101000000) (.nd (2544,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101000100000101010100010000) .e .e) (.nd (2552,false,[(0,0,0,0)],0x1010101010a010a,0x101010100010000) .e .e)) (.nd (2561,false,[(1,5,0,0),(0,2,0,0)],0xa0a03010b0a0b01,0x1a0001000b000b) (.nd (2555,false,[(0,0,1,0),(0,0,1,0)],0xa00001a0b1a0b,0xa0a0a0a000b0000) .e .e) .e)))) (.nd (2588,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010001) (.nd (2580,false,[(0,0,0,0)],0x101010100000000010101010a010a01,0x1010101000100010101010100010001) (.nd (2575,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb000b000c000c) (.nd (2569,false,[(1,5,0,0),(0,2,0,0)],0xa0a03010b0a0b01,0x1a0001000b000b) (.nd (2567,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb000b000c000c) .e .e) (.nd (2573,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb000b000c000c) .e .e)) (.nd (2577,false,[(1,5,0,0),(0,2,0,0)],0xa0a03010b0a0b01,0x1a0001000b000b) (.nd (2576,false,[(0,0,0,0)],0x10101010a010a01,0x1000100010001) .e .e) (.nd (2578,false,[(0,0,0,0)],0x101010101010101010101010a010a01,0x1010101010101010101010101010101) .e .e))) (.nd (2584,false,[(0,0,0,0)],0x10101010a010a01,0x1000100010001) (.nd (2582,false,[(0,0,0,0)],0x101010101010101010101010a010a01,0x1010101010101010101010101010101) (.nd (2581,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb000b000c000c) .e .e) (.nd (2583,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb000b000c000c) .e .e)) (.nd (2586,false,[(1,9,0,6),(0,0,0,1),(0,0,0,0)],0x202020113021301020201010c020c01,0x2232220113321301123212010c320c01) (.nd (2585,false,[(1,5,0,0),(0,2,0,0)],0xa0a03010b0a0b01,0x1a0001000b000b) .e .e) .e))) (.nd (2610,false,[(0,0,0,0)],0x101010101010101010101010a010a01,0x1010101010101010101010101010101) (.nd (2601,false,[(1,5,0,0),(0,2,0,0)],0xa0a03010b0a0b01,0x1a0001000b000b) (.nd (2591,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb000b000c000c) (.nd (2589,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb000b000c000c) .e .e) (.nd (2593,false,[(1,5,0,0),(0,2,0,0)],0xa0a03010b0a0b01,0x1a0001000b000b) .e .e)) (.nd (2609,false,[(1,5,0,0),(0,2,0,0)],0xa0a03010b0a0b01,0x1a0001000b000b) (.nd (2608,false,[(0,0,0,0)],0x10101010a010a01,0x1000100010001) .e .e) .e)) (.nd (2693,false,[(1,5,2,0),(1,5,2,0),(0,2,1,0),(0,1,1,0)],0x1313010113120101041304010d120d01,0x333010103330101030c010c030d010d) (.nd (2617,false,[(1,5,0,0),(0,2,0,0)],0xa0a03010b0a0b01,0x1a0001000b000b) (.nd (2616,false,[(0,0,0,0)],0x10101010a010a01,0x1000100010001) .e .e) (.nd (2689,false,[(1,7,4,0),(0,1,2,0),(0,0,2,0)],0x2a2a0b012a2a0101022a04010c2a0c01,0x1a6a011b1a6a01141a1a01011a0c010c) .e .e)) (.nd (2699,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) (.nd (2697,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) .e .e) .e))))
def cps16 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (2825,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) (.nd (2717,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) (.nd (2710,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10001000000000001000100) (.nd (2706,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10001000000000001000100) (.nd (2704,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10001000000000001000100) (.nd (2703,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) .e .e) (.nd (2705,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10001000000000001000100) .e .e)) (.nd (2708,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10001000000000001000100) (.nd (2707,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10001000000000001000100) .e .e) (.nd (2709,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10001000000000001000100) .e .e))) (.nd (2714,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) (.nd (2712,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) (.nd (2711,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10001000000000001000100) .e .e) (.nd (2713,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) .e .e)) (.nd (2716,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) (.nd (2715,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) .e .e) .e))) (.nd (2738,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000100) (.nd (2731,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) (.nd (2719,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) (.nd (2718,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) .e .e) (.nd (2729,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) .e .e)) (.nd (2737,false,[(4,4,0,3),(0,4,0,3),(0,4,0,3),(0,0,0,0)],0x3220401000000000d220d01,0x131314140000000013001400) (.nd (2736,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101010100010001000100) .e .e) .e)) (.nd (2747,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) (.nd (2745,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) (.nd (2744,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) .e .e) (.nd (2746,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) .e .e)) (.nd (2823,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],0xb3a0b1b0c3a0c1b,0x2a0b2b0b000c000c) (.nd (2821,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0xb1a0b1b0c1a0c1b,0xa0b0b0b000c000c) .e .e) .e)))) (.nd (2851,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) (.nd (2838,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101010101010101000100) (.nd (2832,false,[(0,0,0,0)],0x101010100000000010101010a010a01,0x1010101000100010101010100010001) (.nd (2829,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a001b0c1a0c1b,0xa0b0b0b000c000c) (.nd (2827,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) .e .e) (.nd (2831,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a001b0c2a0c1b,0x1a0b1b0b000c0000) .e .e)) (.nd (2836,false,[(0,0,0,0)],0x101010100000000000000000a010a01,0x1010101000100010101010100000000) (.nd (2834,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101010101010101000100) .e .e) (.nd (2837,false,[(0,0,1,0),(0,0,1,0)],0x101010101010101000000000b1a0b1a,0x101010101010101010a010a010b010b) .e .e))) (.nd (2843,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) (.nd (2840,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010001) (.nd (2839,false,[(0,0,1,0),(0,0,0,0)],0x101010101010101000000000b220b22,0x10101010101010101120112010b0100) .e .e) (.nd (2841,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) .e .e)) (.nd (2849,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) (.nd (2844,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) .e .e) .e))) (.nd (2953,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) (.nd (2872,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010001) (.nd (2864,false,[(0,0,0,0)],0x101010100000000010101010a010a01,0x1010101000100010101010100010001) (.nd (2859,false,[(2,0,5,0),(0,0,2,0)],0x2200000b220b32,0x2020202000b000b) .e .e) (.nd (2866,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101010101010101000100) .e .e)) (.nd (2875,false,[(2,0,3,0),(0,0,2,0)],0x1200000b120b22,0x2020202000b0000) (.nd (2874,false,[(6,0,9,1),(0,0,0,1),(0,0,0,1)],0x3a3a0a010b3a0b01000000000c3a0c01,0xa1a0a010b1a0b010a1a0a010c1a0c00) .e .e) .e)) (.nd (2960,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101010100010001000100) (.nd (2957,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) (.nd (2955,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) .e .e) (.nd (2959,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) .e .e)) (.nd (2964,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101010100010001000100) (.nd (2962,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000100) .e .e) .e))))
def cpm17 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (2701,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000b00000000000c000c00) cps15 cps16
def cps18 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (3142,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) (.nd (3000,false,[(0,0,0,1),(0,0,0,1)],0x101010100000000010101010b1a0b01,0x10101010a010a01010101010b010001) (.nd (2975,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000000) (.nd (2970,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb1a0b01000000000c000c00) (.nd (2967,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000100) (.nd (2966,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000100) .e .e) (.nd (2969,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) .e .e)) (.nd (2973,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000b00) (.nd (2971,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000000) .e .e) (.nd (2974,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb000000000000000c1a0c01,0xb1a0b01000000000c000000) .e .e))) (.nd (2992,false,[(0,0,0,0)],0x101010100000000000000000a010a01,0x1010101010101010100010000000000) (.nd (2985,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) (.nd (2977,true,[(0,8,7,5),(0,8,7,5),(0,0,2,0)],0x252035302520353025203530c520c53,0x222223232222232322222323220c230c) .e .e) (.nd (2987,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000b00) .e .e)) (.nd (2994,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000100) (.nd (2993,false,[(0,4,0,3),(0,4,0,3),(0,0,0,0)],0x2000300000000000c320c33,0x121213130000000012001300) .e .e) .e))) (.nd (3130,false,[(6,0,5,1),(6,0,5,1),(0,0,0,1),(0,0,0,0)],0x23230101232301012322010123220101,0x1303130114031401130300000d030000) (.nd (3112,false,[(0,0,0,1),(0,0,0,0)],0x1010101000000000101010122010101,0x101010112011201010101010b010b01) (.nd (3002,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb1a0b01000000000c000c00) (.nd (3001,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) .e .e) (.nd (3003,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000000) .e .e)) (.nd (3128,false,[(0,0,0,1),(0,0,0,1)],0x101010100000000010101011a010101,0x10101010a010a01010100000b010000) (.nd (3114,false,[(1,5,0,2),(1,5,0,2),(0,3,0,1),(0,0,0,1)],0x3030101030301010302010103020101,0x31301010c130c01031301010d130d01) .e .e) .e)) (.nd (3139,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) (.nd (3137,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) (.nd (3136,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) .e .e) (.nd (3138,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) .e .e)) (.nd (3141,false,[(0,4,1,5),(0,4,1,5),(0,0,1,1),(0,0,1,0)],0x2a2a2b2b2a2a2b2b2a0c2b0c2a0d2b0d,0x1a1a1b1b1a1a1b1b1a001c001a001c00) (.nd (3140,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) .e .e) .e)))) (.nd (3158,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) (.nd (3151,false,[(0,2,0,5),(0,0,0,2)],0x2200220000000000220b220b,0x2020202000000000b000000) (.nd (3147,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) (.nd (3145,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) (.nd (3144,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) .e .e) (.nd (3146,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) .e .e)) (.nd (3149,false,[(0,2,0,3),(0,2,0,3),(0,0,0,2)],0x1200130000000000120c130c,0x2020303000000000c000c00) (.nd (3148,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) .e .e) (.nd (3150,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) .e .e))) (.nd (3155,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) (.nd (3153,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) (.nd (3152,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) .e .e) (.nd (3154,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) .e .e)) (.nd (3157,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) (.nd (3156,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) .e .e) .e))) (.nd (3166,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) (.nd (3162,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) (.nd (3160,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) (.nd (3159,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000000) .e .e) (.nd (3161,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) .e .e)) (.nd (3164,false,[(0,0,0,0)],0x10100000101000001000000010a010a,0x1010101010101010000000000000000) (.nd (3163,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) .e .e) .e)) (.nd (3171,false,[(0,0,0,0)],0x10100000101000001000000010a010a,0x1010101010101010000000000000000) (.nd (3169,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) (.nd (3168,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) .e .e) (.nd (3170,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) .e .e)) (.nd (3179,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a000000000000001a0c2a0c,0xb0a0b0a000000000c000c00) (.nd (3178,false,[(4,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a1a0101000000001a0c010c,0xb0a0b01000000000c000c00) .e .e) .e))))
def cps19 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (3281,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) (.nd (3265,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) (.nd (3240,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x10101011b2a0101010101011b2a0101,0x10101010b010b01010101010c010c01) (.nd (3194,false,[(4,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a1a0101000000001a0c010c,0xb0a0b01000000000c000000) (.nd (3186,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) (.nd (3185,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) .e .e) (.nd (3187,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) .e .e)) (.nd (3213,false,[(4,2,0,3),(0,2,0,3),(0,2,0,3),(0,0,0,2)],0x133214010000000013321401,0x3030404000000000d000d00) (.nd (3195,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a000000000000001a0c2a0c,0xb0a0b0a000000000c000000) .e .e) (.nd (3215,false,[(6,2,0,5),(0,2,0,5),(0,0,0,2)],0x235223010000000023522301,0x3030303000000000c000000) .e .e))) (.nd (3258,false,[(2,2,0,1),(0,0,0,1),(0,0,0,1)],0x1a1a0101000000001a1a0101,0xb1a0b01000000000c000000) (.nd (3243,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1b2a2b01000000001b2a2b01,0xc0b0c0b000000000d000d00) (.nd (3242,false,[(4,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a0a0101000000001a0a0101,0xb0a0b01000000000c000c00) .e .e) (.nd (3256,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0x10101011b1a0101010101001b1a0101,0x10101010b010b01010100000c010000) .e .e)) (.nd (3264,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101010101010000000000000000) (.nd (3259,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1b2a2b01000000001b2a2b01,0xc0b0c0b000000000d000000) .e .e) .e))) (.nd (3274,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) (.nd (3270,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101010101010000000000000000) (.nd (3267,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101010101010000000000000000) (.nd (3266,false,[(0,0,0,0)],0x10101010101010101000000010a010a,0x1010101010101010000000000000000) .e .e) (.nd (3268,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101010101010000000000000000) .e .e)) (.nd (3273,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) (.nd (3272,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) .e .e) .e)) (.nd (3278,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) (.nd (3276,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) (.nd (3275,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) .e .e) (.nd (3277,false,[(0,2,0,3),(0,2,0,3),(0,0,0,2)],0x1200130000000000120c130c,0x2020303000000000c000c00) .e .e)) (.nd (3280,false,[(0,0,0,0)],0x10101010101010101000000010a010a,0x1010101010101010000000000000000) (.nd (3279,false,[(0,2,0,5),(0,0,0,2)],0x2200220000000000220b220b,0x2020202000000000b000000) .e .e) .e)))) (.nd (3298,false,[(0,0,0,0)],0x10101010101010101000000010a010a,0x1010101010101010000000000000000) (.nd (3289,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) (.nd (3285,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) (.nd (3283,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) (.nd (3282,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) .e .e) (.nd (3284,false,[(0,0,0,0)],0x10101010101010101000000010a010a,0x1010101010101010000000000000000) .e .e)) (.nd (3287,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000000) (.nd (3286,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) .e .e) (.nd (3288,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101010101010000000000000000) .e .e))) (.nd (3294,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) (.nd (3291,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) (.nd (3290,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) .e .e) (.nd (3292,false,[(0,0,0,0)],0x10100000101000001000000010a010a,0x1010101010101010000000000000000) .e .e)) (.nd (3297,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) (.nd (3296,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101010101010000000000000000) .e .e) .e))) (.nd (3315,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) (.nd (3312,false,[(0,0,0,0)],0x10101010101000001000000010a010a,0x1010101010101010000000000000000) (.nd (3306,true,[(8,0,0,1),(0,0,0,1),(0,0,0,0)],0x4202620200000000420c620c,0x13321312000000000c000c00) (.nd (3299,false,[(0,0,0,0)],0x10100000101000001000000010a010a,0x1010101010101010000000000000000) .e .e) (.nd (3307,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a000000000000001a0c2a0c,0xb0a0b0a000000000c000c00) .e .e)) (.nd (3314,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000000000000) (.nd (3313,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) .e .e) .e)) (.nd (3341,false,[(0,2,1,3),(0,2,1,3),(0,0,0,0)],0x220023000022002322222323,0x12121313121313130c0c0c0c) (.nd (3323,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a000000000000001a0c2a0c,0xb0a0b0a000000000c000000) (.nd (3322,true,[(8,0,0,1),(0,0,0,1),(0,0,0,0)],0x4202620200000000420c620c,0x13321312000000000c000000) .e .e) (.nd (3333,false,[(0,4,1,5),(0,4,1,5),(0,0,1,1),(0,0,1,0)],0x3a3a3b3b000000003a3a3b1c3a3a3b1c,0x2a2a2b2b2a2a2b2b2a0c2c0c2a0d2c0d) .e .e)) (.nd (3349,false,[(0,0,1,0),(0,0,1,0)],0x10101010101010100000000011a011a,0x101010101010101010a010a010b010b) (.nd (3343,false,[(0,2,3,5),(0,2,3,5),(0,0,0,0)],0x330033000032003333323333,0x13131313121313130c0c0000) .e .e) .e))))
def cpm20 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (3184,false,[(0,0,0,0)],0x10101010101010101000100010a010a,0x1010101010101010000000000000000) cps18 cps19
def cpm21 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (2965,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000100) cpm17 cpm20
def cps22 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (3424,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101010101010101010100010001) (.nd (3405,false,[(0,2,0,3),(0,2,0,3),(0,0,0,2)],0x1200130000000000120c130c,0x2020303000000000c000c00) (.nd (3394,false,[(0,0,0,0)],0x10101010101010101010101010a010a,0x1010101010101010101010101010101) (.nd (3384,false,[(0,0,0,1),(0,0,0,1)],0x101010100000000010101011a010101,0x10101010a010a01010101010b010000) (.nd (3370,false,[(3,7,0,4),(0,3,0,1),(0,0,0,1)],0x2020101020201010000000002020101,0x121201010b120b01121201010c120c01) (.nd (3368,false,[(0,0,0,1),(0,0,0,0)],0x1010101000000000101010122010101,0x101010112011201010101010b010b01) .e .e) (.nd (3371,false,[(2,0,5,3),(2,0,5,3),(0,0,0,0)],0x320000000033000032334243,0x13121312131313130c0c0c0c) .e .e)) (.nd (3387,false,[(2,0,3,1),(2,0,3,1),(0,0,0,0)],0x220000000023000022233233,0x13121312131313130c0c0000) (.nd (3386,false,[(4,0,5,1),(0,0,0,1),(0,0,0,1)],0x1a1a01011a1a0101000000001a1a0101,0xa0a0a010b0a0b010a0a0a010c0a0000) .e .e) (.nd (3392,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101010101010101010100010001) .e .e))) (.nd (3401,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) (.nd (3397,false,[(0,4,1,3),(0,4,1,3),(0,0,1,0),(0,0,1,0)],0x2a2a2323000000002a0c230c2a0d230d,0x1a2a13231a2a13231a0c1c0c1a0d1c0d) (.nd (3396,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101010101010101010100010001) .e .e) (.nd (3398,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101010101010101010100010001) .e .e)) (.nd (3404,false,[(1,5,0,4),(1,5,0,2),(0,2,0,0)],0x1a2a01331a2201241a1b01011a0c010c,0x1a1a1b010a1a01010b0b04010c0b0c01) (.nd (3403,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) .e .e) .e))) (.nd (3412,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010100010001000100) (.nd (3409,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) (.nd (3407,false,[(0,2,0,5),(0,0,0,2)],0x2200220000000000220b220b,0x2020202000000000b000000) (.nd (3406,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) .e .e) (.nd (3408,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010100010001000100) .e .e)) (.nd (3411,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) (.nd (3410,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) .e .e) .e)) (.nd (3417,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) (.nd (3414,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) (.nd (3413,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) .e .e) (.nd (3415,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) .e .e)) (.nd (3422,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) (.nd (3419,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) .e .e) .e)))) (.nd (3498,false,[(4,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a1a0101000000001a1a0101,0xb0a0b01000000000c000c00) (.nd (3443,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) (.nd (3435,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a000000000000001a0c2a0c,0xb0a0b0a000000000c000c00) (.nd (3432,false,[(0,0,0,1),(0,0,0,1)],0x101010100000000010101011a0b010b,0x10101010a010a01010101010b010b01) (.nd (3426,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010101010101000100) .e .e) (.nd (3434,false,[(0,4,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b2b0b000000002a0c2b0c,0xb3a0b1b000000000c000c00) .e .e)) (.nd (3441,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) (.nd (3440,false,[(0,0,0,0)],0x10101010000000000000000010a010a,0x1010101010101010100010000000000) .e .e) (.nd (3442,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) .e .e))) (.nd (3469,false,[(0,2,0,3),(0,2,0,3),(0,0,0,2)],0x120013000000000012221323,0x2020303000000000c000c00) (.nd (3450,false,[(0,4,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b2b0b000000002a0c2b0c,0xb3a0b1b000000000c000c00) (.nd (3448,false,[(0,0,0,1),(0,0,0,1)],0x101010100000000010101001a0b010b,0x10101010a010a01010101000b010000) .e .e) (.nd (3451,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a000000000000001a0c2a0c,0xb0a0b0a000000000c000000) .e .e)) (.nd (3496,false,[(0,0,0,1),(0,0,0,1)],0x101010100000000010101011a1a0101,0x10101010a010a01010101010b010b01) (.nd (3471,false,[(0,2,0,5),(0,0,0,2)],0x220022000000000022322232,0x2020202000000000b000000) .e .e) .e))) (.nd (3524,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101010101010101010000010000) (.nd (3515,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a000000000000001a1a2a1a,0xb0a0b0a000000000c000000) (.nd (3512,false,[(0,0,0,1),(0,0,0,0)],0x1010101000000000101010022220101,0x101010112011201010100000b010000) (.nd (3499,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a000000000000001a1a2a1a,0xb0a0b0a000000000c000c00) .e .e) (.nd (3514,false,[(4,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a1a0101000000001a1a0101,0xb0a0b01000000000c000000) .e .e)) (.nd (3522,false,[(0,0,0,0)],0x10101010101010101010100010a010a,0x1010101010101010101000001010000) (.nd (3520,false,[(0,0,0,0)],0x10101010000000001010100010a010a,0x1010101010101010101000000010000) .e .e) .e)) (.nd (3531,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) (.nd (3526,false,[(0,0,0,0)],0x10101010000000001010100010a010a,0x1010101010101010101000000010000) (.nd (3525,false,[(0,6,1,9),(0,0,1,1),(0,0,1,0)],0x3a3a3a3a000000003a0b3a0b3a0c3a0c,0x1a0a1a1a1a0a1a1a1a0b1b001a0c1b00) .e .e) (.nd (3529,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) .e .e)) (.nd (3534,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) (.nd (3533,false,[(0,2,0,3),(0,2,0,3),(0,0,0,2)],0x1200130000000000120c130c,0x2020303000000000c000c00) .e .e) .e))))
def cps23 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (3590,false,[(0,0,0,0)],0x101010100000000010101010a010a01,0x1010100010101000101000000010000) (.nd (3562,false,[(0,4,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b2b0b000000002a0c2b0c,0xb3a0b1b000000000c000c00) (.nd (3543,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000000) (.nd (3539,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000000) (.nd (3537,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000000) (.nd (3536,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010100000001000000) .e .e) (.nd (3538,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000000) .e .e)) (.nd (3541,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000100) (.nd (3540,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010100000001000000) .e .e) (.nd (3542,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000000) .e .e))) (.nd (3552,false,[(0,0,0,0)],0x10101010000000001010101010a010a,0x1010101010101010101010100010000) (.nd (3547,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) (.nd (3545,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) .e .e) (.nd (3550,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) .e .e)) (.nd (3560,false,[(0,0,0,1),(0,0,0,1)],0x101010100000000010101011a0b010b,0x10101010a010a01010101010b010b01) (.nd (3554,false,[(0,0,0,0)],0x10101010101010100000000010a010a,0x1010101010101010101010101000000) .e .e) .e))) (.nd (3578,false,[(0,4,0,1),(0,0,0,1),(0,0,0,1)],0x2a0b2b0b000000002a0c2b0c,0xb3a0b1b000000000c000000) (.nd (3570,false,[(0,0,0,0)],0x101010100000000010a010a,0x10101010000000001000000) (.nd (3568,false,[(0,0,0,0)],0x10101010000000000000000010a010a,0x1010101010101010100000000000000) (.nd (3563,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a000000000000001a0c2a0c,0xb0a0b0a000000000c000c00) .e .e) (.nd (3569,false,[(0,0,0,0)],0x100010000000000010a010a,0x10101010000000000000000) .e .e)) (.nd (3576,false,[(0,0,0,1),(0,0,0,1)],0x101010100000000010101001a0b010b,0x10101010a010a01010100000b010000) (.nd (3571,false,[(0,0,0,0)],0x100000000000000010a010a,0x10101010000000000000000) .e .e) .e)) (.nd (3587,false,[(4,0,3,0),(0,0,0,0)],0x121212010b120b01,0x20000000b0000) (.nd (3584,false,[(0,0,0,0)],0x10101010a010a01,0x1000000010000) (.nd (3579,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0x1a000000000000001a0c2a0c,0xb0a0b0a000000000c000000) .e .e) (.nd (3586,false,[(0,0,0,0)],0x101010001010100010101010a010a01,0x1010000010100000101000001010000) .e .e)) (.nd (3589,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb0000000c0000) (.nd (3588,false,[(0,0,0,0)],0x10101010a010a01,0x101010000010000) .e .e) .e)))) (.nd (3610,false,[(6,0,5,3),(3,0,0,1),(0,0,0,1)],0x121212000b120b00121212010c120c01,0x220200000b020000220200000c020000) (.nd (3602,false,[(0,0,0,0)],0x101010001010100010101010a010a01,0x1010000010100000101000001010000) (.nd (3596,false,[(0,0,0,0)],0x10101010a010a01,0x101010000010000) (.nd (3592,false,[(0,0,0,0)],0x10101010a010a01,0x1000000010000) (.nd (3591,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb0000000c0000) .e .e) (.nd (3595,false,[(4,0,3,0),(0,0,0,0)],0x121212010b120b01,0x20000000b0000) .e .e)) (.nd (3599,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb0000000c0000) (.nd (3597,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb0000000c0000) .e .e) (.nd (3600,false,[(0,0,0,0)],0x10101010a010a01,0x1000000010000) .e .e))) (.nd (3606,false,[(0,0,0,0)],0x101010101010101010101010a010a01,0x1010100010101000101000001010000) (.nd (3604,false,[(0,0,0,0)],0x101010100000000010101010a010a01,0x1010100000100000101010000010000) (.nd (3603,false,[(4,0,3,0),(0,0,0,0)],0x121212010b120b01,0x20000000b0000) .e .e) (.nd (3605,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb0000000c0000) .e .e)) (.nd (3608,false,[(0,0,0,0)],0x10101010a010a01,0x1000000010000) (.nd (3607,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb0000000c0000) .e .e) .e))) (.nd (3618,false,[(0,0,0,0)],0x101010101010100010101010a010a01,0x1010101010100000101010101010000) (.nd (3614,false,[(8,0,7,3),(2,0,2,1),(2,0,0,1),(0,0,0,1)],0x121212000c120000121212010d120d01,0x220222000c0b0c00220200000d0b0000) (.nd (3612,false,[(0,0,0,0)],0x10101010a010a01,0x101010000010000) (.nd (3611,false,[(4,0,3,0),(0,0,0,0)],0x121212010b120b01,0x20000000b0000) .e .e) (.nd (3613,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb0000000c0000) .e .e)) (.nd (3616,false,[(0,0,0,0)],0x10101010a010a01,0x1000000010000) (.nd (3615,false,[(2,0,1,0),(0,0,1,0),(0,0,1,0)],0xb1a0b010c1a0c01,0xb0000000c0000) .e .e) .e)) (.nd (3632,false,[(0,0,0,0)],0x10101010a010a01,0x1000000010000) (.nd (3624,false,[(0,0,0,0)],0x10101010a010a01,0x1000000010000) (.nd (3619,false,[(4,0,3,0),(0,0,0,0)],0x121212010b120b01,0x20000000b0000) .e .e) (.nd (3627,false,[(4,0,3,0),(0,0,0,0)],0x121212010b120b01,0x20000000b0000) .e .e)) (.nd (3635,false,[(4,0,3,0),(0,0,0,0)],0x121212010b120b01,0x20000000b0000) (.nd (3634,false,[(0,0,0,0)],0x101010101010101010101010a010a01,0x1010101010101010101000001010000) .e .e) .e))))
def cpm24 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (3535,false,[(0,2,0,5),(0,0,0,2)],0x2200220000000000220b220b,0x2020202000000000b000000) cps22 cps23
def cps25 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (3740,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) (.nd (3726,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) (.nd (3719,false,[(4,0,1,3),(4,0,1,3),(0,0,1,0),(0,0,0,0)],0x2323230023222301142314000d220d01,0x330300003303000033140000330d0000) (.nd (3714,false,[(0,0,0,0)],0x101010001010101010101000a010a01,0x1010000010100000101000001010000) (.nd (3643,false,[(4,0,3,0),(0,0,0,0)],0x121212010b120b01,0x20000000b0000) (.nd (3642,false,[(4,0,3,1),(4,0,3,1),(3,0,0,1),(0,0,0,1)],0x131313000c130c00131213010d120d01,0x130300000c030000130300000d030000) .e .e) (.nd (3712,false,[(0,0,0,0)],0x101010001010101010101000a010a01,0x1010000010100000101000001010000) .e .e)) (.nd (3716,false,[(0,0,0,0)],0x101010101010101010101010a010a01,0x1010100010100000101010001010000) (.nd (3715,false,[(8,0,5,7),(0,0,0,2)],0x2222220022222201222222000b220b01,0x520200005202000052020000520b0000) .e .e) (.nd (3718,false,[(0,0,0,0)],0x101010101010101010101000a010a01,0x1010100010101000101000001010000) .e .e))) (.nd (3723,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) (.nd (3721,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) (.nd (3720,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) .e .e) (.nd (3722,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) .e .e)) (.nd (3725,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) (.nd (3724,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) .e .e) .e))) (.nd (3733,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10000000000000001000000) (.nd (3730,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10000000000000001000000) (.nd (3728,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10000000000000001000000) (.nd (3727,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) .e .e) (.nd (3729,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10000000000000001000000) .e .e)) (.nd (3732,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10000000000000001000000) (.nd (3731,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10000000000000001000000) .e .e) .e)) (.nd (3737,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) (.nd (3735,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10000000000000001000000) (.nd (3734,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10000000000000001000000) .e .e) (.nd (3736,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) .e .e)) (.nd (3739,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) (.nd (3738,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) .e .e) .e)))) (.nd (3771,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) (.nd (3754,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) (.nd (3744,false,[(0,0,0,0)],0x101010101010101010101010a010a01,0x1010101010100000101010101010000) (.nd (3742,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) (.nd (3741,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) .e .e) (.nd (3743,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) .e .e)) (.nd (3752,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) (.nd (3746,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010100000101010101000000) .e .e) (.nd (3753,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) .e .e))) (.nd (3768,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) (.nd (3760,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101010100000001000000) (.nd (3755,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb000000000000000c000000) .e .e) (.nd (3762,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000000) .e .e)) (.nd (3770,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) (.nd (3769,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb000000000000000c000000) .e .e) .e))) (.nd (3848,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010000) (.nd (3845,false,[(0,4,1,0),(0,4,1,0),(0,0,1,0)],0xb1a0b1b0c1a0c1b,0xa0b0b0b000c000c) (.nd (3842,false,[(0,0,0,0)],0x101010101010100010101010a010a01,0x1010101010100000101010101010000) (.nd (3840,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010000) .e .e) (.nd (3844,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010000) .e .e)) (.nd (3847,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],0xb3a0b1b0c3a0c1b,0x2a0b2b0b000c0000) (.nd (3846,false,[(0,0,0,0)],0x101010100000000010101010a010a01,0x1010101010101000101010100010000) .e .e) .e)) (.nd (3853,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],0x1a001b0c1a0c1b,0xa0b0b0b000c000c) (.nd (3851,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) (.nd (3849,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) .e .e) (.nd (3852,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) .e .e)) (.nd (3856,false,[(0,0,0,0)],0x101010100000000010101010a010a01,0x1010101000100000101010100010000) (.nd (3855,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],0x2a001b0c2a0c1b,0x1a0b1b0b000c0000) .e .e) .e))))
def cps26 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (3981,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) (.nd (3888,false,[(0,0,0,0)],0x101010100000000010101010a010a01,0x1010101000100000101010100010000) (.nd (3868,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) (.nd (3863,false,[(0,0,1,0),(0,0,0,0)],0x101010101010100000000000b220b22,0x10101010101000001120112010b0000) (.nd (3861,false,[(0,0,1,0),(0,0,1,0)],0x101010101010101000000000b1a0b1a,0x101010101010101010a010a010b010b) (.nd (3860,false,[(0,0,0,0)],0x101010100000000000000000a010a01,0x1010101000100000101010100000000) .e .e) (.nd (3862,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101000101010101000000) .e .e)) (.nd (3865,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) (.nd (3864,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010000) .e .e) (.nd (3867,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) .e .e))) (.nd (3875,false,[(0,0,0,0)],0x100000a010a01,0x101010100000000) (.nd (3873,false,[(0,0,0,0)],0x100010a010a01,0x101010100000000) (.nd (3872,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010000) .e .e) (.nd (3874,false,[(0,0,0,0)],0x101010101010100000000000a010a01,0x1010101010100000101010101000000) .e .e)) (.nd (3883,false,[(2,0,5,0),(0,0,2,0)],0x2200000b220b32,0x2020202000b000b) (.nd (3880,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010001) .e .e) .e))) (.nd (3972,false,[(0,0,0,0)],0x101010100000000010101010a010a01,0x1010101010101010101010000010000) (.nd (3899,false,[(2,0,3,0),(0,0,2,0)],0x1200000b120b22,0x2020202000b0000) (.nd (3896,false,[(0,0,0,0)],0x10101010a010a01,0x101010100010000) (.nd (3890,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101010101010101000000) .e .e) (.nd (3898,false,[(4,0,3,1),(3,0,0,1),(0,0,0,1)],0x121212010b120b00000000000c120c01,0x120212010b020000120212010c020000) .e .e)) (.nd (3970,false,[(0,0,0,0)],0x101010101010101010101000a010a01,0x1010101010101010101000001010000) (.nd (3968,false,[(0,0,0,0)],0x101010100000000010101000a010a01,0x1010101010101010101000000010000) .e .e) .e)) (.nd (3978,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb1a0b01000000000c000000) (.nd (3975,true,[(10,0,1,3),(0,0,1,0),(0,0,0,0)],0x5252522200000000135213000c520c22,0x620282026202820262130000620c0000) (.nd (3974,false,[(0,0,0,0)],0x101010100000000010101000a010a01,0x1010101010101010101000000010000) .e .e) (.nd (3977,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000000) .e .e)) (.nd (3980,false,[(1,9,0,6),(0,0,0,1),(0,0,0,0)],0x2232220113321301123212010c320c01,0x202020113021301020201000c020000) (.nd (3979,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000000) .e .e) .e)))) (.nd (3998,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb000000000000000c0a0c01,0xb0a0b01000000000c000000) (.nd (3990,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000000) (.nd (3986,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000000) (.nd (3983,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000000) (.nd (3982,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb000b00000000000c1a0c01,0xb1a0b01000000000c000000) .e .e) (.nd (3984,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101010100000001000000) .e .e)) (.nd (3989,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000100) (.nd (3988,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101010100000001000000) .e .e) .e)) (.nd (3995,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000000) (.nd (3993,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000000) (.nd (3991,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000000) .e .e) (.nd (3994,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb0a0b01000000000c000000) .e .e)) (.nd (3997,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000b00) (.nd (3996,false,[(6,0,5,3),(2,0,0,1),(0,0,0,1)],0x2a0a00000b0a00002a0a00000c0a0c01,0x1a1a1a010b1a0b011a1a1a000c1a0000) .e .e) .e))) (.nd (4011,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000b00) (.nd (4008,false,[(0,0,0,1),(0,0,0,1)],0x101010100000000010101010b1a0b01,0x10101010a010a01010101010b010b01) (.nd (4000,false,[(0,0,0,0)],0x101010100000000010101010a010a01,0x1010101010101010101010100010000) (.nd (3999,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000000) .e .e) (.nd (4002,false,[(0,0,0,0)],0x101010101010101000000000a010a01,0x1010101010101010101010101000000) .e .e)) (.nd (4010,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],0xb1a0b01000000000c1a0c01,0xb1a0b01000000000c000c00) (.nd (4009,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000b00) .e .e) .e)) (.nd (4025,false,[(0,0,0,1),(0,0,0,1)],0xa000a00000000000b1a0b1a,0xa0a0a0a000000000b000000) (.nd (4018,false,[(0,0,0,0)],0x1010101000000000a010a01,0x10101010000000001000000) (.nd (4016,false,[(0,0,0,0)],0x101010100000000000000000a010a01,0x1010101010101010100000000000000) .e .e) (.nd (4024,false,[(0,0,0,1),(0,0,0,1)],0x101010100000000010101000b1a0b01,0x10101010a010a01010100000b010000) .e .e)) (.nd (4027,false,[(0,0,0,1),(0,0,0,1)],0xa000000000000000b1a0b1a,0xa0a0a0a000000000b000000) (.nd (4026,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],0xb0a0b01000000000c0a0c01,0xb0a0b01000000000c000000) .e .e) .e))))
def cpm27 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (3858,false,[(0,0,0,0)],0x101010101010100000000000a010a01,0x1010101010100000101010101000000) cps25 cps26
def cpm28 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (3640,false,[(0,0,0,0)],0x10101010a010a01,0x1000000010000) cpm24 cpm27
def cpm29 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (3351,false,[(0,0,1,0),(0,0,1,0)],0x10101010101010100000000011a011a,0x101010101010101010a010a010b0000) cpm21 cpm28
def cpm30 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) := .nd (2505,false,[(0,0,1,0),(0,0,1,0)],0xa000a1a0b1a0b,0xa0a0a0a000b0000) cpm14 cpm29
abbrev bstPot32 := cpm30
theorem ok_cps0 : cps0.all checkPot32 = true := by decide
theorem ok_cps1 : cps1.all checkPot32 = true := by decide
theorem ok_cpm2 : cpm2.all checkPot32 = true := by simp only [cpm2, BST.all, ok_cps0, ok_cps1, Bool.and_true]; decide
theorem ok_cps3 : cps3.all checkPot32 = true := by decide
theorem ok_cps4 : cps4.all checkPot32 = true := by decide
theorem ok_cpm5 : cpm5.all checkPot32 = true := by simp only [cpm5, BST.all, ok_cps3, ok_cps4, Bool.and_true]; decide
theorem ok_cpm6 : cpm6.all checkPot32 = true := by simp only [cpm6, BST.all, ok_cpm2, ok_cpm5, Bool.and_true]; decide
theorem ok_cps7 : cps7.all checkPot32 = true := by decide
theorem ok_cps8 : cps8.all checkPot32 = true := by decide
theorem ok_cpm9 : cpm9.all checkPot32 = true := by simp only [cpm9, BST.all, ok_cps7, ok_cps8, Bool.and_true]; decide
theorem ok_cps10 : cps10.all checkPot32 = true := by decide
theorem ok_cps11 : cps11.all checkPot32 = true := by decide
theorem ok_cpm12 : cpm12.all checkPot32 = true := by simp only [cpm12, BST.all, ok_cps10, ok_cps11, Bool.and_true]; decide
theorem ok_cpm13 : cpm13.all checkPot32 = true := by simp only [cpm13, BST.all, ok_cpm9, ok_cpm12, Bool.and_true]; decide
theorem ok_cpm14 : cpm14.all checkPot32 = true := by simp only [cpm14, BST.all, ok_cpm6, ok_cpm13, Bool.and_true]; decide
theorem ok_cps15 : cps15.all checkPot32 = true := by decide
theorem ok_cps16 : cps16.all checkPot32 = true := by decide
theorem ok_cpm17 : cpm17.all checkPot32 = true := by simp only [cpm17, BST.all, ok_cps15, ok_cps16, Bool.and_true]; decide
theorem ok_cps18 : cps18.all checkPot32 = true := by decide
theorem ok_cps19 : cps19.all checkPot32 = true := by decide
theorem ok_cpm20 : cpm20.all checkPot32 = true := by simp only [cpm20, BST.all, ok_cps18, ok_cps19, Bool.and_true]; decide
theorem ok_cpm21 : cpm21.all checkPot32 = true := by simp only [cpm21, BST.all, ok_cpm17, ok_cpm20, Bool.and_true]; decide
theorem ok_cps22 : cps22.all checkPot32 = true := by decide
theorem ok_cps23 : cps23.all checkPot32 = true := by decide
theorem ok_cpm24 : cpm24.all checkPot32 = true := by simp only [cpm24, BST.all, ok_cps22, ok_cps23, Bool.and_true]; decide
theorem ok_cps25 : cps25.all checkPot32 = true := by decide
theorem ok_cps26 : cps26.all checkPot32 = true := by decide
theorem ok_cpm27 : cpm27.all checkPot32 = true := by simp only [cpm27, BST.all, ok_cps25, ok_cps26, Bool.and_true]; decide
theorem ok_cpm28 : cpm28.all checkPot32 = true := by simp only [cpm28, BST.all, ok_cpm24, ok_cpm27, Bool.and_true]; decide
theorem ok_cpm29 : cpm29.all checkPot32 = true := by simp only [cpm29, BST.all, ok_cpm21, ok_cpm28, Bool.and_true]; decide
theorem ok_cpm30 : cpm30.all checkPot32 = true := by simp only [cpm30, BST.all, ok_cpm14, ok_cpm29, Bool.and_true]; decide
theorem ok_bstPot32 : bstPot32.all checkPot32 = true := ok_cpm30
def cqs0 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (399,true,[(0,6,3,0),(0,6,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x7a7b6b1c5c4c3c1c7a7b6b1d5c4c3c1d) (.v 0x7a7b6b1c5c4c3c1c)) .z) (.b (.b (.v 0xd0000000d0000000000000000000000) (.v 0xc0000000c0000000d0000000d000000)) (.b .z (.v 0x73147314731444147315731573154415)))) .z) (.nd (334,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101010101010101010a010a010a010a) (.v 0x10101000101010101010101010101)) (.b (.v 0x100000001000001010100010101) (.v 0x100000001000000010000000100))) (.b (.b (.v 0x1000000010000010000000100) (.v 0x1000000010000000100000001)) (.b (.v 0x1000000010000000100000001) (.v 0x10001000100010001000100010001)))) (.b (.b (.b (.v 0x1010101010101010101010101010101) .z) .z) .z)) (.nd (297,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101010101010101011a0101011a0101) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x1010101010101011201120112011201)) .z)) .z) (.nd (287,false,[(0,2,1,0),(0,0,1,0),(0,0,1,0)],.b (.b (.b (.b (.v 0x4a012b1b3b012b1b4a012b1c3b012b1c) (.v 0x4a012b1b3b012b1b)) .z) (.b (.b (.v 0xc0000000c00000000000000000000) (.v 0x10b010b010b010b010c010c010c010c)) .z)) .z) (.nd (285,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],.b (.b (.b (.b (.v 0x1a011b1b1b011b1b1a011b1c1b011b1c) (.v 0x1a011b1b1b011b1b)) .z) (.b (.b (.v 0xc0000000c0000000000000000) (.v 0x10b010b010b010b010c010c010c010c)) .z)) .z) .e .e) .e) (.nd (313,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101010101010101011a0101011a0101) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x1010101010101011201120112011201)) .z)) .z) .e .e)) (.nd (348,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101010101010101010a010a010a010a) (.v 0x101010101010101)) .z) (.b (.b (.v 0x1000000010000000000000000) (.v 0x1010101010101010001000100010001)) .z)) .z) (.nd (346,false,[(0,3,2,0),(0,0,2,0),(0,0,2,0)],.b (.b (.b (.b (.v 0x5a142b1443142b145a0c2c0c430c2c0c) (.v 0x5a132b1343132b13)) (.b (.v 0x140014001400140000000000000000) (.v 0x13001300130013))) (.b (.b (.v 0xc1c00000c1c0000000000000000) (.v 0xb1b00000b1b0000041b0000041b)) .z)) .z) .e .e) (.nd (350,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101010101010101010a010a010a010a) (.v 0x1000100010001000101010101010101)) (.b (.v 0x1000000010000000101010101010101) (.v 0x1000000010000000100000001000000))) (.b (.b (.v 0x1000000010100000001000000) (.v 0x1000000010000000100000001)) (.b (.v 0x1000000010000000100000001) (.v 0x10001000100010001000100010001)))) (.b (.b (.b (.v 0x1010101010101010101010101010101) .z) .z) .z)) .e .e))) (.nd (427,false,[(4,3,2,0),(0,3,2,0),(0,0,2,0)],.b (.b (.b (.b (.v 0x1a1b1a1a011b01011a1c1a1a011c0101) (.v 0x1a1b1a1a011b0101)) .z) (.b (.b (.v 0xc0c00000c0c0000000000000000) (.v 0xb2b00000b2b0000041400000414)) (.b .z (.v 0x13321332133213011432143214321401)))) .z) (.nd (415,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010101010101010101011a0101011a) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) (.v 0x1000000010000000100000001000000)) (.b .z (.v 0x1010101010101010112011201120112)))) .z) (.nd (413,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010101010101010101011a0101011a) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a000000000000000000) (.v 0x100000001000000010000000100)) (.b .z (.v 0x1010101010101010112011201120112)))) .z) .e .e) (.nd (425,true,[(3,13,0,0),(3,13,0,0),(0,3,0,0)],.b (.b (.b (.b (.v 0x263036301140101021c0363011c0101) (.v 0x263036301140101)) .z) (.b (.b (.v 0xc0c00000c0c0000000000000000) (.v 0x5383000001010000048300000401)) (.b .z (.v 0x7373737373730c011473147314731401)))) .z) .e .e)) (.nd (443,false,[(4,3,2,0),(2,0,2,0),(0,0,2,0)],.b (.b (.b (.b (.v 0x220b2222010b0101221c2222011c0101) (.v 0x220b2222010b0101)) .z) (.b (.b (.v 0xc0c00000c0000000000000000000000) (.v 0xb0300000b0000000414000004000000)) (.b .z (.v 0x133a133a133a1301143a143a143a1401)))) .z) (.nd (441,true,[(10,8,7,0),(10,0,7,0),(0,0,0,0)],.b (.b (.b (.b (.v 0x8203430301030101821c4303011c0101) (.v 0x8203430301030101)) .z) (.b (.b (.v 0xc0c00000c0000000000000000000000) (.v 0x43230000430000001423000014000000)) (.b .z (.v 0x4b4b4b4b4b4b4b01144b144b144b1401)))) .z) .e .e) (.nd (458,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101010101010101010a010a010a010a) (.v 0x1010101010101010101010101010101)) (.b (.v 0x1000100010001000101010101010101) (.v 0x1000100010001000100010001000100))) (.b (.b (.v 0x10000000100000100010001000100) (.v 0x10000000100000001000000010000)) (.b (.v 0x10000000100000001000000010000) (.v 0x10000000100000001000000010000)))) (.b (.b (.b (.v 0x10000000100000001000000010000) .z) .z) .z)) .e .e)))
def cqs1 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (809,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa1a0a010a1a0a01) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x1201120112011201)) .z)) .z) (.nd (506,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101010101010101010a010a010a010a) (.v 0x1010101010101010101010101010101)) (.b (.v 0x1000100010001000101010101010101) (.v 0x1000100010001000100010001000100))) (.b (.b (.v 0x10000000100000100010001000100) (.v 0x10000000100000001000000010000)) (.b (.v 0x10000000100000001000000010000) (.v 0x10000000100000001000000010000)))) (.b (.b (.b (.v 0x10000000100000001000000010000) .z) .z) .z)) (.nd (478,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101010101010101010a010a010a010a) (.v 0x101010101010101)) .z) (.b (.b (.v 0x10000000100000000000000000000) (.v 0x10000000100000001000000010000)) (.b .z (.v 0x1000100010001000100010001000100)))) .z) (.nd (474,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101010101010101010a010a010a010a) (.v 0x1010101010101010101010101010101)) (.b (.v 0x1000100010001000101010101010101) (.v 0x1000100010001000100010001000100))) (.b (.b (.v 0x10000000100000100010001000100) (.v 0x10000000100000001000000010000)) (.b (.v 0x10000000100000001000000010000) (.v 0x10000000100000001000000010000)))) (.b (.b (.b (.v 0x10000000100000001000000010000) .z) .z) .z)) (.nd (462,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101010101010101010a010a010a010a) (.v 0x101010101010101)) .z) (.b (.b (.v 0x10000000100000000000000000000) (.v 0x10000000100000001000000010000)) (.b .z (.v 0x1000100010001000100010001000100)))) .z) .e .e) .e) (.nd (490,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101010101010101010a010a010a010a) (.v 0x1010101010101010101010101010101)) (.b (.v 0x1000100010001000101010101010101) (.v 0x1000100010001000100010001000100))) (.b (.b (.v 0x10000000100000100010001000100) (.v 0x10000000100000001000000010000)) (.b (.v 0x10000000100000001000000010000) (.v 0x10000000100000001000000010000)))) (.b (.b (.b (.v 0x10000000100000001000000010000) .z) .z) .z)) .e .e)) (.nd (797,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x112011201120112)) .z)) .z) (.nd (791,true,[(8,0,2,4),(0,0,2,4),(0,0,2,4),(0,0,1,2),(0,0,1,2)],.b (.b (.b (.b (.v 0x1e1d00001e1d0e7a0e1e0e7c0e1e) (.v 0x253c0000253c00001d1d00001d1d)) (.b (.v 0x6000625060000250000343c0000343c) (.v 0x500052505000025157a153c157c153c))) (.b (.b (.v 0x1e0e0000000e00001c7a1c3c1c7c1b3c) (.v 0x2d0d000d000d000d2d0ea20e2d0e640e)) (.b (.v 0x4424a224432464244415001500150015) (.v 0x44250000002500001d16000000160000)))) (.b (.b (.b (.v 0x442c0000002c00001d15000000150000) .z) .z) .z)) .e .e) (.nd (799,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x112011201120112)) .z)) .z) .e .e))) (.nd (920,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101000000000a1a0a010a1a0a01) (.v 0x1010101010101010000010100000000)) (.b (.v 0x1000000010101010101010101) (.v 0x1000000010100010101000001))) (.b (.b (.v 0x100010101000001) .z) (.b .z (.v 0x10001000100001201120112011201)))) (.b (.b (.b (.v 0x1010101010101010001000100010001) .z) .z) .z)) (.nd (826,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101000001010a2a0a010a2a0a01) (.v 0x101000001010000010100000101)) (.b (.v 0x12001201120012010000010100000101) (.v 0x1000000010101010101010101))) (.b (.b (.v 0x1a0000001a00000101010101010101) (.v 0x10001000100012201220122012201)) (.b (.v 0x1010101010101010001000100010001) (.v 0x10000000100000000000000000000)))) (.b (.b (.b (.v 0x10000000100000000000000000000) .z) .z) .z)) (.nd (825,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa1a0a010a1a0a01) .z) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x1201120112011201)) .z)) .z) .e .e) (.nd (899,false,[(6,0,3,1),(0,0,3,1),(0,0,3,1),(0,0,3,1)],.b (.b (.b (.b (.v 0xd000d1c000000000d4a0d1d0d4b0d1d) (.v 0xc4a0c1b0c4b0c1b0c000c1c00000000)) (.b (.v 0xd000d1c0d00001c0b4a0b1b0b4b0b1b) (.v 0xc000c1c0c00001c0c000c1b0c00001b))) (.b (.b (.v 0xb000b1b0b00001b) .z) (.b .z (.v 0xc000c000c00002c0d6a0d2c0d3b0d)))) (.b (.b (.b (.v 0x2b0b6a0b2b0b3b0b000c000c000c000c) .z) .z) .z)) .e .e)) (.nd (952,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1000101010000000a1a0a010a1a0a01) (.v 0x1010101010101010100010101000000)) (.b (.v 0x1000000010101010101010101) (.v 0x1000000010000000100000001))) (.b (.b (.v 0xa0100000a0000000000000100000001) (.v 0x1010000000000000101000000000000)) (.b (.v 0x1010000010000000101000001000000) (.v 0x1010001010100001201120112011201)))) (.b (.b (.b (.v 0x1010101010101010001000100010001) .z) .z) .z)) (.nd (931,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) (.v 0x10000000100000000000000000000)) (.b (.v 0x10000000100000001000000010000) (.v 0x10000000100000001000000010000))) (.b (.b (.v 0x1000000010000) .z) (.b (.v 0x1010101010101010101010101010101) (.v 0x112011201120112)))) (.b (.b (.b (.v 0x1000100010001000100010001000100) .z) .z) .z)) .e .e) (.nd (1287,false,[(4,0,1,0),(0,0,1,0),(0,0,1,0)],.b (.b (.b (.b (.v 0x100010001000000013a011c013b011c) (.v 0x100010001000000013a011b013b011b)) (.b (.v 0x1010101010101010101010101010101) (.v 0x1010101010101010101010101010101))) (.b (.b (.v 0x10c0000000c00000101010101010101) (.v 0x10b4a0b010b2b0b010c4a0c010c2b0c)) (.b (.v 0x1010101010101010101010101010101) (.v 0x1010000000100000101000000010000)))) (.b (.b (.b (.v 0x1010000000100000101000000010000) .z) .z) .z)) .e .e)))
def cqm2 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (460,false,[(0,4,3,0),(0,4,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x3214331433143314320c340c330c340c) (.v 0x3233333333333333)) .z) (.b (.b (.v 0x240000002400000000000000000000) (.v 0x3230300032303000423040004230400)) .z)) .z) cqs0 cqs1
def cqs3 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (1371,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x10000000100)))) (.b (.b (.b (.v 0x10000000100) .z) .z) .z)) (.nd (1347,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x12001200120012010a2a0a010a2a0a) (.v 0x10001000100010000000000000000)) (.b (.v 0x1220122012201220000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0x1a0a00001a0a0000000000000000) .z) (.b .z (.v 0x10100000101)))) (.b (.b (.b (.v 0x10100000101) .z) .z) .z)) (.nd (1337,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x11a0101011a0101) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x1201120112011201)) (.b (.v 0x101010101010101) (.v 0x1000000010000)))) (.b (.b (.b (.v 0x1000000010000) .z) .z) .z)) (.nd (1323,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x11a012a011a012a) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x1222122212221222)) (.b (.v 0x101010101010101) (.v 0x100000001)))) (.b (.b (.b (.v 0x100000001) .z) .z) .z)) (.nd (1321,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x11a0101011a0101) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x1201120112011201)) (.b (.v 0x101010101010101) (.v 0x100000001)))) (.b (.b (.b (.v 0x100000001) .z) .z) .z)) .e .e) .e) (.nd (1339,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x11a012a011a012a) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x1222122212221222)) (.b (.v 0x101010101010101) (.v 0x1000000010000)))) (.b (.b (.b (.v 0x1000000010000) .z) .z) .z)) .e .e)) (.nd (1369,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x10000000100)))) (.b (.b (.b (.v 0x10000000100) .z) .z) .z)) (.nd (1368,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x10000000100)))) (.b (.b (.b (.v 0x10000000100) .z) .z) .z)) .e .e) (.nd (1370,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x10000000100)))) (.b (.b (.b (.v 0x10000000100) .z) .z) .z)) .e .e))) (.nd (1375,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x10000000100)))) (.b (.b (.b (.v 0x10000000100) .z) .z) .z)) (.nd (1373,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x10000000100)))) (.b (.b (.b (.v 0x10000000100) .z) .z) .z)) (.nd (1372,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x10000000100)))) (.b (.b (.b (.v 0x10000000100) .z) .z) .z)) .e .e) (.nd (1374,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x10000000100)))) (.b (.b (.b (.v 0x10000000100) .z) .z) .z)) .e .e)) (.nd (1421,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101011a0101011a) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) (.nd (1379,false,[(0,4,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0x6a0c2c0c4b0c2c0c) .z) (.b (.v 0x6a0c2b0c4b0c2b0c0000000000000000) (.v 0x6a0b2b0b4b0b2b0b0000000000000000))) (.b (.b (.v 0x1c0000001c000000000000000000) (.v 0x14001400140014)) (.b (.v 0x13001300130013) (.v 0x1b0000001b00)))) (.b (.b (.b (.v 0x1b0000001b00) .z) .z) .z)) .e .e) (.nd (1423,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101011a0101011a) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) .e .e)))
def cqs4 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (1480,false,[(0,4,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0x620c240c430c240c) .z) (.b (.v 0x62042304430423040000000000000000) (.v 0x62032303430323030000000000000000))) (.b (.b (.v 0xc0000000c0000000000000000000000) .z) (.b .z (.v 0x1400000014000000)))) (.b (.b (.b (.v 0x1300000013000000) .z) .z) .z)) (.nd (1473,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100010001000100010a010a010a010a) (.v 0x1000100010001000100010001000100)) (.b (.v 0x1010101010101010100010001000100) (.v 0x1010101010101010101010101010101))) (.b (.b (.v 0x1000000010000000101010101010101) (.v 0x1000000010000000100000001000000)) (.b (.v 0x1000000010000000100000001000000) (.v 0x1000000010000000100000001000000)))) (.b (.b (.b (.v 0x1000000010000000100000001000000) .z) .z) .z)) (.nd (1451,false,[(3,2,0,1),(0,2,0,1),(0,0,0,1)],.b (.b (.b (.b (.v 0x1a1c1a1a011c0101) .z) (.b (.v 0x1a1b1a1a011b01010000000000000000) (.v 0x1a1b1a1a011b01010000000000000000))) (.b (.b (.v 0xc0000000c000000000000000000) .z) (.b .z (.v 0xc220c220c220c01)))) (.b (.b (.b (.v 0xb220b220b220b01) .z) .z) .z)) (.nd (1439,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101011a0101011a) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) .e .e) (.nd (1467,false,[(3,2,0,1),(2,0,0,1),(0,0,0,1)],.b (.b (.b (.b (.v 0x1a1c1a1a011c0101) .z) (.b (.v 0x1a0b1a1a010b01010000000000000000) (.v 0x1a0b1a1a010b01010000000000000000))) (.b (.b (.v 0xc0000000c0000000000000000000000) .z) (.b .z (.v 0xc220c220c220c01)))) (.b (.b (.b (.v 0xb220b220b220b01) .z) .z) .z)) .e .e)) (.nd (1477,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100010001000100010a010a010a010a) (.v 0x1000100010001000100010001000100)) (.b (.v 0x1010101010101010100010001000100) (.v 0x1010101010101010101010101010101))) (.b (.b (.v 0x1000000010000000101010101010101) (.v 0x1000000010000000100000001000000)) (.b (.v 0x1000000010000000100000001000000) (.v 0x1000000010000000100000001000000)))) (.b (.b (.b (.v 0x1000000010000000100000001000000) .z) .z) .z)) (.nd (1475,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100010001000100010a010a010a010a) (.v 0x1000100010001000100010001000100)) (.b (.v 0x1010101010101010100010001000100) (.v 0x1010101010101010101010101010101))) (.b (.b (.v 0x1000000010000000101010101010101) (.v 0x1000000010000000100000001000000)) (.b (.v 0x1000000010000000100000001000000) (.v 0x1000000010000000100000001000000)))) (.b (.b (.b (.v 0x1000000010000000100000001000000) .z) .z) .z)) .e .e) (.nd (1479,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100010001000100010a010a010a010a) (.v 0x1000100010001000100010001000100)) (.b (.v 0x1010101010101010100010001000100) (.v 0x1010101010101010101010101010101))) (.b (.b (.v 0x1000000010000000101010101010101) (.v 0x1000000010000000100000001000000)) (.b (.v 0x1000000010000000100000001000000) (.v 0x1000000010000000100000001000000)))) (.b (.b (.b (.v 0x1000000010000000100000001000000) .z) .z) .z)) .e .e))) (.nd (1484,false,[(0,4,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0x620c240c430c240c) .z) (.b (.v 0x62042304430423040000000000000000) (.v 0x62032303430323030000000000000000))) (.b (.b (.v 0xc0000000c0000000000000000000000) .z) (.b .z (.v 0x1400000014000000)))) (.b (.b (.b (.v 0x1300000013000000) .z) .z) .z)) (.nd (1482,false,[(0,4,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0x620c240c430c240c) .z) (.b (.v 0x62042304430423040000000000000000) (.v 0x62032303430323030000000000000000))) (.b (.b (.v 0xc0000000c0000000000000000000000) .z) (.b .z (.v 0x1400000014000000)))) (.b (.b (.b (.v 0x1300000013000000) .z) .z) .z)) (.nd (1481,false,[(0,4,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0x620c240c430c240c) .z) (.b (.v 0x62042304430423040000000000000000) (.v 0x62032303430323030000000000000000))) (.b (.b (.v 0xc0000000c0000000000000000000000) .z) (.b .z (.v 0x1400000014000000)))) (.b (.b (.b (.v 0x1300000013000000) .z) .z) .z)) .e .e) (.nd (1483,false,[(0,4,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0x620c240c430c240c) .z) (.b (.v 0x62042304430423040000000000000000) (.v 0x62032303430323030000000000000000))) (.b (.b (.v 0xc0000000c0000000000000000000000) .z) (.b .z (.v 0x1400000014000000)))) (.b (.b (.b (.v 0x1300000013000000) .z) .z) .z)) .e .e)) (.nd (1486,false,[(0,4,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0x620c240c430c240c) .z) (.b (.v 0x62042304430423040000000000000000) (.v 0x62032303430323030000000000000000))) (.b (.b (.v 0xc0000000c0000000000000000000000) .z) (.b .z (.v 0x1400000014000000)))) (.b (.b (.b (.v 0x1300000013000000) .z) .z) .z)) (.nd (1485,false,[(0,4,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0x620c240c430c240c) .z) (.b (.v 0x62042304430423040000000000000000) (.v 0x62032303430323030000000000000000))) (.b (.b (.v 0xc0000000c0000000000000000000000) .z) (.b .z (.v 0x1400000014000000)))) (.b (.b (.b (.v 0x1300000013000000) .z) .z) .z)) .e .e) (.nd (1487,false,[(0,4,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0x620c240c430c240c) .z) (.b (.v 0x62042304430423040000000000000000) (.v 0x62032303430323030000000000000000))) (.b (.b (.v 0xc0000000c0000000000000000000000) .z) (.b .z (.v 0x1400000014000000)))) (.b (.b (.b (.v 0x1300000013000000) .z) .z) .z)) .e .e)))
def cqm5 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (1437,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x101011a0101011a) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) cqs3 cqs4
def cqm6 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (1295,true,[(0,8,0,7),(0,0,0,7),(0,0,0,2)],.b (.b (.b (.b (.v 0xd22c631c932c531c) .z) (.b (.v 0xd2236313932353130000000000000000) (.v 0xd2236313932353130000000000000000))) (.b (.b (.v 0xc0c0000000c00000000000000000000) (.v 0x2414241424142414)) (.b (.v 0x1b0b1b0b1b0b1b0b) (.v 0x3304000000040000)))) (.b (.b (.b (.v 0x3303000000030000) .z) .z) .z)) cqm2 cqm5
def cqs7 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (1813,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010000010000000a010a1a0a010a1a) (.v 0x1010000010000000101000001000000)) (.b (.v 0x10001000100010101000001000000) (.v 0x10001000100010101010101010101))) (.b (.b (.v 0x10a0000010a0101010101010101) (.v 0x1000100010001000112011201120112)) (.b (.v 0x1010101010101010101010101010101) (.v 0x101000001010000010100000101)))) (.b (.b (.b (.v 0x101000001010000010100000101) .z) .z) .z)) (.nd (1501,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x100000001000000)))) (.b (.b (.b (.v 0x100000001000000) .z) .z) .z)) (.nd (1499,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x100000001000000)))) (.b (.b (.b (.v 0x100000001000000) .z) .z) .z)) (.nd (1498,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x100000001000000)))) (.b (.b (.b (.v 0x100000001000000) .z) .z) .z)) (.nd (1497,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x100000001000000)))) (.b (.b (.b (.v 0x100000001000000) .z) .z) .z)) .e .e) .e) (.nd (1500,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x100000001000000)))) (.b (.b (.b (.v 0x100000001000000) .z) .z) .z)) .e .e)) (.nd (1503,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x100000001000000)))) (.b (.b (.b (.v 0x100000001000000) .z) .z) .z)) (.nd (1502,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x100000001000000)))) (.b (.b (.b (.v 0x100000001000000) .z) .z) .z)) .e .e) (.nd (1505,true,[(0,12,3,11),(0,4,3,11),(0,2,1,8),(0,0,1,0),(0,0,1,0)],.b (.b (.b (.b (.v 0x5c0e0000000ee20e5c0ea30e3d0e) (.v 0x63430000004300005c0d0000000d)) (.b (.v 0xe2246324a32463350000634300000043) (.v 0xe2236323a32363230024632400240035))) (.b (.b (.v 0x3c0e00002d0e00000023632300230023) (.v 0x3c0d1d0d2d0d1d0d3c0e1d002d0e1d00)) (.b (.v 0x33333333333333333323330033233300) (.v 0x33340000333400003334000033340000)))) (.b (.b (.b (.v 0x33330000333300003333000033330000) .z) .z) .z)) .e .e))) (.nd (1834,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010000010000000a010a010a010a01) (.v 0x1010000010000000101000001000000)) (.b (.v 0x10001000100010101000001000000) (.v 0x10001000100010101010101010101))) (.b (.b (.v 0x1000000010101010101010101) (.v 0x1000101010000000101010101010101)) (.b (.v 0x1010101010101010101010101010101) (.v 0x1000000010000000100000001)))) (.b (.b (.b (.v 0x1000000010000000100000001) .z) .z) .z)) (.nd (1823,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x112011201120112)) .z)) .z) (.nd (1821,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x112011201120112)) .z)) .z) .e .e) (.nd (1833,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa1a0a010a1a0a01) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x1201120112011201)) .z)) .z) .e .e)) (.nd (1921,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010000010000000a010a1a0a010a1a) (.v 0x1010101010101010101000001000000)) (.b (.v 0x10000000100000101010101010101) (.v 0x10000000100000101010001010100))) (.b (.b (.v 0x101010001010100) .z) (.b .z (.v 0x1000100010000000112011201120112)))) (.b (.b (.b (.v 0x1010101010101010100010001000100) .z) .z) .z)) (.nd (1849,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa1a0a010a1a0a01) .z) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x1201120112011201)) .z)) .z) .e .e) (.nd (1922,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],.b (.b (.b (.b (.v 0x1010000000000000c010c0a0c010c01) (.v 0x1010101010101010101000000000000)) (.b (.v 0xc0100000c0100000101010101010101) (.v 0xb010b0a0b010b010101000001010000))) (.b (.b (.v 0x101010101010101) .z) (.b .z (.v 0x100010001000000010b010a010b0101)))) (.b (.b (.b (.v 0x101010101010101010b010a010b0101) .z) .z) .z)) .e .e)))
def cqs8 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2138,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001001a0a010a1a0a010a) (.v 0x10101000101000000010000000100)) (.b (.v 0x101000000000001010100010100) (.v 0x101000000000101010101010101))) (.b (.b (.v 0x101010101010101) (.v 0x10001000100011201120112011201)) (.b (.v 0x1010101010101010001000100010000) .z))) .z) (.nd (2107,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010101010101011a0101011a010101) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x1010101010101011201120112011201)) .z)) .z) (.nd (1960,false,[(0,0,0,1),(0,0,0,1)],.b (.b (.b (.b (.v 0x10001000100010b1b0b3a0b1b0b01) (.v 0x22012201220122010001000100010001)) (.b (.v 0x1a0000001a00000101010101010101) (.v 0x1a0000001a00000001000000010000))) (.b (.b (.v 0xb0100000b010001000000010000) (.v 0x101000001010000010100000101)) (.b (.v 0x101000001010000010100000101) (.v 0x1010101010101010b2a0b010b2a0b01)))) (.b (.b (.b (.v 0x1010101010101010a000a010a000a01) .z) .z) .z)) (.nd (1955,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) (.v 0x10000000100000000000000000000)) (.b (.v 0x10000000100000001000000010000) (.v 0x10000000100000001000000010000))) (.b (.b (.v 0x1000000010000) .z) (.b (.v 0x1010101010101010101010101010101) (.v 0x112011201120112)))) (.b (.b (.b (.v 0x1000100010001000100010001000100) .z) .z) .z)) (.nd (1932,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa1a0a010a1a0a01) (.v 0x1000000010000000000000000)) (.b (.v 0x1000000010000000100000001) (.v 0x1000000010000000100000001))) (.b (.b (.v 0x100000001) .z) (.b (.v 0x1010101010101010101010101010101) (.v 0x1201120112011201)))) (.b (.b (.b (.v 0x10001000100010001000100010001) .z) .z) .z)) .e .e) .e) (.nd (2091,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010101010101011a0101011a010101) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x1010101010101011201120112011201)) .z)) .z) .e .e)) (.nd (2122,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001001a0a010a1a0a010a) (.v 0x101000001010000010000000100)) (.b (.v 0x101000001010000010100000101) (.v 0x101000001010101010101010101))) (.b (.b (.v 0x101010101010101) (.v 0x10001000100011201120112011201)) (.b (.v 0x1010101010101010001000100010001) .z))) .z) (.nd (2114,false,[(0,2,1,0),(0,2,1,0),(0,0,1,0)],.b (.b (.b (.b (.v 0x10c0000010c0a0c010c0b0c010c) (.v 0x101000001010a0b010b0b0b010b)) (.b (.v 0x101000001010101010101010101) (.v 0x101000001010101010101010101))) (.b (.b (.v 0x101010101010101) (.v 0xa010b0101010b010a010b0101010b01)) (.b (.v 0x1010101010101010001000100010001) .z))) .z) .e .e) (.nd (2135,false,[(0,0,1,0),(0,0,1,0)],.b (.b (.b (.b (.v 0x1a0000001a003a0b1b0b3a0b1b0b) (.v 0x1000000010000001a0000001a00)) (.b (.v 0x1000100010000000000010000000100) (.v 0x1000100010000000122012201220122))) (.b (.b (.v 0x10b0000000b00000101010101010101) (.v 0x10a000a000a000a010b2a0b010b2a0b)) (.b (.v 0x1010101010101010101010101010100) (.v 0x1010000000100000101000000000000)))) (.b (.b (.b (.v 0x1010000000100000101000000000000) .z) .z) .z)) .e .e))) (.nd (2205,true,[(8,10,0,7),(0,10,0,7),(0,10,0,7),(0,0,0,0)],.b (.b (.b (.b (.v 0x3431d8204441d01) .z) (.b (.v 0x3430382044404010000000000000000) (.v 0x3430382044404010000000000000000))) (.b (.b (.v 0xd0d00000d0d0000000000000000) (.v 0x4b154b154b154c15)) (.b (.v 0x4b4b4b4b4b4b4c4c) (.v 0x231500002415)))) (.b (.b (.b (.v 0x234300002444) .z) .z) .z)) (.nd (2189,false,[(3,4,0,2),(0,2,0,2),(0,0,0,2)],.b (.b (.b (.b (.v 0x3a3a1c3a01231c01) .z) (.b (.v 0x3a3a0b3a01230b010000000000000000) (.v 0x3a3a0b3a01230b010000000000000000))) (.b (.b (.v 0xc0c00000c0c0000000000000000) (.v 0x5214521452140114)) (.b (.v 0x5213521352130113) (.v 0x140400001404)))) (.b (.b (.b (.v 0x30b0000030b) .z) .z) .z)) (.nd (2163,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001000000010a1a0a010a1a0a) (.v 0x1000000010000000100000001000000)) (.b (.v 0x100000001000000) (.v 0x100000001000000))) (.b (.b (.v 0x100000001000000) (.v 0x1000100010001000112011201120112)) (.b (.v 0x1000100010001000000000000000000) (.v 0x1010101010101010000000000000000)))) (.b (.b (.b (.v 0x1010101010101010000000000000000) .z) .z) .z)) .e .e) (.nd (2191,false,[(3,4,0,2),(3,0,0,2),(0,0,0,2)],.b (.b (.b (.b (.v 0x32321c3201331c01) .z) (.b (.v 0x32321b32013333010000000000000000) (.v 0x32321b32013333010000000000000000))) (.b (.b (.v 0xc0c0000000c00000000000000000000) (.v 0x4a144a144a140114)) (.b (.v 0x4a134a134a130113) (.v 0x1404000000040000)))) (.b (.b (.b (.v 0x2b0b0000000b0000) .z) .z) .z)) .e .e)) (.nd (2219,false,[(6,0,0,3),(6,0,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0x1d3b4b2a1d010101) .z) (.b (.v 0x1c3b4b2a1c0101010000000000000000) (.v 0x1c3b4b2a1c0101010000000000000000))) (.b (.b (.v 0xd0000000d0000000000000000) (.v 0x1543154315431501)) (.b (.v 0x1443144314431401) (.v 0xd0000000d)))) (.b (.b (.b (.v 0xc0000000c) .z) .z) .z)) (.nd (2217,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a0101011a010101) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x1201120112011201)) (.b (.v 0x101010101010101) (.v 0x100000001)))) (.b (.b (.b (.v 0x100000001) .z) .z) .z)) .e .e) (.nd (2233,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a0101011a010101) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x1201120112011201)) (.b (.v 0x101010101010101) (.v 0x1000000010000)))) (.b (.b (.b (.v 0x1000000010000) .z) .z) .z)) .e .e)))
def cqm9 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (1923,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010000000000000a010a1a0a010a1a) (.v 0x1010101010101010101000000000000)) (.b (.v 0x10000000100000101010101010101) (.v 0x10000000100000101000001010000))) (.b (.b (.v 0x101000001010000) .z) (.b .z (.v 0x1000100010000000112011201120112)))) (.b (.b (.b (.v 0x1010101010101010100010001000100) .z) .z) .z)) cqs7 cqs8
def cqs10 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2291,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001000000010a1a0a010a1a0a) (.v 0x1000000010000000100000001000000)) (.b (.v 0x100000001000000) (.v 0x100000001000000))) (.b (.b (.v 0x100000001000000) (.v 0x1000100010001000112011201120112)) (.b (.v 0x1000100010001000000000000000000) (.v 0x1010101010101010000000000000000)))) (.b (.b (.b (.v 0x1010101010101010000000000000000) .z) .z) .z)) (.nd (2259,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001000000010a1a0a010a1a0a) (.v 0x1010000010100000100000001000000)) (.b (.v 0x1010000000000000101000001010000) (.v 0x1010000000000000101010101010101))) (.b (.b (.v 0x101010101010101) (.v 0x1000100010001000112011201120112)) (.b (.v 0x1010101010101010100010001000000) .z))) .z) (.nd (2256,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],.b (.b (.b (.b (.v 0x10c0000010c0000010c4a0c010c2b0c) (.v 0x101000001010000010b4a0b010b2b0b)) (.b (.v 0x1010000000000000101010101010101) (.v 0x1010000000000000101010101010101))) (.b (.b (.v 0x101010101010101) (.v 0x15a011b013b011b015a011b013b011b)) (.b (.v 0x1010101010101010100010001000000) .z))) .z) (.nd (2254,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001001a0a010a1a0a010a) (.v 0x100000001000000010000000100)) (.b (.v 0x10000000100) (.v 0x10000000100))) (.b (.b (.v 0x10000000100) (.v 0x10001000100011201120112011201)) (.b (.v 0x10001000100010000000000000000) (.v 0x1010101010101010000000000000000)))) (.b (.b (.b (.v 0x1010101010101010000000000000000) .z) .z) .z)) (.nd (2250,false,[(4,2,1,3),(4,2,1,3),(0,0,1,3),(0,0,1,3),(0,0,1,3)],.b (.b (.b (.b (.v 0x1d0e000e1d0e000e1e0e420e1e0e3d0e) (.v 0x1c0d000d130d000d1d0d000d1d0d000d)) (.b (.v 0x1d0e000e000e00001c0c000c130c000c) (.v 0x1d0d000d000d00001c0d420d130d430d))) (.b (.b (.v 0x1c0c420c130c4303) (.v 0xd000d000d000d000e420e2d0e430e2d)) (.b (.v 0xc420c2c0c4313230d000d000d000000) .z))) .z) .e .e) .e) (.nd (2257,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001000000010a1a0a010a1a0a) (.v 0x1010001010100010100000001000000)) (.b (.v 0x1010000000100000101000101010001) (.v 0x1010000000100000101010101010101))) (.b (.b (.v 0x101010101010101) (.v 0x1000100010001000112011201120112)) (.b (.v 0x1010101010101010100010001000000) .z))) .z) .e .e)) (.nd (2263,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001000000010a1a0a010a1a0a) (.v 0x1000000010000000100000001000000)) (.b (.v 0x1000100010000000100000001000000) (.v 0x1000100010000000101010101010101))) (.b (.b (.v 0x10a0000000a00000101010101010101) (.v 0x1000100010001000112011201120112)) (.b (.v 0x1010101010101010101010101010100) (.v 0x1010000000100000101000000000000)))) (.b (.b (.b (.v 0x1010000000100000101000000000000) .z) .z) .z)) (.nd (2261,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001000000010a1a0a010a1a0a) (.v 0x1000000010000000100000001000000)) (.b (.v 0x1010001010100010100000001000000) (.v 0x1010001010100010101010101010101))) (.b (.b (.v 0x10a0000010a0101010101010101) (.v 0x1000100010001000112011201120112)) (.b (.v 0x1010101010101010100010101000101) (.v 0x101000001010000010100000101)))) (.b (.b (.b (.v 0x101000001010000010100000101) .z) .z) .z)) .e .e) (.nd (2288,false,[(0,4,1,0),(0,0,1,0),(0,0,1,0)],.b (.b (.b (.b (.v 0x10c0000000c0000010c4a0c010c2b0c) (.v 0x101000000010000010b4a0b010b2b0b)) (.b (.v 0x1010000000000000101010101010101) (.v 0x1010000000000000101000000010000))) (.b (.b (.v 0x101000000010000) (.v 0x15a011b013b011b015a011b013b011b)) (.b (.v 0x1010101010101010100010001000000) (.v 0x1010101010101010000000000000000)))) (.b (.b (.b (.v 0x1010101010101010000000000000000) .z) .z) .z)) .e .e))) (.nd (2361,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a1a01011a1a0101) .z) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x1201120112011201)) .z)) .z) (.nd (2335,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1011a1a01011a1a) .z) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x112011201120112)) .z)) .z) (.nd (2333,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1011a1a01011a1a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x112011201120112)) .z)) .z) .e .e) (.nd (2345,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a1a01011a1a0101) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x1201120112011201)) .z)) .z) .e .e)) (.nd (2378,false,[(0,10,2,6),(0,10,2,6),(0,0,2,1),(0,0,2,0)],.b (.b (.b (.b (.v 0x3215000034151d0d320d1d0d340d) (.v 0x3262000033630000321400003414)) (.b (.v 0x153215001533150000326200003363) (.v 0x32323200323333020c320c030c330c))) (.b (.b (.v 0xd1d00000d1d0232323203323333) (.v 0x6a0c1c006b0c1c056a051c056b051c)) (.b (.v 0xa6a0a6a0a6b0b6b006a0a6a006b0b6b) (.v 0xa6a0000346b00000a6a0000346b)))) (.b (.b (.b (.v 0xa6a00000b6b00000a6a00000b6b) .z) .z) .z)) (.nd (2376,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10001000100011a0a010a1a0a010a) (.v 0x101010101010101)) .z) (.b (.b (.v 0x1000000010000000000000000) (.v 0x1010101010101011201120112011201)) .z)) .z) .e .e) (.nd (2385,false,[(0,3,1,3),(0,3,1,3),(0,0,1,0),(0,0,1,0)],.b (.b (.b (.b (.v 0x1c0d00001c0d1a0d1d0d010d1d0d) (.v 0x1b2500001b2500001c0c00001c0c)) (.b (.v 0x101010001010100001b2300001b23) (.v 0x10101000101011a011b0101011b01))) (.b (.b (.v 0x10d0000010d1a011b0101011b01) (.v 0xc010c000c010c220d010d230d010d)) (.b (.v 0x22230123232301230001010100010101) (.v 0x124000001240000012500000125)))) (.b (.b (.b (.v 0x123000001230000010100000101) .z) .z) .z)) .e .e)))
def cqs11 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2461,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1011a1a01011a1a) .z) .z) (.b (.b (.v 0xa0a00000a0a0000000000000000) (.v 0x112011201120112)) (.b .z (.v 0x112011201120112)))) .z) (.nd (2398,true,[(6,0,11,5),(3,0,8,2),(0,0,0,2),(0,0,0,2)],.b (.b (.b (.b (.v 0x62230000622300001d0da20d1d0d010d) (.v 0x62230000622300006222000062220000)) (.b (.v 0x1c0500001c0500006222000062220000) (.v 0x1c0c00001c0c0000620a0000620a0000))) (.b (.b (.v 0xd43000000006222000062220000) (.v 0x2000242020002001542154215421501)) (.b (.v 0x2000242020002001400144214001400) (.v 0x4242424242424201002c1543002c0000)))) (.b (.b (.b (.v 0x4242424242424201142c1443142c1400) .z) .z) .z)) (.nd (2394,true,[(8,0,2,4),(0,0,2,4),(0,0,2,3),(0,0,2,2)],.b (.b (.b (.b (.v 0x2c1500002c1500001d0d8a0d1d0d3c0d) (.v 0x3b2400003b2400002c1c00002c1c0000)) (.b (.v 0x1c050005000500003b2b00003b2b0000) (.v 0x1c0c000c000c00003b048a043b044b04))) (.b (.b (.v 0xd1d000000003b0b8a0b3b0b4b0b) (.v 0x14001424140014000572052405730524)) (.b (.v 0x23722333237323330400043304000400) (.v 0x1c3300001c000000152c00000000)))) (.b (.b (.b (.v 0x23330000230000000c2c00000000) .z) .z) .z)) (.nd (2392,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10001000100001a0a010a1a0a010a) (.v 0x101010101010101)) .z) (.b (.b (.v 0x1000000000000000000000000) (.v 0x1010101010101011201120112011201)) .z)) .z) .e .e) (.nd (2396,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10000000100001a0a010a1a0a010a) (.v 0x1000000010000)) .z) (.b (.b (.v 0x1000000000000000000000000) (.v 0x1010101010101011201120112011201)) .z)) .z) .e .e)) (.nd (2426,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a010a010a010a) .z) (.b (.v 0x1000100010001000000000000000000) (.v 0x1000100010001000101010101010101))) (.b (.b (.v 0x10000000100000101010101010101) (.v 0x1010100010101000101010101010101)) (.b (.v 0x1010101010101010101010101010101) (.v 0x1010100010101000001000000010000)))) (.b (.b (.b (.v 0x1010100010101000001000000010000) .z) .z) .z)) (.nd (2419,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001000000010a1a0a010a1a0a) (.v 0x1000000010000000100000001000000)) (.b (.v 0x100000001000000) (.v 0x100000001000000))) (.b (.b (.v 0x100000001000000) (.v 0x1000100010001000112011201120112)) (.b (.v 0x1000100010001000000000000000000) (.v 0x1010101010101010000000000000000)))) (.b (.b (.b (.v 0x1010101010101010000000000000000) .z) .z) .z)) .e .e) (.nd (2437,false,[(0,2,1,0),(0,2,1,0),(0,0,0,0)],.b (.b (.b (.b (.v 0x10001000100011a011c0101011c01) (.v 0x1010101010101011a011b0101011b01)) (.b (.v 0x101010101010101) .z)) (.b (.b (.v 0x10c0000010c0000000000000000) (.v 0x1a1b011b1b1b011b1a1401141b140114)) (.b (.v 0x1010101010101010000010100000101) (.v 0x1010101010101010101010101010101)))) (.b (.b (.b (.v 0x1010101010101010000010100000101) .z) .z) .z)) .e .e))) (.nd (2490,false,[(2,0,0,1),(1,0,0,1),(0,0,0,1)],.b (.b (.b (.b (.v 0x11c011a011c0101) .z) (.b (.v 0x1000100010001000000000000000000) (.v 0x113011a011301010101010101010101))) (.b (.b (.v 0xc0100000c0100000101010101010101) (.v 0x1010000000000000101010101010101)) (.b (.v 0x1010101010101010101010101010101) (.v 0x1010000010100000c010c1a0c010c01)))) (.b (.b (.b (.v 0x1010101010101010b010b1a0b010b01) .z) .z) .z)) (.nd (2473,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a1a01011a1a0101) .z) .z) (.b (.b (.v 0xa0a00000a0a0000000000000000) (.v 0x1201120112011201)) (.b .z (.v 0x1201120112011201)))) .z) (.nd (2463,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1011a1a01011a1a) .z) .z) (.b (.b (.v 0xa0a00000a0a00000000000000000000) (.v 0x112011201120112)) (.b .z (.v 0x112011201120112)))) .z) .e .e) (.nd (2489,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a1a01011a1a0101) .z) .z) (.b (.b (.v 0xa0a00000a0a00000000000000000000) (.v 0x1201120112011201)) (.b .z (.v 0x1201120112011201)))) .z) .e .e)) (.nd (2508,false,[(4,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x1400000014240c620c240c010c) (.v 0x1300000013)) .z) (.b (.b (.v 0x240000002400000000000000000000) (.v 0x3230342032303010423044204230401)) .z)) .z) (.nd (2504,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1000101010001011a0a010a1a0a010a) (.v 0x101010101010101)) .z) (.b (.b (.v 0x10000000100000000000000000000) (.v 0x1010101010101011201120112011201)) .z)) .z) .e .e) (.nd (2510,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001001a0a010a1a0a010a) (.v 0x100000001000000010000000100)) (.b (.v 0x10000000100) (.v 0x10000000100))) (.b (.b (.v 0x10000000100) (.v 0x10001000100011201120112011201)) (.b (.v 0x10001000100010000000000000000) (.v 0x1010101010101010000000000000000)))) (.b (.b (.b (.v 0x1010101010101010000000000000000) .z) .z) .z)) .e .e)))
def cqm12 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2387,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000000000000010a1a0a010a1a0a) (.v 0x1010000000100000100000000000000)) (.b (.v 0x1010001000100000101000000010000) (.v 0x1010001000100000101010101010101))) (.b (.b (.v 0x100000000000101010101010101) (.v 0x1000100010001000112011201120112)) (.b (.v 0x1010101010101010100010101000100) (.v 0x101000001000000010100000000)))) (.b (.b (.b (.v 0x101000001000000010100000000) .z) .z) .z)) cqs10 cqs11
def cqm13 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2235,false,[(6,0,0,3),(6,0,0,3),(1,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0x1d3343221d010101) .z) (.b (.v 0x1c3343221c0101010000000000000000) (.v 0x1c3343221c0101010000000000000000))) (.b (.b (.v 0xd0000000d00000000000000000000) (.v 0x153b153b153b1501)) (.b (.v 0x143b143b143b1401) (.v 0xd0000000d0000)))) (.b (.b (.b (.v 0x4000000040000) .z) .z) .z)) cqm9 cqm12
def cqm14 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (1496,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1120112011201120000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x100000001000000)))) (.b (.b (.b (.v 0x100000001000000) .z) .z) .z)) cqm6 cqm13
def cqs15 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2587,false,[(4,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x4230442042304010c240c420c240c01) (.v 0x323034203230301)) .z) (.b (.b (.v 0xc0000000c0000000000000000) (.v 0x13000000130000001400000014)) .z)) .z) (.nd (2554,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a010a010a010a) .z) (.b (.v 0x1000100010001000000000000000000) (.v 0x1000100010001000101010101010101))) (.b (.b (.v 0x10000000100000101010101010101) (.v 0x1010000010000000101010101010101)) (.b (.v 0x1010101010101010101010101010101) (.v 0x1010000010100000001000000010000)))) (.b (.b (.b (.v 0x1010000010100000001000000010000) .z) .z) .z)) (.nd (2538,true,[(6,0,3,1),(0,0,3,1),(0,0,3,1),(0,0,3,1)],.b (.b (.b (.b (.v 0x2d0d6a0d2d0d3c0d) .z) (.b (.v 0xd000d000d000d0000000000000000) (.v 0xc000c000c00002b0c6a0c2b0c3b0c))) (.b (.b (.v 0xd000d1d0d00001d2b0b6a0b2b0b3b0b) (.v 0xc000c1c0c0000000d4a0d1c0d4b0d1c)) (.b (.v 0xb4a0b1b0b4b0b1b0c000c1b0c00001b) (.v 0xc000c1b0c00001b0d000d1c00000000)))) (.b (.b (.b (.v 0xb000b1b0b00001b0c000c1c00000000) .z) .z) .z)) (.nd (2522,true,[(18,0,6,2),(0,0,0,2),(0,0,0,2)],.b (.b (.b (.b (.v 0xaa0a0000000000001c0caa0c1c0cea0c) (.v 0xaa0a0000000a0000aa0a000000000000)) (.b (.v 0x1b04aa001b040000aa0a0000000a0000) (.v 0x1b0baa001b0b0000aa0aaa0aaa0aea0a))) (.b (.b (.v 0xc32000000000000aa0aaa0aaa0aea0a) (.v 0x72327200720000001432140214721422)) (.b (.v 0x72327202727272221332130213721300) (.v 0xa2320000a20000001432000000000000)))) (.b (.b (.b (.v 0xa2320000a20000001332000000000000) .z) .z) .z)) (.nd (2520,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010100010100001a0a010a1a0a010a) (.v 0x101010101010101)) .z) (.b (.b (.v 0x10000000000000000000000000000) (.v 0x1010101010101011201120112011201)) .z)) .z) .e .e) .e) (.nd (2547,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000001000000010a1a0a010a1a0a) (.v 0x1000000010000000100000001000000)) (.b (.v 0x100000001000000) (.v 0x100000001000000))) (.b (.b (.v 0x100000001000000) (.v 0x1000100010001000112011201120112)) (.b (.v 0x1000100010001000000000000000000) (.v 0x1010101010101010000000000000000)))) (.b (.b (.b (.v 0x1010101010101010000000000000000) .z) .z) .z)) .e .e)) (.nd (2571,false,[(4,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x4230442042304010c240c420c240c01) (.v 0x323034203230301)) .z) (.b (.b (.v 0xc0000000c0000000000000000) (.v 0x13000000130000001400000014)) .z)) .z) (.nd (2563,false,[(4,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x4230442042304010c240c420c240c01) (.v 0x323034203230301)) .z) (.b (.b (.v 0xc0000000c0000000000000000) (.v 0x13000000130000001400000014)) .z)) .z) .e .e) (.nd (2579,false,[(4,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x4230442042304010c240c420c240c01) (.v 0x323034203230301)) .z) (.b (.b (.v 0xc0000000c0000000000000000) (.v 0x13000000130000001400000014)) .z)) .z) .e .e))) (.nd (2611,false,[(4,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x4230442042304010c240c420c240c01) (.v 0x323034203230301)) .z) (.b (.b (.v 0xc0000000c0000000000000000) (.v 0x13000000130000001400000014)) .z)) .z) (.nd (2595,false,[(4,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x4230442042304010c240c420c240c01) (.v 0x323034203230301)) .z) (.b (.b (.v 0xc0000000c0000000000000000) (.v 0x13000000130000001400000014)) .z)) .z) (.nd (2590,true,[(12,0,11,3),(4,0,11,3),(2,0,10,1),(0,0,0,1),(0,0,0,1)],.b (.b (.b (.b (.v 0x4430482040101010e4c0e820e010e01) (.v 0x4430400040000000343038203010101)) (.b (.v 0xe4c00000e0000000343030003000000) (.v 0xd4c00000d0000002343000023000000))) (.b (.b (.v 0xe2c000000012343000023000000) (.v 0x1313000000010000141300000001)) (.b (.v 0x1313000000000000141300000000) (.v 0x13031300130001001d0e2c001d0001)))) (.b (.b (.b (.v 0x13131313131313010d1d0d2c0d1d0d01) .z) .z) .z)) .e .e) (.nd (2603,false,[(4,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x4230442042304010c240c420c240c01) (.v 0x323034203230301)) .z) (.b (.b (.v 0xc0000000c0000000000000000) (.v 0x13000000130000001400000014)) .z)) .z) .e .e)) (.nd (2619,false,[(4,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x4230442042304010c240c420c240c01) (.v 0x323034203230301)) .z) (.b (.b (.v 0xc0000000c0000000000000000) (.v 0x13000000130000001400000014)) .z)) .z) (.nd (2618,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010101010101010a010a010a010a01) (.v 0x1010101010101010101010101010101)) (.b (.v 0x10001000100010101010101010101) (.v 0x10001000100010001000100010001))) (.b (.b (.v 0x1000000010001000100010001) (.v 0x1000000010000000100000001)) (.b (.v 0x1000000010000000100000001) (.v 0x1000000010000000100000001)))) (.b (.b (.b (.v 0x1000000010000000100000001) .z) .z) .z)) .e .e) (.nd (2691,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10001000100010a010a010a010a01) (.v 0x10001000100010001000100010001)) (.b (.v 0x1010101010101010001000100010001) (.v 0x1010101010101010101010101010101))) (.b (.b (.v 0x100000001000101010101010101) (.v 0x100000001000000010000000100)) (.b (.v 0x100000001000000010000000100) (.v 0x100000001000000010000000100)))) (.b (.b (.b (.v 0x100000001000000010000000100) .z) .z) .z)) .e .e)))
def cqs16 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2845,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x112011201120112)) .z)) .z) (.nd (2819,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10000000100000a010a010a010a01) (.v 0x101010101010101)) .z) (.b (.b .z (.v 0x1010101010101010101010101010101)) .z)) .z) (.nd (2739,false,[(4,0,0,3),(4,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0xc340c320c340c01) .z) (.b (.v 0x14331432143314010000000000000000) (.v 0x33333332333333010000000000000000))) (.b (.b (.v 0x2400000024000000000000000000) .z) (.b .z (.v 0x4230400044304)))) (.b (.b (.b (.v 0x3230300034303) .z) .z) .z)) (.nd (2723,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a010a010a01) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0x100000001000000000000000000) (.v 0x1000100010001)) (.b (.v 0x1000100010001) (.v 0x10000000100)))) (.b (.b (.b (.v 0x10000000100) .z) .z) .z)) (.nd (2721,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a010a010a01) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0x100000001000000000000000000) (.v 0x1000100010001)) (.b (.v 0x1000100010001) (.v 0x10000000100)))) (.b (.b (.b (.v 0x10000000100) .z) .z) .z)) .e .e) .e) (.nd (2817,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1000000010a010a010a010a01) (.v 0x101010101010101)) .z) (.b (.b .z (.v 0x1010101010101010101010101010101)) .z)) .z) .e .e)) (.nd (2835,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a010a010a01) (.v 0x10000000100000000000000000000)) (.b (.v 0x1000000010000) (.v 0x101010101010101))) (.b (.b (.v 0x101010101010101) (.v 0x100000001000101010101010101)) (.b (.v 0x1010101010101010000010000000100) (.v 0x100000001000000000000000000)))) (.b (.b (.b (.v 0x100000001000000000000000000) .z) .z) .z)) (.nd (2833,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a010a010a01) (.v 0x1000000010000000000000000)) (.b (.v 0x100000001) (.v 0x101010101010101))) (.b (.b (.v 0x101010101010101) (.v 0x100000001000101010101010101)) (.b (.v 0x1010101010101010000010000000100) (.v 0x100000001000000000000000000)))) (.b (.b (.b (.v 0x100000001000000000000000000) .z) .z) .z)) .e .e) (.nd (2842,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010000010100000a010a010a010a01) (.v 0x1010000010100000101000001010000)) (.b (.v 0x10001000100000101000001010000) (.v 0x10001000100000101010101010101))) (.b (.b (.v 0x1000000000101010101010101) (.v 0x1000101010001000101010101010101)) (.b (.v 0x1010101010101010101010101010100) (.v 0x101000001000000000100000000)))) (.b (.b (.b (.v 0x101000001000000000100000000) .z) .z) .z)) .e .e))) (.nd (2865,false,[(0,4,0,3),(0,4,0,3),(0,0,0,3),(0,0,0,2)],.b (.b (.b (.b (.v 0x1501000015010d2a0d010d2d0d01) (.v 0x1401000014010000010100000101)) (.b (.v 0x1501000015010000130100001301) (.v 0x1c0100001c0100001d0100001d01))) (.b (.b (.v 0x1d0d00001d0d0000130100001301) (.v 0x12501000125012201250123012501)) (.b (.v 0x12301000123010001230100012301) (.v 0x220d230d230d230d00052c0500052c05)))) (.b (.b (.b (.v 0x2223232323232323000c2c0c000c2c0c) .z) .z) .z)) (.nd (2847,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x112011201120112)) .z)) .z) (.nd (2846,false,[(4,0,7,3),(2,0,7,1),(0,0,0,1),(0,0,0,1)],.b (.b (.b (.b (.v 0x1b0100001b0000000d010d3a0d010d01) (.v 0x1b0100001b0000002a0100002a000000)) (.b (.v 0xd0100000d0000002a0100002a000000) (.v 0xc0100000c0000000101000001000000))) (.b (.b (.v 0xd2b000000002a0100002a000000) (.v 0x100011a01000000011a011a011a0101)) (.b (.v 0x100011a010000000100011a01000000) (.v 0x1a1a1a1a1a1a1a01001c0d2b001c0000)))) (.b (.b (.b (.v 0x1a1a1a1a1a1a1a010c1c0c2b0c1c0c00) .z) .z) .z)) .e .e) (.nd (2857,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa1a0a010a1a0a01) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x1201120112011201)) .z)) .z) .e .e)) (.nd (2945,true,[(0,10,2,6),(0,10,2,6),(0,0,2,1),(0,0,2,0)],.b (.b (.b (.b (.v 0x6a051c006b051c0d6a0d1d0d6b0d1d) (.v 0xa6a0a6a0a6b0b6b006a0c1c006b0c1c)) (.b (.v 0xa6a0000346b0a6a0a6a0a6b0b6b) (.v 0xa6a00000b6b00000a6a0000346b))) (.b (.b (.v 0x320d0000340d00000a6a00000b6b) (.v 0x3214000034140000321500003415)) (.b (.v 0x3262000033630000326200003363) (.v 0x20c320c030c330c0215321503153315)))) (.b (.b (.b (.v 0x2323232033233330032323200323333) .z) .z) .z)) (.nd (2873,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa1a0a010a1a0a01) .z) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x1201120112011201)) .z)) .z) .e .e) (.nd (2949,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10001000100010a010a010a010a01) (.v 0x1010101010101010001000100010001)) (.b (.v 0x101010101010101) .z)) (.b (.b (.v 0x100000001000000000000000000) (.v 0x100000001000000010000000100)) (.b (.v 0x101000001010000010100000101) (.v 0x1010101010101010101010101010101)))) (.b (.b (.b (.v 0x1010101010101010000010100000101) .z) .z) .z)) .e .e)))
def cqm17 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2695,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10001000100010a010a010a010a01) (.v 0x10001000100010001000100010001)) (.b (.v 0x1010101010101010001000100010001) (.v 0x1010101010101010101010101010101))) (.b (.b (.v 0x100000001000101010101010101) (.v 0x100000001000000010000000100)) (.b (.v 0x100000001000000010000000100) (.v 0x100000001000000010000000100)))) (.b (.b (.b (.v 0x100000001000000010000000100) .z) .z) .z)) cqs15 cqs16
def cqs18 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3113,false,[(1,4,0,0),(0,2,0,0)],.b (.b (.b (.b (.v 0xa0a010a030101010b0a010a0b010101) (.v 0xa0a010a03010101)) .z) (.b (.b (.v 0xb0b00000b0b0000000000000000) (.v 0x121a000001010000031a00000301)) (.b .z (.v 0x2201220122010b011301130113011301)))) .z) (.nd (3085,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010101010101012a011a012a011a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a000000000000000000) (.v 0x100000001000000010000000100)) (.b .z (.v 0x1010101010101012212221222122212)))) .z) (.nd (2979,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) (.v 0x10000000100000000000000000000)) (.b (.v 0x10000000100000001000000010000) (.v 0x10000000100000001000000010000))) (.b (.b (.v 0x1000000010000) .z) (.b (.v 0x1010101010101010101010101010101) (.v 0x112011201120112)))) (.b (.b (.b (.v 0x1000100010001000100010001000100) .z) .z) .z)) (.nd (2963,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) (.b (.v 0x1010001010100000000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0x100000000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) (.nd (2961,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) (.b (.v 0x10101000101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0x100000001000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) .e .e) .e) (.nd (2995,true,[(0,4,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.v 0xc820c240c430c24) .z) (.b (.v 0x14000000140000000000000000000000) (.v 0x13000000130000000000000000000000))) (.b (.b (.v 0x2400000000000000000000000000) .z) (.b .z (.v 0x6204230443042304)))) (.b (.b (.b (.v 0x6203230343032303) .z) .z) .z)) .e .e)) (.nd (3101,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10101010101010101011a0101011a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a000000000000000000) (.v 0x100000001000000010000000100)) (.b .z (.v 0x1010101010101010112011201120112)))) .z) (.nd (3087,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1010101010101012a011a012a011a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) (.v 0x1000000010000000100000001000000)) (.b .z (.v 0x1010101010101012212221222122212)))) .z) .e .e) (.nd (3103,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10101010101010101011a0101011a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) (.v 0x1000000010000000100000001000000)) (.b .z (.v 0x1010101010101010112011201120112)))) .z) .e .e))) (.nd (3165,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) .z) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x112011201120112)))) .z) (.nd (3131,false,[(6,0,5,0),(6,0,5,0),(0,0,0,0)],.b (.b (.b (.b (.v 0x23230b3a233b3b011c232c3a1c3b2c01) (.v 0x23230b3a233b3b01)) .z) (.b (.b (.v 0xc0c00000c0000000000000000000000) (.v 0x13030000130000001403000014000000)) (.b .z (.v 0x1b031b031b031b031424142414241424)))) .z) (.nd (3115,true,[(8,0,7,0),(0,0,7,0),(0,0,7,0),(0,0,2,0)],.b (.b (.b (.b (.v 0x136323a2146424011d632da21d642d01) (.v 0x136323a214642401)) .z) (.b (.b (.v 0xd0d00000d0d0000000000000000) (.v 0x333000004340000053300000534)) (.b .z (.v 0xb1b0b1b0b1b0c1c1525152515251525)))) .z) .e .e) (.nd (3143,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100010001000100010a010a010a010a) (.v 0x1010101010101010100010001000100)) (.b (.v 0x101000001010101010101010101) (.v 0x101000001010000010100000101))) (.b (.b (.v 0x1000000010000000000010100000101) (.v 0x1000000010000000100000001000000)) (.b (.v 0x1000000010000000100000001000000) (.v 0x1010101010101010101010101010101)))) (.b (.b (.b (.v 0x1010101010101010101000101010001) .z) .z) .z)) .e .e)) (.nd (3177,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a0a010a1a0a010a) .z) .z) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x1201120112011201)))) .z) (.nd (3167,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) .z) .e .e) (.nd (3192,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1000100010001001a0a010a1a0a010a) (.v 0x1010101010101010100010001000100)) (.b (.v 0x101000001010101010101010101) (.v 0x101000001010000010100000101))) (.b (.b (.v 0xa0100000a0000000000010100000101) (.v 0x1010000010000000101000001000000)) (.b (.v 0x1010000010000000101000001000000) (.v 0x1010101010101011201120112011201)))) (.b (.b (.b (.v 0x1010101010101010001000100010001) .z) .z) .z)) .e .e)))
def cqs19 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3295,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) .z) (.nd (3257,false,[(2,0,0,1),(2,0,0,1),(0,0,0,1)],.b (.b (.b (.b (.v 0x1c1b011a1c010101) .z) (.b (.v 0x1b1b011a1b0101010000000000000000) (.v 0x1b1b011a1b0101010000000000000000))) (.b (.b (.v 0xc0000000c0000000000000000000000) .z) (.b .z (.v 0xc010c010c010c01)))) (.b (.b (.b (.v 0xb010b010b010b01) .z) .z) .z)) (.nd (3231,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1011a0101011a01) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) (.nd (3229,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1011a0101011a01) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) .e .e) (.nd (3241,false,[(2,0,0,1),(0,0,0,1),(0,0,0,1)],.b (.b (.b (.b (.v 0x1c2b013a1c010101) .z) (.b (.v 0x1b2b013a1b0101010000000000000000) (.v 0x1b2b013a1b0101010000000000000000))) (.b (.b (.v 0xc0000000c000000000000000000) .z) (.b .z (.v 0xc010c010c010c01)))) (.b (.b (.b (.v 0xb010b010b010b01) .z) .z) .z)) .e .e)) (.nd (3271,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100010001000100010a010a010a010a) (.v 0x1010101010101010100010001000100)) (.b (.v 0x1010000000100000101010101010101) (.v 0x1010000000100000101000000010000))) (.b (.b (.v 0x1000000010000000101000000010000) (.v 0x1000000010000000100000001000000)) (.b (.v 0x1000000010000000100000001000000) (.v 0x1010101010101010101010101010101)))) (.b (.b (.b (.v 0x1010101010101010100010001000000) .z) .z) .z)) (.nd (3269,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x112001200120012010a2a0a010a2a0a) (.v 0x1010101010101010100000000000000)) (.b (.v 0x1010000000100000101010101010101) (.v 0x1010000000100000101000000010000))) (.b (.b (.v 0x1a0000001a000101000000010000) .z) (.b (.v 0x100000001000000010000000100) (.v 0x1000100010001000122012201220122)))) (.b (.b (.b (.v 0x1010101010101010100010001000000) .z) .z) .z)) .e .e) (.nd (3293,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) .z) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x112011201120112)))) .z) .e .e))) (.nd (3335,false,[(4,0,1,0),(0,0,1,0),(0,0,1,0)],.b (.b (.b (.b (.v 0x100010001000100013a011c013b011c) (.v 0x101010101010101013a011b013b011b)) (.b (.v 0x101010101010101) .z)) (.b (.b (.v 0x10c0000010c00000000000000000000) (.v 0x10b4a0b010b2b0b010c4a0c010c2b0c)) (.b (.v 0x1010101010101010101000001010000) (.v 0x1010101010101010101010101010101)))) (.b (.b (.b (.v 0x1010101010101010101000000000000) .z) .z) .z)) (.nd (3305,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a0a010a1a0a010a) .z) .z) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x1201120112011201)))) .z) (.nd (3304,true,[(8,0,5,1),(0,0,5,1),(0,0,5,1),(0,0,3,1),(0,0,2,1)],.b (.b (.b (.b (.v 0x25060006000600061e0e920e1e0e450e) (.v 0x34159215331554152505000500050005)) (.b (.v 0x1d1e0000001e00003414921433145414) (.v 0x1d1d0000001d00003425000000250000))) (.b (.b (.v 0xe1e00000e1e3434000000340000) (.v 0x1525000015250000162500001625)) (.b (.v 0x2444000024440000254400002544) (.v 0x15001544150015440e820e350e840e35)))) (.b (.b (.b (.v 0x24822444248423440d000d350d000035) .z) .z) .z)) .e .e) (.nd (3321,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a0a010a1a0a010a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x1201120112011201)))) .z) .e .e)) (.nd (3359,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1011a1a01011a1a) .z) .z) (.b (.b (.v 0xa0a00000a0a00000000000000000000) (.v 0x112011201120112)) (.b .z (.v 0x112011201120112)))) .z) (.nd (3357,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1011a1a01011a1a) .z) .z) (.b (.b (.v 0xa0a00000a0a0000000000000000) (.v 0x112011201120112)) (.b .z (.v 0x112011201120112)))) .z) .e .e) (.nd (3369,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a1a01011a1a0101) .z) .z) (.b (.b (.v 0xa0a00000a0a0000000000000000) (.v 0x1201120112011201)) (.b .z (.v 0x1201120112011201)))) .z) .e .e)))
def cqm20 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3193,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a0a010a1a0a010a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x1201120112011201)))) .z) cqs18 cqs19
def cqm21 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2951,false,[(6,0,1,3),(1,0,1,3),(0,0,1,3),(0,0,1,3),(0,0,1,3)],.b (.b (.b (.b (.v 0xe000e000e000e000e520e2e0e530e2e) (.v 0xd520d2c0d530d230d000d000d000d00)) (.b (.v 0xc520c2c0c530b23) .z)) (.b (.b (.v 0x1e0e000e1e0e000e0000000000000000) (.v 0x1d0d000d1d0d000d1d0e000e1d0e000e)) (.b (.v 0x1c0c000c1b0c000c1c0d000d1b0d000d) (.v 0x1c0d000d1b0d000d1d0e620e1d0e3b0e)))) (.b (.b (.b (.v 0x1c0c620c1b0c3b031d0d000d1d0d000d) .z) .z) .z)) cqm17 cqm20
def cqs22 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3425,false,[(0,2,1,3),(0,2,1,3),(0,2,1,3),(0,0,1,3)],.b (.b (.b (.b (.v 0x10d0000010d1a0d010d1c0d010d) (.v 0x101000001010000010c0000010c)) (.b (.v 0x10d0000010d0000010b0000010b) (.v 0x10c0000010c0000010c0000010c))) (.b (.b (.v 0x1d0d00001d0d0000010b0000010b) (.v 0xc0c0c000c0c0c000d0c0d000d0c0d)) (.b (.v 0xa0b0b0b0b0b0b0b0a0c0b0c0b0c0b0c) (.v 0x10b0100010b010a010c010b010c01)))) (.b (.b (.b (.v 0x10b0100010b0100010c0100010c01) .z) .z) .z)) (.nd (3416,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a010a010a010a) (.v 0x1010101010101010000000000000000)) (.b (.v 0x101010101010101) (.v 0x100000001000000))) (.b (.b (.v 0x100000001000000) .z) (.b (.v 0x1000000010000000100000001) (.v 0x1000000010101010101010101)))) (.b (.b (.b (.v 0x1010101010101010000000100000001) .z) .z) .z)) (.nd (3400,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a010a010a010a) (.v 0x1010101010101010000000000000000)) (.b (.v 0x101010101010101) (.v 0x10000000100))) (.b (.b (.v 0x10000000100) .z) (.b (.v 0x1000000010000000100000001) (.v 0x1000000010101010101010101)))) (.b (.b (.b (.v 0x1010101010101010000000100000001) .z) .z) .z)) (.nd (3399,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100010001000100010a010a010a010a) (.v 0x1010101010101010100010001000100)) (.b (.v 0x101010101010101) .z)) (.b (.b (.v 0x1000000010000000000000000000000) (.v 0x1000000010000000100000001000000)) (.b (.v 0x1010001010100010101000101010001) (.v 0x1010101010101010101010101010101)))) (.b (.b (.b (.v 0x1010101010101010101000101010001) .z) .z) .z)) (.nd (3393,false,[(0,3,2,2),(0,3,2,2),(0,0,2,0),(0,0,2,0)],.b (.b (.b (.b (.v 0x5010500050105120d010d010d010d) (.v 0x12010101130101010004010400040104)) (.b (.v 0x125000001251213011313130113) (.v 0x101000001010000012400000124))) (.b (.b (.v 0x1d0d00001d0d0000012300000123) (.v 0x1c0400001c0400001c0500001c05)) (.b (.v 0x131b0000131b0000131d0000131d) (.v 0x11301000113011201010101010101)))) (.b (.b (.b (.v 0x12011301010113010001010100010101) .z) .z) .z)) .e .e) .e) (.nd (3402,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a010a010a010a) .z) (.b (.v 0x100000001000000000000000000) (.v 0x1010101010101010000000000000000))) (.b .z (.b .z (.v 0x101010101010101)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) .e .e)) (.nd (3421,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) .z) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x112011201120112)))) .z) (.nd (3418,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a010a010a010a) .z) (.b (.v 0x1000000010000000000000000000000) (.v 0x1010101010101010000000000000000))) (.b .z (.b .z (.v 0x101010101010101)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) .e .e) (.nd (3423,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) .z) .e .e))) (.nd (3487,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1011a1a01011a1a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) .z) (.nd (3449,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a0a010a1a0a010a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x1201120112011201)))) .z) (.nd (3433,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a0a010a1a0a010a) .z) .z) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x1201120112011201)))) .z) .e .e) (.nd (3485,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1011a1a01011a1a) .z) .z) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x112011201120112)))) .z) .e .e)) (.nd (3513,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a1a01011a1a0101) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x1201120112011201)))) .z) (.nd (3497,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a1a01011a1a0101) .z) .z) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x1201120112011201)))) .z) .e .e) (.nd (3521,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100010001000000010a010a010a010a) (.v 0x1010101010101010100010001000000)) (.b (.v 0x101000000000101010101010101) (.v 0x101000000000000010100000100))) (.b (.b (.v 0x1000000000000000000010100000100) (.v 0x1000000000000000100000000000000)) (.b (.v 0x1010000000100000101000000010000) (.v 0x1010101010101000101010101010101)))) (.b (.b (.b (.v 0x1010101010101010101000100010000) .z) .z) .z)) .e .e)))
def cqs23 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3551,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) .z) (.nd (3544,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a010a010a010a) (.v 0x1010101010101010000000000000000)) (.b (.v 0x101010101010101) (.v 0x100000001000000))) (.b (.b (.v 0x100000001000000) .z) (.b (.v 0x10000000100000001000000010000) (.v 0x10000000100000101010101010101)))) (.b (.b (.b (.v 0x1010101010101010001000000010000) .z) .z) .z)) (.nd (3528,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a010a010a010a) (.v 0x1010101010101010000000000000000)) (.b (.v 0x101010101010101) (.v 0x10000000100))) (.b (.b (.v 0x10000000100) .z) (.b (.v 0x10000000100000001000000010000) (.v 0x10000000100000101010101010101)))) (.b (.b (.b (.v 0x1010101010101010001000000010000) .z) .z) .z)) (.nd (3527,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100010001000100010a010a010a010a) (.v 0x1010101010101010100010001000100)) (.b (.v 0x101010101010101) .z)) (.b (.b (.v 0x1000000010000000000000000000000) (.v 0x1000000010000000100000001000000)) (.b (.v 0x1010000010100000101000001010000) (.v 0x1010101010101010101010101010101)))) (.b (.b (.b (.v 0x1010101010101010101000000010000) .z) .z) .z)) .e .e) (.nd (3530,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a010a010a010a) .z) (.b (.v 0x100000001000000000000000000) (.v 0x1010101010101010000000000000000))) (.b .z (.b .z (.v 0x101010101010101)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) .e .e)) (.nd (3548,false,[(4,0,3,0),(3,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0x115000000000000010d2a0d010d010d) (.v 0x1150000001500000114000000000000)) (.b (.v 0x115000000150000010b0000000b0000) (.v 0x101000000010000010c0000000c0000))) (.b (.b (.v 0xd25000000000000010b0000000b0000) (.v 0x4240400040000000524050005000000)) (.b (.v 0x131b1322131b1301051b0522051b0501) (.v 0x11b0100010000000125012201250101)))) (.b (.b (.b (.v 0x11b0100010000000125010001000000) .z) .z) .z)) (.nd (3546,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a010a010a010a) .z) (.b (.v 0x1000000010000000000000000000000) (.v 0x1010101010101010000000000000000))) (.b .z (.b .z (.v 0x101010101010101)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) .e .e) (.nd (3549,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) .z) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x112011201120112)))) .z) .e .e))) (.nd (3585,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x12011201120112010a1a0a010a1a0a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x10000000100000001000000010000)) .z)) .z) (.nd (3561,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a0a010a1a0a010a) .z) .z) (.b (.b (.v 0xa0000000a000000000000000000) .z) (.b .z (.v 0x1201120112011201)))) .z) (.nd (3553,false,[(0,4,3,7),(0,2,1,6),(0,0,1,0),(0,0,1,0)],.b (.b (.b (.b (.v 0x10d0000000d520d010d520d010d) (.v 0x101000000010000010c0000000c)) (.b (.v 0x133000000340000014200000042) (.v 0x142000000420000013300000034))) (.b (.b (.v 0x3b0d00002c0d00000000014200000042) (.v 0x3b0c1c0c2c0c1c0c3b0d1c002c0d1c00)) (.b (.v 0x32323232323232323232323232323232) (.v 0x32010001320100003201320132013201)))) (.b (.b (.b (.v 0x32010001320100003201000132010000) .z) .z) .z)) .e .e) (.nd (3577,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a0a010a1a0a010a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000000000) .z) (.b .z (.v 0x1201120112011201)))) .z) .e .e)) (.nd (3594,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x22012201220122010a2a0a010a2a0a01) (.v 0x101010101010101)) (.b (.v 0x12001200120012000000000000000000) (.v 0x100010001000100))) (.b (.b (.v 0xa1a00000a1a00000000000000000000) (.v 0x1010000010100000101000001010000)) .z)) .z) (.nd (3593,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x12011201120112010a1a0a010a1a0a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x10000000100000001000000010000)) .z)) .z) .e .e) (.nd (3598,false,[(4,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.v 0xc2b0c4a0c2b0c010c2c0c4a0c2c0c01) (.v 0xb2b0b4a0b2b0b01)) .z) (.b (.b (.v 0x1c0000001c00000000000000000000) (.v 0x1b0000001b0000001b0000001b0000)) (.b .z (.v 0x13001300130013001400140014001400)))) .z) .e .e)))
def cqm24 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3523,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100010001000000010a010a010a010a) (.v 0x1010101010101010100010001000000)) (.b (.v 0x1010000000000000101010101010101) (.v 0x1010000000000000101000001000000))) (.b (.b (.v 0x1000000000000000101000001000000) (.v 0x1000000000000000100000000000000)) (.b (.v 0x1010000000100000101000000010000) (.v 0x1010101010101000101010101010101)))) (.b (.b (.b (.v 0x1010101010101010101010001010000) .z) .z) .z)) cqs22 cqs23
def cqs25 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3761,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a010a010a01) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0x1000000010000000000000000000000) .z) (.b .z (.v 0x100010001000100)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) (.nd (3641,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x12011201120112010a1a0a010a1a0a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x10000000100000001000000010000)) .z)) .z) (.nd (3625,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x12011201120112010a1a0a010a1a0a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x10000000100000001000000010000)) .z)) .z) (.nd (3617,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x12011201120112010a1a0a010a1a0a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x10000000100000001000000010000)) .z)) .z) (.nd (3609,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x12011201120112010a1a0a010a1a0a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x10000000100000001000000010000)) .z)) .z) .e .e) .e) (.nd (3633,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x12011201120112010a1a0a010a1a0a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x10000000100000001000000010000)) .z)) .z) .e .e)) (.nd (3745,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1000000010a010a010a010a01) (.v 0x1000000010000000100000001)) (.b (.v 0x1010101010101010000000100000001) (.v 0x1010101010101010001000100010001))) (.b (.b (.v 0x1000000010000000101010101010101) (.v 0x1010101010101010100010001000100)) (.b (.v 0x1010101010101010100010001000100) (.v 0x1000000010000000100000001000000)))) (.b (.b (.b (.v 0x1000000010000000100000001000000) .z) .z) .z)) (.nd (3713,false,[(3,0,0,2),(0,0,0,2),(0,0,0,2)],.b (.b (.b (.b (.v 0x14001400140014000c2c0c420c2c0c01) (.v 0x13001300130013000000000000000000)) (.b (.v 0x142b1442142b14010000000000000000) (.v 0x132b1342132b13010000000000000000))) (.b (.b (.v 0x1c0c00001c0c00000000000000000000) .z) (.b .z (.v 0x1b0400001b040000)))) (.b (.b (.b (.v 0x1b0b00001b0b0000) .z) .z) .z)) .e .e) (.nd (3747,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10000000100000a010a010a010a01) (.v 0x10000000100000001000000010000)) (.b (.v 0x1010101010101010001000000010000) (.v 0x1010101010101010101010001010100))) (.b (.b (.v 0x1000000010000000101010001010100) (.v 0x1010101010101010100010001000100)) (.b (.v 0x1010101010101010100010001000100) (.v 0x1000000010000000100000001000000)))) (.b (.b (.b (.v 0x1000000010000000100000001000000) .z) .z) .z)) .e .e))) (.nd (3857,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a010a010a01) (.v 0x1000000010000000000000000)) (.b (.v 0x100000001) (.v 0x101010101010101))) (.b (.b (.v 0x101010101010101) (.v 0x1000000010000000101010101010101)) (.b (.v 0x1010101010101010100000001000000) (.v 0x1000000010000000000000000000000)))) (.b (.b (.b (.v 0x1000000010000000000000000000000) .z) .z) .z)) (.nd (3841,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1000000010a010a010a010a01) (.v 0x101010101010101)) .z) (.b (.b .z (.v 0x1010101010101010101010101010101)) .z)) .z) (.nd (3763,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a010a010a01) .z) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0x1000000010000000000000000000000) .z) (.b .z (.v 0x100010001000100)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) .e .e) (.nd (3843,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10000000100000a010a010a010a01) (.v 0x101010101010101)) .z) (.b (.b .z (.v 0x1010101010101010101010101010101)) .z)) .z) .e .e)) (.nd (3866,false,[(3,0,2,2),(3,0,2,2),(0,0,0,2),(0,0,0,2)],.b (.b (.b (.b (.v 0x25010000000000000d010d120d010d01) (.v 0x24010000000100000101000000000000)) (.b (.v 0x5010500050000002301000000010000) (.v 0x4010400040000000101011201010101))) (.b (.b (.v 0xd1d0000000000001301131213011301) (.v 0x1010100010000000101011201010101)) (.b (.v 0x1130112011301010113010001000000) (.v 0x1d1300001d000000051c000000000000)))) (.b (.b (.b (.v 0x1b1300001b000000041c000000000000) .z) .z) .z)) (.nd (3859,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a010a010a01) (.v 0x10000000100000000000000000000)) (.b (.v 0x1000000010000) (.v 0x101010101010101))) (.b (.b (.v 0x101010101010101) (.v 0x1000000010000000101010101010101)) (.b (.v 0x1010101010101010100000001000000) (.v 0x1000000010000000000000000000000)))) (.b (.b (.b (.v 0x1000000010000000000000000000000) .z) .z) .z)) .e .e) (.nd (3869,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x112011201120112)) .z)) .z) .e .e)))
def cqs26 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3976,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1000101010000000a1a0a010a1a0a01) (.v 0x1010101010101010100010101000000)) (.b (.v 0x1000000000101010101010101) (.v 0x1000000000000010100000100))) (.b (.b (.v 0x10000000000000000010100000100) (.v 0x1010000010000000101000001000000)) (.b (.v 0x1010000010100000101000001010000) (.v 0x1010001010100001201120112011201)))) (.b (.b (.b (.v 0x1010101010101010001000100010000) .z) .z) .z)) (.nd (3897,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa1a0a010a1a0a01) .z) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x1201120112011201)) .z)) .z) (.nd (3881,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa1a0a010a1a0a01) .z) .z) (.b (.b (.v 0xa0000000a0000000000000000) (.v 0x1201120112011201)) .z)) .z) (.nd (3871,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x112011201120112)) .z)) .z) .e .e) (.nd (3882,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a010a010a01) .z) (.b (.v 0x10001000100010000000000000000) (.v 0x10001000100010101010101010101))) (.b (.b (.v 0x1000000010101010101010101) (.v 0x1000101010000000101010101010101)) (.b (.v 0x1010101010101010101010101010101) (.v 0x1000101010000010000000100000001)))) (.b (.b (.b (.v 0x1000101010000010000000100000001) .z) .z) .z)) .e .e)) (.nd (3971,true,[(18,0,6,2),(0,0,0,2),(0,0,0,2)],.b (.b (.b (.b (.v 0x14321400140000000c320c1c0c720c1c) (.v 0x13321302137213227232720072000000)) (.b (.v 0x14320000000000007232720272727222) (.v 0x1332000000000000a2320000a2000000))) (.b (.b (.v 0x1c0c000000000000a2320000a2000000) (.v 0xaa0a000000000000aa0a000000000000)) (.b (.v 0xaa0a0000000a0000aa0a0000000a0000) (.v 0xaa0aaa00aa0a00001b04aa041b04ea04)))) (.b (.b (.b (.v 0xaa0aaa0aaa0aea0a1b0baa001b0b0000) .z) .z) .z)) (.nd (3969,true,[(8,0,2,4),(0,0,2,4),(0,0,2,2),(0,0,2,1)],.b (.b (.b (.b (.v 0x500051c050000000d7a0d1d0d7b0d1d) (.v 0x147a143b147b143b0c000c1c0c000c00)) (.b (.v 0x1d34000000002b7a2b3b2b7b2b3b) (.v 0x24340000000000001c3b00001c00))) (.b (.b (.v 0x1d0d00000000000000002b3b00002b00) (.v 0x24140000241400002415000024150000)) (.b (.v 0x4333000043330000432c0000432c0000) (.v 0x43040004430400002c0d920d2c0d530d)))) (.b (.b (.b (.v 0x43139213431353132c1c001c001c0000) .z) .z) .z)) .e .e) (.nd (3973,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x10001000100010a010a010a010a01) (.v 0x1010101010101010001000100010001)) (.b (.v 0x101010101010101) .z)) (.b (.b (.v 0x100000001000000000000000000) (.v 0x100000001000000010000000100)) (.b (.v 0x10101000101000001010100010100) (.v 0x1010101010101010101010101010101)))) (.b (.b (.b (.v 0x1010101010101010001010100010000) .z) .z) .z)) .e .e))) (.nd (4001,true,[(0,6,5,11),(0,3,2,6),(0,0,2,1),(0,0,2,0)],.b (.b (.b (.b (.v 0x51c0000051c0de20d1d0de20d1d) (.v 0x22a2000022a200000c1c00000c1c)) (.b (.v 0x4ba2000044a2000062a2000062a2) (.v 0x62a2000062a200004ba2000044a2))) (.b (.b (.v 0x5b0d0000440d0000000062a2000062a2) (.v 0x5b142c1444142c145b152c0044152c00)) (.b (.v 0x82828282828282828282828282828282) (.v 0x820c000c820c000c8215821582158215)))) (.b (.b (.b (.v 0x82420042824200428242004282420042) .z) .z) .z)) (.nd (3987,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) (.b (.v 0x1000100010000000000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0x1000000000000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) (.nd (3985,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) (.b (.v 0x1000100010001000000000000000000) (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0x1000000010000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) .e .e) (.nd (3992,false,[(3,0,3,1),(3,0,3,1),(0,0,0,1),(0,0,0,1)],.b (.b (.b (.b (.v 0x1010100010000000d1d0d1a0d1d0d01) (.v 0x11b011a011b01010101010001000000)) (.b (.v 0xd1c000000000000011b011a011b0101) (.v 0xc1c000000000000251b000025000000))) (.b (.b (.v 0xd01000000000000231b000023000000) (.v 0x1010000000000002501000000000000)) (.b (.v 0x23010000000100002401000000010000) (.v 0x1010100010100000d010d220d010d01)))) (.b (.b (.b (.v 0x23012322230123010c010c000c010000) .z) .z) .z)) .e .e)) (.nd (4017,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) (.b (.v 0x100000001000000000000000000) (.v 0x100000001000000000000000000))) (.b (.b (.v 0x1000000010000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) (.nd (4003,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) (.v 0x10000000100000000000000000000)) (.b (.v 0x10000000100000001000000010000) (.v 0x10000000100000001000000010000))) (.b (.b (.v 0x1000000010000) .z) (.b (.v 0x1010101010101010101010101010101) (.v 0x112011201120112)))) (.b (.b (.b (.v 0x1000100010001000100010001000100) .z) .z) .z)) .e .e) (.nd (4019,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0xa010a1a0a010a1a) .z) (.b (.v 0x1000000010000000000000000000000) (.v 0x1000000010000000000000000000000))) (.b (.b (.v 0x1000000000000000000000000000000) .z) (.b .z (.v 0x112011201120112)))) (.b (.b (.b (.v 0x101010101010101) .z) .z) .z)) .e .e)))
def cqm27 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3870,false,[(2,0,3,1),(2,0,3,1),(2,0,3,1),(0,0,3,1)],.b (.b (.b (.b (.v 0xd0100000d0000000d010d1a0d010d01) (.v 0xc0100000c0000000c0100000c000000)) (.b (.v 0xd010000000000000b0100000b000000) (.v 0xc010000000000000101000001000000))) (.b (.b (.v 0xd1d0000000000000b0100000b000000) (.v 0x10c010001000000010c010a010c0101)) (.b (.v 0x10b010001000000010b010001000000) (.v 0xc0b0c0a0c0b0c010d0c0d000d000000)))) (.b (.b (.b (.v 0xb0b0b0a0b0b0b010c0c0c000c000000) .z) .z) .z)) cqs25 cqs26
def cqm28 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3601,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x12011201120112010a1a0a010a1a0a01) (.v 0x101010101010101)) .z) (.b (.b (.v 0xa0000000a00000000000000000000) (.v 0x10000000100000001000000010000)) .z)) .z) cqm24 cqm27
def cqm29 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3385,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x1a1a01011a1a0101) .z) .z) (.b (.b (.v 0xa0a00000a0a00000000000000000000) (.v 0x1201120112011201)) (.b .z (.v 0x1201120112011201)))) .z) cqm21 cqm28
def cqm30 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2515,false,[(0,0,0,0)],.b (.b (.b (.b (.v 0x100000000000000010a1a0a010a1a0a) (.v 0x1010000000100000100000000000000)) (.b (.v 0x1010100010000000101000000010000) (.v 0x1010100010000000101010101010101))) (.b (.b (.v 0x1000000000000000101010101010101) (.v 0x1000100010000000112011201120112)) (.b (.v 0x1010101010101010101010101010100) (.v 0x1010000010000000101000000000000)))) (.b (.b (.b (.v 0x1010000010000000101000000000000) .z) .z) .z)) cqm14 cqm29
abbrev bstPot144 := cqm30
theorem ok_cqs0 : cqs0.all checkPot144 = true := by decide
theorem ok_cqs1 : cqs1.all checkPot144 = true := by decide
theorem ok_cqm2 : cqm2.all checkPot144 = true := by simp only [cqm2, BST.all, ok_cqs0, ok_cqs1, Bool.and_true]; decide
theorem ok_cqs3 : cqs3.all checkPot144 = true := by decide
theorem ok_cqs4 : cqs4.all checkPot144 = true := by decide
theorem ok_cqm5 : cqm5.all checkPot144 = true := by simp only [cqm5, BST.all, ok_cqs3, ok_cqs4, Bool.and_true]; decide
theorem ok_cqm6 : cqm6.all checkPot144 = true := by simp only [cqm6, BST.all, ok_cqm2, ok_cqm5, Bool.and_true]; decide
theorem ok_cqs7 : cqs7.all checkPot144 = true := by decide
theorem ok_cqs8 : cqs8.all checkPot144 = true := by decide
theorem ok_cqm9 : cqm9.all checkPot144 = true := by simp only [cqm9, BST.all, ok_cqs7, ok_cqs8, Bool.and_true]; decide
theorem ok_cqs10 : cqs10.all checkPot144 = true := by decide
theorem ok_cqs11 : cqs11.all checkPot144 = true := by decide
theorem ok_cqm12 : cqm12.all checkPot144 = true := by simp only [cqm12, BST.all, ok_cqs10, ok_cqs11, Bool.and_true]; decide
theorem ok_cqm13 : cqm13.all checkPot144 = true := by simp only [cqm13, BST.all, ok_cqm9, ok_cqm12, Bool.and_true]; decide
theorem ok_cqm14 : cqm14.all checkPot144 = true := by simp only [cqm14, BST.all, ok_cqm6, ok_cqm13, Bool.and_true]; decide
theorem ok_cqs15 : cqs15.all checkPot144 = true := by decide
theorem ok_cqs16 : cqs16.all checkPot144 = true := by decide
theorem ok_cqm17 : cqm17.all checkPot144 = true := by simp only [cqm17, BST.all, ok_cqs15, ok_cqs16, Bool.and_true]; decide
theorem ok_cqs18 : cqs18.all checkPot144 = true := by decide
theorem ok_cqs19 : cqs19.all checkPot144 = true := by decide
theorem ok_cqm20 : cqm20.all checkPot144 = true := by simp only [cqm20, BST.all, ok_cqs18, ok_cqs19, Bool.and_true]; decide
theorem ok_cqm21 : cqm21.all checkPot144 = true := by simp only [cqm21, BST.all, ok_cqm17, ok_cqm20, Bool.and_true]; decide
theorem ok_cqs22 : cqs22.all checkPot144 = true := by decide
theorem ok_cqs23 : cqs23.all checkPot144 = true := by decide
theorem ok_cqm24 : cqm24.all checkPot144 = true := by simp only [cqm24, BST.all, ok_cqs22, ok_cqs23, Bool.and_true]; decide
theorem ok_cqs25 : cqs25.all checkPot144 = true := by decide
theorem ok_cqs26 : cqs26.all checkPot144 = true := by decide
theorem ok_cqm27 : cqm27.all checkPot144 = true := by simp only [cqm27, BST.all, ok_cqs25, ok_cqs26, Bool.and_true]; decide
theorem ok_cqm28 : cqm28.all checkPot144 = true := by simp only [cqm28, BST.all, ok_cqm24, ok_cqm27, Bool.and_true]; decide
theorem ok_cqm29 : cqm29.all checkPot144 = true := by simp only [cqm29, BST.all, ok_cqm21, ok_cqm28, Bool.and_true]; decide
theorem ok_cqm30 : cqm30.all checkPot144 = true := by simp only [cqm30, BST.all, ok_cqm14, ok_cqm29, Bool.and_true]; decide
theorem ok_bstPot144 : bstPot144.all checkPot144 = true := ok_cqm30
def crs0 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (1311,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x1012a1a01012a1a) (.v 0x101012201010122)) (.b .z (.v 0x101010101010101))) .z) .z) (.b (.b (.b (.b (.v 0x101010101010101) .z) (.b (.v 0x101010101010101) (.v 0xa0a0000000a00000000000000000000))) (.b (.b (.v 0x1120000001200000112011201120112) (.v 0x11a011a011a011a0000000000000000)) (.b (.v 0x1010000000100000000000000000000) .z))) (.b (.b .z (.b .z (.v 0x1010101010101010000000000000000))) (.b (.b .z (.v 0x1010101010101010000000000000000)) .z)))) (.b (.b (.b (.b .z (.b .z (.v 0x1010000000100000000000000000000))) (.b (.b .z (.v 0x1010000000100000000000000000000)) .z)) .z) .z)) (.nd (1309,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x1012a1a01012a1a) (.v 0x101012201010122)) (.b .z (.v 0x101010101010101))) .z) .z) (.b (.b (.b (.b (.v 0x101010101010101) .z) (.b (.v 0x101010101010101) (.v 0xa0a00000a0a0000000000000000))) (.b (.b (.v 0x112000001120112011201120112) (.v 0x11a011a011a011a0000000000000000)) (.b (.v 0x101000001010000000000000000) .z))) (.b (.b .z (.b .z (.v 0x1010101010101010000000000000000))) (.b (.b .z (.v 0x1010101010101010000000000000000)) .z)))) (.b (.b (.b (.b .z (.b .z (.v 0x101000001010000000000000000))) (.b (.b .z (.v 0x101000001010000000000000000)) .z)) .z) .z)) (.nd (789,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x2200000022000a3a0a1a0a010a1a) .z) (.b (.v 0x2a012a012a012a010000000000000000) .z)) (.b (.b .z (.v 0x101000001010000000000000000)) (.b (.v 0x101000001010000000000000000) (.v 0x101000001010000000000000000)))) (.b (.b (.b (.v 0x101000001010000000000000000) (.v 0x101000001010000000000000000)) (.b (.v 0x101000001010000000000000000) (.v 0x10001000100010000000000000000))) (.b (.b (.v 0x10001000100010000000000000000) (.v 0x1010101010101010000000000000000)) (.b (.v 0x1010101010101010000000000000000) (.v 0x10001000100010000000000000000))))) (.b (.b (.b (.b (.v 0x10001000100010000000000000000) (.v 0x10001000100010000000000000000)) (.b (.v 0x10001000100010000000000000000) (.v 0xa0000000a0000000000000000))) (.b (.b (.v 0x3212011232120112) (.v 0x10000000100)) (.b (.v 0x10100000101) (.v 0x10000000100)))) (.b (.b (.b (.v 0x10000000100) (.v 0x1010100010101)) (.b (.v 0x1010100010101) (.v 0x101010101010101))) (.b (.b (.v 0x101010101010101) (.v 0x101010101010101)) (.b (.v 0x101010101010101) (.v 0x10100000101)))))) (.b (.b (.b (.b (.b (.v 0x10100000101) (.v 0x10100000101)) (.b (.v 0x10100000101) (.v 0x10100000101))) (.b (.b (.v 0x10100000101) (.v 0x10100000101)) (.b (.v 0x10100000101) .z))) .z) .z)) .e .e) .e) (.nd (1815,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x1010000010000000a010a1a0a010a1a) (.v 0x1010000010000000000000000000000)) (.b (.v 0x1010101010101010000000000000000) (.v 0x1010000010000000000000000000000))) (.b (.b (.v 0x1010000010000000000000000000000) (.v 0x1010000010000000000000000000000)) (.b (.v 0x1010000010000000000000000000000) (.v 0x1010000010000000000000000000000)))) (.b (.b (.b (.v 0x1010000010000000000000000000000) (.v 0x1010000010000000000000000000000)) (.b (.v 0x1010000010000000000000000000000) (.v 0x1010101010101000000000000000000))) (.b (.b (.v 0x1010101010101000000000000000000) (.v 0x1010101010101010000000000000000)) (.b (.v 0x1010101010101010000000000000000) (.v 0x10000000000000000000000000000))))) (.b (.b (.b (.b (.v 0x1010100010000000000000000000000) (.v 0x10000000000000000000000000000)) (.b (.v 0x1010100010000000000000000000000) (.v 0xa0000000a00000000000000000000))) (.b (.b (.v 0x112011201120112) (.v 0x100010001000000)) (.b (.v 0x1000000010000) (.v 0x100010001000000)))) (.b (.b (.b (.v 0x100010001000000) (.v 0x100010001000000)) (.b (.v 0x100010001000000) (.v 0x101010101010101))) (.b (.b (.v 0x101010101010100) (.v 0x100010001000000)) (.b (.v 0x101010101010101) (.v 0x101000000000000)))))) (.b (.b (.b (.b (.b (.v 0x101000000000000) (.v 0x101000000010000)) (.b (.v 0x101000000010000) .z)) (.b (.b (.v 0x101000000010000) .z) (.b (.v 0x101000000010000) .z))) .z) .z)) .e .e)
def crs1 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2968,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0xa1a0a010a1a0a01) .z) (.b (.v 0x101010101010101) .z)) (.b .z (.b (.v 0x101000101010000) (.v 0x101000101010000)))) (.b (.b (.b .z (.v 0x101010101010101)) (.b .z (.v 0x101010101010101))) .z)) (.b (.b .z (.b (.b (.v 0x12011201120112010000000000000000) .z) .z)) (.b (.b (.b .z (.v 0x1000000000000000000000000)) (.b (.v 0x1000000000000000000000000) (.v 0x1000000000000000000000000))) (.b (.b (.v 0x1000000000000000000000000) (.v 0x1000000000000000000000000)) (.b (.v 0x1000000000000000000000000) (.v 0x1010101010101010000000000000000)))))) (.b (.b (.b (.b (.b (.v 0x1000000010000000000000000) (.v 0x1000000010000000000000000)) (.b (.v 0x1010101010101010000000000000000) .z)) (.b (.b (.v 0x1000000010000000000000000) .z) (.b (.v 0x1000000010000000000000000) .z))) .z) .z)) (.nd (2867,true,[(0,4,0,3),(0,0,0,3),(0,0,0,3)],.b (.b (.b (.b (.b (.b (.v 0x14000000140000000c6a0c9a0c2c0c3c) .z) (.b (.v 0x14000000140000000000000000000000) .z)) .z) (.b .z (.b .z (.b .z (.v 0x14000000140000000000000000000000))))) (.b (.b (.b (.b .z (.v 0x13000000130000000000000000000000)) (.b .z (.v 0xc000000000000000000000000))) (.b (.b (.v 0x6292249244922434) .z) (.b (.v 0x6204240443042404) .z))) .z)) (.b (.b (.b (.b .z (.b .z (.v 0x6204230443042304))) (.b (.b .z (.v 0x6203230343032303)) .z)) .z) .z)) (.nd (2545,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x2212000022123a0a1a0a3a0a1a0a) .z) (.b (.v 0x101000001010000000000000000) .z)) .z) (.b .z (.b .z (.b .z (.v 0x101000001010000000000000000))))) (.b (.b (.b (.b .z (.v 0x101000001010000000000000000)) (.b .z (.v 0xa0000000a00000000000000000000))) (.b (.b (.v 0x112321201123212) (.v 0x1a001a001a001a)) (.b (.v 0x12a012a012a012a) .z))) (.b (.b .z (.b .z (.v 0x1000100010001))) (.b (.b .z (.v 0x1000100010001)) .z)))) (.b (.b (.b (.b .z (.b .z (.v 0x101010101010101))) (.b (.b .z (.v 0x101010101010101)) .z)) .z) .z)) .e .e) .e) (.nd (2972,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0xa1a0a3a0a1a0a01) (.v 0x1222000012220000)) (.b (.v 0x101000001010000) .z)) (.b (.b (.v 0x101000001010000) (.v 0x101000001010000)) .z)) .z) (.b (.b (.b .z (.b .z (.v 0xa00000000000000000000000000))) (.b (.b (.v 0x12321201123212010000000000000000) (.v 0x2a012a012a012a010000000000000000)) (.b (.v 0x1a001a001a001a000000000000000000) (.v 0x1010101010101010000000000000000)))) (.b (.b (.b (.v 0x1010101010101010000000000000000) .z) .z) (.b .z (.b .z (.v 0x1000100010001000000000000000000)))))) (.b (.b (.b (.b (.b (.v 0x1000100010001000000000000000000) .z) .z) .z) .z) .z)) .e .e)
def crm2 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (2513,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x10a1a0a010a1a0a) .z) (.b (.v 0x1010101010101010000000000000000) .z)) .z) (.b .z (.b (.b .z (.v 0x1010101010101010000000000000000)) (.b (.v 0x1010101010101010000000000000000) .z)))) (.b (.b (.b (.b (.v 0x1000101010001010000000000000000) .z) (.b (.v 0x1000101010001010000000000000000) .z)) (.b (.b (.v 0x112011201120112) .z) .z)) (.b (.b (.b .z (.v 0x100000001000000)) (.b (.v 0x100000001000000) (.v 0x101010101010101))) (.b (.b (.v 0x100000001000000) (.v 0x100000001000000)) (.b (.v 0x101010101010101) (.v 0x100000001000000)))))) (.b (.b (.b (.b (.b (.v 0x100000001000000) (.v 0x100000001000000)) (.b (.v 0x100000001000000) .z)) (.b (.b (.v 0x100000001000000) .z) (.b (.v 0x100000001000000) .z))) .z) .z)) crs0 crs1
def crs3 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3395,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x10a010a010a010a) .z) (.b (.v 0x101010101010101) .z)) (.b (.b (.v 0x100000001000000) (.v 0x100000001000000)) (.b (.v 0x100000001000000) (.v 0x100000001000000)))) (.b (.b (.b (.v 0x100000001000000) (.v 0x101010101010101)) (.b (.v 0x100000001000000) (.v 0x101010101010101))) (.b (.b (.v 0x100000001000000) (.v 0x100000001000000)) (.b (.v 0x100000001000000) (.v 0x100000001000000))))) (.b (.b (.b (.b .z (.v 0x100000001000000)) (.b .z (.v 0x100000001000000))) (.b (.b (.v 0x1010101010101010000000000000000) .z) .z)) (.b .z (.b .z (.b .z (.v 0x1010101010101010000000000000000)))))) (.b (.b (.b (.b (.b (.v 0x1000101010001010000000000000000) (.v 0x1000101010001010000000000000000)) (.b (.v 0x1010101010101010000000000000000) .z)) (.b (.b (.v 0x1000101010001010000000000000000) .z) (.b (.v 0x1000101010001010000000000000000) .z))) .z) .z)) (.nd (3320,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x1a0a3a0a1a0a3a0a) (.v 0x22000000220000)) (.b (.v 0x12a012a012a012a) .z)) (.b (.b (.v 0x100010001000000) (.v 0x100010001000000)) (.b (.v 0x100010001000000) (.v 0x100010001000000)))) (.b (.b (.b (.v 0x100010001000000) (.v 0x101010101010101)) (.b (.v 0x100010001000000) (.v 0x101010101010101))) (.b (.b (.v 0x101000000010000) (.v 0x101000000010000)) (.b (.v 0x101000000010000) (.v 0x101000000010000))))) (.b (.b (.b (.b .z (.v 0x101000000010000)) (.b .z (.v 0xa0000000a0000000101000000010000))) (.b (.b (.v 0x12011232120112320000000000000000) (.v 0x1010000010000000000000000000000)) (.b (.v 0x10000000000000000000000000000) (.v 0x1010000010000000000000000000000)))) (.b (.b (.b (.v 0x1010000010000000000000000000000) (.v 0x1010000010000000000000000000000)) (.b (.v 0x1010000010000000000000000000000) (.v 0x1010000010000000000000000000000))) (.b (.b (.v 0x1010000010000000000000000000000) (.v 0x1010000010000000000000000000000)) (.b (.v 0x1010000010000000000000000000000) (.v 0x1010101010101010000000000000000)))))) (.b (.b (.b (.b (.b (.v 0x1010101010101000000000000000000) (.v 0x1010101010101000000000000000000)) (.b (.v 0x1010101010101010000000000000000) (.v 0x10000000000000000000000000000))) (.b (.b (.v 0x1010100010000000000000000000000) (.v 0x10000000000000000000000000000)) (.b (.v 0x1010100010000000000000000000000) .z))) .z) .z)) (.nd (3176,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x1a0a010a1a0a010a) (.v 0x10100000101)) (.b (.v 0x101010101010101) (.v 0x10100000101))) (.b (.b (.v 0x10000000100) (.v 0x10000000100)) (.b (.v 0x1010100010101) (.v 0x1010100010101)))) (.b (.b (.b (.v 0x101010101010101) (.v 0x101010101010101)) (.b (.v 0x101010101010101) (.v 0x101010101010101))) (.b (.b (.v 0x10100000101) (.v 0x10100000101)) (.b (.v 0x10100000101) (.v 0x10100000101))))) (.b (.b (.b (.b (.v 0x10100000101) (.v 0x10100000101)) (.b (.v 0x10100000101) (.v 0xa0000000a000000010100000101))) (.b (.b (.v 0x12011201120112010000000000000000) (.v 0x100000001000000000000000000)) (.b (.v 0x10001000100010000000000000000) .z))) (.b (.b (.b .z (.v 0x101000001010000000000000000)) (.b (.v 0x101000001010000000000000000) (.v 0x101000001010000000000000000))) (.b (.b (.v 0x101000001010000000000000000) (.v 0x101000001010000000000000000)) (.b (.v 0x101000001010000000000000000) (.v 0x1010101010101010000000000000000)))))) (.b (.b (.b (.b (.b (.v 0x10001000100010000000000000000) (.v 0x1010101010101010000000000000000)) (.b (.v 0x1010101010101010000000000000000) (.v 0x10001000100010000000000000000))) (.b (.b (.v 0x10001000100010000000000000000) (.v 0x10001000100010000000000000000)) (.b (.v 0x10001000100010000000000000000) .z))) .z) .z)) .e .e) .e) (.nd (3420,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x10a2a0a010a010a) (.v 0x12000000120000)) (.b (.v 0x1000000010000) .z)) (.b (.b (.v 0x1000000010000) (.v 0x1000000010000)) .z)) .z) (.b (.b (.b .z (.b .z (.v 0xa00000000000000000000000000))) (.b (.b (.v 0x1220101012201010000000000000000) (.v 0x1a011a011a011a010000000000000000)) (.b .z (.v 0x1010101010101010000000000000000)))) (.b (.b (.b (.v 0x1010101010101010000000000000000) .z) .z) .z))) .z) .e .e)
def crs4 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3889,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x1200000012000a2a0a010a2a0a01) .z) (.b (.v 0x100000001000000000000000000) .z)) .z) (.b .z (.b .z (.b .z (.v 0x100000001000000000000000000))))) (.b (.b (.b (.b .z (.v 0x100000001000000000000000000)) (.b .z (.v 0xa0000000a00000000000000000000))) (.b (.b (.v 0x101220101012201) .z) (.b (.v 0x11a011a011a011a) .z))) .z)) (.b (.b (.b (.b .z (.b .z (.v 0x101010101010101))) (.b (.b .z (.v 0x101010101010101)) .z)) .z) .z)) (.nd (3850,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0xa010a010a010a01) .z) (.b (.v 0x1010101010101010000000000000000) .z)) (.b (.b .z (.v 0x1000000000000000000000000)) (.b (.v 0x1000000000000000000000000) (.v 0x1000000000000000000000000)))) (.b (.b (.b (.v 0x1000000000000000000000000) (.v 0x1000000000000000000000000)) (.b (.v 0x1000000000000000000000000) (.v 0x1000000000000000000000000))) (.b (.b (.v 0x1000000000000000000000000) (.v 0x1010101010101010000000000000000)) (.b (.v 0x1010101010101010000000000000000) (.v 0x1000000000000000000000000))))) (.b (.b (.b (.b (.v 0x1000000010000000000000000) (.v 0x1000000000000000000000000)) (.b (.v 0x1000000010000000000000000) .z)) (.b (.b (.v 0x101010101010101) .z) .z)) (.b (.b (.b .z (.v 0x101000101010000)) (.b (.v 0x101000101010000) (.v 0x101010101010101))) (.b (.b (.v 0x101000101010000) (.v 0x101000101010000)) (.b (.v 0x101010101010101) .z))))) .z) .e .e) (.nd (3891,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x12000000120000000a2a0a3a0a2a0a3a) .z) (.b (.v 0x1000000010000000000000000000000) .z)) .z) (.b .z (.b .z (.b .z (.v 0x1000000010000000000000000000000))))) (.b (.b (.b (.b .z (.v 0x1000000010000000000000000000000)) (.b .z (.v 0xa0000000000000000000000000000))) (.b (.b (.v 0x132223201322232) .z) (.b (.v 0x11a011a011a011a) .z))) .z)) (.b (.b (.b (.b .z (.b .z (.v 0x101010101010101))) (.b (.b .z (.v 0x101010101010101)) .z)) .z) .z)) .e .e)
def crm5 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3532,true,[(4,0,3,0),(0,0,3,0),(0,0,3,0)],.b (.b (.b (.b (.b (.b (.v 0x7a0c4a0c010c010c) (.v 0x1400000014)) (.b (.v 0x1400000014) .z)) (.b (.b (.v 0x1400000014) (.v 0x1300000013)) .z)) .z) (.b (.b (.b .z (.b .z (.v 0xc0000000c0000000000000000000000))) (.b (.b (.v 0x72247242722401010000000000000000) (.v 0x4240442042404010000000000000000)) (.b .z (.v 0x4230442042304010000000000000000)))) (.b (.b (.b (.v 0x3230342032303010000000000000000) .z) .z) .z))) .z) crs3 crs4
def crm6 : BST (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ) × CTree) := .nd (3129,false,[(0,0,0,0)],.b (.b (.b (.b (.b (.b (.v 0x22010101220101011a2a01011a010101) (.v 0x1010101010101010000000000000000)) (.b .z (.v 0x1010101010101010000000000000000))) (.b (.b (.v 0x1010101010101010000000000000000) .z) .z)) .z) (.b (.b (.b .z (.b .z (.v 0xa0a00000a0000000000000000000000))) (.b (.b (.v 0x12011201120112011201000012000000) (.v 0x101000001000000)) (.b (.v 0x1a011a011a011a01) (.v 0x101000001000000)))) (.b (.b (.b (.v 0x101000001000000) .z) .z) (.b .z (.b .z (.v 0x101010101010101)))))) (.b (.b (.b (.b (.b (.v 0x101010101010101) .z) .z) .z) .z) .z)) crm2 crm5
abbrev bstPot624 := crm6
theorem ok_crs0 : crs0.all checkPot624 = true := by decide
theorem ok_crs1 : crs1.all checkPot624 = true := by decide
theorem ok_crm2 : crm2.all checkPot624 = true := by simp only [crm2, BST.all, ok_crs0, ok_crs1, Bool.and_true]; decide
theorem ok_crs3 : crs3.all checkPot624 = true := by decide
theorem ok_crs4 : crs4.all checkPot624 = true := by decide
theorem ok_crm5 : crm5.all checkPot624 = true := by simp only [crm5, BST.all, ok_crs3, ok_crs4, Bool.and_true]; decide
theorem ok_crm6 : crm6.all checkPot624 = true := by simp only [crm6, BST.all, ok_crm2, ok_crm5, Bool.and_true]; decide
theorem ok_bstPot624 : bstPot624.all checkPot624 = true := ok_crm6

def hasCert (r : ℕ) : Bool :=
  isSymbolic r || isSpecial19 r ||
  (bstNever32.find Prod.fst r).isSome ||
  (bstPot32.find Prod.fst r).isSome ||
  (bstPot144.find Prod.fst r).isSome ||
  (bstPot624.find Prod.fst r).isSome

def checkCovPow (lo : ℕ) : ℕ → Bool
  | 0 => hasCert lo
  | d + 1 => checkCovPow lo d && checkCovPow (lo + 2 ^ d) d

lemma checkCovPow_sound :
    ∀ d lo, checkCovPow lo d = true → ∀ r, lo ≤ r → r < lo + 2 ^ d → hasCert r = true := by
  intro d
  induction d with
  | zero =>
    intro lo h r h1 h2
    have : r = lo := by omega
    subst this; exact h
  | succ d' ih =>
    intro lo h r h1 h2
    simp only [checkCovPow, Bool.and_eq_true] at h
    have hpow : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by ring
    by_cases hlt : r < lo + 2 ^ d'
    · exact ih lo h.1 r h1 hlt
    · exact ih (lo + 2 ^ d') h.2 r (by omega) (by omega)

theorem ok_cov0 : checkCovPow 0 8 = true := by decide
theorem ok_cov1 : checkCovPow 256 8 = true := by decide
theorem ok_cov2 : checkCovPow 512 8 = true := by decide
theorem ok_cov3 : checkCovPow 768 8 = true := by decide
theorem ok_cov4 : checkCovPow 1024 8 = true := by decide
theorem ok_cov5 : checkCovPow 1280 8 = true := by decide
theorem ok_cov6 : checkCovPow 1536 8 = true := by decide
theorem ok_cov7 : checkCovPow 1792 8 = true := by decide
theorem ok_cov8 : checkCovPow 2048 8 = true := by decide
theorem ok_cov9 : checkCovPow 2304 8 = true := by decide
theorem ok_cov10 : checkCovPow 2560 8 = true := by decide
theorem ok_cov11 : checkCovPow 2816 8 = true := by decide
theorem ok_cov12 : checkCovPow 3072 8 = true := by decide
theorem ok_cov13 : checkCovPow 3328 8 = true := by decide
theorem ok_cov14 : checkCovPow 3584 8 = true := by decide
theorem ok_cov15 : checkCovPow 3840 8 = true := by decide

lemma all_4096_covered (r : ℕ) (hr : r < 4096) : hasCert r = true := by
  have hd : r / 256 < 16 := by omega
  interval_cases hq : r / 256
  · exact checkCovPow_sound 8 0 ok_cov0 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 256 ok_cov1 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 512 ok_cov2 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 768 ok_cov3 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 1024 ok_cov4 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 1280 ok_cov5 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 1536 ok_cov6 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 1792 ok_cov7 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 2048 ok_cov8 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 2304 ok_cov9 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 2560 ok_cov10 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 2816 ok_cov11 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 3072 ok_cov12 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 3328 ok_cov13 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 3584 ok_cov14 r (by omega) (by norm_num; omega)
  · exact checkCovPow_sound 8 3840 ok_cov15 r (by omega) (by norm_num; omega)
/-! ## Section 8: Main Theorem (`OMA.solution`) -/

lemma fits_allOnes {n : ℕ} (hn : 0 < n) : fits n (2 ^ n - 1) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  refine ⟨?_, by omega⟩
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => left; rfl
    | succ m' =>
      right
      have h2 : 2 ^ (m' + 2) = 2 * 2 ^ (m' + 1) := by ring
      have hp : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_pow _ 2 (by norm_num)
      simp only [Nat.add_sub_cancel]
      omega

lemma bound_all_rules {rule n input k : ℕ} (hr : rule < 4096) (hn : 0 < n) (hf : fits n input)
    (hrun : Runs rule ⟨false, [], input⟩ k none) : k ≤ bound n := by
  have hcov := all_4096_covered rule hr
  simp only [hasCert, Bool.or_eq_true] at hcov
  rcases hcov with ((((hsym | hsp) | hN) | h32) | h144) | h624
  · exact bound_of_isSymbolic hn hf hsym hrun
  · exact bound_of_isSpecial19 hsp hn hf hrun
  · cases hx : bstNever32.find Prod.fst rule with
    | none => simp [hx] at hN
    | some x =>
      obtain ⟨hchk, hkey⟩ := BST.find_all ok_bstNever32 hx
      rcases x with ⟨r, m0, m1⟩
      dsimp only at hkey; subst hkey
      exact False.elim (checkNever32_sound hchk hrun)
  · cases hx : bstPot32.find Prod.fst rule with
    | none => simp [hx] at h32
    | some x =>
      obtain ⟨hchk, hkey⟩ := BST.find_all ok_bstPot32 hx
      rcases x with ⟨r, ok5, ws, c0, c1⟩
      dsimp only at hkey; subst hkey
      exact checkPot32_sound hchk hn hf hrun
  · cases hx : bstPot144.find Prod.fst rule with
    | none => simp [hx] at h144
    | some x =>
      obtain ⟨hchk, hkey⟩ := BST.find_all ok_bstPot144 hx
      rcases x with ⟨r, ok5, ws, t⟩
      dsimp only at hkey; subst hkey
      exact checkPot144_sound hchk hn hf hrun
  · cases hx : bstPot624.find Prod.fst rule with
    | none => simp [hx] at h624
    | some x =>
      obtain ⟨hchk, hkey⟩ := BST.find_all ok_bstPot624 hx
      rcases x with ⟨r, ok5, ws, t⟩
      dsimp only at hkey; subst hkey
      exact checkPot624_sound hchk hn hf hrun

theorem main_proof : ∀ n : ℕ, 0 < n →
    allOnesWorst 378 n (2 ^ (n + 2) - 3) ∧
    allOnesWorst 1351 n (2 ^ (n + 2) - 3) ∧
    allOnesWorst 1447 n (2 * (n + 2) ^ 2 - 1) ∧
    IsGreatest (haltingTimes n) (if n < 5 then 2 * (n + 2) ^ 2 - 1 else 2 ^ (n + 2) - 3) := by
  intro n hn
  refine ⟨allOnesWorst_378 hn, allOnesWorst_1351 hn, allOnesWorst_1447 hn, ?_, ?_⟩
  · by_cases hlt : n < 5
    · rw [if_pos hlt]
      exact ⟨1447, by norm_num, 2 ^ n - 1, fits_allOnes hn, (allOnesWorst_1447 hn).1⟩
    · rw [if_neg hlt]
      exact ⟨378, by norm_num, 2 ^ n - 1, fits_allOnes hn, (allOnesWorst_378 hn).1⟩
  · rintro k ⟨rule, hr, input, hf, hrun⟩
    exact bound_all_rules hr hn hf hrun

end A393317Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a393317.main :=
  A393317Proof.main_proof
