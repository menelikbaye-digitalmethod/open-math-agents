import OMAReductions.R_oeis_a120275_R1

namespace A120275Prefix

abbrev modulus : ℕ := 3 ^ 60

def scan : ℕ → ℕ → Bool
  | 0, _ => false
  | s + 1, x => x % 3 == 2 || scan s (x / 3)

lemma scan_sound (s x : ℕ) (h : scan s x = true) :
    ∃ i < s, x / 3 ^ i % 3 = 2 := by
  induction s generalizing x with
  | zero => contradiction
  | succ s ih =>
    change (_ || _) = true at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih _ h
      exact ⟨i + 1, by omega, by rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩

lemma digit_transfer {p K x v : ℕ} (hp : p < K)
    (hc : 2 ^ x ≡ v [MOD 3 ^ K]) (hd : (v - 1) / 3 ^ p % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ x - 1) := by
  have hv : 0 < v := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hd
  have hx : 0 < 2 ^ x := by positivity
  have e : (2 ^ x - 1) % 3 ^ K = (v - 1) % 3 ^ K := by
    apply Nat.ModEq.add_right_cancel' 1
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ x),
      Nat.sub_add_cancel (by omega : 1 ≤ v)] using hc
  apply TernaryTwo.mem_of_digit p
  rw [← TernaryTwo.digMod _ _ K hp, e, TernaryTwo.digMod _ _ K hp]
  exact hd

-- At level j the represented exponents are r + (2 * 3 ^ j) * k.
def Valid (j : ℕ) (test : ℕ → ℕ → Bool) : Prop :=
  ∀ r v k : ℕ, 2 ^ r ≡ v [MOD modulus] → test r v = true →
    10000 ≤ r + 2 * 3 ^ j * k → r + 2 * 3 ^ j * k ≤ 10 ^ 9 →
    2 ∈ Nat.digits 3 (2 ^ (r + 2 * 3 ^ j * k) - 1)

-- The stride at level 19 exceeds the upper bound, so only r can occur.
def leaf (r v : ℕ) : Bool :=
  Nat.blt r 10000 || Nat.blt 1000000000 r || scan 41 ((v - 1) / 3 ^ 19)

lemma leaf_valid : Valid 19 leaf := by
  intro r v k hv ht hlo hhi
  change r + 2324522934 * k ≤ 1000000000 at hhi
  have hk : k = 0 := by omega
  subst k
  simp only [Nat.mul_zero, Nat.add_zero] at *
  simp only [leaf, Bool.or_eq_true, Nat.blt_eq] at ht
  rcases ht with (hlt | hgt) | h
  · omega
  · omega
  · obtain ⟨i, hi, hd⟩ := scan_sound _ _ h
    apply digit_transfer (p := 19 + i) (K := 60) (by omega) hv
    rwa [pow_add, ← Nat.div_div_eq_div_mul]

-- A remainder strictly above 2q has digit 2 at q after subtracting one.
-- Otherwise split k by its remainder modulo three.
def layer (q a b : ℕ) (next : ℕ → ℕ → Bool) (r v : ℕ) : Bool :=
  Nat.blt (2 * q) (v % (3 * q)) ||
    (next r v && next (r + 2 * q) (v * a % modulus) &&
      next (r + 4 * q) (v * b % modulus))

lemma layer_valid {j a b : ℕ} {next : ℕ → ℕ → Bool} (hj : j < 60)
    (ha : 2 ^ (2 * 3 ^ j) ≡ a [MOD modulus])
    (hb : 2 ^ (4 * 3 ^ j) ≡ b [MOD modulus])
    (hs : Valid (j + 1) next) : Valid j (layer (3 ^ j) a b next) := by
  intro r v k hv ht hlo hhi
  change (_ || _) = true at ht
  rcases Bool.or_eq_true_iff.mp ht with hd | ht
  · let w := v % 3 ^ (j + 1)
    have lo : 2 * 3 ^ j < w := by simpa only [w, pow_succ', Nat.blt_eq] using hd
    have hi : w < 3 * 3 ^ j := by
      simpa only [w, pow_succ'] using Nat.mod_lt v (by positivity : 0 < 3 ^ (j + 1))
    have digit : (w - 1) / 3 ^ j = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    apply digit_transfer (p := j) (K := j + 1) (v := w) (by omega) _ (by rw [digit])
    rw [pow_add 2 r, pow_mul]
    have hp := ((TernaryTwo.per j).pow k).mul_left (2 ^ r)
    rw [one_pow, mul_one] at hp
    exact (hp.trans (hv.of_dvd (pow_dvd_pow 3 (by omega)))).trans (Nat.mod_modEq _ _).symm
  · simp only [Bool.and_eq_true] at ht
    let t := k / 3
    have decomp : k = k % 3 + 3 * t := (Nat.mod_add_div _ _).symm
    have lift (d : ℕ) (h : k % 3 = d) :
        r + 2 * 3 ^ j * k = r + (2 * d) * 3 ^ j + 2 * 3 ^ (j + 1) * t := by
      conv_lhs => rw [decomp, h]
      ring
    have hm := Nat.mod_lt k (by decide : 0 < 3)
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h
    · have e := lift 0 h
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at e
      rw [e] at hlo hhi ⊢
      exact hs r v t hv ht.1.1 hlo hhi
    · have e := lift 1 h
      rw [e] at hlo hhi ⊢
      apply hs _ _ t _ ht.1.2 hlo hhi
      rw [pow_add]
      exact (hv.mul ha).trans (Nat.mod_modEq _ _).symm
    · have e := lift 2 h
      rw [e] at hlo hhi ⊢
      apply hs _ _ t _ ht.2 hlo hhi
      rw [pow_add]
      exact (hv.mul hb).trans (Nat.mod_modEq _ _).symm

def factor : ℕ → ℕ
  | 0 => 4
  | j + 1 => factor j ^ 3 % modulus

lemma factor_correct (j : ℕ) : 2 ^ (2 * 3 ^ j) ≡ factor j [MOD modulus] := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, ← Nat.mul_assoc, pow_mul]
    exact (ih.pow 3).trans (Nat.mod_modEq _ _).symm

lemma square_correct (j : ℕ) :
    2 ^ (4 * 3 ^ j) ≡ factor j ^ 2 % modulus [MOD modulus] := by
  rw [show 4 * 3 ^ j = (2 * 3 ^ j) * 2 by ring, pow_mul]
  exact ((factor_correct j).pow 2).trans (Nat.mod_modEq _ _).symm

def stages : ℕ → ℕ → ℕ → Bool
  | 0 => leaf
  | t + 1 =>
    let j := 18 - t
    layer (3 ^ j) (factor j) (factor j ^ 2 % modulus) (stages t)

lemma stages_valid (t : ℕ) (ht : t ≤ 19) : Valid (19 - t) (stages t) := by
  induction t with
  | zero => exact leaf_valid
  | succ t ih =>
    have hj : 19 - (t + 1) = 18 - t := by omega
    have hs : 18 - t + 1 = 19 - t := by omega
    rw [hj]
    apply layer_valid (by omega) (factor_correct _) (square_correct _)
    rw [hs]
    exact ih (by omega)

lemma layer_cut {q a b r v : ℕ} {next : ℕ → ℕ → Bool}
    (h : Nat.blt (2 * q) (v % (3 * q)) = true) : layer q a b next r v = true := by
  simp [layer, h]

lemma layer_join {q a b r v : ℕ} {next : ℕ → ℕ → Bool}
    (h₀ : next r v = true)
    (h₁ : next (r + 2 * q) (v * a % modulus) = true)
    (h₂ : next (r + 4 * q) (v * b % modulus) = true) :
    layer q a b next r v = true := by
  simp [layer, h₀, h₁, h₂]

-- Split the first six levels to bound the size of each kernel computation.
set_option maxHeartbeats 8000000 in
lemma roots (r : ℕ) (hr : r < 2) : stages 19 r (2 ^ r) = true := by
  interval_cases r
  iterate 6
    all_goals first | exact layer_cut (by decide) | apply layer_join
  all_goals as_aux_lemma => decide +kernel

end A120275Prefix

open A120275Prefix

theorem OMA.solution : OMA.R_oeis_a120275_R1.H1 := by
  intro n hlo hhi _
  have hr := Nat.mod_lt n (by decide : 0 < 2)
  have h := stages_valid 19 (by decide) (n % 2) (2 ^ (n % 2)) (n / 2)
    Nat.ModEq.rfl (roots _ hr)
  have e : n % 2 + 2 * 3 ^ (19 - 19) * (n / 2) = n := by
    simpa only [Nat.sub_self, pow_zero, Nat.mul_one] using Nat.mod_add_div n 2
  rw [e] at h
  exact h hlo hhi
