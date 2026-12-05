import FormalConjectures.OEIS.«259667»

-- Credit: @julianibarz

/-!
# Catalan residues and a five-digit ternary sieve

For odd exponent `2 * m + 1`, write `m = 3 ^ v * w` with `3 ∤ w`. The low ternary
digits of `2 * 4 ^ m - 1` start with a units digit 1 and then `v` zeros. The next five
digits are periodic in `w` modulo 243. Once `v ≥ 4` they have the uniform formula
`113 * w % 243`. The two digit hypotheses concern only the survivors of these tests.
-/

namespace OMA.R_OeisA259667_conjecture_1_R3

/-- The base-three central binomial congruence from Lucas, Théorie des fonctions numériques
simplement périodiques, 1878. -/
def H1 : Prop :=
  ∀ n : ℕ, n.centralBinom % 3 =
    if 2 ∈ Nat.digits 3 n then 0 else if n % 2 = 0 then 1 else 2

/-- For the four small valuations, look for a digit 2 above the computed five-digit block. -/
def H2 : Prop :=
  ∀ v w : ℕ, v < 4 → w % 3 ≠ 0 → 3 ≤ 3 ^ v * w →
    (∀ i : ℕ, i < 5 →
      ((2 * 4 ^ (3 ^ v * (w % 243)) - 1) / 3 ^ (v + 1) % 243) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 6 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

/-- For higher valuations, the five-digit block is obtained by a single multiplication. -/
def H3 : Prop :=
  ∀ v w : ℕ, 4 ≤ v → w % 3 ≠ 0 →
    (∀ i : ℕ, i < 5 → (113 * w % 243) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 6 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

theorem digit_two_mem : ∀ (j n : ℕ), n / 3 ^ j % 3 = 2 → 2 ∈ Nat.digits 3 n
  | 0, n, h => by
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h
      · exact hn
    rw [Nat.digits_def' (by norm_num) hn]
    simp only [pow_zero, Nat.div_one] at h
    exact List.mem_cons.mpr (Or.inl h.symm)
  | j + 1, n, h => by
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h
      · exact hn
    rw [Nat.digits_def' (by norm_num) hn]
    apply List.mem_cons_of_mem
    apply digit_two_mem j (n / 3)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ']

private theorem two_pow_mod_three (k : ℕ) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private theorem odd_and_no_two (hLucas : H1) {k : ℕ}
    (hk : OeisA259667.a (2 ^ k - 1) = 1) (hkpos : 0 < k) :
    k % 2 = 1 ∧ 2 ∉ Nat.digits 3 (2 ^ k - 1) := by
  have hsucc : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
  have hcb := succ_mul_catalan_eq_centralBinom (2 ^ k - 1)
  rw [hsucc] at hcb
  have h6 : catalan (2 ^ k - 1) % 6 = 1 := hk
  have h3 : catalan (2 ^ k - 1) % 3 = 1 := by omega
  have hodd : (2 ^ k - 1) % 2 = 1 := by
    have : 2 ^ k % 2 = 0 := by
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ]
      simp
    omega
  have hmod : (2 ^ k - 1).centralBinom % 3 = 2 ^ k % 3 := by
    rw [← hcb, Nat.mul_mod, h3, mul_one, Nat.mod_mod]
  have hc3 := hLucas (2 ^ k - 1)
  rw [hmod, two_pow_mod_three, if_neg (by omega : ¬ (2 ^ k - 1) % 2 = 0)] at hc3
  by_cases he : k % 2 = 0
  · rw [if_pos he] at hc3
    split_ifs at hc3
    omega
  · rw [if_neg he] at hc3
    refine ⟨by omega, fun h2 => ?_⟩
    rw [if_pos h2] at hc3
    omega

private theorem three_factor {m : ℕ} (hm : 0 < m) :
    ∃ v w : ℕ, m = 3 ^ v * w ∧ w % 3 ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨w, hw⟩ : 3 ^ padicValNat 3 m ∣ m := pow_padicValNat_dvd
  refine ⟨padicValNat 3 m, w, hw, ?_⟩
  intro hw0
  obtain ⟨t, ht⟩ := Nat.dvd_iff_mod_eq_zero.mpr hw0
  apply pow_succ_padicValNat_not_dvd (p := 3) (Nat.ne_of_gt hm)
  refine ⟨t, ?_⟩
  calc
    m = 3 ^ padicValNat 3 m * w := hw
    _ = _ := by rw [ht, pow_succ]; ring

private theorem four_pow_step {v u : ℕ} (hu : 4 ^ 3 ^ v = 1 + 3 ^ (v + 1) * u) :
    4 ^ 3 ^ (v + 1) =
      1 + 3 ^ (v + 1 + 1) * (u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3) := by
  have e : (4 : ℕ) ^ 3 ^ (v + 1) = (4 ^ 3 ^ v) ^ 3 := by rw [← pow_mul, ← pow_succ]
  rw [e, hu, show 2 * v + 1 = v + v + 1 by omega, pow_succ 3 (v + v), pow_add 3 v v,
    pow_succ 3 (v + 1), pow_succ 3 v]
  ring

private theorem four_pow_scaled (v : ℕ) : ∃ u : ℕ, 4 ^ 3 ^ v = 1 + 3 ^ (v + 1) * u := by
  induction v with
  | zero => exact ⟨1, by norm_num⟩
  | succ v ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨_, four_pow_step hu⟩

private theorem four_pow_stable (v : ℕ) (hv : 4 ≤ v) :
    ∃ u : ℕ, 4 ^ 3 ^ v = 1 + 3 ^ (v + 1) * u ∧ u % 243 = 178 := by
  obtain ⟨t, rfl⟩ : ∃ t, v = 4 + t := ⟨v - 4, by omega⟩
  clear hv
  induction t with
  | zero =>
    exact ⟨(4 ^ 81 - 1) / 243, by norm_num, by norm_num⟩
  | succ t ih =>
    obtain ⟨u, hu, hr⟩ := ih
    have hd₁ : 243 ∣ 3 ^ (4 + t + 1) := Nat.pow_dvd_pow 3 (by omega : 5 ≤ 4 + t + 1)
    have hd₂ : 243 ∣ 3 ^ (2 * (4 + t) + 1) :=
      Nat.pow_dvd_pow 3 (by omega : 5 ≤ 2 * (4 + t) + 1)
    have hz₁ := (hd₁.mul_right (u ^ 2)).modEq_zero_nat
    have hz₂ := (hd₂.mul_right (u ^ 3)).modEq_zero_nat
    have h := ((Nat.ModEq.refl u).add hz₁).add hz₂
    refine ⟨_, four_pow_step hu, ?_⟩
    exact h.trans (show u ≡ 178 [MOD 243] from hr)

private theorem five_digit_period (v w : ℕ) :
    ((2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ (v + 1)) % 243 =
      ((2 * 4 ^ (3 ^ v * (w % 243)) - 1) / 3 ^ (v + 1)) % 243 := by
  obtain ⟨u, hu⟩ := four_pow_scaled (v + 5)
  have hp : ((4 : ℕ) ^ 3 ^ v) ^ 243 = 4 ^ 3 ^ (v + 5) := by
    rw [← pow_mul, pow_add]
    rfl
  have hm : (3 : ℕ) ^ (v + 5 + 1) = 3 ^ (v + 1) * 243 := by
    rw [show v + 5 + 1 = v + 1 + 5 by omega, pow_add]
    rfl
  have hbase : ((4 : ℕ) ^ 3 ^ v) ^ 243 ≡ 1 [MOD 3 ^ (v + 1) * 243] := by
    rw [hp, hu, hm, add_comm 1]
    exact Nat.ModEq.modulus_mul_add
  have hpow : (4 : ℕ) ^ (3 ^ v * w) ≡ 4 ^ (3 ^ v * (w % 243))
      [MOD 3 ^ (v + 1) * 243] := by
    rw [pow_mul, pow_mul]
    calc
      _ = ((4 : ℕ) ^ 3 ^ v) ^ (w % 243 + 243 * (w / 243)) := by rw [Nat.mod_add_div]
      _ = ((4 : ℕ) ^ 3 ^ v) ^ (w % 243) * (((4 : ℕ) ^ 3 ^ v) ^ 243) ^ (w / 243) := by
        rw [pow_add, pow_mul]
      _ ≡ ((4 : ℕ) ^ 3 ^ v) ^ (w % 243) * 1 ^ (w / 243) [MOD 3 ^ (v + 1) * 243] :=
        Nat.ModEq.rfl.mul (hbase.pow _)
      _ = _ := by simp
  have hn := (hpow.mul_left 2).sub_right (a := 1)
    (Nat.succ_le_of_lt (by positivity)) (Nat.succ_le_of_lt (by positivity))
  simpa only [Nat.mod_mul_right_div_self] using
    congrArg (fun n : ℕ => n / 3 ^ (v + 1)) (show _ % _ = _ % _ from hn)

private theorem one_add_pow (a : ℕ) : ∀ w : ℕ, ∃ c : ℕ, (1 + a) ^ w = 1 + a * w + a ^ 2 * c
  | 0 => ⟨0, by simp⟩
  | w + 1 => by
    obtain ⟨c, hc⟩ := one_add_pow a w
    exact ⟨w + c + a * c, by rw [pow_succ, hc]; ring⟩

private theorem five_digit_stable (v w : ℕ) (hv : 4 ≤ v) :
    ((2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ (v + 1)) % 243 = 113 * w % 243 := by
  obtain ⟨u, hu, hr⟩ := four_pow_stable v hv
  obtain ⟨c, hc⟩ := one_add_pow (3 ^ (v + 1) * u) w
  have hn : 2 * 4 ^ (3 ^ v * w) - 1 =
      1 + 3 ^ (v + 1) * (2 * u * w + 3 ^ (v + 1) * (2 * u ^ 2 * c)) := by
    rw [pow_mul, hu, hc]
    apply Nat.sub_eq_of_eq_add
    ring
  have hlt : 1 < 3 ^ (v + 1) := Nat.one_lt_pow (Nat.succ_ne_zero _) (by norm_num)
  have hd : 243 ∣ 3 ^ (v + 1) := Nat.pow_dvd_pow 3 (by omega : 5 ≤ v + 1)
  have hz := Nat.mod_eq_zero_of_dvd (hd.mul_right (2 * u ^ 2 * c))
  rw [hn, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mod, hz, add_zero, Nat.mod_mod, Nat.mul_mod (2 * u) w, Nat.mul_mod 2 u, hr]
  exact (Nat.mul_mod 113 w 243).symm

private theorem five_digit_window {n v r : ℕ} (hr : n / 3 ^ (v + 1) % 243 = r)
    (hn : ∀ j : ℕ, n / 3 ^ j % 3 ≠ 2) :
    ∀ i : ℕ, i < 5 → r / 3 ^ i % 3 ≠ 2 := by
  intro i hi
  have hd : 3 ^ (i + 1) ∣ 243 := Nat.pow_dvd_pow 3 (by omega : i + 1 ≤ 5)
  have he := congrArg (fun a : ℕ => a / 3 ^ i) (Nat.mod_mod_of_dvd (n / 3 ^ (v + 1)) hd)
  rw [← hr]
  rw [pow_succ 3 i, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at he
  rw [he, Nat.div_div_eq_div_mul, ← pow_add]
  exact hn _

private theorem residue_five : OeisA259667.a (2 ^ 5 - 1) = 1 := by
  rw [OeisA259667.a, show (2 : ℕ) ^ 5 - 1 = 31 by norm_num,
    catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_eq_factorial_div_factorial (by norm_num)]
  norm_num

private theorem sieve (hSmall : H2) (hLarge : H3) (m : ℕ) (hm : 3 ≤ m) :
    ∃ j : ℕ, (2 * 4 ^ m - 1) / 3 ^ j % 3 = 2 := by
  obtain ⟨v, w, rfl, hw⟩ := three_factor (by omega : 0 < m)
  by_contra hn
  have hnd : ∀ j : ℕ, (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 ≠ 2 :=
    fun j hj => hn ⟨j, hj⟩
  rcases Nat.lt_or_ge v 4 with hv | hv
  · obtain ⟨j, _, hj⟩ := hSmall v w hv hw hm (five_digit_window (five_digit_period v w) hnd)
    exact hnd j hj
  · obtain ⟨j, _, hj⟩ := hLarge v w hv hw (five_digit_window (five_digit_stable v w hv) hnd)
    exact hnd j hj

theorem main : H1 → H2 → H3 → type_of% @OeisA259667.conjecture_1 := by
  intro hLucas hSmall hLarge k
  constructor
  · intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Or.inl rfl
    obtain ⟨hodd, hno⟩ := odd_and_no_two hLucas hk hkpos
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hpow : (2 : ℕ) ^ (2 * m + 1) - 1 = 2 * 4 ^ m - 1 := by
      rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm (4 ^ m) 2]
    rw [hpow] at hno
    have hnd : ∀ j : ℕ, (2 * 4 ^ m - 1) / 3 ^ j % 3 ≠ 2 :=
      fun j hj => hno (digit_two_mem j _ hj)
    clear hk hkpos hodd hno
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | rfl | hm
    · exact Or.inr (Or.inl rfl)
    · exact (hnd 1 (by norm_num)).elim
    · exact Or.inr (Or.inr rfl)
    obtain ⟨j, hj⟩ := sieve hSmall hLarge m hm
    exact (hnd j hj).elim
  · rintro (rfl | rfl | rfl)
    · exact OeisA259667.a_0
    · exact OeisA259667.a_1
    · exact residue_five

end OMA.R_OeisA259667_conjecture_1_R3
