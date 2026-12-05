import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R2

/-!
# An all-depth ternary sieve for Catalan numbers modulo six

The Lucas congruence and first-order power identities come from the preceding
reduction `OeisA259667.conjecture_1.R1.H2.R1` by @rickmanelius.
-/

private lemma two_mem_digits : ∀ (m N : ℕ), N / 3 ^ m % 3 = 2 → 2 ∈ Nat.digits 3 N
  | 0, N, h => by
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp at h
      · exact hN
    rw [Nat.digits_def' (by norm_num) hN]
    simp only [pow_zero, Nat.div_one] at h
    exact List.mem_cons.mpr (Or.inl h.symm)
  | m + 1, N, h => by
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp at h
      · exact hN
    rw [Nat.digits_def' (by norm_num) hN]
    apply List.mem_cons_of_mem
    apply two_mem_digits m (N / 3)
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

/-- `(1 + a) ^ w = 1 + a w + a ^ 2 c` for some `c`. -/
private lemma one_add_pow (a : ℕ) : ∀ w : ℕ, ∃ c, (1 + a) ^ w = 1 + a * w + a ^ 2 * c
  | 0 => ⟨0, by simp⟩
  | w + 1 => by
    obtain ⟨c, hc⟩ := one_add_pow a w
    exact ⟨w + c + a * c, by rw [pow_succ, hc]; ring⟩

/-- `4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) u` with `u ≡ 1 (mod 3)`. -/
private lemma four_pow_three_pow : ∀ v : ℕ, ∃ u, 4 ^ 3 ^ v = 1 + 3 ^ (v + 1) * u ∧ u % 3 = 1
  | 0 => ⟨1, by norm_num, by norm_num⟩
  | v + 1 => by
    obtain ⟨u, hu, hu3⟩ := four_pow_three_pow v
    refine ⟨u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3, ?_, ?_⟩
    · have e : 4 ^ 3 ^ (v + 1) = (4 ^ 3 ^ v) ^ 3 := by rw [← pow_mul, ← pow_succ]
      rw [e, hu]
      ring
    · have h1 : 3 ^ (v + 1) * u ^ 2 = 3 * (3 ^ v * u ^ 2) := by ring
      have h2 : 3 ^ (2 * v + 1) * u ^ 3 = 3 * (3 ^ (2 * v) * u ^ 3) := by ring
      rw [h1, h2]
      omega

private lemma centralBinom_mod_three (n : ℕ) : n.centralBinom % 3 =
    if 2 ∈ Nat.digits 3 n then 0 else if n % 2 = 0 then 1 else 2 := by
  have hp : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    have hq := ih (n / 3) (Nat.div_lt_self hn (by norm_num))
    have hl : (2 * n).choose n % 3 =
        ((2 * n) % 3).choose (n % 3) * ((2 * n) / 3).choose (n / 3) % 3 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [Nat.centralBinom_eq_two_mul_choose, hl, Nat.digits_def' (by norm_num) hn]
    rw [Nat.centralBinom_eq_two_mul_choose] at hq
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h | h | h
    · rw [show (2 * n) % 3 = 0 by omega, show (2 * n) / 3 = 2 * (n / 3) by omega, h]
      simp only [Nat.choose_self, one_mul, List.mem_cons]
      rw [hq, show n % 2 = n / 3 % 2 by omega]
      simp
    · rw [show (2 * n) % 3 = 2 by omega, show (2 * n) / 3 = 2 * (n / 3) by omega, h]
      simp only [List.mem_cons, show (2 : ℕ) ≠ 1 by norm_num, false_or]
      rw [Nat.mul_mod, hq]
      have hpar : n % 2 = 0 ↔ n / 3 % 2 = 1 := by omega
      by_cases h2 : 2 ∈ Nat.digits 3 (n / 3)
      · simp [h2]
      · by_cases he : n / 3 % 2 = 0
        · have : ¬ n % 2 = 0 := by omega
          simp [h2, he, this]
        · have : n % 2 = 0 := by omega
          simp [h2, he, this]
    · rw [show (2 * n) % 3 = 1 by omega, h]
      simp

/-- `2 ^ k ≡ 1` or `2 (mod 3)` according to the parity of `k`. -/
private lemma two_pow_mod_three (k : ℕ) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- `a (2 ^ k - 1) = 1` with `k > 0` forces `k` odd and no digit `2` in `2 ^ k - 1`. -/
private lemma odd_and_no_two {k : ℕ} (hk : OeisA259667.a (2 ^ k - 1) = 1) (hkpos : 0 < k) :
    k % 2 = 1 ∧ 2 ∉ Nat.digits 3 (2 ^ k - 1) := by
  have hone : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsucc : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel hone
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
  have hc3 := centralBinom_mod_three (2 ^ k - 1)
  rw [hmod, two_pow_mod_three] at hc3
  rw [if_neg (by omega : ¬ (2 ^ k - 1) % 2 = 0)] at hc3
  by_cases hk2 : k % 2 = 0
  · rw [if_pos hk2] at hc3
    split_ifs at hc3 <;> omega
  · rw [if_neg hk2] at hc3
    refine ⟨by omega, fun h2 => ?_⟩
    rw [if_pos h2] at hc3
    omega

/-- The next output digit is affine in the next exponent digit, at every depth. -/
theorem OMA.a259667_digit_lift (j n : ℕ) :
    (2*4^j-1) / 3^(n+1) % 3 =
    ((2*4^(j % 3^n)-1) / 3^(n+1) + 2*(j/3^n)) % 3 := by
  let s := j % 3^n
  let d := j / 3^n
  let B := 3^(n+1)
  obtain ⟨u, hu, unit⟩ := four_pow_three_pow n
  obtain ⟨c, hc⟩ := one_add_pow (B*u) d
  have splitPow : 4^j = 4^s * (1 + B*u*d + (B*u)^2*c) := by
    calc 4^j = 4^(s + 3^n*d) := congrArg (4^·) (Nat.mod_add_div j (3^n)).symm
      _ = _ := by rw [pow_add, pow_mul, hu]; exact congrArg (4^s*·) hc
  have split : 2*4^j-1 = (2*4^s-1) + B*(2*4^s*u*d + B*(2*4^s*u^2*c)) := by
    have pos : 0 < 4^s := by positivity
    have eq : 2*4^j = 2*4^s + B*(2*4^s*u*d + B*(2*4^s*u^2*c)) := by rw [splitPow]; ring
    omega
  change (2*4^j-1)/B % 3 = ((2*4^s-1)/B + 2*d) % 3
  rw [split, Nat.add_mul_div_left _ _ (show 0 < B by dsimp [B]; positivity)]
  have powMod : 4^s % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have blockMod : B % 3 = 0 := by simp [B, pow_succ]
  have tail : (2*4^s*u*d + B*(2*4^s*u^2*c)) % 3 = (2*d)%3 := by
    simp [Nat.add_mod, Nat.mul_mod, powMod, unit, blockMod]
  exact Nat.ModEq.add Nat.ModEq.rfl tail

private theorem exponent_condition : OMA.R_OeisA259667_conjecture_1_R1_H2_R2.H1 := by
  intro k pos residue
  obtain ⟨odd, noTwo⟩ := odd_and_no_two residue pos
  let j := k/2
  have index : k = 2*j+1 := by dsimp [j]; omega
  have number : 2^k-1 = 2*4^j-1 := by rw [index, pow_succ, pow_mul]; ring
  refine ⟨j, index, fun n forbidden => ?_⟩
  have digit := OMA.a259667_digit_lift j n
  apply noTwo
  rw [number]
  apply two_mem_digits (n+1)
  omega

private def avoids (ban : ℕ → ℕ → Fin 3) (d j : ℕ) : Prop :=
  ∀ i : Fin d, j / 3^i.val % 3 ≠ (ban i.val (j % 3^i.val)).val

private theorem avoids_lift (ban : ℕ → ℕ → Fin 3) (d x y : ℕ) (hx : x < 3^d) (hy : y < 3) :
    avoids ban (d+1) (x+3^d*y) ↔ avoids ban d x ∧ y ≠ (ban d x).val := by
  have congruence (i : ℕ) (hi : i ≤ d) : (x+3^d*y) % 3^i = x % 3^i := by
    have h : x ≡ x+3^d*y [MOD 3^i] := (Nat.modEq_iff_dvd' (by omega)).2
      (by simpa using dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hi) y)
    exact h.symm
  have digit (i : ℕ) (hi : i < d) : (x+3^d*y) / 3^i % 3 = x / 3^i % 3 := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x, ← pow_succ,
      congruence (i+1) hi]
  have here : (x+3^d*y) / 3^d % 3 = y := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add, Nat.mod_eq_of_lt hy]
  have prefixEq : (x+3^d*y) % 3^d = x := (congruence d le_rfl).trans (Nat.mod_eq_of_lt hx)
  constructor
  · intro good
    constructor
    · intro i
      have h := good ⟨i.val, by omega⟩
      change (x+3^d*y) / 3^i.val % 3 ≠ (ban i.val ((x+3^d*y) % 3^i.val)).val at h
      rwa [digit _ i.isLt, congruence _ i.isLt.le] at h
    · have h := good ⟨d, by omega⟩
      change (x+3^d*y) / 3^d % 3 ≠ (ban d ((x+3^d*y) % 3^d)).val at h
      rwa [here, prefixEq] at h
  · rintro ⟨good, last⟩ ⟨i, hi⟩
    change (x+3^d*y) / 3^i % 3 ≠ (ban i ((x+3^d*y) % 3^i)).val
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with less | rfl
    · rw [digit i less, congruence i less.le]
      exact good ⟨i,less⟩
    · rwa [here, prefixEq]

private theorem count_avoiding (ban : ℕ → ℕ → Fin 3) (d : ℕ) :
    ((Finset.range (3^d)).filter (fun j => ∀ i : Fin d,
      j / 3^i.val % 3 ≠ (ban i.val (j % 3^i.val)).val)).card = 2^d := by
  classical
  let w (e j : ℕ) : ℕ := if avoids ban e j then 1 else 0
  have three (e x : ℕ) (hx : x < 3^e) :
      w (e+1) x + w (e+1) (3^e+x) + w (e+1) ((3^e+3^e)+x) = 2*w e x := by
    have h0 := avoids_lift ban e x 0 hx (by decide)
    have h1 := avoids_lift ban e x 1 hx (by decide)
    have h2 := avoids_lift ban e x 2 hx (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one, Nat.add_comm x (3^e)] at h1
    rw [Nat.mul_two, Nat.add_comm x] at h2
    dsimp only [w]
    rw [h0, h1, h2]
    have small := (ban e x).isLt
    rcases (show (ban e x).val = 0 ∨ (ban e x).val = 1 ∨ (ban e x).val = 2 by omega) with h | h | h <;>
      by_cases prev : avoids ban e x <;> simp [h, prev]
  have sums : ∀ e, ∑ j ∈ Finset.range (3^e), w e j = 2^e := by
    intro e
    induction e with
    | zero => simp [w, avoids]
    | succ e ih =>
      calc ∑ j ∈ Finset.range (3^(e+1)), w (e+1) j =
          ∑ x ∈ Finset.range (3^e), (w (e+1) x + w (e+1) (3^e+x) + w (e+1) ((3^e+3^e)+x)) := by
            rw [show 3^(e+1) = (3^e+3^e)+3^e by rw [pow_succ]; omega]
            simp only [Finset.sum_range_add, Finset.sum_add_distrib]
        _ = ∑ x ∈ Finset.range (3^e), 2*w e x :=
          Finset.sum_congr rfl fun x hx => three _ _ (Finset.mem_range.mp hx)
        _ = 2^(e+1) := by rw [← Finset.mul_sum, ih, pow_succ']
  calc _ = ∑ j ∈ Finset.range (3^d), w d j := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro j _
          dsimp only [w]
          by_cases ok : avoids ban d j
          · exact (if_pos (show ∀ i : Fin d, _ from ok)).trans (if_pos ok).symm
          · exact (if_neg (show ¬ ∀ i : Fin d, _ from ok)).trans (if_neg ok).symm
       _ = 2^d := sums d

/-- The first d nonconstant output digits depend only on j modulo 3^d. -/
theorem OMA.a259667_sieve_period (d j i : ℕ) (hi : i < d) :
    (2*4^(j % 3^d)-1) / 3^(i+1) % 3 = (2*4^j-1) / 3^(i+1) % 3 := by
  rw [OMA.a259667_digit_lift (j % 3^d), OMA.a259667_digit_lift j,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hi.le)]
  have same : (j % 3^d) / 3^i % 3 = j / 3^i % 3 := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self j, ← pow_succ,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hi)]
  omega

/-- Exactly 2^d of the first 3^d half-exponents survive the first d nonconstant digits. -/
theorem OMA.a259667_sieve_count (d : ℕ) :
    ((Finset.range (3^d)).filter (fun j => ∀ i : Fin d,
      (2*4^j-1) / 3^(i.val+1) % 3 ≠ 2)).card = 2^d := by
  let ban (n x : ℕ) : Fin 3 := ⟨((2*4^x-1)/3^(n+1)+1)%3, Nat.mod_lt _ (by decide)⟩
  rw [← count_avoiding ban d]
  congr 1
  apply Finset.filter_congr
  intro j _
  apply forall_congr'
  intro i
  rw [OMA.a259667_digit_lift]
  dsimp [ban]
  omega

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R2.H1 := exponent_condition
