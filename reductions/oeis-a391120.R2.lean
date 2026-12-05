import OMAStatements.S_oeis_a391120
import Mathlib

/-!
# Sparse suffixes of decimal powers in A391120

Credit: @YizhiJiao. The normalization and final-digit results build on
@kelanok's first reduction, PR 114398, in this repository.

Remove trailing zeros and read nonzero digits from the right. A two-digit
suffix has a witness by exponent nine, and three equally spaced digits have
one by exponent seven. With arbitrary higher digits, a suffix supported on
positions 0, d, and 2d needs only nine low places for d at most two and
3d+4 places otherwise. This cutoff is sharp for every positive d.
-/

-- uses note #473972
namespace OMA.R_oeis_a391120_R2

open OMA.S_oeis_a391120

/-- With unequal first gaps, only a third digit within the sharp cutoff remains. -/
def H1 : Prop := ∀ (a b r d e : ℕ),
  a ∈ Finset.Icc 1 9 → b ∈ ([1, 2, 4, 8] : List ℕ) → ¬ 10 ∣ r →
  0 < d → 0 < e → e ≠ d → d + e < (if d ≤ 2 then 9 else 3 * d + 4) →
  ∃ k : ℕ, k ≤ 11 ∧
    9 ∈ Nat.digits 10 ((10 ^ (d + e) * r + (a * 10 ^ d + b)) ^ k)

/-- With equal first gaps, only a fourth digit within the sharp cutoff remains. -/
def H2 : Prop := ∀ (a b c r d f : ℕ),
  a ∈ Finset.Icc 1 9 → b ∈ ([1, 2, 4, 8] : List ℕ) → c ∈ Finset.Icc 1 9 →
  ¬ 10 ∣ r → 0 < d → 0 < f → 2 * d + f < (if d ≤ 2 then 9 else 3 * d + 4) →
  ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10
    ((10 ^ (2 * d + f) * r + (c * 10 ^ (2 * d) + a * 10 ^ d + b)) ^ k)

/-- A block of at most `d` digits can be followed by arbitrary higher digits. -/
theorem nine_append {x u d : ℕ} (hx : x < 10 ^ d) :
    9 ∈ Nat.digits 10 (x + 10 ^ d * u) ↔
      9 ∈ Nat.digits 10 x ∨ 9 ∈ Nat.digits 10 u := by
  by_cases hu : u = 0
  · simp [hu]
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx
  have hd : (Nat.digits 10 x).length + (d - (Nat.digits 10 x).length) = d := by omega
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (n := x)
    (k := d - (Nat.digits 10 x).length) (by decide) (Nat.pos_of_ne_zero hu)
  rw [hd] at h
  rw [← h]
  simp [List.mem_append]

theorem nine_blocks {d : ℕ} (cs : List ℕ) (hc : ∀ c ∈ cs, c < 10 ^ d) :
    9 ∈ Nat.digits 10 (Nat.ofDigits (10 ^ d) cs) ↔
      ∃ c ∈ cs, 9 ∈ Nat.digits 10 c := by
  induction cs with
  | nil => simp [Nat.ofDigits]
  | cons c cs ih =>
    rw [Nat.ofDigits_cons, nine_append (hc c (by simp)),
      ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))]
    simp

private theorem ofDigits_scale (B t : ℕ) (xs : List ℕ) :
    Nat.ofDigits B (xs.map (t * ·)) = t * Nat.ofDigits B xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, Nat.ofDigits_cons, ih]; ring

private theorem ofDigits_sum (B : ℕ) (xs ys : List ℕ) (h : xs.length = ys.length) :
    Nat.ofDigits B (List.zipWith (· + ·) xs ys) = Nat.ofDigits B xs + Nat.ofDigits B ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, Nat.ofDigits_cons, ih ys h]
      ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 24000000 in
/-- The same block computation gives witnesses for every positive gap of at
least six, including the smaller bound away from the digit pair (1,1). -/
private theorem wide_certificates :
    (∀ i j : Fin 9, ∃ k : Fin 9,
      (k.val + 1 ≤ 8 ∨ (i.val = 0 ∧ j.val = 0)) ∧ ∀ d : ℕ, 6 ≤ d →
      9 ∈ Nat.digits 10 (((i.val + 1) * 10 ^ d + (j.val + 1)) ^ (k.val + 1))) ∧
    (∀ k : Fin 9, ∀ d : ℕ, 2 ≤ d → 9 ∉ Nat.digits 10 ((10 ^ d + 1) ^ k.val)) ∧
    (∀ i j l : Fin 9, ∃ k : Fin 7, ∀ d : ℕ, 6 ≤ d →
      9 ∈ Nat.digits 10 (((i.val + 1) * (10 ^ d) ^ 2 +
        (j.val + 1) * 10 ^ d + (l.val + 1)) ^ (k.val + 1))) := by
  let linear (a b : ℕ) (xs : List ℕ) :=
    List.zipWith (· + ·) ((xs.map (b * ·)) ++ [0]) (0 :: xs.map (a * ·))
  let quadratic (a b c : ℕ) (xs : List ℕ) :=
    List.zipWith (· + ·) (((xs.map (c * ·)) ++ [0]) ++ [0]) (0 :: linear a b xs)
  have lenL (a b : ℕ) (xs : List ℕ) : (linear a b xs).length = xs.length + 1 := by
    simp [linear]
  have evalL (B a b : ℕ) (xs : List ℕ) :
      Nat.ofDigits B (linear a b xs) = (a * B + b) * Nat.ofDigits B xs := by
    dsimp only [linear]
    rw [ofDigits_sum B _ _ (by simp)]
    simp only [Nat.ofDigits_append_zero, Nat.ofDigits_cons, zero_add, ofDigits_scale]
    ring
  have evalQ (B a b c : ℕ) (xs : List ℕ) :
      Nat.ofDigits B (quadratic a b c xs) =
        (a * B ^ 2 + b * B + c) * Nat.ofDigits B xs := by
    dsimp only [quadratic]
    rw [ofDigits_sum B _ _ (by simp [lenL])]
    simp only [Nat.ofDigits_append_zero, Nat.ofDigits_cons, zero_add, ofDigits_scale, evalL]
    ring
  have evalPow (B t : ℕ) (F : List ℕ → List ℕ)
      (hF : ∀ xs, Nat.ofDigits B (F xs) = t * Nat.ofDigits B xs) (k : ℕ) :
      Nat.ofDigits B (F^[k] [1]) = t ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hF, ih, pow_succ']
  have linCert : ∀ i j : Fin 9, ∃ k : Fin 9,
      let cs := (linear (i.val + 1) (j.val + 1))^[k.val + 1] [1]
      (k.val + 1 ≤ 8 ∨ (i.val = 0 ∧ j.val = 0)) ∧
      cs.all (fun x => x < 10 ^ 6) = true ∧
      cs.any (fun x => 9 ∈ Nat.digits 10 x) = true := by
    dsimp only [linear]
    decide +kernel
  have pascal : ∀ k : Fin 9,
      ((linear 1 1)^[k.val] [1]).all
        (fun x => decide (x < 10 ^ 2) && decide (9 ∉ Nat.digits 10 x)) = true := by
    dsimp only [linear]
    decide +kernel
  have quadCert : ∀ i j l : Fin 9, ∃ k : Fin 7,
      let cs := (quadratic (i.val + 1) (j.val + 1) (l.val + 1))^[k.val + 1] [1]
      cs.all (fun x => x < 10 ^ 6) = true ∧
      cs.any (fun x => 9 ∈ Nat.digits 10 x) = true := by
    dsimp only [quadratic, linear]
    decide +kernel
  have transfer (d : ℕ) (hd : 6 ≤ d) (cs : List ℕ)
      (hb : cs.all (fun x => x < 10 ^ 6) = true)
      (hw : cs.any (fun x => 9 ∈ Nat.digits 10 x) = true) :
      9 ∈ Nat.digits 10 (Nat.ofDigits (10 ^ d) cs) := by
    apply (nine_blocks cs (fun x hx => (of_decide_eq_true
      (List.all_eq_true.mp hb x hx)).trans_le (Nat.pow_le_pow_right (by decide) hd))).mpr
    simpa using List.any_eq_true.mp hw
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    obtain ⟨k, h8, hb, hw⟩ := linCert i j
    refine ⟨k, h8, fun d hd => ?_⟩
    rw [← evalPow (10 ^ d) _ _ (evalL _ _ _) (k.val + 1)]
    exact transfer d hd _ hb hw
  · intro k d hd
    have h := List.all_eq_true.mp (pascal k)
    have hpow := evalPow (10 ^ d) _ _ (evalL _ 1 1) k.val
    simp only [one_mul] at hpow
    rw [← hpow, nine_blocks _ (fun x hx => (of_decide_eq_true
      (Bool.and_eq_true_iff.mp (h x hx)).1).trans_le (Nat.pow_le_pow_right (by decide) hd))]
    rintro ⟨x, hx, hw⟩
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (h x hx)).2 hw
  · intro i j l
    obtain ⟨k, hb, hw⟩ := quadCert i j l
    refine ⟨k, fun d hd => ?_⟩
    rw [← evalPow (10 ^ d) _ _ (evalQ _ _ _ _) (k.val + 1)]
    exact transfer d hd _ hb hw

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- For gaps of one to five decimal places, carries are handled directly. -/
theorem short_gap_certificate : ∀ a b : Fin 9, ∀ d : Fin 5, ∃ k : Fin 9,
    9 ∈ Nat.digits 10 (((a.val + 1) * 10 ^ (d.val + 1) + (b.val + 1)) ^ (k.val + 1)) ∧
    (k.val + 1 ≤ 8 ∨ (a.val = 0 ∧ b.val = 0 ∧ 1 ≤ d.val)) := by
  decide +kernel

/-- Every decimal number with two nonzero digits and no trailing zeros has
a digit 9 in one of its first nine positive powers. -/
theorem two_digits_with_bound (a b d : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hd : 0 < d) :
    ∃ k ∈ Finset.Icc 1 9, 9 ∈ Nat.digits 10 ((a * 10 ^ d + b) ^ k) ∧
      (k ≤ 8 ∨ (a = 1 ∧ b = 1 ∧ 2 ≤ d)) := by
  obtain ⟨ha₁, ha₉⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb₁, hb₉⟩ := Finset.mem_Icc.mp hb
  let i : Fin 9 := ⟨a - 1, by omega⟩
  let j : Fin 9 := ⟨b - 1, by omega⟩
  have hi : i.val + 1 = a := by dsimp [i]; omega
  have hj : j.val + 1 = b := by dsimp [j]; omega
  by_cases hlarge : 6 ≤ d
  · obtain ⟨k, hext, hall⟩ := wide_certificates.1 i j
    have hw := hall d hlarge
    rw [hi, hj] at hw
    exact ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hw, by omega⟩
  · let e : Fin 5 := ⟨d - 1, by omega⟩
    have he : e.val + 1 = d := by dsimp [e]; omega
    obtain ⟨k, hk, hext⟩ := short_gap_certificate i j e
    rw [hi, hj, he] at hk
    exact ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk, by omega⟩

theorem two_digits (a b d : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hd : 0 < d) :
    ∃ k ∈ Finset.Icc 1 9, 9 ∈ Nat.digits 10 ((a * 10 ^ d + b) ^ k) := by
  obtain ⟨k, hk, h9, _⟩ := two_digits_with_bound a b d ha hb hd
  exact ⟨k, hk, h9⟩

/-- Multiplication by a power of ten only adds trailing zeros. -/
theorem nine_shift (n s k : ℕ) :
    9 ∈ Nat.digits 10 ((10 ^ s * n) ^ k) ↔ 9 ∈ Nat.digits 10 (n ^ k) := by
  rw [mul_pow, ← pow_mul]
  by_cases h : n ^ k = 0
  · simp [h]
  · rw [Nat.digits_base_pow_mul (by decide) (Nat.pos_of_ne_zero h)]
    simp

theorem two_nonzero_digits (a b d s : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hd : 0 < d) :
    ∃ k ∈ Finset.Icc 1 9, 9 ∈ Nat.digits 10 ((10 ^ s * (a * 10 ^ d + b)) ^ k) := by
  obtain ⟨k, hk, h⟩ := two_digits a b d ha hb hd
  exact ⟨k, hk, (nine_shift _ s k).mpr h⟩

/-- Changing only the digits above an entire witness power preserves its 9. -/
theorem lift_mod {n x k p : ℕ} (h : n ≡ x [MOD 10 ^ p]) (hx : x ^ k < 10 ^ p)
    (h9 : 9 ∈ Nat.digits 10 (x ^ k)) : 9 ∈ Nat.digits 10 (n ^ k) := by
  have hmod := h.pow k
  change n ^ k % 10 ^ p = x ^ k % 10 ^ p at hmod
  rw [Nat.mod_eq_of_lt hx] at hmod
  have hrep := Nat.mod_add_div (n ^ k) (10 ^ p)
  rw [hmod] at hrep
  rw [← hrep]
  exact (nine_append hx).mpr (Or.inl h9)

/-- The higher digits are arbitrary provided that the first nine powers
of the two-digit suffix fit below the first unconstrained position. -/
theorem sparse_suffix (n a b d : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hd : 0 < d)
    (h : n ≡ a * 10 ^ d + b [MOD 10 ^ (9 * (d + 1))]) :
    ∃ k ∈ Finset.Icc 1 9, 9 ∈ Nat.digits 10 (n ^ k) := by
  obtain ⟨k, hk, h9⟩ := two_digits a b d ha hb hd
  obtain ⟨hk₁, hk₉⟩ := Finset.mem_Icc.mp hk
  have hbase : a * 10 ^ d + b < 10 ^ (d + 1) := by
    have ha₉ := (Finset.mem_Icc.mp ha).2
    have hb₉ := (Finset.mem_Icc.mp hb).2
    have ht : (10 : ℕ) ≤ 10 ^ d := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 10) hd : 10 ^ 1 ≤ 10 ^ d)
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (10 ^ d) ha₉]
  refine ⟨k, hk, lift_mod h ?_ h9⟩
  calc
    (a * 10 ^ d + b) ^ k < (10 ^ (d + 1)) ^ k :=
      Nat.pow_lt_pow_left hbase (by omega)
    _ ≤ (10 ^ (d + 1)) ^ 9 := Nat.pow_le_pow_right (by positivity) hk₉
    _ = 10 ^ (9 * (d + 1)) := by rw [← pow_mul, Nat.mul_comm]

theorem a_le_of_hit {n k : ℕ} (hk : 9 ∈ Nat.digits 10 (n ^ k)) :
    OMA.S_oeis_a391120.a n ≤ (k : ℤ) := by
  classical
  unfold OMA.S_oeis_a391120.a
  rw [dif_pos (show ∃ j : ℕ, 9 ∈ Nat.digits 10 (n ^ j) from ⟨k, hk⟩)]
  exact_mod_cast (Nat.find_min' (show ∃ j : ℕ, 9 ∈ Nat.digits 10 (n ^ j) from ⟨k, hk⟩) hk)

/-- The upper bound in the notation of the merged A391120 statement. -/
theorem two_nonzero_a_le (a b d s : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hd : 0 < d) :
    OMA.S_oeis_a391120.a (10 ^ s * (a * 10 ^ d + b)) ≤ 9 := by
  obtain ⟨k, hk, h9⟩ := two_nonzero_digits a b d s ha hb hd
  exact (a_le_of_hit h9).trans (by exact_mod_cast (Finset.mem_Icc.mp hk).2)

/-- The bound of nine is attained for every gap of at least two between two
digits equal to one, with any number of trailing zeros. -/
theorem sharp (d s : ℕ) (hd : 2 ≤ d) :
    OMA.S_oeis_a391120.a (10 ^ s * (10 ^ d + 1)) = 9 := by
  let n := 10 ^ s * (10 ^ d + 1)
  obtain ⟨k, hk, h9⟩ := two_nonzero_digits 1 1 d s (by decide) (by decide) (by omega)
  have hhit : ∃ k : ℕ, 9 ∈ Nat.digits 10 (n ^ k) := ⟨k, by simpa [n] using h9⟩
  have avoid (j : ℕ) (hj : j < 9) : 9 ∉ Nat.digits 10 (n ^ j) := by
    rw [show n = 10 ^ s * (10 ^ d + 1) from rfl, nine_shift]
    exact wide_certificates.2.1 ⟨j, hj⟩ d hd
  change OMA.S_oeis_a391120.a n = 9
  classical
  unfold OMA.S_oeis_a391120.a
  rw [dif_pos hhit]
  have hlo : 9 ≤ Nat.find hhit := by
    by_contra! hlt
    exact avoid _ hlt (Nat.find_spec hhit)
  have hup : Nat.find hhit ≤ 9 :=
    (Nat.find_min' hhit (show 9 ∈ Nat.digits 10 (n ^ k) by simpa [n] using h9)).trans
      (Finset.mem_Icc.mp hk).2
  exact_mod_cast Nat.le_antisymm hup hlo

/-- These are exactly the two-digit bases attaining the maximum. -/
theorem sharp_iff (a b d s : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hd : 0 < d) :
    OMA.S_oeis_a391120.a (10 ^ s * (a * 10 ^ d + b)) = 9 ↔
      a = 1 ∧ b = 1 ∧ 2 ≤ d := by
  constructor
  · intro heq
    obtain ⟨k, _, h9, h8 | hext⟩ := two_digits_with_bound a b d ha hb hd
    · have hle := a_le_of_hit ((nine_shift _ s k).mpr h9)
      omega
    · exact hext
  · rintro ⟨rfl, rfl, hgap⟩
    simpa using sharp d s hgap

set_option maxRecDepth 30000 in
set_option maxHeartbeats 24000000 in
theorem quadratic_short_certificate : ∀ a b c : Fin 9, ∀ d : Fin 5, ∃ k : Fin 7,
    9 ∈ Nat.digits 10 (((a.val + 1) * (10 ^ (d.val + 1)) ^ 2 +
       (b.val + 1) * 10 ^ (d.val + 1) + (c.val + 1)) ^ (k.val + 1)) := by
  decide +kernel

/-- Three nonzero decimal digits in arithmetic progression, with arbitrary
spacing and arbitrary trailing zeros, always have a witness by exponent seven. -/
theorem three_equispaced (a b c d s : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9) (hd : 0 < d) :
    ∃ k ∈ Finset.Icc 1 7, 9 ∈ Nat.digits 10
      ((10 ^ s * (a * 10 ^ (2 * d) + b * 10 ^ d + c)) ^ k) := by
  have digit (x : ℕ) (hx : x ∈ Finset.Icc 1 9) : ∃ i : Fin 9, i.val + 1 = x := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hx
    exact ⟨⟨x - 1, by omega⟩, by dsimp; omega⟩
  obtain ⟨i, hi⟩ := digit a ha
  obtain ⟨j, hj⟩ := digit b hb
  obtain ⟨l, hl⟩ := digit c hc
  have heq : (10 : ℕ) ^ (2 * d) = (10 ^ d) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
  by_cases hlarge : 6 ≤ d
  · obtain ⟨k, hall⟩ := wide_certificates.2.2 i j l
    have hk := hall d hlarge
    rw [hi, hj, hl] at hk
    refine ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rwa [nine_shift, heq]
  · let e : Fin 5 := ⟨d - 1, by omega⟩
    have he : e.val + 1 = d := by dsimp [e]; omega
    obtain ⟨k, hk⟩ := quadratic_short_certificate i j l e
    rw [hi, hj, hl, he] at hk
    refine ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rwa [nine_shift, heq]

/-- A third digit in arithmetic progression gives a witness even when
the digits above the entire witness power are arbitrary. -/
theorem equispaced_suffix (n c a b d : ℕ) (hc : c ∈ Finset.Icc 1 9)
    (ha : a ∈ Finset.Icc 1 9) (hb : b ∈ Finset.Icc 1 9) (hd : 0 < d)
    (h : n ≡ c * 10 ^ (2 * d) + a * 10 ^ d + b [MOD 10 ^ (7 * (2 * d + 1))]) :
    ∃ k ∈ Finset.Icc 1 7, 9 ∈ Nat.digits 10 (n ^ k) := by
  obtain ⟨k, hk, hw⟩ := three_equispaced c a b d 0 hc ha hb hd
  simp only [pow_zero, one_mul] at hw
  obtain ⟨hk₁, hk₇⟩ := Finset.mem_Icc.mp hk
  have hB : (10 : ℕ) ≤ 10 ^ d := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 10) hd : 10 ^ 1 ≤ 10 ^ d)
  have hbase : c * 10 ^ (2 * d) + a * 10 ^ d + b < 10 ^ (2 * d + 1) := by
    have hsq : (10 : ℕ) ^ (2 * d) = (10 ^ d) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
    rw [pow_succ, hsq]
    have hb₉ := (Finset.mem_Icc.mp hb).2
    nlinarith [Nat.mul_le_mul_right (10 ^ d) hB,
      Nat.mul_le_mul_right ((10 ^ d) ^ 2) (Finset.mem_Icc.mp hc).2,
      Nat.mul_le_mul_right (10 ^ d) (Finset.mem_Icc.mp ha).2]
  refine ⟨k, hk, lift_mod h ?_ hw⟩
  calc
    (c * 10 ^ (2 * d) + a * 10 ^ d + b) ^ k < (10 ^ (2 * d + 1)) ^ k :=
      Nat.pow_lt_pow_left hbase (by omega)
    _ ≤ (10 ^ (2 * d + 1)) ^ 7 := Nat.pow_le_pow_right (by positivity) hk₇
    _ = 10 ^ (7 * (2 * d + 1)) := by rw [← pow_mul, Nat.mul_comm]

private theorem high_congr (r x p l : ℕ) (h : p ≤ l) :
    10 ^ l * r + x ≡ x [MOD 10 ^ p] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [Nat.ModEq, pow_add, Nat.mul_assoc]

/-- A low decimal block containing a 9 certifies every number with that residue. -/
private theorem nine_of_residue {n x q : ℕ} (h : n ≡ x [MOD 10 ^ q])
    (hx : x < 10 ^ q) (hw : 9 ∈ Nat.digits 10 x) : 9 ∈ Nat.digits 10 n := by
  simpa using (lift_mod (k := 1) h (by simpa using hx) (by simpa using hw))

/-- Read coefficient blocks from the units place. The digits of one coefficient
are valid once every preceding coefficient fits in its own block. -/
private theorem prefix_certificate (d : ℕ) (hd : 4 ≤ d) (cs : List ℕ)
    (hw : cs.foldr (fun c rest => decide (9 ∈ Nat.digits 10 (c % 10000)) ||
      (decide (c < 10000) && rest)) false = true) :
    ∃ q y : ℕ, q + d ≤ cs.length * d + 4 ∧ y < 10 ^ q ∧
      Nat.ofDigits (10 ^ d) cs ≡ y [MOD 10 ^ q] ∧ 9 ∈ Nat.digits 10 y := by
  have hB : 10000 ≤ (10 : ℕ) ^ d :=
    Nat.pow_le_pow_right (by decide : 0 < 10) hd
  induction cs with
  | nil => simp at hw
  | cons c cs ih =>
    simp only [List.foldr_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with hw | ⟨hc, hw⟩
    · refine ⟨4, c % 10000, ?_, Nat.mod_lt _ (by decide), ?_, hw⟩
      · simp only [List.length_cons, Nat.succ_mul]; omega
      · rw [Nat.ofDigits_cons, Nat.add_comm]
        exact (high_congr _ c 4 d hd).trans (Nat.mod_modEq c 10000).symm
    · obtain ⟨q, y, hq, hy, he, h9⟩ := ih hw
      have hsmall := hc.trans_le hB
      refine ⟨d + q, c + 10 ^ d * y, ?_, ?_, ?_, (nine_append hsmall).mpr (Or.inr h9)⟩
      · simp only [List.length_cons, Nat.succ_mul]; omega
      · rw [pow_add]
        calc
          c + 10 ^ d * y < 10 ^ d * (y + 1) := by rw [Nat.mul_succ]; omega
          _ ≤ 10 ^ d * 10 ^ q := Nat.mul_le_mul_left _ hy
      · rw [Nat.ofDigits_cons, pow_add]
        exact (he.mul_left' (10 ^ d)).add_left c

set_option maxRecDepth 30000 in
set_option maxHeartbeats 24000000 in
/-- For a suffix supported on 0, d, and 2d, nine low places suffice if d is
one or two, and 3d+4 places suffice for every larger spacing. -/
theorem bounded_prefix (n a b c d : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ ([1, 2, 4, 8] : List ℕ)) (hc : c < 10) (hd : 0 < d)
    (h : n ≡ c * 10 ^ (2 * d) + a * 10 ^ d + b [MOD 10 ^ (if d ≤ 2 then 9 else 3 * d + 4)]) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k % 10 ^ (if d ≤ 2 then 9 else 3 * d + 4)) := by
  let step (a b c : ℕ) (v : ℕ × ℕ × ℕ × ℕ) :=
    (b * v.1, b * v.2.1 + a * v.1,
     b * v.2.2.1 + a * v.2.1 + c * v.1,
     b * v.2.2.2 + a * v.2.2.1 + c * v.2.1)
  let coeffs (a b c k : ℕ) := (step a b c)^[k] (1, 0, 0, 0)
  let blocks (v : ℕ × ℕ × ℕ × ℕ) := [v.1, v.2.1, v.2.2.1, v.2.2.2]
  have expansion (a b c B k : ℕ) :
      ∃ t : ℕ, (c * B ^ 2 + a * B + b) ^ k =
        B ^ 4 * t + Nat.ofDigits B (blocks (coeffs a b c k)) := by
    induction k with
    | zero => exact ⟨0, by simp [coeffs, blocks, Nat.ofDigits]⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      let v := coeffs a b c k
      refine ⟨t * (c * B ^ 2 + a * B + b) + a * v.2.2.2 + c * (v.2.2.1 + B * v.2.2.2), ?_⟩
      have hnext : coeffs a b c (k + 1) = step a b c v := Function.iterate_succ_apply' _ _ _
      rw [pow_succ, ht, hnext]
      change (B ^ 4 * t + Nat.ofDigits B (blocks v)) * _ = _
      simp only [step, blocks, Nat.ofDigits_cons, Nat.ofDigits_nil]
      ring
  obtain ⟨ha₁, ha₉⟩ := Finset.mem_Icc.mp ha
  have hb₁₉ : 1 ≤ b ∧ b ≤ 9 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  let i : Fin 9 := ⟨a - 1, by omega⟩
  let j : Fin 9 := ⟨b - 1, by omega⟩
  let l : Fin 10 := ⟨c, hc⟩
  have hi : i.val + 1 = a := by dsimp [i]; omega
  have hj : j.val + 1 = b := by dsimp [j]; omega
  have hjmem : j.val + 1 ∈ ([1, 2, 4, 8] : List ℕ) := hj ▸ hb
  by_cases hd₄ : 4 ≤ d
  · have cert : ∀ i j : Fin 9, ∀ l : Fin 10, j.val + 1 ∈ ([1, 2, 4, 8] : List ℕ) →
        ∃ k : Fin 11, (blocks (coeffs (i.val + 1) (j.val + 1) l.val (k.val + 1))).foldr
          (fun x rest => decide (9 ∈ Nat.digits 10 (x % 10000)) ||
            (decide (x < 10000) && rest)) false = true := by
      dsimp only [blocks, coeffs, step]
      decide +kernel
    obtain ⟨k, hw⟩ := cert i j l hjmem
    rw [hi, hj] at hw
    obtain ⟨q, y, hq, hy, hval, h9⟩ :=
      prefix_certificate d hd₄ (blocks (coeffs a b c (k.val + 1))) hw
    simp only [blocks, List.length_cons, List.length_nil] at hq
    have hq₃ : q ≤ 3 * d + 4 := by omega
    have hq₄ : q ≤ 4 * d := by omega
    have hr := (Nat.mod_modEq (n ^ (k.val + 1)) (10 ^ (if d ≤ 2 then 9 else 3 * d + 4))).trans
      (h.pow (k.val + 1))
    have hwd : ¬ d ≤ 2 := by omega
    have hmod := hr.of_dvd (Nat.pow_dvd_pow 10 (by simpa only [if_neg hwd] using hq₃))
    have hsq : (10 : ℕ) ^ (2 * d) = (10 ^ d) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
    obtain ⟨t, ht⟩ := expansion a b c (10 ^ d) (k.val + 1)
    rw [hsq, ht, ← pow_mul, Nat.mul_comm d 4] at hmod
    exact ⟨k.val + 1, by omega, nine_of_residue
      (hmod.trans ((high_congr t _ q (4 * d) hq₄).trans hval)) hy h9⟩
  · have small : ∀ i j : Fin 9, ∀ l : Fin 10, ∀ g : Fin 3,
        j.val + 1 ∈ ([1, 2, 4, 8] : List ℕ) → ∃ k : Fin 11,
        let d := g.val + 1
        let x := l.val * 10 ^ (2 * d) + (i.val + 1) * 10 ^ d + (j.val + 1)
        9 ∈ Nat.digits 10 (x ^ (k.val + 1) % 10 ^ (if d ≤ 2 then 9 else 3 * d + 4)) := by
      decide +kernel
    let g : Fin 3 := ⟨d - 1, by omega⟩
    have hg : g.val + 1 = d := by dsimp [g]; omega
    obtain ⟨k, hw⟩ := small i j l g hjmem
    dsimp only at hw
    rw [hi, hj, hg] at hw
    refine ⟨k.val + 1, by omega, ?_⟩
    rwa [show n ^ (k.val + 1) % 10 ^ (if d ≤ 2 then 9 else 3 * d + 4) =
      (c * 10 ^ (2 * d) + a * 10 ^ d + b) ^ (k.val + 1) % 10 ^ (if d ≤ 2 then 9 else 3 * d + 4) from h.pow _]

private theorem low_places_suffice {n p : ℕ}
    (h : ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k % 10 ^ p)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  obtain ⟨k, hk, hw⟩ := h
  exact ⟨k, hk, nine_of_residue (Nat.mod_modEq _ _).symm (Nat.mod_lt _ (by positivity)) hw⟩

/-- The term 3d+4 cannot be shortened for any d at least four. For the family
with digits 3, 6, and 1, every power through eleven avoids 9 in its lowest
3d+3 places. -/
theorem prefix_bound_sharp (d : ℕ) (hd : 4 ≤ d) (k : ℕ) (hk : k ≤ 11) :
    9 ∉ Nat.digits 10 (((3 * 10 ^ (2 * d) + 6 * 10 ^ d + 1) ^ k) %
      10 ^ (3 * d + 3)) := by
  let B := 10 ^ d
  let u (i : ℕ) := 6 * i
  let v (i : ℕ) := 3 * i + 36 * i.choose 2
  let w (i : ℕ) := 36 * i.choose 2 + 216 * i.choose 3
  have expand (i : ℕ) : ∃ t : ℕ, (3 * B ^ 2 + 6 * B + 1) ^ i =
      B ^ 4 * t + (1 + B * (u i + B * (v i + B * w i))) := by
    induction i with
    | zero => exact ⟨0, by simp [u, v, w]⟩
    | succ i ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t * (3 * B ^ 2 + 6 * B + 1) + (6 + 3 * B) * w i + 3 * v i, ?_⟩
      rw [pow_succ, ht]
      simp only [u, v, w, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
  have cert : ∀ i : Fin 12, u i.val < 10000 ∧ v i.val < 10000 ∧
      9 ∉ Nat.digits 10 (u i.val) ∧ 9 ∉ Nat.digits 10 (v i.val) ∧
      9 ∉ Nat.digits 10 (w i.val % 1000) := by
    dsimp only [u, v, w]
    decide +kernel
  obtain ⟨hu, hv, hnu, hnv, hnw⟩ := cert ⟨k, by omega⟩
  have hB : 10000 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 10) hd
  have hone : 1 < B := by omega
  have hus : u k < B := hu.trans_le hB
  have hvs : v k < B := hv.trans_le hB
  let y := 1 + B * (u k + B * (v k + B * (w k % 1000)))
  have hno : 9 ∉ Nat.digits 10 y := by
    dsimp only [y, B]
    rw [nine_append (d := d) hone, nine_append (d := d) hus, nine_append (d := d) hvs]
    rintro (h | h | h | h)
    · exact (by decide : 9 ∉ Nat.digits 10 1) h
    · exact hnu h
    · exact hnv h
    · exact hnw h
  have hmodulus : 10 ^ (3 * d + 3) = B * (B * (B * 1000)) := by
    dsimp only [B]
    rw [pow_add, Nat.mul_comm 3 d, pow_mul]
    ring
  have pack {z x s : ℕ} (hz : z < B) (hx : x < s) : z + B * x < B * s := by
    calc
      z + B * x < B * (x + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ B * s := Nat.mul_le_mul_left _ hx
  have hy : y < 10 ^ (3 * d + 3) := by
    rw [hmodulus]
    exact pack hone (pack hus (pack hvs (Nat.mod_lt _ (by decide))))
  have htrim : 1 + B * (u k + B * (v k + B * w k)) ≡ y [MOD 10 ^ (3 * d + 3)] := by
    rw [hmodulus]
    have hz := (Nat.mod_modEq (w k) 1000).symm
    exact (((((hz.mul_left' B).add_left (v k)).mul_left' B).add_left (u k)).mul_left' B).add_left 1
  obtain ⟨t, ht⟩ := expand k
  have hsq : (10 : ℕ) ^ (2 * d) = B ^ 2 := by dsimp [B]; rw [← pow_mul, Nat.mul_comm]
  have hfour : B ^ 4 = 10 ^ (4 * d) := by dsimp [B]; rw [← pow_mul, Nat.mul_comm]
  rw [hsq, ht, hfour]
  have hm := (high_congr t (1 + B * (u k + B * (v k + B * w k)))
    (3 * d + 3) (4 * d) (by omega)).trans htrim
  rw [show (10 ^ (4 * d) * t + (1 + B * (u k + B * (v k + B * w k)))) %
    10 ^ (3 * d + 3) = y from Eq.trans hm (Nat.mod_eq_of_lt hy)]
  exact hno

/-- For each spacing there is a valid digit triple for which one fewer low
place misses every 9 through exponent eleven. -/
theorem prefix_length_optimal (d : ℕ) (hd : 0 < d) :
    ∃ a b c : ℕ, a ∈ Finset.Icc 1 9 ∧ b ∈ ([1, 2, 4, 8] : List ℕ) ∧ c < 10 ∧
      ∀ k : ℕ, k ≤ 11 → 9 ∉ Nat.digits 10
        ((c * 10 ^ (2 * d) + a * 10 ^ d + b) ^ k %
          10 ^ ((if d ≤ 2 then 9 else 3 * d + 4) - 1)) := by
  by_cases h4 : 4 ≤ d
  · refine ⟨6, 1, 3, by decide, by decide, by decide, fun k hk => ?_⟩
    simpa only [if_neg (show ¬ d ≤ 2 by omega), show 3 * d + 4 - 1 = 3 * d + 3 by omega]
      using prefix_bound_sharp d h4 k hk
  have small : ∀ k : Fin 12,
      9 ∉ Nat.digits 10 (568 ^ k.val % 10 ^ 8) ∧
      9 ∉ Nat.digits 10 (30201 ^ k.val % 10 ^ 8) ∧
      9 ∉ Nat.digits 10 (3006001 ^ k.val % 10 ^ 12) := by decide +kernel
  have cases_d : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases cases_d with rfl | rfl | rfl
  · exact ⟨6, 8, 5, by decide, by decide, by decide, fun k hk => (small ⟨k, by omega⟩).1⟩
  · exact ⟨2, 1, 3, by decide, by decide, by decide, fun k hk => (small ⟨k, by omega⟩).2.1⟩
  · exact ⟨6, 1, 3, by decide, by decide, by decide, fun k hk => (small ⟨k, by omega⟩).2.2⟩

private theorem split_units {m b : ℕ} (hm : 10 ≤ m) (hb : m % 10 = b) :
    ∃ d r : ℕ, 0 < d ∧ ¬ 10 ∣ r ∧ m = 10 ^ d * r + b := by
  obtain ⟨j, r, hr, hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m / 10 ≠ 0) 10 (by decide)
  refine ⟨j + 1, r, by omega, hr, ?_⟩
  calc
    m = 10 * (m / 10) + b := by omega
    _ = 10 ^ (j + 1) * r + b := by rw [hj, pow_succ]; ring

private theorem units_digit {u : ℕ} (hu : ¬ 10 ∣ u) : u % 10 ∈ Finset.Icc 1 9 := by
  have h : u % 10 ≠ 0 := fun h => hu (Nat.dvd_of_mod_eq_zero h)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem below_eleven {n t : ℕ} (ht : t ≤ 11)
    (hw : ∃ k ∈ Finset.Icc 1 t, 9 ∈ Nat.digits 10 (n ^ k)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  obtain ⟨k, hk, h⟩ := hw
  exact ⟨k, (Finset.mem_Icc.mp hk).2.trans ht, h⟩

private theorem remaining_digits (h1 : H1) (h2 : H2) (n b : ℕ) (hn : 2 < n)
    (hb : b ∈ ([1, 2, 4, 8] : List ℕ)) (hend : n % 10 = b) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  have hb₉ : b ∈ Finset.Icc 1 9 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  by_cases hn₁₀ : n < 10
  · have single : ∀ z : Fin 10, 2 < z.val → ∃ k : Fin 11,
        9 ∈ Nat.digits 10 (z.val ^ (k.val + 1)) := by decide +kernel
    obtain ⟨k, hk⟩ := single ⟨n, hn₁₀⟩ hn
    exact ⟨k.val + 1, by omega, hk⟩
  obtain ⟨d, u, hd, hu, hnu⟩ := split_units (by omega : 10 ≤ n) hend
  let a := u % 10
  have ha : a ∈ Finset.Icc 1 9 := units_digit hu
  by_cases hus : u < 10
  · have hau : a = u := Nat.mod_eq_of_lt hus
    rw [hnu, Nat.mul_comm (10 ^ d) u]
    exact below_eleven (by decide) (two_digits u b d (hau ▸ ha) hb₉ hd)
  obtain ⟨e, r, he, hr, hur⟩ := split_units (by omega : 10 ≤ u) (rfl : u % 10 = a)
  have hn₂ : n = 10 ^ (d + e) * r + (a * 10 ^ d + b) := by
    rw [hnu, hur, pow_add]; ring
  by_cases hgap : (if d ≤ 2 then 9 else 3 * d + 4) ≤ d + e
  · apply low_places_suffice (p := (if d ≤ 2 then 9 else 3 * d + 4))
    apply bounded_prefix n a b 0 d ha hb (by decide) hd
    rw [hn₂, Nat.zero_mul, Nat.zero_add]
    exact high_congr _ _ _ _ hgap
  by_cases hne : e ≠ d
  · rw [hn₂]
    exact h1 a b r d e ha hb hr hd he hne (by omega)
  have hed : e = d := by omega
  subst e
  let c := r % 10
  have hc : c ∈ Finset.Icc 1 9 := units_digit hr
  by_cases hrs : r < 10
  · have hcr : c = r := Nat.mod_eq_of_lt hrs
    obtain ⟨k, hk, hw⟩ := three_equispaced r a b d 0 (hcr ▸ hc) ha hb₉ hd
    simp only [pow_zero, one_mul] at hw
    have hnr : n = r * 10 ^ (2 * d) + a * 10 ^ d + b := by rw [hn₂, two_mul]; ring
    exact ⟨k, (Finset.mem_Icc.mp hk).2.trans (by decide), hnr ▸ hw⟩
  obtain ⟨f, t, hf, ht, hrt⟩ := split_units (by omega : 10 ≤ r) (rfl : r % 10 = c)
  have hn₃ : n = 10 ^ (2 * d + f) * t + (c * 10 ^ (2 * d) + a * 10 ^ d + b) := by
    rw [hn₂, hrt, ← two_mul d, pow_add]; ring
  by_cases hfar : (if d ≤ 2 then 9 else 3 * d + 4) ≤ 2 * d + f
  · apply low_places_suffice (p := (if d ≤ 2 then 9 else 3 * d + 4))
    apply bounded_prefix n a b c d ha hb (Nat.lt_succ_of_le (Finset.mem_Icc.mp hc).2) hd
    rw [hn₃]
    exact high_congr _ _ _ _ hfar
  · rw [hn₃]
    exact h2 a b c t d f ha hb hc ht hd hf (by omega)

private theorem digits_div (m j : ℕ) :
    Nat.digits 10 (m / 10 ^ j) = (Nat.digits 10 m).drop j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih]
    by_cases h : m = 0
    · simp [h]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) h]
      rfl

lemma trailing_zeros (n j : ℕ) (hn : 0 < n) : a (10 ^ j * n) = a n := by
  classical
  have hit (k : ℕ) : 9 ∈ Nat.digits 10 ((10 ^ j * n) ^ k) ↔ 9 ∈ Nat.digits 10 (n ^ k) := by
    rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (by decide) (pow_pos hn k)]
    simp
  have exists_iff : (∃ k : ℕ, 9 ∈ Nat.digits 10 ((10 ^ j * n) ^ k)) ↔
      ∃ k : ℕ, 9 ∈ Nat.digits 10 (n ^ k) := exists_congr hit
  by_cases h : ∃ k : ℕ, 9 ∈ Nat.digits 10 (n ^ k)
  · have h' := exists_iff.2 h
    unfold a
    rw [dif_pos h', dif_pos h]
    exact_mod_cast le_antisymm (Nat.find_min' h' ((hit _).2 (Nat.find_spec h)))
      (Nat.find_min' h ((hit _).1 (Nat.find_spec h')))
  · unfold a
    rw [dif_neg h, dif_neg (fun h' => h (exists_iff.1 h'))]

private lemma missing (n : ℕ) : a n = -1 ↔ ¬ ∃ k : ℕ, 9 ∈ Nat.digits 10 (n ^ k) := by
  classical
  unfold a
  split <;> simp_all

private lemma a_one : a 1 = -1 := by
  apply (missing 1).2
  rintro ⟨k, h⟩
  rw [one_pow] at h
  exact (by decide : 9 ∉ Nat.digits 10 1) h

private lemma a_two : a 2 = 12 := by
  classical
  have at12 : 9 ∈ Nat.digits 10 (2 ^ 12) := by decide
  have hit : ∃ k : ℕ, 9 ∈ Nat.digits 10 (2 ^ k) := ⟨12, at12⟩
  have below : ∀ k : Fin 12, 9 ∉ Nat.digits 10 (2 ^ (k : ℕ)) := by decide
  have le := Nat.find_min' hit at12
  have ge : 12 ≤ Nat.find hit := by
    by_contra! h
    exact below ⟨Nat.find hit, h⟩ (Nat.find_spec hit)
  unfold a
  rw [dif_pos hit]
  omega

lemma first_nine_on_twice_power (j : ℕ) : a (2 * 10 ^ j) = 12 := by
  rw [mul_comm, trailing_zeros 2 j (by decide), a_two]

private lemma last_nine (m : ℕ) (h : m % 10 = 9) : 9 ∈ Nat.digits 10 m := by
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : m ≠ 0), h]
  simp

private lemma digit_at (m i : ℕ) (h : (m / 10 ^ i) % 10 = 9) : 9 ∈ Nat.digits 10 m := by
  apply List.mem_of_mem_drop (i := i)
  rw [← digits_div]
  exact last_nine _ h

/-- The eighth power of every base ending in 5 ends in 90625. -/
lemma ending_five (m : ℕ) (h5 : m % 10 = 5) : 9 ∈ Nat.digits 10 (m ^ 8) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 5 * t ∧ t % 2 = 1 := ⟨m / 5, by omega⟩
  have checks : ∀ x : Fin 32, (x : ℕ) % 2 = 1 → (x : ℕ) ^ 8 % 32 = 1 := by decide
  have ht8 : t ^ 8 % 32 = 1 := by
    rw [Nat.pow_mod]
    exact checks ⟨t % 32, by omega⟩ (by simpa using (show (t % 32) % 2 = 1 by omega))
  apply digit_at _ 4
  rw [ht.1, mul_pow]
  norm_num
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma six_certificates : ∀ t : Fin 1000, ∃ k : Fin 8, ∃ i : Fin 4,
    ((((10 * (t : ℕ) + 6) ^ (k : ℕ)) % 10000) / 10 ^ (i : ℕ)) % 10 = 9 := by
  decide +kernel

/-- For last digit 6, the last four digits suffice for a hit by exponent 7. -/
lemma ending_six (m : ℕ) (h6 : m % 10 = 6) :
    ∃ k : ℕ, k ≤ 7 ∧ 9 ∈ Nat.digits 10 (m ^ k) := by
  obtain ⟨k, i, h⟩ := six_certificates ⟨m % 10000 / 10, by omega⟩
  change (((10 * (m % 10000 / 10) + 6) ^ (k : ℕ) % 10000) / 10 ^ (i : ℕ)) % 10 = 9 at h
  have hbase : 10 * (m % 10000 / 10) + 6 = m % 10000 := by omega
  rw [hbase, ← Nat.pow_mod] at h
  refine ⟨k, by omega, digit_at _ (i : ℕ) ?_⟩
  have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 := by omega
  rcases hi with hi | hi | hi | hi <;> rw [hi] at h ⊢ <;> norm_num at h ⊢ <;> omega

private lemma early (h1 : H1) (h2 : H2) (m : ℕ) (hm : 2 < m) (h10 : ¬ 10 ∣ m) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (m ^ k) := by
  by_cases h9 : m % 10 = 9
  · exact ⟨1, by decide, by simpa using last_nine m h9⟩
  by_cases hc : m % 10 = 3 ∨ m % 10 = 7
  · refine ⟨2, by decide, last_nine _ ?_⟩
    rw [pow_two, Nat.mul_mod]
    rcases hc with h | h <;> rw [h]
  by_cases h5 : m % 10 = 5
  · exact ⟨8, by decide, ending_five m h5⟩
  by_cases h6 : m % 10 = 6
  · obtain ⟨k, hk, hit⟩ := ending_six m h6
    exact ⟨k, by omega, hit⟩
  apply remaining_digits h1 h2 m (m % 10) hm _ rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The bounded-gap hypotheses imply all three claims in the merged statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391120.main := by
  intro h1 h2 n hn
  have classify :
      (a n = -1 ∧ ∃ j : ℕ, n = 10 ^ j) ∨
      (a n = 12 ∧ ∃ j : ℕ, n = 2 * 10 ^ j) ∨ (a n ≤ 11 ∧ a n ≠ -1) := by
    obtain ⟨j, m, h10, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 10 (by decide)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at h10)
    rw [hm, trailing_zeros m j hm0]
    by_cases hm1 : m = 1
    · exact Or.inl ⟨hm1 ▸ a_one, j, by simp [hm1]⟩
    by_cases hm2 : m = 2
    · exact Or.inr (Or.inl ⟨hm2 ▸ a_two, j, by rw [hm2, mul_comm]⟩)
    obtain ⟨k, hk, hit⟩ := early h1 h2 m (by omega) h10
    exact Or.inr (Or.inr ⟨(a_le_of_hit hit).trans (by exact_mod_cast hk),
      fun h => (missing m).mp h ⟨k, hit⟩⟩)
  refine ⟨by rcases classify with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    rcases classify with ⟨_, hp⟩ | ⟨h12, _⟩ | ⟨_, hne⟩
    · exact hp
    · omega
    · exact (hne h).elim
  · rintro ⟨j, rfl⟩
    simpa using (trailing_zeros 1 j (by decide)).trans a_one
  · intro h
    rcases classify with ⟨h₁, _⟩ | ⟨_, hp⟩ | ⟨hle, _⟩
    · omega
    · exact hp
    · omega
  · rintro ⟨j, rfl⟩
    exact first_nine_on_twice_power j

end OMA.R_oeis_a391120_R2
