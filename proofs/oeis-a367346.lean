import OMAStatements.S_oeis_a367346
import Mathlib

/-!
Proof of the characterization in OEIS A367346, due to Michael S. Branicky. This version
builds on ishaanko's Lean proof in #63112.

Write `x = k + 10 (k mod 10)`, so the comma-children of `k` are the `m = x + j` with leading
digit `j`. If `x + j₁ < x + j₂` both qualify, they lie in `[j 10^a, (j+1) 10^a)` and
`[j' 10^b, (j'+1) 10^b)`; since they differ by at most 8 and `x > 0`, `a = b ≥ 1`,
`j₂ = j₁ + 1`, and `x + j₁ + 1 = (j₁ + 1) 10^a`. For `a = 1` the only positive `k` are
14, 33, 52, 71; for `a = i + 2` the unique `k` is `(d+1) 10^(i+2) + 9d - 91`, whose digits are
d 9^i d (9-d). Conversely those `k` have the two children `(d+1) 10^(i+2) - 1` and
`(d+1) 10^(i+2)` (59, 60 / 69, 70 / 79, 80 / 89, 90 for the exceptional terms).
-/

namespace OMA.A367346Proof

open OMA.S_oeis_a367346

theorem lead_eq (y : ℕ) : lead y = y / 10 ^ Nat.log 10 y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [lead]
  rw [lead, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD,
    Nat.length_digits 10 y (by decide) hy, Nat.add_sub_cancel, Nat.getD_digits _ _ (by decide)]
  apply Nat.mod_eq_of_lt
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (b := 10) (by decide) y

/-- A positive number with leading digit `j` lies in `[j 10^m, (j+1) 10^m)` for some `m`. -/
theorem lead_bounds (y : ℕ) (hy : 0 < y) :
    1 ≤ lead y ∧ lead y ≤ 9 ∧ ∃ m, lead y * 10 ^ m ≤ y ∧ y < (lead y + 1) * 10 ^ m := by
  rw [lead_eq]
  set m := Nat.log 10 y
  have h1 : 10 ^ m ≤ y := Nat.pow_log_le_self 10 hy.ne'
  have h2 : y < 10 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) y
  have hp : 0 < 10 ^ m := by positivity
  rw [pow_succ] at h2
  refine ⟨?_, ?_, m, Nat.div_mul_le_self y _, ?_⟩
  · exact (Nat.le_div_iff_mul_le hp).mpr (by simpa using h1)
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by linarith))
  · have := Nat.lt_div_mul_add (a := y) hp
    linarith

theorem lead_of_bounds (y j m : ℕ) (hj : 1 ≤ j) (hj9 : j ≤ 9)
    (h1 : j * 10 ^ m ≤ y) (h2 : y < (j + 1) * 10 ^ m) : lead y = j := by
  rw [lead_eq]
  have hp : 0 < 10 ^ m := by positivity
  have hlog : Nat.log 10 y = m := by
    have hy : y ≠ 0 := by
      have := Nat.mul_le_mul_right (10 ^ m) hj
      omega
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hy⟩)]
    constructor
    · nlinarith
    · rw [pow_succ]; nlinarith
  rw [hlog]
  exact Nat.div_eq_of_lt_le (by linarith) (by linarith)

theorem ofDigits_rep9 (i : ℕ) : Nat.ofDigits 10 (List.replicate i 9) + 1 = 10 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem ofDigits_family (d i : ℕ) (hd : d ≤ 8) :
    Nat.ofDigits 10 ([9 - d, d] ++ List.replicate i 9 ++ [d]) + 91
      = (d + 1) * (100 * 10 ^ i) + 9 * d := by
  have h := ofDigits_rep9 i
  rw [Nat.ofDigits_append, Nat.ofDigits_append]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate]
  rw [← h]
  have e : (10 : ℕ) ^ (0 + 1 + 1 + i) = 100 * (Nat.ofDigits 10 (List.replicate i 9) + 1) := by
    rw [h, pow_add]; norm_num
  rw [e]
  set A := Nat.ofDigits 10 (List.replicate i 9)
  have h9 : 9 - d + d = 9 := by omega
  ring_nf
  omega

/-- Two distinct successors force `x + d + 1 = (d+1) 10^m` with `1 ≤ d ≤ 8`, `m ≥ 1`. -/
theorem two_succ (x y₁ y₂ : ℕ) (hx : 0 < x) (hne : y₁ ≠ y₂)
    (h1 : y₁ = x + lead y₁) (h2 : y₂ = x + lead y₂) :
    ∃ d m, 1 ≤ d ∧ d ≤ 8 ∧ 1 ≤ m ∧ x + d + 1 = (d + 1) * 10 ^ m := by
  wlog hlt : y₁ < y₂ generalizing y₁ y₂
  · exact this y₂ y₁ (Ne.symm hne) h2 h1 (by omega)
  obtain ⟨a1, a2, a, ha1, ha2⟩ := lead_bounds y₁ (by omega)
  obtain ⟨b1, b2, b, hb1, hb2⟩ := lead_bounds y₂ (by omega)
  set j1 := lead y₁
  set j2 := lead y₂
  have hj : j1 < j2 := by omega
  have hd8 : j2 - j1 ≤ 8 := by omega
  have hapos : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    subst this
    simp at ha1 ha2
    omega
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exfalso
      have hpow : 10 ^ (a + 1) ≤ 10 ^ b := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at hpow
      have : (j1 + 1) * 10 ^ a ≤ 10 * 10 ^ a := by nlinarith
      nlinarith
    · exact h
    · exfalso
      have hpow : 10 ^ (b + 1) ≤ 10 ^ a := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at hpow
      have : (j2 + 1) * 10 ^ b ≤ 10 * 10 ^ b := by nlinarith
      nlinarith
  subst hab
  have hP : 10 ≤ 10 ^ a := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ a := Nat.pow_le_pow_right (by norm_num) hapos
  have hj2 : j2 = j1 + 1 := by
    by_contra hc
    have : j1 + 2 ≤ j2 := by omega
    have : (j1 + 2) * 10 ^ a ≤ j2 * 10 ^ a := Nat.mul_le_mul_right _ this
    nlinarith
  refine ⟨j1, a, a1, by omega, hapos, ?_⟩
  rw [hj2] at hb1
  omega

theorem digits_family (d i : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    Nat.digits 10 (Nat.ofDigits 10 ([9 - d, d] ++ List.replicate i 9 ++ [d]))
      = [9 - d, d] ++ List.replicate i 9 ++ [d] := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro l hl
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hl
    rcases hl with ((h | h | h) | h) | h | h
    all_goals first | omega | simp at h
  · intro h
    simp
    omega

/-- The integers immediately below and at a leading-digit boundary give both children. -/
lemma children_iff_boundary (k : ℕ) (hk : 0 < k) :
    (∃ y z, y ≠ z ∧ IsCommaChild k y ∧ IsCommaChild k z) ↔
      ∃ d m, 1 ≤ d ∧ d ≤ 8 ∧ 1 ≤ m ∧ k + 10 * (k % 10) + d + 1 = (d + 1) * 10 ^ m := by
  constructor
  · rintro ⟨y, z, hne, hy, hz⟩
    exact two_succ _ y z (by omega) hne hy hz
  · rintro ⟨d, m, hd, hd8, _, h⟩
    let B := (d + 1) * 10 ^ m
    have step : B = d * 10 ^ m + 10 ^ m := by simp [B, Nat.add_mul]
    have pos : 0 < 10 ^ m := by positivity
    have left : lead (B - 1) = d :=
      lead_of_bounds _ _ m hd (by omega) (by omega) (by change B - 1 < B; omega)
    have right : lead B = d + 1 :=
      lead_of_bounds _ _ m (by omega) (by omega) le_rfl
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos)
    change _ = B at h
    exact ⟨B - 1, B, by omega, by unfold IsCommaChild; omega, by unfold IsCommaChild; omega⟩

/-- For a boundary ending in at least two zeros, the units digit determines k uniquely. -/
lemma family_boundary (k d i : ℕ) (hd : d ≤ 8) :
    k + 10 * (k % 10) + d + 1 = (d + 1) * 10 ^ (i + 2) ↔
      k = Nat.ofDigits 10 ([9 - d, d] ++ List.replicate i 9 ++ [d]) := by
  have value := ofDigits_family d i hd
  rw [show (d + 1) * (100 * 10 ^ i) = 100 * ((d + 1) * 10 ^ i) by ring] at value
  rw [show (d + 1) * 10 ^ (i + 2) = 100 * ((d + 1) * 10 ^ i) by rw [pow_add]; ring]
  omega

end OMA.A367346Proof

open OMA.A367346Proof OMA.S_oeis_a367346 in
theorem OMA.solution : type_of% @OMA.S_oeis_a367346.main := by
  intro k hk
  rw [children_iff_boundary k hk]
  constructor
  · rintro ⟨d, m, hd, hd8, hm, h⟩
    by_cases hm1 : m = 1
    · subst m
      simp only [pow_one] at h
      unfold InFamily
      interval_cases d <;> omega
    · obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
      have value := (family_boundary k d i hd8).mp h
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨d, i, hd, hd8, by rw [value]; exact digits_family d i hd hd8⟩
  · rintro (rfl | rfl | rfl | rfl | ⟨d, i, hd, hd8, digits⟩)
    · exact ⟨5, 1, by decide⟩
    · exact ⟨6, 1, by decide⟩
    · exact ⟨7, 1, by decide⟩
    · exact ⟨8, 1, by decide⟩
    · exact ⟨d, i + 2, hd, hd8, by omega,
        (family_boundary k d i hd8).mpr (by rw [← digits, Nat.ofDigits_digits])⟩
