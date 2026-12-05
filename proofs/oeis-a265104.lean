import OMAStatements.S_oeis_a265104
import Mathlib

namespace A265104Aux

open OMA.S_oeis_a265104

/-- No digit 2 in base 3. -/
def nz (x : ℕ) : Prop := 2 ∉ Nat.digits 3 x

def B (q : ℕ) : ℕ := (2 * q).choose q
def D (q : ℕ) : ℕ := (2 * q + 1).choose q
def E (n : ℕ) : ℕ := (2 * n).choose (n + 1)

lemma luc (n k : ℕ) : n.choose k % 3 = ((n % 3).choose (k % 3) * (n / 3).choose (k / 3)) % 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma c00 : Nat.choose 0 0 = 1 := by decide
lemma c01 : Nat.choose 0 1 = 0 := by decide
lemma c10 : Nat.choose 1 0 = 1 := by decide
lemma c12 : Nat.choose 1 2 = 0 := by decide
lemma c21 : Nat.choose 2 1 = 2 := by decide
lemma c22 : Nat.choose 2 2 = 1 := by decide

lemma B0 (s : ℕ) : B (3 * s) % 3 = B s % 3 := by
  unfold B
  rw [luc, show 2 * (3 * s) % 3 = 0 by omega, show 2 * (3 * s) / 3 = 2 * s by omega,
    show 3 * s % 3 = 0 by omega, show 3 * s / 3 = s by omega, c00, one_mul]

lemma B1 (s : ℕ) : B (3 * s + 1) % 3 = (2 * B s) % 3 := by
  unfold B
  rw [luc, show 2 * (3 * s + 1) % 3 = 2 by omega, show 2 * (3 * s + 1) / 3 = 2 * s by omega,
    show (3 * s + 1) % 3 = 1 by omega, show (3 * s + 1) / 3 = s by omega, c21]

lemma B2 (s : ℕ) : B (3 * s + 2) % 3 = 0 := by
  unfold B
  rw [luc, show 2 * (3 * s + 2) % 3 = 1 by omega, show (3 * s + 2) % 3 = 2 by omega, c12,
    zero_mul, Nat.zero_mod]

lemma D0 (s : ℕ) : D (3 * s) % 3 = B s % 3 := by
  unfold D B
  rw [luc, show (2 * (3 * s) + 1) % 3 = 1 by omega, show (2 * (3 * s) + 1) / 3 = 2 * s by omega,
    show 3 * s % 3 = 0 by omega, show 3 * s / 3 = s by omega, c10, one_mul]

lemma D1 (s : ℕ) : D (3 * s + 1) % 3 = 0 := by
  unfold D
  rw [luc, show (2 * (3 * s + 1) + 1) % 3 = 0 by omega, show (3 * s + 1) % 3 = 1 by omega, c01,
    zero_mul, Nat.zero_mod]

lemma D2 (s : ℕ) : D (3 * s + 2) % 3 = D s % 3 := by
  unfold D
  rw [luc, show (2 * (3 * s + 2) + 1) % 3 = 2 by omega,
    show (2 * (3 * s + 2) + 1) / 3 = 2 * s + 1 by omega,
    show (3 * s + 2) % 3 = 2 by omega, show (3 * s + 2) / 3 = s by omega, c22, one_mul]

lemma E0 (q : ℕ) : E (3 * q) % 3 = 0 := by
  unfold E
  rw [luc, show 2 * (3 * q) % 3 = 0 by omega, show (3 * q + 1) % 3 = 1 by omega, c01,
    zero_mul, Nat.zero_mod]

lemma E1 (q : ℕ) : E (3 * q + 1) % 3 = B q % 3 := by
  unfold E B
  rw [luc, show 2 * (3 * q + 1) % 3 = 2 by omega, show 2 * (3 * q + 1) / 3 = 2 * q by omega,
    show (3 * q + 1 + 1) % 3 = 2 by omega, show (3 * q + 1 + 1) / 3 = q by omega, c22, one_mul]

lemma E2 (q : ℕ) : E (3 * q + 2) % 3 = D q % 3 := by
  unfold E D
  rw [luc, show 2 * (3 * q + 2) % 3 = 1 by omega, show 2 * (3 * q + 2) / 3 = 2 * q + 1 by omega,
    show (3 * q + 2 + 1) % 3 = 0 by omega, show (3 * q + 2 + 1) / 3 = q + 1 by omega, c10, one_mul,
    Nat.choose_symm_of_eq_add (show 2 * q + 1 = (q + 1) + q by ring)]

lemma cat_eq (n : ℕ) : catalan n + E n = B n := by
  unfold E B
  have h1 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 := Nat.choose_succ_right_eq (2 * n) n
  rw [show 2 * n - n = n by omega] at h2
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n + 1 by omega)
  rw [mul_add, h1, mul_comm (n + 1) ((2 * n).choose (n + 1)), h2]
  ring

lemma nz_cons (s r : ℕ) (hr : r < 3) (h : 0 < 3 * s + r) : nz (3 * s + r) ↔ r ≠ 2 ∧ nz s := by
  unfold nz
  rw [Nat.digits_def' (by norm_num) h, show (3 * s + r) % 3 = r by omega,
    show (3 * s + r) / 3 = s by omega, List.mem_cons]
  constructor
  · intro h1
    exact ⟨fun e => h1 (Or.inl e.symm), fun e => h1 (Or.inr e)⟩
  · rintro ⟨h1, h2⟩ (e | e)
    · exact h1 e.symm
    · exact h2 e

lemma nz0 (s : ℕ) : nz (3 * s) ↔ nz s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have h := nz_cons s 0 (by norm_num) (by omega)
    rw [add_zero] at h
    rw [h]
    simp

lemma nz1 (s : ℕ) : nz (3 * s + 1) ↔ nz s := by
  rw [nz_cons s 1 (by norm_num) (by omega)]
  simp

lemma nz2 (s : ℕ) : ¬ nz (3 * s + 2) := by
  rw [nz_cons s 2 (by norm_num) (by omega)]
  simp

lemma hB (q : ℕ) : B q % 3 ≠ 0 ↔ nz q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 3 ∧ q = 3 * s + r :=
      ⟨q / 3, q % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod q 3).symm⟩
    interval_cases r
    · rw [add_zero]
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp [B, nz]
      · rw [B0, nz0, ← ih s (by omega)]
    · rw [B1, nz1, ← ih s (by omega)]
      omega
    · rw [B2]
      exact ⟨fun h => absurd rfl h, fun h => absurd h (nz2 s)⟩

lemma hD (q : ℕ) : D q % 3 ≠ 0 ↔ nz (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 3 ∧ q = 3 * s + r :=
      ⟨q / 3, q % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod q 3).symm⟩
    interval_cases r
    · rw [add_zero, D0, nz1, hB]
    · rw [D1, show 3 * s + 1 + 1 = 3 * s + 2 by ring]
      exact ⟨fun h => absurd rfl h, fun h => absurd h (nz2 s)⟩
    · rw [D2, show 3 * s + 2 + 1 = 3 * (s + 1) by ring, nz0, ← ih s (by omega)]

lemma hC (n : ℕ) : catalan n % 3 ≠ 0 ↔ (nz n ∨ nz (n + 1)) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * q + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  interval_cases r
  · rw [add_zero, nz0, nz1, or_self, ← hB q]
    have h1 := cat_eq (3 * q)
    have hb := B0 q
    have he := E0 q
    omega
  · rw [nz1, show 3 * q + 1 + 1 = 3 * q + 2 by ring, iff_false_intro (nz2 q), or_false, ← hB q]
    have h1 := cat_eq (3 * q + 1)
    have hb := B1 q
    have he := E1 q
    omega
  · rw [iff_false_intro (nz2 q), false_or, show 3 * q + 2 + 1 = 3 * (q + 1) by ring, nz0, ← hD q]
    have h1 := cat_eq (3 * q + 2)
    have hb := B2 q
    have he := E2 q
    omega

lemma hC' (n : ℕ) : ¬ 3 ∣ catalan n ↔ (nz n ∨ nz (n + 1)) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  exact hC n

lemma gap_iff (m : ℕ) : IsGapNumber m ↔ ∃ s, nz (s + 1) ∧ m = 9 * s + 8 := by
  constructor
  · rintro ⟨hm, h1, h2⟩
    rw [hC'] at h1
    have h2' : ¬ (nz (m - 1) ∨ nz (m - 1 + 1)) := fun h => ((hC' (m - 1)).mpr h) h2
    have hm' : ¬ nz m := fun h => h2' (Or.inr (by rwa [Nat.sub_add_cancel hm]))
    have hm1 : ¬ nz (m - 1) := fun h => h2' (Or.inl h)
    have hp : nz (m + 1) := h1.resolve_left hm'
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ m = 3 * q + r :=
      ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 3).symm⟩
    interval_cases r
    · rw [add_zero, nz0] at hm'
      rw [show 3 * q + 0 + 1 = 3 * q + 1 by ring, nz1] at hp
      exact absurd hp hm'
    · rw [show 3 * q + 1 + 1 = 3 * q + 2 by ring] at hp
      exact absurd hp (nz2 q)
    · rw [show 3 * q + 2 + 1 = 3 * (q + 1) by ring, nz0] at hp
      rw [show 3 * q + 2 - 1 = 3 * q + 1 by omega, nz1] at hm1
      obtain ⟨s, r', hr', rfl⟩ : ∃ s r', r' < 3 ∧ q = 3 * s + r' :=
        ⟨q / 3, q % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod q 3).symm⟩
      interval_cases r'
      · rw [add_zero, nz0] at hm1
        rw [show 3 * s + 0 + 1 = 3 * s + 1 by ring, nz1] at hp
        exact absurd hp hm1
      · rw [show 3 * s + 1 + 1 = 3 * s + 2 by ring] at hp
        exact absurd hp (nz2 s)
      · rw [show 3 * s + 2 + 1 = 3 * (s + 1) by ring, nz0] at hp
        exact ⟨s, hp, by ring⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by omega, ?_, ?_⟩
    · rw [hC']
      right
      rw [show 9 * s + 8 + 1 = 3 * (3 * (s + 1)) by ring, nz0, nz0]
      exact hs
    · by_contra h
      rw [hC', show 9 * s + 8 - 1 = 3 * (3 * s + 2) + 1 by omega,
        show 3 * (3 * s + 2) + 1 + 1 = 3 * (3 * s + 2) + 2 by ring, nz1] at h
      rcases h with h | h
      · exact nz2 s h
      · exact nz2 _ h

end A265104Aux

open OMA.S_oeis_a265104 A265104Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a265104.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨s, hs, rfl⟩ := (gap_iff m).mp hm
    refine ⟨Nat.count (fun x => 2 ∉ Nat.digits 3 x) (s + 1), ?_, ?_⟩
    · have h1 : Nat.count (fun x => 2 ∉ Nat.digits 3 x) 1 = 1 := by
        rw [Nat.count_succ, Nat.count_zero]
        simp
      have h2 := Nat.count_monotone (fun x => 2 ∉ Nat.digits 3 x) (show 1 ≤ s + 1 by omega)
      omega
    · unfold a A265100 A005836
      rw [show Nat.count (fun x => 2 ∉ Nat.digits 3 x) (s + 1) + 1 - 1 =
          Nat.count (fun x => 2 ∉ Nat.digits 3 x) (s + 1) by omega,
        Nat.nth_count (p := fun x => 2 ∉ Nat.digits 3 x) hs]
      omega
  · intro m hm
    obtain ⟨s, hs, rfl⟩ := (gap_iff m).mp hm
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [hC']
      interval_cases i
      · right
        rw [show 9 * s + 8 + 0 + 1 = 3 * (3 * (s + 1)) by ring, nz0, nz0]
        exact hs
      · left
        rw [show 9 * s + 8 + 1 = 3 * (3 * (s + 1)) by ring, nz0, nz0]
        exact hs
      · left
        rw [show 9 * s + 8 + 2 = 3 * (3 * (s + 1)) + 1 by ring, nz1, nz0]
        exact hs
      · right
        rw [show 9 * s + 8 + 3 + 1 = 3 * (3 * (s + 1) + 1) by ring, nz0, nz1]
        exact hs
      · left
        rw [show 9 * s + 8 + 4 = 3 * (3 * (s + 1) + 1) by ring, nz0, nz1]
        exact hs
      · left
        rw [show 9 * s + 8 + 5 = 3 * (3 * (s + 1) + 1) + 1 by ring, nz1, nz1]
        exact hs
    · by_contra h
      rw [hC'] at h
      rcases h with h | h
      · rw [show 9 * s + 8 + 6 = 3 * (3 * s + 4) + 2 by ring] at h
        exact nz2 _ h
      · rw [show 9 * s + 8 + 6 + 1 = 3 * (3 * (s + 1) + 2) by ring, nz0] at h
        exact nz2 _ h
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := (gap_iff g).mp hg
    rw [gap_iff]
    refine ⟨3 * s + 2, ?_, by ring⟩
    rw [show 3 * s + 2 + 1 = 3 * (s + 1) by ring, nz0]
    exact hs
