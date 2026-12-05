import OMAStatements.S_oeis_a402181
import Mathlib

namespace OMA.R_oeis_a402181_R1

/-- Exact classification of both decimal digit conditions on `2 ^ k` for `k ≤ 86`. -/
def H1 : Prop :=
  (∀ k : ℕ, k ≤ 86 →
    ((∃ m : ℕ,
      (Nat.digits 10 (2 ^ k)).sum * 10 ^ max 1 (Nat.digits 10 (Nat.digits 10 (2 ^ k)).prod).length +
          (Nat.digits 10 (2 ^ k)).prod = 2 ^ m ∨
      (Nat.digits 10 (2 ^ k)).prod * 10 ^ max 1 (Nat.digits 10 (Nat.digits 10 (2 ^ k)).sum).length +
          (Nat.digits 10 (2 ^ k)).sum = 2 ^ m) ↔ (k = 6 ∨ k = 85))) ∧
  (∀ k : ℕ, k ≤ 86 →
    ((∃ m : ℕ, (Nat.digits 10 (2 ^ k)).sum = 2 ^ m) ↔
      (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 9 ∨ k = 36 ∨ k = 85)))

/-- Erdős's zero-in-powers-of-two conjecture (OEIS A007377): every `2 ^ k` for `k > 86` has a `0` digit. -/
def H2 : Prop :=
  ∀ k : ℕ, 86 < k → 0 ∈ Nat.digits 10 (2 ^ k)

lemma two_pow_mod5_ne_zero (m : ℕ) : (2 ^ m) % 5 ≠ 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod]
    have hr : (2 ^ m) % 5 < 5 := Nat.mod_lt _ (by decide)
    omega

lemma ten_pow_mul_ne_two_pow {s L m : ℕ} (hL : 1 ≤ L) : s * 10 ^ L ≠ 2 ^ m := by
  intro heq
  cases L with
  | zero => omega
  | succ t =>
    have h5 : (s * 10 ^ (t + 1)) % 5 = (2 ^ m) % 5 := by rw [heq]
    have h10 : (10 ^ (t + 1)) % 5 = 0 := by rw [pow_succ, Nat.mul_mod]; simp
    rw [Nat.mul_mod, h10] at h5
    simp at h5
    exact two_pow_mod5_ne_zero m h5.symm

lemma p_iff_q_of_zero_mem {k : ℕ} (hz : 0 ∈ Nat.digits 10 (2 ^ k)) :
    OMA.S_oeis_a402181.P k ↔ OMA.S_oeis_a402181.Q k := by
  have hp0 : (Nat.digits 10 (2 ^ k)).prod = 0 := List.prod_eq_zero hz
  unfold OMA.S_oeis_a402181.P OMA.S_oeis_a402181.Q OMA.S_oeis_a402181.cat
  rw [hp0]
  constructor
  · rintro ⟨m, hleft | hright⟩
    · rw [Nat.add_zero] at hleft
      exact False.elim (ten_pow_mul_ne_two_pow (le_max_left 1 _) hleft)
    · rw [Nat.zero_mul, Nat.zero_add] at hright
      exact ⟨m, hright⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, Or.inr (by rw [Nat.zero_mul, Nat.zero_add]; exact hm)⟩

lemma sInf_eq_of_least {S : Set ℕ} {a : ℕ} (ha : a ∈ S) (hle : ∀ x ∈ S, a ≤ x) :
    sInf S = a :=
  le_antisymm (Nat.sInf_le ha) (le_csInf ⟨a, ha⟩ hle)

lemma nth_zero_eq {p : ℕ → Prop} {a : ℕ} (ha : p a) (hmin : ∀ x < a, ¬ p x) :
    Nat.nth p 0 = a := by
  rw [Nat.nth_eq_sInf]
  apply sInf_eq_of_least
  · exact ⟨ha, by intro k hk; omega⟩
  · rintro x ⟨hx, -⟩
    by_contra hlt
    exact hmin x (by omega) hx

lemma nth_succ_eq {p : ℕ → Prop} {idx prev a : ℕ}
    (hprev : ∀ k ≤ idx, Nat.nth p k ≤ prev)
    (htop : Nat.nth p idx = prev)
    (ha : p a) (hgt : prev < a)
    (hgap : ∀ x, prev < x → x < a → ¬ p x) :
    Nat.nth p (idx + 1) = a := by
  rw [Nat.nth_eq_sInf]
  apply sInf_eq_of_least
  · refine ⟨ha, ?_⟩
    intro k hk
    have hle := hprev k (by omega)
    omega
  · rintro x ⟨hx, hall⟩
    have hpx : prev < x := by
      have := hall idx (by omega)
      omega
    by_contra hlt
    exact hgap x hpx (by omega) hx

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402181.main := by
  intro h1 h2
  have hp86 : ∀ k ≤ 86, OMA.S_oeis_a402181.P k ↔ (k = 6 ∨ k = 85) := h1.1
  have hq86 : ∀ k ≤ 86, OMA.S_oeis_a402181.Q k ↔
      (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 9 ∨ k = 36 ∨ k = 85) := h1.2
  have hp_tail : ∀ x, 85 < x → (OMA.S_oeis_a402181.P x ↔ OMA.S_oeis_a402181.Q x) := by
    intro x hx
    by_cases hx86 : x = 86
    · subst hx86
      have hnp : ¬ OMA.S_oeis_a402181.P 86 := by rw [hp86 86 (by omega)]; omega
      have hnq : ¬ OMA.S_oeis_a402181.Q 86 := by rw [hq86 86 (by omega)]; omega
      tauto
    · exact p_iff_q_of_zero_mem (h2 x (by omega))
  have hp0 : Nat.nth OMA.S_oeis_a402181.P 0 = 6 := by
    apply nth_zero_eq ((hp86 6 (by omega)).mpr (Or.inl rfl))
    intro x hx; rw [hp86 x (by omega)]; omega
  have hp1 : Nat.nth OMA.S_oeis_a402181.P 1 = 85 := by
    apply nth_succ_eq (idx := 0) (prev := 6)
    · intro k hk; interval_cases k; omega
    · exact hp0
    · exact (hp86 85 (by omega)).mpr (Or.inr rfl)
    · omega
    · intro x h6 h85; rw [hp86 x (by omega)]; omega
  have hq0 : Nat.nth OMA.S_oeis_a402181.Q 0 = 0 := by
    apply nth_zero_eq ((hq86 0 (by omega)).mpr (Or.inl rfl))
    intro x hx; omega
  have hq1 : Nat.nth OMA.S_oeis_a402181.Q 1 = 1 := by
    apply nth_succ_eq (idx := 0) (prev := 0)
    · intro k hk; interval_cases k; omega
    · exact hq0
    · exact (hq86 1 (by omega)).mpr (by omega)
    · omega
    · intro x h0 h1; omega
  have hq2 : Nat.nth OMA.S_oeis_a402181.Q 2 = 2 := by
    apply nth_succ_eq (idx := 1) (prev := 1)
    · intro k hk; interval_cases k <;> omega
    · exact hq1
    · exact (hq86 2 (by omega)).mpr (by omega)
    · omega
    · intro x h1x h2x; omega
  have hq3 : Nat.nth OMA.S_oeis_a402181.Q 3 = 3 := by
    apply nth_succ_eq (idx := 2) (prev := 2)
    · intro k hk; interval_cases k <;> omega
    · exact hq2
    · exact (hq86 3 (by omega)).mpr (by omega)
    · omega
    · intro x h2x h3x; omega
  have hq4 : Nat.nth OMA.S_oeis_a402181.Q 4 = 9 := by
    apply nth_succ_eq (idx := 3) (prev := 3)
    · intro k hk; interval_cases k <;> omega
    · exact hq3
    · exact (hq86 9 (by omega)).mpr (by omega)
    · omega
    · intro x h3x h9x; rw [hq86 x (by omega)]; omega
  have hq5 : Nat.nth OMA.S_oeis_a402181.Q 5 = 36 := by
    apply nth_succ_eq (idx := 4) (prev := 9)
    · intro k hk; interval_cases k <;> omega
    · exact hq4
    · exact (hq86 36 (by omega)).mpr (by omega)
    · omega
    · intro x h9x h36x; rw [hq86 x (by omega)]; omega
  have hq6 : Nat.nth OMA.S_oeis_a402181.Q 6 = 85 := by
    apply nth_succ_eq (idx := 5) (prev := 36)
    · intro k hk; interval_cases k <;> omega
    · exact hq5
    · exact (hq86 85 (by omega)).mpr (by omega)
    · omega
    · intro x h36x h85x; rw [hq86 x (by omega)]; omega
  have hshift : ∀ i : ℕ, Nat.nth OMA.S_oeis_a402181.P (1 + i) = Nat.nth OMA.S_oeis_a402181.Q (6 + i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero => simpa using hp1.trans hq6.symm
      | succ j =>
        rw [Nat.nth_eq_sInf, Nat.nth_eq_sInf]
        congr 1
        ext x
        constructor
        · rintro ⟨hpx, hallP⟩
          have hx85 : 85 < x := by have := hallP 1 (by omega); omega
          refine ⟨(hp_tail x hx85).mp hpx, ?_⟩
          intro k hk
          by_cases hk6 : k ≤ 6
          · interval_cases k <;> omega
          · have hkj : k - 6 < j + 1 := by omega
            have heq := ih (k - 6) hkj
            have hp_lt := hallP (1 + (k - 6)) (by omega)
            have hk_eq : 6 + (k - 6) = k := by omega
            rw [hk_eq] at heq
            omega
        · rintro ⟨hqx, hallQ⟩
          have hx85 : 85 < x := by have := hallQ 6 (by omega); omega
          refine ⟨(hp_tail x hx85).mpr hqx, ?_⟩
          intro k hk
          by_cases hk1 : k ≤ 1
          · interval_cases k <;> omega
          · have hkj : k - 1 < j + 1 := by omega
            have heq := ih (k - 1) hkj
            have hq_lt := hallQ (6 + (k - 1)) (by omega)
            have hk_eq : 1 + (k - 1) = k := by omega
            rw [hk_eq] at heq
            omega
  intro n hn
  have heq := hshift (n - 2)
  have h1n : 1 + (n - 2) = n - 1 := by omega
  have h6n : 6 + (n - 2) = n + 4 := by omega
  rw [h1n, h6n] at heq
  exact heq

end OMA.R_oeis_a402181_R1
