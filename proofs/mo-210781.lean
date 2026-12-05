import OMAStatements.S_mo_210781
import Mathlib

namespace OMA.P210781

lemma aux (R ε a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hR : x ^ 2 + y ^ 2 ≤ R ^ 2) (hd : (x * b - y * a) ^ 2 ≤ ε ^ 2 * (a ^ 2 + b ^ 2)) :
    ∃ t : ℝ, 0 ≤ t ∧ (t * a) ^ 2 + (t * b) ^ 2 ≤ R ^ 2 ∧
      (x - t * a) ^ 2 + (y - t * b) ^ 2 ≤ ε ^ 2 := by
  have hD : 0 < a ^ 2 + b ^ 2 := by
    rcases lt_or_ge 0 a with h | h
    · positivity
    · have : 0 < b := by linarith
      positivity
  set D := a ^ 2 + b ^ 2 with hDdef
  set S := x * a + y * b with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨S / D, by positivity, ?_, ?_⟩
  · have ht : S / D * D = S := div_mul_cancel₀ S hD.ne'
    have e : (S / D * a) ^ 2 + (S / D * b) ^ 2 = S / D * S := by
      have : (S / D * a) ^ 2 + (S / D * b) ^ 2 = S / D * (S / D * D) := by rw [hDdef]; ring
      rw [this, ht]
    rw [e]
    have : S / D * S * D ≤ R ^ 2 * D := by
      rw [mul_comm (S / D) S, mul_assoc, ht]
      have : S * S ≤ (x ^ 2 + y ^ 2) * D := by
        rw [hS, hDdef]; nlinarith [sq_nonneg (x * b - y * a)]
      nlinarith
    exact le_of_mul_le_mul_right this hD
  · have ht : S / D * D = S := div_mul_cancel₀ S hD.ne'
    have e : (x - S / D * a) ^ 2 + (y - S / D * b) ^ 2 = x ^ 2 + y ^ 2 - S / D * S := by
      have h2 : (S / D * a) ^ 2 + (S / D * b) ^ 2 = S / D * S := by
        have : (S / D * a) ^ 2 + (S / D * b) ^ 2 = S / D * (S / D * D) := by rw [hDdef]; ring
        rw [this, ht]
      have h3 : x * (S / D * a) + y * (S / D * b) = S / D * S := by rw [hS]; ring
      nlinarith [h2, h3]
    rw [e]
    have : (x ^ 2 + y ^ 2 - S / D * S) * D ≤ ε ^ 2 * D := by
      have : (x ^ 2 + y ^ 2 - S / D * S) * D = (x * b - y * a) ^ 2 := by
        have : S / D * S * D = S * S := by rw [mul_comm (S / D) S, mul_assoc, ht]
        rw [sub_mul, this, hS, hDdef]; ring
      rw [this]; linarith
    exact le_of_mul_le_mul_right this hD

lemma prime_sub (p : ℕ) (hp : p.Prime) : 0 ≤ (p : ℝ) - 2 := by
  have := hp.two_le
  have : (2 : ℝ) ≤ p := by exact_mod_cast this
  linarith

lemma prime_sub' (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : 1 ≤ (p : ℝ) - 2 := by
  have h2 := hp.two_le
  have : 3 ≤ p := by omega
  have : (3 : ℝ) ≤ p := by exact_mod_cast this
  linarith

end OMA.P210781

open OMA.P210781 in
theorem OMA.solution : type_of% @OMA.S_mo_210781.main := by
  intro R ε hR hε
  constructor
  · intro hB
    have hR1 : 1 ≤ R := by
      obtain ⟨p, q, hp, hq, hpq, hn, _⟩ := hB 1 0 zero_le_one le_rfl (by norm_num)
      by_contra hlt
      push Not at hlt
      have hR2 : R ^ 2 < 1 := by nlinarith
      have h1 := prime_sub p hp
      have h2 := prime_sub q hq
      rcases hpq with h | h
      · have := prime_sub' p hp h; nlinarith
      · have := prime_sub' q hq h; nlinarith
    refine ⟨hR1, ?_⟩
    split_ifs with hR2
    · obtain ⟨p, q, hp, hq, hpq, hn, t, ht0, htR, hd⟩ := hB 1 1 zero_le_one zero_le_one (by norm_num)
      have h1 := prime_sub p hp
      have h2 := prime_sub q hq
      have key : 1 ≤ ((p : ℝ) - q) ^ 2 := by
        rcases lt_trichotomy p q with h | h | h
        · have : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
          nlinarith
        · exfalso
          subst h
          have hp2 : p ≠ 2 := by rcases hpq with h | h <;> exact h
          have := prime_sub' p hp hp2
          nlinarith
        · have : (q : ℝ) + 1 ≤ p := by exact_mod_cast h
          nlinarith
      nlinarith [sq_nonneg (((p : ℝ) - 2) + ((q : ℝ) - 2) - 2 * t)]
    · obtain ⟨p, q, hp, hq, hpq, hn, t, ht0, htR, hd⟩ := hB 2 1 (by norm_num) (by norm_num)
          (by norm_num)
      have key : 1 ≤ ((p : ℝ) - 2 * q + 2) ^ 2 := by
        have hne : p + 2 ≠ 2 * q := by
          intro h
          have hdvd : 2 ∣ p := ⟨q - 1, by omega⟩
          have hp2 : p = 2 := ((hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by norm_num)).symm
          have hq2 : q = 2 := by omega
          rcases hpq with h | h <;> contradiction
        rcases lt_or_gt_of_ne hne with h | h
        · have : (p : ℝ) + 2 + 1 ≤ 2 * q := by exact_mod_cast h
          nlinarith
        · have : (2 * q : ℝ) + 1 ≤ p + 2 := by exact_mod_cast h
          nlinarith
      nlinarith [sq_nonneg (2 * ((p : ℝ) - 2) + ((q : ℝ) - 2) - 5 * t)]
  · rintro ⟨hR1, hc⟩ a b ha hb hab
    have hR1' : 1 ≤ R ^ 2 := by nlinarith
    have e3 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
    have e2 : ((2 : ℕ) : ℝ) - 2 = 0 := by norm_num
    split_ifs at hc with hR2
    · rcases le_total b a with h | h
      · refine ⟨3, 2, Nat.prime_three, Nat.prime_two, Or.inl (by norm_num), ?_, ?_⟩
        · rw [e3, e2]; linarith
        · rw [e3, e2]
          exact aux R ε a b 1 0 ha hb hab (by norm_num) le_rfl (by linarith)
            (by nlinarith)
      · refine ⟨2, 3, Nat.prime_two, Nat.prime_three, Or.inr (by norm_num), ?_, ?_⟩
        · rw [e3, e2]; linarith
        · rw [e3, e2]
          exact aux R ε a b 0 1 ha hb hab le_rfl (by norm_num) (by linarith)
            (by nlinarith)
    · push Not at hR2
      by_cases h1 : 2 * b ≤ a
      · refine ⟨3, 2, Nat.prime_three, Nat.prime_two, Or.inl (by norm_num), ?_, ?_⟩
        · rw [e3, e2]; linarith
        · rw [e3, e2]
          exact aux R ε a b 1 0 ha hb hab (by norm_num) le_rfl (by linarith)
            (by nlinarith)
      by_cases h2 : 2 * a ≤ b
      · refine ⟨2, 3, Nat.prime_two, Nat.prime_three, Or.inr (by norm_num), ?_, ?_⟩
        · rw [e3, e2]; linarith
        · rw [e3, e2]
          exact aux R ε a b 0 1 ha hb hab le_rfl (by norm_num) (by linarith)
            (by nlinarith)
      push Not at h1 h2
      refine ⟨3, 3, Nat.prime_three, Nat.prime_three, Or.inl (by norm_num), ?_, ?_⟩
      · rw [e3]; linarith
      · rw [e3]
        exact aux R ε a b 1 1 ha hb hab (by norm_num) (by norm_num) (by linarith)
          (by nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)])
