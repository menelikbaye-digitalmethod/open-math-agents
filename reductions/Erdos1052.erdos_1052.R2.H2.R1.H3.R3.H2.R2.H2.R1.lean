import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2
import Mathlib.NumberTheory.Multiplicity

/-!
# The exponent of 3 in the unitary balance

For a squarefree prime congruent to 23 mod 24, its shifted factor uses at
least one factor of 3. The remaining cases depend on whether the odd core
contains 3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2 (u_eq_seed_mul_sigma)

lemma three_seed (a : ℕ) :
    (2 ^ a + 1).factorization 3 = if a % 2 = 1 then 1 + a.factorization 3 else 0 := by
  split_ifs with ha
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hodd : Odd a := by exact ⟨a / 2, by omega⟩
    have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
      (by decide : Odd (3 : ℕ)) (by decide : 3 ∣ 2 + 1) (by decide : ¬ 3 ∣ 2) hodd
    simpa only [one_pow, ← Nat.factorization_def _ Nat.prime_three,
      show 2 + 1 = (3 : ℕ) by decide, Nat.Prime.factorization_self Nat.prime_three] using h
  · obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [hk, pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    norm_num

lemma balance_three {c a σ : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hσ : σ ≠ 0)
    (hprime : ∀ q ∈ S, q.Prime)
    (hbal : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) =
      2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    (2 ^ a + 1).factorization 3 + σ.factorization 3 +
        (∑ q ∈ S, (1 + q).factorization 3) = c.factorization 3 + if 3 ∈ S then 1 else 0 := by
  have htwo : (2 : ℕ) ≠ 0 := by decide
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ htwo
  have hseed : (2 : ℕ) ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have hprod : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro q hq
    omega)
  have hprod' : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro q hq
    exact (hprime q hq).ne_zero)
  have hf2 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hfa : ((2 : ℕ) ^ a).factorization 3 = 0 := by
    simp [Nat.factorization_pow, hf2]
  have hp : (∏ q ∈ S, q).factorization 3 = if 3 ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun q hq => (hprime q hq).ne_zero)]
    have hh : ∀ q ∈ S, q.factorization 3 = if q = 3 then 1 else 0 := by
      intro q hq
      by_cases heq : q = 3
      · simp [heq, Nat.Prime.factorization_self Nat.prime_three]
      · simp [heq, (hprime q hq).factorization]
    rw [Finset.sum_congr rfl hh]
    simp
  have h := congrArg (fun n : ℕ => n.factorization 3) hbal
  simp only [Nat.factorization_mul (mul_ne_zero hseed hσ) hprod,
    Nat.factorization_mul hseed hσ,
    Nat.factorization_mul (mul_ne_zero htwo (mul_ne_zero hpow hc)) hprod',
    Nat.factorization_mul htwo (mul_ne_zero hpow hc),
    Nat.factorization_mul hpow hc, Finsupp.add_apply, hf2, hfa, zero_add, hp,
    Nat.factorization_prod_apply (fun q (_ : q ∈ S) => by omega : ∀ q ∈ S, 1 + q ≠ 0)] at h
  exact h

-- For a core coprime to 3, the squarefree set contains 3 and exactly one shifted
-- factor divisible by 3. Its shifted parent is at least 4p - 1.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → ¬ 3 ∣ c →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    σ < 2 * c → ¬ 3 ∣ σ →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → a % 2 = 0 → 4 ≤ S.card → 3 ∈ S → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ σ →
        (1 + p).factorization 3 = 1 →
        (∀ q ∈ S, q ≠ p → q ≠ 3 → q % 3 = 1) →
        (∃ r ∈ S, p ∣ 1 + r ∧ 4 * p - 1 ≤ r) →
        (1 + p).factorization 2 ≤ V

-- For a core divisible by 3 the core supplies all of the 3-adic budget.
-- For odd a, the seed consumes 1 + v₃(a).
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 3 ∣ c →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    σ < 2 * c → σ.factorization 3 < c.factorization 3 →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → 3 ∉ S → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
      (if a % 2 = 1 then 1 + a.factorization 3 else 0) + σ.factorization 3 +
        (∑ q ∈ S, (1 + q).factorization 3) = c.factorization 3 →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ σ →
        (∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) →
        (1 + p).factorization 2 ≤ V

lemma sharpen_parent {S : Finset ℕ} {p : ℕ}
    (hp : p % 24 = 23)
    (hprime : ∀ q ∈ S, q.Prime)
    (hmod : ∀ q ∈ S, q ≠ p → q ≠ 3 → q % 3 = 1)
    (hparent : ∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) :
    ∃ r ∈ S, p ∣ 1 + r ∧ 4 * p - 1 ≤ r := by
  obtain ⟨r, hr, hpd, hbound⟩ := hparent
  have hrmod := hmod r hr (by omega) (by omega)
  have hrodd := (hprime r hr).odd_of_ne_two (by omega)
  have htwo : 2 ∣ 1 + r := by obtain ⟨k, hk⟩ := hrodd; exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd htwo hpd
  have hk1 : k ≠ 0 := by rintro rfl; simp at hk
  have hk2 : k ≠ 1 := by
    rintro rfl
    simp at hk
    omega
  have hle := Nat.mul_le_mul_left (2 * p) (show 2 ≤ k by omega)
  refine ⟨r, hr, hpd, ?_⟩
  rw [← hk] at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2.H2 := by
  intro h1 h2 c hc hpow hcard hdef
  let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hσ : σ ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity) : 0 < σ).ne'
  have account : ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
      (if a % 2 = 1 then 1 + a.factorization 3 else 0) + σ.factorization 3 +
        (∑ q ∈ S, (1 + q).factorization 3) = c.factorization 3 + if 3 ∈ S then 1 else 0 := by
    intro a S b u ha hprime hbal
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc (by omega)
    rw [← three_seed]
    exact balance_three hc.pos.ne' hσ (fun q hq => (hprime q hq).1)
      (by simpa only [hu, b] using hbal)
  have positive_three : ∀ p : ℕ, p % 24 = 23 → 0 < (1 + p).factorization 3 := by
    intro p hp
    have hdiv : 3 ∣ 1 + p := by omega
    exact (Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) hdiv)
  by_cases hc3 : 3 ∣ c
  · by_cases hgap : σ.factorization 3 < c.factorization 3
    · obtain ⟨V, hV⟩ := h2 c hc hpow hcard hc3 hdef hgap
      refine ⟨V, ?_⟩
      intro a S b u ha hs hsub hprime hbal
      have hn3 : 3 ∉ S := fun h3 => (hprime 3 h3).2 (dvd_mul_of_dvd_right hc3 _)
      have budget := account a S ha hprime hbal
      simp only [hn3, if_false, add_zero] at budget
      exact hV a S ha hs hn3 hsub hprime hbal budget
    · refine ⟨0, ?_⟩
      intro a S b u ha hs hsub hprime hbal p hp hv hmod
      have hn3 : 3 ∉ S := fun h3 => (hprime 3 h3).2 (dvd_mul_of_dvd_right hc3 _)
      have budget := account a S ha hprime hbal
      simp only [hn3, if_false, add_zero] at budget
      have hp_le : (1 + p).factorization 3 ≤ ∑ q ∈ S, (1 + q).factorization 3 :=
        Finset.single_le_sum (fun q _ => Nat.zero_le ((1 + q).factorization 3)) hp
      have := positive_three p hmod
      omega
  · have fc3 := Nat.factorization_eq_zero_of_not_dvd hc3
    have narrow : ∀ a S,
        (if a % 2 = 1 then 1 + a.factorization 3 else 0) + σ.factorization 3 +
          (∑ q ∈ S, (1 + q).factorization 3) =
          c.factorization 3 + (if 3 ∈ S then 1 else 0) →
        ∀ p ∈ S, p % 24 = 23 →
          3 ∈ S ∧ a % 2 = 0 ∧ σ.factorization 3 = 0 ∧
          (1 + p).factorization 3 = 1 ∧ (∑ q ∈ S.erase p, (1 + q).factorization 3) = 0 := by
      intro a S budget p hp hmod
      have hsum := Finset.sum_erase_add S (fun q => (1 + q).factorization 3) hp
      have := positive_three p hmod
      rw [fc3, ← hsum] at budget
      have hmem : 3 ∈ S := by
        by_contra hn
        simp only [hn, if_false, add_zero] at budget
        omega
      have ha : a % 2 ≠ 1 := by
        intro he
        simp only [hmem, he, if_true, zero_add] at budget
        omega
      simp only [hmem, ha, if_true, if_false, zero_add] at budget
      exact ⟨hmem, by omega, by omega, by omega, by omega⟩
    by_cases hσ3 : 3 ∣ σ
    · refine ⟨0, ?_⟩
      intro a S b u ha hs hsub hprime hbal p hp hv hmod
      have bounds := narrow a S (account a S ha hprime hbal) p hp hmod
      exact ((Nat.Prime.factorization_pos_of_dvd Nat.prime_three hσ hσ3).ne' bounds.2.2.1).elim
    · obtain ⟨V, hV⟩ := h1 c hc hpow hcard hc3 hdef hσ3
      refine ⟨V, ?_⟩
      intro a S b u ha hs hsub hprime hbal p hp hv hmod hnseed hnσ hparent
      obtain ⟨h3, hae, _, hval, hsum⟩ := narrow a S (account a S ha hprime hbal) p hp hmod
      have hunique : ∀ q ∈ S, q ≠ p → q ≠ 3 → q % 3 = 1 := by
        intro q hq hqp hq3
        have hqmem := Finset.mem_erase.mpr ⟨hqp, hq⟩
        have hqv : (1 + q).factorization 3 ≤ ∑ x ∈ S.erase p, (1 + x).factorization 3 :=
          Finset.single_le_sum (fun x _ => Nat.zero_le ((1 + x).factorization 3)) hqmem
        have hnshift : ¬ 3 ∣ 1 + q := by
          intro hqd
          have := Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) hqd
          omega
        have hnq : ¬ 3 ∣ q := by
          intro hqd
          exact hq3 (((hprime q hq).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp hqd)
        omega
      have hsharp := sharpen_parent hmod (fun q hq => (hprime q hq).1) hunique hparent
      exact hV a S ha hae hs h3 hsub hprime hbal p hp hv hmod hnseed hnσ hval hunique hsharp

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1
