import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H3.R2
-- Credit: @aribradshaw
-- The counted primes are odd, so each lies in one residue class modulo 8,
-- and that class fixes the 2-valuation of p - 1.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R2

def H1 : Prop :=

  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ q ∣ 1+p)).Nonempty ∧
        (¬ p ∣ 2^a+1) ∧ (¬ p ∣ ∏ v ∈ c.primeFactors, (1+v^c.factorization v)) ∧
        (∃ t ∈ S, p < t ∧ p ∣ 1+t) ∧ (∀ r ∈ T, ¬ r ∣ 1+p) ∧ p % 8 = 1 ∧ 3 ≤ padicValNat 2 (p - 1))).card ≤ B

def H2 : Prop :=

  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ q ∣ 1+p)).Nonempty ∧
        (¬ p ∣ 2^a+1) ∧ (¬ p ∣ ∏ v ∈ c.primeFactors, (1+v^c.factorization v)) ∧
        (∃ t ∈ S, p < t ∧ p ∣ 1+t) ∧ (∀ r ∈ T, ¬ r ∣ 1+p) ∧ p % 8 = 3 ∧ padicValNat 2 (p - 1) = 1)).card ≤ B

def H3 : Prop :=

  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ q ∣ 1+p)).Nonempty ∧
        (¬ p ∣ 2^a+1) ∧ (¬ p ∣ ∏ v ∈ c.primeFactors, (1+v^c.factorization v)) ∧
        (∃ t ∈ S, p < t ∧ p ∣ 1+t) ∧ (∀ r ∈ T, ¬ r ∣ 1+p) ∧ p % 8 = 5 ∧ padicValNat 2 (p - 1) = 2)).card ≤ B

def H4 : Prop :=

  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ q ∣ 1+p)).Nonempty ∧
        (¬ p ∣ 2^a+1) ∧ (¬ p ∣ ∏ v ∈ c.primeFactors, (1+v^c.factorization v)) ∧
        (∃ t ∈ S, p < t ∧ p ∣ 1+t) ∧ (∀ r ∈ T, ¬ r ∣ 1+p) ∧ p % 8 = 7 ∧ padicValNat 2 (p - 1) = 1)).card ≤ B

lemma odd_prime_mod_eight {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hlt : p % 8 < 8 := Nat.mod_lt p (by decide)
  have h2 : p % 2 = (p % 8) % 2 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 8)).symm
  have hone : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hodd
  omega

lemma v2_window {n k : ℕ} (hn : n ≠ 0) (hdvd : 2 ^ k ∣ n) (hnot : ¬ 2 ^ (k + 1) ∣ n) :
    padicValNat 2 n = k := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : k ≤ padicValNat 2 n := (padicValNat_dvd_iff_le hn).mp hdvd
  have hlt : padicValNat 2 n < k + 1 := by
    by_contra hge
    exact hnot ((padicValNat_dvd_iff_le hn).mpr (by omega))
  omega

lemma v2_one_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 1) :
    3 ≤ padicValNat 2 (p - 1) := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  have h8 : 2 ^ 3 ∣ p - 1 := by omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le hn).mp h8

lemma v2_three_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 3) :
    padicValNat 2 (p - 1) = 1 := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  exact v2_window hn (by omega) (by omega)

lemma v2_five_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 5) :
    padicValNat 2 (p - 1) = 2 := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  exact v2_window hn (by omega) (by omega)

lemma v2_seven_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 7) :
    padicValNat 2 (p - 1) = 1 := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  exact v2_window hn (by omega) (by omega)

lemma card_le_four {V A B C D : Finset ℕ} {a b c d : ℕ}
    (hcov : V ⊆ A ∪ (B ∪ (C ∪ D)))
    (ha : A.card ≤ a) (hb : B.card ≤ b) (hc : C.card ≤ c) (hd : D.card ≤ d) :
    V.card ≤ a + b + c + d := by
  have c1 := Finset.card_le_card hcov
  have c2 := Finset.card_union_le A (B ∪ (C ∪ D))
  have c3 := Finset.card_union_le B (C ∪ D)
  have c4 := Finset.card_union_le C D
  omega


theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1.H3 := by
  intro h1 h2 h3 h4
  intro c hc hpow
  obtain ⟨T1, B1, hT1, hB1⟩ := h1 c hc hpow
  obtain ⟨T2, B2, hT2, hB2⟩ := h2 c hc hpow
  obtain ⟨T3, B3, hT3, hB3⟩ := h3 c hc hpow
  obtain ⟨T4, B4, hT4, hB4⟩ := h4 c hc hpow
  refine ⟨T1 ∪ (T2 ∪ (T3 ∪ T4)), B1 + B2 + B3 + B4, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with h | hr
    · exact hT1 r h
    rcases Finset.mem_union.mp hr with h | hr
    · exact hT2 r h
    rcases Finset.mem_union.mp hr with h | h
    · exact hT3 r h
    · exact hT4 r h
  · intro a S
    intro b u
    intro ha hsc hrange hprime hbal
    have h1c := hB1 a S ha hsc hrange hprime hbal
    have h2c := hB2 a S ha hsc hrange hprime hbal
    have h3c := hB3 a S ha hsc hrange hprime hbal
    have h4c := hB4 a S ha hsc hrange hprime hbal
    let core := ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v)
    let base (T : Finset ℕ) (p : ℕ) : Prop :=
      (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
        (¬ p ∣ 2 ^ a + 1) ∧ (¬ p ∣ core) ∧
        (∃ t ∈ S, p < t ∧ p ∣ 1 + t) ∧ ∀ r ∈ T, ¬ r ∣ 1 + p
    let V := S.filter (fun p => base (T1 ∪ (T2 ∪ (T3 ∪ T4))) p)
    let V1 := S.filter (fun p =>
      (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
        ¬ p ∣ 2 ^ a + 1 ∧ ¬ p ∣ ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v) ∧
        (∃ t ∈ S, p < t ∧ p ∣ 1 + t) ∧ (∀ r ∈ T1, ¬ r ∣ 1 + p) ∧
        p % 8 = 1 ∧ 3 ≤ padicValNat 2 (p - 1))
    let V2 := S.filter (fun p =>
      (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
        ¬ p ∣ 2 ^ a + 1 ∧ ¬ p ∣ ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v) ∧
        (∃ t ∈ S, p < t ∧ p ∣ 1 + t) ∧ (∀ r ∈ T2, ¬ r ∣ 1 + p) ∧
        p % 8 = 3 ∧ padicValNat 2 (p - 1) = 1)
    let V3 := S.filter (fun p =>
      (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
        ¬ p ∣ 2 ^ a + 1 ∧ ¬ p ∣ ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v) ∧
        (∃ t ∈ S, p < t ∧ p ∣ 1 + t) ∧ (∀ r ∈ T3, ¬ r ∣ 1 + p) ∧
        p % 8 = 5 ∧ padicValNat 2 (p - 1) = 2)
    let V4 := S.filter (fun p =>
      (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
        ¬ p ∣ 2 ^ a + 1 ∧ ¬ p ∣ ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v) ∧
        (∃ t ∈ S, p < t ∧ p ∣ 1 + t) ∧ (∀ r ∈ T4, ¬ r ∣ 1 + p) ∧
        p % 8 = 7 ∧ padicValNat 2 (p - 1) = 1)
    have hsub : V ⊆ V1 ∪ (V2 ∪ (V3 ∪ V4)) := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hcond := (Finset.mem_filter.mp hp).2
      have hpP : p.Prime := (hprime p hpS).1
      have hp2 : p ≠ 2 := by
        intro h2
        have hdv : 2 ∣ b := (dvd_pow (dvd_refl 2) (by omega : a ≠ 0)).mul_right c
        exact (hprime p hpS).2 (by rwa [h2])
      have hforbid (T : Finset ℕ)
          (hmem : ∀ r ∈ T, r ∈ T1 ∪ (T2 ∪ (T3 ∪ T4))) :
          ∀ r ∈ T, ¬ r ∣ 1 + p := fun r hr => hcond.2.2.2.2 r (hmem r hr)
      rcases odd_prime_mod_eight hpP hp2 with h | h | h | h
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hpS, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1,
          hforbid T1 (fun r hr => Finset.mem_union_left _ hr), h, v2_one_mod_eight hpP h⟩
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hpS, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1,
          hforbid T2 (fun r hr => Finset.mem_union_right _ (Finset.mem_union_left _ hr)),
          h, v2_three_mod_eight hpP h⟩
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hpS, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1,
          hforbid T3 (fun r hr => Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_left _ hr))),
          h, v2_five_mod_eight hpP h⟩
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hpS, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1,
          hforbid T4 (fun r hr => Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ hr))),
          h, v2_seven_mod_eight hpP h⟩
    have h1c' : V1.card ≤ B1 := by simpa [V1] using h1c
    have h2c' : V2.card ≤ B2 := by simpa [V2] using h2c
    have h3c' : V3.card ≤ B3 := by simpa [V3] using h3c
    have h4c' : V4.card ≤ B4 := by simpa [V4] using h4c
    exact card_le_four hsub h1c' h2c' h3c' h4c'

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R2
