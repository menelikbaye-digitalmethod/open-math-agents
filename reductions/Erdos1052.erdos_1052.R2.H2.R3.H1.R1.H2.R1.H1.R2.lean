import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H1.R2

Credit: @cipherianable

Orthogonal seed-vs-internal decomposition of pure binary-branching shifts (complementary to the
2-adic valuation split in R1):

Let `B = S.filter (fun p => ∃ r ∈ S, ∃ r' ∈ S, r < r' ∧ ordCompl[2] (1 + p) = r * r')`.
1. By `unique_shift_parent`, each of `3` and `5` divides `1 + p` for at most one `p ∈ S`.
   Hence at most `2` vertices `p ∈ B` have `r ∈ {3, 5}`; every remaining vertex `p ∈ B` has
   `7 ≤ r < r'` (forcing `p % 3 = 1`, since `3 ∣ 1 + p` would force `3 ∣ ordCompl[2] (1 + p) = r * r'`).
2. From `u * ∏ q ∈ S, (1 + q) = (2 * b) * ∏ q ∈ S, q`, every prime `p ∈ S` divides either `u`
   or `1 + q` for some `q ∈ S`.
3. This cleanly splits the uniform bound on `B.card` into:
   - `H1`: seed-dividing pure binary shifts (`p ∣ u`, `p % 3 = 1`, `7 ≤ r < r'`),
   - `H2`: internal pure binary shifts (`∃ q ∈ S, p ∣ 1 + q`, `p % 3 = 1`, `7 ≤ r < r'`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1 (unique_shift_parent)

private theorem card_filter_dvd_le_one {a c r : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hrS : r ∈ S) :
    (S.filter (fun p => r ∣ 1 + p)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro p₁ hp₁ p₂ hp₂
  obtain ⟨h1S, h1d⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨h2S, h2d⟩ := Finset.mem_filter.mp hp₂
  exact unique_shift_parent ha hc hp hbal hrS h1S h2S h1d h2d

private theorem prime_dvd_u_or_shift {b u p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hpS : p ∈ S)
    (hbal : u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q)) :
    p ∣ u ∨ ∃ q ∈ S, p ∣ 1 + q := by
  have hdvd : p ∣ u * (∏ q ∈ S, (1 + q)) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q) hpS) (2 * b)
  rcases hp.dvd_mul.mp hdvd with hpu | hprod
  · exact Or.inl hpu
  · exact Or.inr ((hp.prime.dvd_finsetProd_iff _).mp hprod)

private theorem binary_shift_mod3_and_ge7 {p r r' : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2)
    (hr' : r'.Prime) (hrr' : r < r')
    (hord : ordCompl[2] (1 + p) = r * r') (hr3 : r ≠ 3) (hr5 : r ≠ 5) :
    7 ≤ r ∧ p % 3 = 1 := by
  have hr7 : 7 ≤ r := by
    have h2le := hr.two_le
    have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
    omega
  have hp3 : p % 3 = 1 := by
    have hnd3 : ¬ 3 ∣ 1 + p := by
      intro h3d
      have h3ord : 3 ∣ ordCompl[2] (1 + p) := Nat.dvd_ordCompl_of_dvd_not_dvd h3d (by decide)
      rw [hord] at h3ord
      rcases Nat.prime_three.dvd_mul.mp h3ord with h3r | h3r'
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h3r
        omega
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr').mp h3r'
        omega
    have hpne3 : p ≠ 3 := by
      rintro rfl
      have hle : ordCompl[2] (1 + 3) ≤ 4 := Nat.div_le_self 4 _
      rw [hord] at hle
      nlinarith
    have hndp : ¬ 3 ∣ p := fun h => hpne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    omega
  exact ⟨hr7, hp3⟩

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 3 = 1 ∧ p ∣ u ∧
        ∃ r ∈ S, ∃ r' ∈ S, 7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r')).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 3 = 1 ∧ (∃ q ∈ S, p ∣ 1 + q) ∧
        ∃ r ∈ S, ∃ r' ∈ S, 7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r')).card ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨K1, hK1⟩ := h1 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  refine ⟨K1 + K2 + 2, ?_⟩
  intro a S b u ha hScard hSsub hSp hbal
  classical
  let B := S.filter (fun p => ∃ r ∈ S, ∃ r' ∈ S, r < r' ∧ ordCompl[2] (1 + p) = r * r')
  let B1 := S.filter (fun p => p % 3 = 1 ∧ p ∣ u ∧
    ∃ r ∈ S, ∃ r' ∈ S, 7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r')
  let B2 := S.filter (fun p => p % 3 = 1 ∧ (∃ q ∈ S, p ∣ 1 + q) ∧
    ∃ r ∈ S, ∃ r' ∈ S, 7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r')
  let E3 : Finset ℕ := if 3 ∈ S then S.filter (fun p => 3 ∣ 1 + p) else ∅
  let E5 : Finset ℕ := if 5 ∈ S then S.filter (fun p => 5 ∣ 1 + p) else ∅
  have hB1 : B1.card ≤ K1 := hK1 a S ha hScard hSsub hSp hbal
  have hB2 : B2.card ≤ K2 := hK2 a S ha hScard hSsub hSp hbal
  have hE3 : E3.card ≤ 1 := by
    dsimp [E3]
    split_ifs with h3S
    · exact card_filter_dvd_le_one (by omega) hc hSp hbal h3S
    · simp
  have hE5 : E5.card ≤ 1 := by
    dsimp [E5]
    split_ifs with h5S
    · exact card_filter_dvd_le_one (by omega) hc hSp hbal h5S
    · simp
  have hcover : B ⊆ (B1 ∪ B2) ∪ (E3 ∪ E5) := by
    intro p hpB
    obtain ⟨hpS, r, hrS, r', hr'S, hrr', hord⟩ := Finset.mem_filter.mp hpB
    have hne2 : ∀ x ∈ S, x ≠ 2 := fun x hx h2 =>
      (hSp x hx).2 (h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    by_cases hr3 : r = 3
    · subst hr3
      have h3d : 3 ∣ 1 + p := by
        have h1 : 3 ∣ ordCompl[2] (1 + p) := hord ▸ dvd_mul_right 3 r'
        exact h1.trans (Nat.ordCompl_dvd (1 + p) 2)
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (by
        simp [E3, hrS, hpS, h3d]))
    · by_cases hr5 : r = 5
      · subst hr5
        have h5d : 5 ∣ 1 + p := by
          have h1 : 5 ∣ ordCompl[2] (1 + p) := hord ▸ dvd_mul_right 5 r'
          exact h1.trans (Nat.ordCompl_dvd (1 + p) 2)
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (by
          simp [E5, hrS, hpS, h5d]))
      · obtain ⟨hr7, hp3⟩ := binary_shift_mod3_and_ge7 (hSp p hpS).1 (hne2 p hpS)
          (hSp r hrS).1 (hne2 r hrS) (hSp r' hr'S).1 hrr' hord hr3 hr5
        rcases prime_dvd_u_or_shift (hSp p hpS).1 hpS hbal with hpu | hshift
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hpS, hp3, hpu, r, hrS, r', hr'S, hr7, hrr', hord⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hpS, hp3, hshift, r, hrS, r', hr'S, hr7, hrr', hord⟩))
  have hc1 := Finset.card_le_card hcover
  have hc2 := Finset.card_union_le (B1 ∪ B2) (E3 ∪ E5)
  have hc3 := Finset.card_union_le B1 B2
  have hc4 := Finset.card_union_le E3 E5
  change B.card ≤ K1 + K2 + 2
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2
