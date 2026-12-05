import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R4.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R4.H2
-- Credit: @defahuman

/-!
# Injective high-jump shift paths and head-to-sink conservation (`R2.H2.R3.H2.R3.H1.R4.H2.R1`)

Let `d q = ordCompl[2] (1 + q)` and `T = {q ∈ S | d q ∈ S ∧ 32 ∣ 1 + q}`.
We prove three unconditional structural results from the balanced completion equation
`u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)` (`b = 2 ^ a * c`, `Odd c`):

1. `ordCompl_dvd_odd_rhs`: for every `r ∈ S`, `ordCompl[2] (1 + r) ∣ c * ∏ p ∈ S, p`.
2. `ordCompl_inj_on_S`: the shift map `d` is injective on `{q ∈ S | d q ∈ S}` because any collision
   `d q₁ = d q₂ = r ∈ S` (`q₁ ≠ q₂`) forces `r ^ 2 ∣ (1 + q₁) * (1 + q₂) ∣ (2 * b) * ∏ p ∈ S, p`,
   contradicting `¬ r ∣ b` and squarefreeness of `∏ p ∈ S, p`.
3. `heads_card_eq_sinks_card`: since `Heads = T \ T.image d` and `d` is injective on `T`,
   `Heads.card = (T.image d \ T).card`. Every terminal sink `r ∈ T.image d \ T` lies in `S`,
   has a high-jump predecessor `q ∈ S` (`32 ∣ 1 + q`, `d q = r`), and exits `T` either via
   low 2-adic valuation (`¬ 32 ∣ 1 + r`, `H1`) or by `32 ∣ 1 + r` with `d r ∉ S` and
   `d r ∣ c * ∏ p ∈ S, p` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4_H2_R1

open Finset
open scoped BigOperators Classical

lemma ordCompl_dvd_odd_rhs {c a r : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hrS : r ∈ S) :
    ordCompl[2] (1 + r) ∣ c * ∏ p ∈ S, p := by
  have hdvd1 : ordCompl[2] (1 + r) ∣ 1 + r := Nat.ordCompl_dvd (1 + r) 2
  have hdvd2 : 1 + r ∣ ∏ p ∈ S, (1 + p) := Finset.dvd_prod_of_mem (fun p => 1 + p) hrS
  have hdvd3 : ordCompl[2] (1 + r) ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact hdvd1.trans (hdvd2.trans (dvd_mul_left _ _))
  have hrhs : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
  rw [hrhs] at hdvd3
  have hnot2 : ¬ 2 ∣ ordCompl[2] (1 + r) :=
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + r ≠ 0)
  have hcop : Nat.Coprime (ordCompl[2] (1 + r)) (2 ^ (a + 1)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm.pow_right (a + 1)
  exact hcop.dvd_of_dvd_mul_left hdvd3

lemma ordCompl_inj_on_S {c a q₁ q₂ : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S)
    (hdS : ordCompl[2] (1 + q₁) ∈ S)
    (heq : ordCompl[2] (1 + q₁) = ordCompl[2] (1 + q₂)) :
    q₁ = q₂ := by
  by_contra hne
  set r := ordCompl[2] (1 + q₁)
  have hrP : r.Prime := (hS r hdS).1
  have hrnb : ¬ r ∣ 2 ^ a * c := (hS r hdS).2
  have hr2 : r ≠ 2 := by
    intro hr2
    rw [hr2] at hrnb
    exact hrnb (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have hr_q1 : r ∣ 1 + q₁ := Nat.ordCompl_dvd (1 + q₁) 2
  have hr_q2 : r ∣ 1 + q₂ := heq ▸ Nat.ordCompl_dvd (1 + q₂) 2
  have hq2_er : q₂ ∈ S.erase q₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hq₂⟩
  have hmul_dvd : (1 + q₁) * (1 + q₂) ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.mul_prod_erase S (fun p => 1 + p) hq₁]
    exact mul_dvd_mul_left (1 + q₁) (Finset.dvd_prod_of_mem (fun p => 1 + p) hq2_er)
  have hr2_rhs : r * r ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact (mul_dvd_mul hr_q1 hr_q2).trans (hmul_dvd.trans (dvd_mul_left _ _))
  have hrcop1 : Nat.Coprime r (2 * (2 ^ a * c)) := by
    refine hrP.coprime_iff_not_dvd.mpr fun hd => ?_
    rcases hrP.dvd_mul.mp hd with hd2 | hdb
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp hd2)
    · exact hrnb hdb
  have hr2_prod : r * r ∣ ∏ p ∈ S, p :=
    (hrcop1.mul_left hrcop1).dvd_of_dvd_mul_left hr2_rhs
  rw [← Finset.mul_prod_erase S (fun p => p) hdS] at hr2_prod
  have hr_er : r ∣ ∏ p ∈ S.erase r, p :=
    Nat.dvd_of_mul_dvd_mul_left hrP.pos hr2_prod
  obtain ⟨t, ht_er, hrt⟩ := (hrP.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hr_er
  have htP : t.Prime := (hS t (Finset.mem_of_mem_erase ht_er)).1
  have hrt_eq : r = t := (Nat.prime_dvd_prime_iff_eq hrP htP).mp hrt
  exact (Finset.mem_erase.mp ht_er).1 hrt_eq.symm

lemma sdiff_image_card_eq {T : Finset ℕ} {d : ℕ → ℕ} (hinj : Set.InjOn d (T : Set ℕ)) :
    (T \ T.image d).card = (T.image d \ T).card := by
  have hcard : (T.image d).card = T.card := Finset.card_image_of_injOn hinj
  have h1 := Finset.card_sdiff_add_card_inter T (T.image d)
  have h2 := Finset.card_sdiff_add_card_inter (T.image d) T
  rw [Finset.inter_comm] at h2
  omega

/-- Uniform bound on internal high-jump sinks terminating via low 2-adic valuation `¬ 32 ∣ 1 + r`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K₁ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      (S.filter (fun r => (∃ q ∈ S, 32 ∣ 1 + q ∧ ordCompl[2] (1 + q) = r) ∧
        ¬ 32 ∣ 1 + r)).card ≤ K₁

/-- Uniform bound on high-jump sinks with `32 ∣ 1 + r` whose odd shift `ordCompl[2] (1 + r)` exits
the simple prime support `S` while dividing `c * ∏ p ∈ S, p`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K₂ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      (S.filter (fun r => (∃ q ∈ S, 32 ∣ 1 + q ∧ ordCompl[2] (1 + q) = r) ∧
        32 ∣ 1 + r ∧ ordCompl[2] (1 + r) ∉ S ∧
        ordCompl[2] (1 + r) ∣ c * ∏ p ∈ S, p)).card ≤ K₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨K₂, hK₂⟩ := h2 c hc hpow
  refine ⟨K₁ + K₂, ?_⟩
  intro a S b u Heads ha hS4 hsub hS hbal hcons _hHbud
  let d : ℕ → ℕ := fun q => ordCompl[2] (1 + q)
  let T : Finset ℕ := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
  have hinj : Set.InjOn d (T : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1T := Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)
    have h2T := Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)
    exact ordCompl_inj_on_S ha hS hbal h1T.1 h2T.1 h1T.2.1 heq
  have hHeads_eq : Heads = T \ T.image d := by
    ext q
    simp only [Heads, T, d, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hqS, hdqS, h32, hno⟩
      refine ⟨⟨hqS, hdqS, h32⟩, ?_⟩
      rintro ⟨q', ⟨hq'S, _hdq'S, h32'⟩, heq⟩
      exact hno ⟨q', hq'S, h32', heq⟩
    · rintro ⟨⟨hqS, hdqS, h32⟩, hno⟩
      refine ⟨hqS, hdqS, h32, ?_⟩
      rintro ⟨q', hq'S, h32', heq⟩
      exact hno ⟨q', ⟨hq'S, heq.symm ▸ hqS, h32'⟩, heq⟩
  let S₁ := S.filter (fun r => (∃ q ∈ S, 32 ∣ 1 + q ∧ d q = r) ∧ ¬ 32 ∣ 1 + r)
  let S₂ := S.filter (fun r => (∃ q ∈ S, 32 ∣ 1 + q ∧ d q = r) ∧
    32 ∣ 1 + r ∧ d r ∉ S ∧ d r ∣ c * ∏ p ∈ S, p)
  have hsinks_sub : T.image d \ T ⊆ S₁ ∪ S₂ := by
    intro r hr
    obtain ⟨hrIm, hrNotT⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨q, hqT, rfl⟩ := Finset.mem_image.mp hrIm
    obtain ⟨hqS, hdqS, h32q⟩ := Finset.mem_filter.mp hqT
    by_cases h32r : 32 ∣ 1 + d q
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdqS, ⟨q, hqS, h32q, rfl⟩, h32r, ?_, ?_⟩)
      · intro hdrS
        exact hrNotT (Finset.mem_filter.mpr ⟨hdqS, hdrS, h32r⟩)
      · exact ordCompl_dvd_odd_rhs hbal hdqS
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdqS, ⟨q, hqS, h32q, rfl⟩, h32r⟩)
  calc Heads.card
      = (T \ T.image d).card := by rw [hHeads_eq]
    _ = (T.image d \ T).card := sdiff_image_card_eq hinj
    _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsinks_sub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ K₁ + K₂ := Nat.add_le_add (hK₁ a S ha hS4 hsub hS hbal hcons)
        (hK₂ a S ha hS4 hsub hS hbal hcons)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4_H2_R1
