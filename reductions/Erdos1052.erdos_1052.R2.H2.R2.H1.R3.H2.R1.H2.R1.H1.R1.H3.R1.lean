import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1

/-!
When neither 3 nor 5 divides the core, each of L/5 and M forces
a different prime divisor of the core congruent to 5 modulo 12.
-/
-- Credit: @olefirenque
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1

lemma prime_two_mod_three (m : ℕ) :
    m % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  induction m using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp => exact fun h => ⟨p, hp, dvd_rfl, h⟩
  | mul a b ia ib =>
    intro h
    have hor : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at h
      have ha := Nat.mod_lt a (by decide : 0 < 3)
      have hb := Nat.mod_lt b (by decide : 0 < 3)
      interval_cases (a % 3) <;> interval_cases (b % 3) <;> simp_all
    rcases hor with ha | hb
    · obtain ⟨q, hq, hd, hm⟩ := ia ha
      exact ⟨q, hq, dvd_mul_of_dvd_left hd b, hm⟩
    · obtain ⟨q, hq, hd, hm⟩ := ib hb
      exact ⟨q, hq, dvd_mul_of_dvd_right hd a, hm⟩

lemma square_requires_core {p c : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ S, q.Prime) (h : p * p ∣ c * ∏ q ∈ S, q) : p ∣ c := by
  by_contra hpc
  have hcop := hp.coprime_iff_not_dvd.mpr hpc
  have hsquare := (hcop.mul_left hcop).dvd_of_dvd_mul_left h
  have hmem := mem_prime_support_of_dvd hs hp ((dvd_mul_right p p).trans hsquare)
  rw [← Finset.mul_prod_erase S (fun q : ℕ => q) hmem] at hsquare
  have hrest := Nat.dvd_of_mul_dvd_mul_left hp.pos hsquare
  have hbad := mem_prime_support_of_dvd
    (fun q hq => hs q (Finset.mem_of_mem_erase hq)) hp hrest
  exact (Finset.mem_erase.mp hbad).1 rfl

lemma two_shift_sources {q : ℕ} {S : Finset ℕ} (h5 : 5 ∈ S) (hq : q ∈ S)
    (hne : q ≠ 5) (hm : q % 3 = 2) : 3 * 3 ∣ ∏ z ∈ S, (1 + z) := by
  have hq' := Finset.mem_erase.mpr ⟨hne, hq⟩
  rw [← Finset.mul_prod_erase S (fun z : ℕ => 1 + z) h5,
      ← Finset.mul_prod_erase (S.erase 5) (fun z : ℕ => 1 + z) hq', ← mul_assoc]
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (by decide : 3 ∣ 1 + 5)
    (show 3 ∣ 1 + q by omega)) _

lemma two_core_primes {a c L M : ℕ} {S : Finset ℕ}
    (h3c : ¬ 3 ∣ c) (h5c : ¬ 5 ∣ c) (h5S : 5 ∈ S)
    (hs : ∀ q ∈ S, q.Prime) (ha : 26 ≤ a) (ha4 : a % 4 = 2)
    (hLM : L * M = 2^a + 1) (hcop : L.Coprime M)
    (hL : L % 3 = 1) (hM : M % 3 = 2) (hM5 : M % 5 = 1) (h5L : 5 ∣ L)
    (hseed : 2^a+1 ∣ c * ∏ z ∈ S, z)
    (hshift : (∏ z ∈ S, (1 + z)) ∣ (2 * (2^a * c)) * ∏ z ∈ S, z) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ c ∧ r ∣ c ∧
      q % 12 = 5 ∧ r % 12 = 5 := by
  have hLdiv : L ∣ 2^a+1 := hLM ▸ dvd_mul_right L M
  have hMdiv : M ∣ 2^a+1 := hLM ▸ dvd_mul_left M L
  have heq := Nat.div_mul_cancel h5L
  have hLm : L / 5 % 3 = 2 := by omega
  obtain ⟨q, hq, hqL', hqm⟩ := prime_two_mod_three _ hLm
  obtain ⟨r, hr, hrM, hrm⟩ := prime_two_mod_three _ hM
  have hqL := hqL'.trans (Nat.div_dvd_of_dvd h5L)
  have hq5 : q ≠ 5 := by
    rintro rfl
    have h25 : 5 * 5 ∣ L := heq ▸ Nat.mul_dvd_mul hqL' (dvd_refl 5)
    exact h5c (square_requires_core (by decide) hs (h25.trans (hLdiv.trans hseed)))
  have hr5 : r ≠ 5 := by rintro rfl; omega
  have hcore : ∀ {t : ℕ}, t.Prime → t ≠ 5 → t % 3 = 2 → t ∣ 2^a+1 → t ∣ c := by
    intro t ht hn hm hd
    rcases ht.dvd_mul.mp (hd.trans hseed) with h | h
    · exact h
    · have hS := mem_prime_support_of_dvd hs ht h
      have hd3 := square_requires_core (by decide : Nat.Prime 3) hs
        ((two_shift_sources h5S hS hn hm).trans hshift)
      have h3 := (by decide : Nat.Prime 3)
      rcases h3.dvd_mul.mp hd3 with hz | hz
      · norm_num at hz
      · rcases h3.dvd_mul.mp hz with hz | hz
        · have := h3.dvd_of_dvd_pow hz
          norm_num at this
        · exact False.elim (h3c hz)
  have hqseed := hqL.trans hLdiv
  have hrseed := hrM.trans hMdiv
  have hodd : ¬ 2 ∣ 2^a+1 := by
    have := dvd_pow_self 2 (show a ≠ 0 by omega)
    omega
  have hq4 := mod_four_eq_one_of_dvd_aurifeuillean hq
    (fun he => hodd (he ▸ hqseed)) (by omega) ha4 hqseed
  have hr4 := mod_four_eq_one_of_dvd_aurifeuillean hr
    (fun he => hodd (he ▸ hrseed)) (by omega) ha4 hrseed
  refine ⟨q, r, hq, hr, ?_, hcore hq hq5 hqm hqseed,
    hcore hr hr5 hrm hrseed, by omega, by omega⟩
  rintro rfl
  exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqL hrM) hcop

def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (3 ∣ c ∨ 5 ∣ c) →
    ∃ B212 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
      let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
      26 ≤ a → a % 16 = 10 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (5 ∣ c ∨ 5 ∈ S) →
      Nat.Coprime L M → (L / 5) % 8 = 5 → M % 8 = 1 →
      M % 5 = 1 → L % 3 = 1 → M % 3 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → p ∈ S → r ∈ S → p ≠ r →
      13 ≤ p → 13 ≤ r → 5 ∣ L → p ∣ L / 5 → r ∣ M →
      min p r ≤ B212

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ c → ¬ 5 ∣ c → (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ c ∧ r ∣ c ∧ q % 12 = 5 ∧ r % 12 = 5) →
    ∃ B212 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
      let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
      26 ≤ a → a % 16 = 10 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (5 ∣ c ∨ 5 ∈ S) →
      Nat.Coprime L M → (L / 5) % 8 = 5 → M % 8 = 1 →
      M % 5 = 1 → L % 3 = 1 → M % 3 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → p ∈ S → r ∈ S → p ≠ r →
      13 ≤ p → 13 ≤ r → 5 ∣ L → p ∣ L / 5 → r ∣ M →
      min p r ≤ B212

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1.H3 := by
  intro hsmall hpair c hc hpower
  by_cases hsmallcore : 3 ∣ c ∨ 5 ∣ c
  · exact hsmall c hc hpower hsmallcore
  have h3c : ¬ 3 ∣ c := fun h => hsmallcore (Or.inl h)
  have h5c : ¬ 5 ∣ c := fun h => hsmallcore (Or.inr h)
  by_cases hhas : (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ c ∧ r ∣ c ∧ q % 12 = 5 ∧ r % 12 = 5)
  · exact hpair c hc hpower h3c h5c hhas
  refine ⟨0, ?_⟩
  intro a S
  dsimp only
  intro ha ha16 _ _ hs heq h5 hcop _ _ hM5 hL hM p r _ _ _ _ _ _ _ _ _ h5L _ _
  exfalso
  apply hhas
  have hsplit := (aurifeuillean_factorization (k := a / 4) (by omega)).2.1
  rw [show 4 * (a / 4) + 2 = a by omega] at hsplit
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility
    (by omega : 0 < a) hc S heq
  apply two_core_primes h3c h5c (h5.resolve_left h5c) (fun t ht => (hs t ht).1)
    ha (by omega) hsplit hcop hL hM hM5 h5L
  · exact (dvd_mul_right _ _).trans hseed
  · rw [← heq]
    exact dvd_mul_left _ _

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1
