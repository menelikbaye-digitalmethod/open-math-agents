import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R3.H3.R1
-- Eliminates q | u and w | U_c; proves triple shift isolation for p, r, t, unique parent w in S,
-- pairwise distinctness {q, w, p, r, t} (giving 5 <= S.card) via odd_sq_dvd_lhs_dvd_core,
-- and splits by seed-rooted parent w | 2^a+1 (H1) vs grandparent z in S with q = 3 mod 4 (H2) or 1 mod 4 (H3).

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1 (odd_sq_dvd_lhs_dvd_core)

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₁ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q ∧ 2 * p * r * t ∣ 1 + q ∧
          ¬ t ∣ u ∧ (∀ s ∈ S, s ≠ q → ¬ t ∣ 1 + s)) →
        ¬ q ∣ u → ¬ p ∣ u → ¬ r ∣ u →
        (∀ s ∈ S, s ≠ q → ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        (∃ w ∈ S, w ≠ q ∧ w ≠ p ∧ w ≠ r ∧ q ∣ 1 + w ∧ (∀ s ∈ S, q ∣ 1 + s → s = w) ∧ w ∣ 2 ^ a + 1) →
        min p r ≤ B₁

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₂ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q ∧ 4 * p * r * t ∣ 1 + q ∧
          ¬ t ∣ u ∧ (∀ s ∈ S, s ≠ q → ¬ t ∣ 1 + s)) →
        q % 4 = 3 → ¬ q ∣ u → ¬ p ∣ u → ¬ r ∣ u →
        (∀ s ∈ S, s ≠ q → ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        (∃ w ∈ S, w ≠ q ∧ w ≠ p ∧ w ≠ r ∧ q ∣ 1 + w ∧ (∀ s ∈ S, q ∣ 1 + s → s = w) ∧ ¬ w ∣ u ∧
          ∃ z ∈ S, z ≠ w ∧ w ∣ 1 + z ∧ (∀ s ∈ S, w ∣ 1 + s → s = z)) →
        min p r ≤ B₂

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₃ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        (∃ t ∈ S, t.Prime ∧ t ≠ p ∧ t ≠ r ∧ p * r * t ∣ 1 + q ∧ 2 * p * r * t ∣ 1 + q ∧
          ¬ t ∣ u ∧ (∀ s ∈ S, s ≠ q → ¬ t ∣ 1 + s)) →
        q % 4 = 1 → ¬ 4 ∣ 1 + q → ¬ q ∣ u → ¬ p ∣ u → ¬ r ∣ u →
        (∀ s ∈ S, s ≠ q → ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
        (∃ w ∈ S, w ≠ q ∧ w ≠ p ∧ w ≠ r ∧ q ∣ 1 + w ∧ (∀ s ∈ S, q ∣ 1 + s → s = w) ∧ ¬ w ∣ u ∧
          ∃ z ∈ S, z ≠ w ∧ w ∣ 1 + z ∧ (∀ s ∈ S, w ∣ 1 + s → s = z)) →
        min p r ≤ B₃

theorem u_split {a c : ℕ} (ha : 1 ≤ a) (hc : Odd c) :
    ∏ l ∈ (2 ^ a * c).primeFactors, (1 + l ^ (2 ^ a * c).factorization l) =
      (1 + 2 ^ a) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2a0 : 2 ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcop : Nat.Coprime (2 ^ a) c := (Nat.coprime_two_left.mpr hc).pow_left a
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [hcop.primeFactors_mul, Nat.primeFactors_pow 2 (by omega), Nat.Prime.primeFactors Nat.prime_two]
    simp
  have h2not : 2 ∉ c.primeFactors := fun h2 => by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors h2
    obtain ⟨m, hm⟩ := hc
    omega
  rw [hpf, Finset.prod_insert h2not]
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (fun h => h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hc0⟩)),
      add_zero]
  rw [hf2]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun he => by subst he; exact h2not hp
  have hnot : ¬ p ∣ 2 ^ a := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h))
  have hfp : (2 ^ a * c).factorization p = c.factorization p := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, zero_add]
  rw [hfp]

theorem not_dvd_u_and_other_of_dvd_succ {a c ℓ q : ℕ} {S : Finset ℕ}
    (ha : 1 ≤ a) (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (heq : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
        (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hℓS : ℓ ∈ S) (hqS : q ∈ S) (hℓq : ℓ ∣ 1 + q) :
    ¬ ℓ ∣ ∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t) ∧
      ∀ s ∈ S, s ≠ q → ¬ ℓ ∣ 1 + s := by
  classical
  have hℓp : ℓ.Prime := (hS ℓ hℓS).1
  have hℓb : ¬ ℓ ∣ 2 ^ a * c := (hS ℓ hℓS).2
  have h2b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hℓ2 : ℓ ≠ 2 := fun h => hℓb (h ▸ h2b)
  have hℓc : ¬ ℓ ∣ c := fun h => hℓb (dvd_mul_of_dvd_right h (2 ^ a))
  constructor
  · intro hℓu
    have hsq : ℓ ^ 2 ∣ (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
        (∏ s ∈ S, (1 + s)) := by
      rw [← Finset.mul_prod_erase S (fun s => 1 + s) hqS]
      have h1 : ℓ ^ 2 ∣ (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) * (1 + q) := by
        rw [pow_two]
        exact mul_dvd_mul hℓu hℓq
      exact h1.trans ⟨∏ s ∈ S.erase q, (1 + s), by ring⟩
    exact hℓc (odd_sq_dvd_lhs_dvd_core hS heq hℓp hℓ2 hsq)
  · intro s hsS hsq_ne hℓs
    have hs_mem : s ∈ S.erase q := Finset.mem_erase.mpr ⟨hsq_ne, hsS⟩
    have hsq : ℓ ^ 2 ∣ (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
        (∏ x ∈ S, (1 + x)) := by
      rw [← Finset.mul_prod_erase S (fun x => 1 + x) hqS,
        ← Finset.mul_prod_erase (S.erase q) (fun x => 1 + x) hs_mem]
      have h1 : ℓ ^ 2 ∣ (1 + q) * (1 + s) := by
        rw [pow_two]
        exact mul_dvd_mul hℓq hℓs
      exact h1.trans ⟨(∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
        ∏ x ∈ (S.erase q).erase s, (1 + x), by ring⟩
    exact hℓc (odd_sq_dvd_lhs_dvd_core hS heq hℓp hℓ2 hsq)

theorem unique_parent_of_not_dvd_u {a c ℓ : ℕ} {S : Finset ℕ}
    (ha : 1 ≤ a) (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (heq : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
        (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hℓS : ℓ ∈ S)
    (hnotu : ¬ ℓ ∣ ∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) :
    ∃ w ∈ S, w ≠ ℓ ∧ ℓ ∣ 1 + w ∧ (∀ s ∈ S, ℓ ∣ 1 + s → s = w) := by
  have hℓp : ℓ.Prime := (hS ℓ hℓS).1
  have hℓrhs : ℓ ∣ (2 * (2 ^ a * c)) * ∏ s ∈ S, s :=
    (Finset.dvd_prod_of_mem (fun s => s) hℓS).trans (dvd_mul_left _ _)
  rw [← heq] at hℓrhs
  have hℓprod : ℓ ∣ ∏ s ∈ S, (1 + s) := (hℓp.dvd_mul.mp hℓrhs).resolve_left hnotu
  obtain ⟨w, hwS, hℓw⟩ := (Prime.dvd_finsetProd_iff hℓp.prime _).mp hℓprod
  have hwne : w ≠ ℓ := by
    rintro rfl
    have h1 : w ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp (by rwa [add_comm] at hℓw)
    exact hℓp.one_lt.ne' (Nat.dvd_one.mp h1)
  refine ⟨w, hwS, hwne, hℓw, fun s hsS hℓs => ?_⟩
  by_contra hsw
  exact (not_dvd_u_and_other_of_dvd_succ ha hS heq hℓS hwS hℓw).2 s hsS hsw hℓs

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3.H3 := by
  intro h1 h2 h3 c hc hcf
  obtain ⟨B1, hB1⟩ := h1 c hc hcf
  obtain ⟨B2, hB2⟩ := h2 c hc hcf
  obtain ⟨B3, hB3⟩ := h3 c hc hcf
  set Uc := ∏ z ∈ c.primeFactors, (1 + z ^ c.factorization z)
  have hUc_pos : 0 < Uc := Finset.prod_pos fun z _ => Nat.add_pos_left Nat.one_pos _
  refine ⟨max (2 + Uc) (max B1 (max B2 B3)), ?_⟩
  intro a S
  dsimp only
  intro ha hS4 hSI hSp hbal q hqS hqd p r hp hr hpS hrS hpne ⟨t, htS, ht, htp, htr, hprt⟩
  set b := 2 ^ a * c
  set u := ∏ l ∈ b.primeFactors, (1 + l ^ b.factorization l)
  have hu_eq : u = (1 + 2 ^ a) * Uc := u_split (by omega) hc
  have h2b : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hqp : q.Prime := (hSp q hqS).1
  have hqb : ¬ q ∣ b := (hSp q hqS).2
  have hq2 : q ≠ 2 := fun h => hqb (h ▸ h2b)
  have hpb : ¬ p ∣ b := (hSp p hpS).2
  have hrb : ¬ r ∣ b := (hSp r hrS).2
  have htb : ¬ t ∣ b := (hSp t htS).2
  have hp2 : p ≠ 2 := fun h => hpb (h ▸ h2b)
  have hr2 : r ≠ 2 := fun h => hrb (h ▸ h2b)
  have ht2 : t ≠ 2 := fun h => htb (h ▸ h2b)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have ht3 : 3 ≤ t := by have := ht.two_le; omega
  have hp_dvd : p ∣ 1 + q := (dvd_mul_right p r).trans ((dvd_mul_right (p * r) t).trans hprt)
  have hr_dvd : r ∣ 1 + q := (dvd_mul_left r p).trans ((dvd_mul_right (p * r) t).trans hprt)
  have ht_dvd : t ∣ 1 + q := (dvd_mul_left t (p * r)).trans hprt
  have hpq : p ≠ q := by
    rintro rfl
    have h1 : p ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp (by rwa [add_comm] at hp_dvd)
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hrq : r ≠ q := by
    rintro rfl
    have h1 : r ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp (by rwa [add_comm] at hr_dvd)
    exact hr.one_lt.ne' (Nat.dvd_one.mp h1)
  have htq : t ≠ q := by
    rintro rfl
    have h1 : t ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp (by rwa [add_comm] at ht_dvd)
    exact ht.one_lt.ne' (Nat.dvd_one.mp h1)
  have hp_le : p ≤ 1 + q := Nat.le_of_dvd (by omega) hp_dvd
  by_cases hqu : q ∣ u
  · have hqUc : q ∣ Uc := by
      rw [hu_eq] at hqu
      exact (hqp.dvd_mul.mp hqu).resolve_left (by rwa [add_comm])
    have hqle : q ≤ Uc := Nat.le_of_dvd hUc_pos hqUc
    have hmin : min p r ≤ 2 + Uc := (min_le_left p r).trans (by omega)
    exact hmin.trans (le_max_left _ _)
  · obtain ⟨hpnU, hp_other⟩ := not_dvd_u_and_other_of_dvd_succ (by omega) hSp hbal hpS hqS hp_dvd
    obtain ⟨hrnU, hr_other⟩ := not_dvd_u_and_other_of_dvd_succ (by omega) hSp hbal hrS hqS hr_dvd
    obtain ⟨htnU, ht_other⟩ := not_dvd_u_and_other_of_dvd_succ (by omega) hSp hbal htS hqS ht_dvd
    have hother : ∀ s ∈ S, s ≠ q → ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s := fun s hs hsq =>
      ⟨hp_other s hs hsq, hr_other s hs hsq⟩
    obtain ⟨w, hwS, hwq, hqw, hwuniq⟩ := unique_parent_of_not_dvd_u (by omega) hSp hbal hqS hqu
    have hcop2 : Nat.Coprime 2 (p * r * t) := by
      have h2p : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)
      have h2r : Nat.Coprime 2 r := Nat.coprime_two_left.mpr (hr.odd_of_ne_two hr2)
      have h2t : Nat.Coprime 2 t := Nat.coprime_two_left.mpr (ht.odd_of_ne_two ht2)
      exact (h2p.mul_right h2r).mul_right h2t
    have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
    have h2q : 2 ∣ 1 + q := by omega
    have h2prt : 2 * p * r * t ∣ 1 + q := by
      have h1 := hcop2.mul_dvd_of_dvd_of_dvd h2q hprt
      rwa [← mul_assoc, ← mul_assoc] at h1
    have h2prt_le : 2 * p * r * t ≤ 1 + q := Nat.le_of_dvd (by omega) h2prt
    have hq_le_w : q ≤ 1 + w := Nat.le_of_dvd (by omega) hqw
    have hwp : w ≠ p := by
      rintro rfl
      have : 2 * w * 3 * 3 ≤ 2 * w * r * t := by gcongr
      omega
    have hwr : w ≠ r := by
      rintro rfl
      have : 2 * 3 * w * 3 ≤ 2 * p * w * t := by gcongr
      omega
    have hwt : w ≠ t := by
      rintro rfl
      have : 2 * 3 * 3 * w ≤ 2 * p * r * w := by gcongr
      omega
    have hsub5 : ({q, w, p, r, t} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hc5 : 5 ≤ S.card := by
      have hc_eq : ({q, w, p, r, t} : Finset ℕ).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hwq.symm, hpq.symm, hrq.symm, htq.symm]),
          Finset.card_insert_of_notMem (by simp [hwp, hwr, hwt]),
          Finset.card_insert_of_notMem (by simp [hpne, htp.symm]),
          Finset.card_insert_of_notMem (by simp [htr.symm]),
          Finset.card_singleton]
      rw [← hc_eq]
      exact Finset.card_le_card hsub5
    by_cases hw2 : w ∣ 2 ^ a + 1
    · exact (hB1 a S ha hc5 hSI hSp hbal q hqS hqd p r hp hr hpS hrS hpne
        ⟨t, htS, ht, htp, htr, hprt, h2prt, htnU, ht_other⟩ hqu hpnU hrnU hother
        ⟨w, hwS, hwq, hwp, hwr, hqw, hwuniq, hw2⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · by_cases hwu : w ∣ u
      · have hwp' : w.Prime := (hSp w hwS).1
        have hwUc : w ∣ Uc := by
          rw [hu_eq] at hwu
          exact (hwp'.dvd_mul.mp hwu).resolve_left (by rwa [add_comm])
        have hwle : w ≤ Uc := Nat.le_of_dvd hUc_pos hwUc
        have hmin : min p r ≤ 2 + Uc := (min_le_left p r).trans (by omega)
        exact hmin.trans (le_max_left _ _)
      · obtain ⟨z, hzS, hzw, hwz, hzuniq⟩ := unique_parent_of_not_dvd_u (by omega) hSp hbal hwS hwu
        have hw_wit : ∃ w ∈ S, w ≠ q ∧ w ≠ p ∧ w ≠ r ∧ q ∣ 1 + w ∧ (∀ s ∈ S, q ∣ 1 + s → s = w) ∧ ¬ w ∣ u ∧
            ∃ z ∈ S, z ≠ w ∧ w ∣ 1 + z ∧ (∀ s ∈ S, w ∣ 1 + s → s = z) :=
          ⟨w, hwS, hwq, hwp, hwr, hqw, hwuniq, hwu, z, hzS, hzw, hwz, hzuniq⟩
        by_cases hq4 : q % 4 = 3
        · have h4q : 4 ∣ 1 + q := by omega
          have hcop4 : Nat.Coprime 4 (p * r * t) := by
            simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2.pow_left 2
          have h4prt : 4 * p * r * t ∣ 1 + q := by
            have h1 := hcop4.mul_dvd_of_dvd_of_dvd h4q hprt
            rwa [← mul_assoc, ← mul_assoc] at h1
          exact (hB2 a S ha hc5 hSI hSp hbal q hqS hqd p r hp hr hpS hrS hpne
            ⟨t, htS, ht, htp, htr, hprt, h4prt, htnU, ht_other⟩ hq4 hqu hpnU hrnU hother hw_wit).trans
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        · have hq4_1 : q % 4 = 1 := by omega
          have hn4q : ¬ 4 ∣ 1 + q := by omega
          exact (hB3 a S ha hc5 hSI hSp hbal q hqS hqd p r hp hr hpS hrS hpne
            ⟨t, htS, ht, htp, htr, hprt, h2prt, htnU, ht_other⟩ hq4_1 hn4q hqu hpnU hrnU hother hw_wit).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1
