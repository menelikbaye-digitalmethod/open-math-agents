import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H2 via Pocklington primality and forced-prime squarefree contradiction. -/

namespace OMA.PockBatch1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

private def powMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else go (a % m) e 1
where
  go (base exp acc : ℕ) : ℕ :=
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      go ((base * base) % m) (exp / 2) acc'
  termination_by exp

private lemma powMod_go_modEq (m : ℕ) (base exp acc : ℕ) :
    powMod.go m base exp acc ≡ acc * base ^ exp [MOD m] := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · subst he0
      simp [Nat.ModEq]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) ((acc * base) % m)
      have h2 : (acc * base) % m * ((base * base) % m) ^ (e / 2) ≡
          (acc * base) * (base * base) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      have h3 : (acc * base) * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        ring
      exact h1.trans (h3 ▸ h2)
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) acc
      have h2 : acc * ((base * base) % m) ^ (e / 2) ≡ acc * (base * base) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq _ _).pow _)
      have h3 : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp, pow_mul, sq]
      exact h1.trans (h3 ▸ h2)

private lemma powMod_go_lt (m : ℕ) (hm : 0 < m) (base exp acc : ℕ) (hacc : acc < m) :
    powMod.go m base exp acc < m := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · exact hacc
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) ((acc * base) % m) (Nat.mod_lt _ hm)
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) acc hacc

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) :
    powMod a e m = a ^ e % m := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  unfold powMod
  rw [if_neg hm0]
  have hlt : powMod.go m (a % m) e 1 < m := powMod_go_lt m hmpos (a % m) e 1 hm
  have hmeq : powMod.go m (a % m) e 1 ≡ a ^ e [MOD m] := by
    have h1 := powMod_go_modEq m (a % m) e 1
    rw [one_mul] at h1
    exact h1.trans ((Nat.mod_modEq a m).pow e)
  rw [← Nat.mod_eq_of_lt hlt]
  exact hmeq

private lemma dvd_two_pow_add_one_of_powMod {d p : ℕ} (hp : 1 < p)
    (h : powMod 2 d p = p - 1) : p ∣ 2 ^ d + 1 := by
  have hmod : 2 ^ d % p = p - 1 := by rwa [← powMod_eq 2 d p hp]
  have h1 : (2 ^ d + 1) % p = 0 := by
    rw [Nat.add_mod, hmod]
    have : p - 1 + 1 % p = p := by rw [Nat.mod_eq_of_lt hp]; omega
    rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero h1

private lemma two_pow_add_one_dvd_of_mod {m d : ℕ} (hmd : m % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have hm : m = d * (2 * (m / (2 * d)) + 1) := by have hdm := Nat.div_add_mod m (2 * d); linarith
  rw [hm, pow_mul]
  have hodd : Odd (2 * (m / (2 * d)) + 1) := ⟨m / (2 * d), rfl⟩
  simpa using hodd.nat_add_dvd_pow_add_pow (2 ^ d) 1




private lemma prime_mem_of_dvd_lhs {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hd : q ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)) :
    q ∈ P := by
  rw [E] at hd
  have hc2 : Nat.Coprime q (2 ^ (m + 1)) :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).pow_right _
  have hc3 : Nat.Coprime q (3 ^ e) :=
    (hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).pow_right _
  have hdP : q ∣ ∏ p ∈ P, p := (hc2.mul_right hc3).dvd_of_dvd_mul_left hd
  obtain ⟨r, hrP, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdP
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hP r hrP).1).mp hqr
  exact heq ▸ hrP

private lemma not_sq_dvd_lhs {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hsq : q * q ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)) :
    False := by
  have hqP : q ∈ P := prime_mem_of_dvd_lhs hP E hq hq2 hq3 ((dvd_mul_right q q).trans hsq)
  rw [E] at hsq
  have hc2 : Nat.Coprime (q * q) (2 ^ (m + 1)) :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))).pow_right _
  have hc3 : Nat.Coprime (q * q) (3 ^ e) :=
    ((hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)).mul_left
      (hq.coprime_iff_not_dvd.mpr fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))).pow_right _
  have hdP : q * q ∣ ∏ p ∈ P, p := (hc2.mul_right hc3).dvd_of_dvd_mul_left hsq
  rw [← Finset.mul_prod_erase P (fun p => p) hqP] at hdP
  have hdErase : q ∣ ∏ p ∈ P.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).mp hdP
  obtain ⟨r, hrE, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdErase
  have hrP : r ∈ P := Finset.mem_of_mem_erase hrE
  have hrne : r ≠ q := Finset.ne_of_mem_erase hrE
  have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hP r hrP).1).mp hqr
  exact hrne heq.symm

private lemma kernel_setup {n e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = e) (hepos : 0 < e) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    let m := padicValNat 2 n
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
    (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, ha] at E
  exact ⟨hP, E⟩

private lemma pair_dvd_prod {P : Finset ℕ} {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) :
    (a + 1) * (b + 1) ∣ ∏ p ∈ P, (p + 1) := by
  have hsub : ({a, b} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h1 : ∏ p ∈ ({a, b} : Finset ℕ), (p + 1) = (a + 1) * (b + 1) := by
    rw [Finset.prod_pair hne]
  rw [← h1]
  exact Finset.prod_dvd_prod_of_subset _ P (fun p => p + 1) hsub





private lemma refute_103 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 1648 = 824) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h3sq : 3 ^ 2 ∣ n := ((hiff 3).mpr rfl).2.2
  have hepos : 0 < n.factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd hn0 ((dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans h3sq)
  obtain ⟨hP, E⟩ := kernel_setup h hiff rfl hepos
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set m := padicValNat 2 n
  have h2m : 2 ^ 824 + 1 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_mod hmod
  have hmem_succ : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ P :=
    fun hpP hq hq2 hq3 hqp => prime_mem_of_dvd_lhs hP E hq hq2 hq3
      ((hqp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpP)).trans (dvd_mul_left _ _))
  have h257_dvd : 257 ∣ 2 ^ 824 + 1 := dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)
  have h257 : 257 ∈ P := prime_mem_of_dvd_lhs hP E (by norm_num) (by decide) (by decide)
    (((h257_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have h43 : 43 ∈ P := hmem_succ h257 (by norm_num) (by decide) (by decide) (by norm_num)
  have hp_dvd : 19777 ∣ 2 ^ 824 + 1 := dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)
  have hp : 19777 ∈ P := prime_mem_of_dvd_lhs hP E (by norm_num) (by decide) (by decide)
    (((hp_dvd.trans h2m).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  exact not_sq_dvd_lhs hP E (by norm_num) (by decide) (by decide)
    (((mul_dvd_mul (show 11 ∣ 43 + 1 by norm_num) (show 11 ∣ 19777 + 1 by norm_num)).trans
      (pair_dvd_prod h43 hp (by decide))).trans (dvd_mul_left _ _))

end OMA.PockBatch1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  refine ⟨0, fun n h hiff hmod => False.elim (OMA.PockBatch1.refute_103 h hiff hmod)⟩
