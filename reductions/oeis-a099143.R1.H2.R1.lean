import OMAReductions.R_oeis_a099143_R1
import Mathlib

/-!
The odd composite case of S(k) ≠ S(k+6) is split by squarefreeness. When both k and
k+6 are square-free, the Kempner function equals the largest prime factor. Those
prime factors cannot coincide: a common prime would divide 6, hence equal 3 because
both arguments are odd, and a square-free odd composite whose largest prime factor
is 3 does not exist. The three mixed and non-square-free cases are left as
hypotheses.
-/

namespace OMA.R_oeis_a099143_R1_H2_R1

open OMA.S_oeis_a099143
open OMA.R_oeis_a099143_R1

/-- k is not square-free and k+6 is. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Odd k → ¬ k.Prime → ¬ (k + 6).Prime →
    ¬ Squarefree k → Squarefree (k + 6) → kempner k ≠ kempner (k + 6)

/-- k is square-free and k+6 is not. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Odd k → ¬ k.Prime → ¬ (k + 6).Prime →
    Squarefree k → ¬ Squarefree (k + 6) → kempner k ≠ kempner (k + 6)

/-- Neither k nor k+6 is square-free. -/
def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Odd k → ¬ k.Prime → ¬ (k + 6).Prime →
    ¬ Squarefree k → ¬ Squarefree (k + 6) → kempner k ≠ kempner (k + 6)

lemma kempner_one : kempner 1 = 1 := by
  apply le_antisymm
  · exact kempner_le_self (by norm_num)
  · exact (kempner_spec (by norm_num : 1 ≤ 1)).1

lemma kempner_mem {n m : ℕ} (hn : 1 ≤ n) :
    kempner n ≤ m ↔ 1 ≤ m ∧ n ∣ m.factorial := by
  constructor
  · intro hle
    have ⟨h1, hdvd⟩ := kempner_spec hn
    exact ⟨le_trans h1 hle, dvd_trans hdvd (Nat.factorial_dvd_factorial hle)⟩
  · intro h
    exact kempner_le h.1 h.2

lemma kempner_mul_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : Nat.Coprime a b) :
    kempner (a * b) = max (kempner a) (kempner b) := by
  have hab : 1 ≤ a * b := Nat.mul_le_mul ha hb
  apply le_antisymm
  · have ha' := kempner_spec ha
    have hb' := kempner_spec hb
    have h1 : 1 ≤ max (kempner a) (kempner b) := le_trans ha'.1 (le_max_left _ _)
    have hdiva : a ∣ (max (kempner a) (kempner b)).factorial :=
      dvd_trans ha'.2 (Nat.factorial_dvd_factorial (le_max_left _ _))
    have hdivb : b ∣ (max (kempner a) (kempner b)).factorial :=
      dvd_trans hb'.2 (Nat.factorial_dvd_factorial (le_max_right _ _))
    have : a * b ∣ (max (kempner a) (kempner b)).factorial :=
      hc.mul_dvd_of_dvd_of_dvd hdiva hdivb
    exact kempner_le h1 this
  · have ⟨h1, hdvd⟩ := kempner_spec hab
    have hdiva : a ∣ (kempner (a * b)).factorial := dvd_trans (dvd_mul_right a b) hdvd
    have hdivb : b ∣ (kempner (a * b)).factorial := dvd_trans (dvd_mul_left b a) hdvd
    exact max_le (kempner_le h1 hdiva) (kempner_le h1 hdivb)

lemma kempner_prod_primes :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      kempner (∏ p ∈ s, p) = if h : s.Nonempty then s.max' h else 1 := by
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
    simp [kempner_one]
  | insert p t hp ih =>
    have hp' : p.Prime := hs p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (by simp [hq])
    rw [Finset.prod_insert hp]
    have hpc : Nat.Coprime p (∏ q ∈ t, q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hq' : q.Prime := ht q hq
      exact (Nat.coprime_primes hp' hq').2 (fun h => hp (h ▸ hq))
    have h1p : 1 ≤ p := hp'.one_lt.le
    have h1t : 1 ≤ ∏ q ∈ t, q :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q hq => (ht q hq).ne_zero)
    rw [kempner_mul_coprime h1p h1t hpc, kempner_prime hp', ih ht]
    by_cases ht0 : t.Nonempty
    · simp [ht0]
    · have : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht0
      subst this
      simp
      exact h1p

lemma kempner_of_squarefree {n : ℕ} (hn : 1 < n) (hsq : Squarefree n) :
    kempner n = n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hpr : ∀ p ∈ n.primeFactors, p.Prime := fun p hp =>
    (Nat.mem_primeFactors.mp hp).1
  have := kempner_prod_primes n.primeFactors hpr
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  simpa [hprod, hne] using this

lemma both_squarefree {k : ℕ} (hk : 1 ≤ k) (ho : Odd k)
    (hkp : ¬ k.Prime) (hk6 : ¬ (k + 6).Prime)
    (hsk : Squarefree k) (hsk6 : Squarefree (k + 6)) :
    kempner k ≠ kempner (k + 6) := by
  have hk2 : 1 < k := by
    have : k ≠ 1 := by
      intro h
      subst h
      exact hk6 (by decide)
    omega
  have hk62 : 1 < k + 6 := by omega
  have hfk : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hfk6 : (k + 6).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  rw [kempner_of_squarefree hk2 hsk, kempner_of_squarefree hk62 hsk6]
  intro heq
  let p := k.primeFactors.max' hfk
  have hp6 : (k + 6).primeFactors.max' hfk6 = p := heq.symm
  have hp : p.Prime := (Nat.mem_primeFactors.mp (Finset.max'_mem _ hfk)).1
  have hpk : p ∣ k := (Nat.mem_primeFactors.mp (Finset.max'_mem _ hfk)).2.1
  have hpk6 : p ∣ k + 6 := by
    have := Finset.max'_mem (k + 6).primeFactors hfk6
    rw [hp6] at this
    exact (Nat.mem_primeFactors.mp this).2.1
  have hsum : p ∣ 6 + k := by
    rw [Nat.add_comm]
    exact hpk6
  have hp6d : p ∣ 6 := (Nat.dvd_add_iff_left hpk).mpr hsum
  have hp3 : p = 3 := by
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num : 0 < 6) hp6d
    have h2 : 2 ≤ p := hp.two_le
    interval_cases p
    · have : k % 2 = 1 := Nat.odd_iff.mp ho
      have : 2 ∣ k := hpk
      omega
    · rfl
    · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
    · have : 5 ∣ 6 := hp6d
      norm_num at this
    · exfalso; exact (by decide : ¬ Nat.Prime 6) hp
  have hmaxk : p = 3 := hp3
  have hle : ∀ q ∈ k.primeFactors, q ≤ 3 := by
    intro q hq
    have := Finset.le_max' k.primeFactors q hq
    have : q ≤ p := this
    omega
  have hsub : k.primeFactors ⊆ {3} := by
    intro q hq
    have hqP : q.Prime := (Nat.mem_primeFactors.mp hq).1
    have hqle : q ≤ 3 := hle q hq
    have hq2 : 2 ≤ q := hqP.two_le
    interval_cases q
    · have : k % 2 = 1 := Nat.odd_iff.mp ho
      have : 2 ∣ k := (Nat.mem_primeFactors.mp hq).2.1
      omega
    · simp
  have hkprod : k = ∏ p ∈ k.primeFactors, p :=
    (Nat.prod_primeFactors_of_squarefree hsk).symm
  have : k = 1 ∨ k = 3 := by
    rw [hkprod]
    have := Finset.subset_iff.mp hsub
    -- the product over a subset of {3} is 1 or 3
    have hcases : k.primeFactors = ∅ ∨ k.primeFactors = {3} := by
      have hss := hsub
      rw [Finset.subset_singleton_iff] at hss
      exact hss
    rcases hcases with h | h
    · simp [h]
    · simp [h]
  rcases this with rfl | rfl
  · exact (lt_irrefl _) hk2
  · exact hkp (by decide)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a099143_R1.H2 := by
  intro h1 h2 h3 k hk ho hkp hk6
  by_cases sk : Squarefree k
  · by_cases sk6 : Squarefree (k + 6)
    · exact both_squarefree hk ho hkp hk6 sk sk6
    · exact h2 k hk ho hkp hk6 sk sk6
  · by_cases sk6 : Squarefree (k + 6)
    · exact h1 k hk ho hkp hk6 sk sk6
    · exact h3 k hk ho hkp hk6 sk sk6

end OMA.R_oeis_a099143_R1_H2_R1
