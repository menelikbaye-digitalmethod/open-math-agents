import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

-- Credit: @MacChan1203
-- The unique-supplier observation also appears in the earlier R1 work by rterzini.
-- Draw an edge from p to each simple odd prime dividing p+1. Each child
-- has a unique parent among the selected sources. The potential log2(p-1)
-- pays for both the dyadic valuation at p and all child potentials.
-- Summing the inequalities leaves only roots and terminal primes.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2

open Finset

/-- A uniform bound on the number of roots in the selected prime forest. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let S := (P.filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).filter
      (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ P, q ∣ p + 1)
    let D := fun p : ℕ => P.filter (fun q => q ∣ p + 1)
    let U := S.biUnion D
    (S \ U).card ≤ B

/-- Each root can draw on a disjoint group of terminal primes, up to a bounded dyadic gap. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let S := (P.filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).filter
      (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ P, q ∣ p + 1)
    let D := fun p : ℕ => P.filter (fun q => q ∣ p + 1)
    let U := S.biUnion D
    let R := S \ U
    let T := U \ S
    ∃ F : ℕ → Finset ℕ, (R : Set ℕ).PairwiseDisjoint F ∧
      (∀ r ∈ R, F r ⊆ T) ∧
      ∀ r ∈ R, Nat.log 2 (r - 1) ≤ (∑ q ∈ F r, Nat.log 2 (q - 1)) + K

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem source_simple_exp {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = z)
    (hp : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))) :
    n.factorization p = 1 := by
  obtain ⟨hp', hpz⟩ := mem_filter.mp hp
  obtain ⟨hp2, hpn⟩ := mem_erase.mp hp'
  have hprime := Nat.prime_of_mem_primeFactors hpn
  have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
  have hs : ¬ p^2 ∣ n := fun h => hpz (by simp [(hrep p).mp ⟨hprime, hp2, h⟩])
  rw [hprime.pow_dvd_iff_le_factorization hn.2.ne'] at hs
  omega

theorem source_owner_eq {n z p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ t, t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n ↔ t = z)
    (hp : p ∈ (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({z} : Finset ℕ)))
    (hr : r ∈ (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({z} : Finset ℕ)))
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hqp : q ∣ p+1) (hqr : q ∣ r+1) : p = r := by
  by_contra hne
  have hp' := mem_of_mem_erase (mem_filter.mp hp).1
  have hr' := mem_of_mem_erase (mem_filter.mp hr).1
  have hsub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hp'
    · exact hr'
  have hprod := prod_dvd_prod_of_subset ({p,r} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) hsub
  rw [prod_pair hne, prod_eq_two_mul hn, source_simple_exp hn hrep hp,
    source_simple_exp hn hrep hr, pow_one, pow_one, Nat.add_comm 1 p, Nat.add_comm 1 r] at hprod
  have hd : q^2 ∣ 2*n := by simpa [pow_two] using (Nat.mul_dvd_mul hqp hqr).trans hprod
  have hsq : q^2 ∣ n := ((Nat.coprime_primes hq Nat.prime_two).2 hq2).pow_left 2
    |>.dvd_of_dvd_mul_left hd
  exact hqz ((hrep q).mp ⟨hq,hq2,hsq⟩)

/-- The two-adic cost of a source and the binary heights of all its distinct odd
prime children fit under the binary height of the source. -/
theorem child_potential {p : ℕ} {D : Finset ℕ} (hp : 2 ≤ p) (heven : 2 ∣ p+1)
    (hne : D.Nonempty) (hD : ∀ q ∈ D, q.Prime ∧ q ≠ 2 ∧ q ∣ p+1) :
    (p+1).factorization 2 + ∑ q ∈ D, Nat.log 2 (q-1) ≤ Nat.log 2 (p-1) := by
  let a := (p+1).factorization 2
  have h0 : p+1 ≠ 0 := by omega
  have had : 2^a ∣ p+1 := (Nat.prime_two.pow_dvd_iff_le_factorization h0).2 le_rfl
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd h0 heven
  have htwo : 2 ≤ 2^a := by
    calc 2 = 2^1 := by decide
         _ ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
  have hsub : D ⊆ (p+1).primeFactors := fun q hq => by
    obtain ⟨hq', -, hd⟩ := hD q hq
    exact Nat.mem_primeFactors.mpr ⟨hq',hd,h0⟩
  have hpd : ∏ q ∈ D, q ∣ p+1 :=
    (Finset.prod_dvd_prod_of_subset D _ (fun x : ℕ => x) hsub).trans (Nat.prod_primeFactors_dvd _)
  have hc : Nat.Coprime 2 (∏ q ∈ D, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
    (Nat.coprime_primes Nat.prime_two (hD q hq).1).mpr (hD q hq).2.1.symm
  have hsize := Nat.le_of_dvd (by omega : 0 < p+1)
    ((hc.pow_left a).mul_dvd_of_dvd_of_dvd had hpd)
  have hpos : ∀ q ∈ D, 0 < q-1 := fun q hq => by have := (hD q hq).1.two_le; omega
  have hprod : (∏ q ∈ D, (q-1)) < ∏ q ∈ D, q :=
    Finset.prod_lt_prod_of_nonempty hpos (fun q hq => by have := hpos q hq; omega) hne
  have hlog : 2^(∑ q ∈ D, Nat.log 2 (q-1)) ≤ ∏ q ∈ D, (q-1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun q hq => Nat.pow_log_le_self 2 (hpos q hq).ne')
  apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : p-1 ≠ 0)).mpr
  change 2^(a + _) ≤ p-1
  rw [pow_add]
  have hgap := Nat.mul_le_mul_left (2^a) (show (2^(∑ q ∈ D, Nat.log 2 (q-1)))+1 ≤ ∏ q ∈ D,q by omega)
  rw [Nat.mul_add,Nat.mul_one] at hgap
  omega

/-- Sum the local inequalities and cancel every internal vertex exactly once. -/
theorem forest_boundary_bound {S : Finset ℕ} {D : ℕ → Finset ℕ} {w h : ℕ → ℕ}
    (hd : (S : Set ℕ).PairwiseDisjoint D)
    (hl : ∀ p ∈ S, w p + ∑ q ∈ D p, h q ≤ h p) :
    (∑ p ∈ S, w p) + ∑ q ∈ (S.biUnion D) \ S, h q ≤ ∑ p ∈ S \ (S.biUnion D), h p := by
  have hsum := Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib, ← Finset.sum_biUnion hd] at hsum
  have hr := Finset.sum_inter_add_sum_sdiff S (S.biUnion D) h
  have ht := Finset.sum_inter_add_sum_sdiff (S.biUnion D) S h
  rw [Finset.inter_comm] at ht
  omega

/-- Pairwise disjoint groups of terminal vertices can pay for separate roots,
up to an additive height loss of K per root. -/
theorem boundary_match_bound {R T : Finset ℕ} {h : ℕ → ℕ} {F : ℕ → Finset ℕ} {K B W : ℕ}
    (hw : W + ∑ q ∈ T, h q ≤ ∑ p ∈ R, h p) (hR : R.card ≤ B)
    (hf : ∀ p ∈ R, F p ⊆ T) (hinj : (R : Set ℕ).PairwiseDisjoint F)
    (hd : ∀ p ∈ R, h p ≤ (∑ q ∈ F p, h q) + K) : W ≤ B*K := by
  have hsum := Finset.sum_le_sum hd
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.sum_biUnion hinj] at hsum
  have hsub : R.biUnion F ⊆ T := by
    intro q hq
    obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp hq
    exact hf p hp hq
  have hle : ∑ q ∈ R.biUnion F, h q ≤ ∑ q ∈ T, h q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hmul := Nat.mul_le_mul_right K hR
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1.H2 := by
  classical
  rintro ⟨B, hB⟩ ⟨K, hK⟩
  refine ⟨B * K, ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  let S := (P.filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).filter
    (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ P, q ∣ p + 1)
  let D := fun p : ℕ => P.filter (fun q => q ∣ p + 1)
  let U := S.biUnion D
  let R := S \ U
  let T := U \ S
  let h := fun p : ℕ => Nat.log 2 (p - 1)
  let w := fun p : ℕ => (p + 1).factorization 2
  have hr : R.card ≤ B := hB n hn z hz hlo hhi hrep hmod h5 h7
  obtain ⟨F, hF, hFT, hgap⟩ := hK n hn z hz hlo hhi hrep hmod h5 h7
  have source_mem : ∀ p ∈ S, p ∈ P := fun p hp =>
    (mem_filter.mp (mem_filter.mp hp).1).1
  have ground : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ∈ n.primeFactors := by
    intro p hp
    obtain ⟨her, hnot⟩ := mem_filter.mp hp
    obtain ⟨htwo, hmem⟩ := mem_erase.mp her
    exact ⟨Nat.prime_of_mem_primeFactors hmem, htwo, fun e => hnot (by simpa using e), hmem⟩
  have disj : (S : Set ℕ).PairwiseDisjoint D := by
    intro p hp r hr hne
    apply Finset.disjoint_left.mpr
    intro q hqp hqr
    obtain ⟨hq, hdp⟩ := mem_filter.mp hqp
    obtain ⟨_, hdr⟩ := mem_filter.mp hqr
    obtain ⟨hprime, htwo, hnot, _⟩ := ground q hq
    exact hne (source_owner_eq hn hrep (source_mem p hp) (source_mem r hr)
      hprime htwo hnot hdp hdr)
  have local_bound : ∀ p ∈ S, w p + ∑ q ∈ D p, h q ≤ h p := by
    intro p hp
    obtain ⟨hpprime, hp2, _, _⟩ := ground p (source_mem p hp)
    have heven : 2 ∣ p + 1 := by
      obtain ⟨k, hk⟩ := hpprime.odd_of_ne_two hp2
      omega
    obtain ⟨q, hq, hqp⟩ := (mem_filter.mp hp).2.2
    apply child_potential hpprime.two_le heven ⟨q, mem_filter.mpr ⟨hq, hqp⟩⟩
    intro t ht
    obtain ⟨htP, htp⟩ := mem_filter.mp ht
    exact ⟨(ground t htP).1, (ground t htP).2.1, htp⟩
  exact boundary_match_bound (forest_boundary_bound disj local_bound) hr hFT hF hgap

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2
