import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2
import Mathlib

/-!
For fixed terminal width W, a large binary component forces five bounded
simple terminal primes. The arithmetic step makes the window explicit.
For each of the finitely many possible five-element sets, all odd prime
divisors of its shifts occur to order at least two. It suffices to bound
chains for each such fixed collection of divisibility conditions separately.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ W n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.factorization 3 →
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z=1)
    let L := P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)
    L.card ≤ W → 5 ≤ (L.filter (fun z => z ≤ 20000*(W+1)+1)).card


def H2 : Prop :=
  ∀ q B W p r : ℕ, (r.Prime ∧ r ≠ 2 ∧ r ∣ p+1) → ∀ F : Finset ℕ, F.card=5 → ∃ D : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z=1)
    3 ∈ S → q ∈ S → q ≠ 3 → (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    (P.filter (fun z => ∀ c ∈ P, ¬ c ∣ z+1)).card ≤ W →
    (∀ t ∈ F, t.Prime ∧ t ∣ n ∧ ¬t^2 ∣ n ∧ ∀ s ∈ (t+1).primeFactors.erase 2, s^2 ∣ n) →
    r ∈ S → (∀ c ∈ P, ¬c ∣ p+1) → ∀ f : ℕ → ℕ, ∀ k : ℕ, f 0=p →
    (∀ i ≤ k, f i ∈ P) → (∀ i < k, f i ∣ f (i+1)+1) → k ≤ D

-- A large binary component forces five bounded terminal primes. Every odd
-- divisor of one of their shifts occurs to order at least two in n.
theorem anchor_factors {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z=1)
    ∀ t ∈ P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1),
      t.Prime ∧ t ∣ n ∧ ¬t^2 ∣ n ∧ ∀ s ∈ (t+1).primeFactors.erase 2, s^2 ∣ n := by
  intro P t ht
  obtain ⟨htP,terminal⟩ := mem_filter.mp ht
  obtain ⟨htn,ntwo,et⟩ := mem_filter.mp htP
  have pt := Nat.prime_of_mem_primeFactors htn
  refine ⟨pt,Nat.dvd_of_mem_primeFactors htn,fun sq => ?_,?_⟩
  · have := (pt.pow_dvd_iff_le_factorization up.2.ne').mp sq
    omega
  intro s hs
  obtain ⟨s2,sf⟩ := mem_erase.mp hs
  obtain ⟨sp,sd,_⟩ := Nat.mem_primeFactors.mp sf
  have ds : s ∣ 1+t^n.factorization t := by rwa [et,pow_one,add_comm]
  have sn := dvd_of_dvd_two_mul (cop2 sp s2) (dvd_two_mul_of_src up htn ds)
  have sfac := sp.factorization_pos_of_dvd up.2.ne' sn
  refine (sp.pow_dvd_iff_le_factorization up.2.ne').mpr ?_
  by_contra! h
  exact terminal s (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨sp,sn,up.2.ne'⟩,s2,by omega⟩) sd

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2.H2 := by
  classical
  intro arithmetic families q B W p r hr
  let Y := 20000*(W+1)+1
  let choices := (range (Y+1)).powersetCard 5
  let D (F : Finset ℕ) := if hf : F.card=5 then (families q B W p r hr F hf).choose else 0
  refine ⟨choices.sup D,?_⟩
  intro n up S P h3 hq nq tab hb hw rS hp f k hf hmem hedge
  let L := P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)
  let small := L.filter (fun z => z ≤ Y)
  have et : 6 ≤ n.factorization 3 := by
    obtain ⟨d,hd,hm⟩ := tab
    have minD : 6 ≤ d := by
      simp only [mem_insert,mem_singleton] at hd
      omega
    have modle := Nat.mod_le (n.factorization 3) (2*d)
    rw [hm] at modle
    exact minD.trans modle
  have many : 5 ≤ small.card := arithmetic W n up et hw
  obtain ⟨F,hF,card⟩ := exists_subset_card_eq many
  have member : F ∈ choices := mem_powersetCard.mpr ⟨fun t ht => mem_range.mpr (by
    have := (mem_filter.mp (hF ht)).2
    omega),card⟩
  have witness := (families q B W p r hr F card).choose_spec
  have fact := anchor_factors up
  have run := witness n up h3 hq nq tab hb hw
    (fun t ht => fact t (mem_filter.mp (hF ht)).1) rS hp f k hf hmem hedge
  have dval : D F = (families q B W p r hr F card).choose := dif_pos card
  rw [← dval] at run
  exact run.trans (le_sup member)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R2_H2_R1
