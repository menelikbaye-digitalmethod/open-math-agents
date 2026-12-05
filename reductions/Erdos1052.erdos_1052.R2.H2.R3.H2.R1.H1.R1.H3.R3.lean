import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1

/-! Group the eligible proper prime divisors of the odd part of each shifted
support prime into disjoint pairs. Groups of size at least two contribute at
most three primes per pair. A singleton either has a supplier charged to a
prime factor of the fixed kernel or to a support prime outside 1 modulo 3,
or it belongs to the squarefree, odd-valuation case below. -/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H3.R3 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H3
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R3

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1

def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      let d := fun s : ℕ => ordCompl[2] (1+s)
      let C := fun s : ℕ => E.filter (fun q => q ∣ d s ∧ q < d s)
      (∑ s ∈ S, (C s).card / 2) ≤ K

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      let d := fun s : ℕ => ordCompl[2] (1+s)
      let C := fun s : ℕ => E.filter (fun q => q ∣ d s ∧ q < d s)
      (S.filter (fun s => (C s).card = 1 ∧ s % 3 = 1 ∧
        (1+s).factorization 2 % 2 = 1 ∧ Squarefree (d s) ∧
        ∀ p ∈ (d s).primeFactors, p ∈ S ∧ p % 3 = 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H3 := by
  classical
  intro pairs single c hc hpow
  obtain ⟨P, hP⟩ := pairs c hc hpow
  obtain ⟨L, hL⟩ := single c hc hpow
  let core := ∑ p ∈ c.primeFactors, c.factorization p
  refine ⟨3*P + L + core + 2*(c.factorization 3+2), ?_⟩
  intro a S b u ha hcard hsub hp hbal
  let d := fun s : ℕ => ordCompl[2] (1+s)
  let E := S.filter (fun q => let r := d q
    r ∈ S ∧ 32 ∣ 1+q ∧ (1+q).factorization 2 % 4 = 1 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  let C := fun s => E.filter (fun q => q ∣ d s ∧ q < d s)
  let Clean := fun s : ℕ => s % 3 = 1 ∧ (1+s).factorization 2 % 2 = 1 ∧
    Squarefree (d s) ∧ ∀ p ∈ (d s).primeFactors, p ∈ S ∧ p % 3 = 1
  let G := S.filter (fun s => (C s).card = 1 ∧ Clean s)
  have pairBound : (∑ s ∈ S, (C s).card / 2) ≤ P := hP a S ha hcard hsub hp hbal
  have cleanBound : G.card ≤ L := hL a S ha hcard hsub hp hbal
  let F := fun p : ℕ => S.filter (fun s => p ∣ d s)
  let U := S.filter (fun p => p % 3 ≠ 1)
  let X := c.primeFactors.biUnion F
  let Y := U.biUnion F
  let B := X ∪ Y ∪ U
  have prime (p) (h : p ∈ S) := (hp p h).1
  have outside (p) (h : p ∈ S) : ¬ p ∣ c :=
    fun hpc => (hp p h).2 (dvd_mul_of_dvd_right hpc _)
  have hdiv : (∏ s ∈ S, d s) ∣ c * ∏ p ∈ S, p := odd_demands_divide hbal
  have hd0 (s : ℕ) : d s ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+s ≠ 0)).ne'
  have budget (p : ℕ) (h : p.Prime) :
      (F p).card ≤ c.factorization p + (if p ∈ S then 1 else 0) :=
    demand_budget hc.pos.ne' prime (fun s _ => hd0 s) hdiv h
  have xBound : X.card ≤ core := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro p hpc
    have hnot : p ∉ S := fun hs => outside p hs (Nat.dvd_of_mem_primeFactors hpc)
    simpa [hnot] using budget p (Nat.prime_of_mem_primeFactors hpc)
  have uBound : U.card ≤ c.factorization 3 + 2 := by
    have cover : U ⊆ insert 3 (F 3) := by
      intro p h
      obtain ⟨hs, hmod⟩ := mem_filter.mp h
      by_cases h3 : 3 ∣ p
      · exact mem_insert.mpr (Or.inl (((prime p hs).dvd_iff_eq (by decide)).mp h3))
      · have : 3 ∣ 1+p := by omega
        exact mem_insert_of_mem (mem_filter.mpr ⟨hs,
          Nat.dvd_ordCompl_of_dvd_not_dvd this (by decide : ¬ 2 ∣ 3)⟩)
    have h := budget 3 Nat.prime_three
    have hle := (card_le_card cover).trans (card_insert_le _ _)
    split_ifs at h <;> omega
  have yBound : Y.card ≤ U.card := by
    calc
      Y.card ≤ ∑ p ∈ U, (F p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ U, 1 := by
        apply sum_le_sum
        intro p h
        have hs : p ∈ S := (mem_filter.mp h).1
        simpa [hs, Nat.factorization_eq_zero_of_not_dvd (outside p hs)] using budget p (prime p hs)
      _ = U.card := by simp
  have badBound : B.card ≤ core + 2*(c.factorization 3+2) := by
    have h := card_union_le X Y
    have hh := card_union_le (X ∪ Y) U
    dsimp only [B]
    omega
  have clean (s : ℕ) (hs : s ∈ S) (hn : s ∉ B) : Clean s := by
    have hnX : s ∉ X := fun h => hn (mem_union_left _ (mem_union_left _ h))
    have hnY : s ∉ Y := fun h => hn (mem_union_left _ (mem_union_right _ h))
    have hsmod : s % 3 = 1 := by
      by_contra h
      exact hn (mem_union_right _ (mem_filter.mpr ⟨hs,h⟩))
    have cop : (d s).Coprime c := Nat.coprime_of_dvd (by
      intro p hprime hps hpc
      exact hnX (mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hprime,hpc,hc.pos.ne'⟩,
        mem_filter.mpr ⟨hs,hps⟩⟩))
    have dvdS := cop.dvd_of_dvd_mul_left ((dvd_prod_of_mem d hs).trans hdiv)
    have good (p) (h : p ∈ (d s).primeFactors) : p ∈ S ∧ p % 3 = 1 := by
      obtain ⟨hprime,hps,-⟩ := Nat.mem_primeFactors.mp h
      obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hprime.prime (fun x : ℕ => x)).mp (hps.trans dvdS)
      have hS : p ∈ S := ((prime r hr).dvd_iff_eq hprime.ne_one).mp hpr ▸ hr
      refine ⟨hS, ?_⟩
      by_contra hmod
      exact hnY (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hS,hmod⟩, mem_filter.mpr ⟨hs,hps⟩⟩)
    have sq : Squarefree (∏ p ∈ S, p) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp' r hr hne => ?_)
        (fun p h => (prime p h).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime _ hp') (prime _ hr)).mpr hne)
    have sqd := sq.squarefree_of_dvd dvdS
    have hm : d s ≡ 1 [MOD 3] := by
      rw [← Nat.prod_primeFactors_of_squarefree sqd]
      have prodOne (t : Finset ℕ) (ht : ∀ p ∈ t, p % 3 = 1) : (∏ p ∈ t, p) ≡ 1 [MOD 3] := by
        induction t using Finset.induction_on with
        | empty => simp only [prod_empty]; rfl
        | @insert p t h ih =>
          rw [prod_insert h, ← mul_one 1]
          exact Nat.ModEq.mul (ht p (mem_insert_self _ _))
            (ih (fun q hq => ht q (mem_insert_of_mem hq)))
      exact prodOne _ (fun p h => (good p h).2)
    have hdm : d s % 3 = 1 := hm
    have splitVal : 2 ^ (1+s).factorization 2 * d s = 1+s :=
      Nat.ordProj_mul_ordCompl_eq_self _ _
    have oddVal : (1+s).factorization 2 % 2 = 1 := by
      by_contra hn'
      have hz : (1+s).factorization 2 % 2 = 0 := by omega
      have hm' := congrArg (· % 3) splitVal
      change (2 ^ (1+s).factorization 2 * d s) % 3 = (1+s) % 3 at hm'
      rw [Nat.mul_mod, two_pow_mod_three, if_pos hz, hdm] at hm'
      omega
    exact ⟨hsmod,oddVal,sqd,good⟩
  let T := E.filter (fun q => ∃ s ∈ S, q ∣ d s ∧ q < d s)
  have cover : T ⊆ S.biUnion C := by
    intro q h
    obtain ⟨hE,s,hs,hq⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hE,hq⟩⟩
  have point (s) (hs : s ∈ S) :
      (C s).card ≤ 3*((C s).card/2) + (if s ∈ G then 1 else 0) + (if s ∈ B then 1 else 0) := by
    by_cases h : (C s).card = 1
    · by_cases hB : s ∈ B
      · simp [h,hB]
      · have hG : s ∈ G := mem_filter.mpr ⟨hs,h,clean s hs hB⟩
        simp [h,hG]
    · split_ifs <;> omega
  have total := sum_le_sum point
  simp only [sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter] at total
  have gSub := card_le_card (show (S.filter (· ∈ G)) ⊆ G from fun _ h => (mem_filter.mp h).2)
  have bSub := card_le_card (show (S.filter (· ∈ B)) ⊆ B from fun _ h => (mem_filter.mp h).2)
  have count := (card_le_card cover).trans card_biUnion_le
  change T.card ≤ _
  omega


end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R3
