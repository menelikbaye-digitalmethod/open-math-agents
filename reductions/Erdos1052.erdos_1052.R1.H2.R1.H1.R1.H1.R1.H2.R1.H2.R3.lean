import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- uses note #223054
-- uses note #211448
-- uses note #212287
-- Prime-support proof authored by @masonhargrave; verified and augmented by @lukezirngibl.
-- Additional exponent exclusions: parent notes #222113, #225379, #225748, #225964, #227319.

/-! Split the exponent-thirteen family by the presence of 23 or 31, prove the forced prime factors in each case, and exclude 24 further odd-multiple exponent classes. Parent arithmetic and the saturated balance of PR 41677 are reused. -/
-- Extends the minimum-vertex induction in the Left to Solve path_bound lemma
-- for Erdős 1052 (reduction by @adammcarter) to allocation of additive costs.
namespace OMA.ChainBudget

open Finset

/-- On finite disjoint decreasing paths, charge every vertex to its terminal vertex.
The allocated costs sum exactly to the total cost, and each terminal weight bounds
its path product at the allocated cost. -/
theorem path_bound_with_leaf_cost (g cost : ℕ → ℕ) (atom : ℕ → ℚ) (w : ℕ → ℕ → ℚ)
    (P : Finset ℕ)
    (decreasing : ∀ p ∈ P, g p ∈ P → g p < p)
    (unique : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r)
    (atom_nonneg : ∀ p ∈ P, 0 ≤ atom p)
    (weight_nonneg : ∀ p ∈ P, ∀ b, 0 ≤ w p b)
    (single : ∀ p ∈ P, atom p ≤ w p (cost p))
    (step : ∀ p ∈ P, g p ∈ P → ∀ b, atom (g p) * w p b ≤ w (g p) (cost (g p) + b)) :
    ∃ b : ℕ → ℕ,
      (∑ q ∈ P.filter (fun q => g q ∉ P), b q) = ∑ p ∈ P, cost p ∧
      (∀ q ∈ P.filter (fun x => g x ∉ P), cost q ≤ b q) ∧
      (∏ p ∈ P, atom p) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), w q (b q) := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases empty : P = ∅
    · subst P
      exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    obtain ⟨q, hq, hmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' (Finset.nonempty_iff_ne_empty.mpr empty),
       P.min'_mem _, fun p hp => P.min'_le p hp⟩
    have gq : g q ∉ P := fun h => (not_lt_of_ge (hmin _ h)) (decreasing q hq h)
    let A := P.erase q
    let L := P.filter (fun p => g p ∉ P)
    let R := L.erase q
    have sub : A ⊆ P := Finset.erase_subset _ _
    have hqL : q ∈ L := Finset.mem_filter.mpr ⟨hq, gq⟩
    have hRL : R ⊆ L := Finset.erase_subset _ _
    have hLP : L ⊆ P := Finset.filter_subset _ _
    obtain ⟨b,hcost,hown,hmass⟩ := ih A (Finset.erase_ssubset hq)
      (fun p hp hg => decreasing p (sub hp) (sub hg))
      (fun p hp r hr hg he => unique p (sub hp) r (sub hr) (sub hg) he)
      (fun p hp => atom_nonneg p (sub hp)) (fun p hp => weight_nonneg p (sub hp))
      (fun p hp => single p (sub hp)) (fun p hp hg => step p (sub hp) (sub hg))
    have rest_nonneg : 0 ≤ ∏ x ∈ R, w x (b x) :=
      Finset.prod_nonneg fun x hx => weight_nonneg x (hLP (hRL hx)) _
    have retained {x : ℕ} (hx : x ∈ R) : x ∈ A.filter (fun y => g y ∉ A) := by
      have h := Finset.mem_filter.mp (hRL hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx,h.1⟩,
        fun hg => h.2 (sub hg)⟩
    have transfer (d : ℕ) (hd : cost q ≤ d)
        (sum_eq : d + ∑ x ∈ R, b x = cost q + ∑ x ∈ A, cost x)
        (prod_le : atom q * (∏ x ∈ A.filter (fun x => g x ∉ A), w x (b x)) ≤
          w q d * ∏ x ∈ R, w x (b x)) :
        ∃ b : ℕ → ℕ, (∑ x ∈ L, b x) = ∑ x ∈ P, cost x ∧
          (∀ x ∈ L, cost x ≤ b x) ∧
          (∏ x ∈ P, atom x) ≤ ∏ x ∈ L, w x (b x) := by
      let b' (x : ℕ) := if x = q then d else b x
      have hq' : b' q = d := by simp [b']
      have hr' (x : ℕ) (hx : x ∈ R) : b' x = b x :=
        if_neg (Finset.ne_of_mem_erase hx)
      refine ⟨b', ?_, ?_, ?_⟩
      · rw [← Finset.add_sum_erase L b' hqL, ← Finset.add_sum_erase P cost hq, hq']
        exact (congrArg (d + ·) (Finset.sum_congr rfl hr')).trans sum_eq
      · intro x hx
        by_cases e : x = q
        · subst x; simpa only [hq'] using hd
        · have hxR : x ∈ R := Finset.mem_erase.mpr ⟨e,hx⟩
          rw [hr' x hxR]
          exact hown x (retained hxR)
      · rw [← Finset.mul_prod_erase L (fun x => w x (b' x)) hqL,
            ← Finset.mul_prod_erase P atom hq, hq']
        have hrw : (∏ x ∈ R, w x (b' x)) = ∏ x ∈ R, w x (b x) :=
          Finset.prod_congr rfl fun x hx => congrArg (w x) (hr' x hx)
        rw [show L.erase q = R from rfl, hrw]
        exact (mul_le_mul_of_nonneg_left hmass (atom_nonneg q hq)).trans prod_le
    by_cases parent : ∃ p ∈ P, g p = q
    · obtain ⟨p, hp, hpq⟩ := parent
      have hqp : q < p := hpq ▸ decreasing p hp (hpq ▸ hq)
      have hpR : p ∉ R := fun h =>
        (Finset.mem_filter.mp (hRL h)).2 (hpq ▸ hq)
      have leaves : A.filter (fun x => g x ∉ A) = insert p R := by
        ext x
        simp only [A, R, L, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
        constructor
        · rintro ⟨⟨hxq,hxP⟩,hx⟩
          by_cases e : g x = q
          · exact Or.inl ((unique p hp x hxP (hpq ▸ hq) (hpq.trans e.symm)).symm)
          · exact Or.inr ⟨hxq,hxP,fun h => hx e h⟩
        · rintro (rfl | ⟨hxq,hxP,hx⟩)
          · exact ⟨⟨ne_of_gt hqp,hp⟩,fun h => absurd hpq h⟩
          · exact ⟨⟨hxq,hxP⟩,fun _ h => hx h⟩
      rw [leaves, Finset.sum_insert hpR] at hcost
      apply transfer (cost q + b p) (Nat.le_add_right _ _)
      · simp only [Nat.add_assoc, hcost]
      · rw [leaves, Finset.prod_insert hpR, ← mul_assoc]
        have bound := step p hp (hpq ▸ hq) (b p)
        rw [hpq] at bound
        exact mul_le_mul_of_nonneg_right bound rest_nonneg
    · have leaves : A.filter (fun x => g x ∉ A) = R := by
        ext x
        simp only [A, R, L, Finset.mem_filter, Finset.mem_erase, not_and]
        constructor
        · rintro ⟨⟨hxq,hxP⟩,hx⟩
          exact ⟨hxq,hxP,fun h => hx (fun e => parent ⟨x,hxP,e⟩) h⟩
        · rintro ⟨hxq,hxP,hx⟩
          exact ⟨⟨hxq,hxP⟩, fun _ h => hx h⟩
      rw [leaves] at hcost
      apply transfer (cost q) le_rfl
      · rw [hcost]
      · rw [leaves]
        exact mul_le_mul_of_nonneg_right (single q hq) rest_nonneg

theorem path_bound_with_cost (g cost : ℕ → ℕ) (atom : ℕ → ℚ) (w : ℕ → ℕ → ℚ)
    (P : Finset ℕ)
    (decreasing : ∀ p ∈ P, g p ∈ P → g p < p)
    (unique : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r)
    (atom_nonneg : ∀ p ∈ P, 0 ≤ atom p)
    (weight_nonneg : ∀ p ∈ P, ∀ b, 0 ≤ w p b)
    (single : ∀ p ∈ P, atom p ≤ w p (cost p))
    (step : ∀ p ∈ P, g p ∈ P → ∀ b, atom (g p) * w p b ≤ w (g p) (cost (g p) + b)) :
    ∃ b : ℕ → ℕ,
      (∑ q ∈ P.filter (fun q => g q ∉ P), b q) = ∑ p ∈ P, cost p ∧
      (∏ p ∈ P, atom p) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), w q (b q) := by
  obtain ⟨b,hs,_,hp⟩ := path_bound_with_leaf_cost g cost atom w P decreasing unique
    atom_nonneg weight_nonneg single step
  exact ⟨b,hs,hp⟩

end OMA.ChainBudget

namespace OMA.E1052.Thirteen

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

private theorem forced_subset {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) : ({5,7,13,17,19,103,617,398581} : Finset ℕ) ⊆ P := by
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have p398581 := seed 398581 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p19 := child 19 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p617 := child 617 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p103 := child 103 (by norm_num) (by decide) (by decide) _ p617 (by decide)
  have p13 := child 13 (by norm_num) (by decide) (by decide) _ p103 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p13 (by decide)
  have p5 := child 5 (by norm_num) (by decide) (by decide) _ p19 (by decide)
  simp [insert_subset_iff, *]

theorem saturated_three_budget {a : ℕ} {R : Finset ℕ} (hR : ∀ p ∈ R,p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^15*∏ p ∈ R,(p+1) = 2^(a+1)*3^9*∏ p ∈ R,p) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 9 := by
  have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*3^9*∏ p ∈ R,p := E ▸ dvd_mul_left _ _
  have hnq (p : ℕ) (hp : p ∈ R) := (hR p hp).1.ne_zero
  have hnp : (∏ p ∈ R,p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd (p : ℕ) (_ : p ∈ R) : p+1 ≠ 0 := by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ R) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hR q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hz : ∑ q ∈ R, q.factorization 3 = 0 := sum_eq_zero hq0
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, Nat.factorization_pow_self Nat.prime_three, htwo, hz] at v
  simpa using v

theorem saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) :
    ∃ R : Finset ℕ, R ⊆ n.primeFactors ∧
      (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
      ((2^(padicValNat 2 n)+1)*2^15*∏ p ∈ R,(p+1) = 2^(padicValNat 2 n+1)*3^9*∏ p ∈ R,p) ∧
      (∑ p ∈ R,(p+1).factorization 3) ≤ 9 := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  let forced : Finset ℕ := {5,7,13,17,19,103,617,398581}
  have sub : forced ⊆ _ := forced_subset hP bal
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ forced
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 forced := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^15*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*3^9*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ forced,(p+1)) = 6197424864583680 := by decide +kernel
    have den : (∏ p ∈ forced,p) = 3722655948517415 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^13)*((∏ p ∈ R,(p+1))*6197424864583680) =
      2^(padicValNat 2 n+1)*3^13*((∏ p ∈ R,p)*3722655948517415) at bal
    nlinarith only [bal]
  exact ⟨R,fun _ hp => mem_of_mem_erase (mem_filter.mp (sdiff_subset hp)).1,hR,E,
    saturated_three_budget (fun q hq => ⟨(hR q hq).1,
      fun eq => (hR q hq).2.2 (mem_insert.mpr (Or.inl eq))⟩) E⟩


end OMA.E1052.Thirteen
namespace OMA.ChainCertificate

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one exists_child facts prime_dvd_prime_pow two_pow_mul_pow_of_odd_primes_eq)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem exponent_thirteen_cases {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13) :
    11 ∣ n ∧ (23 ∣ n ∨ 31 ∣ n ∨ (43 ∣ n ∧ 47 ∣ n ∧ 53 ∣ n ∧ 71 ∣ n ∧
      padicValNat 2 n % 6 ≠ 3 ∧ padicValNat 2 n % 10 ≠ 5)) := by
  let bestLevel (raw : ℕ → ℕ → ℕ → ℚ) (n p b : ℕ) : ℚ :=
    Nat.rec (raw 0 p b) (fun k prev => min prev (raw (k+1) p b)) n

  have bestLevel_le (raw : ℕ → ℕ → ℕ → ℚ) (k p b : ℕ) :
      bestLevel raw k p b ≤ raw k p b := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _

  have le_bestLevel (raw : ℕ → ℕ → ℕ → ℚ) {x : ℚ} {p b : ℕ}
      (h : ∀ k, x ≤ raw k p b) (k : ℕ) : x ≤ bestLevel raw k p b := by
    induction k with
    | zero => exact h 0
    | succ k ih => exact le_min ih (h _)

  have bestLevel_step (raw : ℕ → ℕ → ℕ → ℚ) {x : ℚ} (hx : 0 ≤ x)
      {p c b d : ℕ} (base : x * raw 0 p b ≤ raw 0 c d)
      (step : ∀ k, x * raw k p b ≤ raw (k+1) c d) (k : ℕ) :
      x * bestLevel raw k p b ≤ bestLevel raw k c d := by
    induction k with
    | zero => exact base
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_left
        (min_le_left (bestLevel raw k p b) (raw (k+1) p b)) hx
      exact le_min (h.trans ih) (h.trans ((mul_le_mul_of_nonneg_left
        (bestLevel_le raw k p b) hx).trans (step k)))



  let cutoff : Nat := 30000
  let scale : Nat := 1000000000000
  let fixedProduct : Nat := 5*7*13*17*19*103*617*398581
  let ceilDiv (n d : Nat) : Nat := (n+d-1)/d
  let universalWeight (p : Nat) : Nat := ceilDiv ((p+1)*scale) (p-1)

  let candidates (absent p : Nat) : Bool :=
    decide (3 < p) &&
    (Nat.gcd (p*(p+1)) (fixedProduct*absent) == 1) &&
    [2,3,5,7,11,13,17,19,23,29,31].all (fun d => p == d || p % d != 0)

  let costAux (k : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ prev n => if n % 3 == 0 then 1 + prev (n/3) else 0) k

  let maxBelow (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun v => v)
      (fun i prev v => prev (max v (f i))) n

  let chain (absent depth : ℕ) : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun p _ => universalWeight p)
      (fun (_ : ℕ) (prev : ℕ → ℕ → ℕ) (p budget : ℕ) =>
        let charge : ℕ := costAux 10 (p+1)
        @ite ℕ (budget < charge) (Nat.decLt budget charge) 0 $
        let count : ℕ := (cutoff+1)/(2*p)
        let boundary : ℕ := 2*p*(count+1)-1
        let best : ℕ := maxBelow (fun k =>
          let r := 2*p*(k+1)-1
          if candidates absent r then prev r (budget-charge) else 0)
          count (universalWeight boundary)
        ceilDiv ((p+1)*best) p) depth

  let leaves (absent : Nat) : List Nat :=
    ((List.range 10).flatMap fun j =>
      (List.range 14).map fun i => 2^(i+1)*3^j-1).filter
      (fun q => decide (q ≤ cutoff) && candidates absent q)

  let rowFor (absent p : Nat) : List Nat :=
    (List.range 10).map (chain absent 15 p)

  let extend (old row : List Nat) : List Nat :=
    (List.range 10).map fun b =>
      maxBelow (fun h => ceilDiv (old[b-h]! * row[h]!) scale) (b+1) old[b]!

  let largeLeaves (table : List ℕ) (n : ℕ) : ℕ :=
    Nat.rec table[0]! (fun b prev => max table[b+1]! (ceilDiv (prev * (cutoff+2)) cutoff)) n

  let bound (absent : Nat) : Nat :=
    let table := (leaves absent).foldl (fun old p => extend old (rowFor absent p))
      (List.replicate 10 scale)
    let tail := ceilDiv (largeLeaves table 9 * 8192) 8191
    ceilDiv (tail * 2^15 * (2^14+1)) (3^9 * 2^14)




  have maxBelow_seed (f : ℕ → ℕ) (n v : ℕ) : v ≤ maxBelow f n v := by
    induction n generalizing v with
    | zero => exact le_rfl
    | succ n ih => exact (le_max_left _ _).trans (ih _)

  have maxBelow_at (f : ℕ → ℕ) {i n : ℕ} (hi : i < n) (v : ℕ) :
      f i ≤ maxBelow f n v := by
    induction n generalizing v with
    | zero => omega
    | succ n ih =>
      by_cases h : i = n
      · subst i
        exact (le_max_right _ _).trans (maxBelow_seed _ _ _)
      · exact ih (by omega) _

  have ceilDiv_upper (n : ℕ) {d : ℕ} (hd : 0 < d) : n ≤ ceilDiv n d * d := by
    have h := Nat.mod_add_div (n+d-1) d
    have hlt := Nat.mod_lt (n+d-1) hd
    unfold ceilDiv
    rw [Nat.mul_comm]
    omega

  have costAux_dvd (k n : ℕ) : 3 ^ costAux k n ∣ n := by
    induction k generalizing n with
    | zero => simp [costAux]
    | succ k ih =>
      by_cases h : n % 3 = 0
      · simp only [costAux, h, beq_self_eq_true, ↓reduceIte]
        obtain ⟨d, hd⟩ := ih (n/3)
        refine ⟨d, ?_⟩
        calc
          n = 3 * (n/3) := by omega
          _ = 3 * (3^costAux k (n/3)*d) := congrArg (3 * ·) hd
          _ = 3^(1+costAux k (n/3))*d := by rw [pow_add, pow_one, Nat.mul_assoc]
      · simp [costAux, h]

  have candidate_of_prime {p absent : ℕ} (hp : p.Prime) (h3 : 3 < p)
      (cop : Nat.gcd (p*(p+1)) (fixedProduct*absent) = 1) : candidates absent p := by
    simp only [candidates, decide_eq_true h3, cop, beq_self_eq_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro d hd
    have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases eq : p = d
    · simp [eq]
    · have hmod : p % d ≠ 0 := by
        intro h
        exact eq ((Nat.dvd_prime_two_le hp hd2).mp (Nat.dvd_of_mod_eq_zero h)).symm
      simp [hmod]



  let scaled (m : ℕ) : ℚ := (m : ℚ) / scale
  let factor (p : ℕ) : ℚ := ((p : ℚ)+1)/p
  let tailRatio (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

  have scale_pos : (0 : ℚ) < scale := by norm_num [scale]
  have scaled_mono {m n : ℕ} (h : m ≤ n) : scaled m ≤ scaled n :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

  have ceilDiv_mono {m n : ℕ} (h : m ≤ n) (d : ℕ) : ceilDiv m d ≤ ceilDiv n d :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

  have factor_bound {p : ℕ} (hp : 0 < p) (m : ℕ) :
      factor p * scaled m ≤ scaled (ceilDiv ((p+1)*m) p) := by
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    have h : ((p : ℚ)+1)*m ≤ (ceilDiv ((p+1)*m) p : ℚ) * p := by
      exact_mod_cast ceilDiv_upper ((p+1)*m) hp
    calc
      _ = (((p : ℚ)+1)*m / p) / scale := by unfold factor scaled; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hp').mpr h) scale_pos.le

  have tail_bound_scaled {p : ℕ} (hp : 2 ≤ p) :
      tailRatio p ≤ scaled (universalWeight p) := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    have hd : 0 < p-1 := by omega
    have ht := ceilDiv_upper ((p+1)*scale) hd
    have h : ((p : ℚ)+1)*scale ≤ (universalWeight p : ℚ) * ((p : ℚ)-1) := by
      have eq : ((p-1 : ℕ) : ℚ) = (p : ℚ)-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      unfold universalWeight
      rw [← eq]
      exact_mod_cast ht
    exact (div_le_div_iff₀ (by linarith : (0:ℚ)<p-1) scale_pos).mpr h

  have small_parent {absent p c k b : ℕ} (hc : 0 < c) (hpp : p ≤ cutoff)
      (hd : 2*c ∣ p+1) (eligible : candidates absent p = true) :
      ceilDiv ((c+1)*chain absent k p b) c ≤
      chain absent (k+1) c (costAux 10 (c+1) + b) := by
    obtain ⟨m, hm⟩ := hd
    cases m with
    | zero => simp at hm
    | succ i =>
      have hden : 0 < 2*c := by omega
      have hi : i < (cutoff+1)/(2*c) := by
        apply (Nat.le_div_iff_mul_le hden).mpr
        rw [Nat.mul_comm, ← hm]
        omega
      have eq : 2*c*(i+1)-1 = p := by omega
      dsimp only [chain, Nat.rec]
      simp only [Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left]
      apply ceilDiv_mono
      apply Nat.mul_le_mul_left
      have h := maxBelow_at (fun j =>
        let r := 2*c*(j+1)-1
        if candidates absent r then chain absent k r b else 0) hi
        (universalWeight (2*c*((cutoff+1)/(2*c)+1)-1))
      simpa only [eq, eligible, ↓reduceIte] using h

  have large_parent_seed (absent k b c : ℕ) :
      ceilDiv ((c+1)*universalWeight (2*c*((cutoff+1)/(2*c)+1)-1)) c ≤
      chain absent (k+1) c (costAux 10 (c+1)+b) := by
    dsimp only [chain, Nat.rec]
    simp only [Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left]
    exact ceilDiv_mono (Nat.mul_le_mul_left _ (maxBelow_seed _ _ _)) _



  let rawLevel (absent depth p b : ℕ) : ℚ :=
    if p ≤ cutoff ∧ depth ≠ 0 then scaled (chain absent depth p b) else tailRatio p

  have factor_nonneg (p : ℕ) : 0 ≤ factor p := by
    unfold factor
    positivity

  have factor_le_tail {p : ℕ} (hp : 2 ≤ p) : factor p ≤ tailRatio p := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    unfold factor tailRatio
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

  have tail_anti {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) : tailRatio n ≤ tailRatio m := by
    have hm' : (1:ℚ) < m := by exact_mod_cast hm
    have hmn' : (m:ℚ) ≤ n := by exact_mod_cast hmn
    unfold tailRatio
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

  have factor_tail_step {p c : ℕ} (hc : 2 ≤ c) (grow : 2*c ≤ p+1) :
      factor c * tailRatio p ≤ tailRatio c := by
    have hc' : (1 : ℚ) < c := by exact_mod_cast hc
    have grow' : 2*(c : ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast grow
    have hp' : (1 : ℚ) < p := by linarith
    unfold factor tailRatio
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
    have h : ((p:ℚ)+1)*((c:ℚ)-1) ≤ (c:ℚ)*((p:ℚ)-1) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (c:ℚ)+1)]

  have raw_small {absent k p b : ℕ} (hp : 2 ≤ p) (hT : p ≤ cutoff) :
      rawLevel absent k p b ≤ scaled (chain absent k p b) := by
    cases k with
    | zero => simpa [rawLevel, chain] using tail_bound_scaled hp
    | succ k => simp [rawLevel, hT]

  have raw_nonneg {absent k p b : ℕ} (hp : 2 ≤ p) : 0 ≤ rawLevel absent k p b := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    unfold rawLevel
    split
    · exact div_nonneg (Nat.cast_nonneg _) scale_pos.le
    · exact div_nonneg (by positivity : 0 ≤ (p : ℚ)+1) (by linarith)

  have raw_step {absent p c b : ℕ} (hc : 2 ≤ c) (hpc : 2*c ≤ p+1)
      (hd : 2*c ∣ p+1) (eligible : candidates absent p = true) (k : ℕ) :
      factor c * rawLevel absent k p b ≤
        rawLevel absent (k+1) c (costAux 10 (c+1) + b) := by
    have hp : 2 ≤ p := by omega
    by_cases csmall : c ≤ cutoff
    · conv_rhs => simp only [rawLevel, if_pos (show c ≤ cutoff ∧ k+1 ≠ 0 from ⟨csmall, Nat.succ_ne_zero k⟩)]
      by_cases psmall : p ≤ cutoff
      · exact (mul_le_mul_of_nonneg_left (raw_small hp psmall) (factor_nonneg c)).trans
          ((factor_bound (by omega) _).trans
            (scaled_mono (small_parent (by omega) psmall hd eligible)))
      · have large : cutoff < p := by omega
        obtain ⟨m,hm⟩ := hd
        have hden : 0 < 2*c := by omega
        have hlt : (cutoff+1)/(2*c) < m := by
          apply (Nat.div_lt_iff_lt_mul hden).mpr
          rw [Nat.mul_comm, ← hm]
          omega
        let t := 2*c*((cutoff+1)/(2*c)+1)-1
        have ht : 2 ≤ t := by
          dsimp [t]
          rw [Nat.mul_add_one]
          omega
        have ht_le : t ≤ p := by
          have h := Nat.mul_le_mul_left (2*c) (show (cutoff+1)/(2*c)+1 ≤ m by omega)
          dsimp [t]
          omega
        rw [show rawLevel absent k p b = tailRatio p by simp [rawLevel, psmall]]
        exact (mul_le_mul_of_nonneg_left ((tail_anti ht ht_le).trans (tail_bound_scaled ht)) (factor_nonneg c)).trans
          ((factor_bound (p := c) (by omega) (universalWeight t)).trans
            (scaled_mono (large_parent_seed absent k b c)))
    · have plarge : ¬p ≤ cutoff := by omega
      simpa [rawLevel, plarge, csmall] using factor_tail_step hc hpc




  have raw_single {absent p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
      factor p ≤ rawLevel absent k p (costAux 10 (p+1)) := by
    by_cases hT : p ≤ cutoff
    · cases k with
      | zero => simpa [rawLevel] using factor_le_tail hp
      | succ k =>
        let t := 2*p*((cutoff+1)/(2*p)+1)-1
        have ht : 2 ≤ t := by dsimp [t]; rw [Nat.mul_add_one]; omega
        have ht' : (1 : ℚ) < t := by exact_mod_cast ht
        have h1 : 1 ≤ tailRatio t := by
          apply (le_div_iff₀ (by linarith : (0 : ℚ) < t-1)).mpr
          linarith
        have hbase := mul_le_mul_of_nonneg_left (h1.trans (tail_bound_scaled ht)) (factor_nonneg p)
        rw [mul_one] at hbase
        simp only [rawLevel, hT, Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hseed := large_parent_seed absent k 0 p
        rw [Nat.add_zero] at hseed
        exact hbase.trans ((factor_bound (p := p) (by omega) (universalWeight t)).trans
          (scaled_mono hseed))
    · simpa [rawLevel, hT] using factor_le_tail hp


  have allocated_product (absent depth : ℕ) (P : Finset ℕ) (g : ℕ → ℕ)
      (lower : ∀ p ∈ P, 2 ≤ p)
      (elig : ∀ p ∈ P, candidates absent p = true)
      (dvd : ∀ p ∈ P, g p ∈ P → 2*g p ∣ p+1)
      (grow : ∀ p ∈ P, g p ∈ P → 2*g p ≤ p+1)
      (unique : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r) :
      ∃ b : ℕ → ℕ, (∑ q ∈ P.filter (fun q => g q ∉ P), b q) =
          ∑ p ∈ P, costAux 10 (p+1) ∧
        (∀ q ∈ P.filter (fun q => g q ∉ P), costAux 10 (q+1) ≤ b q) ∧
        (∏ p ∈ P, factor p) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), rawLevel absent depth q (b q) := by
    let R := rawLevel absent
    obtain ⟨b,he,hown,hm⟩ := OMA.ChainBudget.path_bound_with_leaf_cost g (fun p => costAux 10 (p+1))
      factor (bestLevel R depth) P
      (fun p hp hgp => by have := grow p hp hgp; have := lower _ hgp; omega)
      unique (fun p _ => factor_nonneg p)
      (fun p hp b => le_bestLevel R (fun _ => raw_nonneg (lower p hp)) depth)
      (fun p hp => le_bestLevel R (raw_single (lower p hp)) depth)
      (fun p hp hgp b => bestLevel_step R (factor_nonneg _)
        (by simpa [R,rawLevel] using factor_tail_step (lower _ hgp) (grow p hp hgp))
        (raw_step (lower _ hgp) (grow p hp hgp) (dvd p hp hgp) (elig p hp)) depth)
    refine ⟨b,he,hown,hm.trans ?_⟩
    apply Finset.prod_le_prod
    · intro q hq
      exact le_bestLevel R
        (fun _ => raw_nonneg (lower q (Finset.mem_filter.mp hq).1)) depth
    · exact fun q _ => bestLevel_le R depth q (b q)




  have rowFor_at {absent p h : ℕ} (hh : h < 10) :
      (rowFor absent p)[h]! = chain absent 15 p h := by
    simp [rowFor, getElem!_pos, hh]

  have extend_keep (old row : List ℕ) {b : ℕ} (hb : b < 10) :
      old[b]! ≤ (extend old row)[b]! := by
    simpa [extend, getElem!_pos, hb] using
      (maxBelow_seed (fun h => ceilDiv (old[b-h]! * row[h]!) scale) (b+1) old[b]!)

  have extend_pick (old row : List ℕ) {b h : ℕ} (hh : h ≤ b) (hb : b < 10) :
      ceilDiv (old[b-h]! * row[h]!) scale ≤ (extend old row)[b]! := by
    simpa [extend, getElem!_pos, hb] using
      (maxBelow_at (fun h => ceilDiv (old[b-h]! * row[h]!) scale)
        (show h < b+1 by omega) old[b]!)

  have scaled_nonneg (m : ℕ) : 0 ≤ scaled m :=
    div_nonneg (Nat.cast_nonneg _) scale_pos.le

  have scaled_mul (m n : ℕ) :
      scaled m * scaled n ≤ scaled (ceilDiv (m*n) scale) := by
    have h : (m:ℚ)*n ≤ (ceilDiv (m*n) scale : ℚ)*scale := by
      exact_mod_cast ceilDiv_upper (m*n) (show 0 < scale by decide)
    calc
      _ = ((m:ℚ)*n / scale) / scale := by unfold scaled; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ scale_pos).mpr h) scale_pos.le


  have small_leaf_product (absent : ℕ) (b : ℕ → ℕ) (todo : List ℕ) (Q : Finset ℕ)
      (old : List ℕ) (r : ℕ) (sub : ∀ p ∈ Q, p ∈ todo) (cap : r + ∑ q ∈ Q, b q < 10) :
      scaled old[r]! * (∏ q ∈ Q, scaled (chain absent 15 q (b q))) ≤
        scaled ((todo.foldl (fun t p => extend t (rowFor absent p)) old)[r+∑ q ∈ Q, b q]!) := by
    classical
    induction todo generalizing Q old r with
    | nil =>
      have : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => by simpa using sub q hq)
      subst Q
      simp
    | cons p todo ih =>
      let t := extend old (rowFor absent p)
      change _ ≤ scaled ((todo.foldl (fun a q => extend a (rowFor absent q)) t)[_]!)
      by_cases hp : p ∈ Q
      · have hs := Finset.add_sum_erase Q b hp
        have sub' : ∀ q ∈ Q.erase p, q ∈ todo := by
          intro q hq
          exact (List.mem_cons.mp (sub q (Finset.mem_of_mem_erase hq))).resolve_left
            (Finset.ne_of_mem_erase hq)
        have hcap : r+b p+∑ q ∈ Q.erase p, b q < 10 := by omega
        have hr : r+b p < 10 := by omega
        have hd := extend_pick old (rowFor absent p) (show b p ≤ r+b p by omega) hr
        rw [Nat.add_sub_cancel, rowFor_at (show b p < 10 by omega)] at hd
        have hfirst := (scaled_mul old[r]! (chain absent 15 p (b p))).trans (scaled_mono hd)
        have hrest := ih (Q.erase p) t (r+b p) sub' hcap
        rw [← Finset.mul_prod_erase Q (fun q => scaled (chain absent 15 q (b q))) hp, ← mul_assoc]
        have hnon : 0 ≤ ∏ q ∈ Q.erase p, scaled (chain absent 15 q (b q)) :=
          Finset.prod_nonneg fun _ _ => scaled_nonneg _
        exact (mul_le_mul_of_nonneg_right hfirst hnon).trans
          ((by simpa only [Nat.add_assoc, hs] using hrest) : _)
      · have sub' : ∀ q ∈ Q, q ∈ todo := by
          intro q hq
          exact (List.mem_cons.mp (sub q hq)).resolve_left (fun e => hp (e ▸ hq))
        have hnon : 0 ≤ ∏ q ∈ Q, scaled (chain absent 15 q (b q)) :=
          Finset.prod_nonneg fun _ _ => scaled_nonneg _
        exact (mul_le_mul_of_nonneg_right (scaled_mono
          (extend_keep old (rowFor absent p) (show r < 10 by omega))) hnon).trans
          (ih Q t r sub' cap)




  let smallTable (absent : ℕ) : List ℕ :=
    (leaves absent).foldl (fun t p => extend t (rowFor absent p)) (List.replicate 10 scale)

  have small_at_budget {absent : ℕ} (Q : Finset ℕ) (b : ℕ → ℕ) {u : ℕ}
      (hu : u < 10) (hcost : ∑ q ∈ Q, b q ≤ u) (sub : ∀ p ∈ Q, p ∈ leaves absent) :
      (∏ q ∈ Q, scaled (chain absent 15 q (b q))) ≤ scaled (smallTable absent)[u]! := by
    let r := u - ∑ q ∈ Q, b q
    have he : r + ∑ q ∈ Q, b q = u := Nat.sub_add_cancel hcost
    have hr : r < 10 := by omega
    have h := small_leaf_product absent b (leaves absent) Q (List.replicate 10 scale) r sub (by omega)
    rw [he] at h
    have hv : (List.replicate 10 scale)[r]! = scale := by
      rw [getElem!_pos (List.replicate 10 scale) r (by simpa only [List.length_replicate] using hr)]
      exact List.getElem_replicate _
    rw [hv, show scaled scale = 1 by exact div_self scale_pos.ne', one_mul] at h
    exact h

  have leaf_in_list {q absent i j : ℕ} (pos : 0 < i) (hsize : q ≤ cutoff)
      (hp : candidates absent q = true) (shape : q+1 = 2^i * 3^j) : q ∈ leaves absent := by
    have h2 : 0 < 2^i := Nat.pow_pos (by decide)
    have h3 : 0 < 3^j := Nat.pow_pos (by decide)
    have hi : i ≤ 14 := by
      by_contra! nope
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 15 ≤ i by omega)
      have hle := Nat.le_mul_of_pos_right (2^i) h3
      norm_num [cutoff] at hpow hsize
      omega
    have hj : j < 10 := by
      by_contra! nope
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) nope
      have hle := Nat.le_mul_of_pos_left (3^j) h2
      norm_num [cutoff] at hpow hsize
      omega
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,?_⟩, by simp [hsize,hp]⟩
    apply List.mem_map.mpr
    exact ⟨i-1,List.mem_range.mpr (by omega), by rw [show i-1+1=i by omega, ← shape]; omega⟩

  have scaled_mul_ratio (m a : ℕ) {d : ℕ} (hd : 0 < d) :
      scaled m * ((a : ℚ)/d) ≤ scaled (ceilDiv (m*a) d) := by
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have h : (m : ℚ)*a ≤ (ceilDiv (m*a) d : ℚ)*d := by exact_mod_cast ceilDiv_upper (m*a) hd
    calc
      _ = ((m:ℚ)*a/d)/scale := by unfold scaled; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hd').mpr h) scale_pos.le

  have large_leaf_product (table : List ℕ) (u n : ℕ) :
      scaled table[u]! * tailRatio (cutoff+1)^n ≤ scaled (largeLeaves table (u+n)) := by
    induction n with
    | zero =>
      simp only [pow_zero, mul_one, Nat.add_zero]
      cases u with
      | zero => exact le_rfl
      | succ u => exact scaled_mono (le_max_left _ _)
    | succ n ih =>
      have hT : tailRatio (cutoff+1) = ((cutoff+2 : ℕ) : ℚ)/cutoff := by norm_num [tailRatio,cutoff]
      have hn : 0 ≤ tailRatio (cutoff+1) := by rw [hT]; positivity
      rw [pow_succ, ← mul_assoc]
      apply (mul_le_mul_of_nonneg_right ih hn).trans
      rw [hT]
      exact (scaled_mul_ratio _ _ (by decide : 0 < cutoff)).trans
        (scaled_mono (le_max_right _ _))




  let tailEnvelope (a : ℕ) : ℚ := ((a:ℚ)+1)/((a:ℚ)-3)

  have spaced_tail (Q : Finset ℕ) (a : ℕ) (ha : 4 ≤ a) (floor : ∀ q ∈ Q, a ≤ q)
      (gap : ∀ q ∈ Q, ∀ r ∈ Q, q < r → 2*q+1 ≤ r) :
      (∏ q ∈ Q, tailRatio q) ≤ tailEnvelope a := by
    classical
    induction Q using Finset.strongInductionOn generalizing a with
    | _ Q ih =>
      have ha' : (4:ℚ) ≤ a := by exact_mod_cast ha
      by_cases hQ : Q = ∅
      · subst Q; rw [Finset.prod_empty]
        exact (le_div_iff₀ (by linarith : (0:ℚ)<a-3)).mpr (by linarith)
      let q := Q.min' (Finset.nonempty_iff_ne_empty.mpr hQ)
      have hq : q ∈ Q := Q.min'_mem _
      have hqa := floor q hq
      have hq' : (a:ℚ) ≤ q := by exact_mod_cast hqa
      have bound := ih (Q.erase q) (Finset.erase_ssubset hq) (2*q+1) (by omega)
        (fun r hr => gap q hq r (Finset.mem_of_mem_erase hr)
          (lt_of_le_of_ne (Q.min'_le r (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr).symm))
        (fun x hx y hy h => gap x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) h)
      rw [← Finset.mul_prod_erase Q tailRatio hq]
      have pos : 0 ≤ tailRatio q := div_nonneg (by positivity : 0 ≤ (q:ℚ)+1) (by linarith)
      apply (mul_le_mul_of_nonneg_left bound pos).trans
      calc
        _ ≤ tailEnvelope q := by
          unfold tailEnvelope tailRatio
          push_cast
          rw [div_mul_div_comm]
          apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
          nlinarith
        _ ≤ tailEnvelope a := by
          unfold tailEnvelope
          apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
          nlinarith

  have mersenne_tail (M : Finset ℕ) (large : ∀ p ∈ M, cutoff < p)
      (shape : ∀ p ∈ M, ∃ k : ℕ, p+1 = 2^k) :
      (∏ p ∈ M, tailRatio p) ≤ (8192:ℚ)/8191 := by
    apply (spaced_tail M 32767 (by decide) ?_ ?_).trans (by norm_num [tailEnvelope])
    · intro p hp
      obtain ⟨k,eq⟩ := shape p hp
      have hk : 15 ≤ k := by
        by_contra! nope
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 14 by omega)
        have hbig := large p hp
        norm_num [cutoff] at h hbig
        omega
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      norm_num at h; omega
    · intro p hp r hr hpr
      obtain ⟨i,hi⟩ := shape p hp
      obtain ⟨j,hj⟩ := shape r hr
      have hij : i < j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
      rw [pow_succ] at h
      omega




  let finalMass (absent : ℕ) : ℕ := ceilDiv (largeLeaves (smallTable absent) 9 * 8192) 8191

  have cost_pos_of_three {n : ℕ} (hd : 3 ∣ n) : 1 ≤ costAux 10 n := by
    change 1 ≤ if n % 3 == 0 then 1 + costAux 9 (n/3) else 0
    simp [Nat.mod_eq_zero_of_dvd hd]

  have terminal_product (absent : ℕ) (L : Finset ℕ) (b : ℕ → ℕ)
      (hp : ∀ q ∈ L, 2 ≤ q) (eligible : ∀ q ∈ L, candidates absent q = true)
      (shape : ∀ q ∈ L, ∃ i j : ℕ, 0 < i ∧ q+1 = 2^i*3^j)
      (own : ∀ q ∈ L, costAux 10 (q+1) ≤ b q) (budget : ∑ q ∈ L, b q ≤ 9) :
      (∏ q ∈ L, rawLevel absent 15 q (b q)) ≤ scaled (finalMass absent) := by
    classical
    let S := L.filter (fun q => q ≤ cutoff)
    let G := L.filter (fun q => ¬ q ≤ cutoff)
    let mers (q : ℕ) := ∃ k : ℕ, q+1 = 2^k
    let M := G.filter mers
    let U := G.filter (fun q => ¬mers q)
    let T := smallTable absent
    have sL : S ⊆ L := Finset.filter_subset _ _
    have gL : G ⊆ L := Finset.filter_subset _ _
    have mG : M ⊆ G := Finset.filter_subset _ _
    have uG : U ⊆ G := Finset.filter_subset _ _
    have gross : U.card ≤ ∑ q ∈ G, b q := by
      calc U.card = ∑ _q ∈ U, 1 := by simp
           _ ≤ ∑ q ∈ U, b q := by
             apply Finset.sum_le_sum
             intro q hq
             have hqL := gL (uG hq)
             obtain ⟨i,j,hi,he⟩ := shape q hqL
             cases j with
             | zero => exact False.elim ((Finset.mem_filter.mp hq).2 ⟨i,by simpa using he⟩)
             | succ j =>
               apply (cost_pos_of_three ?_).trans (own q hqL)
               rw [he, pow_succ, ← Nat.mul_assoc]
               exact Nat.dvd_mul_left _ _
           _ ≤ ∑ q ∈ G, b q := Finset.sum_le_sum_of_subset_of_nonneg uG (by simp)
    have splitCost : (∑ q ∈ S, b q) + ∑ q ∈ G, b q = ∑ q ∈ L, b q :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hu : U.card ≤ 9 := by omega
    have small : (∏ q ∈ S, rawLevel absent 15 q (b q)) ≤ scaled T[9-U.card]! := by
      apply (Finset.prod_le_prod ?_ ?_).trans
        (small_at_budget S b (by omega) (by omega) ?_)
      · exact fun q hq => raw_nonneg (hp q (sL hq))
      · exact fun q hq => raw_small (hp q (sL hq)) (Finset.mem_filter.mp hq).2
      · intro q hq
        obtain ⟨i,j,hi,he⟩ := shape q (sL hq)
        exact leaf_in_list hi (Finset.mem_filter.mp hq).2 (eligible q (sL hq)) he
    have raw_eq (q : ℕ) (hq : q ∈ G) : rawLevel absent 15 q (b q) = tailRatio q := by
      simp [rawLevel, (Finset.mem_filter.mp hq).2]
    have mBound : (∏ q ∈ M, rawLevel absent 15 q (b q)) ≤ (8192:ℚ)/8191 := by
      rw [Finset.prod_congr rfl (fun q hq => raw_eq q (mG hq))]
      exact mersenne_tail _ (fun q hq => lt_of_not_ge (Finset.mem_filter.mp (mG hq)).2)
        (fun _ hq => (Finset.mem_filter.mp hq).2)
    have uBound : (∏ q ∈ U, rawLevel absent 15 q (b q)) ≤ tailRatio (cutoff+1)^U.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · exact fun q hq => raw_nonneg (hp q (gL (uG hq)))
      · intro q hq
        rw [raw_eq q (uG hq)]
        exact tail_anti (by decide) (Nat.lt_of_not_ge (Finset.mem_filter.mp (uG hq)).2)
    have uPos : 0 ≤ ∏ q ∈ U, rawLevel absent 15 q (b q) :=
      Finset.prod_nonneg fun q hq => raw_nonneg (hp q (gL (uG hq)))
    have mPos : 0 ≤ ∏ q ∈ M, rawLevel absent 15 q (b q) :=
      Finset.prod_nonneg fun q hq => raw_nonneg (hp q (gL (mG hq)))
    have su := (mul_le_mul small uBound uPos (scaled_nonneg _)).trans
      (large_leaf_product T (9-U.card) U.card)
    rw [Nat.sub_add_cancel hu] at su
    have all := (mul_le_mul su mBound mPos (scaled_nonneg _)).trans
      (scaled_mul_ratio (largeLeaves T 9) 8192 (by decide : 0 < 8191))
    have parts (f : ℕ → ℚ) : (∏ q ∈ L, f q) =
        ((∏ q ∈ S, f q)*(∏ q ∈ U, f q))*(∏ q ∈ M, f q) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q ≤ cutoff) f]
      change (∏ q ∈ S, f q) * (∏ q ∈ G, f q) = _
      rw [← Finset.prod_filter_mul_prod_filter_not G mers f]
      change (∏ q ∈ S, f q)*((∏ q ∈ M, f q)*(∏ q ∈ U, f q)) = _
      ac_rfl
    rw [parts]
    exact all





  have normalized_obstruction (absent a : ℕ) (P : Finset ℕ) (g : ℕ → ℕ)
      (ha : 14 ≤ a) (lower : ∀ p ∈ P, 2 ≤ p)
      (elig : ∀ p ∈ P, candidates absent p = true)
      (dvd : ∀ p ∈ P, g p ∈ P → 2*g p ∣ p+1)
      (grow : ∀ p ∈ P, g p ∈ P → 2*g p ≤ p+1)
      (unique : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r)
      (shape : ∀ q ∈ P, g q ∉ P → ∃ i j : ℕ, 0 < i ∧ q+1 = 2^i*3^j)
      (budget : ∑ p ∈ P, costAux 10 (p+1) ≤ 9)
      (num : bound absent < 2*scale) :
      (1 + 1/(2:ℚ)^a) * (2^15/3^9) * (∏ p ∈ P, factor p) < 2 := by
    obtain ⟨b,hs,hown,hm⟩ := allocated_product absent 15 P g lower elig dvd grow unique
    let L := P.filter (fun q => g q ∉ P)
    have sub : L ⊆ P := Finset.filter_subset _ _
    have terminal := terminal_product absent L b (fun q hq => lower q (sub hq))
      (fun q hq => elig q (sub hq)) (fun q hq => shape q (sub hq) (Finset.mem_filter.mp hq).2)
      hown (hs.le.trans budget)
    have hp := hm.trans terminal
    let D : ℚ := ((2^15*(2^14+1) : ℕ):ℚ) / ((3^9*2^14 : ℕ):ℚ)
    have hd : (1 + 1/(2:ℚ)^a) * (2^15/3^9) ≤ D := by
      have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^14)
        (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha)
      calc _ ≤ (1+1/(2:ℚ)^14)*(2^15/3^9) :=
              mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℚ)) inv) (by norm_num)
           _ = D := by norm_num [D]
    have hpos : 0 ≤ ∏ p ∈ P, factor p := Finset.prod_nonneg (fun p _ => factor_nonneg p)
    have hmass := mul_le_mul hd hp hpos (by norm_num [D] : 0 ≤ D)
    have end_eq : bound absent = ceilDiv (finalMass absent * (2^15*(2^14+1))) (3^9*2^14) := by
      change ceilDiv ((finalMass absent * 2^15) * (2^14+1)) _ = _
      rw [Nat.mul_assoc]
    have hout : D * scaled (finalMass absent) ≤ scaled (bound absent) := by
      rw [end_eq, mul_comm]
      exact scaled_mul_ratio (finalMass absent) (2^15*(2^14+1)) (by decide : 0 < 3^9*2^14)
    apply (hmass.trans hout).trans_lt
    apply (div_lt_iff₀ scale_pos).mpr
    exact_mod_cast num




  have noEleven_numeric : bound 11 = 1998728997099 := by decide +kernel

  have no23_31_47_numeric : bound (23*31*47) = 1985081537087 := by decide +kernel

  have no23_31_53_numeric : bound (23*31*53) = 1990154082307 := by decide +kernel




  have no23_31_43_numeric : bound (23*31*43) = 1987496082062 := by decide +kernel






  have saturated_impossible {a absent : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
      (E : (2^a+1)*2^15*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^9*(∏ p ∈ P,p))
      (budget : (∑ p ∈ P,(p+1).factorization 3) ≤ 9)
      (c2 : (fixedProduct*absent).Coprime 2) (c3 : (fixedProduct*absent).Coprime 3)
      (avoid : ∀ p ∈ P, ¬p ∣ absent) (num : bound absent < 2*scale) : False := by
    classical
    have odd (p : ℕ) (hp : p ∈ P) : p % 2 = 1 :=
      ((prime p hp).1.eq_two_or_odd).resolve_left (prime p hp).2.1
    have even (p : ℕ) (hp : p ∈ P) : 2 ∣ p+1 := by have := odd p hp; omega
    have ha : 14 ≤ a := by
      have cp : (2^15 : ℕ).Coprime (3^9*(∏ p ∈ P,p)) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.mul_right (by decide : Nat.Coprime 2 (3^9))
        exact Nat.Coprime.prod_right (fun p hp =>
          (Nat.coprime_primes Nat.prime_two (prime p hp).1).mpr (prime p hp).2.1.symm)
      have dv : 2^15 ∣ 2^(a+1)*(3^9*(∏ p ∈ P,p)) := by
        rw [← mul_assoc, ← E]
        exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
      have val := Nat.le_of_dvd (by positivity : 0 < 2^(a+1)) (cp.dvd_of_dvd_mul_right dv)
      by_contra! low
      have small := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ 14 by omega)
      omega
    have pr (p : ℕ) (hp : p ∈ P) := (prime p hp).1
    have lower (p : ℕ) (hp : p ∈ P) : 3 < p := by
      have h := (prime p hp).2.2
      have h2 := (prime p hp).2.1
      have h3 : p ≠ 3 := fun e => h (mem_insert.mpr (Or.inl e))
      have := (pr p hp).two_le
      omega
    have cp (p : ℕ) (hp : p ∈ P) : (fixedProduct*absent).Coprime p := by
      apply Nat.Coprime.symm
      apply (pr p hp).coprime_iff_not_dvd.mpr
      intro hd
      rcases (pr p hp).dvd_mul.mp hd with hd | hd
      · have h := (prime p hp).2.2
        simp only [mem_insert, mem_singleton] at h
        simp only [fixedProduct, (pr p hp).dvd_mul,
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 5),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 7),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 13),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 17),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 19),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 103),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 617),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 398581)] at hd
        tauto
      · exact avoid p hp hd
    have balanceCop : (fixedProduct*absent).Coprime (2^(a+1)*3^9*(∏ p ∈ P,p)) :=
      ((c2.pow_right _).mul_right (c3.pow_right _)).mul_right (Nat.Coprime.prod_right cp)
    have eligible (p : ℕ) (hp : p ∈ P) : candidates absent p = true := by
      apply candidate_of_prime (pr p hp) (lower p hp)
      have dv : p+1 ∣ 2^(a+1)*3^9*(∏ p ∈ P,p) := by
        rw [← E]
        exact (dvd_prod_of_mem (fun x : ℕ => x+1) hp).mul_left _
      exact ((cp p hp).mul_right (balanceCop.of_dvd_right dv)).symm.gcd_eq_one
    obtain ⟨closed,_,inject,_,_,_,_,_⟩ := facts (fun p hp => ⟨pr p hp,(prime p hp).2.1⟩)
      (prime_dvd_prime_pow (e:=9) Nat.prime_three) E
    obtain ⟨g,hg⟩ := exists_child {3}
    have mem (p : ℕ) (hp : p ∈ P) (h1 : g p ≠ 1) : g p ∈ P := by
      obtain ⟨hc,h2,h3⟩ := (hg p).2.2.1 h1
      exact closed _ hc h2 h3 p hp (hg p).1
    have edges (p : ℕ) (hp : p ∈ P) (hgP : g p ∈ P) : 2*g p ∣ p+1 :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.coprime_primes Nat.prime_two (pr _ hgP)).mpr (prime _ hgP).2.1.symm)
        (even p hp) (hg p).1
    have inj (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (hgP : g p ∈ P) (he : g p = g r) :
        p = r := by
      have nc : g p ≠ 1 := fun e => Nat.not_prime_one (e ▸ pr _ hgP)
      obtain ⟨hc,h2,h3⟩ := (hg p).2.2.1 nc
      exact inject _ hc h2 h3 p hp r hr (hg p).1 (he ▸ (hg r).1)
    have shape (p : ℕ) (hp : p ∈ P) (terminal : g p ∉ P) :
        ∃ i j : ℕ, 0 < i ∧ p+1 = 2^i*3^j := by
      have eq : g p = 1 := by_contra fun h => terminal (mem p hp h)
      obtain ⟨i,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p+1) (z := 3) (by omega)
        (fun c hc h2 hd => mem_singleton.mp ((hg p).2.1 eq c hc h2 hd))
      refine ⟨i,j,?_,he⟩
      by_contra! hi
      have iz : i = 0 := by omega
      rw [iz,pow_zero,one_mul] at he
      have hd := even p hp
      rw [he] at hd
      exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)
    have charge : (∑ p ∈ P, costAux 10 (p+1)) ≤ 9 :=
      (sum_le_sum (fun p hp => (Nat.prime_three.pow_dvd_iff_le_factorization
          (show p+1 ≠ 0 by omega)).mp (costAux_dvd 10 (p+1)))).trans budget
    have lt := normalized_obstruction absent a P g ha (fun p hp => (pr p hp).two_le)
      eligible edges (fun p hp hm => Nat.le_of_dvd (by omega) (edges p hp hm)) inj shape charge num
    have hY : (0 : ℚ) < ∏ p ∈ P, (p:ℚ) :=
      prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
    have castE := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at castE
    rw [pow_succ (2:ℚ) a] at castE
    have bad : (1 + 1/(2:ℚ)^a) * (2^15/3^9) * (∏ p ∈ P, factor p) = 2 := by
      simp only [factor, prod_div_distrib]
      field_simp
      linarith only [castE]
    exact (ne_of_lt lt) bad




  have forced_primes_of_exponent_thirteen_strong {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13) :
      11 ∣ n ∧ (23 ∣ n ∨ 31 ∣ n ∨ (43 ∣ n ∧ 47 ∣ n ∧ 53 ∣ n)) := by
    classical
    obtain ⟨P,sub,prime,E,budget⟩ := OMA.E1052.Thirteen.saturated hn unique he
    have hit (k : ℕ) (c2 : (fixedProduct*k).Coprime 2) (c3 : (fixedProduct*k).Coprime 3)
        (num : bound k < 2*scale) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ k := by
      by_contra! missing
      apply saturated_impossible prime E budget c2 c3 _ num
      intro p hp
      exact missing p (prime p hp).1 (Nat.dvd_of_mem_primeFactors (sub hp))
    obtain ⟨p,hp,hpn,h11⟩ := hit 11 (by decide) (by decide) (by rw [noEleven_numeric]; decide)
    have p11 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)).mp h11
    refine ⟨p11 ▸ hpn, ?_⟩
    by_cases h23 : 23 ∣ n
    · exact Or.inl h23
    by_cases h31 : 31 ∣ n
    · exact Or.inr (Or.inl h31)
    apply Or.inr
    apply Or.inr
    have last (k : ℕ) (hk : k.Prime) (c2 : (fixedProduct*(23*31*k)).Coprime 2)
        (c3 : (fixedProduct*(23*31*k)).Coprime 3) (num : bound (23*31*k) < 2*scale) : k ∣ n := by
      obtain ⟨q,hq,hqn,hm⟩ := hit _ c2 c3 num
      rcases hq.dvd_mul.mp hm with either | hd
      · rcases hq.dvd_mul.mp either with hd | hd
        · exact False.elim (h23 (((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd) ▸ hqn))
        · exact False.elim (h31 (((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd) ▸ hqn))
      · exact ((Nat.prime_dvd_prime_iff_eq hq hk).mp hd) ▸ hqn
    exact ⟨last 43 (by norm_num) (by decide) (by decide) (by rw [no23_31_43_numeric]; decide),
           last 47 (by norm_num) (by decide) (by decide) (by rw [no23_31_47_numeric]; decide),
           last 53 (by norm_num) (by decide) (by decide) (by rw [no23_31_53_numeric]; decide)⟩


  have forced_primes_of_exponent_thirteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13) :
      11 ∣ n ∧ (23 ∣ n ∨ 31 ∣ n ∨ (47 ∣ n ∧ 53 ∣ n)) := by
    obtain ⟨d11, h | h | ⟨_, h47, h53⟩⟩ := forced_primes_of_exponent_thirteen_strong hn unique he
    · exact ⟨d11, Or.inl h⟩
    · exact ⟨d11, Or.inr (Or.inl h)⟩
    · exact ⟨d11, Or.inr (Or.inr ⟨h47,h53⟩)⟩





  have exponent_not_five_mod_ten {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (one : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13)
      (h23 : ¬23 ∣ n) (h31 : ¬31 ∣ n) : padicValNat 2 n % 10 ≠ 5 := by
    have h43 := (((forced_primes_of_exponent_thirteen_strong hn one he).2.resolve_left h23).resolve_left h31).1
    have hn0 := hn.2.ne'
    have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
    have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
    have simple (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
        n.factorization p = 1 := by
      have prime := Nat.prime_of_mem_primeFactors hp
      have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
      have small : ¬2 ≤ n.factorization p := fun h => hp3 ((one p).mp
        ⟨prime,hp2,(prime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
      omega
    obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) simple
    rw [he,Nat.factorization_def n Nat.prime_two] at E
    obtain ⟨_,_,_,source,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
    have m43 : 43 ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ)) :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr
        ⟨by norm_num,h43,hn0⟩⟩,by decide⟩
    intro residue
    let a := padicValNat 2 n
    have repr : a = 5 * (2*(a/10)+1) := by
      have eq := Nat.div_add_mod a 10
      change a % 10 = 5 at residue
      omega
    have rem (k : ℕ) : 2^(5*(2*k+1)) % 11 = 10 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [show 5*(2*(k+1)+1) = 5*(2*k+1)+10 by omega, pow_add, Nat.mul_mod, ih]
        decide
    have d : 11 ∣ 2^a+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, repr, rem]
    exact source 11 (by norm_num) (by decide) (by decide) d 43 m43 (by decide)




  let finalMassAt (absent b : ℕ) : ℕ := ceilDiv (largeLeaves (smallTable absent) b * 8192) 8191
  let boundWithBudget (absent b : ℕ) : ℕ := ceilDiv (finalMassAt absent b * 2^15 * (2^14+1)) (3^9*2^14)
  have terminal_product_at (absent cap : ℕ) (hc : cap ≤ 9) (L : Finset ℕ) (b : ℕ → ℕ)
      (hp : ∀ q ∈ L, 2 ≤ q) (eligible : ∀ q ∈ L, candidates absent q = true)
      (shape : ∀ q ∈ L, ∃ i j : ℕ, 0 < i ∧ q+1 = 2^i*3^j)
      (own : ∀ q ∈ L, costAux 10 (q+1) ≤ b q) (budget : ∑ q ∈ L, b q ≤ cap) :
      (∏ q ∈ L, rawLevel absent 15 q (b q)) ≤ scaled (finalMassAt absent cap) := by
    classical
    let S := L.filter (fun q => q ≤ cutoff)
    let G := L.filter (fun q => ¬ q ≤ cutoff)
    let mers (q : ℕ) := ∃ k : ℕ, q+1 = 2^k
    let M := G.filter mers
    let U := G.filter (fun q => ¬mers q)
    let T := smallTable absent
    have sL : S ⊆ L := Finset.filter_subset _ _
    have gL : G ⊆ L := Finset.filter_subset _ _
    have mG : M ⊆ G := Finset.filter_subset _ _
    have uG : U ⊆ G := Finset.filter_subset _ _
    have gross : U.card ≤ ∑ q ∈ G, b q := by
      calc U.card = ∑ _q ∈ U, 1 := by simp
           _ ≤ ∑ q ∈ U, b q := by
             apply Finset.sum_le_sum
             intro q hq
             have hqL := gL (uG hq)
             obtain ⟨i,j,hi,he⟩ := shape q hqL
             cases j with
             | zero => exact False.elim ((Finset.mem_filter.mp hq).2 ⟨i,by simpa using he⟩)
             | succ j =>
               apply (cost_pos_of_three ?_).trans (own q hqL)
               rw [he, pow_succ, ← Nat.mul_assoc]
               exact Nat.dvd_mul_left _ _
           _ ≤ ∑ q ∈ G, b q := Finset.sum_le_sum_of_subset_of_nonneg uG (by simp)
    have splitCost : (∑ q ∈ S, b q) + ∑ q ∈ G, b q = ∑ q ∈ L, b q :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hu : U.card ≤ cap := by omega
    have small : (∏ q ∈ S, rawLevel absent 15 q (b q)) ≤ scaled T[cap-U.card]! := by
      apply (Finset.prod_le_prod ?_ ?_).trans
        (small_at_budget S b (by omega) (by omega) ?_)
      · exact fun q hq => raw_nonneg (hp q (sL hq))
      · exact fun q hq => raw_small (hp q (sL hq)) (Finset.mem_filter.mp hq).2
      · intro q hq
        obtain ⟨i,j,hi,he⟩ := shape q (sL hq)
        exact leaf_in_list hi (Finset.mem_filter.mp hq).2 (eligible q (sL hq)) he
    have raw_eq (q : ℕ) (hq : q ∈ G) : rawLevel absent 15 q (b q) = tailRatio q := by
      simp [rawLevel, (Finset.mem_filter.mp hq).2]
    have mBound : (∏ q ∈ M, rawLevel absent 15 q (b q)) ≤ (8192:ℚ)/8191 := by
      rw [Finset.prod_congr rfl (fun q hq => raw_eq q (mG hq))]
      exact mersenne_tail _ (fun q hq => lt_of_not_ge (Finset.mem_filter.mp (mG hq)).2)
        (fun _ hq => (Finset.mem_filter.mp hq).2)
    have uBound : (∏ q ∈ U, rawLevel absent 15 q (b q)) ≤ tailRatio (cutoff+1)^U.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · exact fun q hq => raw_nonneg (hp q (gL (uG hq)))
      · intro q hq
        rw [raw_eq q (uG hq)]
        exact tail_anti (by decide) (Nat.lt_of_not_ge (Finset.mem_filter.mp (uG hq)).2)
    have uPos : 0 ≤ ∏ q ∈ U, rawLevel absent 15 q (b q) :=
      Finset.prod_nonneg fun q hq => raw_nonneg (hp q (gL (uG hq)))
    have mPos : 0 ≤ ∏ q ∈ M, rawLevel absent 15 q (b q) :=
      Finset.prod_nonneg fun q hq => raw_nonneg (hp q (gL (mG hq)))
    have su := (mul_le_mul small uBound uPos (scaled_nonneg _)).trans
      (large_leaf_product T (cap-U.card) U.card)
    rw [Nat.sub_add_cancel hu] at su
    have all := (mul_le_mul su mBound mPos (scaled_nonneg _)).trans
      (scaled_mul_ratio (largeLeaves T cap) 8192 (by decide : 0 < 8191))
    have parts (f : ℕ → ℚ) : (∏ q ∈ L, f q) =
        ((∏ q ∈ S, f q)*(∏ q ∈ U, f q))*(∏ q ∈ M, f q) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q ≤ cutoff) f]
      change (∏ q ∈ S, f q) * (∏ q ∈ G, f q) = _
      rw [← Finset.prod_filter_mul_prod_filter_not G mers f]
      change (∏ q ∈ S, f q)*((∏ q ∈ M, f q)*(∏ q ∈ U, f q)) = _
      ac_rfl
    rw [parts]
    exact all

  have normalized_obstruction_at (absent a cap : ℕ) (hc : cap ≤ 9) (P : Finset ℕ) (g : ℕ → ℕ)
      (ha : 14 ≤ a) (lower : ∀ p ∈ P, 2 ≤ p)
      (elig : ∀ p ∈ P, candidates absent p = true)
      (dvd : ∀ p ∈ P, g p ∈ P → 2*g p ∣ p+1)
      (grow : ∀ p ∈ P, g p ∈ P → 2*g p ≤ p+1)
      (unique : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r)
      (shape : ∀ q ∈ P, g q ∉ P → ∃ i j : ℕ, 0 < i ∧ q+1 = 2^i*3^j)
      (budget : ∑ p ∈ P, costAux 10 (p+1) ≤ cap)
      (num : boundWithBudget absent cap < 2*scale) :
      (1 + 1/(2:ℚ)^a) * (2^15/3^9) * (∏ p ∈ P, factor p) < 2 := by
    obtain ⟨b,hs,hown,hm⟩ := allocated_product absent 15 P g lower elig dvd grow unique
    let L := P.filter (fun q => g q ∉ P)
    have sub : L ⊆ P := Finset.filter_subset _ _
    have terminal := terminal_product_at absent cap hc L b (fun q hq => lower q (sub hq))
      (fun q hq => elig q (sub hq)) (fun q hq => shape q (sub hq) (Finset.mem_filter.mp hq).2)
      hown (hs.le.trans budget)
    have hp := hm.trans terminal
    let D : ℚ := ((2^15*(2^14+1) : ℕ):ℚ) / ((3^9*2^14 : ℕ):ℚ)
    have hd : (1 + 1/(2:ℚ)^a) * (2^15/3^9) ≤ D := by
      have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^14)
        (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha)
      calc _ ≤ (1+1/(2:ℚ)^14)*(2^15/3^9) :=
              mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℚ)) inv) (by norm_num)
           _ = D := by norm_num [D]
    have hpos : 0 ≤ ∏ p ∈ P, factor p := Finset.prod_nonneg (fun p _ => factor_nonneg p)
    have hmass := mul_le_mul hd hp hpos (by norm_num [D] : 0 ≤ D)
    have end_eq : boundWithBudget absent cap = ceilDiv (finalMassAt absent cap * (2^15*(2^14+1))) (3^9*2^14) := by
      change ceilDiv ((finalMassAt absent cap * 2^15) * (2^14+1)) _ = _
      rw [Nat.mul_assoc]
    have hout : D * scaled (finalMassAt absent cap) ≤ scaled (boundWithBudget absent cap) := by
      rw [end_eq, mul_comm]
      exact scaled_mul_ratio (finalMassAt absent cap) (2^15*(2^14+1)) (by decide : 0 < 3^9*2^14)
    apply (hmass.trans hout).trans_lt
    apply (div_lt_iff₀ scale_pos).mpr
    exact_mod_cast num


  have saturated_impossible_at {a absent cap : ℕ} (cap_le : cap ≤ 9) {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
      (E : (2^a+1)*2^15*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^9*(∏ p ∈ P,p))
      (budget : (∑ p ∈ P,(p+1).factorization 3) ≤ cap)
      (c2 : (fixedProduct*absent).Coprime 2) (c3 : (fixedProduct*absent).Coprime 3)
      (avoid : ∀ p ∈ P, ¬p ∣ absent) (num : boundWithBudget absent cap < 2*scale) : False := by
    classical
    have odd (p : ℕ) (hp : p ∈ P) : p % 2 = 1 :=
      ((prime p hp).1.eq_two_or_odd).resolve_left (prime p hp).2.1
    have even (p : ℕ) (hp : p ∈ P) : 2 ∣ p+1 := by have := odd p hp; omega
    have ha : 14 ≤ a := by
      have cp : (2^15 : ℕ).Coprime (3^9*(∏ p ∈ P,p)) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.mul_right (by decide : Nat.Coprime 2 (3^9))
        exact Nat.Coprime.prod_right (fun p hp =>
          (Nat.coprime_primes Nat.prime_two (prime p hp).1).mpr (prime p hp).2.1.symm)
      have dv : 2^15 ∣ 2^(a+1)*(3^9*(∏ p ∈ P,p)) := by
        rw [← mul_assoc, ← E]
        exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
      have val := Nat.le_of_dvd (by positivity : 0 < 2^(a+1)) (cp.dvd_of_dvd_mul_right dv)
      by_contra! low
      have small := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ 14 by omega)
      omega
    have pr (p : ℕ) (hp : p ∈ P) := (prime p hp).1
    have lower (p : ℕ) (hp : p ∈ P) : 3 < p := by
      have h := (prime p hp).2.2
      have h2 := (prime p hp).2.1
      have h3 : p ≠ 3 := fun e => h (mem_insert.mpr (Or.inl e))
      have := (pr p hp).two_le
      omega
    have cp (p : ℕ) (hp : p ∈ P) : (fixedProduct*absent).Coprime p := by
      apply Nat.Coprime.symm
      apply (pr p hp).coprime_iff_not_dvd.mpr
      intro hd
      rcases (pr p hp).dvd_mul.mp hd with hd | hd
      · have h := (prime p hp).2.2
        simp only [mem_insert, mem_singleton] at h
        simp only [fixedProduct, (pr p hp).dvd_mul,
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 5),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 7),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 13),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 17),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 19),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 103),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 617),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 398581)] at hd
        tauto
      · exact avoid p hp hd
    have balanceCop : (fixedProduct*absent).Coprime (2^(a+1)*3^9*(∏ p ∈ P,p)) :=
      ((c2.pow_right _).mul_right (c3.pow_right _)).mul_right (Nat.Coprime.prod_right cp)
    have eligible (p : ℕ) (hp : p ∈ P) : candidates absent p = true := by
      apply candidate_of_prime (pr p hp) (lower p hp)
      have dv : p+1 ∣ 2^(a+1)*3^9*(∏ p ∈ P,p) := by
        rw [← E]
        exact (dvd_prod_of_mem (fun x : ℕ => x+1) hp).mul_left _
      exact ((cp p hp).mul_right (balanceCop.of_dvd_right dv)).symm.gcd_eq_one
    obtain ⟨closed,_,inject,_,_,_,_,_⟩ := facts (fun p hp => ⟨pr p hp,(prime p hp).2.1⟩)
      (prime_dvd_prime_pow (e:=9) Nat.prime_three) E
    obtain ⟨g,hg⟩ := exists_child {3}
    have mem (p : ℕ) (hp : p ∈ P) (h1 : g p ≠ 1) : g p ∈ P := by
      obtain ⟨hc,h2,h3⟩ := (hg p).2.2.1 h1
      exact closed _ hc h2 h3 p hp (hg p).1
    have edges (p : ℕ) (hp : p ∈ P) (hgP : g p ∈ P) : 2*g p ∣ p+1 :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.coprime_primes Nat.prime_two (pr _ hgP)).mpr (prime _ hgP).2.1.symm)
        (even p hp) (hg p).1
    have inj (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (hgP : g p ∈ P) (he : g p = g r) :
        p = r := by
      have nc : g p ≠ 1 := fun e => Nat.not_prime_one (e ▸ pr _ hgP)
      obtain ⟨hc,h2,h3⟩ := (hg p).2.2.1 nc
      exact inject _ hc h2 h3 p hp r hr (hg p).1 (he ▸ (hg r).1)
    have shape (p : ℕ) (hp : p ∈ P) (terminal : g p ∉ P) :
        ∃ i j : ℕ, 0 < i ∧ p+1 = 2^i*3^j := by
      have eq : g p = 1 := by_contra fun h => terminal (mem p hp h)
      obtain ⟨i,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p+1) (z := 3) (by omega)
        (fun c hc h2 hd => mem_singleton.mp ((hg p).2.1 eq c hc h2 hd))
      refine ⟨i,j,?_,he⟩
      by_contra! hi
      have iz : i = 0 := by omega
      rw [iz,pow_zero,one_mul] at he
      have hd := even p hp
      rw [he] at hd
      exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)
    have charge : (∑ p ∈ P, costAux 10 (p+1)) ≤ cap :=
      (sum_le_sum (fun p hp => (Nat.prime_three.pow_dvd_iff_le_factorization
          (show p+1 ≠ 0 by omega)).mp (costAux_dvd 10 (p+1)))).trans budget
    have lt := normalized_obstruction_at absent a cap cap_le P g ha (fun p hp => (pr p hp).two_le)
      eligible edges (fun p hp hm => Nat.le_of_dvd (by omega) (edges p hp hm)) inj shape charge num
    have hY : (0 : ℚ) < ∏ p ∈ P, (p:ℚ) :=
      prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
    have castE := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at castE
    rw [pow_succ (2:ℚ) a] at castE
    have bad : (1 + 1/(2:ℚ)^a) * (2^15/3^9) * (∏ p ∈ P, factor p) = 2 := by
      simp only [factor, prod_div_distrib]
      field_simp
      linarith only [castE]
    exact (ne_of_lt lt) bad





  have odd_three_seed {a : ℕ} (ha : a % 6 = 3) : 9 ∣ 2^a + 1 := by
    have aux (k : ℕ) : 9 ∣ 2^(3+6*k)+1 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [show 3+6*(k+1) = (3+6*k)+6 by omega, pow_add]
        norm_num
        omega
    have eq : a=3+6*(a/6) := by omega
    exact eq ▸ aux (a/6)

  have seed_two_charges {a : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 3)
      (E : (2^a+1)*2^15*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^9*(∏ p ∈ P,p))
      (seed : 9 ∣ 2^a+1) : (∑ p ∈ P,(p+1).factorization 3) ≤ 7 := by
    have dn : (3^2*(∏ p ∈ P,(p+1))) ∣ 2^(a+1)*3^9*(∏ p ∈ P,p) := by
      rw [← E]
      obtain ⟨k,hk⟩ := seed
      refine ⟨k*2^15,?_⟩
      rw [hk]
      ring
    have hp0 (p : ℕ) (hp : p ∈ P) := (prime p hp).1.ne_zero
    have hn : (∏ p ∈ P,p) ≠ 0 := prod_ne_zero_iff.mpr hp0
    have hs (p : ℕ) (_ : p ∈ P) : p+1 ≠ 0 := by omega
    have hsn : (∏ p ∈ P,(p+1)) ≠ 0 := prod_ne_zero_iff.mpr hs
    have v := (Nat.factorization_le_iff_dvd (mul_ne_zero (by decide) hsn) (by positivity)).mpr dn 3
    have hp (q : ℕ) (hq : q ∈ P) : q.factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => (prime q hq).2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime q hq).1).mp h).symm)
    have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
    have hz : ∑ q ∈ P, q.factorization 3 = 0 := sum_eq_zero hp
    rw [Nat.factorization_mul (by decide) hsn, Finsupp.add_apply,
      Nat.factorization_prod_apply hs, Nat.factorization_pow_self Nat.prime_three,
      Nat.factorization_mul (by positivity) hn, Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_prod_apply hp0,
      Nat.factorization_pow_self Nat.prime_three, htwo, hz] at v
    omega

  have exclude_three_mod_six_aux {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13)
      (h23 : ¬23 ∣ n) (h31 : ¬31 ∣ n) (ha : padicValNat 2 n % 6 = 3)
      (nums : ∀ k ∈ ({11,43,47,53,71,127,211,283,421} : Finset ℕ),
        boundWithBudget (23*31*k) 7 < 2*scale)
      (extra : boundWithBudget (23*31*751*29*37*41*1033*3697*12451*18523) 7 < 2*scale) : False := by
    classical
    let a := padicValNat 2 n
    obtain ⟨P,sub,pr,E,_⟩ := OMA.E1052.Thirteen.saturated hn unique he
    have hp (p : ℕ) (h : p∈P) := (pr p h).1
    have p3 (p : ℕ) (h : p∈P) : p ≠ 3 :=
      fun e => (pr p h).2.2 (mem_insert.mpr (Or.inl e))
    have budget := seed_two_charges (fun p h => ⟨hp p h,p3 p h⟩) E (odd_three_seed ha)
    have hit (m : ℕ) (c2 : (fixedProduct*m).Coprime 2) (c3 : (fixedProduct*m).Coprime 3)
        (cert : boundWithBudget m 7 < 2*scale) : ∃ p ∈ P, p ∣ m := by
      by_contra! missing
      exact saturated_impossible_at (by decide : 7 ≤ 9) pr E budget c2 c3 missing cert
    have no23 : 23 ∉ P := fun h => h23 (Nat.dvd_of_mem_primeFactors (sub h))
    have no31 : 31 ∉ P := fun h => h31 (Nat.dvd_of_mem_primeFactors (sub h))
    have get (k : ℕ) (hk : k.Prime) (c2 : (fixedProduct*(23*31*k)).Coprime 2)
        (c3 : (fixedProduct*(23*31*k)).Coprime 3) (mem : k∈({11,43,47,53,71,127,211,283,421}:Finset ℕ)) :
        k ∈ P := by
      obtain ⟨p,pm,d⟩ := hit _ c2 c3 (nums k mem)
      have pp := hp p pm
      rcases pp.dvd_mul.mp d with d | d
      · rcases pp.dvd_mul.mp d with d | d
        · exact False.elim (no23 (((Nat.prime_dvd_prime_iff_eq pp (by norm_num)).mp d) ▸ pm))
        · exact False.elim (no31 (((Nat.prime_dvd_prime_iff_eq pp (by norm_num)).mp d) ▸ pm))
      · exact ((Nat.prime_dvd_prime_iff_eq pp hk).mp d) ▸ pm
    have m11 := get 11 (by norm_num) (by decide) (by decide) (by decide)
    have m43 := get 43 (by norm_num) (by decide) (by decide) (by decide)
    have m47 := get 47 (by norm_num) (by decide) (by decide) (by decide)
    have m53 := get 53 (by norm_num) (by decide) (by decide) (by decide)
    have m71 := get 71 (by norm_num) (by decide) (by decide) (by decide)
    have m127 := get 127 (by norm_num) (by decide) (by decide) (by decide)
    have m211 := get 211 (by norm_num) (by decide) (by decide) (by decide)
    have m283 := get 283 (by norm_num) (by decide) (by decide) (by decide)
    have m421 := get 421 (by norm_num) (by decide) (by decide) (by decide)
    obtain ⟨closed,_,inj,_,_,sq,_,_⟩ := facts (fun p h => ⟨hp p h,(pr p h).2.1⟩)
      (prime_dvd_prime_pow (e:=9) Nat.prime_three) E
    have core_avoid (p q : ℕ) (pq : q.Prime) (q2 : q ≠ 2) (q3 : q ∉ ({3}:Finset ℕ))
        (qf : q ∈ ({3,5,7,13,17,19,103,617,398581}:Finset ℕ)) (d : q ∣ p+1) : p∉P := by
      intro mem
      exact (pr q (closed q pq q2 q3 p mem d)).2.2 qf
    have no29 := core_avoid 29 5 (by norm_num) (by decide) (by decide) (by decide) (by decide)
    have no37 := core_avoid 37 19 (by norm_num) (by decide) (by decide) (by decide) (by decide)
    have no41 := core_avoid 41 7 (by norm_num) (by decide) (by decide) (by decide) (by decide)
    have no11s (p : ℕ) (dif : p≠43) (d : 11 ∣ p+1) : p ∉ P :=
      fun pm => dif (inj 11 (by norm_num) (by decide) (by decide) p pm 43 m43 d (by decide))
    have no1033 := no11s 1033 (by decide) (by decide)
    have no12451 := no11s 12451 (by decide) (by decide)
    have no18523 := no11s 18523 (by decide) (by decide)
    have no3697 : 3697 ∉ P :=
      fun h => sq 43 (by norm_num) (by decide) (by decide) 3697 h (by decide)
    have m751 : 751 ∈ P := by
      obtain ⟨p,pm,hd⟩ := hit _ (by decide) (by decide) extra
      have pp := hp p pm
      simp only [pp.dvd_mul,
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 23),
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 31),
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 751),
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 29),
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 37),
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 41),
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 1033),
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 3697),
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 12451),
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 18523)] at hd
      rcases hd with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h <;> subst p
      · exact False.elim (no23 pm)
      · exact False.elim (no31 pm)
      · exact pm
      · exact False.elim (no29 pm)
      · exact False.elim (no37 pm)
      · exact False.elim (no41 pm)
      · exact False.elim (no1033 pm)
      · exact False.elim (no3697 pm)
      · exact False.elim (no12451 pm)
      · exact False.elim (no18523 pm)
    let F : Finset ℕ := {11,43,47,53,71,127,211,283,421,751}
    have fs : F ⊆ P := by
      intro x hx
      simp only [F,mem_insert,mem_singleton] at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h <;> subst x <;> assumption
    have small : (2:ℚ) < (2^15/3^9) * ∏ p ∈ F, factor p := by decide +kernel
    have le := prod_le_prod_of_subset_of_one_le (f:=factor) fs (fun p _ => factor_nonneg p)
      (fun p h _ => by
        have pos : (0:ℚ) < p := by exact_mod_cast (hp p h).pos
        exact (le_div_iff₀ pos).mpr (by linarith))
    have lt : (2:ℚ) < (2^15/3^9)*(∏ p ∈ P,factor p) :=
      small.trans_le (mul_le_mul_of_nonneg_left le (by norm_num))
    have py : (0 : ℚ) < ∏ p ∈ P, (p:ℚ) := prod_pos fun p h => by exact_mod_cast (hp p h).pos
    have castE := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at castE
    change ((2:ℚ)^a + 1) * 2^15 * (∏ p ∈ P, ((p:ℚ)+1)) = 2^(a+1)*3^9*(∏ p ∈ P, (p:ℚ)) at castE
    rw [pow_succ (2:ℚ) a] at castE
    have eq : (1 + 1/(2:ℚ)^a) * ((2^15/3^9)*(∏ p ∈ P, factor p)) = 2 := by
      simp only [factor, prod_div_distrib]
      field_simp
      linarith only [castE]
    have pos : (0:ℚ) ≤ 1/(2:ℚ)^a := by positivity
    have big := le_mul_of_one_le_left (by linarith : (0:ℚ) ≤ (2^15/3^9)*(∏ p ∈ P, factor p))
      (by linarith : (1:ℚ) ≤ 1+1/2^a)
    linarith only [eq,lt,big]



  have odd3_num_11 : boundWithBudget (23*31*11) 7 = 1803399114770 := by decide +kernel

  have odd3_num_43 : boundWithBudget (23*31*43) 7 = 1967033360898 := by decide +kernel

  have odd3_num_47 : boundWithBudget (23*31*47) 7 = 1969865993121 := by decide +kernel

  have odd3_num_53 : boundWithBudget (23*31*53) 7 = 1978689315398 := by decide +kernel

  have odd3_num_71 : boundWithBudget (23*31*71) 7 = 1987506038765 := by decide +kernel

  have odd3_num_127 : boundWithBudget (23*31*127) 7 = 1987673889973 := by decide +kernel

  have odd3_num_211 : boundWithBudget (23*31*211) 7 = 1990732485633 := by decide +kernel

  have odd3_num_283 : boundWithBudget (23*31*283) 7 = 1997032893066 := by decide +kernel

  have odd3_num_421 : boundWithBudget (23*31*421) 7 = 1999382715668 := by decide +kernel

  have odd3_num_751 : boundWithBudget (23*31*751*29*37*41*1033*3697*12451*18523) 7 = 1999981832023 := by decide +kernel





  have odd_multiple_of_three_forces_23_or_31 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13)
      (ha : padicValNat 2 n % 6 = 3) : 23 ∣ n ∨ 31 ∣ n := by
    by_contra! missing
    apply exclude_three_mod_six_aux hn unique he missing.1 missing.2 ha
    · intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with h|h|h|h|h|h|h|h|h <;> subst q <;>
        first | (rw [odd3_num_11]; decide) | (rw [odd3_num_43]; decide)
              | (rw [odd3_num_47]; decide) | (rw [odd3_num_53]; decide)
              | (rw [odd3_num_71]; decide) | (rw [odd3_num_127]; decide)
              | (rw [odd3_num_211]; decide) | (rw [odd3_num_283]; decide)
              | (rw [odd3_num_421]; decide)
    · rw [odd3_num_751]
      decide





  have fixed71_numerical : bound (23*31*37*41*71*4201) = 1999951866073 := by decide +kernel


  have exponent_thirteen_forces_23_or_31_or_71 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13) :
      23 ∣ n ∨ 31 ∣ n ∨ 71 ∣ n := by
    classical
    by_contra! missing
    obtain ⟨P,sub,pr,E,budget⟩ := OMA.E1052.Thirteen.saturated hn unique he
    have hp (p : ℕ) (h : p∈P) := (pr p h).1
    have hit (m : ℕ) (c2 : (fixedProduct*m).Coprime 2) (c3 : (fixedProduct*m).Coprime 3)
        (cert : bound m < 2*scale) : ∃ p ∈ P, p ∣ m := by
      by_contra! none
      exact saturated_impossible pr E budget c2 c3 none cert
    have no23 : 23 ∉ P := fun h => missing.1 (Nat.dvd_of_mem_primeFactors (sub h))
    have no31 : 31 ∉ P := fun h => missing.2.1 (Nat.dvd_of_mem_primeFactors (sub h))
    have no71 : 71 ∉ P := fun h => missing.2.2 (Nat.dvd_of_mem_primeFactors (sub h))
    have m43 : 43 ∈ P := by
      obtain ⟨p,pm,dp⟩ := hit (23*31*43) (by decide) (by decide) (by rw [no23_31_43_numeric]; decide)
      have pp := hp p pm
      simp only [pp.dvd_mul,
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 23),
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 31),
        Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 43)] at dp
      rcases dp with (h|h)|h <;> subst p
      · exact False.elim (no23 pm)
      · exact False.elim (no31 pm)
      · exact pm
    obtain ⟨closed,_,inj,_,_,_,_,_⟩ := facts (fun p h => ⟨hp p h,(pr p h).2.1⟩)
      (prime_dvd_prime_pow (e:=9) Nat.prime_three) E
    have no37 : 37 ∉ P := fun h => (pr 19 (closed 19 (by norm_num) (by decide) (by decide) 37 h (by decide))).2.2 (by decide)
    have no41 : 41 ∉ P := fun h => (pr 7 (closed 7 (by norm_num) (by decide) (by decide) 41 h (by decide))).2.2 (by decide)
    have no4201 : 4201 ∉ P := fun h => (by decide : (4201:ℕ) ≠ 43)
      (inj 11 (by norm_num) (by decide) (by decide) 4201 h 43 m43 (by decide) (by decide))
    obtain ⟨p,pm,dp⟩ := hit (23*31*37*41*71*4201) (by decide) (by decide) (by rw [fixed71_numerical]; decide)
    have pp := hp p pm
    simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 23),
      Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 31),
      Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 37),
      Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 41),
      Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 71),
      Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 4201)] at dp
    rcases dp with ((((h|h)|h)|h)|h)|h <;> subst p
    · exact no23 pm
    · exact no31 pm
    · exact no37 pm
    · exact no41 pm
    · exact no71 pm
    · exact no4201 pm
  obtain ⟨d11,known⟩ := forced_primes_of_exponent_thirteen_strong hn unique he
  refine ⟨d11,?_⟩
  by_cases d23 : 23 ∣ n
  · exact Or.inl d23
  by_cases d31 : 31 ∣ n
  · exact Or.inr (Or.inl d31)
  obtain ⟨d43,d47,d53⟩ := (known.resolve_left d23).resolve_left d31
  have d71 := ((exponent_thirteen_forces_23_or_31_or_71 hn unique he).resolve_left d23).resolve_left d31
  refine Or.inr (Or.inr ⟨d43,d47,d53,d71,?_,exponent_not_five_mod_ten hn unique he d23 d31⟩)
  exact fun ha => d31 ((odd_multiple_of_three_forces_23_or_31 hn unique he ha).resolve_left d23)

end OMA.ChainCertificate

/- Five additional exponent exclusions for the exponent-thirteen family. -/
namespace SeedExclusions
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem seed_conflict {a q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq19 : q ≠ 19)
    (hd : q ∣ 2^a+1) (hfive : 5 ∣ q+1) : False := by
  obtain ⟨child,seed,unique,_,_,_,core,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have hbig := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 hbig (by decide)
  have hqP := seed q hq hq2 (by simpa using hq3) hd
  exact hq19 (unique 5 (by norm_num) (by decide) (by decide) q hqP 19 h19 hfive (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_3391 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*3391) ≠ 3391 := by
  intro ha
  have hd : 120848459 ∣ 1+2^3391 := by decide +kernel
  have he := one_add_pow_dvd_of_odd_mul (z:=2) ha
  apply seed_conflict hP E (q:=120848459) (by norm_num) (by decide) (by decide) (by decide)
  · simpa [Nat.add_comm] using hd.trans he
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_6011 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*6011) ≠ 6011 := by
  intro ha
  have hd : 30042979 ∣ 1+2^6011 := by decide +kernel
  have he := one_add_pow_dvd_of_odd_mul (z:=2) ha
  apply seed_conflict hP E (q:=30042979) (by norm_num) (by decide) (by decide) (by decide)
  · simpa [Nat.add_comm] using hd.trans he
  · decide


theorem seed_child_conflict {a q r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hr19 : r ≠ 19)
    (hd : q ∣ 2^a+1) (hrd : r ∣ q+1) (hfive : 5 ∣ r+1) : False := by
  obtain ⟨child,seed,unique,_,_,_,core,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have hbig := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 hbig (by decide)
  have hqP := seed q hq hq2 (by simpa using hq3) hd
  have hrP := child r hr hr2 (by simpa using hr3) q hqP hrd
  exact hr19 (unique 5 (by norm_num) (by decide) (by decide) r hrP 19 h19 hfive (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_288307 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*288307) ≠ 288307 := by
  intro ha
  have hd : 4612913 ∣ 1+2^288307 := by decide +kernel
  have he := one_add_pow_dvd_of_odd_mul (z:=2) ha
  apply seed_child_conflict hP E (q:=4612913) (r:=29)
    (by norm_num) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
  · simpa [Nat.add_comm] using hd.trans he
  · decide
  · decide


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_770047 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*770047) ≠ 770047 := by
  intro ha
  have hd : 12320753 ∣ 1+2^770047 := by decide +kernel
  have he := one_add_pow_dvd_of_odd_mul (z:=2) ha
  apply seed_child_conflict hP E (q:=12320753) (r:=2053459)
    (by norm_num) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
  · simpa [Nat.add_comm] using hd.trans he
  · decide
  · decide


set_option maxHeartbeats 4000000 in
theorem prime_767100843530611 : Nat.Prime 767100843530611 := by
  refine lucas_primality 767100843530611 (3 : ZMod 767100843530611) ?_ (fun r hr hd => ?_)
  · rw [show 767100843530611-1 = 767100843530610 by norm_num]
    reduce_mod_char
  · have e : 767100843530611-1 = [2,3,5,781567,32716361].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hrx
      subst h1
      rw [show (767100843530611-1)/2 = 383550421765305 by norm_num]
      have h2 : (3 : ZMod 767100843530611)^383550421765305 = ((767100843530610 : ℕ) : ZMod 767100843530611) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hrx
      subst h1
      rw [show (767100843530611-1)/3 = 255700281176870 by norm_num]
      have h2 : (3 : ZMod 767100843530611)^255700281176870 = ((145909774714743 : ℕ) : ZMod 767100843530611) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hrx
      subst h1
      rw [show (767100843530611-1)/5 = 153420168706122 by norm_num]
      have h2 : (3 : ZMod 767100843530611)^153420168706122 = ((435310580434184 : ℕ) : ZMod 767100843530611) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hrx
      subst h1
      rw [show (767100843530611-1)/781567 = 981490830 by norm_num]
      have h2 : (3 : ZMod 767100843530611)^981490830 = ((189527875843599 : ℕ) : ZMod 767100843530611) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hrx
      subst h1
      rw [show (767100843530611-1)/32716361 = 23447010 by norm_num]
      have h2 : (3 : ZMod 767100843530611)^23447010 = ((708361974720654 : ℕ) : ZMod 767100843530611) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_781567 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*781567) ≠ 781567 := by
  intro ha
  have hd : 767100843530611 ∣ 1+2^781567 := by decide +kernel
  have he := one_add_pow_dvd_of_odd_mul (z:=2) ha
  apply seed_child_conflict hP E (q:=767100843530611) (r:=859)
    prime_767100843530611 (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
  · simpa [Nat.add_comm] using hd.trans he
  · decide
  · decide


theorem unitary_exclusions {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) :
    padicValNat 2 n % 6782 ≠ 3391 ∧ padicValNat 2 n % 12022 ≠ 6011 := by
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    exact hr3 ((unique r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn.2.ne'⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at bal
  exact ⟨exclude_3391 hP bal,exclude_6011 hP bal⟩


theorem odd_dvd_mod {a d : ℕ} (hd : 0 < d) (ha : Odd a) (hdiv : d ∣ a) :
    a % (2*d) = d := by
  obtain ⟨k,rfl⟩ := hdiv
  obtain ⟨j,hj⟩ := Nat.Odd.of_mul_right ha
  rw [hj, show d*(2*j+1) = (2*d)*j+d by ring]
  simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : d < 2*d)]

theorem odd_exponent_divisor_exclusions {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) (ha : Odd (padicValNat 2 n)) :
    ¬3391 ∣ padicValNat 2 n ∧ ¬6011 ∣ padicValNat 2 n := by
  obtain ⟨h1,h2⟩ := unitary_exclusions hn unique he
  exact ⟨fun hd => h1 (odd_dvd_mod (by decide) ha hd),
    fun hd => h2 (odd_dvd_mod (by decide) ha hd)⟩

theorem unitary_all_exclusions {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) :
    ∀ d ∈ ({3391,6011,288307,770047,781567} : Finset ℕ),
      padicValNat 2 n % (2*d) ≠ d := by
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    exact hr3 ((unique r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn.2.ne'⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at bal
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact exclude_3391 hP bal
  · exact exclude_6011 hP bal
  · exact exclude_288307 hP bal
  · exact exclude_770047 hP bal
  · exact exclude_781567 hP bal

theorem odd_exponent_all_divisor_exclusions {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) (ha : Odd (padicValNat 2 n)) :
    ∀ d ∈ ({3391,6011,288307,770047,781567} : Finset ℕ), ¬d ∣ padicValNat 2 n := by
  intro d hd hdiv
  have pos : 0 < d := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  exact unitary_all_exclusions hn unique he d hd (odd_dvd_mod pos ha hdiv)


end SeedExclusions

namespace SmallSeedExclusions
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_1327 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*1327) ≠ 1327 := by
  intro ha
  have hd0 : 7963 ∣ 1+2^1327 := by decide +kernel
  have hd : 7963 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h7963 := seed 7963 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h11 := child 11 (by norm_num) (by decide) (by decide) 7963 h7963 (by decide)
  have h181 := child 181 (by norm_num) (by decide) (by decide) 7963 h7963 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h103 := child 103 (by norm_num) (by decide) (by decide) 617 h617 (by decide)
  have h7 := child 7 (by norm_num) (by decide) (by decide) 181 h181 (by decide)
  have h13 := child 13 (by norm_num) (by decide) (by decide) 181 h181 (by decide)
  have bad := unique 13 (by norm_num) (by decide) (by decide) 103 h103 181 h181 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_1567 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*1567) ≠ 1567 := by
  intro ha
  have hd0 : 9403 ∣ 1+2^1567 := by decide +kernel
  have hd : 9403 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h9403 := seed 9403 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h2351 := child 2351 (by norm_num) (by decide) (by decide) 9403 h9403 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h103 := child 103 (by norm_num) (by decide) (by decide) 617 h617 (by decide)
  exact squarefree 7 (by norm_num) (by decide) (by decide) 2351 h2351 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_1987 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*1987) ≠ 1987 := by
  intro ha
  have hd0 : 11923 ∣ 1+2^1987 := by decide +kernel
  have hd : 11923 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h11923 := seed 11923 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h11 := child 11 (by norm_num) (by decide) (by decide) 11923 h11923 (by decide)
  have h271 := child 271 (by norm_num) (by decide) (by decide) 11923 h11923 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h103 := child 103 (by norm_num) (by decide) (by decide) 617 h617 (by decide)
  have bad := unique 17 (by norm_num) (by decide) (by decide) 271 h271 398581 h398581 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_2203 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*2203) ≠ 2203 := by
  intro ha
  have hd0 : 13219 ∣ 1+2^2203 := by decide +kernel
  have hd : 13219 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h13219 := seed 13219 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 13219 h13219 (by decide)
  have h661 := child 661 (by norm_num) (by decide) (by decide) 13219 h13219 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 19 h19 13219 h13219 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_2347 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*2347) ≠ 2347 := by
  intro ha
  have hd0 : 14083 ∣ 1+2^2347 := by decide +kernel
  have hd : 14083 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h14083 := seed 14083 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h7 := child 7 (by norm_num) (by decide) (by decide) 14083 h14083 (by decide)
  have h503 := child 503 (by norm_num) (by decide) (by decide) 14083 h14083 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h103 := child 103 (by norm_num) (by decide) (by decide) 617 h617 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 503 h503 14083 h14083 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_2551 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*2551) ≠ 2551 := by
  intro ha
  have hd0 : 15307 ∣ 1+2^2551 := by decide +kernel
  have hd : 15307 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h15307 := seed 15307 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h43 := child 43 (by norm_num) (by decide) (by decide) 15307 h15307 (by decide)
  have h89 := child 89 (by norm_num) (by decide) (by decide) 15307 h15307 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h103 := child 103 (by norm_num) (by decide) (by decide) 617 h617 (by decide)
  have h11 := child 11 (by norm_num) (by decide) (by decide) 43 h43 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 89 h89 19 h19 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_2851 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*2851) ≠ 2851 := by
  intro ha
  have hd0 : 17107 ∣ 1+2^2851 := by decide +kernel
  have hd : 17107 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h17107 := seed 17107 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h7 := child 7 (by norm_num) (by decide) (by decide) 17107 h17107 (by decide)
  have h13 := child 13 (by norm_num) (by decide) (by decide) 17107 h17107 (by decide)
  have h47 := child 47 (by norm_num) (by decide) (by decide) 17107 h17107 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h103 := child 103 (by norm_num) (by decide) (by decide) 617 h617 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 17107 h17107 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_1021 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*1021) ≠ 1021 := by
  intro ha
  have hd0 : 18379 ∣ 1+2^1021 := by decide +kernel
  have hd : 18379 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h18379 := seed 18379 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 18379 h18379 (by decide)
  have h919 := child 919 (by norm_num) (by decide) (by decide) 18379 h18379 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 19 h19 18379 h18379 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_3307 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*3307) ≠ 3307 := by
  intro ha
  have hd0 : 19843 ∣ 1+2^3307 := by decide +kernel
  have hd : 19843 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h19843 := seed 19843 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  exact squarefree 11 (by norm_num) (by decide) (by decide) 19843 h19843 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_3547 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*3547) ≠ 3547 := by
  intro ha
  have hd0 : 21283 ∣ 1+2^3547 := by decide +kernel
  have hd : 21283 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h21283 := seed 21283 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have bad := unique 17 (by norm_num) (by decide) (by decide) 21283 h21283 398581 h398581 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_3583 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*3583) ≠ 3583 := by
  intro ha
  have hd0 : 21499 ∣ 1+2^3583 := by decide +kernel
  have hd : 21499 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h21499 := seed 21499 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  exact squarefree 5 (by norm_num) (by decide) (by decide) 21499 h21499 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_3631 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*3631) ≠ 3631 := by
  intro ha
  have hd0 : 21787 ∣ 1+2^3631 := by decide +kernel
  have hd : 21787 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h21787 := seed 21787 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h13 := child 13 (by norm_num) (by decide) (by decide) 21787 h21787 (by decide)
  have h419 := child 419 (by norm_num) (by decide) (by decide) 21787 h21787 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h103 := child 103 (by norm_num) (by decide) (by decide) 617 h617 (by decide)
  have h7 := child 7 (by norm_num) (by decide) (by decide) 13 h13 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 419 h419 19 h19 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_3691 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*3691) ≠ 3691 := by
  intro ha
  have hd0 : 22147 ∣ 1+2^3691 := by decide +kernel
  have hd : 22147 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h22147 := seed 22147 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  exact squarefree 7 (by norm_num) (by decide) (by decide) 22147 h22147 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_1621 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*1621) ≠ 1621 := by
  intro ha
  have hd0 : 29179 ∣ 1+2^1621 := by decide +kernel
  have hd : 29179 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h29179 := seed 29179 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 29179 h29179 (by decide)
  have h1459 := child 1459 (by norm_num) (by decide) (by decide) 29179 h29179 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 19 h19 29179 h29179 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_6163 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*6163) ≠ 6163 := by
  intro ha
  have hd0 : 36979 ∣ 1+2^6163 := by decide +kernel
  have hd : 36979 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h36979 := seed 36979 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 36979 h36979 (by decide)
  exact squarefree 43 (by norm_num) (by decide) (by decide) 36979 h36979 (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_2221 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*2221) ≠ 2221 := by
  intro ha
  have hd0 : 39979 ∣ 1+2^2221 := by decide +kernel
  have hd : 39979 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h39979 := seed 39979 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 39979 h39979 (by decide)
  have h1999 := child 1999 (by norm_num) (by decide) (by decide) 39979 h39979 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 19 h19 39979 h39979 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_6991 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*6991) ≠ 6991 := by
  intro ha
  have hd0 : 41947 ∣ 1+2^6991 := by decide +kernel
  have hd : 41947 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h41947 := seed 41947 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h10487 := child 10487 (by norm_num) (by decide) (by decide) 41947 h41947 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h103 := child 103 (by norm_num) (by decide) (by decide) 617 h617 (by decide)
  have bad := unique 19 (by norm_num) (by decide) (by decide) 10487 h10487 398581 h398581 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_7963 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*7963) ≠ 7963 := by
  intro ha
  have hd0 : 47779 ∣ 1+2^7963 := by decide +kernel
  have hd : 47779 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h47779 := seed 47779 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 47779 h47779 (by decide)
  have h2389 := child 2389 (by norm_num) (by decide) (by decide) 47779 h47779 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 19 h19 47779 h47779 (by decide) (by decide)
  norm_num at bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exclude_8167 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) :
    a % (2*8167) ≠ 8167 := by
  intro ha
  have hd0 : 49003 ∣ 1+2^8167 := by decide +kernel
  have hd : 49003 ∣ 2^a+1 := by
    simpa [Nat.add_comm] using hd0.trans (one_add_pow_dvd_of_odd_mul (z:=2) ha)
  obtain ⟨child,seed,unique,seedFree,_,squarefree,core,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have h398581 := core 398581 (by norm_num) (by decide) (by decide) (by decide)
  have h49003 := seed 49003 (by norm_num) (by decide) (by decide) hd
  have h17 := child 17 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h617 := child 617 (by norm_num) (by decide) (by decide) 398581 h398581 (by decide)
  have h12251 := child 12251 (by norm_num) (by decide) (by decide) 49003 h49003 (by decide)
  have h5 := child 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide)
  have h103 := child 103 (by norm_num) (by decide) (by decide) 617 h617 (by decide)
  have h1021 := child 1021 (by norm_num) (by decide) (by decide) 12251 h12251 (by decide)
  have h13 := child 13 (by norm_num) (by decide) (by decide) 103 h103 (by decide)
  have h7 := child 7 (by norm_num) (by decide) (by decide) 1021 h1021 (by decide)
  have h73 := child 73 (by norm_num) (by decide) (by decide) 1021 h1021 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 1021 h1021 (by decide) (by decide)
  norm_num at bad

theorem unitary_all_exclusions {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) :
    ∀ d ∈ ({1327,1567,1987,2203,2347,2551,2851,1021,3307,3547,3583,3631,3691,1621,6163,2221,6991,7963,8167} : Finset ℕ),
      padicValNat 2 n % (2*d) ≠ d := by
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    exact hr3 ((unique r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn.2.ne'⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at bal
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_1327 hP bal
  · exact exclude_1567 hP bal
  · exact exclude_1987 hP bal
  · exact exclude_2203 hP bal
  · exact exclude_2347 hP bal
  · exact exclude_2551 hP bal
  · exact exclude_2851 hP bal
  · exact exclude_1021 hP bal
  · exact exclude_3307 hP bal
  · exact exclude_3547 hP bal
  · exact exclude_3583 hP bal
  · exact exclude_3631 hP bal
  · exact exclude_3691 hP bal
  · exact exclude_1621 hP bal
  · exact exclude_6163 hP bal
  · exact exclude_2221 hP bal
  · exact exclude_6991 hP bal
  · exact exclude_7963 hP bal
  · exact exclude_8167 hP bal


end SmallSeedExclusions

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3

/-- The branch containing at least one of 23 and 31. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159, 173, 181, 200,
        213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296, 301, 305, 309, 311, 327,
        329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    11 ∣ n → (23 ∣ n ∨ 31 ∣ n) → (∀ d ∈ (({3391,6011,288307,770047,781567} : Finset ℕ) ∪ {1327,1567,1987,2203,2347,2551,2851,1021,3307,3547,3583,3631,3691,1621,6163,2221,6991,7963,8167}), padicValNat 2 n % (2*d) ≠ d) → padicValNat 2 n ≤ A

/-- When 23 and 31 are absent, all of 43, 47 and 53 are forced in addition to 11. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159, 173, 181, 200,
        213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296, 301, 305, 309, 311, 327,
        329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    11 ∣ n → ¬23 ∣ n → ¬31 ∣ n → 43 ∣ n → 47 ∣ n → 53 ∣ n → 71 ∣ n → padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 10 ≠ 5 → (∀ d ∈ (({3391,6011,288307,770047,781567} : Finset ℕ) ∪ {1327,1567,1987,2203,2347,2551,2851,1021,3307,3547,3583,3631,3691,1621,6163,2221,6991,7963,8167}), padicValNat 2 n % (2*d) ≠ d) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, fun n hn unique he h₁ h₂ h₃ => ?_⟩
  obtain ⟨d11,choice⟩ := OMA.ChainCertificate.exponent_thirteen_cases hn unique he
  have excluded : ∀ d ∈ (({3391,6011,288307,770047,781567} : Finset ℕ) ∪ {1327,1567,1987,2203,2347,2551,2851,1021,3307,3547,3583,3631,3691,1621,6163,2221,6991,7963,8167}), padicValNat 2 n % (2*d) ≠ d := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · exact SeedExclusions.unitary_all_exclusions hn unique he d h
    · exact SmallSeedExclusions.unitary_all_exclusions hn unique he d h
  by_cases h : 23 ∣ n ∨ 31 ∣ n
  · exact (hA n hn unique he h₁ h₂ h₃ d11 h excluded).trans (le_max_left _ _)
  · obtain ⟨a,b⟩ := not_or.mp h
    obtain ⟨d43,d47,d53,d71,m6,m10⟩ := (choice.resolve_left a).resolve_left b
    exact (hB n hn unique he h₁ h₂ h₃ d11 a b d43 d47 d53 d71 m6 m10 excluded).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3
