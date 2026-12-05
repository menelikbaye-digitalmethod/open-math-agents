import OMAReductions.R_arxiv_2511_19744_R1_H2_R1
import Mathlib

/-!
# Testing the Toda-prime conjecture by iterating from 273

Fix one odd prime r that is allowed to be a Toda prime. Start at 273.
At each stage adjoin, by taking an lcm, every other odd prime p for which
p−1 divides four times the current stage. Every stage divides every multiple
of 273 whose Toda primes are confined to r. Conversely, a stationary stage
is itself a counterexample to the assigned step. Its Toda primes are confined
to r, and all but possibly r among the eight primes of the parent step divide it.

Thus the assigned statement is equivalent to growth of these explicitly
defined sequences. H1 treats the eight exclusions that affect the first
enlargement. In H2, every first-generation candidate enters the sequence.
The two hypotheses concern divisors and primes only. Two disjoint finite
forcing chains prove the conclusion unconditionally through 10^100.
-/

namespace OMA.R_arxiv_2511_19744_R1_H2_R1_H2_R2

open Finset OMA.S_arxiv_2511_19744

def H1 : Prop := ∀ r ∈ ({5,29,43,53,79,157,547,1093} : Finset ℕ),
  let step := fun m : ℕ =>
    let primes := ((4*m).divisors.image (·+1)).filter (fun p => p.Prime ∧ Odd p)
    Nat.lcm m ((primes.erase r).lcm id)
  ∀ k : ℕ, step^[k] 273 < step^[k+1] 273

def H2 : Prop := ∀ r : ℕ, r.Prime → Odd r → r ∉ ({5,29,43,53,79,157,547,1093} : Finset ℕ) →
  let step := fun m : ℕ =>
    let primes := ((4*m).divisors.image (·+1)).filter (fun p => p.Prime ∧ Odd p)
    Nat.lcm m ((primes.erase r).lcm id)
  ∀ k : ℕ, step^[k] 273 < step^[k+1] 273

theorem mem_candidates {m p : ℕ} (hm : 0 < m) :
    p ∈ ((4*m).divisors.image (fun d => d+1)).filter (fun p => p.Prime ∧ Odd p) ↔ p.Prime ∧ Odd p ∧ p-1 ∣ 4*m := by
  constructor
  · intro h
    obtain ⟨hi,hp,ho⟩ := mem_filter.mp h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    simpa using And.intro hp (And.intro ho (Nat.mem_divisors.mp hd).1)
  · rintro ⟨hp,ho,hd⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨p-1,Nat.mem_divisors.mpr ⟨hd,by positivity⟩,
      by have := hp.two_le; omega⟩,hp,ho⟩

theorem enlarge_pos (r : ℕ) {m : ℕ} (hm : 0 < m) : 0 < Nat.lcm m (((((4*m).divisors.image (fun d => d+1)).filter (fun p => p.Prime ∧ Odd p)).erase r).lcm id) := by
  apply Nat.lcm_pos hm
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro p hp
  exact (mem_candidates hm |>.mp (mem_erase.mp hp).2).1.ne_zero

theorem candidate_dvd {m p r : ℕ} (h : p ∈ ((4*m).divisors.image (fun d => d+1)).filter (fun p => p.Prime ∧ Odd p)) (hne : p≠r) : p ∣ Nat.lcm m (((((4*m).divisors.image (fun d => d+1)).filter (fun p => p.Prime ∧ Odd p)).erase r).lcm id) :=
  (Finset.dvd_lcm (f := id) (mem_erase.mpr ⟨hne,h⟩)).trans (Nat.dvd_lcm_right ..)

theorem toda_not_dvd {n p : ℕ} (h : IsTodaPrime n p) : ¬ p ∣ n := by
  obtain ⟨hp,_,hd,hcop⟩ := h
  intro hpn
  have hprod : p∣(p-1)*(4*n/(p-1)) := by
    rw [Nat.mul_div_cancel' hd]
    exact hpn.trans (dvd_mul_left _ _)
  have hnot : ¬ p∣p-1 := by
    intro h'
    have h2 := hp.two_le
    have := Nat.le_of_dvd (by omega : 0<p-1) h'
    omega
  exact (hp.coprime_iff_not_dvd.mp hcop) ((hp.dvd_mul.mp hprod).resolve_left hnot)

theorem forced_step {n m r : ℕ} (hm : 0 < m) (hdiv : m ∣ n)
    (only : ∀ p, IsTodaPrime n p → p=r) :
    Nat.lcm m (((((4*m).divisors.image (fun d => d+1)).filter (fun p => p.Prime ∧ Odd p)).erase r).lcm id) ∣ n := by
  apply Nat.lcm_dvd hdiv
  apply Finset.lcm_dvd
  intro p hp
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  obtain ⟨hpr,ho,hd⟩ := (mem_candidates hm).mp hp
  by_contra hbad
  exact hne (only _ (OMA.R_arxiv_2511_19744_R1.isTodaPrime_of hpr ho
    (hd.trans (Nat.mul_dvd_mul_left 4 hdiv)) hbad))

theorem only_prime {n : ℕ} (h : ¬ ∃ p q : ℕ, p≠q ∧ IsTodaPrime n p ∧ IsTodaPrime n q) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ ∀ p, IsTodaPrime n p → p=r := by
  by_cases ex : ∃ r, IsTodaPrime n r
  · obtain ⟨r,hr⟩ := ex
    exact ⟨r,hr.1,hr.2.1,fun p hp => by by_contra hne; exact h ⟨p,r,hne,hp,hr⟩⟩
  · exact ⟨3,by decide,by decide,fun p hp => False.elim (ex ⟨p,hp⟩)⟩

/-- A list records primes in the order they are forced. Each predecessor p−1
divides four times the preceding product, and the new prime is coprime to it. -/
theorem forced_chain (ps : List ℕ) {b n r : ℕ} (hbn : b ∣ n) (avoid : r ∉ ps)
    (only : ∀ p, IsTodaPrime n p → p=r)
    (valid : ∀ t ∈ (ps.scanl (·*·) b).zip ps,
      t.2.Prime ∧ Odd t.2 ∧ t.2-1 ∣ 4*t.1 ∧ t.1.Coprime t.2) :
    b*ps.prod ∣ n := by
  induction ps generalizing b with
  | nil => simpa using hbn
  | cons p ps ih =>
    rw [List.scanl_cons,List.zip_cons_cons] at valid
    obtain ⟨hpr,ho,hd,hcop⟩ := valid (b,p) (by simp)
    have hpn : p ∣ n := by
      by_contra hbad
      have h := only p (OMA.R_arxiv_2511_19744_R1.isTodaPrime_of hpr ho
        (hd.trans (Nat.mul_dvd_mul_left 4 hbn)) hbad)
      exact avoid (by simp [h])
    have hv := ih (hcop.mul_dvd_of_dvd_of_dvd hbn hpn)
      (fun h => avoid (List.mem_cons_of_mem _ h)) (fun t ht => valid t (List.mem_cons_of_mem _ ht))
    simpa [List.prod_cons,Nat.mul_assoc] using hv

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Two disjoint prime chains starting at 1 certify McKean's conclusion
for every positive integer through 10^100. A hypothetical sole Toda prime
can meet at most one chain; the other chain's full product must divide n. -/
theorem two_toda_through_ten_pow_100 {n : ℕ} (hn : 0 < n) (size : n ≤ 10^100) :
    ∃ p q : ℕ, p≠q ∧ IsTodaPrime n p ∧ IsTodaPrime n q := by
  let A : List ℕ := [3, 13, 7, 79, 29, 59, 43, 173, 157, 53,
    107, 347, 349, 547, 709, 2237, 1093, 2213, 1499, 1039,
    743, 1487, 643, 317, 12413, 9203, 8243, 5279, 4603, 4373,
    4157, 3319, 2423, 827, 65963, 63743]
  let B : List ℕ := [5, 11, 23, 1013, 47, 5171, 2069, 941, 461, 41381,
    82763, 9221, 18443, 4139, 2027, 165527, 111431, 106031, 103511, 103421,
    89189, 86573, 82781, 36887, 20261, 10343, 2531]
  have pa : ∀ p ∈ A, Nat.Prime p := by norm_num [A,List.forall_mem_cons]
  have pb : ∀ p ∈ B, Nat.Prime p := by norm_num [B,List.forall_mem_cons]
  have va : ∀ t ∈ (A.scanl (·*·) 1).zip A,
      Odd t.2 ∧ t.2-1 ∣ 4*t.1 ∧ t.1.Coprime t.2 := by dsimp only [A]; decide +kernel
  have vb : ∀ t ∈ (B.scanl (·*·) 1).zip B,
      Odd t.2 ∧ t.2-1 ∣ 4*t.1 ∧ t.1.Coprime t.2 := by dsimp only [B]; decide +kernel
  have split : ∀ p ∈ A, p ∉ B := by dsimp only [A,B]; decide +kernel
  have ha : 10^100 < 1*A.prod := by dsimp only [A]; decide +kernel
  have hb : 10^100 < 1*B.prod := by dsimp only [B]; decide +kernel
  by_contra h
  obtain ⟨r,_,_,only⟩ := only_prime h
  by_cases hr : r∈A
  · have hd := forced_chain B (one_dvd n) (split r hr) only (fun t ht =>
      ⟨pb t.2 (List.of_mem_zip ht).2,vb t ht⟩)
    exact (not_lt_of_ge size) (hb.trans_le (Nat.le_of_dvd hn hd))
  · have hd := forced_chain A (one_dvd n) hr only (fun t ht =>
      ⟨pa t.2 (List.of_mem_zip ht).2,va t ht⟩)
    exact (not_lt_of_ge size) (ha.trans_le (Nat.le_of_dvd hn hd))

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H2_R1.H2 := by
  intro h1 h2 n hn hs _
  by_contra h
  obtain ⟨r,hpr,ho,only⟩ := only_prime h
  let step := fun m : ℕ =>
    let primes := ((4*m).divisors.image (·+1)).filter (fun p => p.Prime ∧ Odd p)
    Nat.lcm m ((primes.erase r).lcm id)
  let f := fun k : ℕ => step^[k] 273
  have succ (k : ℕ) : f (k+1)=step (f k) := Function.iterate_succ_apply' ..
  have pos (k : ℕ) : 0 < f k := by
    induction k with
    | zero => change 0 < 273; decide
    | succ k ih => rw [succ]; exact enlarge_pos r ih
  have forced (k : ℕ) : f k ∣ n := by
    induction k with
    | zero => exact hs
    | succ k ih => rw [succ]; exact forced_step (pos k) ih only
  have grow (k : ℕ) : f k < f (k+1) := by
    by_cases hr : r ∈ ({5,29,43,53,79,157,547,1093} : Finset ℕ)
    · exact h1 r hr k
    · exact h2 r hpr ho hr k
  have large (k : ℕ) : k < f k := by
    induction k with
    | zero => exact pos 0
    | succ k ih => exact lt_of_le_of_lt ih (grow k)
  exact (not_lt_of_ge (Nat.le_of_dvd hn (forced n))) (large n)

/-- A stationary stage is itself a counterexample, proving necessity. -/
theorem strict_step_of_target (target : OMA.R_arxiv_2511_19744_R1_H2_R1.H2)
    (r m : ℕ) (hm : 0 < m) (hs : 273 ∣ m) :
    m < Nat.lcm m (((((4*m).divisors.image (fun d => d+1)).filter (fun p => p.Prime ∧ Odd p)).erase r).lcm id) := by
  let step := Nat.lcm m (((((4*m).divisors.image (fun d => d+1)).filter (fun p => p.Prime ∧ Odd p)).erase r).lcm id)
  have hle : m ≤ step := Nat.le_of_dvd (enlarge_pos r hm) (Nat.dvd_lcm_left ..)
  change m < step
  by_contra! hrev
  have he : step = m := le_antisymm hrev hle
  have all (p : ℕ) (hp : p ∈ ((4*m).divisors.image (fun d => d+1)).filter (fun p => p.Prime ∧ Odd p)) (hne : p≠r) : p∣m := he ▸ candidate_dvd hp hne
  have init : ∀ p ∈ ({5,29,43,53,79,157,547,1093} : Finset ℕ), p.Prime ∧ Odd p ∧ p-1∣4*273 := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> norm_num
  have small : (({5,29,43,53,79,157,547,1093} : Finset ℕ).filter (fun p => ¬p∣m)).card ≤ 1 := by
    apply le_trans (Finset.card_le_card (t := {r}) ?_) (by simp)
    intro p hp
    obtain ⟨hf,hn⟩ := mem_filter.mp hp
    obtain ⟨hp,ho,hd⟩ := init p hf
    apply mem_singleton.mpr
    by_contra hne
    exact hn (all p ((mem_candidates hm).mpr ⟨hp,ho,hd.trans (Nat.mul_dvd_mul_left 4 hs)⟩) hne)
  obtain ⟨p,q,hne,hp,hq⟩ := target m hm hs small
  have force (p : ℕ) (h : IsTodaPrime m p) : p=r := by
    by_contra hpr
    exact toda_not_dvd h (all p ((mem_candidates hm).mpr ⟨h.1,h.2.1,h.2.2.1⟩) hpr)
  exact hne ((force p hp).trans (force q hq).symm)

end OMA.R_arxiv_2511_19744_R1_H2_R1_H2_R2
