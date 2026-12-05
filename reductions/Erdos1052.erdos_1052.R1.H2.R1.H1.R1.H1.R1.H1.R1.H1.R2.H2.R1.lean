import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2
-- Credit: @VestigeClub

/-!
# Leaves and single-prime successors in the exponent-five branch

For each simple odd prime p other than 3, take the set of simple odd
prime divisors of p+1 other than 3. Distinct p have disjoint sets.
The sum of their sizes is at most the number of vertices. Thus vertices
with two or more children are bounded in number by vertices with none.
Every leaf is Mersenne or consumes one of five factors of 3. A prime
whose successor contains an odd prime congruent to 2 modulo 3 also uses one
of five distinct such primes, because its divisor has a unique owner.

After these counts only Mersenne divisors and class-7 primes whose successors have
a single prime odd part congruent to 1 modulo 3 require bounds.
The terminal count absorbs every prime with several odd children.

The predecessor sets appear in “Unitary perfect numbers with squarefree
odd part” (Fibonacci Quarterly 27, 1989). The disjoint-child count
adapts the third reduction of the ancestor exponent-five step.
The earlier reductions supply the fixed kernel and its valuation budget.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1

open Finset


/-- Bound the number of divisors of n that are Mersenne primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (n.primeFactors.filter (fun p => (ordCompl[2] (p+1))=1)).card ≤ A

/-- Bound the class-7 primes whose successor has a prime odd part congruent to 1 modulo 3. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (n.primeFactors.filter (fun p => p%24=7 ∧ (ordCompl[2] (p+1)).Prime ∧ (ordCompl[2] (p+1))%3=1)).card ≤ A

/-- Distinct simple successors with a negative odd prime divisor use
distinct members of the ternary budget. -/
theorem negative_children_count {P T : Finset ℕ} {B : ℕ}
    (sub : T⊆P) (budget : (P.filter (fun q => q%3=2)).card≤B)
    (toP : ∀q, q.Prime → q≠2 → q%3=2 → ∀p∈P, q∣p+1 → q∈P)
    (unique : ∀q∈P, q%3=2 → ∀p∈P, ∀r∈P, q∣p+1 → q∣r+1 → p=r)
    (children : ∀p∈T, ∃q, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1) :
    T.card≤B := by
  classical
  choose! f fp two modchild dvdchild using children
  have mem (p : ℕ) (hp : p∈T) : f p ∈ P.filter (fun q => q%3=2) :=
    mem_filter.mpr ⟨toP _ (fp p hp) (two p hp) (modchild p hp) _ (sub hp) (dvdchild p hp), modchild p hp⟩
  apply (card_le_card_of_injOn f mem ?_).trans budget
  intro p hp r hr eq
  apply unique _ (mem_filter.mp (mem p hp)).1 (modchild p hp) p (sub hp) r (sub hr) (dvdchild p hp)
  rw [eq]
  exact dvdchild r hr

/-- Assign each simple odd divisor to the unique successor containing it.
Counting edges bounds all branching vertices by the terminal vertices. -/
theorem branching_le_terminal {P : Finset ℕ} (C : ℕ → Finset ℕ)
    (sub : ∀p∈P, C p⊆P)
    (owned : ∀r, ∀p∈P, ∀q∈P, r∈C p → r∈C q → p=q) :
    (P.filter (fun p => 2≤(C p).card)).card ≤ (P.filter (fun p => (C p).card=0)).card := by
  classical
  have dis : (P : Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro r h1 h2
    exact ne (owned r p hp q hq h1 h2)
  have cover : P.biUnion C ⊆ P := by
    intro r hr
    obtain ⟨p,hp,hd⟩ := mem_biUnion.mp hr
    exact sub p hp hd
  have edges := card_le_card cover
  rw [card_biUnion dis] at edges
  have count := sum_le_sum (s:=P)
    (f:=fun p => 1 + (if 2≤(C p).card then 1 else 0 : ℕ))
    (g:=fun p => (C p).card + (if (C p).card=0 then 1 else 0 : ℕ))
    (fun p _ => by split_ifs <;> omega)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id] at count
  omega

private theorem oddPart_factor {P : Finset ℕ}
    (closed : ∀r, r.Prime → r≠2 → r≠3 → ∀p∈P, r∣p+1 → r∈P)
    {p q : ℕ} (hp : p∈P) (clean : ¬3∣p+1) (prime : q.Prime) (dvd : q∣(ordCompl[2] (p+1))) :
    q ∈ P.filter (fun x => x∣p+1) ∧ q≠2 ∧ q≠3 := by
  have divisor : q∣p+1 := dvd.trans (Nat.ordCompl_dvd _ _)
  have notTwo : q≠2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : p+1≠0) dvd
  have notThree : q≠3 := by rintro rfl; exact clean divisor
  exact ⟨mem_filter.mpr ⟨closed _ prime notTwo notThree _ hp divisor,divisor⟩,notTwo,notThree⟩

/-- For a ternary-free successor with at most one odd simple child, the
odd part is either one or is that one prime, to precisely the first power. -/
theorem at_most_one_odd_factor {P : Finset ℕ}
    (closed : ∀r, r.Prime → r≠2 → r≠3 → ∀p∈P, r∣p+1 → r∈P)
    (square : ∀r, r.Prime → r≠2 → r≠3 → ∀p∈P, ¬r*r∣p+1)
    {p : ℕ} (hp : p∈P) (clean : ¬3∣p+1)
    (small : (P.filter (fun r => r∣p+1)).card≤1) (nontrivial : (ordCompl[2] (p+1))≠1) :
    (ordCompl[2] (p+1)).Prime ∧ (ordCompl[2] (p+1))∈P.filter (fun r => r∣p+1) := by
  let b := (ordCompl[2] (p+1))
  let r := b.minFac
  have rp : r.Prime := Nat.minFac_prime nontrivial
  have rd : r∣b := Nat.minFac_dvd _
  obtain ⟨rm,r2,r3⟩ := oddPart_factor closed hp clean rp rd
  obtain ⟨k,hk⟩ := rd
  have kOne : k=1 := by
    by_contra nOne
    let s := k.minFac
    have sp : s.Prime := Nat.minFac_prime nOne
    have sk : s∣k := Nat.minFac_dvd _
    have sb : s∣b := hk ▸ dvd_mul_of_dvd_right sk _
    have sm := (oddPart_factor closed hp clean sp sb).1
    have ne : r≠s := by
      intro e
      have twice : r*r∣b := by rw [hk]; exact Nat.mul_dvd_mul_left r (e ▸ sk)
      exact square _ rp r2 r3 _ hp (twice.trans (Nat.ordCompl_dvd _ _))
    have many := one_lt_card.mpr ⟨r,rm,s,sm,ne⟩
    omega
  have br : b=r := by simpa [kOne] using hk
  change b.Prime ∧ b∈_
  rw [br]
  exact ⟨rp,rm⟩

theorem seven_count {P : Finset ℕ} {B : ℕ}
    (prime : ∀p∈P,p.Prime ∧ p≠2) (noThree : 3∉P)
    (closed : ∀r, r.Prime → r≠2 → r≠3 → ∀p∈P, r∣p+1 → r∈P)
    (owned : ∀r∈P, ∀p∈P, ∀q∈P, r∣p+1 → r∣q+1 → p=q)
    (square : ∀r, r.Prime → r≠2 → r≠3 → ∀p∈P, ¬r*r∣p+1)
    (budget : (P.filter (fun q => q%3=2)).card≤B) :
    (P.filter (fun p => p%24=7)).card ≤
      2*(P.filter (fun p => (ordCompl[2] (p+1))=1)).card +
      (P.filter (fun p => p%24=7 ∧ (ordCompl[2] (p+1)).Prime ∧ (ordCompl[2] (p+1))%3=1)).card + 2*B := by
  classical
  let C (p : ℕ) := P.filter (fun r => r∣p+1)
  let M := P.filter (fun p => (ordCompl[2] (p+1))=1)
  let N := P.filter (fun p => p%3=2)
  let U := P.filter (fun p => p%24=7 ∧ (ordCompl[2] (p+1)).Prime ∧ (ordCompl[2] (p+1))%3=1)
  let F := P.filter (fun p => 2≤(C p).card)
  let L := P.filter (fun p => (C p).card=0)
  let T := P.filter (fun p => ((C p).filter (fun q => q%3=2)).Nonempty)
  have fibers : F.card≤L.card := branching_le_terminal C (fun _ _ => filter_subset _ _)
    (fun r p hp q hq hr hs => owned r (mem_filter.mp hr).1 p hp q hq (mem_filter.mp hr).2 (mem_filter.mp hs).2)
  have leaves : L⊆M∪N := by
    intro p hp
    obtain ⟨inP,empty⟩ := mem_filter.mp hp
    by_cases neg : p%3=2
    · exact mem_union_right _ (mem_filter.mpr ⟨inP,neg⟩)
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨inP,?_⟩
    by_contra notOne
    have clean : ¬3∣p+1 := by omega
    let r := (ordCompl[2] (p+1)).minFac
    have rq : r.Prime := Nat.minFac_prime notOne
    have mem := (oddPart_factor closed inP clean rq (Nat.minFac_dvd _)).1
    have nz : 0 < (C p).card := card_pos.mpr ⟨r,mem⟩
    omega
  have leafBound := (card_le_card leaves).trans (card_union_le _ _)
  have charge : T.card≤B := by
    apply negative_children_count (P:=P) (filter_subset _ _) budget
      (fun q qp q2 q3 p hp div => closed q qp q2 (by omega) p hp div)
      (fun q hq _ => owned q hq)
    intro p hp
    obtain ⟨_,q,hq⟩ := mem_filter.mp hp
    obtain ⟨hc,q3⟩ := mem_filter.mp hq
    obtain ⟨hqP,dvd⟩ := mem_filter.mp hc
    exact ⟨q,(prime q hqP).1,(prime q hqP).2,q3,dvd⟩
  have cover : P.filter (fun p => p%24=7) ⊆ (M∪U)∪(F∪T) := by
    intro p hp
    obtain ⟨inP,modp⟩ := mem_filter.mp hp
    by_cases m : (ordCompl[2] (p+1))=1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨inP,m⟩))
    by_cases f : 2≤(C p).card
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨inP,f⟩))
    obtain ⟨pr,mem⟩ := at_most_one_odd_factor closed square inP (by omega) (by change (C p).card≤1; omega) m
    have nt : (ordCompl[2] (p+1))≠3 := by
      intro eq
      exact noThree (eq ▸ (mem_filter.mp mem).1)
    by_cases two : (ordCompl[2] (p+1))%3=2
    · apply mem_union_right;apply mem_union_right
      exact mem_filter.mpr ⟨inP,⟨_,mem_filter.mpr ⟨mem,two⟩⟩⟩
    · have no : ¬3∣(ordCompl[2] (p+1)) := fun dv => nt ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp dv).symm
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨inP,modp,pr,by omega⟩))
  have cnt := (card_le_card cover).trans (card_union_le _ _)
  have c1 := card_union_le M U
  have c2 := card_union_le F T
  change N.card≤B at budget
  change _ ≤ 2*M.card+U.card+2*B
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

private theorem payer_count {P : Finset ℕ} {m : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (noThree : 3∉P)
    (balance : (2^m+1)*(1+3^5)*(∏p∈P,(p+1)) = 2^(m+1)*3^5*(∏p∈P,p)) :
    (P.filter (fun p => p%3=2)).card≤5 := by
  let S := P.filter (fun p => p%3=2)
  change S.card≤5
  by_contra! many
  apply budget_kernel3 pr noThree balance (filter_subset _ _ : S⊆P)
  have div : 3^S.card ∣ ∏p∈S,(p+1) := by
    rw [←prod_const]
    exact prod_dvd_prod_of_dvd _ _ (fun p hp => by have := (mem_filter.mp hp).2; omega)
  exact ((pow_dvd_pow 3 (show 5+1≤S.card by omega)).trans div).trans (dvd_mul_left _ _)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2.H2 := by
  classical
  rintro ⟨A,hM⟩ ⟨B,hU⟩
  refine ⟨2*A+B+10,?_⟩
  intro n h repeats exp five sieve dyadic odd
  have nz : n≠0 := h.2.ne'
  have simple : ∀r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr notTwo notThree
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2≤n.factorization r := fun le =>
      notThree ((repeats r).mp ⟨pr,notTwo,(pr.pow_dvd_iff_le_factorization nz).mpr le⟩)
    omega
  have in3 : 3∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),nz⟩
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({3}:Finset ℕ))
  have no3 : 3∉P := by simp [P]
  have sub : P⊆n.primeFactors := fun _ hp => mem_of_mem_erase (mem_filter.mp hp).1
  obtain ⟨pr,E⟩ := kernel_balance_one h in3 (by decide) simple
  rw [exp] at E
  change (2^n.factorization 2+1)*(1+3^5)*(∏p∈P,(p+1))=2^(n.factorization 2+1)*3^5*(∏p∈P,p) at E
  obtain ⟨closed,_,owned,_,_,square,_⟩ := facts pr (prime_dvd_prime_pow (z:=3) (by decide)) E
  have pure := seven_count (P:=P) pr no3
    (fun r rp r2 r3 => closed r rp r2 (by simpa using r3))
    (fun r hr => owned r (pr r hr).1 (pr r hr).2 (by
      simp only [mem_singleton]; intro e;exact no3 (e ▸ hr)))
    (fun r rp r2 r3 => square r rp r2 (by simpa using r3)) (payer_count pr no3 E)
  have equals : n.primeFactors.filter (fun p => p%24=7)=P.filter (fun p => p%24=7) := by
    ext p
    simp only [P,mem_filter,mem_erase,mem_singleton]
    constructor
    · rintro ⟨mem,res⟩
      exact ⟨⟨⟨by omega,mem⟩,by omega⟩,res⟩
    · tauto
  have mersenne := (card_le_card (filter_subset_filter (fun p => (ordCompl[2] (p+1))=1) sub)).trans
    (hM n h repeats exp five sieve dyadic odd)
  have unary := (card_le_card (filter_subset_filter
    (fun p => p%24=7 ∧ (ordCompl[2] (p+1)).Prime ∧ (ordCompl[2] (p+1))%3=1) sub)).trans
    (hU n h repeats exp five sieve dyadic odd)
  rw [equals]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1
