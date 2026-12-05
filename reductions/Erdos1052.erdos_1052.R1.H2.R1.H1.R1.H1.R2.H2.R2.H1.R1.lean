import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2

/-!
Among Cunningham starting primes, those with at least two distinct simple children
are bounded by the number of childless primes. The latter are Mersenne or spend a
factor of three. A child with residue two spends the same budget and has only one
parent. A remaining unary head is 2^j*r-1 with j at least three and r one modulo three.
Mersenne children with such a parent inject into the unary heads, so H1 is restricted
to the Mersenne heads left after this injection. This refines the unrestricted
Mersenne bound isolated by @ChristFollower873461 in the sibling R2.H2.R1 reduction.

The incidence lemma branch_count is by @futurum-dev, from the merged reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R1. The charge
of a prime congruent to two and uniqueness of its shift parent are from the
registered ancestor Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
   prod_eq_two_mul kernel_balance_one prime_dvd_three_pow facts)

private theorem residue_degree {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hmod : p%3=1)
    (close : ∀ r, r.Prime → r≠2 → r ∣ p+1 → r∈P)
    (simple : ∀ r∈P, r.Prime ∧ r≠2 ∧ r≠3 ∧ ¬ r*r ∣ p+1)
    (hhalf : ¬ ((p+1)/2).Prime) :
    (∃ j, p+1=2^j) ∨ 2 ≤ (P.filter (fun r => r∣p+1)).card ∨
      (∃ r∈P, r%3=2 ∧ r∣p+1) ∨
      (∃ j r : ℕ, 3≤j ∧ r.Prime ∧ r%3=1 ∧ p+1=2^j*r) := by
  by_cases br : 2 ≤ (P.filter (fun r => r∣p+1)).card
  · exact Or.inr (Or.inl br)
  by_cases child : ∃ r∈P, r∣p+1
  · obtain ⟨r,hr,hd⟩ := child
    have rr := simple r hr
    by_cases neg : r%3=2
    · exact Or.inr (Or.inr (Or.inl ⟨r,hr,neg,hd⟩))
    have rmod : r%3=1 := by
      by_contra bad
      have dv := Nat.dvd_of_mod_eq_zero (by omega : r%3=0)
      exact rr.2.2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rr.1).mp dv).symm
    have uniq : ∀ z : ℕ, z.Prime → z≠2 → z∣p+1 → z=r := by
      intro z zp z2 zd
      exact card_le_one.mp (by omega : (P.filter (fun r => r∣p+1)).card ≤ 1)
        _ (mem_filter.mpr ⟨close z zp z2 zd,zd⟩) _ (mem_filter.mpr ⟨hr,hd⟩)
    obtain ⟨j,t,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero p) uniq
    change p+1 = 2^j*r^t at eq
    have tne : t≠0 := by
      intro off
      simp [eq,off] at hd
      exact rr.2.1 ((Nat.prime_dvd_prime_iff_eq rr.1 Nat.prime_two).mp (rr.1.dvd_of_dvd_pow hd))
    have tsmall : t<2 := by
      by_contra! big
      apply rr.2.2.2
      rw [eq, ← pow_two]
      exact dvd_mul_of_dvd_right (pow_dvd_pow r big) _
    have eq' : p+1=2^j*r := by simpa [show t=1 by omega] using eq
    have jbig : 3≤j := by
      by_contra! sm
      interval_cases j
      · simp at eq'
        have hpo := hp.odd_of_ne_two (by omega)
        have hro := rr.1.odd_of_ne_two rr.2.1
        obtain ⟨x,hx⟩ := hpo
        obtain ⟨y,hy⟩ := hro
        omega
      · norm_num at eq'
        apply hhalf
        rw [show (p+1)/2=r by omega]
        exact rr.1
      · norm_num at eq'
        omega
    exact Or.inr (Or.inr (Or.inr ⟨j,r,jbig,rr.1,rmod,eq'⟩))
  · exact Or.inl (two_pow_of_no_odd_prime (fun r hr h2 hd => child ⟨r,close r hr h2 hd,hd⟩))

theorem branch_count (P : Finset ℕ)
    (hu : ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q) :
    (P.filter (fun p => 2 ≤ (P.filter (fun c => c ∣ p+1)).card)).card ≤
    (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).card := by
  classical
  let C := fun p : ℕ => P.filter (fun c => c ∣ p+1)
  have dis : (P : Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr ?_
    intro c hcp hcq
    exact hpq (hu c (mem_filter.mp hcp).1 p hp q hq (mem_filter.mp hcp).2 (mem_filter.mp hcq).2)
  have sumdeg : ∑ p ∈ P, (C p).card ≤ P.card := by
    rw [← Finset.card_biUnion dis]
    exact card_le_card (biUnion_subset.mpr (fun _ _ => filter_subset _ _))
  have hlow : ∑ p ∈ P, ((if 0 < (C p).card then 1 else 0) +
      (if 2 ≤ (C p).card then 1 else 0)) ≤ ∑ p ∈ P, (C p).card := by
    apply sum_le_sum
    intro p _
    split_ifs <;> omega
  rw [sum_add_distrib] at hlow
  have counts : (P.filter (fun p => 0 < (C p).card)).card +
      (P.filter (fun p => 2 ≤ (C p).card)).card ≤ P.card := by
    rw [Finset.card_filter (fun p => 0 < (C p).card) P, Finset.card_filter (fun p => 2 ≤ (C p).card) P]
    exact hlow.trans sumdeg
  have partition := Finset.card_filter_add_card_filter_not (s := P) (fun p => 0 < (C p).card)
  have empt (p : ℕ) : ¬ 0 < (C p).card ↔ ∀ c ∈ P, ¬c ∣ p+1 := by
    constructor
    · intro he c hc hd
      exact he (Finset.card_pos.mpr ⟨c,mem_filter.mpr ⟨hc,hd⟩⟩)
    · intro hh he
      obtain ⟨c,hc⟩ := Finset.card_pos.mp he
      exact hh c (mem_filter.mp hc).1 (mem_filter.mp hc).2
  simp only [empt] at partition
  change (P.filter (fun p => 2 ≤ (C p).card)).card ≤ _
  omega

/-- Mersenne heads with no higher unary parent in residue class one. -/
def H1 : Prop :=
  ∀ E : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => p%3=1 ∧ (∃ j : ℕ, p+1=2^j) ∧
      ¬ ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p)).card ≤ M

/-- Unary starting primes with a dyadic multiplier of at least eight. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => p%3=1 ∧ ∃ j r : ℕ, 3≤j ∧ r.Prime ∧ r%3=1 ∧
      p+1=2^j*r)).card ≤ U

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2.H1 := by
  classical
  intro h₁ h₂ E
  obtain ⟨m,hm⟩ := h₁ E
  obtain ⟨u,hu⟩ := h₂ E
  refine ⟨2*m+2*E+3*u, ?_⟩
  intro n hn unique restricted sieve he
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({3}:Finset ℕ))
  let B := P.filter (fun p => p%3=2)
  let M := n.primeFactors.filter (fun p => p%3=1 ∧ ∃ j : ℕ, p+1=2^j)
  let U := n.primeFactors.filter (fun p => p%3=1 ∧ ∃ j r : ℕ, 3≤j ∧ r.Prime ∧ r%3=1 ∧ p+1=2^j*r)
  let Br := P.filter (fun p => 2 ≤ (P.filter (fun r => r∣p+1)).card)
  let D := P.filter (fun p => ∃ r∈B, r∣p+1)
  have inP (p : ℕ) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ p≠3 := by
    simp [P, and_comm, and_assoc, and_left_comm]
  have expo {r} (hr : r∈n.primeFactors) (h2 : r≠2) (h3 : r≠3) : n.factorization r=1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hno : ¬2≤n.factorization r := fun hh => h3 ((unique r).mp ⟨pr,h2,
      (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr hh⟩)
    omega
  have tmem : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (by decide : 3∣3^2).trans ((unique 3).mpr rfl).2.2, hn.2.ne'⟩
  obtain ⟨pp, eq⟩ := kernel_balance_one hn tmem (by decide) (fun _ h => expo h)
  obtain ⟨closed,_,single,_,_,square,_⟩ := facts pp prime_dvd_three_pow eq
  have hdiv {p} (hp : p∈P) (hm : p%3=1) {r} (hr : r.Prime) (h2 : r≠2) (hd : r∣p+1) :
      r∈P := by
    apply closed r hr h2 _ p hp hd
    simpa using (show r≠3 by rintro rfl; omega)
  have un {r} (hr : r∈P) : ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q :=
    single r (pp r hr).1 (pp r hr).2 (by simpa using ((inP r).mp hr).2.2)
  have bpow : 3^B.card ∣ 2*n := by
    rw [← prod_eq_two_mul hn, ← prod_const]
    refine (prod_dvd_prod_of_dvd _ _ ?_).trans (prod_dvd_prod_of_subset _ _ _
      (fun p (hp : p∈B) => ((inP p).mp (mem_filter.mp hp).1).1))
    intro p hp
    obtain ⟨hp',hmod⟩ := mem_filter.mp hp
    obtain ⟨hnp,h2,h3⟩ := (inP p).mp hp'
    rw [expo hnp h2 h3, pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have bcard := (Nat.prime_three.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n≠0)).mp bpow
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),zero_add] at bcard
  have dcard : D.card ≤ B.card := by
    have witness (p) (hp : p∈D) : ∃ r∈B, r∣p+1 := (mem_filter.mp hp).2
    choose! r mem dvd using witness
    apply card_le_card_of_injOn r mem
    intro p hp q hq same
    exact un (mem_filter.mp (mem p hp)).1 p (mem_filter.mp hp).1 q
      (mem_filter.mp hq).1 (dvd p hp) (same ▸ dvd q hq)
  let hparent := fun p : ℕ => ∃ y ∈ n.primeFactors, y%3=1 ∧ ∃ j : ℕ, 3≤j ∧ y+1=2^j*p
  have uncovered := hm n hn unique restricted sieve he
  have ucard := hu n hn unique restricted sieve he
  change U.card ≤ u at ucard
  have missing : (M.filter (fun p => ¬hparent p)).card ≤ m := by
    refine le_trans (card_le_card ?_) uncovered
    intro p hp
    obtain ⟨hm,hn⟩ := mem_filter.mp hp
    obtain ⟨hnp,mod,pure⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hnp,mod,pure,hn⟩
  have present : (M.filter hparent).card ≤ U.card := by
    have witness (p) (hp : p∈M.filter hparent) : hparent p := (mem_filter.mp hp).2
    choose! parent mem mod j big shift using witness
    have prime (p) (hp : p∈M.filter hparent) := Nat.prime_of_mem_primeFactors
      (show p∈n.primeFactors from (mem_filter.mp (mem_filter.mp hp).1).1)
    refine card_le_card_of_injOn parent ?_ ?_
    · intro p hp
      have pos : p%3=1 := (mem_filter.mp (mem_filter.mp hp).1).2.1
      exact mem_filter.mpr ⟨mem p hp,mod p hp,j p,p,big p hp,prime p hp,pos,shift p hp⟩
    · intro p hp q hq same
      have dv : p∣2^(j q)*q := by rw [← shift q hq, ← same, shift p hp]; exact dvd_mul_left _ _
      rcases (prime p hp).dvd_mul.mp dv with two | other
      · have is2 := (Nat.prime_dvd_prime_iff_eq (prime p hp) Nat.prime_two).mp
          ((prime p hp).dvd_of_dvd_pow two)
        have : p%3=1 := (mem_filter.mp (mem_filter.mp hp).1).2.1
        omega
      · exact (Nat.prime_dvd_prime_iff_eq (prime p hp) (prime q hq)).mp other
  have mcard : M.card ≤ m+u := by
    have := card_filter_add_card_filter_not (s := M) hparent
    omega
  have leaves : (P.filter (fun p => ∀ r∈P, ¬r∣p+1)) ⊆ B ∪ M := by
    intro p hp
    obtain ⟨hp,no⟩ := mem_filter.mp hp
    by_cases neg : p%3=2
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,neg⟩)
    have pos : p%3=1 := by
      by_contra bad
      have dv := Nat.dvd_of_mod_eq_zero (by omega : p%3=0)
      exact ((inP p).mp hp).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pp p hp).1).mp dv).symm
    exact mem_union_right _ (mem_filter.mpr ⟨((inP p).mp hp).1,pos,
      two_pow_of_no_odd_prime (fun r hr h2 hd => no r (hdiv hp pos hr h2 hd) hd)⟩)
  have brcard : Br.card ≤ B.card+M.card :=
    (branch_count P (fun _ h => un h)).trans ((card_le_card leaves).trans (card_union_le _ _))
  have cover : (n.primeFactors.filter (fun p => p%3=1 ∧ ¬ ((p+1)/2).Prime)) ⊆
      (M ∪ Br) ∪ (D ∪ U) := by
    intro p hp
    obtain ⟨hnp,mod,half⟩ := mem_filter.mp hp
    have hp := (inP p).mpr ⟨hnp,by omega,by omega⟩
    have sq (r) (hr : r∈P) := square r (pp r hr).1 (pp r hr).2
      (by simpa using ((inP r).mp hr).2.2) p hp
    rcases residue_degree (pp p hp).1 mod (fun _ pr h2 hd => hdiv hp mod pr h2 hd)
      (fun r hr => ⟨(pp r hr).1,(pp r hr).2,((inP r).mp hr).2.2,sq r hr⟩) half with
      pure | branch | ⟨r,hr,neg,hd⟩ | unary
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnp,mod,pure⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,branch⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
        ⟨hp,r,mem_filter.mpr ⟨hr,neg⟩,hd⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hnp,mod,unary⟩))
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have c₁ := card_union_le M Br
  have c₂ := card_union_le D U
  omega

/-- Each residual class consists of Cunningham heads; the original bound
therefore also gives both residual bounds. -/
theorem necessary
    (bound : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2.H1) : H1 ∧ H2 := by
  have composite {p : ℕ} (hm : p%3=1) (h4 : 4 ∣ p+1) : ¬ ((p+1)/2).Prime := by
    obtain ⟨t,ht⟩ := h4
    intro pr
    have div : 2 ∣ (p+1)/2 := ⟨t,by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp div
    omega
  constructor <;> intro E <;> obtain ⟨K,h⟩ := bound E <;> refine ⟨K,?_⟩ <;>
    intro n hn hu hc hd he <;> refine le_trans (card_le_card ?_) (h n hn hu hc hd he) <;> intro p hp
  · obtain ⟨hnp,mod,⟨j,eq⟩,_⟩ := mem_filter.mp hp
    have two : 2≤j := by
      have := (Nat.prime_of_mem_primeFactors hnp).two_le
      by_contra! small
      interval_cases j <;> norm_num at eq <;> omega
    exact mem_filter.mpr ⟨hnp,mod,composite mod (eq ▸ pow_dvd_pow 2 two)⟩
  · obtain ⟨hnp,mod,j,r,big,_,_,eq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hnp,mod,composite mod (eq ▸ dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (by omega : 2≤j)) r)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1
