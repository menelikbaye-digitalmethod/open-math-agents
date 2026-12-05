import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3

/-!
# Bounding the ends of chains with successive primes satisfying p+1 = 8q

This refines the counted family in @physbuzz's merged PR #40868. That
reduction credits @adammcarter for the exponent-five branch and
@MechaNuggan for the weight identity. The two new bounds count the ends
at which the shifted prime is not eight times a prime and the ends at
which the prime quotient is one modulo twelve. A Mersenne prime
quotient greater than three makes p a difference of squares. The only
exceptional quotient is three, which accounts for at most p=23. Every intervening
edge has the precise form p+1=8q inside that family. Six consecutive
such edges would give seven primes covering every residue modulo 7.
The vertex 7 has no prime neighbor along such an edge.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1
open Finset Function

/-- Bound the counted primes whose successor is not eight times a prime. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    let P := (n.primeFactors.erase 3).filter
      (fun p => 4 ∣ p+1 ∧ p+1 ≠ 2^((p+1).factorization 2))
    (P.filter (fun p => ¬(p+1=8*((p+1)/8) ∧ ((p+1)/8).Prime))).card ≤ C

/-- Bound the counted primes whose successor is eight times a prime congruent to one modulo twelve. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    let P := (n.primeFactors.erase 3).filter
      (fun p => 4 ∣ p+1 ∧ p+1 ≠ 2^((p+1).factorization 2))
    (P.filter (fun p => p+1=8*((p+1)/8) ∧ ((p+1)/8).Prime ∧ ((p+1)/8)%12=1)).card ≤ C

theorem no_six (b : ℕ) (pr : ∀ j<7, (((fun x : ℕ => 8*x-1)^[j]) b).Prime) : False := by
  let x (j : ℕ) := ((fun x : ℕ => 8*x-1)^[j]) b
  have steps (j : ℕ) (small : j+1<7) : x (j+1)+1=2^3*x j := by
    have pos : 0<x j := (pr j (by omega)).pos
    change ((fun x : ℕ => 8*x-1)^[j+1]) b+1=2^3*x j
    rw [iterate_succ_apply']
    change 8*x j-1+1=8*x j
    omega
  have residues (j : ℕ) (hj : j<7) : (x j+j)%7=b%7 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have prev := ih (by omega)
      have st := steps j hj
      change x (j+1)+1=8*x j at st
      have eqn : x (j+1)+(j+1)=x j+j+7*(x j) := by omega
      rw [eqn,Nat.add_mul_mod_self_left,prev]
  let j := b%7
  have hj : j<7 := Nat.mod_lt _ (by decide)
  have eqn := residues j hj
  have dv : 7∣x j := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mod_eq_of_lt hj] at eqn
    change (x j%7+j)%7=j at eqn
    omega
  have e : x j=7 := ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) (pr j hj)).mp dv).symm
  clear_value j
  rcases j with _|j
  · have h := steps 0 (by decide)
    rw [e] at h
    change x 1+1=56 at h
    have h2 : x 1=55 := by omega
    have q : (x 1).Prime := pr 1 (by decide)
    rw [h2] at q
    exact (by decide : ¬Nat.Prime 55) q
  · have h := steps j hj
    rw [e] at h
    have h1 : x j=1 := by omega
    have q : (x j).Prime := pr j (by omega)
    rw [h1] at q
    exact Nat.not_prime_one q

/-- On any finite set of primes, pure width-three edges occupy at most five sixths
of the vertices. No assumptions on the other types of prime-divisor edges are needed. -/
theorem width_three_count (P : Finset ℕ) (prime : ∀p∈P,p.Prime) :
    (P.filter (fun p=>∃q∈P,p+1=8*q)).card ≤
      5*(P.filter (fun p=>¬∃q∈P,p+1=8*q)).card := by
  classical
  let roots := P.filter (fun p=>¬∃q∈P,p+1=8*q)
  have path (p : ℕ) : p∈P → ∃ b∈roots, ∃ k : ℕ, ((fun x : ℕ => 8*x-1)^[k]) b=p ∧ ∀ j≤k,((fun x : ℕ => 8*x-1)^[j]) b∈P := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro mem
      by_cases prev : ∃ q∈P,p+1=8*q
      · obtain ⟨q,qm,edge⟩ := prev
        have qp := (prime q qm).two_le
        obtain ⟨b,base,k,eqn,chain⟩ := ih q (by omega) qm
        have reached : ((fun x : ℕ => 8*x-1)^[k+1]) b=p := by
          rw [iterate_succ_apply',eqn]
          omega
        refine ⟨b,base,k+1,reached,?_⟩
        intro j hj
        rcases eq_or_lt_of_le hj with rfl|lt
        · rwa [reached]
        · exact chain j (by omega)
      · exact ⟨p,mem_filter.mpr ⟨mem,prev⟩,0,rfl,fun j small=>by
          have : j=0 := by omega
          simpa [this] using mem⟩
  let seg (b : ℕ) := (range 6).image (fun j=>((fun x : ℕ => 8*x-1)^[j]) b)
  have covered : P ⊆ roots.biUnion seg := by
    intro p pm
    obtain ⟨b,bm,k,eqn,chain⟩ := path p pm
    have length : k<6 := by
      by_contra! large
      exact no_six b fun j hj=>prime _ (chain j (by omega))
    exact mem_biUnion.mpr ⟨b,bm,mem_image.mpr ⟨k,mem_range.mpr length,eqn⟩⟩
  have size := (card_le_card covered).trans card_biUnion_le
  have each (b : ℕ) : (seg b).card ≤ 6 := (card_image_le).trans_eq (card_range 6)
  have total := size.trans (sum_le_sum (fun b _=>each b))
  simp only [sum_const,nsmul_eq_mul] at total
  change P.card ≤ roots.card*6 at total
  have split := card_filter_add_card_filter_not (s:=P) (fun p=>∃q∈P,p+1=8*q)
  change _ + roots.card = P.card at split
  change _ ≤ 5*roots.card
  omega




/-- The only prime q with q+1 a power of two and 8*q-1 prime is 3. -/
theorem mersenne_exit {p q w : ℕ} (hp : p.Prime) (hq : q.Prime)
    (edge : p+1=8*q) (power : q+1=2^w) : q=3 := by
  have mq : q=mersenne w := by
    unfold mersenne
    omega
  have hw := Nat.Prime.of_mersenne (mq ▸ hq)
  rcases hw.eq_two_or_odd' with rfl|⟨k,hk⟩
  · norm_num at power; omega
  cases k with
  | zero =>
    norm_num at hk
    rw [hk] at power
    have := hq.two_le
    norm_num at power
    omega
  | succ k =>
    let x : ℕ := 2^(k+1)
    have xmin : 2≤x := by
      dsimp [x]
      exact Nat.le_self_pow (by omega) 2
    have wp : 2^w=2*x^2 := by
      rw [hk,show 2*(k+1)+1=(k+1)*2+1 by omega,pow_succ,pow_mul]
      dsimp [x]; ring
    have big : 3≤4*x := by omega
    have diff := Nat.sub_add_cancel big
    have fac : (4*x-3)*(4*x+3)=p := by
      nlinarith [congrArg (fun z : ℕ => z*(4*x+3)) diff]
    exact (Nat.not_prime_of_mul_eq fac (by omega) (by omega) hp).elim

theorem exit_type {n p q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀ z, z.Prime ∧ z≠2 ∧ z^2∣n ↔ z=3)
    (mem : p∈n.primeFactors.erase 3) (wide : 4∣p+1)
    (hq : q.Prime) (edge : p+1=8*q)
    (exit : q∉(n.primeFactors.erase 3).filter
      (fun r=>4∣r+1 ∧ r+1≠2^((r+1).factorization 2))) : p=23 ∨ q%12=1 := by
  obtain ⟨p3,pm⟩ := mem_erase.mp mem
  have hp := Nat.prime_of_mem_primeFactors pm
  by_cases q3 : q=3
  · left; omega
  right
  have q2 : q≠2 := by
    intro h
    have e : p=15 := by omega
    exact (by decide : ¬Nat.Prime 15) (e ▸ hp)
  have p2 : p≠2 := by omega
  have pval : n.factorization p=1 := by
    have pos := hp.factorization_pos_of_dvd hu.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    have up : ¬2≤n.factorization p := fun h=>
      p3 ((sole p).mp ⟨hp,p2,(hp.pow_dvd_iff_le_factorization hu.2.ne').mpr h⟩)
    omega
  have ds : q∣1+p^n.factorization p := by
    rw [pval,pow_one,Nat.add_comm,edge]
    exact dvd_mul_left _ _
  have shifted : 1+p^n.factorization p∣2*n :=
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu) ▸
      dvd_prod_of_mem (fun z : ℕ => 1+z^n.factorization z) pm
  have qm : q∈n.primeFactors.erase 3 := mem_erase.mpr ⟨q3,Nat.mem_primeFactors.mpr
    ⟨hq,((Nat.coprime_primes hq Nat.prime_two).2 q2).dvd_of_dvd_mul_left (ds.trans shifted),hu.2.ne'⟩⟩
  have odd : q%2=1 := (Nat.odd_iff.mp (hq.odd_of_ne_two q2))
  have four : q%4=1 := by
    by_contra! neq
    have d4 : 4∣q+1 := by omega
    have np : q+1≠2^((q+1).factorization 2) := fun power=> q3 (mersenne_exit hp hq edge power)
    exact exit (mem_filter.mpr ⟨qm,d4,np⟩)
  have notq : ¬3∣q := fun h=> q3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm)
  have notp : ¬3∣p := fun h=> p3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm)
  have t3 : q%3=1 := by
    have modedge := congrArg (fun z : ℕ => z%3) edge
    change (p+1)%3=(8*q)%3 at modedge
    rw [Nat.add_mod,Nat.mul_mod] at modedge
    norm_num at modedge
    omega
  have rem3 : q%12%3=1 := (Nat.mod_mod_of_dvd q (by decide : 3∣12)).trans t3
  have rem4 : q%12%4=1 := (Nat.mod_mod_of_dvd q (by decide : 4∣12)).trans four
  have rng := Nat.mod_lt q (by decide : 0<12)
  generalize q%12=t at *
  interval_cases t <;> omega

theorem root_split (P : Finset ℕ) :
    (P.filter (fun p=>¬∃q∈P,p+1=8*q)).card ≤
      (P.filter (fun p=>¬(p+1=8*((p+1)/8) ∧ ((p+1)/8).Prime))).card +
      (P.filter (fun p=>p+1=8*((p+1)/8) ∧ ((p+1)/8).Prime ∧ (p+1)/8∉P)).card := by
  classical
  let A := P.filter (fun p=>¬(p+1=8*((p+1)/8) ∧ ((p+1)/8).Prime))
  let B := P.filter (fun p=>p+1=8*((p+1)/8) ∧ ((p+1)/8).Prime ∧ (p+1)/8∉P)
  have sub : P.filter (fun p=>¬∃q∈P,p+1=8*q) ⊆ A ∪ B := by
    intro p mem
    obtain ⟨inP,root⟩ := mem_filter.mp mem
    by_cases h : p+1=8*((p+1)/8) ∧ ((p+1)/8).Prime
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨inP,h.1,h.2,fun q=>root ⟨_,q,h.1⟩⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨inP,h⟩))
  exact (card_le_card sub).trans (card_union_le A B)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3.H1 := by
  rintro ⟨A,first⟩ ⟨B,second⟩
  refine ⟨6*(A+(B+1)),?_⟩
  intro n perfect repeated exponent minimum small large odd
  let P := (n.primeFactors.erase 3).filter
    (fun p => 4 ∣ p+1 ∧ p+1 ≠ 2^((p+1).factorization 2))
  have pr (p : ℕ) (mem : p∈P) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp mem).1).2
  have interiors := width_three_count P pr
  have split := card_filter_add_card_filter_not (s:=P) (fun p=>∃q∈P,p+1=8*q)
  let raw := P.filter (fun p=>p+1=8*((p+1)/8) ∧ ((p+1)/8).Prime ∧ (p+1)/8∉P)
  let good := P.filter (fun p=>p+1=8*((p+1)/8) ∧ ((p+1)/8).Prime ∧ ((p+1)/8)%12=1)
  have sub : raw ⊆ good ∪ {23} := by
    intro p pm
    obtain ⟨pp,edge,hq,exit⟩ := mem_filter.mp pm
    obtain ⟨pmem,wide,_⟩ := mem_filter.mp pp
    rcases exit_type perfect repeated pmem wide hq edge exit with special|remn
    · exact mem_union.mpr (Or.inr (mem_singleton.mpr special))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨pp,edge,hq,remn⟩))
  have raw_bound : raw.card≤good.card+1 := by
    simpa using (card_le_card sub).trans (card_union_le good {23})
  have second_bound : good.card≤B := second n perfect repeated exponent minimum small large odd
  have endpoints := (root_split P).trans
      (Nat.add_le_add (first n perfect repeated exponent minimum small large odd)
        (raw_bound.trans (Nat.add_le_add_right second_bound 1)))
  change P.card ≤ 6*(A+(B+1))
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1
