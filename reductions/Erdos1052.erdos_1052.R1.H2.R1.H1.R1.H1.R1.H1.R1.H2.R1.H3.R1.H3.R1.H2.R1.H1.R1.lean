import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Reduce the bounded-level problem for composite Fermat seeds using a mod-five character count and distinct nonseed successors. Credit: @ryansolves. -/

/- The residue counts of all distinct Fermat seed prime factors satisfy a congruence modulo four. -/
namespace SevenCompositeCharacter
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem weight (S : Finset ℕ) (h : ∀q∈S,q%5=1 ∨ q%5=2 ∨ q%5=3 ∨ q%5=4) :
    (∏q∈S,q) ≡ 2^((S.filter (fun q => q%5=2)).card+3*(S.filter (fun q => q%5=3)).card+2*(S.filter (fun q => q%5=4)).card) [MOD 5] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a S ha ih =>
    have prev:=ih (fun q m => h q (mem_insert_of_mem m))
    have m2 : a∉S.filter (fun q => q%5=2) := fun m => ha (mem_filter.mp m).1
    have m3 : a∉S.filter (fun q => q%5=3) := fun m => ha (mem_filter.mp m).1
    have m4 : a∉S.filter (fun q => q%5=4) := fun m => ha (mem_filter.mp m).1
    have step (v : ℕ) (e : a ≡ v [MOD 5]) := e.mul prev
    rw [prod_insert ha]
    rcases h a (mem_insert_self ..) with e|e|e|e
    · simpa [Finset.filter_insert,e] using step 1 (show a ≡ 1 [MOD 5] from e)
    · have h2:=step 2 (show a ≡ 2 [MOD 5] from e)
      simp only [Finset.filter_insert,e,if_true,if_false,Finset.card_insert_of_notMem m2,
        show ¬(2:ℕ)=3 by decide,show ¬(2:ℕ)=4 by decide]
      convert h2 using 1 <;> ring
    · have h3:=step (2^3) (show a ≡ 2^3 [MOD 5] from e)
      simp only [Finset.filter_insert,e,if_true,if_false,Finset.card_insert_of_notMem m3,
        show ¬(3:ℕ)=2 by decide,show ¬(3:ℕ)=4 by decide] 
      convert h3 using 1 <;> ring

    · have h4:=step (2^2) (show a ≡ 2^2 [MOD 5] from e)
      simp only [Finset.filter_insert,e,if_true,if_false,Finset.card_insert_of_notMem m4,
        show ¬(4:ℕ)=2 by decide,show ¬(4:ℕ)=3 by decide]
      convert h4 using 1 <;> ring

theorem periodic {n : ℕ} (h : 2^n%5=2) : n%4=1 := by
  have period : 2^n%5=2^(n%4)%5 := by
    conv_lhs => rw [←Nat.mod_add_div n 4,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^4)]
    norm_num
  rw [period] at h
  have b:=Nat.mod_lt n (by decide : 0<4)
  interval_cases v : n%4 <;> simp_all

theorem counts {t : ℕ} {Q : Finset ℕ} (ht : 2≤t)
    (qp : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^(2^t)+1)*256*(∏q∈Q,(q+1))=2^(2^t+1)*243*(∏q∈Q,q)) :
    let R := (2^(2^t)+1).primeFactors
    ((R.filter (fun q => q%5=2)).card+3*(R.filter (fun q => q%5=3)).card+2*(R.filter (fun q => q%5=4)).card)%4=1 := by
  let F := 2^(2^t)+1
  have fm : F%5=2 := by
    obtain ⟨k,hk⟩ := (pow_dvd_pow 2 (by omega : 2≤t) : 4∣2^t)
    change 2^t=4*k at hk
    dsimp [F]; rw [hk,pow_mul,Nat.add_mod,Nat.pow_mod (2^4)]; norm_num
  have no2 : ¬2∣F := by
    have d : 2∣2^(2^t) := dvd_pow_self 2 (by positivity)
    dsimp [F]; omega
  have no3 : ¬3∣F := by
    have ev : Even (2^t) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    obtain ⟨k,hk⟩:=ev
    have m : F%3=2 := by dsimp [F]; rw [hk,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]; norm_num
    omega
  obtain ⟨_,seed,_,_,sq,_⟩:=facts (fun p h => ⟨(qp p h).1,(qp p h).2.1⟩)
    (prime_dvd_prime_pow (e:=5) Nat.prime_three) E
  have one (q : ℕ) (p : q.Prime) (rd : q∣F) : q∈Q ∧ ¬q*q∣F := by
    have n2 : q≠2 := fun e => no2 (e ▸ rd)
    have n3 : q≠3 := fun e => no3 (e ▸ rd)
    have off : q∉({3}:Finset ℕ) := by simpa using n3
    exact ⟨seed q p n2 off rd,sq q p n2 off⟩
  have sf : Squarefree F := Nat.squarefree_iff_prime_squarefree.mpr (fun q hp bad =>
    (one q hp ((dvd_mul_right q q).trans bad)).2 bad)
  have w:=weight F.primeFactors (by
    intro q m
    have d := Nat.dvd_of_mem_primeFactors m
    have no5 : ¬5∣q := fun h => (show ¬5∣F by omega) (h.trans d)
    omega)
  rw [Nat.prod_primeFactors_of_squarefree sf] at w
  exact periodic (Eq.trans (Nat.ModEq.symm w) fm)
end SevenCompositeCharacter

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1

open Finset

/-- Distinct prime successors for the nonpaying three-mod-five roots at every level. -/
def H1 : Prop :=
  ∀t : ℕ, ∀Q : Finset ℕ, 2≤t →
    (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) →
    let F:=2^(2^t)+1
    F*256*(∏q∈Q,(q+1))=2^(2^t+1)*243*(∏q∈Q,q) →
    (Q.filter (fun r => r∣F ∧ r%5=3 ∧ r%3≠2)).card ≤
      (Q.filter (fun s => ¬s∣F ∧ (s%5=2 ∨ s%5=3))).card

/-- Bound configurations satisfying both the distinct-successor inequality and the residue-count congruence. -/
def H2 : Prop :=
  ∃B : ℕ, ∀t : ℕ, ∀Q : Finset ℕ, 512≤t →
    (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) → 23∉Q → 137∉Q → 547∉Q →
    let F:=2^(2^t)+1
    F*256*(∏q∈Q,(q+1))=2^(2^t+1)*243*(∏q∈Q,q) →
    (Q.filter (fun r => r∣F ∧ r%5=3 ∧ r%3≠2)).card ≤
        (Q.filter (fun s => ¬s∣F ∧ (s%5=2 ∨ s%5=3))).card →
    ((F.primeFactors.filter (fun q => q%5=2)).card +
       3*(F.primeFactors.filter (fun q => q%5=3)).card +
       2*(F.primeFactors.filter (fun q => q%5=4)).card)%4=1 →
    (∃r∈Q, ∃s∈Q, r≠s ∧ r∣F ∧ s∣F ∧ 2^(t+2)∣r-1 ∧ 2^(t+2)∣s-1 ∧ r%3=2) → t≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  rintro matching ⟨B,bound⟩
  refine ⟨B,?_⟩
  intro t Q ht qp no23 no137 no547 F E roots
  exact bound t Q ht qp no23 no137 no547 E (matching t Q (by omega) qp E)
    (SevenCompositeCharacter.counts (by omega : 2≤t) qp E) roots
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
