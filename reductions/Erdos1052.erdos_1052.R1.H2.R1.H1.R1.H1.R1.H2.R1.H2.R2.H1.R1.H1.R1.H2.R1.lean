import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-!
# Exponent reduction for the residual with supplier 257

An odd prime primitive quotient removes its vertex and decreases the exponent
by two. A prime full Fermat source decreases it by one. The representative
therefore lies at most three positions below the original exponent. The three
bounds cover odd two-terminal sources, the intermediate index 8p, and the two
possible deep even shapes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
open Finset

/-- All solutions have a representative at most three indices below them,
with explicit terminal or prime-layer conditions. -/
def H1 : Prop :=
  ∃d:ℕ,d≤3 ∧ ∀(a:ℕ)(V:Finset ℕ), 16≤a →
    (Odd a ∨ a%16=8 ∨ 1048576∣a) →
    (∀r∈V,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    (∀r∈V,¬11∣r+1 ∧ ¬43∣r+1) →
    (23∈V ∨ 31∈V ∨ 47∈V) →
    ((2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^7*257)*(∏r∈V,r)) →
    ∃(b:ℕ)(W:Finset ℕ), b≤a ∧
      a≤b+d ∧
      16≤b ∧
      (∀r∈W,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) ∧
      (∀r∈W,¬11∣r+1 ∧ ¬43∣r+1) ∧
      (23∈W ∨ 31∈W ∨ 47∈W) ∧
      ((2^b+1)*2^20*(∏r∈W,(r+1))=2^(b+1)*(3^7*257)*(∏r∈W,r)) ∧
      ((Odd b ∧ b.Prime ∧ (∃r∈W,∃s∈W,r≠s ∧ r∣(2^b+1)/3 ∧ s∣(2^b+1)/3 ∧ 2*b∣r-1 ∧ 2*b∣s-1)) ∨
      (b=a ∧ W=V ∧
       ((∃p:ℕ,p.Prime ∧ b=8*p ∧ b%16=8) ∨ (∃k:ℕ,20≤k ∧ b=2^k ∧ ¬(2^b+1).Prime ∧
        (∃r∈W,∃s∈W,r≠s ∧ r∣2^b+1 ∧ s∣2^b+1 ∧ 4*b∣r-1 ∧ 4*b∣s-1)) ∨ (∃h p e:ℕ,20≤h ∧ p.Prime ∧ p≠2 ∧ 0<e ∧ b=2^(2^h)*p^e ∧
        (∀j,j<e → (2^(2^h)*p^j+1).Prime ∧ (2^(2^(2^h)*p^j+1)-1).Prime) ∧
        (∀j d,0<d → j+d<e → ¬p^d≡1 [MOD 2^(2^h)*p^j+1]) ∧
        (2≤e → p%3≠2) ∧ e≤2^(2^h) ∧
        (3≤e → p≡1 [MOD 15]) ∧ (9≤e → p≡1 [MOD 255]) ∧ (129≤e → p≡1 [MOD 65535]) ∧ (321≤e → p^5≡1 [MOD 641]) ∧ (32769≤e → p≡1 [MOD 4294967295])))))

/-- An odd prime exponent with two distinct primitive source primes. -/
def H2 : Prop :=
  ∃M:ℕ,∀(b:ℕ)(W:Finset ℕ), 16≤b →
    Odd b →
    b.Prime →
    (∀r∈W,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    (∀r∈W,¬11∣r+1 ∧ ¬43∣r+1) →
    (23∈W ∨ 31∈W ∨ 47∈W) →
    ((2^b+1)*2^20*(∏r∈W,(r+1))=2^(b+1)*(3^7*257)*(∏r∈W,r)) →
    (∃r∈W,∃s∈W,r≠s ∧ r∣(2^b+1)/3 ∧ s∣(2^b+1)/3 ∧ 2*b∣r-1 ∧ 2*b∣s-1) →
    b≤M

/-- The intermediate even exponent is eight times a prime. -/
def H3 : Prop :=
  ∃M:ℕ,∀(b:ℕ)(W:Finset ℕ), 16≤b →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), b%(2*d)≠d) →
    (∀r∈W,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    (∀r∈W,¬11∣r+1 ∧ ¬43∣r+1) →
    (23∈W ∨ 31∈W ∨ 47∈W) →
    (¬11∣2^b+1 ∧ ¬43∣2^b+1) →
    ((2^b+1)*2^20*(∏r∈W,(r+1))=2^(b+1)*(3^7*257)*(∏r∈W,r)) →
    (∃p:ℕ,p.Prime ∧ b=8*p ∧ b%16=8) →
    b≤M

/-- The deep even exponent is a composite Fermat-source case with two
supported terminals, or has the stated bounded sequence of prime layers. -/
def H4 : Prop :=
  ∃M:ℕ,∀(b:ℕ)(W:Finset ℕ), 16≤b →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), b%(2*d)≠d) →
    (∀r∈W,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    (∀r∈W,¬11∣r+1 ∧ ¬43∣r+1) →
    (23∈W ∨ 31∈W ∨ 47∈W) →
    (¬11∣2^b+1 ∧ ¬43∣2^b+1) →
    ((2^b+1)*2^20*(∏r∈W,(r+1))=2^(b+1)*(3^7*257)*(∏r∈W,r)) →
    ((∃k:ℕ,20≤k ∧ b=2^k ∧ ¬(2^b+1).Prime ∧
        (∃r∈W,∃s∈W,r≠s ∧ r∣2^b+1 ∧ s∣2^b+1 ∧ 4*b∣r-1 ∧ 4*b∣s-1)) ∨ (∃h p e:ℕ,20≤h ∧ p.Prime ∧ p≠2 ∧ 0<e ∧ b=2^(2^h)*p^e ∧
        (∀j,j<e → (2^(2^h)*p^j+1).Prime ∧ (2^(2^(2^h)*p^j+1)-1).Prime) ∧
        (∀j d,0<d → j+d<e → ¬p^d≡1 [MOD 2^(2^h)*p^j+1]) ∧
        (2≤e → p%3≠2) ∧ e≤2^(2^h) ∧
        (3≤e → p≡1 [MOD 15]) ∧ (9≤e → p≡1 [MOD 255]) ∧ (129≤e → p≡1 [MOD 65535]) ∧ (321≤e → p^5≡1 [MOD 641]) ∧ (32769≤e → p≡1 [MOD 4294967295]))) →
    b≤M

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  rintro ⟨d,loss,normal⟩ ⟨B,odd⟩ ⟨C,eight⟩ ⟨D,deep⟩
  refine ⟨max B (max C D)+3,?_⟩
  intro a V low sieve phase _ allowed seed bal shifts small
  obtain ⟨b,W,_,back,lb,pr,cl,sm,eq,form⟩ :=
    normal a V low phase allowed shifts small bal
  rcases form with ⟨parity,prime,two⟩|⟨rfl,rfl,shape⟩
  · have bound := odd b W lb parity prime pr cl sm eq two
    omega
  · rcases shape with mid|last
    · have bound := eight _ _ lb sieve pr cl sm seed eq mid
      omega
    · have bound := deep _ _ lb sieve pr cl sm seed eq last
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
