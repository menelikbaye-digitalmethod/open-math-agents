import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-!
# Deep exponents in the 257-supplier equation

The odd coindex of a deep exponent is one. For the remaining pure powers
of two a large Fermat divisor has a distinct large prime dividing its shift.
Only a uniform bound for these pure exponents remains.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1
open Finset

/-- Every odd coindex of a deep exponent is at most one. -/
def H1 : Prop :=
  ∃T:ℕ,T≤1 ∧ ∀(a k t:ℕ)(W:Finset ℕ), 4≤k → Odd t → a=2^k*t →
    (∀r∈W,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    ((2^a+1)*2^20*(∏r∈W,(r+1))=2^(a+1)*(3^7*257)*(∏r∈W,r)) → t≤T

/-- A large source prime and a different large prime dividing its shift
lie in the original support. -/
def H2 : Prop :=
  ∃A B:ℕ,4096≤A ∧ 226≤B ∧ ∀(a k:ℕ)(W:Finset ℕ), 20≤k → a=2^k →
    (∀r∈W,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    ((2^a+1)*2^20*(∏r∈W,(r+1))=2^(a+1)*(3^7*257)*(∏r∈W,r)) →
    ∃r∈W,∃c∈W,r≠c ∧ r.Prime ∧ r∣2^a+1 ∧ 4*a∣r-1 ∧ 2^(max A (2^(k/2)))<r ∧
      c.Prime ∧ c∣r+1 ∧ ¬c∣2^a+1 ∧ 2^(max B (2^(k/4)))<c

/-- Bound the pure exponent with its two Fermat divisors and its large supported predecessor. -/
def H3 : Prop :=
  ∃M:ℕ,∀(a k:ℕ)(W:Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀r∈W,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    (∀r∈W,¬11∣r+1 ∧ ¬43∣r+1) →
    (23∈W ∨ 31∈W ∨ 47∈W) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    ((2^a+1)*2^20*(∏r∈W,(r+1))=2^(a+1)*(3^7*257)*(∏r∈W,r)) →
    20≤k → a=2^k → ¬(2^a+1).Prime → (∃u∈W,∃v∈W,u≠v ∧ u∣2^a+1 ∧ v∣2^a+1 ∧ 4*a∣u-1 ∧ 4*a∣v-1) →
    (∃r∈W,∃c∈W,r≠c ∧ r.Prime ∧ r∣2^a+1 ∧ 4*a∣r-1 ∧ 2^(max 4096 (2^(k/2)))<r ∧
      c.Prime ∧ c∣r+1 ∧ ¬c∣2^a+1 ∧ 2^(max 226 (2^(k/4)))<c) → a≤M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H4 := by
  rintro ⟨T,cap,no⟩ ⟨A,B,baseA,baseB,large⟩ ⟨M,bound⟩
  refine ⟨M,?_⟩
  intro a W low sieve ok shifts small seed bal cases
  rcases cases with ⟨k,k20,shape,np,two⟩|⟨h,p,e,h20,pp,p2,ep,shape,_⟩
  · obtain ⟨r,rm,c,cm,ne,rp,rd,ro,rBig,cp,cd,cs,cBig⟩ := large a k W k20 shape ok bal
    have ra := Nat.pow_le_pow_right (by decide : 0<2) (max_le_max_right (2^(k/2)) baseA)
    have ca := Nat.pow_le_pow_right (by decide : 0<2) (max_le_max_right (2^(k/4)) baseB)
    exact bound a k W low sieve ok shifts small seed bal k20 shape np two
      ⟨r,rm,c,cm,ne,rp,rd,ro,ra.trans_lt rBig,cp,cd,cs,ca.trans_lt cBig⟩
  · have kh : 4≤2^h := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤h by omega)
    have co : Odd (p^e) := (pp.odd_of_ne_two p2).pow
    have pe : 1<p^e := one_lt_pow₀ pp.one_lt (by omega)
    have ct := no a (2^h) (p^e) W kh co shape ok bal
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1
