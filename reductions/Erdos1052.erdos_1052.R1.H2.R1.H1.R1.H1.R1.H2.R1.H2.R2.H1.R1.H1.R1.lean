import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1

/-!
# Restricting the unique supplier of 43 in the exponent-thirteen branch

The finite factorization and mass arguments in H1 exclude the dyadic source.
The three remaining balances each erase its unique ordinary supplier, consume
the sole 43, and retain the forced small-prime support. The original support
and the single-source form are from #48327, following @npnelson's saturation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1
open Finset

private theorem shifted {a q : ℕ} {U : Finset ℕ} (mem : q∈U) (edge : 43∣q+1)
    (bal : (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)) :
    (2^a+1)*2^19*((q+1)/43)*(∏p∈U.erase q,(p+1)) =
      2^(a+1)*(3^8*q)*(∏p∈U.erase q,p) := by
  have erased := ThirteenEleven.erase_member_balance mem bal
  have restore : 43*((q+1)/43)=q+1 := Nat.mul_div_cancel' edge
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<43)
  calc
    _ = (2^a+1)*2^19*(43*((q+1)/43))*(∏p∈U.erase q,(p+1)) := by ring
    _ = (2^a+1)*2^19*(q+1)*(∏p∈U.erase q,(p+1)) := by rw [restore]
    _ = 2^(a+1)*(3^8*43)*q*(∏p∈U.erase q,p) := erased
    _ = _ := by ring

/-- The binary source cannot pay 43. Its unique supplier and its exponent phase are restricted. -/
def H1 : Prop :=
  ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈({2,4,16,21,32,35,63,64,77,91}:Finset ℕ),a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p) →
    ¬43∣2^a+1 ∧ (Odd a ∨ a%16=8 ∨ 1048576∣a) ∧
    (a%16=8 → ((a/8).Prime ∨ ∃p : ℕ,p.Prime ∧ a=8*p^2 ∧ 2^(8*p+1)-1∈U ∧ (2^(8*p+1)-1).Prime)) ∧
    (773∈U → (¬773∣2^a+1) ∧
      (∃r∈U, 773∣r+1 ∧ 4637≤r ∧ (100000<r ∨ r∈({4637,13913,27827,72661,81937}:Finset ℕ))) ∧
      ((23∈U ∨ 31∈U ∨ 47∈U) → ((23∈U ∧ 31∉U) ∨ (31∈U ∧ 23∉U)))) ∧
    ∃q∈U, 43∣q+1 ∧ (q=257 ∨ q=773 ∨ q=1031 ∨ 2063≤q) ∧
      (∀r∈U,43∣r+1 → r=q) ∧ (a%16=8 → q=257) ∧ ¬43∣(q+1)/43

/-- Removing 257 consumes one factor of three and the unique factor of 43. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (V : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (Odd a ∨ a%16=8 ∨ 1048576∣a) → (a%16=8 → ((a/8).Prime ∨ ∃p : ℕ,p.Prime ∧ a=8*p^2 ∧ 2^(8*p+1)-1∈V ∧ (2^(8*p+1)-1).Prime)) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    (2^a+1)*2^20*(∏p∈V,(p+1))=2^(a+1)*(3^7*257)*(∏p∈V,p) →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (23∈V ∨ 31∈V ∨ 47∈V) → a≤M

/-- Removing 773 consumes two factors of three and the unique factor of 43. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (V : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (Odd a ∨ 1048576∣a) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    (2^a+1)*2^20*(∏p∈V,(p+1))=2^(a+1)*(3^6*773)*(∏p∈V,p) →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (¬773∣2^a+1) → (∃r∈V,773∣r+1 ∧ 4637≤r ∧ (100000<r ∨ r∈({4637,13913,27827,72661,81937}:Finset ℕ))) → ((23∈V ∧ 31∉V) ∨ (31∈V ∧ 23∉V)) → a≤M

/-- For any other possible supplier its quotient by 43 stays in the numerator. -/
def H4 : Prop :=
  ∃ M : ℕ, ∀ (a q : ℕ) (V : Finset ℕ), q.Prime → (q=1031 ∨ 2063≤q) → 43∣q+1 → ¬43∣(q+1)/43 → ¬11∣q+1 →
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (Odd a ∨ 1048576∣a) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))=2^(a+1)*(3^8*q)*(∏p∈V,p) →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (23∈V ∨ 31∈V ∨ 47∈V) → a≤M

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1.H1 := by
  rintro physical ⟨L,for257⟩ ⟨M,for773⟩ ⟨N,other⟩
  refine ⟨max L (max M N),?_⟩
  intro a U floor sieve pr no11 bal clean present
  have sub : ({2,4,16,21,32,35,63,64,77,91}:Finset ℕ) ⊆ ((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)) := by decide +kernel
  obtain ⟨no43,phase,primepow,if773,q,mq,edge,options,unique,at8,once⟩ :=
    physical a U floor (fun d h => sieve d (sub h)) pr bal
  have eq := shifted mq edge bal
  have free {p : ℕ} (m : p∈U.erase q) : ¬11∣p+1 ∧ ¬43∣p+1 :=
    ⟨clean p (mem_of_mem_erase m),fun e => (mem_erase.mp m).1 (unique p (mem_of_mem_erase m) e)⟩
  have base (p : ℕ) (m : p∈U.erase q) : p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) := by
    have mem := mem_of_mem_erase m
    obtain ⟨pp,n2,n11,n43,banned⟩ := pr p mem
    have n257 : p≠257 := by rintro rfl; exact (free m).2 (by decide)
    have n773 : p≠773 := by rintro rfl; exact (free m).2 (by decide)
    refine ⟨pp,?_⟩
    intro hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact n2 rfl | exact n11 rfl | exact n43 rfl | exact n257 rfl | exact n773 rfl | exact banned (by decide)
  have small : 23∈U.erase q ∨ 31∈U.erase q ∨ 47∈U.erase q := by
    have out : 47<q := by rcases options with h|h|h|h <;> omega
    rcases present with h|h|h
    · exact Or.inl (mem_erase.mpr ⟨by omega,h⟩)
    · exact Or.inr (Or.inl (mem_erase.mpr ⟨by omega,h⟩))
    · exact Or.inr (Or.inr (mem_erase.mpr ⟨by omega,h⟩))
  have rest {t : ℕ} (ne : t≠257) (qt : q=t) : Odd a ∨ 1048576∣a := by
    rcases phase with h|h|h
    · exact Or.inl h
    · exact (ne (qt ▸ at8 h)).elim
    · exact Or.inr h
  by_cases h257 : q=257
  · subst q
    have bal' : (2^a+1)*2^20*(∏p∈U.erase 257,(p+1))=2^(a+1)*(3^7*257)*(∏p∈U.erase 257,p) := by
      norm_num at eq ⊢
      nlinarith only [eq]
    have shape (idx : a%16=8) : (a/8).Prime ∨ ∃p : ℕ,p.Prime ∧ a=8*p^2 ∧ 2^(8*p+1)-1∈U.erase 257 ∧ (2^(8*p+1)-1).Prime := by
      rcases primepow idx with prime|⟨p,pp,pa,inU,leaf⟩
      · exact Or.inl prime
      · have two := pp.two_le
        have lb : (2:ℕ)^17 ≤ 2^(8*p+1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Or.inr ⟨p,pp,pa,mem_erase.mpr ⟨by norm_num at lb; omega,inU⟩,leaf⟩
    exact (for257 a _ floor sieve phase shape base ⟨no11,no43⟩ bal' (fun _ h => free h) small).trans (le_max_left _ _)
  have alt := rest h257 rfl
  by_cases h773 : q=773
  · subst q
    have bal' : (2^a+1)*2^20*(∏p∈U.erase 773,(p+1))=2^(a+1)*(3^6*773)*(∏p∈U.erase 773,p) := by
      norm_num at eq ⊢
      nlinarith only [eq]
    obtain ⟨out,⟨r,mr,dv,lb,window⟩,choose⟩ := if773 mq
    have witness : r∈U.erase 773 := mem_erase.mpr ⟨by omega,mr⟩
    have either : (23∈U.erase 773 ∧ 31∉U.erase 773) ∨ (31∈U.erase 773 ∧ 23∉U.erase 773) := by
      rcases choose present with ⟨h,n⟩|⟨h,n⟩
      · exact Or.inl ⟨mem_erase.mpr ⟨by decide,h⟩,fun m => n (mem_of_mem_erase m)⟩
      · exact Or.inr ⟨mem_erase.mpr ⟨by decide,h⟩,fun m => n (mem_of_mem_erase m)⟩
    exact (for773 a _ floor sieve alt base ⟨no11,no43⟩ bal' (fun _ h => free h) out ⟨r,witness,dv,lb,window⟩ either).trans
      ((le_max_left M N).trans (le_max_right _ _))
  have big : q=1031 ∨ 2063≤q := by rcases options with h|h|h|h <;> omega
  have answer := other a q _ (pr q mq).1 big edge once (clean q mq) floor sieve alt
    (fun p m => ⟨(base p m).1,(base p m).2,(mem_erase.mp m).1⟩) ⟨no11,no43⟩ eq (fun _ m => free m) small
  exact answer.trans ((le_max_right M N).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1
