import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1

/-! # Shared repeated suppliers in the 19423 branch

Remove the nine fixed ordinary primes and 19423 from the ordinary support.
If two distinct remaining primes p and q have a repeated prime factor in
common in p+1 and q+1, count both recipients. The other repeated suppliers
can be assigned injectively. This separates ordinary divisibility failures
from shared repeated suppliers. A bounded remaining support is already finite. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4_R1
open Finset

/-- Actual suppliers and the transfer from ordinary divisibility gaps and shared receipts. -/
def H1 : Prop :=
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
  let P := 59649589127497217
  let Q := 5704689200685129054721
  let R (n : ℕ) (S : Finset ℕ) :=
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧
    (∀p∈S,25000≤ p ∧ S.card+3≤ p) ∧ (∀p∈F,p∣ n) ∧ padicValNat 2 n%256=128 ∧
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 ∧ (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 ∧
    P∈S ∧ Q∈S ∧ (∀p : ℕ,p.Prime → p≠2 → p∣ n → e p=1 → p<50000 → p∈insert 19423 F) ∧
    ¬16381∣ n ∧ 19423∣ n
  let T (n : ℕ) (S : Finset ℕ) := (((n.primeFactors.erase 2)\S)\F).erase 19423
  let J (X S : Finset ℕ) := X.filter fun p =>
    ((X.erase p).filter fun q => (S.filter fun u => u∣ p+1 ∧ u∣ q+1).Nonempty).Nonempty
  let B (n : ℕ) :=
    let l := (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)).sort (·≤·)
    ((l.zip l.tail).filter fun t => decide (¬t.1∣ t.2+1)).length
  let C (n : ℕ) (S : Finset ℕ) :=
    let X := T n S
    3≤ S.card ∧ S.card≤954000000 ∧ 100000000001/100000000000<(∏p∈S,(1+5/(p:ℚ))) ∧
    1942446973841/1942400000000≤(∏p∈X,(1+(p:ℚ))/p) ∧ (∃z∈S\{P,Q},z≤500004191228*(S.card-2)) ∧
    (S.card=3 → ∃z∈S,25000≤ z ∧ z≤500004191222 ∧ S=insert z {P,Q}) ∧
    3≤ X.card ∧ (∀p∈X,p.Prime ∧ 50000≤ p) ∧
    (X.card=3 → ∃p∈X,(∀q∈X,p≤ q) ∧ p≤124021 ∧ ∃u∈S,u≤62011 ∧ (p+1=2*u ∨ p+1=4*u)) ∧
    (∀p∈X,(∀q∈X,p≤ q) → p≤239044 → (p∈({126943,131071,155383}:Finset ℕ) ∨
      ∃u∈S,p+1=2*u ∨ p+1=4*u ∨ p+1=8*u)) ∧
    ((∃p∈X,∀u∈S,¬u∣ p+1) ∨ (J X S).Nonempty)
  ∀g k : ℕ,∃A : ℕ,∀n S,R n S → C n S ∧
    ((T n S).card≤ g ∨ B n≤ g ∧ (J (T n S) S).card≤ k → padicValNat 2 n≤ A)

/-- Bound failed ordinary divisibilities after the finite four-extra-prime case. -/
def H2 : Prop :=
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
  let P := 59649589127497217
  let Q := 5704689200685129054721
  let R (n : ℕ) (S : Finset ℕ) :=
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧
    (∀p∈S,25000≤ p ∧ S.card+3≤ p) ∧ (∀p∈F,p∣ n) ∧ padicValNat 2 n%256=128 ∧
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 ∧ (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 ∧
    P∈S ∧ Q∈S ∧ (∀p : ℕ,p.Prime → p≠2 → p∣ n → e p=1 → p<50000 → p∈insert 19423 F) ∧
    ¬16381∣ n ∧ 19423∣ n
  let T (n : ℕ) (S : Finset ℕ) := (((n.primeFactors.erase 2)\S)\F).erase 19423
  let J (X S : Finset ℕ) := X.filter fun p =>
    ((X.erase p).filter fun q => (S.filter fun u => u∣ p+1 ∧ u∣ q+1).Nonempty).Nonempty
  let B (n : ℕ) :=
    let l := (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)).sort (·≤·)
    ((l.zip l.tail).filter fun t => decide (¬t.1∣ t.2+1)).length
  let C (n : ℕ) (S : Finset ℕ) :=
    let X := T n S
    3≤ S.card ∧ S.card≤954000000 ∧ 100000000001/100000000000<(∏p∈S,(1+5/(p:ℚ))) ∧
    1942446973841/1942400000000≤(∏p∈X,(1+(p:ℚ))/p) ∧ (∃z∈S\{P,Q},z≤500004191228*(S.card-2)) ∧
    (S.card=3 → ∃z∈S,25000≤ z ∧ z≤500004191222 ∧ S=insert z {P,Q}) ∧
    3≤ X.card ∧ (∀p∈X,p.Prime ∧ 50000≤ p) ∧
    (X.card=3 → ∃p∈X,(∀q∈X,p≤ q) ∧ p≤124021 ∧ ∃u∈S,u≤62011 ∧ (p+1=2*u ∨ p+1=4*u)) ∧
    (∀p∈X,(∀q∈X,p≤ q) → p≤239044 → (p∈({126943,131071,155383}:Finset ℕ) ∨
      ∃u∈S,p+1=2*u ∨ p+1=4*u ∨ p+1=8*u)) ∧
    ((∃p∈X,∀u∈S,¬u∣ p+1) ∨ (J X S).Nonempty)
  let M (n : ℕ) (S : Finset ℕ) :=
    let W := ∏p∈(n.primeFactors.erase 2\S)\F,(1+(p:ℚ))/p
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    1000075670/1000000000≤ W ∧ W≤4398379319617/4398046511104 ∧
    16∣ e P ∧ e P%128≠64 ∧ e P%256≠128 ∧ 8∣ e Q ∧ (s=3 ∨ s=4 ∨ s=8 ∨ 10≤ s)
  ∃g : ℕ,∀n S,R n S → C n S → M n S → 4≤(T n S).card → B n≤ g

/-- Bound all ordinary recipients incident to a shared repeated supplier. -/
def H3 : Prop :=
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
  let P := 59649589127497217
  let Q := 5704689200685129054721
  let R (n : ℕ) (S : Finset ℕ) :=
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧
    (∀p∈S,25000≤ p ∧ S.card+3≤ p) ∧ (∀p∈F,p∣ n) ∧ padicValNat 2 n%256=128 ∧
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 ∧ (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 ∧
    P∈S ∧ Q∈S ∧ (∀p : ℕ,p.Prime → p≠2 → p∣ n → e p=1 → p<50000 → p∈insert 19423 F) ∧
    ¬16381∣ n ∧ 19423∣ n
  let T (n : ℕ) (S : Finset ℕ) := (((n.primeFactors.erase 2)\S)\F).erase 19423
  let J (X S : Finset ℕ) := X.filter fun p =>
    ((X.erase p).filter fun q => (S.filter fun u => u∣ p+1 ∧ u∣ q+1).Nonempty).Nonempty
  let C (n : ℕ) (S : Finset ℕ) :=
    let X := T n S
    3≤ S.card ∧ S.card≤954000000 ∧ 100000000001/100000000000<(∏p∈S,(1+5/(p:ℚ))) ∧
    1942446973841/1942400000000≤(∏p∈X,(1+(p:ℚ))/p) ∧ (∃z∈S\{P,Q},z≤500004191228*(S.card-2)) ∧
    (S.card=3 → ∃z∈S,25000≤ z ∧ z≤500004191222 ∧ S=insert z {P,Q}) ∧
    3≤ X.card ∧ (∀p∈X,p.Prime ∧ 50000≤ p) ∧
    (X.card=3 → ∃p∈X,(∀q∈X,p≤ q) ∧ p≤124021 ∧ ∃u∈S,u≤62011 ∧ (p+1=2*u ∨ p+1=4*u)) ∧
    (∀p∈X,(∀q∈X,p≤ q) → p≤239044 → (p∈({126943,131071,155383}:Finset ℕ) ∨
      ∃u∈S,p+1=2*u ∨ p+1=4*u ∨ p+1=8*u)) ∧
    ((∃p∈X,∀u∈S,¬u∣ p+1) ∨ (J X S).Nonempty)
  let M (n : ℕ) (S : Finset ℕ) :=
    let W := ∏p∈(n.primeFactors.erase 2\S)\F,(1+(p:ℚ))/p
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    1000075670/1000000000≤ W ∧ W≤4398379319617/4398046511104 ∧
    16∣ e P ∧ e P%128≠64 ∧ e P%256≠128 ∧ 8∣ e Q ∧ (s=3 ∨ s=4 ∨ s=8 ∨ 10≤ s)
  ∃k : ℕ,∀n S,R n S → C n S → M n S → 4≤(T n S).card →
    (J (T n S) S).Nonempty → (J (T n S) S).card≤ k

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1.H4 := by
  intro normal plain shared
  obtain ⟨g,gap⟩ := plain
  obtain ⟨k,rows⟩ := shared
  obtain ⟨A,bound⟩ := normal (max g 3) k
  refine ⟨A,?_⟩
  intro n S
  dsimp only
  intro h hs size fd rem adm _ thin pS e16 ep64 ep128 qS e8 phase _ wl wu loc off hit
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
  let P := 59649589127497217
  let Q := 5704689200685129054721
  let R (n : ℕ) (S : Finset ℕ) :=
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧
    (∀p∈S,25000≤ p ∧ S.card+3≤ p) ∧ (∀p∈F,p∣ n) ∧ padicValNat 2 n%256=128 ∧
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 ∧ (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 ∧
    P∈S ∧ Q∈S ∧ (∀p : ℕ,p.Prime → p≠2 → p∣ n → e p=1 → p<50000 → p∈insert 19423 F) ∧
    ¬16381∣ n ∧ 19423∣ n
  let T (n : ℕ) (S : Finset ℕ) := (((n.primeFactors.erase 2)\S)\F).erase 19423
  let J (X S : Finset ℕ) := X.filter fun p =>
    ((X.erase p).filter fun q => (S.filter fun u => u∣ p+1 ∧ u∣ q+1).Nonempty).Nonempty
  have raw : R n S := ⟨h,hs,size,fd,rem,adm,thin,pS,qS,loc,off,hit⟩
  obtain ⟨data,close⟩ := bound n S raw
  apply close
  by_cases small : (T n S).card≤3
  · exact Or.inl (small.trans (le_max_right _ _))
  · have four : 4≤(T n S).card := by omega
    have left := gap n S raw data ⟨wl,wu,e16,ep64,ep128,e8,phase⟩ four
    refine Or.inr ⟨left.trans (le_max_left _ _),?_⟩
    by_cases recv : (J (T n S) S).Nonempty
    · exact rows n S raw data ⟨wl,wu,e16,ep64,ep128,e8,phase⟩ four recv
    · have empty := Finset.not_nonempty_iff_eq_empty.mp recv
      change (J (T n S) S).card≤ k
      simp only [empty,Finset.card_empty,Nat.zero_le]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4_R1
