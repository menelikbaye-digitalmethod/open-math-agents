import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1

/-! Two children of the same shift cannot repeatedly lead back to a finite
set of marked primes. We count such children at every depth. The remaining
case has an entire descendant tree avoiding the core and all small primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1_H3_R2
open Finset
open scoped Classical

/-- Count children in forks for which both child branches contain a marked vertex.
Edges point from a divisor to the shift in which it occurs. -/
def H1 : Prop := ∀ (S B : Finset ℕ) (d : ℕ → ℕ),
  let E := fun r s : ℕ => r∈S ∧ s∈S ∧ r∣d s
  let A := S.filter (fun s => ∃ b∈B, Relation.ReflTransGen E b s)
  let J := A.filter (fun q => ∃ s∈S, ∃ w∈A,w≠q ∧ q∣d s ∧ w∣d s)
  (∀ r∈S,∀ p∈S,∀ s∈S,r∣d p → r∣d s → p=s) → J.card ≤ 2*B.card

theorem marked_branch_bound : H1 := by
  intro S B d E A J unique
  have sub : A⊆S := filter_subset _ _
  let children := fun s => A.filter (fun r => r∣d s)
  let multi := fun s => if 2≤(children s).card then children s else ∅
  have up (r s : ℕ) (m : r∈A) (n : s∈S) (dv : r∣d s) : s∈A := by
    obtain ⟨mr,b,hb,path⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨n,b,hb,path.tail ⟨mr,n,dv⟩⟩
  have nonempty (s : ℕ) (m : s∈A) (out : s∉B) : (children s).Nonempty := by
    obtain ⟨_,b,hb,path⟩ := mem_filter.mp m
    cases path with
    | refl => exact (out hb).elim
    | @tail r s path e =>
      exact ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨e.1,b,hb,path⟩,e.2.2⟩⟩
  have separate : (↑A : Set ℕ).PairwiseDisjoint children := by
    intro p mp s ms ne
    apply disjoint_left.mpr
    intro r hr hs
    obtain ⟨mr,dv⟩ := mem_filter.mp hr
    exact ne (unique r (sub mr) p (sub mp) s (sub ms) dv (mem_filter.mp hs).2)
  have unionSub : A.biUnion children ⊆ A := by
    intro r m
    obtain ⟨s,_,h⟩ := mem_biUnion.mp m
    exact (mem_filter.mp h).1
  have lim := card_le_card unionSub
  rw [card_biUnion separate] at lim
  have cover : J ⊆ A.biUnion multi := by
    intro q m
    obtain ⟨hq,s,ms,w,mw,ne,qd,wd⟩ := mem_filter.mp m
    have cq : q∈children s := mem_filter.mpr ⟨hq,qd⟩
    have cw : w∈children s := mem_filter.mpr ⟨mw,wd⟩
    have two : 2≤(children s).card := by
      by_contra! h
      exact ne (card_le_one.mp (by omega : (children s).card≤1) w cw q cq)
    exact mem_biUnion.mpr ⟨s,up q s hq ms qd,by simpa [multi,two] using cq⟩
  have count := (card_le_card cover).trans card_biUnion_le
  have point (s : ℕ) (m : s∈A) : (multi s).card+2≤2*(children s).card+2*(if s∈B then 1 else 0) := by
    by_cases many : 2≤(children s).card
    · simp only [multi,if_pos many]; omega
    · simp only [multi,if_neg many,card_empty,zero_add]
      by_cases mb : s∈B
      · simp [mb]
      · have one := card_pos.mpr (nonempty s m mb)
        simp only [if_neg mb]; omega
  have sum := sum_le_sum point
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←Finset.card_filter] at sum
  change (∑ s∈A,(multi s).card) + A.card * 2 ≤ 2*(∑ s∈A,(children s).card) + 2*(A.filter (·∈B)).card at sum
  have small : (A.filter (·∈B)).card ≤ B.card := card_le_card (fun _ h => (mem_filter.mp h).2)
  change (J).card ≤ _
  omega


/-- Bound the forks where at least one child has an entire descendant tree
free of small primes and of factors of the fixed odd core. The cutoff R can
depend on the core. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors,2≤c.factorization p) →
  ∃ R L K : ℕ, 127≤R ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors,(1+p^b.factorization p)
    let d := fun s : ℕ => ordCompl[2] (1+s)
    let D := c.primeFactors ∪ (range (R+1)).filter Nat.Prime
    let B := S∩D ∪ D.biUnion (fun p => S.filter (fun s => p∣d s))
    let E := fun r s : ℕ => r∈S ∧ s∈S ∧ r∣d s
    let A := S.filter (fun s => ∃ y∈B,Relation.ReflTransGen E y s)
    let T := S.filter (fun q => d q∈S ∧ 32∣1+q ∧ (1+q).factorization 2 % 4=3 ∧
      d q % 3=1 ∧ q%3=1 ∧ (d q % 5=1 ∨ d q % 5=3))
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S,p.Prime ∧ ¬p∣b) →
    u*(∏ q∈S,(1+q))=2*b*(∏ q∈S,q) →
    (T.filter (fun q => ∃ s∈S,∃ w∈S,w≠q ∧ L*q < 1+s ∧ q*w∣d s ∧
      (q∉A ∨ w∉A))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1.H3 := by
  intro bound clean c hc power
  obtain ⟨R,L,K,_,small⟩ := clean c hc power
  let D := c.primeFactors ∪ (range (R+1)).filter Nat.Prime
  let allowance := D.card+∑ p∈D,(c.factorization p+1)
  refine ⟨L,K+2*allowance,?_⟩
  intro a S b u T ha count interval pr bal _
  let d := fun s : ℕ => ordCompl[2] (1+s)
  let B := S∩D ∪ D.biUnion (fun p => S.filter (fun s => p∣d s))
  let E := fun r s : ℕ => r∈S ∧ s∈S ∧ r∣d s
  let A := S.filter (fun s => ∃ y∈B,Relation.ReflTransGen E y s)
  let J := A.filter (fun q => ∃ s∈S,∃ w∈A,w≠q ∧ q∣d s ∧ w∣d s)
  let G := T.filter (fun q => ∃ s∈S,∃ w∈S,w≠q ∧ L*q < 1+s ∧ q*w∣d s ∧ (q∉A ∨ w∉A))
  have hp := fun p (m : p∈S) => (pr p m).1
  have hd (s : ℕ) (_ : s∈S) : d s≠0 := (Nat.ordCompl_pos 2 (by omega : 1+s≠0)).ne'
  have dem {p : ℕ} (pp : p.Prime) := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget hc.pos.ne'
    hp hd (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.odd_demands_divide bal) pp
  have unique (r : ℕ) (mr : r∈S) (p : ℕ) (mp : p∈S) (s : ℕ) (ms : s∈S)
      (dp : r∣d p) (ds : r∣d s) : p=s := by
    have cap := dem (hp r mr)
    have out : ¬r∣c := fun dv => (pr r mr).2 (dv.mul_left _)
    rw [Nat.factorization_eq_zero_of_not_dvd out,if_pos mr] at cap
    exact card_le_one.mp cap p (mem_filter.mpr ⟨mp,dp⟩) s (mem_filter.mpr ⟨ms,ds⟩)
  have budget (p : ℕ) (m : p∈D) : (S.filter (fun s => p∣d s)).card≤c.factorization p+1 := by
    have prime : p.Prime := (mem_union.mp m).elim Nat.prime_of_mem_primeFactors (fun h => (mem_filter.mp h).2)
    have h := dem prime
    split_ifs at h <;> omega
  have bcap : B.card≤allowance := (card_union_le ..).trans (Nat.add_le_add
    (card_le_card (inter_subset_right : S∩D⊆D)) (card_biUnion_le.trans (sum_le_sum budget)))
  have jc : J.card≤2*allowance := (bound S B d unique).trans (Nat.mul_le_mul_left 2 bcap)
  have gc : G.card≤K := small a S ha count interval pr bal
  apply le_trans (card_le_card (t:=G∪J) ?_) ((card_union_le ..).trans (Nat.add_le_add gc jc))
  intro q m
  obtain ⟨qt,s,ms,k,w,lk,_,eq,_,mw,ne,dv,_⟩ := mem_filter.mp m
  by_cases qa : q∈A
  · by_cases wa : w∈A
    · exact mem_union_right _ (mem_filter.mpr ⟨qa,s,ms,w,wa,ne,(dvd_mul_right q w).trans dv,(dvd_mul_left w q).trans dv⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨qt,s,ms,w,mw,ne,eq ▸ Nat.mul_lt_mul_of_pos_right lk (hp q (mem_filter.mp qt).1).pos,dv,Or.inr wa⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨qt,s,ms,w,mw,ne,eq ▸ Nat.mul_lt_mul_of_pos_right lk (hp q (mem_filter.mp qt).1).pos,dv,Or.inl qa⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1_H3_R2
