import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R3
import Mathlib

/-! Forks with two Mersenne leaves and forks on the route to a terminal paid for by the fixed core. The simple-parent and shift-budget lemmas are from the imported reduction by Chihiro-g. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R3_H2_R1
open Finset
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R3 (shift_prime_support shift_budget unique_parent)

private theorem child_lt {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime) (lo : ∀ q ∈ S, 3 ≤ q)
    {p r : ℕ} (pm : p∈S) (rm : r∈S) (d : r∣1+p) : r<p := by
  have pl := lo p pm
  have rl := lo r rm
  obtain ⟨k,hk⟩ := (hp p pm).odd_of_ne_two (by omega)
  have two : 2∣1+p := ⟨k+1, by omega⟩
  have cop := (Nat.coprime_primes Nat.prime_two (hp r rm)).mpr (by omega : 2≠r)
  have le := Nat.le_of_dvd (by omega : 0<1+p) (cop.mul_dvd_of_dvd_of_dvd two d)
  omega

/-- Repeated descent inside the finite support ends at a prime with no child. -/
private theorem terminal_path {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime) (lo : ∀ q ∈ S, 3 ≤ q)
    (s : ℕ) (hs : s∈S) : ∃ z∈S, (∀ w∈S, ¬w∣1+z) ∧
      Relation.ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣1+x) s z := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases child : ∃ w∈S, w∣1+s
    · obtain ⟨w,hw,d⟩ := child
      obtain ⟨z,hz,leaf,path⟩ := ih w (child_lt hp lo hs hw d) hw
      exact ⟨z,hz,leaf,Relation.ReflTransGen.head ⟨hs,hw,d⟩ path⟩
    · exact ⟨s,hs,fun w hw d => child ⟨w,hw,d⟩,Relation.ReflTransGen.refl⟩

private theorem avoids {D : ℕ → ℕ → Prop} {s z r p : ℕ}
    (steps : ∀ x y, D x y → y<x ∧ (y=r → x=p))
    (sp : s<p) (sr : s≠r) (path : Relation.ReflTransGen D s z) : z<p ∧ z≠r := by
  induction path with
  | refl => exact ⟨sp,sr⟩
  | tail _ edge ih =>
    obtain ⟨down,parent⟩ := steps _ _ edge
    exact ⟨down.trans ih.1,fun eq => ih.1.ne (parent eq)⟩

/-- Every terminal prime that is not Mersenne must spend at least one
valuation of an odd prime of the fixed core. -/
private theorem terminal_count {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    (S.filter (fun z => ordCompl[2] (1+z) ≠ 1 ∧ ∀ w ∈ S, ¬w ∣ 1+z)).card ≤
      ∑ g ∈ c.primeFactors, c.factorization g := by
  classical
  let targets := fun g => S.filter (fun z => g∣1+z)
  have sub : S.filter (fun z => ordCompl[2] (1+z) ≠ 1 ∧ ∀ w ∈ S, ¬w ∣ 1+z) ⊆
       c.primeFactors.biUnion targets := by
    intro z hz
    obtain ⟨zm,non,leaf⟩ := Finset.mem_filter.mp hz
    let g := (ordCompl[2] (1+z)).minFac
    have gp : g.Prime := Nat.minFac_prime non
    have dg : g ∣ ordCompl[2] (1+z) := Nat.minFac_dvd _
    have g2 : g ≠ 2 := fun eq => Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+z≠0) (by simpa only [eq] using dg)
    have d := dg.trans (Nat.ordCompl_dvd (1+z) 2)
    have support := shift_prime_support (fun p h => (hp p h).1) bal zm gp g2 d
    have gc := support.resolve_right (fun gm => leaf g gm d)
    exact Finset.mem_biUnion.mpr ⟨g,Nat.mem_primeFactors.mpr ⟨gp,gc,hc.pos.ne'⟩,Finset.mem_filter.mpr ⟨zm,d⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  intro g hg
  have gp := Nat.prime_of_mem_primeFactors hg
  have gc := Nat.dvd_of_mem_primeFactors hg
  have g2 : g≠2 := by
    intro eq
    have d2 : 2∣c := by simpa only [eq] using gc
    obtain ⟨k,hk⟩ := hc
    omega
  have gm : g∉S := fun h => (hp g h).2 (dvd_mul_of_dvd_right gc _)
  simpa only [targets,gm,if_false,add_zero] using shift_budget hc.pos (fun p h => (hp p h).1) bal gp g2

/-- Forks with a second, distinct Mersenne leaf reached through their larger sibling. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
      let fork := fun (p r s : ℕ) => p%3=1 ∧ (1+p).factorization 2 % 2=1 ∧
        r∈S ∧ 3<r ∧ r ∣ 1+p ∧ ordCompl[2] (1+r)=1 ∧ s∈S ∧ r<s ∧ s ∣ 1+p
      (S.filter (fun p => ∃ r s, fork p r s ∧ ∃ z ∈ S, z≠r ∧
        ordCompl[2] (1+z)=1 ∧ Relation.ReflTransGen edge s z)).card ≤ K

/-- Forks whose larger sibling leads to one specified non-Mersenne terminal prime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
      let fork := fun (p r s : ℕ) => p%3=1 ∧ (1+p).factorization 2 % 2=1 ∧
        r∈S ∧ 3<r ∧ r ∣ 1+p ∧ ordCompl[2] (1+r)=1 ∧ s∈S ∧ r<s ∧ s ∣ 1+p
      ∀ z ∈ S, ordCompl[2] (1+z) ≠ 1 → (∀ w ∈ S, ¬ w ∣ 1+z) →
      (S.filter (fun p => ∃ r s, fork p r s ∧ Relation.ReflTransGen edge s z)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R3.H2 := by
  classical
  intro double perTerminal c hc powerful
  obtain ⟨B,first⟩ := double c hc powerful
  obtain ⟨J,second⟩ := perTerminal c hc powerful
  refine ⟨B+(∑ g ∈ c.primeFactors, c.factorization g)*J,?_⟩
  intro a S
  dsimp only
  intro ha four interval hp bal
  let edge := fun (x y : ℕ) => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
  let fork := fun (p r s : ℕ) => p%3=1 ∧ (1+p).factorization 2 % 2=1 ∧
    r∈S ∧ 3<r ∧ r ∣ 1+p ∧ ordCompl[2] (1+r)=1 ∧ s∈S ∧ r<s ∧ s ∣ 1+p
  let G := S.filter (fun p => ∃ r s, fork p r s ∧ ∃ z ∈ S, z≠r ∧
    ordCompl[2] (1+z)=1 ∧ Relation.ReflTransGen edge s z)
  let T := S.filter (fun z => ordCompl[2] (1+z) ≠ 1 ∧ ∀ w ∈ S, ¬w ∣ 1+z)
  let F := fun z => S.filter (fun p => ∃ r s, fork p r s ∧ Relation.ReflTransGen edge s z)
  have good : G.card ≤ B := first a S ha four interval hp bal
  have point (z : ℕ) (hz : z∈T) : (F z).card ≤ J := by
    obtain ⟨zm,nm,term⟩ := Finset.mem_filter.mp hz
    exact second a S ha four interval hp bal z zm nm term
  have total : T.card ≤ ∑ g ∈ c.primeFactors, c.factorization g := terminal_count hc hp bal
  have unionBound : (T.biUnion F).card ≤ (∑ g ∈ c.primeFactors, c.factorization g)*J := calc
    _ ≤ ∑ z ∈ T, (F z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ T, J := Finset.sum_le_sum point
    _ = T.card*J := by simp
    _ ≤ _ := Nat.mul_le_mul_right J total
  have pr (v : ℕ) (hv : v∈S) := (hp v hv).1
  have lo (v : ℕ) (hv : v∈S) := (Finset.mem_Icc.mp (interval hv)).1
  apply le_trans (Finset.card_le_card (t := G ∪ T.biUnion F) ?_)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add good unionBound))
  intro p pm
  obtain ⟨ps,pr3,pv,r,rm,hr,rd,rmer,s,sm,rs,sd⟩ := Finset.mem_filter.mp pm
  have fk : fork p r s := ⟨pr3,pv,rm,hr,rd,rmer,sm,rs,sd⟩
  obtain ⟨z,zm,term,path⟩ := terminal_path pr lo s sm
  by_cases mers : ordCompl[2] (1+z)=1
  · have par := unique_parent hc interval hp bal rm
    have steps : ∀ x y, edge x y → y<x ∧ (y=r → x=p) := by
      intro x y ⟨xm,ym,div⟩
      refine ⟨child_lt pr lo xm ym div,?_⟩
      intro eq
      have into : r∣1+x := eq ▸ div
      exact (Finset.card_le_one.mp par) x (Finset.mem_filter.mpr ⟨xm,into⟩) p
        (Finset.mem_filter.mpr ⟨ps,rd⟩)
    have distinct := (avoids steps (child_lt pr lo ps sm sd) rs.ne' path).2
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ps,r,s,fk,z,zm,distinct,mers,path⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨z,Finset.mem_filter.mpr ⟨zm,mers,term⟩,Finset.mem_filter.mpr ⟨ps,r,s,fk,path⟩⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R3_H2_R1
