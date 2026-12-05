import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H2.R2
-- Credit: @RGerhardt-Pressmind

/-!
For a fixed dyadic weight, the companion exponent and its simple primes have
a common bound. Remove the forced prime blocks according to the occurrence
of 607 or 991. The two resulting equations share complementary coefficients.
Taking a maximum over the finite companion data gives the uniform bound.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2
open Finset

/-- The two raw source equations exclude every weight below 178. -/
def H1 : Prop :=
  ∀ (a e j j' : ℕ) (X Y : Finset ℕ),
    let d := (257^j).log2
    a%16=8 → d≤a → 0<e → Even e → j+j'=e → Disjoint X Y → (5∈X ∨ 5∈Y) →
    (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) → (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) →
    (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p) →
    (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p) →
    178≤j

/-- Bound the companion data and remove the three forced blocks from both sources. -/
def H2 : Prop :=
  ∀ j : ℕ, 178≤j → ∃ B : ℕ, ∀ (a e j' : ℕ) (X Y : Finset ℕ),
    let d := (257^j).log2
    a%16=8 → d≤a → 0<e → Even e → j+j'=e → Disjoint X Y → (5∈X ∨ 5∈Y) →
    (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) → (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) →
    (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p) →
    (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p) →
    let P := X∪Y
    let b := 607∈P
    let F : Finset ℕ := {3,5,7,19,31,223} ∪ (if b then {607} else {991,1783})
    let U := X\F
    let V := Y\F
    let R := U∪V
    let k := if b then 23 else 26
    let D := if b then 4196191 else 33572107
    let C : Finset (ℕ×ℕ) := if b then
      {(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}
      else {(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}
    e≤B ∧ (∀p∈Y,p≤B) ∧ 488≤a ∧ 1024∣e ∧ (j=186 ∨ j=312 ∨ 320≤j) ∧ F⊆P ∧
      (b ↔ 991∉P) ∧ (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) ∧
      (¬b → 320≤j ∧ 4111∈R ∧ (7927∈R ∨ 8191∈R)) ∧
      j=1+∑r∈U,(r+1).factorization 257 ∧ ∃w∈C,
        (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) ∧
        (257^e+1)*2^(k-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^j'*(D/w.2)*(∏r∈V,r)

/-- Bound the dyadic exponent for a fixed companion after removing the 607 blocks. -/
def H3 : Prop :=
  ∀ (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ), ∃ A : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    let d := (257^j).log2
    let R := U∪V
    a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    (j=186 ∨ j=312 ∨ 320≤j) → Disjoint U V → 607∉R → 991∉R →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)} : Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r) → a≤A

/-- Bound the dyadic exponent for a fixed companion after removing the 991 blocks. -/
def H4 : Prop :=
  ∀ (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ), ∃ A : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    let d := (257^j).log2
    let R := U∪V
    a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    320≤j → Disjoint U V → 607∉R → 991∉R →
    1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)} : Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r) → a≤A

private theorem common_bound {α : Type*} (S : Finset α) (f g : α → ℕ) :
    ∃ A : ℕ, ∀ x∈S, f x≤A ∧ g x≤A := by
  refine ⟨S.sup (fun x => max (f x) (g x)),?_⟩
  intro x hx
  have top := Finset.le_sup (f:=fun y => max (f y) (g y)) hx
  exact ⟨(Nat.le_max_left _ _).trans top,(Nat.le_max_right _ _).trans top⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1.H2 := by
  intro large normalized left right j
  by_cases short : j<178
  · refine ⟨0,?_⟩
    intro a X
    dsimp only
    intro h8 da xp witness dx
    obtain ⟨e,j',Y,ep,even,total,dis,five,yp,dy⟩ := witness
    exact (Nat.not_le_of_gt short (large a e j j' X Y h8 da ep even total dis five xp yp dx dy)).elim
  obtain ⟨B,norm⟩ := normalized j (by omega)
  let c607 : Finset (ℕ×ℕ) := {(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}
  let c991 : Finset (ℕ×ℕ) := {(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}
  let T := (range (B+1)).product ((range (B+1)).powerset.product (c607∪c991))
  let l (x : ℕ × Finset ℕ × (ℕ×ℕ)) := (left j x.1 x.2.1 x.2.2).choose
  let r (x : ℕ × Finset ℕ × (ℕ×ℕ)) := (right j x.1 x.2.1 x.2.2).choose
  obtain ⟨A,cap⟩ := common_bound T l r
  refine ⟨A,?_⟩
  intro a X
  dsimp only
  intro h8 da xp witness dx
  obtain ⟨e,j',Y,ep,even,total,dis,five,yp,dy⟩ := witness
  obtain ⟨eb,yb,ha,ed,indices,_support,exclusive,pr,deep,weight,w,hw,xred,yred⟩ :=
    norm a e j' X Y h8 da ep even total dis five xp yp dx dy
  let P := X∪Y
  let b := 607∈P
  let F : Finset ℕ := {3,5,7,19,31,223} ∪ (if b then {607} else {991,1783})
  let U := X\F
  let V := Y\F
  let R := U∪V
  have hw' : w∈(if b then c607 else c991) := hw
  have both : w∈c607∪c991 := by
    by_cases key : b
    · exact mem_union.mpr (Or.inl (by simpa only [if_pos key] using hw'))
    · exact mem_union.mpr (Or.inr (by simpa only [if_neg key] using hw'))
  have sub : V⊆range (B+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (yb p (mem_sdiff.mp hp).1))
  have caps := cap (e,V,w) (mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le eb),mem_product.mpr ⟨mem_powerset.mpr sub,both⟩⟩)
  have separated : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro p hu hv
    exact Finset.disjoint_left.mp dis (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
  have inside : R⊆P := by
    intro p hp
    obtain hu|hv := mem_union.mp hp
    · exact mem_union.mpr (Or.inl (mem_sdiff.mp hu).1)
    · exact mem_union.mpr (Or.inr (mem_sdiff.mp hv).1)
  have removed (p : ℕ) (hf : p∈F) : p∉R := by
    intro hp
    obtain hu|hv := mem_union.mp hp
    · exact (mem_sdiff.mp hu).2 hf
    · exact (mem_sdiff.mp hv).2 hf
  have diff : e-j=j' := by omega
  change (257^e+1)*2^((if b then 23 else 26)-w.1)*(∏q∈V,(q+1))=
    2^((257^j).log2+1)*257^j'*((if b then 4196191 else 33572107)/w.2)*(∏q∈V,q) at yred
  by_cases key : b
  · have no607 := removed 607 (by simp [F,key])
    have no991 : 991∉R := fun hp => (exclusive.mp key) (inside hp)
    have lim := (left j e V w).choose_spec a U h8 da ha ep ed (by omega) indices separated
      no607 no991 pr weight (by simpa only [if_pos key] using hw') xred
      (by simpa only [if_pos key,diff] using yred)
    exact lim.trans caps.1
  · have no607 : 607∉R := fun hp => key (inside hp)
    have no991 := removed 991 (by simp [F,key])
    have no1783 := removed 1783 (by simp [F,key])
    obtain ⟨index,has4111,nextPrime⟩ := deep key
    have lim := (right j e V w).choose_spec a U h8 da ha ep ed (by omega) index separated
      no607 no991 no1783 has4111 nextPrime pr weight (by simpa only [if_neg key] using hw') xred
      (by simpa only [if_neg key,diff] using yred)
    exact lim.trans caps.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2
