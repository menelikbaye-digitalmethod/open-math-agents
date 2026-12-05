import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H2.R2.H4.R1
-- Credit: @RGerhardt-Pressmind

/-!
The companion set determines the index, the exponent of 257, and the allocation
of the original blocks. Extracting 4111, 7927 and 8191 removes explicit factors
of 2, 257 and 991 from the two remaining equations. Through index 2000 the forced
prime placements and the two ordinary prime forests yield finite contradictions.
The remaining step treats the normalized equations at larger indices.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1
open Finset

/-- Reconstruct the parameters and strip the three distinguished primes from both sources. -/
def H1 : Prop :=
  ∀ (j e a : ℕ) (U V : Finset ℕ) (w : ℕ×ℕ),
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let I := Nat.log 257 (2^(s 2+L+1))
    let W : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    Even e → 0<e → j≤e → 607∉R → 991∉R → 1783∉R → (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) → j=1+∑r∈U,(r+1).factorization 257 →
    (2^a+1)*2^w.1*M U=2^(a-d)*257^j*w.2*P U →
    (257^e+1)*2^(26-w.1)*M V=2^(d+1)*257^(e-j)*(33572107/w.2)*P V →
    j=I ∧ e=I+s 257 ∧ w=W ∧ ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) ∧ (7927∈V → (∃!r, r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) ∧
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) ∧
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) ∧
    j=1+t 4111 B+∑p∈U\F,(p+1).factorization 257

/-- Eliminate the three exceptional low windows and identify the eight other possible records. -/
def H2 : Prop :=
  ∀ (j e a : ℕ) (U V : Finset ℕ) (w : ℕ×ℕ),
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    320≤j → j≤2000 → a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e → Disjoint U V →
    607∉R → 991∉R → 1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*M U=2^(a-d)*257^j*w.2*P U →
    (257^e+1)*2^(26-w.1)*M V=2^(d+1)*257^(e-j)*(33572107/w.2)*P V → (j,w)∈({(845,5,19),(889,0,1),(933,21,1783*991),(1209,15,19*991),(1253,10,991),(1458,11,1783),(1600,26,33572107),(1778,0,1)}:Finset (ℕ×(ℕ×ℕ)))

/-- Exclude each of the eight records by one of its individual prime-source equations. -/
def H3 : Prop :=
  ∀ (j e a : ℕ) (U V : Finset ℕ) (w : ℕ×ℕ),
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    (j,w)∈({(845,5,19),(889,0,1),(933,21,1783*991),(1209,15,19*991),(1253,10,991),(1458,11,1783),(1600,26,33572107),(1778,0,1)}:Finset (ℕ×(ℕ×ℕ))) → d≤a → 64≤a → j≤e →
    607∉R → 991∉R → 1783∉R → (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1) →
    (2^a+1)*2^w.1*M U=2^(a-d)*257^j*w.2*P U →
    (257^e+1)*2^(26-w.1)*M V=2^(d+1)*257^(e-j)*(33572107/w.2)*P V → False

/-- Bound the exponent for large reconstructed indices after the three primes have been removed. -/
def H4 : Prop :=
  ∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    ∃ A : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    2000<j → a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e → Disjoint U V →
    607∉R → 991∉R → 1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) →
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) → (7927∈V → (∃!r, r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) →
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) →
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) →
    j=1+t 4111 B+∑p∈U\F,(p+1).factorization 257 → a≤A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2.H4 := by
  intro recover windows exclude large j e V w
  obtain ⟨A,hA⟩ := large V
  refine ⟨A,?_⟩
  intro a U
  dsimp only
  intro ph da ha ep div je minJ dis n607 n991 n1783 mem sec pr sourceJ wm binary companion
  by_cases small : j≤2000
  · have row := windows j e a U V w minJ small ph da ha ep div je dis n607 n991 n1783 mem sec pr wm binary companion
    exact (exclude j e a U V w row da (by omega) je n607 n991 n1783
      (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2.2.1⟩) binary companion).elim
  · have big : 2000<j := by omega
    have ev := even_iff_two_dvd.mpr ((by decide : 2∣1024).trans div)
    obtain ⟨jr,er,wr,minimum,incoming,cleanU,cleanV,cost⟩ :=
      recover j e a U V w ev ep je n607 n991 n1783 pr wm sourceJ binary companion
    subst jr
    subst er
    subst wr
    exact hA a U big ph da ha ep div je dis n607 n991 n1783 mem sec pr wm minimum incoming cleanU cleanV cost

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1

