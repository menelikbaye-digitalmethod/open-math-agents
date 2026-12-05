import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H2.R2.H3.R1
-- Credit: @RGerhardt-Pressmind

/-!
The adjacent primes x<y in the binary source can form long runs with x dividing
y+1. The exponent is bounded as soon as the number of failures of this divisibility
is bounded. The companion prime set V reconstructs the index, the exponent of 257
and the allocation of the three fixed blocks. Up to index 1000 only six allocations
pass the two product inequalities. The last two steps concern just the number of
divisibility failures in the small and large index ranges.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1
open Finset

/-- A bound on the number of adjacent divisibility failures bounds the binary exponent. -/
def H1 : Prop :=
  ∀ (d u K g : ℕ), Odd K → ∃ A : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    d ≤ a → (∀p∈U,p.Prime ∧ 2 < p) →
    (((U.sort (· ≤ ·)).zip (U.sort (· ≤ ·)).tail).filter (fun xy => decide (¬xy.1 ∣ xy.2+1))).length ≤ g →
    (2^a+1)*2^u*(∏r∈U,(r+1))=2^(a-d)*K*(∏r∈U,r) → a ≤ A

/-- Recover all three parameters from the companion prime set and determine the finite index windows. -/
def H2 : Prop :=
  ∀ (j e a : ℕ) (U V : Finset ℕ) (w : ℕ×ℕ),
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 31+8*s 223+10*s 607
    let i := Nat.log 257 (2^(s 2+L+1))
    let v : ℕ×ℕ := (23-L,4196191/(31^s 31*223^s 223*607^s 607))
    let d := (257^j).log2
    186≤j → d≤a → 0<e → 1024∣e → j≤e → 607∉U∪V → (∀r∈U∪V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r) →
    j=i ∧ e=i+s 257 ∧ w=v ∧ ((e%2048=1024 → ∀m∈({3,13,17,19,23,29,49}:Finset ℕ), ¬m∣e) ∧
     (2^20∣e → 2^22∣e) ∧ (2^24∣e → 2^25∣e)) ∧
    (j≤1000 → (j,w)∈({(186,5,31),(312,10,607),(391,8,223),(577,13,223*31),(703,18,607*223),(889,0,1)}:Finset (ℕ×(ℕ×ℕ))))

/-- Bound the number of gaps for the six remaining small allocations. -/
def H3 : Prop :=
  ∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 31+8*s 223+10*s 607
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (23-L,4196191/(31^s 31*223^s 223*607^s 607))
    let e := j+s 257
    let d := (257^j).log2
    ∃ g : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    (j,w)∈({(186,5,31),(312,10,607),(391,8,223),(577,13,223*31),(703,18,607*223),(889,0,1)}:Finset (ℕ×(ℕ×ℕ))) → ((e%2048=1024 → ∀m∈({3,13,17,19,23,29,49}:Finset ℕ), ¬m∣e) ∧
     (2^20∣e → 2^22∣e) ∧ (2^24∣e → 2^25∣e)) →
    a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    Disjoint U V → 607∉U∪V → 991∉U∪V → (∀r∈U∪V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r) →
    (((U.sort (· ≤ ·)).zip (U.sort (· ≤ ·)).tail).filter (fun xy => decide (¬xy.1 ∣ xy.2+1))).length ≤ g

/-- Bound the number of gaps for the reconstructed parameters with index greater than 1000. -/
def H4 : Prop :=
  ∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 31+8*s 223+10*s 607
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (23-L,4196191/(31^s 31*223^s 223*607^s 607))
    let e := j+s 257
    let d := (257^j).log2
    ∃ g : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    1000<j → ((e%2048=1024 → ∀m∈({3,13,17,19,23,29,49}:Finset ℕ), ¬m∣e) ∧
     (2^20∣e → 2^22∣e) ∧ (2^24∣e → 2^25∣e)) →
    a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    Disjoint U V → 607∉U∪V → 991∉U∪V → (∀r∈U∪V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r) →
    (((U.sort (· ≤ ·)).zip (U.sort (· ≤ ·)).tail).filter (fun xy => decide (¬xy.1 ∣ xy.2+1))).length ≤ g

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2.H3 := by
  intro gap recover small large j e V w
  by_cases wm : w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ))
  · have ot : ∀z∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ)), Odd z.2 := by decide +kernel
    have odd : Odd (257^j*w.2) := ((by decide : Odd 257).pow : Odd (257^j)).mul (ot w wm)
    obtain ⟨g,hg⟩ := small V
    obtain ⟨k,hk⟩ := large V
    obtain ⟨A,hA⟩ := gap (257^j).log2 w.1 (257^j*w.2) (max g k) odd
    refine ⟨A,?_⟩
    intro a U
    dsimp only
    intro phase da al ep dv je admiss dis nog no9 pr quota _ binary companion
    have ok := recover j e a U V w (by omega) da ep dv je nog pr wm binary companion
    obtain ⟨rj,re,rw,ex,rows⟩ := ok
    apply hA a U da (fun p hp => ⟨(pr p (Finset.mem_union_left V hp)).2.1,
      by have := (pr p (Finset.mem_union_left V hp)).1; omega⟩) ?_
      (by simpa only [Nat.mul_assoc] using binary)
    by_cases cut : j≤1000
    · have pair := rows cut
      subst rj
      subst re
      subst rw
      exact (hg a U pair ex phase da al ep dv je dis nog no9 pr quota wm binary companion).trans (Nat.le_max_left _ _)
    · have big : 1000<j := by omega
      subst rj
      subst re
      subst rw
      exact (hk a U big ex phase da al ep dv je dis nog no9 pr quota wm binary companion).trans (Nat.le_max_right _ _)
  · refine ⟨0,?_⟩
    intro a U
    dsimp only
    intro _ _ _ _ _ _ _ _ _ _ _ _ member
    exact (wm member).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1

