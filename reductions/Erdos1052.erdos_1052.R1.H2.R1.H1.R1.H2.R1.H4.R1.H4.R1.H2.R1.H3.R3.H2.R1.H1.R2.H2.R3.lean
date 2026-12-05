import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H1.R2.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H1.R2.H2
-- Credit: @tctx

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3

/-!
The ordinary factors satisfy an exact Euler balance. The valuation of the
repeated prime supplies a dyadic layer of size 524288. H1 extracts the
stronger compulsory support and two closed sides with tightly constrained
Euler products. H2 handles the bulk of the normalized exponents. H3 handles
the twenty-one exponents left by the two deeper ordinary-prime cutoffs.
-/
open Finset

/-- Extract the forced support and the two complementary mass windows
from the ordinary-prime balance when the dyadic exponent is at least 84. -/
def H1 : Prop :=
  ∀ (a e : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257) →
    (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P, p) →
    ({3,5,7,19,31,223,1783} : Finset ℕ) ⊆ P →
    (∀ q ∈ ({13,37,61,127,151,257,607} : Finset ℕ), q∉P) →
    84 ≤ a → e % 1048576 = 524288 →
    ({3,5,19,7,223,1783,31,991,4111} : Finset ℕ) ⊆ P ∧
    ∃ T⊆P, (∀ p ∈ P, ∀ q ∈ P, q ∣ p+1 → (p∈T ↔ q∈T)) ∧ ∃ d : ℕ, 1≤d ∧ d≤524288 ∧
    let R := (257:ℚ)^d / 2^(Nat.log2 (257^d))
    let M := ∏ p ∈ T, ((p:ℚ)+1)/(p:ℚ)
    let N := ∏ p ∈ P\T, ((p:ℚ)+1)/(p:ℚ)
    let δ := (1:ℚ)/2^80
    2/R-δ < M ∧ M < 2/R+δ ∧ R-δ < N ∧ N < R+δ

/-- Rule out the windows covered by the bulk support cutoffs. -/
def H2 : Prop :=
  ∀ (a e : ℕ) (P T : Finset ℕ) (d : ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257) →
    (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P, p) →
    ({3,5,19,7,223,1783,31,991,4111} : Finset ℕ) ⊆ P → T⊆P → (∀ p ∈ P, ∀ q ∈ P, q ∣ p+1 → (p∈T ↔ q∈T)) →
    1≤d → d≤524288 →
    d∉([65739,67036,69686,78904,97999,160155,209759,215528,235566,237183,264910,270244,300477,311705,312069,313803,325146,407535,433777,488928,518130] : List ℕ) →
    ¬(let R := (257:ℚ)^d / 2^(Nat.log2 (257^d))
    let M := ∏ p ∈ T, ((p:ℚ)+1)/(p:ℚ)
    let N := ∏ p ∈ P\T, ((p:ℚ)+1)/(p:ℚ)
    let δ := (1:ℚ)/2^80
    2/R-δ < M ∧ M < 2/R+δ ∧ R-δ < N ∧ N < R+δ)

/-- Rule out the twenty-one residual exponent windows. -/
def H3 : Prop :=
  ∀ (a e : ℕ) (P T : Finset ℕ) (d : ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257) →
    (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P, p) →
    ({3,5,19,7,223,1783,31,991,4111} : Finset ℕ) ⊆ P → T⊆P → (∀ p ∈ P, ∀ q ∈ P, q ∣ p+1 → (p∈T ↔ q∈T)) →
    1≤d → d≤524288 →
    d∈([65739,67036,69686,78904,97999,160155,209759,215528,235566,237183,264910,270244,300477,311705,312069,313803,325146,407535,433777,488928,518130] : List ℕ) →
    ¬(let R := (257:ℚ)^d / 2^(Nat.log2 (257^d))
    let M := ∏ p ∈ T, ((p:ℚ)+1)/(p:ℚ)
    let N := ∏ p ∈ P\T, ((p:ℚ)+1)/(p:ℚ)
    let δ := (1:ℚ)/2^80
    2/R-δ < M ∧ M < 2/R+δ ∧ R-δ < N ∧ N < R+δ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H2 := by
  classical
  intro extract bulk fine
  refine ⟨83,?_⟩
  intro n hn rep _ _ ha24 d3 d5 d7 d13 d19 d31 d37 d61 d127 d151 d223 d1783 gap _ residue
  by_cases small : padicValNat 2 n ≤ 83
  · exact small
  exfalso
  have a84 : 84≤n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Nat.lt_of_not_ge small
  obtain ⟨zd,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' rep
  have zp : Nat.Prime 257 := by norm_num
  obtain ⟨pp,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩)
    (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun p=>p∉({257}:Finset ℕ))
  have ordinary {p : ℕ} (pr : p.Prime) (p2 : p≠2) (pz : p≠257) (hd : p∣n) : p∈P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pr,hd,hn.2.ne'⟩⟩,by simpa using pz⟩
  have divides {p : ℕ} (hp : p∈P) : p∣n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
  have req : ({3,5,7,19,31,223,1783} : Finset ℕ)⊆P := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply ordinary (by norm_num) (by decide) (by decide) <;> assumption
  have nz607 : ¬607∣n := fun d=>by
    have := gap 607 (by norm_num) (by decide) (by decide) d (by decide)
    exact (by decide : ¬651≤607) this
  have banned : ∀q∈({13,37,61,127,151,257,607} : Finset ℕ),q∉P := by
    intro q hq hp
    have hd := divides hp
    have ne : q≠257 := by simpa using (mem_filter.mp hp).2
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact d13 hd
    · exact d37 hd
    · exact d61 hd
    · exact d127 hd
    · exact d151 hd
    · exact ne rfl
    · exact nz607 hd
  have ordP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257 := fun p hp=>⟨(pp p hp).1,(pp p hp).2,
    by simpa using (mem_filter.mp hp).2⟩
  obtain ⟨core,T,sub,closed,d,lo,hi,win⟩ :=
    extract _ _ P ordP bal req banned a84 residue
  by_cases selected : d∈([65739,67036,69686,78904,97999,160155,209759,215528,235566,237183,264910,270244,300477,311705,312069,313803,325146,407535,433777,488928,518130] : List ℕ)
  · exact fine _ _ P T d ordP bal core sub closed lo hi selected win
  · exact bulk _ _ P T d ordP bal core sub closed lo hi selected win

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R3
