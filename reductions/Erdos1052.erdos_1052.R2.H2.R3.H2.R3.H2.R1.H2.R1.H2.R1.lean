import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1
import Mathlib.Tactic

/-!
The target counts switches after a repeated multiplier. Two disjoint types of
departure suffice: a switch after at least three copies, or a switch after a
run of exactly two followed by an immediate reversal. These are the patterns
AAAB and BAABA, with either choice of the two distinct letters.

An early triple in a window without a long-run exit would persist until a
constant-run obstruction. An equal pair without an immediate reversal then
forces a paired four-cycle. Seven copies visit zero modulo seven. This
specializes the period-four test in team note 287109. Keeping one preceding
letter distinguishes an exact double run from a longer one, so every
171-edge window contains a counted pattern.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

/-- Bound the completed runs of at least three equal multipliers. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i ≤ L, g i ∈ S) →
      (∀ i < L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
      ((range L).filter (fun i => i+3 < L ∧ M i=M (i+1) ∧
        M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3))).card ≤ K

/-- Bound immediate reversals after a completed run of exactly two equal multipliers. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i ≤ L, g i ∈ S) →
      (∀ i < L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
      ((range L).filter (fun i => i+4 < L ∧ M i≠M (i+1) ∧
        M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3) ∧ M (i+3)≠M (i+4))).card ≤ K

theorem no_paired_cycle (g : ℕ → ℕ) (A B : ℕ)
    (alphabet : (A=128 ∧ B=2048) ∨ (A=2048 ∧ B=128))
    (nodes : ∀ j < 7, (g (4*j)).Prime ∧ 7 < g (4*j))
    (edges : ∀ j < 7, 1+g (4*j) = A*g (4*j+1) ∧
      1+g (4*j+1) = A*g (4*j+2) ∧ 1+g (4*j+2) = B*g (4*j+3) ∧
      1+g (4*j+3) = B*g (4*j+4)) : False := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let offset : ℕ := 1+A+A*A+A*A*B
  have multiplier : ((A*A*B*B : ℕ) : ZMod 7) = 1 := by
    rcases alphabet with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have drift : (offset : ZMod 7) ≠ 0 := by
    rcases alphabet with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have advance (j : ℕ) (hj : j < 7) :
      (g (4*(j+1)) : ZMod 7) = (g (4*j) : ZMod 7) + offset := by
    obtain ⟨e₀,e₁,e₂,e₃⟩ := edges j hj
    have combined : g (4*j) + offset = (A*A*B*B)*g (4*j+4) := by
      dsimp [offset]
      nlinarith only [e₀,congrArg (fun n => A*n) e₁,
        congrArg (fun n => A*A*n) e₂,congrArg (fun n => A*A*B*n) e₃]
    have cast := congrArg (Nat.cast : ℕ → ZMod 7) combined
    rw [Nat.cast_add,Nat.cast_mul,multiplier,one_mul] at cast
    simpa only [Nat.mul_succ] using cast.symm
  obtain ⟨j,hj,divisor⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.hit (fun j => g (4*j)) _ drift advance
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.avoids (by decide : 1 < 7) (nodes j hj).1 (nodes j hj).2 divisor

theorem exceptional_window (g M : ℕ → ℕ)
    (chain : ∀ i < 170, (g i).Prime ∧ g i%480=223 ∧ 1+g i=M i*g (i+1) ∧
      (M i=128 ∨ M i=2048)) :
    ∃ i : ℕ, i+3 < 170 ∧ ((M i=M (i+1) ∧ M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3)) ∨
      (M i=M (i+1) ∧ M (i+1)≠M (i+2) ∧ M (i+2)≠M (i+3))) := by
  by_contra failed
  have values (i : ℕ) (hi : i < 170) := (chain i hi).2.2.2
  have large (i : ℕ) (hi : i < 170) : 127 < g i := by
    have := (chain i hi).2.1
    omega
  have notThree (t : ℕ) (ht : t ≤ 40) (pair : M t = M (t+1)) : M (t+1) ≠ M (t+2) := by
    intro triple
    have flat (j : ℕ) (room : t+j+2 < 170) :
        M (t+j)=M t ∧ M (t+j+1)=M t ∧ M (t+j+2)=M t := by
      induction j with
      | zero => exact ⟨rfl,pair.symm,(pair.trans triple).symm⟩
      | succ j ih =>
        obtain ⟨a,b,c⟩ := ih (by omega)
        have next : M (t+j+2)=M (t+j+3) := by
          by_contra h
          exact failed ⟨t+j,by omega,Or.inl ⟨a.trans b.symm,b.trans c.symm,h⟩⟩
        exact ⟨b,c,next.symm.trans c⟩
    rcases values t (by omega) with h|h
    · let : Fact (Nat.Prime 127) := ⟨by decide⟩
      apply OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.const_run (p:=127) (M:=128)
        (fun j => g (t+j)) (by decide)
      · intro j hj
        exact ⟨(chain _ (by omega)).1,large _ (by omega)⟩
      · intro j hj
        have edge := (chain (t+j) (by omega)).2.2.1
        rw [(flat j (by omega)).1,h] at edge
        exact edge
    · let : Fact (Nat.Prime 23) := ⟨by decide⟩
      apply OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.const_run (p:=23) (M:=2048)
        (fun j => g (t+j)) (by decide)
      · intro j hj
        exact ⟨(chain _ (by omega)).1,by have := large (t+j) (by omega); omega⟩
      · intro j hj
        have edge := (chain (t+j) (by omega)).2.2.1
        rw [(flat j (by omega)).1,h] at edge
        exact edge
  have following (t : ℕ) (ht : t ≤ 40) (pair : M t=M (t+1)) :
      M t ≠ M (t+2) ∧ M (t+2)=M (t+3) := by
    have change := notThree t ht pair
    refine ⟨fun h => change (pair.symm.trans h),?_⟩
    by_contra h
    exact failed ⟨t,by omega,Or.inr ⟨pair,change,h⟩⟩
  obtain ⟨i,small,pair⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.equal_neighbours g M
    (fun j hj => ⟨(chain j (by omega)).1,(by have := large j (by omega); omega)⟩)
    (fun j hj => (chain j (by omega)).2.2.1) (fun j hj => values j (by omega))
  let A := M i
  let B := M (i+2)
  obtain ⟨different,second⟩ := following i (by omega) pair
  have alphabet : (A=128 ∧ B=2048) ∨ (A=2048 ∧ B=128) := by
    dsimp [A,B]
    rcases values i (by omega) with h|h <;> rcases values (i+2) (by omega) with t|t <;> omega
  have blocks (j : ℕ) (hj : j < 7) :
      M (i+4*j)=A ∧ M (i+4*j+1)=A ∧ M (i+4*j+2)=B ∧ M (i+4*j+3)=B := by
    induction j with
    | zero => exact ⟨rfl,pair.symm,rfl,second.symm⟩
    | succ j ih =>
      let t := i+4*j
      obtain ⟨_,_,h₂,h₃⟩ := ih (by omega)
      obtain ⟨d₄,s₅⟩ := following (t+2) (by dsimp [t]; omega) (h₂.trans h₃.symm)
      obtain ⟨d₆,s₇⟩ := following (t+4) (by dsimp [t]; omega) s₅
      change M (t+2) ≠ M (t+4) at d₄
      change M (t+4) ≠ M (t+6) at d₆
      change M (t+2)=B at h₂
      have v₄ := values (t+4) (by dsimp [t]; omega)
      have v₆ := values (t+6) (by dsimp [t]; omega)
      have four : M (t+4)=A := by rcases alphabet with h|h <;> omega
      have six : M (t+6)=B := by rcases alphabet with h|h <;> omega
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact ⟨four,s₅.symm.trans four,six,s₇.symm.trans six⟩
  apply no_paired_cycle (fun j => g (i+j)) A B alphabet
  · intro j hj
    have big := large (i+4*j) (by omega)
    exact ⟨(chain _ (by omega)).1,by omega⟩
  · intro j hj
    obtain ⟨h₀,h₁,h₂,h₃⟩ := blocks j hj
    have eqn (z : ℕ) (hz : z ≤ 3) := (chain (i+4*j+z) (by omega)).2.2.1
    simpa only [Nat.add_assoc] using
      (show 1+g (i+4*j)=A*g (i+4*j+1) ∧ 1+g (i+4*j+1)=A*g (i+4*j+2) ∧
        1+g (i+4*j+2)=B*g (i+4*j+3) ∧ 1+g (i+4*j+3)=B*g (i+4*j+4) from
        ⟨h₀ ▸ eqn 0 (by decide),h₁ ▸ eqn 1 (by decide),h₂ ▸ eqn 2 (by decide),h₃ ▸ eqn 3 (by decide)⟩)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.H2 := by
  classical
  intro longExitBound returnBound c odd repeated
  obtain ⟨K₁,first⟩ := longExitBound c odd repeated
  obtain ⟨K₂,second⟩ := returnBound c odd repeated
  refine ⟨171*(K₁+K₂+1),?_⟩
  intro a S b u a5 four subset prime balance L g M member chain
  have h₁ := first a S a5 four subset prime balance L g M member chain
  have h₂ := second a S a5 four subset prime balance L g M member chain
  let firstEvent (i : ℕ) := i+3<L ∧ M i=M (i+1) ∧ M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3)
  let secondEvent (i : ℕ) := i+4<L ∧ M i≠M (i+1) ∧ M (i+1)=M (i+2) ∧
    M (i+2)≠M (i+3) ∧ M (i+3)≠M (i+4)
  let exceptional (i : ℕ) := firstEvent i ∨ secondEvent i
  have both : ((range L).filter exceptional).card ≤ K₁+K₂ := by
    have incl : (range L).filter exceptional ⊆ (range L).filter firstEvent ∪ (range L).filter secondEvent := by
      intro i hi
      obtain ⟨mem,tag⟩ := mem_filter.mp hi
      rcases tag with tag|tag
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,tag⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,tag⟩)
    exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add h₁ h₂))
  have length : L < 171*(K₁+K₂+1) := by
    by_contra! long
    have budget := (card_le_card (filter_subset_filter exceptional (range_mono long))).trans both
    obtain ⟨start,room,empty⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.clean_block exceptional (by decide : 0 < 171) budget
    have translated (i : ℕ) (hi : i < 170) :
        (g (start+i+1)).Prime ∧ g (start+i+1)%480=223 ∧
        1+g (start+i+1)=M (start+i+1)*g (start+(i+1)+1) ∧
        (M (start+i+1)=128 ∨ M (start+i+1)=2048) := by
      have inRange : start+i+1 < L := by omega
      exact ⟨(prime _ (member _ inRange.le)).1,chain _ inRange⟩
    obtain ⟨i,within,tag⟩ := exceptional_window (fun j => g (start+j+1)) (fun j => M (start+j+1)) translated
    have total : start+i+4 < L := by omega
    rcases tag with tag|tag
    · exact empty (i+1) (by omega) (Or.inl ⟨total,tag⟩)
    · by_cases prior : M (start+i) = M (start+i+1)
      · exact empty i (by omega) (Or.inl ⟨by omega,prior,tag.1,tag.2.1⟩)
      · exact empty i (by omega) (Or.inr ⟨total,prior,tag⟩)
  exact (card_filter_le ..).trans ((card_range L).le.trans length.le)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1
