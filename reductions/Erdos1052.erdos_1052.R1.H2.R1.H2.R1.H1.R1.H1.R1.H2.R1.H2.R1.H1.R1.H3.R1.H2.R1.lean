import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-! The two repeated odd primes are ordered. The larger prime must carry the
Fermat factor of residue two, and the smaller prime ranges over a fixed
finite set. Both prime valuations are even. In particular every prime
three modulo four is supplied by an ordinary odd prime. An ordinary
supplier shared by 7933 and 19423 satisfies a further explicit restriction.
The remaining boundedness question can be asked separately for each fixed
smaller prime. This refines the two-prime case of @jaredsaintaubin (#52513).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-- Locate the Fermat divisor on the larger repeated prime. -/
def H1 : Prop :=
  ∀n:ℕ,Erdos1052.IsUnitaryPerfect n → 2∣n → 5∣n → ∀S:Finset ℕ,
    (∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → (∀p∈S,25000≤p) →
    ∀y z k m w:ℕ,S={y,z} → y<z → y<2080000 → 7≤k → Odd m →
    n.factorization 2=2^k*m → w∈S → w%3=2 → w∣Nat.fermatNumber k →
    w=z ∧ 2424833≤z ∧ k≠11 ∧ k≠12

/-- Bound the smaller repeated prime, determine the parity of both exponents,
and supply each prime three modulo four from an ordinary odd prime. -/
def H2 : Prop :=
  ∀n:ℕ,Erdos1052.IsUnitaryPerfect n → 2∣n → ∀S:Finset ℕ,
    (∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 48≤n.factorization 2 → Even (n.factorization 2) →
    ∀y z:ℕ,S={y,z} → y<z → 25000≤y → 2424833≤z → z%3=2 →
    let C : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,19423}
    (∀p∈C,p∣n) → (∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈C) →
    y≤1701836 ∧ Even (n.factorization y) ∧ Even (n.factorization z) ∧
    (∀q∈n.primeFactors,q%4=3 → ∃p∈n.primeFactors.erase 2,p∉S ∧ n.factorization p=1 ∧ q∣p+1)

/-- An ordinary prime supplying both terminal core primes has two small
possibilities. An even-power root rules out both possibilities. -/
def H3 : Prop :=
  ∀n:ℕ,Erdos1052.IsUnitaryPerfect n → ∀S:Finset ℕ,
    (∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → (∀p∈S,25000≤p) →
    let C : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,19423}
    (∀p∈C,p∣n) → (∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈C) →
    (∀p∈n.primeFactors.erase 2,p∉S → 7933∣p+1 → 19423∣p+1 →
      (p=4930645087 ∨ p=1099533854623 ∨ 7704132949999≤p) ∧
      (∀b e:ℕ,Even e → p∣b^e+1 → 7704132949999≤p))

/-- Bound the binary valuation with the smaller repeated prime fixed. -/
def H4 : Prop :=
  ∀Y:Fin 1701837,∃A:ℕ,∀n z k m:ℕ,
    let a:=padicValNat 2 n
    let S:Finset ℕ:={Y.val,z}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 25000≤Y.val → Y.val<z → 2424833≤z →
    128∣a → 7≤k → k≠11 → k≠12 → Odd m → a=2^k*m →
    z∣Nat.fermatNumber k → z%3=2 → 2^(k+2)∣z-1 →
    ¬8191∣n → (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 →
    let C : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,19423}
    (∀p∈C,p∣n) → (∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈C) →
    Even (n.factorization Y.val) → Even (n.factorization z) →
    (∀q∈n.primeFactors,q%4=3 → ∃p∈n.primeFactors.erase 2,p∉S ∧ n.factorization p=1 ∧ q∣p+1) →
    (∀p∈n.primeFactors.erase 2,p∉S → 7933∣p+1 → 19423∣p+1 →
      (p=4930645087 ∨ p=1099533854623 ∨ 7704132949999≤p) ∧
      (∀b e:ℕ,Even e → p∣b^e+1 → 7704132949999≤p)) → a≤A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  classical
  intro carrier parity shared fixed
  choose bound works using fixed
  refine ⟨Finset.univ.sup bound,?_⟩
  dsimp only
  intro n hn nsq S spec _ _ _ h3 h5 h7 h19 _ _ _ h31 h223 h607 h3967 h48 thin large no8191 h7933 h19423 gap h128 hF _ card previous
  obtain ⟨u,v,ne,uv⟩ := Finset.card_eq_two.mp card
  have order : ∃y z:ℕ,S={y,z} ∧ y<z := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨u,v,uv,h⟩
    · exact ⟨v,u,by simpa only [Finset.pair_comm] using uv,h⟩
  obtain ⟨y,z,pair,lt⟩ := order
  obtain ⟨k,m,w,hk,odd,eq,wm,wr,wd,wo⟩ := hF
  have small := (previous y z k m pair lt hk odd eq).1
  have ep := Nat.factorization_def n Nat.prime_two
  have two : 2∣n := Nat.dvd_of_factorization_pos (by rw [ep]; exact (lt_of_lt_of_le (by decide : 0<48) h48).ne')
  obtain ⟨wz,high,ex11,ex12⟩ := carrier n hn two h5 S spec large y z k m w pair lt small hk odd (ep.trans eq) wm wr wd
  subst w
  have even : Even (n.factorization 2) := by
    rw [ep,even_iff_two_dvd]
    exact dvd_trans (by decide : 2∣128) h128
  let C : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,19423}
  have known : ∀p∈C,p∣n := by
    intro p hp
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with e|e|e|e|e|e|e|e|e|e <;> subst p <;> assumption
  have front : ∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈C := by
    intro p pr p2 dn sq lo
    have h := gap p pr dn sq lo
    simpa only [C,Finset.mem_insert,Finset.mem_singleton,or_iff_right p2] using h
  have floor := large y (by simp [pair])
  obtain ⟨boundY,ey,ez,suppliers⟩ := parity n hn two S spec (ep.symm ▸ h48) even y z pair lt floor high wr known front
  have both := shared n hn S spec large known front
  let Y : Fin 1701837 := ⟨y,Nat.lt_succ_of_le boundY⟩
  have result := works Y n z k m hn nsq (pair ▸ spec) floor lt high h128 hk ex11 ex12 odd eq wd wr wo no8191
    (pair ▸ thin) known front ey ez (pair ▸ suppliers) (pair ▸ both)
  exact result.trans (Finset.le_sup (f:=bound) (Finset.mem_univ Y))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
