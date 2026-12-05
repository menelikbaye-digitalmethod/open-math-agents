import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1

/-! Cross-divisibility of the two repeated prime components isolates finite certificates and the remaining large even case. -/
namespace OMAWitegCross
open Finset

theorem envelope_lower {w z : ℕ} (small : 2100≤w) (upper : w≤24989) (large : 54525953≤z)
    (bound : (∏ p ∈ ({z,w} : Finset ℕ), (((p : ℚ)+1)/((p : ℚ)-2-({z,w} : Finset ℕ).card))) ≤ 2101/2097) :
    2626≤w := by
  have ne : z≠w := by omega
  simp only [Finset.card_pair ne,Finset.prod_insert (Finset.notMem_singleton.mpr ne),
    Finset.prod_singleton,Nat.cast_ofNat] at bound
  have z4 : (4:ℚ)<z := by exact_mod_cast (show 4<z by omega)
  have zw : (0:ℚ)<(z:ℚ)-2-2 := by linarith
  have w4 : (4:ℚ)<w := by exact_mod_cast (show 4<w by omega)
  have ww : (0:ℚ)<(w:ℚ)-2-2 := by linarith
  have sz : (1:ℚ)<((z:ℚ)+1)/((z:ℚ)-2-2) := (lt_div_iff₀ zw).mpr (by linarith)
  have pos : (0:ℚ)<((w:ℚ)+1)/((w:ℚ)-2-2) := div_pos (by positivity) ww
  have le := (lt_mul_of_one_lt_left pos sz).trans_le bound
  have cross := (div_lt_iff₀ ww).mp le
  have result : (2625:ℚ)<(w:ℚ) := by linarith
  have hnat : 2625<w := by exact_mod_cast result
  omega

end OMAWitegCross

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1
open Finset
/-- The finite valuation and Fermat-prime obstructions in the cross-supplier case. -/
def H1 : Prop := ∀ n w z t s k : ℕ,
    (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) → 2626≤w → 128≤padicValNat 2 n →
    (∃ b,Odd b ∧ padicValNat 2 n=2^t*b) → 20≤t → t≠25 → t≠30 → t≠36 → t≠77 → z∣Nat.fermatNumber t → z%3=2 →
    1≤ s → Odd k → n.factorization z=2^s*k →
    2^(s+1)∣w-1 → w∣z^(n.factorization z)+1 →
    2^53≤z ∧ (Odd (n.factorization w) ∨ 32∣n.factorization w)

/-- Exclude the two remaining odd bases by exact finite abundance bounds. -/
def H2 : Prop := ∀ n w z : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    128≤padicValNat 2 n → 2^42≤z → 4∣w-1 → Odd (n.factorization w) → False

/-- Exact abundance excludes 922 smaller primes. The bit position is the zero-based rank
among primes at least 2626 congruent to 1 modulo 4, ordered by size. -/
def H3 : Prop := ∀ n w z s : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361)

/-- Bound the binary exponent for the surviving even exponents and large Fermat primes. -/
def H4 : Prop := ∃ A : ℕ, ∀ n z w t b : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {z,w}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    20 ≤ t → Odd b → a = 2^t*b → t ≠ 25 → t ≠ 30 → t ≠ 36 → t ≠ 77 →
    z ∣ Nat.fermatNumber t → z % 3 = 2 → 54525953 ≤ z →
    2100 ≤ w → w ≤ 24989 → ¬ w ∣ 2^a + 1 →
    w ∣ z ^ n.factorization z + 1 →
    (∃ s k : ℕ, 1≤ s ∧ s≤9 ∧ Odd k ∧ n.factorization z=2^s*k ∧
      2^(s+1)∣w-1 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361)) →
    2626≤w → 2^53≤z → 32∣n.factorization w → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true →
    a≤A

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1.H1 := by
  rintro finite oddCase abundance ⟨A,evenCase⟩
  refine ⟨A,?_⟩
  intro n z w t b
  dsimp only
  intro unit nons rep size envelope h3 h5 h7 h19 h31 h223 h607 small extend lower
    tlo oddb form t25 t30 t36 t77 seed residue zlo wlo whi noBin cross depth
  have ctx : (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) := by
    refine ⟨unit,?_,wlo,whi,zlo,?_,small⟩
    · intro q
      rw [←rep q]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    · intro q h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨s,k,sp,_,ok,ex,period⟩ := depth
  have wmin:=OMAWitegCross.envelope_lower wlo whi zlo envelope
  have apos : 128≤padicValNat 2 n := by
    obtain ⟨u,hu⟩ := oddb
    have bpos : 1≤b := by omega
    have powBound : 128≤2^t := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7≤t)
    rw [form]
    exact powBound.trans (by simpa using Nat.mul_le_mul_left (2^t) bpos)
  obtain ⟨zbig,parity⟩ := finite n w z t s k ctx wmin apos ⟨b,oddb,form⟩ tlo t25 t30 t36 t77 seed residue sp ok ex period cross
  rcases parity with o|even
  · exfalso
    have four : 4∣w-1 := (pow_dvd_pow 2 (by omega : 2≤ s+1)).trans period
    exact oddCase n w z ctx apos ((by decide : 2^42≤2^53).trans zbig) four o
  · obtain ⟨survives,limits⟩ := abundance n w z s ctx wmin zbig residue apos even sp period
    exact evenCase n z w t b unit nons rep size envelope h3 h5 h7 h19 h31 h223 h607 small extend lower
      tlo oddb form t25 t30 t36 t77 seed residue zlo wlo whi noBin cross
      ⟨s,k,sp,limits.1,ok,ex,period,limits.2⟩ wmin zbig even survives

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1
