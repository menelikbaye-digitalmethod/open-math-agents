import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-! The first and second primes in the support of the remaining balance from #73118
are forced by separate finite exclusions. After removing 127 and 383, their
successors contribute 128 * 384 = 3 * 2^14. Cancelling this factor leaves the
third hypothesis, which involves only primes at least 414. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

open Finset

/-- The least possible support prime is forced. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2^200 ≤ p → p%3=2 → ∀ R : Finset ℕ,
    (∀ r ∈ R, r.Prime ∧ 107 ≤ r) →
    (2^p+1)*(∏ r ∈ R, (r+1))=2^(p-20)*1062153*(∏ r ∈ R,r) →
    127 ∈ R ∧ ∀ r ∈ R, r ≠ 127 → 199 ≤ r

/-- Once 127 is present, 383 is the second prime and all further primes exceed 413. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2^200 ≤ p → p%3=2 → ∀ R : Finset ℕ,
    (∀ r ∈ R, r.Prime ∧ 107 ≤ r) →
    (2^p+1)*(∏ r ∈ R, (r+1))=2^(p-20)*1062153*(∏ r ∈ R,r) →
    127 ∈ R → (∀ r ∈ R, r ≠ 127 → 199 ≤ r) → 383 ∈ R ∧ ∀ r ∈ R, r ≠ 127 → r ≠ 383 → 414 ≤ r

/-- The remaining balance after cancelling the two least primes. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 2^200 ≤ p → p%3=2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 414 ≤ r) →
    (2^p+1)*(∏ r ∈ T, (r+1))=2^(p-34)*17221394691*(∏ r ∈ T,r) →
    (∃ q ∈ T, q ∣ 2^p+1 ∧ 2*p ∣ q-1 ∧ q%8=3) → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3
  obtain ⟨B,hB⟩ := h3
  refine ⟨max B (2^200), ?_⟩
  intro p pp hp pm R hR _ bal _ _ seed
  by_cases big : 2^200 ≤ p
  · have primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r := fun r hr => ⟨(hR r hr).1,(hR r hr).2.1⟩
    obtain ⟨h127,firstGap⟩ := h1 p pp big pm R primes bal
    obtain ⟨h383,gap⟩ := h2 p pp big pm R primes bal h127 firstGap
    let T := (R.erase 127).erase 383
    have hm : ∀ r, r ∈ T ↔ r ≠ 383 ∧ r ≠ 127 ∧ r ∈ R := by
      intro r
      simp only [T, mem_erase]
    have hs : 383 ∈ R.erase 127 := mem_erase.mpr ⟨by decide,h383⟩
    have parts : R = insert 127 (insert 383 T) := by
      dsimp [T]
      rw [insert_erase hs,insert_erase h127]
    have hno1 : 127 ∉ insert 383 T := by simp [T]
    have hno2 : 383 ∉ T := by simp [T]
    have eqpow : p-20 = (p-34)+14 := by omega
    rw [parts,prod_insert hno1,prod_insert hno2,prod_insert hno1,prod_insert hno2,eqpow,pow_add] at bal
    have reduced : (2^p+1)*(∏ r ∈ T,(r+1))=2^(p-34)*17221394691*(∏ r ∈ T,r) := by
      linarith only [bal]
    obtain ⟨q,hq,qd,qo,q8⟩ := seed
    have qlarge : 383 < q := by
      have primeq := (hR q hq).1
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt primeq.one_lt) qo
      omega
    exact le_trans (hB p pp big pm T (fun r hr => by
      obtain ⟨ha,hb,hc⟩ := (hm r).mp hr
      exact ⟨(hR r hc).1,gap r hc hb ha⟩) reduced
      ⟨q,(hm q).mpr ⟨by omega,by omega,hq⟩,qd,qo,q8⟩) (le_max_left ..)
  · exact le_trans (by omega : p ≤ 2^200) (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
