import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3

/-! The largest ordinary prime in a balanced odd support must divide the current numerator. Removing it replaces the numerator by its sum with the exact quotient. Once the numerator reaches twice the even core it stays there. The remaining bound on the second largest distinct prime factor of the binary seed can therefore be tested at two explicitly specified iteration counts without quantifying over a support. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47
open Finset

def H1 : Prop :=
  let pivot (D x : ℕ) := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id
  let advance (D : ℕ) (st : ℕ × ℕ) :=
    let p := pivot D st.1
    if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st
  ∀ (D x L : ℕ) (S : Finset ℕ), 0 < x →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D ∧ p < L) →
    x * (∏ p ∈ S, (p+1)) = D * ∏ p ∈ S, p →
    ((∀ k, S.card ≤ k → ((advance D)^[k] (x,L)).1 = D) ∧
      ∀ j < S.card, ((advance D)^[j] (x,L)).1 < D)


def H2 : Prop :=
  ∀ (D x : ℕ) (S : Finset ℕ), D ≠ 0 → x ≠ 0 →
    (∀ p ∈ S, p.Prime ∧ 2 < p) →
    x * (∏ p ∈ S, (p+1)) = D * ∏ p ∈ S, p →
    x.factorization 2 + S.card ≤ D.factorization 2

def H3 : Prop :=
  let pivot (D x : ℕ) := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id
  let advance (D : ℕ) (st : ℕ × ℕ) :=
    let p := pivot D st.1
    if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let D := 2 * b
      let orbit := fun j : ℕ => ((advance D)^[j] (u,u+1)).1
      5 ≤ a → orbit 3 < D → orbit (D.factorization 2 - u.factorization 2) = D →
        ((2 ^ a + 1).primeFactors.filter (fun p => B < p)).card ≤ 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H2 := by
  intro replay budget oneLarge c odd core
  obtain ⟨B, hB⟩ := oneLarge c odd core
  refine ⟨B, ?_⟩
  intro a S b u ha hcard hsub hS hbal _
  have hu : 0 < u := Finset.prod_pos (fun q _ => by positivity)
  have spec (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2 < p ∧ ¬ p ∣ 2*b ∧ p < u+1 := by
    obtain ⟨low,high⟩ := Finset.mem_Icc.mp (hsub hp)
    change p ≤ u at high
    have prime := (hS p hp).1
    refine ⟨prime,low,?_,by omega⟩
    intro d
    rcases prime.dvd_mul.mp d with d | d
    · have := Nat.le_of_dvd (by decide : 0 < 2) d
      omega
    · exact (hS p hp).2 d
  have hit := replay (2*b) u (u+1) S hu spec (by simpa [Nat.add_comm] using hbal)
  have hc : 0 < c := by obtain ⟨t, ht⟩ := odd; omega
  have hD : 0 < 2*b := by dsimp [b]; positivity
  have upper := budget (2*b) u S hD.ne' hu.ne' (fun p hp => ⟨(spec p hp).1,(spec p hp).2.1⟩)
    (by simpa [Nat.add_comm] using hbal)
  have cardcap : S.card ≤ (2*b).factorization 2 - u.factorization 2 := by omega
  exact hB a ha (hit.2 3 (by omega)) (hit.1 _ cardcap)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47
