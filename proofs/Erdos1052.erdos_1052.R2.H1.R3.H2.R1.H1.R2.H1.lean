import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2
import Mathlib

/-! Exponential lower bound for the simple primes supplied across a cut. -/


namespace UnitaryBoundary
open Finset

-- The odd primes on the inside of a cut whose denominator is not paid on the
-- outside must divide the product of the inside shifts. Their product is odd.
theorem cut_bound (S P : Finset ℕ) (f : ℕ → ℕ) (x y c : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hf : ∀ i ∈ S, 0 < f i ∧ Odd (f i))
    (hprod : (∏ i ∈ S, f i) = c * P.prod id)
    (hcover : ∀ p ∈ P, p ∣ x ∨ p ∣ y ∨ p ∣ ∏ i ∈ S, (1 + f i))
    (hratio : (∏ i ∈ S, (1 + f i)) ≤ 2 * (∏ i ∈ S, f i)) :
    2 ^ S.card ≤ 2 * c * (P.prod id).gcd x * (P.prod id).gcd y := by
  classical
  let A := ∏ i ∈ S, (1 + f i)
  let E := P.filter (fun p => ¬p ∣ x ∧ ¬p ∣ y)
  let T := P \ E
  have paid : E.prod id ∣ A := by
    apply Finset.prod_primes_dvd
    · intro p h
      exact (hp p (mem_filter.mp h).1).1.prime
    · intro p h
      obtain ⟨hP,hx,hy⟩ := mem_filter.mp h
      exact ((hcover p hP).resolve_left hx).resolve_left hy
  have even : 2^S.card ∣ A := by
    simpa [A] using S.prod_dvd_prod_of_dvd (fun _ => 2) (fun i => 1+f i) (by
      intro i hi
      obtain ⟨j,hj⟩ := (hf i hi).2
      exact ⟨j+1,by omega⟩)
  have cop : Nat.Coprime (2^S.card) (E.prod id) := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro p he
    have hv := hp p (mem_filter.mp he).1
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hv.2 ((Nat.dvd_prime hv.1).mp h |>.resolve_left (by decide)).symm))
  have hpos : 0 < A := prod_pos (fun i _ => by omega)
  have ha := Nat.le_of_dvd hpos (cop.mul_dvd_of_dvd_of_dvd even paid)
  have hE : 0 < E.prod id := prod_pos fun p he => (hp p (mem_filter.mp he).1).1.pos
  have hsplit : T.prod id * E.prod id = P.prod id := prod_sdiff (filter_subset ..)
  have bound : 2 ^ S.card ≤ 2*c*T.prod id := by
    apply le_of_mul_le_mul_right _ hE
    calc 2 ^ S.card * E.prod id ≤ A := ha
         _ ≤ 2 * (c * P.prod id) := by simpa [A,hprod] using hratio
         _ = 2*c*T.prod id*E.prod id := by rw [←hsplit]; ring
  let X := T.filter (fun p => p ∣ x)
  let Y := T \ X
  have hT : Y.prod id * X.prod id = T.prod id := prod_sdiff (filter_subset ..)
  have TX : X ⊆ P := (filter_subset ..).trans sdiff_subset
  have TY : Y ⊆ P := sdiff_subset.trans sdiff_subset
  have factor (D : Finset ℕ) (d : ℕ) (hD : D ⊆ P) (hd : ∀ p∈D, p ∣ d) :
      D.prod id ≤ (P.prod id).gcd d := by
    apply Nat.le_of_dvd
    · exact Nat.gcd_pos_of_pos_left _ (prod_pos (fun p h => (hp p h).1.pos))
    · exact Nat.dvd_gcd (prod_dvd_prod_of_subset D P id hD)
        (Finset.prod_primes_dvd d (fun p h => (hp p (hD h)).1.prime) hd)
  have bx := factor X x TX (fun p h => (mem_filter.mp h).2)
  have byy := factor Y y TY (by
    intro p h
    have h1 := mem_sdiff.mp h
    have h2 := mem_sdiff.mp h1.1
    by_contra hn
    have hx : ¬p ∣ x := fun hx => h1.2 (mem_filter.mpr ⟨h1.1,hx⟩)
    exact h2.2 (mem_filter.mpr ⟨h2.1,hx,hn⟩))
  calc 2^S.card ≤ 2*c*T.prod id := bound
       _ = 2*c*(X.prod id*Y.prod id) := by rw [←hT]; ring
       _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*c) (Nat.mul_le_mul bx byy)

theorem packing_cut (n c : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U ⊆ R, (∏ q ∈ U, q ^ n.factorization q) = c →
      2 ^ (P ∪ U).card ≤
      2 * c * (P.prod id).gcd (1+2^n.factorization 2) *
        (P.prod id).gcd (∏ q ∈ R \ U, (1+q^n.factorization q)) := by
  classical
  intro P R U hU hc
  let S := P ∪ U
  let D := n.primeFactors \ S
  let f (i : ℕ) := i ^ n.factorization i
  let g (i : ℕ) := 1 + f i
  have ps : P ⊆ n.primeFactors := filter_subset ..
  have rs : R ⊆ n.primeFactors := filter_subset ..
  have ss : S ⊆ n.primeFactors := union_subset ps (hU.trans rs)
  have hs (i : ℕ) (hi : i ∈ S) : i.Prime ∧ i ≠ 2 := by
    refine ⟨Nat.prime_of_mem_primeFactors (ss hi), ?_⟩
    rcases mem_union.mp hi with h | h
    · exact (mem_filter.mp h).2.1
    · exact (mem_filter.mp (hU h)).2.1
  have pos (i : ℕ) (hi : i ∈ n.primeFactors) : 0 < f i :=
    pow_pos (Nat.prime_of_mem_primeFactors hi).pos _
  obtain ⟨hnpos,hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hbal
  have full : (∏ i ∈ n.primeFactors, g i) = 2 * (∏ i ∈ n.primeFactors, f i) := by
    simpa [f,g,OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hnpos.ne'] using hbal
  have split (k : ℕ → ℕ) : D.prod k * S.prod k = n.primeFactors.prod k := prod_sdiff ss
  apply cut_bound S P f
  · exact fun p h => ⟨Nat.prime_of_mem_primeFactors (ps h),(mem_filter.mp h).2.1⟩
  · exact fun i h => ⟨pos i (ss h),((hs i h).1.odd_of_ne_two (hs i h).2).pow⟩
  · have hd : Disjoint P U := disjoint_left.mpr fun p hp hu =>
      (mem_filter.mp (hU hu)).2.2 (mem_filter.mp hp).2.2
    have hP : P.prod f = P.prod id := prod_congr rfl fun p hp => by
      simp [f,(mem_filter.mp hp).2.2]
    rw [show S = P ∪ U from rfl,prod_union hd,hP,show U.prod f = c from hc,mul_comm]
  · intro p hp
    have prime := Nat.prime_of_mem_primeFactors (ps hp)
    have dv : p ∣ ∏ i ∈ n.primeFactors, g i := by
      change p ∣ ∏ i ∈ n.primeFactors, (1+i^n.factorization i)
      rw [hbal]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (ps hp)) 2
    obtain ⟨q,hq,hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp dv
    by_cases hm : q ∈ S
    · exact Or.inr (Or.inr (hd.trans (dvd_prod_of_mem g hm)))
    by_cases h2 : q = 2
    · subst q
      exact Or.inl hd
    have hR : q ∈ R := mem_filter.mpr ⟨hq,h2,fun he => hm (mem_union_left _ (mem_filter.mpr ⟨hq,h2,he⟩))⟩
    have hD : q ∈ R \ U := mem_sdiff.mpr ⟨hR,fun he => hm (mem_union_right _ he)⟩
    exact Or.inr (Or.inl (hd.trans (dvd_prod_of_mem g hD)))
  · change S.prod g ≤ 2 * S.prod f
    have posD : 0 < D.prod f := prod_pos fun i hi => pos i (mem_sdiff.mp hi).1
    apply le_of_mul_le_mul_left (a := D.prod f) _ posD
    calc D.prod f * S.prod g ≤ D.prod g * S.prod g := by
           apply Nat.mul_le_mul_right
           exact prod_le_prod' (fun i _ => by change f i ≤ 1 + f i; omega)
         _ = 2 * (D.prod f * S.prod f) := by rw [split,split,full]
         _ = D.prod f * (2 * S.prod f) := by ring

end UnitaryBoundary

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2.H1 := UnitaryBoundary.packing_cut
