import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1

/-!
# Remove small primes and higher copies before seeking seeded runs

A moving test demands a single copy of p in the central binomial coefficient
at each shifted multiple t, for primes with N < p^r. H1 bounds the fraction
of moving survivors that fail the squared product at their common anchor.
H2 asks for many survivors at arbitrarily large exponents and heights, with
one density denominator at each seeded width. The proof chooses the loss
budget before the exponent and the height.

The arithmetic antecedents are Ford and Konyagin, Proposition 1, the
single-site estimates in proof #52639, and the weighted fixed-offset
valuation transfer of the parent reduction.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1
open Finset
open scoped Classical

/-- For sufficiently large cutoff exponents and heights, at most N/D moving
survivors fail the large-prime square condition at the anchor. -/
def H1 : Prop := ∀ L D : ℕ, 1 ≤ L → ∃ k ≥ 1, ∃ M : ℕ, ∀ N ≥ M, ∀ r ≥ k,
  D * ((range N).filter (fun a =>
    (∀ i ∈ range L, ∀ p : ℕ, p.Prime → p ∣ a+i+1 → N < p^r → p ∣ (a+i+1).centralBinom) ∧
    ¬(∀ p : ℕ, p.Prime → 2*L < p →
      2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p))).card ≤ N

/-- A seed supplies a uniform positive fraction of one-copy survivors at
cofinally large cutoff exponents and heights for the next width. -/
def H2 : Prop := ∀ k : ℕ, 17 ≤ k →
  (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
  ∃ d : ℕ, 0 < d ∧ ∀ R M : ℕ, ∃ r ≥ R, ∃ N ≥ M, N ≤ d *
    ((range N).filter (fun a => ∀ i ∈ range (k+2), ∀ p : ℕ, p.Prime →
      p ∣ a+i+1 → N < p^r → p ∣ (a+i+1).centralBinom)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1.H2 := by
  intro loss many k hk seed
  obtain ⟨d,hd,hm⟩ := many k hk seed
  obtain ⟨e,_,M₀,he⟩ := loss (k+2) (2*d) (by omega)
  refine ⟨2*d,by omega,fun M => ?_⟩
  obtain ⟨r,hr,N,hN,hn⟩ := hm e (max M M₀)
  let P (a : ℕ) := ∀ i ∈ range (k+2), ∀ p : ℕ, p.Prime →
    p ∣ a+i+1 → N < p^r → p ∣ (a+i+1).centralBinom
  let Q (a : ℕ) := ∀ p : ℕ, p.Prime → 2*(k+2) < p →
    2*((a+(k+2)).descFactorial (k+2)).factorization p ≤ a.centralBinom.factorization p
  let G := (range N).filter Q
  let B := (range N).filter (fun a => P a ∧ ¬Q a)
  have cover : (range N).filter P ⊆ G ∪ B := by
    intro a ha
    obtain ⟨haN,hp⟩ := mem_filter.mp ha
    by_cases hq : Q a
    · exact mem_union_left _ (mem_filter.mpr ⟨haN,hq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨haN,hp,hq⟩)
  have hn' : N ≤ d*((range N).filter P).card := hn
  have hsum := hn'.trans (Nat.mul_le_mul_left d ((card_le_card cover).trans (card_union_le _ _)))
  have hb : 2*d*B.card ≤ N := he N (by omega) r hr
  rw [Nat.mul_add] at hsum
  rw [Nat.mul_assoc] at hb
  refine ⟨N,by omega,?_⟩
  change N ≤ 2*d*G.card
  rw [Nat.mul_assoc]
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1
