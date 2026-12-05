import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
On a prime segment with multipliers 128 and 2048, each interior switch of the
specified form has one of two complete residue traces modulo seven. Both contain
the consecutive residues 5, 5, 3. Mark their last such triple. Its preceding
residue is 5 in one orientation and 2 in the other, so different starts have
different marks. At most two starts lie too close to the endpoint to use the sieve.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

open Nat Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ (L : ℕ) (g M : ℕ → ℕ), (∀ j < L, g j % 7 ≠ 0) →
    (∀ j < L, 1 + g j = M j * g (j + 1) ∧ (M j = 128 ∨ M j = 2048)) →
    ∀ i, i + 6 < L →
      M i ≠ M (i+1) → M (i+1) = M (i+2) → M (i+2) ≠ M (i+3) →
      M (i+3) ≠ M (i+4) →
      (M i = 128 ∧ g i % 7 = 2 ∧ g (i+1) % 7 = 5 ∧ g (i+2) % 7 = 5 ∧
        g (i+3) % 7 = 5 ∧ g (i+4) % 7 = 3 ∧ g (i+5) % 7 = 1) ∨
      (M i = 2048 ∧ g i % 7 = 4 ∧ g (i+1) % 7 = 3 ∧ g (i+2) % 7 = 2 ∧
        g (i+3) % 7 = 5 ∧ g (i+4) % 7 = 5 ∧ g (i+5) % 7 = 3)

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors, (1+p^b.factorization p)
    5≤a → 4≤S.card → S ⊆ Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p∈S, (1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    (∏ p∈c.primeFactors, (1+p^c.factorization p)) < g 0 →
    (∀ s∈S, 1+s≠128*g 0 ∧ 1+s≠2048*g 0) →
    (∃ s∈S, s%480=343 ∧ 1+s=8*g 0) →
    ((range L).filter (fun j => j+2 < L ∧ g j % 7 = 5 ∧
      g (j+1) % 7 = 5 ∧ g (j+2) % 7 = 3)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro htrace hmarked c hc hcore
  obtain ⟨K, hK⟩ := hmarked c hc hcore
  refine ⟨K + 2, ?_⟩
  intro a S b u ha hsize hsubset hprime hbalance L g M hmem hstep hseed hmax hent
  have bound := hK a S ha hsize hsubset hprime hbalance L g M hmem hstep hseed hmax hent
  have hnonzero (j : ℕ) (hj : j < L) : g j % 7 ≠ 0 := by
    intro h
    have hp := (hprime _ (hmem j hj.le)).1
    have eq := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    have hv := (hstep j hj).1
    rcases eq with h | h <;> omega
  have hchain (j : ℕ) (hj : j < L) := (hstep j hj).2
  let starts := (range L).filter (fun i => i+4<L ∧ M i≠M (i+1) ∧
    M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3) ∧ M (i+3)≠M (i+4))
  let inner := starts.filter (fun i => i+6<L)
  let marks := (range L).filter (fun j => j+2<L ∧ g j % 7=5 ∧
    g (j+1) % 7=5 ∧ g (j+2) % 7=3)
  let marker (i : ℕ) := if M i = 128 then i+2 else i+3
  have desc (i : ℕ) (hi : i ∈ inner) := by
    obtain ⟨hstart, hinter⟩ := mem_filter.mp hi
    obtain ⟨_, _, h01, h12, h23, h34⟩ := mem_filter.mp hstart
    exact htrace L g M hnonzero hchain i hinter h01 h12 h23 h34
  have mapped : Set.MapsTo marker (inner : Set ℕ) (marks : Set ℕ) := by
    intro i hi
    have hL := (mem_filter.mp hi).2
    rcases desc i hi with ⟨h, _, _, h2, h3, h4, _⟩ | ⟨h, _, _, _, h3, h4, h5⟩
    · simp only [marker, h, if_true]
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, h2, h3, h4⟩
    · simp only [marker, h, if_neg (by decide : (2048 : ℕ) ≠ 128)]
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, h3, h4, h5⟩
  have unique : (inner : Set ℕ).InjOn marker := by
    intro i hi j hj eq
    rcases desc i hi with ⟨h₁, _, h₅, _⟩ | ⟨h₁, _, _, h₂, _⟩ <;>
      rcases desc j hj with ⟨h₃, _, h₅', _⟩ | ⟨h₃, _, _, h₂', _⟩ <;>
      simp only [marker, h₁, h₃, if_true,
        if_neg (by decide : (2048 : ℕ) ≠ 128)] at eq
    · omega
    · have he : i+1 = j+2 := by omega
      rw [he] at h₅
      omega
    · have he : i+2 = j+1 := by omega
      rw [he] at h₂
      omega
    · omega
  have hinner := card_le_card_of_injOn marker mapped unique
  have htail : starts \ inner ⊆ {L-6, L-5} := by
    intro i hi
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hi
    have h4 := (mem_filter.mp hs).2.1
    have h6 : ¬ i+6<L := fun h => hn (mem_filter.mpr ⟨hs, h⟩)
    simp only [mem_insert, mem_singleton]
    omega
  have hpair : ({L-6, L-5} : Finset ℕ).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  have hrest := (card_le_card htail).trans hpair
  have hcover := card_le_card_sdiff_add_card (s := starts) (t := inner)
  change marks.card ≤ K at bound
  change starts.card ≤ K + 2
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2
