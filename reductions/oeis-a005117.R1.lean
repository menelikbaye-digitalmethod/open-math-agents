import OMAStatements.S_oeis_a005117
import Mathlib.Tactic.IntervalCases

/-!
For length two the polynomial is 1 + 2b, so all sufficiently large odd primes
supply bases. The bounded-witness part is verified through length 6 by explicit
bases and kernel-checked primality. The remaining infinitude and bounded-witness
questions are stated separately.
-/

namespace OMA.R_oeis_a005117_R1

open OMA.S_oeis_a005117

private theorem coefficientZero : coeff 0 = 1 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 0, coeff j < x}
  change sInf S = 1
  have he : 1 ∈ S := ⟨⟨by decide, squarefree_one⟩, fun j hj => by omega⟩
  have hs := Nat.sInf_mem ⟨1,he⟩
  exact le_antisymm (Nat.sInf_le he) (show 1 ≤ sInf S from hs.1.1)

private theorem coefficient1 : coeff 1 = 2 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 1, coeff j < x}
  change sInf S = 2
  have he : 2 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 2 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coefficientZero]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨2,he⟩
  have hlast := hs.2 0 (by decide)
  rw [coefficientZero] at hlast
  omega

private theorem coefficient2 : coeff 2 = 3 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 2, coeff j < x}
  change sInf S = 3
  have he : 3 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 3 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coefficientZero, coefficient1]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨3,he⟩
  have hlast := hs.2 1 (by decide)
  rw [coefficient1] at hlast
  omega

private theorem coefficient3 : coeff 3 = 5 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 3, coeff j < x}
  change sInf S = 5
  have he : 5 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 5 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coefficientZero, coefficient1, coefficient2]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨5,he⟩
  have hlast := hs.2 2 (by decide)
  rw [coefficient2] at hlast
  by_contra! h
  have hb : sInf S = 4 := by omega
  rcases hb with hb
  · have hf : Squarefree 4 := hb ▸ hs.1.2
    exact (Nat.squarefree_iff_prime_squarefree.mp hf 2 (by decide)) (by decide)

private theorem coefficient4 : coeff 4 = 6 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 4, coeff j < x}
  change sInf S = 6
  have he : 6 ∈ S := by
    refine ⟨⟨by decide, ((Nat.squarefree_mul (show Nat.Coprime 2 3 by decide)).mpr ⟨(show Nat.Prime 2 by decide).squarefree, (show Nat.Prime 3 by decide).squarefree⟩)⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coefficientZero, coefficient1, coefficient2, coefficient3]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨6,he⟩
  have hlast := hs.2 3 (by decide)
  rw [coefficient3] at hlast
  omega

private theorem coefficient5 : coeff 5 = 7 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 5, coeff j < x}
  change sInf S = 7
  have he : 7 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 7 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coefficientZero, coefficient1, coefficient2, coefficient3, coefficient4]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨7,he⟩
  have hlast := hs.2 4 (by decide)
  rw [coefficient4] at hlast
  omega

private theorem basesTwo (b : ℕ) : b ∈ primeBases 2 ↔ 2 < b ∧ (1+2*b).Prime := by
  change (coeff (2-1) < b ∧ (∑ i ∈ Finset.range 2, coeff i*b^i).Prime) ↔ _
  simp [Finset.sum_range_succ, coefficientZero, coefficient1]

private theorem infiniteTwo : (primeBases 2).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (2*m+7)
  have hodd := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
  refine ⟨p/2, (basesTwo _).mpr ⟨by omega, ?_⟩, by omega⟩
  rwa [show 1+2*(p/2)=p by omega]

private theorem smallBound (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 6) :
    ∃ b ∈ primeBases n, b ≤ (n+3)*(n+4) := by
  interval_cases n
  · refine ⟨3, ?_, by decide⟩
    change coeff (2-1) < 3 ∧ (∑ i ∈ Finset.range 2, coeff i*3^i).Prime
    norm_num [Finset.sum_range_succ, coefficientZero, coefficient1]
  · refine ⟨12, ?_, by decide⟩
    change coeff (3-1) < 12 ∧ (∑ i ∈ Finset.range 3, coeff i*12^i).Prime
    norm_num [Finset.sum_range_succ, coefficientZero, coefficient1, coefficient2]
  · refine ⟨6, ?_, by decide⟩
    change coeff (4-1) < 6 ∧ (∑ i ∈ Finset.range 4, coeff i*6^i).Prime
    norm_num [Finset.sum_range_succ, coefficientZero, coefficient1, coefficient2, coefficient3]
  · refine ⟨15, ?_, by decide⟩
    change coeff (5-1) < 15 ∧ (∑ i ∈ Finset.range 5, coeff i*15^i).Prime
    norm_num [Finset.sum_range_succ, coefficientZero, coefficient1, coefficient2, coefficient3, coefficient4]
  · refine ⟨8, ?_, by decide⟩
    change coeff (6-1) < 8 ∧ (∑ i ∈ Finset.range 6, coeff i*8^i).Prime
    norm_num [Finset.sum_range_succ, coefficientZero, coefficient1, coefficient2, coefficient3, coefficient4, coefficient5]

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → (primeBases n).Infinite

def H2 : Prop := ∀ n : ℕ, 7 ≤ n → ∃ b ∈ primeBases n, b ≤ (n+3)*(n+4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005117.main := by
  intro h1 h2 n hn
  constructor
  · by_cases hs : 3 ≤ n
    · exact h1 n hs
    · have he : n=2 := by omega
      simpa only [he] using infiniteTwo
  · by_cases hs : 7 ≤ n
    · exact h2 n hs
    · exact smallBound n hn (by omega)

end OMA.R_oeis_a005117_R1
