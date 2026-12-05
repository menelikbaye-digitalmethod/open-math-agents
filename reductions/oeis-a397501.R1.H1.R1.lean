import OMAReductions.R_oeis_a397501_R1

/-!
For three equal subset sums, take the coordinatewise majority of their
indicator vectors. Each index disagrees with that majority in at most one
of the three vectors. Subtracting the majority therefore gives disjoint
signed supports with one common weight.

At weight zero, two nonempty supports give independent balanced relations.
At nonzero weight, all three supports represent the same integer. Both
obstructions also produce collisions in the reverse direction: start with
all the negative coordinates selected, and flip the signs of one support
at a time (toggle its membership). For two zero-weight supports the original
selection and the two toggles have equal sums. For three nonzero equal
weights the three toggles have equal sums.
-/

namespace OMA.R_oeis_a397501_R1_H1_R1
open Finset OMA.S_oeis_a397501

/-- Two disjoint balanced signed relations cannot both be nonempty. -/
def H1 : Prop := ∀ m : ℕ,
  let W := fun f : Fin (m+1) → ℤ => ∑ i, f i * ((2*m+1).choose i : ℤ)
  ∀ f g : Fin (m+1) → ℤ,
    (∀ i, |f i| ≤ 1) → (∀ i, |g i| ≤ 1) →
    (∀ i, f i = 0 ∨ g i = 0) → W f = 0 → W g = 0 → f = 0 ∨ g = 0

/-- Three pairwise disjoint signed representations of one weight force it to be zero. -/
def H2 : Prop := ∀ m : ℕ,
  let W := fun f : Fin (m+1) → ℤ => ∑ i, f i * ((2*m+1).choose i : ℤ)
  ∀ f g h : Fin (m+1) → ℤ,
    (∀ i, |f i| ≤ 1) → (∀ i, |g i| ≤ 1) → (∀ i, |h i| ≤ 1) →
    (∀ i, f i = 0 ∨ g i = 0) → (∀ i, f i = 0 ∨ h i = 0) →
    (∀ i, g i = 0 ∨ h i = 0) → W f = W g → W f = W h → W f = 0

theorem main : H1 → H2 → OMA.R_oeis_a397501_R1.H1 := by
  classical
  intro hz ht m σ
  by_contra! bad
  obtain ⟨A,B,C,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp bad
  simp only [mem_filter, mem_powerset] at ha hb hc
  let bit (S : Finset ℕ) (i : Fin (m+1)) : ℤ := if i.val ∈ S then 1 else 0
  let median (i : Fin (m+1)) : ℤ :=
    if (i.val ∈ A ∧ i.val ∈ B) ∨ (i.val ∈ A ∧ i.val ∈ C) ∨
      (i.val ∈ B ∧ i.val ∈ C) then 1 else 0
  let delta (S : Finset ℕ) (i : Fin (m+1)) := bit S i - median i
  let W (f : Fin (m+1) → ℤ) := ∑ i, f i * ((2*m+1).choose i : ℤ)
  have bounded (S : Finset ℕ) (i : Fin (m+1)) : |delta S i| ≤ 1 := by
    dsimp [delta, bit, median]
    split <;> split <;> decide
  have separate (i : Fin (m+1)) :
      (delta A i = 0 ∨ delta B i = 0) ∧ (delta A i = 0 ∨ delta C i = 0) ∧
      (delta B i = 0 ∨ delta C i = 0) := by
    by_cases a : i.val ∈ A <;> by_cases b : i.val ∈ B <;> by_cases c : i.val ∈ C <;>
      simp [delta, bit, median, a, b, c]
  have weight (S : Finset ℕ) (hs : S ⊆ range (m+1)) :
      W (delta S) = (ssum (2*m+1) S : ℤ) - W median := by
    dsimp [W, delta]
    simp_rw [sub_mul, sum_sub_distrib]
    congr 1
    simp only [bit, ite_mul, one_mul, zero_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ S then ((2*m+1).choose i : ℤ) else 0)]
    rw [← Finset.sum_filter]
    have hf : (range (m+1)).filter (· ∈ S) = S := by
      ext i
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hi => hs hi
    simp [hf, ssum]
  have wab : W (delta A) = W (delta B) := by rw [weight A ha.1, weight B hb.1, ha.2, hb.2]
  have wac : W (delta A) = W (delta C) := by rw [weight A ha.1, weight C hc.1, ha.2, hc.2]
  have wa := ht m _ _ _ (bounded A) (bounded B) (bounded C)
    (fun i => (separate i).1) (fun i => (separate i).2.1)
    (fun i => (separate i).2.2) wab wac
  change W (delta A) = 0 at wa
  have equal_of_zero (S T : Finset ℕ) (hs : S ⊆ range (m+1)) (ht' : T ⊆ range (m+1))
      (s : delta S = 0) (t : delta T = 0) : S = T := by
    ext k
    by_cases hk : k < m+1
    · let i : Fin (m+1) := ⟨k,hk⟩
      have e : (if k ∈ S then (1 : ℤ) else 0) = (if k ∈ T then 1 else 0) :=
        sub_left_inj.mp (congrFun (s.trans t.symm) i)
      by_cases sk : k ∈ S <;> by_cases tk : k ∈ T <;>
        simp [sk, tk] at e ⊢
    · exact iff_of_false (fun h => hk (mem_range.mp (hs h))) (fun h => hk (mem_range.mp (ht' h)))
  have pair (S T : Finset ℕ) (d : ∀ i, delta S i = 0 ∨ delta T i = 0)
      (s : W (delta S) = 0) (t : W (delta T) = 0) :=
    hz m _ _ (bounded S) (bounded T) d s t
  have ab := pair A B (fun i => (separate i).1) wa (wab ▸ wa)
  have ac := pair A C (fun i => (separate i).2.1) wa (wac ▸ wa)
  have bc := pair B C (fun i => (separate i).2.2) (wab ▸ wa) (wac ▸ wa)
  rcases ab with a | b
  · rcases bc with b | c
    · exact hab (equal_of_zero A B ha.1 hb.1 a b)
    · exact hac (equal_of_zero A C ha.1 hc.1 a c)
  · rcases ac with a | c
    · exact hab (equal_of_zero A B ha.1 hb.1 a b)
    · exact hbc (equal_of_zero B C hb.1 hc.1 b c)

end OMA.R_oeis_a397501_R1_H1_R1
