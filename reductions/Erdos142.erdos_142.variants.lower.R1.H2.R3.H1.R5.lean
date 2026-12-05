import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3

/-! A sparse uniform layer on an enlarged interval. The first hypothesis is a finite
no-carry product construction. The second bounds the number of free sets in a fixed
layer without using an extremal number. Credit: @yhay81. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5

open Erdos142

open scoped Classical

/-- Taking all k digit positions in a base-2n product embeds every choice of the
specified number of points of the free digit box into the enlarged free layer. -/
def H1 : Prop :=
  let freeLayer (k n : ℕ) :=
    let layer := (Finset.Icc 1 ((2*n)^k)).powersetCard ((2*n)^(k-1))
    (layer.filter fun S => (S : Set ℕ).IsAPOfLengthFree k).card
  ∀ k n : ℕ, 4 ≤ k → 2 ≤ n →
    ((r k n)^k).choose ((2*n)^(k-1)) ≤ freeLayer k n

/-- Above the stated effective size, a full binomial layer is larger than the
number of progression-free sets on the enlarged interval. -/
def H2 : Prop :=
  let freeLayer (k n : ℕ) :=
    let layer := (Finset.Icc 1 ((2*n)^k)).powersetCard ((2*n)^(k-1))
    (layer.filter fun S => (S : Set ℕ).IsAPOfLengthFree k).card
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ n : ℕ, 2 ≤ n → ∃ b : ℕ,
      (b : ℝ) ≤ C * (n : ℝ) * Real.exp (-c * Real.log (n : ℝ) ^ ε) ∧
      freeLayer k n < ((b+1)^k).choose ((2*n)^(k-1))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3.H1 := by
  intro lift count k hk
  obtain ⟨C,c,ε,hC,hc,hε,est⟩ := count k hk
  refine ⟨C,c,ε,hC,hc,hε,?_⟩
  intro n hn
  obtain ⟨b,hb,cap⟩ := est n hn
  have small : r k n ≤ b := by
    by_contra! h
    have pw : (b+1)^k ≤ (r k n)^k := Nat.pow_le_pow_left h k
    exact (not_lt_of_ge ((Nat.choose_le_choose ((2*n)^(k-1)) pw).trans (lift k n hk hn))) cap
  exact (by exact_mod_cast small : (r k n : ℝ) ≤ (b : ℝ)).trans hb

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5
