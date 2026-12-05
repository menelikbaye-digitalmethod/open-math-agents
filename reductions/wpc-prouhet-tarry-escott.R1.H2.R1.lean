import OMAReductions.R_wpc_prouhet_tarry_escott_R1
import Mathlib

-- Reduction wpc-prouhet-tarry-escott.R1.H2.R1
-- of step wpc-prouhet-tarry-escott.R1.H2
-- Credit: @galkatz373

/-!
# Symmetric and anti-symmetric halving theorems for `wpc-prouhet-tarry-escott.R1.H2`

We prove unconditionally the classical Chernick / Borwein–Ingalls halving theorems for ideal
Prouhet–Tarry–Escott solutions:
1. **Anti-symmetric halving for even degrees (`antisymmetric_ideal`):** for `k = 2 * m`, any
   multiset `A : Multiset ℤ` of cardinality `2 * m + 1` with `∀ a ∈ A, -a ∉ A` whose `m` odd power
   sums `∑_{a ∈ A} a ^ (2 * j + 1)` (`j < m`) all vanish yields an ideal solution
   `(A, A.map (- ·))` of degree `2 * m` (all `m` even power sums match automatically).
2. **Symmetric halving for odd degrees (`symmetric_ideal`):** for `k = 2 * m + 1`, any disjoint
   multisets `A₀, B₀ : Multiset ℤ` of positive integers of cardinality `m + 1` whose `m` even power
   sums `∑ a ^ (2 * j + 2)` (`j < m`) agree yield an ideal solution
   `(A₀ + A₀.map (- ·), B₀ + B₀.map (- ·))` of degree `2 * m + 1` (all `m + 1` odd power sums
   vanish automatically).
3. **Three-way degree split:**
   - `H1`: the last missing small ideal degree `k = 10` (`m = 5`, anti-symmetric 5-equation system);
   - `H2`: even degrees `k = 2 * m ≥ 12` (`6 ≤ m`, anti-symmetric `m`-equation system);
   - `H3`: odd degrees `k = 2 * m + 1 ≥ 13` (`6 ≤ m`, symmetric `m`-equation system).
-/

namespace OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1

open OMA.S_wpc_prouhet_tarry_escott (IsIdealSolution)

private theorem sum_map_neg (M : Multiset ℤ) : (M.map (fun x : ℤ => -x)).sum = -M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]; ring

private theorem antisymmetric_ideal {m : ℕ} {A : Multiset ℤ}
    (hcard : A.card = 2 * m + 1)
    (hneg : ∀ a ∈ A, -a ∉ A)
    (hodd : ∀ j ∈ Finset.range m, (A.map (fun a => a ^ (2 * j + 1))).sum = 0) :
    IsIdealSolution (2 * m) A (A.map (fun a : ℤ => -a)) := by
  refine ⟨hcard, by simp [hcard], ?_, ?_⟩
  · rw [Multiset.disjoint_left]
    intro a ha hmem
    rw [Multiset.mem_map] at hmem
    obtain ⟨b, hb, hba⟩ := hmem
    have hna : -a = b := by omega
    exact hneg a ha (hna ▸ hb)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Multiset.map_map]
    rcases Nat.even_or_odd i with he | ho
    · have hfun : ((fun b : ℤ => b ^ i) ∘ (fun a : ℤ => -a)) = (fun a : ℤ => a ^ i) := by
        ext a
        exact he.neg_pow a
      rw [hfun]
    · obtain ⟨j, rfl⟩ := ho
      have hj : j ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hfun : ((fun b : ℤ => b ^ (2 * j + 1)) ∘ (fun a : ℤ => -a)) =
          (fun x : ℤ => -x) ∘ (fun a : ℤ => a ^ (2 * j + 1)) := by
        ext a
        exact (Odd.neg_pow ⟨j, rfl⟩ a)
      rw [hfun, ← Multiset.map_map, sum_map_neg, hodd j hj, neg_zero]

private theorem symmetric_ideal {m : ℕ} {A₀ B₀ : Multiset ℤ}
    (hcardA : A₀.card = m + 1) (hcardB : B₀.card = m + 1)
    (hposA : ∀ a ∈ A₀, 0 < a) (hposB : ∀ b ∈ B₀, 0 < b)
    (hdisj : Disjoint A₀ B₀)
    (heven : ∀ j ∈ Finset.range m,
      (A₀.map (fun a => a ^ (2 * j + 2))).sum = (B₀.map (fun b => b ^ (2 * j + 2))).sum) :
    IsIdealSolution (2 * m + 1) (A₀ + A₀.map (fun a : ℤ => -a)) (B₀ + B₀.map (fun b : ℤ => -b)) := by
  refine ⟨by simp [hcardA]; omega, by simp [hcardB]; omega, ?_, ?_⟩
  · rw [Multiset.disjoint_left]
    intro x hxA hxB
    rcases Multiset.mem_add.mp hxA with hxA0 | hxA1 <;>
    rcases Multiset.mem_add.mp hxB with hxB0 | hxB1
    · exact Multiset.disjoint_left.mp hdisj hxA0 hxB0
    · rw [Multiset.mem_map] at hxB1
      obtain ⟨b, hb, rfl⟩ := hxB1
      have := hposA _ hxA0
      have := hposB _ hb
      omega
    · rw [Multiset.mem_map] at hxA1
      obtain ⟨a, ha, rfl⟩ := hxA1
      have := hposA _ ha
      have := hposB _ hxB0
      omega
    · rw [Multiset.mem_map] at hxA1 hxB1
      obtain ⟨a, ha, rfl⟩ := hxA1
      obtain ⟨b, hb, hba⟩ := hxB1
      have hab : a = b := by omega
      exact Multiset.disjoint_left.mp hdisj ha (hab ▸ hb)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_add, Multiset.sum_add,
        Multiset.map_map, Multiset.map_map]
    rcases Nat.even_or_odd i with he | ho
    · obtain ⟨t, rfl⟩ := he
      have ht1 : 1 ≤ t := by omega
      have ht_eq : t + t = 2 * (t - 1) + 2 := by omega
      have hfun : ((fun b : ℤ => b ^ (t + t)) ∘ (fun a : ℤ => -a)) = (fun a : ℤ => a ^ (t + t)) := by
        ext a
        exact (Even.neg_pow ⟨t, rfl⟩ a)
      rw [hfun, ht_eq, heven (t - 1) (Finset.mem_range.mpr (by omega))]
    · have hfun : ((fun b : ℤ => b ^ i) ∘ (fun a : ℤ => -a)) =
          (fun x : ℤ => -x) ∘ (fun a : ℤ => a ^ i) := by
        ext a
        exact ho.neg_pow a
      rw [hfun, ← Multiset.map_map, ← Multiset.map_map, sum_map_neg, sum_map_neg]
      ring

/-- Degree `k = 10` in anti-symmetric form: 11 integers with no opposite pairs and vanishing odd
power sums of exponents `1, 3, 5, 7, 9`. -/
def H1 : Prop :=
  ∃ A : Multiset ℤ, A.card = 11 ∧ (∀ a ∈ A, -a ∉ A) ∧
    ∀ j ∈ Finset.range 5, (A.map (fun a => a ^ (2 * j + 1))).sum = 0

/-- Even degrees `k = 2 * m ≥ 12` in anti-symmetric form: `2 * m + 1` integers with no opposite
pairs and vanishing odd power sums of exponents `1, 3, ..., 2 * m - 1`. -/
def H2 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∃ A : Multiset ℤ, A.card = 2 * m + 1 ∧ (∀ a ∈ A, -a ∉ A) ∧
    ∀ j ∈ Finset.range m, (A.map (fun a => a ^ (2 * j + 1))).sum = 0

/-- Odd degrees `k = 2 * m + 1 ≥ 13` in symmetric form: disjoint positive multisets `A₀, B₀` of
size `m + 1` with matching even power sums of exponents `2, 4, ..., 2 * m`. -/
def H3 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∃ A₀ B₀ : Multiset ℤ,
    A₀.card = m + 1 ∧ B₀.card = m + 1 ∧
    (∀ a ∈ A₀, 0 < a) ∧ (∀ b ∈ B₀, 0 < b) ∧ Disjoint A₀ B₀ ∧
    ∀ j ∈ Finset.range m,
      (A₀.map (fun a => a ^ (2 * j + 2))).sum = (B₀.map (fun b => b ^ (2 * j + 2))).sum

theorem main : H1 → H2 → H3 → OMA.R_wpc_prouhet_tarry_escott_R1.H2 := by
  intro h10 heven hodd k hk
  rcases hk with rfl | hk12
  · obtain ⟨A, hcard, hneg, hsums⟩ := h10
    exact ⟨A, A.map (fun a : ℤ => -a), antisymmetric_ideal hcard hneg hsums⟩
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 6 ≤ m := by omega
      obtain ⟨A, hcard, hneg, hsums⟩ := heven m hm
      rw [← two_mul]
      exact ⟨A, A.map (fun a : ℤ => -a), antisymmetric_ideal hcard hneg hsums⟩
    · have hm : 6 ≤ m := by omega
      obtain ⟨A₀, B₀, hcA, hcB, hpA, hpB, hd, hsums⟩ := hodd m hm
      exact ⟨A₀ + A₀.map (fun a : ℤ => -a), B₀ + B₀.map (fun b : ℤ => -b),
        symmetric_ideal hcA hcB hpA hpB hd hsums⟩

end OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1
