import FormalConjectures.OEIS.«229969»
import Mathlib

/-! A prime-power sieve for Sun’s three-summand conjecture. -/

namespace OMA.R_OeisA229969_conjecture_3a_R2

open scoped Classical

/-- There is a representation by prime powers after sieving out proper
powers of 2, 3, and 5. The two free coordinates are ordered as y ≤ z. -/
def H1 : Prop := ∀ n : ℕ, 6 < n →
  let keep := fun v : ℕ => IsPrimePow v ∧ (v.Prime ∨ 5 < v.minFac)
  let C := ((Finset.Icc 2 4) ×ˢ (Finset.Icc 2 n)).filter fun (x, y) =>
    let z := n - x - y
    x + y + y ≤ n ∧ keep (2*y-1) ∧ keep (2*z-1) ∧ keep (2*x*y*z-1)
  C.Nonempty

/-- At most two thirds of the prime-power representations have a proper
power in either linear coordinate. -/
def H2 : Prop := ∀ n : ℕ, 6 < n →
  let keep := fun v : ℕ => IsPrimePow v ∧ (v.Prime ∨ 5 < v.minFac)
  let C := ((Finset.Icc 2 4) ×ˢ (Finset.Icc 2 n)).filter fun (x, y) =>
    let z := n - x - y
    x + y + y ≤ n ∧ keep (2*y-1) ∧ keep (2*z-1) ∧ keep (2*x*y*z-1)
  3 * (C.filter (fun (x, y) =>
    ¬ (2*y-1).Prime ∨ ¬ (2*(n-x-y)-1).Prime)).card ≤ 2 * C.card

/-- At most one quarter have a quadratic value which is a cube or higher
power. For each fixed x that value increases strictly up to y = z. -/
def H3 : Prop := ∀ n : ℕ, 6 < n →
  let keep := fun v : ℕ => IsPrimePow v ∧ (v.Prime ∨ 5 < v.minFac)
  let C := ((Finset.Icc 2 4) ×ˢ (Finset.Icc 2 n)).filter fun (x, y) =>
    let z := n - x - y
    x + y + y ≤ n ∧ keep (2*y-1) ∧ keep (2*z-1) ∧ keep (2*x*y*z-1)
  4 * (C.filter (fun (x, y) =>
    ∃ q e : ℕ, 3 ≤ e ∧ q^e = 2*x*y*(n-x-y)-1)).card ≤ C.card

private lemma quadratic_proper_power (x y z : ℕ) (hx : 2 ≤ x) (hx' : x ≤ 4)
    (hy : 0 < y) (hz : 0 < z) (hpp : IsPrimePow (2*x*y*z-1))
    (hcom : ¬ Nat.Prime (2*x*y*z-1)) :
    ∃ q e : ℕ, 3 ≤ e ∧ q^e = 2*x*y*z-1 := by
  obtain ⟨q, e, hprime, he, hpow⟩ := hpp
  refine ⟨q, e, ?_, hpow⟩
  by_contra! h
  interval_cases e
  · apply hcom
    simpa [← hpow] using (Nat.prime_iff.mpr hprime)
  · have hpos : 0 < 2*x*y*z := by positivity
    have heq : q^2+1 = 2*x*y*z := by omega
    have h3 : ∀ a : ZMod 3, a^2+1 ≠ 0 := by decide
    have h4 : ∀ a : ZMod 4, a^2+1 ≠ 0 := by decide
    interval_cases x
    · apply h4 (q : ZMod 4)
      have hc := congrArg (fun t : ℕ => (t : ZMod 4)) heq
      push_cast at hc
      simpa [show (4 : ZMod 4) = 0 by decide] using hc
    · apply h3 (q : ZMod 3)
      have hc := congrArg (fun t : ℕ => (t : ZMod 3)) heq
      push_cast at hc
      simpa [show (6 : ZMod 3) = 0 by decide] using hc
    · apply h4 (q : ZMod 4)
      have hc := congrArg (fun t : ℕ => (t : ZMod 4)) heq
      push_cast at hc
      simpa [show (8 : ZMod 4) = 0 by decide] using hc

theorem main : H1 → H2 → H3 → type_of% @OeisA229969.conjecture_3a := by
  classical
  intro hex hlinear hquadratic n hn
  let keep := fun v : ℕ => IsPrimePow v ∧ (v.Prime ∨ 5 < v.minFac)
  let C := ((Finset.Icc 2 4) ×ˢ (Finset.Icc 2 n)).filter fun (x, y) =>
    let z := n - x - y
    x + y + y ≤ n ∧ keep (2*y-1) ∧ keep (2*z-1) ∧ keep (2*x*y*z-1)
  let A := C.filter fun (x, y) => ¬ (2*y-1).Prime ∨ ¬ (2*(n-x-y)-1).Prime
  let B := C.filter fun (x, y) => ∃ q e : ℕ, 3 ≤ e ∧ q^e = 2*x*y*(n-x-y)-1
  have hpos : 0 < C.card := Finset.card_pos.mpr (hex n hn)
  have ha : 3 * A.card ≤ 2 * C.card := hlinear n hn
  have hb : 4 * B.card ≤ C.card := hquadratic n hn
  have hsize : (A ∪ B).card < C.card := by
    have := Finset.card_union_le A B
    omega
  obtain ⟨⟨x,y⟩, hc, hout⟩ := Finset.not_subset.mp
    (fun h : C ⊆ A ∪ B => hsize.not_ge (Finset.card_le_card h))
  have hc' := Finset.mem_filter.mp hc
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hc'.1
  obtain ⟨hx0,hx1⟩ := Finset.mem_Icc.mp hx
  obtain ⟨hy0,hy1⟩ := Finset.mem_Icc.mp hy
  let z := n-x-y
  obtain ⟨hs, _, _, hpow, _⟩ := hc'.2
  have hz : 0 < z := by dsimp [z]; omega
  have hlin : (2*y-1).Prime ∧ (2*z-1).Prime := by
    constructor
    · by_contra h
      have hA : (x,y) ∈ A := Finset.mem_filter.mpr ⟨hc, Or.inl h⟩
      exact hout (Finset.mem_union_left B hA)
    · by_contra h
      have hA : (x,y) ∈ A := Finset.mem_filter.mpr ⟨hc, Or.inr h⟩
      exact hout (Finset.mem_union_left B hA)
  have hp : (2*x*y*z-1).Prime := by
    by_contra h
    have hbad := quadratic_proper_power x y z hx0 hx1 (by omega) hz hpow h
    exact hout (Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hc, hbad⟩))
  refine ⟨x,y,z, by omega, by omega, hz, by dsimp [z]; omega, ?_, ?_, hlin.1, hlin.2, hp⟩
  · interval_cases x <;> decide
  · interval_cases x <;> decide

end OMA.R_OeisA229969_conjecture_3a_R2
