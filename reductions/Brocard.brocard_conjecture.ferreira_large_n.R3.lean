import FormalConjectures.Wikipedia.BrocardConjecture
import Mathlib

/-!
# Eventual Brocard: wide square gaps and short square gaps

Four disjoint windows of Baker–Harman–Pintz length supply the wide gaps.
This leaves only consecutive primes whose squares differ by at most four such windows.
The first hypothesis is the backward short-interval result of Baker, Harman and Pintz,
The Difference Between Consecutive Primes, II (2001), DOI 10.1112/plms/83.3.532.
-/

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R3

open Filter Finset

private lemma four_disjoint_windows {N x y : ℕ}
    (h : ∀ m ≥ N, ∃ p : ℕ, p.Prime ∧ p ≤ m ∧
      (m : ℝ) - (m : ℝ) ^ (21 / 40 : ℝ) ≤ (p : ℝ))
    (hx : N ≤ x) (hy : x + 4 * (⌈(y : ℝ) ^ (21 / 40 : ℝ)⌉₊ + 1) < y) :
    4 ≤ ((Ioo x y).filter Nat.Prime).card := by
  classical
  let D := ⌈(y : ℝ) ^ (21 / 40 : ℝ)⌉₊ + 1
  have hD : (y : ℝ) ^ (21 / 40 : ℝ) + 1 ≤ (D : ℝ) := by
    dsimp [D]
    push_cast
    exact add_le_add (Nat.le_ceil ((y : ℝ) ^ (21 / 40 : ℝ))) le_rfl
  have hupper (i : Fin 4) : x + (i.val + 1) * D < y :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right D i.isLt) x).trans_lt hy
  have block (i : Fin 4) : ∃ p : ℕ, p.Prime ∧ x + i.val * D < p ∧ p ≤ x + (i.val + 1) * D := by
    let u := x + (i.val+1) * D
    obtain ⟨p,hp,hpu,hlow⟩ := h u (hx.trans (Nat.le_add_right _ _))
    have hpw : (u : ℝ) ^ (21 / 40 : ℝ) ≤ (y : ℝ) ^ (21 / 40 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast (hupper i).le) (by norm_num)
    refine ⟨p,hp,?_ ,hpu⟩
    have hr : ((x + i.val * D : ℕ) : ℝ) < (p : ℝ) := by
      dsimp [u] at hlow hpw
      push_cast at hlow hpw ⊢
      nlinarith only [hlow, hpw, hD]
    exact_mod_cast hr
  choose p hprime hlo hhi using block
  have hmono : StrictMono p := by
    intro i j hij
    exact (hhi i).trans_lt
      ((Nat.add_le_add_left (Nat.mul_le_mul_right D (show i.val + 1 ≤ j.val from hij)) x).trans_lt
        (hlo j))
  let e : Fin 4 ↪ ℕ := ⟨p,hmono.injective⟩
  have hsub : univ.map e ⊆ (Ioo x y).filter Nat.Prime := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_map.mp hr
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨(Nat.le_add_right _ _).trans_lt (hlo i),
      (hhi i).trans_lt (hupper i)⟩, hprime i⟩
  simpa [e] using card_le_card hsub

/-- An eventually available prime in each backward interval of exponent 21/40. -/
def H1 : Prop := ∀ᶠ m : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p ≤ m ∧
  (m : ℝ) - (m : ℝ) ^ (21 / 40 : ℝ) ≤ (p : ℝ)

/-- The residual estimate at short gaps only; widely spaced consecutive primes are omitted. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  let x := (n.nth Nat.Prime)^2
  let y := ((n+1).nth Nat.Prime)^2
  y ≤ x + 4 * (⌈(y : ℝ) ^ (21 / 40 : ℝ)⌉₊ + 1) →
  4 ≤ ((Ioo x y).filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @Brocard.brocard_conjecture.ferreira_large_n := by
  intro h₁ h₂
  obtain ⟨N,hN⟩ := eventually_atTop.mp h₁
  filter_upwards [eventually_ge_atTop N, h₂] with n hn hshort
  let p := n.nth Nat.Prime
  let x := p^2
  let y := ((n+1).nth Nat.Prime)^2
  change 4 ≤ ((Ioo x y).filter Nat.Prime).card
  by_cases hwidth : x + 4 * (⌈(y : ℝ) ^ (21 / 40 : ℝ)⌉₊ + 1) < y
  · have hp : n + 2 ≤ p := Nat.add_two_le_nth_prime n
    have hs : p ≤ x := by
      change p ≤ p^2
      nlinarith
    exact four_disjoint_windows hN (hn.trans ((Nat.le_add_right _ _).trans (hp.trans hs))) hwidth
  · exact hshort (le_of_not_gt hwidth)

end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R3
