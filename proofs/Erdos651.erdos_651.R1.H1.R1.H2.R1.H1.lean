import OMAReductions.R_Erdos651_erdos_651_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos651.erdos_651.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction
-- Erdos651.erdos_651.R1.H1.R1.H2.R1 (pull request 17921 by @justusklocke-cloud).
-- H1: three preorders on a finite set V such that any two distinct points are incomparable in at
-- least one of them; if |V| > m^3 then one preorder has an antichain with more than m points.
-- Proof: Mirsky's theorem (easy direction) for a preorder, proved here with a height function
-- for the strict order x < y iff R x y and (not R y x or idx x < idx y), idx an injection into the
-- naturals: the fibres of the height are antichains, so |W| <= (largest antichain) * (longest
-- chain). If no preorder had an antichain above m, the first preorder would have a chain C1 with
-- more than m^2 points, the second a chain C2 inside C1 with more than m points, and any two
-- distinct points of C2, being comparable in the first two preorders, are incomparable in the
-- third, so C2 is an antichain of the third preorder with more than m points.

namespace OMAStepE651Mirsky

open Finset

variable {V : Type}

/-- pairwise comparable -/
def IsCh (R : V → V → Prop) (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x

/-- pairwise incomparable -/
def IsAc (R : V → V → Prop) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬R x y ∧ ¬R y x

/-- the strict order used to break ties between equivalent points -/
def Lt (R : V → V → Prop) (idx : V → ℕ) (x y : V) : Prop := R x y ∧ (¬R y x ∨ idx x < idx y)

theorem lt_irrefl' (R : V → V → Prop) (idx : V → ℕ) (hrefl : ∀ x, R x x) (x : V) : ¬Lt R idx x x := by
  rintro ⟨-, h | h⟩
  · exact h (hrefl x)
  · exact lt_irrefl _ h

theorem lt_trans' (R : V → V → Prop) (idx : V → ℕ) (htrans : ∀ x y z, R x y → R y z → R x z)
    {x y z : V} (hxy : Lt R idx x y) (hyz : Lt R idx y z) : Lt R idx x z := by
  refine ⟨htrans _ _ _ hxy.1 hyz.1, ?_⟩
  by_cases hzx : R z x
  · right
    have hyx : R y x := htrans _ _ _ hyz.1 hzx
    have hzy : R z y := htrans _ _ _ hzx hxy.1
    rcases hxy.2 with h | h
    · exact absurd hyx h
    rcases hyz.2 with h' | h'
    · exact absurd hzy h'
    omega
  · left
    exact hzx

theorem lt_of_comp (R : V → V → Prop) (idx : V → ℕ) (hinj : Function.Injective idx) {x y : V}
    (hne : x ≠ y) (h : R x y ∨ R y x) : Lt R idx x y ∨ Lt R idx y x := by
  by_cases hxy : R x y <;> by_cases hyx : R y x
  · rcases Nat.lt_or_gt_of_ne (fun e => hne (hinj e)) with h1 | h1
    · exact Or.inl ⟨hxy, Or.inr h1⟩
    · exact Or.inr ⟨hyx, Or.inr h1⟩
  · exact Or.inl ⟨hxy, Or.inl hyx⟩
  · exact Or.inr ⟨hyx, Or.inl hxy⟩
  · exact absurd h (by tauto)

/-- Mirsky's theorem, counting form: `|W| ≤ a * k` when antichains have at most `a` points and
chains at most `k` points. -/
theorem mirsky [DecidableEq V] (R : V → V → Prop) (idx : V → ℕ) (hinj : Function.Injective idx)
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z) (W : Finset V) (a k : ℕ)
    (hA : ∀ A ⊆ W, IsAc R A → A.card ≤ a) (hC : ∀ C ⊆ W, IsCh R C → C.card ≤ k) :
    W.card ≤ a * k := by
  classical
  let P : V → Finset V → Prop := fun x C => x ∈ C ∧ (∀ z ∈ C, z = x ∨ Lt R idx z x) ∧ IsCh R C
  obtain ⟨h, hh⟩ : ∃ h : V → ℕ, ∀ x, h x = (W.powerset.filter (P x)).sup Finset.card :=
    ⟨fun x => (W.powerset.filter (P x)).sup Finset.card, fun _ => rfl⟩
  have hsingle : ∀ x ∈ W, ({x} : Finset V) ∈ W.powerset.filter (P x) := by
    intro x hx
    rw [mem_filter, mem_powerset]
    refine ⟨singleton_subset_iff.mpr hx, mem_singleton_self x, ?_, ?_⟩
    · intro z hz
      exact Or.inl (mem_singleton.mp hz)
    · intro u hu v hv huv
      rw [mem_singleton] at hu hv
      exact absurd (hu.trans hv.symm) huv
  have hpos : ∀ x ∈ W, 1 ≤ h x := by
    intro x hx
    have h1 := le_sup (f := Finset.card) (hsingle x hx)
    rw [card_singleton] at h1
    rw [hh]
    exact h1
  have hle : ∀ x, h x ≤ k := by
    intro x
    rw [hh]
    apply Finset.sup_le
    intro C hC'
    rw [mem_filter, mem_powerset] at hC'
    exact hC C hC'.1 hC'.2.2.2
  have hstep : ∀ x ∈ W, ∀ y ∈ W, Lt R idx x y → h x + 1 ≤ h y := by
    intro x hx y hy hxy
    obtain ⟨C, hCmem, hCcard⟩ := exists_mem_eq_sup (W.powerset.filter (P x)) ⟨_, hsingle x hx⟩
      Finset.card
    rw [mem_filter, mem_powerset] at hCmem
    obtain ⟨hCW, hxC, hCbelow, hCch⟩ := hCmem
    have hyC : y ∉ C := by
      intro hyC
      rcases hCbelow y hyC with h1 | h1
      · subst h1
        exact lt_irrefl' R idx hrefl _ hxy
      · exact lt_irrefl' R idx hrefl _ (lt_trans' R idx htrans hxy h1)
    have hmem : insert y C ∈ W.powerset.filter (P y) := by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset hy hCW, mem_insert_self y C, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with h1 | h1
        · exact Or.inl h1
        · right
          rcases hCbelow z h1 with h2 | h2
          · rw [h2]
            exact hxy
          · exact lt_trans' R idx htrans h2 hxy
      · have hbelow : ∀ z ∈ C, Lt R idx z y := by
          intro z hz
          rcases hCbelow z hz with h2 | h2
          · rw [h2]
            exact hxy
          · exact lt_trans' R idx htrans h2 hxy
        intro u hu v hv huv
        rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
        · exact absurd (h1.trans h2.symm) huv
        · subst h1
          exact Or.inr (hbelow v h2).1
        · subst h2
          exact Or.inl (hbelow u h1).1
        · exact hCch u h1 v h2 huv
    have h1 := le_sup (f := Finset.card) hmem
    have h2 : (insert y C).card = C.card + 1 := card_insert_of_notMem hyC
    rw [hh x, hh y, hCcard]
    omega
  have hfib : ∀ t, IsAc R (W.filter (fun x => h x = t)) := by
    intro t x hx y hy hxy
    rw [mem_filter] at hx hy
    by_contra hcomp
    have hc : R x y ∨ R y x := by tauto
    rcases lt_of_comp R idx hinj hxy hc with h1 | h1
    · have := hstep x hx.1 y hy.1 h1
      omega
    · have := hstep y hy.1 x hx.1 h1
      omega
  have hmaps : ∀ x ∈ W, h x ∈ Icc 1 k := fun x hx => mem_Icc.mpr ⟨hpos x hx, hle x⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  calc ∑ t ∈ Icc 1 k, (W.filter (fun x => h x = t)).card
      ≤ ∑ _t ∈ Icc 1 k, a := sum_le_sum (fun t _ => hA _ (filter_subset _ _) (hfib t))
    _ = a * k := by rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel, mul_comm]

theorem three_preorders (V : Type) [Fintype V] (R : Fin 3 → V → V → Prop) (m : ℕ)
    (hrefl : ∀ j x, R j x x) (htrans : ∀ j x y z, R j x y → R j y z → R j x z)
    (hinc : ∀ x y, x ≠ y → ∃ j, ¬R j x y ∧ ¬R j y x) (hcard : m ^ 3 < Fintype.card V) :
    ∃ S : Finset V, m < S.card ∧ ∃ j : Fin 3, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬R j x y ∧ ¬R j y x := by
  classical
  by_contra hno
  push_neg at hno
  have hAc : ∀ (j : Fin 3) (A : Finset V), IsAc (R j) A → A.card ≤ m := by
    intro j A hA
    by_contra hlt
    push_neg at hlt
    obtain ⟨x, hx, y, hy, hxy, hR⟩ := hno A hlt j
    exact (hA x hx y hy hxy).2 (hR (hA x hx y hy hxy).1)
  let idx : V → ℕ := fun x => (Fintype.equivFin V x).val
  have hinj : Function.Injective idx := by
    intro x y hxy
    exact (Fintype.equivFin V).injective (Fin.ext hxy)
  have hC1 : ∃ C1 : Finset V, IsCh (R 0) C1 ∧ m ^ 2 < C1.card := by
    by_contra h1
    push_neg at h1
    have := mirsky (R 0) idx hinj (hrefl 0) (htrans 0) univ m (m ^ 2)
      (fun A _ hA => hAc 0 A hA) (fun C _ hC => h1 C hC)
    rw [card_univ] at this
    have e : m * m ^ 2 = m ^ 3 := by ring
    omega
  obtain ⟨C1, hC1ch, hC1card⟩ := hC1
  have hC2 : ∃ C2 ⊆ C1, IsCh (R 1) C2 ∧ m < C2.card := by
    by_contra h2
    push_neg at h2
    have := mirsky (R 1) idx hinj (hrefl 1) (htrans 1) C1 m m
      (fun A _ hA => hAc 1 A hA) (fun C hC hch => h2 C hC hch)
    have e : m * m = m ^ 2 := by ring
    omega
  obtain ⟨C2, hC2sub, hC2ch, hC2card⟩ := hC2
  have hanti : IsAc (R 2) C2 := by
    intro x hx y hy hxy
    obtain ⟨j, hj1, hj2⟩ := hinc x y hxy
    fin_cases j
    · exact absurd (hC1ch x (hC2sub hx) y (hC2sub hy) hxy) (by tauto)
    · exact absurd (hC2ch x hx y hy hxy) (by tauto)
    · exact ⟨hj1, hj2⟩
  have := hAc 2 C2 hanti
  omega

end OMAStepE651Mirsky

theorem OMA.solution : OMA.R_Erdos651_erdos_651_R1_H1_R1_H2_R1.H1 :=
  fun V _ R m hrefl htrans hinc hcard =>
    OMAStepE651Mirsky.three_preorders V R m hrefl htrans hinc hcard
