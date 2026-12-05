import OMAStatements.S_opg_hoand_reed_conjecture
import Mathlib

namespace OMA.R_opg_hoand_reed_conjecture_R1

open OMA.S_opg_hoand_reed_conjecture

private lemma exists_directed_cycle {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloopless : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, 1 ≤ outdegree G v) :
    ∃ (ℓ : ℕ) (c : Fin ℓ → V), IsDirectedCycle G c := by
  classical
  have hnext_ex : ∀ v : V, ∃ w : V, G.Adj v w := by
    intro v
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := hdeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  let next : V → V := fun v => Classical.choose (hnext_ex v)
  have hnext : ∀ v : V, G.Adj v (next v) := fun v => Classical.choose_spec (hnext_ex v)
  let v₀ : V := Classical.arbitrary V
  have hpig : ∃ i j : Fin (Fintype.card V + 1), i ≠ j ∧ next^[i.val] v₀ = next^[j.val] v₀ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) => next^[i.val] v₀)
      (by simp)
  have hex_per : ∃ m : ℕ, 0 < m ∧ ∃ x : V, next^[m] x = x := by
    obtain ⟨i, j, hij, heq⟩ := hpig
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j.val - i.val, Nat.sub_pos_of_lt hlt, next^[i.val] v₀, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), ← heq]
    · refine ⟨i.val - j.val, Nat.sub_pos_of_lt hlt, next^[j.val] v₀, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), heq]
  let ℓ := Nat.find hex_per
  have hℓ := Nat.find_spec hex_per
  rcases hℓ with ⟨hℓ_pos, y, hy⟩
  have hℓ_ge2 : 2 ≤ ℓ := by
    by_contra hlt
    have h1 : ℓ = 1 := by omega
    change next^[ℓ] y = y at hy
    rw [h1, Function.iterate_one] at hy
    have hnext_y := hnext y; rw [hy] at hnext_y; exact hloopless y hnext_y
  let c : Fin ℓ → V := fun m => next^[m.val] y
  refine ⟨ℓ, c, hℓ_ge2, ?_, ?_⟩
  · intro m₁ m₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hper : next^[m₂.val - m₁.val] (c m₁) = c m₁ := by
        dsimp only [c]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
        exact heq.symm
      have hmin := Nat.find_min hex_per (show m₂.val - m₁.val < ℓ by omega)
      exact hmin ⟨Nat.sub_pos_of_lt hlt, c m₁, hper⟩
    · have hper : next^[m₁.val - m₂.val] (c m₂) = c m₂ := by
        dsimp only [c]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
        exact heq
      have hmin := Nat.find_min hex_per (show m₁.val - m₂.val < ℓ by omega)
      exact hmin ⟨Nat.sub_pos_of_lt hlt, c m₂, hper⟩
  · intro m
    have hrot : (finRotate ℓ m).val = (m.val + 1) % ℓ := by
      rw [finRotate_apply, Fin.val_add]
      simp [Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
    dsimp only [c]
    rw [hrot]
    by_cases hm : m.val + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hm, Function.iterate_succ_apply']
      exact hnext (next^[m.val] y)
    · have hm_eq : m.val + 1 = ℓ := by omega
      have hy' : next^[m.val + 1] y = y := by rw [hm_eq]; exact hy
      conv_rhs => rw [hm_eq, Nat.mod_self, Function.iterate_zero_apply, ← hy',
        Function.iterate_succ_apply']
      exact hnext (next^[m.val] y)

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) → (∀ v, 2 ≤ outdegree G v) →
    ∃ (len : Fin 2 → ℕ) (C : (j : Fin 2) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin 2, (Set.range (C j) ∩ ⋃ (i : Fin 2) (_ : i < j), Set.range (C i)).ncard ≤ 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 3 ≤ k → (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_opg_hoand_reed_conjecture.main := by
  intro h1 h2 V _ _ G _ k hloopless hdeg
  rcases k with _ | _ | _ | k
  · exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  · obtain ⟨ℓ, c, hc⟩ := exists_directed_cycle G hloopless hdeg
    refine ⟨fun _ => ℓ, fun _ => c, fun _ => hc, fun j => ?_⟩
    have hemp : (Set.range c ∩ ⋃ (i : Fin 1) (_ : i < j), Set.range c) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_and,
        not_exists]
      intro _ i hi _
      exact absurd (Fin.lt_def.mp hi) (by omega)
    rw [hemp, Set.ncard_empty]
    norm_num
  · exact h1 V G hloopless hdeg
  · exact h2 V G (k + 3) (by omega) hloopless hdeg

end OMA.R_opg_hoand_reed_conjecture_R1
