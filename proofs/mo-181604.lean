import OMAStatements.S_mo_181604
import Mathlib

/-! Given colours in `{0, …, C-1}` at distance at least `k` along edges, the quotients `c v / k`
lie in `{0, …, (C-1)/k}` and differ along edges (equal quotients force distance `< k`).
Conversely, a proper colouring `j` with `(C-1)/k + 1` colours gives `j v · k ≤ C - 1`, and distinct
colours become multiples of `k` at distance at least `k`. -/

theorem OMA.solution : type_of% @OMA.S_mo_181604.main := by
  intro V G C k hC hk
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v).val / k, ?_⟩) ?_⟩
    · have h1 : (c v).val ≤ C - 1 := by have := (c v).isLt; omega
      have := Nat.div_le_div_right (c := k) h1
      omega
    · intro u v huv heq
      have hd := hc u v huv
      have hq : (c u).val / k = (c v).val / k := by
        simpa using congrArg Fin.val heq
      have hu := Nat.div_add_mod (c u).val k
      have hv := Nat.div_add_mod (c v).val k
      have hru := Nat.mod_lt (c u).val hk
      have hrv := Nat.mod_lt (c v).val hk
      rw [hq] at hu
      unfold Nat.dist at hd
      omega
  · rintro ⟨col⟩
    refine ⟨fun v => ⟨(col v).val * k, ?_⟩, ?_⟩
    · have h1 : (col v).val ≤ (C - 1) / k := by have := (col v).isLt; omega
      have h2 : (col v).val * k ≤ (C - 1) / k * k := Nat.mul_le_mul_right k h1
      have h3 : (C - 1) / k * k ≤ C - 1 := Nat.div_mul_le_self (C - 1) k
      omega
    · intro u v huv
      have hne : (col u).val ≠ (col v).val := fun h => col.valid huv (Fin.ext h)
      simp only
      rw [Nat.dist_mul_right]
      have : 1 ≤ Nat.dist (col u).val (col v).val := Nat.dist_pos_of_ne hne
      nlinarith
