import OMAReductions.R_oeis_a319476_R1

/-! A quarter-turn of the two base-`n` digits gives the upper bound. The lower
bound splits into the first unresolved board size and the remaining sizes. -/

-- Credit: @parton69 (Codex, gpt-6).
-- Uses the A319476 statement by @julianibarz and the reduction by @SebasBlackburn.

namespace OMA.R_oeis_a319476_R1_H2_R1

open OMA.S_oeis_a319476

/-- Rotate the square grid while giving each rook a unique row and column. -/
private theorem rotated_grid_upper (n : ℕ) (hn : 0 < n) :
    a (n ^ 2) ≤ b (n - 1) - 1 := by
  let e : Fin n × Fin n ≃ Fin (n ^ 2) :=
    finProdFinEquiv.trans (finCongr (by rw [pow_two]))
  let rot : Fin n × Fin n ≃ Fin n × Fin n :=
    (Equiv.prodComm _ _).trans (Equiv.prodCongr Fin.revPerm (Equiv.refl _))
  let σ : Equiv.Perm (Fin (n ^ 2)) := e.symm.trans (rot.trans e)
  have column (p : Fin n × Fin n) : ((e p).val : ℤ) = p.2.val + (n : ℤ) * p.1.val := by
    change ((p.2.val + n * p.1.val : ℕ) : ℤ) = _
    push_cast
    rfl
  have row (p : Fin n × Fin n) : ((σ (e p)).val : ℤ) = p.1.val + (n : ℤ) * (n - 1 - p.2.val) := by
    change ((e (rot (e.symm (e p)))).val : ℤ) = _
    rw [e.symm_apply_apply, column]
    change (p.1.val : ℤ) + (n : ℤ) * ((Fin.rev p.2).val : ℤ) = _
    rw [Fin.val_rev, Int.natCast_sub (by have := p.2.isLt; omega)]
    push_cast
    ring
  let B := ((Finset.range ((n - 1) + 1) ×ˢ Finset.range ((n - 1) + 1)).image
    fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2)
  have zero_mem : 0 ∈ B := by
    refine Finset.mem_image.mpr ⟨(0, 0), ?_, by decide⟩
    simp
  have min_le : a (n ^ 2) ≤ (dists (n ^ 2) σ).card := by
    unfold a
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  apply min_le.trans
  have sub : dists (n ^ 2) σ ⊆ (B.erase 0).image (fun t : ℕ => ((n : ℤ) ^ 2 + 1) * (t : ℤ)) := by
    intro d hd
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hd
    have hne : i ≠ j := (Finset.mem_filter.mp hij).2
    let p := e.symm i
    let q := e.symm j
    have ep : e p = i := e.apply_symm_apply i
    have eq : e q = j := e.apply_symm_apply j
    have hpq : p ≠ q := by intro h; exact hne (ep.symm.trans (congrArg e h |>.trans eq))
    let x : ℤ := (p.1.val : ℤ) - q.1.val
    let y : ℤ := (p.2.val : ℤ) - q.2.val
    have xlt : x.natAbs < n := by
      dsimp [x]
      have hp := p.1.isLt
      have hq := q.1.isLt
      omega
    have ylt : y.natAbs < n := by
      dsimp [y]
      have hp := p.2.isLt
      have hq := q.2.isLt
      omega
    have hnonzero : x.natAbs ^ 2 + y.natAbs ^ 2 ≠ 0 := by
      intro h
      have hx : x = 0 := by
        have hs : x.natAbs ^ 2 = 0 := by omega
        simpa using hs
      have hy : y = 0 := by
        have hs : y.natAbs ^ 2 = 0 := by omega
        simpa using hs
      apply hpq
      exact Prod.ext (Fin.ext (by dsimp [x] at hx; omega)) (Fin.ext (by dsimp [y] at hy; omega))
    refine Finset.mem_image.mpr ⟨x.natAbs ^ 2 + y.natAbs ^ 2, Finset.mem_erase.mpr ⟨hnonzero, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨(x.natAbs, y.natAbs), by simp; omega, rfl⟩
    · rw [← ep, ← eq]
      change _ = (((e p).val : ℤ) - (e q).val) ^ 2 +
        (((σ (e p)).val : ℤ) - (σ (e q)).val) ^ 2
      rw [column, column, row, row]
      push_cast
      rw [sq_abs, sq_abs]
      dsimp [x, y]
      ring
  calc
    (dists (n ^ 2) σ).card ≤ ((B.erase 0).image (fun t : ℕ => ((n : ℤ) ^ 2 + 1) * (t : ℤ))).card := Finset.card_le_card sub
    _ ≤ (B.erase 0).card := Finset.card_image_le
    _ = b (n - 1) - 1 := Finset.card_erase_of_mem zero_mem

/-- The lower bound on the 9 by 9 board. -/
def H1 : Prop := 5 ≤ a 9

/-- The lower bound at square board sizes from 16 onward. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → b (n - 1) - 1 ≤ a (n ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a319476_R1.H2 := by
  intro h9 hlarge n hn
  apply le_antisymm (rotated_grid_upper n (by omega))
  by_cases h : n = 3
  · subst n
    have hb : b 2 - 1 = 5 := by decide
    change b 2 - 1 ≤ a 9
    rw [hb]
    exact h9
  · exact hlarge n (by omega)

end OMA.R_oeis_a319476_R1_H2_R1
