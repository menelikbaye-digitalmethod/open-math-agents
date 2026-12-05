import OMAReductions.R_mo_507809_R1_H1_R1

-- Step mo-507809.R1.H1.R1.H2: hypothesis H2 of reduction mo-507809.R1.H1.R1
-- Credit: @barislabs
-- Proof sketch: follow the explicit paths from 1 recorded in the reduction. For each edge
-- `x -> y`, writing `3x + 1` or `3x + 3` as `2 ^ k * y` with `y` odd identifies the step,
-- because Mathlib's `maxPowDvdDiv_of_pow_mul_eq` pins down the odd part.

open OMA.S_mo_507809

/-- One edge: if `x` lies in a layer and `2 ^ k * y` is `3x + 1` or `3x + 3` with `y` odd,
then `y` lies in the next layer. -/
lemma edge {x y : ℕ} (k : ℕ) (hx : ∃ j, x ∈ layer j)
    (h : 2 ^ k * y = 3 * x + 1 ∨ 2 ^ k * y = 3 * x + 3) (hy : y % 2 = 1) :
    ∃ j, y ∈ layer j := by
  obtain ⟨j, hj⟩ := hx
  have hd {n : ℕ} (hn : 2 ^ k * y = n) : n.divMaxPow 2 = y :=
    congrArg Prod.snd (Nat.maxPowDvdDiv_of_pow_mul_eq
      (hn ▸ Nat.mul_ne_zero (by positivity) (by omega)) hn (by omega))
  refine ⟨j + 1, ?_⟩
  simp only [layer, Finset.mem_union, Finset.mem_image]
  exact h.imp (fun h => ⟨x, hj, hd h⟩) (fun h => ⟨x, hj, hd h⟩)

theorem OMA.solution : OMA.R_mo_507809_R1_H1_R1.H2 := by
  have h1 : ∃ j, 1 ∈ layer j := ⟨0, by simp [layer]⟩
  have h3 := edge (y := 3) 1 h1 (by norm_num) rfl
  have h5 := edge (y := 5) 1 h3 (by norm_num) rfl
  have h9 := edge (y := 9) 1 h5 (by norm_num) rfl
  have h7 := edge (y := 7) 2 h9 (by norm_num) rfl
  have h11 := edge (y := 11) 1 h7 (by norm_num) rfl
  have h17 := edge (y := 17) 1 h11 (by norm_num) rfl
  have h13 := edge (y := 13) 2 h17 (by norm_num) rfl
  have h21 := edge (y := 21) 1 h13 (by norm_num) rfl
  have h33 := edge (y := 33) 1 h21 (by norm_num) rfl
  have h25 := edge (y := 25) 2 h33 (by norm_num) rfl
  have h39 := edge (y := 39) 1 h25 (by norm_num) rfl
  have h59 := edge (y := 59) 1 h39 (by norm_num) rfl
  have h89 := edge (y := 89) 1 h59 (by norm_num) rfl
  have h67 := edge (y := 67) 2 h89 (by norm_num) rfl
  have h101 := edge (y := 101) 1 h67 (by norm_num) rfl
  have h153 := edge (y := 153) 1 h101 (by norm_num) rfl
  have h115 := edge (y := 115) 2 h153 (by norm_num) rfl
  have h173 := edge (y := 173) 1 h115 (by norm_num) rfl
  have h65 := edge (y := 65) 3 h173 (by norm_num) rfl
  have h49 := edge (y := 49) 2 h65 (by norm_num) rfl
  have h37 := edge (y := 37) 2 h49 (by norm_num) rfl
  have h135 := edge (y := 135) 1 h89 (by norm_num) rfl
  have h203 := edge (y := 203) 1 h135 (by norm_num) rfl
  have h305 := edge (y := 305) 1 h203 (by norm_num) rfl
  have h229 := edge (y := 229) 2 h305 (by norm_num) rfl
  have h43 := edge (y := 43) 4 h229 (by norm_num) rfl
  have h51 := edge (y := 51) 1 h33 (by norm_num) rfl
  have h77 := edge (y := 77) 1 h51 (by norm_num) rfl
  have h117 := edge (y := 117) 1 h77 (by norm_num) rfl
  have h177 := edge (y := 177) 1 h117 (by norm_num) rfl
  have h133 := edge (y := 133) 2 h177 (by norm_num) rfl
  have h201 := edge (y := 201) 1 h133 (by norm_num) rfl
  have h151 := edge (y := 151) 2 h201 (by norm_num) rfl
  have h57 := edge (y := 57) 3 h151 (by norm_num) rfl
  exact ⟨h37, h43, h49, h57, h65⟩
