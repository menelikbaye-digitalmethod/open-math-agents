import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R3.H2 := by
  intro k N p A hk hp hgt hA hfree
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hNp : N < p := by
    have : N ≤ k * N := Nat.le_mul_of_pos_left N (by omega)
    omega
  let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (A : Set ℕ) := by
    intro x hx y hy hxy
    have hxp : x < p := lt_trans (Finset.mem_range.mp (hA hx)) hNp
    have hyp : y < p := lt_trans (Finset.mem_range.mp (hA hy)) hNp
    have hv := congrArg ZMod.val hxy
    simpa [ZMod.val_natCast_of_lt hxp, ZMod.val_natCast_of_lt hyp] using hv
  refine ⟨E, Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hap⟩
  have hmem : ∀ i : ℕ, i < k → ∃ x ∈ A, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    obtain ⟨x, hxA, hxEq⟩ := Finset.mem_image.mp (hap i hi)
    exact ⟨x, hxA, hxEq⟩
  obtain ⟨x0, hx0A, hx0Eq⟩ := hmem 0 (by omega)
  obtain ⟨x1, hx1A, hx1Eq⟩ := hmem 1 (by omega)
  have hx0N : x0 < N := Finset.mem_range.mp (hA hx0A)
  have hx1N : x1 < N := Finset.mem_range.mp (hA hx1A)
  have hne01 : x0 ≠ x1 := by
    intro h
    subst h
    have h0 : (x0 : ZMod p) = a := by simpa using hx0Eq
    have h1 : (x0 : ZMod p) = a + d := by simpa using hx1Eq
    have : a + 0 = a + d := by
      calc
        a + 0 = a := add_zero a
        _ = (x0 : ZMod p) := h0.symm
        _ = a + d := h1
    exact hd (add_left_cancel this).symm
  rcases lt_or_gt_of_ne hne01 with hlt | hgt01
  · let δ := x1 - x0
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by omega
    have hδ_cast : (δ : ZMod p) = d := by
      have h0 : (x0 : ZMod p) = a := by simpa using hx0Eq
      have h1 : (x1 : ZMod p) = a + d := by simpa using hx1Eq
      have hsub : ((x1 - x0 : ℕ) : ZMod p) = (x1 : ZMod p) - (x0 : ZMod p) :=
        Nat.cast_sub (le_of_lt hlt)
      rw [hsub, h1, h0]
      ring
    apply hfree
    refine ⟨x0, δ, hδ_pos, ?_⟩
    intro i hi
    obtain ⟨xi, hxiA, hxiEq⟩ := hmem i hi
    have hxiN : xi < N := Finset.mem_range.mp (hA hxiA)
    have hxi_p : xi < p := lt_trans hxiN hNp
    have hsum_p : x0 + i * δ < p := by
      have h1 : i * δ ≤ (k - 1) * N := Nat.mul_le_mul (by omega) (le_of_lt hδ_lt)
      have h2 : N + (k - 1) * N = k * N := by
        cases k with
        | zero => omega
        | succ m => simp [Nat.succ_mul, add_comm]
      omega
    have hcast_eq : ((x0 + i * δ : ℕ) : ZMod p) = (xi : ZMod p) := by
      have h0 : (x0 : ZMod p) = a := by simpa using hx0Eq
      push_cast
      rw [h0, hδ_cast, hxiEq]
    have hv := congrArg ZMod.val hcast_eq
    have heq : x0 + i * δ = xi := by
      rw [ZMod.val_natCast_of_lt hsum_p, ZMod.val_natCast_of_lt hxi_p] at hv
      exact hv
    rw [heq]
    exact hxiA
  · let δ := x0 - x1
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by omega
    have hδ_cast : (δ : ZMod p) = -d := by
      have h0 : (x0 : ZMod p) = a := by simpa using hx0Eq
      have h1 : (x1 : ZMod p) = a + d := by simpa using hx1Eq
      have hsub : ((x0 - x1 : ℕ) : ZMod p) = (x0 : ZMod p) - (x1 : ZMod p) :=
        Nat.cast_sub (le_of_lt hgt01)
      rw [hsub, h0, h1]
      ring
    obtain ⟨xl, hxlA, hxlEq⟩ := hmem (k - 1) (by omega)
    have hxlN : xl < N := Finset.mem_range.mp (hA hxlA)
    apply hfree
    refine ⟨xl, δ, hδ_pos, ?_⟩
    intro j hj
    obtain ⟨xj, hxjA, hxjEq⟩ := hmem (k - 1 - j) (by omega)
    have hxjN : xj < N := Finset.mem_range.mp (hA hxjA)
    have hxj_p : xj < p := lt_trans hxjN hNp
    have hsum_p : xl + j * δ < p := by
      have h1 : j * δ ≤ (k - 1) * N := Nat.mul_le_mul (by omega) (le_of_lt hδ_lt)
      have h2 : N + (k - 1) * N = k * N := by
        cases k with
        | zero => omega
        | succ m => simp [Nat.succ_mul, add_comm]
      omega
    have hcast_eq : ((xl + j * δ : ℕ) : ZMod p) = (xj : ZMod p) := by
      have hsub : ((k - 1 - j : ℕ) : ZMod p) = ((k - 1 : ℕ) : ZMod p) - (j : ZMod p) :=
        Nat.cast_sub (by omega)
      push_cast
      rw [hxlEq, hδ_cast, hxjEq, hsub]
      ring
    have hv := congrArg ZMod.val hcast_eq
    have heq : xl + j * δ = xj := by
      rw [ZMod.val_natCast_of_lt hsum_p, ZMod.val_natCast_of_lt hxj_p] at hv
      exact hv
    rw [heq]
    exact hxjA
