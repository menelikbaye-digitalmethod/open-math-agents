import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H1_R1

/-!
A prime larger than twice the interval length preserves equality of pair sums.
The two midpoint identities of a modular progression of length four therefore
lift to the interval. A decreasing progression can then be read in reverse.
-/

private theorem eq_of_small_cast {p x y : ℕ} (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]
    using congrArg ZMod.val h

private theorem four_terms {A : Finset ℕ} {w x y z : ℕ}
    (hw : w ∈ A) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hinc : w < x) (hmid₁ : w + y = x + x) (hmid₂ : x + z = y + y) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A := by
  refine ⟨w, x - w, by omega, ?_⟩
  intro i
  fin_cases i
  · simpa using hw
  · change w + 1 * (x - w) ∈ A
    simpa only [one_mul, show w + (x - w) = x by omega] using hx
  · change w + 2 * (x - w) ∈ A
    simpa only [show w + 2 * (x - w) = y by omega] using hy
  · change w + 3 * (x - w) ∈ A
    simpa only [show w + 3 * (x - w) = z by omega] using hz

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H1_R1.H1 := by
  classical
  intro N hN A hA hfree
  constructor
  · calc
      A.card ^ 4 = A.card ^ 2 * A.card ^ 2 := by ring
      _ ≤ _ := by
        have h := Finset.le_card_add_mul_addEnergy A A
        rw [Finset.addEnergy_eq_card_filter] at h
        exact h
  obtain ⟨p, hp, hlarge, hupper⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have small {x : ℕ} (hx : x ∈ A) : x < N := Finset.mem_range.mp (hA hx)
  refine ⟨p, hp, hlarge, by omega, Finset.card_image_iff.mpr ?_, ?_⟩
  · intro x hx y hy hxy
    exact eq_of_small_cast (by have := small hx; omega) (by have := small hy; omega) hxy
  rintro ⟨a, d, hd, hprog⟩
  have term (i : ℕ) (hi : i < 4) : ∃ x ∈ A, (x : ZMod p) = a + (i : ZMod p) * d :=
    Finset.mem_image.mp (hprog i hi)
  obtain ⟨w, hw, hw'⟩ := term 0 (by decide)
  obtain ⟨x, hx, hx'⟩ := term 1 (by decide)
  obtain ⟨y, hy, hy'⟩ := term 2 (by decide)
  obtain ⟨z, hz, hz'⟩ := term 3 (by decide)
  norm_num at hw' hx' hy' hz'
  have midpoint {u v t : ℕ} (hu : u ∈ A) (hv : v ∈ A) (ht : t ∈ A)
      (hm : (u : ZMod p) + t = v + v) : u + t = v + v := by
    have hu' := small hu
    have hv' := small hv
    have ht' := small ht
    apply eq_of_small_cast (p := p) (by omega) (by omega)
    simpa only [Nat.cast_add] using hm
  have hmid₁ := midpoint hw hx hy (by rw [hw', hx', hy']; ring)
  have hmid₂ := midpoint hx hy hz (by rw [hx', hy', hz']; ring)
  have hne : w ≠ x := by
    intro heq
    have he := congrArg (fun n : ℕ => (n : ZMod p)) heq
    change (w : ZMod p) = (x : ZMod p) at he
    rw [hw', hx'] at he
    exact hd (by simpa using he.symm)
  apply hfree
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact four_terms hw hx hy hz hlt hmid₁ hmid₂
  · exact four_terms hz hy hx hw (by omega) (by omega) (by omega)
