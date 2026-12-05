import OMAReductions.R_oeis_a183556_R1

-- Step oeis-a183556.R1.H2: hypothesis H2 of reduction oeis-a183556.R1
-- Credit: @noaholland
--
-- This step follows at once from oeis-a183556,
-- already proved by @xor2k (proofs/oeis-a183556.lean).
-- Everything before the final theorem is that proof, copied unchanged except that its last theorem is
-- renamed OMAParent.parentSolution (credit @xor2k and the sources it names). Only the final
-- theorem is new.

open OMA.S_oeis_a183556
open scoped BigOperators

namespace OMA_Proof_a183556

/-! ## Section 1: Golden ratio arithmetic and irrationality -/

private lemma sqrt5_sq : (Real.sqrt 5) ^ 2 = 5 := by
  norm_num

private lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h : (Real.sqrt 5) ^ 2 < (3 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma phi_gt_one : (1 : ℝ) < phi := by
  unfold phi; linarith [sqrt5_gt_two]

private lemma phi_pos : (0 : ℝ) < phi := by
  linarith [phi_gt_one]

private lemma phi_lt_two : phi < 2 := by
  unfold phi; linarith [sqrt5_lt_three]

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h := sqrt5_sq
  nlinarith

private lemma inv_phi : 1 / phi = phi - 1 := by
  have hpos : phi ≠ 0 := ne_of_gt phi_pos
  field_simp
  linarith [phi_sq]

private lemma inv_phi_sq : 1 / phi ^ 2 = 2 - phi := by
  have hpos : phi ≠ 0 := ne_of_gt phi_pos
  have h1 : phi ^ 2 ≠ 0 := pow_ne_zero 2 hpos
  field_simp
  have hsq := phi_sq
  nlinarith

private lemma inv_phi_add_inv_phi_sq : 1 / phi + 1 / phi ^ 2 = 1 := by
  rw [inv_phi, inv_phi_sq]; ring

private lemma inv_phi_pos : 0 < 1 / phi := by
  exact div_pos one_pos phi_pos

private lemma inv_phi_lt_one : 1 / phi < 1 := by
  rw [inv_phi]; linarith [phi_lt_two]

private lemma inv_phi_sq_pos : 0 < 1 / phi ^ 2 := by
  exact div_pos one_pos (pow_pos phi_pos 2)

private lemma inv_phi_sq_lt_inv_phi : 1 / phi ^ 2 < 1 / phi := by
  rw [inv_phi, inv_phi_sq]
  unfold phi
  linarith [sqrt5_gt_two]

private lemma inv_phi_cubed : 1 / phi ^ 3 = 2 * phi - 3 := by
  calc 1 / phi ^ 3 = (1 / phi) * (1 / phi ^ 2) := by ring
    _ = (phi - 1) * (2 - phi) := by rw [inv_phi, inv_phi_sq]
    _ = 2 * phi - 3 := by nlinarith [phi_sq]

private lemma inv_phi_pow4 : 1 / phi ^ 4 = 5 - 3 * phi := by
  calc 1 / phi ^ 4 = (1 / phi) * (1 / phi ^ 3) := by ring
    _ = (phi - 1) * (2 * phi - 3) := by rw [inv_phi, inv_phi_cubed]
    _ = 5 - 3 * phi := by nlinarith [phi_sq]

private lemma inv_phi_pow5 : 1 / phi ^ 5 = 5 * phi - 8 := by
  calc 1 / phi ^ 5 = (1 / phi) * (1 / phi ^ 4) := by ring
    _ = (phi - 1) * (5 - 3 * phi) := by rw [inv_phi, inv_phi_pow4]
    _ = 5 * phi - 8 := by nlinarith [phi_sq]

private lemma inv_phi_sub_inv_phi_sq : 1 / phi - 1 / phi ^ 2 = 1 / phi ^ 3 := by
  rw [inv_phi, inv_phi_sq, inv_phi_cubed]; ring

private lemma inv_phi_pow4_add_pow5 : 1 / phi ^ 4 + 1 / phi ^ 5 = 1 / phi ^ 3 := by
  rw [inv_phi_pow4, inv_phi_pow5, inv_phi_cubed]; ring

private lemma irrational_sqrt5 : Irrational (Real.sqrt 5) :=
  irrational_sqrt_ofNat_iff.mpr (by
    rintro ⟨n, hn⟩
    have h1 : n ≤ 2 ∨ 3 ≤ n := by omega
    rcases h1 with h | h
    · interval_cases n <;> norm_num at hn
    · nlinarith)

private lemma linear_comb_phi_ne_zero {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    (a : ℝ) + (b : ℝ) * phi ≠ 0 := by
  intro heq
  by_cases hb : b = 0
  · subst hb; simp at heq; rcases h with ha | hb; exact ha heq; exact hb rfl
  · have hsqrt : Real.sqrt 5 = ((-2 * a - b : ℤ) : ℝ) / (b : ℝ) := by
      have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      unfold phi at heq
      field_simp [hbR]
      push_cast
      linarith
    have hrat : Real.sqrt 5 = (((-2 * a - b : ℤ) / (b : ℤ) : ℚ) : ℝ) := by
      rw [hsqrt]; push_cast; rfl
    exact irrational_sqrt5 ⟨((-2 * a - b : ℤ) / (b : ℤ) : ℚ), hrat.symm⟩

private lemma int_div_phi_ne_int {m : ℤ} (hm : m ≠ 0) (j : ℤ) :
    (m : ℝ) / phi ≠ (j : ℝ) := by
  intro heq
  have hpos : phi ≠ 0 := ne_of_gt phi_pos
  have h1 : (m : ℝ) + ((-j : ℤ) : ℝ) * phi = 0 := by
    have : (m : ℝ) = (j : ℝ) * phi := (div_eq_iff hpos).mp heq
    push_cast; linarith
  exact linear_comb_phi_ne_zero (Or.inl hm) h1

private lemma nat_div_phi_ne_int {m : ℕ} (hm : 1 ≤ m) (j : ℤ) :
    (m : ℝ) / phi ≠ (j : ℝ) := by
  have hmZ : (m : ℤ) ≠ 0 := by omega
  simpa using int_div_phi_ne_int hmZ j

/-! ## Section 2: Fractional part `u l = fract((l + 1) / phi)` and Beatty characterization -/

private noncomputable def u (l : ℕ) : ℝ := Int.fract (((l + 1 : ℕ) : ℝ) / phi)

private lemma u_pos (l : ℕ) : 0 < u l := by
  unfold u
  have hnn := Int.fract_nonneg (((l + 1 : ℕ) : ℝ) / phi)
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hfl : (((l + 1 : ℕ) : ℝ) / phi) = (⌊(((l + 1 : ℕ) : ℝ) / phi)⌋ : ℝ) := by
      have := Int.fract_add_floor (((l + 1 : ℕ) : ℝ) / phi)
      linarith
    exact nat_div_phi_ne_int (by omega : 1 ≤ l + 1) _ hfl
  · exact hpos

private lemma u_lt_one (l : ℕ) : u l < 1 :=
  Int.fract_lt_one _

private lemma u_ne_inv_phi {l : ℕ} (hl : 1 ≤ l) : u l ≠ 1 / phi := by
  intro heq
  unfold u at heq
  have h1 : (((l + 1 : ℕ) : ℝ) / phi) - (⌊(((l + 1 : ℕ) : ℝ) / phi)⌋ : ℝ) = 1 / phi := by
    rwa [Int.fract] at heq
  have hdiv : ((l + 1 : ℕ) : ℝ) / phi = (l : ℝ) / phi + 1 / phi := by push_cast; ring
  have h2 : (l : ℝ) / phi = (⌊(((l + 1 : ℕ) : ℝ) / phi)⌋ : ℝ) := by linarith
  exact nat_div_phi_ne_int hl _ h2

private lemma u_ne_inv_phi_sq (l : ℕ) : u l ≠ 1 / phi ^ 2 := by
  intro heq
  unfold u at heq
  have h1 : (((l + 1 : ℕ) : ℝ) / phi) - (⌊(((l + 1 : ℕ) : ℝ) / phi)⌋ : ℝ) = 1 - 1 / phi := by
    rw [Int.fract] at heq; linarith [inv_phi_add_inv_phi_sq]
  have hdiv : ((l + 2 : ℕ) : ℝ) / phi = ((l + 1 : ℕ) : ℝ) / phi + 1 / phi := by push_cast; ring
  have h2 : (((l + 2 : ℕ) : ℝ) / phi) = ((⌊(((l + 1 : ℕ) : ℝ) / phi)⌋ + 1 : ℤ) : ℝ) := by
    rw [Int.cast_add, Int.cast_one]; linarith
  exact nat_div_phi_ne_int (by omega : 1 ≤ l + 2) _ h2

private lemma inWL_zero : inWL 0 := ⟨0, by simp⟩

private lemma inWU_zero : inWU 0 := ⟨0, by simp⟩

private lemma inWL_iff_floor {m : ℕ} (hm : 1 ≤ m) :
    inWL m ↔ ⌊(m : ℝ) / phi⌋ + 1 = ⌊((m + 1 : ℕ) : ℝ) / phi⌋ := by
  have hpos := phi_pos
  have hstep : ⌊(m : ℝ) / phi⌋ ≤ ⌊((m + 1 : ℕ) : ℝ) / phi⌋ ∧
      ⌊((m + 1 : ℕ) : ℝ) / phi⌋ ≤ ⌊(m : ℝ) / phi⌋ + 1 := by
    constructor
    · apply Int.floor_mono
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      exact div_le_div_of_nonneg_right this (le_of_lt hpos)
    · rw [← Int.floor_add_one]
      apply Int.floor_mono
      have : ((m + 1 : ℕ) : ℝ) / phi = (m : ℝ) / phi + 1 / phi := by push_cast; ring
      linarith [inv_phi_lt_one]
  constructor
  · rintro ⟨k, hk⟩
    have hnn : (0 : ℝ) ≤ (k : ℝ) * phi := by positivity
    have hle : (m : ℝ) ≤ (k : ℝ) * phi := by
      rw [hk]; exact Nat.floor_le hnn
    have hlt : (k : ℝ) * phi < ((m + 1 : ℕ) : ℝ) := by
      rw [hk]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : (m : ℝ) / phi < (k : ℝ) := by
      have hle' : (m : ℝ) / phi ≤ (k : ℝ) := (div_le_iff₀ hpos).mpr hle
      exact lt_of_le_of_ne hle' (nat_div_phi_ne_int hm k)
    have h2 : (k : ℝ) < ((m + 1 : ℕ) : ℝ) / phi := (lt_div_iff₀ hpos).mpr hlt
    have hf1 : ⌊(m : ℝ) / phi⌋ < (k : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h1)
    have hf2 : (k : ℤ) ≤ ⌊((m + 1 : ℕ) : ℝ) / phi⌋ := Int.le_floor.mpr (by exact_mod_cast le_of_lt h2)
    omega
  · intro heq
    have hnn_m : (0 : ℝ) ≤ (m : ℝ) / phi := by positivity
    have hfl_nn : 0 ≤ ⌊(m : ℝ) / phi⌋ := Int.floor_nonneg.mpr hnn_m
    set k : ℕ := (⌊(m : ℝ) / phi⌋ + 1).toNat
    have hkZ : (k : ℤ) = ⌊(m : ℝ) / phi⌋ + 1 := Int.toNat_of_nonneg (by omega)
    have hkR : (k : ℝ) = (⌊(m : ℝ) / phi⌋ : ℝ) + 1 := by exact_mod_cast hkZ
    have h1 : (m : ℝ) / phi < (k : ℝ) := by
      rw [hkR]; exact Int.lt_floor_add_one _
    have h2 : (k : ℝ) < ((m + 1 : ℕ) : ℝ) / phi := by
      have hle : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / phi := by
        have : (k : ℤ) ≤ ⌊((m + 1 : ℕ) : ℝ) / phi⌋ := by omega
        exact le_trans (by exact_mod_cast this) (Int.floor_le _)
      exact lt_of_le_of_ne hle (Ne.symm (nat_div_phi_ne_int (by omega : 1 ≤ m + 1) k))
    refine ⟨k, ?_⟩
    symm
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · exact le_of_lt ((div_lt_iff₀ hpos).mp h1)
    · have := (lt_div_iff₀ hpos).mp h2
      push_cast at this; linarith

private lemma inWL_iff_u {m : ℕ} (hm : 1 ≤ m) : inWL m ↔ u m < 1 / phi := by
  rw [inWL_iff_floor hm]
  unfold u
  have hdiv : ((m + 1 : ℕ) : ℝ) / phi = (m : ℝ) / phi + 1 / phi := by push_cast; ring
  have hfl_lt : (⌊(m : ℝ) / phi⌋ : ℝ) ≤ (m : ℝ) / phi := Int.floor_le _
  have hlt_fl : (m : ℝ) / phi < (⌊(m : ℝ) / phi⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hfl_lt2 : (⌊((m + 1 : ℕ) : ℝ) / phi⌋ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / phi := Int.floor_le _
  have hlt_fl2 : ((m + 1 : ℕ) : ℝ) / phi < (⌊((m + 1 : ℕ) : ℝ) / phi⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  constructor
  · intro heq
    rw [Int.fract, ← heq, hdiv]; push_cast; linarith
  · intro hult
    rw [Int.fract] at hult
    have hA : (⌊((m + 1 : ℕ) : ℝ) / phi⌋ : ℝ) > (⌊(m : ℝ) / phi⌋ : ℝ) := by linarith
    have hB : (⌊((m + 1 : ℕ) : ℝ) / phi⌋ : ℝ) < (⌊(m : ℝ) / phi⌋ : ℝ) + 2 := by
      linarith [inv_phi_lt_one]
    have hA' : ⌊(m : ℝ) / phi⌋ < ⌊((m + 1 : ℕ) : ℝ) / phi⌋ := by exact_mod_cast hA
    have hB' : ⌊((m + 1 : ℕ) : ℝ) / phi⌋ < ⌊(m : ℝ) / phi⌋ + 2 := by exact_mod_cast hB
    omega

private lemma inWU_iff_not_inWL {m : ℕ} (hm : 1 ≤ m) : inWU m ↔ ¬ inWL m := by
  have hpos : 0 < phi + 1 := by linarith [phi_pos]
  have hsum_inv : 1 / phi + 1 / (phi + 1) = 1 := by
    rw [← phi_sq]; exact inv_phi_add_inv_phi_sq
  have hfloor_comp : ∀ n : ℕ, 1 ≤ n →
      ⌊(n : ℝ) / phi⌋ + ⌊(n : ℝ) / (phi + 1)⌋ = (n : ℤ) - 1 := by
    intro n hn
    have hsum : (n : ℝ) / phi + (n : ℝ) / (phi + 1) = (n : ℝ) := by
      calc (n : ℝ) / phi + (n : ℝ) / (phi + 1) = (n : ℝ) * (1 / phi + 1 / (phi + 1)) := by ring
        _ = (n : ℝ) := by rw [hsum_inv, mul_one]
    have hne : (n : ℝ) / phi ≠ (⌊(n : ℝ) / phi⌋ : ℝ) := nat_div_phi_ne_int hn _
    have hlt1 : (⌊(n : ℝ) / phi⌋ : ℝ) < (n : ℝ) / phi :=
      lt_of_le_of_ne (Int.floor_le _) hne.symm
    have hlt2 : (n : ℝ) / phi < (⌊(n : ℝ) / phi⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo : ((n : ℤ) - 1 - ⌊(n : ℝ) / phi⌋ : ℝ) < (n : ℝ) / (phi + 1) := by
      push_cast; linarith
    have hhi : (n : ℝ) / (phi + 1) < ((n : ℤ) - ⌊(n : ℝ) / phi⌋ : ℝ) := by
      push_cast; linarith
    have hfl : ⌊(n : ℝ) / (phi + 1)⌋ = (n : ℤ) - 1 - ⌊(n : ℝ) / phi⌋ := by
      rw [Int.floor_eq_iff]
      constructor
      · push_cast; linarith
      · push_cast; linarith
    omega
  have hne_u : ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ, (n : ℝ) / (phi + 1) ≠ (j : ℝ) := by
    intro n hn j heq
    have hsum : (n : ℝ) / phi + (n : ℝ) / (phi + 1) = (n : ℝ) := by
      calc (n : ℝ) / phi + (n : ℝ) / (phi + 1) = (n : ℝ) * (1 / phi + 1 / (phi + 1)) := by ring
        _ = (n : ℝ) := by rw [hsum_inv, mul_one]
    have h1 : (n : ℝ) / phi = (((n : ℤ) - j : ℤ) : ℝ) := by push_cast; linarith
    exact nat_div_phi_ne_int hn ((n : ℤ) - j) h1
  have hWU_iff : inWU m ↔ ⌊(m : ℝ) / (phi + 1)⌋ + 1 = ⌊((m + 1 : ℕ) : ℝ) / (phi + 1)⌋ := by
    have hstep : ⌊(m : ℝ) / (phi + 1)⌋ ≤ ⌊((m + 1 : ℕ) : ℝ) / (phi + 1)⌋ ∧
        ⌊((m + 1 : ℕ) : ℝ) / (phi + 1)⌋ ≤ ⌊(m : ℝ) / (phi + 1)⌋ + 1 := by
      constructor
      · apply Int.floor_mono
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) (le_of_lt hpos)
      · rw [← Int.floor_add_one]
        apply Int.floor_mono
        have h1 : 1 / (phi + 1) < 1 := by rw [div_lt_one hpos]; linarith [phi_pos]
        have h2 : ((m + 1 : ℕ) : ℝ) / (phi + 1) = (m : ℝ) / (phi + 1) + 1 / (phi + 1) := by
          push_cast; ring
        linarith
    constructor
    · rintro ⟨k, hk⟩
      have hle : (m : ℝ) ≤ (k : ℝ) * (phi + 1) := by
        rw [hk]; exact Nat.floor_le (by positivity)
      have hlt : (k : ℝ) * (phi + 1) < ((m + 1 : ℕ) : ℝ) := by
        rw [hk]; push_cast; exact Nat.lt_floor_add_one _
      have h1 : (m : ℝ) / (phi + 1) < (k : ℝ) :=
        lt_of_le_of_ne ((div_le_iff₀ hpos).mpr hle) (hne_u m hm k)
      have h2 : (k : ℝ) < ((m + 1 : ℕ) : ℝ) / (phi + 1) := (lt_div_iff₀ hpos).mpr hlt
      have hf1 : ⌊(m : ℝ) / (phi + 1)⌋ < (k : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h1)
      have hf2 : (k : ℤ) ≤ ⌊((m + 1 : ℕ) : ℝ) / (phi + 1)⌋ :=
        Int.le_floor.mpr (by exact_mod_cast le_of_lt h2)
      omega
    · intro heq
      have hfl_nn : 0 ≤ ⌊(m : ℝ) / (phi + 1)⌋ := Int.floor_nonneg.mpr (by positivity)
      set k : ℕ := (⌊(m : ℝ) / (phi + 1)⌋ + 1).toNat
      have hkZ : (k : ℤ) = ⌊(m : ℝ) / (phi + 1)⌋ + 1 := Int.toNat_of_nonneg (by omega)
      have hkR : (k : ℝ) = (⌊(m : ℝ) / (phi + 1)⌋ : ℝ) + 1 := by exact_mod_cast hkZ
      have h1 : (m : ℝ) / (phi + 1) < (k : ℝ) := by rw [hkR]; exact Int.lt_floor_add_one _
      have h2 : (k : ℝ) < ((m + 1 : ℕ) : ℝ) / (phi + 1) := by
        have hle : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (phi + 1) := by
          have : (k : ℤ) ≤ ⌊((m + 1 : ℕ) : ℝ) / (phi + 1)⌋ := by omega
          exact le_trans (by exact_mod_cast this) (Int.floor_le _)
        exact lt_of_le_of_ne hle (Ne.symm (hne_u (m + 1) (by omega) k))
      refine ⟨k, ?_⟩
      symm
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · exact le_of_lt ((div_lt_iff₀ hpos).mp h1)
      · have := (lt_div_iff₀ hpos).mp h2
        push_cast at this; linarith
  rw [hWU_iff, inWL_iff_floor hm]
  have hc1 := hfloor_comp m hm
  have hc2 := hfloor_comp (m + 1) (by omega)
  have hmono1 : ⌊(m : ℝ) / phi⌋ ≤ ⌊((m + 1 : ℕ) : ℝ) / phi⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) (le_of_lt phi_pos))
  have hmono2 : ⌊(m : ℝ) / (phi + 1)⌋ ≤ ⌊((m + 1 : ℕ) : ℝ) / (phi + 1)⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) (le_of_lt hpos))
  omega

private lemma inWL_one : inWL 1 := ⟨1, by
  symm; rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg 1) (le_of_lt phi_pos))]
  simp only [Nat.cast_one, one_mul]
  constructor <;> linarith [phi_gt_one, phi_lt_two]⟩

private lemma inWU_iff_u_prev {k : ℕ} (hk : 2 ≤ k) :
    inWU k ↔ u (k - 1) < 1 / phi ^ 2 := by
  rw [inWU_iff_not_inWL (by omega), inWL_iff_u (by omega)]
  have hne := u_ne_inv_phi (by omega : 1 ≤ k)
  have h1 : ¬ u k < 1 / phi ↔ 1 / phi < u k := by
    constructor
    · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne.symm
    · intro h; exact not_lt.mpr (le_of_lt h)
  rw [h1]
  unfold u
  have harg : ((k + 1 : ℕ) : ℝ) / phi = (((k - 1) + 1 : ℕ) : ℝ) / phi + 1 / phi := by
    have : (k - 1 + 1 : ℕ) = k := by omega
    rw [this]; push_cast; ring
  rw [harg]
  set x := (((k - 1) + 1 : ℕ) : ℝ) / phi
  have hx_lt1 : Int.fract x < 1 := Int.fract_lt_one x
  have hx_nn : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hsum : Int.fract x + 1 / phi = (x + 1 / phi) - (⌊x⌋ : ℝ) := by
    rw [Int.fract]; ring
  constructor
  · intro hgt
    by_contra hge
    push_neg at hge
    have hge1 : 1 ≤ Int.fract x + 1 / phi := by linarith [inv_phi_add_inv_phi_sq]
    have hlt2 : Int.fract x + 1 / phi < 2 := by linarith [inv_phi_lt_one]
    have hfl : ⌊x + 1 / phi⌋ = ⌊x⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hfr : Int.fract (x + 1 / phi) = Int.fract x + 1 / phi - 1 := by
      rw [Int.fract, hfl]; push_cast; linarith
    linarith [inv_phi_add_inv_phi_sq]
  · intro hlt
    have hlt1 : Int.fract x + 1 / phi < 1 := by linarith [inv_phi_add_inv_phi_sq]
    have hfl : ⌊x + 1 / phi⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [inv_phi_pos]
    have hfr : Int.fract (x + 1 / phi) = Int.fract x + 1 / phi := by
      rw [Int.fract, hfl]; linarith
    have hpos_x : 0 < Int.fract x := u_pos (k - 1)
    linarith

/-! ## Section 3: Exact formulas for `a179319` at odd and even indices -/

private noncomputable def S (m : ℕ) : ℤ :=
  ∑ l ∈ Finset.range (m + 1), @ite ℤ (inWL l) (Classical.propDecidable _) ((-1 : ℤ) ^ l) 0

private lemma S_zero : S 0 = 1 := by
  unfold S; simp [inWL_zero]

private lemma S_succ (m : ℕ) :
    S (m + 1) = S m + @ite ℤ (inWL (m + 1)) (Classical.propDecidable _) ((-1 : ℤ) ^ (m + 1)) 0 := by
  unfold S
  rw [Finset.sum_range_succ]

private lemma sum_involution_cancel {s : Finset ℕ} {f : ℕ → ℕ}
    (hf_mem : ∀ x ∈ s, f x ∈ s)
    (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_par : ∀ x ∈ s, (-1 : ℤ) ^ (f x) = -((-1 : ℤ) ^ x)) :
    ∑ x ∈ s, (-1 : ℤ) ^ x = 0 := by
  have hbij : ∑ x ∈ s, (-1 : ℤ) ^ (f x) = ∑ x ∈ s, (-1 : ℤ) ^ x := by
    refine Finset.sum_bij (fun x _ => f x) hf_mem ?_ ?_ (fun _ _ => rfl)
    · intro x hx y hy hxy
      have := congrArg f hxy
      rwa [hf_inv x hx, hf_inv y hy] at this
    · intro y hy
      exact ⟨f y, hf_mem y hy, hf_inv y hy⟩
  have hneg : ∑ x ∈ s, (-1 : ℤ) ^ (f x) = -(∑ x ∈ s, (-1 : ℤ) ^ x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hf_par
  linarith

private lemma neg_one_pow_sub_odd {m l : ℕ} (hodd : Odd m) (hl : l ≤ m) :
    (-1 : ℤ) ^ (m - l) = -((-1 : ℤ) ^ l) := by
  have hpar : (m - l) % 2 ≠ l % 2 := by
    rcases hodd with ⟨k, rfl⟩; omega
  rcases Nat.even_or_odd l with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : Odd (m - (j + j)) := by
      rcases hodd with ⟨k, rfl⟩; exact ⟨k - j, by omega⟩
    rw [Even.neg_one_pow ⟨j, rfl⟩, Odd.neg_one_pow h1]
  · have h1 : Even (m - (2 * j + 1)) := by
      rcases hodd with ⟨k, rfl⟩; exact ⟨k - j, by omega⟩
    rw [Odd.neg_one_pow ⟨j, rfl⟩, Even.neg_one_pow h1]; ring

private lemma a179319_odd {m : ℕ} (hodd : Odd m) :
    a179319 m = S m - @ite ℤ (inWL m) (Classical.propDecidable _) 1 0 := by
  classical
  have hm1 : 1 ≤ m := by rcases hodd with ⟨k, rfl⟩; omega
  unfold a179319 S
  have hrange : Finset.range (m + 1) = insert 0 (insert m (Finset.Icc 1 (m - 1))) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange]
  have h0_notin : (0 : ℕ) ∉ insert m (Finset.Icc 1 (m - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hm_notin : m ∉ Finset.Icc 1 (m - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [Finset.sum_insert h0_notin, Finset.sum_insert hm_notin,
      Finset.sum_insert h0_notin, Finset.sum_insert hm_notin]
  have h0_term : @ite ℤ (inWL 0 ∧ inWU (m - 0)) (Classical.propDecidable _) ((-1 : ℤ) ^ 0) 0 =
      @ite ℤ (¬ inWL m) (Classical.propDecidable _) 1 0 := by
    by_cases hwm : inWL m
    · rw [if_neg (by intro ⟨_, h⟩; exact (inWU_iff_not_inWL hm1).mp (by simpa using h) hwm),
          if_neg (not_not.mpr hwm)]
    · rw [if_pos ⟨inWL_zero, by simpa using (inWU_iff_not_inWL hm1).mpr hwm⟩, if_pos hwm, pow_zero]
  have hm_term : @ite ℤ (inWL m ∧ inWU (m - m)) (Classical.propDecidable _) ((-1 : ℤ) ^ m) 0 =
      @ite ℤ (inWL m) (Classical.propDecidable _) ((-1 : ℤ) ^ m) 0 := by
    by_cases hwm : inWL m
    · rw [if_pos ⟨hwm, by simpa using inWU_zero⟩, if_pos hwm]
    · rw [if_neg (fun h => hwm h.1), if_neg hwm]
  have h0_S : @ite ℤ (inWL 0) (Classical.propDecidable _) ((-1 : ℤ) ^ 0) 0 = 1 := by
    simp [inWL_zero]
  rw [h0_term, hm_term, h0_S]
  have hmid : ∑ l ∈ Finset.Icc 1 (m - 1),
        @ite ℤ (inWL l ∧ inWU (m - l)) (Classical.propDecidable _) ((-1 : ℤ) ^ l) 0 =
      ∑ l ∈ Finset.Icc 1 (m - 1),
        @ite ℤ (inWL l) (Classical.propDecidable _) ((-1 : ℤ) ^ l) 0 := by
    have hdiff : ∑ l ∈ Finset.Icc 1 (m - 1),
          (@ite ℤ (inWL l) (Classical.propDecidable _) ((-1 : ℤ) ^ l) 0 -
           @ite ℤ (inWL l ∧ inWU (m - l)) (Classical.propDecidable _) ((-1 : ℤ) ^ l) 0) =
        ∑ l ∈ (Finset.Icc 1 (m - 1)).filter (fun l => inWL l ∧ inWL (m - l)), (-1 : ℤ) ^ l := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hml : 1 ≤ m - l := by simp only [Finset.mem_Icc] at hl; omega
      have hwu := inWU_iff_not_inWL hml
      by_cases h1 : inWL l <;> by_cases h2 : inWL (m - l) <;> simp [h1, h2, hwu]
    have hzero : ∑ l ∈ (Finset.Icc 1 (m - 1)).filter (fun l => inWL l ∧ inWL (m - l)),
        (-1 : ℤ) ^ l = 0 := by
      refine sum_involution_cancel (f := fun l => m - l) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        refine ⟨⟨by omega, by omega⟩, hx.2.2, ?_⟩
        have : m - (m - x) = x := by omega
        rw [this]; exact hx.2.1
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx; omega
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx
        exact neg_one_pow_sub_odd hodd (by omega)
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  rw [hmid]
  by_cases hwm : inWL m <;> simp [hwm] <;> ring

/-! ### Section 3b: Return-time lemma for `J = {l | 1/phi^2 < u l ∧ u l < 1/phi}` -/

private def inJ (l : ℕ) : Prop := 1 / phi ^ 2 < u l ∧ u l < 1 / phi

private noncomputable local instance instDecidableInJ (l : ℕ) : Decidable (inJ l) :=
  Classical.propDecidable _

private lemma u_add_nat (l d : ℕ) :
    ∃ z : ℤ, u (l + d) = u l + (d : ℝ) / phi - (z : ℝ) := by
  unfold u
  refine ⟨⌊(((l + d + 1 : ℕ) : ℝ) / phi)⌋ - ⌊(((l + 1 : ℕ) : ℝ) / phi)⌋, ?_⟩
  rw [Int.fract, Int.fract]
  push_cast
  ring

private lemma u_shift_eq {l d : ℕ} {val : ℝ} (hlo : 0 ≤ val) (hhi : val < 1)
    (heq : ∃ z : ℤ, u l + (d : ℝ) / phi - (z : ℝ) = val) :
    u (l + d) = val := by
  rcases u_add_nat l d with ⟨z1, hz1⟩
  rcases heq with ⟨z2, hz2⟩
  have hdiff : u (l + d) - val = ((z2 - z1 : ℤ) : ℝ) := by
    push_cast; linarith
  have hlt1 : u (l + d) - val < 1 := by linarith [u_lt_one (l + d)]
  have hgt1 : -1 < u (l + d) - val := by linarith [u_pos (l + d)]
  have hz_lt : z2 - z1 < 1 := by exact_mod_cast (hdiff ▸ hlt1)
  have hz_gt : -1 < z2 - z1 := by exact_mod_cast (hdiff ▸ hgt1)
  have hz_eq : z2 - z1 = 0 := by omega
  rw [hz_eq, Int.cast_zero] at hdiff
  linarith

private lemma u_zero_eq : u 0 = 1 / phi := by
  unfold u
  have hfl : ⌊((1 : ℕ) : ℝ) / phi⌋ = 0 := by
    rw [Int.floor_eq_iff]; simp only [Int.cast_zero, zero_add, Nat.cast_one]
    exact ⟨le_of_lt inv_phi_pos, inv_phi_lt_one⟩
  rw [Int.fract, hfl]; simp

private lemma not_inJ_zero : ¬ inJ 0 := by
  intro ⟨_, h⟩; rw [u_zero_eq] at h; exact lt_irrefl _ h

private lemma not_inJ_one : ¬ inJ 1 := by
  intro ⟨h, _⟩
  have h2p : (2 : ℝ) / phi = 2 * (1 / phi) := by ring
  have hs5 : Real.sqrt 5 < 2.3 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
  have hu1 : u 1 = 2 / phi - 1 := by
    have := u_shift_eq (l := 0) (d := 1) (val := 2 / phi - 1)
      (by rw [h2p, inv_phi]; unfold phi; linarith [sqrt5_gt_two])
      (by rw [h2p, inv_phi]; linarith [phi_lt_two])
      ⟨1, by rw [u_zero_eq]; ring⟩
    simpa using this
  rw [hu1] at h
  have h1 : 2 / phi - 1 = 1 / phi ^ 3 := by
    have := inv_phi; have := inv_phi_cubed; linarith
  have h2 : 1 / phi ^ 3 < 1 / phi ^ 2 := by
    rw [inv_phi_cubed, inv_phi_sq]
    unfold phi; linarith
  linarith

private lemma not_inJ_two : ¬ inJ 2 := by
  intro ⟨_, h⟩
  have h3p : (3 : ℝ) / phi = 3 * (1 / phi) := by ring
  have hs5 : Real.sqrt 5 < 2.3 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
  have hu2 : u 2 = 3 / phi - 1 := by
    have hval_lo : (0 : ℝ) ≤ 3 / phi - 1 := by
      rw [h3p, inv_phi]; unfold phi; linarith [sqrt5_gt_two]
    have hval_hi : 3 / phi - 1 < 1 := by
      rw [h3p, inv_phi]; unfold phi; linarith
    have := u_shift_eq (l := 0) (d := 2) (val := 3 / phi - 1) hval_lo hval_hi
      ⟨1, by rw [u_zero_eq]; ring⟩
    simpa using this
  rw [hu2] at h
  have h3 : 3 / phi - 1 = 1 - 1 / phi ^ 4 := by
    have h1 := inv_phi; have h4 := inv_phi_pow4
    linarith
  have hgt : 1 / phi < 1 - 1 / phi ^ 4 := by
    rw [inv_phi, inv_phi_pow4]; unfold phi; linarith [sqrt5_gt_two]
  linarith

private lemma inJ_three : inJ 3 := by
  have hs5 : Real.sqrt 5 < 2.3 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
  have hu3 : u 3 = 4 / phi - 2 := by
    have h4 : 4 / phi - 2 = 4 * (phi - 1) - 2 := by
      have : 4 / phi = 4 * (1 / phi) := by ring
      rw [this, inv_phi]
    have hlo : (0 : ℝ) ≤ 4 / phi - 2 := by rw [h4]; unfold phi; linarith [sqrt5_gt_two]
    have hhi : 4 / phi - 2 < 1 := by rw [h4]; unfold phi; linarith
    have := u_shift_eq (l := 0) (d := 3) (val := 4 / phi - 2) hlo hhi
      ⟨2, by rw [u_zero_eq]; ring⟩
    simpa using this
  rw [inJ, hu3]
  have h4 : 4 / phi - 2 = 4 * phi - 6 := by
    have : 4 / phi = 4 * (1 / phi) := by ring
    rw [this, inv_phi]; ring
  rw [h4, inv_phi_sq, inv_phi]
  unfold phi
  have hsq := sqrt5_sq
  constructor <;> nlinarith [sqrt5_gt_two, sqrt5_lt_three]

private lemma inJ_next {l : ℕ} (hl : inJ l) :
    (¬ inJ (l + 1) ∧ ¬ inJ (l + 2) ∧ inJ (l + 3)) ∨
    (¬ inJ (l + 1) ∧ ¬ inJ (l + 2) ∧ ¬ inJ (l + 3) ∧ ¬ inJ (l + 4) ∧ inJ (l + 5)) := by
  rcases hl with ⟨hlo, hhi⟩
  -- Key real constants in terms of phi
  have h1 : 1 / phi = phi - 1 := inv_phi
  have h2 : 1 / phi ^ 2 = 2 - phi := inv_phi_sq
  have h3 : 1 / phi ^ 3 = 2 * phi - 3 := inv_phi_cubed
  have h4 : 1 / phi ^ 4 = 5 - 3 * phi := inv_phi_pow4
  have h5 : 1 / phi ^ 5 = 5 * phi - 8 := inv_phi_pow5
  have hs5_lo : (2.23 : ℝ) < Real.sqrt 5 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
  have hs5_hi : Real.sqrt 5 < (2.24 : ℝ) := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
  have hphi_lo : (1.615 : ℝ) < phi := by unfold phi; linarith
  have hphi_hi : phi < (1.62 : ℝ) := by unfold phi; linarith
  -- Compute u(l+1) and u(l+2)
  have hu1 : u (l + 1) = u l + 1 / phi - 1 := by
    refine u_shift_eq (by linarith) (by linarith) ⟨1, by ring⟩
  have hnot1 : ¬ inJ (l + 1) := by
    intro ⟨h, _⟩; linarith
  have hu2 : u (l + 2) = u l + 2 / phi - 1 := by
    have h2phi : (2 : ℝ) / phi = 2 * (1 / phi) := by ring
    refine u_shift_eq (by linarith) (by linarith) ⟨1, by ring⟩
  have hnot2 : ¬ inJ (l + 2) := by
    intro ⟨_, h⟩
    have h2phi : (2 : ℝ) / phi = 2 * (1 / phi) := by ring
    linarith
  -- Split on u l vs 1/phi - 1/phi^5 = 1/phi^2 + 1/phi^4
  have hcut_ne : u l ≠ 1 / phi - 1 / phi ^ 5 := by
    intro heq
    have h15 : 1 / phi - 1 / phi ^ 5 = 3 - 4 / phi := by
      have : (4 : ℝ) / phi = 4 * (1 / phi) := by ring
      linarith
    rw [h15] at heq
    unfold u at heq
    rw [Int.fract] at heq
    have hZ : (((l + 5 : ℕ) : ℝ) / phi) = ((⌊(((l + 1 : ℕ) : ℝ) / phi)⌋ + 3 : ℤ) : ℝ) := by
      have h4p : (((l + 5 : ℕ) : ℝ) / phi) = (((l + 1 : ℕ) : ℝ) / phi) + 4 / phi := by
        push_cast; ring
      push_cast at heq h4p ⊢; linarith
    exact nat_div_phi_ne_int (by omega : 1 ≤ l + 5) _ hZ
  rcases lt_or_gt_of_ne hcut_ne with hsmall | hbig
  · -- Case u l < 1/phi - 1/phi^5 = 1/phi^2 + 1/phi^4 -> next hit is l + 5
    right
    have hu3 : u (l + 3) = u l + 3 / phi - 2 := by
      have h3phi : (3 : ℝ) / phi = 3 * (1 / phi) := by ring
      refine u_shift_eq (by linarith) (by linarith) ⟨2, by ring⟩
    have hnot3 : ¬ inJ (l + 3) := by
      intro ⟨h, _⟩
      have h3phi : (3 : ℝ) / phi = 3 * (1 / phi) := by ring
      linarith
    have hu4 : u (l + 4) = u l + 4 / phi - 2 := by
      have h4phi : (4 : ℝ) / phi = 4 * (1 / phi) := by ring
      refine u_shift_eq (by linarith) (by linarith) ⟨2, by ring⟩
    have hnot4 : ¬ inJ (l + 4) := by
      intro ⟨_, h⟩
      have h4phi : (4 : ℝ) / phi = 4 * (1 / phi) := by ring
      linarith
    have hu5 : u (l + 5) = u l + 5 / phi - 3 := by
      have h5phi : (5 : ℝ) / phi = 5 * (1 / phi) := by ring
      refine u_shift_eq (by linarith) (by linarith) ⟨3, by ring⟩
    have hin5 : inJ (l + 5) := by
      have h5phi : (5 : ℝ) / phi = 5 * (1 / phi) := by ring
      rw [inJ, hu5]; constructor <;> linarith
    exact ⟨hnot1, hnot2, hnot3, hnot4, hin5⟩
  · -- Case u l > 1/phi - 1/phi^5 = 1/phi^2 + 1/phi^4 -> next hit is l + 3
    left
    have hu3 : u (l + 3) = u l + 3 / phi - 2 := by
      have h3phi : (3 : ℝ) / phi = 3 * (1 / phi) := by ring
      refine u_shift_eq (by linarith) (by linarith) ⟨2, by ring⟩
    have hin3 : inJ (l + 3) := by
      have h3phi : (3 : ℝ) / phi = 3 * (1 / phi) := by ring
      rw [inJ, hu3]; constructor <;> linarith
    exact ⟨hnot1, hnot2, hin3⟩

private lemma inJ_sum_alternating :
    ∀ N : ℕ, inJ N →
      ∑ l ∈ (Finset.Icc 1 (N - 1)).filter (fun l => inJ l), (-1 : ℤ) ^ l =
        if Even N then -1 else 0 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hJN
    have hN3 : 3 ≤ N := by
      by_contra hlt; push_neg at hlt
      interval_cases N
      · exact not_inJ_zero hJN
      · exact not_inJ_one hJN
      · exact not_inJ_two hJN
    rcases eq_or_lt_of_le hN3 with rfl | hNgt
    · -- Base case N = 3
      have hempty : (Finset.Icc 1 2).filter (fun l => inJ l) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx; simp only [Finset.mem_Icc] at hx
        have : x = 1 ∨ x = 2 := by omega
        rcases this with rfl | rfl
        · exact not_inJ_one
        · exact not_inJ_two
      rw [show (3 - 1 : ℕ) = 2 from rfl, hempty, Finset.sum_empty, if_neg (by decide : ¬ Even 3)]
    · -- N > 3: there is a greatest element N' < N in J (since 3 ∈ J and 3 < N)
      have hne : ((Finset.Icc 1 (N - 1)).filter (fun l => inJ l)).Nonempty :=
        ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, inJ_three⟩⟩
      set N' := ((Finset.Icc 1 (N - 1)).filter (fun l => inJ l)).max' hne
      have hN'mem : N' ∈ (Finset.Icc 1 (N - 1)).filter (fun l => inJ l) := Finset.max'_mem _ hne
      have hN'lt : N' < N := by
        have := (Finset.mem_filter.mp hN'mem).1; simp only [Finset.mem_Icc] at this; omega
      have hJN' : inJ N' := (Finset.mem_filter.mp hN'mem).2
      have hno_between : ∀ x, N' < x → x < N → ¬ inJ x := by
        intro x h1 h2 hJx
        have hxmem : x ∈ (Finset.Icc 1 (N - 1)).filter (fun l => inJ l) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hJx⟩
        have hle := Finset.le_max' _ x hxmem
        omega
      -- By inJ_next applied to N', N must be N' + 3 or N' + 5 (so N and N' have opposite parity)
      have hpar_opp : (Even N ↔ ¬ Even N') := by
        rcases inJ_next hJN' with ⟨hn1, hn2, h3⟩ | ⟨hn1, hn2, hn3, hn4, h5⟩
        · have hN_eq : N = N' + 3 := by
            by_contra hne3
            have hlt_or_gt : N < N' + 3 ∨ N' + 3 < N := by omega
            rcases hlt_or_gt with hlt | hgt
            · have : N = N' + 1 ∨ N = N' + 2 := by omega
              rcases this with h | h
              · exact hn1 (h ▸ hJN)
              · exact hn2 (h ▸ hJN)
            · exact hno_between (N' + 3) (by omega) hgt h3
          rw [hN_eq, Nat.even_iff, Nat.even_iff]; omega
        · have hN_eq : N = N' + 5 := by
            by_contra hne5
            have hlt_or_gt : N < N' + 5 ∨ N' + 5 < N := by omega
            rcases hlt_or_gt with hlt | hgt
            · have : N = N' + 1 ∨ N = N' + 2 ∨ N = N' + 3 ∨ N = N' + 4 := by omega
              rcases this with h | h | h | h
              · exact hn1 (h ▸ hJN)
              · exact hn2 (h ▸ hJN)
              · exact hn3 (h ▸ hJN)
              · exact hn4 (h ▸ hJN)
            · exact hno_between (N' + 5) (by omega) hgt h5
          rw [hN_eq, Nat.even_iff, Nat.even_iff]; omega
      -- Split the filter at N'
      have hN'ge1 : 1 ≤ N' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN'mem).1).1
      have hsplit : (Finset.Icc 1 (N - 1)).filter (fun l => inJ l) =
          insert N' ((Finset.Icc 1 (N' - 1)).filter (fun l => inJ l)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hJx⟩
          have hle : x ≤ N' := Finset.le_max' _ x (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, hJx⟩)
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨hx1, by omega⟩, hJx⟩
        · rintro (rfl | ⟨⟨hx1, hx2⟩, hJx⟩)
          · exact ⟨⟨by omega, by omega⟩, hJN'⟩
          · exact ⟨⟨hx1, by omega⟩, hJx⟩
      have hN'notin : N' ∉ (Finset.Icc 1 (N' - 1)).filter (fun l => inJ l) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hN'notin, ih N' hN'lt hJN']
      by_cases hEv : Even N
      · have hOdd : Odd N' := Nat.not_even_iff_odd.mp (hpar_opp.mp hEv)
        rw [if_pos hEv, if_neg (hpar_opp.mp hEv), Odd.neg_one_pow hOdd]; ring
      · have hEv' : Even N' := by
          by_contra hno; exact hEv (hpar_opp.mpr hno)
        rw [if_neg hEv, if_pos hEv', Even.neg_one_pow hEv']; ring

/-! ### Section 3c: Exact formula for `a179319 m` when `m >= 2` is even -/

private lemma u_add_u_symm (m l : ℕ) (hm : 1 ≤ m) (hl : l ≤ m - 1) :
    ∃ z : ℤ, u l + u (m - 1 - l) = u m + (z : ℝ) := by
  unfold u
  have hsum : (((l + 1 : ℕ) : ℝ) / phi) + (((m - 1 - l + 1 : ℕ) : ℝ) / phi) =
      (((m + 1 : ℕ) : ℝ) / phi) := by
    have : (l + 1) + (m - 1 - l + 1) = m + 1 := by omega
    have hR : ((l + 1 : ℕ) : ℝ) + ((m - 1 - l + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [← add_div, hR]
  refine ⟨⌊(((m + 1 : ℕ) : ℝ) / phi)⌋ -
      ⌊(((l + 1 : ℕ) : ℝ) / phi)⌋ - ⌊(((m - 1 - l + 1 : ℕ) : ℝ) / phi)⌋, ?_⟩
  rw [Int.fract, Int.fract, Int.fract]
  push_cast at hsum ⊢
  linarith

private lemma u_add_u_symm_eq {m l : ℕ} (hm : 1 ≤ m) (hl : l ≤ m - 1) (hsum : u l + u (m - 1 - l) < 1) :
    u l + u (m - 1 - l) = u m := by
  rcases u_add_u_symm m l hm hl with ⟨z, hz⟩
  have h1 : (z : ℝ) < 1 := by linarith [u_pos m]
  have h2 : -1 < (z : ℝ) := by linarith [u_pos l, u_pos (m - 1 - l), u_lt_one m]
  have hz1 : z < 1 := by exact_mod_cast h1
  have hz2 : -1 < z := by exact_mod_cast h2
  have hz0 : z = 0 := by omega
  rw [hz0, Int.cast_zero, add_zero] at hz
  exact hz

private lemma a179319_even {m : ℕ} (heven : Even m) (hm : 2 ≤ m) :
    a179319 m = 1 ∨ a179319 m = 2 - S m := by
  classical
  -- Step 1: Isolate l = 0, l = m, and l = m - 1
  have hrewrite : a179319 m = 1 +
      ∑ l ∈ (Finset.Icc 1 (m - 2)).filter (fun l => u l < 1 / phi ∧ u (m - 1 - l) < 1 / phi ^ 2),
        (-1 : ℤ) ^ l := by
    unfold a179319
    have hrange : Finset.range (m + 1) =
        insert 0 (insert m (insert (m - 1) (Finset.Icc 1 (m - 2)))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange]
    have h0 : (0 : ℕ) ∉ insert m (insert (m - 1) (Finset.Icc 1 (m - 2))) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm_not : m ∉ insert (m - 1) (Finset.Icc 1 (m - 2)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm1_not : (m - 1) ∉ Finset.Icc 1 (m - 2) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_insert h0, Finset.sum_insert hm_not, Finset.sum_insert hm1_not]
    have h0m : @ite ℤ (inWL 0 ∧ inWU (m - 0)) (Classical.propDecidable _) ((-1 : ℤ) ^ 0) 0 +
        @ite ℤ (inWL m ∧ inWU (m - m)) (Classical.propDecidable _) ((-1 : ℤ) ^ m) 0 = 1 := by
      simp only [Nat.sub_zero, Nat.sub_self, pow_zero, inWL_zero, inWU_zero, true_and, and_true,
        Even.neg_one_pow heven, inWU_iff_not_inWL (by omega : 1 ≤ m)]
      by_cases hwm : inWL m <;> simp [hwm]
    have hm1_zero : @ite ℤ (inWL (m - 1) ∧ inWU (m - (m - 1))) (Classical.propDecidable _)
        ((-1 : ℤ) ^ (m - 1)) 0 = 0 := by
      have h1 : m - (m - 1) = 1 := by omega
      rw [h1, inWU_iff_not_inWL (le_refl 1)]
      simp [inWL_one]
    have hmid_eq : ∑ l ∈ Finset.Icc 1 (m - 2),
          @ite ℤ (inWL l ∧ inWU (m - l)) (Classical.propDecidable _) ((-1 : ℤ) ^ l) 0 =
        ∑ l ∈ (Finset.Icc 1 (m - 2)).filter (fun l => u l < 1 / phi ∧ u (m - 1 - l) < 1 / phi ^ 2),
          (-1 : ℤ) ^ l := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_Icc] at hl
      have h1 : inWL l ↔ u l < 1 / phi := inWL_iff_u hl.1
      have h2 : inWU (m - l) ↔ u (m - 1 - l) < 1 / phi ^ 2 := by
        have := inWU_iff_u_prev (k := m - l) (by omega)
        rwa [show m - l - 1 = m - 1 - l by omega] at this
      by_cases hcond : inWL l ∧ inWU (m - l)
      · rw [if_pos hcond, if_pos ⟨h1.mp hcond.1, h2.mp hcond.2⟩]
      · rw [if_neg hcond, if_neg (fun h => hcond ⟨h1.mpr h.1, h2.mpr h.2⟩)]
    linarith
  -- Step 2: Cancel A ∩ σ(A) using σ(l) = m - 1 - l
  set A := (Finset.Icc 1 (m - 2)).filter (fun l => u l < 1 / phi ∧ u (m - 1 - l) < 1 / phi ^ 2)
  set A1 := (Finset.Icc 1 (m - 2)).filter (fun l => u l < 1 / phi ^ 2 ∧ u (m - 1 - l) < 1 / phi ^ 2)
  set A2 := (Finset.Icc 1 (m - 2)).filter
    (fun l => 1 / phi ^ 2 < u l ∧ u l < 1 / phi ∧ u (m - 1 - l) < 1 / phi ^ 2)
  have hA_split : A = A1 ∪ A2 := by
    ext l
    simp only [A, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hr, h1, h2⟩
      rcases lt_or_gt_of_ne (u_ne_inv_phi_sq l) with hlt | hgt
      · exact Or.inl ⟨hr, hlt, h2⟩
      · exact Or.inr ⟨hr, hgt, h1, h2⟩
    · rintro (⟨hr, h1, h2⟩ | ⟨hr, _, h1, h2⟩)
      · exact ⟨hr, lt_trans h1 inv_phi_sq_lt_inv_phi, h2⟩
      · exact ⟨hr, h1, h2⟩
  have hA_disj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [A1, A2, Finset.mem_filter] at h1 h2
    linarith [h1.2.1, h2.2.1]
  have hA1_zero : ∑ l ∈ A1, (-1 : ℤ) ^ l = 0 := by
    refine sum_involution_cancel (f := fun l => m - 1 - l) ?_ ?_ ?_
    · intro l hl
      simp only [A1, Finset.mem_filter, Finset.mem_Icc] at hl ⊢
      have hsub : m - 1 - (m - 1 - l) = l := by omega
      rw [hsub]
      exact ⟨⟨by omega, by omega⟩, hl.2.2, hl.2.1⟩
    · intro l hl; simp only [A1, Finset.mem_filter, Finset.mem_Icc] at hl; omega
    · intro l hl
      simp only [A1, Finset.mem_filter, Finset.mem_Icc] at hl
      have hodd : Odd (m - 1) := by rcases heven with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
      exact neg_one_pow_sub_odd hodd (by omega)
  have ha_eq_A2 : a179319 m = 1 + ∑ l ∈ A2, (-1 : ℤ) ^ l := by
    rw [hrewrite, hA_split, Finset.sum_union hA_disj, hA1_zero, zero_add]
  -- Step 3: Split into 3 cases on β = u m
  have hne1 := u_ne_inv_phi_sq m
  have hne2 := u_ne_inv_phi (by omega : 1 ≤ m)
  rcases lt_or_gt_of_ne hne1 with hbeta_small | hbeta_gt
  · -- Case 1: u m < 1/phi^2 -> A2 is empty -> a179319 m = 1
    left
    have hA2_empty : A2 = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l hl ⟨h1, h2, h3⟩
      simp only [Finset.mem_Icc] at hl
      have hsum_lt1 : u l + u (m - 1 - l) < 1 := by linarith [inv_phi_add_inv_phi_sq]
      have heq := u_add_u_symm_eq (m := m) (l := l) (by omega) (by omega) hsum_lt1
      linarith [u_pos (m - 1 - l)]
    rw [ha_eq_A2, hA2_empty, Finset.sum_empty, add_zero]
  · rcases lt_or_gt_of_ne hne2 with hbeta_mid | hbeta_big
    · -- Case 3: 1/phi^2 < u m < 1/phi -> a179319 m = 2 - S m
      right
      -- First: A2 = {l ∈ Icc 1 (m - 1) | 1/phi^2 < u l ∧ u l < u m}
      set I12 := (Finset.Icc 1 (m - 1)).filter (fun l => u l < u m)
      set I23 := (Finset.Icc 1 (m - 1)).filter (fun l => inJ l)
      set I3 := (Finset.Icc 1 (m - 1)).filter (fun l => u m < u l ∧ u l < 1 / phi)
      have hu_m1 : 1 / phi < u (m - 1) := by
        -- u(m-1) + 1/phi ≡ u m (mod 1) and u m < 1/phi, so u(m-1) = u m + 1 - 1/phi > 1/phi^2 + 1 - 1/phi
        -- Wait: u(m-1) + 1/phi = u m + 1 => u(m-1) = u m + 1/phi^2 > 2/phi^2 > 1/phi!
        have h_um : u m = u (m - 1) + 1 / phi - 1 := by
          have := u_add_nat (m - 1) 1
          rw [show m - 1 + 1 = m by omega] at this
          rcases this with ⟨z, hz⟩
          have hz_eq : z = 1 := by
            have h1 : (z : ℝ) < 2 := by linarith [u_lt_one (m - 1), u_pos m, inv_phi_lt_one]
            have h2 : 0 < (z : ℝ) := by linarith [u_pos (m - 1), hbeta_mid]
            have h1' : z < 2 := by exact_mod_cast h1
            have h2' : 0 < z := by exact_mod_cast h2
            omega
          rw [hz_eq, Int.cast_one] at hz; push_cast at hz; linarith
        have hgt : 1 / phi < 2 * (1 / phi ^ 2) := by
          have hs5 : Real.sqrt 5 < 2.3 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
          rw [inv_phi, inv_phi_sq]; unfold phi; linarith
        linarith [inv_phi_add_inv_phi_sq]
      have hA2_eq : A2 = (Finset.Icc 1 (m - 1)).filter (fun l => 1 / phi ^ 2 < u l ∧ u l < u m) := by
        ext l
        simp only [A2, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hlo, hhi, hsym⟩
          have hsum_lt1 : u l + u (m - 1 - l) < 1 := by linarith [inv_phi_add_inv_phi_sq]
          have heq := u_add_u_symm_eq (m := m) (l := l) (by omega) (by omega) hsum_lt1
          exact ⟨⟨h1, by omega⟩, hlo, by linarith [u_pos (m - 1 - l)]⟩
        · rintro ⟨⟨h1, h2⟩, hlo, hlt⟩
          have hl_ne : l ≠ m - 1 := by
            intro heq; subst heq; linarith
          have hsum_lt1 : u l + u (m - 1 - l) < 1 := by
            rcases u_add_u_symm m l (by omega) (by omega) with ⟨z, hz⟩
            have hz_ge : 0 ≤ z := by
              have : -1 < (z : ℝ) := by linarith [u_pos l, u_pos (m - 1 - l), u_lt_one m]
              have : -1 < z := by exact_mod_cast this
              omega
            by_contra hge
            push_neg at hge
            have hz_pos : 1 ≤ z := by
              have : 0 < (z : ℝ) := by linarith [u_lt_one m]
              have : 0 < z := by exact_mod_cast this
              omega
            have : u (m - 1 - l) ≥ u m + 1 - u l := by
              have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
              linarith
            linarith [u_lt_one (m - 1 - l)]
          have heq := u_add_u_symm_eq (m := m) (l := l) (by omega) (by omega) hsum_lt1
          refine ⟨⟨h1, by omega⟩, hlo, lt_trans hlt hbeta_mid, ?_⟩
          have : u m - 1 / phi ^ 2 < 1 / phi ^ 2 := by
            have hs5 : Real.sqrt 5 < 2.3 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
            have hbm : u m < phi - 1 := by rw [← inv_phi]; exact hbeta_mid
            rw [inv_phi_sq]; unfold phi at hbm ⊢; linarith
          linarith
      -- sum(I12) = 0 via involution σ(l) = m - 1 - l
      have hI12_zero : ∑ l ∈ I12, (-1 : ℤ) ^ l = 0 := by
        refine sum_involution_cancel (f := fun l => m - 1 - l) ?_ ?_ ?_
        · intro l hl
          simp only [I12, Finset.mem_filter, Finset.mem_Icc] at hl ⊢
          have hl_ne : l ≠ m - 1 := by intro heq; subst heq; linarith
          have hsum_lt1 : u l + u (m - 1 - l) < 1 := by
            rcases u_add_u_symm m l (by omega) (by omega) with ⟨z, hz⟩
            by_contra hge; push_neg at hge
            have hz_pos : 1 ≤ z := by
              have : 0 < (z : ℝ) := by linarith [u_lt_one m]
              have : 0 < z := by exact_mod_cast this
              omega
            have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
            linarith [u_lt_one (m - 1 - l)]
          have heq := u_add_u_symm_eq (m := m) (l := l) (by omega) (by omega) hsum_lt1
          exact ⟨⟨by omega, by omega⟩, by linarith [u_pos l]⟩
        · intro l hl; simp only [I12, Finset.mem_filter, Finset.mem_Icc] at hl; omega
        · intro l hl
          simp only [I12, Finset.mem_filter, Finset.mem_Icc] at hl
          have hodd : Odd (m - 1) := by rcases heven with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
          exact neg_one_pow_sub_odd hodd (by omega)
      -- sum(I23) = -1 by return-time lemma since inJ m and Even m
      have hI23_neg1 : ∑ l ∈ I23, (-1 : ℤ) ^ l = -1 := by
        have := inJ_sum_alternating m ⟨hbeta_gt, hbeta_mid⟩
        rw [if_pos heven] at this
        exact this
      -- u l ≠ u m for 1 ≤ l ≤ m - 1
      have hu_ne_um : ∀ l ∈ Finset.Icc 1 (m - 1), u l ≠ u m := by
        intro l hl heq
        simp only [Finset.mem_Icc] at hl
        unfold u at heq
        rw [Int.fract, Int.fract] at heq
        have hsub : (((m - l : ℕ) : ℝ) / phi) =
            ((⌊(((m + 1 : ℕ) : ℝ) / phi)⌋ - ⌊(((l + 1 : ℕ) : ℝ) / phi)⌋ : ℤ) : ℝ) := by
          have : ((m - l : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - ((l + 1 : ℕ) : ℝ) := by
            have : (m - l) + (l + 1) = m + 1 := by omega
            have hR : ((m - l : ℕ) : ℝ) + ((l + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
              exact_mod_cast this
            linarith
          rw [this, sub_div]; push_cast at heq ⊢; linarith
        exact nat_div_phi_ne_int (by omega : 1 ≤ m - l) _ hsub
      -- I23 = A2 ⊔ I3
      have hI23_split : I23 = A2 ∪ I3 := by
        rw [hA2_eq]; ext l
        dsimp only [I23, I3]
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        unfold inJ
        constructor
        · rintro ⟨hl, h1, h2⟩
          rcases lt_or_gt_of_ne (hu_ne_um l hl) with hlt | hgt
          · exact Or.inl ⟨hl, h1, hlt⟩
          · exact Or.inr ⟨hl, hgt, h2⟩
        · rintro (⟨hl, h1, h2⟩ | ⟨hl, h1, h2⟩)
          · exact ⟨hl, h1, lt_trans h2 hbeta_mid⟩
          · exact ⟨hl, lt_trans hbeta_gt h1, h2⟩
      have hA2_I3_disj : Disjoint A2 I3 := by
        rw [hA2_eq, Finset.disjoint_left]
        intro l h1 h2
        simp only [I3, Finset.mem_filter] at h1 h2
        linarith [h1.2.2, h2.2.1]
      -- WL ∩ Icc 1 (m-1) = I12 ⊔ I3
      have hS_eq : S m = 2 + ∑ l ∈ I12, (-1 : ℤ) ^ l + ∑ l ∈ I3, (-1 : ℤ) ^ l := by
        unfold S
        have hrange : Finset.range (m + 1) = insert 0 (insert m (Finset.Icc 1 (m - 1))) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange]
        have h0 : (0 : ℕ) ∉ insert m (Finset.Icc 1 (m - 1)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hm_not : m ∉ Finset.Icc 1 (m - 1) := by
          simp only [Finset.mem_Icc]; omega
        rw [Finset.sum_insert h0, Finset.sum_insert hm_not]
        have hwm : inWL m := (inWL_iff_u (by omega)).mpr hbeta_mid
        have h0m : @ite ℤ (inWL 0) (Classical.propDecidable _) ((-1 : ℤ) ^ 0) 0 +
            @ite ℤ (inWL m) (Classical.propDecidable _) ((-1 : ℤ) ^ m) 0 = 2 := by
          simp [inWL_zero, hwm, Even.neg_one_pow heven]
        have hmid : ∑ l ∈ Finset.Icc 1 (m - 1),
              @ite ℤ (inWL l) (Classical.propDecidable _) ((-1 : ℤ) ^ l) 0 =
            ∑ l ∈ I12 ∪ I3, (-1 : ℤ) ^ l := by
          have hfilt : (Finset.Icc 1 (m - 1)).filter (fun l => inWL l) = I12 ∪ I3 := by
            ext l
            simp only [I12, I3, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hl, hwl⟩
              have hlt := (inWL_iff_u (Finset.mem_Icc.mp hl).1).mp hwl
              rcases lt_or_gt_of_ne (hu_ne_um l hl) with h1 | h2
              · exact Or.inl ⟨hl, h1⟩
              · exact Or.inr ⟨hl, h2, hlt⟩
            · rintro (⟨hl, h1⟩ | ⟨hl, _, h2⟩)
              · exact ⟨hl, (inWL_iff_u (Finset.mem_Icc.mp hl).1).mpr (lt_trans h1 hbeta_mid)⟩
              · exact ⟨hl, (inWL_iff_u (Finset.mem_Icc.mp hl).1).mpr h2⟩
          rw [← hfilt, Finset.sum_filter]
        have h12_3_disj : Disjoint I12 I3 := by
          rw [Finset.disjoint_left]
          intro l h1 h2
          simp only [I12, I3, Finset.mem_filter] at h1 h2
          linarith [h1.2, h2.2.1]
        rw [hmid, Finset.sum_union h12_3_disj]
        linarith
      have hsum23 : ∑ l ∈ A2, (-1 : ℤ) ^ l + ∑ l ∈ I3, (-1 : ℤ) ^ l = -1 := by
        rw [← Finset.sum_union hA2_I3_disj, ← hI23_split]; exact hI23_neg1
      linarith
    · -- Case 2: 1/phi < u m -> involution l ↦ m + 1 - l directly on A -> a179319 m = 1
      left
      have hA_char : ∀ l, l ∈ A ↔
          3 ≤ l ∧ l ≤ m - 2 ∧ u m - 1 / phi ^ 2 < u l ∧ u l < 1 / phi := by
        intro l
        simp only [A, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hhi, hsym⟩
          have hsum_lt1 : u l + u (m - 1 - l) < 1 := by linarith [inv_phi_add_inv_phi_sq]
          have heq := u_add_u_symm_eq (m := m) (l := l) (by omega) (by omega) hsum_lt1
          have hgt : u m - 1 / phi ^ 2 < u l := by linarith
          have hl3 : 3 ≤ l := by
            by_contra hlt; push_neg at hlt
            have : l = 1 ∨ l = 2 := by omega
            rcases this with rfl | rfl
            · have hu1 : u 1 = 2 / phi - 1 := by
                have h2p : (2 : ℝ) / phi = 2 * (1 / phi) := by ring
                have := u_shift_eq (l := 0) (d := 1) (val := 2 / phi - 1)
                  (by rw [h2p, inv_phi]; unfold phi; linarith [sqrt5_gt_two])
                  (by rw [h2p, inv_phi]; linarith [phi_lt_two])
                  ⟨1, by rw [u_zero_eq]; ring⟩
                simpa using this
              have h1eq : 2 / phi - 1 = 1 / phi - 1 / phi ^ 2 := by
                have h2p : (2 : ℝ) / phi = 2 * (1 / phi) := by ring
                linarith [inv_phi_add_inv_phi_sq]
              linarith
            · have hu2 : u 2 = 3 / phi - 1 := by
                have h3 : (3 : ℝ) / phi = 3 * (1 / phi) := by ring
                have hs5 : Real.sqrt 5 < 2.3 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
                have := u_shift_eq (l := 0) (d := 2) (val := 3 / phi - 1)
                  (by rw [h3, inv_phi]; unfold phi; linarith [sqrt5_gt_two])
                  (by rw [h3, inv_phi]; unfold phi; linarith)
                  ⟨1, by rw [u_zero_eq]; ring⟩
                simpa using this
              have hgt2 : 1 / phi < 3 / phi - 1 := by
                have h3 : (3 : ℝ) / phi = 3 * (1 / phi) := by ring
                rw [h3, inv_phi]; unfold phi; linarith [sqrt5_gt_two]
              linarith
          exact ⟨hl3, h2, hgt, hhi⟩
        · rintro ⟨h1, h2, hgt, hhi⟩
          have hsum_lt1 : u l + u (m - 1 - l) < 1 := by
            rcases u_add_u_symm m l (by omega) (by omega) with ⟨z, hz⟩
            by_contra hge; push_neg at hge
            have hz_pos : 1 ≤ z := by
              have : 0 < (z : ℝ) := by linarith [u_lt_one m]
              have : 0 < z := by exact_mod_cast this
              omega
            have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
            linarith [u_lt_one (m - 1 - l)]
          have heq := u_add_u_symm_eq (m := m) (l := l) (by omega) (by omega) hsum_lt1
          exact ⟨⟨by omega, h2⟩, hhi, by linarith⟩
      have hA_zero : ∑ l ∈ A, (-1 : ℤ) ^ l = 0 := by
        refine sum_involution_cancel (f := fun l => m + 1 - l) ?_ ?_ ?_
        · intro l hl
          rw [hA_char] at hl ⊢
          rcases hl with ⟨h1, h2, hgt, hhi⟩
          refine ⟨by omega, by omega, ?_⟩
          -- Show u (m + 1 - l) = (u m - 1 / phi ^ 2 + 1 / phi) - u l
          have hsum_mod : ∃ z : ℤ, u l + u (m + 1 - l) = u m - 1 / phi ^ 2 + 1 / phi + (z : ℝ) := by
            unfold u
            have hnum : (((l + 1 : ℕ) : ℝ) / phi) + (((m + 1 - l + 1 : ℕ) : ℝ) / phi) =
                (((m + 1 : ℕ) : ℝ) / phi) + 2 / phi := by
              have : (l + 1) + (m + 1 - l + 1) = (m + 1) + 2 := by omega
              have hR : ((l + 1 : ℕ) : ℝ) + ((m + 1 - l + 1 : ℕ) : ℝ) =
                  ((m + 1 : ℕ) : ℝ) + 2 := by exact_mod_cast this
              rw [← add_div, ← add_div, hR]
            refine ⟨⌊(((m + 1 : ℕ) : ℝ) / phi)⌋ + 1 -
                ⌊(((l + 1 : ℕ) : ℝ) / phi)⌋ - ⌊(((m + 1 - l + 1 : ℕ) : ℝ) / phi)⌋, ?_⟩
            rw [Int.fract, Int.fract, Int.fract]
            push_cast
            have h2phi : (2 : ℝ) / phi - 1 = 1 / phi - 1 / phi ^ 2 := by
              have : (2 : ℝ) / phi = 2 * (1 / phi) := by ring
              linarith [inv_phi_add_inv_phi_sq]
            push_cast at hnum
            linarith
          rcases hsum_mod with ⟨z, hz⟩
          set target := u m - 1 / phi ^ 2 + 1 / phi - u l
          have ht_lo : u m - 1 / phi ^ 2 < target := by simp only [target]; linarith
          have ht_hi : target < 1 / phi := by simp only [target]; linarith
          have ht_pos : 0 < target := by
            have : 0 < u m - 1 / phi ^ 2 := by linarith [inv_phi_sq_lt_inv_phi]
            linarith
          have ht_lt1 : target < 1 := lt_trans ht_hi inv_phi_lt_one
          have hdiff : u (m + 1 - l) - target = (z : ℝ) := by simp only [target]; linarith
          have hz1 : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith [u_lt_one (m + 1 - l)])
          have hz2 : -1 < z := by exact_mod_cast (show -1 < (z : ℝ) by linarith [u_pos (m + 1 - l)])
          have hz0 : z = 0 := by omega
          rw [hz0, Int.cast_zero] at hdiff
          have hu_eq : u (m + 1 - l) = target := by linarith
          rw [hu_eq]
          exact ⟨ht_lo, ht_hi⟩
        · intro l hl; rw [hA_char] at hl; omega
        · intro l hl
          rw [hA_char] at hl
          have hodd : Odd (m + 1) := by rcases heven with ⟨k, rfl⟩; exact ⟨k, by omega⟩
          exact neg_one_pow_sub_odd hodd (by omega)
      rw [hrewrite, hA_zero, add_zero]

/-! ## Section 4: Fibonacci shift and exact Zeckendorf recurrence for `S` -/

private lemma fib_div_phi :
    ∀ k : ℕ, 1 ≤ k →
      (Nat.fib k : ℝ) / phi = (Nat.fib (k - 1) : ℝ) + (-1 : ℝ) ^ (k - 1) / phi ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.fib_one, Nat.sub_self, Nat.fib_zero, Nat.cast_one, Nat.cast_zero,
        pow_zero, pow_one, zero_add]
    · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
      · simp only [Nat.fib_two, Nat.fib_one, Nat.cast_one, show 2 - 1 = 1 from rfl,
          pow_one, neg_div]
        linarith [inv_phi_add_inv_phi_sq]
      · have hfib1 : Nat.fib k = Nat.fib (k - 1) + Nat.fib (k - 2) := by
          have hk' : k = (k - 2) + 2 := by omega
          conv_lhs => rw [hk', Nat.fib_add_two]
          have h1 : k - 2 + 1 = k - 1 := by omega
          rw [h1, add_comm]
        have hfib2 : Nat.fib (k - 1) = Nat.fib (k - 2) + Nat.fib (k - 3) := by
          have hk' : k - 1 = (k - 3) + 2 := by omega
          conv_lhs => rw [hk', Nat.fib_add_two]
          have h1 : k - 3 + 1 = k - 2 := by omega
          rw [h1, add_comm]
        have ih1 := ih (k - 1) (by omega) (by omega)
        have ih2 := ih (k - 2) (by omega) (by omega)
        rw [show k - 1 - 1 = k - 2 by omega] at ih1
        rw [show k - 2 - 1 = k - 3 by omega] at ih2
        rw [hfib1]; push_cast
        rw [add_div, ih1, ih2, hfib2]; push_cast
        have hpow : (-1 : ℝ) ^ (k - 2) / phi ^ (k - 1) + (-1 : ℝ) ^ (k - 3) / phi ^ (k - 2) =
            (-1 : ℝ) ^ (k - 1) / phi ^ k := by
          have hne : phi ^ k ≠ 0 := pow_ne_zero k (ne_of_gt phi_pos)
          have hpk1 : phi ^ k = phi ^ (k - 1) * phi := by
            rw [← pow_succ, show k - 1 + 1 = k by omega]
          have hpk2 : phi ^ k = phi ^ (k - 2) * phi ^ 2 := by
            rw [← pow_add, show k - 2 + 2 = k by omega]
          have hs1 : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ (k - 2)) := by
            rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
          have hs2 : (-1 : ℝ) ^ (k - 2) = -((-1 : ℝ) ^ (k - 3)) := by
            rw [show k - 2 = (k - 3) + 1 by omega, pow_succ]; ring
          rw [hs1, hs2]
          have hne1 : phi ^ (k - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt phi_pos)
          have hne2 : phi ^ (k - 2) ≠ 0 := pow_ne_zero _ (ne_of_gt phi_pos)
          field_simp [hne, hne1, hne2]
          have hpk12 : phi ^ (k - 1) = phi ^ (k - 2) * phi := by
            rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
          rw [hpk1, hpk12]
          have h2 : phi * phi = phi + 1 := by rw [← sq]; exact phi_sq
          linear_combination phi ^ (k - 2) * phi ^ (k - 2) * phi * h2
        linarith

private lemma sqrt5_mul_fib (k : ℕ) :
    Real.sqrt 5 * (Nat.fib k : ℝ) = phi ^ k - (-1 / phi) ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 =>
      simp only [Nat.fib_one, Nat.cast_one, mul_one, pow_one, neg_div]
      rw [inv_phi]; unfold phi; ring
    | n + 2 =>
      rw [Nat.fib_add_two]; push_cast
      rw [mul_add, ih n (by omega), ih (n + 1) (by omega)]
      have h1 : phi ^ (n + 2) = phi ^ (n + 1) + phi ^ n := by
        rw [pow_add, pow_add, pow_one, phi_sq]; ring
      have h2 : (-1 / phi) ^ (n + 2) = (-1 / phi) ^ (n + 1) + (-1 / phi) ^ n := by
        have hsq : (-1 / phi) ^ 2 = (-1 / phi) + 1 := by
          have h1 : (-1 / phi) = -(1 / phi) := by ring
          rw [h1, neg_sq, one_div_pow, inv_phi_sq, inv_phi]; ring
        rw [pow_add, pow_add, pow_one, hsq]; ring
      linarith

private lemma abs_div_phi_sub_int_gt {k m : ℕ} (hk : 3 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : m ≤ Nat.fib (k - 1)) (j : ℤ) :
    1 / phi ^ k < |(m : ℝ) / phi - (j : ℝ)| := by
  by_contra hle
  push_neg at hle
  have hpos := phi_pos
  have h1 : |(m : ℝ) - (j : ℝ) * phi| ≤ 1 / phi ^ (k - 1) := by
    have heq : (m : ℝ) - (j : ℝ) * phi = ((m : ℝ) / phi - (j : ℝ)) * phi := by
      field_simp [ne_of_gt hpos]
    rw [heq, abs_mul, abs_of_pos hpos]
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
    have hpow : 1 / phi ^ k * phi = 1 / phi ^ (k - 1) := by
      have hk' : phi ^ k = phi ^ (k - 1) * phi := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [hk']; field_simp [ne_of_gt hpos, pow_ne_zero (k - 1) (ne_of_gt hpos)]
    linarith
  -- Upper bound |m + j / phi|
  have h2 : |(m : ℝ) + (j : ℝ) / phi| < phi ^ (k - 1) := by
    have hid : (m : ℝ) + (j : ℝ) / phi =
        (Real.sqrt 5 / phi) * (m : ℝ) - ((m : ℝ) / phi - (j : ℝ)) / phi := by
      have hsp : Real.sqrt 5 / phi = 1 + 1 / phi ^ 2 := by
        rw [inv_phi_sq]; unfold phi
        have hsq := sqrt5_sq
        field_simp [ne_of_gt hpos]; nlinarith
      rw [hsp]; ring
    have htri : |(m : ℝ) + (j : ℝ) / phi| ≤
        (Real.sqrt 5 / phi) * (m : ℝ) + |(m : ℝ) / phi - (j : ℝ)| / phi := by
      rw [hid]
      have h := abs_sub ((Real.sqrt 5 / phi) * (m : ℝ)) (((m : ℝ) / phi - (j : ℝ)) / phi)
      rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 5 / phi * (m : ℝ)),
          abs_div, abs_of_pos hpos] at h
      exact h
    have hm_le : (m : ℝ) ≤ (Nat.fib (k - 1) : ℝ) := by exact_mod_cast hm2
    have hfib_bd : Real.sqrt 5 * (Nat.fib (k - 1) : ℝ) ≤ phi ^ (k - 1) + 1 / phi ^ (k - 1) := by
      rw [sqrt5_mul_fib (k - 1)]
      have hneg : |(-1 / phi) ^ (k - 1)| = 1 / phi ^ (k - 1) := by
        rw [abs_pow, neg_div, abs_neg, abs_of_pos inv_phi_pos, one_div_pow]
      linarith [neg_abs_le ((-1 / phi) ^ (k - 1))]
    have hterm1 : (Real.sqrt 5 / phi) * (m : ℝ) ≤ phi ^ (k - 2) + 1 / phi ^ k := by
      have hmul := mul_le_mul_of_nonneg_left hm_le (by positivity : 0 ≤ Real.sqrt 5 / phi)
      have hdiv : (Real.sqrt 5 / phi) * (Nat.fib (k - 1) : ℝ) =
          (Real.sqrt 5 * (Nat.fib (k - 1) : ℝ)) / phi := by ring
      have hdiv2 := div_le_div_of_nonneg_right hfib_bd (le_of_lt hpos)
      have hp1 : phi ^ (k - 1) / phi = phi ^ (k - 2) := by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
        field_simp [ne_of_gt hpos]
      have hp2 : (1 / phi ^ (k - 1)) / phi = 1 / phi ^ k := by
        rw [div_div, ← pow_succ, show k - 1 + 1 = k by omega]
      rw [add_div, hp1, hp2] at hdiv2
      linarith
    have hterm2 : |(m : ℝ) / phi - (j : ℝ)| / phi ≤ 1 / phi ^ (k + 1) := by
      have := div_le_div_of_nonneg_right hle (le_of_lt hpos)
      rwa [div_div, ← pow_succ] at this
    -- Show phi^(k-2) + 1/phi^k + 1/phi^(k+1) < phi^(k-1)
    have hgap : phi ^ (k - 2) + 1 / phi ^ k + 1 / phi ^ (k + 1) < phi ^ (k - 1) := by
      have hsub : phi ^ (k - 1) - phi ^ (k - 2) = phi ^ (k - 3) := by
        have : phi ^ (k - 1) = phi ^ (k - 3) * phi ^ 2 := by
          rw [← pow_add, show k - 3 + 2 = k - 1 by omega]
        have : phi ^ (k - 2) = phi ^ (k - 3) * phi := by
          rw [← pow_succ, show k - 3 + 1 = k - 2 by omega]
        rw [phi_sq] at *; linarith
      have hge1 : (1 : ℝ) ≤ phi ^ (k - 3) := one_le_pow₀ (le_of_lt phi_gt_one)
      have hsum_sm : 1 / phi ^ k + 1 / phi ^ (k + 1) < 1 := by
        have hpk : (1 : ℝ) / phi ^ k ≤ 1 / phi ^ 3 := by
          apply one_div_le_one_div_of_le (pow_pos hpos 3)
          exact pow_le_pow_right₀ (le_of_lt phi_gt_one) hk
        have hpk1 : (1 : ℝ) / phi ^ (k + 1) ≤ 1 / phi ^ 4 := by
          apply one_div_le_one_div_of_le (pow_pos hpos 4)
          exact pow_le_pow_right₀ (le_of_lt phi_gt_one) (by omega)
        have h34 : 1 / phi ^ 3 + 1 / phi ^ 4 = 1 / phi ^ 2 := by
          rw [inv_phi_cubed, inv_phi_pow4, inv_phi_sq]; ring
        linarith [inv_phi_sq_lt_inv_phi, inv_phi_lt_one]
      linarith
    linarith
  -- Multiply: |m^2 - m*j - j^2| < 1
  have hfac : (((m : ℤ) ^ 2 - (m : ℤ) * j - j ^ 2 : ℤ) : ℝ) =
      ((m : ℝ) - (j : ℝ) * phi) * ((m : ℝ) + (j : ℝ) / phi) := by
    push_cast
    have hjdiv : (j : ℝ) / phi = (j : ℝ) * (phi - 1) := by
      rw [div_eq_mul_inv, ← one_div, inv_phi]
    rw [hjdiv]
    have hsq := phi_sq
    nlinarith
  have hprod : |(((m : ℤ) ^ 2 - (m : ℤ) * j - j ^ 2 : ℤ) : ℝ)| < 1 := by
    rw [hfac, abs_mul]
    have hmul1 : |(m : ℝ) - (j : ℝ) * phi| * |(m : ℝ) + (j : ℝ) / phi| ≤
        (1 / phi ^ (k - 1)) * |(m : ℝ) + (j : ℝ) / phi| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hmul2 : (1 / phi ^ (k - 1)) * |(m : ℝ) + (j : ℝ) / phi| <
        (1 / phi ^ (k - 1)) * phi ^ (k - 1) :=
      mul_lt_mul_of_pos_left h2 (by positivity)
    have hcancel : 1 / phi ^ (k - 1) * phi ^ (k - 1) = 1 :=
      one_div_mul_cancel (pow_ne_zero _ (ne_of_gt hpos))
    linarith
  have hnorm_zero : (m : ℤ) ^ 2 - (m : ℤ) * j - j ^ 2 = 0 := by
    have hlt1 : |((m : ℤ) ^ 2 - (m : ℤ) * j - j ^ 2)| < 1 := by exact_mod_cast hprod
    rw [abs_lt] at hlt1
    omega
  have hzero_fac : ((m : ℝ) - (j : ℝ) * phi) * ((m : ℝ) + (j : ℝ) / phi) = 0 := by
    rw [← hfac]
    exact_mod_cast hnorm_zero
  rcases mul_eq_zero.mp hzero_fac with hA | hB
  · have : (m : ℝ) / phi = (j : ℝ) := by field_simp [ne_of_gt hpos]; linarith
    exact nat_div_phi_ne_int hm1 j this
  · have hjdiv : (j : ℝ) / phi = (j : ℝ) * (phi - 1) := by
      rw [div_eq_mul_inv, ← one_div, inv_phi]
    rw [hjdiv] at hB
    have hcomb : ((m - j : ℤ) : ℝ) + (j : ℝ) * phi = 0 := by push_cast; linarith
    exact linear_comb_phi_ne_zero (by by_cases hj : j = 0 <;> [left; right] <;> omega) hcomb

private lemma inWL_fib {k : ℕ} (hk : 2 ≤ k) : inWL (Nat.fib k) ↔ Even k := by
  have hfk_pos : 1 ≤ Nat.fib k := by
    have : Nat.fib 2 ≤ Nat.fib k := Nat.fib_mono hk
    simpa using this
  rw [inWL_iff_u hfk_pos]
  unfold u
  have harg : (((Nat.fib k + 1 : ℕ) : ℝ) / phi) =
      (Nat.fib (k - 1) : ℝ) + (1 / phi + (-1 : ℝ) ^ (k - 1) / phi ^ k) := by
    push_cast; rw [add_div, fib_div_phi k (by omega)]; ring
  rw [harg]
  have hpk_le : 1 / phi ^ k ≤ 1 / phi ^ 2 :=
    one_div_le_one_div_of_le (pow_pos phi_pos 2) (pow_le_pow_right₀ (le_of_lt phi_gt_one) hk)
  have hpk_pos : 0 < 1 / phi ^ k := div_pos one_pos (pow_pos phi_pos k)
  rcases Nat.even_or_odd k with hev | hodd
  · have hodd1 : Odd (k - 1) := by rcases hev with ⟨j, rfl⟩; exact ⟨j - 1, by omega⟩
    rw [Odd.neg_one_pow hodd1]
    have hval_lo : 0 < 1 / phi + (-1 : ℝ) / phi ^ k := by
      rw [neg_div]; linarith [inv_phi_sq_lt_inv_phi]
    have hval_hi : 1 / phi + (-1 : ℝ) / phi ^ k < 1 / phi := by
      rw [neg_div]; linarith
    have hfr : Int.fract ((Nat.fib (k - 1) : ℝ) + (1 / phi + (-1 : ℝ) / phi ^ k)) =
        1 / phi + (-1 : ℝ) / phi ^ k := by
      rw [Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨le_of_lt hval_lo, lt_trans hval_hi inv_phi_lt_one⟩]
    rw [hfr]; exact iff_of_true hval_hi hev
  · have hev1 : Even (k - 1) := by rcases hodd with ⟨j, rfl⟩; exact ⟨j, by omega⟩
    rw [Even.neg_one_pow hev1]
    have hk3 : 3 ≤ k := by rcases hodd with ⟨j, rfl⟩; omega
    have hpk_lt : 1 / phi ^ k < 1 / phi ^ 2 := by
      have : phi ^ 2 < phi ^ k := pow_lt_pow_right₀ phi_gt_one (by omega)
      exact one_div_lt_one_div_of_lt (pow_pos phi_pos 2) this
    have hval_hi : 1 / phi + 1 / phi ^ k < 1 := by linarith [inv_phi_add_inv_phi_sq]
    have hfr : Int.fract ((Nat.fib (k - 1) : ℝ) + (1 / phi + 1 / phi ^ k)) =
        1 / phi + 1 / phi ^ k := by
      rw [Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by linarith [inv_phi_pos], hval_hi⟩]
    rw [hfr]
    have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
    exact iff_of_false (by linarith) hnot

private lemma inWL_fib_add {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hr2 : r < Nat.fib (k - 1)) :
    inWL (Nat.fib k + r) ↔ inWL r := by
  have hk3 : 3 ≤ k := by
    by_contra hlt; push_neg at hlt
    have : k = 2 := by omega
    subst this; simp at hr2; omega
  rw [inWL_iff_u (by omega), inWL_iff_u hr1]
  unfold u
  have harg : (((Nat.fib k + r + 1 : ℕ) : ℝ) / phi) =
      (Nat.fib (k - 1) : ℝ) + (((r + 1 : ℕ) : ℝ) / phi + (-1 : ℝ) ^ (k - 1) / phi ^ k) := by
    push_cast; rw [add_div, add_div, fib_div_phi k (by omega)]; ring
  rw [harg, Int.fract_natCast_add]
  set eps := (-1 : ℝ) ^ (k - 1) / phi ^ k
  have heps : |eps| = 1 / phi ^ k := by
    simp only [eps, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (pow_pos phi_pos k)]
  -- By norm bound, fract((r+1)/phi) is strictly more than 1/phi^k away from 0, 1/phi, and 1!
  set x := ((r + 1 : ℕ) : ℝ) / phi
  have hgap0 : 1 / phi ^ k < Int.fract x := by
    have h := abs_div_phi_sub_int_gt hk3 (by omega : 1 ≤ r + 1) (by omega) ⌊x⌋
    have hxfr : ((r + 1 : ℕ) : ℝ) / phi - (⌊x⌋ : ℝ) = Int.fract x := by
      simp only [x, Int.fract]
    rw [hxfr, abs_of_nonneg (Int.fract_nonneg x)] at h
    exact h
  have hgap1 : 1 / phi ^ k < 1 - Int.fract x := by
    have h := abs_div_phi_sub_int_gt hk3 (by omega : 1 ≤ r + 1) (by omega) (⌊x⌋ + 1)
    have heq : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract x) := by
      rw [Int.fract]; push_cast; ring
    rw [heq, abs_neg, abs_of_pos (by linarith [Int.fract_lt_one x])] at h
    exact h
  have hgap_inv : 1 / phi ^ k < |Int.fract x - 1 / phi| := by
    have h := abs_div_phi_sub_int_gt hk3 hr1 (by omega) ⌊x⌋
    have heq : (r : ℝ) / phi - (⌊x⌋ : ℝ) = Int.fract x - 1 / phi := by
      rw [Int.fract]; simp only [x]; push_cast; ring
    rwa [heq] at h
  have hfr_eq : Int.fract (x + eps) = Int.fract x + eps := by
    have hlo : 0 ≤ Int.fract x + eps := by linarith [neg_abs_le eps]
    have hhi : Int.fract x + eps < 1 := by linarith [le_abs_self eps]
    have hfl : ⌊x + eps⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      have : x + eps = (⌊x⌋ : ℝ) + (Int.fract x + eps) := by rw [Int.fract]; ring
      constructor <;> linarith
    rw [Int.fract, hfl, Int.fract]; ring
  rw [hfr_eq]
  rcases lt_or_gt_of_ne (u_ne_inv_phi hr1) with hlt | hgt
  · have hlt' : Int.fract x < 1 / phi := hlt
    rw [abs_of_neg (by linarith)] at hgap_inv
    have hlt2 : Int.fract x + eps < 1 / phi := by linarith [le_abs_self eps]
    exact iff_of_true hlt2 hlt'
  · have hgt' : 1 / phi < Int.fract x := hgt
    rw [abs_of_pos (by linarith)] at hgap_inv
    have : 1 / phi < Int.fract x + eps := by linarith [neg_abs_le eps]
    constructor <;> intro h <;> linarith

private lemma S_fib_add {k r : ℕ} (hk : 2 ≤ k) (hr : r < Nat.fib (k - 1)) :
    S (Nat.fib k + r) = S (Nat.fib k) + (-1 : ℤ) ^ (Nat.fib k) * (S r - 1) := by
  induction r with
  | zero =>
    simp [S_zero]
  | succ r ih =>
    have hr' : r < Nat.fib (k - 1) := by omega
    rw [show Nat.fib k + (r + 1) = (Nat.fib k + r) + 1 by omega, S_succ, S_succ, ih hr']
    have hwl : inWL (Nat.fib k + r + 1) ↔ inWL (r + 1) := by
      rw [show Nat.fib k + r + 1 = Nat.fib k + (r + 1) by omega]
      exact inWL_fib_add hk (by omega) hr
    have hpow : (-1 : ℤ) ^ (Nat.fib k + r + 1) = (-1 : ℤ) ^ (Nat.fib k) * (-1 : ℤ) ^ (r + 1) := by
      rw [show Nat.fib k + r + 1 = Nat.fib k + (r + 1) by omega, pow_add]
    by_cases h : inWL (r + 1)
    · rw [if_pos (hwl.mpr h), if_pos h, hpow]; ring
    · rw [if_neg (fun h' => h (hwl.mp h')), if_neg h]; ring

private lemma fib_mod_two (k : ℕ) : Nat.fib k % 2 = if k % 3 = 0 then 0 else 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | n + 3 =>
      rw [Nat.fib_add_two, Nat.fib_add_two]
      have h1 := ih (n + 1) (by omega)
      have h2 := ih n (by omega)
      split_ifs at h1 h2 ⊢ <;> omega

private lemma neg_one_pow_fib (k : ℕ) :
    (-1 : ℤ) ^ (Nat.fib k) = if k % 3 = 0 then 1 else -1 := by
  have hm := fib_mod_two k
  split_ifs with h
  · rw [if_pos h] at hm
    exact Even.neg_one_pow (Nat.even_iff.mpr hm)
  · rw [if_neg h] at hm
    exact Odd.neg_one_pow (Nat.odd_iff.mpr hm)

private def SF_val (k : ℕ) : ℤ :=
  match k % 6 with
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => -1
  | _ => 0

private lemma S_fib (k : ℕ) (hk : 2 ≤ k) : S (Nat.fib k) = SF_val k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k 4 with hsmall | hbig
    · have : k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl
      · -- k = 2, F_2 = 1
        rw [show Nat.fib 2 = 1 from rfl, S_succ, S_zero]
        have h1 : inWL 1 := inWL_one
        simp [h1, SF_val]
      · -- k = 3, F_3 = 2
        rw [show Nat.fib 3 = 2 from rfl, S_succ, S_succ, S_zero]
        have h1 : inWL 1 := inWL_one
        have h2 : ¬ inWL 2 := by
          have h := inWL_fib (k := 3) (by omega)
          rw [show Nat.fib 3 = 2 from rfl] at h
          intro hw; exact (by decide : ¬ Even 3) (h.mp hw)
        simp [h1, h2, SF_val]
    · -- k >= 4: F_k = F_{k-1} + F_{k-2}, so S(F_k) = S(F_{k-1} + (F_{k-2} - 1)) + term(F_k)
      have hfk_eq : Nat.fib k = Nat.fib (k - 1) + (Nat.fib (k - 2) - 1) + 1 := by
        have hf : Nat.fib k = Nat.fib (k - 1) + Nat.fib (k - 2) := by
          have hk' : k = (k - 2) + 2 := by omega
          conv_lhs => rw [hk', Nat.fib_add_two]
          rw [show k - 2 + 1 = k - 1 by omega, add_comm]
        have hpos : 1 ≤ Nat.fib (k - 2) := by
          have := Nat.fib_mono (show 2 ≤ k - 2 by omega); simpa using this
        omega
      have hprev : S (Nat.fib (k - 2) - 1) = S (Nat.fib (k - 2)) -
          @ite ℤ (inWL (Nat.fib (k - 2))) (Classical.propDecidable _)
            ((-1 : ℤ) ^ (Nat.fib (k - 2))) 0 := by
        have hpos : 1 ≤ Nat.fib (k - 2) := by
          have := Nat.fib_mono (show 2 ≤ k - 2 by omega); simpa using this
        have h := S_succ (Nat.fib (k - 2) - 1)
        rw [show Nat.fib (k - 2) - 1 + 1 = Nat.fib (k - 2) by omega] at h
        linarith
      have hstep : S (Nat.fib k) =
          S (Nat.fib (k - 1) + (Nat.fib (k - 2) - 1)) +
          @ite ℤ (inWL (Nat.fib k)) (Classical.propDecidable _) ((-1 : ℤ) ^ (Nat.fib k)) 0 := by
        have h := S_succ (Nat.fib (k - 1) + (Nat.fib (k - 2) - 1))
        rwa [← hfk_eq] at h
      have hlt : Nat.fib (k - 2) - 1 < Nat.fib (k - 1 - 1) := by
        rw [show k - 1 - 1 = k - 2 by omega]
        have hpos : 1 ≤ Nat.fib (k - 2) := by
          have := Nat.fib_mono (show 2 ≤ k - 2 by omega); simpa using this
        omega
      rw [hstep, S_fib_add (k := k - 1) (by omega) hlt, hprev,
          ih (k - 1) (by omega) (by omega), ih (k - 2) (by omega) (by omega),
          neg_one_pow_fib, neg_one_pow_fib, neg_one_pow_fib]
      have hw1 : inWL (Nat.fib k) ↔ k % 2 = 0 := by
        rw [inWL_fib hk, Nat.even_iff]
      have hw2 : inWL (Nat.fib (k - 2)) ↔ (k - 2) % 2 = 0 := by
        rw [inWL_fib (by omega), Nat.even_iff]
      have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
        omega
      rcases hmod with h | h | h | h | h | h
      · have h1 : (k - 1) % 6 = 5 := by omega
        have h2 : (k - 2) % 6 = 4 := by omega
        have h3 : k % 3 = 0 := by omega
        have h4 : (k - 1) % 3 ≠ 0 := by omega
        have h5 : (k - 2) % 3 ≠ 0 := by omega
        have h6 : k % 2 = 0 := by omega
        have h7 : (k - 2) % 2 = 0 := by omega
        simp [SF_val, h, h1, h2, h3, h4, h5, hw1.mpr h6, hw2.mpr h7]
      · have h1 : (k - 1) % 6 = 0 := by omega
        have h2 : (k - 2) % 6 = 5 := by omega
        have h3 : k % 3 ≠ 0 := by omega
        have h4 : (k - 1) % 3 = 0 := by omega
        have h5 : (k - 2) % 3 ≠ 0 := by omega
        have h6 : k % 2 ≠ 0 := by omega
        have h7 : (k - 2) % 2 ≠ 0 := by omega
        simp [SF_val, h, h1, h2, h3, h4, h5, hw1, hw2, h6, h7]
      · have h1 : (k - 1) % 6 = 1 := by omega
        have h2 : (k - 2) % 6 = 0 := by omega
        have h3 : k % 3 ≠ 0 := by omega
        have h4 : (k - 1) % 3 ≠ 0 := by omega
        have h5 : (k - 2) % 3 = 0 := by omega
        have h6 : k % 2 = 0 := by omega
        have h7 : (k - 2) % 2 = 0 := by omega
        simp [SF_val, h, h1, h2, h3, h4, h5, hw1.mpr h6, hw2.mpr h7]
      · have h1 : (k - 1) % 6 = 2 := by omega
        have h2 : (k - 2) % 6 = 1 := by omega
        have h3 : k % 3 = 0 := by omega
        have h4 : (k - 1) % 3 ≠ 0 := by omega
        have h5 : (k - 2) % 3 ≠ 0 := by omega
        have h6 : k % 2 ≠ 0 := by omega
        have h7 : (k - 2) % 2 ≠ 0 := by omega
        simp [SF_val, h, h1, h2, h3, h4, h5, hw1, hw2, h6, h7]
      · have h1 : (k - 1) % 6 = 3 := by omega
        have h2 : (k - 2) % 6 = 2 := by omega
        have h3 : k % 3 ≠ 0 := by omega
        have h4 : (k - 1) % 3 = 0 := by omega
        have h5 : (k - 2) % 3 ≠ 0 := by omega
        have h6 : k % 2 = 0 := by omega
        have h7 : (k - 2) % 2 = 0 := by omega
        simp [SF_val, h, h1, h2, h3, h4, h5, hw1.mpr h6, hw2.mpr h7]
      · have h1 : (k - 1) % 6 = 4 := by omega
        have h2 : (k - 2) % 6 = 3 := by omega
        have h3 : k % 3 ≠ 0 := by omega
        have h4 : (k - 1) % 3 ≠ 0 := by omega
        have h5 : (k - 2) % 3 = 0 := by omega
        have h6 : k % 2 ≠ 0 := by omega
        have h7 : (k - 2) % 2 ≠ 0 := by omega
        simp [SF_val, h, h1, h2, h3, h4, h5, hw1, hw2, h6, h7]

/-! ## Section 5: Exact bounds on `S m` on `[0, F_k)` and Fibonacci identities for `a059973` -/

private def minS (k : ℕ) : ℤ :=
  if k ≤ 2 then 1
  else if k ≤ 4 then 0
  else
    let q : ℤ := (k / 6 : ℕ)
    match k % 6 with
    | 4 => -(2 * q)
    | 5 => -(2 * q + 1)
    | _ => -(2 * q - 1)

private def maxS (k : ℕ) : ℤ :=
  let q : ℤ := (k / 6 : ℕ)
  match k % 6 with
  | 0 => 2 * q - 1
  | 1 => 2 * q
  | _ => 2 * q + 1

private lemma S_bounds (k : ℕ) (hk : 2 ≤ k) :
    ∀ m < Nat.fib k, minS k ≤ S m ∧ S m ≤ maxS k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m hm
    rcases lt_or_ge k 6 with hsmall | hbig
    · have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      have hS0 : S 0 = 1 := S_zero
      have hS1 : S 1 = 0 := by
        rw [show (1 : ℕ) = Nat.fib 2 from rfl, S_fib 2 (by omega)]; rfl
      have hS2 : S 2 = 0 := by
        rw [show (2 : ℕ) = Nat.fib 3 from rfl, S_fib 3 (by omega)]; rfl
      have hS3 : S 3 = -1 := by
        rw [show (3 : ℕ) = Nat.fib 4 from rfl, S_fib 4 (by omega)]; rfl
      have hS4 : S 4 = 0 := by
        have h := S_fib_add (k := 4) (r := 1) (by omega) (by decide)
        rw [show Nat.fib 4 + 1 = 4 from rfl, S_fib 4 (by omega), hS1] at h
        rw [show Nat.fib 4 = 3 from rfl] at h
        norm_num [SF_val] at h; exact h
      rcases this with rfl | rfl | rfl | rfl
      · have : m = 0 := by have : Nat.fib 2 = 1 := rfl; omega
        subst this; simp [hS0, minS, maxS]
      · have : m = 0 ∨ m = 1 := by have : Nat.fib 3 = 2 := rfl; omega
        rcases this with rfl | rfl <;> simp [hS0, hS1, minS, maxS]
      · have : m = 0 ∨ m = 1 ∨ m = 2 := by have : Nat.fib 4 = 3 := rfl; omega
        rcases this with rfl | rfl | rfl <;> simp [hS0, hS1, hS2, minS, maxS]
      · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
          have : Nat.fib 5 = 5 := rfl; omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;>
          simp [hS0, hS1, hS2, hS3, hS4, minS, maxS]
    · -- k >= 6: split m < F_{k-1} vs F_{k-1} <= m < F_k
      have hfk : Nat.fib k = Nat.fib (k - 1) + Nat.fib (k - 2) := by
        have hk' : k = (k - 2) + 2 := by omega
        conv_lhs => rw [hk', Nat.fib_add_two]
        rw [show k - 2 + 1 = k - 1 by omega, add_comm]
      by_cases hlt : m < Nat.fib (k - 1)
      · have h1 := ih (k - 1) (by omega) (by omega) m hlt
        -- Check minS k <= minS (k - 1) and maxS (k - 1) <= maxS k
        have hmin : minS k ≤ minS (k - 1) := by
          unfold minS
          have hk4 : ¬ k ≤ 2 ∧ ¬ k ≤ 4 := by omega
          have hk14 : ¬ (k - 1) ≤ 2 ∧ ¬ (k - 1) ≤ 4 := by omega
          simp only [hk4.1, hk4.2, hk14.1, hk14.2, ↓reduceIte]
          have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
            omega
          rcases hmod with h | h | h | h | h | h
          · have h1' : (k - 1) % 6 = 5 := by omega
            have hq : (k - 1) / 6 = k / 6 - 1 := by omega
            have hk6 : 1 ≤ k / 6 := by omega
            simp only [h, h1', hq]; omega
          · have h1' : (k - 1) % 6 = 0 := by omega
            have hq : (k - 1) / 6 = k / 6 := by omega
            simp only [h, h1', hq]; omega
          · have h1' : (k - 1) % 6 = 1 := by omega
            have hq : (k - 1) / 6 = k / 6 := by omega
            simp only [h, h1', hq]; omega
          · have h1' : (k - 1) % 6 = 2 := by omega
            have hq : (k - 1) / 6 = k / 6 := by omega
            simp only [h, h1', hq]; omega
          · have h1' : (k - 1) % 6 = 3 := by omega
            have hq : (k - 1) / 6 = k / 6 := by omega
            simp only [h, h1', hq]; omega
          · have h1' : (k - 1) % 6 = 4 := by omega
            have hq : (k - 1) / 6 = k / 6 := by omega
            simp only [h, h1', hq]; omega
        have hmax : maxS (k - 1) ≤ maxS k := by
          unfold maxS
          have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
            omega
          rcases hmod with h | h | h | h | h | h
          · have h1' : (k - 1) % 6 = 5 := by omega
            have hq : (k - 1) / 6 = k / 6 - 1 := by omega
            have hk6 : 1 ≤ k / 6 := by omega
            simp only [h, h1', hq]; omega
          · have h1' : (k - 1) % 6 = 0 := by omega
            have hq : (k - 1) / 6 = k / 6 := by omega
            simp only [h, h1', hq]; omega
          · have h1' : (k - 1) % 6 = 1 := by omega
            have hq : (k - 1) / 6 = k / 6 := by omega
            simp only [h, h1', hq]; omega
          · have h1' : (k - 1) % 6 = 2 := by omega
            have hq : (k - 1) / 6 = k / 6 := by omega
            simp only [h, h1', hq]; omega
          · have h1' : (k - 1) % 6 = 3 := by omega
            have hq : (k - 1) / 6 = k / 6 := by omega
            simp only [h, h1', hq]; omega
          · have h1' : (k - 1) % 6 = 4 := by omega
            have hq : (k - 1) / 6 = k / 6 := by omega
            simp only [h, h1', hq]; omega
        exact ⟨le_trans hmin h1.1, le_trans h1.2 hmax⟩
      · -- m = F_{k-1} + r with r < F_{k-2}
        set r := m - Nat.fib (k - 1)
        have hr : r < Nat.fib (k - 2) := by omega
        have hm_eq : m = Nat.fib (k - 1) + r := by omega
        rw [hm_eq, S_fib_add (k := k - 1) (by omega) (by rwa [show k - 1 - 1 = k - 2 by omega]),
            S_fib (k - 1) (by omega), neg_one_pow_fib]
        have hr_bd := ih (k - 2) (by omega) (by omega) r hr
        have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
          omega
        rcases hmod with h | h | h | h | h | h
        · -- k = 6q (q >= 1): k-1 = 5 mod 6, k-2 = 4 mod 6
          have h1 : (k - 1) % 6 = 5 := by omega
          have h2 : (k - 2) % 6 = 4 := by omega
          have h3 : (k - 1) % 3 ≠ 0 := by omega
          have hq1 : (k - 2) / 6 = k / 6 - 1 := by omega
          simp only [SF_val, h1, if_neg h3, minS, maxS, h, h2, hq1] at hr_bd ⊢
          have hk6 : 1 ≤ k / 6 := by omega
          split_ifs at hr_bd ⊢ <;> omega
        · -- k = 6q + 1: k-1 = 0 mod 6, k-2 = 5 mod 6
          have h1 : (k - 1) % 6 = 0 := by omega
          have h2 : (k - 2) % 6 = 5 := by omega
          have h3 : (k - 1) % 3 = 0 := by omega
          have hq1 : (k - 2) / 6 = k / 6 - 1 := by omega
          simp only [SF_val, h1, if_pos h3, minS, maxS, h, h2, hq1] at hr_bd ⊢
          have hk6 : 1 ≤ k / 6 := by omega
          split_ifs at hr_bd ⊢ <;> omega
        · -- k = 6q + 2: k-1 = 1 mod 6, k-2 = 0 mod 6
          have h1 : (k - 1) % 6 = 1 := by omega
          have h2 : (k - 2) % 6 = 0 := by omega
          have h3 : (k - 1) % 3 ≠ 0 := by omega
          have hq1 : (k - 2) / 6 = k / 6 := by omega
          simp only [SF_val, h1, if_neg h3, minS, maxS, h, h2, hq1] at hr_bd ⊢
          have hk6 : 1 ≤ k / 6 := by omega
          split_ifs at hr_bd ⊢ <;> omega
        · -- k = 6q + 3: k-1 = 2 mod 6, k-2 = 1 mod 6
          have h1 : (k - 1) % 6 = 2 := by omega
          have h2 : (k - 2) % 6 = 1 := by omega
          have h3 : (k - 1) % 3 ≠ 0 := by omega
          have hq1 : (k - 2) / 6 = k / 6 := by omega
          simp only [SF_val, h1, if_neg h3, minS, maxS, h, h2, hq1] at hr_bd ⊢
          have hk6 : 1 ≤ k / 6 := by omega
          split_ifs at hr_bd ⊢ <;> omega
        · -- k = 6q + 4: k-1 = 3 mod 6, k-2 = 2 mod 6
          have h1 : (k - 1) % 6 = 3 := by omega
          have h2 : (k - 2) % 6 = 2 := by omega
          have h3 : (k - 1) % 3 = 0 := by omega
          have hq1 : (k - 2) / 6 = k / 6 := by omega
          simp only [SF_val, h1, if_pos h3, minS, maxS, h, h2, hq1] at hr_bd ⊢
          have hk6 : 1 ≤ k / 6 := by omega
          split_ifs at hr_bd ⊢ <;> omega
        · -- k = 6q + 5: k-1 = 4 mod 6, k-2 = 3 mod 6
          have h1 : (k - 1) % 6 = 4 := by omega
          have h2 : (k - 2) % 6 = 3 := by omega
          have h3 : (k - 1) % 3 ≠ 0 := by omega
          have hq1 : (k - 2) / 6 = k / 6 := by omega
          simp only [SF_val, h1, if_neg h3, minS, maxS, h, h2, hq1] at hr_bd ⊢
          have hk6 : 1 ≤ k / 6 := by omega
          split_ifs at hr_bd ⊢ <;> omega

/-! ### Section 5b: Exact Fibonacci identities for `a059973` -/

private lemma fib_3k_rec (k : ℕ) :
    Nat.fib (3 * (k + 2)) = 4 * Nat.fib (3 * (k + 1)) + Nat.fib (3 * k) := by
  have h1 : Nat.fib (3 * k + 2) = Nat.fib (3 * k) + Nat.fib (3 * k + 1) := Nat.fib_add_two
  have h2 : Nat.fib (3 * k + 3) = Nat.fib (3 * k + 1) + Nat.fib (3 * k + 2) := Nat.fib_add_two
  have h3 : Nat.fib (3 * k + 4) = Nat.fib (3 * k + 2) + Nat.fib (3 * k + 3) := Nat.fib_add_two
  have h4 : Nat.fib (3 * k + 5) = Nat.fib (3 * k + 3) + Nat.fib (3 * k + 4) := Nat.fib_add_two
  have h5 : Nat.fib (3 * k + 6) = Nat.fib (3 * k + 4) + Nat.fib (3 * k + 5) := Nat.fib_add_two
  rw [show 3 * (k + 2) = 3 * k + 6 by omega, show 3 * (k + 1) = 3 * k + 3 by omega]
  omega

private lemma a059973_even_eq (k : ℕ) : 2 * a059973 (2 * k) = Nat.fib (3 * k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      rw [show 2 * (n + 2) = (2 * n) + 4 by omega, a059973, mul_add]
      have h1 := ih (n + 1) (by omega)
      have h2 := ih n (by omega)
      rw [show 2 * n + 2 = 2 * (n + 1) by omega]
      rw [fib_3k_rec n]
      omega

private lemma lucas_3k_rec (k : ℕ) (hk : 1 ≤ k) :
    Nat.fib (3 * (k + 2) - 1) + Nat.fib (3 * (k + 2) + 1) =
      4 * (Nat.fib (3 * (k + 1) - 1) + Nat.fib (3 * (k + 1) + 1)) +
      (Nat.fib (3 * k - 1) + Nat.fib (3 * k + 1)) := by
  have hstep : ∀ m : ℕ, Nat.fib (m + 6) = 4 * Nat.fib (m + 3) + Nat.fib m := by
    intro m
    have h1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have h2 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have h3 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    have h4 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
    have h5 : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
    omega
  have hA := hstep (3 * k - 1)
  have hB := hstep (3 * k + 1)
  rw [show 3 * k - 1 + 6 = 3 * (k + 2) - 1 by omega,
      show 3 * k - 1 + 3 = 3 * (k + 1) - 1 by omega] at hA
  rw [show 3 * k + 1 + 6 = 3 * (k + 2) + 1 by omega,
      show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by omega] at hB
  omega

private lemma a059973_odd_eq (k : ℕ) (hk : 1 ≤ k) :
    2 * a059973 (2 * k + 1) = Nat.fib (3 * k - 1) + Nat.fib (3 * k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      rw [show 2 * (n + 3) + 1 = (2 * (n + 1) + 1) + 4 by omega, a059973, mul_add]
      have h1 := ih (n + 2) (by omega) (by omega)
      have h2 := ih (n + 1) (by omega) (by omega)
      rw [show 2 * (n + 1) + 1 + 2 = 2 * (n + 2) + 1 by omega]
      have hL := lucas_3k_rec (n + 1) (by omega)
      rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at hL
      omega

private lemma a059973_4n_sub_1_step (n : ℕ) (hn : 1 ≤ n) :
    a059973 (4 * n + 3) = Nat.fib (6 * n + 3) + a059973 (4 * n) := by
  have h1 := a059973_odd_eq (2 * n + 1) (by omega)
  have h2 := a059973_even_eq (2 * n)
  rw [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega,
      show 3 * (2 * n + 1) - 1 = 6 * n + 2 by omega,
      show 3 * (2 * n + 1) + 1 = 6 * n + 4 by omega] at h1
  rw [show 2 * (2 * n) = 4 * n by omega, show 3 * (2 * n) = 6 * n by omega] at h2
  have hf1 : Nat.fib (6 * n + 2) = Nat.fib (6 * n) + Nat.fib (6 * n + 1) := Nat.fib_add_two
  have hf2 : Nat.fib (6 * n + 3) = Nat.fib (6 * n + 1) + Nat.fib (6 * n + 2) := Nat.fib_add_two
  have hf3 : Nat.fib (6 * n + 4) = Nat.fib (6 * n + 2) + Nat.fib (6 * n + 3) := Nat.fib_add_two
  omega

private lemma a059973_4n_step (n : ℕ) :
    a059973 (4 * n + 4) = Nat.fib (6 * n + 4) + Nat.fib (6 * n + 1) + a059973 (4 * n) := by
  have h1 := a059973_even_eq (2 * n + 2)
  have h2 := a059973_even_eq (2 * n)
  rw [show 2 * (2 * n + 2) = 4 * n + 4 by omega, show 3 * (2 * n + 2) = 6 * n + 6 by omega] at h1
  rw [show 2 * (2 * n) = 4 * n by omega, show 3 * (2 * n) = 6 * n by omega] at h2
  have hf1 : Nat.fib (6 * n + 2) = Nat.fib (6 * n) + Nat.fib (6 * n + 1) := Nat.fib_add_two
  have hf2 : Nat.fib (6 * n + 3) = Nat.fib (6 * n + 1) + Nat.fib (6 * n + 2) := Nat.fib_add_two
  have hf3 : Nat.fib (6 * n + 4) = Nat.fib (6 * n + 2) + Nat.fib (6 * n + 3) := Nat.fib_add_two
  have hf4 : Nat.fib (6 * n + 5) = Nat.fib (6 * n + 3) + Nat.fib (6 * n + 4) := Nat.fib_add_two
  have hf5 : Nat.fib (6 * n + 6) = Nat.fib (6 * n + 4) + Nat.fib (6 * n + 5) := Nat.fib_add_two
  omega

/-! ## Section 6: Exact record properties of `a059973(4n-1)-1` and `a059973(4n)-1` -/

private lemma record_properties (n : ℕ) (hn : 1 ≤ n) :
    let p := a059973 (4 * n - 1) - 1
    let q := a059973 (4 * n) - 1
    (p < Nat.fib (6 * n - 2) ∧ Odd p ∧ inWL p ∧ S p = -((2 * n - 2 : ℕ) : ℤ) ∧
      ∀ m < p, -((2 * n - 3 : ℤ)) ≤ S m) ∧
    (q < Nat.fib (6 * n - 1) ∧ Odd q ∧ inWL q ∧ S q = -((2 * n - 1 : ℕ) : ℤ) ∧
      ∀ m < q, -((2 * n - 2 : ℤ)) ≤ S m) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · -- Base case n = 1: p = 1, q = 3
      dsimp only
      have hp : a059973 3 - 1 = 1 := rfl
      have hq : a059973 4 - 1 = 3 := rfl
      have hf4 : Nat.fib 4 = 3 := rfl
      have hf5 : Nat.fib 5 = 5 := rfl
      rw [hp, hq, hf4, hf5]
      have hS0 : S 0 = 1 := S_zero
      have hS1 : S 1 = 0 := by
        rw [show (1 : ℕ) = Nat.fib 2 from rfl, S_fib 2 (by omega)]; rfl
      have hS2 : S 2 = 0 := by
        rw [show (2 : ℕ) = Nat.fib 3 from rfl, S_fib 3 (by omega)]; rfl
      have hS3 : S 3 = -1 := by
        rw [show (3 : ℕ) = Nat.fib 4 from rfl, S_fib 4 (by omega)]; rfl
      have hwl3 : inWL 3 := by
        rw [show (3 : ℕ) = Nat.fib 4 from rfl, inWL_fib (by omega)]; exact ⟨2, rfl⟩
      refine ⟨⟨by omega, ⟨0, rfl⟩, inWL_one, by simpa using hS1, ?_⟩,
              ⟨by omega, ⟨1, rfl⟩, hwl3, by simpa using hS3, ?_⟩⟩
      · intro m hm; have : m = 0 := by omega
        subst this; rw [hS0]; omega
      · intro m hm; have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases this with rfl | rfl | rfl <;> [rw [hS0]; rw [hS1]; rw [hS2]] <;> omega
    · -- Inductive step n = k + 1, k >= 1
      have ⟨_, hq_lt, hq_odd, hq_wl, hq_S, hq_min⟩ := ih hk
      dsimp only
      set qprev := a059973 (4 * k) - 1
      have hqprev_pos : 1 ≤ a059973 (4 * k) := by
        have h := a059973_even_eq (2 * k)
        rw [show 2 * (2 * k) = 4 * k by omega] at h
        have hf : 1 ≤ Nat.fib (3 * (2 * k)) := by
          have := Nat.fib_mono (show 2 ≤ 3 * (2 * k) by omega); simpa using this
        omega
      have hp_eq : a059973 (4 * (k + 1) - 1) - 1 = Nat.fib (6 * k + 3) + qprev := by
        rw [show 4 * (k + 1) - 1 = 4 * k + 3 by omega, a059973_4n_sub_1_step k hk]
        omega
      have hq_eq : a059973 (4 * (k + 1)) - 1 =
          Nat.fib (6 * k + 4) + (Nat.fib (6 * k + 1) + qprev) := by
        rw [show 4 * (k + 1) = 4 * k + 4 by omega, a059973_4n_step k]
        omega
      have hqprev_lt1 : qprev < Nat.fib (6 * k) := by
        exact lt_of_lt_of_le hq_lt (Nat.fib_mono (by omega))
      have hqprev_lt2 : qprev < Nat.fib (6 * k + 2) := by
        exact lt_of_lt_of_le hq_lt (Nat.fib_mono (by omega))
      have hmid_lt : Nat.fib (6 * k + 1) + qprev < Nat.fib (6 * k + 3) := by
        have hf : Nat.fib (6 * k + 3) = Nat.fib (6 * k + 1) + Nat.fib (6 * k + 2) := Nat.fib_add_two
        have hf2 : Nat.fib (6 * k + 2) = Nat.fib (6 * k) + Nat.fib (6 * k + 1) := Nat.fib_add_two
        omega
      have hp_lt : a059973 (4 * (k + 1) - 1) - 1 < Nat.fib (6 * (k + 1) - 2) := by
        rw [hp_eq, show 6 * (k + 1) - 2 = 6 * k + 4 by omega]
        have hf : Nat.fib (6 * k + 4) = Nat.fib (6 * k + 2) + Nat.fib (6 * k + 3) := Nat.fib_add_two
        omega
      have hq_lt' : a059973 (4 * (k + 1)) - 1 < Nat.fib (6 * (k + 1) - 1) := by
        rw [hq_eq, show 6 * (k + 1) - 1 = 6 * k + 5 by omega]
        have hf : Nat.fib (6 * k + 5) = Nat.fib (6 * k + 3) + Nat.fib (6 * k + 4) := Nat.fib_add_two
        omega
      have hp_odd : Odd (a059973 (4 * (k + 1) - 1) - 1) := by
        rw [hp_eq]
        have hev : Even (Nat.fib (6 * k + 3)) := Nat.even_iff.mpr (by rw [fib_mod_two]; simp; omega)
        exact hev.add_odd hq_odd
      have hq_odd' : Odd (a059973 (4 * (k + 1)) - 1) := by
        rw [hq_eq]
        have ho1 : Odd (Nat.fib (6 * k + 4)) := Nat.odd_iff.mpr (by rw [fib_mod_two]; simp; omega)
        have ho2 : Odd (Nat.fib (6 * k + 1)) := Nat.odd_iff.mpr (by rw [fib_mod_two]; simp; omega)
        have hev : Even (Nat.fib (6 * k + 1) + qprev) := ho2.add_odd hq_odd
        exact ho1.add_even hev
      have hqprev_ge1 : 1 ≤ qprev := by rcases hq_odd with ⟨t, ht⟩; omega
      have hp_wl : inWL (a059973 (4 * (k + 1) - 1) - 1) := by
        rw [hp_eq, inWL_fib_add (by omega) hqprev_ge1 hqprev_lt2]; exact hq_wl
      have hq_wl' : inWL (a059973 (4 * (k + 1)) - 1) := by
        rw [hq_eq, inWL_fib_add (by omega) (by omega) hmid_lt,
            inWL_fib_add (by omega) hqprev_ge1 hqprev_lt1]
        exact hq_wl
      have hp_S : S (a059973 (4 * (k + 1) - 1) - 1) = -((2 * (k + 1) - 2 : ℕ) : ℤ) := by
        rw [hp_eq, S_fib_add (k := 6 * k + 3) (by omega) (by simpa using hqprev_lt2),
            S_fib (6 * k + 3) (by omega), neg_one_pow_fib, hq_S]
        have hm6 : (6 * k + 3) % 6 = 3 := by omega
        have hm3 : (6 * k + 3) % 3 = 0 := by omega
        simp only [SF_val, hm6, if_pos hm3]
        omega
      have hmid_S : S (Nat.fib (6 * k + 1) + qprev) = ((2 * k + 1 : ℕ) : ℤ) := by
        rw [S_fib_add (k := 6 * k + 1) (by omega) (by simpa using hqprev_lt1),
            S_fib (6 * k + 1) (by omega), neg_one_pow_fib, hq_S]
        have hm6 : (6 * k + 1) % 6 = 1 := by omega
        have hm3 : (6 * k + 1) % 3 ≠ 0 := by omega
        simp only [SF_val, hm6, if_neg hm3]
        omega
      have hq_S' : S (a059973 (4 * (k + 1)) - 1) = -((2 * (k + 1) - 1 : ℕ) : ℤ) := by
        rw [hq_eq, S_fib_add (k := 6 * k + 4) (by omega) (by simpa using hmid_lt),
            S_fib (6 * k + 4) (by omega), neg_one_pow_fib, hmid_S]
        have hm6 : (6 * k + 4) % 6 = 4 := by omega
        have hm3 : (6 * k + 4) % 3 ≠ 0 := by omega
        simp only [SF_val, hm6, if_neg hm3]
        omega
      -- Minimality of p: for m < F_{6k+3} + qprev, S m >= -(2k - 1)
      have hp_min : ∀ m < a059973 (4 * (k + 1) - 1) - 1, -((2 * (k + 1) - 3 : ℤ)) ≤ S m := by
        intro m hm
        rw [hp_eq] at hm
        by_cases hlt : m < Nat.fib (6 * k + 3)
        · have hbd := (S_bounds (6 * k + 3) (by omega) m hlt).1
          unfold minS at hbd
          have h1 : ¬ 6 * k + 3 ≤ 2 ∧ ¬ 6 * k + 3 ≤ 4 := by omega
          have h2 : (6 * k + 3) % 6 = 3 := by omega
          have h3 : (6 * k + 3) / 6 = k := by omega
          simp only [h1.1, h1.2, ↓reduceIte, h2, h3] at hbd
          omega
        · set r := m - Nat.fib (6 * k + 3)
          have hr : r < qprev := by omega
          have hm_eq : m = Nat.fib (6 * k + 3) + r := by omega
          rw [hm_eq, S_fib_add (k := 6 * k + 3) (by omega)
                (by rw [show 6 * k + 3 - 1 = 6 * k + 2 by omega]; exact lt_trans hr hqprev_lt2),
              S_fib (6 * k + 3) (by omega), neg_one_pow_fib]
          have hm6 : (6 * k + 3) % 6 = 3 := by omega
          have hm3 : (6 * k + 3) % 3 = 0 := by omega
          simp only [SF_val, hm6, if_pos hm3]
          have := hq_min r hr
          omega
      -- Minimality of q: for m < F_{6k+4} + F_{6k+1} + qprev, S m >= -(2k)
      have hq_min' : ∀ m < a059973 (4 * (k + 1)) - 1, -((2 * (k + 1) - 2 : ℤ)) ≤ S m := by
        intro m hm
        rw [hq_eq] at hm
        by_cases hlt : m < Nat.fib (6 * k + 4)
        · have hbd := (S_bounds (6 * k + 4) (by omega) m hlt).1
          unfold minS at hbd
          have h1 : ¬ 6 * k + 4 ≤ 2 ∧ ¬ 6 * k + 4 ≤ 4 := by omega
          have h2 : (6 * k + 4) % 6 = 4 := by omega
          have h3 : (6 * k + 4) / 6 = k := by omega
          simp only [h1.1, h1.2, ↓reduceIte, h2, h3] at hbd
          omega
        · set r := m - Nat.fib (6 * k + 4)
          have hr : r < Nat.fib (6 * k + 1) + qprev := by omega
          have hm_eq : m = Nat.fib (6 * k + 4) + r := by omega
          rw [hm_eq, S_fib_add (k := 6 * k + 4) (by omega)
                (by rw [show 6 * k + 4 - 1 = 6 * k + 3 by omega]; exact lt_trans hr hmid_lt),
              S_fib (6 * k + 4) (by omega), neg_one_pow_fib]
          have hm6 : (6 * k + 4) % 6 = 4 := by omega
          have hm3 : (6 * k + 4) % 3 ≠ 0 := by omega
          simp only [SF_val, hm6, if_neg hm3]
          -- Need S r <= 2*k!
          by_cases hr1 : r < Nat.fib (6 * k + 1)
          · have hbd := (S_bounds (6 * k + 1) (by omega) r hr1).2
            unfold maxS at hbd
            have h2 : (6 * k + 1) % 6 = 1 := by omega
            have h3 : (6 * k + 1) / 6 = k := by omega
            simp only [h2, h3] at hbd
            omega
          · set r2 := r - Nat.fib (6 * k + 1)
            have hr2 : r2 < qprev := by omega
            have hr_eq : r = Nat.fib (6 * k + 1) + r2 := by omega
            rw [hr_eq, S_fib_add (k := 6 * k + 1) (by omega)
                  (by rw [show 6 * k + 1 - 1 = 6 * k by omega]; exact lt_trans hr2 hqprev_lt1),
                S_fib (6 * k + 1) (by omega), neg_one_pow_fib]
            have hm6' : (6 * k + 1) % 6 = 1 := by omega
            have hm3' : (6 * k + 1) % 3 ≠ 0 := by omega
            simp only [SF_val, hm6', if_neg hm3']
            have := hq_min r2 hr2
            omega
      exact ⟨⟨hp_lt, hp_odd, hp_wl, hp_S, hp_min⟩,
             ⟨hq_lt', hq_odd', hq_wl', hq_S', hq_min'⟩⟩

/-! ## Section 7: Final assembly of `main` -/

private theorem main_proved :
    ∀ n : ℕ, 1 ≤ n →
      IsLeast {m : ℕ | a179319 m = -((2 * n - 1 : ℕ) : ℤ)} (a059973 (4 * n - 1) - 1) ∧
      IsLeast {m : ℕ | a179319 m = -((2 * n : ℕ) : ℤ)} (a059973 (4 * n) - 1) := by
  intro n hn
  have ⟨⟨hp_lt, hp_odd, hp_wl, hp_S, hp_min⟩,
        ⟨hq_lt, hq_odd, hq_wl, hq_S, hq_min⟩⟩ := record_properties n hn
  have ha0 : a179319 0 = 1 := by
    unfold a179319; simp [inWL_zero, inWU_zero]
  constructor
  · constructor
    · change a179319 (a059973 (4 * n - 1) - 1) = -((2 * n - 1 : ℕ) : ℤ)
      rw [a179319_odd hp_odd, if_pos hp_wl, hp_S]; omega
    · intro m hm
      change a179319 m = -((2 * n - 1 : ℕ) : ℤ) at hm
      by_contra hlt
      push_neg at hlt
      rcases Nat.even_or_odd m with hev | hodd
      · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
        · rw [ha0] at hm; omega
        · have hm2 : 2 ≤ m := by rcases hev with ⟨j, rfl⟩; omega
          rcases a179319_even hev hm2 with h1 | h2
          · omega
          · have hmax := (S_bounds (6 * n - 2) (by omega) m (lt_trans hlt hp_lt)).2
            unfold maxS at hmax
            have h1' : (6 * n - 2) % 6 = 4 := by omega
            have h2' : (6 * n - 2) / 6 = n - 1 := by omega
            simp only [h1', h2'] at hmax
            omega
      · rw [a179319_odd hodd] at hm
        have hmin := hp_min m hlt
        split_ifs at hm <;> omega
  · constructor
    · change a179319 (a059973 (4 * n) - 1) = -((2 * n : ℕ) : ℤ)
      rw [a179319_odd hq_odd, if_pos hq_wl, hq_S]; omega
    · intro m hm
      change a179319 m = -((2 * n : ℕ) : ℤ) at hm
      by_contra hlt
      push_neg at hlt
      rcases Nat.even_or_odd m with hev | hodd
      · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
        · rw [ha0] at hm; omega
        · have hm2 : 2 ≤ m := by rcases hev with ⟨j, rfl⟩; omega
          rcases a179319_even hev hm2 with h1 | h2
          · omega
          · have hmax := (S_bounds (6 * n - 1) (by omega) m (lt_trans hlt hq_lt)).2
            unfold maxS at hmax
            have h1' : (6 * n - 1) % 6 = 5 := by omega
            have h2' : (6 * n - 1) / 6 = n - 1 := by omega
            simp only [h1', h2'] at hmax
            omega
      · rw [a179319_odd hodd] at hm
        have hmin := hq_min m hlt
        split_ifs at hm <;> omega

end OMA_Proof_a183556

theorem OMAParent.parentSolution : type_of% @OMA.S_oeis_a183556.main :=
  OMA_Proof_a183556.main_proved

theorem OMA.solution : OMA.R_oeis_a183556_R1.H2 := by
  have hp := OMAParent.parentSolution
  unfold OMA.R_oeis_a183556_R1.H2
  intro n hn
  exact (hp n hn).2
