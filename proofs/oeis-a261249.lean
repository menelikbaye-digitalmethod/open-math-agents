import OMAStatements.S_oeis_a261249
import Mathlib

open OMA.S_oeis_a261249

private lemma pow_parity {d : ℤ} (a : Pell.Solution₁ d) (hy : ((a.y : ℤ) : ZMod 2) = 1) (n : ℕ) :
    (((a ^ n).x : ℤ) : ZMod 2) = 1 + (d : ZMod 2) * n ∧ (((a ^ n).y : ℤ) : ZMod 2) = n := by
  have hx : ((a.x : ℤ) : ZMod 2) = 1 + (d : ZMod 2) := by
    have h := congrArg (Int.cast : ℤ → ZMod 2) a.prop_x
    push_cast at h; rw [hy] at h
    generalize ((a.x : ℤ) : ZMod 2) = X at h ⊢; generalize ((d : ℤ) : ZMod 2) = D at h ⊢; revert X D; decide
  induction n with
  | zero => simp [Pell.Solution₁.x_one, Pell.Solution₁.y_one]
  | succ n ih =>
    rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]; push_cast; rw [ih.1, ih.2, hx, hy]
    generalize ((d : ℤ) : ZMod 2) = D; generalize ((n : ℕ) : ZMod 2) = N; revert D N; decide

theorem OMA.solution : type_of% @OMA.S_oeis_a261249.main := by
  intro r hr hns
  have hns' : ¬ IsSquare (r : ℤ) := fun h => hns (Int.isSquare_natCast_iff.mp h)
  have ⟨hy0pos, x0, hx0⟩ : 0 < y0 r ∧ ∃ x : ℕ, x ^ 2 = r * y0 r ^ 2 + 1 := by
    obtain ⟨x, y, hxy, hy⟩ := Pell.exists_of_not_isSquare (d := (r : ℤ)) (by omega) hns'
    exact Nat.sInf_mem (s := {y : ℕ | 0 < y ∧ ∃ x : ℕ, x ^ 2 = r * y ^ 2 + 1})
      ⟨y.natAbs, Int.natAbs_pos.mpr hy, x.natAbs, by zify; rw [sq_abs, sq_abs]; linarith⟩
  have hmin : ∀ y x : ℕ, 0 < y → x ^ 2 = r * y ^ 2 + 1 → y0 r ≤ y := fun y x hy hx => Nat.sInf_le ⟨hy, x, hx⟩
  generalize y0 r = y at hy0pos hx0 hmin ⊢
  constructor
  · rintro ⟨m, hm⟩
    have e : x0 ^ 2 = 4 * (r * m ^ 2) + 1 := by rw [hx0, hm]; ring
    obtain ⟨k, rfl⟩ : ∃ k, x0 = 2 * k + 1 := by
      rcases Nat.even_or_odd' x0 with ⟨k, rfl | rfl⟩
      · have : 4 * k ^ 2 = 4 * (r * m ^ 2) + 1 := by rw [← e]; ring
        omega
      · exact ⟨k, rfl⟩
    have ekk : (k + 1) * k = r * m ^ 2 := by
      have : 4 * ((k + 1) * k) = 4 * (r * m ^ 2) := by nlinarith
      omega
    have hk1 : 1 ≤ k := by
      by_contra h; have : k = 0 := by omega
      subst this; nlinarith
    set g := Nat.gcd (k + 1) r; set u := (k + 1) / g; set h := r / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have cop : Nat.Coprime u h := Nat.coprime_div_gcd_div_gcd hg
    have hu' : k + 1 = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hr' : r = g * h := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hpos : 0 < h := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hr'; omega
    have e2 : u * k = h * m ^ 2 := Nat.eq_of_mul_eq_mul_left hg (by rw [← mul_assoc, ← hu', ← mul_assoc, ← hr', ekk])
    obtain ⟨v, hv⟩ : h ∣ k := cop.symm.dvd_of_dvd_mul_left ⟨m ^ 2, e2⟩
    have e3 : u * v = m ^ 2 := Nat.eq_of_mul_eq_mul_left hpos (by rw [← e2, hv]; ring)
    have hunit : IsUnit (gcd u v) := Nat.isUnit_iff.mpr
      (((by simp : Nat.Coprime (k + 1) k).coprime_dvd_left ⟨g, by rw [hu']; ring⟩).coprime_dvd_right ⟨h, by rw [hv]; ring⟩)
    obtain ⟨S, hS⟩ := exists_eq_pow_of_mul_eq_pow hunit e3
    obtain ⟨R, hR⟩ := exists_eq_pow_of_mul_eq_pow (a := v) (b := u) (c := m) (k := 2) (gcd_comm u v ▸ hunit) (mul_comm u v ▸ e3)
    have hmSR : m = S * R := Nat.pow_left_injective (n := 2) (by omega) (by dsimp; rw [← e3, hS, hR]; ring)
    have hg2 : 2 ≤ g := by
      by_contra hlt; have hg1 : g = 1 := by omega
      rw [hg1, one_mul] at hr' hu'
      have hR0 : 0 < R := by by_contra h0; rw [show R = 0 by omega] at hR; rw [hR] at hv; simp at hv; omega
      have hS1 : 1 ≤ S := by by_contra h0; rw [show S = 0 by omega] at hmSR; omega
      have := hmin R S hR0 (by rw [← hS, ← hR, hr', ← hv]; omega); nlinarith
    refine ⟨h, g, hpos, hg2, hr'.symm, (S : ℤ), (R : ℤ), ?_⟩
    have h1 : (k : ℤ) + 1 = g * S ^ 2 := by exact_mod_cast (show k + 1 = g * S ^ 2 by rw [hu', hS])
    have h2 : (k : ℤ) = h * R ^ 2 := by exact_mod_cast (show k = h * R ^ 2 by rw [hv, hR])
    linarith
  · rintro ⟨B, C, hB, hC, hCB, S, R, hSR⟩; by_contra hev
    obtain ⟨l, hl⟩ := Nat.not_even_iff_odd.mp hev
    obtain ⟨a₁, ha₁⟩ := Pell.IsFundamental.exists_of_not_isSquare (d := (r : ℤ)) (by omega) hns'
    have hprop : (x0 : ℤ) ^ 2 - r * (y : ℤ) ^ 2 = 1 := by
      have : ((x0 ^ 2 : ℕ) : ℤ) = ((r * y ^ 2 + 1 : ℕ) : ℤ) := by rw [hx0]
      push_cast at this; linarith
    have hle1 : a₁.y ≤ y := by
      have hx1 : (1 : ℤ) < x0 := by exact_mod_cast (by nlinarith : 1 < x0)
      simpa using ha₁.y_le_y (a := Pell.Solution₁.mk (x0 : ℤ) (y : ℤ) hprop) (by simpa using hx1) (by simpa using hy0pos)
    have hle2 : y ≤ a₁.y.natAbs := hmin _ a₁.x.natAbs (Int.natAbs_pos.mpr ha₁.2.1.ne') (by zify; rw [sq_abs, sq_abs]; linarith [a₁.prop])
    have hya : a₁.y = y := by have := Int.natAbs_of_nonneg ha₁.2.1.le; omega
    have hy1 : ((a₁.y : ℤ) : ZMod 2) = 1 := by rw [hya, hl]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
    have hrCB : (r : ℤ) = C * B := by exact_mod_cast hCB.symm
    have hη : (C * S ^ 2 + B * R ^ 2 : ℤ) ^ 2 - r * (2 * |S| * |R|) ^ 2 = 1 := by
      rw [show (2 * |S| * |R|) ^ 2 = 4 * S ^ 2 * R ^ 2 by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring, hrCB]
      linear_combination ((C : ℤ) * S ^ 2 - B * R ^ 2 + 1) * hSR
    set η := Pell.Solution₁.mk _ _ hη with hηdef
    obtain ⟨n, hn⟩ := ha₁.eq_pow_of_nonneg (a := η) (by rw [hηdef, Pell.Solution₁.x_mk]; nlinarith [sq_nonneg R, sq_nonneg S])
      (by rw [hηdef, Pell.Solution₁.y_mk]; positivity)
    have hpar := (pow_parity a₁ hy1 n).2
    rw [← hn, hηdef, Pell.Solution₁.y_mk] at hpar; push_cast at hpar
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_mul] at hpar
    obtain ⟨j, rfl⟩ : 2 ∣ n := (ZMod.natCast_eq_zero_iff n 2).mp hpar.symm
    set b := a₁ ^ j
    have hx := congrArg Pell.Solution₁.x (show η = b * b by rw [hn, pow_mul', sq])
    rw [hηdef, Pell.Solution₁.x_mk, Pell.Solution₁.x_mul] at hx
    have key : (C : ℤ) * (S ^ 2 - B * b.y ^ 2) = 1 := by
      have hbp := b.prop; generalize b.x = X at hx hbp; generalize b.y = Y at hx hbp ⊢; rw [hrCB] at hx hbp
      have : 2 * ((C : ℤ) * (S ^ 2 - B * Y ^ 2)) = 2 := by linear_combination hx + hSR + hbp
      linarith
    have : (C : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ⟨_, key.symm⟩
    omega
