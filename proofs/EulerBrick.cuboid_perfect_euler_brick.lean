import FormalConjectures.Wikipedia.EulerBrick

/-!
Sharipov's reduction of the perfect Euler brick problem to the three Cuboid conjectures
(arXiv:1108.5348). Using the factored form of Sharipov's degree-12 polynomial `P` makes
its homogeneity, `(a, b)`-symmetry, and vanishing on the rational parametrisation immediate.
-/

open Polynomial

namespace EBP

private def P (a b u t : ℚ) : ℚ :=
  (2 * u * t) ^ 2 * (t ^ 2 + a ^ 2) ^ 2 * (t ^ 2 + b ^ 2) ^ 2
  + (t ^ 2 - b ^ 2) ^ 2 * (t ^ 2 + u ^ 2) ^ 2 * (t ^ 2 + a ^ 2) ^ 2
  + (t ^ 2 - a ^ 2) ^ 2 * (t ^ 2 + u ^ 2) ^ 2 * (t ^ 2 + b ^ 2) ^ 2
  - (t ^ 2 + u ^ 2) ^ 2 * (t ^ 2 + a ^ 2) ^ 2 * (t ^ 2 + b ^ 2) ^ 2

private lemma P_symm (a b u t : ℚ) : P a b u t = P b a u t := by unfold P; ring

private lemma P_homog (k a b u t : ℚ) : P (k * a) (k * b) (k * u) (k * t) = k ^ 12 * P a b u t := by
  unfold P; ring

private lemma root_contra {f : ℤ[X]} (k : ℕ) (hm : f.Monic) (hd : f.natDegree = k) (hk : 2 ≤ k)
    (hi : Irreducible f) {r : ℚ} (hr : aeval r f = 0) : False :=
  hi.aeval_ne_zero_of_natDegree_ne_one (by omega) (isInteger_of_is_root_of_monic hm hr) hr

private lemma gcd_nonneg' (a b : ℤ) : 0 ≤ gcd a b := by rw [← Int.coe_gcd]; positivity

private lemma extract (A B C : ℤ) (hA : 0 < A) : ∃ g a b c : ℤ, 0 < g ∧ A = g * a ∧ B = g * b ∧
    C = g * c ∧ gcd a (gcd b c) = 1 := by
  set g := gcd A (gcd B C) with hg
  obtain ⟨a, ha⟩ : g ∣ A := gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ B := (gcd_dvd_right _ _).trans (gcd_dvd_left _ _)
  obtain ⟨c, hc⟩ : g ∣ C := (gcd_dvd_right _ _).trans (gcd_dvd_right _ _)
  have hg0 : 0 ≤ g := gcd_nonneg' _ _
  have hgne : g ≠ 0 := fun h0 => by rw [h0, zero_mul] at ha; omega
  refine ⟨g, a, b, c, lt_of_le_of_ne hg0 hgne.symm, ha, hb, hc, ?_⟩
  have key : g = g * gcd a (gcd b c) := by
    conv_lhs => rw [hg, ha, hb, hc]
    rw [gcd_mul_left g b c, Int.normalize_of_nonneg hg0, gcd_mul_left, Int.normalize_of_nonneg hg0]
  exact mul_left_cancel₀ hgne (key.symm.trans (mul_one g).symm)

private lemma eq_case {a b t : ℚ} (ha : 0 < a) (hb : 0 < b) (htb : b < t) (hP : P a b a t = 0) : False := by
  have e : P a b a t = (t ^ 2 + a ^ 2) ^ 4 * ((t - b) ^ 2 * (t + b) ^ 2) := by unfold P; ring
  have : 0 < (t ^ 2 + a ^ 2) ^ 4 * ((t - b) ^ 2 * (t + b) ^ 2) := by
    have : 0 < t - b := by linarith
    have : 0 < t + b := by linarith
    positivity
  linarith

private lemma sq_contra (h₂ : EulerBrick.CuboidTwo) {a b u : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hg : gcd a (gcd b u) = 1) (hbu : b ≠ u) (hsq : b * u = a ^ 2)
    {t : ℚ} (hta : (a : ℚ) < t) (hP : P a b u t = 0) : False := by
  have hd : gcd b u = 1 := Int.eq_one_of_dvd_one (gcd_nonneg' _ _) <| hg ▸ dvd_gcd
    ((Int.pow_dvd_pow_iff two_ne_zero).1 (by rw [← hsq, sq]; exact mul_dvd_mul (gcd_dvd_left _ _) (gcd_dvd_right _ _)))
    dvd_rfl
  have hd' : Int.gcd b u = 1 := by exact_mod_cast (Int.coe_gcd b u).trans hd
  obtain ⟨p0, hp0⟩ := Int.sq_of_gcd_eq_one hd' hsq
  obtain ⟨q0, hq0⟩ := Int.sq_of_gcd_eq_one (Int.gcd_comm b u ▸ hd') (mul_comm b u ▸ hsq)
  have hbp : b = (p0.natAbs : ℤ) ^ 2 := by
    rw [Int.natAbs_sq]; exact hp0.resolve_right fun h => by nlinarith [sq_nonneg p0]
  have huq : u = (q0.natAbs : ℤ) ^ 2 := by
    rw [Int.natAbs_sq]; exact hq0.resolve_right fun h => by nlinarith [sq_nonneg q0]
  set p := p0.natAbs; set q := q0.natAbs
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => by simp [h] at hbp; omega
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at huq; omega
  have hapq : a = (p : ℤ) * q := (sq_eq_sq₀ ha.le (by positivity)).mp (by rw [← hsq, hbp, huq]; ring)
  have hpq : p.Coprime q := by
    have : Int.gcd ((p ^ 2 : ℕ) : ℤ) ((q ^ 2 : ℕ) : ℤ) = 1 := by push_cast; rwa [← hbp, ← huq]
    rw [Int.gcd_natCast_natCast] at this
    exact (Nat.coprime_pow_right_iff two_pos _ _).1 ((Nat.coprime_pow_left_iff two_pos _ _).1 this)
  have hne : p ≠ q := fun e => hbu (by rw [hbp, huq, e])
  have hf := h₂ hpq hp hq hne
  unfold EulerBrick.CuboidTwoFor at hf
  refine root_contra 10 (by monicity!) (by compute_degree!) (by norm_num) hf (r := t) ?_
  have hpos : (0 : ℚ) < (t - p * q) * (t + p * q) := by
    rw [hapq] at hta; push_cast at hta
    have : (0 : ℚ) < p * q := by positivity
    have : 0 < t - p * q := by linarith
    have : 0 < t + p * q := by linarith
    positivity
  refine (mul_eq_zero.mp ?_).resolve_left hpos.ne'
  rw [hapq, hbp, huq] at hP
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, eq_intCast, map_ofNat, map_intCast]
  push_cast at hP ⊢; unfold P at hP; linear_combination hP

private lemma main_cases (h₁ : EulerBrick.CuboidOne) (h₂ : EulerBrick.CuboidTwo)
    (h₃ : EulerBrick.CuboidThree) (a b u : ℤ) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (hg : gcd a (gcd b u) = 1) (t : ℚ) (hta : (a : ℚ) < t) (htb : (b : ℚ) < t)
    (hP : P a b u t = 0) : False := by
  by_cases hau : a = u
  · subst hau; exact eq_case (by exact_mod_cast ha) (by exact_mod_cast hb) htb hP
  by_cases hbu : b = u
  · subst hbu; exact eq_case (by exact_mod_cast hb) (by exact_mod_cast ha) hta (P_symm _ _ _ _ ▸ hP)
  by_cases hab : a = b
  · subst hab
    have hgua : gcd u a = 1 := Int.eq_one_of_dvd_one (gcd_nonneg' _ _) <|
      hg ▸ dvd_gcd (gcd_dvd_right _ _) (dvd_gcd (gcd_dvd_right _ _) (gcd_dvd_left _ _))
    have hf := h₁ hgua hu ha (Ne.symm hau)
    unfold EulerBrick.CuboidOneFor at hf
    refine root_contra 8 (by monicity!) (by compute_degree!) (by norm_num) hf (r := t) ?_
    have hpos : (0 : ℚ) < (t ^ 2 + (a : ℚ) ^ 2) ^ 2 := by
      have : (0 : ℚ) < a := by exact_mod_cast ha
      positivity
    refine (mul_eq_zero.mp ?_).resolve_left hpos.ne'
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, eq_intCast, map_ofNat, map_intCast]
    unfold P at hP; linear_combination hP
  by_cases hs1 : b * u = a ^ 2
  · exact sq_contra h₂ ha hb hu hg hbu hs1 hta hP
  by_cases hs2 : a * u = b ^ 2
  · have hg' : gcd b (gcd a u) = 1 := Int.eq_one_of_dvd_one (gcd_nonneg' _ _) <|
      hg ▸ dvd_gcd ((gcd_dvd_right _ _).trans (gcd_dvd_left _ _))
        (dvd_gcd (gcd_dvd_left _ _) ((gcd_dvd_right _ _).trans (gcd_dvd_right _ _)))
    exact sq_contra h₂ hb ha hu hg' hau hs2 htb (P_symm _ _ _ _ ▸ hP)
  have hf := h₃ hg ha hb hu hab hbu (Ne.symm hau) hs1 hs2
  unfold EulerBrick.CuboidThreeFor at hf
  refine root_contra 12 (by monicity!) (by compute_degree!) (by norm_num) hf (r := t) ?_
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, eq_intCast, map_ofNat, map_intCast]
  unfold P at hP; linear_combination hP

end EBP

theorem OMA.solution : type_of% @EulerBrick.cuboid_perfect_euler_brick := by
  rintro h₁ h₂ h₃ ⟨x, y, z, ⟨⟨⟨f, hf⟩, ⟨e, he⟩, ⟨d, hd⟩⟩, ⟨s, hs⟩⟩⟩
  have cast2 : ∀ {m n r : ℕ+}, m ^ 2 + n ^ 2 = r * r →
      ((m : ℕ) : ℚ) ^ 2 + ((n : ℕ) : ℚ) ^ 2 = ((r : ℕ) : ℚ) ^ 2 := fun h => by
    have := congrArg (fun k : ℕ+ => ((k : ℕ) : ℚ)) h
    simp only [PNat.add_coe, PNat.mul_coe, PNat.pow_coe] at this; push_cast at this; linarith
  have hF2 := cast2 hf; have hE2 := cast2 he; have hD2 := cast2 hd
  have hS2 : ((x : ℕ) : ℚ) ^ 2 + ((y : ℕ) : ℚ) ^ 2 + ((z : ℕ) : ℚ) ^ 2 = ((s : ℕ) : ℚ) ^ 2 := by
    have := congrArg (fun k : ℕ+ => ((k : ℕ) : ℚ)) hs
    simp only [PNat.add_coe, PNat.mul_coe, PNat.pow_coe] at this; push_cast at this; linarith
  set X : ℚ := ((x : ℕ) : ℚ); set Y : ℚ := ((y : ℕ) : ℚ); set Z : ℚ := ((z : ℕ) : ℚ)
  set F : ℚ := ((f : ℕ) : ℚ); set E : ℚ := ((e : ℕ) : ℚ); set D : ℚ := ((d : ℕ) : ℚ)
  set S : ℚ := ((s : ℕ) : ℚ)
  have hX : 0 < X := by positivity
  have hY : 0 < Y := by positivity
  have hZ : 0 < Z := by positivity
  have hF : 0 < F := by positivity
  have hE : 0 < E := by positivity
  have hD : 0 < D := by positivity
  have hS : 0 < S := by positivity
  have hk : EBP.P (F / (S + Z)) (E / (S + Y)) (X / (S + D)) 1 = 0 := by
    set α := F / (S + Z); set β := E / (S + Y); set υ := X / (S + D)
    have h1 : 2 * υ = X / S * (1 + υ ^ 2) := by
      dsimp [υ]; field_simp; linear_combination -hS2 + hD2
    have h2 : 1 - β ^ 2 = Y / S * (1 + β ^ 2) := by
      dsimp [β]; field_simp; linear_combination (S + Y) * (hE2 - hS2)
    have h3 : 1 - α ^ 2 = Z / S * (1 + α ^ 2) := by
      dsimp [α]; field_simp; linear_combination (S + Z) * (hF2 - hS2)
    have hunit : (X / S) ^ 2 + (Y / S) ^ 2 + (Z / S) ^ 2 = 1 := by field_simp; linarith
    unfold EBP.P; simp only [one_pow, mul_one]; rw [h1, h2, h3]
    linear_combination ((1 + υ ^ 2) ^ 2 * (1 + α ^ 2) ^ 2 * (1 + β ^ 2) ^ 2) * hunit
  set A0 : ℤ := (f : ℕ) * ((s : ℕ) + (d : ℕ)) * ((s : ℕ) + (y : ℕ))
  set B0 : ℤ := (e : ℕ) * ((s : ℕ) + (d : ℕ)) * ((s : ℕ) + (z : ℕ))
  set U0 : ℤ := (x : ℕ) * ((s : ℕ) + (y : ℕ)) * ((s : ℕ) + (z : ℕ))
  set T0 : ℚ := (S + D) * (S + Y) * (S + Z)
  obtain ⟨g, a, b, u, hg, hAg, hBg, hUg, hgcd⟩ := EBP.extract A0 B0 U0 (by positivity)
  have hgq : (0 : ℚ) < g := by exact_mod_cast hg
  have ha : 0 < a := pos_of_mul_pos_right (hAg ▸ by positivity : 0 < g * a) hg.le
  have hb : 0 < b := pos_of_mul_pos_right (hBg ▸ by positivity : 0 < g * b) hg.le
  have hu : 0 < u := pos_of_mul_pos_right (hUg ▸ by positivity : 0 < g * u) hg.le
  have hA0g : (g : ℚ) * a = F * (S + D) * (S + Y) := by
    have : (A0 : ℚ) = g * a := by exact_mod_cast hAg
    simpa [A0, F, S, D, Y] using this.symm
  have hB0g : (g : ℚ) * b = E * (S + D) * (S + Z) := by
    have : (B0 : ℚ) = g * b := by exact_mod_cast hBg
    simpa [B0, E, S, D, Z] using this.symm
  have hU0g : (g : ℚ) * u = X * (S + Y) * (S + Z) := by
    have : (U0 : ℚ) = g * u := by exact_mod_cast hUg
    simpa [U0, X, S, Y, Z] using this.symm
  set t : ℚ := T0 / g
  have hTg : (g : ℚ) * t = T0 := by dsimp [t]; field_simp
  have hta : (a : ℚ) < t := lt_of_mul_lt_mul_left (by
    rw [hA0g, hTg]; dsimp [T0]
    have hFS : F < S := lt_of_pow_lt_pow_left₀ 2 hS.le (by nlinarith)
    nlinarith [show 0 < (S + D) * (S + Y) by positivity]) hgq.le
  have htb : (b : ℚ) < t := lt_of_mul_lt_mul_left (by
    rw [hB0g, hTg]; dsimp [T0]
    have hES : E < S := lt_of_pow_lt_pow_left₀ 2 hS.le (by nlinarith)
    nlinarith [show 0 < (S + D) * (S + Z) by positivity]) hgq.le
  have hP : EBP.P a b u t = 0 := by
    have h1 := EBP.P_homog (T0 / g) (F / (S + Z)) (E / (S + Y)) (X / (S + D)) 1
    rw [hk, mul_zero] at h1
    have ea : T0 / g * (F / (S + Z)) = a := by
      apply mul_left_cancel₀ hgq.ne'; rw [hA0g]; dsimp [T0]; field_simp
    have eb : T0 / g * (E / (S + Y)) = b := by
      apply mul_left_cancel₀ hgq.ne'; rw [hB0g]; dsimp [T0]; field_simp
    have eu : T0 / g * (X / (S + D)) = u := by
      apply mul_left_cancel₀ hgq.ne'; rw [hU0g]; dsimp [T0]; field_simp
    rwa [ea, eb, eu, mul_one] at h1
  exact EBP.main_cases h₁ h₂ h₃ a b u ha hb hu hgcd t hta htb hP
