import OMAStatements.S_mse_5025318

/-!
Retains @romechenko’s counterexample proof #16491. Standard localization clears
both polynomial denominators simultaneously; the modular collision argument is
unchanged. Statement: @pyaf, #12730.
-/

open MvPolynomial

lemma n (f g : MvPolynomial (Fin 2) ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ F G : MvPolynomial (Fin 2) ℤ,
      map (Int.castRingHom ℚ) F = C (d : ℚ) * f ∧
      map (Int.castRingHom ℚ) G = C (d : ℚ) * g := by
  let := MvPolynomial.algebraMvPolynomial (σ := Fin 2) (R := ℤ) (S := ℚ)
  obtain ⟨⟨_, z, hz, rfl⟩, h⟩ :=
    IsLocalization.exist_integer_multiples_of_finite
      ((nonZeroDivisors ℤ).map (C (σ := Fin 2))) ![f, g]
  obtain ⟨F, hF⟩ := h 0
  obtain ⟨G, hG⟩ := h 1
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_def, map_C,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hF hG
  change map (Int.castRingHom ℚ) F = C (z : ℚ) * f at hF
  change map (Int.castRingHom ℚ) G = C (z : ℚ) * g at hG
  refine ⟨z.natAbs ^ 2, pow_pos (Int.natAbs_pos.mpr hz0) _, C z * F, C z * G, ?_, ?_⟩
  all_goals
    simp only [map_mul, map_C, hF, hG]
    rw [← mul_assoc, ← map_mul]
    congr 2
    simp [Nat.cast_natAbs, ← sq, sq_abs]

private noncomputable def value (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ :=
  eval ![x, y] F

lemma l {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    (value F x y : R) = eval₂ (Int.castRingHom R) ![(x : R), (y : R)] F := by
  change Int.castRingHom R (eval ![x, y] F) = _
  rw [eval₂_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma j {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {f : MvPolynomial (Fin 2) ℚ} (hF : map (Int.castRingHom ℚ) F = C (d : ℚ) * f)
    {x y : ℕ} {a : ℤ} (ha : OMA.S_mse_5025318.ev f x y = a) :
    value F x y = (d : ℤ) * a := by
  apply Int.cast_injective (α := ℚ)
  rw [l, ← eval_map, hF]
  simp only [Int.cast_natCast, map_mul, eval_C, Int.cast_mul]
  change (d : ℚ) * OMA.S_mse_5025318.ev f x y = (d : ℚ) * (a : ℚ)
  rw [ha]

lemma e {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : (d : ℤ) ∣ value F 0 0) : (d : ℤ) ∣ value F (-(d : ℤ)) 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have B := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hF
  rw [l] at B ⊢
  simpa only [Int.cast_neg, Int.cast_natCast, Int.cast_zero, ZMod.natCast_self, neg_zero]
    using B

noncomputable def k (q : ℕ) (F G : MvPolynomial (Fin 2) ℤ)
    (p : ZMod q × ZMod q) : ZMod q × ZMod q :=
  (eval₂ (Int.castRingHom (ZMod q)) ![p.1, p.2] F,
    eval₂ (Int.castRingHom (ZMod q)) ![p.1, p.2] G)

lemma c (q : ℕ) (F G : MvPolynomial (Fin 2) ℤ)
    (x y : ℤ) :
    k q F G ((x : ZMod q), (y : ZMod q)) =
      ((value F x y : ZMod q), (value G x y : ZMod q)) := by
  simp only [k, l]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_5025318.main) := by
  rintro ⟨f, g, hinteger, hsurj⟩
  obtain ⟨d, hd, F, G, hF, hG⟩ := n f g
  have m (a b : ℤ) :
      ∃ x y : ℕ, value F x y = (d : ℤ) * a ∧ value G x y = (d : ℤ) * b := by
    obtain ⟨x, y, ha, hb⟩ := hsurj a b
    exact ⟨x, y, j hF ha, j hG hb⟩
  obtain ⟨a₀, b₀, ha₀, hb₀⟩ := hinteger 0 0
  obtain ⟨a, ha⟩ := e ⟨a₀, j hF ha₀⟩
  obtain ⟨b, hb⟩ := e ⟨b₀, j hG hb₀⟩
  obtain ⟨x, y, hx, hy⟩ := m a b
  let t := x + d + 1
  let q := d * t + 1
  have hq : 0 < q := by dsimp [q]; positivity
  let : NeZero q := ⟨hq.ne'⟩
  have E : x + d < q := by
    have h := Nat.mul_le_mul_right t (show 1 ≤ d by omega)
    simp only [one_mul] at h
    dsimp [q, t] at h ⊢
    omega
  have I : (d : ZMod q) * -(t : ZMod q) = 1 := by
    have hz : (d : ZMod q) * (t : ZMod q) + 1 = 0 := by
      calc
        _ = ((q : ℕ) : ZMod q) := by
          change _ = ((d * t + 1 : ℕ) : ZMod q)
          push_cast
          rfl
        _ = 0 := ZMod.natCast_self q
    linear_combination -hz
  have D (r : ZMod q) :
      (d : ZMod q) * ((-(t : ℤ) * (r.val : ℤ) : ℤ) : ZMod q) = r := by
    push_cast
    rw [← mul_assoc, I, one_mul, ZMod.natCast_zmod_val]
  have o : Function.Surjective (k q F G) := by
    rintro ⟨r, s⟩
    obtain ⟨u, v, hu, hv⟩ := m (-(t : ℤ) * r.val) (-(t : ℤ) * s.val)
    refine ⟨((u : ZMod q), (v : ZMod q)), ?_⟩
    rw [← Int.cast_natCast u, ← Int.cast_natCast v, c, hu, hv]
    simpa only [Int.cast_mul, Int.cast_natCast] using congrArg₂ Prod.mk (D r) (D s)
  have w := Finite.injective_iff_surjective.mpr o
  have heq : (((x : ℤ) : ZMod q), ((y : ℤ) : ZMod q)) =
      ((Int.cast (-(d : ℤ)) : ZMod q), ((0 : ℤ) : ZMod q)) := by
    apply w
    rw [c q F G (x : ℤ) (y : ℤ),
      c q F G (-(d : ℤ)) 0, hx, hy, ha, hb]
  have H : (x : ZMod q) = -(d : ZMod q) := by
    simpa only [Int.cast_natCast, Int.cast_neg] using congrArg Prod.fst heq
  have hz : ((x + d : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_add, H, neg_add_cancel]
  exact (not_le_of_gt E) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz))
