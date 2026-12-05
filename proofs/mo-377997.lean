import OMAStatements.S_mo_377997
import Mathlib

open OMA.S_mo_377997

private structure P8 where
  val : Fin 8
deriving DecidableEq

private def le8 (a b : Fin 8) : Bool :=
  match a.val, b.val with
  | 0, 0 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 => true
  | 1, 1 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 => true
  | 2, 2 | 2, 5 | 2, 7 => true
  | 3, 3 | 3, 5 | 3, 6 => true
  | 4, 4 | 4, 5 | 4, 6 | 4, 7 => true
  | 5, 5 => true
  | 6, 6 => true
  | 7, 7 => true
  | _, _ => false

private def p8Equiv : P8 ≃ Fin 8 where
  toFun := P8.val
  invFun := P8.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype P8 := Fintype.ofEquiv (Fin 8) p8Equiv.symm

private instance : Nonempty P8 := ⟨⟨0⟩⟩

private instance : LE P8 := ⟨fun a b => le8 a.val b.val = true⟩

private instance : DecidableLE P8 := fun a b =>
  inferInstanceAs (Decidable (le8 a.val b.val = true))

private instance : PartialOrder P8 where
  le_refl := fun ⟨a⟩ => by revert a; decide
  le_trans := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => by revert a b c; decide
  le_antisymm := fun ⟨a⟩ ⟨b⟩ h1 h2 =>
    congrArg P8.mk (by revert a b h1 h2; decide)

private instance : DecidableLT P8 := fun a b =>
  inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

private instance : LocallyFiniteOrder P8 where
  finsetIcc a b := Finset.univ.filter (fun x => a ≤ x ∧ x ≤ b)
  finsetIco a b := Finset.univ.filter (fun x => a ≤ x ∧ x < b)
  finsetIoc a b := Finset.univ.filter (fun x => a < x ∧ x ≤ b)
  finsetIoo a b := Finset.univ.filter (fun x => a < x ∧ x < b)
  finset_mem_Icc a b x := by simp
  finset_mem_Ico a b x := by simp
  finset_mem_Ioc a b x := by simp
  finset_mem_Ioo a b x := by simp

private def C8Z : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j => if le8 i j then 1 else 0

private def Cinv8Z : Matrix (Fin 8) (Fin 8) ℤ := !![
  1, 0, 0, -1, -1, 1, 1, 0;
  0, 1, 0, -1, -1, 1, 1, 0;
  0, 0, 1, 0, 0, -1, 0, -1;
  0, 0, 0, 1, 0, -1, -1, 0;
  0, 0, 0, 0, 1, -1, -1, -1;
  0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 1]

private def M8Z : Matrix (Fin 8) (Fin 8) ℤ := !![
  -1, 0, -1, -1, -1, -1, -1, 0;
  0, -1, -1, -1, -1, -1, -1, 0;
  2, 2, 1, 1, 2, 1, 0, 1;
  1, 1, 1, 1, 2, 1, 1, 0;
  2, 2, 2, 2, 2, 1, 1, 1;
  -1, -1, -1, -1, -1, -1, 0, 0;
  -1, -1, 0, -1, -1, 0, -1, 0;
  -1, -1, -1, 0, -1, 0, 0, -1]

private def M2Z : Matrix (Fin 8) (Fin 8) ℤ := !![
  -2, -3, -2, -1, -3, -1, 0, -2;
  -3, -2, -2, -1, -3, -1, 0, -2;
  3, 3, 0, 1, 2, -1, -1, 2;
  4, 4, 3, 2, 4, 1, 0, 3;
  5, 5, 2, 2, 5, 1, -1, 3;
  -3, -3, -1, -1, -3, 0, 0, -2;
  -1, -1, -1, 0, -1, 0, 1, -1;
  -2, -2, 0, -1, -1, 0, 1, -1]

private def M4Z : Matrix (Fin 8) (Fin 8) ℤ := !![
  -5, -6, 2, -2, -3, 3, 3, -2;
  -6, -5, 2, -2, -3, 3, 3, -2;
  -1, -1, -3, -1, -2, -3, -1, -2;
  8, 8, -3, 3, 4, -5, -4, 3;
  6, 6, -4, 2, 2, -5, -5, 1;
  -3, -3, 3, -1, -1, 3, 2, 0;
  -2, -2, 1, 0, -1, 2, 2, -1;
  2, 2, 2, 1, 3, 2, 1, 2]

private def M6Z : Matrix (Fin 8) (Fin 8) ℤ := !![
  3, 2, 4, 2, 4, 4, 2, 4;
  2, 3, 4, 2, 4, 4, 2, 4;
  -4, -4, 1, -2, -2, 2, 2, -2;
  -4, -4, -6, -3, -6, -6, -2, -6;
  -6, -6, -4, -4, -7, -4, -2, -6;
  4, 4, 2, 2, 4, 1, 0, 4;
  2, 2, 2, 2, 2, 2, 1, 2;
  4, 4, -2, 2, 2, -2, -2, 1]

private lemma hCinvZ : C8Z * Cinv8Z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma hMZ : -(Cinv8Z * C8Z.transpose) = M8Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma hM2Z : M8Z * M8Z = M2Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma hM4Z : M2Z * M2Z = M4Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma hM6Z : M4Z * M2Z = M6Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma hM12Z : M6Z * M6Z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma hM8_pow12 : M8Z ^ 12 = 1 := by
  have h2 : M8Z ^ 2 = M2Z := by rw [pow_two, hM2Z]
  have h4 : M8Z ^ 4 = M4Z := by
    calc M8Z ^ 4 = (M8Z ^ 2) ^ 2 := by rw [← pow_mul]
      _ = M2Z * M2Z := by rw [h2, pow_two]
      _ = M4Z := hM4Z
  have h6 : M8Z ^ 6 = M6Z := by
    calc M8Z ^ 6 = M8Z ^ 4 * M8Z ^ 2 := by rw [← pow_add]
      _ = M4Z * M2Z := by rw [h4, h2]
      _ = M6Z := hM6Z
  calc M8Z ^ 12 = (M8Z ^ 6) ^ 2 := by rw [← pow_mul]
    _ = M6Z * M6Z := by rw [h6, pow_two]
    _ = 1 := hM12Z

private def liftMat : Matrix (Fin 8) (Fin 8) ℤ →+* Matrix P8 P8 ℚ where
  toFun A i j := (A i.val j.val : ℚ)
  map_one' := by
    ext ⟨i⟩ ⟨j⟩
    simp [Matrix.one_apply]
  map_mul' A B := by
    ext ⟨i⟩ ⟨j⟩
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    exact (Fintype.sum_equiv p8Equiv _ _ (fun _ => rfl)).symm
  map_zero' := by ext ⟨i⟩ ⟨j⟩; simp
  map_add' A B := by ext ⟨i⟩ ⟨j⟩; exact Int.cast_add (A i j) (B i j)

private lemma liftMat_apply (A : Matrix (Fin 8) (Fin 8) ℤ) (i j : P8) :
    liftMat A i j = (A i.val j.val : ℚ) := rfl

private lemma cartan_eq : cartan P8 = liftMat C8Z := by
  ext ⟨i⟩ ⟨j⟩
  rw [liftMat_apply]
  unfold cartan C8Z
  have hiff : (({ val := i } : P8) ≤ { val := j }) ↔ le8 i j = true := Iff.rfl
  by_cases h : le8 i j = true
  · simp [hiff, h]
  · simp [hiff, h]

private lemma coxeter_eq : coxeter P8 = liftMat M8Z := by
  have hinv : (cartan P8)⁻¹ = liftMat Cinv8Z := by
    apply Matrix.inv_eq_right_inv
    rw [cartan_eq, ← map_mul, hCinvZ, map_one]
  have htr : (cartan P8).transpose = liftMat C8Z.transpose := by
    ext i j
    rw [Matrix.transpose_apply, cartan_eq, liftMat_apply, liftMat_apply, Matrix.transpose_apply]
  rw [coxeter, hinv, htr, ← map_mul, ← map_neg, hMZ]

private lemma coxeter_pow12 : coxeter P8 ^ 12 = 1 := by
  rw [coxeter_eq, ← map_pow, hM8_pow12, map_one]

private lemma p8_connected : IsConnectedPoset P8 := by
  let G := SimpleGraph.fromRel (fun a b : P8 => a ≤ b)
  have reach5 : ∀ x : P8, G.Reachable x ⟨5⟩ := by
    rintro ⟨x⟩
    fin_cases x
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by decide)⟩
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by decide)⟩
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by decide)⟩
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by decide)⟩
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by decide)⟩
    · exact SimpleGraph.Reachable.refl _
    · have h64 : G.Adj ⟨6⟩ ⟨4⟩ := ⟨by decide, Or.inr (by decide)⟩
      have h45 : G.Adj ⟨4⟩ ⟨5⟩ := ⟨by decide, Or.inl (by decide)⟩
      exact h64.reachable.trans h45.reachable
    · have h74 : G.Adj ⟨7⟩ ⟨4⟩ := ⟨by decide, Or.inr (by decide)⟩
      have h45 : G.Adj ⟨4⟩ ⟨5⟩ := ⟨by decide, Or.inl (by decide)⟩
      exact h74.reachable.trans h45.reachable
  refine ⟨fun x y => (reach5 x).trans (reach5 y).symm⟩

private lemma p2_min (a : P8) (h : a ≤ ⟨2⟩) : a = ⟨2⟩ := by
  rcases a with ⟨a⟩
  exact congrArg P8.mk (by revert a h; decide)

private lemma p5_max (b : P8) (h : ⟨5⟩ ≤ b) : b = ⟨5⟩ := by
  rcases b with ⟨b⟩
  exact congrArg P8.mk (by revert b h; decide)

private lemma icc_2_5 : Finset.Icc (⟨2⟩ : P8) ⟨5⟩ = {⟨2⟩, ⟨5⟩} := by
  ext ⟨x⟩
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  revert x; decide

private def scaleAut (c : ℚˣ) : IncidenceAlgebra ℚ P8 ≃ₐ[ℚ] IncidenceAlgebra ℚ P8 where
  toFun f :=
    ⟨fun a b => if a = ⟨2⟩ ∧ b = ⟨5⟩ then (c : ℚ) * f a b else f a b,
      fun a b h => by
        split_ifs
        · rw [f.apply_eq_zero_of_not_le h, mul_zero]
        · exact f.apply_eq_zero_of_not_le h⟩
  invFun f :=
    ⟨fun a b => if a = ⟨2⟩ ∧ b = ⟨5⟩ then ((c⁻¹ : ℚˣ) : ℚ) * f a b else f a b,
      fun a b h => by
        split_ifs
        · rw [f.apply_eq_zero_of_not_le h, mul_zero]
        · exact f.apply_eq_zero_of_not_le h⟩
  left_inv f := by
    ext a b _
    change (if a = ⟨2⟩ ∧ b = ⟨5⟩ then ((c⁻¹ : ℚˣ) : ℚ) *
      (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (c : ℚ) * f a b else f a b)
      else if a = ⟨2⟩ ∧ b = ⟨5⟩ then (c : ℚ) * f a b else f a b) = f a b
    split_ifs <;> simp
  right_inv f := by
    ext a b _
    change (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (c : ℚ) *
      (if a = ⟨2⟩ ∧ b = ⟨5⟩ then ((c⁻¹ : ℚˣ) : ℚ) * f a b else f a b)
      else if a = ⟨2⟩ ∧ b = ⟨5⟩ then ((c⁻¹ : ℚˣ) : ℚ) * f a b else f a b) = f a b
    split_ifs <;> simp
  map_mul' f g := by
    ext a b hab
    change (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (c : ℚ) * (f * g) a b else (f * g) a b) =
      ∑ x ∈ Finset.Icc a b,
        (if a = ⟨2⟩ ∧ x = ⟨5⟩ then (c : ℚ) * f a x else f a x) *
        (if x = ⟨2⟩ ∧ b = ⟨5⟩ then (c : ℚ) * g x b else g x b)
    by_cases h25 : a = ⟨2⟩ ∧ b = ⟨5⟩
    · rcases h25 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, IncidenceAlgebra.mul_apply, icc_2_5]
      have hne : (⟨2⟩ : P8) ≠ ⟨5⟩ := by decide
      rw [Finset.sum_pair hne, Finset.sum_pair hne]
      simp only [hne, hne.symm, and_false, false_and, and_self, ↓reduceIte]
      ring
    · simp only [h25, ↓reduceIte, IncidenceAlgebra.mul_apply]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_Icc] at hx
      have h1 : ¬ (a = ⟨2⟩ ∧ x = ⟨5⟩) := by
        rintro ⟨rfl, rfl⟩
        exact h25 ⟨rfl, p5_max b hx.2⟩
      have h2 : ¬ (x = ⟨2⟩ ∧ b = ⟨5⟩) := by
        rintro ⟨rfl, rfl⟩
        exact h25 ⟨p2_min a hx.1, rfl⟩
      simp [h1, h2]
  map_add' f g := by
    ext a b _
    change (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (c : ℚ) * (f a b + g a b) else f a b + g a b) =
      (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (c : ℚ) * f a b else f a b) +
      (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (c : ℚ) * g a b else g a b)
    split_ifs <;> ring
  commutes' r := by
    ext a b _
    change (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (c : ℚ) * (algebraMap ℚ (IncidenceAlgebra ℚ P8) r) a b
      else (algebraMap ℚ (IncidenceAlgebra ℚ P8) r) a b) =
      (algebraMap ℚ (IncidenceAlgebra ℚ P8) r) a b
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      have h0 : (algebraMap ℚ (IncidenceAlgebra ℚ P8) r) ⟨2⟩ ⟨5⟩ = 0 := by
        change r * (if (⟨2⟩ : P8) = ⟨5⟩ then (1 : ℚ) else 0) = 0
        have : (⟨2⟩ : P8) ≠ ⟨5⟩ := by decide
        simp [this]
      rw [h0, mul_zero]
    · rfl

private lemma scaleAut_mul (c d : ℚˣ) (f : IncidenceAlgebra ℚ P8) :
    scaleAut c (scaleAut d f) = scaleAut (c * d) f := by
  ext a b _
  change (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (c : ℚ) *
    (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (d : ℚ) * f a b else f a b)
    else if a = ⟨2⟩ ∧ b = ⟨5⟩ then (d : ℚ) * f a b else f a b) =
    if a = ⟨2⟩ ∧ b = ⟨5⟩ then ((c * d : ℚˣ) : ℚ) * f a b else f a b
  split_ifs <;> simp [mul_assoc]

private def basisE (a b : P8) (hab : a ≤ b) : IncidenceAlgebra ℚ P8 :=
  ⟨fun x y => if x = a ∧ y = b then 1 else 0,
    fun x y h => by
      split_ifs with hxy
      · rcases hxy with ⟨rfl, rfl⟩
        exact (h hab).elim
      · rfl⟩

private lemma not_finite_outer_aut : ¬ FiniteOuterAut ℚ (IncidenceAlgebra ℚ P8) := by
  rintro ⟨S, hSfin, hS⟩
  let c : ℕ → ℚˣ := fun n => Units.mk0 ((2 : ℚ) ^ n) (by positivity)
  have hchoose : ∀ n : ℕ, ∃ ψ : S, ∃ u : (IncidenceAlgebra ℚ P8)ˣ,
      ∀ x, scaleAut (c n) x = ψ.1 ((u : IncidenceAlgebra ℚ P8) * x * ((u⁻¹ : _ˣ) : _)) := by
    intro n
    rcases hS (scaleAut (c n)) with ⟨ψ, hψ, u, hu⟩
    exact ⟨⟨ψ, hψ⟩, u, hu⟩
  choose ψ u hψu using hchoose
  have : Finite S := hSfin.to_subtype
  obtain ⟨m, n, hmn, hψeq⟩ := Finite.exists_ne_map_eq_of_infinite ψ
  let d : ℚˣ := c n * (c m)⁻¹
  have hd_ne : (d : ℚ) ≠ 1 := by
    intro h1
    have hmul : (c n : ℚ) = (c m : ℚ) := by
      have : (c n : ℚ) * ((c m)⁻¹ : ℚˣ) = 1 := h1
      calc (c n : ℚ) = (c n : ℚ) * ((c m)⁻¹ : ℚˣ) * (c m : ℚ) := by simp
        _ = 1 * (c m : ℚ) := by rw [this]
        _ = (c m : ℚ) := one_mul _
    have hpow : (2 : ℚ) ^ n = (2 : ℚ) ^ m := hmul
    have hnat : (2 : ℕ) ^ n = (2 : ℕ) ^ m := by exact_mod_cast hpow
    exact hmn (Nat.pow_right_injective (by norm_num) hnat).symm
  let t : IncidenceAlgebra ℚ P8 :=
    (ψ m).1 ((u n : IncidenceAlgebra ℚ P8) * ((u m)⁻¹ : _ˣ))
  let tinv : IncidenceAlgebra ℚ P8 :=
    (ψ m).1 ((u m : IncidenceAlgebra ℚ P8) * ((u n)⁻¹ : _ˣ))
  have htinv : t * tinv = 1 := by
    dsimp only [t, tinv]
    rw [← map_mul]
    have h1 : (u n : IncidenceAlgebra ℚ P8) * ((u m)⁻¹ : _ˣ) *
        ((u m : IncidenceAlgebra ℚ P8) * ((u n)⁻¹ : _ˣ)) = 1 := by
      calc (u n : IncidenceAlgebra ℚ P8) * ((u m)⁻¹ : _ˣ) *
            ((u m : IncidenceAlgebra ℚ P8) * ((u n)⁻¹ : _ˣ))
          = (u n : IncidenceAlgebra ℚ P8) * (((u m)⁻¹ : _ˣ) * (u m : IncidenceAlgebra ℚ P8)) *
              ((u n)⁻¹ : _ˣ) := by simp only [mul_assoc]
        _ = (u n : IncidenceAlgebra ℚ P8) * 1 * ((u n)⁻¹ : _ˣ) := by rw [Units.inv_mul]
        _ = (u n : IncidenceAlgebra ℚ P8) * ((u n)⁻¹ : _ˣ) := by rw [mul_one]
        _ = 1 := Units.mul_inv _
    rw [h1, map_one]
  have hconj : ∀ y : IncidenceAlgebra ℚ P8, scaleAut d y * t = t * y := by
    intro y
    let x := (scaleAut (c m)).symm y
    have hy : y = scaleAut (c m) x := ((scaleAut (c m)).apply_symm_apply y).symm
    have hdy : scaleAut d y = scaleAut (c n) x := by
      rw [hy, scaleAut_mul]
      have : d * c m = c n := by simp [d]
      rw [this]
    rw [hdy, hy, hψu m x, hψu n x, ← hψeq]
    dsimp only [t]
    rw [← map_mul, ← map_mul]
    congr 1
    calc (u n : IncidenceAlgebra ℚ P8) * x * ((u n)⁻¹ : _ˣ) *
          ((u n : IncidenceAlgebra ℚ P8) * ((u m)⁻¹ : _ˣ))
        = (u n : IncidenceAlgebra ℚ P8) * x *
            (((u n)⁻¹ : _ˣ) * (u n : IncidenceAlgebra ℚ P8)) * ((u m)⁻¹ : _ˣ) := by
            simp only [mul_assoc]
      _ = (u n : IncidenceAlgebra ℚ P8) * x * 1 * ((u m)⁻¹ : _ˣ) := by rw [Units.inv_mul]
      _ = (u n : IncidenceAlgebra ℚ P8) * x * ((u m)⁻¹ : _ˣ) := by rw [mul_one]
      _ = (u n : IncidenceAlgebra ℚ P8) * 1 * x * ((u m)⁻¹ : _ˣ) := by rw [mul_one]
      _ = (u n : IncidenceAlgebra ℚ P8) * (((u m)⁻¹ : _ˣ) * (u m : IncidenceAlgebra ℚ P8)) *
            x * ((u m)⁻¹ : _ˣ) := by rw [Units.inv_mul]
      _ = (u n : IncidenceAlgebra ℚ P8) * ((u m)⁻¹ : _ˣ) *
            ((u m : IncidenceAlgebra ℚ P8) * x * ((u m)⁻¹ : _ˣ)) := by simp only [mul_assoc]
  -- Show t is diagonal
  have ht_diag : ∀ a b : P8, a ≠ b → t a b = 0 := by
    intro a b hab
    by_cases hle : a ≤ b
    · have hE := congrArg (fun f : IncidenceAlgebra ℚ P8 => f a b) (hconj (basisE a a le_rfl))
      have hscale : scaleAut d (basisE a a le_rfl) = basisE a a le_rfl := by
        ext x y _
        change (if x = ⟨2⟩ ∧ y = ⟨5⟩ then (d : ℚ) * (basisE a a le_rfl) x y
          else (basisE a a le_rfl) x y) = (basisE a a le_rfl) x y
        split_ifs with h25
        · rcases h25 with ⟨rfl, rfl⟩
          have h0 : (basisE a a le_rfl) ⟨2⟩ ⟨5⟩ = 0 := by
            change (if (⟨2⟩ : P8) = a ∧ (⟨5⟩ : P8) = a then (1 : ℚ) else 0) = 0
            split_ifs with h
            · exact ((by decide : (⟨2⟩ : P8) ≠ ⟨5⟩) (h.1.trans h.2.symm)).elim
            · rfl
          rw [h0, mul_zero]
        · rfl
      rw [hscale] at hE
      simp only [IncidenceAlgebra.mul_apply] at hE
      have hlhs : ∑ x ∈ Finset.Icc a b, (basisE a a le_rfl) a x * t x b = t a b := by
        rw [Finset.sum_eq_single a]
        · change (if a = a ∧ a = a then (1 : ℚ) else 0) * t a b = t a b
          simp
        · intro x _ hxa
          change (if a = a ∧ x = a then (1 : ℚ) else 0) * t x b = 0
          simp [hxa]
        · intro ha_not
          exact (ha_not (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)).elim
      have hrhs : ∑ x ∈ Finset.Icc a b, t a x * (basisE a a le_rfl) x b = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change t a x * (if x = a ∧ b = a then (1 : ℚ) else 0) = 0
        simp [hab.symm]
      rw [hlhs, hrhs] at hE
      exact hE
    · exact t.apply_eq_zero_of_not_le hle
  -- Show t ⟨5⟩ ⟨5⟩ ≠ 0
  have ht5_ne : t ⟨5⟩ ⟨5⟩ ≠ 0 := by
    have h1 := congrArg (fun f : IncidenceAlgebra ℚ P8 => f ⟨5⟩ ⟨5⟩) htinv
    simp only [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply, Finset.Icc_self,
      Finset.sum_singleton, ↓reduceIte] at h1
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  -- Extract relation for any comparable pair a ≤ b
  have hrel : ∀ a b : P8, (hab : a ≤ b) →
      (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (d : ℚ) else 1) * t b b = t a a := by
    intro a b hab
    have hE := congrArg (fun f : IncidenceAlgebra ℚ P8 => f a b) (hconj (basisE a b hab))
    simp only [IncidenceAlgebra.mul_apply] at hE
    have hlhs : ∑ x ∈ Finset.Icc a b, (scaleAut d (basisE a b hab)) a x * t x b =
        (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (d : ℚ) else 1) * t b b := by
      rw [Finset.sum_eq_single b]
      · change (if a = ⟨2⟩ ∧ b = ⟨5⟩ then (d : ℚ) * (if a = a ∧ b = b then 1 else 0)
          else (if a = a ∧ b = b then 1 else 0)) * t b b = _
        simp only [and_self, ↓reduceIte, mul_one]
      · intro x _ hxb
        rw [ht_diag x b hxb, mul_zero]
      · intro hb_not
        exact (hb_not (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)).elim
    have hrhs : ∑ x ∈ Finset.Icc a b, t a x * (basisE a b hab) x b = t a a := by
      rw [Finset.sum_eq_single a]
      · change t a a * (if a = a ∧ b = b then (1 : ℚ) else 0) = t a a
        simp
      · intro x _ hxa
        rw [ht_diag a x hxa.symm, zero_mul]
      · intro ha_not
        exact (ha_not (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)).elim
    rw [hlhs, hrhs] at hE
    exact hE
  have h25 := hrel ⟨2⟩ ⟨5⟩ (by decide)
  have h45 := hrel ⟨4⟩ ⟨5⟩ (by decide)
  have h47 := hrel ⟨4⟩ ⟨7⟩ (by decide)
  have h27 := hrel ⟨2⟩ ⟨7⟩ (by decide)
  simp only [and_self, ↓reduceIte] at h25
  have h45' : t ⟨5⟩ ⟨5⟩ = t ⟨4⟩ ⟨4⟩ := by simpa [show (⟨4⟩ : P8) ≠ ⟨2⟩ by decide] using h45
  have h47' : t ⟨7⟩ ⟨7⟩ = t ⟨4⟩ ⟨4⟩ := by simpa [show (⟨4⟩ : P8) ≠ ⟨2⟩ by decide] using h47
  have h27' : t ⟨7⟩ ⟨7⟩ = t ⟨2⟩ ⟨2⟩ := by simpa [show (⟨7⟩ : P8) ≠ ⟨5⟩ by decide] using h27
  have hmul_eq : (d : ℚ) * t ⟨5⟩ ⟨5⟩ = 1 * t ⟨5⟩ ⟨5⟩ := by
    rw [one_mul, h25, ← h27', h47', ← h45']
  exact hd_ne (mul_right_cancel₀ ht5_ne hmul_eq)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377997.main) := by
  intro h
  exact not_finite_outer_aut (h P8 p8_connected ⟨12, by norm_num, coxeter_pow12⟩ ℚ)
