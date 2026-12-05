import OMAStatements.S_mo_346738

open Filter
open scoped BigOperators Matrix

namespace OMA.X_mo_346738

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def encode (n : ℕ) : Bits n →ₗ[ZMod 2] (Bits n → ZMod 2) where
  toFun x a := a ⬝ᵥ x
  map_add' x y := funext fun a => dotProduct_add a x y
  map_smul' c x := funext fun a => dotProduct_smul c a x

theorem encode_injective (n : ℕ) : Function.Injective (encode n) := by
  intro x y h
  funext i
  have hi := congrFun h (Pi.single i (1 : ZMod 2))
  change Pi.single i (1 : ZMod 2) ⬝ᵥ x = Pi.single i (1 : ZMod 2) ⬝ᵥ y at hi
  simpa [single_dotProduct] using hi

theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits, ZMod.card]

theorem distance_eq (n : ℕ) {x y : Bits n} (hxy : x ≠ y) :
    hammingDist (encode n x) (encode n y) = Fintype.card (Bits n) / 2 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, (x - y) k ≠ 0 := by
    by_contra! h
    exact hxy (sub_eq_zero.mp (funext h))
  have hk' : (x - y) k = 1 :=
    ((show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) ((x - y) k)).resolve_left hk
  let p (a : Bits n) : Prop := a ⬝ᵥ (x - y) ≠ 0
  let e : Bits n ≃ Bits n := Equiv.addRight (Pi.single k (1 : ZMod 2))
  have he (a : Bits n) : p a ↔ ¬ p (e a) := by
    simp only [p, e, Equiv.coe_addRight, add_dotProduct, single_dotProduct, one_mul, hk', not_not]
    exact (show ∀ z : ZMod 2, z ≠ 0 ↔ z + 1 = 0 by decide) _
  have hc : Fintype.card {a // p a} = Fintype.card {a // ¬ p a} :=
    Fintype.card_congr (e.subtypeEquiv he)
  have hc' := Fintype.card_subtype_compl p
  have hle : Fintype.card {a // p a} ≤ Fintype.card (Bits n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hdist : hammingDist (encode n x) (encode n y) = Fintype.card {a // p a} := by
    rw [Fintype.card_subtype, hammingDist]
    congr 1
    apply Finset.filter_congr
    intro a _
    change a ⬝ᵥ x ≠ a ⬝ᵥ y ↔ a ⬝ᵥ (x - y) ≠ 0
    rw [dotProduct_sub, sub_ne_zero]
  omega

theorem packing_bound (n d : ℕ)
    (f : Bits n → EuclideanSpace ℝ (Fin d)) (D : ℝ) (hD : 0 < D)
    (hb : ∀ x y : Bits n, x ≠ y →
      (3 / 4 : ℝ) * D ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ (5 / 4 : ℝ) * D) :
    2 ^ n ≤ 5 ^ d := by
  classical
  let r := (3 / 4 : ℝ) * D
  have hr : 0 < r := by dsimp [r]; positivity
  let g (x : Bits n) := r⁻¹ • (f x - f 0)
  have hnorm : ∀ x, ‖g x‖ ≤ 2 := by
    intro x
    by_cases hx : x = 0
    · subst x
      simp [g]
    rw [show g x = r⁻¹ • (f x - f 0) from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm, ← div_eq_inv_mul,
      div_le_iff₀ hr]
    exact (hb x 0 hx).2.trans (by dsimp [r]; linarith)
  have hsep : ∀ x y, x ≠ y → 1 ≤ ‖g x - g y‖ := by
    intro x y hxy
    have heq : g x - g y = r⁻¹ • (f x - f y) := by
      dsimp only [g]
      rw [← smul_sub, sub_sub_sub_cancel_right]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm,
      ← div_eq_inv_mul, le_div_iff₀ hr, one_mul]
    exact (hb x y hxy).1
  have hginj : Function.Injective g := by
    intro x y he
    by_contra hne
    have hh := hsep x y hne
    rw [he, sub_self, norm_zero] at hh
    norm_num at hh
  let s := Finset.univ.image g
  have hpack : s.card ≤ 5 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    apply Besicovitch.card_le_of_separated
    · intro a ha
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      exact hnorm x
    · intro a ha b hb hab
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
      exact hsep x y (fun he => hab (congrArg g he))
  simpa [s, Finset.card_image_of_injective _ hginj, bits_card, finrank_euclideanSpace_fin] using hpack

end OMA.X_mo_346738

open OMA.X_mo_346738 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346738.main) := by
  classical
  intro h
  obtain ⟨C, hC, N, h⟩ := h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  let small := Real.log 2 / (32 * C * Real.log 5)
  have hsmall : 0 < small := by dsimp [small]; positivity
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.bound hsmall)
  obtain ⟨n, hn, hln⟩ := ((eventually_ge_atTop (max N 2)).and hlog).exists
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn₂ : 2 ≤ n := (le_max_right _ _).trans hn
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlarge : Real.log (n : ℝ) * (32 * C * Real.log 5) ≤ Real.log 2 * n := by
    have hpos : 0 < 32 * C * Real.log 5 := by positivity
    apply (le_div_iff₀ hpos).mp
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.log_pos hnreal),
      abs_of_nonneg (show (0 : ℝ) ≤ n by positivity), small, div_mul_eq_mul_div, id_eq] using hln
  let S := LinearMap.range (encode n)
  have hdim : Module.finrank (ZMod 2) S = n := by
    rw [LinearMap.finrank_range_of_inj (encode_injective n)]
    simp [Bits]
  obtain ⟨d, f, hd, hf⟩ := h (Bits n) S (1 / 4) (by simpa [hdim] using hnN) (by norm_num) (by norm_num)
  rw [hdim] at hd
  let cod : Bits n → S := fun x => ⟨encode n x, LinearMap.mem_range_self _ x⟩
  let D : ℕ := Fintype.card (Bits n) / 2
  have hcard : 2 ≤ Fintype.card (Bits n) := by
    rw [bits_card]
    calc
      2 = (2 : ℕ) ^ 1 := by simp
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by dsimp [D]; omega)
  have hpack : 2 ^ n ≤ 5 ^ d := by
    apply packing_bound n d (f ∘ cod) D hD
    intro x y hxy
    have hh := hf (cod x) (cod y)
    change (1 - 1 / 4) * (hammingDist (encode n x) (encode n y) : ℝ) ≤
      dist (f (cod x)) (f (cod y)) ∧ dist (f (cod x)) (f (cod y)) ≤
      (1 + 1 / 4) * (hammingDist (encode n x) (encode n y) : ℝ) at hh
    rw [distance_eq n hxy] at hh
    norm_num at hh ⊢
    simpa only [Function.comp_apply, D, bits_card] using hh
  have hpack' : (2 : ℝ) ^ n ≤ 5 ^ d := by exact_mod_cast hpack
  have hlogpack := Real.strictMonoOn_log.monotoneOn
    (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hpack'
  rw [Real.log_pow, Real.log_pow] at hlogpack
  have hdimBound : (d : ℝ) * Real.log 5 ≤ 16 * C * Real.log (n : ℝ) * Real.log 5 := by
    apply mul_le_mul_of_nonneg_right _ hl5.le
    norm_num at hd
    linarith [hd]
  have hpositive : 0 < (n : ℝ) * Real.log 2 := by positivity
  nlinarith only [hlogpack, hdimBound, hlarge, hpositive]
