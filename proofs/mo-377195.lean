import OMAStatements.S_mo_377195

open FirstOrder OMA.S_mo_377195
open scoped BigOperators Classical
noncomputable section

private def edgeFormula (k : ℕ) : Language.ring.Formula (Fin k) :=
  let y : Language.ring.Term (Fin k ⊕ Unit) := .var (.inr ())
  let p : FreeCommRing (Fin k ⊕ Unit) := ∏ i : Fin k, FreeCommRing.of (.inl i)
  ((y * y + y).equal (Ring.termOfFreeCommRing p)).iExs Unit

private theorem edge_value {F : Type} [Field F] {k : ℕ} (x : Fin k → F) :
    signedEdge (edgeFormula k) x =
      (if ∃ y : F, y^2 + y = ∏ i, x i then (1 : ℝ) else -1) := by
  classical
  simp only [signedEdge, edgeFormula, Language.Formula.realize_iExs, Language.Formula.realize_equal,
    Ring.realize_add, Ring.realize_mul, Language.Term.realize_var, Sum.elim_inr,
    Ring.realize_termOfFreeCommRing, map_prod, FreeCommRing.lift_of, Sum.elim_inl]
  congr 1
  apply propext
  exact ⟨fun ⟨f,h⟩ => ⟨f (), by simpa [pow_two] using h⟩,
    fun ⟨y,h⟩ => ⟨fun _ => y, by simpa [pow_two] using h⟩⟩

private def asMap (F : Type) [Field F] [CharP F 2] : F →+ F where
  toFun x := x^2 + x
  map_zero' := by simp
  map_add' x y := by
    rw [add_sq, show (2 : F) = 0 from CharTwo.two_eq_zero]
    ring

private theorem index_two (F : Type) [Field F] [Fintype F] [CharP F 2] :
    (asMap F).range.index = 2 := by
  rw [AddSubgroup.index_range]
  have hk (x : F) : x ∈ (asMap F).ker ↔ x = 0 ∨ x = 1 := by
    change x^2 + x = 0 ↔ _
    rw [show x^2 + x = x * (x + 1) by ring, mul_eq_zero]
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
  classical
  let e : (asMap F).ker ≃ Bool := {
    toFun := fun x => decide (x.val = 1)
    invFun := fun b => if b then ⟨1, (hk _).2 (Or.inr rfl)⟩ else ⟨0, (hk _).2 (Or.inl rfl)⟩
    left_inv := by
      rintro ⟨x,hx⟩
      rcases (hk x).1 hx with rfl | rfl <;> simp
    right_inv := by intro b; cases b <;> simp }
  simpa using Nat.card_congr e

private theorem character (F : Type) [Field F] [Fintype F] [CharP F 2] :
    ∃ χ : AddChar F ℝ, χ ≠ 1 ∧
      ∀ x : F, χ x = (if ∃ y : F, y^2 + y = x then (1 : ℝ) else -1) := by
  classical
  let H := (asMap F).range
  obtain ⟨a, ha, hcos⟩ := (AddSubgroup.index_eq_two_iff_exists_notMem_and.mp (index_two F))
  let s (x : F) : ℝ := if x ∈ H then 1 else -1
  have hmul (x y : F) : s (x+y) = s x * s y := by
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
    · simp [s, hx, hy, H.add_mem hx hy]
    · have h : x+y ∉ H := fun h => hy ((H.add_mem_cancel_left hx).mp h)
      simp [s, hx, hy, h]
    · have h : x+y ∉ H := fun h => hx ((H.add_mem_cancel_right hy).mp h)
      simp [s, hx, hy, h]
    · have h1 := (hcos x).resolve_right hx
      have h2 := (hcos y).resolve_right hy
      have he : x + a + (y + a) = x + y := by
        rw [show x + a + (y + a) = (x+y) + (a+a) by abel, CharTwo.add_self_eq_zero, add_zero]
      have h : x+y ∈ H := he ▸ H.add_mem h1 h2
      simp [s, hx, hy, h]
  let χ : AddChar F ℝ := ⟨s, by simp [s], hmul⟩
  refine ⟨χ, ?_, fun _ => rfl⟩
  intro h
  have eq := DFunLike.congr_fun h a
  change (if a ∈ H then (1:ℝ) else -1) = 1 at eq
  norm_num [show a ∉ H from ha] at eq

private theorem char_sum {F : Type} [Field F] (χ : AddChar F ℝ)
    {ι : Type} (s : Finset ι) (v : ι → F) :
    χ (∑ i ∈ s, v i) = ∏ i ∈ s, χ (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, χ.map_add_eq_mul, ih]

private theorem cube {F : Type} [Field F] [CharP F 2] {k : ℕ} (χ : AddChar F ℝ)
    (x : Fin k → F) (h : Fin k → Fˣ) :
    (∏ b : Fin k → Bool, χ (∏ i, if b i then x i + (h i : F) else x i)) =
      χ (∏ i, (h i : F)) := by
  rw [← char_sum]
  congr 1
  let f (i : Fin k) (b : Bool) := if b then x i + (h i : F) else x i
  change (∑ b : Fin k → Bool, ∏ i, f i (b i)) = _
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp [f, Fintype.sum_bool, add_comm, add_left_comm, CharTwo.add_self_eq_zero,
    CharTwo.add_cancel_left, CharTwo.add_cancel_right]

private theorem units_average {F : Type} [Field F] [Fintype F] (χ : AddChar F ℝ) (hχ : χ ≠ 1) :
    (𝔼 t : Fˣ, χ (t : F)) = -1 / Fintype.card Fˣ := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  have h := χ.sum_eq_zero_of_ne_one hχ
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun a => χ a) 0, χ.map_zero_eq_one] at h
  have hu : (∑ t : Fˣ, χ (t : F)) = ∑ x : {x : F // x ≠ 0}, χ (x : F) :=
    Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)
  linarith

private theorem dev_value {F : Type} [Field F] [Fintype F] [CharP F 2] {k : ℕ}
    (χ : AddChar F ℝ) (hχ : χ ≠ 1) :
    deviation (F := F) (fun x : Fin (k+1) → F => χ (∏ i, x i)) =
      -1 / Fintype.card Fˣ := by
  classical
  unfold deviation
  simp_rw [cube, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h (g : Fin k → Fˣ) :
      (𝔼 t : Fˣ, χ ((t : F) * ∏ i, (g i : F))) = -1 / Fintype.card Fˣ := by
    rw [← units_average χ hχ]
    apply Fintype.expect_equiv (Equiv.mulRight (∏ i, g i))
    intro t
    change χ _ = χ ((t * ∏ i, g i : Fˣ) : F)
    simp [Units.coe_prod]
  simp_rw [h]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_377195.main := by
  classical
  intro k hk
  refine ⟨edgeFormula (k+1), ?_⟩
  intro N ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1/ε)
  let n := max N m + 2
  let F := GaloisField 2 n
  letI : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (n := n) (by dsimp [n]; omega)
  have hn : n < 2^n := Nat.lt_two_pow_self
  have hN : N ≤ Fintype.card F := by
    rw [hc]
    have hnN : N ≤ n := (Nat.le_max_left N m).trans (by dsimp [n]; omega)
    omega
  refine ⟨F, inferInstance, inferInstance, hN, ?_, ?_⟩
  · intro x π
    simp [edge_value, Function.comp_def, Equiv.prod_comp π x]
  · obtain ⟨χ, hχ, hs⟩ := character F
    have he (x : Fin (k+1) → F) : signedEdge (edgeFormula (k+1)) x = χ (∏ i, x i) := by
      rw [edge_value, hs]
      split <;> rename_i h <;> simp [h]
    rw [funext he, dev_value χ hχ, abs_div]
    have hcard := Fintype.card_eq_card_units_add_one F
    have hunit : m < Fintype.card Fˣ := by
      have hmn : m + 1 < n := by dsimp [n]; omega
      omega
    have hu : (1 / ε : ℝ) < Fintype.card Fˣ := lt_trans hm (by exact_mod_cast hunit)
    have hp : (0 : ℝ) < Fintype.card Fˣ := by positivity
    rw [abs_of_pos hp, abs_neg, abs_one, div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ hε).1 hu
