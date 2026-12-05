import OMAStatements.S_mo_481805

namespace MO481805

abbrev Idx (j : ℕ) : Type := Fin j → Fin 4

abbrev Mat (j : ℕ) : Type := Matrix (Idx j) (Idx j) ℚ

abbrev Stage (j : ℕ) : Type := Mat j × Mat j

def idxSnocEquiv (j : ℕ) : Idx j × Fin 4 ≃ Idx (j + 1) where
  toFun p := Fin.snoc p.1 p.2
  invFun u := (Fin.init u, u (Fin.last j))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv u := Fin.snoc_init_self u

def idxConsEquiv (j : ℕ) : Fin 4 × Idx j ≃ Idx (j + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun u := (u 0, Fin.tail u)
  left_inv p := by
    ext
    · simp [Fin.cons_zero]
    · simp [Fin.tail_cons]
  right_inv u := Fin.cons_self_tail u

def stepFst {j : ℕ} (p : Stage j) : Mat (j + 1) :=
  fun u v =>
    if u (Fin.last j) = v (Fin.last j) then
      if u (Fin.last j) = 0 then p.1 (Fin.init u) (Fin.init v)
      else p.2 (Fin.init u) (Fin.init v)
    else 0

def stepSnd {j : ℕ} (p : Stage j) : Mat (j + 1) :=
  fun u v =>
    if u (Fin.last j) = v (Fin.last j) then
      if (u (Fin.last j)).val < 2 then p.1 (Fin.init u) (Fin.init v)
      else p.2 (Fin.init u) (Fin.init v)
    else 0

def stepFun {j : ℕ} (p : Stage j) : Stage (j + 1) := (stepFst p, stepSnd p)

lemma eq_iff_init_of_last_eq {j : ℕ} {u v : Idx (j + 1)}
    (hlast : u (Fin.last j) = v (Fin.last j)) :
    u = v ↔ Fin.init u = Fin.init v := by
  constructor
  · intro h; subst h; rfl
  · intro h
    rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, h, hlast]

def step (j : ℕ) : Stage j →ₐ[ℚ] Stage (j + 1) where
  toFun := stepFun
  map_one' := by
    apply Prod.ext
    · ext u v
      change stepFst (1 : Stage j) u v = (1 : Mat (j + 1)) u v
      rw [stepFst, Matrix.one_apply]
      by_cases hlast : u (Fin.last j) = v (Fin.last j)
      · rw [if_pos hlast]
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte]
          split_ifs <;> exact Matrix.one_apply_eq _
        · have hinit : Fin.init u ≠ Fin.init v :=
            fun h => huv ((eq_iff_init_of_last_eq hlast).2 h)
          rw [if_neg huv]
          split_ifs <;> exact Matrix.one_apply_ne hinit
      · have hne : u ≠ v := fun h => hlast (by subst h; rfl)
        rw [if_neg hlast, if_neg hne]
    · ext u v
      change stepSnd (1 : Stage j) u v = (1 : Mat (j + 1)) u v
      rw [stepSnd, Matrix.one_apply]
      by_cases hlast : u (Fin.last j) = v (Fin.last j)
      · rw [if_pos hlast]
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte]
          split_ifs <;> exact Matrix.one_apply_eq _
        · have hinit : Fin.init u ≠ Fin.init v :=
            fun h => huv ((eq_iff_init_of_last_eq hlast).2 h)
          rw [if_neg huv]
          split_ifs <;> exact Matrix.one_apply_ne hinit
      · have hne : u ≠ v := fun h => hlast (by subst h; rfl)
        rw [if_neg hlast, if_neg hne]
  map_mul' p q := by
    apply Prod.ext
    · ext u w
      change stepFst (p * q) u w = (stepFst p * stepFst q) u w
      rw [Matrix.mul_apply, ← (idxSnocEquiv j).sum_comp]
      simp only [idxSnocEquiv, Equiv.coe_fn_mk, stepFst, Fin.snoc_last, Fin.init_snoc]
      rw [Fintype.sum_prod_type_right]
      by_cases hlast : u (Fin.last j) = w (Fin.last j)
      · rw [if_pos hlast, Finset.sum_eq_single (u (Fin.last j))]
        · simp only [↓reduceIte, hlast]
          split_ifs
          · exact Matrix.mul_apply
          · exact Matrix.mul_apply
        · intro b _ hb
          have hbu : u (Fin.last j) ≠ b := hb.symm
          simp [hbu]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hlast]
        symm
        apply Finset.sum_eq_zero
        intro b _
        apply Finset.sum_eq_zero
        intro x _
        by_cases h1 : u (Fin.last j) = b
        · have h2 : b ≠ w (Fin.last j) := by rw [← h1]; exact hlast
          simp [h1, h2]
        · simp [h1]
    · ext u w
      change stepSnd (p * q) u w = (stepSnd p * stepSnd q) u w
      rw [Matrix.mul_apply, ← (idxSnocEquiv j).sum_comp]
      simp only [idxSnocEquiv, Equiv.coe_fn_mk, stepSnd, Fin.snoc_last, Fin.init_snoc]
      rw [Fintype.sum_prod_type_right]
      by_cases hlast : u (Fin.last j) = w (Fin.last j)
      · rw [if_pos hlast, Finset.sum_eq_single (u (Fin.last j))]
        · simp only [↓reduceIte, hlast]
          split_ifs
          · exact Matrix.mul_apply
          · exact Matrix.mul_apply
        · intro b _ hb
          have hbu : u (Fin.last j) ≠ b := hb.symm
          simp [hbu]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hlast]
        symm
        apply Finset.sum_eq_zero
        intro b _
        apply Finset.sum_eq_zero
        intro x _
        by_cases h1 : u (Fin.last j) = b
        · have h2 : b ≠ w (Fin.last j) := by rw [← h1]; exact hlast
          simp [h1, h2]
        · simp [h1]
  map_zero' := by
    apply Prod.ext
    · ext u v
      change stepFst (0 : Stage j) u v = (0 : Mat (j + 1)) u v
      simp [stepFst]
    · ext u v
      change stepSnd (0 : Stage j) u v = (0 : Mat (j + 1)) u v
      simp [stepSnd]
  map_add' p q := by
    apply Prod.ext
    · ext u v
      change stepFst (p + q) u v = (stepFst p + stepFst q) u v
      rw [Matrix.add_apply, stepFst, stepFst, stepFst]
      split_ifs <;> simp
    · ext u v
      change stepSnd (p + q) u v = (stepSnd p + stepSnd q) u v
      rw [Matrix.add_apply, stepSnd, stepSnd, stepSnd]
      split_ifs <;> simp
  commutes' r := by
    apply Prod.ext
    · ext u v
      change stepFst (algebraMap ℚ (Stage j) r) u v = (algebraMap ℚ (Stage (j + 1)) r).1 u v
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, stepFst]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hlast : u (Fin.last j) = v (Fin.last j)
      · rw [if_pos hlast]
        by_cases huv : u = v
        · subst huv; simp
        · have hinit : Fin.init u ≠ Fin.init v :=
            fun h => huv ((eq_iff_init_of_last_eq hlast).2 h)
          simp [huv, hinit]
      · have hne : u ≠ v := fun h => hlast (by subst h; rfl)
        rw [if_neg hlast, if_neg hne, mul_zero]
    · ext u v
      change stepSnd (algebraMap ℚ (Stage j) r) u v = (algebraMap ℚ (Stage (j + 1)) r).2 u v
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, stepSnd]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hlast : u (Fin.last j) = v (Fin.last j)
      · rw [if_pos hlast]
        by_cases huv : u = v
        · subst huv; simp
        · have hinit : Fin.init u ≠ Fin.init v :=
            fun h => huv ((eq_iff_init_of_last_eq hlast).2 h)
          simp [huv, hinit]
      · have hne : u ≠ v := fun h => hlast (by subst h; rfl)
        rw [if_neg hlast, if_neg hne, mul_zero]

lemma step_injective (j : ℕ) : Function.Injective (step j) := by
  intro p q hpq
  apply Prod.ext
  · ext x y
    have h := congrFun (congrFun (congrArg Prod.fst hpq) (Fin.snoc x 0)) (Fin.snoc y 0)
    simpa [step, stepFun, stepFst] using h
  · ext x y
    have h := congrFun (congrFun (congrArg Prod.fst hpq) (Fin.snoc x 1)) (Fin.snoc y 1)
    simpa [step, stepFun, stepFst] using h

lemma trace_step_fst {j : ℕ} (p : Stage j) :
    Matrix.trace (step j p).1 = Matrix.trace p.1 + 3 * Matrix.trace p.2 := by
  change ∑ u : Idx (j + 1), stepFst p u u = _
  rw [← (idxSnocEquiv j).sum_comp]
  simp only [idxSnocEquiv, Equiv.coe_fn_mk, stepFst, Fin.snoc_last, Fin.init_snoc, ↓reduceIte]
  rw [Fintype.sum_prod_type_right, Fin.sum_univ_four]
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  simp only [Fin.isValue, ↓reduceIte, h1, h2, h3]
  change Matrix.trace p.1 + Matrix.trace p.2 + Matrix.trace p.2 + Matrix.trace p.2 = _
  ring

lemma trace_step_snd {j : ℕ} (p : Stage j) :
    Matrix.trace (step j p).2 = 2 * Matrix.trace p.1 + 2 * Matrix.trace p.2 := by
  change ∑ u : Idx (j + 1), stepSnd p u u = _
  rw [← (idxSnocEquiv j).sum_comp]
  simp only [idxSnocEquiv, Equiv.coe_fn_mk, stepSnd, Fin.snoc_last, Fin.init_snoc, ↓reduceIte]
  rw [Fintype.sum_prod_type_right, Fin.sum_univ_four]
  have h0 : (0 : Fin 4).val < 2 := by decide
  have h1 : (1 : Fin 4).val < 2 := by decide
  have h2 : ¬ ((2 : Fin 4).val < 2) := by decide
  have h3 : ¬ ((3 : Fin 4).val < 2) := by decide
  simp only [Fin.isValue, h0, h1, h2, h3, ↓reduceIte]
  change Matrix.trace p.1 + Matrix.trace p.1 + Matrix.trace p.2 + Matrix.trace p.2 = _
  ring

def stageCast {j k : ℕ} (h : j = k) : Stage j ≃ₐ[ℚ] Stage k :=
  h ▸ AlgEquiv.refl

def stepBy : (j d : ℕ) → Stage j →ₐ[ℚ] Stage (j + d)
  | j, 0 => AlgHom.id ℚ (Stage j)
  | j, d + 1 => (step (j + d)).comp (stepBy j d)

lemma stepBy_injective (j d : ℕ) : Function.Injective (stepBy j d) := by
  induction d with
  | zero => exact Function.injective_id
  | succ d ih => exact (step_injective (j + d)).comp ih

def stepLe {j k : ℕ} (h : j ≤ k) : Stage j →ₐ[ℚ] Stage k :=
  (stageCast (Nat.add_sub_of_le h)).toAlgHom.comp (stepBy j (k - j))

lemma stepLe_injective {j k : ℕ} (h : j ≤ k) : Function.Injective (stepLe h) :=
  (stageCast (Nat.add_sub_of_le h)).injective.comp (stepBy_injective j (k - j))

lemma stepLe_refl (j : ℕ) (x : Stage j) : stepLe (le_refl j) x = x := by
  have haux : ∀ (m : ℕ) (hm : j + m = j), m = 0 → stageCast hm (stepBy j m x) = x := by
    rintro _ _ rfl; rfl
  exact haux (j - j) (Nat.add_sub_of_le (le_refl j)) (Nat.sub_self j)

lemma stepLe_step {j k : ℕ} (h : j ≤ k) (x : Stage j) :
    step k (stepLe h x) = stepLe (Nat.le_succ_of_le h) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have haux : ∀ (m1 m2 : ℕ) (e1 : j + m1 = j + d) (e2 : j + m2 = j + d + 1),
      m1 = d → m2 = d + 1 →
      step (j + d) (stageCast e1 (stepBy j m1 x)) = stageCast e2 (stepBy j m2 x) := by
    rintro _ _ _ _ rfl rfl; rfl
  exact haux (j + d - j) (j + d + 1 - j) (Nat.add_sub_of_le h)
    (Nat.add_sub_of_le (Nat.le_succ_of_le h)) (Nat.add_sub_cancel_left j d) (by omega)

lemma stepLe_succ (j : ℕ) (x : Stage j) :
    stepLe (Nat.le_succ j) x = step j x := by
  rw [← stepLe_step (le_refl j) x, stepLe_refl]

lemma stepLe_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : Stage i) :
    stepLe hjk (stepLe hij x) = stepLe (hij.trans hjk) x := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    have hi : i = 0 := Nat.eq_zero_of_le_zero (hij.trans hjk)
    subst hi; subst hj
    simp [stepLe_refl]
  | succ k ih =>
    by_cases hjk' : j ≤ k
    · rw [← stepLe_step hjk', ih hjk', stepLe_step]
    · have hjk_eq : j = k + 1 := by omega
      subst hjk_eq
      rw [stepLe_refl]

def Rel (x y : Σ j : ℕ, Stage j) : Prop :=
  ∃ (k : ℕ) (hx : x.1 ≤ k) (hy : y.1 ≤ k), stepLe hx x.2 = stepLe hy y.2

lemma rel_iff_of_le {x y : Σ j : ℕ, Stage j} {k : ℕ} (hx : x.1 ≤ k) (hy : y.1 ≤ k) :
    Rel x y ↔ stepLe hx x.2 = stepLe hy y.2 := by
  constructor
  · rintro ⟨m, hxm, hym, h⟩
    have h1 : stepLe (le_max_left k m) (stepLe hx x.2) =
        stepLe (le_max_left k m) (stepLe hy y.2) := by
      rw [stepLe_trans, stepLe_trans]
      rw [← stepLe_trans hxm (le_max_right k m), ← stepLe_trans hym (le_max_right k m), h]
    exact stepLe_injective (le_max_left k m) h1
  · intro h
    exact ⟨k, hx, hy, h⟩

def setoidA : Setoid (Σ j : ℕ, Stage j) where
  r := Rel
  iseqv :=
    { refl := fun x => ⟨x.1, le_refl _, le_refl _, rfl⟩
      symm := fun ⟨k, hx, hy, h⟩ => ⟨k, hy, hx, h.symm⟩
      trans := fun {x y z} ⟨k₁, hx1, hy1, h1⟩ ⟨k₂, hy2, hz2, h2⟩ => by
        refine ⟨max k₁ k₂, hx1.trans (le_max_left _ _), hz2.trans (le_max_right _ _), ?_⟩
        rw [← stepLe_trans hx1 (le_max_left _ _), h1, stepLe_trans,
          ← stepLe_trans hy2 (le_max_right _ _), h2, stepLe_trans] }

def A : Type := Quotient setoidA

def iota (j : ℕ) (x : Stage j) : A := Quotient.mk setoidA ⟨j, x⟩

lemma iota_eq_iff {j : ℕ} {x y : Stage j} : iota j x = iota j y ↔ x = y := by
  change Quotient.mk setoidA ⟨j, x⟩ = Quotient.mk setoidA ⟨j, y⟩ ↔ x = y
  rw [Quotient.eq]
  change Rel ⟨j, x⟩ ⟨j, y⟩ ↔ x = y
  rw [rel_iff_of_le (le_refl j) (le_refl j), stepLe_refl, stepLe_refl]

lemma iota_stepLe {j k : ℕ} (h : j ≤ k) (x : Stage j) :
    iota k (stepLe h x) = iota j x := by
  apply Quotient.sound
  exact ⟨k, le_refl k, h, stepLe_refl k _⟩

lemma iota_step (j : ℕ) (x : Stage j) :
    iota (j + 1) (step j x) = iota j x := by
  rw [← stepLe_succ]
  exact iota_stepLe (Nat.le_succ j) x

instance : Zero A := ⟨iota 0 0⟩

instance : One A := ⟨iota 0 1⟩

instance : Add A where
  add := Quotient.lift₂
    (fun x y => iota (max x.1 y.1) (stepLe (le_max_left _ _) x.2 + stepLe (le_max_right _ _) y.2))
    (fun x₁ y₁ x₂ y₂ hx hy => by
      let M := max (max x₁.1 y₁.1) (max x₂.1 y₂.1)
      have hx₁ : x₁.1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have hy₁ : y₁.1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have hx₂ : x₂.1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hy₂ : y₂.1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have ex : stepLe hx₁ x₁.2 = stepLe hx₂ x₂.2 := (rel_iff_of_le hx₁ hx₂).1 hx
      have ey : stepLe hy₁ y₁.2 = stepLe hy₂ y₂.2 := (rel_iff_of_le hy₁ hy₂).1 hy
      apply Quotient.sound
      refine ⟨M, le_max_left _ _, le_max_right _ _, ?_⟩
      simp only [map_add, stepLe_trans, ex, ey])

instance : Neg A where
  neg := Quotient.lift (fun x => iota x.1 (-x.2)) (fun x y h => by
    rcases h with ⟨k, hx, hy, hxy⟩
    apply Quotient.sound
    refine ⟨k, hx, hy, ?_⟩
    simp [map_neg, hxy])

instance : Mul A where
  mul := Quotient.lift₂
    (fun x y => iota (max x.1 y.1) (stepLe (le_max_left _ _) x.2 * stepLe (le_max_right _ _) y.2))
    (fun x₁ y₁ x₂ y₂ hx hy => by
      let M := max (max x₁.1 y₁.1) (max x₂.1 y₂.1)
      have hx₁ : x₁.1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have hy₁ : y₁.1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have hx₂ : x₂.1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hy₂ : y₂.1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have ex : stepLe hx₁ x₁.2 = stepLe hx₂ x₂.2 := (rel_iff_of_le hx₁ hx₂).1 hx
      have ey : stepLe hy₁ y₁.2 = stepLe hy₂ y₂.2 := (rel_iff_of_le hy₁ hy₂).1 hy
      apply Quotient.sound
      refine ⟨M, le_max_left _ _, le_max_right _ _, ?_⟩
      simp only [map_mul, stepLe_trans, ex, ey])

instance : SMul ℚ A where
  smul q := Quotient.lift (fun x => iota x.1 (q • x.2)) (fun x y h => by
    rcases h with ⟨k, hx, hy, hxy⟩
    apply Quotient.sound
    refine ⟨k, hx, hy, ?_⟩
    simp [map_smul, hxy])

lemma iota_zero (j : ℕ) : iota j 0 = (0 : A) := by
  change iota j 0 = iota 0 0
  have h := iota_stepLe (Nat.zero_le j) (0 : Stage 0)
  simpa [map_zero] using h

lemma iota_one (j : ℕ) : iota j 1 = (1 : A) := by
  change iota j 1 = iota 0 1
  have h := iota_stepLe (Nat.zero_le j) (1 : Stage 0)
  simpa [map_one] using h

lemma iota_add (j : ℕ) (x y : Stage j) : iota j (x + y) = iota j x + iota j y := by
  change iota j (x + y) = iota (max j j) (stepLe (le_max_left j j) x + stepLe (le_max_right j j) y)
  apply Quotient.sound
  refine ⟨max j j, le_max_left j j, le_refl _, ?_⟩
  rw [stepLe_refl, map_add]

lemma iota_neg (j : ℕ) (x : Stage j) : iota j (-x) = -iota j x := rfl

lemma iota_mul (j : ℕ) (x y : Stage j) : iota j (x * y) = iota j x * iota j y := by
  change iota j (x * y) = iota (max j j) (stepLe (le_max_left j j) x * stepLe (le_max_right j j) y)
  apply Quotient.sound
  refine ⟨max j j, le_max_left j j, le_refl _, ?_⟩
  rw [stepLe_refl, map_mul]

lemma iota_smul (j : ℕ) (q : ℚ) (x : Stage j) : iota j (q • x) = q • iota j x := rfl

lemma exists_common_two (a b : A) :
    ∃ (j : ℕ) (x y : Stage j), a = iota j x ∧ b = iota j y := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      refine ⟨max x.1 y.1, stepLe (le_max_left _ _) x.2, stepLe (le_max_right _ _) y.2, ?_, ?_⟩
      · exact (iota_stepLe _ _).symm
      · exact (iota_stepLe _ _).symm

lemma exists_common_three (a b c : A) :
    ∃ (j : ℕ) (x y z : Stage j), a = iota j x ∧ b = iota j y ∧ c = iota j z := by
  rcases exists_common_two a b with ⟨j₁, x₁, y₁, rfl, rfl⟩
  induction c using Quotient.ind with
  | _ z =>
    refine ⟨max j₁ z.1, stepLe (le_max_left _ _) x₁, stepLe (le_max_left _ _) y₁,
      stepLe (le_max_right _ _) z.2, ?_, ?_, ?_⟩
    · exact (iota_stepLe _ _).symm
    · exact (iota_stepLe _ _).symm
    · exact (iota_stepLe _ _).symm

instance : Ring A :=
  { add := (· + ·)
    add_assoc := fun a b c => by
      rcases exists_common_three a b c with ⟨j, x, y, z, rfl, rfl, rfl⟩
      simp only [← iota_add, add_assoc]
    zero := 0
    zero_add := fun a => by
      induction a using Quotient.ind with
      | _ x =>
        change (0 : A) + iota x.1 x.2 = iota x.1 x.2
        rw [← iota_zero x.1, ← iota_add, zero_add]
    add_zero := fun a => by
      induction a using Quotient.ind with
      | _ x =>
        change iota x.1 x.2 + (0 : A) = iota x.1 x.2
        rw [← iota_zero x.1, ← iota_add, add_zero]
    nsmul := nsmulRec
    neg := (- ·)
    zsmul := zsmulRec
    neg_add_cancel := fun a => by
      induction a using Quotient.ind with
      | _ x =>
        change -iota x.1 x.2 + iota x.1 x.2 = 0
        rw [← iota_neg, ← iota_add, neg_add_cancel, iota_zero]
    add_comm := fun a b => by
      rcases exists_common_two a b with ⟨j, x, y, rfl, rfl⟩
      simp only [← iota_add, add_comm]
    mul := (· * ·)
    left_distrib := fun a b c => by
      rcases exists_common_three a b c with ⟨j, x, y, z, rfl, rfl, rfl⟩
      simp only [← iota_add, ← iota_mul, left_distrib]
    right_distrib := fun a b c => by
      rcases exists_common_three a b c with ⟨j, x, y, z, rfl, rfl, rfl⟩
      simp only [← iota_add, ← iota_mul, right_distrib]
    zero_mul := fun a => by
      induction a using Quotient.ind with
      | _ x =>
        change 0 * iota x.1 x.2 = 0
        rw [← iota_zero x.1, ← iota_mul, zero_mul]
    mul_zero := fun a => by
      induction a using Quotient.ind with
      | _ x =>
        change iota x.1 x.2 * 0 = 0
        rw [← iota_zero x.1, ← iota_mul, mul_zero]
    mul_assoc := fun a b c => by
      rcases exists_common_three a b c with ⟨j, x, y, z, rfl, rfl, rfl⟩
      simp only [← iota_mul, mul_assoc]
    one := 1
    one_mul := fun a => by
      induction a using Quotient.ind with
      | _ x =>
        change 1 * iota x.1 x.2 = iota x.1 x.2
        rw [← iota_one x.1, ← iota_mul, one_mul]
    mul_one := fun a => by
      induction a using Quotient.ind with
      | _ x =>
        change iota x.1 x.2 * 1 = iota x.1 x.2
        rw [← iota_one x.1, ← iota_mul, mul_one] }

instance : Module ℚ A where
  one_smul a := by
    induction a using Quotient.ind with
    | _ x =>
      change (1 : ℚ) • iota x.1 x.2 = iota x.1 x.2
      rw [← iota_smul, one_smul]
  mul_smul p q a := by
    induction a using Quotient.ind with
    | _ x =>
      change (p * q) • iota x.1 x.2 = p • (q • iota x.1 x.2)
      simp only [← iota_smul, mul_smul]
  smul_zero q := by
    change q • iota 0 0 = iota 0 0
    rw [← iota_smul, smul_zero]
  smul_add q a b := by
    rcases exists_common_two a b with ⟨j, x, y, rfl, rfl⟩
    simp only [← iota_add, ← iota_smul, smul_add]
  add_smul p q a := by
    induction a using Quotient.ind with
    | _ x =>
      change (p + q) • iota x.1 x.2 = p • iota x.1 x.2 + q • iota x.1 x.2
      simp only [← iota_smul, ← iota_add, add_smul]
  zero_smul a := by
    induction a using Quotient.ind with
    | _ x =>
      change (0 : ℚ) • iota x.1 x.2 = 0
      rw [← iota_smul, zero_smul, iota_zero]

instance : Algebra ℚ A :=
  Algebra.ofModule
    (fun q a b => by
      rcases exists_common_two a b with ⟨j, x, y, rfl, rfl⟩
      simp only [← iota_smul, ← iota_mul, smul_mul_assoc])
    (fun q a b => by
      rcases exists_common_two a b with ⟨j, x, y, rfl, rfl⟩
      simp only [← iota_smul, ← iota_mul, mul_smul_comm])

def iotaAlg (j : ℕ) : Stage j →ₐ[ℚ] A where
  toFun := iota j
  map_one' := iota_one j
  map_mul' := iota_mul j
  map_zero' := iota_zero j
  map_add' := iota_add j
  commutes' q := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, iota_smul, iota_one]

lemma iotaAlg_injective (j : ℕ) : Function.Injective (iotaAlg j) :=
  fun _ _ h => iota_eq_iff.1 h

lemma iotaAlg_step (j : ℕ) (x : Stage j) :
    iotaAlg (j + 1) (step j x) = iotaAlg j x :=
  iota_step j x

lemma iotaAlg_stepLe {j k : ℕ} (h : j ≤ k) (x : Stage j) :
    iotaAlg k (stepLe h x) = iotaAlg j x :=
  iota_stepLe h x

lemma exists_common_fin {ι : Type*} [Fintype ι] (f : ι → A) :
    ∃ (j : ℕ) (g : ι → Stage j), ∀ i, f i = iotaAlg j (g i) := by
  classical
  have hrep : ∀ i : ι, ∃ p : Σ j : ℕ, Stage j, iota p.1 p.2 = f i := fun i =>
    Quotient.exists_rep (f i)
  choose p hp using hrep
  let j := Finset.univ.sup (fun i => (p i).1)
  refine ⟨j, fun i => stepLe (Finset.le_sup (f := fun i => (p i).1) (Finset.mem_univ i)) (p i).2, ?_⟩
  intro i
  rw [← hp i]
  exact (iota_stepLe _ _).symm

-- Part 5: Explicit isomorphism A ≃ₐ[ℚ] Matrix (Fin 4) (Fin 4) A

def psiFst {j : ℕ} (M : Matrix (Fin 4) (Fin 4) (Stage j)) : Mat (j + 1) :=
  fun u v => (M (u 0) (v 0)).1 (Fin.tail u) (Fin.tail v)

def psiSnd {j : ℕ} (M : Matrix (Fin 4) (Fin 4) (Stage j)) : Mat (j + 1) :=
  fun u v => (M (u 0) (v 0)).2 (Fin.tail u) (Fin.tail v)

def psiStageFun {j : ℕ} (M : Matrix (Fin 4) (Fin 4) (Stage j)) : Stage (j + 1) :=
  (psiFst M, psiSnd M)

def psiStageInvFun {j : ℕ} (p : Stage (j + 1)) : Matrix (Fin 4) (Fin 4) (Stage j) :=
  fun a b =>
    (fun x y => p.1 (Fin.cons a x) (Fin.cons b y),
     fun x y => p.2 (Fin.cons a x) (Fin.cons b y))

lemma eq_iff_tail_of_zero_eq {j : ℕ} {u v : Idx (j + 1)} (h0 : u 0 = v 0) :
    u = v ↔ Fin.tail u = Fin.tail v := by
  constructor
  · intro h; subst h; rfl
  · intro h
    rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, h, h0]

def psiStage (j : ℕ) : Matrix (Fin 4) (Fin 4) (Stage j) ≃ₐ[ℚ] Stage (j + 1) where
  toFun := psiStageFun
  invFun := psiStageInvFun
  left_inv M := by
    apply Matrix.ext
    intro a b
    apply Prod.ext <;> (ext x y; simp [psiStageFun, psiFst, psiSnd, psiStageInvFun])
  right_inv p := by
    apply Prod.ext <;> (ext u v; simp [psiStageFun, psiFst, psiSnd, psiStageInvFun, Fin.cons_self_tail])
  map_mul' M N := by
    apply Prod.ext
    · ext u w
      change psiFst (M * N) u w = (psiFst M * psiFst N) u w
      rw [Matrix.mul_apply, ← (idxConsEquiv j).sum_comp]
      simp only [idxConsEquiv, Equiv.coe_fn_mk, psiFst, Fin.cons_zero, Fin.tail_cons]
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_apply, Prod.fst_sum, Prod.fst_mul, Matrix.sum_apply]
    · ext u w
      change psiSnd (M * N) u w = (psiSnd M * psiSnd N) u w
      rw [Matrix.mul_apply, ← (idxConsEquiv j).sum_comp]
      simp only [idxConsEquiv, Equiv.coe_fn_mk, psiSnd, Fin.cons_zero, Fin.tail_cons]
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_apply, Prod.snd_sum, Prod.snd_mul, Matrix.sum_apply]
  map_add' M N := by
    apply Prod.ext
    · ext u v
      change psiFst (M + N) u v = (psiFst M + psiFst N) u v
      rw [Matrix.add_apply, psiFst, psiFst, psiFst]
      rfl
    · ext u v
      change psiSnd (M + N) u v = (psiSnd M + psiSnd N) u v
      rw [Matrix.add_apply, psiSnd, psiSnd, psiSnd]
      rfl
  commutes' q := by
    apply Prod.ext
    · ext u v
      change psiFst (algebraMap ℚ (Matrix (Fin 4) (Fin 4) (Stage j)) q) u v =
        (algebraMap ℚ (Stage (j + 1)) q).1 u v
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, psiFst]
      simp only [Matrix.smul_apply, Matrix.one_apply, Prod.smul_fst, Prod.fst_one, smul_eq_mul]
      by_cases h0 : u 0 = v 0
      · rw [if_pos h0]
        by_cases huv : u = v
        · subst huv; simp
        · have ht : Fin.tail u ≠ Fin.tail v := fun h => huv ((eq_iff_tail_of_zero_eq h0).2 h)
          simp [huv, ht]
      · have hne : u ≠ v := fun h => h0 (by subst h; rfl)
        simp [h0, hne]
    · ext u v
      change psiSnd (algebraMap ℚ (Matrix (Fin 4) (Fin 4) (Stage j)) q) u v =
        (algebraMap ℚ (Stage (j + 1)) q).2 u v
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, psiSnd]
      simp only [Matrix.smul_apply, Matrix.one_apply, Prod.smul_snd, Prod.snd_one, smul_eq_mul]
      by_cases h0 : u 0 = v 0
      · rw [if_pos h0]
        by_cases huv : u = v
        · subst huv; simp
        · have ht : Fin.tail u ≠ Fin.tail v := fun h => huv ((eq_iff_tail_of_zero_eq h0).2 h)
          simp [huv, ht]
      · have hne : u ≠ v := fun h => h0 (by subst h; rfl)
        simp [h0, hne]

lemma init_zero {j : ℕ} (u : Idx (j + 2)) : Fin.init u 0 = u 0 := rfl

lemma tail_last {j : ℕ} (u : Idx (j + 2)) : Fin.tail u (Fin.last j) = u (Fin.last (j + 1)) := rfl

lemma init_tail {j : ℕ} (u : Idx (j + 2)) : Fin.init (Fin.tail u) = Fin.tail (Fin.init u) := by
  funext i
  exact congrArg u (Fin.ext rfl)

lemma psiStage_step (j : ℕ) (M : Matrix (Fin 4) (Fin 4) (Stage j)) :
    psiStage (j + 1) (M.map (step j)) = step (j + 1) (psiStage j M) := by
  apply Prod.ext
  · ext u v
    change psiFst (M.map (step j)) u v = stepFst (psiStageFun M) u v
    simp only [psiFst, psiSnd, Matrix.map_apply, step, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, stepFun, stepFst, psiStageFun,
      tail_last, init_zero, init_tail]
  · ext u v
    change psiSnd (M.map (step j)) u v = stepSnd (psiStageFun M) u v
    simp only [psiFst, psiSnd, Matrix.map_apply, step, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, stepFun, stepSnd, psiStageFun,
      tail_last, init_zero, init_tail]

lemma psiStage_symm_step (j : ℕ) (p : Stage (j + 1)) :
    (psiStage (j + 1)).symm (step (j + 1) p) = ((psiStage j).symm p).map (step j) := by
  apply (psiStage (j + 1)).injective
  rw [AlgEquiv.apply_symm_apply, psiStage_step, AlgEquiv.apply_symm_apply]

def phiStage (j : ℕ) : Stage j →ₐ[ℚ] Matrix (Fin 4) (Fin 4) A :=
  ((iotaAlg j).mapMatrix).comp (((psiStage j).symm.toAlgHom).comp (step j))

lemma phiStage_apply (j : ℕ) (x : Stage j) (a b : Fin 4) :
    phiStage j x a b = iotaAlg j ((psiStage j).symm (step j x) a b) := rfl

lemma phiStage_step (j : ℕ) (x : Stage j) :
    phiStage (j + 1) (step j x) = phiStage j x := by
  apply Matrix.ext
  intro a b
  rw [phiStage_apply, phiStage_apply, psiStage_symm_step, Matrix.map_apply, iotaAlg_step]

lemma phiStage_stepLe {j k : ℕ} (h : j ≤ k) (x : Stage j) :
    phiStage k (stepLe h x) = phiStage j x := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    rw [stepLe_refl]
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [← stepLe_step hjk, phiStage_step, ih hjk]
    · have hj : j = k + 1 := by omega
      subst hj
      rw [stepLe_refl]

def phiFun : A → Matrix (Fin 4) (Fin 4) A :=
  Quotient.lift (fun x => phiStage x.1 x.2) (fun x y h => by
    rcases h with ⟨k, hx, hy, hxy⟩
    rw [← phiStage_stepLe hx, ← phiStage_stepLe hy, hxy])

def phiAlg : A →ₐ[ℚ] Matrix (Fin 4) (Fin 4) A where
  toFun := phiFun
  map_one' := by
    change phiStage 0 1 = 1
    exact map_one (phiStage 0)
  map_mul' a b := by
    rcases exists_common_two a b with ⟨j, x, y, rfl, rfl⟩
    rw [← iota_mul]
    exact map_mul (phiStage j) x y
  map_zero' := by
    change phiStage 0 0 = 0
    exact map_zero (phiStage 0)
  map_add' a b := by
    rcases exists_common_two a b with ⟨j, x, y, rfl, rfl⟩
    rw [← iota_add]
    exact map_add (phiStage j) x y
  commutes' q := by
    rw [Algebra.algebraMap_eq_smul_one, ← iota_one 0, ← iota_smul]
    change phiStage 0 (q • (1 : Stage 0)) = algebraMap ℚ (Matrix (Fin 4) (Fin 4) A) q
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (phiStage 0).commutes q

lemma phiAlg_bijective : Function.Bijective phiAlg := by
  constructor
  · intro a b hab
    rcases exists_common_two a b with ⟨j, x, y, rfl, rfl⟩
    have h2 : (psiStage j).symm (step j x) = (psiStage j).symm (step j y) := by
      apply Matrix.ext
      intro c d
      have hcd := congrFun (congrFun hab c) d
      exact iotaAlg_injective j hcd
    have h3 : x = y := step_injective j ((psiStage j).symm.injective h2)
    rw [h3]
  · intro M
    rcases exists_common_fin (fun p : Fin 4 × Fin 4 => M p.1 p.2) with ⟨j, g, hg⟩
    let Mj : Matrix (Fin 4) (Fin 4) (Stage j) := fun c d => g (c, d)
    refine ⟨iotaAlg (j + 1) (psiStage j Mj), ?_⟩
    apply Matrix.ext
    intro c d
    change phiStage (j + 1) (psiStage j Mj) c d = M c d
    rw [phiStage_apply, psiStage_symm_step, AlgEquiv.symm_apply_apply,
      Matrix.map_apply, iotaAlg_step]
    exact (hg (c, d)).symm

noncomputable def isoMat4 : A ≃ₐ[ℚ] Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) A :=
  AlgEquiv.ofBijective phiAlg phiAlg_bijective

-- Part 6: Traces and idempotents, proving IsEmpty (A ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) A)

lemma trace_idempotent_eq_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℚ) (hX : X * X = X) :
    ∃ n : ℕ, Matrix.trace X = (n : ℚ) := by
  classical
  let T : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) := Matrix.toLin' X
  have hTT : ∀ v, T (T v) = T v := by
    intro v
    have hmul : T.comp T = T := by
      simpa [T, Matrix.toLin'_mul] using congrArg Matrix.toLin' hX
    exact congrFun (congrArg DFunLike.coe hmul) v
  have hcompl : IsCompl (LinearMap.range T) (LinearMap.ker T) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro w ⟨hw1, hw2⟩
      rcases hw1 with ⟨u, rfl⟩
      have hker : T (T u) = 0 := LinearMap.mem_ker.1 hw2
      rw [← hTT u, hker]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      have h1 : T v ∈ LinearMap.range T := ⟨v, rfl⟩
      have h2 : v - T v ∈ LinearMap.ker T := by
        rw [LinearMap.mem_ker, map_sub, hTT v, sub_self]
      have hv : v = T v + (v - T v) := by abel
      rw [hv]
      exact Submodule.add_mem_sup h1 h2
  let b1 := Module.Basis.ofVectorSpace ℚ (LinearMap.range T)
  let b2 := Module.Basis.ofVectorSpace ℚ (LinearMap.ker T)
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range T) (LinearMap.ker T) hcompl
  let B := (b1.prod b2).map e
  have htr1 : Matrix.trace X = LinearMap.trace ℚ (ι → ℚ) T := by
    rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ ι) T]
    congr 1
    ext i j
    simp [T, Matrix.toLin'_apply]
  have htr2 : LinearMap.trace ℚ (ι → ℚ) T = Matrix.trace (LinearMap.toMatrix B B T) :=
    LinearMap.trace_eq_matrix_trace ℚ B T
  rw [htr1, htr2]
  have hfin1 : Finite (Module.Basis.ofVectorSpaceIndex ℚ (LinearMap.range T)) :=
    Module.Finite.finite_basis b1
  have hfin2 : Finite (Module.Basis.ofVectorSpaceIndex ℚ (LinearMap.ker T)) :=
    Module.Finite.finite_basis b2
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex ℚ (LinearMap.range T)) := Fintype.ofFinite _
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex ℚ (LinearMap.ker T)) := Fintype.ofFinite _
  refine ⟨Fintype.card (Module.Basis.ofVectorSpaceIndex ℚ (LinearMap.range T)), ?_⟩
  rw [Matrix.trace, Fintype.sum_sum_type]
  have he_apply : ∀ (x : LinearMap.range T) (y : LinearMap.ker T),
      e (x, y) = (x : ι → ℚ) + (y : ι → ℚ) := fun _ _ => rfl
  have hleft : ∀ i, LinearMap.toMatrix B B T (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hBi : B (Sum.inl i) = e (b1 i, 0) := by
      simp [B, Module.Basis.prod_apply]
    have hfix : T (B (Sum.inl i)) = B (Sum.inl i) := by
      rw [hBi, he_apply]
      rcases (b1 i).2 with ⟨u, hu⟩
      simp [← hu, hTT]
    rw [hfix, Module.Basis.repr_self]
    simp
  have hright : ∀ j, LinearMap.toMatrix B B T (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hBj : B (Sum.inr j) = e (0, b2 j) := by
      simp [B, Module.Basis.prod_apply]
    have hker : T (B (Sum.inr j)) = 0 := by
      rw [hBj, he_apply]
      simp [LinearMap.mem_ker.1 (b2 j).2]
    rw [hker, map_zero]
    rfl
  simp only [Matrix.diag, hleft, hright, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, mul_zero, add_zero]

def IsTrace {R : Type*} [Ring R] [Algebra ℚ R] (τ : R →ₗ[ℚ] ℚ) : Prop :=
  ∀ x y : R, τ (x * y) = τ (y * x)

lemma isTrace_matrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R]
    (i₀ : ι) (τ : Matrix ι ι R →ₗ[ℚ] ℚ) (hτ : IsTrace τ) :
    let τ₀ : R →ₗ[ℚ] ℚ :=
      { toFun := fun r => τ (Matrix.single i₀ i₀ r)
        map_add' := fun a b => by rw [Matrix.single_add, map_add]
        map_smul' := fun q a => by
          have hs : Matrix.single i₀ i₀ (q • a) = q • Matrix.single i₀ i₀ a := by
            ext p r
            simp only [Matrix.single_apply, Matrix.smul_apply]
            split_ifs <;> simp
          rw [hs, τ.map_smul]
          rfl }
    IsTrace τ₀ ∧ ∀ M : Matrix ι ι R, τ M = ∑ i : ι, τ₀ (M i i) := by
  intro τ₀
  have hsingle_mul : ∀ (a b c d : ι) (x y : R),
      Matrix.single a b x * Matrix.single c d y =
        if b = c then Matrix.single a d (x * y) else 0 := by
    intro a b c d x y
    ext p q
    simp only [Matrix.mul_apply, Matrix.single_apply]
    by_cases hbc : b = c
    · subst hbc
      rw [if_pos rfl, Finset.sum_eq_single b]
      · simp only [Matrix.single_apply]
        by_cases hp : a = p <;> by_cases hq : d = q <;> simp [hp, hq]
      · intro k _ hkb
        have hkb' : ¬ (b = k) := Ne.symm hkb
        simp [hkb']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hbc, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hbk : b = k
      · subst hbk
        have hcb : c ≠ b := Ne.symm hbc
        simp [hcb]
      · simp [hbk]
  have htr0 : IsTrace τ₀ := by
    intro a b
    change τ (Matrix.single i₀ i₀ (a * b)) = τ (Matrix.single i₀ i₀ (b * a))
    have h1 : Matrix.single i₀ i₀ (a * b) = Matrix.single i₀ i₀ a * Matrix.single i₀ i₀ b := by
      rw [hsingle_mul]; simp
    have h2 : Matrix.single i₀ i₀ (b * a) = Matrix.single i₀ i₀ b * Matrix.single i₀ i₀ a := by
      rw [hsingle_mul]; simp
    rw [h1, h2, hτ]
  refine ⟨htr0, fun M => ?_⟩
  have hM : M = ∑ i : ι, ∑ j : ι, Matrix.single i j (M i j) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hM]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · have h1 : Matrix.single i i (M i i) =
        Matrix.single i i₀ (M i i) * Matrix.single i₀ i 1 := by
      rw [hsingle_mul]; simp
    have h2 : Matrix.single i₀ i 1 * Matrix.single i i₀ (M i i) =
        Matrix.single i₀ i₀ (M i i) := by
      rw [hsingle_mul]; simp
    rw [h1, hτ, h2]
    rfl
  · intro j _ hji
    have h1 : Matrix.single i j (M i j) =
        Matrix.single i i 1 * Matrix.single i j (M i j) := by
      rw [hsingle_mul]; simp
    have h2 : Matrix.single i j (M i j) * Matrix.single i i 1 = 0 := by
      rw [hsingle_mul, if_neg hji]
    rw [h1, hτ, h2, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

def tau1Stage (j : ℕ) (p : Stage j) : ℚ :=
  (2 * Matrix.trace p.1 + 3 * Matrix.trace p.2) / (5 * (4 : ℚ) ^ j)

def sigmaStage (j : ℕ) (p : Stage j) : ℚ :=
  ((-1 : ℚ) ^ j) * (Matrix.trace p.1 - Matrix.trace p.2)

lemma tau1Stage_step (j : ℕ) (p : Stage j) :
    tau1Stage (j + 1) (step j p) = tau1Stage j p := by
  simp only [tau1Stage, trace_step_fst, trace_step_snd, pow_succ]
  field_simp
  ring

lemma sigmaStage_step (j : ℕ) (p : Stage j) :
    sigmaStage (j + 1) (step j p) = sigmaStage j p := by
  simp only [sigmaStage, trace_step_fst, trace_step_snd, pow_succ]
  ring

lemma tau1Stage_stepLe {j k : ℕ} (h : j ≤ k) (p : Stage j) :
    tau1Stage k (stepLe h p) = tau1Stage j p := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj; rw [stepLe_refl]
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [← stepLe_step hjk, tau1Stage_step, ih hjk]
    · have hj : j = k + 1 := by omega
      subst hj; rw [stepLe_refl]

lemma sigmaStage_stepLe {j k : ℕ} (h : j ≤ k) (p : Stage j) :
    sigmaStage k (stepLe h p) = sigmaStage j p := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj; rw [stepLe_refl]
  | succ k ih =>
    by_cases hjk : j ≤ k
    · rw [← stepLe_step hjk, sigmaStage_step, ih hjk]
    · have hj : j = k + 1 := by omega
      subst hj; rw [stepLe_refl]

def tau1 : A →ₗ[ℚ] ℚ where
  toFun := Quotient.lift (fun x => tau1Stage x.1 x.2) (fun x y h => by
    rcases h with ⟨k, hx, hy, hxy⟩
    rw [← tau1Stage_stepLe hx, ← tau1Stage_stepLe hy, hxy])
  map_add' a b := by
    rcases exists_common_two a b with ⟨j, x, y, rfl, rfl⟩
    rw [← iota_add]
    change tau1Stage j (x + y) = tau1Stage j x + tau1Stage j y
    simp only [tau1Stage, Prod.fst_add, Prod.snd_add, Matrix.trace_add]
    ring
  map_smul' q a := by
    induction a using Quotient.ind with
    | _ x =>
      change Quotient.lift (fun x => tau1Stage x.1 x.2) _ (q • iota x.1 x.2) =
        q * Quotient.lift (fun x => tau1Stage x.1 x.2) _ (iota x.1 x.2)
      rw [← iota_smul]
      change tau1Stage x.1 (q • x.2) = q * tau1Stage x.1 x.2
      simp only [tau1Stage, Prod.smul_fst, Prod.smul_snd, Matrix.trace_smul, smul_eq_mul]
      ring

def sigma : A →ₗ[ℚ] ℚ where
  toFun := Quotient.lift (fun x => sigmaStage x.1 x.2) (fun x y h => by
    rcases h with ⟨k, hx, hy, hxy⟩
    rw [← sigmaStage_stepLe hx, ← sigmaStage_stepLe hy, hxy])
  map_add' a b := by
    rcases exists_common_two a b with ⟨j, x, y, rfl, rfl⟩
    rw [← iota_add]
    change sigmaStage j (x + y) = sigmaStage j x + sigmaStage j y
    simp only [sigmaStage, Prod.fst_add, Prod.snd_add, Matrix.trace_add]
    ring
  map_smul' q a := by
    induction a using Quotient.ind with
    | _ x =>
      change Quotient.lift (fun x => sigmaStage x.1 x.2) _ (q • iota x.1 x.2) =
        q * Quotient.lift (fun x => sigmaStage x.1 x.2) _ (iota x.1 x.2)
      rw [← iota_smul]
      change sigmaStage x.1 (q • x.2) = q * sigmaStage x.1 x.2
      simp only [sigmaStage, Prod.smul_fst, Prod.smul_snd, Matrix.trace_smul, smul_eq_mul]
      ring

lemma tau1_iota (j : ℕ) (p : Stage j) : tau1 (iotaAlg j p) = tau1Stage j p := rfl

lemma sigma_iota (j : ℕ) (p : Stage j) : sigma (iotaAlg j p) = sigmaStage j p := rfl

lemma isTrace_tau1 : IsTrace tau1 := by
  intro a b
  rcases exists_common_two a b with ⟨j, x, y, rfl, rfl⟩
  rw [← iota_mul, ← iota_mul]
  change tau1Stage j (x * y) = tau1Stage j (y * x)
  simp only [tau1Stage, Prod.fst_mul, Prod.snd_mul]
  rw [Matrix.trace_mul_comm x.1 y.1, Matrix.trace_mul_comm x.2 y.2]

lemma isTrace_sigma : IsTrace sigma := by
  intro a b
  rcases exists_common_two a b with ⟨j, x, y, rfl, rfl⟩
  rw [← iota_mul, ← iota_mul]
  change sigmaStage j (x * y) = sigmaStage j (y * x)
  simp only [sigmaStage, Prod.fst_mul, Prod.snd_mul]
  rw [Matrix.trace_mul_comm x.1 y.1, Matrix.trace_mul_comm x.2 y.2]

lemma tau1_one : tau1 1 = 1 := by
  change tau1 (iotaAlg 0 1) = 1
  rw [tau1_iota, tau1Stage]
  have htr : Matrix.trace (1 : Mat 0) = 1 := by simp [Matrix.trace, Matrix.diag]
  simp only [Prod.fst_one, Prod.snd_one, htr, pow_zero]
  norm_num

lemma sigma_one : sigma 1 = 0 := by
  change sigma (iotaAlg 0 1) = 0
  rw [sigma_iota, sigmaStage]
  simp

lemma trace_classification (τ : A →ₗ[ℚ] ℚ) (hτ : IsTrace τ) :
    ∃ c₁ c₂ : ℚ, ∀ a : A, τ a = c₁ * tau1 a + c₂ * sigma a := by
  let inlLin (j : ℕ) : Mat j →ₗ[ℚ] A :=
    (iotaAlg j).toLinearMap.comp (LinearMap.inl ℚ (Mat j) (Mat j))
  let inrLin (j : ℕ) : Mat j →ₗ[ℚ] A :=
    (iotaAlg j).toLinearMap.comp (LinearMap.inr ℚ (Mat j) (Mat j))
  let u0 (j : ℕ) : Idx j := fun _ => 0
  let α : ℕ → ℚ := fun j => τ (iotaAlg j (Matrix.single (u0 j) (u0 j) 1, 0))
  let β : ℕ → ℚ := fun j => τ (iotaAlg j (0, Matrix.single (u0 j) (u0 j) 1))
  have hstage : ∀ (j : ℕ) (p : Stage j),
      τ (iotaAlg j p) = α j * Matrix.trace p.1 + β j * Matrix.trace p.2 := by
    intro j p
    have htrL : IsTrace (τ.comp (inlLin j)) := by
      intro X Y
      change τ (iotaAlg j (X * Y, 0)) = τ (iotaAlg j (Y * X, 0))
      have h1 : (X * Y, (0 : Mat j)) = (X, 0) * (Y, 0) := by simp
      have h2 : (Y * X, (0 : Mat j)) = (Y, 0) * (X, 0) := by simp
      rw [h1, h2, map_mul (iotaAlg j), map_mul (iotaAlg j), hτ]
    have htrR : IsTrace (τ.comp (inrLin j)) := by
      intro X Y
      change τ (iotaAlg j (0, X * Y)) = τ (iotaAlg j (0, Y * X))
      have h1 : ((0 : Mat j), X * Y) = (0, X) * (0, Y) := by simp
      have h2 : ((0 : Mat j), Y * X) = (0, Y) * (0, X) := by simp
      rw [h1, h2, map_mul (iotaAlg j), map_mul (iotaAlg j), hτ]
    have hL := (isTrace_matrix (u0 j) (τ.comp (inlLin j)) htrL).2 p.1
    have hR := (isTrace_matrix (u0 j) (τ.comp (inrLin j)) htrR).2 p.2
    have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    conv_lhs => rw [hp, map_add, map_add]
    have hL' : τ (iotaAlg j (p.1, 0)) = α j * Matrix.trace p.1 := by
      change (τ.comp (inlLin j)) p.1 = _
      rw [hL, Matrix.trace, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change τ (iotaAlg j (Matrix.single (u0 j) (u0 j) (p.1 i i), 0)) = _
      have hs : (Matrix.single (u0 j) (u0 j) (p.1 i i), (0 : Mat j)) =
          (p.1 i i) • (Matrix.single (u0 j) (u0 j) 1, (0 : Mat j)) := by
        apply Prod.ext
        · ext a b
          simp only [Matrix.single_apply, Prod.smul_fst, Matrix.smul_apply, smul_eq_mul]
          split_ifs <;> simp
        · ext a b; simp
      rw [hs]
      change τ (iota j ((p.1 i i) • (Matrix.single (u0 j) (u0 j) 1, (0 : Mat j)))) = _
      rw [iota_smul, τ.map_smul, smul_eq_mul, mul_comm]
      rfl
    have hR' : τ (iotaAlg j (0, p.2)) = β j * Matrix.trace p.2 := by
      change (τ.comp (inrLin j)) p.2 = _
      rw [hR, Matrix.trace, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change τ (iotaAlg j (0, Matrix.single (u0 j) (u0 j) (p.2 i i))) = _
      have hs : ((0 : Mat j), Matrix.single (u0 j) (u0 j) (p.2 i i)) =
          (p.2 i i) • ((0 : Mat j), Matrix.single (u0 j) (u0 j) 1) := by
        apply Prod.ext
        · ext a b; simp
        · ext a b
          simp only [Matrix.single_apply, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul]
          split_ifs <;> simp
      rw [hs]
      change τ (iota j ((p.2 i i) • ((0 : Mat j), Matrix.single (u0 j) (u0 j) 1))) = _
      rw [iota_smul, τ.map_smul, smul_eq_mul, mul_comm]
      rfl
    rw [hL', hR']
  have hrec : ∀ j : ℕ, α j = α (j + 1) + 2 * β (j + 1) ∧ β j = 3 * α (j + 1) + 2 * β (j + 1) := by
    intro j
    have h1 := hstage j (Matrix.single (u0 j) (u0 j) 1, 0)
    have h1' := hstage (j + 1) (step j (Matrix.single (u0 j) (u0 j) 1, 0))
    rw [iotaAlg_step] at h1'
    have htr1 : Matrix.trace (Matrix.single (u0 j) (u0 j) (1 : ℚ)) = 1 := by
      simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
    have htr0 : Matrix.trace (0 : Mat j) = 0 := Matrix.trace_zero _ ℚ
    dsimp only at h1
    rw [htr1, htr0] at h1
    rw [trace_step_fst, trace_step_snd] at h1'
    dsimp only at h1'
    rw [htr1, htr0] at h1'
    have h2 := hstage j (0, Matrix.single (u0 j) (u0 j) 1)
    have h2' := hstage (j + 1) (step j (0, Matrix.single (u0 j) (u0 j) 1))
    rw [iotaAlg_step] at h2'
    dsimp only at h2
    rw [htr1, htr0] at h2
    rw [trace_step_fst, trace_step_snd] at h2'
    dsimp only at h2'
    rw [htr1, htr0] at h2'
    constructor <;> linarith
  let c₁ : ℚ := α 0 + β 0
  let c₂ : ℚ := (3 * α 0 - 2 * β 0) / 5
  have hclosed : ∀ j : ℕ,
      α j = c₁ * (2 / (5 * (4 : ℚ) ^ j)) + c₂ * (-1 : ℚ) ^ j ∧
      β j = c₁ * (3 / (5 * (4 : ℚ) ^ j)) - c₂ * (-1 : ℚ) ^ j := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, mul_one, c₁, c₂]
      constructor <;> ring
    | succ j ih =>
      rcases ih with ⟨ha, hb⟩
      rcases hrec j with ⟨h1, h2⟩
      have hα : α (j + 1) = (β j - α j) / 2 := by linarith
      have hβ : β (j + 1) = (3 * α j - β j) / 4 := by linarith
      rw [hα, hβ, ha, hb, pow_succ, pow_succ]
      constructor <;> field_simp <;> ring
  refine ⟨c₁, c₂, fun a => ?_⟩
  induction a using Quotient.ind with
  | _ x =>
    change τ (iotaAlg x.1 x.2) = c₁ * tau1 (iotaAlg x.1 x.2) + c₂ * sigma (iotaAlg x.1 x.2)
    rw [hstage x.1 x.2, (hclosed x.1).1, (hclosed x.1).2, tau1_iota, sigma_iota, tau1Stage, sigmaStage]
    ring

lemma pow_four_gt (n : ℕ) : n < 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    rw [pow_succ]
    omega

lemma tau1_unique (τ : A →ₗ[ℚ] ℚ) (hτ : IsTrace τ) (h1 : τ 1 = 1)
    (hnonneg : ∀ e : A, e * e = e → 0 ≤ τ e) : τ = tau1 := by
  rcases trace_classification τ hτ with ⟨c₁, c₂, hform⟩
  have hc1 : c₁ = 1 := by
    have := hform 1
    rw [h1, tau1_one, sigma_one] at this
    linarith
  have hstep_idem : ∀ j : ℕ, 0 ≤ 2 / (5 * (4 : ℚ) ^ j) + c₂ * (-1 : ℚ) ^ j := by
    intro j
    let u0 : Idx j := fun _ => 0
    let e : A := iotaAlg j (Matrix.single u0 u0 1, 0)
    have he : e * e = e := by
      rw [← map_mul (iotaAlg j)]
      congr 1
      apply Prod.ext
      · ext a b
        simp only [Prod.fst_mul, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single u0]
        · by_cases ha : u0 = a <;> by_cases hb : u0 = b <;> simp [ha, hb]
        · intro k _ hk
          have hk' : ¬ (u0 = k) := Ne.symm hk
          simp [hk']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp
    have hge := hnonneg e he
    rw [hform e, hc1, one_mul, tau1_iota, sigma_iota, tau1Stage, sigmaStage] at hge
    have htr : Matrix.trace (Matrix.single u0 u0 (1 : ℚ)) = 1 := by
      simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
    have htr0 : Matrix.trace (0 : Mat j) = 0 := Matrix.trace_zero _ ℚ
    dsimp only at hge
    rw [htr, htr0] at hge
    linarith
  have hc2 : c₂ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-c₂))
      have hpos : (0 : ℚ) < -c₂ := by linarith
      have h4 : (n : ℚ) < (4 : ℚ) ^ (2 * n) := by
        have hlt1 : n < 4 ^ (2 * n) := lt_of_le_of_lt (Nat.le_mul_of_pos_left n (by norm_num)) (pow_four_gt (2 * n))
        exact_mod_cast hlt1
      have hsmall : 2 / (5 * (4 : ℚ) ^ (2 * n)) < -c₂ := by
        have h1lt : 1 / (-c₂) < (4 : ℚ) ^ (2 * n) := lt_trans hn h4
        have h2 : 1 < (-c₂) * (4 : ℚ) ^ (2 * n) := by
          rwa [div_lt_iff₀ hpos, mul_comm] at h1lt
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have hge := hstep_idem (2 * n)
      have heven : (-1 : ℚ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
      rw [heven, mul_one] at hge
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_gt (1 / c₂)
      have h4 : (n : ℚ) < (4 : ℚ) ^ (2 * n + 1) := by
        have hlt1 : n < 4 ^ (2 * n + 1) := lt_of_le_of_lt (by omega) (pow_four_gt (2 * n + 1))
        exact_mod_cast hlt1
      have hsmall : 2 / (5 * (4 : ℚ) ^ (2 * n + 1)) < c₂ := by
        have h1lt : 1 / c₂ < (4 : ℚ) ^ (2 * n + 1) := lt_trans hn h4
        have h2 : 1 < c₂ * (4 : ℚ) ^ (2 * n + 1) := by
          rwa [div_lt_iff₀ hgt, mul_comm] at h1lt
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have hge := hstep_idem (2 * n + 1)
      have hodd : (-1 : ℚ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd, mul_neg_one] at hge
      linarith
  ext a
  rw [hform a, hc1, hc2]
  ring

lemma sigma_idempotent_int (e : A) (he : e * e = e) :
    ∃ z : ℤ, sigma e = (z : ℚ) := by
  induction e using Quotient.ind with
  | _ x =>
    have hx : x.2 * x.2 = x.2 := iotaAlg_injective x.1 (by rw [map_mul]; exact he)
    obtain ⟨r, hr⟩ := trace_idempotent_eq_nat x.2.1 (congrArg Prod.fst hx)
    obtain ⟨s, hs⟩ := trace_idempotent_eq_nat x.2.2 (congrArg Prod.snd hx)
    refine ⟨(-1 : ℤ) ^ x.1 * ((r : ℤ) - (s : ℤ)), ?_⟩
    change sigmaStage x.1 x.2 = _
    rw [sigmaStage, hr, hs]
    push_cast
    rfl

lemma sigma_unique_pm (τ : A →ₗ[ℚ] ℚ) (hτ : IsTrace τ) (h0 : τ 1 = 0)
    (hint : ∀ e : A, e * e = e → ∃ z : ℤ, τ e = (z : ℚ))
    (hhit : ∃ e : A, e * e = e ∧ τ e = 1) :
    τ = sigma ∨ τ = -sigma := by
  rcases trace_classification τ hτ with ⟨c₁, c₂, hform⟩
  have hc1 : c₁ = 0 := by
    have := hform 1
    rw [h0, tau1_one, sigma_one] at this
    linarith
  let e0 : A := iotaAlg 0 (1, 0)
  have he0 : e0 * e0 = e0 := by
    rw [← map_mul (iotaAlg 0)]
    congr 1
    apply Prod.ext <;> simp
  have hse0 : sigma e0 = 1 := by
    rw [sigma_iota, sigmaStage]
    have htr : Matrix.trace (1 : Mat 0) = 1 := by simp [Matrix.trace, Matrix.diag]
    have htr0 : Matrix.trace (0 : Mat 0) = 0 := Matrix.trace_zero _ ℚ
    dsimp only
    rw [htr, htr0]
    norm_num
  rcases hint e0 he0 with ⟨z, hz⟩
  have hc2z : c₂ = (z : ℚ) := by
    have := hform e0
    rw [hc1, zero_mul, zero_add, hse0, mul_one, hz] at this
    exact this.symm
  rcases hhit with ⟨e, he, hte⟩
  rcases sigma_idempotent_int e he with ⟨w, hw⟩
  have hzw_q : ((z * w : ℤ) : ℚ) = (1 : ℚ) := by
    have := hform e
    rw [hc1, zero_mul, zero_add, hc2z, hw, hte] at this
    push_cast
    exact this.symm
  have hzw : z * w = 1 := Int.cast_injective hzw_q
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hzw with ⟨hz1, _⟩ | ⟨hz1, _⟩
  · left
    ext a
    rw [hform a, hc1, hc2z, hz1]
    simp
  · right
    ext a
    rw [hform a, hc1, hc2z, hz1]
    simp

def tau1Mat2 : Matrix (Fin 2) (Fin 2) A →ₗ[ℚ] ℚ where
  toFun M := (tau1 (M 0 0) + tau1 (M 1 1)) / 2
  map_add' M N := by simp only [Matrix.add_apply, map_add]; ring
  map_smul' q M := by simp only [Matrix.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; ring

def sigmaMat2 : Matrix (Fin 2) (Fin 2) A →ₗ[ℚ] ℚ where
  toFun M := sigma (M 0 0) + sigma (M 1 1)
  map_add' M N := by simp only [Matrix.add_apply, map_add]; ring
  map_smul' q M := by simp only [Matrix.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; ring

lemma isTrace_tau1Mat2 : IsTrace tau1Mat2 := by
  intro M N
  simp only [tau1Mat2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two,
    map_add]
  rw [isTrace_tau1 (M 0 0) (N 0 0), isTrace_tau1 (M 0 1) (N 1 0),
      isTrace_tau1 (M 1 0) (N 0 1), isTrace_tau1 (M 1 1) (N 1 1)]
  ring

lemma isTrace_sigmaMat2 : IsTrace sigmaMat2 := by
  intro M N
  simp only [sigmaMat2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two,
    map_add]
  rw [isTrace_sigma (M 0 0) (N 0 0), isTrace_sigma (M 0 1) (N 1 0),
      isTrace_sigma (M 1 0) (N 0 1), isTrace_sigma (M 1 1) (N 1 1)]
  ring

lemma mat2_idempotent_ranks (E : Matrix (Fin 2) (Fin 2) A) (hE : E * E = E) :
    ∃ (j r s : ℕ),
      tau1Mat2 E = (2 * (r : ℚ) + 3 * (s : ℚ)) / (2 * (5 * (4 : ℚ) ^ j)) ∧
      sigmaMat2 E = ((-1 : ℚ) ^ j) * ((r : ℚ) - (s : ℚ)) := by
  rcases exists_common_fin (fun p : Fin 2 × Fin 2 => E p.1 p.2) with ⟨j, g, hg⟩
  let Ej : Matrix (Fin 2) (Fin 2) (Stage j) := fun a b => g (a, b)
  have hEj_map : Ej.map (iotaAlg j) = E := by
    apply Matrix.ext
    intro a b
    exact (hg (a, b)).symm
  have hEj_idem : Ej * Ej = Ej := by
    apply Matrix.ext
    intro a b
    apply iotaAlg_injective j
    have h1 : iotaAlg j ((Ej * Ej) a b) = (E * E) a b := by
      simp only [Matrix.mul_apply, map_sum, map_mul (iotaAlg j), ← hEj_map, Matrix.map_apply]
    have h2 : iotaAlg j (Ej a b) = E a b := by
      rw [← hEj_map, Matrix.map_apply]
    rw [h1, hE, h2]
  let X : Matrix (Fin 2 × Idx j) (Fin 2 × Idx j) ℚ := fun p q => (Ej p.1 q.1).1 p.2 q.2
  let Y : Matrix (Fin 2 × Idx j) (Fin 2 × Idx j) ℚ := fun p q => (Ej p.1 q.1).2 p.2 q.2
  have hX : X * X = X := by
    ext p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h := congrFun (congrFun (congrArg Prod.fst (congrFun (congrFun hEj_idem p.1) q.1)) p.2) q.2
    simp only [Matrix.mul_apply, Prod.fst_sum, Prod.fst_mul, Matrix.sum_apply] at h
    exact h
  have hY : Y * Y = Y := by
    ext p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h := congrFun (congrFun (congrArg Prod.snd (congrFun (congrFun hEj_idem p.1) q.1)) p.2) q.2
    simp only [Matrix.mul_apply, Prod.snd_sum, Prod.snd_mul, Matrix.sum_apply] at h
    exact h
  obtain ⟨r, hr⟩ := trace_idempotent_eq_nat X hX
  obtain ⟨s, hs⟩ := trace_idempotent_eq_nat Y hY
  have htrX : Matrix.trace (Ej 0 0).1 + Matrix.trace (Ej 1 1).1 = (r : ℚ) := by
    rw [← hr]
    change ∑ u, (Ej 0 0).1 u u + ∑ u, (Ej 1 1).1 u u = ∑ p : Fin 2 × Idx j, X p p
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have htrY : Matrix.trace (Ej 0 0).2 + Matrix.trace (Ej 1 1).2 = (s : ℚ) := by
    rw [← hs]
    change ∑ u, (Ej 0 0).2 u u + ∑ u, (Ej 1 1).2 u u = ∑ p : Fin 2 × Idx j, Y p p
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  refine ⟨j, r, s, ?_, ?_⟩
  · change (tau1 (E 0 0) + tau1 (E 1 1)) / 2 = _
    rw [hg (0, 0), hg (1, 1), tau1_iota, tau1_iota, tau1Stage, tau1Stage]
    have hnum : (2 * Matrix.trace (Ej 0 0).1 + 3 * Matrix.trace (Ej 0 0).2) +
        (2 * Matrix.trace (Ej 1 1).1 + 3 * Matrix.trace (Ej 1 1).2) =
        2 * (r : ℚ) + 3 * (s : ℚ) := by linarith
    change ((2 * Matrix.trace (Ej 0 0).1 + 3 * Matrix.trace (Ej 0 0).2) / (5 * (4 : ℚ) ^ j) +
        (2 * Matrix.trace (Ej 1 1).1 + 3 * Matrix.trace (Ej 1 1).2) / (5 * (4 : ℚ) ^ j)) / 2 = _
    rw [← add_div, hnum, div_div, mul_comm (5 * (4 : ℚ) ^ j) 2]
  · change sigma (E 0 0) + sigma (E 1 1) = _
    rw [hg (0, 0), hg (1, 1), sigma_iota, sigma_iota, sigmaStage, sigmaStage]
    change (-1 : ℚ) ^ j * (Matrix.trace (Ej 0 0).1 - Matrix.trace (Ej 0 0).2) +
        (-1 : ℚ) ^ j * (Matrix.trace (Ej 1 1).1 - Matrix.trace (Ej 1 1).2) = _
    rw [← mul_add]
    congr 1
    linarith

lemma not_iso_mat2 : IsEmpty (A ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) A) := by
  refine ⟨fun f => ?_⟩
  have hf_tau1 : tau1Mat2.comp f.toLinearMap = tau1 := by
    apply tau1_unique
    · intro x y
      change tau1Mat2 (f (x * y)) = tau1Mat2 (f (y * x))
      rw [map_mul f, map_mul f, isTrace_tau1Mat2]
    · change tau1Mat2 (f 1) = 1
      rw [map_one f]
      change (tau1 1 + tau1 1) / 2 = 1
      rw [tau1_one]; norm_num
    · intro e he
      change 0 ≤ tau1Mat2 (f e)
      have hfe : f e * f e = f e := (map_mul f e e).symm.trans (congrArg f he)
      rcases mat2_idempotent_ranks (f e) hfe with ⟨j, r, s, hval, _⟩
      rw [hval]
      positivity
  let E0 : Matrix (Fin 2) (Fin 2) A := Matrix.single 0 0 (iotaAlg 0 (1, 0))
  have hE0 : E0 * E0 = E0 := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [E0, Matrix.mul_apply, Matrix.single_apply]
    rw [← map_mul (iotaAlg 0)]
    congr 1
    apply Prod.ext <;> simp
  have htau1_E0 : tau1Mat2 E0 = 1 / 5 := by
    change (tau1 (E0 0 0) + tau1 (E0 1 1)) / 2 = 1 / 5
    have h00 : E0 0 0 = iotaAlg 0 (1, 0) := by simp [E0]
    have h11 : E0 1 1 = 0 := by simp [E0]
    rw [h00, h11, map_zero, add_zero, tau1_iota, tau1Stage]
    have htr : Matrix.trace (1 : Mat 0) = 1 := by simp [Matrix.trace, Matrix.diag]
    have htr0 : Matrix.trace (0 : Mat 0) = 0 := Matrix.trace_zero _ ℚ
    dsimp only
    rw [htr, htr0]
    norm_num
  have hsigma_E0 : sigmaMat2 E0 = 1 := by
    change sigma (E0 0 0) + sigma (E0 1 1) = 1
    have h00 : E0 0 0 = iotaAlg 0 (1, 0) := by simp [E0]
    have h11 : E0 1 1 = 0 := by simp [E0]
    rw [h00, h11, map_zero, add_zero, sigma_iota, sigmaStage]
    have htr : Matrix.trace (1 : Mat 0) = 1 := by simp [Matrix.trace, Matrix.diag]
    have htr0 : Matrix.trace (0 : Mat 0) = 0 := Matrix.trace_zero _ ℚ
    dsimp only
    rw [htr, htr0]
    norm_num
  have hf_sigma : sigmaMat2.comp f.toLinearMap = sigma ∨
      sigmaMat2.comp f.toLinearMap = -sigma := by
    apply sigma_unique_pm
    · intro x y
      change sigmaMat2 (f (x * y)) = sigmaMat2 (f (y * x))
      rw [map_mul f, map_mul f, isTrace_sigmaMat2]
    · change sigmaMat2 (f 1) = 0
      rw [map_one f]
      change sigma 1 + sigma 1 = 0
      rw [sigma_one]; norm_num
    · intro e he
      change ∃ z : ℤ, sigmaMat2 (f e) = (z : ℚ)
      have hfe : f e * f e = f e := (map_mul f e e).symm.trans (congrArg f he)
      rcases mat2_idempotent_ranks (f e) hfe with ⟨j, r, s, _, hval⟩
      refine ⟨(-1 : ℤ) ^ j * ((r : ℤ) - (s : ℤ)), ?_⟩
      rw [hval]
      push_cast
      rfl
    · refine ⟨f.symm E0, ?_, ?_⟩
      · exact (map_mul f.symm E0 E0).symm.trans (congrArg f.symm hE0)
      · change sigmaMat2 (f (f.symm E0)) = 1
        rw [AlgEquiv.apply_symm_apply, hsigma_E0]
  let e : A := f.symm E0
  have he : e * e = e := (map_mul f.symm E0 E0).symm.trans (congrArg f.symm hE0)
  have hte1 : tau1 e = 1 / 5 := by
    have h := congrArg (fun g => g e) hf_tau1
    simpa [e, htau1_E0] using h.symm
  have hse : sigma e = 1 ∨ sigma e = -1 := by
    rcases hf_sigma with hpos | hneg
    · left
      have h := congrArg (fun g => g e) hpos
      simpa [e, hsigma_E0] using h.symm
    · right
      have h := congrArg (fun g => g e) hneg
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
        hsigma_E0, LinearMap.neg_apply, e] at h
      linarith
  rcases Quotient.exists_rep e with ⟨⟨j, p⟩, hp⟩
  have hp_eq : e = iotaAlg j p := hp.symm
  have hp_idem : p * p = p := iotaAlg_injective j (by rw [map_mul (iotaAlg j), ← hp_eq, he])
  obtain ⟨r, hr⟩ := trace_idempotent_eq_nat p.1 (congrArg Prod.fst hp_idem)
  obtain ⟨s, hs⟩ := trace_idempotent_eq_nat p.2 (congrArg Prod.snd hp_idem)
  have hq1 : 2 * (r : ℚ) + 3 * (s : ℚ) = (4 : ℚ) ^ j := by
    rw [hp_eq, tau1_iota, tau1Stage, hr, hs] at hte1
    have hne : (5 * (4 : ℚ) ^ j) ≠ 0 := by positivity
    rw [div_eq_div_iff hne (by norm_num)] at hte1
    linarith
  have hz1 : 2 * (r : ℤ) + 3 * (s : ℤ) = (4 : ℤ) ^ j := by
    have hcast : ((2 * (r : ℤ) + 3 * (s : ℤ) : ℤ) : ℚ) = (((4 : ℤ) ^ j : ℤ) : ℚ) := by
      push_cast; exact hq1
    exact Int.cast_injective hcast
  have hz2 : (-1 : ℤ) ^ j * ((r : ℤ) - (s : ℤ)) = 1 ∨
      (-1 : ℤ) ^ j * ((r : ℤ) - (s : ℤ)) = -1 := by
    rw [hp_eq, sigma_iota, sigmaStage, hr, hs] at hse
    rcases hse with h1 | h2
    · left
      have hcast : (((-1 : ℤ) ^ j * ((r : ℤ) - (s : ℤ)) : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
        push_cast; exact h1
      exact Int.cast_injective hcast
    · right
      have hcast : (((-1 : ℤ) ^ j * ((r : ℤ) - (s : ℤ)) : ℤ) : ℚ) = ((-1 : ℤ) : ℚ) := by
        push_cast; exact h2
      exact Int.cast_injective hcast
  have h5 : ∀ ε : ℤ, (-1 : ℤ) ^ j * ((r : ℤ) - (s : ℤ)) = ε →
      ((-4 : ZMod 5) ^ j - 2 * (ε : ZMod 5)) = 0 := by
    intro ε hε
    have heq : (-4 : ℤ) ^ j - 2 * ε = 5 * ((-1 : ℤ) ^ j * (s : ℤ)) := by
      have hmul : (-1 : ℤ) ^ j * (4 : ℤ) ^ j = (-4 : ℤ) ^ j := by
        rw [← mul_pow]; norm_num
      have hdiff : (4 : ℤ) ^ j - 2 * ((r : ℤ) - (s : ℤ)) = 5 * (s : ℤ) := by linarith
      calc (-4 : ℤ) ^ j - 2 * ε
          = (-1 : ℤ) ^ j * (4 : ℤ) ^ j - 2 * ((-1 : ℤ) ^ j * ((r : ℤ) - (s : ℤ))) := by
            rw [hmul, hε]
        _ = (-1 : ℤ) ^ j * ((4 : ℤ) ^ j - 2 * ((r : ℤ) - (s : ℤ))) := by ring
        _ = (-1 : ℤ) ^ j * (5 * (s : ℤ)) := by rw [hdiff]
        _ = 5 * ((-1 : ℤ) ^ j * (s : ℤ)) := by ring
    have hcast := congrArg (Int.cast (R := ZMod 5)) heq
    push_cast at hcast
    have h5zero : (5 : ZMod 5) = 0 := by decide
    rw [h5zero, zero_mul] at hcast
    exact hcast
  rcases hz2 with hpos | hneg
  · have h := h5 1 hpos
    rw [show (-4 : ZMod 5) = 1 by decide, one_pow] at h
    exact absurd h (by decide)
  · have h := h5 (-1) hneg
    rw [show (-4 : ZMod 5) = 1 by decide, one_pow] at h
    exact absurd h (by decide)

end MO481805

theorem OMA.solution : type_of% @OMA.S_mo_481805.main :=
  ⟨2, ℚ, MO481805.A, inferInstance, inferInstance, inferInstance, le_rfl,
    ⟨MO481805.isoMat4⟩, MO481805.not_iso_mat2⟩
