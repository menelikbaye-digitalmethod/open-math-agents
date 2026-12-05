import OMAStatements.S_mo_363334

namespace OMA.MO363334

section
variable {A B : Type*} [Group A] [Group B]
variable (f : A → B)
variable (injective : Function.Injective f)
variable (half : ∀ a b, f (a * b) = f a * f b ∨ f (a * b) = f b * f a)
variable (comm : ∀ a b, a * b = b * a → f a * f b = f b * f a)
include injective half comm

private theorem flip_pair {a b : A} (h : f (a * b) = f a * f b) :
    f (b * a) = f b * f a := by
  rcases half b a with hn | hr
  · exact hn
  · by_cases hab : a * b = b * a
    · exact hr.trans (comm a b hab)
    · exact False.elim (hab (injective (h.trans hr.symm)))

private theorem flip_pair_rev {a b : A} (h : f (a * b) = f b * f a) :
    f (b * a) = f a * f b := by
  rcases half b a with hn | hr
  · by_cases hab : a * b = b * a
    · exact hn.trans (comm a b hab).symm
    · exact False.elim (hab (injective (h.trans hn.symm)))
  · exact hr

private theorem sandwich (x y : A) : f (x * y * x) = f x * f y * f x := by
  have hxx : f (x * x) = f x * f x := (half x x).elim id id
  by_cases hxy : x * y = y * x
  · have hfx := comm x y hxy
    have hc : f (x * y) = f x * f y := (half x y).elim id (·.trans hfx.symm)
    rcases half (x * y) x with h | h
    · simpa only [hc] using h
    · calc
        f (x * y * x) = f x * (f x * f y) := by simpa only [hc] using h
        _ = f x * (f y * f x) := congrArg (f x * ·) hfx
        _ = f x * f y * f x := (mul_assoc _ _ _).symm
  · have hl : x * y * x ≠ (x * x) * y := by
      intro he
      exact hxy (mul_left_cancel (by simpa only [mul_assoc] using he.symm))
    have hr : x * y * x ≠ y * (x * x) := by
      intro he
      exact hxy (mul_right_cancel (by simpa only [← mul_assoc] using he))
    have hmid := half (x * y) x
    rcases half x y with h | h
    · rw [h] at hmid
      rcases hmid with hm | hm
      · exact hm
      · rcases half (x * x) y with ha | hb
        · exact False.elim (hl (injective (hm.trans (by rw [ha, hxx, mul_assoc]))))
        · have hyxx := flip_pair_rev f injective half comm hb
          exact False.elim (hr (injective (hm.trans (by rw [hyxx, hxx, mul_assoc]))))
    · rw [h] at hmid
      rcases hmid with hm | hm
      · rcases half (x * x) y with ha | hb
        · have hyxx := flip_pair f injective half comm ha
          exact False.elim (hr (injective (hm.trans (by rw [hyxx, hxx, mul_assoc]))))
        · exact False.elim (hl (injective (hm.trans (by rw [hb, hxx, mul_assoc]))))
      · simpa only [mul_assoc] using hm

private theorem middle_interchange {x y z : A}
    (hxy : f (x * y) = f x * f y) (hxy' : f x * f y ≠ f y * f x)
    (hxz : f (x * z) = f z * f x) (hxz' : f x * f z ≠ f z * f x) :
    f z * f x * f y = f y * f x * f z := by
  have hyx := flip_pair f injective half comm hxy
  have h₁ := half y (x * z)
  rw [hxz, ← mul_assoc y x z] at h₁
  have h₂ := half (y * x) z
  rw [hyx] at h₂
  have hzxy : f (y * x * z) = f z * (f x * f y) := by
    rcases h₁ with h | h
    · by_cases hcomm : f y * f z = f z * f y
      · have hyz : f (y * z) = f y * f z := (half y z).elim id (·.trans hcomm.symm)
        have hxyz : f (x * y * z) = f x * f y * f z := by
          have h' := half (x * y) z
          rw [hxy] at h'
          rcases h' with h' | h'
          · exact h'
          · have h'' := half x (y * z)
            rw [hyz, ← mul_assoc x y z] at h''
            rcases h'' with h'' | h''
            · simpa only [mul_assoc] using h''
            · exfalso
              apply hxy'
              have hh := h'.symm.trans h''
              rw [hcomm, mul_assoc] at hh
              exact mul_left_cancel hh
        have hxyz' : f (x * (y * z)) = f x * f (y * z) := by
          simpa only [hyz, mul_assoc] using hxyz
        have hyzx := flip_pair f injective half comm hxyz'
        have he : y * x * z = (y * z) * x := injective (by
          rw [h, hyzx, hyz, mul_assoc])
        exact False.elim (hxz' (comm x z (mul_left_cancel (by
          simpa only [mul_assoc] using he))))
      · exfalso
        rcases h₂ with h' | h'
        · exact hxz' (mul_left_cancel (by simpa only [mul_assoc] using h'.symm.trans h))
        · exact hcomm (mul_right_cancel (by simpa only [← mul_assoc] using h.symm.trans h'))
    · simpa only [mul_assoc] using h
  rcases h₂ with h | h
  · simpa only [mul_assoc] using hzxy.symm.trans h
  · exact False.elim (hxy' (mul_left_cancel (hzxy.symm.trans h)))

private theorem no_mixed {x y z : A}
    (hxy : f (x * y) = f x * f y) (hxy' : f x * f y ≠ f y * f x)
    (hxz : f (x * z) = f z * f x) (hxz' : f x * f z ≠ f z * f x) : False := by
  have hinter := middle_interchange f injective half comm hxy hxy' hxz hxz'
  have hl := half (x * y * x) z
  rw [sandwich f injective half comm] at hl
  have hr := half (x * y) (x * z)
  rw [hxy, hxz, ← mul_assoc (x * y) x z] at hr
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · have he := hl.symm.trans hr
    simp only [mul_assoc] at he
    exact hxz' (mul_left_cancel (mul_left_cancel he))
  · have he := hl.symm.trans hr
    have hmove : f x * f y * f x * f z = f x * f z * (f x * f y) := by
      calc
        _ = f x * (f y * f x * f z) := by simp only [mul_assoc]
        _ = _ := by rw [← hinter]; simp only [mul_assoc]
    rw [hmove] at he
    exact hxz' (mul_right_cancel he)
  · have he := hl.symm.trans hr
    have hmove : f z * (f x * f y * f x) = f y * f x * (f z * f x) := by
      calc
        _ = (f z * f x * f y) * f x := by simp only [mul_assoc]
        _ = _ := by rw [hinter]; simp only [mul_assoc]
    rw [hmove] at he
    exact hxy' (mul_right_cancel he).symm
  · have he := hl.symm.trans hr
    simp only [mul_assoc] at he
    exact hxy' (mul_left_cancel (mul_left_cancel he)).symm

/-- Scott's half-isomorphism theorem in the case where commuting pairs are preserved.
See W. R. Scott, Proc. Amer. Math. Soc. 8 (1957), 1141–1144, doi:10.1090/S0002-9939-1957-0095890-3. -/
theorem same_orientation :
    (∀ a b, f (a * b) = f a * f b) ∨ (∀ a b, f (a * b) = f b * f a) := by
  classical
  have localChoice : ∀ a, (∀ b, f (a * b) = f a * f b) ∨
      (∀ b, f (a * b) = f b * f a) := by
    intro a
    by_cases ha : ∀ b, f (a * b) = f a * f b
    · exact Or.inl ha
    · push Not at ha
      obtain ⟨z, hz⟩ := ha
      have hxz := (half a z).resolve_left hz
      refine Or.inr fun y => ?_
      by_contra hy
      have hxy := (half a y).resolve_right hy
      exact no_mixed f injective half comm hxy (hy ∘ hxy.trans)
        hxz (fun he => hz (hxz.trans he.symm))
  by_cases h : ∀ a b, f (a * b) = f a * f b
  · exact Or.inl h
  · push Not at h
    obtain ⟨u, v, huv⟩ := h
    have bu := (localChoice u).resolve_left (fun hu => huv (hu v))
    by_cases k : ∀ a b, f (a * b) = f b * f a
    · exact Or.inr k
    · push Not at k
      obtain ⟨x, y, hxy⟩ := k
      have ax := (localChoice x).resolve_right (fun hx => hxy (hx y))
      have hfyx : f y * f x ≠ f x * f y := fun he => hxy ((ax y).trans he.symm)
      rcases localChoice (x * u) with a | b
      · have he : f x * (f v * f u) = f x * (f u * f v) := by
          calc
            _ = f (x * (u * v)) := by rw [ax, bu]
            _ = f ((x * u) * v) := by rw [mul_assoc]
            _ = _ := by rw [a, ax, mul_assoc]
        exact False.elim (huv ((bu v).trans (mul_left_cancel he)))
      · have he : f y * (f x * f u) = f x * (f y * f u) := by
          calc
            _ = f ((x * u) * y) := by rw [b, ax]
            _ = f (x * (u * y)) := by rw [mul_assoc]
            _ = _ := by rw [ax, bu]
        exact False.elim (hfyx (mul_right_cancel (by simpa only [← mul_assoc] using he)))

end

end OMA.MO363334

namespace OMA.MO363334

private def mulOn {G : Type} (M : Group G) (a b : G) : G :=
  letI := M
  a * b

private def invOn {G : Type} (M : Group G) (a : G) : G :=
  letI := M
  a⁻¹

private theorem count_pos_iff {G : Type} (M : Group G) (n : ℕ) (g : Fin n → G) :
    0 < OMA.S_mo_363334.f M n g ↔
    (letI := M
     ∃ σ : Equiv.Perm (Fin n), (List.ofFn (g ∘ σ)).prod = 1) := by
  classical
  let _ : Group G := M
  unfold OMA.S_mo_363334.f
  rw [Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem pair_prod {G : Type} [Group G] (g : Fin 2 → G) :
    (List.ofFn g).prod = g 0 * g 1 := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]; rfl

private theorem triple_prod {G : Type} [Group G] (g : Fin 3 → G) :
    (List.ofFn g).prod = g 0 * g 1 * g 2 := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, mul_assoc]; rfl

private theorem pair_pos_iff {G : Type} (M : Group G) (a b : G) :
    0 < OMA.S_mo_363334.f M 2 ![a, b] ↔ (letI := M; a * b = 1) := by
  let _ : Group G := M
  rw [count_pos_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [pair_prod] at hσ
    simp only [Function.comp_apply] at hσ
    have h01 : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (σ.injective h)
    generalize σ 0 = i at hσ h01
    generalize σ 1 = j at hσ h01
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim (h01 (by decide))
      | exact hσ
      | exact mul_eq_one_comm.mp hσ
  · intro hab
    refine ⟨Equiv.refl _, ?_⟩
    rw [pair_prod]
    exact hab

private theorem rotate {G : Type} [Group G] {a b c : G} (h : a * b * c = 1) :
    b * c * a = 1 :=
  mul_eq_one_comm.mp (by simpa only [mul_assoc] using h : a * (b * c) = 1)

private theorem product_eq_inv {G : Type} [Group G] {a b c : G} (h : a * b * c = 1) :
    a * b = c⁻¹ := (mul_eq_one_iff_inv_eq'.mp h).symm

private theorem triple_pos_closed {G : Type} (M : Group G) (a b c : G)
    (h : 0 < OMA.S_mo_363334.f M 3 ![a, b, c]) :
    mulOn M a b = invOn M c ∨ mulOn M b a = invOn M c := by
  let _ : Group G := M
  obtain ⟨σ, hσ⟩ := (count_pos_iff M 3 ![a, b, c]).mp h
  rw [triple_prod] at hσ
  simp only [Function.comp_apply] at hσ
  have h01 : σ 0 ≠ σ 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (σ.injective he)
  have h02 : σ 0 ≠ σ 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (σ.injective he)
  have h12 : σ 1 ≠ σ 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (σ.injective he)
  generalize σ 0 = i at hσ h01 h02
  generalize σ 1 = j at hσ h01 h12
  generalize σ 2 = k at hσ h02 h12
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact False.elim (h01 (by decide))
    | exact False.elim (h02 (by decide))
    | exact False.elim (h12 (by decide))
    | exact Or.inl (product_eq_inv hσ)
    | exact Or.inr (product_eq_inv hσ)
    | exact Or.inl (product_eq_inv (rotate hσ))
    | exact Or.inr (product_eq_inv (rotate hσ))
    | exact Or.inl (product_eq_inv (rotate (rotate hσ)))
    | exact Or.inr (product_eq_inv (rotate (rotate hσ)))

private theorem same_inverse {G : Type} (M₁ M₂ : Group G)
    (h : ∀ n g, OMA.S_mo_363334.f M₁ n g = OMA.S_mo_363334.f M₂ n g)
    (a : G) : invOn M₁ a = invOn M₂ a := by
  have h₁ : 0 < OMA.S_mo_363334.f M₁ 2 ![a, invOn M₁ a] := by
    let _ : Group G := M₁
    exact (pair_pos_iff M₁ _ _).mpr (mul_inv_cancel a)
  have h₂ : 0 < OMA.S_mo_363334.f M₂ 2 ![a, invOn M₁ a] := by simpa only [h] using h₁
  let _ : Group G := M₂
  exact (mul_eq_one_iff_inv_eq.mp ((pair_pos_iff M₂ _ _).mp h₂)).symm

private theorem recover_half {G : Type} (M₁ M₂ : Group G)
    (h : ∀ n g, OMA.S_mo_363334.f M₁ n g = OMA.S_mo_363334.f M₂ n g)
    (a b : G) : mulOn M₁ a b = mulOn M₂ a b ∨ mulOn M₁ a b = mulOn M₂ b a := by
  let c := invOn M₁ (mulOn M₁ a b)
  have hp₁ : 0 < OMA.S_mo_363334.f M₁ 3 ![a, b, c] := by
    let _ : Group G := M₁
    refine (count_pos_iff M₁ 3 ![a, b, c]).mpr ⟨Equiv.refl _, ?_⟩
    rw [triple_prod]
    exact mul_inv_cancel (a * b)
  have hp₂ : 0 < OMA.S_mo_363334.f M₂ 3 ![a, b, c] := by simpa only [h] using hp₁
  have hc : invOn M₂ c = mulOn M₁ a b := by
    rw [← same_inverse M₁ M₂ h c]
    let _ : Group G := M₁
    exact inv_inv (a * b)
  exact (triple_pos_closed M₂ a b c hp₂).imp (hc.symm.trans ·.symm) (hc.symm.trans ·.symm)

private theorem recover_comm {G : Type} (M₁ M₂ : Group G)
    (h : ∀ n g, OMA.S_mo_363334.f M₁ n g = OMA.S_mo_363334.f M₂ n g)
    (a b : G) (hab : mulOn M₁ a b = mulOn M₁ b a) :
    mulOn M₂ a b = mulOn M₂ b a := by
  have from₁ := recover_half M₂ M₁ (fun n g => (h n g).symm) a b
  have from₂ := recover_half M₂ M₁ (fun n g => (h n g).symm) b a
  rw [← hab] at from₁ from₂
  exact (from₁.elim id id).trans (from₂.elim id id).symm

end OMA.MO363334

open OMA.MO363334 in
theorem OMA.solution : type_of% @OMA.S_mo_363334.main := by
  intro G M₁ M₂ h
  have orientation :=
    @same_orientation G G M₁ M₂ id Function.injective_id (recover_half M₁ M₂ h) (recover_comm M₁ M₂ h)
  rcases orientation with direct | reverse
  · exact ⟨@MulEquiv.mk G G M₁.toMul M₂.toMul (Equiv.refl G) direct⟩
  · let _ : Group G := M₂
    refine ⟨@MulEquiv.mk G G M₁.toMul M₂.toMul (Equiv.inv G) ?_⟩
    intro a b
    change (mulOn M₁ a b)⁻¹ = a⁻¹ * b⁻¹
    have hab : mulOn M₁ a b = b * a := reverse a b
    rw [hab, mul_inv_rev]
