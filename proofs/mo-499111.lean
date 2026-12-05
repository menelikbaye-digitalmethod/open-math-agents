import OMAStatements.S_mo_499111

open scoped commutatorElement

namespace OMA.Sol499111

open OMA.S_mo_499111

section Gen
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℤ W]

abbrev Msub (r : G →* (W ≃ₗ[ℤ] W)) (w : W) : AddSubgroup W :=
  AddSubgroup.closure (Set.range fun g => r g w)

theorem Msub_inv (r : G →* (W ≃ₗ[ℤ] W)) (w : W) (g : G) {m : W} (hm : m ∈ Msub r w) :
    r g m ∈ Msub r w := by
  induction hm using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g2, rfl⟩ := hx
    exact AddSubgroup.subset_closure ⟨g * g2, by show r (g * g2) w = r g (r g2 w); rw [map_mul]; rfl⟩
  | zero => simpa using (Msub r w).zero_mem
  | add x y _ _ hx hy => simpa using (Msub r w).add_mem hx hy
  | neg x _ hx => simpa using (Msub r w).neg_mem hx

def resE (r : G →* (W ≃ₗ[ℤ] W)) (w : W) (g : G) : (Msub r w) ≃+ (Msub r w) where
  toFun m := ⟨r g m, Msub_inv r w g m.2⟩
  invFun m := ⟨r g⁻¹ m, Msub_inv r w g⁻¹ m.2⟩
  left_inv m := by
    apply Subtype.ext
    show r g⁻¹ (r g m) = m
    show (r g⁻¹ * r g) m = m
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  right_inv m := by
    apply Subtype.ext
    show r g (r g⁻¹ m) = m
    show (r g * r g⁻¹) m = m
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  map_add' m n := by apply Subtype.ext; simp

def resHom (r : G →* (W ≃ₗ[ℤ] W)) (w : W) : G →* ((Msub r w) ≃ₗ[ℤ] (Msub r w)) where
  toFun g := (resE r w g).toIntLinearEquiv
  map_one' := by
    apply LinearEquiv.ext; intro m; apply Subtype.ext
    show r 1 m = m
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearEquiv.ext; intro m; apply Subtype.ext
    show r (g * h) m = r g (r h m)
    rw [map_mul]; rfl

theorem resHom_apply (r : G →* (W ≃ₗ[ℤ] W)) (w : W) (g : G) (m : Msub r w) :
    ((resHom r w g m : Msub r w) : W) = r g m := rfl

theorem orbit_top (r : G →* (W ≃ₗ[ℤ] W)) (w : W) (hw : w ∈ Msub r w) :
    AddSubgroup.closure (Set.range fun g => resHom r w g ⟨w, hw⟩) = ⊤ := by
  refine Eq.trans ?_ (AddSubgroup.closure_closure_coe_preimage (G := W) (k := Set.range fun g => r g w))
  congr 1
  ext m
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩
  · rintro ⟨g, hg⟩; exact ⟨g, Subtype.ext hg⟩
end Gen

abbrev K : Type := RatFunc (ZMod 2)
abbrev V : Type := ℤ → K

noncomputable def tt : K := RatFunc.X

theorem tt_ne_zero : tt ≠ 0 := RatFunc.X_ne_zero

theorem tt_pow_ne_one (n : ℕ) (hn : 0 < n) : tt ^ n ≠ 1 := by
  intro h
  have h2 : (Polynomial.X : Polynomial (ZMod 2)) ^ n = 1 := by
    apply RatFunc.algebraMap_injective (ZMod 2)
    rw [map_pow, RatFunc.algebraMap_X, map_one]
    exact h
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h3
  omega

theorem tt_sub_one_ne_zero : tt - 1 ≠ 0 := by
  intro h
  apply tt_pow_ne_one 1 one_pos
  rw [pow_one]
  exact sub_eq_zero.mp h

noncomputable def mulE (c : ℤ → K) (hc : ∀ b, c b ≠ 0) : V ≃ₗ[ℤ] V :=
  AddEquiv.toIntLinearEquiv
  { toFun := fun f b => c b * f b
    invFun := fun f b => (c b)⁻¹ * f b
    left_inv := fun f => by funext b; simp [inv_mul_cancel_left₀ (hc b)]
    right_inv := fun f => by funext b; simp [mul_inv_cancel_left₀ (hc b)]
    map_add' := fun f g => by funext b; simp [mul_add] }

noncomputable def shiftE : V ≃ₗ[ℤ] V :=
  AddEquiv.toIntLinearEquiv
  { toFun := fun f b => f (b - 1)
    invFun := fun f b => f (b + 1)
    left_inv := fun f => by funext b; simp
    right_inv := fun f => by funext b; simp
    map_add' := fun f g => rfl }

theorem mulE_apply (c : ℤ → K) (hc : ∀ b, c b ≠ 0) (f : V) (b : ℤ) :
    mulE c hc f b = c b * f b := rfl
theorem mulE_symm_apply (c : ℤ → K) (hc : ∀ b, c b ≠ 0) (f : V) (b : ℤ) :
    (mulE c hc).symm f b = (c b)⁻¹ * f b := rfl
theorem shiftE_apply (f : V) (b : ℤ) : shiftE f b = f (b - 1) := rfl
theorem shiftE_symm_apply (f : V) (b : ℤ) : shiftE.symm f b = f (b + 1) := rfl
theorem inv_eq (e : V ≃ₗ[ℤ] V) : e⁻¹ = e.symm := rfl

noncomputable def dd (b : ℤ) : K := (tt ^ b)⁻¹ * (tt - 1)⁻¹

theorem dd_ne_zero (b : ℤ) : dd b ≠ 0 :=
  mul_ne_zero (inv_ne_zero (zpow_ne_zero _ tt_ne_zero)) (inv_ne_zero tt_sub_one_ne_zero)

theorem dd_sub_one (b : ℤ) : dd (b - 1) = tt * dd b := by
  unfold dd
  rw [zpow_sub_one₀ tt_ne_zero, mul_inv, inv_inv]
  ring

noncomputable def Xe : V ≃ₗ[ℤ] V := shiftE
noncomputable def Ye : V ≃ₗ[ℤ] V := mulE dd dd_ne_zero
noncomputable def Ze : V ≃ₗ[ℤ] V := mulE (fun _ => tt) (fun _ => tt_ne_zero)

theorem comm_XY : ⁅Xe, Ye⁆ = Ze := by
  apply LinearEquiv.ext; intro f; funext b
  rw [commutatorElement_def]
  show Xe (Ye (Xe⁻¹ (Ye⁻¹ f))) b = Ze f b
  rw [inv_eq, inv_eq]
  simp only [Xe, Ye, Ze, mulE_apply, shiftE_apply, shiftE_symm_apply, mulE_symm_apply,
    sub_add_cancel]
  rw [dd_sub_one, mul_assoc, mul_inv_cancel_left₀ (dd_ne_zero b)]

theorem ZX : Ze * Xe = Xe * Ze := by
  apply LinearEquiv.ext; intro f; funext b; rfl

theorem ZY : Ze * Ye = Ye * Ze := by
  apply LinearEquiv.ext; intro f; funext b
  show tt * (dd b * f b) = dd b * (tt * f b)
  ring

theorem rels_ok : ∀ r ∈ rels, FreeGroup.lift ![Xe, Ye] r = 1 := by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · simp only [map_commutatorElement, gx, gy, FreeGroup.lift_apply_of]
    simp [comm_XY, commutatorElement_eq_one_iff_mul_comm, ZX]
  · simp only [map_commutatorElement, gx, gy, FreeGroup.lift_apply_of]
    simp [comm_XY, commutatorElement_eq_one_iff_mul_comm, ZY]

noncomputable def ρ₀ : H →* (V ≃ₗ[ℤ] V) := PresentedGroup.toGroup rels_ok

theorem ρ₀_of0 : ρ₀ (PresentedGroup.of 0) = Xe := by
  simp [ρ₀, PresentedGroup.toGroup.of]
theorem ρ₀_of1 : ρ₀ (PresentedGroup.of 1) = Ye := by
  simp [ρ₀, PresentedGroup.toGroup.of]

theorem ρ₀_z : ρ₀ z = Ze := by
  show ρ₀ ⁅PresentedGroup.of 0, PresentedGroup.of 1⁆ = Ze
  rw [map_commutatorElement, ρ₀_of0, ρ₀_of1, comm_XY]

theorem ρ₀_central (h : H) : Ze * ρ₀ h = ρ₀ h * Ze := by
  have key : ρ₀ = (MulAut.conj Ze).toMonoidHom.comp ρ₀ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · show ρ₀ (PresentedGroup.of 0) = Ze * ρ₀ (PresentedGroup.of 0) * Ze⁻¹
      rw [ρ₀_of0, ZX, mul_inv_cancel_right]
    · show ρ₀ (PresentedGroup.of 1) = Ze * ρ₀ (PresentedGroup.of 1) * Ze⁻¹
      rw [ρ₀_of1, ZY, mul_inv_cancel_right]
  have h1 : ρ₀ h = Ze * ρ₀ h * Ze⁻¹ := congrArg (fun φ => φ h) key
  calc Ze * ρ₀ h = Ze * ρ₀ h * Ze⁻¹ * Ze := by rw [inv_mul_cancel_right]
    _ = ρ₀ h * Ze := by rw [← h1]

theorem Ze_pow (n : ℕ) (f : V) (b : ℤ) : (Ze ^ n) f b = tt ^ n * f b := by
  induction n generalizing f with
  | zero => show f b = tt ^ 0 * f b; simp
  | succ k ih =>
    rw [pow_succ]
    show (Ze ^ k) (Ze f) b = _
    rw [ih]
    show tt ^ k * (tt * f b) = _
    ring

theorem key_v : Ze (Ye (Pi.single 0 1)) - Ye (Pi.single 0 1) = (Pi.single 0 1 : V) := by
  funext b
  show tt * (dd b * (Pi.single 0 1 : V) b) - dd b * (Pi.single 0 1 : V) b = (Pi.single 0 1 : V) b
  by_cases hb : b = 0
  · subst hb
    simp only [Pi.single_eq_same, mul_one, dd, zpow_zero, inv_one, one_mul]
    rw [← sub_one_mul, mul_inv_cancel₀ tt_sub_one_ne_zero]
  · simp [Pi.single_eq_of_ne hb]

theorem main_sol : type_of% @OMA.S_mo_499111.main := by
  have hvM : (Pi.single 0 1 : V) ∈ Msub ρ₀ (Pi.single 0 1 : V) :=
    AddSubgroup.subset_closure ⟨1, by show ρ₀ 1 (Pi.single 0 1 : V) = _; rw [map_one]; rfl⟩
  have htors : IsAddTorsion (Msub ρ₀ (Pi.single 0 1 : V)) := by
    intro m
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨2, two_pos, ?_⟩
    rw [two_nsmul]
    apply Subtype.ext
    funext b
    exact CharTwo.add_self_eq_zero _
  have hninf : ¬ IsOfFinOrder (resHom ρ₀ (Pi.single 0 1 : V) z) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, hpow⟩
    have h1 := congrArg (fun e => ((e ⟨Pi.single 0 1, hvM⟩ : Msub ρ₀ (Pi.single 0 1 : V)) : V) 0) hpow
    rw [← map_pow, resHom_apply, map_pow, ρ₀_z, Ze_pow] at h1
    apply tt_pow_ne_one n hn
    simpa using h1
  refine ⟨Msub ρ₀ (Pi.single 0 1 : V), inferInstance, resHom ρ₀ (Pi.single 0 1 : V), htors,
    ⟨⟨Pi.single 0 1, hvM⟩, orbit_top ρ₀ _ hvM⟩, ?_, hninf, ?_⟩
  · intro hfg
    have hfin : Finite (Msub ρ₀ (Pi.single 0 1 : V)) :=
      AddCommGroup.finite_of_fg_isAddTorsion _ htors
    have : Finite ((Msub ρ₀ (Pi.single 0 1 : V)) ≃ₗ[ℤ] (Msub ρ₀ (Pi.single 0 1 : V))) :=
      Finite.of_injective (fun e => (e : Msub ρ₀ (Pi.single 0 1 : V) → Msub ρ₀ (Pi.single 0 1 : V)))
        (fun e₁ e₂ h => LinearEquiv.ext (congrFun h))
    exact hninf (isOfFinOrder_of_finite _)
  · have hcomm : ∀ (g : H) (m : Msub ρ₀ (Pi.single 0 1 : V)),
        resHom ρ₀ (Pi.single 0 1 : V) g (resHom ρ₀ (Pi.single 0 1 : V) z m) =
          resHom ρ₀ (Pi.single 0 1 : V) z (resHom ρ₀ (Pi.single 0 1 : V) g m) := by
      intro g m
      apply Subtype.ext
      rw [resHom_apply, resHom_apply, resHom_apply, resHom_apply, ρ₀_z]
      exact (congrArg (fun e => e (m : V)) (ρ₀_central g)).symm
    have hNinv : ∀ (g : H) (m : Msub ρ₀ (Pi.single 0 1 : V)),
        m ∈ AddSubgroup.closure (Set.range fun b : Msub ρ₀ (Pi.single 0 1 : V) =>
          resHom ρ₀ (Pi.single 0 1 : V) z b - b) →
        resHom ρ₀ (Pi.single 0 1 : V) g m ∈ AddSubgroup.closure (Set.range fun b : Msub ρ₀ (Pi.single 0 1 : V) =>
          resHom ρ₀ (Pi.single 0 1 : V) z b - b) := by
      intro g m hm
      induction hm using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨b, rfl⟩ := hx
        exact AddSubgroup.subset_closure ⟨resHom ρ₀ (Pi.single 0 1 : V) g b, by rw [map_sub, hcomm]⟩
      | zero => simpa using AddSubgroup.zero_mem _
      | add x y _ _ hx hy => simpa using AddSubgroup.add_mem _ hx hy
      | neg x _ hx => simpa using AddSubgroup.neg_mem _ hx
    have ha : (⟨Pi.single 0 1, hvM⟩ : Msub ρ₀ (Pi.single 0 1 : V)) ∈
        AddSubgroup.closure (Set.range fun b : Msub ρ₀ (Pi.single 0 1 : V) =>
          resHom ρ₀ (Pi.single 0 1 : V) z b - b) := by
      have e1 : (⟨Pi.single 0 1, hvM⟩ : Msub ρ₀ (Pi.single 0 1 : V)) =
          resHom ρ₀ (Pi.single 0 1 : V) z (resHom ρ₀ (Pi.single 0 1 : V) (PresentedGroup.of 1) ⟨Pi.single 0 1, hvM⟩) -
            resHom ρ₀ (Pi.single 0 1 : V) (PresentedGroup.of 1) ⟨Pi.single 0 1, hvM⟩ := by
        apply Subtype.ext
        simp only [AddSubgroup.coe_sub, resHom_apply]
        rw [ρ₀_z, ρ₀_of1]
        exact key_v.symm
      rw [e1]
      exact AddSubgroup.subset_closure ⟨_, rfl⟩
    have htop : AddSubgroup.closure (Set.range fun b : Msub ρ₀ (Pi.single 0 1 : V) =>
          resHom ρ₀ (Pi.single 0 1 : V) z b - b) = ⊤ := by
      rw [eq_top_iff, ← orbit_top ρ₀ _ hvM, AddSubgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      exact hNinv g _ ha
    rw [htop, AddSubgroup.index_top]
    exact one_ne_zero

end OMA.Sol499111

theorem OMA.solution : type_of% @OMA.S_mo_499111.main := OMA.Sol499111.main_sol
