import OMAStatements.S_mo_432310

namespace OMA.P_mo_432310

/-- The parametrisation `(h, l, z) ↦ (h + l, j * l + 5 * z)`. -/
def par (j : ℤ) : ℕ × ℕ × ℤ →+ ℕ × ℤ where
  toFun p := (p.1 + p.2.1, j * p.2.1 + 5 * p.2.2)
  map_zero' := by simp
  map_add' := by
    intro p q
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add]
      omega
    · simp only [Prod.fst_add, Prod.snd_add]
      push_cast
      ring

/-- `M j` is the submonoid of `ℕ × ℤ` of all `(h + l, j * l + 5 * z)`. -/
abbrev M (j : ℤ) : AddSubmonoid (ℕ × ℤ) := AddMonoidHom.mrange (par j)

theorem mem_M (j : ℤ) (n : ℕ) (t : ℤ) :
    (n, t) ∈ M j ↔ ∃ l : ℕ, ∃ z : ℤ, l ≤ n ∧ t = j * l + 5 * z := by
  constructor
  · rintro ⟨⟨h, l, z⟩, hp⟩
    have h1 : h + l = n := congrArg Prod.fst hp
    have h2 : j * l + 5 * z = t := congrArg Prod.snd hp
    exact ⟨l, z, by omega, h2.symm⟩
  · rintro ⟨l, z, hl, rfl⟩
    exact ⟨(n - l, l, z), Prod.ext (show n - l + l = n by omega) rfl⟩

/-- Cancellation in `M j` is inherited from `ℕ × ℤ`. -/
abbrev inst (j : ℤ) : AddCancelCommMonoid (M j) :=
  Function.Injective.addCancelCommMonoid Subtype.val Subtype.coe_injective rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The product isomorphism `M 1 × ℤ ≃+ M 2 × ℤ`, `((n, t), w) ↦ ((n, 2 t + 5 w), t + 3 w)`. -/
def F : (M 1 × ℤ) ≃+ (M 2 × ℤ) where
  toFun p := (⟨(p.1.1.1, 2 * p.1.1.2 + 5 * p.2), by
      obtain ⟨l, z, hl, ht⟩ := (mem_M 1 p.1.1.1 p.1.1.2).mp p.1.2
      exact (mem_M 2 _ _).mpr ⟨l, 2 * z + p.2, hl, by linarith⟩⟩, p.1.1.2 + 3 * p.2)
  invFun q := (⟨(q.1.1.1, 3 * q.1.1.2 - 5 * q.2), by
      obtain ⟨l, z, hl, ht⟩ := (mem_M 2 q.1.1.1 q.1.1.2).mp q.1.2
      exact (mem_M 1 _ _).mpr ⟨l, l + 3 * z - q.2, hl, by linarith⟩⟩, -q.1.1.2 + 2 * q.2)
  left_inv p := by
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_
    · show 3 * (2 * p.1.1.2 + 5 * p.2) - 5 * (p.1.1.2 + 3 * p.2) = p.1.1.2
      ring
    · show -(2 * p.1.1.2 + 5 * p.2) + 2 * (p.1.1.2 + 3 * p.2) = p.2
      ring
  right_inv q := by
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_
    · show 2 * (3 * q.1.1.2 - 5 * q.2) + 5 * (-q.1.1.2 + 2 * q.2) = q.1.1.2
      ring
    · show (3 * q.1.1.2 - 5 * q.2) + 3 * (-q.1.1.2 + 2 * q.2) = q.2
      ring
  map_add' p q := by
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_
    · show 2 * (p.1.1.2 + q.1.1.2) + 5 * (p.2 + q.2)
        = (2 * p.1.1.2 + 5 * p.2) + (2 * q.1.1.2 + 5 * q.2)
      ring
    · show (p.1.1.2 + q.1.1.2) + 3 * (p.2 + q.2) = (p.1.1.2 + 3 * p.2) + (q.1.1.2 + 3 * q.2)
      ring

/-- The elements `(0, 5 z)` of `M 1`; they are its invertible elements. -/
def I : ℤ →+ M 1 where
  toFun z := ⟨(0, 5 * z), (mem_M 1 _ _).mpr ⟨0, z, le_refl 0, by simp⟩⟩
  map_zero' := Subtype.ext (Prod.ext rfl (by show (5 : ℤ) * 0 = 0; ring))
  map_add' u v := Subtype.ext (Prod.ext rfl (by show 5 * (u + v) = 5 * u + 5 * v; ring))

/-- The element `(1, 0)` of `M 1`. -/
def a : M 1 := ⟨(1, 0), (mem_M 1 _ _).mpr ⟨0, 0, by omega, by simp⟩⟩

/-- The element `(1, 1)` of `M 1`. -/
def b : M 1 := ⟨(1, 1), (mem_M 1 _ _).mpr ⟨1, 0, le_refl 1, by simp⟩⟩

theorem five_smul (x : M 1) : 5 • x = (5 * x.1.1) • a + I x.1.2 := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp [a, I]
  · simp [a, I]

theorem five_b : 5 • b = 5 • a + I 1 := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp [a, b, I]
  · simp [a, b, I]

/-- `M 1` and `M 2` are not isomorphic. -/
theorem no_iso (e : M 1 ≃+ M 2) : False := by
  obtain ⟨D, hD⟩ : ∃ D : M 1 →+ ℕ, ∀ x, D x = (e x).1.1 :=
    ⟨(AddMonoidHom.fst ℕ ℤ).comp ((M 2).subtype.comp e.toAddMonoidHom), fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : M 1 →+ ℤ, ∀ x, S x = (e x).1.2 :=
    ⟨(AddMonoidHom.snd ℕ ℤ).comp ((M 2).subtype.comp e.toAddMonoidHom), fun _ => rfl⟩
  have hmem : ∀ x : M 1, ∃ l : ℕ, ∃ z : ℤ, l ≤ D x ∧ S x = 2 * l + 5 * z := by
    intro x
    rw [hD, hS]
    exact (mem_M 2 _ _).mp (e x).2
  -- invertible elements are sent to degree zero
  have hI : ∀ z : ℤ, D (I z) = 0 := by
    intro z
    have h0 : I z + I (-z) = 0 := by rw [← map_add, add_neg_cancel, map_zero]
    have h1 := congrArg D h0
    rw [map_add, map_zero] at h1
    omega
  -- the isomorphism multiplies the degree by `D a`, and then `D a = 1`
  have hdeg : ∀ x : M 1, D x = x.1.1 * D a := by
    intro x
    have h1 := congrArg D (five_smul x)
    rw [map_add, map_nsmul, map_nsmul, hI, add_zero, smul_eq_mul, smul_eq_mul, mul_assoc] at h1
    omega
  obtain ⟨x, hx⟩ := e.surjective ⟨(1, 0), (mem_M 2 _ _).mpr ⟨0, 0, by omega, by simp⟩⟩
  have hDx : D x = 1 := by rw [hD, hx]
  have hDa : D a = 1 := by
    have h1 := hdeg x
    rw [hDx] at h1
    exact Nat.dvd_one.mp (Dvd.intro_left _ h1.symm)
  have hdeg' : ∀ x : M 1, D x = x.1.1 := by
    intro x
    rw [hdeg x, hDa, mul_one]
  -- the image of `I 1` is `(0, 5 z1)`
  obtain ⟨l1, z1, hl1, hz1⟩ := hmem (I 1)
  have hl1' : l1 = 0 := by
    have := hI 1
    omega
  -- the preimage of `(0, 5)` is some `I z`
  obtain ⟨y, hy⟩ := e.surjective ⟨(0, 5), (mem_M 2 _ _).mpr ⟨0, 1, le_refl 0, by simp⟩⟩
  have hDy : y.1.1 = 0 := by rw [← hdeg' y, hD, hy]
  have hSy : S y = 5 := by rw [hS, hy]
  obtain ⟨l, z, hl, hz⟩ := (mem_M 1 _ _).mp y.2
  have hyI : y = I z := by
    have hl' : l ≤ y.1.1 := hl
    have hz' : y.1.2 = 1 * (l : ℤ) + 5 * z := hz
    refine Subtype.ext (Prod.ext hDy ?_)
    show y.1.2 = 5 * z
    omega
  have hSI : S (I z) = z * S (I 1) := by
    have h1 := map_zsmul (S.comp I) z 1
    simpa using h1
  have h5 : z * S (I 1) = 5 := by rw [← hSI, ← hyI, hSy]
  have hzz : z1 * z = 1 := by
    rw [hz1, hl1'] at h5
    push_cast at h5
    linarith
  have hz1' : z1 = 1 ∨ z1 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hzz
  -- the relation `5 b = 5 a + I 1` forces `S b - S a = z1`
  have hrel := congrArg S five_b
  rw [map_add, map_nsmul, map_nsmul] at hrel
  simp only [nsmul_eq_mul] at hrel
  push_cast at hrel
  obtain ⟨la, za, hla, hza⟩ := hmem a
  obtain ⟨lb, zb, hlb, hzb⟩ := hmem b
  have hDb : D b = 1 := hdeg' b
  rcases hz1' with h | h <;> omega

universe v

theorem fg_ulift (A : Type) [AddMonoid A] [AddMonoid.FG A] :
    ∃ s : Finset (ULift.{v} A), AddSubmonoid.closure (↑s : Set (ULift.{v} A)) = ⊤ := by
  have : AddMonoid.FG (ULift.{v} A) :=
    AddMonoid.fg_of_surjective (AddEquiv.ulift.symm : A ≃+ ULift.{v} A).toAddMonoidHom
      (AddEquiv.ulift.symm : A ≃+ ULift.{v} A).surjective
  exact AddMonoid.fg_def.mp inferInstance

/-- A counterexample in `Type` gives one in every universe. -/
theorem lift {A B : Type} [AddCancelCommMonoid A] [AddCancelCommMonoid B]
    [AddMonoid.FG A] [AddMonoid.FG B] (G : (A × ℤ) ≃+ (B × ℤ)) (hne : (A ≃+ B) → False) :
    ¬ (type_of% @OMA.S_mo_432310.main.{v}) := by
  intro h
  obtain ⟨e⟩ := h (ULift.{v} A) (ULift.{v} B) (ULift.{v} ℤ) (fg_ulift A) (fg_ulift B)
    (fg_ulift ℤ)
    ⟨((AddEquiv.prodCongr AddEquiv.ulift AddEquiv.ulift).trans G).trans
      (AddEquiv.prodCongr AddEquiv.ulift.symm AddEquiv.ulift.symm)⟩
  exact hne ((AddEquiv.ulift.symm.trans e).trans AddEquiv.ulift)

end OMA.P_mo_432310

open OMA.P_mo_432310 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432310.main) :=
  @lift (M 1) (M 2) (inst 1) (inst 2) (show AddMonoid.FG (M 1) from inferInstance)
    (show AddMonoid.FG (M 2) from inferInstance) F no_iso
