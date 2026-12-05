import OMAStatements.S_mo_506902

namespace Proof_S_mo_506902

/-- The Heisenberg group in coordinates with an alternating bilinear term. -/
structure Heisenberg where
  x : ZMod 3
  y : ZMod 3
  z : ZMod 3

private lemma eq_of_coords {u v : Heisenberg}
    (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u
  cases v
  simp_all

instance : Mul Heisenberg :=
  ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.z + v.z + (u.x * v.y - u.y * v.x)⟩⟩

instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩

instance : Inv Heisenberg := ⟨fun u => ⟨-u.x, -u.y, -u.z⟩⟩

@[simp] private lemma mul_x (u v : Heisenberg) : (u * v).x = u.x + v.x := rfl
@[simp] private lemma mul_y (u v : Heisenberg) : (u * v).y = u.y + v.y := rfl
@[simp] private lemma mul_z (u v : Heisenberg) :
    (u * v).z = u.z + v.z + (u.x * v.y - u.y * v.x) := rfl

@[simp] private lemma one_x : (1 : Heisenberg).x = 0 := rfl
@[simp] private lemma one_y : (1 : Heisenberg).y = 0 := rfl
@[simp] private lemma one_z : (1 : Heisenberg).z = 0 := rfl

@[simp] private lemma inv_x (u : Heisenberg) : (u⁻¹).x = -u.x := rfl
@[simp] private lemma inv_y (u : Heisenberg) : (u⁻¹).y = -u.y := rfl
@[simp] private lemma inv_z (u : Heisenberg) : (u⁻¹).z = -u.z := rfl

instance : Group Heisenberg :=
  Group.ofLeftAxioms
    (by
      intro u v w
      apply eq_of_coords <;> simp <;> ring)
    (by
      intro u
      apply eq_of_coords <;> simp)
    (by
      intro u
      apply eq_of_coords <;> simp
      ring)

instance : Finite Heisenberg :=
  Finite.of_injective (fun u => (u.x, u.y, u.z)) fun _ _ h =>
    eq_of_coords (congrArg Prod.fst h) (congrArg (fun t => t.2.1) h)
      (congrArg (fun t => t.2.2) h)

instance : Nontrivial Heisenberg :=
  ⟨⟨⟨1, 0, 0⟩, 1, fun h => one_ne_zero (congrArg Heisenberg.x h)⟩⟩

private def projection : Heisenberg →* Multiplicative (ZMod 3 × ZMod 3) where
  toFun u := Multiplicative.ofAdd (u.x, u.y)
  map_one' := rfl
  map_mul' _ _ := rfl

private def centralInclusion : Multiplicative (ZMod 3) →* Heisenberg where
  toFun t := ⟨0, 0, t.toAdd⟩
  map_one' := rfl
  map_mul' _ _ := by apply eq_of_coords <;> simp

instance : Group.IsSolvable Heisenberg :=
  Group.isSolvable_of_ker_le_range centralInclusion projection (by
    intro u hu
    change (u.x, u.y) = ((0, 0) : ZMod 3 × ZMod 3) at hu
    exact ⟨Multiplicative.ofAdd u.z,
      eq_of_coords (congrArg Prod.fst hu).symm (congrArg Prod.snd hu).symm rfl⟩)

private def rotate : Heisenberg ≃ Heisenberg where
  toFun u := ⟨u.z, u.x, u.y⟩
  invFun u := ⟨u.y, u.z, u.x⟩
  left_inv u := by cases u; rfl
  right_inv u := by cases u; rfl

private def reflect : Heisenberg ≃ Heisenberg where
  toFun u := ⟨u.x, u.y, -u.z⟩
  invFun u := ⟨u.x, u.y, -u.z⟩
  left_inv u := by apply eq_of_coords <;> simp
  right_inv u := by apply eq_of_coords <;> simp

-- The alternating term cancels in the sandwich product, giving 2u + v coordinatewise.
private lemma sandwich (u v : Heisenberg) :
    u * v * u = ⟨u.x + v.x + u.x, u.y + v.y + u.y, u.z + v.z + u.z⟩ := by
  apply eq_of_coords
  · rfl
  · rfl
  · simp
    ring

private lemma rotate_sandwich (u v : Heisenberg) :
    rotate (u * v * u) = rotate u * rotate v * rotate u := by
  rw [sandwich u v, sandwich (rotate u) (rotate v)]
  rfl

private lemma reflect_sandwich (u v : Heisenberg) :
    reflect (u * v * u) = reflect u * reflect v * reflect u := by
  rw [sandwich u v, sandwich (reflect u) (reflect v)]
  apply eq_of_coords
  · rfl
  · rfl
  · change -(u.z + v.z + u.z) = -u.z + -v.z + -u.z
    ring

private lemma rotate_to_nonzero_z {H : Subgroup Heisenberg}
    (hrotate : ∀ u ∈ H, rotate u ∈ H) (hH : H ≠ ⊥) :
    ∃ v ∈ H, v.z ≠ 0 := by
  obtain ⟨u, hu⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  by_cases hz : (u : Heisenberg).z = 0
  · by_cases hy : (u : Heisenberg).y = 0
    · have hx : (u : Heisenberg).x ≠ 0 :=
        fun hx => hu (Subtype.ext (eq_of_coords hx hy hz))
      exact ⟨rotate (rotate u), hrotate _ (hrotate _ u.property), hx⟩
    · exact ⟨rotate u, hrotate _ u.property, hy⟩
  · exact ⟨u, u.property, hz⟩

private lemma reflect_difference (v : Heisenberg) :
    v * (reflect v)⁻¹ = ⟨0, 0, v.z + v.z⟩ := by
  apply eq_of_coords <;> simp [reflect]
  ring

private lemma axes_do_not_commute {t : ZMod 3} (ht : t ≠ 0) :
    (⟨t, 0, 0⟩ : Heisenberg) * ⟨0, t, 0⟩ ≠ ⟨0, t, 0⟩ * ⟨t, 0, 0⟩ := by
  intro h
  have hz : t * t = -(t * t) := by
    simpa using congrArg Heisenberg.z h
  have hzero : (2 : ZMod 3) * (t * t) = 0 := by
    linear_combination hz
  exact mul_ne_zero (by decide) (mul_ne_zero ht ht) hzero

lemma no_invariant_abelian_subgroup (H : Subgroup Heisenberg) (hH : H ≠ ⊥)
    (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    (hinv : ∀ f : Heisenberg → Heisenberg, Function.Bijective f →
      (∀ x y, f (x * y * x) = f x * f y * f x) →
      f '' (H : Set Heisenberg) = (H : Set Heisenberg)) : False := by
  have hrotate (u : Heisenberg) (hu : u ∈ H) : rotate u ∈ H := by
    change rotate u ∈ (H : Set Heisenberg)
    rw [← hinv rotate rotate.bijective rotate_sandwich]
    exact ⟨u, hu, rfl⟩
  obtain ⟨v, hv, hz⟩ := rotate_to_nonzero_z hrotate hH
  have hreflect : reflect v ∈ H := by
    change reflect v ∈ (H : Set Heisenberg)
    rw [← hinv reflect reflect.bijective reflect_sandwich]
    exact ⟨v, hv, rfl⟩
  have ht : v.z + v.z ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (by decide) hz
  have hc : (⟨0, 0, v.z + v.z⟩ : Heisenberg) ∈ H :=
    reflect_difference v ▸ H.mul_mem hv (H.inv_mem hreflect)
  have hx : (⟨v.z + v.z, 0, 0⟩ : Heisenberg) ∈ H := hrotate _ hc
  have hy : (⟨0, v.z + v.z, 0⟩ : Heisenberg) ∈ H := hrotate _ hx
  exact axes_do_not_commute ht (hcomm _ hx _ hy)

end Proof_S_mo_506902

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506902.main) := by
  intro h
  obtain ⟨H, hH, hcomm, hinv⟩ := h Proof_S_mo_506902.Heisenberg
  exact Proof_S_mo_506902.no_invariant_abelian_subgroup H hH hcomm hinv
