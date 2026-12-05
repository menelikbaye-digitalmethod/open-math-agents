import OMAStatements.S_mo_481541

namespace OMA.Mo481541

-- A denominator prime to 3 can be chosen congruent to 1 modulo 3.
def localAtThree : AddSubgroup ℚ where
  carrier := {x | ∃ a k : ℤ, x * (3 * (k : ℚ) + 1) = (a : ℚ)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, k, hx⟩ ⟨b, l, hy⟩
    refine ⟨a * (3 * l + 1) + b * (3 * k + 1), 3 * k * l + k + l, ?_⟩
    push_cast
    linear_combination (3 * (l : ℚ) + 1) * hx + (3 * (k : ℚ) + 1) * hy
  neg_mem' := by
    rintro x ⟨a, k, hx⟩
    exact ⟨-a, k, by simpa only [neg_mul, Int.cast_neg] using congrArg Neg.neg hx⟩

def ofInt : ℤ →+ localAtThree where
  toFun a := ⟨a, ⟨a, 0, by simp⟩⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; exact Int.cast_add a b

@[simp] theorem coe_ofInt (a : ℤ) : ((ofInt a : localAtThree) : ℚ) = (a : ℚ) := rfl

def kernelMap : ℤ →+ ℤ × localAtThree where
  toFun a := (-3 * a, ofInt a)
  map_zero' := by simp
  map_add' a b := by simp [mul_add]

def quotientMap : ℤ × localAtThree →+ localAtThree where
  toFun p := ofInt p.1 + (3 : ℤ) • p.2
  map_zero' := by simp
  map_add' a b := by
    change ofInt (a.1 + b.1) + (3 : ℤ) • (a.2 + b.2) =
      (ofInt a.1 + (3 : ℤ) • a.2) + (ofInt b.1 + (3 : ℤ) • b.2)
    simp only [map_add, smul_add]
    abel

theorem kernelMap_injective : Function.Injective kernelMap := by
  intro a b hab
  have h : (-3 : ℤ) * a = -3 * b := congrArg Prod.fst hab
  omega

theorem quotientMap_surjective : Function.Surjective quotientMap := by
  intro x
  obtain ⟨a, k, hx⟩ := x.property
  refine ⟨(a, (-k) • x), Subtype.ext ?_⟩
  change (a : ℚ) + (3 : ℤ) • ((-k) • (x : ℚ)) = (x : ℚ)
  simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
  linear_combination -hx

theorem exact_maps : kernelMap.range = quotientMap.ker := by
  ext p
  rcases p with ⟨a, x⟩
  change (∃ z, kernelMap z = (a, x)) ↔ quotientMap (a, x) = 0
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz]
    apply Subtype.ext
    change ((-3 * z : ℤ) : ℚ) + (3 : ℤ) • (z : ℚ) = 0
    push_cast
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    ring
  · intro h
    obtain ⟨u, k, hx⟩ := x.property
    have hg : (a : ℚ) + 3 * (x : ℚ) = 0 := by
      simpa only [zsmul_eq_mul, Int.cast_ofNat] using
        (show (a : ℚ) + (3 : ℤ) • (x : ℚ) = 0 from congrArg Subtype.val h)
    have ha : a = -3 * (u + a * k) := by
      exact_mod_cast (show (a : ℚ) = -3 * ((u : ℚ) + (a : ℚ) * (k : ℚ)) by
        linear_combination (3 * (k : ℚ) + 1) * hg - 3 * hx)
    refine ⟨u + a * k, Prod.ext ha.symm (Subtype.ext ?_)⟩
    change ((u + a * k : ℤ) : ℚ) = (x : ℚ)
    push_cast
    have haQ : (a : ℚ) = -3 * ((u : ℚ) + (a : ℚ) * (k : ℚ)) := by exact_mod_cast ha
    linarith

theorem int_hom_at_one (h : localAtThree →+ ℤ) : h (ofInt 1) = 0 := by
  by_contra hne
  -- The image of 1 is divisible by 3 * |h(1)| + 1.
  let k : ℕ := (h (ofInt 1)).natAbs
  let b : ℤ := 3 * (k : ℤ) + 1
  have hb : (b : ℚ) ≠ 0 := by
    have hpos : (0 : ℚ) ≤ (k : ℚ) := by positivity
    dsimp [b]
    push_cast
    linarith
  let y : localAtThree := ⟨(b : ℚ)⁻¹, ⟨1, k, by
    simpa only [b, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
      using inv_mul_cancel₀ hb⟩⟩
  have hy : b • y = ofInt 1 := by
    apply Subtype.ext
    change b • (b : ℚ)⁻¹ = 1
    rw [zsmul_eq_mul, mul_inv_cancel₀ hb]
  have hd : b ∣ h (ofInt 1) := by
    refine ⟨h y, ?_⟩
    rw [← hy, map_zsmul]
    simp
  have hle : b.natAbs ≤ k :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hd)
  have hbcast : b = ((3 * k + 1 : ℕ) : ℤ) := by
    simp only [b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hbabs : b.natAbs = 3 * k + 1 := by rw [hbcast, Int.natAbs_natCast]
  omega

-- The first coordinate of a section at 1 must vanish, forcing 1 to be a multiple of 3.
theorem no_section : ¬ ∃ s : localAtThree →+ ℤ × localAtThree,
    quotientMap.comp s = AddMonoidHom.id localAtThree := by
  rintro ⟨s, hs⟩
  let x := (s (ofInt 1)).2
  have hfst : (s (ofInt 1)).1 = 0 :=
    int_hom_at_one ((AddMonoidHom.fst ℤ localAtThree).comp s)
  have hx : (3 : ℚ) * (x : ℚ) = 1 := by
    have h := DFunLike.congr_fun hs (ofInt 1)
    change ofInt (s (ofInt 1)).1 + (3 : ℤ) • x = ofInt 1 at h
    rw [hfst, map_zero, zero_add] at h
    simpa only [zsmul_eq_mul, Int.cast_ofNat] using
      (show (3 : ℤ) • (x : ℚ) = 1 from congrArg Subtype.val h)
  obtain ⟨u, k, hk⟩ := x.property
  have h : 3 * k + 1 = 3 * u := by
    exact_mod_cast (show 3 * (k : ℚ) + 1 = 3 * (u : ℚ) by
      linear_combination 3 * hk - (3 * (k : ℚ) + 1) * hx)
  omega

def embed : (ℤ × localAtThree) →+ (Fin 2 → ℚ) where
  toFun p := ![(p.1 : ℚ), (p.2 : ℚ)]
  map_zero' := by ext i; fin_cases i <;> rfl
  map_add' p q := by
    ext i
    fin_cases i
    · exact Int.cast_add p.1 q.1
    · rfl

theorem embed_injective : Function.Injective embed := by
  intro p q h
  apply Prod.ext
  · have h0 : (p.1 : ℚ) = (q.1 : ℚ) := congrFun h 0
    exact_mod_cast h0
  · exact Subtype.ext (congrFun h 1)

end OMA.Mo481541

open OMA.Mo481541

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481541.main) := by
  intro h
  let e := AddMonoidHom.ofInjective embed_injective
  let f := e.toAddMonoidHom.comp kernelMap
  let g := quotientMap.comp e.symm.toAddMonoidHom
  have hf : Function.Injective f := e.injective.comp kernelMap_injective
  have hg : Function.Surjective g := quotientMap_surjective.comp e.symm.surjective
  have hexact : f.range = g.ker := by
    ext b
    change (∃ a, e (kernelMap a) = b) ↔ quotientMap (e.symm b) = 0
    rw [← AddMonoidHom.mem_ker, ← exact_maps, AddMonoidHom.mem_range]
    exact exists_congr fun a => ⟨fun ha => by rw [← ha, e.symm_apply_apply],
      fun ha => by rw [ha, e.apply_symm_apply]⟩
  obtain ⟨s, hs⟩ := h 2 embed.range ℤ localAtThree f g hf hg hexact ⟨e.symm⟩
  apply no_section
  refine ⟨e.symm.toAddMonoidHom.comp s, ?_⟩
  exact hs
