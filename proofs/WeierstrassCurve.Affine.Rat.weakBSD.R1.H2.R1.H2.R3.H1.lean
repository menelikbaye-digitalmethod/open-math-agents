import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3

/-! Proof for the registered two-isogeny and quartic descent presentation. Sources of reused lemmas are credited below. -/

/- ShortIsogenyOnSha.lean -/
section
/- The coordinate and additivity proofs are from @theopavlove (desk notes #501907, #501931, #501967, #501994). The base-change proofs are from @Nascozz (#503407, #503488). The coefficient-to-Sha map is from @Cameron-Lyons (#504242). -/


/- Secant compatibility of the forward 2-isogeny on y² = x(x²+b). -/

namespace BSDIsogenyChord

variable {K : Type*} [Field K]

def X (b x : K) : K := x + b / x

def Y (b x y : K) : K := y * (x ^ 2 - b) / x ^ 2

theorem transport_line {b x y m c : K} (hx : x ≠ 0) (hc : c ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + b)) (hy : y = m * x + c) :
    Y b x y = (m - b / c) * X b x + (c + b * m ^ 2 / c) := by
  unfold X Y
  calc
    _ = (m - b / c) * (x + b / x) + (c + b * m ^ 2 / c) +
        b * (x ^ 3 + b * x - y ^ 2) / (c * x ^ 2) := by
      rw [hy]
      field_simp
      ring
    _ = _ := by
      have hz : x ^ 3 + b * x - y ^ 2 = 0 := by rw [h]; ring
      rw [hz, mul_zero, zero_div, add_zero]

theorem secant_vieta {b x z m c : K} (hxd : x ≠ z)
    (hx : (m * x + c) ^ 2 = x * (x ^ 2 + b))
    (hz : (m * z + c) ^ 2 = z * (z ^ 2 + b)) :
    let w := m ^ 2 - x - z
    x * z * w = c ^ 2 ∧ x * z + (x + z) * w = b - 2 * m * c := by
  dsimp only
  have hh : x * z + (x + z) * (m ^ 2 - x - z) - b + 2 * m * c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxd)
    rw [mul_zero]
    linear_combination hx - hz
  constructor
  · linear_combination -hx + x * hh
  · linear_combination hh

theorem image_roots_sum {b x z w m c : K}
    (hx : x ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0)
    (h₁ : x + z + w = m ^ 2) (h₂ : x * z + (x + z) * w = b - 2 * m * c)
    (h₃ : x * z * w = c ^ 2) :
    X b x + X b z + X b w = (m - b / c) ^ 2 := by
  have hf : b / x + b / z + b / w = b * (x * z + (x + z) * w) / (x * z * w) := by
    field_simp
    ring
  unfold X
  calc
    _ = (x + z + w) + (b / x + b / z + b / w) := by ring
    _ = m ^ 2 + b * (b - 2 * m * c) / c ^ 2 := by rw [h₁, hf, h₂, h₃]
    _ = _ := by field_simp; ring

theorem secant_add_coordinates {b x y z t : K} (hx : x ≠ 0) (hz : z ≠ 0)
    (hd : x ≠ z) (hD : X b x ≠ X b z)
    (h₁ : y ^ 2 = x * (x ^ 2 + b)) (h₂ : t ^ 2 = z * (z ^ 2 + b)) :
    let m := (t - y) / (z - x)
    let w := m ^ 2 - x - z
    let M := (Y b z t - Y b x y) / (X b z - X b x)
    let W := M ^ 2 - X b x - X b z
    w ≠ 0 ∧ X b w = W ∧ Y b w (m * (x - w) - y) = M * (X b x - W) - Y b x y := by
  dsimp only
  set m := (t - y) / (z - x)
  let c := y - m * x
  set w := m ^ 2 - x - z
  set M := (Y b z t - Y b x y) / (X b z - X b x)
  set W := M ^ 2 - X b x - X b z
  have hy : y = m * x + c := by dsimp [c]; ring
  have ht : t = m * z + c := by
    have h := div_mul_cancel₀ (t - y) (sub_ne_zero.mpr hd.symm)
    change m * (z - x) = t - y at h
    dsimp [c]
    linear_combination -h
  have h₁' := h₁
  have h₂' := h₂
  rw [hy] at h₁'
  rw [ht] at h₂'
  obtain ⟨hp, hs⟩ := secant_vieta hd h₁' h₂'
  change x * z * w = c ^ 2 at hp
  change x * z + (x + z) * w = b - 2 * m * c at hs
  have hc : c ≠ 0 := by
    intro hn
    have hw : w = 0 := by
      have h := hp
      rw [hn, zero_pow (by decide)] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx hz)
    have hb : b = x * z := by simpa [hn, hw] using hs.symm
    apply hD
    unfold X
    rw [hb]
    field_simp
    ring
  have hw : w ≠ 0 := fun h => by
    rw [h, mul_zero] at hp
    exact (pow_ne_zero 2 hc) hp.symm
  have hsum : x + z + w = m ^ 2 := by dsimp [w]; ring
  have h3 : (m * w + c) ^ 2 = w * (w ^ 2 + b) := by
    linear_combination -w ^ 2 * hsum + w * hs - hp

  have hY₁ := transport_line hx hc h₁ hy
  have hY₂ := transport_line hz hc h₂ ht
  have hY₃ := transport_line hw hc h3 rfl
  have hM : M = m - b / c := by
    dsimp [M]
    apply (div_eq_iff (sub_ne_zero.mpr hD.symm)).mpr
    rw [hY₁, hY₂]
    ring
  have hW : X b w = W := by
    dsimp [W]
    rw [hM]
    linear_combination image_roots_sum hx hz hw hc hsum hs hp
  refine ⟨hw, hW, ?_⟩
  have he : m * (x - w) - y = -(m * w + c) := by linear_combination -hy
  rw [← hW, hM, he, hY₁]
  calc
    Y b w (-(m * w + c)) = -Y b w (m * w + c) := by unfold Y; ring
    _ = _ := by rw [hY₃]; ring

open WeierstrassCurve WeierstrassCurve.Affine

abbrev C (b : K) : WeierstrassCurve.Affine K := ⟨0, 0, 0, b, 0⟩

theorem eqn (b x y : K) : (C b).Equation x y ↔ y ^ 2 = x * (x ^ 2 + b) := by
  rw [equation_iff]
  simp only [zero_mul, add_zero]
  rw [show x ^ 3 + b * x = x * (x ^ 2 + b) by ring]

theorem discr (b : K) : (C b).Δ = -64 * b ^ 3 := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem ns [CharZero K] {b x y : K} (hb : b ≠ 0) (he : y ^ 2 = x * (x ^ 2 + b)) :
    (C b).Nonsingular x y := by
  have hΔ : (C b).Δ ≠ 0 := by
    rw [discr]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hb)
  exact ((C b).equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ((eqn b x y).mpr he)

theorem forward_eqn {b x y : K} (hx : x ≠ 0) (h : y ^ 2 = x * (x ^ 2 + b)) :
    (Y b x y) ^ 2 = X b x * ((X b x) ^ 2 + (-4 * b)) := by
  have he : (Y b x y) ^ 2 - X b x * ((X b x) ^ 2 + (-4 * b)) =
      (y ^ 2 - x * (x ^ 2 + b)) * (x ^ 2 - b) ^ 2 / x ^ 4 := by
    unfold X Y
    field_simp
    ring
  rw [h, sub_self, zero_mul, zero_div, sub_eq_zero] at he
  exact he

def forward [CharZero K] [DecidableEq K] (b : K) (hb : b ≠ 0) : (C b).Point → (C (-4 * b)).Point
  | .zero => .zero
  | .some x y h => if hx : x = 0 then .zero else
      .some (X b x) (Y b x y)
        (ns (mul_ne_zero (by norm_num) hb) (forward_eqn hx ((eqn b x y).mp h.1)))

theorem sec_slope [DecidableEq K] {b x y z t : K} (hd : x ≠ z) :
    (C b).slope x z y t = (t - y) / (z - x) := by
  rw [slope_of_X_ne hd]
  field_simp [sub_ne_zero.mpr hd, sub_ne_zero.mpr hd.symm]
  ring

theorem C_addX (b x z m : K) : (C b).addX x z m = m ^ 2 - x - z := by simp

theorem C_addY (b x z y m : K) :
    (C b).addY x z y m = m * (x - (m ^ 2 - x - z)) - y := by
  simp [addY, negAddY, negY]
  ring

variable [CharZero K] [DecidableEq K]

theorem forward_add_secant {b x y z t : K} (hb : b ≠ 0)
    {hp : (C b).Nonsingular x y} {hq : (C b).Nonsingular z t}
    (hx : x ≠ 0) (hz : z ≠ 0) (hd : x ≠ z) (hD : X b x ≠ X b z) :
    forward b hb (Point.some x y hp + Point.some z t hq) =
      forward b hb (Point.some x y hp) + forward b hb (Point.some z t hq) := by
  obtain ⟨hw, hX, hY⟩ := secant_add_coordinates hx hz hd hD
    ((eqn b x y).mp hp.1) ((eqn b z t).mp hq.1)
  simp only [Point.add_of_X_ne hd, sec_slope hd, C_addX, C_addY]
  simp only [forward, dif_neg hx, dif_neg hz, dif_neg hw]
  simp only [Point.add_of_X_ne hD, sec_slope hD, C_addX, C_addY, Point.some.injEq]
  exact ⟨hX, hY⟩

theorem forward_add_torsion {b x y : K} (hb : b ≠ 0)
    {hT : (C b).Nonsingular 0 0} {hP : (C b).Nonsingular x y} (hx : x ≠ 0) :
    forward b hb (Point.some 0 0 hT + Point.some x y hP) = forward b hb (Point.some x y hP) := by
  have he := (eqn b x y).mp hP.1
  have hX : (y / x) ^ 2 - x = b / x := by
    field_simp
    linear_combination he
  simp only [Point.add_of_X_ne hx.symm, sec_slope hx.symm, C_addX, C_addY, sub_zero, hX]

  simp only [forward, dif_neg hx, dif_neg (div_ne_zero hb hx), Point.some.injEq]
  unfold X Y
  constructor <;> field_simp <;> ring

omit [CharZero K] [DecidableEq K] in
def coords {b : K} : (C b).Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)

omit [CharZero K] [DecidableEq K] in
theorem coords_injective {b : K} : Function.Injective (coords (b := b)) := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [coords]

omit [CharZero K] [DecidableEq K] in
def vertical (b x : K) : Set (C b).Point :=
  {P | ∃ y : K, ∃ h : (C b).Nonsingular x y, P = .some x y h}

omit [CharZero K] [DecidableEq K] in
theorem finite_vertical (b x : K) : (vertical b x).Finite := by
  by_cases h : ∃ y : K, y ^ 2 = x * (x ^ 2 + b)
  · obtain ⟨y, hy⟩ := h
    have hf : ({some (x, y), some (x, -y)} : Set (Option (K × K))).Finite := by simp
    apply (hf.preimage coords_injective.injOn).subset
    rintro P ⟨z, hz, rfl⟩
    simp only [Set.mem_preimage, coords, Set.mem_insert_iff, Set.mem_singleton_iff,
      Option.some.injEq, Prod.mk.injEq, true_and]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (((eqn b x z).mp hz.1).trans hy.symm)
  · exact Set.finite_empty.subset (fun _ ⟨y, hy, _⟩ => h ⟨y, (eqn b x y).mp hy.1⟩)

omit [CharZero K] [DecidableEq K] in
theorem mul_eq_of_X_eq {b x z : K} (hx : x ≠ 0) (hz : z ≠ 0) (hd : x ≠ z)
    (h : X b x = X b z) : x * z = b := by
  unfold X at h
  field_simp at h
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
  rw [mul_zero]
  linear_combination h

theorem add_of_finite_exceptions {A B : Type*} [AddGroup A] [AddGroup B] [Infinite A]
    (f : A → B) (h : ∀ a, {c : A | f (a + c) ≠ f a + f c}.Finite) (a b : A) :
    f (a + b) = f a + f b := by
  have hp := (h a).preimage (f := fun c : A => b + c)
    (show Function.Injective (fun c : A => b + c) from fun _ _ e => add_left_cancel e).injOn
  obtain ⟨c, hc⟩ := (((h (a + b)).union (h b)).union hp).exists_notMem
  have ha : f (a + (b + c)) = f a + f (b + c) := not_ne_iff.mp (fun e => hc (Or.inr e))
  have hb : f (b + c) = f b + f c := not_ne_iff.mp (fun e => hc (Or.inl (Or.inr e)))
  have hab : f (a + b + c) = f (a + b) + f c := not_ne_iff.mp (fun e => hc (Or.inl (Or.inl e)))
  exact add_right_cancel (show f (a + b) + f c = (f a + f b) + f c by
    rw [← hab, add_assoc a b c, ha, hb, add_assoc])

theorem forward_add_of_infinite {b : K} (hb : b ≠ 0) [Infinite (C b).Point]
    (P Q : (C b).Point) : forward b hb (P + Q) = forward b hb P + forward b hb Q := by
  apply add_of_finite_exceptions
  intro A
  cases A with
  | zero => simp [forward, ← Point.zero_def]
  | some x y h =>
    apply ((((Set.finite_singleton (0 : (C b).Point)).union (finite_vertical b 0)).union
      (finite_vertical b x)).union (finite_vertical b (b / x))).subset
    intro B hB
    by_contra! hOutside
    rcases B with _ | ⟨z, t, ht⟩
    · exact hOutside (Or.inl (Or.inl (Or.inl rfl)))
    have hz : z ≠ 0 := fun hz => hOutside (Or.inl (Or.inl (Or.inr ⟨t, hz ▸ ht, by cases hz; rfl⟩)))
    by_cases hx : x = 0
    · subst x
      have e := (eqn b 0 y).mp h.1
      rw [zero_mul] at e
      have hy : y = 0 := by
        by_contra hn
        exact (pow_ne_zero 2 hn) e
      subst y
      exact hB (by simpa [forward, ← Point.zero_def] using forward_add_torsion hb (hT := h) (hP := ht) hz)
    have hd : x ≠ z := fun e => hOutside (Or.inl (Or.inr ⟨t, e.symm ▸ ht, by cases e; rfl⟩))
    have hD : X b x ≠ X b z := fun e => by
      have hz' : z = b / x := (eq_div_iff hx).mpr (by rw [mul_comm]; exact mul_eq_of_X_eq hx hz hd e)

      exact hOutside (Or.inr ⟨t, hz' ▸ ht, by cases hz'; rfl⟩)
    exact hB (forward_add_secant hb hx hz hd hD)

omit [DecidableEq K] in
theorem infinite_points [IsAlgClosed K] {b : K} (hb : b ≠ 0) : Infinite (C b).Point := by
  classical
  let e (x : K) := IsAlgClosed.exists_pow_nat_eq (x * (x ^ 2 + b)) (n := 2) (by decide)
  let f (x : K) : (C b).Point := .some x (e x).choose (ns hb (e x).choose_spec)
  have hf : Function.Injective f := by
    intro x z h
    have hh := congrArg coords h
    change some (x, (e x).choose) = some (z, (e z).choose) at hh
    exact congrArg Prod.fst (Option.some.inj hh)
  exact Infinite.of_injective f hf

noncomputable def forwardHom [IsAlgClosed K] {b : K} (hb : b ≠ 0) : (C b).Point →+ (C (-4 * b)).Point where
  toFun := forward b hb
  map_zero' := rfl
  map_add' := letI := infinite_points hb; forward_add_of_infinite hb

end BSDIsogenyChord



namespace BSDIsogenyBaseChange

open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [CharZero K] [CharZero L] [DecidableEq K] [DecidableEq L]

def xy {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    W.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)

theorem xy_injective {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    Function.Injective (xy (W := W)) := by
  intro P Q h
  cases P <;> cases Q <;> simpa [xy] using h

def transport {F : Type*} [Field F] [DecidableEq F]
    {W V : WeierstrassCurve.Affine F} (h : W = V) : W.Point ≃+ V.Point :=
  h ▸ AddEquiv.refl _

theorem xy_transport {F : Type*} [Field F] [DecidableEq F]
    {W V : WeierstrassCurve.Affine F} (h : W = V) (P : W.Point) :
    xy (transport h P) = xy P := by
  subst V
  rfl

theorem C_baseChange (b : K) : (C b)⁄L = C (algebraMap K L b) := by
  simp [C, WeierstrassCurve.baseChange, WeierstrassCurve.map]

noncomputable def scalar (b : K) : (C b).Point →+ (C (algebraMap K L b)).Point :=
  (transport (C_baseChange (L := L) b)).toAddMonoidHom.comp
    (Point.baseChange (W' := C b) K L)

theorem scalar_injective (b : K) : Function.Injective (scalar (L := L) b) :=
  (transport (C_baseChange (L := L) b)).injective.comp
    (Point.map_injective (W' := C b) (Algebra.ofId K L))

theorem xy_scalar (b : K) (P : (C b).Point) :
    xy (scalar (L := L) b P) =
      (xy P).map (fun p => (algebraMap K L p.1, algebraMap K L p.2)) := by
  change xy (transport (C_baseChange (L := L) b) (Point.baseChange (W' := C b) K L P)) = _
  rw [xy_transport]
  cases P <;> rfl

theorem target_eq (b : K) : C (algebraMap K L (-4 * b)) = C (-4 * algebraMap K L b) := by
  rw [map_mul, map_neg, map_ofNat]

noncomputable def scalarTarget (b : K) :
    (C (-4 * b)).Point →+ (C (-4 * algebraMap K L b)).Point :=
  (transport (target_eq (L := L) b)).toAddMonoidHom.comp (scalar (L := L) (-4 * b))

theorem forward_scalar (b : K) (hb : b ≠ 0) (P : (C b).Point) :
    scalarTarget (L := L) b (forward b hb P) =
      forward (algebraMap K L b) ((map_ne_zero (algebraMap K L)).mpr hb) (scalar (L := L) b P) := by
  apply xy_injective
  change xy (transport (target_eq (L := L) b) (scalar (L := L) (-4 * b) (forward b hb P))) = _
  rw [xy_transport, xy_scalar]
  cases P with
  | zero =>
    rw [show scalar (L := L) b (.zero) = .zero from map_zero _]
    rfl
  | some x y h =>
    have hpoint : scalar (L := L) b (.some x y h) =
        .some (algebraMap K L x) (algebraMap K L y)
          (ns ((map_ne_zero (algebraMap K L)).mpr hb) (by
            simpa only [map_mul, map_add, map_pow] using
              congrArg (algebraMap K L) ((eqn b x y).mp h.1))) := by
      apply xy_injective
      rw [xy_scalar]
      rfl
    rw [hpoint]
    by_cases hx : x = 0
    · simp [forward, hx, xy]
    · simp [forward, hx, (map_ne_zero (algebraMap K L)).mpr hx, xy, X, Y, map_div₀]

theorem forward_add (b : K) (hb : b ≠ 0) (P Q : (C b).Point) :
    forward b hb (P + Q) = forward b hb P + forward b hb Q := by
  let L := AlgebraicClosure K
  let := Classical.decEq L
  have hi : Function.Injective (scalarTarget (L := L) b) :=
    (transport (target_eq (L := L) b)).injective.comp (scalar_injective (L := L) (-4 * b))
  apply hi
  simp only [map_add, forward_scalar]
  exact (forwardHom ((map_ne_zero (algebraMap K L)).mpr hb)).map_add _ _

noncomputable def gal (σ : L ≃ₐ[K] L) (b : K) :
    (C (algebraMap K L b)).Point →+ (C (algebraMap K L b)).Point :=
  let e := transport (C_baseChange (L := L) b)
  e.toAddMonoidHom.comp
    ((Point.map (W' := C b) σ.toAlgHom).comp e.symm.toAddMonoidHom)

theorem xy_gal (σ : L ≃ₐ[K] L) (b : K) (P : (C (algebraMap K L b)).Point) :
    xy (gal σ b P) = (xy P).map (fun p => (σ p.1, σ p.2)) := by
  let e := transport (C_baseChange (L := L) b)
  change xy (e (Point.map (W' := C b) σ.toAlgHom (e.symm P))) = _
  obtain ⟨Q, rfl⟩ := e.surjective P
  rw [AddEquiv.symm_apply_apply, xy_transport, xy_transport]
  cases Q <;> rfl

noncomputable def galTarget (σ : L ≃ₐ[K] L) (b : K) :
    (C (-4 * algebraMap K L b)).Point →+ (C (-4 * algebraMap K L b)).Point :=
  let e := transport (target_eq (L := L) b)
  e.toAddMonoidHom.comp ((gal σ (-4 * b)).comp e.symm.toAddMonoidHom)

theorem xy_galTarget (σ : L ≃ₐ[K] L) (b : K)
    (P : (C (-4 * algebraMap K L b)).Point) :
    xy (galTarget σ b P) = (xy P).map (fun p => (σ p.1, σ p.2)) := by
  let e := transport (target_eq (L := L) b)
  change xy (e (gal σ (-4 * b) (e.symm P))) = _
  obtain ⟨Q, rfl⟩ := e.surjective P
  rw [AddEquiv.symm_apply_apply, xy_transport, xy_gal, xy_transport]

theorem forward_gal (σ : L ≃ₐ[K] L) (b : K) (hb : b ≠ 0)
    (P : (C (algebraMap K L b)).Point) :
    let F := forward (algebraMap K L b) ((map_ne_zero (algebraMap K L)).mpr hb)
    galTarget σ b (F P) = F (gal σ b P) := by
  dsimp only
  apply xy_injective
  rw [xy_galTarget]
  cases P with
  | zero =>
    rw [show gal σ b .zero = .zero from map_zero _]
    rfl
  | some x y h =>
    have hpoint : gal σ b (.some x y h) = .some (σ x) (σ y)
        (ns ((map_ne_zero (algebraMap K L)).mpr hb) (by
          simpa only [map_mul, map_add, map_pow, AlgEquiv.commutes] using
            congrArg σ ((eqn _ x y).mp h.1))) := by
      apply xy_injective
      rw [xy_gal]
      rfl
    rw [hpoint]
    by_cases hx : x = 0
    · simp [forward, hx, xy]
    · simp [forward, hx, (map_ne_zero σ).mpr hx, xy, X, Y, map_div₀, AlgEquiv.commutes]


end BSDIsogenyBaseChange


/- Coefficient maps on the global and locally trivial cohomology of an elliptic curve. -/
noncomputable section
open CategoryTheory ContinuousCohomology TopRep


namespace ShaCoefficientMap

universe u
variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A B C : TopRep ℤ G}

abbrev coeff (f : A ⟶ B) (n : ℕ) :=
  ContinuousCohomology.map (X := A) (ContinuousMonoidHom.id G) f n

theorem restrict_natural (φ : H →ₜ* G) (f : A ⟶ B) (n : ℕ) :
    CategoryStruct.comp (coeff f n) (ContinuousCohomology.map (X := B) φ (𝟙 _) n) =
      CategoryStruct.comp (ContinuousCohomology.map (X := A) φ (𝟙 _) n)
        (coeff ((resFunctor (φ : H →* G)).map f) n) := by
  let rf := (resFunctor (φ : H →* G)).map f
  have h₁ := ContinuousCohomology.map_comp (X := A) (Y := B) (Z := res φ.toMonoidHom B)
    (ContinuousMonoidHom.id G) φ f (𝟙 _) n
  have h₂ := ContinuousCohomology.map_comp (X := A) (Y := res φ.toMonoidHom A) (Z := res φ.toMonoidHom B)
    φ (ContinuousMonoidHom.id H) (𝟙 _) rf n
  exact h₁.symm.trans h₂

theorem coeff_comp (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) :
    coeff (CategoryStruct.comp f g) n = CategoryStruct.comp (coeff f n) (coeff g n) := by
  exact ContinuousCohomology.map_comp (X := A) (ContinuousMonoidHom.id G)
    (ContinuousMonoidHom.id G) f g n

theorem resolution_add (φ : H →ₜ* G) {Z : TopRep ℤ H} (f g : res φ A ⟶ Z) (i : ℕ) :
    resolutionMap φ (f+g) i = resolutionMap φ f i + resolutionMap φ g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [resolutionMap_succ, ih]
    ext
    rfl

theorem cochains_add (φ : H →ₜ* G) {Z : TopRep ℤ H} (f g : res φ A ⟶ Z) :
    cochainsMap φ (f+g) = cochainsMap φ f + cochainsMap φ g := by
  ext i : 1
  simp only [HomologicalComplex.add_f_apply, cochainsMap_f, resolution_add]
  rfl

theorem coeff_add (f g : A ⟶ B) (n : ℕ) :
    coeff (f+g) n = coeff f n + coeff g n :=
  (congrArg (fun t => HomologicalComplex.homologyMap t n)
    (cochains_add (A := A) (ContinuousMonoidHom.id G) f g)).trans
      (HomologicalComplex.homologyMap_add _ _ n)

variable {K : Type u} [Field K]
variable {X Y : TopRep ℤ (Field.absoluteGaloisGroup K)}

theorem locally_trivial {V : Type*} (L : V → Type u) [∀ v, Field (L v)]
    [∀ v, Algebra K (L v)] (f : X ⟶ Y) (n : ℕ) (x : continuousCohomology n X)
    (hx : x ∈ ContinuousCohomology.tateShafarevich L X n) :
    (coeff f n).hom x ∈ ContinuousCohomology.tateShafarevich L Y n := by
  apply (mem_tateShafarevich _ _ _ _).mpr
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (L v))
  let rf := (resFunctor φ.toMonoidHom).map f
  have loc := (mem_tateShafarevich L X n x).mp hx v
  exact (congrArg (fun t => TopModuleCat.Hom.hom t x) (restrict_natural φ f n)).trans
    ((congrArg (fun z => (coeff rf n).hom z) loc).trans (map_zero _))

variable [NumberField K] {E F J : WeierstrassCurve.Affine K}

/-- An equivariant coefficient morphism sends everywhere locally trivial classes
to everywhere locally trivial classes in the precise registered Sha definition. -/
def shaMap (f : E.galoisRepresentation ⟶ F.galoisRepresentation) :
    E.tateShafarevich →+ F.tateShafarevich where
  toFun x := ⟨(coeff f 1).hom x.val,
    locally_trivial _ f 1 _ x.property.1, locally_trivial _ f 1 _ x.property.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem shaMap_id : shaMap (E := E) (F := E) (𝟙 _) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun t => TopModuleCat.Hom.hom t x.val)
    (ContinuousCohomology.map_id E.galoisRepresentation 1)

theorem shaMap_comp (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ J.galoisRepresentation) :
    shaMap (E := E) (F := J) (CategoryStruct.comp f g) =
      (shaMap (E := F) (F := J) g).comp (shaMap (E := E) (F := F) f) := by
  ext x
  exact congrArg (fun t => TopModuleCat.Hom.hom t x.val) (coeff_comp f g 1)

theorem shaMap_add (f g : E.galoisRepresentation ⟶ F.galoisRepresentation) :
    shaMap (E := E) (F := F) (f+g) = shaMap f + shaMap g := by
  ext x
  exact congrArg (fun t => TopModuleCat.Hom.hom t x.val) (coeff_add f g 1)

theorem shaMap_double_comp (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ E.galoisRepresentation)
    (h : CategoryStruct.comp f g = 𝟙 E.galoisRepresentation + 𝟙 E.galoisRepresentation)
    (x : E.tateShafarevich) :
    shaMap g (shaMap f x) = 2 • x := by
  change ((shaMap g).comp (shaMap f)) x = _
  rw [← shaMap_comp, h, shaMap_add, shaMap_id]
  simp [two_nsmul]

open WeierstrassCurve
open scoped WeierstrassCurve.Affine Classical

abbrev GeometricPoints (E : WeierstrassCurve.Affine K) :=
  (E⁄(AlgebraicClosure K)).Point

/-- Turn a Galois-equivariant additive map of geometric points into a morphism
of the exact topological coefficient representations in the registry. -/
def pointMap (f : GeometricPoints E →+ GeometricPoints F)
    (equiv : ∀ (σ : Field.absoluteGaloisGroup K) (P : GeometricPoints E),
      f (Affine.Point.map (W' := E) σ.toAlgHom P) =
      Affine.Point.map (W' := F) σ.toAlgHom (f P)) :
    E.galoisRepresentation ⟶ F.galoisRepresentation := by
  letI : DiscreteTopology E.galoisRepresentation.V := ⟨rfl⟩
  exact TopRep.ofHom (ρ := E.galoisRepresentation.ρ) (σ := F.galoisRepresentation.ρ)
    { toContinuousLinearMap := ⟨f.toIntLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' := fun σ => by ext P; exact equiv σ P }

/-- A pointwise isogeny composition formula gives the same doubling formula on Sha. -/
theorem point_double (f : GeometricPoints E →+ GeometricPoints F)
    (g : GeometricPoints F →+ GeometricPoints E)
    (hf : ∀ (σ : Field.absoluteGaloisGroup K) P,
      f (Affine.Point.map (W' := E) σ.toAlgHom P) =
      Affine.Point.map (W' := F) σ.toAlgHom (f P))
    (hg : ∀ (σ : Field.absoluteGaloisGroup K) P,
      g (Affine.Point.map (W' := F) σ.toAlgHom P) =
      Affine.Point.map (W' := E) σ.toAlgHom (g P))
    (h : ∀ P, g (f P) = 2 • P) (x : E.tateShafarevich) :
    shaMap (pointMap g hg) (shaMap (pointMap f hf) x) = 2 • x := by
  apply shaMap_double_comp
  ext P
  exact (h P).trans (two_nsmul P)

end ShaCoefficientMap
end
end

/- ShortDual.lean -/
section
namespace BSDShortDual
open BSDIsogenyChord WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The final scaling in the dual degree-two isogeny. -/
def scaleBack (b : K) (hb : b ≠ 0) : (C (-4 * (-4 * b))).Point → (C b).Point
  | .zero => .zero
  | .some x y hp => .some (x/4) (y/8) (ns hb (by
      have h := (eqn _ _ _).mp hp.1
      linear_combination h / 64))

def dual (b : K) (hb : b ≠ 0) (Q : (C (-4*b)).Point) : (C b).Point :=
  scaleBack b hb (forward (-4*b) (mul_ne_zero (by norm_num) hb) Q)

omit [DecidableEq K] in
theorem tangent_coordinates {b x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y^2 = x * (x^2+b)) :
    let m := (3*x^2+b)/(2*y)
    X (-4*b) (X b x)/4 = m^2-x-x ∧
    Y (-4*b) (X b x) (Y b x y)/8 = m*(x-(m^2-x-x))-y := by
  have hu : X b x = y^2/x^2 := by
    unfold X
    field_simp [hx]
    linear_combination -h
  have hb : b = y^2/x - x^2 := by
    field_simp [hx]
    linear_combination -h
  dsimp only
  rw [hu, hb]
  unfold X Y
  constructor <;> field_simp [hx, hy] <;> ring

/-- On every point, including the kernel and all geometric two-torsion,
the composite of the explicit forward and dual maps is doubling. -/
theorem dual_forward (b : K) (hb : b ≠ 0) (P : (C b).Point) :
    dual b hb (forward b hb P) = (2 : ℕ) • P := by
  rw [two_nsmul]
  cases P with
  | zero => rfl
  | some x y hp =>
    have he := (eqn b x y).mp hp.1
    by_cases hy : y = 0
    · subst y
      rw [Point.add_self_of_Y_eq (by simp [negY])]
      by_cases hx : x = 0
      · simp [forward, dual, scaleBack, hx]; rfl
      · have hz : x^2+b = 0 := (mul_eq_zero.mp (by simpa using he.symm)).resolve_left hx
        have hX : X b x = 0 := by
          unfold X
          field_simp [hx]
          linear_combination hz
        simp [forward, dual, scaleBack, hx, hX]; rfl
    · have hx : x ≠ 0 := by
        rintro rfl
        exact (pow_ne_zero 2 hy) (by simpa using he)
      have hn : y ≠ (C b).negY x y := by
        simp only [negY, zero_mul, sub_zero]
        intro h
        apply hy
        linear_combination h / 2
      have hX : X b x ≠ 0 := by
        intro h
        have hd : x^2+b=0 := by
          unfold X at h
          field_simp [hx] at h
          linear_combination h
        exact (pow_ne_zero 2 hy) (by rw [he, hd, mul_zero])
      rw [Point.add_self_of_Y_ne hn]
      simp only [dual, forward, dif_neg hx, dif_neg hX, scaleBack, Point.some.injEq,
        C_addX, C_addY, slope_of_Y_ne rfl hn]
      simpa [C, negY, two_mul] using tangent_coordinates hx hy he

theorem forward_scaleBack (b : K) (hb : b ≠ 0) (P : (C (-4*(-4*b))).Point) :
    forward b hb (scaleBack b hb P) =
      scaleBack (-4*b) (mul_ne_zero (by norm_num) hb)
        (forward (-4*(-4*b)) (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hb)) P) := by
  cases P with
  | zero => rfl
  | some x y hp =>
    by_cases hx : x = 0
    · subst x
      simp [forward, scaleBack]
    · have hx' : x/4 ≠ 0 := div_ne_zero hx (by norm_num)
      simp only [forward, scaleBack, dif_neg hx, dif_neg hx', Point.some.injEq]
      unfold X Y
      constructor <;> field_simp [hx]

theorem forward_dual (b : K) (hb : b ≠ 0) (Q : (C (-4*b)).Point) :
    forward b hb (dual b hb Q) = (2 : ℕ) • Q := by
  unfold dual
  rw [forward_scaleBack]
  exact dual_forward (-4*b) (mul_ne_zero (by norm_num) hb) Q


/-- Solve the quadratic for the abscissa, then choose the sign of the ordinate.
This includes the point (0,0) on the target. -/
theorem forward_surjective [IsAlgClosed K] (b : K) (hb : b ≠ 0) :
    Function.Surjective (forward b hb) := by
  intro Q
  cases Q with
  | zero => exact ⟨.zero, rfl⟩
  | some u v hp =>
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (u^2-4*b) two_pos
    let x := (u+s)/2
    have hquad : x^2-u*x+b = 0 := by
      dsimp [x]
      linear_combination hs / 4
    have hx : x ≠ 0 := by
      intro hz
      apply hb
      simpa [hz] using hquad
    have hu : X b x = u := by
      unfold X
      field_simp [hx]
      linear_combination hquad
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x*(x^2+b)) two_pos
    have hY := forward_eqn hx hy
    rw [hu, ← (eqn _ _ _).mp hp.1] at hY
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hY with h | h
    · exact ⟨.some x y (ns hb hy), by simp [forward, hx, hu, h]⟩
    · refine ⟨.some x (-y) (ns hb (by simpa using hy)), ?_⟩
      have hh : Y b x (-y) = v := by
        calc
          _ = -(Y b x y) := by unfold Y; ring
          _ = v := by rw [h, neg_neg]
      simp [forward, hx, hu, hh]

/-- The dual on geometric points is additive by the forward surjection and
the doubling formula. -/
def dualHom [IsAlgClosed K] (b : K) (hb : b ≠ 0) :
    (C (-4*b)).Point →+ (C b).Point where
  toFun := dual b hb
  map_zero' := rfl
  map_add' P Q := by
    obtain ⟨U,rfl⟩ := forward_surjective b hb P
    obtain ⟨V,rfl⟩ := forward_surjective b hb Q
    rw [← BSDIsogenyBaseChange.forward_add, dual_forward, dual_forward, dual_forward, nsmul_add]

end BSDShortDual
end

/- ShortDualSha.lean -/
section
namespace BSDShortDualSha
open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord BSDIsogenyBaseChange
open BSDShortDual ShaCoefficientMap CategoryTheory
open scoped Classical
noncomputable section

variable {K : Type u} [Field K] [NumberField K]

abbrev src (b : K) := transport (C_baseChange (L := AlgebraicClosure K) b)

abbrev tgt (b : K) :=
  (transport (C_baseChange (L := AlgebraicClosure K) (-4*b))).trans
    (transport (target_eq (L := AlgebraicClosure K) b))

def geomForward (b : K) (hb : b ≠ 0) :
    GeometricPoints (C b) →+ GeometricPoints (C (-4*b)) :=
  (tgt b).symm.toAddMonoidHom.comp
    ((forwardHom ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb)).comp
      (src b).toAddMonoidHom)

def geomDual (b : K) (hb : b ≠ 0) :
    GeometricPoints (C (-4*b)) →+ GeometricPoints (C b) :=
  (src b).symm.toAddMonoidHom.comp
    ((dualHom _ ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb)).comp
      (tgt b).toAddMonoidHom)

theorem geomForward_surjective (b : K) (hb : b ≠ 0) :
    Function.Surjective (geomForward b hb) :=
  (tgt b).symm.surjective.comp
    ((forward_surjective _ ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb)).comp
      (src b).surjective)

theorem geomDual_forward (b : K) (hb : b ≠ 0) (P : GeometricPoints (C b)) :
    geomDual b hb (geomForward b hb P) = (2 : ℕ) • P := by
  have h := (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb
  change (src b).symm (dual _ h ((tgt b) ((tgt b).symm (forward _ h ((src b) P))))) = _
  rw [AddEquiv.apply_symm_apply, dual_forward, map_nsmul, AddEquiv.symm_apply_apply]

theorem geomForward_dual (b : K) (hb : b ≠ 0) (P : GeometricPoints (C (-4*b))) :
    geomForward b hb (geomDual b hb P) = (2 : ℕ) • P := by
  have h := (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb
  change (tgt b).symm (forward _ h ((src b) ((src b).symm (dual _ h ((tgt b) P))))) = _
  rw [AddEquiv.apply_symm_apply, forward_dual, map_nsmul, AddEquiv.symm_apply_apply]

theorem geomForward_gal (b : K) (hb : b ≠ 0) (σ : Field.absoluteGaloisGroup K)
    (P : GeometricPoints (C b)) :
    geomForward b hb (Point.map (W' := C b) σ.toAlgHom P) =
      Point.map (W' := C (-4*b)) σ.toAlgHom (geomForward b hb P) := by
  apply (tgt b).injective
  have h := forward_gal σ b hb ((src b) P)
  change (tgt b) (Point.map (W' := C (-4*b)) σ.toAlgHom
    ((tgt b).symm (forward _ _ ((src b) P)))) = forward _ _ ((src b)
      (Point.map (W' := C b) σ.toAlgHom ((src b).symm ((src b) P)))) at h
  rw [AddEquiv.symm_apply_apply] at h
  change (tgt b) ((tgt b).symm _) = _
  rw [AddEquiv.apply_symm_apply]
  exact h.symm

theorem geomDual_gal (b : K) (hb : b ≠ 0) (σ : Field.absoluteGaloisGroup K)
    (P : GeometricPoints (C (-4*b))) :
    geomDual b hb (Point.map (W' := C (-4*b)) σ.toAlgHom P) =
      Point.map (W' := C b) σ.toAlgHom (geomDual b hb P) := by
  obtain ⟨U,rfl⟩ := geomForward_surjective b hb P
  rw [← geomForward_gal, geomDual_forward, geomDual_forward, map_nsmul]

def forwardSha (b : K) (hb : b ≠ 0) :=
  shaMap (pointMap (E := C b) (F := C (-4*b)) (geomForward b hb) (geomForward_gal b hb))

def dualSha (b : K) (hb : b ≠ 0) :=
  shaMap (pointMap (E := C (-4*b)) (F := C b) (geomDual b hb) (geomDual_gal b hb))

theorem sha_dual_forward (b : K) (hb : b ≠ 0) (P : (C b).tateShafarevich) :
    dualSha b hb (forwardSha b hb P) = (2 : ℕ) • P :=
  point_double (E := C b) (F := C (-4*b)) _ _ _ _ (geomDual_forward b hb) P

theorem sha_forward_dual (b : K) (hb : b ≠ 0) (P : (C (-4*b)).tateShafarevich) :
    forwardSha b hb (dualSha b hb P) = (2 : ℕ) • P :=
  point_double (E := C (-4*b)) (F := C b) _ _ _ _ (geomForward_dual b hb) P

end
end BSDShortDualSha
end

/- ShortDualKernels.lean -/
section
namespace BSDShortDualSha

open BSDShortDual BSDIsogenyChord BSDIsogenyBaseChange
open WeierstrassCurve WeierstrassCurve.Affine ShaCoefficientMap
open scoped Classical
noncomputable section

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L]

theorem forward_kernel {b : L} (hb : b ≠ 0) (P : (C b).Point) (h : forward b hb P = 0) :
    xy P = none ∨ xy P = some (0, 0) := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y hp =>
    by_cases hx : x = 0
    · subst x
      have he := (eqn b 0 y).mp hp.1
      have hy : y = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by simpa using he)
      subst y
      exact Or.inr rfl
    · simp only [forward, dif_neg hx] at h
      cases h

omit [DecidableEq L] in
theorem scaleBack_zero {b : L} (hb : b ≠ 0) (P : (C (-4*(-4*b))).Point)
    (h : scaleBack b hb P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y hp => cases h

omit [DecidableEq L] in
theorem scaleBack_surjective {b : L} (hb : b ≠ 0) : Function.Surjective (scaleBack b hb) := by
  intro P
  cases P with
  | zero => exact ⟨.zero, rfl⟩
  | some x y hp =>
    have h := (eqn b x y).mp hp.1
    have he : (8*y)^2 = (4*x)*((4*x)^2+ -4*(-4*b)) := by linear_combination 64*h
    refine ⟨.some (4*x) (8*y) (ns (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hb)) he), ?_⟩
    simp [scaleBack]

variable {K : Type u} [Field K] [NumberField K]

theorem geomDual_surjective (b : K) (hb : b ≠ 0) : Function.Surjective (geomDual b hb) := by
  have hn := (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb
  intro P
  obtain ⟨U,hU⟩ := scaleBack_surjective hn ((src b) P)
  obtain ⟨V,hV⟩ := forward_surjective _ (mul_ne_zero (by norm_num) hn) U
  refine ⟨(tgt b).symm V, ?_⟩
  change (src b).symm (scaleBack _ hn (forward _ _ ((tgt b) ((tgt b).symm V)))) = _
  rw [AddEquiv.apply_symm_apply, hV, hU, AddEquiv.symm_apply_apply]

theorem xy_src (b : K) (P : GeometricPoints (C b)) : xy (src b P) = xy P :=
  xy_transport _ P
theorem xy_tgt (b : K) (P : GeometricPoints (C (-4*b))) : xy (tgt b P) = xy P := by
  change xy (transport _ (transport _ P)) = _
  rw [xy_transport, xy_transport]

theorem geomForward_kernel (b : K) (hb : b ≠ 0) (P : GeometricPoints (C b))
    (h : geomForward b hb P = 0) : xy P = none ∨ xy P = some (0,0) := by
  apply_fun tgt b at h
  have h' : forward _ ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb) (src b P) = 0 := by
    change (tgt b) ((tgt b).symm (forward _ ((map_ne_zero _).mpr hb) ((src b) P))) = (tgt b) 0 at h
    rwa [AddEquiv.apply_symm_apply, map_zero] at h
  rw [← xy_src b P]
  exact forward_kernel _ _ h'

theorem geomDual_kernel (b : K) (hb : b ≠ 0) (P : GeometricPoints (C (-4*b)))
    (h : geomDual b hb P = 0) : xy P = none ∨ xy P = some (0,0) := by
  apply_fun src b at h
  have hn := (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb
  have h' : dual _ hn (tgt b P) = 0 := by
    change (src b) ((src b).symm (dual _ hn ((tgt b) P))) = (src b) 0 at h
    rwa [AddEquiv.apply_symm_apply, map_zero] at h
  rw [← xy_tgt b P]
  exact forward_kernel _ _ (scaleBack_zero _ _ h')

end
end BSDShortDualSha
end

/- QuarticKernelInputs.txt -/
section
/- The cocycle definitions, Sha injection, change by coboundaries, and degree-one
cohomology lemmas below are taken from the merged Sha[2] proof by @carterleffen.
The explicit cocycle quotient is from OMA's wp-birch-and-swinnerton-dyer-conjecture
statement. The quartic radical, local covering construction and rational completion
comparisons are taken from @kaleidoKurt's note #507029. The following includes
only the source blocks used in this two-isogeny argument. -/

/- ===== glue (written for this file) ===== -/

/-- The base change of an elliptic curve is elliptic. Mathlib states this for `W.map f`;
`W.baseChange A` is `W.map (algebraMap R A)` by definition. -/
instance WeierstrassCurve.isElliptic_baseChange_of_isElliptic {R : Type*} {A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] (W : WeierstrassCurve R) [W.IsElliptic] :
    (W.baseChange A).IsElliptic :=
  inferInstanceAs (W.map (algebraMap R A)).IsElliptic

/- ===== begin statements/wp-birch-and-swinnerton-dyer-conjecture.lean (local BSD library) ===== -/
section

/-
# Birch and Swinnerton-Dyer conjecture

Source: https://en.wikipedia.org/wiki/Birch_and_Swinnerton-Dyer_conjecture
Credit: @carterleffen

We use the strong form for elliptic curves over number fields from the introduction.
The displayed formula in the article is its specialization to the rationals.
For a general number field we use the relative height and discriminant conventions of
Dokchitser and Dokchitser, Ann. of Math. 172 (2010), Conjecture 2.1.

The period, Tamagawa factors and height pairing are adapted from google-deepmind/formal-conjectures
at 9097e2f90e66, copyright 2026 The Formal Conjectures Authors and The Tau Ceti contributors,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

namespace OMA.S_wp_birch_and_swinnerton_dyer_conjecture

open WeierstrassCurve NumberField IsDedekindDomain
open scoped Classical

noncomputable section

variable {K : Type*} [Field K]

/-- A global 1-cocycle becomes a coboundary with coefficients in the geometric points
over the completion V. The compatibility equation expresses restriction of a local
Galois automorphism along the chosen embedding of algebraic closures. -/
def locallyTrivial (E : Affine K)
    (c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] : Prop :=
  ∀ j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V,
    ∃ P : Affine.Point (E⁄(AlgebraicClosure V)),
      ∀ (τ : Field.absoluteGaloisGroup V) (σ : Field.absoluteGaloisGroup K),
        (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Affine.Point.map (W' := E) j (c σ) =
            Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom P - P

/-- Continuous cocycles that split at every place. Continuity into the discrete
group of geometric points means that each fibre is open. -/
def locallyTrivialCocycles [NumberField K] (E : Affine K) :=
  {c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)) //
    (∀ P, IsOpen {σ | c σ = P}) ∧
    (∀ σ τ, c (σ * τ) = c σ + Affine.Point.map (W' := E) σ.toAlgHom (c τ)) ∧
    (∀ v : InfinitePlace K, locallyTrivial E c v.Completion) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), locallyTrivial E c (v.adicCompletion K))}

/-- The underlying set of the Tate–Shafarevich group. Two locally trivial cocycles
represent the same class precisely when their difference is a global coboundary. -/
def sha [NumberField K] (E : Affine K) :=
  Quot fun c d : locallyTrivialCocycles E ↦ ∃ P : Affine.Point (E⁄(AlgebraicClosure K)),
    ∀ σ, c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P

end

end OMA.S_wp_birch_and_swinnerton_dyer_conjecture

end
/- ===== end statements/wp-birch-and-swinnerton-dyer-conjecture.lean ===== -/

/- ===== begin BSD/ShaTorsion.lean (local BSD library) ===== -/
section

/-
# Torsion of the locally trivial Galois cohomology classes

A continuous cocycle into the discrete geometric point group has finite image.
The twisted Galois action permutes that image. Summing its elements produces a
coboundary witness for the multiple of the cocycle by its image cardinality.
-/

namespace BSDResearch

noncomputable section

open scoped Classical
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

/-- Multiplication of a cocycle, retaining its trivializations over every completion. -/
def multipleCocycle (n : ℕ) (c : locallyTrivialCocycles E) : locallyTrivialCocycles E := by
  refine ⟨fun σ ↦ n • c.val σ, ?_, ?_, ?_, ?_⟩
  · exact ((IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1).comp (n • ·)).isOpen_fiber
  · intro σ τ
    simp [c.property.2.1, nsmul_add]
  · intro v j
    obtain ⟨P, hP⟩ := c.property.2.2.1 v j
    exact ⟨n • P, fun τ σ h ↦ by simp [hP τ σ h, nsmul_sub]⟩
  · intro v j
    obtain ⟨P, hP⟩ := c.property.2.2.2 v j
    exact ⟨n • P, fun τ σ h ↦ by simp [hP τ σ h, nsmul_sub]⟩

def zeroCocycle (E : Affine K) : locallyTrivialCocycles E := by
  refine ⟨fun _ ↦ 0, (IsLocallyConstant.const _).isOpen_fiber, by simp, ?_, ?_⟩
  all_goals exact fun _ _ ↦ ⟨0, by simp⟩

def shaZero (E : Affine K) : sha E := Quot.mk _ (zeroCocycle E)

/-- The operation on the submitted quotient induced by pointwise multiplication. -/
def shaMultiple (n : ℕ) : sha E → sha E := by
  refine Quot.map (multipleCocycle n) ?_
  rintro c d ⟨P, hP⟩
  refine ⟨n • P, fun σ ↦ ?_⟩
  change n • c.val σ - n • d.val σ = _
  rw [← nsmul_sub, hP, nsmul_sub, map_nsmul]

end

end BSDResearch

end
/- ===== end BSD/ShaTorsion.lean ===== -/

/- ===== begin BSD/ShaDescent.lean (local BSD library) ===== -/
section

/- # Prime-order descent on the actual locally trivial cocycle quotient -/

namespace BSDResearch
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

/-- Equality in the public quotient has an actual global coboundary witness. -/
theorem sha_eq_iff (c d : locallyTrivialCocycles E) :
    (Quot.mk _ c : sha E) = Quot.mk _ d ↔
      ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ,
        c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P := by
  let S : Setoid (locallyTrivialCocycles E) := {
    r c d := ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P
    iseqv := {
      refl c := ⟨0,by simp⟩
      symm := by
        rintro c d ⟨P,h⟩
        exact ⟨-P,fun σ ↦ by rw [map_neg]; linear_combination (norm := abel) -(h σ)⟩
      trans := by
        rintro c d e ⟨P,hP⟩ ⟨Q,hQ⟩
        exact ⟨P+Q,fun σ ↦ by rw [map_add]; linear_combination (norm := abel) hP σ+hQ σ⟩ } }
  exact ⟨@Quotient.exact _ S c d,fun h ↦ Quot.sound h⟩

end BSDResearch

end
/- ===== end BSD/ShaDescent.lean ===== -/

/- ===== begin BSD/ShaKummer.lean (local BSD library) ===== -/
section

/- # Two-torsion representatives for locally trivial Galois cohomology -/

namespace BSDResearch
noncomputable section
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

omit [NumberField K] in
private theorem coordinate_locallyConstant (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) := continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

omit [NumberField K] in
theorem geometricOrbit_locallyConstant (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦ Affine.Point.map (W' := E) σ.toAlgHom P) := by
  cases P with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(coordinate_locallyConstant x).eventually_eq σ,(coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

private theorem shift_local (c : locallyTrivialCocycles E) (Q : Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] (hc : locallyTrivial E c.val V) :
    locallyTrivial E (fun σ ↦ c.val σ - (Affine.Point.map (W' := E) σ.toAlgHom Q - Q)) V := by
  intro j
  obtain ⟨P,hP⟩ := hc j
  refine ⟨P - Affine.Point.map (W' := E) j Q,fun τ σ h ↦ ?_⟩
  have he : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j := AlgHom.ext fun x ↦ (h x).symm
  simp only [map_sub,hP τ σ h,Affine.Point.map_map,he]
  abel

/-- Subtract a global coboundary, transporting the witnesses at every place. -/
def shiftCocycle (c : locallyTrivialCocycles E) (Q : Affine.Point (E⁄(AlgebraicClosure K))) :
    locallyTrivialCocycles E := by
  refine ⟨fun σ ↦ c.val σ - (Affine.Point.map (W' := E) σ.toAlgHom Q - Q), ?_, ?_, ?_, ?_⟩
  · exact ((IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1).comp₂
      (geometricOrbit_locallyConstant Q) (fun a b ↦ a - (b-Q))).isOpen_fiber
  · intro σ τ
    simp only [c.property.2.1,map_sub,Affine.Point.map_map]
    change _ - (Affine.Point.map (W' := E) (σ.toAlgHom.comp τ.toAlgHom) Q - Q) = _
    abel
  · exact fun v ↦ shift_local c Q _ (c.property.2.2.1 v)
  · exact fun v ↦ shift_local c Q _ (c.property.2.2.2 v)

end
end BSDResearch

end
/- ===== end BSD/ShaKummer.lean ===== -/

/- ===== begin DegreeOne.lean (local BSD library) ===== -/
section

/-
# Degree-one continuous cohomology in terms of inhomogeneous cocycles

Mathlib's `continuousCohomology 1 X` is the homology of the complex of homogeneous cochains
in `TopModuleCat`. This file unwinds it: every class is represented by a cycle `z`, and
`inhom X z : G → X`, `σ ↦ F(1)(σ)` is a continuous crossed homomorphism; the class of `z`
vanishes exactly when `inhom X z` is a principal crossed homomorphism `σ ↦ σ a - a`.
Restriction along a continuous group homomorphism is precomposition.
-/

open CategoryTheory Limits

namespace BSDResearch.ShaBridge

universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

open TopRep ContRepresentation ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

/-- The inhomogeneous cocycle `σ ↦ F(1)(σ)` attached to a degree-one cycle. -/
noncomputable def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

theorem continuous_inhom (z : cocycles X 1) : Continuous (inhom X z) :=
  (((homogeneousCochains X).iCycles 1 z).1 1).continuous

theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact (sub_eq_zero.mp h2.symm)

/-- `inhom z` is a crossed homomorphism. -/
theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel

theorem inhom_sub (z z' : cocycles X 1) (σ : G) :
    inhom X (z - z') σ = inhom X z σ - inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z - z')).1 1 σ = _
  rw [map_sub]
  rfl

theorem inhom_zero (σ : G) : inhom X (0 : cocycles X 1) σ = 0 := by
  show ((homogeneousCochains X).iCycles 1 0).1 1 σ = _
  rw [map_zero]
  rfl

theorem inhom_nsmul (n : ℕ) (z : cocycles X 1) (σ : G) :
    inhom X (n • z) σ = n • inhom X z σ := by
  show ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ = _
  rw [map_nsmul]
  rfl

/-- A cycle whose class vanishes has a principal inhomogeneous cocycle. -/
theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

/-- A cycle with principal inhomogeneous cocycle has vanishing class. The degree-zero cochain
`σ ↦ σ a` is continuous because it equals `inhom z + a`. -/
theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show inhom X z σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

variable (φ : H →ₜ* G)

theorem map_π (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
  ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z

/-- Restriction is precomposition on inhomogeneous cocycles. -/
theorem inhom_cocyclesMap (z : cocycles X 1) (τ : H) :
    inhom (res (φ : H →* G) X) (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) τ =
      inhom X z (φ τ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  show ((homogeneousCochains (res (φ : H →* G) X)).iCycles 1
    (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 1 τ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show ((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ) = _
  rw [map_one]
  rfl

/-- If the restriction of the class of `z` along `φ` vanishes, then `inhom z ∘ φ` is principal. -/
theorem inhom_of_map_eq_zero (z : cocycles X 1)
    (h : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0) :
    ∃ a : X, ∀ τ : H, inhom X z (φ τ) = X.ρ (φ τ) a - a := by
  rw [map_π] at h
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h
  exact ⟨a, fun τ ↦ (inhom_cocyclesMap φ z τ).symm.trans (ha τ)⟩

end Rep

end BSDResearch.ShaBridge

end
/- ===== end DegreeOne.lean ===== -/

/- ===== begin ShaBridge.lean (local BSD library) ===== -/
section

/-
# Injection of the registry Tate–Shafarevich group into the explicit cocycle quotient

`WeierstrassCurve.Affine.tateShafarevich` (registry, continuous cohomology) is mapped
injectively into `OMA.S_wp_birch_and_swinnerton_dyer_conjecture.sha` (explicit cocycles modulo
global coboundaries), compatibly with multiplication by natural numbers.
-/

open CategoryTheory WeierstrassCurve NumberField IsDedekindDomain ContinuousCohomology
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

namespace BSDResearch.ShaBridge

noncomputable section

/- ### Two embeddings of a normal algebraic extension differ by an automorphism -/

theorem exists_algEquiv_of_ringHom {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
    [Normal K L] (f g : L →+* M) (hfg : ∀ r : K, g (algebraMap K L r) = f (algebraMap K L r)) :
    ∃ ρ : L ≃ₐ[K] L, ∀ x, g x = f (ρ x) := by
  let _ : Algebra K M := (f.comp (algebraMap K L)).toAlgebra
  let f' : L →ₐ[K] M := { f with commutes' := fun _ ↦ rfl }
  let g' : L →ₐ[K] M := { g with commutes' := fun r ↦ hfg r }
  let e : L ≃ₐ[K] f'.fieldRange := AlgEquiv.ofInjectiveField f'
  have : Normal K f'.fieldRange := Normal.of_algEquiv e
  have hr : (g'.comp e.symm.toAlgHom).fieldRange = f'.fieldRange :=
    AlgHom.fieldRange_of_normal (E := f'.fieldRange) _
  have hmem (x : L) : g' x ∈ f'.range := by
    have h1 : g' x ∈ (g'.comp e.symm.toAlgHom).fieldRange := ⟨e x, by simp⟩
    rw [hr] at h1
    exact h1
  let ρ' : L →ₐ[K] L := e.symm.toAlgHom.comp
    ((g'.codRestrict f'.range hmem).comp (AlgHom.id K L))
  have hρ' (x : L) : f (ρ' x) = g x := by
    have h1 : e (ρ' x) = ⟨g' x, hmem x⟩ := e.apply_symm_apply ⟨g' x, hmem x⟩
    exact congrArg Subtype.val h1
  exact ⟨AlgEquiv.ofBijective ρ' (Algebra.IsAlgebraic.algHom_bijective ρ'), fun x ↦ (hρ' x).symm⟩

/- ### Conjugating a principal crossed homomorphism -/

theorem crossed_conj {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (hone : ∀ m, act 1 m = m)
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (t r s : G) (hrs : t * r = r * s) (Q : M) (hQ : c t = act t Q - Q) :
    c s = act s (act r⁻¹ (Q + c r)) - act r⁻¹ (Q + c r) := by
  have hs : s = r⁻¹ * (t * r) := by rw [hrs, inv_mul_cancel_left]
  have h1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, hone] at this
    exact left_eq_add.mp this
  have hinv : c r⁻¹ = -act r⁻¹ (c r) := by
    have := hc r⁻¹ r
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h2 : act s (act r⁻¹ (Q + c r)) = act r⁻¹ (act t (Q + c r)) := by
    rw [← hmul, ← hmul, hs, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [h2, hs, hc, hc, hinv, hQ]
  simp only [map_add, map_sub]
  abel

/- ### The restriction map of absolute Galois groups -/

universe u

/-- `Field.absoluteGaloisGroup.map f` is restriction along some embedding of algebraic closures
extending `f`. -/
theorem absoluteGaloisGroup_map_spec {K V : Type u} [Field K] [Field V] (f : K →+* V) :
    ∃ g₀ : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
        algebraMap V (AlgebraicClosure V) (f r)) ∧
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        g₀ ((Field.absoluteGaloisGroup.map f τ).toAlgHom x) = τ.toAlgHom (g₀ x) := by
  let _ : Algebra K V := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := g.toAlgebra
  refine ⟨g, fun r ↦ g.commutes r, fun τ x ↦ ?_⟩
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (AlgebraicClosure K) x

variable {K : Type u} [Field K] (E : Affine K)

/-- Degree-one cycles of the registry Galois representation, with universes pinned to those of
`WeierstrassCurve.Affine.tateShafarevich`. -/
abbrev Z1 : Type u := ContinuousCohomology.cocycles.{0, u, u} (Affine.galoisRepresentation E) 1

/-- The projection from cycles to `H¹`. -/
abbrev cls (z : Z1 E) : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E) :=
  ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1 z

/-- The explicit cocycle of a cycle. -/
abbrev coc (z : Z1 E) : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)) :=
  inhom.{0, u, u} (Affine.galoisRepresentation E) z

theorem cls_sub (z z' : Z1 E) : cls E (z - z') = cls E z - cls E z' :=
  map_sub (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) z z'

theorem cls_zero : cls E 0 = 0 :=
  map_zero (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1))

theorem cls_nsmul (n : ℕ) (z : Z1 E) : cls E (n • z) = n • cls E z :=
  map_nsmul (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) n z

/-- **Easy direction of the local condition.** If the class of `z` restricts to zero in
`H¹(G_V, E(K̄))`, then `inhom z` is locally trivial at `V` in the sense of the explicit
statement: a witness among global algebraic points is pushed into the local geometric points,
for *every* embedding `j` of algebraic closures. -/
theorem locallyTrivial_of_restriction (z : Z1 E) (V : Type u) [Field V] [Algebra K V]
    (h : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (cls E z) = 0) :
    locallyTrivial E (coc E z) V := by
  intro j
  obtain ⟨(Q : Affine.Point (E⁄(AlgebraicClosure K))), hQ⟩ := inhom_of_map_eq_zero (Field.absoluteGaloisGroup.map (algebraMap K V)) z h
  obtain ⟨g₀, hg₀K, hg₀⟩ := absoluteGaloisGroup_map_spec (algebraMap K V)
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_of_ringHom (K := K) g₀ j.toRingHom (fun r ↦ by
    rw [hg₀K]
    exact (j.commutes r).trans
      (IsScalarTower.algebraMap_apply K V (AlgebraicClosure V) r))
  let ρ' : Field.absoluteGaloisGroup K := ρ
  refine ⟨Affine.Point.map (W' := E) j
    (Affine.Point.map (W' := E) (ρ'⁻¹).toAlgHom (Q + coc E z ρ')), fun τ σ hτσ ↦ ?_⟩
  have hrs : Field.absoluteGaloisGroup.map (algebraMap K V) τ * ρ' = ρ' * σ := by
    apply AlgEquiv.ext
    intro x
    apply g₀.injective
    show g₀ ((Field.absoluteGaloisGroup.map (algebraMap K V) τ).toAlgHom (ρ x)) = g₀ (ρ (σ.toAlgHom x))
    rw [hg₀, ← hρ, ← hρ]
    exact hτσ x
  have key := crossed_conj (fun a : Field.absoluteGaloisGroup K ↦
      Affine.Point.map (W' := E) a.toAlgHom)
    (fun a b m ↦ (Affine.Point.map_map (W' := E) b.toAlgHom a.toAlgHom m).symm)
    (fun m ↦ Affine.Point.map_id' m)
    (coc E z) (fun a b ↦ inhom_mul z a b)
    (Field.absoluteGaloisGroup.map (algebraMap K V) τ) ρ' σ hrs Q (hQ τ)
  have hcomp : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j :=
    AlgHom.ext fun x ↦ (hτσ x).symm
  have e1 (R : Affine.Point (E⁄(AlgebraicClosure K))) :
      Affine.Point.map (W' := E) j (Affine.Point.map (W' := E) σ.toAlgHom R) =
        Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom
          (Affine.Point.map (W' := E) j R) := by
    rw [Affine.Point.map_map, Affine.Point.map_map, hcomp]
  rw [key, map_sub, e1]

theorem sub_coboundary (z z' : Z1 E) (h : cls E z = cls E z') :
    ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      coc E z σ - coc E z' σ = Affine.Point.map (W' := E) σ.toAlgHom P - P := by
  have h0 : cls E (z - z') = 0 := by rw [cls_sub, h, sub_self]
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h0
  exact ⟨a, fun σ ↦ (inhom_sub z z' σ).symm.trans (ha σ)⟩

theorem π_surjective (x : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E)) :
    ∃ z : Z1 E, cls E z = x :=
  π_one_surjective.{0, u, u} (Affine.galoisRepresentation E) x

variable [NumberField K]

/-- The explicit locally trivial cocycle of a cycle whose class is in the registry group. -/
def toCocycle (z : Z1 E) (hz : cls E z ∈ E.tateShafarevich) :
    locallyTrivialCocycles E := by
  refine ⟨coc E z, fun P ↦ ?_, fun σ τ ↦ inhom_mul z σ τ, fun v ↦ ?_, fun v ↦ ?_⟩
  · have : DiscreteTopology (Affine.galoisRepresentation E).V :=
      ⟨(Affine.galoisRepresentation E).hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
    exact (continuous_inhom z).isOpen_preimage {P} (isOpen_discrete _)
  · exact locallyTrivial_of_restriction E z _ ((mem_tateShafarevich _ _ _ _).mp hz.1 v)
  · exact locallyTrivial_of_restriction E z _ ((mem_tateShafarevich _ _ _ _).mp hz.2 v)

/-- **The comparison map** from the registry Tate–Shafarevich group to the explicit quotient. -/
def shaMap (x : E.tateShafarevich) : sha E :=
  Quot.mk _ (toCocycle E (π_surjective E x.1).choose
    ((π_surjective E x.1).choose_spec.symm ▸ x.2))

theorem shaMap_mk (z : Z1 E) (hz : cls E z ∈ E.tateShafarevich) :
    shaMap E ⟨cls E z, hz⟩ = Quot.mk _ (toCocycle E z hz) :=
  Quot.sound (sub_coboundary E _ _ (π_surjective E (cls E z)).choose_spec)

/-- **Injectivity.** If two registry classes have explicit cocycles differing by a global
coboundary `σ P - P`, they are equal in continuous cohomology. -/
theorem shaMap_injective : Function.Injective (shaMap E) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  obtain ⟨z, rfl⟩ := π_surjective E x
  obtain ⟨z', rfl⟩ := π_surjective E y
  rw [shaMap_mk, shaMap_mk] at h
  obtain ⟨P, hP⟩ := (sha_eq_iff _ _).mp h
  apply Subtype.ext
  have h0 : cls E (z - z') = 0 :=
    π_eq_zero_of_inhom _ P (fun σ ↦ (inhom_sub z z' σ).trans (hP σ))
  rw [cls_sub] at h0
  exact sub_eq_zero.mp h0

theorem shaMap_zero : shaMap E 0 = shaZero E := by
  have h1 : (0 : E.tateShafarevich) =
      ⟨cls E 0, by rw [cls_zero]; exact zero_mem _⟩ := Subtype.ext (cls_zero E).symm
  rw [h1, shaMap_mk]
  exact congrArg (Quot.mk _) (Subtype.ext (funext fun σ ↦ inhom_zero σ))

theorem shaMap_nsmul (n : ℕ) (x : E.tateShafarevich) :
    shaMap E (n • x) = shaMultiple n (shaMap E x) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨z, rfl⟩ := π_surjective E x
  have h1 : n • (⟨cls E z, hx⟩ : E.tateShafarevich) =
      ⟨cls E (n • z), by rw [cls_nsmul]; exact nsmul_mem hx n⟩ :=
    Subtype.ext (cls_nsmul E n z).symm
  rw [h1, shaMap_mk, shaMap_mk]
  exact congrArg (Quot.mk _) (Subtype.ext (funext fun σ ↦ inhom_nsmul n z σ))

end

end BSDResearch.ShaBridge

end
/- ===== end ShaBridge.lean ===== -/

namespace BSDQuarticIsogeny

open WeierstrassCurve BSDResearch
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section

variable {F Ω : Type*} [Field F] [Field Ω]

/-- Translation by the rational two-torsion point on y²=x³+b x. -/
theorem translate_zero_coords (W : Affine F) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)
    (h₃ : W.a₃ = 0) (h₆ : W.a₆ = 0) {x y x' y' : F} (hx : x ≠ 0)
    {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'} {hT : W.Nonsingular 0 0}
    (he : Affine.Point.some x' y' h' = Affine.Point.some x y h + Affine.Point.some 0 0 hT) :
    x' = W.a₄ / x ∧ y' = -(W.a₄*y) / x^2 := by
  have hy := (Affine.equation_iff x y).mp ((Affine.nonsingular_iff x y).mp h).1
  simp only [h₁, h₂, h₃, h₆, zero_mul, add_zero] at hy
  rw [Affine.Point.add_of_X_ne hx] at he
  obtain ⟨hx', hy'⟩ := Affine.Point.some.inj he
  have hs : W.slope x 0 y 0 = y/x := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : W.addX x 0 (W.slope x 0 y 0) = W.a₄ / x := by
    simp [Affine.addX, hs, h₁, h₂]
    field_simp
    linear_combination hy
  refine ⟨hx'.trans hX, hy'.trans ?_⟩
  simp [Affine.addY, Affine.negAddY, Affine.negY, hs, h₁, h₂, h₃]
  field_simp
  linear_combination -y*hy

variable [Algebra F Ω] [IsGalois F Ω]

/-- A half-point which translates by (0,0) under the negative character
produces actual ground-field coordinates on the dual quartic. -/
theorem dual_affine_quartic (b d : F) {t x y : Ω}
    (hb : b ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0) (ht₂ : t ^ 2 = algebraMap F Ω d)
    (hy : y ^ 2 = x ^ 3 + algebraMap F Ω b * x)
    (horbit : ∀ σ : Ω ≃ₐ[F] Ω,
      (σ t = t ∧ σ x = x ∧ σ y = y) ∨
      (σ t = -t ∧ σ x = algebraMap F Ω b / x ∧ σ y = -(algebraMap F Ω b * y) / x ^ 2)) :
    ∃ u w : F, d * w ^ 2 = d ^ 2 * u ^ 4 - 4 * b := by
  have hB : algebraMap F Ω b ≠ 0 := (map_ne_zero _).mpr hb
  obtain ⟨u, hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (y / (x * t))).mpr (by
    intro σ
    rcases horbit σ with ⟨ht', hx', hy'⟩ | ⟨ht', hx', hy'⟩
    · simp [ht', hx', hy']
    · simp [ht', hx', hy']
      field_simp)
  obtain ⟨w, hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed ((x - algebraMap F Ω b / x) / t)).mpr (by
    intro σ
    rcases horbit σ with ⟨ht', hx', -⟩ | ⟨ht', hx', -⟩
    · simp [ht', hx']
    · simp [ht', hx']
      field_simp
      ring)
  refine ⟨u, w, (algebraMap F Ω).injective ?_⟩
  simp only [map_sub, map_mul, map_pow, map_ofNat, hu, hw, ← ht₂]
  field_simp
  linear_combination (norm := ring) -(y^2 + x^3 + algebraMap F Ω b * x) * hy

/-- A square class has a nontrivial quartic point at infinity (v=0). -/
private theorem quartic_of_fixed (b d : F) {t : Ω} (ht₂ : t^2 = algebraMap F Ω d)
    (h : ∀ σ : Ω ≃ₐ[F] Ω, σ t = t) :
    ∃ u v w : F, (u ≠ 0 ∨ v ≠ 0) ∧ d*w^2 = d^2*u^4 - 4*b*v^4 := by
  obtain ⟨w, hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed t).mpr h
  have hs : w^2 = d := (algebraMap F Ω).injective (by rw [map_pow, hw, ht₂])
  exact ⟨1, 0, w, Or.inl one_ne_zero, by simp [hs, pow_two]⟩

variable {K : Type*} [Field K] [Algebra K F] [Algebra K Ω] [IsScalarTower K F Ω]

/-- A geometric point with a given Galois translation law over F produces
a genuine point on the quartic over F, including the exceptional points. -/
theorem dual_point_quartic (E : Affine K) (b d : F)
    (h₁ : (E⁄Ω).a₁ = 0) (h₂ : (E⁄Ω).a₂ = 0) (h₃ : (E⁄Ω).a₃ = 0)
    (h₄ : (E⁄Ω).a₄ = algebraMap F Ω b) (h₆ : (E⁄Ω).a₆ = 0)
    (hb : b ≠ 0) {t : Ω} (ht : t ≠ 0) (ht₂ : t^2 = algebraMap F Ω d)
    (Q : Affine.Point (E⁄Ω)) {hT : (E⁄Ω).toAffine.Nonsingular 0 0}
    (hQ : ∀ σ : Ω ≃ₐ[F] Ω,
      (σ t = t ∧ Affine.Point.map (W' := E) (σ.restrictScalars K).toAlgHom Q = Q) ∨
      (σ t = -t ∧ Affine.Point.map (W' := E) (σ.restrictScalars K).toAlgHom Q =
        Q + Affine.Point.some 0 0 hT)) :
    ∃ u v w : F, (u ≠ 0 ∨ v ≠ 0) ∧ d*w^2 = d^2*u^4 - 4*b*v^4 := by
  have hf (h : ∀ σ : Ω ≃ₐ[F] Ω, Affine.Point.map (W' := E) (σ.restrictScalars K).toAlgHom Q = Q) :
      ∀ σ : Ω ≃ₐ[F] Ω, σ t = t := by
    intro σ
    rcases hQ σ with ⟨hs, -⟩ | ⟨-, he⟩
    · exact hs
    · rw [h σ] at he
      exact False.elim (Affine.Point.some_ne_zero hT (add_eq_left.mp he.symm))
  cases Q with
  | zero => exact quartic_of_fixed b d ht₂ (hf (fun _ ↦ map_zero _))
  | some x y h =>
    have heq := (Affine.equation_iff x y).mp ((Affine.nonsingular_iff x y).mp h).1
    simp only [h₁, h₂, h₃, h₄, h₆, zero_mul, add_zero] at heq
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := by simpa using heq
      subst y
      apply quartic_of_fixed b d ht₂ (hf ?_)
      intro σ
      simp [Affine.Point.map_some]
    obtain ⟨u, w, hw⟩ := dual_affine_quartic b d hb ht hx ht₂ heq (by
      intro σ
      rcases hQ σ with ⟨hs, hp⟩ | ⟨hs, hp⟩
      · exact Or.inl ⟨hs, Affine.Point.some.inj hp⟩
      · have hh := translate_zero_coords (E⁄Ω) h₁ h₂ h₃ h₆ hx hp
        rw [h₄] at hh
        exact Or.inr ⟨hs, hh⟩)
    exact ⟨u, 1, w, Or.inr one_ne_zero, by simpa using hw⟩

section Local

variable {K V : Type*} [Field K] [NumberField K] [Field V] [Algebra K V]

/-- The dual quartic necessarily has a point over any completion where the
geometric cocycle becomes principal. The sign character is the one defined
by the cocycle's actual values in the line generated by (0,0). -/
theorem dual_of_local_trivial (E : Affine K) (b d : K)
    (h₁ : E.a₁ = 0) (h₂ : E.a₂ = 0) (h₃ : E.a₃ = 0) (h₄ : E.a₄ = b) (h₆ : E.a₆ = 0)
    (hb : b ≠ 0) {t : AlgebraicClosure K} (ht : t ≠ 0) (ht₂ : t^2 = algebraMap K _ d)
    (c : locallyTrivialCocycles E) (hl : locallyTrivial E c.val V)
    {hT : (E⁄(AlgebraicClosure K)).toAffine.Nonsingular 0 0}
    (hchar : ∀ σ : Field.absoluteGaloisGroup K,
      (σ.toAlgHom t = t ∧ c.val σ = 0) ∨
      (σ.toAlgHom t = -t ∧ c.val σ = Affine.Point.some 0 0 hT)) :
    ∃ u v w : V, (u ≠ 0 ∨ v ≠ 0) ∧ algebraMap K V d * w^2 =
      (algebraMap K V d)^2 * u^4 - 4 * algebraMap K V b * v^4 := by
  let : CharZero V := charZero_of_injective_algebraMap (algebraMap K V).injective
  let : IsGalois V (AlgebraicClosure V) := IsGalois.mk
  let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  obtain ⟨Q, hQ⟩ := hl j
  have compat (τ : Field.absoluteGaloisGroup V) :
      ∃ σ : Field.absoluteGaloisGroup K, ∀ a, τ.toAlgHom (j a) = j (σ.toAlgHom a) := by
    let : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := j.toRingHom.toAlgebra
    let : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure V) :=
      IsScalarTower.of_algebraMap_eq fun a ↦ (j.commutes a).symm
    exact ⟨(τ.restrictScalars K).restrictNormal (AlgebraicClosure K),
      fun a ↦ ((τ.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) a).symm⟩
  have hTV : (E⁄(AlgebraicClosure V)).toAffine.Nonsingular 0 0 := by
    simpa using (E.baseChange_nonsingular j.injective 0 0).mpr hT
  apply dual_point_quartic E (algebraMap K V b) (algebraMap K V d)
    (by simp [baseChange, h₁]) (by simp [baseChange, h₂]) (by simp [baseChange, h₃])
    (by simpa [baseChange, h₄] using IsScalarTower.algebraMap_apply K V (AlgebraicClosure V) b) (by simp [baseChange, h₆]) ((map_ne_zero _).mpr hb)
    ((map_ne_zero _).mpr ht : j t ≠ 0)
    (by rw [← map_pow, ht₂, j.commutes, ← IsScalarTower.algebraMap_apply]) Q (hT := hTV)
  intro τ
  obtain ⟨σ,hσ⟩ := compat τ
  have hh := hQ τ σ hσ
  rcases hchar σ with ⟨hs, h⟩ | ⟨hs, h⟩
  · rw [h, map_zero] at hh
    exact Or.inl ⟨(hσ t).trans (congrArg j hs), sub_eq_zero.mp hh.symm⟩
  · rw [h, Affine.Point.map_some] at hh
    have hbase : Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom Q - Q =
        Affine.Point.some 0 0 hTV := by simpa using hh.symm
    exact Or.inr ⟨(hσ t).trans ((congrArg j hs).trans (map_neg j t)), by rw [add_comm]; exact eq_add_of_sub_eq hbase⟩

end Local

section Global

variable {K : Type*} [Field K] [NumberField K]

/-- An open binary character of the absolute Galois group is represented
by a nonzero quadratic radical, including the trivial character. The
nontrivial case uses x−σx in its quadratic fixed field, as in the
descent-radical proof by @carterleffen. -/
theorem radical_of_binary_kernel (H : Subgroup (Gal(AlgebraicClosure K/K)))
    (ho : IsOpen (H : Set (Gal(AlgebraicClosure K/K))))
    (hm : ∀ a b, a*b ∈ H ↔ (a ∈ H ↔ b ∈ H)) :
    ∃ (d : K) (t : AlgebraicClosure K), t ≠ 0 ∧ t^2 = algebraMap K _ d ∧
      ∀ σ : Gal(AlgebraicClosure K/K), (σ ∈ H ∧ σ t = t) ∨ (σ ∉ H ∧ σ t = -t) := by
  let : IsGalois K (AlgebraicClosure K) := IsGalois.mk
  by_cases hall : ∀ σ, σ ∈ H
  · exact ⟨1, 1, one_ne_zero, by simp, fun σ ↦ Or.inl ⟨hall σ, map_one _⟩⟩
  push Not at hall
  obtain ⟨s, hs⟩ := hall
  have he : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H, H.isClosed_of_isOpen ho⟩ : ClosedSubgroup _)
  have hs' : s ∉ (IntermediateField.fixedField H).fixingSubgroup := by rwa [he]
  rw [IntermediateField.mem_fixingSubgroup_iff] at hs'
  push Not at hs'
  obtain ⟨x, hx, hmove⟩ := hs'
  rw [IntermediateField.mem_fixedField_iff] at hx
  let t := x - s x
  have ht : t ≠ 0 := sub_ne_zero.mpr hmove.symm
  have hfix (τ : Gal(AlgebraicClosure K/K)) (hτ : τ ∈ H) : τ t = t := by
    have hconj : s⁻¹ * τ * s ∈ H := by simp [hm, hτ, hs]
    have hxs : τ (s x) = s x := by simpa [mul_assoc] using congrArg s (hx _ hconj)
    simp [t, hx τ hτ, hxs]
  have hflip : s t = -t := by
    have hss := hx (s*s) ((hm s s).mpr Iff.rfl)
    change s (s x) = x at hss
    simp [t, hss]
  have hchar (τ : Gal(AlgebraicClosure K/K)) : (τ ∈ H ∧ τ t = t) ∨ (τ ∉ H ∧ τ t = -t) := by
    by_cases hτ : τ ∈ H
    · exact Or.inl ⟨hτ, hfix τ hτ⟩
    · have hc : s⁻¹ * τ ∈ H := by simp [hm, hs, hτ]
      exact Or.inr ⟨hτ, by simpa [hflip] using congrArg s (hfix _ hc)⟩
  obtain ⟨d, hd⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (t^2)).mpr (by
    intro τ
    rcases hchar τ with ⟨-, hh⟩ | ⟨-, hh⟩ <;> simp [hh])
  exact ⟨d, t, ht, hd.symm, hchar⟩

/-- A two-torsion cocycle valued in the rational line {0,(0,0)} has
a single global square class with precisely the prescribed signs. -/
theorem radical_of_line (E : Affine K) (c : locallyTrivialCocycles E)
    {hT : (E⁄(AlgebraicClosure K)).toAffine.Nonsingular 0 0}
    (h2 : 2 • Affine.Point.some 0 0 hT = 0)
    (hline : ∀ σ, c.val σ = 0 ∨ c.val σ = Affine.Point.some 0 0 hT) :
    ∃ (d : K) (t : AlgebraicClosure K), t ≠ 0 ∧ t^2 = algebraMap K _ d ∧
      ∀ σ : Field.absoluteGaloisGroup K, (σ.toAlgHom t = t ∧ c.val σ = 0) ∨
        (σ.toAlgHom t = -t ∧ c.val σ = Affine.Point.some 0 0 hT) := by
  let T := Affine.Point.some 0 0 hT
  have hT0 : T ≠ 0 := Affine.Point.some_ne_zero hT
  have hTT : T+T=0 := (two_nsmul T).symm.trans h2
  have hmul (σ τ : Gal(AlgebraicClosure K/K)) : c.val (σ*τ) = c.val σ + c.val τ := by
    refine (c.property.2.1 σ τ).trans ?_
    rcases hline τ with h | h <;> simp [h, Affine.Point.map_some]
  have h1 : c.val (1 : Gal(AlgebraicClosure K/K)) = 0 := by simpa using hmul 1 1
  let H : Subgroup (Gal(AlgebraicClosure K/K)) := {
    carrier := {σ | c.val σ = 0}
    one_mem' := h1
    mul_mem' := fun ha hb ↦ (hmul _ _).trans (by rw [ha, hb, add_zero])
    inv_mem' := fun {a} ha ↦ by
      change c.val a = 0 at ha
      change c.val a⁻¹ = 0
      have he := hmul a⁻¹ a
      rw [inv_mul_cancel, h1, ha, add_zero] at he
      exact he.symm }
  have hm (a b : Gal(AlgebraicClosure K/K)) : a*b ∈ H ↔ (a ∈ H ↔ b ∈ H) := by
    change c.val (a*b) = 0 ↔ (c.val a = 0 ↔ c.val b = 0)
    rw [hmul a b]
    rcases hline a with h | h <;> rcases hline b with h' | h' <;>
      simp only [h, h', ← show T = Affine.Point.some 0 0 hT from rfl, hT0, hTT, add_zero, zero_add,
        iff_self, not_true_eq_false, false_iff, true_iff]
  obtain ⟨d,t,ht,hd,hc⟩ := radical_of_binary_kernel H (c.property.1 0) hm
  refine ⟨d,t,ht,hd,fun σ ↦ ?_⟩
  rcases hc σ with ⟨h,hi⟩ | ⟨h,hi⟩
  · exact Or.inl ⟨hi,h⟩
  · exact Or.inr ⟨hi,(hline σ).resolve_left h⟩

open NumberField IsDedekindDomain

/-- A local point of the quartic with square class d; the pair (u,v)
must be nonzero. -/
def dualQuarticPoint (b d : K) (V : Type*) [Field V] [Algebra K V] : Prop :=
  ∃ u v w : V, (u ≠ 0 ∨ v ≠ 0) ∧ algebraMap K V d * w^2 =
    (algebraMap K V d)^2 * u^4 - 4 * algebraMap K V b * v^4

end Global
end
end BSDQuarticIsogeny

namespace BSDQuarticSupport

/-- A nontrivial point on the weighted-projective quartic. -/
def Soluble {F : Type*} [Field F] (d b : F) : Prop :=
  ∃ u v w : F, (u ≠ 0 ∨ v ≠ 0) ∧ d * w ^ 2 = d ^ 2 * u ^ 4 + b * v ^ 4

end BSDQuarticSupport

namespace BSDQuarticSupport

open NumberField IsDedekindDomain

theorem map_soluble {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {d b : K} (h : Soluble d b) : Soluble (f d) (f b) := by
  obtain ⟨u,v,w,huv,he⟩ := h
  refine ⟨f u, f v, f w, huv.imp (map_ne_zero f).mpr (map_ne_zero f).mpr, ?_⟩
  simpa using congrArg f he

theorem finite_places {d b : ℚ}
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Soluble (algebraMap ℚ (v.adicCompletion ℚ) d) (algebraMap ℚ (v.adicCompletion ℚ) b))
    (l : ℕ) [hl : Fact l.Prime] : Soluble (d : ℚ_[l]) (b : ℚ_[l]) := by
  let p : Nat.Primes := ⟨l, hl.out⟩
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
  let e := (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm
  have hp := map_soluble e.toAlgEquiv.toRingEquiv.toRingHom (h v)
  change Soluble (e (algebraMap ℚ _ d)) (e (algebraMap ℚ _ b)) at hp
  exact (congrArg₂ Soluble (e.commutes d) (e.commutes b)).mp hp

theorem real_place {d b : ℚ}
    (h : ∀ v : InfinitePlace ℚ,
      Soluble (algebraMap ℚ v.Completion d) (algebraMap ℚ v.Completion b)) :
    Soluble (d : ℝ) (b : ℝ) := by
  let e := InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
  have hp := map_soluble e (h Rat.infinitePlace)
  simpa using hp

end BSDQuarticSupport
end

/- QuarticKernel.lean -/
section
/- Uses @carterleffen's degree-one Sha API and @Cameron-Lyons's coefficient map.
A registered class killed by a geometric quotient has a locally trivial
representative valued pointwise in its actual geometric kernel. -/
namespace BSDQuarticKernel
open WeierstrassCurve CategoryTheory TopRep ContinuousCohomology
open BSDResearch BSDResearch.ShaBridge ShaCoefficientMap
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section

universe u
variable {K : Type u} [Field K] [NumberField K] {E F : Affine K}

theorem coc_map (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (z : Z1 E) (σ : Field.absoluteGaloisGroup K) :
    coc F (cocyclesMap (ContinuousMonoidHom.id _) f 1 z) σ = f.hom (coc E z σ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap (ContinuousMonoidHom.id _) f) 1) z
  change ((homogeneousCochains F.galoisRepresentation).iCycles 1
    (cocyclesMap (ContinuousMonoidHom.id _) f 1 z)).1 1 σ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  rfl

theorem kernel_representative (f : GeometricPoints E →+ GeometricPoints F)
    (hf : ∀ (σ : Field.absoluteGaloisGroup K) P, f (Affine.Point.map (W' := E) σ.toAlgHom P) =
      Affine.Point.map (W' := F) σ.toAlgHom (f P)) (hs : Function.Surjective f)
    (x : E.tateShafarevich) (hx : ShaCoefficientMap.shaMap (pointMap f hf) x = 0) :
    ∃ c : locallyTrivialCocycles E, BSDResearch.ShaBridge.shaMap E x = Quot.mk _ c ∧
      ∀ σ, f (c.val σ) = 0 := by
  obtain ⟨a, ha⟩ := x
  obtain ⟨z, rfl⟩ := π_surjective E a
  let φ := pointMap f hf
  let w : Z1 F := cocyclesMap (ContinuousMonoidHom.id _) φ 1 z
  have hw : cls F w = 0 := by
    have h := ConcreteCategory.congr_hom (π_map (ContinuousMonoidHom.id _) φ 1) z
    exact h.symm.trans (congrArg Subtype.val hx)
  obtain ⟨P, hP⟩ := inhom_of_π_eq_zero w hw
  obtain ⟨Q,rfl⟩ := hs P
  let c := toCocycle E z ha
  refine ⟨shiftCocycle c Q, (shaMap_mk E z ha).trans (Quot.sound ?_), fun σ ↦ ?_⟩
  · refine ⟨Q,fun σ ↦ ?_⟩
    change c.val σ - (c.val σ - _) = _
    abel
  · change f (coc E z σ - (Affine.Point.map (W' := E) σ.toAlgHom Q - Q)) = 0
    rw [map_sub, map_sub, hf, sub_eq_zero]
    exact (coc_map φ z σ).symm.trans (hP σ)

end
end BSDQuarticKernel
end

/- QuarticKernelPrincipal.lean -/
section
/- A rational point of a dual quartic explicitly trivializes the associated
line-valued cocycle. The quartic-to-cocycle translation uses
@kaleidoKurt's translate_zero_coords. -/
namespace BSDQuarticKernel
open WeierstrassCurve BSDResearch BSDResearch.ShaBridge
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem add_zero_point {Ω : Type*} [Field Ω] {W : Affine Ω}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₆ : W.a₆ = 0)
    {x y x' y' : Ω} (hx : x ≠ 0)
    {hQ : W.Nonsingular x y} {hR : W.Nonsingular x' y'} {hT : W.Nonsingular 0 0}
    (hx' : x' = W.a₄/x) (hy' : y' = -(W.a₄*y)/x^2) :
    Affine.Point.some x' y' hR = Affine.Point.some x y hQ + Affine.Point.some 0 0 hT := by
  have h := Affine.Point.add_of_X_ne (h₁:=hQ) (h₂:=hT) hx
  obtain ⟨hu,hv⟩ := BSDQuarticIsogeny.translate_zero_coords W h₁ h₂ h₃ h₆ hx h.symm
  rw [h]
  simp only [Affine.Point.some.injEq]
  exact ⟨hx'.trans hu.symm,hy'.trans hv.symm⟩

theorem principal_of_quartic (E : Affine K) [E.IsElliptic] (b d : K)
    (h₁ : E.a₁ = 0) (h₂ : E.a₂ = 0) (h₃ : E.a₃ = 0) (h₄ : E.a₄ = b) (h₆ : E.a₆ = 0)
    (hb : b ≠ 0) {t : AlgebraicClosure K} (ht : t ≠ 0) (ht₂ : t^2 = algebraMap K _ d)
    (c : locallyTrivialCocycles E) {hT : (E⁄(AlgebraicClosure K)).toAffine.Nonsingular 0 0}
    (hc : ∀ σ : Field.absoluteGaloisGroup K,
      (σ.toAlgHom t = t ∧ c.val σ = 0) ∨ (σ.toAlgHom t = -t ∧ c.val σ = Affine.Point.some 0 0 hT))
    (hp : ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧ d*w^2 = d^2*u^4 - 4*b*v^4) :
    ∃ Q : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ, c.val σ = Affine.Point.map (W' := E) σ.toAlgHom Q - Q := by
  obtain ⟨u,v,w,hn,hw⟩ := hp
  let i := algebraMap K (AlgebraicClosure K)
  have hd : d ≠ 0 := fun h ↦ pow_ne_zero 2 ht (ht₂.trans (by rw [h,map_zero]))
  by_cases hv : v = 0
  · subst v
    have hu := hn.resolve_right (not_not_intro rfl)
    have he : (i w)^2 = (t*i u^2)^2 := by
      have he : w^2 = d*u^4 := by
        apply mul_left_cancel₀ hd
        simpa [pow_two, mul_assoc] using hw
      rw [← map_pow,he,map_mul,map_pow,mul_pow,ht₂]
      ring
    have fix (σ : Field.absoluteGaloisGroup K) : σ.toAlgHom t = t := by
      have hui : i u ≠ 0 := (map_ne_zero _).mpr hu
      apply mul_right_cancel₀ (pow_ne_zero 2 hui)
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
      · calc
          _ = σ.toAlgHom (t*i u^2) := by simp [i,AlgHom.commutes]
          _ = σ.toAlgHom (i w) := (congrArg σ.toAlgHom h).symm
          _ = i w := σ.toAlgHom.commutes w
          _ = _ := h
      · have e := congrArg σ.toAlgHom h
        have n : -(σ.toAlgHom t * i u ^ 2) = -(t * i u ^ 2) := by
          calc
            _ = σ.toAlgHom (-(t*i u^2)) := by simp [i,AlgHom.commutes]
            _ = σ.toAlgHom (i w) := (congrArg σ.toAlgHom h).symm
            _ = i w := σ.toAlgHom.commutes w
            _ = _ := h
        exact neg_injective n
    refine ⟨0,fun σ ↦ ?_⟩
    rw [map_zero, sub_zero]
    rcases hc σ with ⟨-,hz⟩ | ⟨hs,-⟩
    · exact hz
    · exact False.elim (ht (by have := (fix σ).symm.trans hs; linear_combination this / 2))
  · let s := t*i u/i v
    let r := t*i w/i v^2
    let x := (s^2+r)/2
    let x' := (s^2-r)/2
    have hvi : i v ≠ 0 := (map_ne_zero _).mpr hv
    have hb' : i b ≠ 0 := (map_ne_zero _).mpr hb
    have hsr : s^4-r^2 = 4*i b := by
      have e := congrArg i hw
      simp only [map_mul, map_pow, map_sub, map_ofNat] at e
      change t^2 = i d at ht₂
      dsimp [s,r]
      field_simp [hvi]
      rw [ht₂]
      linear_combination -e
    have hprod : x*x' = i b := by dsimp [x,x']; linear_combination hsr/4
    have hx : x ≠ 0 := fun h ↦ hb' (by rw [← hprod,h,zero_mul])
    have hx' : x' = i b/x := (eq_div_iff hx).mpr ((mul_comm _ _).trans hprod)
    have he : (s*x)^2=x^3+i b*x := by
      rw [← hprod]
      dsimp [x,x']; ring
    have hQ : (E⁄(AlgebraicClosure K)).toAffine.Nonsingular x (s*x) := by
      apply Affine.equation_iff_nonsingular.mp
      apply (Affine.equation_iff _ _).mpr
      simpa [baseChange, h₁, h₂, h₃, h₄, h₆, i] using he
    let Q : Affine.Point (E⁄(AlgebraicClosure K)) := .some x (s*x) hQ
    refine ⟨Q,fun σ ↦ ?_⟩
    rcases hc σ with ⟨hs,hc⟩ | ⟨hs,hc⟩
    · rw [hc, eq_comm, sub_eq_zero]
      have ss : σ.toAlgHom s = s := by simp [s, i, hs, AlgHom.commutes]
      have rr : σ.toAlgHom r = r := by simp [r, i, hs, AlgHom.commutes]
      have xx : σ.toAlgHom x = x := by simp [x,ss,rr,map_ofNat]
      simp [Q, Affine.Point.map_some, xx, ss]
    · rw [hc, eq_comm, sub_eq_iff_eq_add, add_comm]
      have ss : σ.toAlgHom s = -s := by simp [s, i, hs, AlgHom.commutes,neg_div]
      have rr : σ.toAlgHom r = -r := by simp [r, i, hs, AlgHom.commutes,neg_div]
      have xx : σ.toAlgHom x = x' := by simp [x,x',ss,rr,sub_eq_add_neg,map_ofNat]
      apply add_zero_point (by simp [baseChange,h₁]) (by simp [baseChange,h₂])
        (by simp [baseChange,h₃]) (by simp [baseChange,h₆]) hx
      · simpa [baseChange,h₄,i] using xx.trans hx'
      · change σ.toAlgHom (s*x) = _
        rw [map_mul,ss,xx,hx']
        simp only [baseChange, WeierstrassCurve.map, h₄]
        change -s*(i b/x) = -(i b*(s*x))/x^2
        field_simp
end
end BSDQuarticKernel
end

/- QuarticKernelPresentation.lean -/
section
/- The classical two-isogeny kernel presentation in the registered Sha group.
Uses the local quartic and binary radical lemmas in @kaleidoKurt's descent. -/
namespace BSDQuarticKernel
open WeierstrassCurve BSDResearch BSDResearch.ShaBridge ShaCoefficientMap
open BSDQuarticIsogeny NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {E F : Affine K} [E.IsElliptic]

theorem quartic_kernel_presentation (b : K)
    (h₁ : E.a₁ = 0) (h₂ : E.a₂ = 0) (h₃ : E.a₃ = 0) (h₄ : E.a₄ = b) (h₆ : E.a₆ = 0)
    (hb : b ≠ 0) {hT : (E⁄(AlgebraicClosure K)).toAffine.Nonsingular 0 0}
    (f : GeometricPoints E →+ GeometricPoints F)
    (hf : ∀ (σ : Field.absoluteGaloisGroup K) P, f (Affine.Point.map (W' := E) σ.toAlgHom P) =
      Affine.Point.map (W' := F) σ.toAlgHom (f P)) (hs : Function.Surjective f)
    (hk : ∀ P, f P = 0 → P = 0 ∨ P = Affine.Point.some 0 0 hT)
    (x : E.tateShafarevich) (hx : ShaCoefficientMap.shaMap (pointMap f hf) x = 0) :
    ∃ d : K, d ≠ 0 ∧ (∀ v : InfinitePlace K, dualQuarticPoint b d v.Completion) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), dualQuarticPoint b d (v.adicCompletion K)) ∧
      (dualQuarticPoint b d K → x=0) := by
  obtain ⟨c,eqc,hker⟩ := kernel_representative f hf hs x hx
  have h2 : 2 • Affine.Point.some 0 0 hT = 0 := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_eq (by simp [Affine.negY,baseChange,h₃])]
  obtain ⟨d,t,ht,hd,hsign⟩ := radical_of_line E c h2 (fun σ ↦ hk _ (hker σ))
  have hd0 : d ≠ 0 := fun h ↦ pow_ne_zero 2 ht (hd.trans (by rw [h,map_zero]))
  refine ⟨d,hd0,fun v ↦ dual_of_local_trivial E b d h₁ h₂ h₃ h₄ h₆ hb ht hd c
    (c.property.2.2.1 v) hsign, fun v ↦ dual_of_local_trivial E b d h₁ h₂ h₃ h₄ h₆ hb ht hd c
      (c.property.2.2.2 v) hsign,fun hp ↦ ?_⟩
  obtain ⟨Q,hQ⟩ := principal_of_quartic E b d h₁ h₂ h₃ h₄ h₆ hb ht hd c hsign
    (by simpa [dualQuarticPoint] using hp)
  apply shaMap_injective E
  rw [eqc,shaMap_zero]
  apply Quot.sound
  exact ⟨Q,fun σ ↦ by simpa [zeroCocycle] using hQ σ⟩

end
end BSDQuarticKernel
end

/- QuarticModels.lean -/
section
namespace BSDQuarticModels
open BSDQuarticIsogeny BSDQuarticSupport NumberField IsDedekindDomain

def point (F : Type*) [Field F] [CharZero F] (b d : ℚ) : Prop :=
  ∃ u v w : F, (u ≠ 0 ∨ v ≠ 0) ∧ w^2 = (d:F)*u^4 + ((b:F)/(d:F))*v^4

theorem soluble_iff_point {F : Type*} [Field F] [CharZero F] (b d : ℚ) (hd : d ≠ 0) :
    Soluble (d : F) (b : F) ↔ point F b d := by
  have hn : (d:F) ≠ 0 := Rat.cast_ne_zero.mpr hd
  constructor
  · rintro ⟨u,v,w,hnz,h⟩
    refine ⟨u,v,w,hnz,?_⟩
    field_simp [hn]
    linear_combination h
  · rintro ⟨u,v,w,hnz,h⟩
    refine ⟨u,v,w,hnz,?_⟩
    field_simp [hn] at h
    linear_combination h

theorem quartic_soluble {F : Type*} [Field F] [Algebra ℚ F] {b d : ℚ} :
    dualQuarticPoint b d F ↔ Soluble (algebraMap ℚ F d) (algebraMap ℚ F (-4*b)) := by
  simp only [dualQuarticPoint, Soluble, map_mul, map_neg, map_ofNat, sub_eq_add_neg]
  ring_nf

/-- Fourth-power rescaling identifies the reverse dual covering at 16b with b. -/
theorem scale_sixteen {F : Type*} [Field F] [CharZero F] (b d : ℚ) :
    point F (16*b) d ↔ point F b d := by
  constructor
  · rintro ⟨u,v,w,hn,h⟩
    refine ⟨u,2*v,w,hn.imp_right (mul_ne_zero (by norm_num)),?_⟩
    rw [h, Rat.cast_mul, Rat.cast_ofNat]
    ring
  · rintro ⟨u,v,w,hn,h⟩
    refine ⟨u,v/2,w,hn.imp_right (fun hv ↦ div_ne_zero hv (by norm_num)),?_⟩
    rw [h, Rat.cast_mul, Rat.cast_ofNat]
    ring

def presented {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (b : ℚ) :=
  ∀ z, f z = 0 → ∃ d : ℚ, d ≠ 0 ∧ point ℝ b d ∧
    (∀ l : ℕ, ∀ [Fact l.Prime], point ℚ_[l] b d) ∧ (point ℚ b d → z=0)

theorem presented_sixteen {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (b : ℚ)
    (h : presented f (16*b)) : presented f b := by
  intro z hz
  obtain ⟨d,hd,hr,hp,hz'⟩ := h z hz
  exact ⟨d,hd,(scale_sixteen b d).mp hr,fun l _ ↦ (scale_sixteen b d).mp (hp l),
    fun hw ↦ hz' ((scale_sixteen b d).mpr hw)⟩

end BSDQuarticModels
end

/- QuarticVariableSupport.lean -/
section
/- Point variable changes from the merged Mordell-Weil proof by @nijv, adapted from Michael Stoll and coauthors (Apache-2.0, EllipticCurves 2164fb57f067b75cd515029cddb2be50fd059983). The Sha coefficient API comes from Cameron-Lyons's ShortIsogenyOnSha, #507799, commit 0ab1c525e3b308cda84789b3a7cab800704b164d, including its credited contributors. -/
section M4



section



namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)



lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field


lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field


lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h



namespace Point

variable [W.IsElliptic]


def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]


def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl


def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]


def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }

lemma equivVariableChange_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    equivVariableChange W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

end Point

end WeierstrassCurve.Affine

end
end M4
namespace BSDShaModelChange

open WeierstrassCurve CategoryTheory ShaCoefficientMap
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [NumberField K] (E : Affine K) [E.IsElliptic]
  (v : VariableChange K)

local instance : (E⁄(AlgebraicClosure K)).IsElliptic :=
  inferInstanceAs (E.map (algebraMap K (AlgebraicClosure K))).IsElliptic

def geoChange : GeometricPoints (v • E) ≃+ GeometricPoints E :=
  (Affine.Point.equivOfEq (E.map_variableChange v (algebraMap K (AlgebraicClosure K))).symm).trans
    (Affine.Point.equivVariableChange (E⁄(AlgebraicClosure K)) (v.map (algebraMap K _)))

theorem geoChange_gal (σ : Field.absoluteGaloisGroup K) (P : GeometricPoints (v • E)) :
    geoChange E v (Affine.Point.map (W' := v • E) σ.toAlgHom P) =
      Affine.Point.map (W' := E) σ.toAlgHom (geoChange E v P) := by
  cases P with
  | zero => simp only [← Affine.Point.zero_def, map_zero]
  | some x y hx =>
    unfold geoChange
    rw [Affine.Point.map_some]
    repeat' erw [AddEquiv.trans_apply]
    repeat' erw [Affine.Point.equivOfEq_some]
    repeat' erw [Affine.Point.equivVariableChange_some]
    erw [Affine.Point.map_some]
    apply Affine.Point.some_eq_some (E⁄(AlgebraicClosure K))
    all_goals simp [VariableChange.map, Units.coe_map, AlgHom.commutes]

variable {E} {F : Affine K}

omit [E.IsElliptic] in
def shaEquivOfPoints (e : GeometricPoints E ≃+ GeometricPoints F)
    (h : ∀ (σ : Field.absoluteGaloisGroup K) P,
      e (Affine.Point.map (W' := E) σ.toAlgHom P) =
      Affine.Point.map (W' := F) σ.toAlgHom (e P)) :
    E.tateShafarevich ≃+ F.tateShafarevich := by
  have hi (σ : Field.absoluteGaloisGroup K) (Q : GeometricPoints F) :
      e.symm (Affine.Point.map (W' := F) σ.toAlgHom Q) =
      Affine.Point.map (W' := E) σ.toAlgHom (e.symm Q) := by
    apply e.injective
    rw [e.apply_symm_apply, h, e.apply_symm_apply]
  let f := pointMap (E := E) (F := F) e.toAddMonoidHom h
  let g := pointMap (E := F) (F := E) e.symm.toAddMonoidHom hi
  have hfg : CategoryStruct.comp f g = 𝟙 _ := by
    ext P
    exact e.symm_apply_apply P
  have hgf : CategoryStruct.comp g f = 𝟙 _ := by
    ext P
    exact e.apply_symm_apply P
  have hl := (shaMap_comp (E := E) (F := F) (J := E) f g).symm
  have hr := (shaMap_comp (E := F) (F := E) (J := F) g f).symm
  rw [hfg, shaMap_id] at hl
  rw [hgf, shaMap_id] at hr
  exact { shaMap (E := E) (F := F) f with
    invFun := shaMap (E := F) (F := E) g
    left_inv := fun x ↦ DFunLike.congr_fun hl x
    right_inv := fun x ↦ DFunLike.congr_fun hr x }

variable (E)

def shaChange : (v • E).tateShafarevich ≃+ E.tateShafarevich :=
  shaEquivOfPoints (E := v • E) (F := E) (geoChange E v) (geoChange_gal E v)

end
end BSDShaModelChange
/- The short-model quartic certificate of PR #120070 suffices for all rational changes of coordinates. -/
namespace BSDShaModelChange
open WeierstrassCurve OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3
open scoped Classical

def ShortPair (E F : Affine ℚ) (p : ℕ) : Prop :=
    let point := fun (K : Type) [Field K] [CharZero K] (b : ℤ) (x : ℚ) => ∃ u v w : K, (u≠0 ∨ v≠0) ∧ w^2=(x:K)*u^4+((b:K)/(x:K))*v^4
    let presented (A B : Type) [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (b : ℤ) :=
      ∀ z : A, f z=0 → ∃ x : ℚ, x≠0 ∧ point ℝ b x ∧
        (∀ (l : ℕ) [Fact l.Prime],point ℚ_[l] b x) ∧ (point ℚ b x → z=0)
    ∃ (f : E.tateShafarevich →+ F.tateShafarevich) (g : F.tateShafarevich →+ E.tateShafarevich),
      (∀ z, g (f z)=(2:ℕ) • z) ∧ (∀ z, f (g z)=(2:ℕ) • z) ∧
      presented _ _ f (4*(p:ℤ)) ∧ presented _ _ g (-(p:ℤ))

theorem shortPair_change {E F : Affine ℚ} [E.IsElliptic] [F.IsElliptic]
    {p : ℕ} (v : VariableChange ℚ) (h : ShortPair E F p) :
    ShortPair (v • E) (v • F) p := by
  obtain ⟨f,g,hgf,hfg,hkf,hkg⟩ := h
  let e := shaChange E v
  let d := shaChange F v
  let f' := d.symm.toAddMonoidHom.comp (f.comp e.toAddMonoidHom)
  let g' := e.symm.toAddMonoidHom.comp (g.comp d.toAddMonoidHom)
  refine ⟨f',g',?_,?_,?_,?_⟩
  · intro z
    change e.symm (g (d (d.symm (f (e z))))) = _
    rw [d.apply_symm_apply, hgf, map_nsmul, e.symm_apply_apply]
  · intro z
    change d.symm (f (e (e.symm (g (d z))))) = _
    rw [e.apply_symm_apply, hfg, map_nsmul, d.symm_apply_apply]
  · intro z hz
    have hzero : f (e z) = 0 := by
      change d.symm (f (e z)) = 0 at hz
      simpa using congrArg d hz
    obtain ⟨x,hx,hr,hl,hs⟩ := hkf (e z) hzero
    exact ⟨x,hx,hr,hl,fun hw ↦ e.injective ((hs hw).trans e.map_zero.symm)⟩
  · intro z hz
    have hzero : g (d z) = 0 := by
      change e.symm (g (d z)) = 0 at hz
      simpa using congrArg e hz
    obtain ⟨x,hx,hr,hl,hs⟩ := hkg (d z) hzero
    exact ⟨x,hx,hr,hl,fun hw ↦ d.injective ((hs hw).trans d.map_zero.symm)⟩

theorem familyH1_iff_short : H1 ↔ ∀ (p : ℕ) [Fact p.Prime], p % 8 = 3 →
    ShortPair (⟨0,0,0,-(p:ℚ),0⟩ : Affine ℚ) (⟨0,0,0,4*(p:ℚ),0⟩ : Affine ℚ) p := by
  constructor
  · intro h p inst hp
    let E : Affine ℚ := ⟨0,0,0,-(p:ℚ),0⟩
    let F : Affine ℚ := ⟨0,0,0,4*(p:ℚ),0⟩
    have hh : ShortPair ((1 : VariableChange ℚ) • E) ((1 : VariableChange ℚ) • F) p :=
      h p hp 1
    simpa only [one_smul] using hh
  · intro h p inst hp v
    have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr inst.out.ne_zero
    let _ := model_elliptic (-(p:ℚ)) (neg_ne_zero.mpr hn)
    let _ := model_elliptic (4*(p:ℚ)) (mul_ne_zero (by norm_num) hn)
    exact shortPair_change v (h p hp)

end BSDShaModelChange
end

/- QuarticFamilyBridge.lean -/
section
/- The model-independent registered Sha presentation for the quartic two-isogeny pair. -/
namespace BSDQuarticModels
open BSDShortDualSha BSDIsogenyChord BSDIsogenyBaseChange BSDQuarticIsogeny
open WeierstrassCurve WeierstrassCurve.Affine ShaCoefficientMap
open NumberField IsDedekindDomain BSDShaModelChange
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3
open scoped Classical
noncomputable section

theorem zero_nonsingular {b : ℚ} (hb : b ≠ 0) :
    ((C b)⁄(AlgebraicClosure ℚ)).toAffine.Nonsingular 0 0 := by
  change ((C b)⁄(AlgebraicClosure ℚ)).Nonsingular 0 0
  rw [C_baseChange]
  apply ns ((map_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mpr hb)
  simp

theorem supported_zero_pair {b : ℚ} {P : GeometricPoints (C b)}
    {hT : ((C b)⁄(AlgebraicClosure ℚ)).toAffine.Nonsingular 0 0}
    (h : xy P = none ∨ xy P = some (0,0)) : P = 0 ∨ P = Point.some 0 0 hT := by
  rcases h with h | h
  · exact Or.inl (xy_injective (a₁ := P) (a₂ := 0) h)
  · exact Or.inr (xy_injective (a₁ := P) (a₂ := Point.some 0 0 hT) h)

theorem rational_places {b d : ℚ} (hd : d ≠ 0)
    (hr : ∀ v : InfinitePlace ℚ, dualQuarticPoint b d v.Completion)
    (hl : ∀ v : HeightOneSpectrum (𝓞 ℚ), dualQuarticPoint b d (v.adicCompletion ℚ)) :
    point ℝ (-4*b) d ∧ (∀ l : ℕ, ∀ [Fact l.Prime], point ℚ_[l] (-4*b) d) := by
  constructor
  · apply (soluble_iff_point _ _ hd).mp
    apply BSDQuarticSupport.real_place (d := d) (b := -4*b)
    exact fun v ↦ (quartic_soluble (F := v.Completion) (b := b) (d := d)).mp (hr v)
  · intro l _
    apply (soluble_iff_point _ _ hd).mp
    apply BSDQuarticSupport.finite_places (d := d) (b := -4*b) _ l
    exact fun v ↦ (quartic_soluble (F := v.adicCompletion ℚ) (b := b) (d := d)).mp (hl v)

theorem kernel_presented {b : ℚ} (hb : b ≠ 0) {F : Affine ℚ}
    (f : GeometricPoints (C b) →+ GeometricPoints F)
    (hf : ∀ (σ : Field.absoluteGaloisGroup ℚ) P, f (Point.map (W' := C b) σ.toAlgHom P) =
      Point.map (W' := F) σ.toAlgHom (f P)) (hs : Function.Surjective f)
    (hk : ∀ P, f P = 0 → xy P = none ∨ xy P = some (0,0)) :
    presented (shaMap (E := C b) (F := F) (pointMap (E := C b) (F := F) f hf)) (-4*b) := by
  let _ := model_elliptic b hb
  intro x hx
  obtain ⟨d, hd, hr, hl, hq⟩ := BSDQuarticKernel.quartic_kernel_presentation (E := C b) (F := F)
    b rfl rfl rfl rfl rfl hb (hT := zero_nonsingular hb) f hf hs
      (fun P hP ↦ supported_zero_pair (b := b) (P := P) (hk P hP)) x hx
  obtain ⟨r,l⟩ := rational_places (b := b) hd hr hl
  refine ⟨d,hd,r,l,fun h ↦ hq ?_⟩
  exact (quartic_soluble (F := ℚ) (b := b) (d := d)).mpr ((soluble_iff_point _ _ hd).mpr h)

theorem short_pair_presentation (p : ℕ) [Fact p.Prime] :
    ShortPair (C (-(p:ℚ))) (C (4*(p:ℚ))) p := by
  let b : ℚ := -(p:ℚ)
  have hb : b ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hF : 4*(p:ℚ) = -4*b := by dsimp [b]; ring
  rw [hF]
  refine ⟨forwardSha b hb, dualSha b hb, sha_dual_forward b hb, sha_forward_dual b hb, ?_, ?_⟩
  · have h := kernel_presented (F := C (-4*b)) hb (geomForward b hb) (geomForward_gal b hb)
      (geomForward_surjective b hb) (geomForward_kernel b hb)
    intro z hz
    obtain ⟨d,hd,hr,hl,hq⟩ := h z hz
    refine ⟨d,hd,?_,fun l _ ↦ ?_,fun hw ↦ hq ?_⟩
    · simpa [point,b] using hr
    · simpa [point,b] using hl l
    · simpa [point,b] using hw
  · have h := kernel_presented (F := C b) (mul_ne_zero (by norm_num : (-4:ℚ) ≠ 0) hb)
      (geomDual b hb) (geomDual_gal b hb) (geomDual_surjective b hb) (geomDual_kernel b hb)
    rw [show -4*(-4*b)=16*b by ring] at h
    intro z hz
    obtain ⟨d,hd,hr,hl,hq⟩ := presented_sixteen _ b h z hz
    refine ⟨d,hd,?_,fun l _ ↦ ?_,fun hw ↦ hq ?_⟩
    · simpa [point,b] using hr
    · simpa [point,b] using hl l
    · simpa [point,b] using hw

theorem family_quartic_bridge : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3.H1 :=
  familyH1_iff_short.mpr (fun p _ _ ↦ short_pair_presentation p)

end
end BSDQuarticModels
end

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3.H1 :=
  BSDQuarticModels.family_quartic_bridge
