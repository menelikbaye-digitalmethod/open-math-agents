import OMAReductions.R_mse_3925067_R1

/-! For a torsion-free group of class two, a divisible central subgroup containing
all commutators gives a nontrivial involution by splitting the Baer additive group.
A primitive integer character, divisibility of the central quotient, or a torsion-free
restriction image on the center would each supply such a subgroup. -/

/-! The Baer group operation for class-two groups and its associated inversion. -/

namespace RelativeBaerCore

open scoped commutatorElement

variable {G : Type*} [Group G] {D : Subgroup G}

private abbrev CommutatorsIn (D : Subgroup G) :=
  ∀ x y : G, ⁅x, y⁆ ∈ D


private theorem center_swap (hD : D ≤ Subgroup.center G) (z : D) (x : G) : x * (z : G) = z * x :=
  Subgroup.mem_center_iff.mp (hD z.property) x

private abbrev centerCommGroup (hD : D ≤ Subgroup.center G) : CommGroup D :=
  { (inferInstance : Group D) with
    mul_comm := fun x y => Subtype.ext (center_swap hD y x) }

private def zcomm (c : CommutatorsIn D) (x y : G) : D := ⟨⁅x, y⁆, c x y⟩

private theorem zcomm_mul_left (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D) (x y z : G) :
    zcomm c (x * y) z = zcomm c x z * zcomm c y z := by
  apply Subtype.ext
  change ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆
  have hc : x * ⁅y, z⁆ = ⁅y, z⁆ * x := center_swap hD (zcomm c y z) x
  rw [commutatorElement_mul_left_eq_conj_mul, hc]
  calc
    _ = ⁅y, z⁆ * ⁅x, z⁆ := by group
    _ = _ := center_swap hD (zcomm c x z) _

private theorem zcomm_mul_right (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D) (x y z : G) :
    zcomm c x (y * z) = zcomm c x y * zcomm c x z := by
  apply Subtype.ext
  change ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆
  have hc : y * ⁅x, z⁆ = ⁅x, z⁆ * y := center_swap hD (zcomm c x z) y
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x, y⁆ y, hc]
  group

private theorem zcomm_right_center (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D) (x : G) (z : D) :
    zcomm c x z = 1 :=
  Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr (center_swap hD z x))

private theorem zcomm_left_center (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D) (z : D) (x : G) :
    zcomm c (z : G) x = 1 :=
  Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr (center_swap hD z x).symm)

private theorem zcomm_reverse (c : CommutatorsIn D) (x y : G) :
    zcomm c y x = (zcomm c x y)⁻¹ :=
  Subtype.ext (commutatorElement_inv x y).symm

private def baer (c : CommutatorsIn D) (half : D ≃* D) (x y : G) : G :=
  x * y * ↑((half (zcomm c x y))⁻¹)

theorem baer_right_center (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D) (half : D ≃* D) (x : G) (z : D) :
    baer c half x z = x * z := by
  simp [baer, zcomm_right_center hD]

theorem baer_left_center (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D) (half : D ≃* D) (z : D) (x : G) :
    baer c half z x = z * x := by
  simp [baer, zcomm_left_center hD]

theorem baer_assoc (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D) (half : D ≃* D) (x y z : G) :
    baer c half (baer c half x y) z = baer c half x (baer c half y z) := by
  let : CommGroup D := centerCommGroup hD
  have hleft : zcomm c (baer c half x y) z = zcomm c x z * zcomm c y z := by
    simp only [baer, zcomm_mul_left hD, zcomm_left_center hD, mul_one]
  have hright : zcomm c x (baer c half y z) = zcomm c x y * zcomm c x z := by
    simp only [baer, zcomm_mul_right hD, zcomm_right_center hD, mul_one]
  let u := half (zcomm c x y)
  let v := half (zcomm c x z)
  let w := half (zcomm c y z)
  change baer c half x y * z * ↑((half (zcomm c (baer c half x y) z))⁻¹) =
    x * baer c half y z * ↑((half (zcomm c x (baer c half y z)))⁻¹)
  rw [hleft, hright, map_mul, map_mul]
  change (x * y * (↑(u⁻¹) : G)) * z * ↑((v * w)⁻¹) =
    x * (y * z * ↑(w⁻¹)) * ↑((u * v)⁻¹)
  have comm : (u⁻¹) * (v * w)⁻¹ = (w⁻¹) * (u * v)⁻¹ := by
    simp only [mul_inv_rev, mul_assoc, mul_comm]
  calc
    _ = (x * y * z) * ↑((u⁻¹) * (v * w)⁻¹) := by
      rw [mul_assoc (x * y), ← center_swap hD (u⁻¹) z]
      simp only [Subgroup.coe_mul, mul_assoc]
    _ = (x * y * z) * ↑((w⁻¹) * (u * v)⁻¹) := by rw [comm]
    _ = _ := by simp only [Subgroup.coe_mul, mul_assoc]

private theorem mul_commutator_swap (x y : G) : x * y = ⁅x, y⁆ * (y * x) := by
  rw [commutatorElement_def]
  group

theorem baer_comm (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D) (half : D ≃* D)
    (sq : ∀ z : D, half z ^ 2 = z) (x y : G) : baer c half x y = baer c half y x := by
  let u := half (zcomm c x y)
  have hs : (u : G)^2 = ⁅x, y⁆ := congrArg Subtype.val (sq (zcomm c x y))
  simp only [baer, zcomm_reverse c x y, map_inv, inv_inv]
  change x * y * ↑(u⁻¹) = y * x * (u : G)
  calc
    _ = (⁅x, y⁆ * (y * x)) * (↑(u⁻¹) : G) := by rw [← mul_commutator_swap x y]
    _ = ((y * x) * ⁅x, y⁆) * (↑(u⁻¹) : G) := by
      have hc : (y * x) * ⁅x, y⁆ = ⁅x, y⁆ * (y * x) := center_swap hD (zcomm c x y) (y*x)
      rw [hc]
    _ = _ := by rw [← hs, Subgroup.coe_inv]; group

theorem baer_one_left (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D) (half : D ≃* D) (x : G) :
    baer c half 1 x = x := by
  change baer c half ((1 : D) : G) x = x
  rw [baer_left_center hD, Subgroup.coe_one, one_mul]

theorem baer_inv_left (c : CommutatorsIn D) (half : D ≃* D) (x : G) :
    baer c half x⁻¹ x = 1 := by
  have h : zcomm c x⁻¹ x = 1 := by
    apply Subtype.ext
    change ⁅x⁻¹, x⁆ = 1
    rw [commutatorElement_def]
    group
  simp [baer, h]

private noncomputable abbrev baerAddCommGroup (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D) (half : D ≃* D)
    (sq : ∀ z : D, half z ^ 2 = z) : AddCommGroup G :=
  letI : Add G := ⟨baer c half⟩
  letI : Zero G := ⟨1⟩
  letI : Neg G := ⟨Inv.inv⟩
  { AddGroup.ofLeftAxioms (baer_assoc hD c half) (baer_one_left hD c half) (baer_inv_left c half) with
    add_comm := baer_comm hD c half sq }

/-- A retraction of the Baer group onto its center gives an involution on the original group. -/
theorem of_retraction (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D) (half : D ≃* D)
    (sq : ∀ z : D, half z ^ 2 = z) (r : G → D)
    (radd : ∀ x y, r (baer c half x y) = r x * r y) (rfix : ∀ z : D, r z = z) :
    ∃ φ : MulAut G, φ^2 = 1 ∧ ∀ g, φ g * g ∈ D := by
  let : CommGroup D := centerCommGroup hD
  have rone : r 1 = 1 := rfix 1
  have rinv (x : G) : r x⁻¹ = (r x)⁻¹ := by
    have h := radd x⁻¹ x
    rw [baer_inv_left, rone] at h
    calc
      r x⁻¹ = (r x⁻¹ * r x) * (r x)⁻¹ := by group
      _ = _ := by rw [← h, one_mul]
  have rmul (x y : G) : r (x * y) = r x * r y * half (zcomm c x y) := by
    let h := half (zcomm c x y)
    have cancel : baer c half (baer c half x y) h = x * y := by
      rw [baer_right_center hD]
      change x * y * (↑(h⁻¹) : G) * (h : G) = x * y
      rw [Subgroup.coe_inv]
      group
    calc
      r (x * y) = r (baer c half (baer c half x y) h) := congrArg r cancel.symm
      _ = _ := by rw [radd, radd, rfix]
  let f (g : G) : G := (r g : G)^2 * g⁻¹
  have retract (g : G) : r (f g) = r g := by
    change r (↑((r g)^2) * g⁻¹) = r g
    rw [← baer_left_center hD c half ((r g)^2), radd, rfix, rinv]
    group
  have finv (g : G) : f (f g) = g := by
    change (r (f g) : G)^2 * (f g)⁻¹ = g
    rw [retract]
    dsimp only [f]
    rw [mul_inv_rev, inv_inv]
    have swap : g * (r g : G)^2 = (r g : G)^2 * g := center_swap hD ((r g)^2) g
    rw [← mul_assoc, ← swap]
    group
  have fmul (x y : G) : f (x * y) = f x * f y := by
    have hpow : (r (x*y) : G)^2 = (r x : G)^2 * (r y : G)^2 * ⁅x, y⁆ := by
      have eq : r (x*y)^2 = (r x)^2 * (r y)^2 * zcomm c x y := by
        rw [rmul, mul_pow, mul_pow, sq]
      exact congrArg Subtype.val eq
    have hinv : ⁅x, y⁆ * (x*y)⁻¹ = x⁻¹ * y⁻¹ := by
      have swap : (x*y)⁻¹ * ⁅x, y⁆ = ⁅x, y⁆ * (x*y)⁻¹ :=
        center_swap hD (zcomm c x y) (x*y)⁻¹
      rw [← swap, mul_commutator_swap x y, mul_inv_rev, mul_inv_rev]
      group
    have swap : x⁻¹ * (r y : G)^2 = (r y : G)^2 * x⁻¹ := center_swap hD ((r y)^2) x⁻¹
    calc
      f (x*y) = ((r x : G)^2 * (r y : G)^2) * (x⁻¹ * y⁻¹) := by
        dsimp only [f]
        rw [hpow, mul_assoc ((r x : G)^2 * (r y : G)^2), hinv]
      _ = f x * f y := by
        dsimp only [f]
        simp only [mul_assoc]
        rw [← mul_assoc x⁻¹, swap, mul_assoc]
  let φ : MulAut G :=
    { toFun := f, invFun := f, left_inv := finv, right_inv := finv, map_mul' := fmul }
  refine ⟨φ, ?_, ?_⟩
  · ext g
    exact finv g
  · intro g
    change (r g : G)^2 * g⁻¹ * g ∈ D
    rw [mul_assoc, inv_mul_cancel, mul_one]
    exact ((r g)^2).property

theorem zcomm_pow_left (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D)
    (a b : G) (n : ℕ) : zcomm c (a^n) b = (zcomm c a b)^n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Subtype.ext (commutatorElement_one_left b)
  | succ n ih => rw [pow_succ, zcomm_mul_left hD, ih, pow_succ]

end RelativeBaerCore

/- Splitting a divisible center in the Baer group gives the class-two inversion. -/

namespace RelativeBaerInversion

open RelativeBaerCore CategoryTheory
open scoped commutatorElement

universe u

variable {G : Type u} [Group G] {D : Subgroup G}


/-- A torsion-free class-two group with divisible center admits an involution acting as inversion
modulo the center. -/
theorem exists_inversion (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D)
    (torsionfree : ∀ g : G, ∀ n : ℕ, 0 < n → g^n = 1 → g = 1)
    (roots : ∀ z : D, ∀ n : ℕ, 0 < n → ∃ w : D, w^n = z) :
    ∃ φ : MulAut G, φ^2 = 1 ∧ ∀ g, φ g * g ∈ D := by
  let : CommGroup D := centerCommGroup hD
  let square : D →* D := powMonoidHom 2
  have hsquare : Function.Bijective square := by
    constructor
    · intro z w h
      have eq : z^2 = w^2 := h
      have unit : (z * w⁻¹)^2 = (1 : D) := by rw [mul_pow, inv_pow, eq, mul_inv_cancel]
      have eq' : (z : G) * (w : G)⁻¹ = 1 :=
        torsionfree ((z * w⁻¹ : D) : G) 2 (by decide) (congrArg Subtype.val unit)
      exact Subtype.ext (mul_inv_eq_one.mp eq')
    · intro z
      exact roots z 2 (by decide)
  let half := (MulEquiv.ofBijective square hsquare).symm
  have sq (z : D) : half z ^ 2 = z := (MulEquiv.ofBijective square hsquare).apply_symm_apply z
  let : AddCommGroup G := baerAddCommGroup hD c half sq
  let : DivisibleBy (Additive D) ℕ := divisibleByOfSMulRightSurj (Additive D) ℕ (by
    intro n hn z
    obtain ⟨w, hw⟩ := roots z.toMul n (Nat.pos_of_ne_zero hn)
    exact ⟨Additive.ofMul w, congrArg Additive.ofMul hw⟩)
  let : DivisibleBy (Additive D) ℤ := AddGroup.divisibleByIntOfDivisibleByNat (Additive D)
  let inc : Additive D →+ G :=
    { toFun := fun z => (z.toMul : G)
      map_zero' := rfl
      map_add' := fun z w => (baer_right_center hD c half (z.toMul : G) w.toMul).symm }
  let i : AddCommGrpCat.of (Additive D) ⟶ AddCommGrpCat.of G := AddCommGrpCat.ofHom inc
  let : Mono i := (AddCommGrpCat.mono_iff_injective i).2 (by
    intro a b h
    exact Subtype.ext h)
  let proj := Injective.factorThru (𝟙 (AddCommGrpCat.of (Additive D))) i
  have split : i ≫ proj = 𝟙 (AddCommGrpCat.of (Additive D)) := Injective.comp_factorThru _ _
  let r (g : G) : D := (proj.hom g).toMul
  have radd (x y : G) : r (baer c half x y) = r x * r y :=
    congrArg Additive.toMul (map_add proj.hom x y)
  have rfix (z : D) : r z = z :=
    congrArg (fun f : AddCommGrpCat.of (Additive D) ⟶ AddCommGrpCat.of (Additive D) =>
      (f.hom (Additive.ofMul z)).toMul) split
  exact of_retraction hD c half sq r radd rfix

/-- If the central quotient has no element of order two and the group is noncommutative,
the Baer involution is nontrivial. -/
theorem exists_nontrivial_inversion (hD : D ≤ Subgroup.center G) (c : CommutatorsIn D)
    (torsionfree : ∀ g : G, ∀ n : ℕ, 0 < n → g^n = 1 → g = 1)
    (roots : ∀ z : D, ∀ n : ℕ, 0 < n → ∃ w : D, w^n = z)
    (quotient : ∀ g : G, g^2 ∈ Subgroup.center G → g ∈ Subgroup.center G)
    (noncomm : ¬ ∀ a b : G, a * b = b * a) :
    ∃ φ : MulAut G, φ ≠ 1 ∧ φ^2 = 1 := by
  obtain ⟨φ, sq, inv⟩ := exists_inversion hD c torsionfree roots
  refine ⟨φ, ?_, sq⟩
  intro eq
  apply noncomm
  intro a b
  have central : a^2 ∈ D := by simpa [eq, pow_two] using inv a
  exact (Subgroup.mem_center_iff.mp (quotient a (hD central)) b).symm

/-- Divisibility modulo the center makes the commutator subgroup divisible. -/
theorem divisible_commutator_of_quotient_roots
    (c : ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G)
    (quotientRoots : ∀ g : G, ∀ n : ℕ, 0 < n → ∃ w : G, w^n * g⁻¹ ∈ Subgroup.center G) :
    commutator G ≤ Subgroup.center G ∧
      ∀ (z : commutator G) (n : ℕ), 0 < n → ∃ w : commutator G, w^n = z := by
  let C := commutator G
  have central : C ≤ Subgroup.center G :=
    Subgroup.commutator_le.mpr fun a _ b _ => c a b
  have inC : CommutatorsIn C := fun a b =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  let : CommGroup C := centerCommGroup central
  have roots (d : C) (n : ℕ) (hn : 0 < n) : ∃ w : C, w^n = d := by
    let h : C →* C := powMonoidHom n
    have covered : C ≤ h.range.map C.subtype := by
      refine Subgroup.commutator_le.mpr (fun a _ b _ => ?_)
      obtain ⟨u, hu⟩ := quotientRoots a n hn
      let z : Subgroup.center G := ⟨u^n * a⁻¹, hu⟩
      have swap : u^n = (z : G) * a := by dsimp only [z]; group
      have zero : zcomm inC (z : G) b = 1 :=
        Subtype.ext ((commutatorElement_eq_one_iff_mul_comm).mpr
          (Subgroup.mem_center_iff.mp z.property b).symm)
      have value : (zcomm inC u b)^n = zcomm inC a b := by
        rw [← zcomm_pow_left central, swap, zcomm_mul_left central, zero, one_mul]
      exact Subgroup.mem_map.mpr
        ⟨zcomm inC a b, ⟨zcomm inC u b, value⟩, rfl⟩
    obtain ⟨w, ⟨v, hv⟩, eq⟩ := Subgroup.mem_map.mp (covered d.property)
    exact ⟨v, hv.trans (Subtype.ext eq)⟩
  exact ⟨central, roots⟩

theorem exists_divisible_commutator_of_quotient_roots
    (c : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center G)
    (quotientRoots : ∀ g : G, ∀ n : ℕ, 0 < n → ∃ w : G, w^n * g⁻¹ ∈ Subgroup.center G) :
    ∃ D : Subgroup G, D ≤ Subgroup.center G ∧ (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ D) ∧
      ∀ (z : D) (n : ℕ), 0 < n → ∃ w : D, w^n = z := by
  obtain ⟨central, roots⟩ := divisible_commutator_of_quotient_roots c quotientRoots
  refine ⟨commutator G, central, ?_, roots⟩
  intro a b
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

theorem exists_inversion_of_quotient_roots
    (c : ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G)
    (torsionfree : ∀ g : G, ∀ n : ℕ, 0 < n → g^n = 1 → g = 1)
    (quotientRoots : ∀ g : G, ∀ n : ℕ, 0 < n → ∃ w : G, w^n * g⁻¹ ∈ Subgroup.center G) :
    ∃ φ : MulAut G, φ^2 = 1 ∧ ∀ g, φ g * g ∈ commutator G := by
  obtain ⟨central, roots⟩ := divisible_commutator_of_quotient_roots c quotientRoots
  exact exists_inversion central (fun a b =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)) torsionfree roots

end RelativeBaerInversion

namespace CentralCharacterReduction

variable {G : Type} [Group G]

theorem central_difference
    (comm : ∀ α β : MulAut G, α * β = β * α)
    (φ : MulAut G) (g : G) : φ g * g⁻¹ ∈ Subgroup.center G := by
  have conjugations (x : G) : g * x * g⁻¹ = φ g * x * (φ g)⁻¹ := by
    have h := congrArg (fun f : MulAut G => f (φ.symm x)) (comm (MulAut.conj g) φ)
    simpa only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv,
      MulEquiv.apply_symm_apply] using h
  apply Subgroup.mem_center_iff.mpr
  intro h
  have eq : h = (φ g * g⁻¹) * h * (φ g * g⁻¹)⁻¹ := by
    calc
      h = g * (g⁻¹ * h * g) * g⁻¹ := by group
      _ = φ g * (g⁻¹ * h * g) * (φ g)⁻¹ := conjugations _
      _ = (φ g * g⁻¹) * h * (φ g * g⁻¹)⁻¹ := by group
  exact (mul_inv_eq_iff_eq_mul.mp eq.symm).symm

theorem character_invariant
    (comm : ∀ α β : MulAut G, α * β = β * α)
    (χ : G →* Multiplicative ℤ) (kill : ∀ z ∈ Subgroup.center G, χ z = 1)
    (φ : MulAut G) (g : G) : χ (φ g) = χ g := by
  have h := kill _ (central_difference comm φ g)
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact h

theorem exists_central_twist (χ : G →* Multiplicative ℤ)
    (kill : ∀ z ∈ Subgroup.center G, χ z = 1) (z : G) (hz : z ∈ Subgroup.center G) :
    ∃ τ : MulAut G, ∀ g : G, τ g = g * z ^ (χ g).toAdd := by
  have fixed_power (g : G) (r : ℤ) : χ (g * z ^ r) = χ g := by
    rw [map_mul, map_zpow, kill z hz, one_zpow, mul_one]
  refine ⟨
    { toFun := fun g => g * z ^ (χ g).toAdd
      invFun := fun g => g * z ^ (-(χ g).toAdd)
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }, fun _ => rfl⟩
  · intro g
    dsimp only
    rw [fixed_power, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  · intro g
    dsimp only
    rw [fixed_power, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  · intro g h
    rw [map_mul, toAdd_mul, zpow_add]
    have swap : h * z ^ (χ g).toAdd = z ^ (χ g).toAdd * h :=
      Subgroup.mem_center_iff.mp ((Subgroup.center G).zpow_mem hz _) h
    calc
      (g * h) * (z ^ (χ g).toAdd * z ^ (χ h).toAdd) =
          g * (h * z ^ (χ g).toAdd) * z ^ (χ h).toAdd := by simp [mul_assoc]
      _ = g * (z ^ (χ g).toAdd * h) * z ^ (χ h).toAdd := by rw [swap]
      _ = (g * z ^ (χ g).toAdd) * (h * z ^ (χ h).toAdd) := by simp [mul_assoc]

theorem fixes_center
    (comm : ∀ α β : MulAut G, α * β = β * α)
    (χ : G →* Multiplicative ℤ) (kill : ∀ z ∈ Subgroup.center G, χ z = 1)
    (t : G) (ht : χ t = Multiplicative.ofAdd (1 : ℤ))
    (φ : MulAut G) (z : G) (hz : z ∈ Subgroup.center G) : φ z = z := by
  obtain ⟨τ, act⟩ := exists_central_twist χ kill z hz
  have h := congrArg (fun f : MulAut G => f t) (comm φ τ)
  change φ (τ t) = τ (φ t) at h
  rw [act t, act (φ t)] at h
  have invariant := character_invariant comm χ kill φ t
  rw [invariant, ht] at h
  change φ (t * z ^ (1 : ℤ)) = φ t * z ^ (1 : ℤ) at h
  rw [zpow_one, map_mul] at h
  exact mul_left_cancel h

theorem real_roots (e : MulAut G ≃* Multiplicative ℝ) (φ : MulAut G)
    {n : ℕ} (hn : 0 < n) : ∃ ψ : MulAut G, ψ ^ n = φ := by
  let r : ℝ := (e φ).toAdd / (n : ℝ)
  refine ⟨e.symm (Multiplicative.ofAdd r), e.injective ?_⟩
  rw [map_pow, MulEquiv.apply_symm_apply]
  change (Multiplicative.ofAdd r ^ n).toAdd = (e φ).toAdd
  rw [toAdd_pow, nsmul_eq_mul]
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  change (n : ℝ) * ((e φ).toAdd / (n : ℝ)) = (e φ).toAdd
  field_simp [h]

theorem center_roots (e : MulAut G ≃* Multiplicative ℝ)
    (χ : G →* Multiplicative ℤ) (kill : ∀ z ∈ Subgroup.center G, χ z = 1)
    (t : G) (ht : χ t = Multiplicative.ofAdd (1 : ℤ))
    (z : G) (hz : z ∈ Subgroup.center G) {n : ℕ} (hn : 0 < n) :
    ∃ w : G, w ∈ Subgroup.center G ∧ w ^ n = z := by
  have comm (α β : MulAut G) : α * β = β * α := by
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  obtain ⟨τ, act⟩ := exists_central_twist χ kill z hz
  obtain ⟨ψ, eq⟩ := real_roots e τ hn
  let d : G := ψ t * t⁻¹
  have hd : d ∈ Subgroup.center G := central_difference comm ψ t
  have fix := fixes_center comm χ kill t ht ψ d hd
  have first : ψ t = d * t := by dsimp [d]; group
  have formula (m : ℕ) : (ψ ^ m) t = d ^ m * t := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, fix, first]
      simp only [pow_succ, mul_assoc]
  have result := formula n
  rw [eq, act t, ht] at result
  change t * z ^ (1 : ℤ) = d ^ n * t at result
  rw [zpow_one, Subgroup.mem_center_iff.mp hz t] at result
  exact ⟨d, hd, (mul_right_cancel result).symm⟩

end CentralCharacterReduction

namespace RestrictionDisplacement

variable {G : Type} [Group G]

theorem displacement_pow
    (comm : ∀ α β : MulAut G, α * β = β * α)
    (φ : MulAut G) (fix : ∀ z ∈ Subgroup.center G, φ z = z) (g : G) (n : ℕ) :
    (φ ^ n) g * g⁻¹ = (φ g * g⁻¹) ^ n := by
  let d := φ g * g⁻¹
  have hd : d ∈ Subgroup.center G := CentralCharacterReduction.central_difference comm φ g
  have first : φ g = d * g := by dsimp [d]; group
  have formula (m : ℕ) : (φ ^ m) g = d ^ m * g := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, fix d hd, first]
      simp only [pow_succ, mul_assoc]
  rw [formula, mul_assoc, mul_inv_cancel, mul_one]

theorem exists_divisible_commutator_container (e : MulAut G ≃* Multiplicative ℝ)
    (restriction : ∀ (φ : MulAut G) (n : ℕ), 0 < n →
      (∀ z ∈ Subgroup.center G, (φ ^ n) z = z) → ∀ z ∈ Subgroup.center G, φ z = z) :
    ∃ D : Subgroup G, D ≤ Subgroup.center G ∧
      (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ D) ∧
      ∀ (z : D) (n : ℕ), 0 < n → ∃ w : D, w ^ n = z := by
  have comm (α β : MulAut G) : α * β = β * α := by
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  let S : Set G := {z | ∃ φ : MulAut G, (∀ w ∈ Subgroup.center G, φ w = w) ∧
    ∃ g : G, z = φ g * g⁻¹}
  let D := Subgroup.closure S
  have central : D ≤ Subgroup.center G := by
    change Subgroup.closure S ≤ Subgroup.center G
    refine (Subgroup.closure_le (k := S) (K := Subgroup.center G)).2 ?_
    rintro _ ⟨φ, _, g, rfl⟩
    exact CentralCharacterReduction.central_difference comm φ g
  refine ⟨D, central, ?_, ?_⟩
  · intro a b
    apply Subgroup.subset_closure
    refine ⟨MulAut.conj a, ?_, b, rfl⟩
    intro z hz
    rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp hz a, mul_assoc, mul_inv_cancel, mul_one]
  · intro z n hn
    suffices ∃ w : G, w ∈ D ∧ w ^ n = (z : G) by
      obtain ⟨w, hw, eq⟩ := this
      exact ⟨⟨w, hw⟩, Subtype.ext eq⟩
    have root (x : G) (hx : x ∈ D) : ∃ w : G, w ∈ D ∧ w ^ n = x := by
      refine Subgroup.closure_induction (p := fun x _ => ∃ w : G, w ∈ D ∧ w ^ n = x)
        ?_ ⟨1, D.one_mem, one_pow n⟩ ?_ ?_ hx
      · rintro _ ⟨φ, fix, g, rfl⟩
        obtain ⟨ψ, pow_eq⟩ := CentralCharacterReduction.real_roots e φ hn
        have ψfix : ∀ w ∈ Subgroup.center G, ψ w = w :=
          restriction ψ n hn (by simpa only [pow_eq] using fix)
        refine ⟨ψ g * g⁻¹, Subgroup.subset_closure ⟨ψ, ψfix, g, rfl⟩, ?_⟩
        simpa only [pow_eq] using (displacement_pow comm ψ ψfix g n).symm
      · rintro x y _ _ ⟨u, hu, eq_u⟩ ⟨v, hv, eq_v⟩
        have hc : Commute u v := Subgroup.mem_center_iff.mp (central hv) u
        exact ⟨u * v, D.mul_mem hu hv, by rw [hc.mul_pow, eq_u, eq_v]⟩
      · rintro x _ ⟨u, hu, eq⟩
        exact ⟨u⁻¹, D.inv_mem hu, by rw [inv_pow, eq]⟩
    exact root z z.property

end RestrictionDisplacement

namespace OMA.R_mse_3925067_R1_H1_R1

/-- Residual case when every element of the center has a square root in the center. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], ¬ (∀ a b : G, a * b = b * a) →
    (∀ a b c : G, a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹)) →
    (∀ g : G, ∀ n : ℕ, 0 < n → (∀ c : G, g ^ n * c = c * g ^ n) → ∀ c : G, g * c = c * g) →
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) →
    (¬ ∃ χ : G →* Multiplicative ℤ, (∀ z ∈ Subgroup.center G, χ z = 1) ∧
      ∃ t : G, χ t = Multiplicative.ofAdd (1 : ℤ)) →
    (¬ ∀ g : G, ∀ n : ℕ, 0 < n → ∃ w : G, w ^ n * g⁻¹ ∈ Subgroup.center G) →
    (¬ ∀ (φ : MulAut G) (n : ℕ), 0 < n →
      (∀ z ∈ Subgroup.center G, (φ ^ n) z = z) → ∀ z ∈ Subgroup.center G, φ z = z) →
    (¬ ∃ D : Subgroup G, D ≤ Subgroup.center G ∧
      (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ D) ∧
      ∀ (z : D) (n : ℕ), 0 < n → ∃ w : D, w ^ n = z) →
    (∀ z ∈ Subgroup.center G, ∃ w : G, w ∈ Subgroup.center G ∧ w ^ 2 = z) →
    ¬ OMA.S_mse_3925067.AutIsReal G

/-- Residual case when some element of the center has no square root in the center. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ (∀ a b : G, a * b = b * a) →
    (∀ a b c : G, a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹)) →
    (∀ g : G, ∀ n : ℕ, 0 < n → (∀ c : G, g ^ n * c = c * g ^ n) → ∀ c : G, g * c = c * g) →
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) →
    (¬ ∃ χ : G →* Multiplicative ℤ, (∀ z ∈ Subgroup.center G, χ z = 1) ∧
      ∃ t : G, χ t = Multiplicative.ofAdd (1 : ℤ)) →
    (¬ ∀ g : G, ∀ n : ℕ, 0 < n → ∃ w : G, w ^ n * g⁻¹ ∈ Subgroup.center G) →
    (¬ ∀ (φ : MulAut G) (n : ℕ), 0 < n →
      (∀ z ∈ Subgroup.center G, (φ ^ n) z = z) → ∀ z ∈ Subgroup.center G, φ z = z) →
    (¬ ∃ D : Subgroup G, D ≤ Subgroup.center G ∧
      (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ D) ∧
      ∀ (z : D) (n : ℕ), 0 < n → ∃ w : D, w ^ n = z) →
    (¬ ∀ z ∈ Subgroup.center G, ∃ w : G, w ∈ Subgroup.center G ∧ w ^ 2 = z) →
    ¬ OMA.S_mse_3925067.AutIsReal G

theorem main : H1 → H2 → OMA.R_mse_3925067_R1.H1 := by
  intro square_case nonsquare_case G _ nonab central torsionfree_quotient torsionfree
  rintro ⟨e⟩
  have commutators (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center G :=
    Subgroup.mem_center_iff.mpr fun c => (central a b c).symm
  have quotient (g : G) (hg : g ^ 2 ∈ Subgroup.center G) : g ∈ Subgroup.center G :=
    Subgroup.mem_center_iff.mpr fun c =>
      (torsionfree_quotient g 2 (by decide)
        (fun d => (Subgroup.mem_center_iff.mp hg d).symm) c).symm
  have no_container : ¬ ∃ D : Subgroup G, D ≤ Subgroup.center G ∧
      (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ D) ∧
      ∀ (z : D) (n : ℕ), 0 < n → ∃ w : D, w ^ n = z := by
    rintro ⟨D, hD, hcomm, roots⟩
    obtain ⟨φ, nontrivial, squared⟩ :=
      RelativeBaerInversion.exists_nontrivial_inversion hD hcomm torsionfree roots quotient nonab
    exact nontrivial (OMA.R_mse_3925067_R1.aut_torsionfree e φ 2 (by decide) squared)
  have no_character : ¬ ∃ χ : G →* Multiplicative ℤ, (∀ z ∈ Subgroup.center G, χ z = 1) ∧
      ∃ t : G, χ t = Multiplicative.ofAdd (1 : ℤ) := by
    rintro ⟨χ, kill, t, ht⟩
    apply no_container
    refine ⟨Subgroup.center G, le_rfl, commutators, ?_⟩
    intro z n hn
    obtain ⟨w, hw, eq⟩ := CentralCharacterReduction.center_roots e χ kill t ht z z.property hn
    exact ⟨⟨w, hw⟩, Subtype.ext eq⟩
  have no_quotient_roots : ¬ ∀ g : G, ∀ n : ℕ, 0 < n →
      ∃ w : G, w ^ n * g⁻¹ ∈ Subgroup.center G := fun roots =>
    no_container (RelativeBaerInversion.exists_divisible_commutator_of_quotient_roots commutators roots)
  have restriction_torsion : ¬ ∀ (φ : MulAut G) (n : ℕ), 0 < n →
      (∀ z ∈ Subgroup.center G, (φ ^ n) z = z) → ∀ z ∈ Subgroup.center G, φ z = z :=
    fun restriction => no_container
      (RestrictionDisplacement.exists_divisible_commutator_container e restriction)
  by_cases squares : ∀ z ∈ Subgroup.center G, ∃ w : G, w ∈ Subgroup.center G ∧ w ^ 2 = z
  · exact square_case G nonab central torsionfree_quotient torsionfree no_character
      no_quotient_roots restriction_torsion no_container squares ⟨e⟩
  · exact nonsquare_case G nonab central torsionfree_quotient torsionfree no_character
      no_quotient_roots restriction_torsion no_container squares ⟨e⟩

end OMA.R_mse_3925067_R1_H1_R1
