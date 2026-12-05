import OMAStatements.S_mo_383767

-- Problem: Derived length in linear groups
-- Upstream: formal-conjectures statements/mo-383767.lean
-- Credit: @apullin

namespace Counterexample383767

open Matrix
open scoped commutatorElement

noncomputable section

-- The fixed degree-two group is the principal congruence subgroup at 2.
abbrev SL2Z := SpecialLinearGroup (Fin 2) ℤ

def reduceSL (m : ℕ) : SL2Z →* SpecialLinearGroup (Fin 2) (ZMod m) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod m))

abbrev LevelTwo : Subgroup SL2Z := (reduceSL 2).ker

instance sl2ZFG : Group.FG SL2Z := by
  classical
  refine ⟨⟨{ModularGroup.S, ModularGroup.T}, ?_⟩⟩
  simpa using SpecialLinearGroup.SL2Z_generators

instance levelTwoFG : Group.FG LevelTwo := inferInstance

lemma reduce_transvection (m : ℕ) {i j : Fin 2} (hij : i ≠ j) (z : ℤ) :
    reduceSL m (SpecialLinearGroup.transvection hij z) =
      SpecialLinearGroup.transvection hij (z : ZMod m) := by
  apply Subtype.ext
  ext a b
  change (((SpecialLinearGroup.transvection hij z : SL2Z).val a b : ℤ) : ZMod m) =
    (SpecialLinearGroup.transvection hij (z : ZMod m)).val a b
  by_cases e : a = b <;> by_cases ei : a = i <;> by_cases ej : b = j <;>
    simp [SpecialLinearGroup.transvection_coe, Matrix.single, Matrix.one_apply, e, ei, ej]

def reduceLevelTwo (m : ℕ) : LevelTwo →* SpecialLinearGroup (Fin 2) (ZMod m) :=
  (reduceSL m).comp LevelTwo.subtype

/-- Every transvection modulo 5 has a transvection lift with even coefficient. -/
lemma reduce_five_surjective : Function.Surjective (reduceLevelTwo 5) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let f := reduceLevelTwo 5
  change ∀ a, a ∈ f.range
  intro a
  refine Matrix.SL2.transvection_induction (F := ZMod 5) (· ∈ f.range) ?_
    (fun _ _ => mul_mem) a
  intro i j hij c
  let z : ℤ := 6 * (c.val : ℤ)
  have h2 : (z : ZMod 2) = 0 := by
    change ((6 * (c.val : ℤ) : ℤ) : ZMod 2) = 0
    rw [Int.cast_mul, show ((6 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
  have h5 : (z : ZMod 5) = c := by
    change ((6 * (c.val : ℤ) : ℤ) : ZMod 5) = c
    rw [Int.cast_mul, show ((6 : ℤ) : ZMod 5) = 1 by decide, one_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨⟨SpecialLinearGroup.transvection hij z, ?_⟩, ?_⟩
  · change reduceSL 2 (SpecialLinearGroup.transvection hij z) = 1
    rw [reduce_transvection, h2, SpecialLinearGroup.transvection_coeff_zero]
  · change reduceSL 5 (SpecialLinearGroup.transvection hij z) = _
    rw [reduce_transvection, h5]

lemma levelTwo_deep (n : ℕ) : ∃ g ∈ derivedSeries LevelTwo n, g ≠ 1 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let T := SpecialLinearGroup (Fin 2) (ZMod 5)
  have hp : commutator T = ⊤ :=
    Matrix.SL2.commutator_eq_top (a := (2 : ZMod 5)) (by decide) (by decide)
  have ht : ∀ d, derivedSeries T d = ⊤ := by
    intro d
    induction d with
    | zero => exact derivedSeries_zero T
    | succ d ih => rw [derivedSeries_succ, ih]; exact hp
  let t : T := SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide) 1
  have hn : t ≠ 1 := by
    intro h
    have he := congrArg (fun x : T => x.val 0 1) h
    simp [t, SpecialLinearGroup.transvection_coe, Matrix.single] at he
  have hmt : t ∈ (derivedSeries LevelTwo n).map (reduceLevelTwo 5) := by
    rw [map_derivedSeries_eq reduce_five_surjective, ht]
    trivial
  obtain ⟨g, hg, he⟩ := hmt
  exact ⟨g, hg, fun h => hn (by simpa [h] using he.symm)⟩

lemma reduce_eq_one_iff (m : ℕ) (g : SL2Z) :
    reduceSL m g = 1 ↔ ∀ i j, (m : ℤ) ∣ g.val i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  constructor
  · intro h i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    have he := congrArg (fun x : SpecialLinearGroup (Fin 2) (ZMod m) => x.val i j) h
    change (g.val i j : ZMod m) = _ at he
    simpa [Matrix.one_apply, apply_ite] using he
  · intro h
    apply Subtype.ext
    ext i j
    have he := h i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at he
    change (g.val i j : ZMod m) = _
    simpa [Matrix.one_apply, apply_ite] using he

lemma levelTwo_separates (g : LevelTwo) (hg : g ≠ 1) :
    ∃ k : ℕ, reduceLevelTwo (2 ^ k) g ≠ 1 := by
  classical
  have he : ¬ ∀ i j, g.val.val i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    intro h
    apply hg
    exact Subtype.ext (Subtype.ext (Matrix.ext h))
  obtain ⟨i, hi⟩ := not_forall.mp he
  obtain ⟨j, hij⟩ := not_forall.mp hi
  let a := g.val.val i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  have ha : a ≠ 0 := sub_ne_zero.mpr hij
  refine ⟨a.natAbs + 1, fun h => ?_⟩
  have hd : ((2 ^ (a.natAbs + 1) : ℕ) : ℤ) ∣ a := (reduce_eq_one_iff _ _).mp h i j
  have hnat : 2 ^ (a.natAbs + 1) ∣ a.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hnat
  have hlt : a.natAbs + 1 < 2 ^ (a.natAbs + 1) := Nat.lt_pow_self (by decide)
  omega

/-- The commutator gains a power of 2 because the matrix difference of the two products
is the difference of products of the deviations from the identity. -/
lemma commutator_congruence (a : ℕ) (g h : SL2Z)
    (hg : reduceSL (2 ^ (a + 1)) g = 1) (hh : reduceSL (2 ^ (a + 1)) h = 1) :
    reduceSL (2 ^ (a + 2)) ⁅g, h⁆ = 1 := by
  have hg' := (reduce_eq_one_iff _ _).mp hg
  have hh' := (reduce_eq_one_iff _ _).mp hh
  let A : Matrix (Fin 2) (Fin 2) ℤ := g.val - 1
  let B : Matrix (Fin 2) (Fin 2) ℤ := h.val - 1
  have hd (i j : Fin 2) : ((2 ^ (a + 2) : ℕ) : ℤ) ∣ (A * B) i j - (B * A) i j := by
    have hf (i j k : Fin 2) :
        ((2 ^ (a + 2) : ℕ) : ℤ) ∣ A i k * B k j ∧
        ((2 ^ (a + 2) : ℕ) : ℤ) ∣ B i k * A k j := by
      have hs : ((2 ^ (a + 2) : ℕ) : ℤ) ∣
          ((2 ^ (a + 1) : ℕ) : ℤ) * ((2 ^ (a + 1) : ℕ) : ℤ) := by
        push_cast
        rw [← pow_add]
        exact pow_dvd_pow _ (by omega)
      exact ⟨hs.trans (mul_dvd_mul (hg' i k) (hh' k j)),
        hs.trans (mul_dvd_mul (hh' i k) (hg' k j))⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_sub (dvd_add (hf i j 0).1 (hf i j 1).1) (dvd_add (hf i j 0).2 (hf i j 1).2)
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, ← map_mul, ← map_mul]
  apply Subtype.ext
  ext i j
  have hsub : g.val * h.val - h.val * g.val = A * B - B * A := by
    dsimp [A, B]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  have he : ((2 ^ (a + 2) : ℕ) : ℤ) ∣ (g.val * h.val) i j - (h.val * g.val) i j := by
    change ((2 ^ (a + 2) : ℕ) : ℤ) ∣ (g.val * h.val - h.val * g.val) i j
    rw [hsub]
    exact hd i j
  change ((g.val * h.val) i j : ZMod (2 ^ (a + 2))) =
    ((h.val * g.val) i j : ZMod (2 ^ (a + 2)))
  exact sub_eq_zero.mp (by
    rw [← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he)

lemma levelTwo_congruence (d : ℕ) :
    derivedSeries LevelTwo d ≤ (reduceLevelTwo (2 ^ (d + 1))).ker := by
  induction d with
  | zero =>
    intro x _
    exact x.property
  | succ d ih =>
    rw [derivedSeries_succ]
    refine Subgroup.commutator_le.mpr fun g hg h hh => ?_
    change reduceSL (2 ^ (d + 2)) ⁅g.val, h.val⁆ = 1
    exact commutator_congruence d g.val h.val (ih hg) (ih hh)

/-- Reductions modulo powers of 2 give finite solvable images detecting any derived term. -/
lemma finite_solvable_with_deep_quotient (n : ℕ) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : Group.IsSolvable Q) (q : LevelTwo →* Q),
      Function.Surjective q ∧ derivedSeries Q n ≠ ⊥ := by
  obtain ⟨g, hg, hne⟩ := levelTwo_deep n
  obtain ⟨k, hk⟩ := levelTwo_separates g hne
  let f := reduceLevelTwo (2 ^ (k + 1))
  let q : LevelTwo →* f.range := f.rangeRestrict
  have hf : f g ≠ 1 := by
    intro h
    have hd := (reduce_eq_one_iff _ _).mp h
    apply hk
    apply (reduce_eq_one_iff _ _).mpr
    intro i j
    exact (by
      push_cast
      exact pow_dvd_pow (2 : ℤ) (by omega) :
        ((2 ^ k : ℕ) : ℤ) ∣ ((2 ^ (k + 1) : ℕ) : ℤ)).trans (hd i j)
  have hsol : Group.IsSolvable f.range := by
    refine ⟨⟨k, ?_⟩⟩
    rw [← map_derivedSeries_eq (f := q) f.rangeRestrict_surjective]
    exact (Subgroup.map_eq_bot_iff _).mpr
      (fun x hx => Subtype.ext (levelTwo_congruence k hx))
  refine ⟨f.range, inferInstance, inferInstance, hsol, q, f.rangeRestrict_surjective, ?_⟩
  intro hn
  have hmem : q g ∈ derivedSeries f.range n := by
    rw [← map_derivedSeries_eq f.rangeRestrict_surjective]
    exact Subgroup.mem_map_of_mem q hg
  have hqg : q g = 1 := Subgroup.mem_bot.mp (hn ▸ hmem)
  exact hf (congrArg (fun x : f.range => x.val) hqg)

end

end Counterexample383767

namespace Counterexample383767

open Subgroup
open scoped commutatorElement

noncomputable section

abbrev AltFive := alternatingGroup (Fin 5)

variable {F Q : Type} [Group F] [Group Q]

def diagonalTuples (Q : Type*) [Group Q] : Subgroup (Fin 5 → Q) where
  carrier := {x | ∀ i j, x i = x j}
  one_mem' := fun _ _ => rfl
  mul_mem' {a b} ha hb i j := by
    change a i * b i = a j * b j
    rw [ha i j, hb i j]
  inv_mem' {a} ha i j := by
    change (a i)⁻¹ = (a j)⁻¹
    rw [ha i j]

/-- The tuples whose entries all have the same image in the quotient. -/
def fiber (f : F →* Q) : Subgroup (Fin 5 → F) :=
  (diagonalTuples Q).comap (MonoidHom.piMap (fun _ : Fin 5 => f))

lemma fiber_eq (f : F →* Q) (x : fiber f) (i j : Fin 5) :
    f (x.val i) = f (x.val j) := x.property i j

def fiberAction (f : F →* Q) : AltFive →* MulAut (fiber f) where
  toFun σ :=
    { toFun := fun x => ⟨fun i => x.val (σ.val.symm i),
          fun i j => fiber_eq f x _ _⟩
      invFun := fun x => ⟨fun i => x.val (σ.val i),
          fun i j => fiber_eq f x _ _⟩
      left_inv := fun x => Subtype.ext (funext fun i => by simp)
      right_inv := fun x => Subtype.ext (funext fun i => by simp)
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev Assembled (f : F →* Q) := SemidirectProduct (fiber f) AltFive (fiberAction f)

def commonImage (f : F →* Q) : Assembled f →* Q where
  toFun x := f (x.left.val 0)
  map_one' := f.map_one
  map_mul' x y := by
    change f (x.left.val 0 * y.left.val (x.right.val.symm 0)) =
      f (x.left.val 0) * f (y.left.val 0)
    rw [map_mul, fiber_eq f y.left (x.right.val.symm 0) 0]

lemma commonImage_surjective (f : F →* Q) (hf : Function.Surjective f) :
    Function.Surjective (commonImage f) := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨SemidirectProduct.inl (φ := fiberAction f) ⟨fun _ => x, fun _ _ => rfl⟩, rfl⟩

lemma assembled_fg (f : F →* Q) [Group.FG F] [Finite Q] : Group.FG (Assembled f) := by
  let u := MonoidHom.piMap (fun _ : Fin 5 => f)
  have : (fiber f).FiniteIndex := Subgroup.finiteIndex_of_le (H := u.ker) fun x hx => by
    change u x ∈ diagonalTuples Q
    rw [MonoidHom.mem_ker.mp hx]
    exact (diagonalTuples Q).one_mem
  let l := SemidirectProduct.inl (φ := fiberAction f)
  let r := SemidirectProduct.inr (φ := fiberAction f)
  have ht : l.range ⊔ r.range = ⊤ := by
    apply top_unique
    intro x _
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    exact mul_mem ((le_sup_left : l.range ≤ l.range ⊔ r.range) ⟨x.left, rfl⟩)
      ((le_sup_right : r.range ≤ l.range ⊔ r.range) ⟨x.right, rfl⟩)
  apply Group.fg_def.mpr
  rw [← ht]
  exact ((Group.fg_iff_subgroup_fg _).mp inferInstance).sup
    ((Group.fg_iff_subgroup_fg _).mp inferInstance)

def kernelTuples (f : F →* Q) : (Fin 5 → f.ker) →* fiber f where
  toFun x := ⟨fun i => (x i).val, fun i j =>
    (MonoidHom.mem_ker.mp (x i).property).trans (MonoidHom.mem_ker.mp (x j).property).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma kernelTuples_permute (f : F →* Q) (σ : AltFive) (i : Fin 5) (x : f.ker) :
    fiberAction f σ (kernelTuples f (Pi.mulSingle i x)) =
      kernelTuples f (Pi.mulSingle (σ.val i) x) := by
  apply Subtype.ext
  funext j
  change ((Pi.mulSingle i x : Fin 5 → f.ker) (σ.val.symm j)).val =
    ((Pi.mulSingle (σ.val i) x : Fin 5 → f.ker) j).val
  by_cases h : σ.val i = j
  · subst j
    rw [Equiv.symm_apply_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · have h' : σ.val.symm j ≠ i := fun he => h (by rw [← he, Equiv.apply_symm_apply])
    rw [Pi.mulSingle_eq_of_ne h', Pi.mulSingle_eq_of_ne (Ne.symm h)]

def permutationClosure (f : F →* Q) : Subgroup (Assembled f) :=
  Subgroup.normalClosure (Set.range (SemidirectProduct.inr (φ := fiberAction f)))

instance permutationClosure_normal (f : F →* Q) : (permutationClosure f).Normal :=
  Subgroup.normalClosure_normal

/-- Every derived term contains the perfect permutation subgroup and its normal closure. -/
lemma permutationClosure_le (f : F →* Q) (n : ℕ) :
    permutationClosure f ≤ derivedSeries (Assembled f) n := by
  have : Group.IsPerfect AltFive := ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  let r := SemidirectProduct.inr (φ := fiberAction f)
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨s, rfl⟩
  have h : s ∈ derivedSeries AltFive n := by
    rw [Group.IsPerfect.derivedSeries_eq_top]
    exact Subgroup.mem_top _
  exact map_derivedSeries_le_derivedSeries r n (Subgroup.mem_map_of_mem r h)

/-- Killing the permutations identifies all five coordinate copies of the kernel.
Distinct copies commute before taking the quotient, so their common image is abelian. -/
lemma kernel_images_commute (f : F →* Q) {a b : Assembled f}
    (ha : commonImage f a = 1) (hb : commonImage f b = 1) :
    Commute (QuotientGroup.mk' (permutationClosure f) a)
      (QuotientGroup.mk' (permutationClosure f) b) := by
  let z := QuotientGroup.mk' (permutationClosure f)
  let l := SemidirectProduct.inl (φ := fiberAction f)
  let r := SemidirectProduct.inr (φ := fiberAction f)
  have hz (σ : AltFive) : z (r σ) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨σ, rfl⟩)
  let h := z.comp (l.comp (kernelTuples f))
  have hperm (σ : AltFive) (i : Fin 5) (x : f.ker) :
      h (Pi.mulSingle i x) = h (Pi.mulSingle (σ.val i) x) := by
    have he := congrArg z (SemidirectProduct.inl_aut (φ := fiberAction f) σ
      (kernelTuples f (Pi.mulSingle i x)))
    rw [kernelTuples_permute, map_mul, map_mul] at he
    change h (Pi.mulSingle (σ.val i) x) =
      z (r σ) * h (Pi.mulSingle i x) * z (r σ⁻¹) at he
    simpa only [hz, one_mul, mul_one] using he.symm
  have : MulAction.IsPretransitive AltFive (Fin 5) :=
    alternatingGroup.isPretransitive_of_three_le_card _ (by simp)
  have hcoord (i j : Fin 5) (x : f.ker) :
      h (Pi.mulSingle i x) = h (Pi.mulSingle j x) := by
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq AltFive i j
    change σ.val i = j at hσ
    simpa only [hσ] using hperm σ i x
  let h0 := h.comp (MonoidHom.mulSingle (fun _ : Fin 5 => f.ker) 0)
  have hr (x : Fin 5 → f.ker) : h x ∈ h0.range := by
    change x ∈ h0.range.comap h
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    exact ⟨x i, (hcoord i 0 (x i)).symm⟩
  have he (g : Assembled f) (hg : commonImage f g = 1) : ∃ x, h x = z g := by
    let x : Fin 5 → f.ker := fun i => ⟨g.left.val i, (fiber_eq f g.left i 0).trans hg⟩
    have hx : kernelTuples f x = g.left := Subtype.ext rfl
    refine ⟨x, ?_⟩
    have hz' := congrArg z (SemidirectProduct.inl_left_mul_inr_right g)
    rw [map_mul] at hz'
    change z (l g.left) * z (r g.right) = z g at hz'
    change z (l (kernelTuples f x)) = z g
    simpa only [hx, hz, mul_one] using hz'
  obtain ⟨x, hx⟩ := he a ha
  obtain ⟨y, hy⟩ := he b hb
  obtain ⟨x0, hx0⟩ := hr x
  obtain ⟨y0, hy0⟩ := hr y
  change Commute (z a) (z b)
  rw [← hx, ← hy, ← hx0, ← hy0]
  change Commute (h (Pi.mulSingle (0 : Fin 5) x0)) (h (Pi.mulSingle (0 : Fin 5) y0))
  rw [hcoord 0 1 y0]
  exact (Pi.mulSingle_commute (show (0 : Fin 5) ≠ 1 by decide) x0 y0).map h

lemma assembled_stabilizes (f : F →* Q) [Group.IsSolvable Q] :
    ∃ m, OMA.S_mo_383767.StabilizesAt (Assembled f) m := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := Q)
  have hn' : derivedSeries (Assembled f) n ≤ (commonImage f).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    have h := map_derivedSeries_le_derivedSeries (commonImage f) n
      (Subgroup.mem_map_of_mem (commonImage f) hx)
    exact Subgroup.mem_bot.mp (hn ▸ h)
  have hs : derivedSeries (Assembled f) (n + 1) ≤ permutationClosure f := by
    rw [derivedSeries_succ]
    refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (permutationClosure f) ⁅a, b⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (kernel_images_commute f (hn' ha) (hn' hb))
  have h1 := le_antisymm hs (permutationClosure_le f (n + 1))
  have h2 := le_antisymm ((derivedSeries_antitone _ (Nat.le_succ _)).trans hs)
    (permutationClosure_le f (n + 1 + 1))
  exact ⟨n + 1, h2.trans h1.symm⟩

end

end Counterexample383767
namespace Counterexample383767

open Matrix
open scoped commutatorElement

noncomputable section

abbrev Plane := Fin 2 → ℚ

abbrev Blocks := Fin 5 → Plane

def levelTwoLinear : LevelTwo →* (Plane ≃ₗ[ℚ] Plane) :=
  SpecialLinearGroup.toLin'.comp
    ((SpecialLinearGroup.map (Int.castRingHom ℚ)).comp LevelTwo.subtype)

lemma levelTwoLinear_injective : Function.Injective levelTwoLinear :=
  SpecialLinearGroup.toLin'_injective.comp
    (SpecialLinearGroup.map_intCast_injective.comp Subtype.val_injective)

variable {F Q : Type} [Group F] [Group Q]

/-- Act on five two-dimensional blocks, first permuting them and then applying the
linear map for each block. -/
def blockRep (ρ : F →* (Plane ≃ₗ[ℚ] Plane)) (f : F →* Q) :
    Assembled f →* (Blocks ≃ₗ[ℚ] Blocks) where
  toFun g :=
    (LinearEquiv.funCongrLeft ℚ Plane g.right.val.symm).trans
      (LinearEquiv.piCongrRight fun i => ρ (g.left.val i))
  map_one' := by
    apply LinearEquiv.ext
    intro v
    funext i
    change ρ 1 (v i) = v i
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    funext i
    change ρ (g.left.val i * h.left.val (g.right.val.symm i))
        (v (h.right.val.symm (g.right.val.symm i))) =
      ρ (g.left.val i) (ρ (h.left.val (g.right.val.symm i))
        (v (h.right.val.symm (g.right.val.symm i))))
    rw [map_mul]
    rfl

lemma blockRep_apply (ρ : F →* (Plane ≃ₗ[ℚ] Plane)) (f : F →* Q)
    (g : Assembled f) (v : Blocks) (i : Fin 5) :
    blockRep ρ f g v i = ρ (g.left.val i) (v (g.right.val.symm i)) := rfl

lemma blockRep_injective (ρ : F →* (Plane ≃ₗ[ℚ] Plane)) (hρ : Function.Injective ρ)
    (f : F →* Q) : Function.Injective (blockRep ρ f) := by
  intro g h he
  have heval (v : Blocks) (i : Fin 5) :
      ρ (g.left.val i) (v (g.right.val.symm i)) =
        ρ (h.left.val i) (v (h.right.val.symm i)) := by
    simpa only [blockRep_apply] using congrArg (fun e : Blocks ≃ₗ[ℚ] Blocks => e v i) he
  -- Vectors supported on a single block determine the permutation.
  have hperm : g.right = h.right := by
    apply Subtype.ext
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro i
    by_contra hn
    let v : Blocks := Pi.single (g.right.val.symm i) fun _ => (1 : ℚ)
    have hz := heval v i
    dsimp only [v] at hz
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hn), map_zero] at hz
    have hp := (ρ (g.left.val i)).injective (hz.trans (map_zero _).symm)
    exact one_ne_zero (congrFun hp (0 : Fin 2))
  apply SemidirectProduct.ext
  · apply Subtype.ext
    funext i
    apply hρ
    apply LinearEquiv.ext
    intro v
    exact heval (fun _ => v) i
  · exact hperm

def blockCoordinates : (Fin 10 → ℚ) ≃ₗ[ℚ] Blocks :=
  (LinearEquiv.funCongrLeft ℚ ℚ finProdFinEquiv).trans (LinearEquiv.curry ℚ ℚ (Fin 5) (Fin 2))

def blockMatrix : (Blocks ≃ₗ[ℚ] Blocks) ≃* GL (Fin 10) ℚ :=
  ((GeneralLinearGroup.toLin' ((Pi.basisFun ℚ (Fin 10)).map blockCoordinates)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℚ Blocks)).symm

def assembledMatrix (f : LevelTwo →* Q) : Assembled f →* GL (Fin 10) ℚ :=
  blockMatrix.toMonoidHom.comp (blockRep levelTwoLinear f)

lemma assembledMatrix_injective (f : LevelTwo →* Q) : Function.Injective (assembledMatrix f) :=
  blockMatrix.injective.comp (blockRep_injective _ levelTwoLinear_injective f)

lemma stable_push {H J : Type} [Group H] [Group J] (f : H →* J)
    (hf : Function.Surjective f) {m : ℕ} (h : OMA.S_mo_383767.StabilizesAt H m) :
    OMA.S_mo_383767.StabilizesAt J m := by
  unfold OMA.S_mo_383767.StabilizesAt at h ⊢
  rw [← map_derivedSeries_eq hf, ← map_derivedSeries_eq hf, h]

lemma stable_in_solvable {H : Type} [Group H] [Group.IsSolvable H] {m B : ℕ} (hm : m ≤ B)
    (h : OMA.S_mo_383767.StabilizesAt H m) : derivedSeries H B = ⊥ := by
  have hs (d : ℕ) : derivedSeries H (m + d) = derivedSeries H m := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Nat.add_succ, derivedSeries_succ, ih]
      exact h
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := H)
  have hbot : derivedSeries H (m + n) = ⊥ :=
    le_bot_iff.mp (hn ▸ derivedSeries_antitone H (Nat.le_add_left n m))
  exact le_bot_iff.mp ((derivedSeries_antitone H hm).trans ((hs n).symm.trans hbot).le)

end

end Counterexample383767
open Counterexample383767 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383767.main) := by
  classical
  intro h
  obtain ⟨B, hB⟩ := h 10
  obtain ⟨Q, hQ, hfinite, hsol, f, hf, hdeep⟩ := finite_solvable_with_deep_quotient B
  let e := MonoidHom.ofInjective (assembledMatrix_injective f)
  let G := (assembledMatrix f).range
  have hfgA : Group.FG (Assembled f) := assembled_fg f
  have hfgG : Group.FG G := Group.fg_of_surjective e.surjective
  obtain ⟨k, hk⟩ := assembled_stabilizes f
  have hstabG : ∃ n, OMA.S_mo_383767.StabilizesAt G n :=
    ⟨k, stable_push e.toMonoidHom e.surjective hk⟩
  obtain ⟨m, hm, hst⟩ := hB ℚ G hfgG hstabG
  have hstA := stable_push e.symm.toMonoidHom e.symm.surjective hst
  have hstQ := stable_push (commonImage f) (commonImage_surjective f hf) hstA
  exact hdeep (stable_in_solvable hm hstQ)
