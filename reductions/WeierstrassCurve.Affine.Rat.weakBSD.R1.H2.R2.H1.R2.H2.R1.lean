import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R2.H2
-- Credit: @LiJiaHua1024

/-!
Reduces the existence of a bilinear `AddCircle (1 : ℚ)`-valued pairing detecting every nonzero
2-torsion element of `E.tateShafarevich` to two structural inputs on `E.tateShafarevich`:

1. `H1`: every element of `E.tateShafarevich` has finite additive order (torsion).
2. `H2`: the 2-primary component `AddCommGroup.primaryComponent E.tateShafarevich 2` is finite.

Given `H1` and `H2`, choose `2 ^ N` annihilating the finite 2-primary component `P`, identify
`A / 2^N A ≃+ P` via Bézout on `2 ^ N` and the odd part of each element's order, build a
nondegenerate bilinear pairing `P →+ P →+ AddCircle (1 : ℚ)` from the structure theorem for
finite abelian groups, and pull it back along the projection `A →+ P`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R1

open scoped DirectSum

/-- Every element of `E.tateShafarevich` has finite additive order. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (x : E.tateShafarevich),
    IsOfFinAddOrder x

/-- The 2-primary component of `E.tateShafarevich` is finite. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (AddCommGroup.primaryComponent E.tateShafarevich 2)

lemma finite_group_pairing (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ b : A →+ A →+ AddCircle (1 : ℚ), ∀ x : A, x ≠ 0 → ∃ y, b x y ≠ 0 := by
  classical
  let circleZ (n : ℕ) : ℤ →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.«mk'» (fun j : ℤ ↦ ((j / n : ℚ) : AddCircle (1 : ℚ))) (by simp [add_div])
  let circle (n : ℕ) [NeZero n] : ZMod n →+ AddCircle (1 : ℚ) :=
    ZMod.lift n ⟨circleZ n, by
      change (((n : ℤ) : ℚ) / n : ℚ) = (0 : AddCircle (1 : ℚ))
      rw [Int.cast_natCast, div_self (show (n : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.«ne» n))]
      exact AddCircle.coe_period (1 : ℚ)⟩
  have circle_natCast (n : ℕ) [NeZero n] (j : ℕ) :
      circle n (j : ZMod n) = ((j / n : ℚ) : AddCircle (1 : ℚ)) := by
    dsimp only [circle]
    rw [show (j : ZMod n) = ((j : ℤ) : ZMod n) by simp, ZMod.lift_coe]
    change (((j : ℤ) : ℚ) / n : ℚ) = ((j / n : ℚ) : AddCircle (1 : ℚ))
    rw [Int.cast_natCast]
  have circle_injective (n : ℕ) [NeZero n] : Function.Injective (circle n) := by
    intro x y h
    have hc (z : ZMod n) : circle n z = ((z.«val» / n : ℚ) : AddCircle (1 : ℚ)) := by
      rw [← circle_natCast n, ZMod.«natCast_zmod_val»]
    rw [hc, hc] at h
    have hp : (0 : ℚ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hin (z : ZMod n) : ((z.«val» : ℚ) / n) ∈ Set.Ico 0 (0 + 1) := by
      constructor
      · positivity
      · rw [zero_add, div_lt_one hp]
        exact_mod_cast z.«val_lt»
    have hxy := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hin x) (hin y)).«mp» h
    exact ZMod.«val_injective» n (by exact_mod_cast (div_left_inj' hp.«ne'»).«mp» hxy)
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let : ∀ i, NeZero (n i) := fun i ↦ ⟨(lt_trans Nat.«zero_lt_one» (hn i)).«ne'»⟩
  let b : A →+ A →+ AddCircle (1 : ℚ) :=
    { toFun := fun x ↦ { toFun := fun y ↦ ∑ i, circle (n i) (e x i * e y i)
                         map_zero' := by simp
                         map_add' := by simp [mul_add, Finset.«sum_add_distrib»] }
      map_zero' := by ext y; simp
      map_add' := by intro x y; ext z; simp [add_mul, Finset.«sum_add_distrib»] }
  refine ⟨b, fun x hx ↦ ?_⟩
  have hex : ∃ i, e x i ≠ 0 := by
    by_contra! H
    apply hx
    apply e.injective
    ext i
    simpa using H i
  obtain ⟨i, hi⟩ := hex
  refine ⟨e.symm (DirectSum.«of» (fun i ↦ ZMod (n i)) i 1), ?_⟩
  change (∑ j, circle (n j) (e x j * (e (e.symm _)) j)) ≠ 0
  rw [e.apply_symm_apply, Finset.«sum_eq_single» i]
  · simpa [DirectSum.«of_apply», map_eq_zero_iff _ (circle_injective (n i))] using hi
  · intro j _ hj
    simp [DirectSum.«of_apply», hj.symm]
  · simp

lemma exists_project_primary (A : Type*) [AddCommGroup A]
    (hA : ∀ x : A, IsOfFinAddOrder x)
    (hp : Finite (AddCommGroup.primaryComponent A 2)) :
    ∃ p : A →+ AddCommGroup.primaryComponent A 2,
      ∀ x : AddCommGroup.primaryComponent A 2, p x.«val» = x := by
  classical
  let P := AddCommGroup.primaryComponent A 2
  have hm (x : P) : ∃ k : ℕ, (2 ^ k : ℕ) • x.«val» = 0 := x.«property»
  choose k hk using hm
  obtain ⟨N, hN⟩ := (Set.finite_range k).bddAbove
  have killed (x : P) : (2 ^ N : ℕ) • x.«val» = 0 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hN (Set.mem_range_self x))
    rw [hj, Nat.«add_comm» (k x) j, pow_add, mul_nsmul', hk, nsmul_zero]
  let R := (nsmulAddMonoidHom (α := A) (2 ^ N)).range
  let q := QuotientAddGroup.«mk'» R
  let f := q.comp P.subtype
  have inj : Function.Injective f := by
    apply (AddMonoidHom.«ker_eq_bot_iff» f).«mp»
    apply le_antisymm _ bot_le
    intro x hx
    change q x.«val» = 0 at hx
    obtain ⟨y, hy⟩ := (QuotientAddGroup.«eq_zero_iff» x.«val»).«mp» hx
    change (2 ^ N : ℕ) • y = x.«val» at hy
    have hyP : y ∈ P := ⟨2 * N, by
      rw [show 2 * N = N + N by omega, pow_add, mul_nsmul, hy, killed x]⟩
    exact Subtype.ext (hy.symm.trans (killed ⟨y, hyP⟩))
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨a, rfl⟩ := QuotientAddGroup.«mk'_surjective» R z
    obtain ⟨d, m, hm, hdm⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (hA a).«addOrderOf_pos».ne' 2 (by decide)
    have hkill : (2 ^ d * m : ℕ) • a = 0 := hdm ▸ addOrderOf_nsmul_eq_zero a
    have hc : Nat.Coprime (2 ^ N) m := (Nat.«prime_two».coprime_iff_not_dvd.mpr hm).«pow_left» N
    obtain ⟨r, s, hrs⟩ := hc.«isCoprime»
    let x := s • m • a
    have hx : x ∈ P := ⟨d, by
      change (2 ^ d : ℕ) • s • m • a = 0
      rw [smul_comm (2 ^ d : ℕ) s, ← mul_nsmul', hkill, smul_zero]⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    change q x = q a
    have hdecomp : a = r • (2 ^ N : ℕ) • a + x := by
      change a = r • (2 ^ N : ℕ) • a + s • m • a
      rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, hrs, one_zsmul]
    have hqa : q ((2 ^ N : ℕ) • a) = 0 :=
      (QuotientAddGroup.«eq_zero_iff» _).mpr ⟨a, rfl⟩
    symm
    calc
      q a = q (r • (2 ^ N : ℕ) • a + x) := congrArg q hdecomp
      _ = q x := by rw [map_add, map_zsmul, hqa, smul_zero, zero_add]
  let e := AddEquiv.«ofBijective» f ⟨inj, surj⟩
  exact ⟨e.symm.toAddMonoidHom.comp q, fun x ↦ e.symm_apply_apply x⟩

lemma pairing_of_finite_primary (A : Type*) [AddCommGroup A]
    (hA : ∀ x : A, IsOfFinAddOrder x) (hf : Finite (AddCommGroup.primaryComponent A 2)) :
    ∃ b : A →+ A →+ AddCircle (1 : ℚ),
      ∀ x : A, (2 : ℕ) • x = 0 → x ≠ 0 → ∃ y, b x y ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_project_primary A hA hf
  obtain ⟨c, hc⟩ := finite_group_pairing (AddCommGroup.primaryComponent A 2)
  let b : A →+ A →+ AddCircle (1 : ℚ) :=
    { toFun := fun x ↦ (c (p x)).comp p
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }
  refine ⟨b, fun x hx hh ↦ ?_⟩
  let u : AddCommGroup.primaryComponent A 2 := ⟨x, ⟨1, by simpa only [pow_one] using hx⟩⟩
  have hu : p x = u := hp u
  obtain ⟨v, hv⟩ := hc u fun h ↦ hh (congrArg Subtype.«val» h)
  refine ⟨v.«val», ?_⟩
  change c (p x) (p v.«val») ≠ 0
  rwa [hu, hp]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2.H2 := by
  intro htor hfin E _
  exact pairing_of_finite_primary E.tateShafarevich (htor E) (hfin E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R1
