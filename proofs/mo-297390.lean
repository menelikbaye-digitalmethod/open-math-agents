import OMAStatements.S_mo_297390
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.LaurentSeries

-- Problem: naturality of the Milnor K-theory boundary map (MathOverflow 297390)
-- Upstream: formal-conjectures statements/mo-297390.lean (declaration OMA.S_mo_297390.main)
-- Credit: @yhay81
-- Disproof: naturality fails for ramified extensions. Take F = ℚ((t)) with the t-adic valuation and
-- residue field ℚ, and the embedding t ↦ t^2 of F into itself (ramification index 2). For n = 0,
-- ∂(K_1(φ){t}) = ∂{t^2} = 2·[pt] in K_0(ℚ) ≅ ℤ, while K_0(φ̄)(∂{t}) = [pt].

namespace OMA.P297390

open OMA.S_mo_297390

abbrev K := HahnSeries ℤ ℚ

theorem order_coe {x : K} (hx : x ≠ 0) : ((x.order : ℤ) : WithTop ℤ) = x.orderTop :=
  HahnSeries.order_eq_orderTop_of_ne_zero hx

theorem order_mul' {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : (x * y).order = x.order + y.order := by
  apply HahnSeries.order_mul_of_ne_zero
  exact mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hx) (HahnSeries.leadingCoeff_ne_zero.2 hy)

/-- The valuation ring of the `t`-adic valuation. -/
def VR : Subring K where
  carrier := {x | (0 : WithTop ℤ) ≤ x.orderTop}
  zero_mem' := by simp
  one_mem' := by simp [HahnSeries.orderTop_one]
  add_mem' := by
    intro a b ha hb
    have ha' : (0 : WithTop ℤ) ≤ a.orderTop := ha
    have hb' : (0 : WithTop ℤ) ≤ b.orderTop := hb
    have := HahnSeries.min_orderTop_le_orderTop_add (x := a) (y := b)
    exact le_trans (le_inf ha' hb') this
  neg_mem' := by
    intro a ha
    simpa [HahnSeries.orderTop_neg] using ha
  mul_mem' := by
    intro a b ha hb
    show (0 : WithTop ℤ) ≤ (a * b).orderTop
    have ha' : (0 : WithTop ℤ) ≤ a.orderTop := ha
    have hb' : (0 : WithTop ℤ) ≤ b.orderTop := hb
    rw [HahnSeries.orderTop_mul]
    simpa using add_le_add ha' hb'

theorem mem_VR (x : K) : x ∈ VR ↔ (0 : WithTop ℤ) ≤ x.orderTop := Iff.rfl

theorem coeff_zero_mul (x y : K) (hx : (0 : WithTop ℤ) ≤ x.orderTop)
    (hy : (0 : WithTop ℤ) ≤ y.orderTop) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rcases eq_or_lt_of_le hx with hx0 | hx0
  · rcases eq_or_lt_of_le hy with hy0 | hy0
    · have hxne : x ≠ 0 := by
        intro h; rw [h, HahnSeries.orderTop_zero] at hx0; exact WithTop.coe_ne_top hx0
      have hyne : y ≠ 0 := by
        intro h; rw [h, HahnSeries.orderTop_zero] at hy0; exact WithTop.coe_ne_top hy0
      have ho : x.order = 0 := by
        have := order_coe hxne; rw [← hx0] at this; exact_mod_cast this
      have ho' : y.order = 0 := by
        have := order_coe hyne; rw [← hy0] at this; exact_mod_cast this
      have h := HahnSeries.coeff_mul_order_add_order x y
      rw [ho, ho', add_zero] at h
      rw [h, HahnSeries.leadingCoeff_of_ne_zero hxne, HahnSeries.leadingCoeff_of_ne_zero hyne]
      congr 1
      · congr 1; rw [WithTop.untop_eq_iff]; exact hx0.symm
      · congr 1; rw [WithTop.untop_eq_iff]; exact hy0.symm
    · have h1 : y.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop hy0
      have h2 : (x * y).coeff 0 = 0 := by
        apply HahnSeries.coeff_eq_zero_of_lt_orderTop
        rw [HahnSeries.orderTop_mul]
        calc ((0 : ℤ) : WithTop ℤ) = 0 + 0 := by simp
          _ < x.orderTop + y.orderTop := by
            rcases eq_or_ne x 0 with h | h
            · simp [h]
            exact WithTop.add_lt_add_of_le_of_lt (by simp) hx hy0
      rw [h1, h2, mul_zero]
  · have h1 : x.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop hx0
    have h2 : (x * y).coeff 0 = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      rw [HahnSeries.orderTop_mul]
      calc ((0 : ℤ) : WithTop ℤ) = 0 + 0 := by simp
        _ < x.orderTop + y.orderTop := by
          rcases eq_or_ne y 0 with h | h
          · simp [h]
          exact WithTop.add_lt_add_of_lt_of_le (by simp) hx0 hy
    rw [h1, h2, zero_mul]

/-- The residue map: the constant coefficient. -/
def resK : VR →+* ℚ where
  toFun x := x.1.coeff 0
  map_one' := by simp
  map_mul' x y := coeff_zero_mul x.1 y.1 x.2 y.2
  map_zero' := by simp
  map_add' x y := by simp


theorem mem_VR_iff (x : K) : x ∈ VR ↔ x = 0 ∨ ∃ hx : x ≠ 0, 0 ≤ (Units.mk0 x hx : K).order := by
  rw [mem_VR]
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  simp only [h, false_or, Units.val_mk0, ne_eq, not_false_eq_true, exists_true_left]
  rw [← order_coe h]
  exact WithTop.coe_le_coe

/-- The `t`-adic discrete valuation data on `ℚ((t))` with residue field `ℚ`. -/
noncomputable def D : DVData K ℚ where
  v u := (u : K).order
  v_one := by simp
  v_mul a b := by
    simp only [Units.val_mul]
    exact order_mul' a.ne_zero b.ne_zero
  v_surj n := ⟨Units.mk0 (HahnSeries.single n (1 : ℚ)) (by simp), by simp⟩
  v_add a b h := by
    simp only [Units.val_mk0]
    exact HahnSeries.min_order_le_order_add h
  valRing := VR
  mem_valRing := mem_VR_iff
  res := resK
  res_surj r := ⟨⟨HahnSeries.C r, by
      rw [mem_VR, HahnSeries.C_apply]; exact HahnSeries.orderTop_single_le⟩, by
      show (HahnSeries.C r).coeff 0 = r
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]⟩
  res_eq_zero x := by
    obtain ⟨x, hx⟩ := x
    show x.coeff 0 = 0 ↔ _
    rw [mem_VR] at hx
    rcases eq_or_ne x 0 with h | h
    · simp [h]
    simp only [h, false_or, Units.val_mk0, ne_eq, not_false_eq_true, exists_true_left]
    have ho := order_coe h
    have h0 : 0 ≤ x.order := by rw [← ho] at hx; exact_mod_cast hx
    constructor
    · intro hc
      rcases eq_or_lt_of_le h0 with h1 | h1
      · rw [h1] at hc
        exact absurd (HahnSeries.coeff_order_eq_zero.1 hc) h
      · exact h1
    · intro h1
      exact HahnSeries.coeff_eq_zero_of_lt_order h1

def dbl : ℤ →+ ℤ := AddMonoidHom.mulLeft 2

theorem dbl_inj : Function.Injective dbl := by
  intro a b h
  simp only [dbl, AddMonoidHom.coe_mulLeft] at h
  omega

theorem dbl_le (g g' : ℤ) : dbl g ≤ dbl g' ↔ g ≤ g' := by
  simp only [dbl, AddMonoidHom.coe_mulLeft]
  omega

/-- `t ↦ t ^ 2`. -/
noncomputable def phi : K →+* K := HahnSeries.embDomainRingHom dbl dbl_inj dbl_le

theorem phi_coeff (x : K) (a : ℤ) : (phi x).coeff (dbl a) = x.coeff a := by
  simp [phi]

theorem phi_orderTop (x : K) :
    (phi x).orderTop = WithTop.map dbl x.orderTop := by
  simp [phi]

theorem phi_mem (x : K) (hx : x ∈ VR) : phi x ∈ VR := by
  rw [mem_VR] at hx ⊢
  rw [phi_orderTop]
  cases hT : x.orderTop with
  | top => simp
  | coe n =>
    rw [hT] at hx
    simp only [WithTop.map_coe]
    have : (0 : ℤ) ≤ n := by exact_mod_cast hx
    have : (0 : ℤ) ≤ dbl n := by simp [dbl]; omega
    exact_mod_cast this

noncomputable def Phi : DVHom D D where
  toRingHom := phi
  maps_valRing := phi_mem
  resRingHom := RingHom.id ℚ
  res_comm x := by
    show x.1.coeff 0 = (phi x.1).coeff 0
    have := phi_coeff x.1 0
    simp only [map_zero] at this
    exact this.symm


theorem rel_le {n : ℕ} {F : Type} [Field F] {A : Type} [AddCommGroup A]
    (f : FreeAbelianGroup (Fin n → Fˣ) →+ A)
    (h1 : ∀ (x : Fin n → Fˣ) (i : Fin n) (a b : Fˣ),
      f (FreeAbelianGroup.of (Function.update x i (a * b))) =
        f (FreeAbelianGroup.of (Function.update x i a)) +
          f (FreeAbelianGroup.of (Function.update x i b)))
    (h2 : ∀ (x : Fin n → Fˣ) (i j : Fin n), i ≠ j → (x i : F) + (x j : F) = 1 →
      f (FreeAbelianGroup.of x) = 0) :
    MilnorRel n F ≤ f.ker := by
  unfold MilnorRel
  rw [AddSubgroup.closure_le]
  rintro g (⟨x, i, a, b, rfl⟩ | ⟨x, i, j, hij, hs, rfl⟩)
  · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, h1]
    abel
  · exact h2 x i j hij hs

/-- The unit `t`. -/
noncomputable def tU : Kˣ := Units.mk0 (HahnSeries.single 1 (1 : ℚ)) (by simp)

theorem v_tU : D.v tU = 1 := by
  show (HahnSeries.single (1 : ℤ) (1 : ℚ)).order = 1
  simp

theorem v_phi_tU : (phi (tU : K)).order = 2 := by
  show (phi (HahnSeries.single (1 : ℤ) (1 : ℚ))).order = 2
  simp [phi, HahnSeries.embDomain_single, dbl]

/-- The generator of `K_0`. -/
def e0 : MilnorK 0 ℚ := milnorSymbol (Fin.elim0 : Fin 0 → ℚˣ)

theorem sym0_eq (x : Fin 0 → ℚˣ) : milnorSymbol x = e0 := by
  unfold e0
  congr 1
  funext i
  exact i.elim0

/-- `K_0(ℚ) → ℤ`. -/
noncomputable def cnt : MilnorK 0 ℚ →+ ℤ :=
  QuotientAddGroup.lift (MilnorRel 0 ℚ) (FreeAbelianGroup.lift (fun _ => (1 : ℤ)))
    (rel_le _ (fun _ i _ _ => i.elim0) (fun _ i _ _ _ => i.elim0))

theorem cnt_e0 : cnt e0 = 1 := by
  simp [cnt, e0, milnorSymbol]

theorem fin1_eq (i : Fin 1) : i = 0 := Subsingleton.elim _ _

noncomputable def bdK : MilnorK 1 K →+ MilnorK 0 ℚ :=
  QuotientAddGroup.lift (MilnorRel 1 K)
    (FreeAbelianGroup.lift (fun x : Fin 1 → Kˣ => D.v (x 0) • e0))
    (rel_le _ (fun x i a b => by
      obtain rfl := fin1_eq i
      simp only [FreeAbelianGroup.lift_apply_of, Function.update_self]
      rw [D.v_mul]
      exact add_zsmul _ _ _)
      (fun x i j hij _ => absurd (Subsingleton.elim i j) hij))

theorem bdK_sym (x : Fin 1 → Kˣ) : bdK (milnorSymbol x) = D.v (x 0) • e0 := by
  simp [bdK, milnorSymbol]

noncomputable def gmap (x : Fin 1 → Kˣ) : Fin 1 → Kˣ := fun i => Units.map phi.toMonoidHom (x i)

theorem gmap_update (x : Fin 1 → Kˣ) (c : Kˣ) : gmap (Function.update x 0 c) =
    Function.update (gmap x) 0 (Units.map phi.toMonoidHom c) := by
  funext k
  obtain rfl := fin1_eq k
  simp [gmap]

noncomputable def mapHiK : MilnorK 1 K →+ MilnorK 1 K :=
  QuotientAddGroup.map (MilnorRel 1 K) (MilnorRel 1 K) (FreeAbelianGroup.map gmap) (by
    intro y hy
    have := rel_le ((QuotientAddGroup.mk' (MilnorRel 1 K)).comp (FreeAbelianGroup.map gmap))
      (fun x i a b => by
        obtain rfl := fin1_eq i
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, FreeAbelianGroup.map_of_apply,
          gmap_update, map_mul]
        rw [← map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_iff_sub_mem, ← sub_sub]
        apply AddSubgroup.subset_closure
        left
        exact ⟨gmap x, 0, _, _, rfl⟩)
      (fun x i j hij _ => absurd (Subsingleton.elim i j) hij) hy
    simpa [AddMonoidHom.mem_ker, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      using this)

theorem mapHiK_sym (x : Fin 1 → Kˣ) : mapHiK (milnorSymbol x) = milnorSymbol (gmap x) := by
  simp [mapHiK, milnorSymbol]

theorem isMap_hi : IsMilnorMap Phi.toRingHom mapHiK := by
  intro x
  rw [mapHiK_sym]
  rfl

theorem isMap_lo : IsMilnorMap Phi.resRingHom (AddMonoidHom.id (MilnorK 0 ℚ)) := by
  intro x
  rw [sym0_eq, sym0_eq]
  rfl

theorem isBd : IsMilnorBoundary 0 D bdK := by
  constructor
  · intro π hπ u hu
    rw [sym0_eq, bdK_sym]
    simp [hπ]
  · intro u hu
    rw [bdK_sym, hu 0]
    simp

end OMA.P297390

open OMA.S_mo_297390 OMA.P297390 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297390.main) := by
  intro h
  have hc := h 0 K ℚ D K ℚ D Phi mapHiK (AddMonoidHom.id _) bdK bdK isMap_hi isMap_lo isBd isBd
  have e := DFunLike.congr_fun hc (milnorSymbol (fun _ => tU))
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.id_apply] at e
  rw [mapHiK_sym, bdK_sym, bdK_sym, v_tU] at e
  have h2 : D.v (gmap (fun _ => tU) 0) = 2 := v_phi_tU
  rw [h2] at e
  have := congrArg cnt e
  simp [cnt_e0] at this
