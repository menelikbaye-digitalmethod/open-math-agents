import OMAStatements.S_mo_225438

namespace ProjectiveShear
open Set Filter Matrix
open scoped Topology
noncomputable section

abbrev G := SpecialLinearGroup (Fin 3) ℝ
abbrev V := Fin 3 → ℝ
def e (i : Fin 3) : V := Pi.single i 1
def col (g : G) : V := g • e 2
theorem col_apply (g : G) (i : Fin 3) : col g i = g i 2 := by
  change (g.val *ᵥ Pi.single 2 (1:ℝ)) i = _
  simp [Matrix.mulVec_single_one]
theorem col_one : col 1 = e 2 := one_smul G _
theorem col_mul (g k : G) : col (g*k) = g • col k := mul_smul .. 
theorem col_ne (g : G) : col g ≠ 0 := by
  intro h
  have hh := congrArg (fun v : V => g⁻¹ • v) h
  simp only [col,inv_smul_smul,smul_zero] at hh
  have := congrFun hh 2
  norm_num [e] at this

def K : Subgroup G where
  carrier := {g | ∃ c : ℝˣ, col g = (c:ℝ) • e 2}
  one_mem' := ⟨1,by simp [col]⟩
  mul_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨b*a, by rw [col_mul,hb,smul_comm g (b:ℝ),← show col g = g • e 2 from rfl,ha,smul_smul,Units.val_mul]⟩
  inv_mem' := by
    rintro g ⟨a,ha⟩
    refine ⟨a⁻¹,?_⟩
    apply (MulAction.injective g)
    change g • (g⁻¹ • e 2) = g • ((↑a⁻¹ : ℝ) • e 2)
    rw [smul_inv_smul,smul_comm g (↑a⁻¹ : ℝ),← show col g = g • e 2 from rfl,ha,smul_smul]
    simp

theorem memK (g : G) : g ∈ K ↔ col g 0=0 ∧ col g 1=0 := by
  constructor
  · rintro ⟨c,he⟩; simp [he,e,Pi.single_apply,Fin.ext_iff]
  · rintro ⟨h₀,h₁⟩
    have hn : col g 2 ≠ 0 := by
      intro h; apply col_ne g; funext i; fin_cases i <;> assumption
    refine ⟨Units.mk0 _ hn,?_⟩
    funext i; fin_cases i <;> simp [e,Pi.single_apply,Fin.ext_iff,h₀,h₁]
theorem closedK : IsClosed (K : Set G) := by
  have c (i : Fin 3) : Continuous (fun g : G => col g i) := by
    simp only [col_apply]; fun_prop
  rw [show (K : Set G) = {g | col g 0=0} ∩ {g | col g 1=0} from Set.ext memK]
  exact (isClosed_eq (c 0) continuous_const).inter (isClosed_eq (c 1) continuous_const)

def q (g : G) : G ⧸ K := QuotientGroup.mk g
theorem same (g k : G) : q g = q k ↔ ∃ c : ℝˣ, col k = (c:ℝ) • col g := by
  change QuotientGroup.mk g = QuotientGroup.mk k ↔ _
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    rw [col_mul] at hc
    have he := congrArg (fun v : V => g • v) hc
    simpa only [col,smul_inv_smul,smul_comm g (c:ℝ)] using he
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    rw [col_mul,hc,smul_comm g⁻¹ (c:ℝ)]
    exact congrArg ((c:ℝ) • ·) (inv_smul_smul g (e 2))

def u (t : ℝ) : G := SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide) t
def l (t : ℝ) : G := SpecialLinearGroup.transvection (i := 1) (j := 0) (by decide) t
theorem u_act (t : ℝ) (v : V) : u t • v = ![v 0+t*v 1,v 1,v 2] := by
  change (u t).val *ᵥ v = _
  simp only [u,SpecialLinearGroup.transvection_coe,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.single_mulVec_eq]
  ext i; fin_cases i <;> simp [Pi.single_apply,Fin.ext_iff]
theorem l_act (t : ℝ) (v : V) : l t • v = ![v 0,v 1+t*v 0,v 2] := by
  change (l t).val *ᵥ v = _
  simp only [l,SpecialLinearGroup.transvection_coe,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.single_mulVec_eq]
  ext i; fin_cases i <;> simp [Pi.single_apply,Fin.ext_iff]
theorem uK (t : ℝ) : u t ∈ K := by
  rw [memK,col,u_act]; norm_num [e,Pi.single_apply,Fin.ext_iff]

def aut : Multiplicative ℝ →* MulAut G := MulAut.conj.comp
  { toFun := fun t => u t.toAdd
    map_one' := SpecialLinearGroup.transvection_coeff_zero _
    map_mul' := fun _ _ => SpecialLinearGroup.transvection_add .. }
def H : Subgroup (MulAut G) := aut.range
def shear (t : ℝ) : H := ⟨aut (Multiplicative.ofAdd t),⟨_,rfl⟩⟩
theorem shear_apply (t : ℝ) (g : G) : (shear t).val g = u t*g*(u t)⁻¹ := rfl
theorem rep (h : H) : ∃ t : ℝ, h=shear t := by
  obtain ⟨t,ht⟩ := h.property
  exact ⟨t.toAdd,Subtype.ext ht.symm⟩
theorem orbit_col (t : ℝ) (g : G) : col ((shear t).val g) = u t • col g := by
  rw [shear_apply,col_mul]
  have fixed : (u t) • e 2 = e 2 := by
    rw [u_act]; ext i; fin_cases i <;> norm_num [e,Pi.single_apply,Fin.ext_iff]
  have hx : col (u t)⁻¹ = e 2 := by
    change (u t)⁻¹ • e 2 = e 2
    rw [← fixed,inv_smul_smul,fixed]
  rw [hx,mul_smul]; rfl

def locus (L : V →ₗ[ℝ] ℝ) : Set (G ⧸ K) := q '' {g | L (col g)=0}
theorem in_locus (L : V →ₗ[ℝ] ℝ) (g : G) : q g ∈ locus L ↔ L (col g)=0 := by
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨c,hc⟩ := (same k g).mp he
    change L (col k)=0 at hk
    rw [hc,map_smul,hk,smul_zero]
  · exact fun h => ⟨g,h,rfl⟩
theorem closed_locus (L : V →ₗ[ℝ] ℝ) : IsClosed (locus L) := by
  apply (QuotientGroup.isQuotientMap_mk K).isClosed_preimage.mp
  have eqn : q ⁻¹' locus L = {g | L (col g)=0} := Set.ext (in_locus L)
  change IsClosed (q ⁻¹' locus L)
  rw [eqn]
  have hc : Continuous col := continuous_pi (fun i => by simp only [col_apply]; fun_prop)
  exact isClosed_eq (L.continuous_of_finiteDimensional.comp hc) continuous_const
theorem avoid (g : G) (hg : g ∉ K) :
    q 1 ∉ closure (range (fun h : H => q (h.val g))) := by
  suffices ∃ L : V →ₗ[ℝ] ℝ, L (e 2) ≠ 0 ∧ ∀ t : ℝ, L (u t • col g)=0 by
    obtain ⟨L,hL,ho⟩ := this
    intro h
    apply hL
    rw [← col_one,← in_locus]
    apply closure_minimal _ (closed_locus L) h
    rintro _ ⟨a,rfl⟩
    obtain ⟨t,rfl⟩ := rep a
    rw [in_locus,orbit_col]
    exact ho t
  by_cases hb : col g 1 = 0
  · have ha : col g 0 ≠ 0 := fun h => hg ((memK g).mpr ⟨h,hb⟩)
    refine ⟨(col g 0) • LinearMap.proj 2 - (col g 2) • LinearMap.proj 0,?_,?_⟩
    · simpa [e,Pi.single_apply,Fin.ext_iff] using ha
    · intro t; simp [u_act,hb,mul_comm]
  · refine ⟨(col g 1) • LinearMap.proj 2 - (col g 2) • LinearMap.proj 1,?_,?_⟩
    · simpa [e,Pi.single_apply,Fin.ext_iff] using hb
    · intro t; simp [u_act,mul_comm]

def P : G := ⟨!![0,0,1;1,0,0;0,1,0],by norm_num [Matrix.det_fin_three]; change (1:ℝ)*1=1; norm_num⟩
def Q : G := ⟨!![0,1,0;0,0,1;1,0,0],by norm_num [Matrix.det_fin_three]; change (1:ℝ)*1=1; norm_num⟩
theorem colP : col P = e 0 := by funext i; rw [col_apply]; fin_cases i <;> norm_num [P,e,Pi.single_apply,Fin.ext_iff] <;> rfl
theorem colQ : col Q = e 1 := by funext i; rw [col_apply]; fin_cases i <;> norm_num [Q,e,Pi.single_apply,Fin.ext_iff] <;> rfl

theorem distinct : q P ≠ q Q := by
  intro h
  obtain ⟨c,he⟩ := (same P Q).mp h
  rw [colP,colQ] at he
  have := congrFun he 1
  norm_num [e,Pi.single_apply,Fin.ext_iff] at this
theorem first_fixed (t : ℝ) : q ((shear t).val P) = q P := by
  apply (same ..).mpr
  refine ⟨1,?_⟩
  rw [orbit_col,colP,u_act]
  ext i; fin_cases i <;> norm_num [e,Pi.single_apply,Fin.ext_iff]
theorem second_moves {t : ℝ} (ht : t ≠ 0) : q ((shear t).val Q) = q (l t⁻¹*P) := by
  apply (same ..).mpr
  refine ⟨(Units.mk0 t ht)⁻¹,?_⟩
  rw [orbit_col,col_mul,colP,colQ,u_act,l_act]
  ext i; fin_cases i <;> simp [e,Pi.single_apply,Fin.ext_iff,ht]

theorem cont_l : Continuous l := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.single 1 0 t)
  apply continuous_const.add
  apply continuous_matrix
  intro i j
  simp only [Matrix.single_apply]
  split <;> fun_prop
theorem approach : (q P,q P) ∈ closure (range (fun h : H => (q (h.val P),q (h.val Q)))) := by
  have eq0 : l 0=1 := SpecialLinearGroup.transvection_coeff_zero _
  have c : Continuous (fun r : ℝ => q (l r*P)) :=
    QuotientGroup.continuous_mk.comp (cont_l.mul continuous_const)
  have lt : Tendsto (fun t : ℝ => q (l t⁻¹*P)) atTop (𝓝 (q P)) := by
    simpa only [Function.comp_def,eq0,one_mul] using (c.tendsto 0).comp tendsto_inv_atTop_zero
  apply mem_closure_of_tendsto (tendsto_const_nhds.prodMk_nhds lt)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact ⟨shear t,Prod.ext (first_fixed _) (second_moves ht.ne')⟩
end
end ProjectiveShear

open ProjectiveShear in
theorem OMA.solution : type_of% @OMA.S_mo_225438.main := by
  intro h
  have : LocallyCompactSpace (Matrix (Fin 3) (Fin 3) ℝ) := inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℝ))
  have : LocallyCompactSpace G := Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  apply distinct
  apply h G H K
  · intro a; obtain ⟨t,rfl⟩ := rep a
    simp only [shear_apply]; fun_prop
  · exact closedK
  · intro a k; obtain ⟨t,rfl⟩ := rep a
    exact K.mul_mem (K.mul_mem (uK t) k.property) (K.inv_mem (uK t))
  · exact avoid
  · exact approach
