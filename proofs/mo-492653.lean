import OMAStatements.S_mo_492653
import Mathlib

namespace OMA.P_mo_492653

/-- The nine-dimensional algebra: coordinates 0..8 are 1, x, y, z, yz, zx, xy, xyz, t. -/
def A : Type := Fin 9 → ℚ

instance : AddCommGroup A := inferInstanceAs (AddCommGroup (Fin 9 → ℚ))

def mk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℚ) : A := ![a0, a1, a2, a3, a4, a5, a6, a7, a8]

@[simp] lemma mk_0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℚ) : mk a0 a1 a2 a3 a4 a5 a6 a7 a8 0 = a0 := rfl
@[simp] lemma mk_1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℚ) : mk a0 a1 a2 a3 a4 a5 a6 a7 a8 1 = a1 := rfl
@[simp] lemma mk_2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℚ) : mk a0 a1 a2 a3 a4 a5 a6 a7 a8 2 = a2 := rfl
@[simp] lemma mk_3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℚ) : mk a0 a1 a2 a3 a4 a5 a6 a7 a8 3 = a3 := rfl
@[simp] lemma mk_4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℚ) : mk a0 a1 a2 a3 a4 a5 a6 a7 a8 4 = a4 := rfl
@[simp] lemma mk_5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℚ) : mk a0 a1 a2 a3 a4 a5 a6 a7 a8 5 = a5 := rfl
@[simp] lemma mk_6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℚ) : mk a0 a1 a2 a3 a4 a5 a6 a7 a8 6 = a6 := rfl
@[simp] lemma mk_7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℚ) : mk a0 a1 a2 a3 a4 a5 a6 a7 a8 7 = a7 := rfl
@[simp] lemma mk_8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℚ) : mk a0 a1 a2 a3 a4 a5 a6 a7 a8 8 = a8 := rfl

lemma ext9 {a b : A} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) (h3 : a 3 = b 3)
    (h4 : a 4 = b 4) (h5 : a 5 = b 5) (h6 : a 6 = b 6) (h7 : a 7 = b 7) (h8 : a 8 = b 8) :
    a = b := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

instance : Mul A := ⟨fun a b => mk
  (a 0 * b 0)
  (a 0 * b 1 + a 1 * b 0)
  (a 0 * b 2 + a 2 * b 0)
  (a 0 * b 3 + a 3 * b 0)
  (a 0 * b 4 + a 4 * b 0 + a 2 * b 3 - a 3 * b 2)
  (a 0 * b 5 + a 5 * b 0 + a 3 * b 1 - a 1 * b 3)
  (a 0 * b 6 + a 6 * b 0 + a 1 * b 2 - a 2 * b 1)
  (a 0 * b 7 + a 7 * b 0 + a 1 * b 4 + a 4 * b 1 + a 2 * b 5 + a 5 * b 2 + a 3 * b 6 + a 6 * b 3
    + a 8 * b 8 + a 8 * b 1)
  (a 0 * b 8 + a 8 * b 0)⟩

instance : One A := ⟨mk 1 0 0 0 0 0 0 0 0⟩

@[simp] lemma mul_def (a b : A) : a * b = mk
  (a 0 * b 0)
  (a 0 * b 1 + a 1 * b 0)
  (a 0 * b 2 + a 2 * b 0)
  (a 0 * b 3 + a 3 * b 0)
  (a 0 * b 4 + a 4 * b 0 + a 2 * b 3 - a 3 * b 2)
  (a 0 * b 5 + a 5 * b 0 + a 3 * b 1 - a 1 * b 3)
  (a 0 * b 6 + a 6 * b 0 + a 1 * b 2 - a 2 * b 1)
  (a 0 * b 7 + a 7 * b 0 + a 1 * b 4 + a 4 * b 1 + a 2 * b 5 + a 5 * b 2 + a 3 * b 6 + a 6 * b 3
    + a 8 * b 8 + a 8 * b 1)
  (a 0 * b 8 + a 8 * b 0) := rfl

@[simp] lemma one_def : (1 : A) = mk 1 0 0 0 0 0 0 0 0 := rfl
@[simp] lemma add_ap (a b : A) (i : Fin 9) : (a + b) i = a i + b i := rfl
@[simp] lemma sub_ap (a b : A) (i : Fin 9) : (a - b) i = a i - b i := rfl
@[simp] lemma neg_ap (a : A) (i : Fin 9) : (-a) i = -a i := rfl
@[simp] lemma zero_ap (i : Fin 9) : (0 : A) i = 0 := rfl

instance : Ring A :=
  { (inferInstance : AddCommGroup A) with
    mul := (· * ·)
    one := 1
    mul_assoc := by
      intro a b c
      apply ext9 <;> simp only [mul_def, mk_0, mk_1, mk_2, mk_3, mk_4, mk_5, mk_6, mk_7, mk_8]
        <;> ring
    one_mul := by intro a; apply ext9 <;> simp
    mul_one := by intro a; apply ext9 <;> simp
    left_distrib := by intro a b c; apply ext9 <;> simp <;> ring
    right_distrib := by intro a b c; apply ext9 <;> simp <;> ring
    zero_mul := by intro a; apply ext9 <;> simp
    mul_zero := by intro a; apply ext9 <;> simp }

instance : Module ℚ A := inferInstanceAs (Module ℚ (Fin 9 → ℚ))

@[simp] lemma smul_ap (r : ℚ) (a : A) (i : Fin 9) : (r • a) i = r * a i := rfl

instance : Algebra ℚ A := Algebra.ofModule
  (by intro r a b; apply ext9 <;> simp <;> ring)
  (by intro r a b; apply ext9 <;> simp <;> ring)

instance : FiniteDimensional ℚ A := inferInstanceAs (FiniteDimensional ℚ (Fin 9 → ℚ))

/-! ### Selfinjective -/

def lam : A →ₗ[ℚ] ℚ where
  toFun a := a 7
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def E : A →ₗ[ℚ] Module.Dual ℚ A := (LinearMap.mul ℚ A).compr₂ lam

lemma E_apply (a b : A) : E a b = (a * b) 7 := rfl

lemma E_inj : Function.Injective E := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h : ∀ b : A, (a * b) 7 = 0 := fun b => by rw [← E_apply, ha]; rfl
  have h0 := h (mk 1 0 0 0 0 0 0 0 0)
  have h1 := h (mk 0 1 0 0 0 0 0 0 0)
  have h2 := h (mk 0 0 1 0 0 0 0 0 0)
  have h3 := h (mk 0 0 0 1 0 0 0 0 0)
  have h4 := h (mk 0 0 0 0 1 0 0 0 0)
  have h5 := h (mk 0 0 0 0 0 1 0 0 0)
  have h6 := h (mk 0 0 0 0 0 0 1 0 0)
  have h7 := h (mk 0 0 0 0 0 0 0 1 0)
  have h8 := h (mk 0 0 0 0 0 0 0 0 1)
  simp only [mul_def, mk_0, mk_1, mk_2, mk_3, mk_4, mk_5, mk_6, mk_7, mk_8] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  apply ext9 <;> simp only [zero_ap] <;> linarith

lemma selfinj : OMA.S_mo_492653.SelfInjective ℚ A := by
  refine ⟨LinearMap.linearEquivOfInjective E E_inj Subspace.dual_finrank_eq.symm, ?_⟩
  intro a r b
  change E (a * r) b = E a (r * b)
  rw [E_apply, E_apply, mul_assoc]

/-! ### Local -/

lemma nil4 (n : A) (h : n 0 = 0) : n * n * n * n = 0 := by
  apply ext9 <;> simp only [mul_def, mk_0, mk_1, mk_2, mk_3, mk_4, mk_5, mk_6, mk_7, mk_8, h,
    zero_ap] <;> ring

lemma top_of (J : Ideal A) (a : A) (ha : a ∈ J) (h0 : a 0 ≠ 0) : J = ⊤ := by
  have hn : IsNilpotent (1 - (a 0)⁻¹ • a) := by
    refine ⟨4, ?_⟩
    have : (1 - (a 0)⁻¹ • a) ^ 4
        = (1 - (a 0)⁻¹ • a) * (1 - (a 0)⁻¹ • a) * (1 - (a 0)⁻¹ • a) * (1 - (a 0)⁻¹ • a) := by
      simp only [pow_succ, pow_zero, one_mul]
    rw [this]
    apply nil4
    simp [h0]
  have hu : IsUnit (1 - (1 - (a 0)⁻¹ • a)) := hn.isUnit_one_sub
  have hm : ((a 0)⁻¹ • (1 : A)) * a ∈ J := J.mul_mem_left _ ha
  have he : ((a 0)⁻¹ • (1 : A)) * a = 1 - (1 - (a 0)⁻¹ • a) := by
    rw [smul_mul_assoc, one_mul, sub_sub_cancel]
  rw [he] at hm
  exact Ideal.eq_top_of_isUnit_mem J hm hu

def I : Ideal A where
  carrier := {a | a 0 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    simp [hx]

lemma mem_I (a : A) : a ∈ I ↔ a 0 = 0 := Iff.rfl

lemma I_coatom : IsCoatom I := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_I]
    simp
  · intro J hJ
    obtain ⟨a, haJ, haI⟩ := SetLike.exists_of_lt hJ
    exact top_of J a haJ haI

lemma loc : ∃! J : Ideal A, IsCoatom J := by
  refine ⟨I, I_coatom, ?_⟩
  intro J hJ
  have hle : J ≤ I := by
    intro a ha
    rw [mem_I]
    by_contra h0
    exact hJ.1 (top_of J a ha h0)
  exact eq_of_le_of_not_lt hle (fun hlt => I_coatom.1 (hJ.2 I hlt))

/-! ### Not symmetric -/

lemma not_symm : ¬ OMA.S_mo_492653.Symmetric ℚ A := by
  rintro ⟨e, h1, h2⟩
  have hTX : mk 0 0 0 0 0 0 0 0 1 * mk 0 1 0 0 0 0 0 0 0 = mk 0 0 0 0 0 0 0 1 0 := by
    apply ext9 <;> simp
  have hXT : mk 0 1 0 0 0 0 0 0 0 * mk 0 0 0 0 0 0 0 0 1 = 0 := by
    apply ext9 <;> simp
  have k1 := h1 1 (mk 0 0 0 0 0 0 0 0 1) (mk 0 1 0 0 0 0 0 0 0)
  have k2 := h2 1 (mk 0 0 0 0 0 0 0 0 1) (mk 0 1 0 0 0 0 0 0 0)
  rw [one_mul, hTX] at k1
  rw [mul_one, hXT, map_zero] at k2
  have hs : e 1 (mk 0 0 0 0 0 0 0 1 0) = 0 := by rw [← k1, k2]
  have hz : e (mk 0 0 0 0 0 0 0 1 0) = 0 := by
    apply LinearMap.ext
    intro b
    have k3 := h1 1 (mk 0 0 0 0 0 0 0 1 0) b
    rw [one_mul] at k3
    have hb : mk 0 0 0 0 0 0 0 1 0 * b = b 0 • mk 0 0 0 0 0 0 0 1 0 := by
      apply ext9 <;> simp
    rw [k3, hb, map_smul, hs]
    simp
  have hz' : mk 0 0 0 0 0 0 0 1 0 = (0 : A) := by
    apply e.injective
    rw [hz, map_zero]
  have := congrFun hz' 7
  simp at this

/-! ### Center and commutator quotient both have dimension five -/

lemma cen (c : A) (hc : ∀ b : A, b * c = c * b) : c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 8 = 0 := by
  have hx := hc (mk 0 1 0 0 0 0 0 0 0)
  have hy := hc (mk 0 0 1 0 0 0 0 0 0)
  have a1 := congrFun hy 6
  have a2 := congrFun hx 6
  have a3 := congrFun hx 5
  have a8 := congrFun hx 7
  simp only [mul_def, mk_0, mk_1, mk_2, mk_3, mk_4, mk_5, mk_6, mk_7, mk_8] at a1 a2 a3 a8
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

def F : A →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun a := ![a 0, a 1, a 2, a 3, a 8]
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' r a := by funext i; fin_cases i <;> rfl

lemma F_zero_iff (a : A) : F a = 0 ↔ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 8 = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4⟩
  · rintro ⟨h0, h1, h2, h3, h8⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h8

lemma F_surj : Function.Surjective F := by
  intro v
  refine ⟨mk (v 0) (v 1) (v 2) (v 3) 0 0 0 0 (v 4), ?_⟩
  funext i
  fin_cases i <;> rfl

lemma comm_eq : OMA.S_mo_492653.commutators ℚ A = LinearMap.ker F := by
  apply le_antisymm
  · unfold OMA.S_mo_492653.commutators
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, F_zero_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  · intro a ha
    rw [LinearMap.mem_ker, F_zero_iff] at ha
    obtain ⟨h0, h1, h2, h3, h8⟩ := ha
    have key : a =
        (mk 0 0 1 0 0 0 0 0 0 * mk 0 0 0 (a 4 / 2) 0 0 0 0 0
          - mk 0 0 0 (a 4 / 2) 0 0 0 0 0 * mk 0 0 1 0 0 0 0 0 0)
        + (mk 0 0 0 1 0 0 0 0 0 * mk 0 (a 5 / 2) 0 0 0 0 0 0 0
          - mk 0 (a 5 / 2) 0 0 0 0 0 0 0 * mk 0 0 0 1 0 0 0 0 0)
        + (mk 0 1 0 0 0 0 0 0 0 * mk 0 0 (a 6 / 2) 0 0 0 0 0 0
          - mk 0 0 (a 6 / 2) 0 0 0 0 0 0 * mk 0 1 0 0 0 0 0 0 0)
        + (mk 0 0 0 0 0 0 0 0 1 * mk 0 (a 7) 0 0 0 0 0 0 0
          - mk 0 (a 7) 0 0 0 0 0 0 0 * mk 0 0 0 0 0 0 0 0 1) := by
      apply ext9 <;> simp [h0, h1, h2, h3, h8] <;> ring
    rw [key]
    unfold OMA.S_mo_492653.commutators
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.subset_span ⟨(_, _), rfl⟩
    · exact Submodule.subset_span ⟨(_, _), rfl⟩
    · exact Submodule.subset_span ⟨(_, _), rfl⟩
    · exact Submodule.subset_span ⟨(_, _), rfl⟩

def G : Subalgebra.center ℚ A →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun c := ![c.1 0, c.1 4, c.1 5, c.1 6, c.1 7]
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' r a := by funext i; fin_cases i <;> rfl

lemma G_bij : Function.Bijective G := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨h1, h2, h3, h8⟩ := cen c.1 (Subalgebra.mem_center_iff.1 c.2)
    have g0 : c.1 0 = 0 := congrFun hc 0
    have g4 : c.1 4 = 0 := congrFun hc 1
    have g5 : c.1 5 = 0 := congrFun hc 2
    have g6 : c.1 6 = 0 := congrFun hc 3
    have g7 : c.1 7 = 0 := congrFun hc 4
    apply Subtype.ext
    exact ext9 g0 h1 h2 h3 g4 g5 g6 g7 h8
  · intro v
    have hm : mk (v 0) 0 0 0 (v 1) (v 2) (v 3) (v 4) 0 ∈ Subalgebra.center ℚ A := by
      rw [Subalgebra.mem_center_iff]
      intro b
      apply ext9 <;> simp <;> ring
    refine ⟨⟨_, hm⟩, ?_⟩
    funext i
    fin_cases i <;> rfl

lemma iso : Nonempty (Subalgebra.center ℚ A ≃ₗ[ℚ] A ⧸ OMA.S_mo_492653.commutators ℚ A) :=
  ⟨(LinearEquiv.ofBijective G G_bij).trans
    ((Submodule.quotEquivOfEq _ _ comm_eq).trans (F.quotKerEquivOfSurjective F_surj)).symm⟩

end OMA.P_mo_492653

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492653.main) := by
  intro h
  exact OMA.P_mo_492653.not_symm
    ((h ℚ OMA.P_mo_492653.A OMA.P_mo_492653.selfinj OMA.P_mo_492653.loc).2 OMA.P_mo_492653.iso)
