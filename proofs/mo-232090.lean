import OMAStatements.S_mo_232090
import Mathlib
open OMA.S_mo_232090
private theorem stable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* V ≃ₗ[ℂ] V) {h g : G} (hc : Commute h g) {x : V} (hx : x ∈ moving ρ g) : ρ h x ∈ moving ρ g := by
  apply Submodule.iSup_induction _ hx (motive := fun x => ρ h x ∈ moving ρ g)
  · intro a v hv
    apply (le_iSup (fun a : {a : ℂ // a ≠ 1} => Module.End.eigenspace (ρ g).toLinearMap a.val) a)
    apply Module.End.mem_eigenspace_iff.mpr
    have he := Module.End.mem_eigenspace_iff.mp hv
    change ρ g (ρ h v) = a.val • ρ h v
    rw [← LinearEquiv.mul_apply, ← (hc.map ρ).eq, LinearEquiv.mul_apply, show ρ g v = a.val • v from he, map_smul]
  · simp
  · intro x y hx hy
    simpa using (moving ρ g).add_mem hx hy

private theorem classify {G : Type*} [Group G] {L M : G → G → ℂˣ} (c : Cocycle L) (d : Cocycle M)
    (H : ∀ h g, Commute h g → L h g = M h g) : Cohomologous L M := by
  classical
  let r (x : G) := (ConjClasses.mk x).out
  have hr (x : G) : ∃ t, conj t (r x) = x := isConj_iff.mp (Quotient.mk_out (s := IsConj.setoid G) x)
  choose t ht using hr
  let D (a b : G) := L a b / M a b
  have dc : Cocycle D := by
    intro a b g
    dsimp [D]; rw [c a b g, d a b g]; simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  refine ⟨fun x => D (t x) (r x), ?_⟩
  intro h g
  let y := conj h g
  have ry : r y = r g := congrArg Quotient.out (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h,rfl⟩)).symm
  let s := (t y)⁻¹ * h * t g
  have ht' : conj (t y) (r g) = y := ry ▸ ht y
  have hc : conj s (r g) = r g := by
    calc
      _ = (t y)⁻¹ * (h * (conj (t g) (r g)) * h⁻¹) * t y := by dsimp [conj,s]; group
      _ = (t y)⁻¹ * y * t y := by rw [ht]; rfl
      _ = r g := by nth_rw 2 [← ht']; dsimp [conj]; group
  have hs : Commute s (r g) := by
    change s*r g = r g*s
    simpa [conj, mul_assoc] using congrArg (· * s) hc
  have hD : D s (r g) = 1 := by simp [D,H _ _ hs]
  have eqn : D (t g) (r g) * D h g = D (t y) (r g) := by
    calc
      _ = D (h * t g) (r g) := by rw [dc, ht]
      _ = D (t y * s) (r g) := by congr 1; dsimp [s]; group
      _ = _ := by rw [dc,hD,hc,one_mul]
  change M h g = L h g * D (t g) (r g) / D (t y) (r y)
  rw [ry, ← eqn]; simp [D,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_232090.main := by
  classical
  intro G V _ _ _ _ _ ρ ω w L c p M d
  have valL (h g : G) (hc : Commute h g) (T : moving ρ g ≃ₗ[ℂ] moving ρ g) (hT : ∀ x, (T x : V) = ρ h x) : L h g = (LinearEquiv.det T)⁻¹ := by
    let e := Module.finBasis ℂ (moving ρ g)
    have hn := (AlternatingMap.map_basis_eq_zero_iff e (ω g)).not.mpr (w g)
    have he := p h g hc T hT e
    have ht : ω g (T ∘ e) = ω g e * LinearMap.det T.toLinearMap := by
      conv_lhs => rw [AlternatingMap.eq_smul_basis_det e (ω g)]
      change ω g e * e.det (⇑T.toLinearMap ∘ e) = _
      rw [e.det_comp,e.det_self,mul_one]
    rw [ht] at he
    apply eq_inv_of_mul_eq_one_left
    apply Units.ext
    simp only [Units.val_mul, LinearEquiv.coe_det, Units.val_one]
    apply mul_left_cancel₀ hn
    linear_combination -he
  constructor
  · rintro ⟨u,hu⟩ h g hc T hT
    rw [hu,show conj h g = g by simp [conj,hc.eq],mul_div_cancel_right]
    exact valL h g hc T hT
  · intro H
    apply classify c d
    intro h g hc
    let T : moving ρ g ≃ₗ[ℂ] moving ρ g :=
      { toFun := fun x => ⟨ρ h x, stable ρ hc x.property⟩
        invFun := fun x => ⟨ρ h⁻¹ x, stable ρ hc.inv_left x.property⟩
        left_inv := by intro x; apply Subtype.ext; change (ρ h⁻¹ * ρ h) _ = _; rw [← map_mul,inv_mul_cancel,map_one]; rfl
        right_inv := by intro x; apply Subtype.ext; change (ρ h * ρ h⁻¹) _ = _; rw [← map_mul,mul_inv_cancel,map_one]; rfl
        map_add' := by intro x y; apply Subtype.ext; apply map_add
        map_smul' := by intro a x; apply Subtype.ext; apply map_smul }
    exact (valL h g hc T (fun _ => rfl)).trans (H h g hc T (fun _ => rfl)).symm
