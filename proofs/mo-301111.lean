import OMAStatements.S_mo_301111

namespace LatticeOrbit
open OMA.S_mo_301111 Matrix
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}

abbrev Vec (n : ℕ) := Fin n → ℤ
def Q (A : Matrix (Fin n) (Fin n) ℤ) (x : Vec n) : ℤ := dotProduct x (A.mulVec x)
theorem qpos (hA : A.PosDef) {x : Vec n} (hx : x ≠ 0) : 0 < Q A x := by
  simpa [Q] using hA.dotProduct_mulVec_pos hx
theorem qnonneg (hA : A.PosDef) (x : Vec n) : 0 ≤ Q A x := by
  simpa [Q] using hA.posSemidef.dotProduct_mulVec_nonneg x
theorem qsmul (m : ℤ) (x : Vec n) : Q A (m • x) = m^2 * Q A x := by
  unfold Q
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [zsmul_eq_mul,Int.cast_id]
  ring
theorem parallelogram (x y : Vec n) :
    Q A (x-y) + Q A (x+y) = 2*Q A x + 2*Q A y := by
  simp only [Q,mulVec_sub,mulVec_add,sub_dotProduct,add_dotProduct,dotProduct_add,dotProduct_sub]
  ring

theorem combine (hA : A.PosDef) (x y : Vec n) :
    ∃ z : Vec n, ∀ g : orthGroup A, g.val z = z → g.val x = x ∧ g.val y = y := by
  let m : ℤ := 4*Q A x + 1
  have hq := qnonneg hA x
  have hm : 4*Q A x < m^2 := by dsimp [m]; nlinarith [sq_nonneg (Q A x)]
  refine ⟨x + m • y, ?_⟩
  intro g h
  rw [map_add, map_smul] at h
  have he : g.val x - x = m • (y - g.val y) := by
    rw [smul_sub,sub_eq_sub_iff_add_eq_add]
    simpa [add_comm] using h
  have hg : Q A (g.val x) = Q A x := g.property x
  have hb := parallelogram (A := A) (g.val x) x
  rw [he,qsmul,hg] at hb
  have hy : g.val y = y := by
    by_contra hn
    have hp := qpos hA (sub_ne_zero.mpr (Ne.symm hn))
    have h1 : 1 ≤ Q A (y-g.val y) := by omega
    nlinarith [qnonneg hA (g.val x+x), mul_nonneg (sq_nonneg m) (sub_nonneg.mpr h1)]
  exact ⟨by simpa [hy] using h,hy⟩

theorem separate (hA : A.PosDef) (s : Finset (Fin n)) :
    ∃ x : Vec n, ∀ g : orthGroup A, g.val x = x →
      ∀ i ∈ s, g.val (Pi.single i 1) = Pi.single i 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨z,hz⟩ := combine hA x (Pi.single i 1)
    refine ⟨z,fun g hh j hj => ?_⟩
    obtain ⟨h1,h2⟩ := hz g hh
    rcases Finset.mem_insert.1 hj with rfl|hj
    · exact h2
    · exact hx g h1 j hj

theorem free_vector (hn : 0<n) (hA : A.PosDef) :
    ∃ x : Vec n, x ≠ 0 ∧ ∀ g : orthGroup A, g.val x = x → g=1 := by
  obtain ⟨x,hx⟩ := separate hA Finset.univ
  have free (g : orthGroup A) (h : g.val x = x) : g=1 := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change g.val v = v
    conv => lhs; rw [pi_eq_sum_univ' v, map_sum]
    conv => rhs; rw [pi_eq_sum_univ' v]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hx g h i (Finset.mem_univ i)]
  by_cases hz : x = 0
  · let i : Fin n := ⟨0,hn⟩
    refine ⟨Pi.single i 1, ?_, fun g _ => free g (by simp [hz])⟩
    intro he
    have := congrFun he i
    simp at this
  · exact ⟨x,hz,free⟩

instance {d : ℕ} : MulAction (orthGroup A) (shell A d) where
  smul := shellAction
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem free_shell (hn : 0<n) (hA : A.PosDef) (D : ℕ) :
    ∃ d : ℕ, D < d ∧ ∃ y : shell A d, Function.Injective (fun g : orthGroup A => g • y) := by
  obtain ⟨x,hx,hfree⟩ := free_vector hn hA
  let m : ℤ := D+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hq : 1 ≤ Q A x := qpos hA hx
  have hd : (D : ℤ) < m^2 * Q A x := by
    have h1 : m^2 ≤ m^2*Q A x := le_mul_of_one_le_right (sq_nonneg _) hq
    dsimp [m] at *
    nlinarith [sq_nonneg (D:ℤ)]
  let d := (m^2*Q A x).toNat
  have hcast : (d:ℤ) = m^2*Q A x := Int.toNat_of_nonneg (by omega)
  refine ⟨d, by exact_mod_cast (hd.trans_eq hcast.symm), ⟨m • x, (qsmul m x).trans hcast.symm⟩, ?_⟩
  intro g h he
  have hv := congrArg Subtype.val he
  change g.val (m • x) = h.val (m • x) at hv
  rw [map_smul,map_smul] at hv
  have hh : g.val x = h.val x := smul_right_injective _ hm.ne' hv
  have heq := hfree (h⁻¹*g) (by change h.val.symm (g.val x) = x; rw [hh,LinearEquiv.symm_apply_apply])
  exact (inv_mul_eq_one.mp heq).symm

theorem embed {G Y V : Type*} [Group G] [MulAction G Y] [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] (y : Y)
    (hy : Function.Injective (fun g : G => g • y)) :
    ∃ F : V →ₗ[ℂ] (Y → ℂ), Function.Injective F ∧
      ∀ (g : G) (v : V) (x : Y), F (ρ g v) (g • x) = F v x := by
  classical
  obtain ⟨u,hu⟩ := exists_ne (0 : V)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hu
  let entry (x : Y) : V →ₗ[ℂ] ℂ :=
    if h : ∃ g : G, g • y = x then l.comp (ρ h.choose⁻¹) else 0
  let F := LinearMap.pi entry
  have on_orbit (g : G) (v : V) : F v (g • y) = l (ρ g⁻¹ v) := by
    have h : ∃ t : G, t • y = g • y := ⟨g,rfl⟩
    have h' : h.choose = g := hy h.choose_spec
    simp [F,entry,h,h']
  have outside (x : Y) (v : V) (h : ¬ ∃ g : G, g • y = x) : F v x = 0 := by simp [F,entry,h]
  have equivariant (g : G) (v : V) (x : Y) : F (ρ g v) (g • x) = F v x := by
    by_cases h : ∃ t : G, t • y = x
    · obtain ⟨t,rfl⟩ := h
      rw [← mul_smul,on_orbit,on_orbit, ← Module.End.mul_apply, ← map_mul]
      simp
    · have hg : ¬ ∃ t : G, t • y = g • x := by
        rintro ⟨t,ht⟩
        exact h ⟨g⁻¹*t, by simp [mul_smul,ht]⟩
      rw [outside _ _ hg,outside _ _ h]
  let K : Subrepresentation ρ := ⟨LinearMap.ker F, by
    intro g v hv
    change F v = 0 at hv
    change F (ρ g v) = 0
    funext x
    simpa [hv] using equivariant g v (g⁻¹ • x)⟩
  refine ⟨F,?_,equivariant⟩
  rcases eq_bot_or_eq_top K with h|h
  · exact LinearMap.ker_eq_bot.1 (congrArg Subrepresentation.toSubmodule h)
  · have htop : LinearMap.ker F = ⊤ := congrArg Subrepresentation.toSubmodule h
    have hv : F u = 0 := (LinearMap.mem_ker.1 <| by rw [htop]; trivial)
    have hy' := on_orbit 1 u
    simp [hv] at hy'
    exact False.elim (hl hy'.symm)

end LatticeOrbit

open OMA.S_mo_301111 LatticeOrbit in
theorem OMA.solution : type_of% @OMA.S_mo_301111.main := by
  intro n hn A hA V _ _ _ ρ _ D
  obtain ⟨d,hd,y,hy⟩ := free_shell hn hA D
  exact ⟨d,hd,embed ρ y hy⟩
