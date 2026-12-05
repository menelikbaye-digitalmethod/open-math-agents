import OMAStatements.S_mo_293723

open Filter Set Topology
open DihedralGroup

private def parity : DihedralGroup 3 →* ℤˣ where
  toFun x := match x with
    | .r _ => 1
    | .sr _ => -1
  map_one' := rfl
  map_mul' x y := by cases x <;> cases y <;> simp [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]

private theorem graphExample.{u} : type_of% @OMA.S_mo_293723.main.{u} := by
  classical
  intro hall
  let I := ULift.{u} ℕ
  let K := I → DihedralGroup 3
  let D := I → ℤˣ
  let G := K × D
  let : TopologicalSpace (DihedralGroup 3) := ⊥
  let : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let : TopologicalSpace K := Pi.topologicalSpace
  let : TopologicalSpace G := instTopologicalSpaceProd
  let H : Subgroup G :=
    { carrier := {x | ∀ i, parity (x.1 i) = x.2 i}
      one_mem' := fun _ => parity.map_one
      mul_mem' := fun {x y} hx hy i => by
        change parity (x.1 i*y.1 i) = x.2 i*y.2 i
        rw [map_mul, hx i, hy i]
      inv_mem' := fun {x} hx i => by
        change parity (x.1 i)⁻¹ = (x.2 i)⁻¹
        rw [map_inv, hx i] }
  have closed : IsClosed (H : Set G) := by
    change IsClosed {x : G | ∀ i, parity (x.1 i) = x.2 i}
    rw [show {x : G | ∀ i, parity (x.1 i) = x.2 i} =
      ⋂ i : I, {x : G | parity (x.1 i) = x.2 i} by ext; simp]
    apply isClosed_iInter
    intro i
    have hp : Continuous parity := continuous_of_discreteTopology
    have hd : Continuous (fun d : D => d i) := continuous_of_discreteTopology
    exact isClosed_eq (hp.comp ((continuous_apply i).comp continuous_fst)) (hd.comp continuous_snd)
  have central (d : D) : ((1 : K), d) ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Prod.ext
    · change x.1 * 1 = 1 * x.1
      simp
    · exact mul_comm _ _
  have sur (x : G) : ∃ h : H, ∃ z : Subgroup.center G, (h : G)*(z : G) = x := by
    let d : D := fun i => parity (x.1 i)
    refine ⟨⟨(x.1,d), fun _ => rfl⟩, ⟨(1, d⁻¹*x.2), central _⟩, ?_⟩
    apply Prod.ext
    · exact mul_one _
    · exact mul_inv_cancel_left d x.2
  have centerFirst (z : Subgroup.center G) (i : I) : z.val.1 i = 1 := by
    have hc : z.val.1 i ∈ Subgroup.center (DihedralGroup 3) := by
      apply Subgroup.mem_center_iff.mpr
      intro q
      have eq := Subgroup.mem_center_iff.mp z.property ((fun _ => q), (1 : D))
      exact congrArg (fun g : G => g.1 i) eq
    rw [center_eq_bot_of_odd_ne_one (by decide) (by decide)] at hc
    exact hc
  let domain := H × Subgroup.center G
  let m := fun x : domain => (x.1 : G)*(x.2 : G)
  let U := {x : domain | (x.1.val.2 : D) = 1}
  have hU : IsOpen U :=
    (isOpen_discrete ({1} : Set D)).preimage
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have hV : IsOpen (m '' U) := hall G H closed sur _ hU
  have h1 : (1 : G) ∈ m '' U := ⟨(1,1), rfl, one_mul _⟩
  let spike (n : ℕ) : G :=
    ((fun i : I => if i.down = n then sr 0 else 1),1)
  have conv : Tendsto spike atTop (𝓝 (1 : G)) := by
    apply Tendsto.prodMk_nhds
    · apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ne_atTop i.down] with n hn
      change (1 : DihedralGroup 3) = if i.down = n then sr 0 else 1
      rw [if_neg hn.symm]
    · exact tendsto_const_nhds
  obtain ⟨n, x, hx, he⟩ := (conv.eventually (hV.mem_nhds h1)).exists
  let i : I := ⟨n⟩
  have atI := congrArg (fun g : G => g.1 i) he
  change x.1.val.1 i * x.2.val.1 i = (if i.down = n then sr 0 else 1) at atI
  rw [centerFirst, mul_one, if_pos rfl] at atI
  have color := x.1.property i
  change parity (x.1.val.1 i) = x.1.val.2 i at color
  change x.1.val.2 = 1 at hx
  rw [atI, hx] at color
  exact (by decide : (-1 : ℤˣ) ≠ 1) color

theorem OMA.solution : type_of% @OMA.S_mo_293723.main := by
  exact graphExample
