import OMAStatements.S_mo_412164

namespace OMA.TriangularOrbits

open OMA.S_mo_412164 Matrix Set Filter Topology
open scoped BigOperators Pointwise

private theorem isolatedStabilizers {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (Γ : Subgroup H) [DiscreteTopology Γ] (x : H ⧸ Γ) :
    ∀ᶠ p : (H ⧸ Γ) × H in 𝓝 (x,1), p.2 • p.1 = p.1 → p.2=1 := by
  obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective x
  let q := Prod.map (QuotientGroup.mk (s:=Γ)) (id : H → H)
  have op : IsOpenMap q := QuotientGroup.isOpenMap_coe.prodMap IsOpenMap.id
  have cont : Continuous q := QuotientGroup.continuous_mk.prodMap continuous_id
  have eqn := op.map_nhds_eq (x:=(r,(1:H))) cont.continuousAt
  change ∀ᶠ p : (H ⧸ Γ) × H in 𝓝 (q (r,1)), p.2 • p.1 = p.1 → p.2=1
  rw [←eqn,Filter.eventually_map]
  have isolated : ∀ᶠ u : H in 𝓝 (1:H), u ∈ Γ → u=1 := by
    apply (eventually_nhdsWithin_iff (s := (Γ : Set H))).mp
    have hd : IsDiscrete (Γ : Set H) := ⟨inferInstanceAs (DiscreteTopology Γ)⟩
    rw [hd.nhdsWithin 1 Γ.one_mem]
    exact Filter.eventually_pure.mpr rfl
  have conj : Tendsto (fun p : H × H => p.1⁻¹ * p.2 * p.1) (𝓝 (r,1)) (𝓝 1) := by
    have cc : Continuous (fun p : H × H => p.1⁻¹ * p.2 * p.1) := by fun_prop
    simpa [ContinuousAt] using cc.continuousAt (x:=(r,(1:H)))
  filter_upwards [conj.eventually isolated] with p hp
  rcases p with ⟨v,c⟩
  change c • (v : H ⧸ Γ) = (v : H ⧸ Γ) → c=1
  intro fix
  have castEq : (v : H ⧸ Γ) = ((c*v:H) : H ⧸ Γ) := fix.symm
  have mem := QuotientGroup.eq.mp castEq
  have e : v⁻¹*c*v=1 := hp (by simpa [mul_assoc] using mem)
  calc c = v*(v⁻¹*c*v)*v⁻¹ := by group
       _ = 1 := by simp [e]

private theorem gammaDiscrete (d : ℕ) : DiscreteTopology (integerGroup d) := by
  have e : Topology.IsEmbedding (Int.castRingHom ℝ : ℤ → ℝ) := Real.isClosedEmbedding_intCast.isEmbedding
  exact (e.specialLinearGroup_map (n:=Fin d)).toHomeomorph.discreteTopology

private theorem commuteDiag {d : ℕ} {g h : G d} (hg : g.val.IsDiag) (hh : h.val.IsDiag) :
    Commute g h := by
  apply Subtype.ext
  change g.val*h.val=h.val*g.val
  rw [←hg.diagonal_diag,←hh.diagonal_diag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private theorem commutesGenerated {d : ℕ} {g : G d}
    (hg : ∀ k : G d, k.val.IsDiag ∧ (∀ i, 0 < k i i) → Commute g k)
    (a : A d) : Commute g a.val := by
  apply Subgroup.closure_induction (k:={k : G d | k.val.IsDiag ∧ ∀ i, 0 < k i i})
    (p:=fun k _ => Commute g k)
  · exact hg
  · exact Commute.one_right _
  · intro k l _ _ hk hl; exact hk.mul_right hl
  · intro k _ hk; exact hk.inv_right
  · exact a.property

private theorem commutesA {d : ℕ} {g : G d} (hg : g.val.IsDiag) (a : A d) : Commute g a.val :=
  commutesGenerated (fun _ hk => commuteDiag hg hk.1) a

private theorem commuteAA {d : ℕ} (a b : A d) : Commute a.val b.val :=
  commutesGenerated (fun _ hk => (commutesA hk.1 a).symm) b

private def weight {d : ℕ} (i : Fin d) : ℝ := (i.val:ℝ) - (i.rev.val:ℝ)
private theorem sum_weight (d : ℕ) : ∑ i : Fin d, weight i=0 := by
  simp only [weight,Finset.sum_sub_distrib,sub_eq_zero]
  exact (Equiv.sum_comp (@Fin.revPerm d) (fun i : Fin d => (i.val:ℝ))).symm
private theorem weight_mono {d : ℕ} : StrictMono (@weight d) := by
  intro i j h
  have hi : (i.val:ℝ)<j.val := by exact_mod_cast h
  have hj : (j.rev.val:ℝ) < i.rev.val := by exact_mod_cast (Fin.rev_lt_rev.mpr h)
  unfold weight; linarith

private noncomputable def flow {d : ℕ} (t : ℝ) : G d :=
  ⟨diagonal (fun i : Fin d => Real.exp (t * weight i)),by
    rw [det_diagonal,←Real.exp_sum,←Finset.mul_sum,sum_weight,mul_zero,Real.exp_zero]⟩

private theorem flow_mem (d : ℕ) (t : ℝ) : flow (d:=d) t ∈ A d :=
  Subgroup.subset_closure ⟨Matrix.isDiag_diagonal _,fun i => by simp [flow,Real.exp_pos]⟩

private theorem flow_inv {d : ℕ} (t : ℝ) : (flow (d:=d) t)⁻¹=flow (-t) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change Matrix.diagonal (fun i : Fin d => Real.exp (t*weight i)) * Matrix.diagonal (fun i : Fin d => Real.exp (-t*weight i)) = (1:Matrix (Fin d) (Fin d) ℝ)
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j; simp [←Real.exp_add]
  · simp [diagonal_apply_ne _ h,Matrix.one_apply_ne h]

private theorem conj_entry {d : ℕ} (b : G d) (t : ℝ) (i j : Fin d) :
    ((flow t*b*(flow t)⁻¹ : G d).val) i j = Real.exp (t*(weight i-weight j))*b i j := by
  rw [flow_inv]
  change (Matrix.diagonal (fun i : Fin d => Real.exp (t*weight i)) * b.val * Matrix.diagonal (fun i : Fin d => Real.exp (-t*weight i))) i j = _
  rw [mul_diagonal,diagonal_mul]
  rw [show t*(weight i-weight j) = t*weight i+(-t)*weight j by ring,Real.exp_add]
  ring

private theorem diagDet {d : ℕ} (b : G d) (ht : b.val.IsUpperTriangular ∨ b.val.IsLowerTriangular) :
    (diagonal (fun i => b i i)).det=1 := by
  rw [det_diagonal]
  rcases ht with h|h
  · exact (Matrix.det_of_isUpperTriangular h).symm.trans b.property
  · exact (Matrix.det_of_isLowerTriangular _ h).symm.trans b.property

private noncomputable def diagonalPart {d : ℕ} (b : G d)
    (ht : b.val.IsUpperTriangular ∨ b.val.IsLowerTriangular) : G d :=
  ⟨diagonal (fun i => b i i),diagDet b ht⟩

private theorem contracting {d : ℕ} (b : G d) (ht : b.val.IsUpperTriangular ∨ b.val.IsLowerTriangular) :
    ∃ a : ℕ → A d, Tendsto (fun n => (a n).val*b*(a n).val⁻¹) atTop (𝓝 (diagonalPart b ht)) := by
  have build (s : ℝ) (hs : ∀ i j : Fin d, i ≠ j → b i j ≠ 0 → s*(weight i-weight j)<0) :
      ∃ a : ℕ → A d, Tendsto (fun n => (a n).val*b*(a n).val⁻¹) atTop (𝓝 (diagonalPart b ht)) := by
    refine ⟨fun n => ⟨flow ((n:ℝ)*s),flow_mem d _⟩,?_⟩
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i; apply tendsto_pi_nhds.mpr; intro j
    change Tendsto (fun n : ℕ => ((flow ((n:ℝ)*s)*b*(flow ((n:ℝ)*s))⁻¹ : G d).val) i j) atTop
      (𝓝 (diagonal (fun i => b i i) i j))
    simp only [conj_entry]
    by_cases eq : i=j
    · subst j; simp
    rw [diagonal_apply_ne _ eq]
    by_cases zero : b i j=0
    · simp [zero]
    have neg := hs i j eq zero
    have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (s*(weight i-weight j))).le
      (Real.exp_lt_one_iff.mpr neg)
    simpa only [mul_assoc,Real.exp_nat_mul,zero_mul] using decay.mul_const (b i j)
  rcases ht with upper|lower
  · apply build 1
    intro i j ne nz
    have ord : i < j := lt_of_le_of_ne (le_of_not_gt (fun h => nz (upper h))) ne
    linarith [weight_mono ord]
  · apply build (-1)
    intro i j ne nz
    have ord : j < i := lt_of_le_of_ne (le_of_not_gt (fun h => nz (lower h))) ne.symm
    linarith [weight_mono ord]


private theorem swap {d : ℕ} {g h : G d} (c : Commute g h) (z : Space d) :
    g • (h • z) = h • (g • z) := by rw [←mul_smul,←mul_smul,c.eq]

private theorem translated {d : ℕ} (D : G d) (diag : D.val.IsDiag) (x : Space d) :
    orbit (D • x) = (fun z : Space d => D • z) '' orbit x := by
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val • x,⟨a,rfl⟩,swap (commutesA diag a) x⟩
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,(swap (commutesA diag a) x).symm⟩

private theorem dynamics {d : ℕ} (x : Space d) (compactX : IsCompact (orbit x)) (b D : G d)
    (diag : D.val.IsDiag) (neq : b ≠ D) (a : ℕ → A d)
    (limit : Tendsto (fun n => (a n).val*b*(a n).val⁻¹) atTop (𝓝 D)) :
    ¬ IsCompact (orbit (b • x)) ∧
      ∃ y : Space d, IsCompact (orbit y) ∧ orbit y ⊆ closure (orbit (b • x)) := by
  let _ : DiscreteTopology (integerGroup d) := gammaDiscrete d
  let _ : FirstCountableTopology (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℝ))
  let _ : FirstCountableTopology (G d) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.firstCountableTopology
  obtain ⟨z,hz,φ,hφ,az⟩ := compactX.tendsto_subseq
    (x:=fun n => (a n).val • x) (fun n => ⟨a n,rfl⟩)
  obtain ⟨s,hs⟩ := hz
  change s.val • x = z at hs
  have az' : Tendsto (fun n => (a (φ n)).val • x) atTop (𝓝 z) := az
  have con : Tendsto (fun n => (a (φ n)).val*b*(a (φ n)).val⁻¹) atTop (𝓝 D) :=
    limit.comp hφ.tendsto_atTop
  have bz : Tendsto (fun n => (a (φ n)).val • (b • x)) atTop (𝓝 (D • z)) := by
    simpa only [mul_smul,inv_smul_smul] using con.smul az'
  have onB : ∀ᶠ n in atTop, (a (φ n)).val • (b • x) ∈ orbit (b • x) :=
    .of_forall (fun n => ⟨a (φ n),rfl⟩)
  have inClosure := mem_closure_of_tendsto bz onB
  constructor
  · intro compactB
    have inside := compactB.isClosed.mem_of_tendsto bz onB
    obtain ⟨t,eq⟩ := inside
    change t.val • (b • x) = D • z at eq
    let p := t⁻¹*s
    have repr : b • x = p.val • (D • x) := by
      have e : b • x = t.val⁻¹ • (D • z) := by rw [←eq,inv_smul_smul]
      rw [e,←hs,swap (commutesA diag s)]
      change _ = (t.val⁻¹*s.val) • (D • x)
      rw [mul_smul]
    have other : Tendsto (fun n => (a (φ n)).val • (b • x)) atTop (𝓝 (p.val • (D • z))) := by
      have h : Tendsto (fun n => p.val • (D • ((a (φ n)).val • x))) atTop (𝓝 (p.val • (D • z))) :=
        (tendsto_const_nhds.smul (tendsto_const_nhds.smul az'))
      apply h.congr
      intro n
      rw [repr,swap (commuteAA (a (φ n)) p),swap (commutesA diag (a (φ n))).symm]
    have same := tendsto_nhds_unique other bz
    have fixp : p.val • (D • x) = D • x := by
      apply (MulAction.injective (β:=Space d) s.val)
      change s.val • (p.val • (D • x)) = s.val • (D • x)
      rw [swap (commuteAA s p),←swap (commutesA diag s),hs]
      exact same
    have bx : b • x = D • x := repr.trans fixp
    let u := D⁻¹*b
    have fixed : u • x=x := by dsimp [u]; rw [mul_smul,bx,inv_smul_smul]
    have moving : Tendsto (fun n => (a (φ n)).val*u*(a (φ n)).val⁻¹) atTop (𝓝 (1:G d)) := by
      have h : Tendsto (fun n => D⁻¹*((a (φ n)).val*b*(a (φ n)).val⁻¹)) atTop (𝓝 (1:G d)) := by
        simpa using (tendsto_const_nhds (x:=D⁻¹)).mul con
      apply h.congr
      intro n
      dsimp [u]
      rw [←mul_assoc D⁻¹,←mul_assoc D⁻¹,(commutesA diag (a (φ n))).inv_left.eq]
      group
    have loc := (az'.prodMk_nhds moving).eventually (isolatedStabilizers (integerGroup d) z)
    obtain ⟨n,hn⟩ := loc.exists
    have e : (a (φ n)).val*u*(a (φ n)).val⁻¹=1 :=
      hn (by simp only [mul_smul,inv_smul_smul,fixed])
    have ue : u=1 := by
      calc u = (a (φ n)).val⁻¹*((a (φ n)).val*u*(a (φ n)).val⁻¹)*(a (φ n)).val := by group
           _ = 1 := by simp [e]
    exact neq (by dsimp [u] at ue; simpa using (inv_mul_eq_one.mp ue).symm)
  · refine ⟨D • z,?_,?_⟩
    · have cz : IsCompact (orbit z) := by
        rw [←hs]; change IsCompact (MulAction.orbit (A d) (s • x))
        rw [MulAction.orbit_smul]; exact compactX
      rw [translated D diag z]
      exact cz.image (continuous_const_smul D)
    · rintro _ ⟨k,rfl⟩
      have maps : MapsTo (fun y : Space d => k.val • y) (orbit (b • x)) (orbit (b • x)) := by
        rintro _ ⟨l,rfl⟩
        exact ⟨k*l,mul_smul k.val l.val _⟩
      exact maps.closure (continuous_const_smul k.val) inClosure

end OMA.TriangularOrbits

open OMA.S_mo_412164 OMA.TriangularOrbits in
theorem OMA.solution : type_of% @OMA.S_mo_412164.main := by
  intro d x hx b ht hd
  obtain ⟨a,ha⟩ := contracting b ht
  have diag : (diagonalPart b ht).val.IsDiag := Matrix.isDiag_diagonal _
  exact dynamics x hx b (diagonalPart b ht) diag (fun e => hd (e ▸ diag)) a ha
