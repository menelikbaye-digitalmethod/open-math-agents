import OMAStatements.S_mo_299592

open Function MonoidAlgebra

private abbrev Block {n : ℕ} (d : Fin n → ℕ) :=
  (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ
private abbrev Index {n : ℕ} (d : Fin n → ℕ) :=
  Σ i : Fin n, Fin (d i) × Fin (d i)

private def unitAt {n : ℕ} {d : Fin n → ℕ} (k : Index d) : Block d :=
  Pi.single k.1 (Matrix.single k.2.1 k.2.2 1)

private def coord {n : ℕ} {d : Fin n → ℕ} (x : Block d) (k : Index d) : ℂ :=
  x k.1 k.2.1 k.2.2

private theorem coordUnit {n : ℕ} {d : Fin n → ℕ} (k l : Index d) :
    coord (unitAt k) l = if k = l then 1 else 0 := by
  rcases k with ⟨i,a,b⟩
  rcases l with ⟨j,c,e⟩
  by_cases h : i = j
  · subst j; simp [coord,unitAt,Matrix.single_apply,Prod.ext_iff]
  · have ne : (⟨i,a,b⟩ : Index d) ≠ ⟨j,c,e⟩ := fun eq => h (congrArg Sigma.fst eq)
    simp [coord,unitAt,Pi.single_eq_of_ne (Ne.symm h),ne]

private theorem expandBlock {n : ℕ} {d : Fin n → ℕ} (x : Block d) :
    (∑ k : Index d, coord x k • unitAt k) = x := by
  funext i
  ext a b
  change (∑ k : Index d, coord x k • unitAt k) i a b = x i a b
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul]
  change (∑ k : Index d, coord x k * coord (unitAt k) ⟨i,a,b⟩) = x i a b
  simp only [coordUnit]
  simp [coord]

private theorem squash {n : ℕ} {d : Fin n → ℕ} (x : Block d) (k : Index d) :
    unitAt (d := d) ⟨k.1,k.2.1,k.2.1⟩ * x * unitAt (d := d) ⟨k.1,k.2.2,k.2.2⟩ =
    coord x k • unitAt k := by
  funext i
  by_cases hi : i = k.1
  · subst i; simp [unitAt,coord,Matrix.smul_single]
  · simp [unitAt,Pi.single_eq_of_ne hi]

private theorem kernelCoords {n : ℕ} {d : Fin n → ℕ} {R : Type*} [Ring R] [Algebra ℂ R]
    (q : Block d →ₐ[ℂ] R) (x : Block d) :
    q x = 0 ↔ ∀ k : Index d, q (unitAt k) ≠ 0 → coord x k = 0 := by
  constructor
  · intro h k hk
    have he := congrArg q (squash x k)
    simp only [map_mul,h,mul_zero,zero_mul,map_smul] at he
    exact (smul_eq_zero.mp he.symm).resolve_right hk
  · intro h
    rw [← expandBlock x, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : q (unitAt k) = 0
    · simp [hk]
    · simp [h k hk]

theorem OMA.solution : type_of% @OMA.S_mo_299592.main := by
  classical
  intro G _ _
  let := Fintype.ofFinite G
  let A := MonoidAlgebra ℂ G
  let : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨n,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  let Nrm := {N : Subgroup G // N.Normal}
  let instN (N : Nrm) : N.val.Normal := N.property
  let π (N : Nrm) := mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' N.val)
  let q (N : Nrm) : Block d →ₐ[ℂ] MonoidAlgebra ℂ (G ⧸ N.val) :=
    (π N).comp e.symm.toAlgHom
  have onto (N : Nrm) : Surjective (q N) := by
    intro y
    obtain ⟨x,hx⟩ := Finsupp.mapDomain_surjective (QuotientGroup.mk'_surjective N.val) y.coeff
    refine ⟨e (MonoidAlgebra.ofCoeff x),?_⟩
    change π N (e.symm (e (MonoidAlgebra.ofCoeff x))) = y
    rw [e.symm_apply_apply]
    exact congrArg MonoidAlgebra.ofCoeff hx
  let points (N : Nrm) := Finset.univ.filter (fun k : Index d => q N (unitAt k) ≠ 0)
  have mem (N : Nrm) (k : Index d) : k ∈ points N ↔ q N (unitAt k) ≠ 0 := by simp [points]
  refine ⟨Index d, points, ?_, ?_⟩
  · intro N K
    constructor
    · intro sub g hg
      let x : A := MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 1
      have xp (L : Nrm) : π L x = 0 ↔ g ∈ L.val := by
        simp only [x,π,map_sub,mapDomainAlgHom_apply,mapDomain_single,map_one,sub_eq_zero]
        rw [← QuotientGroup.eq_one_iff]
        constructor
        · intro he
          exact Finsupp.single_left_injective (one_ne_zero : (1:ℂ) ≠ 0)
            (congrArg MonoidAlgebra.coeff he)
        · intro he
          simpa only [QuotientGroup.mk'_apply,he]
      have hK : q K (e x) = 0 := by simpa [q] using (xp K).mpr hg
      have hN := (kernelCoords (q N) (e x)).mpr (fun k hk =>
        (kernelCoords (q K) (e x)).mp hK k ((mem K k).mp (sub ((mem N k).mpr hk))))
      exact (xp N).mp (by simpa [q] using hN)
    · intro sub k hmem
      apply (mem K k).mpr
      intro hz
      let p := QuotientGroup.map K.val N.val (MonoidHom.id G) sub
      have eqH : p.comp (QuotientGroup.mk' K.val) = QuotientGroup.mk' N.val := by ext; rfl
      have factor : π N = (mapDomainAlgHom ℂ ℂ p).comp (π K) := by
        dsimp only [π]
        rw [← mapDomainAlgHom_comp, eqH]
      apply (mem N k).mp hmem
      change π N (e.symm (unitAt k)) = 0
      rw [factor, AlgHom.comp_apply]
      exact (congrArg (mapDomainAlgHom ℂ ℂ p) hz).trans (map_zero _)
  · intro N
    let s := points N
    let L : Block d →ₗ[ℂ] (s → ℂ) :=
      { toFun := fun x k => coord x k.val
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have surL : Surjective L := by
      intro f
      refine ⟨fun i a b => if h : (⟨i,a,b⟩ : Index d) ∈ s then f ⟨_,h⟩ else 0,?_⟩
      funext k
      rcases k with ⟨⟨i,a,b⟩,h⟩
      simpa [L,coord,h]
    have ker : LinearMap.ker L = LinearMap.ker (q N).toLinearMap := by
      ext x
      change (fun k : s => coord x k.val) = 0 ↔ q N x = 0
      rw [kernelCoords]
      exact ⟨fun h k hk => congrFun h ⟨k,(mem N k).mpr hk⟩,
        fun h => funext (fun k => h k ((mem N k).mp k.property))⟩
    let iso := (L.quotKerEquivOfSurjective surL).symm.trans
      ((Submodule.quotEquivOfEq _ _ ker).trans
      ((q N).toLinearMap.quotKerEquivOfSurjective (onto N)))
    let := Fintype.ofFinite (G ⧸ N.val)
    have eq := (iso.trans (MonoidAlgebra.coeffLinearEquiv ℂ)).finrank_eq
    simpa [Module.finrank_pi,Module.finrank_finsupp_self,s,Nat.card_eq_fintype_card] using eq
