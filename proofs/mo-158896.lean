import OMAStatements.S_mo_158896
import Mathlib

/-!
Proof for mo-158896 (the statement is true; classical: Kummer theory and Hilbert 90).

Route: for an open subgroup `H` of `G = Ẑ(1) ⋊ Gal_ℚ` the image in `Gal_ℚ` is `Gal_K` with `K`
finite (`image_open`), `H ∩ Ẑ(1) = Ẑ(1) ^ N` (`zhat_basis`, `zhat_open_subgroup`, `kernel_open`),
membership in `H` over `σ` is decided by the value at `1/N`, a cocycle `γ : Gal_K → μ_N`
(`gamma_exists`); by Hilbert 90 for locally constant cocycles of `Gal_K` in `Qbarˣ`
(`hilbert90`, Poincare series and independence of characters) `γ σ = σ β / β`; a compatible
system of roots of `β ^ N` (`root_system`, divisibility of `Qbarˣ`) gives the continuous crossed
homomorphism `d σ (x) = σ (B x) / B x` with `(d σ, σ) ∈ H` (`kummer_section`), and
`(z, σ) ↦ (z ^ N * d σ, σ)` is the isomorphism of topological groups `Ẑ(1) ⋊ Gal_K ≃ₜ* H` over
`Gal_ℚ` (`iso_of_structure`).
-/

namespace OMA.P_mo_158896

open OMA.S_mo_158896

/-- The algebraic closure is Galois over `ℚ` (for the algebra structure used in the statement).
Used for lemma 1a (Krull topology): the image of an open subgroup in `Gal_ℚ` is `Gal_K` for a
finite `K`. Route: the image is an open subgroup (the projection is open), hence closed, hence
the fixing subgroup of its fixed field (`IntermediateField.fixingSubgroup_fixedField` in
`Mathlib/FieldTheory/Galois/Infinite.lean`), and that field is finite by
`InfiniteGalois.isOpen_iff_finite`. -/
instance : IsGalois ℚ Qbar := by
  have h := @IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra (k := ℚ))
    (AlgebraicClosure.instIsAlgClosure ℚ) _
  convert h
  exact Subsingleton.elim _ _

lemma image_open (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧
      ∀ σ : Qbar ≃ₐ[ℚ] Qbar, (∃ x ∈ H, x.right = σ) ↔ σ ∈ K.fixingSubgroup := by
  let I : Subgroup (Qbar ≃ₐ[ℚ] Qbar) := H.map (SemidirectProduct.rightHom)
  have hImem : ∀ σ, σ ∈ I ↔ ∃ x ∈ H, x.right = σ := by
    intro σ; simp [I, Subgroup.mem_map]
  have hIopen : IsOpen (I : Set (Qbar ≃ₐ[ℚ] Qbar)) := by
    have hemb : IsOpenMap (fun x : G => (x.left, x.right)) := by
      intro U hU
      obtain ⟨V, hV, rfl⟩ := hU
      have : (fun x : G => (x.left, x.right)) '' ((fun x : G => (x.left, x.right)) ⁻¹' V) = V := by
        apply Set.image_preimage_eq
        intro y; exact ⟨⟨y.1, y.2⟩, rfl⟩
      rw [this]; exact hV
    have h2 := isOpenMap_snd _ (hemb _ hH)
    convert h2 using 1
    ext σ
    simp only [SetLike.mem_coe, hImem, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have hIclosed : IsClosed (I : Set (Qbar ≃ₐ[ℚ] Qbar)) := Subgroup.isClosed_of_isOpen I hIopen
  let C : ClosedSubgroup (Qbar ≃ₐ[ℚ] Qbar) := ⟨I, hIclosed⟩
  have hfix := InfiniteGalois.fixingSubgroup_fixedField C
  refine ⟨IntermediateField.fixedField I, ?_, ?_⟩
  · rw [← InfiniteGalois.isOpen_iff_finite]
    have : (IntermediateField.fixedField I).fixingSubgroup = I := hfix
    rw [this]; exact hIopen
  · intro σ
    have : (IntermediateField.fixedField I).fixingSubgroup = I := hfix
    rw [this, hImem]

/-- Lemma 1b-i (basis of the topology of `Ẑ(1)`): an open subgroup contains the kernel of
evaluation at `1/M` for some `M ≥ 1` (a basic neighbourhood fixes finitely many points of `ℚ/ℤ`;
take `M` a common denominator, since `f (k/M) = f (1/M) ^ k`). -/
lemma zhat_basis (U : Subgroup Zhat1) (hU : IsOpen (U : Set Zhat1)) :
    ∃ M : ℕ, 0 < M ∧ ∀ f : Zhat1,
      f (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / M))) = 1 → f ∈ U := by
  let tQ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  have h1 : (U : Set Zhat1) ∈ nhds (1 : Zhat1) := hU.mem_nhds U.one_mem
  rw [nhds_induced] at h1
  obtain ⟨V, hV, hVU⟩ := h1
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, tt, htt, hIV⟩ := hV
  -- a common denominator of the finitely many points of `I`
  let den : Multiplicative QmodZ → ℕ := fun x => (Quotient.out (Multiplicative.toAdd x)).den
  let M : ℕ := ∏ x ∈ hI.toFinset, den x
  have hMpos : 0 < M := Finset.prod_pos (fun x _ => (Quotient.out (Multiplicative.toAdd x)).den_pos)
  refine ⟨M, hMpos, fun f hf => hVU (hIV ?_)⟩
  intro x hx
  have hdvd : den x ∣ M := Finset.dvd_prod_of_mem _ (hI.mem_toFinset.2 hx)
  obtain ⟨c, hc⟩ := hdvd
  have hfx : f x = 1 := by
    set q : ℚ := Quotient.out (Multiplicative.toAdd x) with hq
    have hxq : x = Multiplicative.ofAdd (QuotientAddGroup.mk q) := by
      rw [hq]; simp
    have hqM : q = ((q.num * c : ℤ) : ℚ) * ((1 : ℚ) / M) := by
      have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      have hMc : (M : ℚ) = q.den * c := by exact_mod_cast hc
      have hc0 : (c : ℚ) ≠ 0 := by
        intro h0
        have : (M : ℚ) = 0 := by rw [hMc, h0, mul_zero]
        exact hMpos.ne' (by exact_mod_cast this)
      conv_lhs => rw [← Rat.num_div_den q]
      rw [hMc]
      push_cast
      field_simp
    have : Multiplicative.ofAdd (QuotientAddGroup.mk q : QmodZ) =
        (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / M) : QmodZ)) ^ (q.num * c) := by
      rw [← ofAdd_zsmul, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, ← hqM]
    rw [hxq, this, map_zpow, hf, one_zpow]
  have h1x : ((f x : Qbarˣ) : Qbar) = (((1 : Zhat1) x : Qbarˣ) : Qbar) := by
    rw [hfx]; rfl
  show ((f x : Qbarˣ) : Qbar) ∈ tt x
  rw [h1x]
  exact mem_of_mem_nhds (htt x)

/-- `ℚ/ℤ` is divisible. -/
lemma exists_root (x : Multiplicative QmodZ) (N : ℕ) (hN : 0 < N) : ∃ y, y ^ N = x := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
  refine ⟨Multiplicative.ofAdd (QuotientAddGroup.mk (q / N)), ?_⟩
  rw [← ofAdd_nsmul, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [mul_div_cancel₀ q hN', hq]
  rfl

/-- An element of `Ẑ(1)` trivial at `1/M` is trivial on the `M`-torsion of `ℚ/ℤ`. -/
lemma torsion_eval (f : Zhat1) (M : ℕ) (hM : 0 < M)
    (hf : f (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / M))) = 1)
    (t : Multiplicative QmodZ) (ht : t ^ M = 1) : f t = 1 := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd t)
  have h1 : (M • q : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, hq]
    exact congrArg Multiplicative.toAdd ht
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hqk : q = (k : ℚ) * ((1 : ℚ) / M) := by
    have h2 : (k : ℚ) = M * q := by simpa using hk
    rw [h2]
    field_simp
  have ht' : t = (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / M) : QmodZ)) ^ k := by
    rw [← ofAdd_zsmul, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, ← hqk, hq]
    rfl
  rw [ht', map_zpow, hf, one_zpow]

/-- The kernel of evaluation at `1/M` consists of `M`-th powers. -/
lemma ker_pow (f : Zhat1) (M : ℕ) (hM : 0 < M)
    (hf : f (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / M))) = 1) :
    ∃ g : Zhat1, f = g ^ M := by
  choose r hr using fun x => exists_root x M hM
  have hmulr : ∀ x y, f (r (x * y)) = f (r x) * f (r y) := by
    intro x y
    have h1 : f (r (x * y) * (r x * r y)⁻¹) = 1 :=
      torsion_eval f M hM hf _ (by rw [mul_pow, inv_pow, mul_pow, hr, hr, hr, mul_inv_cancel])
    rw [map_mul, map_inv, map_mul] at h1
    exact mul_inv_eq_one.1 h1
  refine ⟨MonoidHom.mk' (fun x => f (r x)) hmulr, ?_⟩
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.pow_apply, MonoidHom.mk'_apply, ← map_pow, hr]

/-- Lemma 1b-ii (subgroups of `Ẑ(1)` containing the kernel of evaluation at
`1/M`): such a subgroup is `Ẑ(1) ^ N` for a divisor `N` of `M`. -/
lemma zhat_open_subgroup (U : Subgroup Zhat1) (M : ℕ) (hM : 0 < M)
    (hker : ∀ f : Zhat1, f (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / M))) = 1 → f ∈ U) :
    ∃ N : ℕ, 0 < N ∧ ∀ z : Zhat1, z ∈ U ↔ ∃ y : Zhat1, z = y ^ N := by
  classical
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have heM : (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / M) : QmodZ)) ^ M = 1 := by
    rw [← ofAdd_nsmul, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_one_div_cancel hM']
    have h0 : (QuotientAddGroup.mk (1 : ℚ) : QmodZ) = 0 :=
      (QuotientAddGroup.eq_zero_iff 1).2 (AddSubgroup.mem_zmultiples 1)
    rw [h0]
    rfl
  let ev : Zhat1 →* Qbarˣ :=
    MonoidHom.eval (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / M) : QmodZ))
  have hevM : ∀ f : Zhat1, (ev f) ^ M = 1 := by
    intro f
    show (f _) ^ M = 1
    rw [← map_pow, heM, map_one]
  have hker' : ∀ f : Zhat1, ev f = 1 → f ∈ U := hker
  have : NeZero M := ⟨hM.ne'⟩
  have hfinR : (((rootsOfUnity M Qbar : Subgroup Qbarˣ) : Set Qbarˣ)).Finite :=
    Set.finite_coe_iff.1 (inferInstance : Finite (rootsOfUnity M Qbar))
  have hinv : ∀ a b : Zhat1, ev (a * b⁻¹) = ev a * (ev b)⁻¹ := by
    intro a b
    rw [map_mul]
    congr 1
  have hz1 : ∀ (a : Zhat1) (n : ℤ), ev (a ^ n) = ev a ^ n := fun a n => map_zpow ev a n
  have hp1 : ∀ (a : Zhat1) (n : ℕ), ev (a ^ n) = ev a ^ n := fun a n => map_pow ev a n
  have hcancel : ∀ a b : Zhat1, a * b⁻¹ * b = a := fun a b => inv_mul_cancel_right a b
  have hmulz : ∀ (a b : Zhat1) (n : ℤ), (a * b) ^ n = a ^ n * b ^ n := fun a b n => mul_zpow a b n
  have hzm : ∀ (a : Zhat1) (m n : ℤ), a ^ (m * n) = (a ^ m) ^ n := fun a m n => zpow_mul a m n
  have hnc : ∀ (a : Zhat1) (n : ℕ), a ^ (n : ℤ) = a ^ n := fun a n => zpow_natCast a n
  let A : Subgroup Qbarˣ := ev.range
  let B : Subgroup Qbarˣ := U.map ev
  have hAfin : Finite A := by
    have hsub : (A : Set Qbarˣ) ⊆ ((rootsOfUnity M Qbar : Subgroup Qbarˣ) : Set Qbarˣ) := by
      rintro _ ⟨f, rfl⟩
      exact (mem_rootsOfUnity _ _).2 (hevM f)
    exact (hfinR.subset hsub).to_subtype
  have hBfin : Finite B := by
    have hsub : (B : Set Qbarˣ) ⊆ ((rootsOfUnity M Qbar : Subgroup Qbarˣ) : Set Qbarˣ) := by
      rintro _ ⟨f, _, rfl⟩
      exact (mem_rootsOfUnity _ _).2 (hevM f)
    exact (hfinR.subset hsub).to_subtype
  obtain ⟨gA, hgA⟩ := (inferInstance : IsCyclic A).exists_generator
  obtain ⟨gB, hgB⟩ := (inferInstance : IsCyclic B).exists_generator
  obtain ⟨f0, hf0⟩ : ∃ f0 : Zhat1, ev f0 = (gA : Qbarˣ) := gA.2
  obtain ⟨u0, hu0U, hu0⟩ : ∃ u0 ∈ U, ev u0 = (gB : Qbarˣ) := gB.2
  have hA : ∀ f : Zhat1, ∃ i : ℤ, ev f = (ev f0) ^ i := by
    intro f
    obtain ⟨i, hi⟩ := hgA ⟨ev f, f, rfl⟩
    refine ⟨i, ?_⟩
    have h3 : ((gA ^ i : A) : Qbarˣ) = ev f := congrArg Subtype.val hi
    rw [Subgroup.coe_zpow] at h3
    rw [hf0, h3]
  have hB : ∀ z ∈ U, ∃ j : ℤ, ev z = (ev u0) ^ j := by
    intro z hz
    obtain ⟨j, hj⟩ := hgB ⟨ev z, z, hz, rfl⟩
    refine ⟨j, ?_⟩
    have h3 : ((gB ^ j : B) : Qbarˣ) = ev z := congrArg Subtype.val hj
    rw [Subgroup.coe_zpow] at h3
    rw [hu0, h3]
  obtain ⟨k, hk⟩ := hA u0
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hNpos : 0 < Int.gcd k M := Int.gcd_pos_of_ne_zero_right k hMz
  obtain ⟨k', hk'⟩ : ((Int.gcd k M : ℕ) : ℤ) ∣ k := Int.gcd_dvd_left ..
  obtain ⟨m', hm'⟩ : ((Int.gcd k M : ℕ) : ℤ) ∣ (M : ℤ) := Int.gcd_dvd_right ..
  have bez : ((Int.gcd k M : ℕ) : ℤ) = k * Int.gcdA k M + M * Int.gcdB k M := Int.gcd_eq_gcd_ab k M
  have hevMz : ∀ f : Zhat1, (ev f) ^ (M : ℤ) = 1 := fun f => by rw [zpow_natCast]; exact hevM f
  refine ⟨Int.gcd k M, hNpos, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hB z hz
    have h1 : ev (z * ((f0 ^ (k' * j)) ^ ((Int.gcd k M : ℕ) : ℤ))⁻¹) = 1 := by
      rw [hinv, hz1, hz1, hj, hk, mul_inv_eq_one, ← zpow_mul, ← zpow_mul]
      congr 1
      linear_combination j * hk'
    obtain ⟨g, hg⟩ := ker_pow (z * ((f0 ^ (k' * j)) ^ ((Int.gcd k M : ℕ) : ℤ))⁻¹) M hM h1
    refine ⟨g ^ m' * f0 ^ (k' * j), ?_⟩
    have h2 : z = g ^ M * (f0 ^ (k' * j)) ^ ((Int.gcd k M : ℕ) : ℤ) := by
      rw [← hg, hcancel]
    rw [h2, ← hnc (g ^ m' * f0 ^ (k' * j)) (Int.gcd k M), hmulz, ← hzm g,
      mul_comm m', ← hm', hnc g M]
  · rintro ⟨y, rfl⟩
    obtain ⟨i, hi⟩ := hA y
    have h1 : ev (y ^ (Int.gcd k M) * (u0 ^ (i * Int.gcdA k M))⁻¹) = 1 := by
      rw [hinv, hz1, hp1, hi, hk, mul_inv_eq_one, ← zpow_natCast, ← zpow_mul,
        ← zpow_mul, bez, mul_add, zpow_add]
      have h3 : (ev f0) ^ (i * (M * Int.gcdB k M)) = 1 := by
        rw [mul_left_comm, zpow_mul, hevMz, one_zpow]
      rw [h3, mul_one]
      congr 1
      ring
    have h2 := U.mul_mem (hker' _ h1) (U.zpow_mem hu0U (i * Int.gcdA k M))
    rwa [hcancel] at h2

/-- Lemma 1b (glue): `H ∩ Ẑ(1)` is an open subgroup of `Ẑ(1)`, hence `Ẑ(1) ^ N`. -/
lemma kernel_open (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ N : ℕ, 0 < N ∧ ∀ z : Zhat1, SemidirectProduct.inl z ∈ H ↔ ∃ y : Zhat1, z = y ^ N := by
  let U : Subgroup Zhat1 := H.comap (SemidirectProduct.inl)
  have hcont : Continuous (fun z : Zhat1 => (SemidirectProduct.inl z : G)) := by
    apply continuous_induced_rng.2
    exact continuous_id.prodMk continuous_const
  have hU : IsOpen (U : Set Zhat1) := hH.preimage hcont
  obtain ⟨M, hM, hker⟩ := zhat_basis U hU
  obtain ⟨N, hN, hUN⟩ := zhat_open_subgroup U M hM hker
  exact ⟨N, hN, fun z => hUN z⟩

lemma eN_pow (N : ℕ) (hN : 0 < N) :
    (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / N) : QmodZ)) ^ N = 1 := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← ofAdd_nsmul, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_one_div_cancel hN']
  have h0 : (QuotientAddGroup.mk (1 : ℚ) : QmodZ) = 0 :=
    (QuotientAddGroup.eq_zero_iff 1).2 (AddSubgroup.mem_zmultiples 1)
  rw [h0]
  rfl

lemma pow_iff_eval (N : ℕ) (hN : 0 < N) (z : Zhat1) :
    (∃ y : Zhat1, z = y ^ N) ↔
      z (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / N))) = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [MonoidHom.pow_apply, ← map_pow, eN_pow N hN, map_one]
  · exact ker_pow z N hN

/-- Step A of the Kummer section: membership in `H` over `σ ∈ Gal_K` is decided by the
value at `1/N`, and that value `γ σ` is a cocycle with values in `μ_N`. -/
lemma gamma_exists (H : Subgroup G) (K : IntermediateField ℚ Qbar)
    (himg : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, (∃ x ∈ H, x.right = σ) ↔ σ ∈ K.fixingSubgroup)
    (N : ℕ) (hN : 0 < N) (hker : ∀ z : Zhat1, SemidirectProduct.inl z ∈ H ↔ ∃ y : Zhat1, z = y ^ N) :
    ∃ γ : K.fixingSubgroup → Qbarˣ,
      (∀ (σ : K.fixingSubgroup) (w : Zhat1), (⟨w, σ⟩ : G) ∈ H ↔
        w (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / N))) = γ σ) ∧
      (∀ σ τ : K.fixingSubgroup, γ (σ * τ) =
        γ σ * Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar) (γ τ)) ∧
      ∀ σ : K.fixingSubgroup, γ σ ^ N = 1 := by
  have hc0 : ∀ σ : K.fixingSubgroup, ∃ x ∈ H, x.right = (σ : Qbar ≃ₐ[ℚ] Qbar) :=
    fun σ => (himg σ).2 σ.2
  choose c hcH hcr using hc0
  have hmemiff : ∀ (σ : K.fixingSubgroup) (w : Zhat1), (⟨w, σ⟩ : G) ∈ H ↔
      w (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / N))) =
        (c σ).left (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / N))) := by
    intro σ w
    have key : (⟨w, σ⟩ : G) * (c σ)⁻¹ = SemidirectProduct.inl (w * ((c σ).left)⁻¹) := by
      ext
      · simp [hcr σ]
      · simp [hcr σ]
    have h1 : (⟨w, σ⟩ : G) ∈ H ↔ (⟨w, σ⟩ : G) * (c σ)⁻¹ ∈ H :=
      ⟨fun h => H.mul_mem h (H.inv_mem (hcH σ)), fun h => by
        have := H.mul_mem h (hcH σ)
        rwa [inv_mul_cancel_right] at this⟩
    rw [h1, key, hker, pow_iff_eval N hN, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one]
  refine ⟨fun σ => (c σ).left (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / N))),
    hmemiff, fun σ τ => ?_, fun σ => ?_⟩
  · have h1 : (⟨(c σ).left * galAct (σ : Qbar ≃ₐ[ℚ] Qbar) (c τ).left,
        ((σ * τ : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar)⟩ : G) ∈ H := by
      have h2 := H.mul_mem (hcH σ) (hcH τ)
      have h3 : c σ * c τ = (⟨(c σ).left * galAct (σ : Qbar ≃ₐ[ℚ] Qbar) (c τ).left,
          ((σ * τ : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar)⟩ : G) := by
        ext
        · simp [hcr σ]
        · simp [hcr σ, hcr τ]
      rwa [h3] at h2
    have h4 := (hmemiff (σ * τ) _).1 h1
    beta_reduce
    rw [← h4, MonoidHom.mul_apply]
    rfl
  · show ((c σ).left _) ^ N = 1
    rw [← map_pow, eN_pow N hN, map_one]

/-- Continuity into `Ẑ(1)` is continuity of every coordinate (into discrete `Qbar`). -/
lemma cont_iff {X : Type} [TopologicalSpace X] (F : X → Zhat1) :
    Continuous F ↔ ∀ x, @Continuous X Qbar _ ⊥ (fun a => ((F a x : Qbarˣ) : Qbar)) := by
  let tQ : TopologicalSpace Qbar := ⊥
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

lemma cont_eval (x : Multiplicative QmodZ) :
    @Continuous Zhat1 Qbar _ ⊥ (fun f => ((f x : Qbarˣ) : Qbar)) :=
  (cont_iff id).1 continuous_id x

/-- Evaluation at a point is continuous on `Gal_ℚ` (Krull topology) into discrete `Qbar`. -/
lemma cont_gal_eval (a : Qbar) : @Continuous (Qbar ≃ₐ[ℚ] Qbar) Qbar _ ⊥ (fun σ => σ a) := by
  let tQ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro b
  rw [isOpen_iff_mem_nhds]
  intro σ0 hσ0
  have hop := stabilizer_isOpen_of_isIntegral (K := ℚ) (L := Qbar) a
  have h1 : IsOpen ((fun τ => σ0 * τ) ''
      (MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) a : Set (Qbar ≃ₐ[ℚ] Qbar))) :=
    (Homeomorph.mulLeft σ0).isOpenMap _ hop
  refine Filter.mem_of_superset (h1.mem_nhds ⟨1, one_mem _, mul_one σ0⟩) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have h2 : τ a = a := hτ
  show (σ0 * τ) a = b
  rw [AlgEquiv.mul_apply, h2]
  exact hσ0

/-- Hilbert 90 for `Qbar / K` and continuous cocycles: a locally constant crossed homomorphism
`Gal_K → Qbarˣ` is a coboundary. `γ` is trivial on the open subgroup `Γ1 = γ⁻¹ {1}` and right
invariant under it; `Gal_K / Γ1` is finite; for `a` in the fixed field of `Γ1` the Poincare series
`b = ∑_{τ ∈ Gal_K / Γ1} γ τ * τ a` satisfies `σ b = (γ σ)⁻¹ b`, and `b ≠ 0` for some `a` by
independence of characters; take `β = b⁻¹`. -/
lemma hilbert90 (K : IntermediateField ℚ Qbar) (hK : FiniteDimensional ℚ K)
    (γ : K.fixingSubgroup → Qbarˣ)
    (hcoc : ∀ σ τ : K.fixingSubgroup, γ (σ * τ) =
      γ σ * Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar) (γ τ))
    (hopen : ∀ ζ : Qbarˣ, IsOpen (γ ⁻¹' {ζ})) :
    ∃ β : Qbarˣ, ∀ σ : K.fixingSubgroup,
      γ σ = Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar) β * β⁻¹ := by
  classical
  have hγ1 : γ 1 = 1 := by
    have h := hcoc 1 1
    rw [mul_one] at h
    have h2 : Units.map (((1 : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar) (γ 1) = γ 1 := by
      ext
      rfl
    rw [h2] at h
    have h3 := congrArg (fun x => (γ 1)⁻¹ * x) h
    simpa using h3.symm
  let Γ1 : Subgroup K.fixingSubgroup :=
    { carrier := {σ | γ σ = 1}
      one_mem' := hγ1
      mul_mem' := fun {σ τ} hσ hτ => by
        show γ (σ * τ) = 1
        rw [hcoc, show γ σ = 1 from hσ, show γ τ = 1 from hτ, map_one, mul_one]
      inv_mem' := fun {σ} hσ => by
        show γ σ⁻¹ = 1
        have h := hcoc σ⁻¹ σ
        rw [inv_mul_cancel, hγ1, show γ σ = 1 from hσ, map_one, mul_one] at h
        exact h.symm }
  have hΓ1open : IsOpen (Γ1 : Set K.fixingSubgroup) := hopen 1
  have hright : ∀ (τ ρ : K.fixingSubgroup), ρ ∈ Γ1 → γ (τ * ρ) = γ τ := by
    intro τ ρ hρ
    rw [hcoc, show γ ρ = 1 from hρ, map_one, mul_one]
  have hΓclosed : IsClosed (K.fixingSubgroup : Set (Qbar ≃ₐ[ℚ] Qbar)) :=
    IntermediateField.fixingSubgroup_isClosed K
  have hcomp : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 hΓclosed.isCompact
  have hfin : Finite (K.fixingSubgroup ⧸ Γ1) := Subgroup.quotient_finite_of_isOpen Γ1 hΓ1open
  cases nonempty_fintype (K.fixingSubgroup ⧸ Γ1)
  let Γ1' : Subgroup (Qbar ≃ₐ[ℚ] Qbar) := Γ1.map K.fixingSubgroup.subtype
  have hΓ1'closed : IsClosed (Γ1' : Set (Qbar ≃ₐ[ℚ] Qbar)) := by
    have h1 : IsClosed (Γ1 : Set K.fixingSubgroup) := Subgroup.isClosed_of_isOpen Γ1 hΓ1open
    have h2 := hΓclosed.isClosedMap_subtype_val _ h1
    convert h2 using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  let C : ClosedSubgroup (Qbar ≃ₐ[ℚ] Qbar) := ⟨Γ1', hΓ1'closed⟩
  have hfix : (IntermediateField.fixedField Γ1').fixingSubgroup = Γ1' :=
    InfiniteGalois.fixingSubgroup_fixedField C
  have hFfix : ∀ (a : IntermediateField.fixedField Γ1') (ρ : K.fixingSubgroup), ρ ∈ Γ1 →
      (ρ : Qbar ≃ₐ[ℚ] Qbar) (a : Qbar) = a := by
    intro a ρ hρ
    exact a.2 ⟨(ρ : Qbar ≃ₐ[ℚ] Qbar), ⟨ρ, hρ, rfl⟩⟩
  let χ : (K.fixingSubgroup ⧸ Γ1) → (IntermediateField.fixedField Γ1' →* Qbar) := fun q =>
    { toFun := fun a => ((Quotient.out q : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar) (a : Qbar)
      map_one' := by simp
      map_mul' := fun a b => by simp }
  have hχinj : Function.Injective χ := by
    intro q q' h
    have h2 : (((Quotient.out q)⁻¹ * Quotient.out q' : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar) ∈
        Γ1' := by
      rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h3 := congrArg (fun f : IntermediateField.fixedField Γ1' →* Qbar => f ⟨x, hx⟩) h
      have h4 : ((Quotient.out q : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar) x =
          ((Quotient.out q' : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar) x := h3
      show ((Quotient.out q : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar).symm
        (((Quotient.out q' : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar) x) = x
      rw [← h4]
      exact AlgEquiv.symm_apply_apply _ x
    obtain ⟨ρ, hρ, hρe⟩ := h2
    have h5 : ρ = (Quotient.out q)⁻¹ * Quotient.out q' := Subtype.ext hρe
    rw [h5] at hρ
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.2 hρ
  have hli := (linearIndependent_monoidHom (IntermediateField.fixedField Γ1') Qbar).comp χ hχinj
  rw [Fintype.linearIndependent_iff] at hli
  have hex : ∃ a : IntermediateField.fixedField Γ1',
      ∑ q, ((γ (Quotient.out q) : Qbarˣ) : Qbar) * χ q a ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    have h0 := hli (fun q => ((γ (Quotient.out q) : Qbarˣ) : Qbar)) (by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp]
      exact hne a) (QuotientGroup.mk 1)
    exact Units.ne_zero _ h0
  obtain ⟨a, hb⟩ := hex
  have hequiv : ∀ σ : K.fixingSubgroup,
      (σ : Qbar ≃ₐ[ℚ] Qbar) (∑ q, ((γ (Quotient.out q) : Qbarˣ) : Qbar) * χ q a) =
        (((γ σ)⁻¹ : Qbarˣ) : Qbar) * ∑ q, ((γ (Quotient.out q) : Qbarˣ) : Qbar) * χ q a := by
    intro σ
    rw [map_sum, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun (q : K.fixingSubgroup ⧸ Γ1) _ => ?_)
      (Equiv.sum_comp (MulAction.toPerm σ : Equiv.Perm (K.fixingSubgroup ⧸ Γ1))
        (fun i => (((γ σ)⁻¹ : Qbarˣ) : Qbar) * (((γ (Quotient.out i) : Qbarˣ) : Qbar) * χ i a)))
    have hρ : ((Quotient.out (σ • (q : K.fixingSubgroup ⧸ Γ1)))⁻¹ * (σ * Quotient.out q) : K.fixingSubgroup) ∈ Γ1 := by
      apply QuotientGroup.eq.1
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have hστ : σ * Quotient.out q =
        Quotient.out (σ • (q : K.fixingSubgroup ⧸ Γ1)) * ((Quotient.out (σ • (q : K.fixingSubgroup ⧸ Γ1)))⁻¹ * (σ * Quotient.out q)) :=
      (mul_inv_cancel_left _ _).symm
    have e1 : γ (σ * Quotient.out q) = γ (Quotient.out (σ • (q : K.fixingSubgroup ⧸ Γ1))) := by
      rw [hστ]
      exact hright _ _ hρ
    have e2 : (σ : Qbar ≃ₐ[ℚ] Qbar) (((Quotient.out q : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar)
        (a : Qbar)) = ((Quotient.out (σ • (q : K.fixingSubgroup ⧸ Γ1)) : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar) (a : Qbar) := by
      have h6 : (σ : Qbar ≃ₐ[ℚ] Qbar) (((Quotient.out q : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar)
          (a : Qbar)) = ((σ * Quotient.out q : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar) (a : Qbar) := rfl
      rw [h6, hστ]
      show ((Quotient.out (σ • (q : K.fixingSubgroup ⧸ Γ1)) : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar)
        ((((Quotient.out (σ • (q : K.fixingSubgroup ⧸ Γ1)))⁻¹ * (σ * Quotient.out q) : K.fixingSubgroup) :
          Qbar ≃ₐ[ℚ] Qbar) (a : Qbar)) = _
      rw [hFfix a _ hρ]
    have e3 : (σ : Qbar ≃ₐ[ℚ] Qbar) ((γ (Quotient.out q) : Qbarˣ) : Qbar) =
        (((γ σ)⁻¹ : Qbarˣ) : Qbar) * ((γ (Quotient.out (σ • (q : K.fixingSubgroup ⧸ Γ1))) : Qbarˣ) : Qbar) := by
      have h := hcoc σ (Quotient.out q)
      rw [e1] at h
      have h' : Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar) (γ (Quotient.out q)) =
          (γ σ)⁻¹ * γ (Quotient.out (σ • (q : K.fixingSubgroup ⧸ Γ1))) := by rw [h, inv_mul_cancel_left]
      exact congrArg (fun u : Qbarˣ => (u : Qbar)) h'
    rw [map_mul, e3]
    show _ * (σ : Qbar ≃ₐ[ℚ] Qbar) (((Quotient.out q : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar)
        (a : Qbar)) = _ * (_ * ((Quotient.out (σ • (q : K.fixingSubgroup ⧸ Γ1)) : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar) (a : Qbar))
    rw [e2, mul_assoc]
    rfl
  refine ⟨(Units.mk0 _ hb)⁻¹, fun σ => ?_⟩
  apply Units.ext
  have h7 : ((Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar) (Units.mk0 _ hb)⁻¹ *
      ((Units.mk0 _ hb)⁻¹)⁻¹ : Qbarˣ) : Qbar) =
      ((σ : Qbar ≃ₐ[ℚ] Qbar) (∑ q, ((γ (Quotient.out q) : Qbarˣ) : Qbar) * χ q a))⁻¹ *
        ∑ q, ((γ (Quotient.out q) : Qbarˣ) : Qbar) * χ q a := by
    simp
  rw [h7, hequiv σ, mul_inv, Units.val_inv_eq_inv_val, inv_inv, mul_assoc, inv_mul_cancel₀ hb,
    mul_one]

/-- Compatible system of roots: `Qbarˣ` is divisible, so the homomorphism
`(1/N) ℤ → Qbarˣ`, `k/N ↦ β ^ k`, extends to `ℚ`. -/
lemma root_system (β : Qbarˣ) (N : ℕ) (hN : 0 < N) :
    ∃ B : Multiplicative ℚ →* Qbarˣ, B (Multiplicative.ofAdd ((1 : ℚ) / N)) = β := by
  classical
  have hN' : ((1 : ℚ) / N) ≠ 0 := by positivity
  have hsurj : ∀ {n : ℤ}, n ≠ 0 → Function.Surjective (fun a : Additive Qbarˣ => n • a) := by
    intro n hn a
    have hnat : 0 < n.natAbs := Int.natAbs_pos.2 hn
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : Qbarˣ) : Qbar) hnat
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hnat.ne'] at hz
      exact (Units.ne_zero _) hz.symm
    have hu : (Units.mk0 z hz0) ^ n.natAbs = Additive.toMul a := Units.ext (by simpa using hz)
    rcases Int.natAbs_eq n with h | h
    · refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
      show Additive.ofMul ((Units.mk0 z hz0) ^ n) = a
      rw [h, zpow_natCast, hu]
      rfl
    · refine ⟨Additive.ofMul (Units.mk0 z hz0)⁻¹, ?_⟩
      show Additive.ofMul ((Units.mk0 z hz0)⁻¹ ^ n) = a
      rw [h, zpow_neg, zpow_natCast, inv_pow, inv_inv, hu]
      rfl
  let inst : DivisibleBy (Additive Qbarˣ) ℤ := divisibleByOfSMulRightSurj _ _ hsurj
  have hinj : Function.Injective (zmultiplesHom ℚ ((1 : ℚ) / N)) := by
    intro a b hab
    have h1 : (a : ℚ) * ((1 : ℚ) / N) = (b : ℚ) * ((1 : ℚ) / N) := by
      simpa [zmultiplesHom_apply] using hab
    exact_mod_cast mul_right_cancel₀ hN' h1
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Qbarˣ)).extension_property_addMonoidHom
    (zmultiplesHom ℚ ((1 : ℚ) / N)) hinj (zmultiplesHom (Additive Qbarˣ) (Additive.ofMul β))
  refine ⟨AddMonoidHom.toMultiplicativeLeft h, ?_⟩
  have h1 : h ((1 : ℚ) / N) = Additive.ofMul β := by
    have h2 := congrArg (fun F : ℤ →+ Additive Qbarˣ => F 1) hh
    simpa [zmultiplesHom_apply] using h2
  show Additive.toMul (h ((1 : ℚ) / N)) = β
  rw [h1]
  rfl

/-- Lemma 1c, from `hilbert90` and `root_system`: a continuous section of
`H → Gal_K` given by a continuous crossed homomorphism into `Ẑ(1)`. -/
lemma kummer_section (H : Subgroup G) (hH : IsOpen (H : Set G)) (K : IntermediateField ℚ Qbar)
    (hK : FiniteDimensional ℚ K)
    (himg : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, (∃ x ∈ H, x.right = σ) ↔ σ ∈ K.fixingSubgroup)
    (N : ℕ) (hN : 0 < N) (hker : ∀ z : Zhat1, SemidirectProduct.inl z ∈ H ↔ ∃ y : Zhat1, z = y ^ N) :
    ∃ d : K.fixingSubgroup → Zhat1, Continuous d ∧
      (∀ σ τ : K.fixingSubgroup, d (σ * τ) = d σ * galActK K σ (d τ)) ∧
      ∀ σ : K.fixingSubgroup, (⟨d σ, σ⟩ : G) ∈ H := by
  let tQ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨γ, hγ1, hγ2, hγ3⟩ := gamma_exists H K himg N hN hker
  have hopen : ∀ ζ : Qbarˣ, IsOpen (γ ⁻¹' {ζ}) := by
    intro ζ
    have hpairG : Continuous (fun x : G => (x.left, x.right)) := continuous_induced_dom
    have hemb : IsOpenMap (fun x : G => (x.left, x.right)) := by
      intro U hU
      obtain ⟨V, hV, rfl⟩ := hU
      have : (fun x : G => (x.left, x.right)) '' ((fun x : G => (x.left, x.right)) ⁻¹' V) = V := by
        apply Set.image_preimage_eq
        intro y; exact ⟨⟨y.1, y.2⟩, rfl⟩
      rw [this]; exact hV
    have hev : Continuous (fun x : G =>
        ((x.left (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / N))) : Qbarˣ) : Qbar)) :=
      (cont_eval _).comp (continuous_fst.comp hpairG)
    have hS : IsOpen ((H : Set G) ∩ (fun x : G =>
        ((x.left (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / N))) : Qbarˣ) : Qbar)) ⁻¹'
          {(ζ : Qbar)}) := hH.inter ((isOpen_discrete _).preimage hev)
    have h2 := (isOpenMap_snd _ (hemb _ hS)).preimage continuous_subtype_val
      (f := fun σ : K.fixingSubgroup => (σ : Qbar ≃ₐ[ℚ] Qbar))
    convert h2 using 1
    ext σ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, Set.mem_inter_iff,
      SetLike.mem_coe]
    constructor
    · intro hσ
      obtain ⟨x, hxH, hxr⟩ := (himg σ).2 σ.2
      have hx : x = (⟨x.left, σ⟩ : G) := SemidirectProduct.ext rfl hxr
      refine ⟨(x.left, x.right), ⟨x, ⟨hxH, ?_⟩, rfl⟩, hxr⟩
      rw [hx] at hxH
      rw [(hγ1 σ x.left).1 hxH, hσ]
    · rintro ⟨_, ⟨x, ⟨hxH, hxζ⟩, rfl⟩, hxr⟩
      have hx : x = (⟨x.left, σ⟩ : G) := SemidirectProduct.ext rfl hxr
      rw [hx] at hxH
      have h3 := (hγ1 σ x.left).1 hxH
      exact Units.ext (by rw [← h3]; exact hxζ)
  obtain ⟨β, hβ⟩ := hilbert90 K hK γ hγ2 hopen
  obtain ⟨B, hB⟩ := root_system β N hN
  have hσβ : ∀ σ : K.fixingSubgroup,
      Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar) β = γ σ * β := fun σ => by
    rw [hβ σ, inv_mul_cancel_right]
  have hB1 : B (Multiplicative.ofAdd (1 : ℚ)) = β ^ N := by
    have h1 : (Multiplicative.ofAdd (1 : ℚ)) = (Multiplicative.ofAdd ((1 : ℚ) / N)) ^ N := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one_div_cancel hN']
    rw [h1, map_pow, hB]
  have hfix : ∀ σ : K.fixingSubgroup,
      Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar) (B (Multiplicative.ofAdd (1 : ℚ))) =
        B (Multiplicative.ofAdd (1 : ℚ)) := by
    intro σ
    rw [hB1, map_pow, hσβ, mul_pow, hγ3, one_mul]
  let φ : K.fixingSubgroup → (Multiplicative ℚ →* Qbarˣ) := fun σ =>
    (Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar)).comp B * B⁻¹
  have hφker : ∀ σ : K.fixingSubgroup,
      AddSubgroup.zmultiples (1 : ℚ) ≤ (MonoidHom.toAdditiveRight (φ σ)).ker := by
    intro σ q hq
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hq
    rw [AddMonoidHom.mem_ker]
    have h1 : (Multiplicative.ofAdd (n • (1 : ℚ))) = (Multiplicative.ofAdd (1 : ℚ)) ^ n :=
      ofAdd_zsmul _ _
    have h2 : φ σ ((Multiplicative.ofAdd (1 : ℚ)) ^ n) = 1 := by
      rw [map_zpow]
      show (Units.map _ (B (Multiplicative.ofAdd 1)) * (B (Multiplicative.ofAdd 1))⁻¹) ^ n = 1
      rw [hfix, mul_inv_cancel, one_zpow]
    show Additive.ofMul (φ σ (Multiplicative.ofAdd (n • (1 : ℚ)))) = 0
    rw [h1, h2]
    rfl
  let d : K.fixingSubgroup → Zhat1 := fun σ => AddMonoidHom.toMultiplicativeLeft
    (QuotientAddGroup.lift _ (MonoidHom.toAdditiveRight (φ σ)) (hφker σ))
  have hd : ∀ (σ : K.fixingSubgroup) (q : ℚ), d σ (Multiplicative.ofAdd (QuotientAddGroup.mk q)) =
      Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar) (B (Multiplicative.ofAdd q)) *
        (B (Multiplicative.ofAdd q))⁻¹ := fun σ q => rfl
  have hsurj : ∀ x : Multiplicative QmodZ, ∃ q : ℚ,
      x = Multiplicative.ofAdd (QuotientAddGroup.mk q) := by
    intro x
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
    exact ⟨q, by rw [hq]; rfl⟩
  refine ⟨d, ?_, ?_, ?_⟩
  · refine (cont_iff d).2 fun x => ?_
    obtain ⟨q, rfl⟩ := hsurj x
    have h1 : Continuous (fun σ : K.fixingSubgroup =>
        (σ : Qbar ≃ₐ[ℚ] Qbar) ((B (Multiplicative.ofAdd q) : Qbarˣ) : Qbar)) :=
      (cont_gal_eval _).comp continuous_subtype_val
    have h2 := (continuous_of_discreteTopology
      (f := fun a : Qbar => a * (((B (Multiplicative.ofAdd q))⁻¹ : Qbarˣ) : Qbar))).comp h1
    refine h2.congr fun σ => ?_
    rw [hd, Units.val_mul]
    rfl
  · intro σ τ
    refine MonoidHom.ext fun x => ?_
    obtain ⟨q, rfl⟩ := hsurj x
    rw [MonoidHom.mul_apply, hd, hd]
    show _ = _ * Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar)
      (d τ (Multiplicative.ofAdd (QuotientAddGroup.mk q)))
    rw [hd, map_mul, map_inv]
    have h1 : Units.map (((σ * τ : K.fixingSubgroup) : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar)
        (B (Multiplicative.ofAdd q)) = Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar)
          (Units.map ((τ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar) (B (Multiplicative.ofAdd q))) := by
      ext
      rfl
    rw [h1, mul_comm (Units.map ((σ : Qbar ≃ₐ[ℚ] Qbar) : Qbar →* Qbar) (B (Multiplicative.ofAdd q))),
      mul_assoc, mul_inv_cancel_comm_assoc, mul_comm]
  · intro σ
    rw [hγ1]
    exact (hd σ _).trans (by rw [hB, hβ])

/-- The structure of an open subgroup (glue of 1a, 1b, 1c). -/
lemma structure_of_open (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧
      ∃ N : ℕ, 0 < N ∧ ∃ d : K.fixingSubgroup → Zhat1, Continuous d ∧
        (∀ σ τ : K.fixingSubgroup, d (σ * τ) = d σ * galActK K σ (d τ)) ∧
        ∀ x : G, x ∈ H ↔ ∃ hx : x.right ∈ K.fixingSubgroup, ∃ z : Zhat1,
          x.left = z ^ N * d ⟨x.right, hx⟩ := by
  obtain ⟨K, hK, himg⟩ := image_open H hH
  obtain ⟨N, hN, hker⟩ := kernel_open H hH
  obtain ⟨d, hd, hcoc, hdH⟩ := kummer_section H hH K hK himg N hN hker
  refine ⟨K, hK, N, hN, d, hd, hcoc, fun x => ?_⟩
  have key : ∀ hx : x.right ∈ K.fixingSubgroup,
      x * (⟨d ⟨x.right, hx⟩, x.right⟩ : G)⁻¹ = SemidirectProduct.inl (x.left * (d ⟨x.right, hx⟩)⁻¹) := by
    intro hx
    ext
    · simp
    · simp
  constructor
  · intro hxH
    have hx : x.right ∈ K.fixingSubgroup := (himg x.right).1 ⟨x, hxH, rfl⟩
    refine ⟨hx, ?_⟩
    have h1 : x * (⟨d ⟨x.right, hx⟩, x.right⟩ : G)⁻¹ ∈ H := H.mul_mem hxH (H.inv_mem (hdH _))
    rw [key hx, hker] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, by rw [← hy]; ext a; simp⟩
  · rintro ⟨hx, z, hz⟩
    have h1 : SemidirectProduct.inl (x.left * (d ⟨x.right, hx⟩)⁻¹) ∈ H := by
      rw [hker]; exact ⟨z, by rw [hz]; ext a; simp⟩
    rw [← key hx] at h1
    have h2 := H.mul_mem h1 (hdH ⟨x.right, hx⟩)
    rwa [inv_mul_cancel_right] at h2

/-- `Ẑ(1)` is torsion free: the `N`-th power map is injective (used for `iso_of_structure`). -/
lemma pow_inj (N : ℕ) (hN : 0 < N) (z w : Zhat1) (h : z ^ N = w ^ N) : z = w := by
  refine MonoidHom.ext (fun x => ?_)
  obtain ⟨y, rfl⟩ := exists_root x N hN
  have := congrArg (fun f : Zhat1 => f y) h
  simp only [MonoidHom.pow_apply] at this
  rw [map_pow, map_pow]
  exact this

/-- Lemma 2 (bookkeeping): the twisted N-th power map is the required
isomorphism. -/
lemma iso_of_structure (H : Subgroup G) (K : IntermediateField ℚ Qbar) (N : ℕ) (hN : 0 < N)
    (d : K.fixingSubgroup → Zhat1) (hd : Continuous d)
    (hcoc : ∀ σ τ : K.fixingSubgroup, d (σ * τ) = d σ * galActK K σ (d τ))
    (hmem : ∀ x : G, x ∈ H ↔ ∃ hx : x.right ∈ K.fixingSubgroup, ∃ z : Zhat1,
          x.left = z ^ N * d ⟨x.right, hx⟩) :
    ∃ e : (Zhat1 ⋊[galActK K] K.fixingSubgroup) ≃ₜ* H,
      ∀ x, ((e x : G)).right = (x.right : Qbar ≃ₐ[ℚ] Qbar) := by
  classical
  let tQ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  have hmemf : ∀ x : Zhat1 ⋊[galActK K] K.fixingSubgroup,
      (⟨x.left ^ N * d x.right, (x.right : Qbar ≃ₐ[ℚ] Qbar)⟩ : G) ∈ H :=
    fun x => (hmem _).2 ⟨x.right.2, x.left, rfl⟩
  have hfst : ∀ h : H, (h : G).right ∈ K.fixingSubgroup := fun h => ((hmem h).1 h.2).fst
  have hex : ∀ h : H, ∃ z : Zhat1, (h : G).left = z ^ N * d ⟨(h : G).right, hfst h⟩ := by
    intro h
    obtain ⟨hx, z, hz⟩ := (hmem h).1 h.2
    exact ⟨z, hz⟩
  choose zf hzf using hex
  let e0 : (Zhat1 ⋊[galActK K] K.fixingSubgroup) ≃ H :=
    { toFun := fun x => ⟨_, hmemf x⟩
      invFun := fun h => ⟨zf h, ⟨(h : G).right, hfst h⟩⟩
      left_inv := fun x => by
        have h1 := hzf ⟨_, hmemf x⟩
        have h2 : x.left ^ N = (zf ⟨_, hmemf x⟩) ^ N := mul_right_cancel h1
        exact SemidirectProduct.ext (pow_inj N hN _ _ h2).symm rfl
      right_inv := fun h => by
        apply Subtype.ext
        exact SemidirectProduct.ext (hzf h).symm rfl }
  have hφ : ∀ (σ : K.fixingSubgroup) (z : Zhat1),
      galActK K σ z = galAct (σ : Qbar ≃ₐ[ℚ] Qbar) z := fun _ _ => rfl
  have hmul : ∀ x y : Zhat1 ⋊[galActK K] K.fixingSubgroup, e0 (x * y) = e0 x * e0 y := by
    intro x y
    apply Subtype.ext
    refine SemidirectProduct.ext ?_ rfl
    show (x * y).left ^ N * d (x * y).right =
      (x.left ^ N * d x.right) * galAct (x.right : Qbar ≃ₐ[ℚ] Qbar) (y.left ^ N * d y.right)
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hcoc, mul_pow]
    simp only [hφ, map_mul]
    have hp : ∀ (σ : Qbar ≃ₐ[ℚ] Qbar) (z : Zhat1), galAct σ (z ^ N) = (galAct σ z) ^ N :=
      fun σ z => map_pow (galAct σ) z N
    rw [hp]
    exact mul_mul_mul_comm (x.left ^ N) _ _ _
  have hpair : Continuous (fun x : Zhat1 ⋊[galActK K] K.fixingSubgroup => (x.left, x.right)) :=
    continuous_induced_dom
  have hpairG : Continuous (fun x : G => (x.left, x.right)) := continuous_induced_dom
  have hleft : Continuous (fun x : Zhat1 ⋊[galActK K] K.fixingSubgroup => x.left) :=
    continuous_fst.comp hpair
  have hright : Continuous (fun x : Zhat1 ⋊[galActK K] K.fixingSubgroup => x.right) :=
    continuous_snd.comp hpair
  have hGl : Continuous (fun h : H => (h : G).left) :=
    (continuous_fst.comp hpairG).comp continuous_subtype_val
  have hGr : Continuous (fun h : H => (h : G).right) :=
    (continuous_snd.comp hpairG).comp continuous_subtype_val
  have hσ : Continuous (fun h : H => (⟨(h : G).right, hfst h⟩ : K.fixingSubgroup)) :=
    Continuous.subtype_mk hGr _
  have hc1 : Continuous e0 := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_induced_rng.2 ?_
    refine Continuous.prodMk ?_ (continuous_subtype_val.comp hright)
    refine (cont_iff _).2 fun q => ?_
    have a1 : Continuous (fun x : Zhat1 ⋊[galActK K] K.fixingSubgroup =>
        ((x.left q : Qbarˣ) : Qbar)) := (cont_eval q).comp hleft
    have a2 : Continuous (fun x : Zhat1 ⋊[galActK K] K.fixingSubgroup =>
        ((d x.right q : Qbarˣ) : Qbar)) := (cont_eval q).comp (hd.comp hright)
    have a3 := (continuous_of_discreteTopology (f := fun p : Qbar × Qbar => p.1 ^ N * p.2)).comp
      (a1.prodMk a2)
    refine a3.congr (fun x => ?_)
    simp [MonoidHom.mul_apply, MonoidHom.pow_apply]
  have hc2 : Continuous e0.symm := by
    refine continuous_induced_rng.2 ?_
    refine Continuous.prodMk ?_ hσ
    refine (cont_iff _).2 fun q => ?_
    obtain ⟨y, hy⟩ := exists_root q N hN
    have a1 : Continuous (fun h : H => (((h : G).left y : Qbarˣ) : Qbar)) :=
      (cont_eval y).comp hGl
    have a2 : Continuous (fun h : H =>
        ((d ⟨(h : G).right, hfst h⟩ y : Qbarˣ) : Qbar)) := (cont_eval y).comp (hd.comp hσ)
    have a3 := (continuous_of_discreteTopology (f := fun p : Qbar × Qbar => p.1 * p.2⁻¹)).comp
      (a1.prodMk a2)
    refine a3.congr (fun h => ?_)
    show (((h : G).left y : Qbarˣ) : Qbar) * ((d ⟨(h : G).right, hfst h⟩ y : Qbarˣ) : Qbar)⁻¹ =
      ((zf h q : Qbarˣ) : Qbar)
    rw [hzf h, ← hy, map_pow, MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul,
      Units.val_pow_eq_pow_val, mul_assoc,
      mul_inv_cancel₀ (Units.ne_zero _), mul_one]
  let e1 : (Zhat1 ⋊[galActK K] K.fixingSubgroup) ≃* H := { e0 with map_mul' := hmul }
  exact ⟨{ toMulEquiv := e1, continuous_toFun := hc1, continuous_invFun := hc2 }, fun x => rfl⟩

end OMA.P_mo_158896

theorem OMA.solution : type_of% @OMA.S_mo_158896.main := by
  intro H hH
  obtain ⟨K, hK, N, hN, d, hd, hcoc, hmem⟩ := OMA.P_mo_158896.structure_of_open H hH
  exact ⟨K, hK, OMA.P_mo_158896.iso_of_structure H K N hN d hd hcoc hmem⟩
