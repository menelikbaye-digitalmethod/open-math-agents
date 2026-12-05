import OMAStatements.S_mo_423012

/-!
# A counterexample to the naive Chevalley theorem (MathOverflow 423012)

Let `k` be a field, `A = k[x₀, x₁, …]` and `y` a new variable. For `j : ℕ` let
`I j = (x₀, …, x_{2j-1}, x_{2j} y - 1) ⊆ A[y]`, let `J = ⋂ j, I j` and `B = A[y] ⧸ J`.
Then `B` is generated over `A` by `y`, so `Spec B → Spec A` is of finite type.

Write `P m = (x₀, …, x_{m-1})` (the kernel of `x_i ↦ 0` for `i < m`). These primes form a
specialization chain `P 0 ⤳ P 1 ⤳ P 2 ⤳ ⋯`, and the image of `Spec B`:
* contains `P (2k)`: send `y ↦ 1 / x_{2k}` over the fraction field of `A ⧸ P (2k)`;
* misses `P (2k+1)`: the element `x_{2k+1} · ∏_{j ≤ k} (x_{2j} y - 1)` lies in `J`, but no
  factor lies in any prime of `A[y]` over `P (2k+1)`.

A locally closed set is convex along specialization chains, so by pigeonhole no finite
union of locally closed sets can contain all even members of the chain and no odd ones.
Hence the image of `C = Spec B` (which is closed) is not a finite union of locally closed sets.
-/

universe u

namespace NaiveChevalley

open AlgebraicGeometry MvPolynomial

/-- A locally closed set is convex along specializations. -/
lemma mem_of_specializes {T : Type*} [TopologicalSpace T] {s : Set T}
    (hs : IsLocallyClosed s) {a b c : T} (hab : a ⤳ b) (hbc : b ⤳ c) (ha : a ∈ s)
    (hc : c ∈ s) : b ∈ s := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hs
  exact ⟨hbc.mem_open hU hc.1, hab.mem_closed hZ ha.2⟩

/-- A set meeting an infinite specialization chain in exactly its even terms is not a finite
union of locally closed sets. -/
lemma not_finiteUnion {T : Type*} [TopologicalSpace T] (S : Set T) (a : ℕ → T)
    (hmono : ∀ m n, m ≤ n → a m ⤳ a n) (hin : ∀ k, a (2 * k) ∈ S)
    (hout : ∀ k, a (2 * k + 1) ∉ S) :
    ¬ OMA.S_mo_423012.IsFiniteUnionOfLocallyClosed S := by
  rintro ⟨𝒮, hfin, hlc, rfl⟩
  have hex : ∀ k, ∃ t ∈ 𝒮, a (2 * k) ∈ t := fun k => Set.mem_sUnion.mp (hin k)
  choose t ht hat using hex
  haveI := hfin.to_subtype
  obtain ⟨k, k', hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k => (⟨t k, ht k⟩ : 𝒮))
  have heq' : t k = t k' := congrArg Subtype.val heq
  have key : ∀ k k', k < k' → t k = t k' → False := by
    intro k k' h e
    apply hout k
    refine Set.mem_sUnion.mpr ⟨t k, ht k, ?_⟩
    exact mem_of_specializes (hlc _ (ht k)) (hmono _ _ (by omega)) (hmono _ _ (by omega))
      (hat k) (e ▸ hat k')
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k k' h heq'
  · exact key k' k h heq'.symm

variable (k : Type u) [Field k]

/-- The ring `A = k[x₀, x₁, …]`. -/
abbrev A := MvPolynomial ℕ k

/-- Kill the first `m` variables. -/
noncomputable def φ (m : ℕ) : A k →ₐ[k] A k :=
  aeval (fun i => if i < m then 0 else X i)

lemma φ_X (m i : ℕ) : φ k m (X i) = if i < m then 0 else X i := by
  simp [φ]

lemma φ_comp (m n : ℕ) (h : m ≤ n) (a : A k) : φ k n (φ k m a) = φ k n a := by
  have : (φ k n).comp (φ k m) = φ k n := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, φ_X]
    by_cases hi : i < m
    · have : i < n := lt_of_lt_of_le hi h
      simp [hi, this]
    · simp [hi, φ_X]
  exact congrArg (fun g : A k →ₐ[k] A k => g a) this

/-- The ideal `I j = (x₀, …, x_{2j-1}, x_{2j} y - 1)` of `A[y]`. -/
noncomputable def I (j : ℕ) : Ideal (Polynomial (A k)) :=
  Ideal.span {f | (∃ i < 2 * j, f = Polynomial.C (X i)) ∨
    f = Polynomial.C (X (2 * j)) * Polynomial.X - 1}

/-- The ideal `J = ⋂ j, I j`. -/
noncomputable def J : Ideal (Polynomial (A k)) := ⨅ j, I k j

/-- The ring `B = A[y] ⧸ J`. -/
abbrev B := Polynomial (A k) ⧸ J k

/-- The structure map `A → B`. -/
noncomputable def θ : A k →+* B k := (Ideal.Quotient.mk (J k)).comp Polynomial.C

/-- The prime `P m = ker (φ m)`, as a point of `Spec A`. -/
noncomputable def P (m : ℕ) : PrimeSpectrum (A k) := ⟨RingHom.ker (φ k m).toRingHom, RingHom.ker_isPrime _⟩

lemma mem_P (m : ℕ) (a : A k) : a ∈ (P k m).asIdeal ↔ φ k m a = 0 := Iff.rfl

lemma P_mono (m n : ℕ) (h : m ≤ n) : P k m ≤ P k n := by
  intro a ha
  have ha' : φ k m a = 0 := ha
  show φ k n a = 0
  rw [← φ_comp k m n h, ha', map_zero]

/-- Even members of the chain lie in the image. -/
lemma even_mem (j : ℕ) :
    ∃ q : PrimeSpectrum (B k), PrimeSpectrum.comap (θ k) q = P k (2 * j) := by
  let ι : A k →+* FractionRing (A k) :=
    (algebraMap (A k) (FractionRing (A k))).comp (φ k (2 * j)).toRingHom
  have hx : algebraMap (A k) (FractionRing (A k)) (X (2 * j)) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact X_ne_zero _
  let ψ : Polynomial (A k) →+* FractionRing (A k) :=
    Polynomial.eval₂RingHom ι (algebraMap (A k) (FractionRing (A k)) (X (2 * j)))⁻¹
  have hJ : J k ≤ RingHom.ker ψ := by
    refine le_trans (iInf_le _ j) ?_
    rw [I, Ideal.span_le]
    rintro f (⟨i, hi, rfl⟩ | rfl)
    · simp [ψ, ι, φ_X, hi]
    · simp [ψ, ι, φ_X, hx]
  let ψ' : B k →+* FractionRing (A k) := Ideal.Quotient.lift (J k) ψ (fun a ha => hJ ha)
  refine ⟨⟨RingHom.ker ψ', RingHom.ker_isPrime _⟩, PrimeSpectrum.ext (Ideal.ext fun a => ?_)⟩
  show ψ' (θ k a) = 0 ↔ φ k (2 * j) a = 0
  have : ψ' (θ k a) = algebraMap (A k) (FractionRing (A k)) (φ k (2 * j) a) := by
    simp [ψ', θ, ψ, ι]
  rw [this, IsFractionRing.to_map_eq_zero_iff]

/-- Odd members of the chain are not in the image. -/
lemma odd_not_mem (j : ℕ) (q : PrimeSpectrum (B k)) :
    PrimeSpectrum.comap (θ k) q ≠ P k (2 * j + 1) := by
  intro hq
  have hmem : ∀ a : A k, θ k a ∈ q.asIdeal ↔ φ k (2 * j + 1) a = 0 := by
    intro a
    have := congrArg (fun p : PrimeSpectrum (A k) => a ∈ p.asIdeal) hq
    exact Iff.of_eq this
  let g : Polynomial (A k) := Polynomial.C (X (2 * j + 1)) *
    ∏ i ∈ Finset.range (j + 1), (Polynomial.C (X (2 * i)) * Polynomial.X - 1)
  have hg : g ∈ J k := by
    rw [J, Ideal.mem_iInf]
    intro i
    by_cases hi : i ≤ j
    · apply Ideal.mul_mem_left
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_range.2 (Nat.lt_succ_of_le hi))]
      apply Ideal.mul_mem_right
      exact Ideal.subset_span (Or.inr rfl)
    · apply Ideal.mul_mem_right
      exact Ideal.subset_span (Or.inl ⟨2 * j + 1, by omega, rfl⟩)
  let Q : Ideal (Polynomial (A k)) := q.asIdeal.comap (Ideal.Quotient.mk (J k))
  have hP : Q.IsPrime := Ideal.comap_isPrime _ _
  have hmem' : ∀ a : A k, Polynomial.C a ∈ Q ↔ φ k (2 * j + 1) a = 0 := hmem
  have h0 : g ∈ Q := by
    show Ideal.Quotient.mk (J k) g ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg]
    exact q.asIdeal.zero_mem
  rcases hP.mem_or_mem h0 with h1 | h1
  · have := (hmem' _).mp h1
    rw [φ_X] at this
    simp only [lt_irrefl, if_false] at this
    exact X_ne_zero _ this
  · obtain ⟨i, hi, hi'⟩ := (Ideal.IsPrime.prod_mem_iff).mp h1
    have hc : Polynomial.C (X (2 * i)) ∈ Q := by
      rw [hmem', φ_X]
      have : 2 * i < 2 * j + 1 := by
        have := Finset.mem_range.1 hi
        omega
      simp [this]
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have h3 : Polynomial.C (X (2 * i)) * Polynomial.X - 1 + 1 ∈ Q := by
      rw [sub_add_cancel]
      exact Q.mul_mem_right _ hc
    exact (Ideal.add_mem_iff_right _ hi').mp h3

lemma θ_finiteType : @RingHom.FiniteType (A k) (B k) _ _ (θ k) := by
  have hC : (Polynomial.C : A k →+* Polynomial (A k)).FiniteType := by
    have : (algebraMap (A k) (Polynomial (A k))).FiniteType :=
      RingHom.finiteType_algebraMap.mpr inferInstance
    exact this
  exact hC.comp_surjective Ideal.Quotient.mk_surjective

/-- The counterexample: `Spec B → Spec A` is of finite type, `Spec B` is (trivially) a finite
union of locally closed sets, but its image is not. -/
theorem counterexample :
    ∃ (X Y : Scheme.{u}) (f : X ⟶ Y), LocallyOfFiniteType f ∧ QuasiCompact f ∧
      OMA.S_mo_423012.IsFiniteUnionOfLocallyClosed (Set.univ : Set X) ∧
      ¬ OMA.S_mo_423012.IsFiniteUnionOfLocallyClosed (f '' Set.univ) := by
  let f : Spec (CommRingCat.of (B (ULift.{u} ℚ))) ⟶ Spec (CommRingCat.of (A (ULift.{u} ℚ))) :=
    Spec.map (CommRingCat.ofHom (θ (ULift.{u} ℚ)))
  have hft : LocallyOfFiniteType f := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact θ_finiteType _
  have hqc : QuasiCompact f := inferInstance
  refine ⟨_, _, f, hft, hqc, ⟨{Set.univ}, Set.finite_singleton _,
    by simp [isOpen_univ.isLocallyClosed], by simp⟩, ?_⟩
  refine not_finiteUnion _ (fun m => P (ULift.{u} ℚ) m) ?_ ?_ ?_
  · intro m n hmn
    exact (PrimeSpectrum.le_iff_specializes _ _).mp (P_mono _ m n hmn)
  · intro j
    obtain ⟨q, hq⟩ := even_mem (ULift.{u} ℚ) j
    exact ⟨q, trivial, hq⟩
  · rintro j ⟨q, -, hq⟩
    exact odd_not_mem (ULift.{u} ℚ) j q hq

end NaiveChevalley

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423012.main) := by
  intro h
  obtain ⟨X, Y, f, hft, hqc, hC, hI⟩ := NaiveChevalley.counterexample
  exact hI (h X Y f hft hqc Set.univ hC)
