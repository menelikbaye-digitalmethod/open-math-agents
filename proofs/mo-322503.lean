import OMAStatements.S_mo_322503

/-!
Restriction to the `x`-axis gives monic forms `f ∈ J` and `g ∈ K` when both restricted ideals
are nonzero. A putative counterexample gives linear functionals on quotients by these forms
and by powers of `y` and `z`. The coefficient pairings turn the functionals into annihilator
ideals. An alternating relation forces the sum of those ideals into `(f,g)` in every degree,
although it contains powers of both `y` and `z`. Modulo `f` those powers form a regular
sequence and cannot have the nonunit `g` as a common divisor.
-/

namespace OMA.Mo322503

open MvPolynomial
open scoped Polynomial

noncomputable section

private abbrev S (k : Type*) [Field k] := MvPolynomial (Fin 3) k
private abbrev R (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private abbrev x {k : Type*} [Field k] : S k := X 0
private abbrev y {k : Type*} [Field k] : S k := X 1
private abbrev z {k : Type*} [Field k] : S k := X 2
private abbrev Y {k : Type*} [Field k] : R k := X 0
private abbrev Z {k : Type*} [Field k] : R k := X 1
private abbrev H (k : Type*) [Field k] : Ideal (S k) := Ideal.span {y, z}
private abbrev M (k : Type*) [Field k] : Ideal (S k) := idealOfVars (Fin 3) k

section Coefficients

variable {k : Type*} [Field k]

private theorem maxIdeal : M k = Ideal.span ({x, y, z} : Set (S k)) := by
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨i, rfl⟩
    apply Ideal.subset_span
    fin_cases i <;> simp
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    exacts [Ideal.subset_span ⟨0, rfl⟩, Ideal.subset_span ⟨1, rfl⟩, Ideal.subset_span ⟨2, rfl⟩]

private def ε₀ : S k →ₐ[k] k := aeval (fun _ => 0)

private theorem ker_ε₀ : RingHom.ker (ε₀ (k := k)).toRingHom = M k := by
  ext a
  change ε₀ a = 0 ↔ a ∈ M k
  have h := mem_pow_idealOfVars_iff' (σ := Fin 3) (R := k) 1 a
  rw [pow_one] at h
  rw [h, ε₀, MvPolynomial.aeval_zero']
  simp [constantCoeff_eq, Finsupp.degree_eq_zero_iff]

private theorem augmentation_zero {a : S k} (ha : a ∈ M k) : ε₀ a = 0 := by
  have h : a ∈ RingHom.ker (ε₀ (k := k)).toRingHom := by rwa [ker_ε₀]
  exact RingHom.mem_ker.mp h

private noncomputable def axis : S k →+* k[X] :=
  (Polynomial.mapRingHom (constantCoeff (σ := Fin 2))).comp (finSuccEquiv k 2).toRingEquiv.toRingHom

private theorem axis_coeff (a : S k) (i : ℕ) :
    (axis a).coeff i = coeff (Finsupp.single 0 i) a := by
  change (Polynomial.map constantCoeff (finSuccEquiv k 2 a)).coeff i = _
  rw [Polynomial.coeff_map, show ∀ p : R k, constantCoeff p = coeff 0 p from fun _ => rfl,
    finSuccEquiv_coeff_coeff, Finsupp.cons_zero_eq_single_zero]

private theorem axis_x : axis (x (k := k)) = Polynomial.X := by
  simp [axis, x, finSuccEquiv_X_zero]

private theorem ker_axis : RingHom.ker (axis (k := k)) = H k := by
  classical
  have himage : ({y, z} : Set (S k)) = (X '' ({1, 2} : Set (Fin 3))) := by
    simp only [Set.image_insert_eq, Set.image_singleton, y, z]
  ext a
  change axis a = 0 ↔ a ∈ H k
  rw [show H k = Ideal.span (X '' ({1, 2} : Set (Fin 3))) from congrArg Ideal.span himage,
    mem_ideal_span_X_image]
  constructor
  · intro ha d hd
    by_contra hn
    have h1 : d 1 = 0 := by
      by_contra h
      exact hn ⟨1, by simp, h⟩
    have h2 : d 2 = 0 := by
      by_contra h
      exact hn ⟨2, by simp, h⟩
    have he : d = Finsupp.single 0 (d 0) := by
      ext i
      fin_cases i <;> simp_all
    exact (mem_support_iff.mp hd) (by rw [he, ← axis_coeff, ha, Polynomial.coeff_zero])
  · intro ha
    ext i
    rw [axis_coeff, Polynomial.coeff_zero]
    by_contra hc
    obtain ⟨j, hj, hj'⟩ := ha _ (mem_support_iff.mpr hc)
    rcases (show j = 1 ∨ j = 2 by simpa using hj) with rfl | rfl <;> simp at hj'

private theorem axis_component (a : S k) (n : ℕ) :
    axis (homogeneousComponent n a) = Polynomial.monomial n ((axis a).coeff n) := by
  classical
  ext i
  rw [axis_coeff, Polynomial.coeff_monomial, coeff_homogeneousComponent, Finsupp.degree_single,
    axis_coeff]
  split_ifs with h h' h'
  · subst i; rfl
  · exact (h' h.symm).elim
  · exact (h h'.symm).elim
  · rfl

private theorem axis_homogeneous_monic {f : S k} {p : ℕ}
    (hf : f.IsHomogeneous p) (haxis : axis f = Polynomial.X ^ p) :
    (finSuccEquiv k 2 f).Monic ∧ (finSuccEquiv k 2 f).natDegree = p := by
  let F := finSuccEquiv k 2 f
  have hF : F.coeff p = 1 := by
    have hf' := hf.finSuccEquiv_coeff_isHomogeneous p 0 (add_zero p)
    have he : F.coeff p = C (constantCoeff (F.coeff p)) := by
      apply (totalDegree_eq_zero_iff_eq_C (p := F.coeff p)).mp
      by_cases h : F.coeff p = 0
      · simp [h]
      · exact hf'.totalDegree h
    rw [he]
    have hc : constantCoeff (F.coeff p) = (axis f).coeff p := by simp [axis, F]
    rw [hc, haxis, Polynomial.coeff_X_pow_self, map_one]
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, map_zero] at haxis
    exact (pow_ne_zero _ Polynomial.X_ne_zero) haxis.symm
  have hle : F.natDegree ≤ p := by
    change (finSuccEquiv k 2 f).natDegree ≤ p
    rw [natDegree_finSuccEquiv, ← hf.totalDegree hf0]
    exact degreeOf_le_totalDegree _ _
  have hge : p ≤ F.natDegree := Polynomial.le_natDegree_of_ne_zero (by simp [hF])
  have hd := le_antisymm hle hge
  exact ⟨by rw [Polynomial.Monic.def, ← Polynomial.coeff_natDegree, hd, hF], hd⟩

private def expPair (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

private theorem expPair_apply (d : Fin 2 →₀ ℕ) : expPair (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp [expPair]

private abbrev rectangle (k : Type*) [Field k] (n : ℕ) : Ideal (R k) :=
  Ideal.span {Y ^ (n + 1), Z ^ (n + 1)}

private theorem mem_rectangle {n : ℕ} {a : R k} :
    a ∈ rectangle k n ↔ ∀ d : Fin 2 →₀ ℕ, d 0 ≤ n → d 1 ≤ n → coeff d a = 0 := by
  classical
  have hs : ({Y ^ (n + 1), Z ^ (n + 1)} : Set (R k)) =
      (fun d => monomial d 1) '' {Finsupp.single 0 (n + 1), Finsupp.single 1 (n + 1)} := by
    simp only [Set.image_insert_eq, Set.image_singleton, Y, Z, X_pow_eq_monomial]
  change a ∈ Ideal.span _ ↔ _
  rw [hs, mem_ideal_span_monomial_image]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Finsupp.single_le_iff, mem_support_iff]
  constructor
  · intro h d hd he
    by_contra hc
    rcases h d hc with h0 | h1 <;> omega
  · intro h d hd
    by_contra hc
    push Not at hc
    exact hd (h d (by omega) (by omega))

private noncomputable def rectangleTrace (n : ℕ) : (R k ⧸ rectangle k n) →ₗ[k] k :=
  (rectangle k n).restrictScalars k |>.liftQ (lcoeff k (expPair n n)) (by
    intro a ha
    exact mem_rectangle.mp ha _ (by simp [expPair])
      (by simp [expPair]))

private theorem rectangleTrace_mk (n : ℕ) (a : R k) :
    rectangleTrace n (Ideal.Quotient.mk (rectangle k n) a) = coeff (expPair n n) a := rfl

private theorem rectangleTrace_separates (n : ℕ) {a : R k ⧸ rectangle k n} (ha : a ≠ 0) :
    ∃ b, rectangleTrace n (a * b) ≠ 0 := by
  classical
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have ha' : a ∉ rectangle k n := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem] at ha
  simp only [mem_rectangle, not_forall] at ha'
  obtain ⟨d, hd0, hd1, hd⟩ := ha'
  let d' := expPair (n - d 0) (n - d 1)
  have hd' : d + d' = expPair n n := by
    ext i
    fin_cases i <;> simp [d', expPair] <;> omega
  refine ⟨Ideal.Quotient.mk _ (monomial d' 1), ?_⟩
  rwa [← map_mul, rectangleTrace_mk, ← hd', coeff_mul_monomial, mul_one]

private theorem rectangle_finite (n : ℕ) : Module.Finite k (R k ⧸ rectangle k n) := by
  let q := Ideal.Quotient.mkₐ k (rectangle k n)
  let vars : Fin 2 → R k ⧸ rectangle k n := fun i => q (X i)
  have htop : Algebra.adjoin k (Set.range vars) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    change (aeval fun i => Ideal.Quotient.mk (rectangle k n) (X i)).range = ⊤
    rw [← mkₐ_eq_aeval]
    exact (AlgHom.range_eq_top q).2 Ideal.Quotient.mk_surjective
  have hi : ∀ a ∈ Set.range vars, IsIntegral k a := by
    rintro a ⟨i, rfl⟩
    refine ⟨Polynomial.X ^ (n + 1), Polynomial.monic_X_pow _, ?_⟩
    change Polynomial.aeval (q (X i)) (Polynomial.X ^ (n + 1)) = 0
    rw [map_pow, Polynomial.aeval_X, ← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    fin_cases i <;> apply Ideal.subset_span <;> simp [Y, Z]
  have h := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range vars) hi
  rw [htop] at h
  let := h
  exact Module.Finite.of_surjective (Subalgebra.val (⊤ : Subalgebra k (R k ⧸ rectangle k n))).toLinearMap
    (fun a => ⟨⟨a, trivial⟩, rfl⟩)

private theorem rectangle_ann (n : ℕ) {a : R k} (hy : Y * a ∈ rectangle k n)
    (hz : Z * a ∈ rectangle k n) :
    a - (Y ^ n * Z ^ n) * C (coeff (expPair n n) a) ∈ rectangle k n := by
  classical
  rw [mem_rectangle] at hy hz ⊢
  intro d hd0 hd1
  rw [coeff_sub, mul_comm _ (C _), coeff_C_mul, Y, Z, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul, one_mul, ← expPair, coeff_monomial]
  split_ifs with hd
  · subst d; simp
  · rw [mul_zero, sub_zero]
    by_cases h0 : d 0 < n
    · have h := hy (Finsupp.single 0 1 + d) (by simp; omega) (by simpa using hd1)
      simpa only [Y, coeff_X_mul] using h
    · have h1 : d 1 < n := by
        by_contra hn
        apply hd
        rw [← expPair_apply d]
        congr <;> omega
      have h := hz (Finsupp.single 1 1 + d) (by simpa using hd0) (by simp; omega)
      simpa only [Z, coeff_X_mul] using h

end Coefficients

end

end OMA.Mo322503

namespace OMA.Mo322503

open scoped Polynomial
open Module

noncomputable section

section Monic

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]
variable {F : B[X]} (hF : F.Monic)

private theorem representative_degree [Nontrivial B] (hpos : 0 < F.natDegree) (a : AdjoinRoot F) :
    (AdjoinRoot.modByMonicHom hF a).natDegree < F.natDegree := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [AdjoinRoot.modByMonicHom_mk]
  exact Polynomial.natDegree_modByMonic_lt _ hF (by rintro rfl; simp at hpos)

private def highestCoeff : AdjoinRoot F →ₗ[B] B :=
  (Polynomial.lcoeff B (F.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hF)

/-- The coefficient of the highest basis power gives a perfect multiplication pairing. -/
private theorem monic_pairing_surjective [Nontrivial B] [Module.Finite k B]
    (hpos : 0 < F.natDegree) (τ : B →ₗ[k] k)
    (hτ : ∀ {a : B}, a ≠ 0 → ∃ b, τ (a * b) ≠ 0) :
    ∀ ℓ : Module.Dual k (AdjoinRoot F), ∃ θ : AdjoinRoot F,
      ∀ a : AdjoinRoot F, ℓ a = τ (highestCoeff hF (θ * a)) := by
  let : Module.Finite B (AdjoinRoot F) := hF.finite_adjoinRoot
  let : Module.Finite k (AdjoinRoot F) := Module.Finite.trans B _
  let tr := τ.comp ((highestCoeff hF).restrictScalars k)
  let pairing : AdjoinRoot F →ₗ[k] Module.Dual k (AdjoinRoot F) :=
    (LinearMap.llcomp k (AdjoinRoot F) (AdjoinRoot F) k tr).comp (LinearMap.mul k (AdjoinRoot F))
  have heval (a b : AdjoinRoot F) : pairing a b = τ (highestCoeff hF (a * b)) := rfl
  have hinj : Function.Injective pairing := by
    apply (LinearMap.ker_eq_bot).mp
    ext a
    constructor
    · intro ha
      rw [Submodule.mem_bot]
      by_contra hne
      let p := AdjoinRoot.modByMonicHom hF a
      have hp : AdjoinRoot.mk F p = a := AdjoinRoot.mk_leftInverse hF a
      have hpne : p ≠ 0 := by intro h; rw [h, map_zero] at hp; exact hne hp.symm
      obtain ⟨c, hc⟩ := hτ (Polynomial.leadingCoeff_ne_zero.mpr hpne)
      let j := F.natDegree - 1 - p.natDegree
      have hj' := representative_degree hF hpos a
      change p.natDegree < F.natDegree at hj'
      have hj : p.natDegree + j = F.natDegree - 1 := by omega
      let q := p * Polynomial.X ^ j * Polynomial.C c
      have hq : q.degree < F.degree := by
        apply Polynomial.degree_lt_degree
        have hle : q.natDegree ≤ p.natDegree + j := by
          calc
            _ ≤ (p * Polynomial.X ^ j).natDegree + (Polynomial.C c).natDegree :=
              Polynomial.natDegree_mul_le
            _ ≤ _ := by
              simp only [Polynomial.natDegree_C, add_zero]
              simpa [Polynomial.natDegree_X_pow] using
                (Polynomial.natDegree_mul_le (p := p) (q := Polynomial.X ^ j))
        omega
      have he : a * (AdjoinRoot.mk F (Polynomial.X ^ j * Polynomial.C c)) = AdjoinRoot.mk F q := by
        rw [← hp, ← map_mul]
        congr 1
        exact (mul_assoc _ _ _).symm
      have hv := congrArg (fun u : Module.Dual k (AdjoinRoot F) =>
        u (AdjoinRoot.mk F (Polynomial.X ^ j * Polynomial.C c))) (LinearMap.mem_ker.mp ha)
      change pairing a _ = 0 at hv
      rw [heval, he] at hv
      change τ ((AdjoinRoot.modByMonicHom hF (AdjoinRoot.mk F q)).coeff (F.natDegree - 1)) = 0 at hv
      rw [AdjoinRoot.modByMonicHom_mk, (Polynomial.modByMonic_eq_self_iff hF).mpr hq,
        ← hj, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow, Polynomial.coeff_natDegree] at hv
      exact hc hv
    · rintro ha
      rw [Submodule.mem_bot] at ha
      simp [ha]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := pairing) Subspace.dual_finrank_eq.symm).mp hinj
  intro ℓ
  obtain ⟨θ, hθ⟩ := hsurj ℓ
  exact ⟨θ, fun a => by rw [← hθ, heval]⟩

variable {D : Type*} [CommRing D]

private theorem adjoinRoot_eq_zero_of_coords {G : D[X]} (hG : G.Monic) {a : AdjoinRoot G}
    (ha : ∀ i : Fin G.natDegree, (AdjoinRoot.powerBasisAux' hG).repr a i = 0) : a = 0 := by
  apply (AdjoinRoot.powerBasisAux' hG).repr.injective
  ext i
  simpa using ha i

private theorem adjoinRoot_coords_mul {G : D[X]} (hG : G.Monic) (c : D) (a : AdjoinRoot G)
    (i : Fin G.natDegree) :
    (AdjoinRoot.powerBasisAux' hG).repr (AdjoinRoot.of G c * a) i =
      c * (AdjoinRoot.powerBasisAux' hG).repr a i := by
  rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem adjoinRoot_coords_ideal {G : D[X]} (hG : G.Monic) (L : Ideal D)
    {a : AdjoinRoot G} : a ∈ L.map (AdjoinRoot.of G) ↔
    ∀ i : Fin G.natDegree, (AdjoinRoot.powerBasisAux' hG).repr a i ∈ L := by
  classical
  let basis := AdjoinRoot.powerBasisAux' hG
  constructor
  · intro ha
    have h : a ∈ L • (⊤ : Submodule D (AdjoinRoot G)) := by
      rwa [Ideal.smul_top_eq_map, AdjoinRoot.algebraMap_eq]
    refine Submodule.smul_induction_on h ?_ ?_
    · intro c hc b _ i
      rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, adjoinRoot_coords_mul]
      exact L.mul_mem_right _ hc
    · intro p q hp hq i
      simpa only [map_add, Finsupp.add_apply] using L.add_mem (hp i) (hq i)
  · intro ha
    rw [← basis.sum_repr a]
    apply Ideal.sum_mem
    intro i _
    rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    exact (L.map (AdjoinRoot.of G)).mul_mem_right _ (Ideal.mem_map_of_mem _ (ha i))

end Monic

end

end OMA.Mo322503

namespace OMA.Mo322503

open Ideal

section Relations

variable {k T : Type*} [Field k] [CommRing T] [Algebra k T]

/-- An alternating relation between two expressions in a regular sequence. -/
private theorem relation {u v b θ w r s : T} (n : ℕ) (K : Ideal T) (ε : T →ₐ[k] k)
    (hu : ε u = 0) (hv : ε v = 0) (hw : ε w ≠ 0)
    (hreg : ∀ {p q : T}, u ^ (n + 1) * p + v ^ (n + 1) * q = 0 →
      ∃ t, p = v ^ (n + 1) * t)
    (hcancel : ∀ {t : T}, v ^ (n + 1) * t = 0 → t = 0)
    (hb : b * θ = u ^ n * v ^ n * w + u ^ (n + 1) * r + v ^ (n + 1) * s)
    (A : Ideal T) (hA : ∀ a ∈ A, a * θ ∈ Ideal.span {u ^ (n + 1), v ^ (n + 1)})
    (hby : u * b ∈ A * K) (hbz : v * b ∈ A * K) :
    A ≤ RingHom.ker ε.toRingHom * (K ⊔ A) := by
  intro a ha
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp (hA a ha)
  have split : ∀ d ∈ A * K, ∃ P ∈ K, ∃ Q ∈ K, ∃ D ∈ K,
      d * θ = u ^ (n + 1) * P + v ^ (n + 1) * Q ∧ a * P - d * p = v ^ (n + 1) * D := by
    intro d hd
    refine Submodule.mul_induction_on hd ?_ ?_
    · intro c hc e he
      obtain ⟨P, Q, hPQ⟩ := Ideal.mem_span_pair.mp (hA c hc)
      have hz : u ^ (n + 1) * (a * P - c * p) + v ^ (n + 1) * (a * Q - c * q) = 0 := by
        calc
          _ = a * (P * u ^ (n + 1) + Q * v ^ (n + 1)) -
              c * (p * u ^ (n + 1) + q * v ^ (n + 1)) := by ring
          _ = 0 := by rw [hPQ, hpq]; ring
      obtain ⟨D, hD⟩ := hreg hz
      refine ⟨e * P, K.mul_mem_right P he, e * Q, K.mul_mem_right Q he,
        e * D, K.mul_mem_right D he, ?_, ?_⟩
      · calc
          (c * e) * θ = e * (c * θ) := by ring
          _ = _ := by rw [← hPQ]; ring
      · calc
          a * (e * P) - (c * e) * p = e * (a * P - c * p) := by ring
          _ = _ := by rw [hD]; ring
    · intro d e hd he
      obtain ⟨Pd, hPd, Qd, hQd, Dd, hDd, hd, hd'⟩ := hd
      obtain ⟨Pe, hPe, Qe, hQe, De, hDe, he, he'⟩ := he
      refine ⟨Pd + Pe, K.add_mem hPd hPe, Qd + Qe, K.add_mem hQd hQe,
        Dd + De, K.add_mem hDd hDe, ?_, ?_⟩
      · rw [add_mul, hd, he]; ring
      · calc
          _ = (a * Pd - d * p) + (a * Pe - e * p) := by ring
          _ = _ := by rw [hd', he']; ring
  obtain ⟨P, _, Q, _, D, hD, hP, hP'⟩ := split _ hby
  obtain ⟨P', _, Q', _, D', hD', hQ, hQ'⟩ := split _ hbz
  have yrel : u ^ (n + 1) * (P - (v ^ n * w + u * r)) +
      v ^ (n + 1) * (Q - u * s) = 0 := by
    calc
      _ = (u * b) * θ - u * (u ^ n * v ^ n * w + u ^ (n + 1) * r + v ^ (n + 1) * s) := by
        rw [hP, pow_succ u]; ring
      _ = 0 := by rw [mul_assoc, hb, sub_self]
  have zrel : u ^ (n + 1) * (P' - v * r) +
      v ^ (n + 1) * (Q' - (u ^ n * w + v * s)) = 0 := by
    calc
      _ = (v * b) * θ - v * (u ^ n * v ^ n * w + u ^ (n + 1) * r + v ^ (n + 1) * s) := by
        rw [hQ, pow_succ v]; ring
      _ = 0 := by rw [mul_assoc, hb, sub_self]
  obtain ⟨t, ht⟩ := hreg yrel
  obtain ⟨t', ht'⟩ := hreg zrel
  rw [sub_eq_iff_eq_add] at ht ht'
  let δ := w + v * t - u * t'
  have hδ : ε δ = ε w := by simp [δ, hu, hv]
  have hstep : a * δ = v * D - u * D' := by
    apply sub_eq_zero.mp
    apply hcancel
    calc
      _ = a * (v * P - u * P') - (v * (a * P - (u * b) * p) -
          u * (a * P' - (v * b) * p)) := by
        rw [hP', hQ', ht, ht', pow_succ v]; dsimp [δ]; ring
      _ = 0 := by ring
  let M := RingHom.ker ε.toRingHom
  have hterm : a * δ ∈ M * (K ⊔ A) := by
    rw [hstep]
    exact Ideal.sub_mem _ (Ideal.mul_mem_mul hv ((le_sup_left : K ≤ K ⊔ A) hD))
      (Ideal.mul_mem_mul hu ((le_sup_left : K ≤ K ⊔ A) hD'))
  have hdiff : algebraMap k T (ε w) - δ ∈ M := by
    change ε (algebraMap k T (ε w) - δ) = 0
    simp [hδ]
  have hh : algebraMap k T (ε w) * a ∈ M * (K ⊔ A) := by
    have h := Ideal.add_mem _ hterm (Ideal.mul_mem_mul hdiff ((le_sup_right : A ≤ K ⊔ A) ha))
    convert h using 1
    ring
  have hfin := (M * (K ⊔ A)).mul_mem_left (algebraMap k T (ε w)⁻¹) hh
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hw, map_one, one_mul] using hfin

end Relations

end OMA.Mo322503

namespace OMA.Mo322503

noncomputable section

section Grading

open MvPolynomial
open scoped Polynomial

variable {k : Type} [Field k]

private theorem spanPair_isHomog {f g : S k} {p q : ℕ}
    (hf : f.IsHomogeneous p) (hg : g.IsHomogeneous q) :
    OMA.S_mo_322503.IsHomog (Ideal.span {f, g}) := by
  let : GradedAlgebra (homogeneousSubmodule (Fin 3) k) := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k)
  have h : (Ideal.span ({f, g} : Set (S k))).IsHomogeneous (homogeneousSubmodule (Fin 3) k) := by
    apply Ideal.homogeneous_span
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact ⟨p, hf⟩
    · exact ⟨q, hg⟩
  exact fun a ha n => homogeneousComponent_mem_of_mem h ha n

private theorem remove_high_degree {J : Ideal (S k)} (hJ : OMA.S_mo_322503.IsHomog J)
    {n : ℕ} {a : S k} (hdeg : a.totalDegree ≤ n) (ha : a ∈ J ⊔ M k ^ (n + 1)) : a ∈ J := by
  classical
  obtain ⟨j, hj, t, ht, rfl⟩ := Submodule.mem_sup.mp ha
  rw [← sum_homogeneousComponent (j + t)]
  apply Ideal.sum_mem
  intro i hi
  have hil : i < n + 1 := by
    simp only [Finset.mem_range] at hi
    omega
  have hz : homogeneousComponent i t = 0 := by
    ext d
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with h
    · exact (mem_pow_idealOfVars_iff' _ _).mp ht d (by omega)
    · rfl
  rw [map_add, hz, add_zero]
  exact hJ j hj i

private theorem axis_C (c : k) : axis (MvPolynomial.C c : S k) = Polynomial.C c := by
  simp [axis, finSuccEquiv_apply]

private theorem axis_surjective : Function.Surjective (axis (k := k)) := by
  exact (Polynomial.map_surjective (f := constantCoeff (σ := Fin 2))
    (fun c => ⟨MvPolynomial.C c, by simp⟩)).comp (finSuccEquiv k 2).surjective

private theorem axis_order (J : Ideal (S k)) (hJ : OMA.S_mo_322503.IsHomog J)
    (hm : J ≤ M k) : (∀ a ∈ J, axis a = 0) ∨ ∃ (p : ℕ) (f : S k),
      0 < p ∧ f ∈ J ∧ f.IsHomogeneous p ∧ axis f = Polynomial.X ^ p ∧
      (∀ a ∈ J, Polynomial.X ^ p ∣ axis a) := by
  classical
  have choice (a : S k) (ha : a ∈ J) (i : ℕ) (hc : (axis a).coeff i ≠ 0) :
      ∃ f ∈ J, f.IsHomogeneous i ∧ axis f = Polynomial.X ^ i := by
    let c := (axis a).coeff i
    refine ⟨C c⁻¹ * homogeneousComponent i a, J.mul_mem_left _ (hJ a ha i),
      (homogeneousComponent_isHomogeneous _ _).C_mul _, ?_⟩
    rw [map_mul, axis_C, axis_component, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul]
  by_cases h : ∀ a ∈ J, axis a = 0
  · exact Or.inl h
  · push Not at h
    obtain ⟨a, ha, hn⟩ := h
    have ex : ∃ i : ℕ, ∃ f ∈ J, f.IsHomogeneous i ∧ axis f = Polynomial.X ^ i := by
      by_contra he
      apply hn
      ext i
      rw [Polynomial.coeff_zero]
      by_contra hc
      exact he ⟨i, choice a ha i hc⟩
    let p := Nat.find ex
    obtain ⟨f, hf, hh, hf'⟩ := Nat.find_spec ex
    have hp : 0 < p := by
      by_contra h
      have hp0 : Nat.find ex = 0 := by dsimp [p] at h; omega
      have hzero : (axis f).coeff 0 = 0 := by
        have hf0 : ε₀ f = 0 := augmentation_zero (hm hf)
        simpa [axis_coeff, ε₀, aeval_zero', constantCoeff_eq] using hf0
      rw [hf', hp0] at hzero
      simp at hzero
    refine Or.inr ⟨p, f, hp, hf, hh, hf', ?_⟩
    intro b hb
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    by_contra hc
    exact (Nat.not_lt_of_ge (Nat.find_min' ex (choice b hb i hc))) hi

end Grading

section Fibres

open MvPolynomial
open scoped Polynomial

variable {k : Type} [Field k]

private abbrev F (f : S k) := finSuccEquiv k 2 f
private abbrev Fibre (f : S k) := AdjoinRoot (F f)

private def fibreMap (f : S k) : S k →ₐ[k] Fibre f :=
  ((AdjoinRoot.mkₐ (F f)).restrictScalars k).comp (finSuccEquiv k 2).toAlgHom

private theorem fibre_surjective (f : S k) : Function.Surjective (fibreMap f) :=
  (AdjoinRoot.mk_surjective (g := F f)).comp (finSuccEquiv k 2).surjective

private theorem fibre_ker (f : S k) : RingHom.ker (fibreMap f).toRingHom = Ideal.span {f} := by
  ext a
  change (AdjoinRoot.mk (F f)) (F a) = 0 ↔ a ∈ Ideal.span {f}
  rw [AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton]
  exact map_dvd_iff (finSuccEquiv k 2)

private theorem fibre_y (f : S k) : fibreMap f y = AdjoinRoot.of (F f) Y := by
  change (AdjoinRoot.mk (F f)) (F y) = _
  exact congrArg (AdjoinRoot.mk (F f)) (finSuccEquiv_X_succ (R := k) (n := 2) (j := 0))

private theorem fibre_z (f : S k) : fibreMap f z = AdjoinRoot.of (F f) Z := by
  change (AdjoinRoot.mk (F f)) (F z) = _
  exact congrArg (AdjoinRoot.mk (F f)) (finSuccEquiv_X_succ (R := k) (n := 2) (j := 1))

private def fibreAug {f : S k} (hf : f ∈ M k) : Fibre f →ₐ[k] k :=
  Ideal.Quotient.liftₐ (R₁ := k) (Ideal.span {F f}) (ε₀.comp (finSuccEquiv k 2).symm.toAlgHom)
    (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul]
      have hz : ε₀ f = 0 := augmentation_zero hf
      simp [F, hz])

private theorem fibreAug_map {f : S k} (hf : f ∈ M k) (t : S k) :
    fibreAug hf (fibreMap f t) = ε₀ t := by
  change ε₀ ((finSuccEquiv k 2).symm (F t)) = _
  rw [AlgEquiv.symm_apply_apply]

private theorem fibreAug_ker {f : S k} (hf : f ∈ M k) :
    RingHom.ker (fibreAug hf).toRingHom = (M k).map (fibreMap f).toRingHom := by
  ext t
  obtain ⟨a, rfl⟩ := fibre_surjective f t
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, fibreAug_map]
  constructor
  · intro h
    apply Ideal.mem_map_of_mem
    rw [← ker_ε₀, RingHom.mem_ker]
    exact h
  · intro h
    obtain ⟨b, hb, he⟩ := (Ideal.mem_map_iff_of_surjective (f := (fibreMap f).toRingHom)
      (fibre_surjective f)).mp h
    have hb' : ε₀ b = 0 := augmentation_zero hb
    rw [← fibreAug_map hf a, ← show fibreMap f b = fibreMap f a from he, fibreAug_map, hb']

private theorem fibre_cancel {f : S k} (hf : (F f).Monic) (n : ℕ) {t : Fibre f}
    (h : (fibreMap f z) ^ n * t = 0) : t = 0 := by
  rw [fibre_z, ← map_pow] at h
  apply adjoinRoot_eq_zero_of_coords hf
  intro i
  have h' := congrArg (fun a : Fibre f => (AdjoinRoot.powerBasisAux' hf).repr a i) h
  rw [adjoinRoot_coords_mul, map_zero, Finsupp.zero_apply] at h'
  exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ (X_ne_zero _))

private theorem fibre_relation {f : S k} (hf : (F f).Monic) (n : ℕ) {a b : Fibre f}
    (h : (fibreMap f y) ^ n * a + (fibreMap f z) ^ n * b = 0) :
    ∃ t, a = (fibreMap f z) ^ n * t := by
  classical
  rw [fibre_y, fibre_z, ← map_pow, ← map_pow] at h
  let basis := AdjoinRoot.powerBasisAux' hf
  have existsCoord (i : Fin (F f).natDegree) : ∃ t, basis.repr a i = Z ^ n * t := by
    have h' := congrArg (fun c : Fibre f => basis.repr c i) h
    change basis.repr (_ + _) i = basis.repr 0 i at h'
    rw [map_add, Finsupp.add_apply, adjoinRoot_coords_mul, adjoinRoot_coords_mul,
      map_zero, Finsupp.zero_apply] at h'
    change Y ^ n * basis.repr a i + Z ^ n * basis.repr b i = 0 at h'
    have hprime : Prime (Z : R k) := X_prime
    have hnot : ¬ (Z : R k) ∣ Y ^ n := by
      intro hd
      have he := X_dvd_X.mp (hprime.dvd_of_dvd_pow hd)
      exact (by decide : (1 : Fin 2) ≠ 0) he
    have hdiv : (Z : R k) ^ n ∣ Y ^ n * basis.repr a i :=
      ⟨-basis.repr b i, by linear_combination h'⟩
    exact hprime.pow_dvd_of_dvd_mul_left n hnot hdiv
  choose v hv using existsCoord
  obtain ⟨t, ht⟩ := basis.repr.surjective (Finsupp.equivFunOnFinite.symm v)
  refine ⟨t, basis.repr.injective ?_⟩
  ext i
  rw [fibre_z, ← map_pow, adjoinRoot_coords_mul, ht, hv]
  rfl

private abbrev truncIdeal (f : S k) (n : ℕ) : Ideal (Fibre f) :=
  (rectangle k n).map (AdjoinRoot.of (F f))

private theorem truncIdeal_eq (f : S k) (n : ℕ) : truncIdeal f n =
    (Ideal.span ({y ^ (n + 1), z ^ (n + 1)} : Set (S k))).map (fibreMap f).toRingHom := by
  simp only [truncIdeal, rectangle, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_pow]
  change Ideal.span {(AdjoinRoot.of (F f) Y) ^ (n + 1), (AdjoinRoot.of (F f) Z) ^ (n + 1)} =
    Ideal.span {(fibreMap f y) ^ (n + 1), (fibreMap f z) ^ (n + 1)}
  rw [fibre_y, fibre_z]

private theorem truncIdeal_span (f : S k) (n : ℕ) : truncIdeal f n =
    Ideal.span {(fibreMap f y) ^ (n + 1), (fibreMap f z) ^ (n + 1)} := by
  rw [truncIdeal_eq]
  simp only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_pow]
  rfl

private abbrev truncPoly (f : S k) (n : ℕ) := (F f).map (Ideal.Quotient.mk (rectangle k n))
private abbrev Trunc (f : S k) (n : ℕ) := AdjoinRoot (truncPoly f n)

private def truncEquiv (f : S k) (n : ℕ) :
    (Fibre f ⧸ truncIdeal f n) ≃ₐ[R k] Trunc f n :=
  AdjoinRoot.quotEquivQuotMap (F f) (rectangle k n)

private def truncate (f : S k) (n : ℕ) : Fibre f →ₐ[k] Trunc f n :=
  ((truncEquiv f n).toAlgHom.restrictScalars k).comp (Ideal.Quotient.mkₐ k (truncIdeal f n))

private theorem truncate_surjective (f : S k) (n : ℕ) : Function.Surjective (truncate f n) :=
  (truncEquiv f n).surjective.comp Ideal.Quotient.mk_surjective

private theorem truncate_zero {f : S k} {n : ℕ} {a : Fibre f} :
    truncate f n a = 0 ↔ a ∈ truncIdeal f n := by
  change (truncEquiv f n) (Ideal.Quotient.mk _ a) = 0 ↔ _
  rw [← map_zero (truncEquiv f n), (truncEquiv f n).injective.eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

private theorem rectangle_nontrivial (n : ℕ) : Nontrivial (R k ⧸ rectangle k n) := by
  apply nontrivial_of_ne 1 0
  intro h
  have h1 : (1 : R k) ∈ rectangle k n := Ideal.Quotient.eq_zero_iff_mem.mp h
  have hc := mem_rectangle.mp h1 0 (by simp) (by simp)
  simp at hc

private theorem fibre_ann {f : S k} (hf : (F f).Monic) (n : ℕ) {a : Fibre f}
    (hy : fibreMap f y * a ∈ truncIdeal f n) (hz : fibreMap f z * a ∈ truncIdeal f n) :
    ∃ w r s : Fibre f, a = (fibreMap f y) ^ n * (fibreMap f z) ^ n * w +
      (fibreMap f y) ^ (n + 1) * r + (fibreMap f z) ^ (n + 1) * s := by
  classical
  let basis := AdjoinRoot.powerBasisAux' hf
  let coords : Fin (F f).natDegree → R k := fun i => C (coeff (expPair n n) (basis.repr a i))
  obtain ⟨w, hw⟩ := basis.repr.surjective (Finsupp.equivFunOnFinite.symm coords)
  have he : a - (fibreMap f y) ^ n * (fibreMap f z) ^ n * w ∈ truncIdeal f n := by
    apply (adjoinRoot_coords_ideal hf (rectangle k n)).mpr
    intro i
    rw [map_sub, Finsupp.sub_apply, fibre_y, fibre_z, ← map_pow, ← map_pow, ← map_mul,
      adjoinRoot_coords_mul]
    change basis.repr a i - _ * basis.repr w i ∈ rectangle k n
    rw [hw]
    change basis.repr a i - (Y ^ n * Z ^ n) * coords i ∈ rectangle k n
    apply rectangle_ann
    · have h := (adjoinRoot_coords_ideal hf (rectangle k n)).mp hy i
      rwa [fibre_y, adjoinRoot_coords_mul] at h
    · have h := (adjoinRoot_coords_ideal hf (rectangle k n)).mp hz i
      rwa [fibre_z, adjoinRoot_coords_mul] at h
  rw [truncIdeal_span] at he
  obtain ⟨r, s, h⟩ := Ideal.mem_span_pair.mp he
  exact ⟨w, r, s, by linear_combination -h⟩

end Fibres

section Separation

open MvPolynomial
open scoped Polynomial

variable {k : Type} [Field k]

private theorem y_mem_M : (y : S k) ∈ M k := Ideal.subset_span ⟨1, rfl⟩
private theorem z_mem_M : (z : S k) ∈ M k := Ideal.subset_span ⟨2, rfl⟩

private theorem truncate_ker_le {f : S k} {J : Ideal (S k)} (hf : f ∈ J) (n : ℕ) :
    RingHom.ker ((truncate f n).comp (fibreMap f)).toRingHom ≤ J ⊔ M k ^ (n + 1) := by
  intro a ha
  change truncate f n (fibreMap f a) = 0 at ha
  rw [truncate_zero, truncIdeal_eq] at ha
  obtain ⟨c, hc, he⟩ := (Ideal.mem_map_iff_of_surjective (f := (fibreMap f).toRingHom)
    (fibre_surjective f)).mp ha
  have hsub : a - c ∈ RingHom.ker (fibreMap f).toRingHom := by
    change fibreMap f (a - c) = 0
    rw [map_sub, show fibreMap f c = fibreMap f a from he, sub_self]
  rw [fibre_ker] at hsub
  have hl : Ideal.span ({y ^ (n + 1), z ^ (n + 1)} : Set (S k)) ≤ M k ^ (n + 1) := by
    apply Ideal.span_le.mpr
    intro d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · exact Ideal.pow_mem_pow y_mem_M _
    · exact Ideal.pow_mem_pow z_mem_M _
  exact Submodule.mem_sup.mpr ⟨a - c, ((Ideal.span_singleton_le_iff_mem J).mpr hf) hsub,
    c, hl hc, sub_add_cancel _ _⟩

private theorem map_comap_fibre (f : S k) (U : Ideal (Fibre f)) :
    (U.comap (fibreMap f).toRingHom).map (fibreMap f).toRingHom = U :=
  Ideal.map_comap_of_surjective _ (fibre_surjective f) _

/-- Separation by the multiplication pairing gives an ideal whose image modulo the monic
polynomial is contained in the maximal ideal times the sum of the two ideals. -/
private theorem separating_ideal {J K : Ideal (S k)} (hJ : OMA.S_mo_322503.IsHomog J)
    (hJM : J ≤ M k) {f b : S k} (hf : f ∈ J) {p : ℕ} (hp : 0 < p)
    (hfMonic : (F f).Monic) (hfDeg : (F f).natDegree = p) (hax : axis f = Polynomial.X ^ p)
    (hby : y * b ∈ J * K) (hbz : z * b ∈ J * K) (hb : b * x ^ (p - 1) ∉ J) :
    ∃ (A : Ideal (S k)) (n : ℕ), J ≤ A ∧ y ^ (n + 1) ∈ A ∧ z ^ (n + 1) ∈ A ∧
      A ≤ Ideal.span {f} ⊔ M k * (K ⊔ A) := by
  classical
  let n := (b * x ^ (p - 1)).totalDegree
  let φ := fibreMap f
  let q := truncate f n
  let ρ := q.comp φ
  have hρ : Function.Surjective ρ := (truncate_surjective f n).comp (fibre_surjective f)
  have hb' : ρ (b * x ^ (p - 1)) ∉ J.map ρ.toRingHom := by
    intro h
    obtain ⟨j, hj, hj'⟩ := (Ideal.mem_map_iff_of_surjective (f := ρ.toRingHom) hρ).mp h
    have hker : b * x ^ (p - 1) - j ∈ RingHom.ker ρ.toRingHom := by
      change ρ (b * x ^ (p - 1) - j) = 0
      rw [map_sub, show ρ j = ρ (b * x ^ (p - 1)) from hj', sub_self]
    have hmem := truncate_ker_le hf n hker
    apply hb
    apply remove_high_degree hJ (n := n) (le_refl _)
    have hle : J ≤ J ⊔ M k ^ (n + 1) := le_sup_left
    simpa using Ideal.add_mem _ hmem (hle hj)
  let U := (J.map ρ.toRingHom).restrictScalars k
  obtain ⟨ℓ, hℓ, hzero⟩ := U.exists_dual_map_eq_bot_of_notMem hb' inferInstance
  let := rectangle_nontrivial (k := k) n
  let := rectangle_finite (k := k) n
  have hmonic : (truncPoly f n).Monic := hfMonic.map _
  have hd : (truncPoly f n).natDegree = p := (hfMonic.natDegree_map _).trans hfDeg
  have hpair := monic_pairing_surjective hmonic (hd ▸ hp) (rectangleTrace n)
    (fun h => rectangleTrace_separates n h)
  obtain ⟨θ', hθ'⟩ := hpair ℓ
  obtain ⟨θ, hθ⟩ := truncate_surjective f n θ'
  change q θ = θ' at hθ
  let A₀ := (truncIdeal f n).colon ({θ} : Set (Fibre f))
  let A := A₀.comap φ.toRingHom
  have hJ' : J ≤ A := by
    intro j hj
    change φ j ∈ A₀
    apply Submodule.mem_colon_singleton.mpr
    change φ j * θ ∈ truncIdeal f n
    apply truncate_zero.mp
    rw [map_mul, hθ]
    change ρ j * θ' = 0
    by_contra hn
    obtain ⟨ℓ', hn'⟩ := Module.Projective.exists_dual_ne_zero k hn
    obtain ⟨t, ht⟩ := hpair ℓ'
    apply hn'
    rw [ht, show t * (ρ j * θ') = θ' * (ρ j * t) by ring, ← hθ']
    have hjm : ρ j * t ∈ J.map ρ.toRingHom :=
      (J.map ρ.toRingHom).mul_mem_right t (Ideal.mem_map_of_mem ρ.toRingHom hj)
    have hh := Submodule.mem_map_of_mem (f := ℓ) (show ρ j * t ∈ U from hjm)
    rwa [hzero, Submodule.mem_bot] at hh
  have hJK : J * K ≤ (A₀ * K.map φ.toRingHom).comap φ.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_mul]
    have hJA : J.map φ.toRingHom ≤ A₀ := Ideal.map_le_iff_le_comap.mpr hJ'
    exact mul_le_mul' hJA le_rfl
  have hJK' {t : S k} (ht : t * b ∈ J * K) : φ t * φ b ∈ A₀ * K.map φ.toRingHom := by
    have h : φ (t * b) ∈ A₀ * K.map φ.toRingHom := hJK ht
    rwa [map_mul] at h
  have hmem {t : S k} (ht : t * b ∈ J * K) : φ t * (φ b * θ) ∈ truncIdeal f n := by
    rw [← mul_assoc]
    exact Submodule.mem_colon_singleton.mp (Ideal.mul_le_left (hJK' ht))
  obtain ⟨w, r, s, hw⟩ := fibre_ann hfMonic n (hmem hby) (hmem hbz)
  change φ b * θ = (φ y) ^ n * (φ z) ^ n * w + (φ y) ^ (n + 1) * r + (φ z) ^ (n + 1) * s at hw
  let ε := fibreAug (hJM hf)
  let e : S k := y ^ n * z ^ n
  have hmY : (φ y) ^ (n + 1) ∈ truncIdeal f n := by
    rw [truncIdeal_span]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hmZ : (φ z) ^ (n + 1) ∈ truncIdeal f n := by
    rw [truncIdeal_span]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hy0 : ρ (y * e) = 0 := by
    change q (φ (y * e)) = 0
    apply truncate_zero.mpr
    rw [show y * e = y ^ (n + 1) * z ^ n by dsimp [e]; rw [pow_succ]; ac_rfl,
      map_mul, map_pow, map_pow]
    exact Ideal.mul_mem_right _ _ hmY
  have hz0 : ρ (z * e) = 0 := by
    change q (φ (z * e)) = 0
    apply truncate_zero.mpr
    rw [show z * e = z ^ (n + 1) * y ^ n by dsimp [e]; rw [pow_succ]; ac_rfl,
      map_mul, map_pow, map_pow]
    exact Ideal.mul_mem_right _ _ hmZ
  have hH : H k ≤ (RingHom.ker ρ.toRingHom).colon ({e} : Set (S k)) := by
    apply Ideal.span_le.mpr
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact Submodule.mem_colon_singleton.mpr hy0
    · exact Submodule.mem_colon_singleton.mpr hz0
  have hxp : ρ (x ^ p * e) = 0 := by
    have he : x ^ p - f ∈ H k := by
      rw [← ker_axis, RingHom.mem_ker, map_sub, map_pow, axis_x, hax, sub_self]
    have ht : ρ ((x ^ p - f) * e) = 0 := Submodule.mem_colon_singleton.mp (hH he)
    have hf0 : φ f = 0 := RingHom.mem_ker.mp (fibre_ker f ▸ Ideal.mem_span_singleton_self f)
    have hf0' : ρ f = 0 := by simp [ρ, hf0]
    rwa [sub_mul, map_sub, map_mul ρ f e, hf0', zero_mul, sub_zero] at ht
  have hwε : ε w ≠ 0 := by
    intro h
    obtain ⟨w', rfl⟩ := fibre_surjective f w
    change φ b * θ = (φ y) ^ n * (φ z) ^ n * (φ w') +
      (φ y) ^ (n + 1) * r + (φ z) ^ (n + 1) * s at hw
    have hm : w' ∈ M k := by
      rw [← ker_ε₀, RingHom.mem_ker]
      exact fibreAug_map (hJM hf) w' ▸ h
    have hM : M k ≤ (RingHom.ker ρ.toRingHom).colon ({x ^ (p - 1) * e} : Set (S k)) := by
      rw [maxIdeal]
      apply Ideal.span_le.mpr
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      apply Submodule.mem_colon_singleton.mpr
      change ρ (t * (x ^ (p - 1) * e)) = 0
      rcases ht with rfl | rfl | rfl
      · rw [← mul_assoc, ← pow_succ', show p - 1 + 1 = p by omega, hxp]
      · rw [show y * (x ^ (p - 1) * e) = x ^ (p - 1) * (y * e) by ring, map_mul, hy0, mul_zero]
      · rw [show z * (x ^ (p - 1) * e) = x ^ (p - 1) * (z * e) by ring, map_mul, hz0, mul_zero]
    have hbad : ρ (w' * (x ^ (p - 1) * e)) = 0 := Submodule.mem_colon_singleton.mp (hM hm)
    have hcutY : (q (φ y)) ^ (n + 1) = 0 := by rw [← map_pow]; exact truncate_zero.mpr hmY
    have hcutZ : (q (φ z)) ^ (n + 1) = 0 := by rw [← map_pow]; exact truncate_zero.mpr hmZ
    have hfactor : q (φ b) * θ' = (q (φ y)) ^ n * (q (φ z)) ^ n * q (φ w') := by
      calc
        _ = q (φ b * θ) := by rw [map_mul, hθ]
        _ = _ := by rw [hw]; simp only [map_add, map_mul, map_pow, hcutY, hcutZ, zero_mul, add_zero]
    have hresult : θ' * ρ (b * x ^ (p - 1)) = 0 := by
      simp only [ρ, e, AlgHom.comp_apply, map_mul, map_pow] at hbad ⊢
      calc
        _ = (q (φ x)) ^ (p - 1) * (q (φ b) * θ') := by ac_rfl
        _ = q (φ w') * ((q (φ x)) ^ (p - 1) * ((q (φ y)) ^ n * (q (φ z)) ^ n)) := by
          rw [hfactor]
          ac_rfl
        _ = 0 := hbad
    exact hℓ (by rw [hθ', hresult]; simp)
  have hεy : ε (φ y) = 0 := by rw [fibreAug_map]; simp [ε₀]
  have hεz : ε (φ z) = 0 := by rw [fibreAug_map]; simp [ε₀]
  have hA₀ : A₀ ≤ RingHom.ker ε.toRingHom * (K.map φ.toRingHom ⊔ A₀) :=
    relation n (K.map φ.toRingHom) ε hεy hεz hwε
      (fun h => fibre_relation hfMonic _ h) (fun h => fibre_cancel hfMonic _ h) hw A₀
      (fun t ht => by rw [← truncIdeal_span]; exact Submodule.mem_colon_singleton.mp ht)
      (hJK' hby) (hJK' hbz)
  refine ⟨A, n, hJ', ?_, ?_, ?_⟩
  · apply Submodule.mem_colon_singleton.mpr
    change φ (y ^ (n + 1)) * θ ∈ truncIdeal f n
    rw [map_pow]
    exact Ideal.mul_mem_right _ _ hmY
  · apply Submodule.mem_colon_singleton.mpr
    change φ (z ^ (n + 1)) * θ ∈ truncIdeal f n
    rw [map_pow]
    exact Ideal.mul_mem_right _ _ hmZ
  · have hmap : A.map φ.toRingHom ≤ (M k * (K ⊔ A)).map φ.toRingHom := by
      rw [Ideal.map_mul, Ideal.map_sup]
      have he : A.map φ.toRingHom = A₀ := map_comap_fibre f A₀
      rw [he]
      have he' : RingHom.ker ε.toRingHom = (M k).map φ.toRingHom := fibreAug_ker (hJM hf)
      rwa [← he']
    have hpull := Ideal.map_le_iff_le_comap.mp hmap
    rw [Ideal.comap_map_of_surjective φ.toRingHom (fibre_surjective f)] at hpull
    change A ≤ M k * (K ⊔ A) ⊔ RingHom.ker φ.toRingHom at hpull
    have hk : RingHom.ker φ.toRingHom = Ideal.span {f} := fibre_ker f
    rwa [hk, sup_comm] at hpull

end Separation

section Inclusion

open MvPolynomial
open scoped Polynomial

variable {k : Type} [Field k]

private theorem no_powers_in_pair {f g : S k} (hfm : f ∈ M k) (hgm : g ∈ M k)
    (hf : (F f).Monic) {n : ℕ} (hy : y ^ n ∈ Ideal.span ({f, g} : Set (S k)))
    (hz : z ^ n ∈ Ideal.span ({f, g} : Set (S k))) : False := by
  let φ := fibreMap f
  have hf0 : φ f = 0 := RingHom.mem_ker.mp (fibre_ker f ▸ Ideal.mem_span_singleton_self f)
  obtain ⟨a, c, hc⟩ := Ideal.mem_span_pair.mp hy
  obtain ⟨b, d, hd⟩ := Ideal.mem_span_pair.mp hz
  have hy' : φ g * φ c = (φ y) ^ n := by
    have h := congrArg φ hc
    simpa [map_mul, hf0, mul_comm] using h
  have hz' : φ g * φ d = (φ z) ^ n := by
    have h := congrArg φ hd
    simpa [map_mul, hf0, mul_comm] using h
  have hrel : (φ y) ^ n * φ d + (φ z) ^ n * (-φ c) = 0 := by
    apply fibre_cancel hf n
    change (φ z) ^ n * _ = 0
    rw [← hz', ← hy']
    ring
  obtain ⟨t, ht⟩ := fibre_relation hf n hrel
  have hunit : φ g * t = 1 := by
    apply sub_eq_zero.mp
    apply fibre_cancel hf n
    change (φ z) ^ n * (φ g * t - 1) = 0
    calc
      _ = φ g * ((φ z) ^ n * t) - (φ z) ^ n := by ring
      _ = 0 := by rw [← ht, hz', sub_self]
  have he := congrArg (fibreAug hfm) hunit
  have hg0 : ε₀ g = 0 := augmentation_zero hgm
  simp [φ, fibreAug_map, hg0] at he

private theorem pow_containment (P U : Ideal (S k)) (h : U ≤ P ⊔ M k * U) (n : ℕ) :
    U ≤ P ⊔ M k ^ n := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih =>
    refine h.trans ((sup_le_sup_left (mul_le_mul' le_rfl ih) _).trans ?_)
    rw [Ideal.mul_sup, ← pow_succ', ← sup_assoc]
    exact sup_le_sup_right (sup_eq_left.mpr Ideal.mul_le_right).le _

private theorem separated_ideals_impossible {J K : Ideal (S k)} {f g : S k} {p q : ℕ}
    (hf : f.IsHomogeneous p) (hg : g.IsHomogeneous q) (hfMonic : (F f).Monic)
    (hfM : f ∈ M k) (hgM : g ∈ M k)
    (hA : ∃ (A : Ideal (S k)) (n : ℕ), J ≤ A ∧ y ^ (n + 1) ∈ A ∧ z ^ (n + 1) ∈ A ∧
      A ≤ Ideal.span {f} ⊔ M k * (K ⊔ A))
    (hB : ∃ (B : Ideal (S k)) (m : ℕ), K ≤ B ∧ y ^ (m + 1) ∈ B ∧ z ^ (m + 1) ∈ B ∧
      B ≤ Ideal.span {g} ⊔ M k * (J ⊔ B)) : False := by
  obtain ⟨A, n, hJA, hy, hz, hA'⟩ := hA
  obtain ⟨B, m, hKB, _, _, hB'⟩ := hB
  let P := Ideal.span ({f, g} : Set (S k))
  have hP : Ideal.span {f} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr (Ideal.subset_span (by simp))
  have hP' : Ideal.span {g} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr (Ideal.subset_span (by simp))
  have hAB : A ⊔ B ≤ P ⊔ M k * (A ⊔ B) := by
    apply sup_le
    · exact hA'.trans (sup_le_sup hP (mul_le_mul' le_rfl
        (sup_le (hKB.trans le_sup_right) le_sup_left)))
    · exact hB'.trans (sup_le_sup hP' (mul_le_mul' le_rfl
        (sup_le (hJA.trans le_sup_left) le_sup_right)))
  have deduce (t : S k) (ht : t ∈ A) : t ∈ P := by
    apply remove_high_degree (spanPair_isHomog hf hg) (le_refl t.totalDegree)
    exact pow_containment P (A ⊔ B) hAB (t.totalDegree + 1) (show t ∈ A ⊔ B from
      (le_sup_left : A ≤ A ⊔ B) ht)
  exact no_powers_in_pair hfM hgM hfMonic (deduce _ hy) (deduce _ hz)

private theorem mul_mem_from_axis {J K : Ideal (S k)}
    (hJ : OMA.S_mo_322503.IsHomog J) (hK : OMA.S_mo_322503.IsHomog K)
    (hJM : J ≤ M k) (hKM : K ≤ M k) {a b : S k}
    (ha : a * x ∈ J * K) (hby : y * b ∈ J * K) (hbz : z * b ∈ J * K) : a * b ∈ J * K := by
  classical
  have hH : H k ≤ (J * K).colon ({b} : Set (S k)) := by
    apply Ideal.span_le.mpr
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    apply Submodule.mem_colon_singleton.mpr
    rcases ht with rfl | rfl
    · exact hby
    · exact hbz
  have pass : ∀ t ∈ H k, t * b ∈ J * K :=
    fun _ ht => Submodule.mem_colon_singleton.mp (hH ht)
  have axIn : axis (a * x) ∈ J.map axis * K.map axis := by
    rw [← Ideal.map_mul]
    exact Ideal.mem_map_of_mem axis ha
  have easy (h : J.map axis * K.map axis = ⊥) : a * b ∈ J * K := by
    rw [h, Submodule.mem_bot, map_mul, axis_x] at axIn
    apply pass
    rw [← ker_axis, RingHom.mem_ker]
    exact (mul_eq_zero.mp axIn).resolve_right Polynomial.X_ne_zero
  rcases axis_order J hJ hJM with hJ0 | ⟨p, f, hp, hf, hfH, hfAxis, hdJ⟩
  · apply easy
    have he : J.map axis = ⊥ := (Ideal.map_eq_bot_iff_le_ker _).mpr hJ0
    simp [he]
  rcases axis_order K hK hKM with hK0 | ⟨q, g, hq, hg, hgH, hgAxis, hdK⟩
  · apply easy
    have he : K.map axis = ⊥ := (Ideal.map_eq_bot_iff_le_ker _).mpr hK0
    simp [he]
  have hJ' : J.map axis ≤ Ideal.span {Polynomial.X ^ p} :=
    Ideal.map_le_iff_le_comap.mpr (fun t ht => Ideal.mem_span_singleton.mpr (hdJ t ht))
  have hK' : K.map axis ≤ Ideal.span {Polynomial.X ^ q} :=
    Ideal.map_le_iff_le_comap.mpr (fun t ht => Ideal.mem_span_singleton.mpr (hdK t ht))
  have hfun := mul_le_mul' hJ' hK' axIn
  rw [Ideal.span_singleton_mul_span_singleton, ← pow_add, Ideal.mem_span_singleton, map_mul, axis_x] at hfun
  obtain ⟨d, hd⟩ := hfun
  have heq : p + q = (p + q - 1) + 1 := by omega
  have hda : axis a = Polynomial.X ^ (p + q - 1) * d := by
    apply mul_right_cancel₀ Polynomial.X_ne_zero
    calc
      axis a * Polynomial.X = Polynomial.X ^ (p + q) * d := hd
      _ = _ := by
        conv_lhs => rw [heq, pow_succ]
        ac_rfl
  obtain ⟨u, hu⟩ := axis_surjective d
  have hpart : a - x ^ (p + q - 1) * u ∈ H k := by
    rw [← ker_axis, RingHom.mem_ker, map_sub, map_mul, map_pow, axis_x, hu, ← hda, sub_self]
  by_contra hab
  have hc : b * x ^ (p + q - 1) ∉ J * K := by
    intro h
    have h' := (J * K).mul_mem_left u h
    have h'' := (J * K).add_mem (pass _ hpart) h'
    apply hab
    convert h'' using 1
    ring
  have split (L N : Ideal (S k)) (hN : L * N = J * K) {r s : ℕ} (hr : 0 < r)
      (hrs : r + s = p + q) {t : S k} (ht : t ∈ N) (hta : axis t = Polynomial.X ^ s) :
      b * x ^ (r - 1) ∉ L := by
    intro h
    have hu : x ^ s - t ∈ H k := by
      rw [← ker_axis, RingHom.mem_ker, map_sub, map_pow, axis_x, hta, sub_self]
    have h' : (b * x ^ (r - 1)) * t ∈ J * K := hN ▸ Ideal.mul_mem_mul h ht
    have h'' := (J * K).mul_mem_left (x ^ (r - 1)) (pass _ hu)
    apply hc
    have hsum := (J * K).add_mem h' h''
    have heq : p + q - 1 = (r - 1) + s := by omega
    convert hsum using 1
    rw [heq, pow_add]
    ring
  have hbJ : b * x ^ (p - 1) ∉ J := split J K rfl hp rfl hg hgAxis
  have hbK : b * x ^ (q - 1) ∉ K := split K J (mul_comm K J) hq (Nat.add_comm _ _) hf hfAxis
  obtain ⟨hfm, hfd⟩ := axis_homogeneous_monic hfH hfAxis
  obtain ⟨hgm, hgd⟩ := axis_homogeneous_monic hgH hgAxis
  refine separated_ideals_impossible (J := J) (K := K) hfH hgH hfm (hJM hf) (hKM hg) ?_ ?_
  · exact separating_ideal hJ hJM hf hp hfm hfd hfAxis hby hbz hbJ
  · exact separating_ideal hK hKM hg hq hgm hgd hgAxis
      (by simpa only [mul_comm K J] using hby) (by simpa only [mul_comm K J] using hbz) hbK

end Inclusion

end

end OMA.Mo322503

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_322503.main := by
  intro k _ _ J K hJ hK hJM hKM
  apply Ideal.mul_le.mpr
  intro a ha b hb
  apply OMA.Mo322503.mul_mem_from_axis hJ hK
    (by rwa [OMA.Mo322503.maxIdeal]) (by rwa [OMA.Mo322503.maxIdeal])
  · exact Submodule.mem_colon_singleton.mp ha
  · have h := Submodule.mem_colon.mp hb (X 1) (by simp)
    simpa only [smul_eq_mul, mul_comm] using h
  · have h := Submodule.mem_colon.mp hb (X 2) (by simp)
    simpa only [smul_eq_mul, mul_comm] using h
