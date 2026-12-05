import OMAStatements.S_mo_321191

namespace OMA.S_mo_321191

open Module

private theorem symm_iff_trace {K B : Type*} [Field K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] :
    IsSymmetric K B ↔ ∃ f : Dual K B,
      (∀ x y, f (x * y) = f (y * x)) ∧ (∀ x, (∀ y, f (x * y) = 0) → x = 0) := by
  constructor
  · rintro ⟨e, he⟩
    have left (x y : B) : e x y = e 1 (x * y) := by simpa using he 1 1 x y
    have right (x y : B) : e x y = e 1 (y * x) := by simpa using he x 1 1 y
    refine ⟨e 1, fun x y => (left x y).symm.trans (right x y), ?_⟩
    intro x hx
    apply e.injective
    ext y
    simpa [left x y] using hx y
  · rintro ⟨f, hcyc, hnd⟩
    let F := (LinearMap.mul K B).compr₂ f
    have hi : Function.Injective F := by
      apply (injective_iff_map_eq_zero _).2
      intro x hx
      exact hnd x (fun y => LinearMap.congr_fun hx y)
    refine ⟨F.linearEquivOfInjective hi (Subspace.dual_finrank_eq.symm), ?_⟩
    intro a x b y
    change f (a * x * b * y) = f (x * (b * y * a))
    simpa only [mul_assoc] using hcyc a (x * b * y)

private theorem trace_from_basis {K B J : Type*} [Field K] [Ring B] [Algebra K B]
    (b : Basis J K B) (f : Dual K B) (h : ∀ i j, f (b i * b j) = f (b j * b i)) :
    ∀ x y, f (x * y) = f (y * x) := by
  let F := (LinearMap.mul K B).compr₂ f
  have he : F = F.flip := LinearMap.ext_basis b b h
  intro x y
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

private theorem word_mul {K I : Type*} [Field K] (u v : FreeMonoid I) :
    wordBasis K I u * wordBasis K I v = wordBasis K I (u * v) := by
  simp [wordBasis, MonoidAlgebra.single_mul_single]

private theorem table_criterion (K I : Type*) [Field K] [Fintype I]
    (R : Submodule K (I × I → K)) [FiniteDimensional K (QuadraticDual R)] :
    IsSymmetric K (QuadraticDual R) ↔ HasCyclicTable R := by
  let b := wordBasis K I
  let J := dualIdeal R
  let q : Words K I →ₐ[K] QuadraticDual R := J.ringCon.mkₐ K
  have qs : Function.Surjective q := RingCon.mkₐ_surjective _
  have q0 (x : Words K I) : x ∈ J ↔ q x = 0 := by
    change J.ringCon x 0 ↔ _
    exact J.ringCon.eq.symm
  have bm (u v : FreeMonoid I) : b u * b v = b (u * v) := word_mul u v
  have row (g : Dual K (Words K I)) (v : FreeMonoid I) :
      b.constr K (fun u => g (b (u * v))) = g.comp (LinearMap.mulRight K (b v)) := by
    apply b.ext
    intro u
    simp [bm]
  rw [symm_iff_trace]
  constructor
  · rintro ⟨f, hf, hn⟩
    let g := f.comp q.toLinearMap
    refine ⟨fun u => g (b u), ?_, ?_⟩
    · intro u v
      simp only [← bm, g, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
      apply hf
    · intro p
      change p ∈ J ↔ ∀ v, (b.constr K (fun u => g (b (u * v)))) p = 0
      simp only [row, LinearMap.comp_apply, LinearMap.mulRight_apply]
      constructor
      · intro hp v
        simp [g, (q0 p).1 hp]
      · intro hp
        apply (q0 p).2
        apply hn
        have eq0 : g.comp (LinearMap.mulLeft K p) = 0 := b.ext fun v => hp v
        intro y
        obtain ⟨z, rfl⟩ := qs y
        simpa [g] using LinearMap.congr_fun eq0 z
  · rintro ⟨h, hc, hr⟩
    let g := b.constr K h
    have gh (w : FreeMonoid I) : g (b w) = h w := b.constr_basis K h w
    have cyc : ∀ x y, g (x * y) = g (y * x) :=
      trace_from_basis b g fun u v => by simp only [bm, gh, hc u v]
    have hr' (p : Words K I) : p ∈ J ↔ ∀ v, g (p * b v) = 0 := by
      have hrow (v : FreeMonoid I) :
          b.constr K (fun u => h (u * v)) = g.comp (LinearMap.mulRight K (b v)) := by
        simpa only [gh] using row g v
      simpa only [← show b = wordBasis K I from rfl, hrow, LinearMap.comp_apply,
        LinearMap.mulRight_apply] using hr p
    have bone : b 1 = 1 := rfl
    have kill (p : Words K I) (hp : q p = 0) : g p = 0 := by
      simpa only [bone, mul_one] using ((hr' p).1 ((q0 p).2 hp) 1)
    obtain ⟨s, hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 qs)
    let f := g.comp s
    have descend (p : Words K I) : f (q p) = g p := by
      have hq : q (s (q p)) = q p := LinearMap.congr_fun hs (q p)
      have hz := kill (s (q p) - p) (by rw [map_sub, hq, sub_self])
      exact sub_eq_zero.mp ((map_sub g _ _).symm.trans hz)
    refine ⟨f, ?_, ?_⟩
    · intro x y
      obtain ⟨p, rfl⟩ := qs x
      obtain ⟨z, rfl⟩ := qs y
      simpa only [← map_mul, descend] using cyc p z
    · intro x hx
      obtain ⟨p, rfl⟩ := qs x
      apply (q0 p).1
      apply (hr' p).2
      intro v
      simpa only [← map_mul, descend] using hx (q (b v))

section Exterior

open ExteriorAlgebra
open Set.powersetCard

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

private theorem generator_swap (v : V) {m : ℕ} (w : Fin m → V) :
    ι K v * ιMulti K m w = (-1 : K)^m • (ιMulti K m w * ι K v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let g := ι K v
    let a := ι K (w 0)
    let z := ιMulti K m (Matrix.vecTail w)
    have ha : g * a = -(a * g) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap v (w 0))
    have hz : g * z = (-1 : K)^m • (z * g) := ih _
    rw [ιMulti_succ_apply]
    change g * (a * z) = (-1 : K)^(m+1) • (a * z * g)
    rw [← mul_assoc, ha, neg_mul, mul_assoc, hz, mul_smul_comm, ← mul_assoc,
      pow_succ, mul_neg_one, neg_smul]

private theorem multi_swap {l m : ℕ} (v : Fin l → V) (w : Fin m → V) :
    ιMulti K l v * ιMulti K m w = (-1 : K)^(l*m) • (ιMulti K m w * ιMulti K l v) := by
  induction l with
  | zero => simp
  | succ l ih =>
    let a := ι K (v 0)
    let z := ιMulti K l (Matrix.vecTail v)
    let y := ιMulti K m w
    have hz : z * y = (-1 : K)^(l*m) • (y * z) := ih _
    have ha : a * y = (-1 : K)^m • (y * a) := generator_swap _ _
    rw [ιMulti_succ_apply]
    change a * z * y = (-1 : K)^((l+1)*m) • (y * (a*z))
    rw [mul_assoc, hz, mul_smul_comm, ← mul_assoc, ha, smul_mul_assoc, smul_smul,
      mul_assoc, Nat.succ_mul, pow_add]

private noncomputable abbrev blades (K : Type*) [Field K] (n : ℕ) :=
  (Pi.basisFun K (Fin n)).ExteriorAlgebra

variable {n : ℕ}

private theorem blade_swap (s t : Finset (Fin n)) :
    blades K n s * blades K n t =
      (-1 : K)^(s.card * t.card) • (blades K n t * blades K n s) := by
  simp only [blades, ExteriorAlgebra.basis_apply]
  apply multi_swap

private theorem blade_overlap (s t : Finset (Fin n)) (h : ¬ Disjoint s t) :
    blades K n s * blades K n t = 0 :=
  ExteriorAlgebra.basis_mul_of_not_disjoint _ (ofCard (s := s) rfl) (ofCard (s := t) rfl) h

private theorem blade_union (s t : Finset (Fin n)) (h : Disjoint s t) :
    blades K n s * blades K n t = blades K n (s ∪ t) ∨
    blades K n s * blades K n t = -blades K n (s ∪ t) := by
  have hst : Disjoint (ofCard (s := s) rfl).val (ofCard (s := t) rfl).val := h
  have hh := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun K (Fin n)) _ _ hst
  have hu : (disjUnion hst).val = s ∪ t := Finset.disjUnion_eq_union s t h
  rw [hu] at hh
  rcases Int.units_eq_one_or (permOfDisjoint hst).sign with h1 | h1
  · left
    rw [h1] at hh
    simpa [blades, ofCard] using hh
  · right
    rw [h1] at hh
    simpa [Units.smul_def, blades, ofCard] using hh

private noncomputable abbrev volume (K : Type*) [Field K] (n : ℕ) :=
  (blades K n).coord Finset.univ

private theorem volume_orthogonal (s t : Finset (Fin n)) (h : s ≠ tᶜ) :
    volume K n (blades K n s * blades K n t) = 0 := by
  classical
  by_cases hd : Disjoint s t
  · have hu : s ∪ t ≠ Finset.univ := by
      intro he
      apply h
      ext i
      have hmem : i ∈ s ∪ t := he ▸ Finset.mem_univ i
      have H : i ∈ s → i ∉ t := fun hi => Finset.disjoint_left.mp hd hi
      simp only [Finset.mem_union] at hmem
      simp only [Finset.mem_compl]
      tauto
    rcases blade_union (K := K) s t hd with he | he <;>
      simp [he, volume, Basis.coord_apply, Basis.repr_self, hu]
  · simp [blade_overlap _ _ hd]

private theorem volume_pair (s : Finset (Fin n)) :
    volume K n (blades K n s * blades K n sᶜ) ≠ 0 := by
  classical
  rcases blade_union (K := K) s sᶜ disjoint_compl_right with h | h <;>
    simp [h, volume, Basis.coord_apply]

private theorem volume_nondegenerate (x : ExteriorAlgebra K (Fin n → K))
    (hx : ∀ y, volume K n (x * y) = 0) : x = 0 := by
  classical
  let b := blades K n
  apply b.repr.injective
  ext s
  have h := hx (b sᶜ)
  have hsum : volume K n (x * b sᶜ) =
      b.repr x s * volume K n (b s * b sᶜ) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, smul_eq_mul]
    apply Finset.sum_eq_single s
    · intro t _ ht
      rw [volume_orthogonal t sᶜ (by simpa using ht), mul_zero]
    · simp
  rw [hsum] at h
  simpa using (mul_eq_zero.mp h).resolve_right (volume_pair s)

private theorem volume_cyclic (hn : n = 0 ∨ Odd n) :
    ∀ x y, volume K n (x * y) = volume K n (y * x) := by
  classical
  apply trace_from_basis (blades K n)
  intro s t
  by_cases h : s = tᶜ
  · subst s
    have hc := Finset.card_compl_add_card t
    simp only [Fintype.card_fin] at hc
    have hp : Even (tᶜ.card * t.card) := by
      rw [Nat.even_mul]
      simp only [Nat.even_iff, Nat.odd_iff] at *
      omega
    rw [blade_swap, hp.neg_one_pow, one_smul]
  · rw [volume_orthogonal _ _ h, volume_orthogonal]
    intro he
    apply h
    simp [he]

private theorem exterior_parity (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    IsSymmetric K (ExteriorAlgebra K (Fin n → K)) ↔ n = 0 ∨ Odd n := by
  classical
  let b := blades K n
  let : FiniteDimensional K (ExteriorAlgebra K (Fin n → K)) := Module.Finite.of_basis b
  rw [symm_iff_trace]
  refine ⟨?_, fun hn => ⟨volume K n, volume_cyclic hn, volume_nondegenerate⟩⟩
  rintro ⟨f, hf, hnd⟩
  by_contra hn
  push Not at hn
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn.1⟩
  let s : Finset (Fin n) := {i}
  have hs : s.card = 1 := Finset.card_singleton _
  have hc := Finset.card_compl_add_card s
  simp only [Fintype.card_fin, hs] at hc
  have ho : Odd (s.card * sᶜ.card) := by
    rw [hs, one_mul, Nat.odd_iff]
    have := hn.2
    rw [Nat.odd_iff] at this
    omega
  have hneg := blade_swap (K := K) s sᶜ
  rw [ho.neg_one_pow, neg_one_smul] at hneg
  have hzero : f (b s * b sᶜ) = 0 := by
    have h : f (b s * b sᶜ) = -f (b s * b sᶜ) := by
      calc
        _ = f (-(b sᶜ * b s)) := congrArg f hneg
        _ = -f (b s * b sᶜ) := by rw [map_neg, hf]
    exact (CharZero.eq_neg_self_iff.mp h)
  have htop : f (b Finset.univ) = 0 := by
    rcases blade_union (K := K) s sᶜ disjoint_compl_right with he | he <;>
      simpa [b, he] using hzero
  have hkill : f.comp (LinearMap.mulLeft K (b Finset.univ)) = 0 := by
    apply b.ext
    intro t
    change f (b Finset.univ * b t) = 0
    by_cases ht : t = ∅
    · subst t
      rcases blade_union (K := K) (Finset.univ : Finset (Fin n)) ∅ (by simp) with he | he <;>
        simp [b, he, show f (blades K n Finset.univ) = 0 from htop]
    · have hd : ¬ Disjoint (Finset.univ : Finset (Fin n)) t := by
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr ht
        exact Finset.not_disjoint_iff.mpr ⟨j, Finset.mem_univ _, hj⟩
      simp [b, blade_overlap _ _ hd]
  exact b.ne_zero Finset.univ (hnd _ (fun y => LinearMap.congr_fun hkill y))

end Exterior

private theorem jacobian_parity (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    cyclicJacobian K n = 1 ↔ n = 0 ∨ Odd n := by
  classical
  let P := MvPolynomial (Fin n) K
  have hmat : (Matrix.of fun i j : Fin n =>
      MvPolynomial.pderiv j (MvPolynomial.X (finRotate n i) : P)) =
      (1 : Matrix (Fin n) (Fin n) P).submatrix (finRotate n) id := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [cyclicJacobian, hmat, Matrix.det_permute, Matrix.det_one, mul_one, sign_finRotate]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.succ_ne_zero, false_or]
    rcases Nat.even_or_odd n with he | ho
    · simp [he.neg_one_pow, Nat.odd_iff, Nat.even_iff.mp he, Nat.add_mod]
    · rw [ho.neg_one_pow]
      have hn : ¬ Odd (n+1) := by
        have := Nat.odd_iff.mp ho
        rw [Nat.odd_iff]
        omega
      simp [hn, CharZero.neg_eq_self_iff]

end OMA.S_mo_321191

open OMA.S_mo_321191 in
theorem OMA.solution : type_of% @OMA.S_mo_321191.main := by
  refine ⟨?_, table_criterion⟩
  intro K _ _ n
  refine ⟨(exterior_parity K n).trans (jacobian_parity K n).symm, ?_⟩
  rw [jacobian_parity]
  have hd : ringKrullDim (MvPolynomial (Fin n) K) = n := by
    simp [ringKrullDim_eq_zero_of_field]
  rw [hd]
  constructor
  · exact fun h => ⟨n, rfl, h⟩
  · rintro ⟨d, hd', h⟩
    have he : n = d := by exact_mod_cast hd'
    simpa [he] using h
