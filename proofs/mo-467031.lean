import OMAStatements.S_mo_467031

open CategoryTheory

namespace OMA.S_mo_467031

section Gradings

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
variable {g : ℕ → Submodule k B} [GradedRing g]

private theorem regular_nonneg {j : ℤ} (hj : 0 ≤ j) (a : B) :
    regular g j a = (DirectSum.decompose g a j.toNat : B) := by
  simp [regular, hj, DirectSum.decomposeAddEquiv_apply, ← DirectSum.apply_eq_component]

private theorem regular_neg {j : ℤ} (hj : j < 0) (a : B) :
    regular g j a = 0 := by
  simp [regular, not_le.mpr hj]

private theorem regular_of_mem {i : ℕ} {a : B} (ha : a ∈ g i) (j : ℤ) :
    regular g j a = if j = i then a else 0 := by
  split_ifs with h
  · subst j
    rw [regular_nonneg (by positivity)]
    simpa using DirectSum.decompose_of_mem_same g ha
  · by_cases hj : 0 ≤ j
    · rw [regular_nonneg hj]
      apply DirectSum.decompose_of_mem_ne g ha
      omega
    · exact regular_neg (by omega) a

private theorem regular_compatible (i : ℕ) (a : B) (ha : a ∈ g i) (j : ℤ) (v : B) :
    regular g (i + j) (a * v) = a * regular g j v := by
  by_cases hj : 0 ≤ j
  · rw [regular_nonneg (by omega), regular_nonneg hj, show (i + j : ℤ).toNat = i + j.toNat by omega]
    exact DirectSum.coe_decompose_mul_add_of_left_mem g ha
  · rw [regular_neg (g := g) (j := j) (by omega), mul_zero]
    by_cases hij : 0 ≤ i + j
    · rw [regular_nonneg hij]
      exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le g ha (by omega)
    · exact regular_neg (by omega) _

private def FiniteSum {V : Type} [AddCommGroup V] (p : ℤ → V →+ V) (v : V) : Prop :=
  ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → ∑ i ∈ t, p i v = v

private theorem finiteSum_zero {V : Type} [AddCommGroup V] (p : ℤ → V →+ V) :
    FiniteSum p 0 :=
  ⟨∅, fun _ _ => by simp⟩

private theorem finiteSum_add {V : Type} [AddCommGroup V] (p : ℤ → V →+ V) {v w : V}
    (hv : FiniteSum p v) (hw : FiniteSum p w) : FiniteSum p (v + w) := by
  obtain ⟨sv, hv⟩ := hv
  obtain ⟨sw, hw⟩ := hw
  refine ⟨sv ∪ sw, fun t ht => ?_⟩
  rw [show (∑ i ∈ t, p i (v + w)) = (∑ i ∈ t, p i v) + ∑ i ∈ t, p i w by
    simp only [map_add, Finset.sum_add_distrib]]
  rw [hv t ((Finset.subset_union_left).trans ht), hw t ((Finset.subset_union_right).trans ht)]

private noncomputable def regularGrade (a : ℤ) : Components g (ModuleCat.of B B) where
  proj j := regular g (j - a)
  orthogonal i j v := by
    by_cases hj : 0 ≤ j - a
    · rw [regular_nonneg hj]
      rw [regular_of_mem (g := g) (DirectSum.decompose g v (j - a).toNat).2]
      split_ifs <;> first | rfl | omega
    · simp [regular_neg (by omega : j - a < 0)]
  split v := by
    classical
    apply DirectSum.Decomposition.inductionOn (ℳ := g) (motive := FiniteSum (fun j => regular g (j - a)))
    · exact finiteSum_zero _
    · intro i v
      refine ⟨{(i : ℤ) + a}, fun t ht => ?_⟩
      simp only [regular_of_mem v.2, show ∀ j : ℤ, j - a = (i : ℤ) ↔ j = (i : ℤ) + a by
        intro j; omega, Finset.sum_ite_eq', if_pos (ht (Finset.mem_singleton_self _))]
    · exact fun x y => finiteSum_add _ (v := x) (w := y)
  compatible i b hb j v := by
    change regular g ((i : ℤ) + j - a) (b * v) = b * regular g (j - a) v
    rw [show (i : ℤ) + j - a = i + (j - a) by omega]
    exact regular_compatible i b hb _ _

private noncomputable def prodGrade {V W : ModuleCat.{0} B} (v : Components g V) (w : Components g W) :
    Components g (ModuleCat.of B (V × W)) where
  proj j :=
    { toFun := fun p => (v.proj j p.1, w.proj j p.2)
      map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_zero' := Prod.ext (map_zero _) (map_zero _) }
  orthogonal i j p := by
    change (v.proj i (v.proj j p.1), w.proj i (w.proj j p.2)) = _
    rw [v.orthogonal, w.orthogonal]
    split_ifs <;> rfl
  split p := by
    obtain ⟨sv, hv⟩ := v.split p.1
    obtain ⟨sw, hw⟩ := w.split p.2
    refine ⟨sv ∪ sw, fun t ht => Prod.ext ?_ ?_⟩
    · change (AddMonoidHom.fst V W) (∑ i ∈ t, _) = p.1
      rw [map_sum]
      exact hv t ((Finset.subset_union_left).trans ht)
    · change (AddMonoidHom.snd V W) (∑ i ∈ t, _) = p.2
      rw [map_sum]
      exact hw t ((Finset.subset_union_right).trans ht)
  compatible i b hb j p := Prod.ext (v.compatible i b hb j p.1) (w.compatible i b hb j p.2)

private noncomputable def quotientGrade {V : ModuleCat.{0} B} (v : Components g V) (L : Submodule B V)
    (hL : ∀ j x, x ∈ L → v.proj j x ∈ L) : Components g (ModuleCat.of B (V ⧸ L)) where
  proj j := QuotientAddGroup.lift L.toAddSubgroup (L.mkQ.toAddMonoidHom.comp (v.proj j))
    (fun x hx => by simpa using (Submodule.Quotient.mk_eq_zero L).2 (hL j x hx))
  orthogonal i j := by
    intro x
    obtain ⟨x, rfl⟩ := L.mkQ_surjective x
    change L.mkQ (v.proj i (v.proj j x)) = if i = j then L.mkQ (v.proj j x) else 0
    rw [v.orthogonal]
    split_ifs <;> simp
  split x := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective x
    obtain ⟨s, hs⟩ := v.split x
    refine ⟨s, fun t ht => ?_⟩
    change (∑ j ∈ t, L.mkQ (v.proj j x)) = L.mkQ x
    rw [← map_sum, hs t ht]
  compatible i b hb j x := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective x
    change L.mkQ (v.proj ((i : ℤ) + j) (b • x)) = b • L.mkQ (v.proj j x)
    rw [v.compatible i b hb, map_smul]

private theorem regular_one (j : ℤ) :
    regular g j (1 : B) = if j = 0 then 1 else 0 := by
  have h : (1 : B) ∈ g 0 := SetLike.GradedOne.one_mem
  simpa using regular_of_mem h j

end Gradings

private abbrev B := MvPolynomial (Fin 2) ℚ
private abbrev g := MvPolynomial.homogeneousSubmodule (Fin 2) ℚ
private noncomputable abbrev gradedB : GradedRing g := MvPolynomial.gradedAlgebra
private noncomputable abbrev x : B := MvPolynomial.X 0
private noncomputable abbrev y : B := MvPolynomial.X 1

private theorem x_mem : x ∈ g 1 := MvPolynomial.isHomogeneous_X _ _
private theorem y_mem : y ∈ g 1 := MvPolynomial.isHomogeneous_X _ _
private theorem y_ne : y ≠ 0 := MvPolynomial.X_ne_zero _

private abbrev F := Π₀ _ : ℕ, B

private noncomputable def e (i : ℕ) : F := DFinsupp.single i 1

-- In F shifted by a, the generator e i has degree a - i.
private noncomputable def fproj (a j : ℤ) : F →+ F :=
  let := gradedB
  DFinsupp.mapRange.addMonoidHom (fun i : ℕ => regular g (j + i - a))

private theorem fproj_apply (a j : ℤ) (u : F) (i : ℕ) :
    fproj a j u i = letI := gradedB; regular g (j + i - a) (u i) := rfl

private theorem fproj_single (a j : ℤ) (i : ℕ) (r : B) :
    fproj a j (DFinsupp.single i r) =
      letI := gradedB; DFinsupp.single i (regular g (j + i - a) r) := by
  exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)

private noncomputable def fgrade (a : ℤ) : Components g (ModuleCat.of B F) := by
  let := gradedB
  refine { proj := fproj a, orthogonal := ?_, split := ?_, compatible := ?_ }
  · intro i j u
    apply DFinsupp.ext
    intro n
    rw [fproj_apply, fproj_apply]
    have h := (regularGrade (g := g) (a - (n : ℤ))).orthogonal i j (u n)
    change regular g (i - (a - n)) (regular g (j - (a - n)) (u n)) =
      (if i = j then regular g (j - (a - n)) (u n) else 0) at h
    rw [show i - (a - n) = i + n - a by omega, show j - (a - n) = j + n - a by omega] at h
    split_ifs at h ⊢ <;> simpa [fproj_apply] using h
  · classical
    intro u
    change FiniteSum (fproj a) u
    induction u using DFinsupp.induction with
    | h0 => exact finiteSum_zero _
    | ha i r u _ _ hu =>
      apply finiteSum_add _ _ hu
      obtain ⟨s, hs⟩ := (regularGrade (g := g) (a - (i : ℤ))).split r
      refine ⟨s, fun t ht => ?_⟩
      have he := congrArg (DFinsupp.singleAddHom (β := fun _ : ℕ => B) i) (hs t ht)
      simpa only [map_sum, DFinsupp.singleAddHom_apply, fproj_single, regularGrade,
        show ∀ j : ℤ, j - (a - (i : ℤ)) = j + i - a by intro j; omega] using he
  · intro i r hr j u
    apply DFinsupp.ext
    intro n
    change fproj a ((i : ℤ) + j) (r • u) n = r * fproj a j u n
    rw [fproj_apply, fproj_apply]
    rw [show ((i : ℤ) + j + n - a) = i + (j + n - a) by omega]
    exact regular_compatible i r hr (j + n - a) (u n)

private theorem fproj_e (a : ℤ) (i : ℕ) : fproj a (a - i) (e i) = e i := by
  let := gradedB
  rw [e, fproj_single, show a - (i : ℤ) + i - a = 0 by omega, regular_one]
  simp

private noncomputable def fromBasis {W : Type} [AddCommGroup W] [Module B W]
    (v : ℕ → W) : F →ₗ[B] W :=
  DFinsupp.lsum B (fun i => LinearMap.toSpanSingleton B W (v i))

private theorem fromBasis_single {W : Type} [AddCommGroup W] [Module B W]
    (v : ℕ → W) (i : ℕ) (r : B) :
    fromBasis v (DFinsupp.single i r) = r • v i := by
  rw [fromBasis, DFinsupp.lsum_single]
  rfl

private theorem fromBasis_e {W : Type} [AddCommGroup W] [Module B W]
    (v : ℕ → W) (i : ℕ) : fromBasis v (e i) = v i := by simp [e, fromBasis_single]

private theorem hom_ext {W : Type} [AddCommGroup W] [Module B W]
    {f h : F →ₗ[B] W} (he : ∀ i, f (e i) = h (e i)) : f = h := by
  apply DFinsupp.lhom_ext
  intro i r
  have hsingle : DFinsupp.single (β := fun _ : ℕ => B) i r = r • e i := by
    rw [e, ← DFinsupp.single_smul]; simp
  simp [hsingle, he]

private theorem e_apply (i j : ℕ) : e i j = if i = j then 1 else 0 := by
  simp [e, DFinsupp.single_apply]

private noncomputable def T : F →ₗ[B] F :=
  fromBasis (fun i => x • e (i + 1))

-- The telescope relations identify e i with x times e (i + 1).
private noncomputable def D : F →ₗ[B] F := LinearMap.id - T

private theorem T_zero (u : F) : T u 0 = 0 := by
  have h : (DFinsupp.lapply (R := B) 0).comp T = 0 := by
    apply hom_ext
    intro i
    change T (e i) 0 = 0
    simp [T, fromBasis_e, DFinsupp.smul_apply, e_apply]
  exact DFunLike.congr_fun h u

private theorem T_succ (u : F) (i : ℕ) : T u (i + 1) = x * u i := by
  have h : (DFinsupp.lapply (R := B) (i + 1)).comp T =
      (LinearMap.mulLeft B x).comp (DFinsupp.lapply (R := B) i) := by
    apply hom_ext
    intro j
    change T (e j) (i + 1) = x * e j i
    simp [T, fromBasis_e, DFinsupp.smul_apply, e_apply]
  exact DFunLike.congr_fun h u

private theorem D_zero (u : F) : D u 0 = u 0 := by
  simp [D, DFinsupp.sub_apply, T_zero]

private theorem D_succ (u : F) (i : ℕ) : D u (i + 1) = u (i + 1) - x * u i := by
  simp [D, DFinsupp.sub_apply, T_succ]

private theorem D_e (i : ℕ) : D (e i) = e i - x • e (i + 1) := by
  simp [D, T, fromBasis_e]

private theorem D_degree (a : ℤ) :
    OfDegree (B := B) (V := F) (W := F)
      (fproj a) (fproj a) 0 D := by
  let := gradedB
  intro j u
  rw [add_zero]
  apply DFinsupp.ext
  intro i
  cases i with
  | zero => simp only [D_zero, fproj_apply]
  | succ i =>
    rw [D_succ, fproj_apply, fproj_apply, fproj_apply, D_succ, map_sub]
    rw [show j + ((i + 1 : ℕ) : ℤ) - a = 1 + (j + (i : ℤ) - a) by omega]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, regular_compatible 1 x x_mem]

private noncomputable def Y : F →ₗ[B] F :=
  DFinsupp.mapRange.linearMap (fun _ : ℕ => LinearMap.mulLeft B y)

private theorem Y_apply (u : F) : Y u = y • u := rfl

private theorem Y_inj : Function.Injective Y := by
  intro u v h
  apply DFinsupp.ext
  intro i
  have hi := congrArg (fun z : F => z i) h
  change y * u i = y * v i at hi
  exact mul_left_cancel₀ y_ne hi

private theorem Y_degree :
    OfDegree (B := B) (V := F) (W := F)
      (fproj 1) (fproj 0) 0 Y := by
  let := gradedB
  intro j u
  rw [add_zero]
  apply DFinsupp.ext
  intro i
  rw [Y_apply, DFinsupp.smul_apply, fproj_apply, fproj_apply, Y_apply, DFinsupp.smul_apply]
  change y * regular g (j + i - 1) (u i) = regular g (j + i - 0) (y * u i)
  rw [show j + (i : ℤ) - 0 = ((1 : ℕ) : ℤ) + (j + i - 1) by omega, regular_compatible 1 y y_mem]

private theorem Y_comm (u : F) : D (Y u) = Y (D u) := by
  rw [Y_apply, map_smul, Y_apply]

private theorem Y_range (u : F) : u ∈ LinearMap.range Y ↔
    ∀ i : ℕ, u i ∈ LinearMap.range (LinearMap.mulLeft B y) := by
  rw [Y, DFinsupp.range_mapRangeLinearMap]
  simp

private theorem D_mem_Y_range {u : F} (hu : D u ∈ LinearMap.range Y) :
    u ∈ LinearMap.range Y := by
  rw [Y_range] at hu ⊢
  intro i
  induction i with
  | zero => simpa only [D_zero] using hu 0
  | succ i ih =>
    have hUi := hu (i + 1)
    rw [D_succ] at hUi
    have hxi := (LinearMap.range (LinearMap.mulLeft B y)).smul_mem x ih
    simpa using (LinearMap.range (LinearMap.mulLeft B y)).add_mem hUi hxi

private abbrev P₀ := F × B
private abbrev P₁ := (F × F) × B

private noncomputable def grade₀ : Components g (ModuleCat.of B P₀) :=
  let := gradedB
  prodGrade (fgrade 0) (regularGrade 0)

private noncomputable def grade₁ : Components g (ModuleCat.of B P₁) :=
  let := gradedB
  prodGrade (prodGrade (fgrade 1) (fgrade 0)) (regularGrade 1)

-- The first two slots resolve the localized summand with y acting by zero.
-- The scalar slot carries the two-term resolution of B/(y).
private noncomputable def d₀ : P₁ →ₗ[B] P₀ :=
  LinearMap.prodMap (Y.coprod D) (LinearMap.mulLeft B y)

private noncomputable def d₁ : F →ₗ[B] P₁ :=
  (D.prod (-Y)).prod 0

private theorem d₀_apply (a b : F) (r : B) : d₀ ((a, b), r) = (Y a + D b, y * r) := rfl

private theorem d₁_apply (a : F) : d₁ a = ((D a, -Y a), 0) := rfl

private theorem d₀_degree : OfDegree grade₁.proj grade₀.proj 0 d₀ := by
  let := gradedB
  rintro j ⟨⟨a, b⟩, r⟩
  rw [add_zero]
  change (Y (fproj 1 j a) + D (fproj 0 j b), y * regular g (j - 1) r) =
    (fproj 0 j (Y a + D b), regular g (j - 0) (y * r))
  have hy := Y_degree j a
  have hd := D_degree 0 j b
  rw [add_zero] at hy hd
  rw [map_add, hy, hd, show j - 0 = ((1 : ℕ) : ℤ) + (j - 1) by omega,
    regular_compatible 1 y y_mem]

private theorem d₁_degree : OfDegree (fgrade 1).proj grade₁.proj 0 d₁ := by
  let := gradedB
  intro j a
  rw [add_zero]
  change ((D (fproj 1 j a), -Y (fproj 1 j a)), (0 : B)) =
    ((fproj 1 j (D a), fproj 0 j (-Y a)), (regularGrade (g := g) 1).proj j 0)
  have hy := Y_degree j a
  have hd := D_degree 1 j a
  rw [add_zero] at hy hd
  rw [hd, hy, map_neg, map_zero]

private theorem d₁_inj : Function.Injective d₁ := by
  intro a b h
  apply Y_inj
  apply neg_injective
  exact congrArg (fun t : P₁ => t.1.2) h

private theorem d₁_d₀_exact : Function.Exact d₁ d₀ := by
  rintro ⟨⟨a, b⟩, r⟩
  constructor
  · intro h
    rw [d₀_apply] at h
    have hr : y * r = 0 := congrArg Prod.snd h
    have hr0 : r = 0 := (mul_eq_zero.mp hr).resolve_left y_ne
    have hab : Y a + D b = 0 := congrArg Prod.fst h
    have hb : D b ∈ LinearMap.range Y := by
      refine ⟨-a, ?_⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_right hab).symm
    obtain ⟨c, hc⟩ := D_mem_Y_range hb
    have ha : a = -D c := by
      apply Y_inj
      rw [map_neg, ← Y_comm, hc]
      exact eq_neg_of_add_eq_zero_left hab
    refine ⟨-c, ?_⟩
    rw [d₁_apply, map_neg, map_neg, neg_neg, ← hc, ← ha, hr0]
  · rintro ⟨z, hz⟩
    change d₁ z = ((a, b), r) at hz
    rw [← hz, d₁_apply, d₀_apply, map_neg, Y_comm, add_neg_cancel, mul_zero]
    rfl

private noncomputable abbrev V := P₀ ⧸ LinearMap.range d₀

private noncomputable def Vgrade : Components g (ModuleCat.of B V) :=
  let := gradedB
  quotientGrade grade₀ (LinearMap.range d₀) fun j _ ⟨u, hu⟩ => by
    subst_vars
    refine ⟨grade₁.proj j u, ?_⟩
    simpa using d₀_degree j u

private noncomputable abbrev q : P₀ →ₗ[B] V := (LinearMap.range d₀).mkQ

private theorem d₀_q_exact : Function.Exact d₀ q := by
  intro u
  exact Submodule.Quotient.mk_eq_zero (LinearMap.range d₀)

private theorem q_degree : OfDegree grade₀.proj Vgrade.proj 0 q := by
  intro j u
  rw [add_zero]
  rfl

private noncomputable def zeroGrade : Components g (ModuleCat.of B PUnit) where
  proj := fun _ => 0
  orthogonal := fun _ _ _ => Subsingleton.elim _ _
  split := fun _ => ⟨∅, fun _ _ => Subsingleton.elim _ _⟩
  compatible := fun _ _ _ _ _ => Subsingleton.elim _ _

private noncomputable abbrev terms : ℕ → ModuleCat B
  | 0 => ModuleCat.of B P₀
  | 1 => ModuleCat.of B P₁
  | 2 => ModuleCat.of B F
  | _ + 3 => ModuleCat.of B PUnit

private noncomputable def termGrade : ∀ i, Components g (terms i)
  | 0 => grade₀
  | 1 => grade₁
  | 2 => fgrade 1
  | _ + 3 => zeroGrade

private noncomputable def diffs : ∀ i, terms (i + 1) →ₗ[B] terms i
  | 0 => d₀
  | 1 => d₁
  | _ + 2 => 0

private theorem proj₀ : Projective (ModuleCat.of B P₀) :=
  (IsProjective.iff_projective (R := B) P₀).mp inferInstance

private theorem proj₁ : Projective (ModuleCat.of B P₁) :=
  (IsProjective.iff_projective (R := B) P₁).mp inferInstance

private theorem proj₂ : Projective (ModuleCat.of B F) :=
  (IsProjective.iff_projective (R := B) F).mp inferInstance

private noncomputable def resolution : Resolution g (ModuleCat.of B V) Vgrade where
  P := terms
  grading := termGrade
  projective
    | 0 => proj₀
    | 1 => proj₁
    | 2 => proj₂
    | _ + 3 => (IsProjective.iff_projective (R := B) PUnit).mp inferInstance
  aug := q
  surj := (LinearMap.range d₀).mkQ_surjective
  aug_degree := q_degree
  d := diffs
  degree
    | 0 => d₀_degree
    | 1 => d₁_degree
    | _ + 2 => fun _ _ => by simp [diffs]
  exact_aug := d₀_q_exact
  exact_d
    | 0 => d₁_d₀_exact
    | 1 => fun u => by
        change d₁ u = 0 ↔ u ∈ Set.range (0 : PUnit →ₗ[B] F)
        rw [← map_zero d₁, d₁_inj.eq_iff]
        simp [eq_comm]
    | n + 2 => fun u => by
        change (0 : PUnit →ₗ[B] terms (n + 2)) u = 0 ↔
          u ∈ Set.range (0 : PUnit →ₗ[B] PUnit)
        simp [show u = (0 : PUnit) from Subsingleton.elim _ _]

private noncomputable def specializeY : B →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 0)

@[simp] private theorem specializeY_x : specializeY x = Polynomial.X := by
  simp [specializeY, MvPolynomial.eval₂Hom_X']

@[simp] private theorem specializeY_y : specializeY y = 0 := by
  simp [specializeY, MvPolynomial.eval₂Hom_X']

private theorem no_retraction (r : P₁ →ₗ[B] F) (hr : ∀ u, r (d₁ u) = u) : False := by
  let u (i : ℕ) : F := r ((e i, 0), 0)
  let v (i : ℕ) : ℕ → Polynomial ℚ := fun j => specializeY (u i j)
  have recurrence (i j : ℕ) : v i j - Polynomial.X * v (i + 1) j =
      if i = j then 1 else 0 := by
    have h : d₁ (e i) = ((e i, 0), 0) - x • ((e (i + 1), 0), 0)
        - y • (((0 : F), e i), 0) := by
      simp [d₁_apply, D_e, Y_apply]
    have he := hr (e i)
    rw [h, map_sub, map_sub, map_smul, map_smul] at he
    have hval := congrArg (fun z : F => specializeY (z j)) he
    simpa [v, u, DFinsupp.sub_apply, DFinsupp.smul_apply, smul_eq_mul, e_apply, apply_ite] using hval
  -- The x^d coefficient at coordinate i + d survives y = 0.
  have hc (d i : ℕ) : (v i (i + d)).coeff d = 1 := by
    induction d generalizing i with
    | zero =>
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) (recurrence i i)
      simpa [Polynomial.coeff_X_mul_zero] using h
    | succ d ih =>
      have h := congrArg (fun p : Polynomial ℚ => p.coeff (d + 1)) (recurrence i (i + (d + 1)))
      have hi : i ≠ i + (d + 1) := by omega
      rw [if_neg hi, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_zero,
        show i + (d + 1) = i + 1 + d by omega, ih, sub_eq_zero] at h
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  classical
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (u 0).support
  have hz : u 0 j = 0 := DFinsupp.notMem_support_iff.mp hj
  have h := hc j 0
  simp [v, hz] at h

private theorem projective_dimension_witness : projectiveDimension (ModuleCat.of B V) = 2 := by
  let K := LinearMap.range d₀
  let f : P₁ →ₗ[B] K := d₀.rangeRestrict
  have hf : Function.Exact d₁ f := by
    intro u
    rw [← Subtype.coe_inj]
    exact d₁_d₀_exact u
  have hcompose : f.comp d₁ = 0 := by
    apply LinearMap.ext
    intro u
    exact (hf (d₁ u)).2 ⟨u, rfl⟩
  let S₁ := ModuleCat.shortComplexOfCompEqZero (L := ↥K) d₁ f hcompose
  have HS₁ : S₁.ShortExact :=
    ModuleCat.shortComplex_shortExact S₁ hf d₁_inj d₀.surjective_rangeRestrict
  let S := ModuleCat.shortComplexOfCompEqZero (M := ↥K) K.subtype q (by
    apply LinearMap.ext
    intro u
    exact (Submodule.Quotient.mk_eq_zero K).2 u.2)
  have HS : S.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro u
      exact (Submodule.Quotient.mk_eq_zero K).trans
        ⟨fun h => ⟨⟨u, h⟩, rfl⟩, fun ⟨v, hv⟩ => hv ▸ v.2⟩
    · exact Subtype.coe_injective
    · exact K.mkQ_surjective
  have hK : HasProjectiveDimensionLT (ModuleCat.of B K) 2 :=
    (HS₁.hasProjectiveDimensionLT_X₃_iff 0 proj₁).2
      (projective_iff_hasProjectiveDimensionLT_one.mp proj₂)
  have hV : HasProjectiveDimensionLT (ModuleCat.of B V) 3 :=
    (HS.hasProjectiveDimensionLT_X₃_iff 1 proj₀).2 hK
  have hn : ¬ HasProjectiveDimensionLT (ModuleCat.of B V) 2 := by
    intro h
    let : Projective S₁.X₃ := projective_iff_hasProjectiveDimensionLT_one.mpr
      ((HS.hasProjectiveDimensionLT_X₃_iff 0 proj₀).mp h)
    let splitting := HS₁.splittingOfProjective
    apply no_retraction splitting.r.hom
    intro u
    have he := congrArg (fun f : S₁.X₁ ⟶ S₁.X₁ => f u) splitting.f_r
    exact he
  exact le_antisymm ((projectiveDimension_le_iff _ 2).mpr hV)
    ((projectiveDimension_ge_iff _ 2).mpr hn)

private theorem regular_mul_fixed (d : ℤ) (v : B)
    (hv : (letI := gradedB; regular g d v) = v) (j : ℤ) (r : B) :
    letI := gradedB; regular g (j + d) (r * v) = regular g j r * v := by
  let := gradedB
  by_cases hd : 0 ≤ d
  · have hm : v ∈ g d.toNat := by
      rw [← hv, regular_nonneg hd]
      exact (DirectSum.decompose g v d.toNat).2
    rw [mul_comm r v, mul_comm (regular g j r) v,
      show j + d = (d.toNat : ℤ) + j by omega]
    exact regular_compatible d.toNat v hm j r
  · have hz : v = 0 := hv.symm.trans (regular_neg (by omega) _)
    simp [hz]

private theorem basis_degree (a s : ℤ) (v : ℕ → B)
    (hv : ∀ i : ℕ, (letI := gradedB; regular g (a - i + s) (v i)) = v i) :
    letI := gradedB; OfDegree (B := B) (fproj a) (regular g) s (fromBasis v) := by
  let := gradedB
  intro j u
  induction u using DFinsupp.induction with
  | h0 => simp
  | ha i r u _ _ hu =>
    simp only [map_add, hu]
    rw [fproj_single, fromBasis_single, fromBasis_single]
    congr 1
    change regular g (j + i - a) r * v i = regular g (j + s) (r * v i)
    rw [show j + s = (j + (i : ℤ) - a) + (a - i + s) by omega]
    exact (regular_mul_fixed _ _ (hv i) _ _).symm

private theorem basis_value_degree (a s : ℤ) (f : F →ₗ[B] B)
    (hf : letI := gradedB; OfDegree (fproj a) (regular g) s f) (i : ℕ) :
    letI := gradedB; regular g (a - i + s) (f (e i)) = f (e i) := by
  have h := hf (a - i) (e i)
  rw [fproj_e] at h
  exact h.symm

private theorem basis_value_zero (a s : ℤ) (f : F →ₗ[B] B)
    (hf : letI := gradedB; OfDegree (fproj a) (regular g) s f) (i : ℕ)
    (hi : a + s < i) : f (e i) = 0 := by
  let := gradedB
  rw [← basis_value_degree a s f hf i, regular_neg (by omega)]

private theorem telescope_inj (a s : ℤ) (f : F →ₗ[B] B)
    (hf : letI := gradedB; OfDegree (fproj a) (regular g) s f) (hz : f.comp D = 0) : f = 0 := by
  have hre (i : ℕ) : f (e i) = x * f (e (i + 1)) := by
    have hh := DFunLike.congr_fun hz (e i)
    change f (D (e i)) = 0 at hh
    rw [D_e, map_sub, map_smul, sub_eq_zero] at hh
    exact hh
  have h (l i : ℕ) (hi : a + s < (i : ℤ) + l) : f (e i) = 0 := by
    induction l generalizing i with
    | zero => apply basis_value_zero a s f hf; omega
    | succ l ih =>
      rw [hre, ih (i + 1) (by omega), mul_zero]
  apply hom_ext
  intro i
  exact h ((a + s).toNat + 1) i (by omega)

-- The homogeneous images vanish past a finite cutoff, so the backwards
-- recurrence for precomposition with D stabilizes.
private noncomputable def telescopeSum (f : F →ₗ[B] B) : ℕ → ℕ → B
  | 0, _ => 0
  | l + 1, i => f (e i) + x * telescopeSum f l (i + 1)

private theorem telescope_surj (a s : ℤ) (f : F →ₗ[B] B)
    (hf : letI := gradedB; OfDegree (fproj a) (regular g) s f) :
    ∃ b : F →ₗ[B] B, (letI := gradedB; OfDegree (fproj a) (regular g) s b) ∧ b.comp D = f := by
  let := gradedB
  have hdeg (l i : ℕ) :
      regular g (a - i + s) (telescopeSum f l i) = telescopeSum f l i := by
    induction l generalizing i with
    | zero => simp [telescopeSum]
    | succ l ih =>
      simp only [telescopeSum, map_add, basis_value_degree a s f hf]
      have he : a - (i : ℤ) + s = ((1 : ℕ) : ℤ) + (a - ((i + 1 : ℕ) : ℤ) + s) := by omega
      congr 1
      rw [he, regular_compatible 1 x x_mem, ih]
  have stable (l i : ℕ) (hi : a + s < (i : ℤ) + l) :
      telescopeSum f (l + 1) i = telescopeSum f l i := by
    induction l generalizing i with
    | zero => simp [telescopeSum, basis_value_zero a s f hf i (by omega)]
    | succ l ih =>
      change f (e i) + x * telescopeSum f (l + 1) (i + 1) =
        f (e i) + x * telescopeSum f l (i + 1)
      rw [ih (i + 1) (by omega)]
  let l := (a + s).toNat
  let v := telescopeSum f (l + 1)
  refine ⟨fromBasis v, basis_degree a s v (hdeg (l + 1)), ?_⟩
  apply hom_ext
  intro i
  change fromBasis v (D (e i)) = f (e i)
  rw [D_e, map_sub, map_smul, fromBasis_e, fromBasis_e, smul_eq_mul]
  change telescopeSum f (l + 1) i - x * telescopeSum f (l + 1) (i + 1) = f (e i)
  rw [telescopeSum, stable l (i + 1) (by dsimp [l]; omega), add_sub_cancel_right]

private theorem Ext_zero_zero (s : ℤ) :
    letI := gradedB; ExtZero g resolution 0 s := by
  let := gradedB
  intro f hf h
  change P₀ →ₗ[B] B at f
  let fF : F →ₗ[B] B := f.comp (LinearMap.inl B F B)
  have hfF : OfDegree (fproj 0) (regular g) s fF := by
    intro j u
    have he := hf j (u, 0)
    change f (fproj 0 j u, regular g (j - 0) 0) = regular g (j + s) (f (u, 0)) at he
    simpa [fF, LinearMap.inl_apply] using he
  have hD : fF.comp D = 0 := by
    apply LinearMap.ext
    intro u
    have he := DFunLike.congr_fun h (((0 : F), u), (0 : B))
    change f (Y 0 + D u, y * 0) = 0 at he
    simpa [fF, LinearMap.inl_apply] using he
  have hz := telescope_inj 0 s fF hfF hD
  have hy := DFunLike.congr_fun h (((0 : F), 0), (1 : B))
  change f (Y 0 + D 0, y * 1) = 0 at hy
  have hyr : y * f (0, 1) = 0 := by
    change y • f (0, 1) = 0
    rw [← map_smul]
    simpa using hy
  have hr := (mul_eq_zero.mp hyr).resolve_left y_ne
  apply LinearMap.ext
  rintro ⟨u, r⟩
  have hu := DFunLike.congr_fun hz u
  change f (u, 0) = 0 at hu
  have hright : f (0, r) = 0 := by
    calc
      f (0, r) = f (r • (0, 1)) := by simp
      _ = 0 := by rw [map_smul, hr, smul_zero]
  change f (u, r) = 0
  rw [show ((u, r) : P₀) = (u, 0) + (0, r) by simp, map_add, hu, hright, add_zero]

private theorem Ext_two_zero (s : ℤ) :
    letI := gradedB; ExtZero g resolution 2 s := by
  let := gradedB
  intro f hf _
  obtain ⟨b, hb, hbD⟩ := telescope_surj 1 s f hf
  refine ⟨b.comp ((LinearMap.fst B F F).comp (LinearMap.fst B (F × F) B)), ?_, ?_⟩
  · rintro j ⟨⟨u, v⟩, r⟩
    change b (fproj 1 j u) = regular g (j + s) (b u)
    exact hb j u
  · apply LinearMap.ext
    intro u
    change b (D u) = f u
    exact DFunLike.congr_fun hbD u

private theorem Ext_one_nonzero :
    letI := gradedB; ¬ ExtZero g resolution 1 (-1) := by
  let := gradedB
  intro h
  let c : P₁ →ₗ[B] B := LinearMap.snd B (F × F) B
  have hc : OfDegree grade₁.proj (regular g) (-1) c := by
    rintro j ⟨⟨u, v⟩, r⟩
    change regular g (j - 1) r = regular g (j + -1) r
    rw [sub_eq_add_neg]
  have hz : c.comp d₁ = 0 := by
    apply LinearMap.ext
    intro u
    rfl
  obtain ⟨b, _, hb⟩ := h c hc hz
  change P₀ →ₗ[B] B at b
  have he := DFunLike.congr_fun hb (((0 : F), 0), (1 : B))
  change b (Y 0 + D 0, y * 1) = 1 at he
  have hys : y * b (0, 1) = 1 := by
    change y • b (0, 1) = 1
    rw [← map_smul]
    simpa using he
  have h := congrArg specializeY hys
  simp at h

private theorem Ext_other_zero (i : ℕ) (hi : i ≠ 1) (s : ℤ) :
    letI := gradedB; ExtZero g resolution i s := by
  let := gradedB
  obtain _ | _ | _ | i := i
  · exact Ext_zero_zero s
  · exact False.elim (hi rfl)
  · exact Ext_two_zero s
  · intro f _ _
    change PUnit →ₗ[B] B at f
    have hz : f = 0 := by
      apply LinearMap.ext
      intro u
      have hu : u = 0 := Subsingleton.elim _ _
      rw [hu, map_zero, LinearMap.zero_apply]
    subst f
    refine ⟨0, ?_, LinearMap.zero_comp _⟩
    intro j u
    simp

-- Record nonvanishing at the permitted index along with the required vanishing.
private theorem witness_ext :
    letI := gradedB
    (∀ i : ℕ, i ≠ 1 → ∀ s : ℤ, ExtZero g resolution i s) ∧
      ¬ ExtZero g resolution 1 (-1) :=
  ⟨Ext_other_zero, Ext_one_nonzero⟩

end OMA.S_mo_467031

open OMA.S_mo_467031 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467031.main) := by
  let := gradedB
  intro h
  have hf (i : ℕ) : FiniteDimensional ℚ (g i) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 2) ℚ i)
  have hV : Nontrivial (ModuleCat.of B V) := by
    rw [← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton,
      ← projectiveDimension_eq_bot_iff, projective_dimension_witness]
    simp
  have hdim : projectiveDimension (ModuleCat.of B V) < ⊤ := by
    rw [projective_dimension_witness]
    decide
  have he := h ℚ B g hf (ModuleCat.of B V) Vgrade 1 hV hdim ⟨resolution, witness_ext.1⟩
  rw [projective_dimension_witness] at he
  norm_num at he
