import OMAStatements.S_mo_300306

/- Crux. Put R = PowerSeries (Polynomial ℚ). For every m : ℕ and every
   R-linear map f : (Fin m → R) →ₗ[R] R, there exists g : Fin m → (Fin m → R)
   such that Submodule.span R (Set.range g) = LinearMap.ker f.
   The constant coefficient image of the kernel is a submodule of a free
   module over the PID Polynomial ℚ. Lift a basis and use Nakayama, since
   cancellation by X makes the kernel X-saturated. -/

open OMA.S_mo_300306
open scoped BigOperators

noncomputable section

universe u v

private abbrev B (F : Type u) [Field F] := Polynomial F
private abbrev R (F : Type u) [Field F] := PowerSeries (B F)
private abbrev A (F : Type u) [Field F] := ℕ → R F

variable {F : Type u} [Field F]

private abbrev X : R F := PowerSeries.X

private lemma uniformKer (m : ℕ) (f : (Fin m → (R F)) →ₗ[(R F)] (R F)) :
    ∃ g : Fin m → (Fin m → (R F)), Submodule.span (R F) (Set.range g) = LinearMap.ker f := by
  classical
  let K := LinearMap.ker f
  let σ : (R F) →+* (B F) := PowerSeries.constantCoeff
  let : RingHomSurjective σ := ⟨PowerSeries.constantCoeff_surj⟩
  let red : (Fin m → (R F)) →ₛₗ[σ] (Fin m → (B F)) :=
    { toFun := fun x i => σ (x i)
      map_add' := by intro x y; funext i; exact map_add σ _ _
      map_smul' := by intro a x; funext i; exact map_mul σ _ _ }
  let L := K.map red
  obtain ⟨k, b⟩ := L.basisOfPid (Pi.basisFun (B F) (Fin m))
  have hkm : k ≤ m := by
    have hlin := b.linearIndependent.map' L.subtype (by
      rw [LinearMap.ker_eq_bot]
      exact Subtype.val_injective)
    simpa [Module.finrank_pi] using hlin.fintype_card_le_finrank
  have lift (j : Fin k) : ∃ x ∈ K, red x = (b j : Fin m → (B F)) := (b j).property
  choose a ha hred using lift
  let g (j : Fin m) : Fin m → (R F) := if h : j.val < k then a ⟨j.val, h⟩ else 0
  have g_mem (j : Fin m) : g j ∈ K := by
    unfold g
    split
    · exact ha _
    · exact K.zero_mem
  have pad (j : Fin k) : g (Fin.castLE hkm j) = a j := dif_pos j.isLt
  let N := Submodule.span (R F) (Set.range g)
  refine ⟨g, le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr g_mem)) ?_⟩
  have hJ : Ideal.span ({(X (F := F))} : Set (R F)) ≤ Ideal.jacobson (⊥ : Ideal (R F)) := by
    apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    apply Ideal.mem_jacobson_bot.mpr
    intro y
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian K) hJ
  intro x hx
  have hspan : L ≤ Submodule.span (B F) (Set.range (red ∘ g)) := by
    intro z hz
    let l : L := ⟨z, hz⟩
    have hl : l ∈ Submodule.span (B F) (Set.range b) := by rw [b.span_eq]; trivial
    have hh := Submodule.mem_map_of_mem (f := L.subtype) hl
    rw [Submodule.map_span] at hh
    apply Submodule.span_mono _ hh
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨Fin.castLE hkm j, by rw [Function.comp_apply, pad, hred]; rfl⟩
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (B F)).mp
    (hspan (Submodule.mem_map_of_mem (f := red) hx))
  let w : Fin m → (R F) := ∑ j, PowerSeries.C (d j) • g j
  have hw : w ∈ N := N.sum_mem fun j _ =>
    N.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  have hwK : w ∈ K := K.sum_mem fun j _ => K.smul_mem _ (g_mem j)
  have hwred : red w = red x := by
    simpa only [w, map_sum, map_smulₛₗ, σ, PowerSeries.constantCoeff_C, Function.comp_apply]
      using hd
  have hzero : red (x - w) = 0 := by rw [map_sub, hwred, sub_self]
  have hdiv (j : Fin m) : (X (F := F)) ∣ (x - w) j :=
    PowerSeries.X_dvd_iff.mpr (congrFun hzero j)
  choose q hq using hdiv
  have hmul : (X (F := F)) • q = x - w := by
    funext j
    exact (hq j).symm
  have hqK : q ∈ K := by
    change f q = 0
    have h := K.sub_mem hx hwK
    rw [← hmul] at h
    change f ((X (F := F)) • q) = 0 at h
    rw [map_smul] at h
    exact (mul_eq_zero.mp h).resolve_left PowerSeries.X_ne_zero
  have hxw : x - w ∈ Ideal.span ({(X (F := F))} : Set (R F)) • K := by
    rw [← hmul]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton (X (F := F)))) hqK
  exact Submodule.mem_sup.mpr ⟨w, hw, x - w, hxw, by abel⟩

private lemma productCoherent : CoherentRing (A F) := by
  classical
  refine ⟨inferInstance, ?_⟩
  intro N hN
  obtain ⟨m, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hN
  let f := Fintype.linearCombination (A F) v
  let f' (i : ℕ) := Fintype.linearCombination (R F) (fun j => v j i)
  have eval_f (x : Fin m → (A F)) (i : ℕ) : f x i = f' i (fun j => x j i) := by
    simp only [f, f', Fintype.linearCombination_apply, Finset.sum_apply]
    rfl
  choose b hb using fun i : ℕ => uniformKer m (f' i)
  let g (j : Fin m) (k : Fin m) (i : ℕ) : (R F) := b i j k
  have hg : Submodule.span (A F) (Set.range g) = LinearMap.ker f := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change f (g j) = 0
      funext i
      rw [eval_f]
      have h : b i j ∈ LinearMap.ker (f' i) :=
        hb i ▸ Submodule.subset_span (Set.mem_range_self j)
      exact h
    · intro x hx
      have hcoord (i : ℕ) : (fun j => x j i) ∈ LinearMap.ker (f' i) := by
        change f' i (fun j => x j i) = 0
        rw [← eval_f]
        exact congrFun (LinearMap.mem_ker.mp hx) i
      have hrep (i : ℕ) : ∃ c : Fin m → (R F),
          (∑ j, c j • b i j) = fun k => x k i := by
        apply (Submodule.mem_span_range_iff_exists_fun (R F)).mp
        rw [hb]
        exact hcoord i
      choose c hc using hrep
      apply (Submodule.mem_span_range_iff_exists_fun (A F)).mpr
      refine ⟨fun j i => c i j, ?_⟩
      funext k i
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, g] using
        congrFun (hc i) k
  have hf : LinearMap.range f = Submodule.span (A F) (Set.range v) :=
    Fintype.range_linearCombination (A F) v
  let q := f.codRestrict (Submodule.span (A F) (Set.range v))
    (fun x => hf ▸ LinearMap.mem_range_self f x)
  have hq : Function.Surjective q := by
    intro y
    have hy : (y : (A F)) ∈ LinearMap.range f := hf.symm ▸ y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  apply Module.finitePresentation_of_free_of_surjective q hq
  have hker : LinearMap.ker q = LinearMap.ker f := by
    ext x
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [hker, ← hg]
  exact Submodule.fg_span (Set.finite_range g)

private def diagX : (A F) := fun _ => (X (F := F))
private def I : Ideal (A F) := Ideal.span {(diagX (F := F))}

private lemma memIPow (n : ℕ) (a : (A F)) :
    a ∈ (I (F := F)) ^ n ↔ ∀ i, (X (F := F)) ^ n ∣ a i := by
  classical
  rw [I, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, rfl⟩ i
    exact ⟨b i, by rfl⟩
  · intro h
    choose b hb using h
    exact ⟨b, funext hb⟩

private lemma complete : IsAdicComplete (I (F := F)) (A F) := by
  refine { haus' := ?_, prec' := ?_ }
  ·
    intro x hx
    funext i
    apply PowerSeries.ext
    intro k
    have h := (SModEq.sub_mem.mp (hx (k + 1)))
    rw [sub_zero, Ideal.smul_eq_mul, Ideal.mul_top] at h
    simpa using
      (PowerSeries.X_pow_dvd_iff.mp ((memIPow _ _).mp h i) k k.lt_succ_self)
  ·
    intro f hf
    let L : (A F) := fun i => PowerSeries.mk fun k => PowerSeries.coeff k (f (k + 1) i)
    refine ⟨L, fun n => SModEq.sub_mem.mpr ?_⟩
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    apply (memIPow _ _).mpr
    intro i
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    have h := SModEq.sub_mem.mp (hf (Nat.succ_le_of_lt hk))
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
    have hc := PowerSeries.X_pow_dvd_iff.mp ((memIPow _ _).mp h i) k k.lt_succ_self
    simp only [Pi.sub_apply, map_sub] at hc ⊢
    simpa [L] using (sub_eq_zero.mpr (sub_eq_zero.mp hc).symm :
      PowerSeries.coeff k (f n i) - PowerSeries.coeff k (f (k + 1) i) = 0)

private def mono (n : ℕ) (j : Fin (n + 1)) : (R F) :=
  PowerSeries.C (Polynomial.X ^ (n - j.val)) * (X (F := F)) ^ (n + j.val)

private def coordJ (n : ℕ) : Ideal (R F) := Ideal.span (Set.range ((mono (F := F)) n))

private lemma coordJ_le (n : ℕ) : (coordJ (F := F)) n ≤ Ideal.span ({(X (F := F)) ^ n} : Set (R F)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  apply Ideal.mem_span_singleton.mpr
  refine ⟨PowerSeries.C (Polynomial.X ^ (n - j.val)) * (X (F := F)) ^ j.val, ?_⟩
  simp only [mono, pow_add]
  ac_rfl

private lemma coordJ_ge (n : ℕ) : Ideal.span ({(X (F := F)) ^ (n + n)} : Set (R F)) ≤ (coordJ (F := F)) n := by
  apply Ideal.span_le.mpr
  rw [Set.singleton_subset_iff]
  exact (show (mono (F := F)) n (Fin.last n) = (X (F := F)) ^ (n + n) by simp [mono]) ▸
    Ideal.subset_span (Set.mem_range_self (Fin.last n))

private def J : Ideal (A F) := Ideal.pi (coordJ (F := F))
private def K (n : ℕ) : Ideal (A F) := (J (F := F)) ⊔ (I (F := F)) ^ n

private lemma K_antitone : Antitone (K (F := F)) := fun _ _ h =>
  sup_le_sup_left (Ideal.pow_le_pow_right h) _

private lemma K_eventual (i n : ℕ) (hi : i + i ≤ n) {a : (A F)} (ha : a ∈ (K (F := F)) n) :
    a i ∈ (coordJ (F := F)) i := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp ha
  refine ((coordJ (F := F)) i).add_mem (hb i) (coordJ_ge i ?_)
  apply Ideal.mem_span_singleton.mpr
  exact (pow_dvd_pow (X (F := F)) hi).trans ((memIPow _ _).mp hc i)

private def cut (n : ℕ) : Ideal (A F) :=
  Ideal.span (Set.range (fun p : Σ i : Fin n, Fin (i.val + 1) =>
    (Pi.single p.1.val ((mono (F := F)) p.1.val p.2) : (A F))))

private lemma cut_le (n : ℕ) : (cut (F := F)) n ≤ (J (F := F)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨i, j⟩, rfl⟩ k
  change (Pi.single i.val ((mono (F := F)) i.val j) : (A F)) k ∈ (coordJ (F := F)) k
  by_cases hk : k = i.val
  · subst k
    rw [Pi.single_eq_same]
    exact Ideal.subset_span (Set.mem_range_self j)
  · rw [Pi.single_eq_of_ne hk]
    exact ((coordJ (F := F)) k).zero_mem

private lemma cut_single (n : ℕ) (i : Fin n) {x : (R F)} (hx : x ∈ (coordJ (F := F)) i.val) :
    (Pi.single i.val x : (A F)) ∈ (cut (F := F)) n := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  have heq : (Pi.single i.val x : (A F)) =
      ∑ j, (fun _ : ℕ => c j) * Pi.single i.val ((mono (F := F)) i.val j) := by
    funext k
    by_cases hk : k = i.val
    · subst k
      simpa only [Finset.sum_apply, Pi.single_eq_same, Pi.mul_apply] using hc.symm
    · simp [Pi.single_eq_of_ne hk, Finset.sum_apply, Pi.mul_apply]
  rw [heq]
  exact ((cut (F := F)) n).sum_mem fun j _ => ((cut (F := F)) n).mul_mem_left _
    (Ideal.subset_span ⟨⟨i, j⟩, rfl⟩)

private lemma fgK (n : ℕ) : (K (F := F) n).FG := by
  have heq : (K (F := F)) n = (cut (F := F)) n ⊔ (I (F := F)) ^ n := by
    apply le_antisymm
    · apply sup_le _ le_sup_right
      intro x hx
      let y : (A F) := ∑ i : Fin n, Pi.single i.val (x i.val)
      have hy : y ∈ (cut (F := F)) n := ((cut (F := F)) n).sum_mem fun i _ => cut_single n i (hx i.val)
      have hd : x - y ∈ (I (F := F)) ^ n := by
        apply (memIPow _ _).mpr
        intro i
        by_cases hi : i < n
        · have hyi : y i = x i := by
            simp only [y, Finset.sum_apply]
            rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
            · exact Pi.single_eq_same _ _
            · intro j _ hj
              apply Pi.single_eq_of_ne
              exact fun h => hj (Fin.ext h.symm)
            · simp
          change (X (F := F)) ^ n ∣ x i - y i
          simp [hyi]
        · have hyi : y i = 0 := by
            simp only [y, Finset.sum_apply]
            apply Finset.sum_eq_zero
            intro j _
            exact Pi.single_eq_of_ne (fun h : i = j.val => hi (h.symm ▸ j.isLt)) _
          change (X (F := F)) ^ n ∣ x i - y i
          rw [hyi, sub_zero]
          have h := Ideal.mem_span_singleton.mp (coordJ_le i (hx i))
          exact (pow_dvd_pow (X (F := F)) (Nat.le_of_not_gt hi)).trans h
      exact Submodule.mem_sup.mpr ⟨y, hy, x - y, hd, by abel⟩
    · exact sup_le_sup_right (cut_le n) _
  rw [heq]
  apply Submodule.FG.sup
  · exact Submodule.fg_span (Set.finite_range _)
  · rw [I, Ideal.span_singleton_pow]
    exact Submodule.fg_span_singleton _

private lemma coherentOfSurjective {N : Type v} [AddCommGroup N] [Module (A F) N]
    (q : A F →ₗ[A F] N) (hq : Function.Surjective q) (hk : (LinearMap.ker q).FG) :
    CoherentModule (A F) N := by
  refine ⟨Module.Finite.of_surjective q hq, ?_⟩
  intro L hL
  let P := L.comap q
  have hkerP : LinearMap.ker q ≤ P := by
    intro x hx
    change q x ∈ L
    rw [LinearMap.mem_ker.mp hx]
    exact L.zero_mem
  have hP : P.FG := by
    apply Submodule.fg_of_fg_map_of_fg_inf_ker q
    · rwa [Submodule.map_comap_eq_of_surjective hq]
    · rwa [inf_eq_right.mpr hkerP]
  let : Module.FinitePresentation (A F) P := productCoherent.2 P hP
  let f : P →ₗ[A F] L := (q.comp P.subtype).codRestrict L (fun x => x.property)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := hq (x : N)
    have hyP : y ∈ P := by
      change q y ∈ L
      rw [hy]
      exact x.property
    exact ⟨⟨y, hyP⟩, Subtype.ext hy⟩
  apply Module.finitePresentation_of_surjective f hf
  apply Submodule.fg_of_fg_map_injective P.subtype Subtype.val_injective
  have hker : LinearMap.ker f = Submodule.comap P.subtype (LinearMap.ker q) := by
    ext x
    change f x = 0 ↔ q (x : A F) = 0
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rwa [hker, Submodule.map_comap_subtype, inf_eq_right.mpr hkerP]

private def residue : (R F) →+* F := Polynomial.constantCoeff.comp PowerSeries.constantCoeff

private def boundary (n : ℕ) : (R F) →+ (Fin (n + 1) → F) where
  toFun f i := (PowerSeries.coeff (n + i.val) f).coeff (n - i.val)
  map_zero' := by funext i; simp
  map_add' f g := by funext i; simp

private lemma boundary_mono (n : ℕ) (c : (R F)) (i j : Fin (n + 1)) :
    (boundary (F := F)) n (c * (mono (F := F)) n j) i = if i = j then (residue (F := F)) c else 0 := by
  classical
  by_cases hij : j.val ≤ i.val
  · have hshift : n + i.val = i.val - j.val + (n + j.val) := by omega
    change (PowerSeries.coeff (n + i.val)
      (c * (PowerSeries.C (Polynomial.X ^ (n - j.val)) * (X (F := F)) ^ (n + j.val)))).coeff
        (n - i.val) = _
    rw [hshift, ← mul_assoc, PowerSeries.coeff_mul_X_pow, mul_comm c,
      PowerSeries.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    by_cases he : i = j
    · subst j
      simp [residue]
    · have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
      have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
      have hlt : ¬ n - j.val ≤ n - i.val := by omega
      simp [hlt, he]
  · have hne : i ≠ j := fun h => hij (h ▸ le_rfl)
    rw [if_neg hne]
    change (PowerSeries.coeff (n + i.val) (c * (mono (F := F)) n j)).coeff (n - i.val) = 0
    have hdiv : (X (F := F)) ^ (n + j.val) ∣ c * (mono (F := F)) n j := by
      refine ⟨c * PowerSeries.C (Polynomial.X ^ (n - j.val)), ?_⟩
      simp only [mono]
      ac_rfl
    rw [PowerSeries.X_pow_dvd_iff.mp hdiv _ (by omega), Polynomial.coeff_zero]

private lemma boundary_mul (n : ℕ) (r f : (R F)) (hf : f ∈ (coordJ (F := F)) n) :
    (boundary (F := F)) n (r * f) = (residue (F := F)) r • (boundary (F := F)) n f := by
  classical
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  rw [← hc, Finset.mul_sum, map_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc]
  funext i
  rw [Pi.smul_apply, boundary_mono, boundary_mono, map_mul]
  split <;> simp

private lemma generatorBound (n m : ℕ) (w : Fin m → (R F))
    (hw : Ideal.span (Set.range w) = (coordJ (F := F)) n) : n + 1 ≤ m := by
  classical
  have wmem (j : Fin m) : w j ∈ (coordJ (F := F)) n :=
    hw ▸ Ideal.subset_span (Set.mem_range_self j)
  let b := Pi.basisFun F (Fin (n + 1))
  have hspan : Submodule.span F (Set.range ((boundary (F := F)) n ∘ w)) = ⊤ := by
    rw [← top_le_iff, ← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hmono : (mono (F := F)) n i ∈ Ideal.span (Set.range w) := by
      rw [hw]
      exact Ideal.subset_span (Set.mem_range_self i)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmono
    have hboundary : (boundary (F := F)) n ((mono (F := F)) n i) = b i := by
      funext j
      rw [← one_mul ((mono (F := F)) n i), boundary_mono]
      simp [b, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    apply (Submodule.mem_span_range_iff_exists_fun F).mpr
    refine ⟨fun j => (residue (F := F)) (c j), ?_⟩
    rw [← hboundary, ← hc, map_sum]
    exact Finset.sum_congr rfl fun j _ => (boundary_mul n _ _ (wmem j)).symm
  have hbnd := finrank_range_le_card (R := F) ((boundary (F := F)) n ∘ w)
  change Module.finrank F (Submodule.span F (Set.range ((boundary (F := F)) n ∘ w))) ≤
    Fintype.card (Fin m) at hbnd
  rw [hspan, finrank_top, Module.finrank_pi] at hbnd
  simpa using hbnd

private lemma not_fgJ : ¬ (J (F := F)).FG := by
  intro h
  obtain ⟨m, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
  let e := Pi.evalRingHom (fun _ : ℕ => (R F)) m
  have he := congrArg (Ideal.map e) (show Ideal.span (Set.range w) = (J (F := F)) from hw)
  rw [Ideal.map_span, ← Set.range_comp] at he
  have hcoord : J.map e = (coordJ (F := F)) m := Ideal.map_evalRingHom_pi m
  rw [hcoord] at he
  have hbnd := generatorBound m m (fun j => w j m) he
  omega

private lemma memK (n : ℕ) (a : (A F)) :
    a ∈ (K (F := F)) n ↔ ∀ i, a i ∈ (coordJ (F := F)) i ⊔ Ideal.span ({(X (F := F)) ^ n} : Set (R F)) := by
  constructor
  · intro h i
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr
      ⟨b i, hb i, c i, Ideal.mem_span_singleton.mpr ((memIPow _ _).mp hc i), rfl⟩
  · intro h
    have hh (i : ℕ) := Submodule.mem_sup.mp (h i)
    choose b hb c hc heq using hh
    exact Submodule.mem_sup.mpr ⟨b, hb, c, (memIPow _ _).mpr
      (fun i => Ideal.mem_span_singleton.mp (hc i)), funext heq⟩

section

variable [Small.{v} (A F)]

private abbrev Level (n : ℕ) := Shrink.{v} (A F ⧸ K (F := F) n)

private def levelEquiv (n : ℕ) : Level.{u,v} (F := F) n ≃ₗ[A F] (A F ⧸ K (F := F) n) :=
  Shrink.linearEquiv (A F) _

private def levelQ (n : ℕ) : A F →ₗ[A F] Level.{u,v} (F := F) n :=
  (levelEquiv n).symm.toLinearMap.comp (K (F := F) n).mkQ

private lemma levelQ_surj (n : ℕ) : Function.Surjective (levelQ.{u,v} (F := F) n) :=
  (levelEquiv n).symm.surjective.comp (K (F := F) n).mkQ_surjective

private lemma ker_levelQ (n : ℕ) : LinearMap.ker (levelQ.{u,v} (F := F) n) = K (F := F) n := by
  ext x
  change (levelEquiv n).symm ((K (F := F) n).mkQ x) = 0 ↔ x ∈ K (F := F) n
  let e := (levelEquiv.{u,v} (F := F) n).symm
  have h (y : A F ⧸ K (F := F) n) : e y = 0 ↔ y = 0 := by
    rw [← e.map_zero, e.injective.eq_iff]
  exact (h _).trans (Submodule.Quotient.mk_eq_zero _)

private def stepMap (n : ℕ) : Level.{u,v} (F := F) (n + 1) →ₗ[A F] Level.{u,v} (F := F) n :=
  ((K (F := F) (n + 1)).liftQ (levelQ n) (by
    rw [ker_levelQ]
    exact K_antitone n.le_succ)).comp (levelEquiv (n + 1)).toLinearMap

private lemma stepMap_q (n : ℕ) (x : A F) :
    stepMap.{u,v} n (levelQ (n + 1) x) = levelQ n x := by
  simp only [stepMap, levelQ, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

private lemma stepMap_surj (n : ℕ) : Function.Surjective (stepMap.{u,v} (F := F) n) := by
  intro y
  obtain ⟨x, rfl⟩ := levelQ_surj n y
  exact ⟨levelQ (n + 1) x, stepMap_q n x⟩

private lemma ker_stepMap (n : ℕ) :
    LinearMap.ker (stepMap.{u,v} (F := F) n) = I (F := F) ^ n • ⊤ := by
  apply Submodule.comap_injective_of_surjective (levelQ_surj (n + 1))
  rw [← LinearMap.ker_comp]
  have hc : (stepMap.{u,v} (F := F) n).comp (levelQ (n + 1)) = levelQ n :=
    LinearMap.ext (stepMap_q n)
  rw [hc, Submodule.comap_smul_top_of_surjective _ _ (levelQ_surj (n + 1)),
    ker_levelQ, ker_levelQ, Ideal.smul_eq_mul, Ideal.mul_top]
  apply le_antisymm
  · exact sup_le (le_sup_left.trans le_sup_right) le_sup_left
  · exact sup_le le_sup_right (K_antitone n.le_succ)

private def tower : AdicSystem.{u,v} (I (F := F)) where
  level n := ModuleCat.of (A F) (Level.{u,v} (F := F) n)
  coherent n := coherentOfSurjective (levelQ n) (levelQ_surj n) (by
    rw [ker_levelQ]
    exact fgK n)
  annihilated n := by
    change (I (F := F) ^ n • ⊤ : Submodule (A F) (Level.{u,v} (F := F) n)) = ⊥
    apply Submodule.comap_injective_of_surjective (levelQ_surj n)
    rw [Submodule.comap_smul_top_of_surjective _ _ (levelQ_surj n)]
    change _ = LinearMap.ker (levelQ.{u,v} (F := F) n)
    rw [ker_levelQ, Ideal.smul_eq_mul, Ideal.mul_top]
    exact sup_eq_right.mpr (show I (F := F) ^ n ≤ K (F := F) n from le_sup_right)
  reduction n :=
    Submodule.quotEquivOfEq _ _ (ker_stepMap n).symm ≪≫ₗ
      LinearMap.quotKerEquivOfSurjective _ (stepMap_surj n)

private lemma tower_mk (n : ℕ) (x : A F) :
    (tower.{u,v} (F := F)).transition n (levelQ (n + 1) x) = levelQ n x := by
  change stepMap n (levelQ (n + 1) x) = levelQ n x
  exact stepMap_q n x

private def towerMap : A F →ₗ[A F] (tower.{u,v} (F := F)).inverseLimit where
  toFun x := ⟨fun n => levelQ n x, fun n => tower_mk n x⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (levelQ n) x y)
  map_smul' r x := Subtype.ext (funext fun n => map_smul (levelQ n) r x)

private lemma ker_towerMap : LinearMap.ker (towerMap.{u,v} (F := F)) = (J (F := F)) := by
  ext x
  constructor
  · intro hx i
    have h := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx)) (i + i)
    change levelQ.{u,v} (i + i) x = 0 at h
    have hx' : x ∈ LinearMap.ker (levelQ.{u,v} (i + i)) := h
    rw [ker_levelQ] at hx'
    exact K_eventual i _ le_rfl hx'
  · intro hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext n
    change x ∈ LinearMap.ker (levelQ.{u,v} n)
    rw [ker_levelQ]
    exact (le_sup_left : J (F := F) ≤ K (F := F) n) hx

private lemma surj_towerMap : Function.Surjective (towerMap.{u,v} (F := F)) := by
  intro y
  have hrep (n : ℕ) : ∃ a : (A F), levelQ.{u,v} n a = y.val n := levelQ_surj n _
  choose a ha using hrep
  have step (n : ℕ) : a (n + 1) - a n ∈ (K (F := F)) n := by
    rw [← ker_levelQ.{u,v} n, LinearMap.mem_ker, map_sub, sub_eq_zero, ← tower_mk, ha, ha]
    exact y.property n
  have compatible (m n : ℕ) (hmn : m ≤ n) : a n - a m ∈ (K (F := F)) m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have hstep := K_antitone hmn (step n)
      convert ((K (F := F)) m).add_mem hstep ih using 1
      abel
  let x : (A F) := fun i => a (i + i) i
  refine ⟨x, Subtype.ext (funext fun n => ?_)⟩
  change levelQ.{u,v} n x = y.val n
  rw [← ha, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_levelQ]
  apply (memK n _).mpr
  intro i
  let l := max (i + i) n
  have h₁ := ((coordJ (F := F)) i).neg_mem
    (K_eventual i (i + i) le_rfl (compatible (i + i) l (le_max_left _ _)))
  have h₂ := (memK n _).mp (compatible n l (le_max_right _ _)) i
  have h₁' : -(a l - a (i + i)) i ∈ (coordJ (F := F)) i ⊔ Ideal.span ({(X (F := F)) ^ n} : Set (R F)) :=
    Submodule.mem_sup_left h₁
  have hh := ((coordJ (F := F)) i ⊔ Ideal.span ({(X (F := F)) ^ n} : Set (R F))).add_mem h₁' h₂
  change a (i + i) i - a n i ∈ (coordJ (F := F)) i ⊔ Ideal.span ({(X (F := F)) ^ n} : Set (R F))
  convert hh using 1
  simp only [Pi.sub_apply, neg_sub]
  abel

private lemma tower_not_finitelyPresented :
    ¬ Module.FinitePresentation (A F) (tower.{u,v} (F := F)).inverseLimit := by
  intro h
  let := h
  have hfg := Module.FinitePresentation.fg_ker (towerMap.{u,v} (F := F)) surj_towerMap
  rw [ker_towerMap] at hfg
  exact not_fgJ hfg

end

private instance smallA : Small.{v} (A (ULift.{u} ℚ)) := by
  let code (a : A (ULift.{u} ℚ)) : ℕ → ℕ → ℕ → ℚ :=
    fun i n j => ((PowerSeries.coeff n (a i)).coeff j).down
  apply small_of_injective.{v} (f := code)
  intro a b h
  funext i
  apply PowerSeries.ext
  intro n
  apply Polynomial.ext
  intro j
  apply ULift.down_injective
  exact congrFun (congrFun (congrFun h i) n) j

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300306.main) := by
  intro h
  exact tower_not_finitelyPresented
    (h (A (ULift ℚ)) productCoherent I (Submodule.fg_span_singleton diagX) complete tower)
