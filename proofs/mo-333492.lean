import OMAStatements.S_mo_333492

namespace OMA.X_mo_333492

open OMA.S_mo_333492 MvPolynomial Set
open scoped BigOperators

theorem top_symmetric {n d : ℕ} {p : ShiftedPoly n} (hp : p.IsSymmetric) :
    (homogeneousComponent d p).IsSymmetric := by
  intro e
  rw [rename_homogeneousComponent, hp e]

theorem spec_symmetric {n : ℕ} (c : ℂ) {p : ShiftedPoly (n + 1)} (hp : p.IsSymmetric) :
    (specialize n c p).IsSymmetric := by
  intro e
  let lift : Equiv.Perm (Fin (n + 1)) :=
    finSuccEquivLast.trans (e.optionCongr.trans finSuccEquivLast.symm)
  have h : (rename e).comp (specialize n c) = (specialize n c).comp (rename lift) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [specialize, lift]
  change ((rename e).comp (specialize n c)) p = _
  rw [h, AlgHom.comp_apply, hp lift]

theorem spec_eval (n : ℕ) (c : ℂ) (p : ShiftedPoly (n + 1)) :
    specialize n c p =
      (optionEquivLeft ℂ (Fin n) (rename finSuccEquivLast p)).eval (C c) := by
  let f := (Polynomial.evalRingHom (C c : ShiftedPoly n)).comp
    ((optionEquivLeft ℂ (Fin n)).toRingHom.comp (rename finSuccEquivLast).toRingHom)
  change (specialize n c).toRingHom p = f p
  have h : (specialize n c).toRingHom = f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f, specialize, optionEquivLeft_C]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp [f, specialize, optionEquivLeft_X_none, optionEquivLeft_X_some]
  rw [h]

theorem coeff_term_degree {n : ℕ} (p : MvPolynomial (Option (Fin n)) ℂ) (c : ℂ) (i : ℕ) :
    ((optionEquivLeft ℂ (Fin n) p).coeff i * C c ^ i).totalDegree ≤ p.totalDegree := by
  have hc : (C c : ShiftedPoly n) ^ i = C (c ^ i) := by rw [map_pow]
  rw [hc]
  have hm : (((optionEquivLeft ℂ (Fin n) p).coeff i) * C (c ^ i)).totalDegree ≤
      ((optionEquivLeft ℂ (Fin n) p).coeff i).totalDegree := by
    simpa only [totalDegree_C, Nat.add_zero] using totalDegree_mul ((optionEquivLeft ℂ (Fin n) p).coeff i) (C (c ^ i) : ShiftedPoly n)
  exact hm.trans (totalDegree_coeff_optionEquivLeft_le ℂ (Fin n) p i)

theorem spec_degree {n d : ℕ} (c : ℂ) {p : ShiftedPoly (n + 1)} (hp : p.totalDegree ≤ d) :
    (specialize n c p).totalDegree ≤ d := by
  rw [spec_eval, Polynomial.eval_eq_sum, Polynomial.sum]
  apply (totalDegree_finsetSum _ _).trans
  rw [Finset.sup_le_iff]
  intro i _
  exact (coeff_term_degree _ c i).trans ((totalDegree_rename_le _ p).trans hp)

theorem option_top_spec {n d : ℕ} (c : ℂ) (p : MvPolynomial (Option (Fin n)) ℂ)
    (hp : p.totalDegree ≤ d) :
    homogeneousComponent d ((optionEquivLeft ℂ (Fin n) p).eval (C c)) =
      ((optionEquivLeft ℂ (Fin n) (homogeneousComponent d p))).coeff 0 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum, map_sum]
  calc
    _ = ∑ i ∈ (optionEquivLeft ℂ (Fin n) p).support,
        if i = 0 then homogeneousComponent d ((optionEquivLeft ℂ (Fin n) p).coeff 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases h : i = 0
      · subst i
        simp
      · rw [if_neg h]
        apply homogeneousComponent_eq_zero
        have hi' : i ≤ p.totalDegree := by
          exact ((Polynomial.le_natDegree_of_mem_supp i hi).trans_eq
            (natDegree_optionEquivLeft ℂ p)).trans (degreeOf_le_totalDegree p _)
        have hd := (totalDegree_coeff_optionEquivLeft_add_le ℂ (Fin n) p i hi').trans hp
        rw [← map_pow]
        have hm : (((optionEquivLeft ℂ (Fin n) p).coeff i) * C (c ^ i)).totalDegree ≤
            ((optionEquivLeft ℂ (Fin n) p).coeff i).totalDegree := by
          simpa only [totalDegree_C, Nat.add_zero] using totalDegree_mul ((optionEquivLeft ℂ (Fin n) p).coeff i) (C (c ^ i) : ShiftedPoly n)
        exact hm.trans_lt (by omega)
    _ = homogeneousComponent d ((optionEquivLeft ℂ (Fin n) p).coeff 0) := by
      by_cases h : 0 ∈ (optionEquivLeft ℂ (Fin n) p).support
      · simp [h]
      · have h0 := Polynomial.notMem_support_iff.mp h
        simp [h0]
    _ = _ := by
      ext1 a
      rw [coeff_homogeneousComponent, optionEquivLeft_coeff_coeff,
        optionEquivLeft_coeff_coeff, coeff_homogeneousComponent]
      have hdeg : (a.optionElim 0).degree = a.degree := by
        simp [Finsupp.degree_apply, Finsupp.optionElim]
      rw [hdeg]

theorem spec_top {n d : ℕ} (c : ℂ) {p : ShiftedPoly (n + 1)} (hp : p.totalDegree ≤ d) :
    homogeneousComponent d (specialize n c p) = specialize n 0 (homogeneousComponent d p) := by
  rw [spec_eval, spec_eval, map_zero, ← Polynomial.coeff_zero_eq_eval_zero, rename_homogeneousComponent]
  exact option_top_spec c _ ((totalDegree_rename_le _ p).trans hp)

theorem top_zero_iff {n d : ℕ} {p : ShiftedPoly n} (hp : p.totalDegree ≤ d) :
    homogeneousComponent d p = 0 ↔ p = 0 ∨ p.totalDegree < d := by
  constructor
  · intro h
    by_contra! hne
    have hdeg : p.totalDegree = d := le_antisymm hp hne.2
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup (s := p.support)
      (f := fun a => a.sum fun _ e => e) (support_nonempty.mpr hne.1)
    have had : a.degree = d := by
      change a.sum (fun _ e => e) = d
      exact he.symm.trans hdeg
    have hz := congrArg (coeff a) h
    rw [coeff_homogeneousComponent, if_pos had, coeff_zero] at hz
    exact (mem_support_iff.mp ha) hz
  · rintro (rfl | hlt)
    · exact map_zero _
    · exact homogeneousComponent_eq_zero d p hlt

theorem components_sum {n d : ℕ} (p : ShiftedPoly n) (hp : p.totalDegree ≤ d) :
    (∑ i ∈ Finset.range (d + 1), homogeneousComponent i p) = p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  symm
  exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun i _ hi =>
    homogeneousComponent_eq_zero i p (by simpa using hi)

theorem top_mul {n d e : ℕ} {p q : ShiftedPoly n} (hp : p.totalDegree ≤ d)
    (hq : q.totalDegree ≤ e) :
    homogeneousComponent (d + e) (p * q) = homogeneousComponent d p * homogeneousComponent e q := by
  conv_lhs =>
    rw [← components_sum p hp, ← components_sum q hq, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_range_succ_iff.mpr le_rfl)]
  · rw [Finset.sum_eq_single_of_mem e (Finset.mem_range_succ_iff.mpr le_rfl)]
    · exact homogeneousComponent_eq_self
        ((homogeneousComponent_isHomogeneous d p).mul (homogeneousComponent_isHomogeneous e q))
    · intro j hj hje
      have hje' : j < e := lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hj) hje
      rw [homogeneousComponent_of_mem
        ((homogeneousComponent_isHomogeneous d p).mul (homogeneousComponent_isHomogeneous j q)),
        if_neg (by omega)]
  · intro i hi hid
    have hid' : i < d := lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hi) hid
    apply Finset.sum_eq_zero
    intro j hj
    have hje : j ≤ e := Finset.mem_range_succ_iff.mp hj
    rw [homogeneousComponent_of_mem
      ((homogeneousComponent_isHomogeneous i p).mul (homogeneousComponent_isHomogeneous j q)),
      if_neg (by omega)]

section AffineTower

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]

/-- Iterated transition from level m down to level n. -/
def transition (f : ∀ n, V (n + 1) →ₗ[ℂ] V n) {n m : ℕ} (h : n ≤ m) :
    V m →ₗ[ℂ] V n :=
  Nat.leRecOn (C := fun k => V k →ₗ[ℂ] V n) h
    (fun {k} g => g.comp (f k)) LinearMap.id

theorem transition_self (f : ∀ n, V (n + 1) →ₗ[ℂ] V n) (n : ℕ) :
    transition f (le_refl n) = LinearMap.id :=
  Nat.leRecOn_self _

theorem transition_step (f : ∀ n, V (n + 1) →ₗ[ℂ] V n) {n m : ℕ}
    (h : n ≤ m) :
    transition f (h.trans (Nat.le_succ m)) = (transition f h).comp (f m) :=
  Nat.leRecOn_succ h _

theorem transition_comp (f : ∀ n, V (n + 1) →ₗ[ℂ] V n) {n m k : ℕ}
    (hnm : n ≤ m) (hmk : m ≤ k) :
    transition f (hnm.trans hmk) = (transition f hnm).comp (transition f hmk) := by
  induction k, hmk using Nat.le_induction with
  | base => rw [transition_self, LinearMap.comp_id]
  | succ k hmk ih =>
    rw [transition_step f (hnm.trans hmk), transition_step f hmk, ih, LinearMap.comp_assoc]

theorem affine_tower [∀ n, Module.Finite ℂ (V n)]
    (f : ∀ n, V (n + 1) →ₗ[ℂ] V n) (A : ∀ n, AffineSubspace ℂ (V n))
    (hn : ∀ n, (A n : Set (V n)).Nonempty)
    (hf : ∀ n, (A (n + 1)).map (f n).toAffineMap ≤ A n) :
    ∃ x : (n : ℕ) → V n, (∀ n, x n ∈ A n) ∧ ∀ n, f n (x (n + 1)) = x n := by
  classical
  let I (n m : ℕ) (h : n ≤ m) := (A m).map (transition f h).toAffineMap
  have hi (n : ℕ) : I n n le_rfl = A n := by
    dsimp only [I]
    rw [transition_self]
    ext x
    simp [AffineSubspace.mem_map]
  have hnonempty (n m : ℕ) (h : n ≤ m) : (I n m h : Set (V n)).Nonempty := by
    obtain ⟨x, hx⟩ := hn m
    exact ⟨_, AffineSubspace.mem_map_of_mem _ hx⟩
  have hmap (n m k : ℕ) (hnm : n ≤ m) (hmk : m ≤ k) :
      (I m k hmk).map (transition f hnm).toAffineMap = I n k (hnm.trans hmk) := by
    dsimp only [I]
    rw [AffineSubspace.map_map, transition_comp f hnm hmk]
    congr 1
  have hsub (n m : ℕ) (h : n ≤ m) : I n m h ≤ A n := by
    induction m, h using Nat.le_induction with
    | base => exact (hi n).le
    | succ m hnm ih =>
      rw [← hmap n m (m + 1) hnm (Nat.le_succ m)]
      refine (AffineSubspace.map_mono _ ?_).trans ih
      unfold I
      rw [transition_step f (le_refl m), transition_self, LinearMap.id_comp]
      exact hf m
  have hanti (n a b : ℕ) (hna : n ≤ a) (hab : a ≤ b) :
      I n b (hna.trans hab) ≤ I n a hna := by
    rw [← hmap n a b hna hab]
    exact AffineSubspace.map_mono _ (hsub a b hab)
  have hmin (n : ℕ) : ∃ (m : ℕ) (hnm : n ≤ m),
      ∀ (k : ℕ) (hnk : n ≤ k), Module.finrank ℂ (I n m hnm).direction ≤
        Module.finrank ℂ (I n k hnk).direction := by
    let P (r : ℕ) := ∃ (k : ℕ) (hnk : n ≤ k), Module.finrank ℂ (I n k hnk).direction = r
    have hex : ∃ r, P r := ⟨_, n, le_rfl, rfl⟩
    obtain ⟨m, hnm, hm⟩ := Nat.find_spec hex
    exact ⟨m, hnm, fun k hnk => hm ▸ Nat.find_min' hex ⟨k, hnk, rfl⟩⟩
  choose N hN hminimal using hmin
  let B (n : ℕ) := I n (N n) (hN n)
  have hstable (n k : ℕ) (hk : N n ≤ k) : I n k ((hN n).trans hk) = B n := by
    have hle := hanti n (N n) k (hN n) hk
    apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ (hnonempty _ _ _) hle
    have hdir := AffineSubspace.direction_le hle
    exact Submodule.eq_of_le_of_finrank_eq hdir (le_antisymm (Submodule.finrank_mono hdir)
      (hminimal n k ((hN n).trans hk)))
  have honto (n : ℕ) : (B (n + 1)).map (f n).toAffineMap = B n := by
    let k := max (N n) (N (n + 1))
    have hkn : N n ≤ k := le_max_left _ _
    have hks : N (n + 1) ≤ k := le_max_right _ _
    have hnk : n + 1 ≤ k := (hN (n + 1)).trans hks
    rw [← hstable (n + 1) k hks, ← hstable n k hkn]
    have h := hmap n (n + 1) k (Nat.le_succ n) hnk
    rw [transition_step f (le_refl n), transition_self, LinearMap.id_comp] at h
    exact h
  have hlift (n : ℕ) (x : B n) : ∃ y : B (n + 1), f n y = x := by
    have hx : (x : V n) ∈ (B (n + 1)).map (f n).toAffineMap := by rw [honto n]; exact x.property
    obtain ⟨y, hy, hxy⟩ := AffineSubspace.mem_map.mp hx
    exact ⟨⟨y, hy⟩, hxy⟩
  let x : ∀ n, B n := Nat.rec
    ⟨(hnonempty 0 (N 0) (hN 0)).choose, (hnonempty 0 (N 0) (hN 0)).choose_spec⟩ (fun n y => (hlift n y).choose)
  refine ⟨fun n => (x n).val, ?_, ?_⟩
  · intro n
    exact hsub n (N n) (hN n) (x n).property
  · intro n
    change f n ((hlift n (x n)).choose.val) = (x n).val
    exact (hlift n (x n)).choose_spec

end AffineTower

noncomputable abbrev Bounded (d n : ℕ) := restrictTotalDegree (Fin n) ℂ d

set_option maxHeartbeats 600000 in
noncomputable def boundedSpecialize (d n : ℕ) : Bounded d (n + 1) →ₗ[ℂ] Bounded d n :=
  ((specialize n (-(n + 1 : ℂ))).toLinearMap.comp (restrictTotalDegree (Fin (n + 1)) ℂ d).subtype)
    |>.codRestrict _ (fun p => (mem_restrictTotalDegree _ _ _).2
      (spec_degree _ ((mem_restrictTotalDegree _ _ _).1 p.property)))

noncomputable def liftFiber (d n : ℕ) (q : ShiftedPoly n) : AffineSubspace ℂ (Bounded d n) :=
  ((symmetricSubalgebra (Fin n) ℂ).toSubmodule.comap
    (restrictTotalDegree (Fin n) ℂ d).subtype).toAffineSubspace ⊓
  (affineSpan ℂ ({q} : Set (ShiftedPoly n))).comap
    ((homogeneousComponent d).comp (restrictTotalDegree (Fin n) ℂ d).subtype).toAffineMap

theorem mem_liftFiber {d n : ℕ} {q : ShiftedPoly n} {p : Bounded d n} :
    p ∈ liftFiber d n q ↔ (p : ShiftedPoly n).IsSymmetric ∧ homogeneousComponent d (p : ShiftedPoly n) = q := by
  simp [liftFiber, AffineSubspace.mem_inf_iff, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton,
    Submodule.mem_toAffineSubspace, mem_symmetricSubalgebra]

theorem lift_graded (d : ℕ) (q : (n : ℕ) → ShiftedPoly n) (hq : Graded d q) :
    ∃ p, Filtered d p ∧ leading d p = q := by
  have hnonempty (n : ℕ) : (liftFiber d n (q n) : Set (Bounded d n)).Nonempty := by
    let x : Bounded d n := ⟨q n, (mem_restrictTotalDegree _ _ _).2 (hq.1 n).2.totalDegree_le⟩
    exact ⟨x, mem_liftFiber.mpr ⟨(hq.1 n).1, homogeneousComponent_eq_self (hq.1 n).2⟩⟩
  have hcompat (n : ℕ) :
      (liftFiber d (n + 1) (q (n + 1))).map (boundedSpecialize d n).toAffineMap ≤
        liftFiber d n (q n) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := AffineSubspace.mem_map.mp hx
    obtain ⟨hs, hq'⟩ := mem_liftFiber.mp hp
    refine mem_liftFiber.mpr ⟨spec_symmetric _ hs, ?_⟩
    change homogeneousComponent d (specialize n _ (p : ShiftedPoly (n + 1))) = q n
    rw [spec_top _ ((mem_restrictTotalDegree _ _ _).1 p.property), hq', hq.2 n]
  obtain ⟨x, hx, hstep⟩ := affine_tower (boundedSpecialize d) (fun n => liftFiber d n (q n))
    hnonempty hcompat
  refine ⟨fun n => x n, ⟨fun n => ⟨(mem_liftFiber.mp (hx n)).1,
    (mem_restrictTotalDegree _ _ _).1 (x n).property⟩, fun n => ?_⟩, funext fun n => ?_⟩
  · exact congrArg Subtype.val (hstep n)
  · exact (mem_liftFiber.mp (hx n)).2

end OMA.X_mo_333492

open OMA.S_mo_333492 OMA.X_mo_333492 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_333492.main := by
  refine ⟨?_, lift_graded, ?_, ?_⟩
  · intro d p hp
    refine ⟨fun n => ⟨top_symmetric (hp.1 n).1, homogeneousComponent_isHomogeneous _ _⟩,
      fun n => ?_⟩
    rw [leading, ← spec_top _ (hp.1 (n + 1)).2, hp.2 n, leading]
  · intro d p q hp hq
    have h (n : ℕ) : (p n - q n).totalDegree ≤ d :=
      (totalDegree_sub _ _).trans (max_le (hp.1 n).2 (hq.1 n).2)
    rw [funext_iff]
    refine forall_congr' fun n => ?_
    simpa [leading, map_sub, sub_eq_zero] using (top_zero_iff (h n))
  · intro d e p q hp hq
    exact funext fun n => top_mul (hp.1 n).2 (hq.1 n).2
