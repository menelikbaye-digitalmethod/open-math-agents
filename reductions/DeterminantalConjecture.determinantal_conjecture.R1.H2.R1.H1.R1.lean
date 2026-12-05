import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1

/-!
# Four-dimensional support after eliminating the three left eigenvalues

After erasing one row, normalize two left eigenvalues to zero and one. The
remaining left spectral parameter enters affinely. The simultaneous slope and intercept lie in a finite
four-real-dimensional polytope if its relative facet tests hold. The
upper-envelope and facet lemmas below are from desenyon's first
reduction `DeterminantalConjecture.determinantal_conjecture.R1`.
-/
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1

private theorem orient_direction {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : ι → E →ₗ[ℝ] ℝ) (s : ι) (A : Set ι)
    (hinf : ∀ u, ∃ j, 0 ≤ l j u) (u : E)
    (hflat : ∀ i ∈ A, l i u = l s u) (j : ι) (hj : l j u ≠ l s u) :
    ∃ v, (∀ i ∈ A, l i v = l s v) ∧ l s v ≤ 0 ∧ ∃ i, l s v < l i v := by
  have hn : ∀ i ∈ A, l i (-u) = l s (-u) := by simpa using hflat
  rcases lt_trichotomy (l s u) 0 with hs | hs | hs
  · obtain ⟨i, hi⟩ := hinf u
    exact ⟨u, hflat, hs.le, i, hs.trans_le hi⟩
  · rcases lt_or_gt_of_ne hj with hj | hj
    · exact ⟨-u, hn, by simp [hs], j, by simpa using hj⟩
    · exact ⟨u, hflat, hs.le, j, hj⟩
  · obtain ⟨i, hi⟩ := hinf (-u)
    have hs' : l s (-u) < 0 := by simpa using hs
    exact ⟨-u, hn, hs'.le, i, hs'.trans_le hi⟩

private theorem upper_envelope_test {ι E : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup E] [Module ℝ E] (l : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hinf : ∀ u, ∃ j, 0 ≤ l j u)
    (hface : ∀ z s, (∀ i, l i z + c i ≤ l s z + c s) →
      (∀ u, (∀ i, l i z + c i = l s z + c s → l i u = l s u) →
        ∀ i, l i u = l s u) → 0 ≤ l s z + c s)
    (x : E) : ∃ i, 0 ≤ l i x + c i := by
  classical
  by_contra! hbad
  let F (z : E) (i : ι) := l i z + c i
  obtain ⟨s, -, hs⟩ := Finset.univ.exists_max_image (F x) Finset.univ_nonempty
  let A (z : E) := Finset.univ.filter (fun i => F z i = F z s)
  have memA (z : E) (i : ι) : i ∈ A z ↔ F z i = F z s := by simp [A]
  let S : Set (Finset ι) := {T | ∃ z, F z s < 0 ∧ (∀ i, F z i ≤ F z s) ∧ T = A z}
  have hS : S.Nonempty := ⟨A x, x, hbad s, fun i => hs i (Finset.mem_univ _), rfl⟩
  obtain ⟨T, hT, hmax⟩ := S.toFinite.exists_maximal hS
  obtain ⟨z, hz, hzmax, rfl⟩ := hT
  apply hz.not_ge
  apply hface z s hzmax
  intro u hu j
  by_contra hj
  obtain ⟨v, hv, hsv, i₀, hi₀⟩ := orient_direction l s (↑(A z)) hinf u
    (fun i hi => hu i ((memA z i).mp hi)) j hj
  let inc := Finset.univ.filter (fun i => l s v < l i v)
  have memInc (i : ι) : i ∈ inc ↔ l s v < l i v := by simp [inc]
  let cross (i : ι) := (F z s - F z i) / (l i v - l s v)
  obtain ⟨k, hk, hmin⟩ := inc.exists_min_image cross ⟨i₀, (memInc _).2 hi₀⟩
  have hk' := (memInc _).1 hk
  have hkn : k ∉ A z := fun h => hk'.ne (hv k h).symm
  have ht : 0 < cross k := div_pos
    (sub_pos.mpr (lt_of_le_of_ne (hzmax k) (fun h => hkn ((memA z k).2 h))))
    (sub_pos.mpr hk')
  let y := z + (cross k) • v
  have hy (i : ι) : F y i = F z i + cross k * l i v := by
    simp only [F, y, map_add, map_smul, smul_eq_mul]
    ring
  have hymax (i : ι) : F y i ≤ F y s := by
    rw [hy, hy]
    by_cases hi : i ∈ inc
    · have h := (le_div_iff₀ (sub_pos.mpr ((memInc _).1 hi))).mp (hmin i hi)
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left (le_of_not_gt (fun h => hi ((memInc _).2 h))) ht.le
      linarith only [h, hzmax i]
  have hsub : A z ⊆ A y := by
    intro i hi
    exact (memA y i).2 (by rw [hy, hy, (memA z i).1 hi, hv i hi])
  have hyneg : F y s < 0 := by
    rw [hy]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le hsv, hz]
  have hknew : k ∈ A y := by
    apply (memA y k).2
    rw [hy, hy]
    have he := div_mul_cancel₀ (F z s - F z k) (sub_ne_zero.mpr hk'.ne')
    change cross k * (l k v - l s v) = _ at he
    linarith only [he]
  exact hkn ((hmax (show A y ∈ S from ⟨y, hyneg, hymax, rfl⟩) hsub) hknew)

private theorem lifted_facet_test {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℂ × ℂ) (x : ℂ × ℂ)
    (test : ∀ (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : ι),
      (∀ i, f (v i) ≤ f (v s)) →
      (∀ g : (ℂ × ℂ) →ₗ[ℝ] ℝ,
        (∀ i, f (v i) = f (v s) → g (v i) = g (v s)) →
        ∃ r : ℝ, ∀ i, g (v i) - g (v s) = r * (f (v i) - f (v s))) →
      f x ≤ f (v s)) : x ∈ convexHull ℝ (Set.range v) := by
  classical
  by_contra hx
  obtain ⟨f₀, t, ht, hx'⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((Set.finite_range v).isCompact_convexHull ℝ).isClosed hx
  let F := f₀.toLinearMap
  have bad (i : ι) : F (v i) < F x :=
    (ht _ (subset_convexHull ℝ _ ⟨i, rfl⟩)).trans hx'
  let b : ι := Classical.arbitrary ι
  let d := x - v b
  let N : Submodule ℝ ((ℂ × ℂ) →ₗ[ℝ] ℝ) :=
    { carrier := {g | g d = 0}
      zero_mem' := rfl
      add_mem' := fun h₁ h₂ => by simp_all
      smul_mem' := fun r h => by simp_all }
  let l (i : ι) : N →ₗ[ℝ] ℝ :=
    { toFun := fun h => h.val (v i - x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let c (i : ι) := F (v i - x)
  have infBound (u : N) : ∃ i, 0 ≤ l i u := by
    refine ⟨b, ?_⟩
    have h : u.val (x - v b) = 0 := u.property
    change 0 ≤ u.val (v b - x)
    simp only [map_sub] at h ⊢
    linarith
  have contact (z : N) (s : ι) (hs : ∀ i, l i z + c i ≤ l s z + c s)
      (span : ∀ u : N, (∀ i, l i z + c i = l s z + c s → l i u = l s u) →
        ∀ i, l i u = l s u) : 0 ≤ l s z + c s := by
    let f := F + z.val
    have ev (i : ι) : l i z + c i = f (v i) - f x := by
      change z.val (v i - x) + F (v i - x) = _ - _
      simp only [f, map_sub, LinearMap.add_apply]
      ring
    have maxv (i : ι) : f (v i) ≤ f (v s) := by simpa only [ev, sub_le_sub_iff_right] using hs i
    have fd : f d ≠ 0 := by
      have hz : z.val d = 0 := z.property
      change F d + z.val d ≠ 0
      rw [hz, add_zero]
      exact (show 0 < F (x - v b) by rw [map_sub]; exact sub_pos.mpr (bad b)).ne'
    rw [ev, sub_nonneg]
    apply test f s maxv
    intro g hg
    let r := g d / f d
    let h := g - r • f
    have hd : h d = 0 := by
      simp only [h, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, r]
      rw [div_mul_cancel₀ _ fd, sub_self]
    let u : N := ⟨h, hd⟩
    have flat (i : ι) (hi : l i z + c i = l s z + c s) : l i u = l s u := by
      have he : f (v i) = f (v s) := by simpa only [ev, sub_left_inj] using hi
      change h (v i - x) = h (v s - x)
      simp only [map_sub, h, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, he, hg i he]
    refine ⟨r, fun i => ?_⟩
    have hi : h (v i - x) = h (v s - x) := span u flat i
    simp only [map_sub, h, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hi
    linarith only [hi]
  obtain ⟨i, hi⟩ := upper_envelope_test l c infBound contact (0 : N)
  simp only [map_zero, zero_add, c, map_sub, sub_nonneg] at hi
  exact (bad i).not_ge hi

private theorem triple_support {ι : Type} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (B C D : ι → ℂ)
    (h : ∀ u v : ℂ, u ≠ v → ∀ t : ℂ, ∃ s : ι,
      (∑ τ, w τ * ((u + B τ) * (v + C τ) * (t + D τ)).re) ≤
        ((u + B s) * (v + C s) * (t + D s)).re)
    (u v t : ℂ) : ∃ s : ι,
      (∑ τ, w τ * ((u + B τ) * (v + C τ) * (t + D τ)).re) ≤
        ((u + B s) * (v + C s) * (t + D s)).re := by
  let f (τ : ι) (y : ℂ) := ((u + B τ) * (y + C τ) * (t + D τ)).re
  let good := ⋃ s : ι, { y : ℂ | ∑ τ, w τ * f τ y ≤ f s y }
  have hc : IsClosed good := isClosed_iUnion_of_finite (fun s => isClosed_le
    (continuous_finsetSum _ (fun τ _ => continuous_const.mul (by dsimp [f]; fun_prop)))
    (by dsimp [f]; fun_prop))
  have hd : Dense ({u}ᶜ : Set ℂ) := (Set.countable_singleton u).dense_compl ℝ
  have hs : ({u}ᶜ : Set ℂ) ⊆ good := by
    intro y hy
    obtain ⟨s,hsy⟩ := h u y (Ne.symm hy) t
    exact Set.mem_iUnion.mpr ⟨s,hsy⟩
  exact Set.mem_iUnion.mp (closure_minimal hs hc (hd v))

/-- At most three projected two-row vertices suffice for the signed barycenter. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
    ∀ (U : unitary (Matrix n n ℂ)) (i j : n), i ≠ j → ∀ c : n → ℂ,
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det).re
    let P (σ : Equiv.Perm n) := c (σ i) * (1 + c (σ j))
    ∃ T : Finset ℂ, T.card ≤ 3 ∧ (T : Set ℂ) ⊆ Set.range P ∧
      (∑ σ, w σ • P σ) ∈ convexHull ℝ (T : Set ℂ)

/-- Only the relative facets of the lifted 24 points on four right spectral
nodes need testing. Vertical facets and gaps supported on nonnegative masses
are accounted for separately. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
    ∀ U : unitary (Matrix n n ℂ), ∃ k i j l : n,
    Finset.univ.erase k = {i,j,l} ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    ∀ (c : n → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Equiv.Perm n),
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det).re
    let V (σ : Equiv.Perm n) : ℂ × ℂ :=
      let P := c (σ i) * (1 + c (σ j))
      (P, P * c (σ l))
    (∃ q : ℂ, f (0,q) ≠ 0) → (∀ τ, f (V τ) ≤ f (V s)) →
    (∀ g : (ℂ × ℂ) →ₗ[ℝ] ℝ,
      (∀ τ, f (V τ) = f (V s) → g (V τ) = g (V s)) →
      ∃ r : ℝ, ∀ τ, g (V τ) - g (V s) = r * (f (V τ) - f (V s))) →
    (∃ τ, w τ < 0 ∧ f (V τ) < f (V s)) → (∑ τ, w τ * f (V τ)) ≤ f (V s)

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1 := by
  classical
  intro base face n _ _ hn U
  obtain ⟨k,i,j,l, hrows,hij,hil,hjl,hface⟩ := face n hn U
  refine ⟨k, ?_⟩
  intro w a b
  have ht := triple_support w (fun σ => b (σ i)) (fun σ => b (σ j)) (fun σ => b (σ l))
    (fun u v huv t => by
      let d := v - u
      have hd : d ≠ 0 := sub_ne_zero.mpr huv.symm
      let c (r : n) := (u + b r) / d
      let P (σ : Equiv.Perm n) := c (σ i) * (1 + c (σ j))
      let Q (σ : Equiv.Perm n) := P σ * c (σ l)
      let z := d ^ 2 * (t - u)
      let h := d ^ 3
      have hpoly (σ : Equiv.Perm n) :
          (u + b (σ i)) * (v + b (σ j)) * (t + b (σ l)) = z * P σ + h * Q σ := by
        dsimp [z,h,Q,P,c]; field_simp [hd]; dsimp [d]; ring
      obtain ⟨T, _, hT, hin⟩ := base n hn U i j hij c
      let V (τ : Equiv.Perm n) : ℂ × ℂ := (P τ,Q τ)
      have hw : (∑ τ, w τ) = 1 :=
        OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
      have hv : (∑ τ, w τ • V τ) ∈ convexHull ℝ (Set.range V) := by
        apply lifted_facet_test
        intro f s hmax hspan
        simp only [map_sum, map_smul, smul_eq_mul]
        by_cases hver : ∃ q : ℂ, f (0,q) ≠ 0
        · by_cases hnneg : ∃ τ, w τ < 0 ∧ f (V τ) < f (V s)
          · exact hface c f s hver hmax hspan hnneg
          · have hgap (τ) : 0 ≤ w τ * (f (V s) - f (V τ)) := by
              by_cases ht : w τ < 0
              · have he := le_antisymm (hmax τ) (le_of_not_gt (fun hh => hnneg ⟨τ,ht,hh⟩))
                simp [he]
              · exact mul_nonneg (le_of_not_gt ht) (sub_nonneg.mpr (hmax τ))
            have hsum := Finset.sum_nonneg (s := Finset.univ) (fun τ _ => hgap τ)
            simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul,
              sub_nonneg] using hsum
        · let g := f.comp (LinearMap.inl ℝ ℂ ℂ)
          have fg (τ) : f (V τ) = g (P τ) := by
            have he : V τ = (P τ,0) + (0,Q τ) := by simp [V]
            have hq : f (0,Q τ) = 0 := not_not.mp (fun hh => hver ⟨Q τ,hh⟩)
            rw [he,map_add,hq,add_zero]; rfl
          have hsub : (T : Set ℂ) ⊆ {x | g x ≤ g (P s)} := by
            intro x hx
            obtain ⟨τ,rfl⟩ := hT hx
            change g (P τ) ≤ g (P s)
            simpa only [fg] using hmax τ
          have hb : g (∑ τ, w τ • P τ) ≤ g (P s) :=
            convexHull_min hsub (convex_halfSpace_le g.isLinear _) hin
          simpa only [fg,map_sum,map_smul,smul_eq_mul] using hb
      let L : (ℂ × ℂ) →ₗ[ℝ] ℝ := Complex.reLm.comp
        (((LinearMap.mulLeft ℝ z).comp (LinearMap.fst ℝ ℂ ℂ)) +
         ((LinearMap.mulLeft ℝ h).comp (LinearMap.snd ℝ ℂ ℂ)))
      obtain ⟨s,_,hm⟩ := Finset.univ.exists_max_image (fun τ => L (V τ)) Finset.univ_nonempty
      have hsub : Set.range V ⊆ {x | L x ≤ L (V s)} := by
        rintro _ ⟨τ,rfl⟩; exact hm τ (Finset.mem_univ _)
      have hb : L (∑ τ, w τ • V τ) ≤ L (V s) :=
        convexHull_min hsub (convex_halfSpace_le L.isLinear _) hv
      have he (τ) : L (V τ) = (z * P τ + h * Q τ).re := rfl
      simp only [map_sum,map_smul,smul_eq_mul] at hb
      exact ⟨s, by simpa only [hpoly,he] using hb⟩) (a i) (a j) (a l)
  obtain ⟨s,hs⟩ := ht
  refine ⟨s, ?_⟩
  simpa only [hrows, Finset.prod_insert (by simp [hij,hil] : i ∉ ({j,l} : Finset n)),
    Finset.prod_insert (by simp [hjl] : j ∉ ({l} : Finset n)), Finset.prod_singleton,
    ← mul_assoc, Complex.re_sum, Complex.smul_re, smul_eq_mul] using hs

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1
