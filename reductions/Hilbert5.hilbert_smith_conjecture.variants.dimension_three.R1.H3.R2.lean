import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1
import Mathlib

/-!
# Second reduction of the p-adic obstruction in three dimensions: Newman's theorem

The first reduction of this step (R1, by @AlfredMelson, following section 4.1 of J. Pardon,
The Hilbert-Smith conjecture for three-manifolds, J. Amer. Math. Soc. 26 (2013), arXiv:1112.2324)
has the hypotheses: a local-to-global assertion for p-adic actions, and Pardon's local Euclidean
problem. Here the local-to-global assertion is replaced by the classical theorem it rests on.

* H1 (Newman's theorem, prime period, Euclidean domains): a homeomorphism of prime period of a
  connected open subset of Euclidean 3-space that fixes a nonempty open set pointwise is the
  identity. M. H. A. Newman, A theorem on periodic transformations of spaces, Quart. J. Math. 2
  (1931) 1-8; G. Bredon, Introduction to Compact Transformation Groups, Chapter III, section 9.
* H2 (Pardon's local Euclidean problem): identical to the hypothesis H2 of R1.

Proved here, beyond the R1 argument (whose lemmas and main proof are reproduced, credit
@AlfredMelson): newman_of_domains (localization of Newman's theorem from 3-manifolds to open
subsets of 3-space, at a boundary point of the interior of the fixed set), key and
local_to_global (the local-to-global assertion from Newman's theorem, descending one prime at a
time on a connected invariant union of translates).
-/

open Set Filter Topology Metric

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2


private theorem powers_in_nhds {p : ℕ} [Fact p.Prime] {s : Set ℤ_[p]} (hs : s ∈ 𝓝 0) :
    ∃ k : ℕ, ∀ z : ℤ_[p],(p:ℤ_[p])^k*z ∈ s := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt (p:=p) he
  refine ⟨k,fun z => sub ?_⟩
  rw [Metric.mem_ball,dist_zero_right,norm_mul,PadicInt.norm_p_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one z)) hk

private theorem open_kernel {p : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    [T2Space X] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    (h : ¬ FaithfulVAdd ℤ_[p] X) :
    ∃ k : ℕ, ∀ z : ℤ_[p], ∀ x : X, ((p:ℤ_[p])^k*z) +ᵥ x=x := by
  obtain ⟨a,b,hab,he⟩ : ∃ a b : ℤ_[p], a ≠ b ∧ ∀ x : X, a +ᵥ x=b +ᵥ x := by
    by_contra! contra
    exact h ⟨fun {a b} he => by
      by_contra hn
      obtain ⟨x,hx⟩ := contra a b hn
      exact hx (he x)⟩
  let w := a-b
  have hw : w ≠ 0 := sub_ne_zero.mpr hab
  have fix (x : X) : w +ᵥ x=x := by
    dsimp [w]
    rw [sub_eq_add_neg,add_vadd,he,← add_vadd,add_neg_cancel,zero_vadd]
  have mult (r : ℤ_[p]) (x : X) : (r*w) +ᵥ x=x := by
    refine DenseRange.induction_on (PadicInt.denseRange_natCast (p:=p)) (p:=fun r => (r*w) +ᵥ x=x) r ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · intro n; induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,add_vadd,fix,ih]
  refine ⟨w.valuation,fun z x => ?_⟩
  let u := PadicInt.unitCoeff hw
  have hw' : w=(u:ℤ_[p])*(p:ℤ_[p])^w.valuation := PadicInt.unitCoeff_spec hw
  have e : (z*(↑u⁻¹:ℤ_[p]))*w=(p:ℤ_[p])^w.valuation*z := by
    calc
      _ = z * (((↑u⁻¹:ℤ_[p])*(u:ℤ_[p]))*(p:ℤ_[p])^w.valuation) := by
        calc
          _ = (z*↑u⁻¹)*((u:ℤ_[p])*(p:ℤ_[p])^w.valuation) := congrArg ((z*↑u⁻¹) * ·) hw'
          _ = _ := by ring
      _ = _ := by simp [mul_comm]
  rw [← e]; exact mult _ _

private theorem uniform_chart {p : ℕ} [Fact p.Prime] {X E : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    (e : OpenPartialHomeomorph X E) (K : Set X) (hc : IsCompact K)
    (sub : K ⊆ e.source) {ε : ℝ} (hp : 0 < ε) :
    ∃ k : ℕ, ∀ z : ℤ_[p], ∀ y ∈ K,
      ((p:ℤ_[p])^k*z) +ᵥ y ∈ e.source ∧ dist (e (((p:ℤ_[p])^k*z) +ᵥ y)) (e y)<ε := by
  let W : Set (ℤ_[p] × X) := {t | t.2 ∈ e.source ∧ t.1 +ᵥ t.2 ∈ e.source ∧
    dist (e (t.1 +ᵥ t.2)) (e t.2)<ε}
  have op : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ⟨h1,h2,h3⟩
    have c1 := (e.continuousAt h1).comp (continuous_snd.continuousAt (x:=t))
    have c2 := (e.continuousAt h2).comp (f:=fun s : ℤ_[p] × X => s.1 +ᵥ s.2) (continuous_vadd.continuousAt (x:=t))
    exact inter_mem (continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h1))
      (inter_mem (continuous_vadd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h2))
        ((c2.dist c1) (Iio_mem_nhds h3)))
  have subset : ({0}:Set ℤ_[p]) ×ˢ K ⊆ W := by
    rintro ⟨g,y⟩ ⟨hg,hy⟩
    obtain rfl : g=0 := hg
    exact ⟨sub hy,by simpa using sub hy,by simpa using hp⟩
  obtain ⟨N,T,hN,_,hn,ht,hnt⟩ := generalized_tube_lemma isCompact_singleton hc op subset
  obtain ⟨k,hk⟩ := powers_in_nhds (hN.mem_nhds (hn rfl))
  exact ⟨k,fun z y hy => (@hnt ((p:ℤ_[p])^k*z,y) ⟨hk z,ht hy⟩).2⟩

private theorem chart_ball {p : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) (x : X) (hx : x ∈ e.source) :
    ∃ r : ℝ, 0 < r ∧ ∃ k : ℕ, ∃ V : Set X,
      IsOpen V ∧ IsConnected V ∧ x ∈ V ∧ V ⊆ e.source ∧
      ball (e x) r ⊆ e '' V ∧ e '' V ⊆ ball (e x) (r+r/1024) ∧
      ∀ z : ℤ_[p], ∀ y ∈ V, ((p:ℤ_[p])^k*z) +ᵥ y ∈ V ∧
        dist (e (((p:ℤ_[p])^k*z) +ᵥ y)) (e y) ≤ r/1024 := by
  obtain ⟨r,hr,rb⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let D := ball (e x) r
  have dt : D ⊆ e.target := ball_subset_closedBall.trans rb
  let T := e.symm '' D
  let K := e.symm '' closedBall (e x) r
  have tk : T ⊆ K := image_mono ball_subset_closedBall
  have ks : K ⊆ e.source := by rintro _ ⟨b,hb,rfl⟩; exact e.map_target (rb hb)
  have kc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono rb)
  have opT : IsOpen T := e.isOpen_image_symm_of_subset_target isOpen_ball dt
  have ct : IsConnected T := (isConnected_ball hr).image e.symm (e.symm.continuousOn.mono dt)
  have xt : x ∈ T := ⟨e x,mem_ball_self hr,e.left_inv hx⟩
  have td : T = e.source ∩ e ⁻¹' D := e.symm_image_eq_source_inter_preimage dt
  obtain ⟨k,hk⟩ := uniform_chart (p:=p) e K kc ks (ε:=r/2048) (by positivity)
  let f (z : ℤ_[p]) (y : X) := ((p:ℤ_[p])^k*z) +ᵥ y
  have motion (z : ℤ_[p]) {y} (hy : y ∈ T) :
      f z y ∈ e.source ∧ dist (e (f z y)) (e y)<r/2048 := hk z y (tk hy)
  let V := ⋃ z : ℤ_[p], f z '' T
  have incl : T ⊆ V := fun y hy => mem_iUnion.mpr ⟨0,y,hy,by simp [f]⟩
  have each (z : ℤ_[p]) : x ∈ f z '' T := by
    have h := motion (-z) xt
    refine ⟨f (-z) x,?_,by simp [f,← add_vadd]⟩
    rw [td]
    exact ⟨h.1,show dist (e (f (-z) x)) (e x)<r by linarith [h.2]⟩
  refine ⟨r,hr,k,V,isOpen_iUnion (fun z => isOpenMap_vadd _ T opT),⟨⟨x,incl xt⟩,?_⟩,incl xt,?_,?_,?_,?_⟩
  · apply isPreconnected_iUnion ⟨x,mem_iInter.mpr each⟩
    intro z; exact ct.isPreconnected.image _ (by fun_prop : Continuous (f z)).continuousOn
  · intro y hy; obtain ⟨z,t,ht,rfl⟩ := mem_iUnion.mp hy
    exact (motion z ht).1
  · intro y hy
    exact ⟨e.symm y,incl ⟨y,hy,rfl⟩,e.right_inv (dt hy)⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,t,ht,rfl⟩ := mem_iUnion.mp hy
    have d1 := (motion z ht).2
    rw [td] at ht
    have d2 : dist (e t) (e x)<r := ht.2
    exact show dist (e (f z t)) (e x)<r+r/1024 by linarith [dist_triangle (e (f z t)) (e t) (e x)]
  · intro z y hy
    obtain ⟨q,t,ht,rfl⟩ := mem_iUnion.mp hy
    have law : ((p:ℤ_[p])^k*z) +ᵥ f q t=f (z+q) t := by simp [f,mul_add,add_vadd]
    rw [law]
    refine ⟨mem_iUnion.mpr ⟨z+q,t,ht,rfl⟩,?_⟩
    have h1 := (motion (z+q) ht).2
    have h2 := (motion q ht).2
    linarith [dist_triangle_right (e (f (z+q) t)) (e (f q t)) (e t)]


section
variable {p : ℕ} [Fact p.Prime] {X : Type} [AddAction ℤ_[p] X]

/-- Points fixed by `a` are fixed by every natural multiple of `a`. -/
lemma fix_nat (a : ℤ_[p]) (y : X) (h : a +ᵥ y = y) (n : ℕ) : ((n : ℤ_[p]) * a) +ᵥ y = y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, add_vadd, h, ih]

lemma fix_pow_mono (k d : ℕ) (y : X) (h : (p : ℤ_[p]) ^ k +ᵥ y = y) :
    (p : ℤ_[p]) ^ (k + d) +ᵥ y = y := by
  have := fix_nat ((p : ℤ_[p]) ^ k) y h (p ^ d)
  rwa [Nat.cast_pow, ← pow_add, add_comm d k] at this

end

/-- One step of the descent: Newman's theorem for period `p` on a connected invariant
neighbourhood. -/
lemma key
    (Newman : ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (f : W ≃ₜ W) (q : ℕ), q.Prime →
      (∀ y, f^[q] y = y) → (∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, f y = y) →
      ∀ y, f y = y)
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (p : ℕ) [Fact p.Prime]
    [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X] (a : ℤ_[p]) (x : X)
    (hx1 : x ∈ interior {y : X | ((p : ℤ_[p]) * a) +ᵥ y = y})
    (hx2 : x ∈ closure (interior {y : X | a +ᵥ y = y})) :
    x ∈ interior {y : X | a +ᵥ y = y} := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  set T' : Set X := {y : X | ((p : ℤ_[p]) * a) +ᵥ y = y} with hT'
  set T : Set X := {y : X | a +ᵥ y = y} with hT
  -- an open connected neighbourhood of x fixed by p * a
  let V : Set X := connectedComponentIn (interior T') x
  have hVo : IsOpen V := isOpen_interior.connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn hx1
  have hVc : IsConnected V := isConnected_connectedComponentIn_iff.mpr hx1
  have hVT : V ⊆ T' := (connectedComponentIn_subset _ _).trans interior_subset
  obtain ⟨a0, ha0V, ha0⟩ := mem_closure_iff.mp hx2 V hVo hxV
  have ha0T' : a0 ∈ T := interior_subset ha0
  have ha0T : a +ᵥ a0 = a0 := ha0T'
  let W : Set X := ⋃ j : ℕ, (fun y : X => ((j : ℤ_[p]) * a) +ᵥ y) '' V
  have hWo : IsOpen W := isOpen_iUnion fun j => isOpenMap_vadd _ V hVo
  have hxW : x ∈ W := mem_iUnion.mpr ⟨0, x, hxV, by simp⟩
  have hWc : IsConnected W := by
    refine ⟨⟨x, hxW⟩, isPreconnected_iUnion
      ⟨a0, mem_iInter.mpr fun j => ⟨a0, ha0V, fix_nat a a0 ha0T j⟩⟩ ?_⟩
    intro j
    exact hVc.isPreconnected.image _ (continuous_const_vadd _).continuousOn
  have hWfix : ∀ y ∈ W, ((p : ℤ_[p]) * a) +ᵥ y = y := by
    intro y hy
    obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.mp hy
    have hv' : ((p : ℤ_[p]) * a) +ᵥ v = v := hVT hv
    change ((p : ℤ_[p]) * a) +ᵥ (((j : ℤ_[p]) * a) +ᵥ v) = ((j : ℤ_[p]) * a) +ᵥ v
    rw [← add_vadd, add_comm, add_vadd, hv']
  have hWinv : ∀ y : X, y ∈ W ↔ a +ᵥ y ∈ W := by
    intro y
    constructor
    · intro hy
      obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.mp hy
      refine mem_iUnion.mpr ⟨j + 1, v, hv, ?_⟩
      change (((j + 1 : ℕ) : ℤ_[p]) * a) +ᵥ v = a +ᵥ (((j : ℤ_[p]) * a) +ᵥ v)
      rw [← add_vadd, Nat.cast_succ, add_mul, one_mul, add_comm]
    · intro hy
      obtain ⟨j, v, hv, hjv⟩ := mem_iUnion.mp hy
      have hv' : ((p : ℤ_[p]) * a) +ᵥ v = v := hVT hv
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
      refine mem_iUnion.mpr ⟨j + (p - 1), v, hv, ?_⟩
      apply vadd_left_cancel a
      change a +ᵥ ((((j + (p - 1) : ℕ) : ℤ_[p]) * a) +ᵥ v) = a +ᵥ y
      have hjv' : ((j : ℤ_[p]) * a) +ᵥ v = a +ᵥ y := hjv
      rw [← hjv', ← add_vadd]
      have e : a + ((j + (p - 1) : ℕ) : ℤ_[p]) * a = (j : ℤ_[p]) * a + (p : ℤ_[p]) * a := by
        have : ((j + (p - 1) : ℕ) : ℤ_[p]) = (j : ℤ_[p]) + (p : ℤ_[p]) - 1 := by
          rw [Nat.cast_add, Nat.cast_sub hp1, Nat.cast_one]; ring
        rw [this]; ring
      rw [e, add_vadd, hv']
  let Wo : TopologicalSpace.Opens X := ⟨W, hWo⟩
  have : ConnectedSpace ↥Wo := isConnected_iff_connectedSpace.mp hWc
  let f : ↥Wo ≃ₜ ↥Wo := (Homeomorph.vadd a).subtype hWinv
  have hfval : ∀ y : ↥Wo, (f y : X) = a +ᵥ (y : X) := fun y => rfl
  have hiter : ∀ (j : ℕ) (y : ↥Wo), ((f^[j] y : ↥Wo) : X) = ((j : ℤ_[p]) * a) +ᵥ (y : X) := by
    intro j
    induction j with
    | zero => intro y; simp
    | succ j ih =>
      intro y
      rw [Function.iterate_succ_apply', hfval, ih, ← add_vadd, Nat.cast_succ, add_mul, one_mul,
        add_comm]
  have hall : ∀ y : ↥Wo, f y = y := by
    refine Newman ↥Wo f p Fact.out ?_ ?_
    · intro y
      apply Subtype.ext
      rw [hiter]
      exact hWfix _ y.2
    · refine ⟨Subtype.val ⁻¹' interior T, isOpen_interior.preimage continuous_subtype_val,
        ⟨⟨a0, mem_iUnion.mpr ⟨0, a0, ha0V, by simp⟩⟩, ha0⟩, ?_⟩
      intro y hy
      apply Subtype.ext
      rw [hfval]
      have hy' : (y : X) ∈ T := interior_subset hy
      exact hy'
  refine mem_interior.mpr ⟨W, ?_, hWo, hxW⟩
  intro y hy
  have := congrArg Subtype.val (hall ⟨y, hy⟩)
  rwa [hfval] at this

/-- Newman's theorem for prime period implies the local-to-global step of Pardon section 4.1. -/
theorem local_to_global
    (Newman : ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (f : W ≃ₜ W) (q : ℕ), q.Prime →
      (∀ y, f^[q] y = y) → (∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, f y = y) →
      ∀ y, f y = y) :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (p : ℕ) [Fact p.Prime]
      [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X],
      (∀ x : X, ∃ V ∈ 𝓝 x, ∃ k : ℕ, ∀ y ∈ V, (p:ℤ_[p])^k +ᵥ y = y) →
      ∃ m : ℕ, ∀ y : X, (p:ℤ_[p])^m +ᵥ y = y := by
  intro X _ _ _ _ p _ _ _ hloc
  have hint : ∀ x : X, ∃ k : ℕ, x ∈ interior {y : X | (p:ℤ_[p])^k +ᵥ y = y} := by
    intro x
    obtain ⟨V, hV, k, hk⟩ := hloc x
    exact ⟨k, mem_interior_iff_mem_nhds.mpr (mem_of_superset hV hk)⟩
  have hmono : ∀ k d : ℕ, {y : X | (p:ℤ_[p])^k +ᵥ y = y} ⊆ {y : X | (p:ℤ_[p])^(k + d) +ᵥ y = y} :=
    fun k d y hy => fix_pow_mono k d y hy
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  obtain ⟨k0, hk0⟩ := hint x0
  set F : Set X := interior {y : X | (p:ℤ_[p])^k0 +ᵥ y = y} with hF
  have hcl : closure F ⊆ F := by
    intro x hx
    obtain ⟨k, hk⟩ := hint x
    have hdesc : ∀ d : ℕ, x ∈ interior {y : X | (p:ℤ_[p])^(k0 + d) +ᵥ y = y} → x ∈ F := by
      intro d
      induction d with
      | zero => intro h; simpa using h
      | succ d ih =>
        intro h
        apply ih
        apply key Newman X p ((p:ℤ_[p])^(k0 + d)) x
        · rwa [← pow_succ', add_assoc]
        · exact closure_mono (interior_mono (hmono k0 d)) hx
    apply hdesc k
    have := interior_mono (hmono k k0) hk
    rwa [add_comm] at this
  have hclopen : IsClopen F := ⟨closure_subset_iff_isClosed.mp hcl, isOpen_interior⟩
  have huniv : F = univ := hclopen.eq_univ ⟨x0, hk0⟩
  refine ⟨k0, fun y => ?_⟩
  have : y ∈ F := huniv ▸ mem_univ y
  have h2 : y ∈ {y : X | (p:ℤ_[p])^k0 +ᵥ y = y} := interior_subset this
  exact h2

/-- Iterates of a map of period q only depend on the exponent up to adding q. -/
lemma iterate_add_period {W : Type} (f : W → W) (q : ℕ) (hq : ∀ y, f^[q] y = y) (j : ℕ) (y : W) :
    f^[j + q] y = f^[j] y := by
  rw [Function.iterate_add_apply, hq]

/-- Newman's theorem on connected open subsets of Euclidean 3-space implies it on connected
3-manifolds: localize at a boundary point of the interior of the fixed set. -/
theorem newman_of_domains
    (ND : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
      (e : Y → EuclideanSpace ℝ (Fin 3)), IsOpenEmbedding e → ∀ (f : Y ≃ₜ Y) (q : ℕ), q.Prime →
      (∀ y, f^[q] y = y) → (∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, f y = y) →
      ∀ y, f y = y) :
    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (f : W ≃ₜ W) (q : ℕ), q.Prime →
      (∀ y, f^[q] y = y) → (∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, f y = y) →
      ∀ y, f y = y := by
  intro W _ _ _ _ f q hq hper ⟨U, hUo, hUne, hUfix⟩
  have : LocallyConnectedSpace W := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) W
  set T : Set W := {y : W | f y = y} with hT
  have hTcl : IsClosed T := isClosed_eq f.continuous continuous_id
  set F : Set W := interior T with hF
  have hFne : F.Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    exact ⟨u, mem_interior.mpr ⟨U, hUfix, hUo, hu⟩⟩
  have hcl : closure F ⊆ F := by
    intro x hx
    have hxT : f x = x := (closure_minimal interior_subset hTcl) hx
    let c := chartAt (EuclideanSpace ℝ (Fin 3)) x
    have hxc : x ∈ c.source := mem_chart_source _ x
    -- the invariant open set of points whose whole orbit stays in the chart
    let N : Set W := {y | ∀ j : ℕ, f^[j] y ∈ c.source}
    have hNeq : N = ⋂ j ∈ Finset.range q, (f^[j]) ⁻¹' c.source := by
      ext y
      simp only [N, mem_setOf_eq, mem_iInter, Finset.mem_range, mem_preimage]
      refine ⟨fun h j _ => h j, fun h j => ?_⟩
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_cases hj : j < q
        · exact h j hj
        · have hj' : j = (j - q) + q := by omega
          rw [hj', iterate_add_period f q hper]
          exact ih (j - q) (by have := hq.pos; omega)
    have hNo : IsOpen N := by
      rw [hNeq]
      exact isOpen_biInter_finset fun j _ => c.open_source.preimage (f.continuous.iterate j)
    have hxN : x ∈ N := by
      intro j
      have : f^[j] x = x := Function.iterate_fixed hxT j
      rw [this]; exact hxc
    have hNinv : ∀ y, y ∈ N ↔ f y ∈ N := by
      intro y
      constructor
      · intro hy j
        have := hy (j + 1)
        rwa [Function.iterate_succ_apply] at this
      · intro hy j
        have h1 := hy (j + (q - 1))
        rw [← Function.iterate_succ_apply] at h1
        have h2 : (j + (q - 1)).succ = j + q := by have := hq.pos; omega
        rw [h2, iterate_add_period f q hper] at h1
        exact h1
    let N0 : Set W := connectedComponentIn N x
    have hN0o : IsOpen N0 := hNo.connectedComponentIn
    have hxN0 : x ∈ N0 := mem_connectedComponentIn hxN
    have hN0c : IsConnected N0 := isConnected_connectedComponentIn_iff.mpr hxN
    have hN0N : N0 ⊆ N := connectedComponentIn_subset _ _
    have hfwd : ∀ y ∈ N0, f y ∈ N0 := by
      have himg : f '' N0 ⊆ N0 := by
        apply IsPreconnected.subset_connectedComponentIn
          (hN0c.isPreconnected.image _ f.continuous.continuousOn)
        · exact ⟨x, hxN0, hxT⟩
        · rintro _ ⟨y, hy, rfl⟩
          exact (hNinv y).mp (hN0N hy)
      exact fun y hy => himg ⟨y, hy, rfl⟩
    have hbwd : ∀ y, f y ∈ N0 → y ∈ N0 := by
      have himg : f.symm '' N0 ⊆ N0 := by
        apply IsPreconnected.subset_connectedComponentIn
          (hN0c.isPreconnected.image _ f.symm.continuous.continuousOn)
        · refine ⟨x, hxN0, ?_⟩
          rw [Homeomorph.symm_apply_eq, hxT]
        · rintro _ ⟨y, hy, rfl⟩
          apply (hNinv _).mpr
          rw [Homeomorph.apply_symm_apply]
          exact hN0N hy
      intro y hy
      have := himg ⟨f y, hy, rfl⟩
      rwa [Homeomorph.symm_apply_apply] at this
    have hinv : ∀ y, y ∈ N0 ↔ f y ∈ N0 := fun y => ⟨hfwd y, hbwd y⟩
    have : ConnectedSpace ↥N0 := isConnected_iff_connectedSpace.mp hN0c
    have hsub : N0 ⊆ c.source := fun y hy => by simpa using hN0N hy 0
    have emb : IsOpenEmbedding (fun y : ↥N0 => c (y : W)) :=
      c.isOpenEmbedding_restrict.comp
        (Topology.IsOpenEmbedding.inclusion hsub (hN0o.preimage continuous_subtype_val))
    let g : ↥N0 ≃ₜ ↥N0 := f.subtype hinv
    have hgval : ∀ y : ↥N0, (g y : W) = f (y : W) := fun y => rfl
    have hgiter : ∀ (j : ℕ) (y : ↥N0), ((g^[j] y : ↥N0) : W) = f^[j] (y : W) := by
      intro j
      induction j with
      | zero => intro y; rfl
      | succ j ih =>
        intro y
        rw [Function.iterate_succ_apply', hgval, ih, ← Function.iterate_succ_apply' f]
    obtain ⟨b, hbN0, hbF⟩ := mem_closure_iff.mp hx N0 hN0o hxN0
    have hall : ∀ y : ↥N0, g y = y := by
      refine ND ↥N0 _ emb g q hq ?_ ?_
      · intro y
        apply Subtype.ext
        rw [hgiter, hper]
      · refine ⟨Subtype.val ⁻¹' F, isOpen_interior.preimage continuous_subtype_val,
          ⟨⟨b, hbN0⟩, hbF⟩, ?_⟩
        intro y hy
        apply Subtype.ext
        rw [hgval]
        have hy' : (y : W) ∈ T := interior_subset hy
        exact hy'
    refine mem_interior.mpr ⟨N0, ?_, hN0o, hxN0⟩
    intro y hy
    have := congrArg Subtype.val (hall ⟨y, hy⟩)
    rwa [hgval] at this
  have hclopen : IsClopen F := ⟨closure_subset_iff_isClosed.mp hcl, isOpen_interior⟩
  have huniv : F = univ := hclopen.eq_univ hFne
  intro y
  have hy : y ∈ F := huniv ▸ mem_univ y
  have hy' : y ∈ T := interior_subset hy
  exact hy'


/-- Newman's theorem for homeomorphisms of prime period of connected open subsets of
Euclidean 3-space (Newman 1931; Bredon, Chapter III, section 9). -/
def H1 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    (e : Y → EuclideanSpace ℝ (Fin 3)), IsOpenEmbedding e → ∀ (f : Y ≃ₜ Y) (q : ℕ), q.Prime →
    (∀ y, f^[q] y = y) → (∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, f y = y) →
    ∀ y, f y = y

/-- Pardon's local Euclidean problem (§4.1, conditions i–iii) with an arbitrary
center and length scale. In a faithful action with displacement at most 2⁻¹⁰
times the inner radius, some power must fix a neighborhood of the center. -/
def H2 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    (e : Y → EuclideanSpace ℝ (Fin 3)), IsOpenEmbedding e → ∀ (y₀ : Y) (r : ℝ), 0 < r →
    Metric.ball (e y₀) r ⊆ range e → range e ⊆ Metric.ball (e y₀) (r+r/1024) →
    ∀ (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      (∀ (z : ℤ_[p]) (y : Y), dist (e (z +ᵥ y)) (e y) ≤ r/1024) →
      FaithfulVAdd ℤ_[p] Y →
      ∃ W : Set Y, IsOpen W ∧ y₀ ∈ W ∧ ∃ m : ℕ, ∀ y ∈ W, (p:ℤ_[p])^m +ᵥ y=y

theorem main_aux
    (global :   ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (p : ℕ) [Fact p.Prime]
      [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X],
      (∀ x : X, ∃ V ∈ 𝓝 x, ∃ k : ℕ, ∀ y ∈ V, (p:ℤ_[p])^k +ᵥ y = y) →
      ∃ m : ℕ, ∀ y : X, (p:ℤ_[p])^m +ᵥ y = y) :
    H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1.H3 := by
  intro localOb X _ _ _ _ p _ _ _ faith
  let E := EuclideanSpace ℝ (Fin 3)
  obtain ⟨m,hm⟩ := global X p (by
    intro x
    let e := chartAt E x
    have hx : x ∈ e.source := mem_chart_source E x
    obtain ⟨r,hr,k,V,vo,vc,xv,inc,inner,outer,stable⟩ := chart_ball (p:=p) e x hx
    let : ConnectedSpace V := isConnected_iff_connectedSpace.mp vc
    let : AddAction ℤ_[p] V := {
      vadd z y := ⟨((p:ℤ_[p])^k*z) +ᵥ (y:X), (stable z _ y.property).1⟩
      zero_vadd y := Subtype.ext (by change ((p:ℤ_[p])^k*0) +ᵥ (y:X) = y; simp)
      add_vadd z r y := Subtype.ext (by
        change ((p:ℤ_[p])^k*(z+r)) +ᵥ (y:X) = ((p:ℤ_[p])^k*z) +ᵥ (((p:ℤ_[p])^k*r) +ᵥ (y:X))
        simp [mul_add,add_vadd]) }
    let : ContinuousVAdd ℤ_[p] V := ⟨by
      apply Continuous.subtype_mk
      exact (show Continuous (fun t : ℤ_[p] × V => ((p:ℤ_[p])^k*t.1) +ᵥ (t.2:X)) by fun_prop)⟩
    have emb := e.isOpenEmbedding_restrict.comp
      (Topology.IsOpenEmbedding.inclusion inc (vo.preimage continuous_subtype_val))
    let f : V → E := fun y => e (y:X)
    let y₀ : V := ⟨x,xv⟩
    have image : range f = e '' V := by ext y; simp [f]
    by_cases honest : FaithfulVAdd ℤ_[p] V
    · obtain ⟨W,opW,memW,l,hl⟩ := localOb V f emb y₀ r hr (by rw [image]; exact inner)
        (by rw [image]; exact outer) p (fun z y => (stable z _ y.property).2) honest
      have op := vo.isOpenMap_subtype_val W opW
      refine ⟨Subtype.val '' W,op.mem_nhds ⟨y₀,memW,rfl⟩,k+l,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      have eq := congrArg Subtype.val (hl y hy)
      change ((p:ℤ_[p])^k*(p:ℤ_[p])^l) +ᵥ (y:X)=(y:X) at eq
      simpa [pow_add] using eq
    · obtain ⟨l,hl⟩ := open_kernel honest
      refine ⟨V,vo.mem_nhds xv,k+l,?_⟩
      intro y hy
      have eq := congrArg Subtype.val (hl 1 ⟨y,hy⟩)
      change ((p:ℤ_[p])^k*((p:ℤ_[p])^l*1)) +ᵥ y=y at eq
      simpa [pow_add] using eq)
  apply pow_ne_zero m (show (p:ℤ_[p]) ≠ 0 by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
  exact faith.eq_of_vadd_eq_vadd (fun y => by simpa using hm y)


theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1.H3 :=
  fun hN hP => main_aux (local_to_global (newman_of_domains hN)) hP

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R2
