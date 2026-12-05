import OMAStatements.S_mo_306102

open OMA.S_mo_306102
open scoped BigOperators

namespace OMA.P_mo_306102

/-! ### Section 1: Covering lifts, reverse triangle inequality, and Part 1 (Universal Bottom-of-Spectrum Lifting) -/

private lemma l2_reverse_triangle_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (Real.sqrt (∑ i ∈ s, a i ^ 2) - Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 ≤
      ∑ i ∈ s, (a i - b i) ^ 2 := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (b i)
  have hcs : ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)
  have hexp : ∑ i ∈ s, (a i - b i) ^ 2 =
      (∑ i ∈ s, a i ^ 2) + (∑ i ∈ s, b i ^ 2) - 2 * ∑ i ∈ s, a i * b i := by
    have h1 : ∀ i ∈ s, (a i - b i) ^ 2 = a i ^ 2 + b i ^ 2 - 2 * (a i * b i) := fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sub_sq, Real.sq_sqrt hA, Real.sq_sqrt hB, hexp]
  linarith

private noncomputable def liftNeighbor {Vh V : Type*} {Gh : SimpleGraph Vh} {G : SimpleGraph V}
    {p : Vh → V} (hc : IsGraphCovering Gh G p) (u : Vh) (w : V) (hw : G.Adj (p u) w) : Vh :=
  (hc.unique_lift u w hw).choose

private lemma liftNeighbor_adj {Vh V : Type*} {Gh : SimpleGraph Vh} {G : SimpleGraph V}
    {p : Vh → V} (hc : IsGraphCovering Gh G p) (u : Vh) (w : V) (hw : G.Adj (p u) w) :
    Gh.Adj u (liftNeighbor hc u w hw) :=
  (hc.unique_lift u w hw).choose_spec.1.1

private lemma liftNeighbor_proj {Vh V : Type*} {Gh : SimpleGraph Vh} {G : SimpleGraph V}
    {p : Vh → V} (hc : IsGraphCovering Gh G p) (u : Vh) (w : V) (hw : G.Adj (p u) w) :
    p (liftNeighbor hc u w hw) = w :=
  (hc.unique_lift u w hw).choose_spec.1.2

private lemma liftNeighbor_unique {Vh V : Type*} {Gh : SimpleGraph Vh} {G : SimpleGraph V}
    {p : Vh → V} (hc : IsGraphCovering Gh G p) {u v : Vh} {w : V} (hw : G.Adj (p u) w)
    (hadj : Gh.Adj u v) (hp : p v = w) :
    v = liftNeighbor hc u w hw :=
  (hc.unique_lift u w hw).choose_spec.2 v ⟨hadj, hp⟩

private lemma liftNeighbor_inv {Vh V : Type*} {Gh : SimpleGraph Vh} {G : SimpleGraph V}
    {p : Vh → V} (hc : IsGraphCovering Gh G p) {u : Vh} {w : V} (hw : G.Adj (p u) w) :
    liftNeighbor hc (liftNeighbor hc u w hw) (p u)
      (by rw [liftNeighbor_proj hc u w hw]; exact hw.symm) = u := by
  symm
  exact liftNeighbor_unique hc _ (liftNeighbor_adj hc u w hw).symm rfl

private lemma sum_neighborFinset_cover {Vh V M : Type*} [AddCommMonoid M]
    {Gh : SimpleGraph Vh} {G : SimpleGraph V} {p : Vh → V}
    [∀ u, Fintype (Gh.neighborSet u)] [∀ v, Fintype (G.neighborSet v)]
    (hc : IsGraphCovering Gh G p) (u : Vh) (F : Vh → M) :
    (∑ v ∈ Gh.neighborFinset u, F v) =
      ∑ w ∈ (G.neighborFinset (p u)).attach,
        F (liftNeighbor hc u w.1 ((G.mem_neighborFinset (p u) w.1).mp w.2)) := by
  refine Finset.sum_bij
    (fun v hv => ⟨p v, (G.mem_neighborFinset (p u) (p v)).mpr
      (hc.map_adj ((Gh.mem_neighborFinset u v).mp hv))⟩)
    (fun _ _ => Finset.mem_attach _ _)
    (fun v₁ hv₁ v₂ hv₂ heq => by
      have hp : p v₁ = p v₂ := congrArg Subtype.val heq
      have h1 : Gh.Adj u v₁ := (Gh.mem_neighborFinset u v₁).mp hv₁
      have h2 : Gh.Adj u v₂ := (Gh.mem_neighborFinset u v₂).mp hv₂
      have hw : G.Adj (p u) (p v₁) := hc.map_adj h1
      rw [liftNeighbor_unique hc hw h1 rfl, liftNeighbor_unique hc hw h2 hp.symm])
    (fun ⟨w, hw⟩ _ => by
      have hadj : G.Adj (p u) w := (G.mem_neighborFinset (p u) w).mp hw
      refine ⟨liftNeighbor hc u w hadj,
        (Gh.mem_neighborFinset u _).mpr (liftNeighbor_adj hc u w hadj),
        Subtype.ext (liftNeighbor_proj hc u w hadj)⟩)
    (fun v hv => by
      have h1 : Gh.Adj u v := (Gh.mem_neighborFinset u v).mp hv
      have huniq := liftNeighbor_unique hc (hc.map_adj h1) h1 rfl
      exact congrArg F huniq)

private lemma weightedDirichletEnergy_eq_sum {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (w : V → V → ℝ) {f : V → ℝ}
    {c : ℝ} {S B : Finset V} (hS : ∀ v ∉ S, f v = c)
    (hB : ∀ v ∈ S, v ∈ B ∧ ∀ u ∈ G.neighborFinset v, u ∈ B) :
    weightedDirichletEnergy G w f =
      (1 / 2 : ℝ) * ∑ u ∈ B, ∑ v ∈ G.neighborFinset u, w u v * (f u - f v) ^ 2 := by
  unfold weightedDirichletEnergy
  congr 1
  refine tsum_eq_sum fun u hu => ?_
  refine Finset.sum_eq_zero fun v hv => ?_
  have huS : u ∉ S := fun h => hu (hB u h).1
  have hvS : v ∉ S := by
    intro hvS
    have hadj : G.Adj v u := ((G.mem_neighborFinset u v).mp hv).symm
    exact hu ((hB v hvS).2 u ((G.mem_neighborFinset v u).mpr hadj))
  rw [hS u huS, hS v hvS, sub_self, zero_pow two_ne_zero, mul_zero]

private lemma dirichletEnergy_eq_sum {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (f : V →₀ ℝ) {B : Finset V}
    (hB : ∀ v ∈ f.support, v ∈ B ∧ ∀ u ∈ G.neighborFinset v, u ∈ B) :
    dirichletEnergy G f = (1 / 2 : ℝ) * ∑ u ∈ B, ∑ v ∈ G.neighborFinset u, (f u - f v) ^ 2 := by
  have h := weightedDirichletEnergy_eq_sum G (fun _ _ => (1 : ℝ)) (c := 0) (S := f.support)
    (fun v hv => Finsupp.notMem_support_iff.mp hv) hB
  simpa [dirichletEnergy, weightedDirichletEnergy] using h

private lemma universal_bottom_lifting {Vh V : Type} (Gh : SimpleGraph Vh) (G : SimpleGraph V)
    [∀ u, Fintype (Gh.neighborSet u)] [∀ v, Fintype (G.neighborSet v)] (p : Vh → V)
    (hc : IsGraphCovering Gh G p) :
    (∀ f : Vh →₀ ℝ, ∃ g : V →₀ ℝ,
      l2NormSq g = l2NormSq f ∧ dirichletEnergy G g ≤ dirichletEnergy Gh f) ∧
    (∀ c : ℝ,
      (∀ h : V →₀ ℝ, c * l2NormSq h ≤ dirichletEnergy G h) →
      (∀ f : Vh →₀ ℝ, c * l2NormSq f ≤ dirichletEnergy Gh f)) := by
  classical
  have hpush : ∀ f : Vh →₀ ℝ, ∃ g : V →₀ ℝ,
      l2NormSq g = l2NormSq f ∧ dirichletEnergy G g ≤ dirichletEnergy Gh f := by
    intro f
    let S : Finset Vh := f.support
    let gfun : V → ℝ := fun x => Real.sqrt (∑ u ∈ S.filter (fun u => p u = x), (f u) ^ 2)
    let g : V →₀ ℝ := Finsupp.onFinset (S.image p) gfun (fun x hx => by
      by_contra hnot
      apply hx
      have hempty : S.filter (fun u => p u = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu hpu
        exact hnot (Finset.mem_image.mpr ⟨u, hu, hpu⟩)
      simp [gfun, hempty])
    have hg_apply : ∀ x : V, g x = gfun x := fun _ => rfl
    have hl2 : l2NormSq g = l2NormSq f := by
      unfold l2NormSq
      have hsub : g.support ⊆ S.image p := Finsupp.support_onFinset_subset
      have hsum1 : ∑ x ∈ g.support, (g x) ^ 2 = ∑ x ∈ S.image p, (g x) ^ 2 :=
        Finset.sum_subset hsub (fun x _ hx => by
          rw [Finsupp.notMem_support_iff.mp hx, zero_pow two_ne_zero])
      rw [hsum1]
      have hsq : ∀ x ∈ S.image p, (g x) ^ 2 = ∑ u ∈ S.filter (fun u => p u = x), (f u) ^ 2 := by
        intro x _
        rw [hg_apply]
        exact Real.sq_sqrt (Finset.sum_nonneg fun u _ => sq_nonneg (f u))
      rw [Finset.sum_congr rfl hsq]
      exact Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem p hu) (fun u => (f u) ^ 2)
    let Bh : Finset Vh := S ∪ S.biUnion (fun u => Gh.neighborFinset u)
    let B : Finset V := Bh.image p
    have hBh : ∀ u ∈ S, u ∈ Bh ∧ ∀ v ∈ Gh.neighborFinset u, v ∈ Bh := fun u hu =>
      ⟨Finset.mem_union_left _ hu,
       fun v hv => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hv⟩)⟩
    have hB : ∀ x ∈ g.support, x ∈ B ∧ ∀ y ∈ G.neighborFinset x, y ∈ B := by
      intro x hx
      have hx_img : x ∈ S.image p := Finsupp.support_onFinset_subset hx
      rcases Finset.mem_image.mp hx_img with ⟨u, huS, rfl⟩
      refine ⟨Finset.mem_image_of_mem p (hBh u huS).1, fun y hy => ?_⟩
      have hadj : G.Adj (p u) y := (G.mem_neighborFinset (p u) y).mp hy
      let v := liftNeighbor hc u y hadj
      have hv_mem : v ∈ Bh := (hBh u huS).2 v ((Gh.mem_neighborFinset u v).mpr (liftNeighbor_adj hc u y hadj))
      exact Finset.mem_image.mpr ⟨v, hv_mem, liftNeighbor_proj hc u y hadj⟩
    have hedge : ∀ x ∈ B, ∀ y : {y : V // y ∈ G.neighborFinset x},
        (g x - g y.1) ^ 2 ≤
          ∑ u ∈ (Bh.filter (fun u => p u = x)).attach,
            (f u.1 - f (liftNeighbor hc u.1 y.1
              (by rw [(Finset.mem_filter.mp u.2).2]; exact (G.mem_neighborFinset x y.1).mp y.2))) ^ 2 := by
      intro x _ ⟨y, hy⟩
      have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      let Ax : Finset Vh := Bh.filter (fun u => p u = x)
      have hgx : g x = Real.sqrt (∑ u ∈ Ax.attach, (f u.1) ^ 2) := by
        rw [hg_apply]; dsimp only [gfun]
        congr 1
        rw [Finset.sum_attach (s := Ax) (f := fun u => (f u) ^ 2)]
        refine Finset.sum_subset (fun u hu => ?_) (fun u huAx huS => ?_)
        · rcases Finset.mem_filter.mp hu with ⟨huS, hpu⟩
          exact Finset.mem_filter.mpr ⟨(hBh u huS).1, hpu⟩
        · have huNotS : u ∉ S := fun h => huS (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp huAx).2⟩)
          rw [Finsupp.notMem_support_iff.mp huNotS, zero_pow two_ne_zero]
      have hgy : g y = Real.sqrt (∑ u ∈ Ax.attach,
          (f (liftNeighbor hc u.1 y (by rw [(Finset.mem_filter.mp u.2).2]; exact hxy))) ^ 2) := by
        rw [hg_apply]; dsimp only [gfun]
        congr 1
        let Sy : Finset Vh := S.filter (fun v => p v = y)
        let img : Finset Vh := Ax.attach.image (fun u =>
          liftNeighbor hc u.1 y (by rw [(Finset.mem_filter.mp u.2).2]; exact hxy))
        have hinj : Set.InjOn (fun u : {u // u ∈ Ax} =>
            liftNeighbor hc u.1 y (by rw [(Finset.mem_filter.mp u.2).2]; exact hxy))
            (Ax.attach : Set {u // u ∈ Ax}) := by
          intro u₁ _ u₂ _ heq
          dsimp only at heq
          have hp1 : p u₁.1 = x := (Finset.mem_filter.mp u₁.2).2
          have hp2 : p u₂.1 = x := (Finset.mem_filter.mp u₂.2).2
          have hadj1 : Gh.Adj (liftNeighbor hc u₁.1 y (by rw [hp1]; exact hxy)) u₁.1 :=
            (liftNeighbor_adj hc u₁.1 y _).symm
          have hadj2 : Gh.Adj (liftNeighbor hc u₁.1 y (by rw [hp1]; exact hxy)) u₂.1 := by
            rw [heq]; exact (liftNeighbor_adj hc u₂.1 y _).symm
          have h1 := liftNeighbor_unique hc
            (by rw [liftNeighbor_proj hc u₁.1 y _]; exact hxy.symm) hadj1 hp1
          have h2 := liftNeighbor_unique hc
            (by rw [liftNeighbor_proj hc u₁.1 y _]; exact hxy.symm) hadj2 hp2
          exact Subtype.ext (h1.trans h2.symm)
        have hsum_img : (∑ u ∈ Ax.attach,
            (f (liftNeighbor hc u.1 y (by rw [(Finset.mem_filter.mp u.2).2]; exact hxy))) ^ 2) =
            ∑ v ∈ img, (f v) ^ 2 := (Finset.sum_image (f := fun v => (f v) ^ 2) hinj).symm
        rw [hsum_img]
        refine Finset.sum_subset (fun v hv => ?_) (fun v hv hvSy => ?_)
        · rcases Finset.mem_filter.mp hv with ⟨hvS, hpv⟩
          have hvx : G.Adj (p v) x := by rw [hpv]; exact hxy.symm
          let u := liftNeighbor hc v x hvx
          have huBh : u ∈ Bh := (hBh v hvS).2 u ((Gh.mem_neighborFinset v u).mpr (liftNeighbor_adj hc v x hvx))
          have huAx : u ∈ Ax := Finset.mem_filter.mpr ⟨huBh, liftNeighbor_proj hc v x hvx⟩
          refine Finset.mem_image.mpr ⟨⟨u, huAx⟩, Finset.mem_attach _ _, ?_⟩
          exact (liftNeighbor_unique hc (by rw [liftNeighbor_proj hc v x hvx]; exact hxy)
            (liftNeighbor_adj hc v x hvx).symm hpv).symm
        · rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
          have hvNotS : liftNeighbor hc u.1 y (by rw [(Finset.mem_filter.mp u.2).2]; exact hxy) ∉ S := by
            intro hmemS
            exact hvSy (Finset.mem_filter.mpr ⟨hmemS, liftNeighbor_proj hc u.1 y _⟩)
          rw [Finsupp.notMem_support_iff.mp hvNotS, zero_pow two_ne_zero]
      rw [hgx, hgy]
      exact l2_reverse_triangle_sq Ax.attach
        (fun u => f u.1)
        (fun u => f (liftNeighbor hc u.1 y (by rw [(Finset.mem_filter.mp u.2).2]; exact hxy)))
    have henergy : dirichletEnergy G g ≤ dirichletEnergy Gh f := by
      rw [dirichletEnergy_eq_sum G g hB, dirichletEnergy_eq_sum Gh f hBh]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, (g x - g y) ^ 2
            = ∑ x ∈ B, ∑ y ∈ (G.neighborFinset x).attach, (g x - g y.1) ^ 2 := by
              refine Finset.sum_congr rfl fun x _ => (Finset.sum_attach _ _).symm
        _ ≤ ∑ x ∈ B, ∑ y ∈ (G.neighborFinset x).attach,
              ∑ u ∈ (Bh.filter (fun u => p u = x)).attach,
                (f u.1 - f (liftNeighbor hc u.1 y.1
                  (by rw [(Finset.mem_filter.mp u.2).2]; exact (G.mem_neighborFinset x y.1).mp y.2))) ^ 2 :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y _ => hedge x hx y
        _ = ∑ x ∈ B, ∑ u ∈ (Bh.filter (fun u => p u = x)).attach,
              ∑ y ∈ (G.neighborFinset x).attach,
                (f u.1 - f (liftNeighbor hc u.1 y.1
                  (by rw [(Finset.mem_filter.mp u.2).2]; exact (G.mem_neighborFinset x y.1).mp y.2))) ^ 2 := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ x ∈ B, ∑ u ∈ Bh.filter (fun u => p u = x),
              ∑ v ∈ Gh.neighborFinset u, (f u - f v) ^ 2 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_attach (Bh.filter (fun u => p u = x))]
              refine Finset.sum_congr rfl fun ⟨u, hu⟩ _ => ?_
              have hpu : p u = x := (Finset.mem_filter.mp hu).2
              rw [sum_neighborFinset_cover hc u (fun v => (f u - f v) ^ 2)]
              subst hpu
              rfl
        _ = ∑ u ∈ Bh, ∑ v ∈ Gh.neighborFinset u, (f u - f v) ^ 2 :=
              Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem p hu) _
    exact ⟨g, hl2, henergy⟩
  refine ⟨hpush, fun c hbase f => ?_⟩
  obtain ⟨g, hl2, hen⟩ := hpush f
  calc
    c * l2NormSq f = c * l2NormSq g := by rw [hl2]
    _ ≤ dirichletEnergy G g := hbase g
    _ ≤ dirichletEnergy Gh f := hen

/-! ### Section 2: Finite-sheeted covering of finite graphs, diameter bound, and cycles (Part 2) -/

private lemma finDirichletEnergy_eq_inner {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : V → ℝ) :
    finDirichletEnergy G h = ∑ u : V, h u * finLaplacian G h u := by
  unfold finDirichletEnergy finLaplacian
  have hswap : (∑ u : V, ∑ v ∈ G.neighborFinset u, h v * (h u - h v)) =
      -∑ u : V, ∑ v ∈ G.neighborFinset u, h u * (h u - h v) := by
    have h1 : ∀ u : V, ∑ v ∈ G.neighborFinset u, h v * (h u - h v) =
        ∑ v : V, if G.Adj u v then h v * (h u - h v) else 0 := by
      intro u
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp [SimpleGraph.mem_neighborFinset]
    have h2 : ∀ u : V, ∑ v ∈ G.neighborFinset u, h u * (h u - h v) =
        ∑ v : V, if G.Adj u v then h u * (h u - h v) else 0 := by
      intro u
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1, h2]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u v
    · have hsymm : G.Adj v u := hadj.symm
      simp only [hadj, hsymm, ↓reduceIte]; ring
    · have hnsymm : ¬ G.Adj v u := fun h => hadj h.symm
      simp [hadj, hnsymm]
  have h2sum : (∑ u : V, ∑ v ∈ G.neighborFinset u, (h u - h v) ^ 2) =
      (∑ u : V, ∑ v ∈ G.neighborFinset u, h u * (h u - h v)) -
        (∑ u : V, ∑ v ∈ G.neighborFinset u, h v * (h u - h v)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hmul : (∑ u : V, h u * ∑ v ∈ G.neighborFinset u, (h u - h v)) =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, h u * (h u - h v) := by
    refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
  rw [hmul, h2sum, hswap]
  ring

private lemma finDirichletEnergy_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : V → ℝ) : 0 ≤ finDirichletEnergy G h := by
  unfold finDirichletEnergy
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _)

private lemma sum_comp_constant_fiber {Vh V : Type*} [Fintype Vh] [Fintype V] [DecidableEq V]
    {p : Vh → V} {k : ℕ} (hfiber : HasConstantFiberCard p k) (F : V → ℝ) :
    (∑ u : Vh, F (p u)) = (k : ℝ) * ∑ x : V, F x := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := p) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨Fx, hFx_mem, hFx_card⟩ := hfiber x
  have hfilt : Finset.univ.filter (fun u : Vh => p u = x) = Fx := by
    ext u; simp [hFx_mem]
  rw [hfilt]
  calc
    ∑ u ∈ Fx, F (p u) = ∑ _u ∈ Fx, F x :=
      Finset.sum_congr rfl fun u hu => by rw [(hFx_mem u).mp hu]
    _ = (Fx.card : ℝ) * F x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (k : ℝ) * F x := by rw [hFx_card]

private lemma exists_mean_zero_nonzero {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) :
    ∃ h : V → ℝ, (∑ v : V, h v = 0) ∧ (∑ v : V, (h v) ^ 2 ≠ 0) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := hnt
  let h : V → ℝ := fun v => if v = a then 1 else if v = b then -1 else 0
  refine ⟨h, ?_, ?_⟩
  · have hsum : ∑ v : V, h v = (1 : ℝ) + (-1 : ℝ) := by
      have h1 : ∑ v : V, h v = ∑ v ∈ ({a, b} : Finset V), h v := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [h, hv.1, hv.2]
      rw [h1, Finset.sum_pair hab]
      simp [h, hab.symm]
    linarith
  · have hsum : ∑ v : V, (h v) ^ 2 = (2 : ℝ) := by
      have h1 : ∑ v : V, (h v) ^ 2 = ∑ v ∈ ({a, b} : Finset V), (h v) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [h, hv.1, hv.2]
      rw [h1, Finset.sum_pair hab]
      simp [h, hab.symm]
      norm_num
    rw [hsum]; norm_num

private lemma finite_cover_pullback {Vh V : Type} [Fintype Vh] [Fintype V]
    [DecidableEq Vh] [DecidableEq V] (Gh : SimpleGraph Vh) (G : SimpleGraph V)
    [DecidableRel Gh.Adj] [DecidableRel G.Adj] (p : Vh → V) (k : ℕ)
    (hk : 0 < k) (hc : IsGraphCovering Gh G p) (hfiber : HasConstantFiberCard p k) :
    (∀ h : V → ℝ,
      finDirichletEnergy Gh (h ∘ p) = (k : ℝ) * finDirichletEnergy G h ∧
      (∑ u : Vh, (h (p u)) ^ 2) = (k : ℝ) * ∑ x : V, (h x) ^ 2 ∧
      ∀ u : Vh, finLaplacian Gh (h ∘ p) u = finLaplacian G h (p u)) ∧
    (∀ μ : ℝ,
      (∃ h : V → ℝ, h ≠ 0 ∧ finLaplacian G h = μ • h) →
      (∃ f : Vh → ℝ, f ≠ 0 ∧ finLaplacian Gh f = μ • f)) ∧
    (2 ≤ Fintype.card V → spectralGap Gh ≤ spectralGap G) := by
  have hlap : ∀ (h : V → ℝ) (u : Vh), finLaplacian Gh (h ∘ p) u = finLaplacian G h (p u) := by
    intro h u
    unfold finLaplacian
    simp_rw [Function.comp_apply]
    rw [sum_neighborFinset_cover hc u (fun v => h (p u) - h (p v))]
    rw [← Finset.sum_attach (G.neighborFinset (p u))]
    refine Finset.sum_congr rfl fun ⟨w, hw⟩ _ => ?_
    rw [liftNeighbor_proj hc u w]
  have hpull : ∀ h : V → ℝ,
      finDirichletEnergy Gh (h ∘ p) = (k : ℝ) * finDirichletEnergy G h ∧
      (∑ u : Vh, (h (p u)) ^ 2) = (k : ℝ) * ∑ x : V, (h x) ^ 2 ∧
      ∀ u : Vh, finLaplacian Gh (h ∘ p) u = finLaplacian G h (p u) := by
    intro h
    refine ⟨?_, sum_comp_constant_fiber hfiber (fun x => (h x) ^ 2), hlap h⟩
    rw [finDirichletEnergy_eq_inner, finDirichletEnergy_eq_inner]
    simp_rw [Function.comp_apply, hlap h]
    exact sum_comp_constant_fiber hfiber (fun x => h x * finLaplacian G h x)
  have hsurj : Function.Surjective p := by
    intro x
    obtain ⟨Fx, hFx_mem, hFx_card⟩ := hfiber x
    have hne : Fx.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, (hFx_mem u).mp hu⟩
  refine ⟨hpull, ?_, ?_⟩
  · rintro μ ⟨h, hne, heig⟩
    refine ⟨h ∘ p, ?_, ?_⟩
    · intro hzero
      apply hne
      ext x
      obtain ⟨u, rfl⟩ := hsurj x
      exact congrFun hzero u
    · ext u
      rw [hlap h u]
      exact congrFun heig (p u)
  · intro hcard
    unfold spectralGap
    have hne_G : {r : ℝ | ∃ h : V → ℝ, (∑ v : V, h v = 0) ∧ (∑ v : V, (h v) ^ 2 ≠ 0) ∧
        r = finDirichletEnergy G h / ∑ v : V, (h v) ^ 2}.Nonempty := by
      obtain ⟨h, h0, hsq⟩ := exists_mean_zero_nonzero hcard
      exact ⟨_, h, h0, hsq, rfl⟩
    have hbdd_Gh : BddBelow {r : ℝ | ∃ f : Vh → ℝ, (∑ u : Vh, f u = 0) ∧ (∑ u : Vh, (f u) ^ 2 ≠ 0) ∧
        r = finDirichletEnergy Gh f / ∑ u : Vh, (f u) ^ 2} := by
      refine ⟨0, ?_⟩
      rintro r ⟨f, _, _, rfl⟩
      exact div_nonneg (finDirichletEnergy_nonneg Gh f) (Finset.sum_nonneg fun u _ => sq_nonneg _)
    refine csInf_le_csInf hbdd_Gh hne_G ?_
    rintro r ⟨h, h0, hsq, rfl⟩
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    refine ⟨h ∘ p, ?_, ?_, ?_⟩
    · show ∑ u : Vh, h (p u) = 0
      rw [sum_comp_constant_fiber hfiber h, h0, mul_zero]
    · show ∑ u : Vh, (h (p u)) ^ 2 ≠ 0
      rw [(hpull h).2.1]
      exact mul_ne_zero hk_ne hsq
    · show finDirichletEnergy G h / ∑ x : V, (h x) ^ 2 =
          finDirichletEnergy Gh (h ∘ p) / ∑ u : Vh, (h (p u)) ^ 2
      rw [(hpull h).1, (hpull h).2.1, mul_div_mul_left _ _ hk_ne]

private lemma walk_telescope {V : Type*} {G : SimpleGraph V} (h : V → ℝ) :
    ∀ {u v : V} (w : G.Walk u v),
      h u - h v = ∑ i : Fin w.length, (h (w.getVert i.1) - h (w.getVert (i.1 + 1)))
  | u, _, .nil => by simp
  | u, v, .cons hadj w' => by
      rw [SimpleGraph.Walk.length_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, SimpleGraph.Walk.getVert_zero,
        SimpleGraph.Walk.getVert_cons_succ]
      have ih := walk_telescope h w'
      linarith

private lemma path_energy_le_twice_dirichlet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : V → ℝ) {u v : V}
    (w : G.Walk u v) (hp : w.IsPath) :
    (∑ i : Fin w.length, (h (w.getVert i.1) - h (w.getVert (i.1 + 1))) ^ 2) ≤
      2 * finDirichletEnergy G h := by
  unfold finDirichletEnergy
  have h2 : 2 * ((1 / 2 : ℝ) * ∑ a : V, ∑ b ∈ G.neighborFinset a, (h a - h b) ^ 2) =
      ∑ a : V, ∑ b ∈ G.neighborFinset a, (h a - h b) ^ 2 := by ring
  rw [h2]
  have hterm : ∀ i : Fin w.length,
      (h (w.getVert i.1) - h (w.getVert (i.1 + 1))) ^ 2 ≤
        ∑ b ∈ G.neighborFinset (w.getVert i.1), (h (w.getVert i.1) - h b) ^ 2 := by
    intro i
    have hadj : G.Adj (w.getVert i.1) (w.getVert (i.1 + 1)) := w.adj_getVert_succ i.2
    exact Finset.single_le_sum
      (f := fun b => (h (w.getVert i.1) - h b) ^ 2)
      (fun b _ => sq_nonneg _)
      ((G.mem_neighborFinset _ _).mpr hadj)
  have hinj : Function.Injective (fun i : Fin w.length => w.getVert i.1) := by
    intro i j hij
    dsimp only at hij
    have hnodup : w.support.Nodup := hp.support_nodup
    have hlen : w.support.length = w.length + 1 := w.length_support
    have hi : i.1 < w.support.length := by omega
    have hj : j.1 < w.support.length := by omega
    have heq : w.support[i.1]'hi = w.support[j.1]'hj := by
      rw [SimpleGraph.Walk.getVert_eq_support_getElem w i.2.le,
        SimpleGraph.Walk.getVert_eq_support_getElem w j.2.le] at hij
      exact hij
    have := (List.Nodup.getElem_inj_iff hnodup).mp heq
    exact Fin.ext this
  calc
    (∑ i : Fin w.length, (h (w.getVert i.1) - h (w.getVert (i.1 + 1))) ^ 2)
        ≤ ∑ i : Fin w.length, ∑ b ∈ G.neighborFinset (w.getVert i.1), (h (w.getVert i.1) - h b) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ a ∈ Finset.univ.image (fun i : Fin w.length => w.getVert i.1),
          ∑ b ∈ G.neighborFinset a, (h a - h b) ^ 2 :=
          (Finset.sum_image (f := fun a => ∑ b ∈ G.neighborFinset a, (h a - h b) ^ 2)
            (fun i _ j _ hij => hinj hij)).symm
    _ ≤ ∑ a : V, ∑ b ∈ G.neighborFinset a, (h a - h b) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun a => Finset.sum_nonneg fun b _ => sq_nonneg _

private lemma finite_connected_diameter_bound (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hD : 1 ≤ D)
    (hdist : ∀ u v : V, G.dist u v ≤ D) :
    1 / ((Fintype.card V : ℝ) * (D : ℝ)) ≤ spectralGap G ∧ 0 < spectralGap G := by
  have hpos : (0 : ℝ) < 1 / ((Fintype.card V : ℝ) * (D : ℝ)) := by
    have hV : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have hD' : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    positivity
  have hbound : 1 / ((Fintype.card V : ℝ) * (D : ℝ)) ≤ spectralGap G := by
    unfold spectralGap
    obtain ⟨h0, h0_sum, h0_sq⟩ := exists_mean_zero_nonzero hcard
    refine le_csInf ⟨_, h0, h0_sum, h0_sq, rfl⟩ ?_
    rintro r ⟨h, hmean, hsq_ne, rfl⟩
    have hsq_pos : 0 < ∑ u : V, (h u) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun u _ => sq_nonneg _) hsq_ne.symm
    have hpair_sum : (∑ u : V, ∑ v : V, (h u - h v) ^ 2) =
        2 * (Fintype.card V : ℝ) * ∑ u : V, (h u) ^ 2 := by
      have hexp : ∀ u v : V, (h u - h v) ^ 2 = (h u) ^ 2 + (h v) ^ 2 - 2 * (h u * h v) :=
        fun _ _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [hmean, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have hpair_le : ∀ u v : V, (h u - h v) ^ 2 ≤ 2 * (D : ℝ) * finDirichletEnergy G h := by
      intro u v
      obtain ⟨w0, hw0⟩ := (hconn u v).exists_walk_length_eq_dist
      let w := w0.bypass
      have hw_path : w.IsPath := w0.bypass_isPath
      have hlen : w.length ≤ D := le_trans w0.length_bypass_le_length (hw0.le.trans (hdist u v))
      have hcs : (h u - h v) ^ 2 ≤
          (w.length : ℝ) * ∑ i : Fin w.length, (h (w.getVert i.1) - h (w.getVert (i.1 + 1))) ^ 2 := by
        rw [walk_telescope h w]
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin w.length))
          (fun _ => (1 : ℝ)) (fun i => h (w.getVert i.1) - h (w.getVert (i.1 + 1)))
        simpa using h1
      calc
        (h u - h v) ^ 2
            ≤ (w.length : ℝ) * ∑ i : Fin w.length, (h (w.getVert i.1) - h (w.getVert (i.1 + 1))) ^ 2 := hcs
        _ ≤ (D : ℝ) * (2 * finDirichletEnergy G h) :=
            mul_le_mul (Nat.cast_le.mpr hlen) (path_energy_le_twice_dirichlet h w hw_path)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg D)
        _ = 2 * (D : ℝ) * finDirichletEnergy G h := by ring
    have htot : 2 * (Fintype.card V : ℝ) * ∑ u : V, (h u) ^ 2 ≤
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (2 * (D : ℝ) * finDirichletEnergy G h)) := by
      rw [← hpair_sum]
      calc
        ∑ u : V, ∑ v : V, (h u - h v) ^ 2
            ≤ ∑ _u : V, ∑ _v : V, (2 * (D : ℝ) * finDirichletEnergy G h) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair_le u v
        _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (2 * (D : ℝ) * finDirichletEnergy G h)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    rw [div_le_div_iff₀ (mul_pos hV_pos hD_pos) hsq_pos, one_mul]
    nlinarith
  exact ⟨hbound, lt_of_lt_of_le hpos hbound⟩

/-! ### Section 3: Exact cycle spectral gap and unbounded shrinkage (Part 2c) -/

private lemma root_of_unity_sum_fin {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (∑ x : Fin n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x.val : ℂ) / (n : ℂ))) =
      if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
  have hterm : ∀ x : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x.val : ℂ) / (n : ℂ)) = z ^ x.val := by
    intro x; dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j)]
  by_cases hdvd : (n : ℤ) ∣ k
  · rw [if_pos hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have hz : z = 1 := by
      dsimp only [z]
      have harg : 2 * Real.pi * Complex.I * ((n * q : ℤ) : ℂ) / (n : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hn_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hz]
  · rw [if_neg hdvd]
    have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨q, hq⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have h1 : (2 * Real.pi * Complex.I) * ((k : ℂ) / (n : ℂ)) =
          (2 * Real.pi * Complex.I) * (q : ℂ) := by
        calc
          (2 * Real.pi * Complex.I) * ((k : ℂ) / (n : ℂ))
              = 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      have h2 : (k : ℂ) = (n : ℂ) * (q : ℂ) :=
        ((div_eq_iff hn_ne).mp (mul_left_cancel₀ h2piI h1)).trans (mul_comm _ _)
      exact hdvd ⟨q, by exact_mod_cast h2⟩
    have hzN : z ^ n = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hn_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (∑ j ∈ Finset.range n, z ^ j) * (z - 1) = 0 := by
      rw [geom_sum_mul, hzN, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

private def cycleSucc {n : ℕ} (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩

private def cyclePred {n : ℕ} (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(x.val + n - 1) % n, Nat.mod_lt _ hn⟩

private lemma cycleGraph_neighborFinset {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    (cycleGraph n).neighborFinset x = {cycleSucc (by omega) x, cyclePred (by omega) x} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp only [cycleGraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, cycleSucc, cyclePred]
  constructor
  · rintro ⟨hne, h1 | h2⟩
    · left; exact h1.symm
    · right
      have hx : x.val < n := x.isLt
      have hy : y.val < n := y.isLt
      by_cases hytop : y.val + 1 = n
      · rw [hytop, Nat.mod_self] at h2
        rw [← h2, zero_add]
        have hn1 : n - 1 < n := by omega
        rw [Nat.mod_eq_of_lt hn1]; omega
      · have hylt : y.val + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hylt] at h2
        have hadd : x.val + n - 1 = y.val + n := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · rintro (h1 | h2)
    · have hx : x.val < n := x.isLt
      refine ⟨?_, Or.inl h1.symm⟩
      intro heq
      have heq' : x.val = y.val := congrArg Fin.val heq
      rw [h1] at heq'
      by_cases htop : x.val + 1 = n
      · rw [htop, Nat.mod_self] at heq'; omega
      · have hx1 : x.val + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hx1] at heq'; omega
    · have hx : x.val < n := x.isLt
      have hy : y.val < n := y.isLt
      refine ⟨?_, Or.inr ?_⟩
      · intro heq
        have heq' : x.val = y.val := congrArg Fin.val heq
        rw [h2] at heq'
        by_cases h0 : x.val = 0
        · have hn1 : n - 1 < n := by omega
          rw [h0, zero_add, Nat.mod_eq_of_lt hn1] at heq'; omega
        · have hadd : x.val + n - 1 = (x.val - 1) + n := by omega
          have hx1 : x.val - 1 < n := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hx1] at heq'; omega
      · rw [h2]
        by_cases h0 : x.val = 0
        · have hn1 : n - 1 < n := by omega
          rw [h0, zero_add, Nat.mod_eq_of_lt hn1]
          have htop : n - 1 + 1 = n := by omega
          rw [htop, Nat.mod_self]
        · have hadd : x.val + n - 1 = (x.val - 1) + n := by omega
          have hx1 : x.val - 1 < n := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hx1]
          have hsub : x.val - 1 + 1 = x.val := by omega
          rw [hsub, Nat.mod_eq_of_lt hx]

private lemma cycleSucc_ne_cyclePred {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    cycleSucc (by omega) x ≠ cyclePred (by omega) x := by
  intro heq
  have hval : (x.val + 1) % n = (x.val + n - 1) % n := congrArg Fin.val heq
  have hx : x.val < n := x.isLt
  by_cases h0 : x.val = 0
  · rw [h0] at hval; simp only [zero_add] at hval
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  · by_cases htop : x.val + 1 = n
    · rw [htop, Nat.mod_self] at hval
      have : x.val + n - 1 = (x.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · have : x.val + n - 1 = (x.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega

private lemma cycleSucc_bijective {n : ℕ} (hn : 0 < n) :
    Function.Bijective (cycleSucc hn) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨cyclePred hn, ?_, ?_⟩
  · intro x; apply Fin.ext; dsimp only [cycleSucc, cyclePred]
    have hx : x.val < n := x.isLt
    by_cases htop : x.val + 1 = n
    · have hn1 : n - 1 < n := by omega
      rw [htop, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hn1]; omega
    · have hx1 : x.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hx1]
      have hadd : x.val + 1 + n - 1 = x.val + n := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · intro x; apply Fin.ext; dsimp only [cycleSucc, cyclePred]
    have hx : x.val < n := x.isLt
    by_cases h0 : x.val = 0
    · have hn1 : n - 1 < n := by omega
      rw [h0, zero_add, Nat.mod_eq_of_lt hn1]
      have hadd : n - 1 + 1 = n := by omega
      rw [hadd, Nat.mod_self]
    · have hadd1 : x.val + n - 1 = (x.val - 1) + n := by omega
      have hx1 : x.val - 1 < n := by omega
      rw [hadd1, Nat.add_mod_right, Nat.mod_eq_of_lt hx1]
      have hadd2 : x.val - 1 + 1 = x.val := by omega
      rw [hadd2, Nat.mod_eq_of_lt hx]

private lemma finDirichletEnergy_cycleGraph {n : ℕ} (hn : 3 ≤ n) (h : Fin n → ℝ) :
    finDirichletEnergy (cycleGraph n) h = ∑ x : Fin n, (h (cycleSucc (by omega) x) - h x) ^ 2 := by
  unfold finDirichletEnergy
  have h1 : ∀ x : Fin n,
      (∑ y ∈ (cycleGraph n).neighborFinset x, (h x - h y) ^ 2) =
        (h x - h (cycleSucc (by omega) x)) ^ 2 + (h x - h (cyclePred (by omega) x)) ^ 2 := by
    intro x
    rw [cycleGraph_neighborFinset hn x, Finset.sum_pair (cycleSucc_ne_cyclePred hn x)]
  simp_rw [h1, Finset.sum_add_distrib]
  have hpred : (∑ x : Fin n, (h x - h (cyclePred (by omega) x)) ^ 2) =
      ∑ x : Fin n, (h (cycleSucc (by omega) x) - h x) ^ 2 := by
    symm
    refine Fintype.sum_equiv (Equiv.ofBijective (cycleSucc (by omega)) (cycleSucc_bijective (by omega))) _ _ ?_
    intro x
    rw [Equiv.ofBijective_apply]
    have hinv : cyclePred (by omega) (cycleSucc (by omega) x) = x := by
      apply Fin.ext; dsimp only [cyclePred, cycleSucc]
      have hx : x.val < n := x.isLt
      by_cases htop : x.val + 1 = n
      · have hn1 : n - 1 < n := by omega
        rw [htop, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hn1]; omega
      · have hx1 : x.val + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hx1]
        have hadd : x.val + 1 + n - 1 = x.val + n := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    rw [hinv]
  have hflip : (∑ x : Fin n, (h x - h (cycleSucc (by omega) x)) ^ 2) =
      ∑ x : Fin n, (h (cycleSucc (by omega) x) - h x) ^ 2 :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [hpred, hflip]
  ring

private lemma parseval_fin {n : ℕ} (hn : 0 < n) (f : Fin n → ℂ) :
    (∑ r : Fin n,
        ‖∑ x : Fin n, f x * Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ))‖ ^ 2) =
      (n : ℝ) * ∑ x : Fin n, ‖f x‖ ^ 2 := by
  have hnorm_sq : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hcomplex :
      ((∑ r : Fin n,
        ‖∑ x : Fin n, f x * Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (((n : ℝ) * ∑ x : Fin n, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [hnorm_sq]
    have hstar : ∀ r : Fin n,
        star (∑ x : Fin n, f x * Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ))) =
        ∑ y : Fin n, star (f y) * Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (y.val : ℂ) / (n : ℂ)) := by
      intro r
      rw [star_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', Complex.star_def, ← Complex.exp_conj]
      congr 1
      have harg : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * (r.val : ℂ) * (y.val : ℂ) / (n : ℂ)) =
          2 * Real.pi * Complex.I * (r.val : ℂ) * (y.val : ℂ) / (n : ℂ) := by
        have h1 : -2 * Real.pi * Complex.I * (r.val : ℂ) * (y.val : ℂ) / (n : ℂ) =
            ((-2 * Real.pi * (r.val : ℝ) * (y.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      rw [harg]
    simp_rw [hstar, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap2 : (∑ x : Fin n, ∑ r : Fin n, ∑ y : Fin n,
        f x * Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ)) *
          (star (f y) * Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (y.val : ℂ) / (n : ℂ)))) =
        ∑ x : Fin n, ∑ y : Fin n, f x * star (f y) *
          ∑ r : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((y.val - x.val : ℤ) : ℂ) * (r.val : ℂ) / (n : ℂ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hexp :
          Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (y.val : ℂ) / (n : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((y.val - x.val : ℤ) : ℂ) * (r.val : ℂ) / (n : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        f x * Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ)) *
            (star (f y) * Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (y.val : ℂ) / (n : ℂ)))
            = f x * star (f y) *
                (Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ)) *
                 Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (y.val : ℂ) / (n : ℂ))) := by ring
        _ = f x * star (f y) *
              Complex.exp (2 * Real.pi * Complex.I * ((y.val - x.val : ℤ) : ℂ) * (r.val : ℂ) / (n : ℂ)) := by
            rw [hexp]
    rw [hswap2]
    simp_rw [root_of_unity_sum_fin hn]
    have hdiag : ∀ x : Fin n,
        (∑ y : Fin n, f x * star (f y) * if (n : ℤ) ∣ ((y.val : ℤ) - (x.val : ℤ)) then (n : ℂ) else 0) =
          (n : ℂ) * (f x * star (f x)) := by
      intro x
      have heq : ∀ y : Fin n,
          ((n : ℤ) ∣ ((y.val : ℤ) - (x.val : ℤ))) ↔ y = x := by
        intro y
        constructor
        · rintro ⟨q, hq⟩
          have hx : x.val < n := x.isLt
          have hy : y.val < n := y.isLt
          have hq0 : q = 0 := by
            rcases lt_trichotomy q 0 with hlt | rfl | hgt <;> nlinarith
          rw [hq0, mul_zero] at hq
          exact Fin.ext (by omega)
        · rintro rfl; simp
      simp_rw [heq]
      rw [Finset.sum_eq_single x]
      · simp [mul_comm]
      · intro y _ hy; simp [hy]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [hdiag]
  exact Complex.ofReal_injective hcomplex

private lemma norm_exp_sub_one_sq (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  rw [Complex.exp_mul_I]
  have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hpyth := Real.sin_sq_add_cos_sq θ
  nlinarith

private lemma cos_two_pi_mul_div_le {n : ℕ} (hn : 3 ≤ n) {r : Fin n} (hr : r.val ≠ 0) :
    Real.cos (2 * Real.pi * (r.val : ℝ) / (n : ℝ)) ≤ Real.cos (2 * Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr1 : (1 : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ r.val)
  have hrn : (r.val : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 : (r.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (r.isLt : r.val + 1 ≤ n)
    linarith
  have hα_pos : 0 ≤ 2 * Real.pi / (n : ℝ) := by positivity
  have hα_le_pi : 2 * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    nlinarith [Real.pi_pos]
  by_cases hhalf : 2 * Real.pi * (r.val : ℝ) / (n : ℝ) ≤ Real.pi
  · refine Real.strictAntiOn_cos.antitoneOn ⟨hα_pos, hα_le_pi⟩ ⟨by positivity, hhalf⟩ ?_
    rw [div_le_div_iff_of_pos_right hn_pos]
    nlinarith [Real.pi_pos]
  · push Not at hhalf
    have hsym : Real.cos (2 * Real.pi * (r.val : ℝ) / (n : ℝ)) =
        Real.cos (2 * Real.pi - 2 * Real.pi * (r.val : ℝ) / (n : ℝ)) := by
      rw [Real.cos_two_pi_sub]
    rw [hsym]
    have h2 : 2 * Real.pi - 2 * Real.pi * (r.val : ℝ) / (n : ℝ) =
        2 * Real.pi * ((n : ℝ) - (r.val : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [h2]
    have hge1 : (1 : ℝ) ≤ (n : ℝ) - (r.val : ℝ) := by linarith
    have hle_pi : 2 * Real.pi * ((n : ℝ) - (r.val : ℝ)) / (n : ℝ) ≤ Real.pi := by
      rw [← h2]; linarith
    refine Real.strictAntiOn_cos.antitoneOn ⟨hα_pos, hα_le_pi⟩ ⟨by positivity, hle_pi⟩ ?_
    rw [div_le_div_iff_of_pos_right hn_pos]
    nlinarith [Real.pi_pos]

private lemma spectralGap_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    spectralGap (cycleGraph n) = 2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) ∧
    0 < spectralGap (cycleGraph n) := by
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hcos_lt : Real.cos (2 * Real.pi / (n : ℝ)) < 1 := by
    have h0 : (0 : ℝ) < 2 * Real.pi / (n : ℝ) := by positivity
    have hpi : 2 * Real.pi / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hn_rpos]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith [Real.pi_pos]
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi⟩ h0
    simpa [Real.cos_zero] using this
  have hval_pos : 0 < 2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) := by linarith
  -- Upper bound via cosine test function
  let hcos : Fin n → ℝ := fun x => Real.cos (2 * Real.pi * (x.val : ℝ) / (n : ℝ))
  have hcos_mean : ∑ x : Fin n, hcos x = 0 := by
    have hsum_exp : ∑ x : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x.val : ℂ) / (n : ℂ)) = 0 := by
      rw [root_of_unity_sum_fin hn_pos 1]
      have hndvd : ¬ ((n : ℤ) ∣ 1) := by
        rintro ⟨q, hq⟩
        rcases lt_trichotomy q 0 with hlt | rfl | hgt <;> nlinarith
      simp [hndvd]
    have hre := congrArg Complex.re hsum_exp
    rw [Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun x _ => ?_
    have harg : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x.val : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (x.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hcos_sq_ne : ∑ x : Fin n, (hcos x) ^ 2 ≠ 0 := by
    have hge : (1 : ℝ) ≤ ∑ x : Fin n, (hcos x) ^ 2 := by
      have h0 := Finset.single_le_sum (f := fun x : Fin n => (hcos x) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨0, hn_pos⟩ : Fin n))
      simpa [hcos] using h0
    linarith
  have hcos_lap : ∀ x : Fin n,
      finLaplacian (cycleGraph n) hcos x = 2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) * hcos x := by
    intro x
    unfold finLaplacian
    rw [cycleGraph_neighborFinset hn x, Finset.sum_pair (cycleSucc_ne_cyclePred hn x)]
    have hsucc : hcos (cycleSucc hn_pos x) =
        Real.cos (2 * Real.pi * (x.val : ℝ) / (n : ℝ) + 2 * Real.pi / (n : ℝ)) := by
      dsimp only [hcos, cycleSucc]
      by_cases htop : x.val + 1 = n
      · rw [htop, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
        have h2pi : 2 * Real.pi * (x.val : ℝ) / (n : ℝ) + 2 * Real.pi / (n : ℝ) = 2 * Real.pi := by
          have : (x.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast htop
          field_simp [hn_rpos.ne']; linarith
        rw [h2pi, Real.cos_two_pi]
      · have hlt : x.val + 1 < n := by have := x.isLt; omega
        rw [Nat.mod_eq_of_lt hlt]
        congr 1; push_cast; ring
    have hpred : hcos (cyclePred hn_pos x) =
        Real.cos (2 * Real.pi * (x.val : ℝ) / (n : ℝ) - 2 * Real.pi / (n : ℝ)) := by
      dsimp only [hcos, cyclePred]
      by_cases h0 : x.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.cast_zero, mul_zero,
          zero_div, zero_sub, Real.cos_neg]
        have harg : 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 2 * Real.pi - 2 * Real.pi / (n : ℝ) := by
          have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [this]; field_simp [hn_rpos.ne']
        rw [harg, Real.cos_two_pi_sub]
      · have h1 : x.val + n - 1 = (x.val - 1) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
        congr 1
        have : ((x.val - 1 : ℕ) : ℝ) = (x.val : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ x.val), Nat.cast_one]
        rw [this]; ring
    rw [hsucc, hpred, Real.cos_add, Real.cos_sub]
    dsimp only [hcos]
    ring
  have hcos_energy : finDirichletEnergy (cycleGraph n) hcos / ∑ x : Fin n, (hcos x) ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) := by
    rw [finDirichletEnergy_eq_inner]
    simp_rw [hcos_lap]
    have hfac : (∑ x : Fin n, hcos x * (2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) * hcos x)) =
        2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) * ∑ x : Fin n, (hcos x) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfac, mul_div_cancel_right₀ _ hcos_sq_ne]
  -- Lower bound via Parseval
  have hlower : 2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) ≤ spectralGap (cycleGraph n) := by
    unfold spectralGap
    refine le_csInf ⟨_, hcos, hcos_mean, hcos_sq_ne, rfl⟩ ?_
    rintro r ⟨h, hmean, hsq_ne, rfl⟩
    have hsq_pos : 0 < ∑ x : Fin n, (h x) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsq_ne.symm
    let hhat : Fin n → ℂ := fun r =>
      ∑ x : Fin n, (h x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ))
    have hparseval_h : ∑ r : Fin n, ‖hhat r‖ ^ 2 = (n : ℝ) * ∑ x : Fin n, (h x) ^ 2 := by
      have hp := parseval_fin hn_pos (fun x => (h x : ℂ))
      simpa [hhat, Complex.norm_real] using hp
    let dh : Fin n → ℂ := fun x => ((h (cycleSucc hn_pos x) - h x : ℝ) : ℂ)
    have hshift : ∀ r : Fin n,
        (∑ x : Fin n, dh x * Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ))) =
          (Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / (n : ℂ)) - 1) * hhat r := by
      intro r
      have hsplit : (∑ x : Fin n, dh x * Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ))) =
          (∑ x : Fin n, (h (cycleSucc hn_pos x) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ))) -
            hhat r := by
        dsimp only [dh, hhat]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by push_cast; ring
      rw [hsplit]
      have hreidx : (∑ x : Fin n, (h (cycleSucc hn_pos x) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / (n : ℂ)) * hhat r := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.ofBijective (cycleSucc hn_pos) (cycleSucc_bijective hn_pos)) _ _ ?_
        intro x
        rw [Equiv.ofBijective_apply]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 1
        dsimp only [cycleSucc]
        by_cases htop : x.val + 1 = n
        · rw [htop, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div]
          have hxn : (x.val : ℂ) = (n : ℂ) - 1 := by
            have : (x.val : ℂ) + 1 = (n : ℂ) := by exact_mod_cast htop
            linear_combination this
          have harg : -2 * Real.pi * Complex.I * (r.val : ℂ) * (x.val : ℂ) / (n : ℂ) =
              2 * Real.pi * Complex.I * (r.val : ℂ) / (n : ℂ) + ((-r.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            rw [hxn]; push_cast; field_simp [Nat.cast_ne_zero.mpr hn_pos.ne']; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          congr 1; ring
        · have hlt : x.val + 1 < n := by have := x.isLt; omega
          rw [Nat.mod_eq_of_lt hlt]
          congr 1; push_cast; ring
      rw [hreidx]; ring
    have hparseval_dh : (n : ℝ) * finDirichletEnergy (cycleGraph n) h =
        ∑ r : Fin n, 2 * (1 - Real.cos (2 * Real.pi * (r.val : ℝ) / (n : ℝ))) * ‖hhat r‖ ^ 2 := by
      rw [finDirichletEnergy_cycleGraph hn h]
      have hp := parseval_fin hn_pos dh
      have hrhs : (n : ℝ) * ∑ x : Fin n, (h (cycleSucc hn_pos x) - h x) ^ 2 =
          (n : ℝ) * ∑ x : Fin n, ‖dh x‖ ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun x _ => by
          dsimp only [dh]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hrhs, ← hp]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hshift r, norm_mul, mul_pow]
      have harg : 2 * Real.pi * Complex.I * (r.val : ℂ) / (n : ℂ) =
          ((2 * Real.pi * (r.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, norm_exp_sub_one_sq]
    have hhat0 : hhat ⟨0, hn_pos⟩ = 0 := by
      dsimp only [hhat]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
      rw [← Complex.ofReal_sum, hmean, Complex.ofReal_zero]
    have hineq : (n : ℝ) * (2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) * ∑ x : Fin n, (h x) ^ 2) ≤
        (n : ℝ) * finDirichletEnergy (cycleGraph n) h := by
      rw [hparseval_dh]
      have h1 : (n : ℝ) * (2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) * ∑ x : Fin n, (h x) ^ 2) =
          ∑ r : Fin n, 2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) * ‖hhat r‖ ^ 2 := by
        rw [← Finset.mul_sum, hparseval_h]; ring
      rw [h1]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr0 : r.val = 0
      · have hr : r = ⟨0, hn_pos⟩ := Fin.ext hr0
        rw [hr, hhat0]; simp
      · have hle := cos_two_pi_mul_div_le hn hr0
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hineq' : 2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) * ∑ x : Fin n, (h x) ^ 2 ≤
        finDirichletEnergy (cycleGraph n) h :=
      le_of_mul_le_mul_left hineq hn_rpos
    exact (le_div_iff₀ hsq_pos).mpr hineq'
  have hupper : spectralGap (cycleGraph n) ≤ 2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) := by
    rw [← hcos_energy]
    unfold spectralGap
    refine csInf_le ⟨0, ?_⟩ ⟨hcos, hcos_mean, hcos_sq_ne, rfl⟩
    rintro r ⟨f, _, _, rfl⟩
    exact div_nonneg (finDirichletEnergy_nonneg _ f) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have heq : spectralGap (cycleGraph n) = 2 * (1 - Real.cos (2 * Real.pi / (n : ℝ))) :=
    le_antisymm hupper hlower
  exact ⟨heq, heq ▸ hval_pos⟩

private lemma cycleProj_covering {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) :
    IsGraphCovering (cycleGraph (k * m)) (cycleGraph m) (cycleProj k m (by omega)) ∧
    HasConstantFiberCard (cycleProj k m (by omega)) k := by
  have hm_pos : 0 < m := by omega
  have hkm_ge3 : 3 ≤ k * m := by nlinarith
  have hkm_pos : 0 < k * m := by omega
  constructor
  · constructor
    · intro u v hadj
      have hv_mem : v ∈ (cycleGraph (k * m)).neighborFinset u :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      rw [cycleGraph_neighborFinset hkm_ge3 u, Finset.mem_insert, Finset.mem_singleton] at hv_mem
      rw [← SimpleGraph.mem_neighborFinset, cycleGraph_neighborFinset hm, Finset.mem_insert,
        Finset.mem_singleton]
      rcases hv_mem with rfl | rfl
      · left; ext; dsimp only [cycleProj, cycleSucc]
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m k), Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
      · right; ext; dsimp only [cycleProj, cyclePred]
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m k)]
        have hu : u.val < k * m := u.isLt
        have h1 : (u.val + k * m - 1) % m = (u.val % m + m - 1) % m := by
          have hsub : u.val + k * m - 1 = u.val + m - 1 + (k - 1) * m := by
            have : k * m = m + (k - 1) * m := by
              cases k with
              | zero => omega
              | succ k' => simp [Nat.succ_mul]; omega
            omega
          rw [hsub, Nat.add_mul_mod_self_right]
          have : u.val + m - 1 = (u.val % m + m - 1) + m * (u.val / m) := by
            have hdiv := Nat.div_add_mod u.val m
            omega
          rw [this, Nat.add_mul_mod_self_left]
        exact h1
    · intro u w hadj
      have hw_mem : w ∈ (cycleGraph m).neighborFinset (cycleProj k m hm_pos u) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      rw [cycleGraph_neighborFinset hm, Finset.mem_insert, Finset.mem_singleton] at hw_mem
      have hproj_succ : cycleProj k m hm_pos (cycleSucc hkm_pos u) = cycleSucc hm_pos (cycleProj k m hm_pos u) := by
        ext; dsimp only [cycleProj, cycleSucc]
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m k), Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
      have hproj_pred : cycleProj k m hm_pos (cyclePred hkm_pos u) = cyclePred hm_pos (cycleProj k m hm_pos u) := by
        ext; dsimp only [cycleProj, cyclePred]
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m k)]
        have hsub : u.val + k * m - 1 = u.val + m - 1 + (k - 1) * m := by
          cases k with
          | zero => omega
          | succ k' => simp [Nat.succ_mul]; omega
        rw [hsub, Nat.add_mul_mod_self_right]
        have : u.val + m - 1 = (u.val % m + m - 1) + m * (u.val / m) := by
          have hdiv := Nat.div_add_mod u.val m; omega
        rw [this, Nat.add_mul_mod_self_left]
      have hne_sp := cycleSucc_ne_cyclePred hm (cycleProj k m hm_pos u)
      rcases hw_mem with rfl | rfl
      · refine ⟨cycleSucc hkm_pos u, ⟨?_, hproj_succ⟩, ?_⟩
        · rw [← SimpleGraph.mem_neighborFinset, cycleGraph_neighborFinset hkm_ge3]; simp
        · rintro v ⟨hvadj, hvp⟩
          have hvmem : v ∈ (cycleGraph (k * m)).neighborFinset u :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hvadj
          rw [cycleGraph_neighborFinset hkm_ge3, Finset.mem_insert, Finset.mem_singleton] at hvmem
          rcases hvmem with rfl | rfl
          · rfl
          · exfalso; rw [hproj_pred] at hvp; exact hne_sp hvp.symm
      · refine ⟨cyclePred hkm_pos u, ⟨?_, hproj_pred⟩, ?_⟩
        · rw [← SimpleGraph.mem_neighborFinset, cycleGraph_neighborFinset hkm_ge3]; simp
        · rintro v ⟨hvadj, hvp⟩
          have hvmem : v ∈ (cycleGraph (k * m)).neighborFinset u :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hvadj
          rw [cycleGraph_neighborFinset hkm_ge3, Finset.mem_insert, Finset.mem_singleton] at hvmem
          rcases hvmem with rfl | rfl
          · exfalso; rw [hproj_succ] at hvp; exact hne_sp hvp
          · rfl
  · intro x
    let f : Fin k → Fin (k * m) := fun q =>
      ⟨q.val * m + x.val, by
        have hq : q.val + 1 ≤ k := q.isLt
        have hx : x.val < m := x.isLt
        nlinarith⟩
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ heq
      have hval : q₁.val * m + x.val = q₂.val * m + x.val := congrArg Fin.val heq
      exact Fin.ext (by nlinarith)
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · intro u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, cycleProj, Fin.ext_iff]
      constructor
      · rintro ⟨q, hq⟩
        rw [← hq]
        dsimp only [f]
        rw [Nat.mul_comm q.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
      · intro hmod
        have hq_lt : u.val / m < k := Nat.div_lt_of_lt_mul (by have := u.isLt; nlinarith)
        refine ⟨⟨u.val / m, hq_lt⟩, ?_⟩
        dsimp only [f]
        have hdiv := Nat.div_add_mod u.val m
        rw [hmod] at hdiv
        linarith
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma cycle_shrinkage {m : ℕ} (hm : 3 ≤ m) :
    (∀ k : ℕ, 1 ≤ k →
      IsGraphCovering (cycleGraph (k * m)) (cycleGraph m) (cycleProj k m (by omega)) ∧
      HasConstantFiberCard (cycleProj k m (by omega)) k ∧
      0 < spectralGap (cycleGraph (k * m))) ∧
    Filter.Tendsto (fun k : ℕ => spectralGap (cycleGraph (k * m))) Filter.atTop (nhds 0) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨hcov, hfib⟩ := cycleProj_covering hm hk
    exact ⟨hcov, hfib, (spectralGap_cycleGraph (by nlinarith : 3 ≤ k * m)).2⟩
  · have hev : (fun k : ℕ => spectralGap (cycleGraph (k * m))) =ᶠ[Filter.atTop]
        fun k : ℕ => 2 * (1 - Real.cos (2 * Real.pi / ((k * m : ℕ) : ℝ))) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
      exact (spectralGap_cycleGraph (by nlinarith : 3 ≤ k * m)).1
    rw [Filter.tendsto_congr' hev]
    have hdiv : Filter.Tendsto (fun k : ℕ => 2 * Real.pi / ((k * m : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (2 * Real.pi / (m : ℝ)) / (k : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine h1.congr fun k => ?_
      push_cast; ring
    have hcos := (Real.continuous_cos.tendsto 0).comp hdiv
    have hfinal := ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos).const_mul (2 : ℝ)
    simpa [Real.cos_zero] using hfinal

/-! ### Section 4: Cyclic cover twisted Laplacians (Part 3a) -/

private noncomputable def zmodChar (k : ℕ) (r a : ZMod k) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (a.val : ℂ) / (k : ℂ))

private lemma zmodChar_add {k : ℕ} [NeZero k] (r a b : ZMod k) :
    zmodChar k r (a + b) = zmodChar k r a * zmodChar k r b := by
  unfold zmodChar
  rw [← Complex.exp_add]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  set q : ℕ := (a.val + b.val) / k
  have hmod : (a + b).val = (a.val + b.val) % k := ZMod.val_add a b
  have hdiv : k * q + (a + b).val = a.val + b.val := by
    rw [hmod]; exact Nat.div_add_mod (a.val + b.val) k
  have hval' : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (k : ℂ) * (q : ℂ) := by
    have h2 : (k : ℂ) * (q : ℂ) + ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
      exact_mod_cast hdiv
    linear_combination h2
  have harg : 2 * Real.pi * Complex.I * (r.val : ℂ) * ((a + b).val : ℂ) / (k : ℂ) =
      (2 * Real.pi * Complex.I * (r.val : ℂ) * (a.val : ℂ) / (k : ℂ) +
        2 * Real.pi * Complex.I * (r.val : ℂ) * (b.val : ℂ) / (k : ℂ)) +
      ((-((r.val * q : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hval']; push_cast; field_simp [hk_ne]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma zmodChar_zero_right {k : ℕ} (r : ZMod k) : zmodChar k r 0 = 1 := by
  simp [zmodChar]

private lemma zmodChar_zero_left {k : ℕ} (a : ZMod k) : zmodChar k 0 a = 1 := by
  simp [zmodChar]

private lemma zmodChar_star {k : ℕ} [NeZero k] (r a : ZMod k) :
    star (zmodChar k r a) = zmodChar k r (-a) := by
  have h1 : zmodChar k r a * zmodChar k r (-a) = 1 := by
    rw [← zmodChar_add, add_neg_cancel, zmodChar_zero_right]
  have h2 : zmodChar k r a * star (zmodChar k r a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm : ‖zmodChar k r a‖ = 1 := by
      unfold zmodChar
      have harg : 2 * Real.pi * Complex.I * (r.val : ℂ) * (a.val : ℂ) / (k : ℂ) =
          ((2 * Real.pi * (r.val : ℝ) * (a.val : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp [hnorm]
  have hne : zmodChar k r a ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private lemma zmodChar_symm {k : ℕ} (r a : ZMod k) : zmodChar k r a = zmodChar k a r := by
  unfold zmodChar; congr 1; ring

private lemma zmodChar_mul_star_left {k : ℕ} [NeZero k] (r s a : ZMod k) :
    zmodChar k r a * star (zmodChar k s a) = zmodChar k (r - s) a := by
  rw [zmodChar_symm r a, zmodChar_symm s a, zmodChar_star, ← zmodChar_add, sub_eq_add_neg,
    zmodChar_symm]

private lemma sum_zmodChar {k : ℕ} [NeZero k] (r : ZMod k) :
    (∑ a : ZMod k, zmodChar k r a) = if r = 0 then (k : ℂ) else 0 := by
  have hk_pos : 0 < k := NeZero.pos k
  let e : Fin k ≃ ZMod k :=
    { toFun := fun x => (x.val : ZMod k)
      invFun := fun a => ⟨a.val, ZMod.val_lt a⟩
      left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt)
      right_inv := fun a => ZMod.natCast_zmod_val a }
  rw [← Fintype.sum_equiv e (fun x : Fin k => zmodChar k r (e x)) (fun a => zmodChar k r a) (fun _ => rfl)]
  have hterm : ∀ x : Fin k, zmodChar k r (e x) =
      Complex.exp (2 * Real.pi * Complex.I * ((r.val : ℤ) : ℂ) * (x.val : ℂ) / (k : ℂ)) := by
    intro x
    unfold zmodChar
    have hv : (e x).val = x.val := ZMod.val_natCast_of_lt x.isLt
    rw [hv]; push_cast; rfl
  simp_rw [hterm]
  rw [root_of_unity_sum_fin hk_pos (r.val : ℤ)]
  have hdvd_iff : ((k : ℤ) ∣ (r.val : ℤ)) ↔ r = 0 := by
    constructor
    · rintro ⟨q, hq⟩
      have hr_lt : r.val < k := ZMod.val_lt r
      have hq0 : q = 0 := by rcases lt_trichotomy q 0 with hlt | rfl | hgt <;> nlinarith
      rw [hq0, mul_zero] at hq
      have hv0 : r.val = 0 := by omega
      exact (ZMod.val_eq_zero r).mp hv0
    · rintro rfl; simp
  by_cases hr : r = 0
  · rw [if_pos (hdvd_iff.mpr hr), if_pos hr]
  · rw [if_neg (fun h => hr (hdvd_iff.mp h)), if_neg hr]

private noncomputable def fiberDFT {V : Type*} {k : ℕ} [NeZero k]
    (f : V × ZMod k → ℂ) (r : ZMod k) (u : V) : ℂ :=
  ∑ a : ZMod k, f (u, a) * star (zmodChar k r a)

private lemma fiberDFT_inv {V : Type*} {k : ℕ} [NeZero k] (f : V × ZMod k → ℂ) (u : V) (a : ZMod k) :
    (k : ℂ)⁻¹ * ∑ r : ZMod k, fiberDFT f r u * zmodChar k r a = f (u, a) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  unfold fiberDFT
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ b : ZMod k,
      (∑ r : ZMod k, f (u, b) * star (zmodChar k r b) * zmodChar k r a) =
        if b = a then (k : ℂ) * f (u, a) else 0 := by
    intro b
    have h1 : ∀ r : ZMod k,
        f (u, b) * star (zmodChar k r b) * zmodChar k r a = f (u, b) * zmodChar k (a - b) r := by
      intro r
      rw [zmodChar_star, mul_assoc, ← zmodChar_add, sub_eq_add_neg, add_comm a (-b), zmodChar_symm]
    simp_rw [h1, ← Finset.mul_sum, sum_zmodChar]
    by_cases hba : b = a
    · subst hba; simp [mul_comm]
    · have hne : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hba)
      simp [hba, hne]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ a]
  simp [hk_ne]

private lemma fiberDFT_parseval {V : Type*} [Fintype V] {k : ℕ} [NeZero k] (f : V × ZMod k → ℂ) :
    (∑ x : V × ZMod k, ‖f x‖ ^ 2) = (k : ℝ)⁻¹ * ∑ r : ZMod k, ∑ u : V, ‖fiberDFT f r u‖ ^ 2 := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hnorm_sq : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hc : ((∑ x : V × ZMod k, ‖f x‖ ^ 2 : ℝ) : ℂ) =
      (((k : ℝ)⁻¹ * ∑ r : ZMod k, ∑ u : V, ‖fiberDFT f r u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [hnorm_sq]
    rw [Fintype.sum_prod_type]
    have hper_u : ∀ u : V,
        (∑ r : ZMod k, fiberDFT f r u * star (fiberDFT f r u)) =
          (k : ℂ) * ∑ a : ZMod k, f (u, a) * star (f (u, a)) := by
      intro u
      unfold fiberDFT
      simp_rw [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : (∑ a : ZMod k, ∑ r : ZMod k, ∑ b : ZMod k,
          f (u, a) * star (zmodChar k r a) * (star (f (u, b)) * zmodChar k r b)) =
          ∑ a : ZMod k, ∑ b : ZMod k, f (u, a) * star (f (u, b)) *
            ∑ r : ZMod k, zmodChar k (b - a) r := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hch : star (zmodChar k r a) * zmodChar k r b = zmodChar k (b - a) r := by
          rw [zmodChar_star, ← zmodChar_add, sub_eq_add_neg, add_comm b (-a), zmodChar_symm]
        calc
          f (u, a) * star (zmodChar k r a) * (star (f (u, b)) * zmodChar k r b)
              = f (u, a) * star (f (u, b)) * (star (zmodChar k r a) * zmodChar k r b) := by ring
          _ = f (u, a) * star (f (u, b)) * zmodChar k (b - a) r := by rw [hch]
      rw [hswap]
      simp_rw [sum_zmodChar]
      have hdiag : ∀ a : ZMod k,
          (∑ b : ZMod k, f (u, a) * star (f (u, b)) * if b - a = 0 then (k : ℂ) else 0) =
            (k : ℂ) * (f (u, a) * star (f (u, a))) := by
        intro a
        have hiff : ∀ b : ZMod k, b - a = 0 ↔ b = a := fun b => sub_eq_zero
        simp_rw [hiff]
        rw [Finset.sum_eq_single a]
        · rw [if_pos rfl, mul_comm]
        · intro b _ hb; rw [if_neg hb, mul_zero]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [hdiag]
    conv_rhs => rw [Finset.sum_comm]
    simp_rw [hper_u, ← Finset.mul_sum]
    field_simp [hk_ne]
  exact Complex.ofReal_injective hc

private lemma voltageCover_covering {V : Type*} [DecidableEq V] {k : ℕ} [NeZero k] (G : SimpleGraph V)
    (α : V → V → ZMod k) (hskew : ∀ u v, α v u = -α u v) :
    IsGraphCovering (voltageCover G α hskew) G Prod.fst ∧
    HasConstantFiberCard (Prod.fst : V × ZMod k → V) k := by
  constructor
  · constructor
    · intro _ _ h; exact h.1
    · intro u w hadj
      refine ⟨(w, u.2 + α u.1 w), ⟨⟨hadj, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨v1, v2⟩ ⟨⟨_, hv2⟩, hv1⟩
      dsimp only at hv1 hv2
      subst hv1
      exact Prod.ext rfl hv2
  · intro x
    refine ⟨Finset.univ.image (fun a : ZMod k => (x, a)), ?_, ?_⟩
    · intro ⟨u1, u2⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨_, h1, _⟩ => h1.symm, fun h => ⟨u2, h.symm, rfl⟩⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_univ,
        ZMod.card k]

private lemma fiberDFT_complexLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} [NeZero k]
    (α : V → V → ZMod k) (hskew : ∀ u v, α v u = -α u v)
    (f : V × ZMod k → ℂ) (r : ZMod k) :
    fiberDFT (complexLaplacian (voltageCover G α hskew) f) r =
      twistedLaplacian G α r (fiberDFT f r) := by
  ext u
  unfold fiberDFT complexLaplacian twistedLaplacian
  have hnb : ∀ a : ZMod k,
      (∑ y ∈ (voltageCover G α hskew).neighborFinset (u, a), (f (u, a) - f y)) =
        ∑ v ∈ G.neighborFinset u, (f (u, a) - f (v, a + α u v)) := by
    intro a
    refine Finset.sum_bij (fun y _ => y.1)
      (fun y hy => (G.mem_neighborFinset u y.1).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hy).1)
      (fun y₁ hy₁ y₂ hy₂ heq => by
        have h1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hy₁).2
        have h2 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hy₂).2
        exact Prod.ext heq (by rw [h1, h2, heq]))
      (fun v hv => ⟨(v, a + α u v),
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨(G.mem_neighborFinset u v).mp hv, rfl⟩, rfl⟩)
      (fun y hy => by
        have h2 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hy).2
        have hy_eq : y = (y.1, a + α u y.1) := Prod.ext rfl h2
        conv_lhs => rw [hy_eq])
  simp_rw [hnb, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (α u v)) _ _ ?_
  intro a
  simp only [Equiv.coe_addRight]
  have hch : star (zmodChar k r a) = zmodChar k r (α u v) * star (zmodChar k r (a + α u v)) := by
    rw [zmodChar_star, zmodChar_star, ← zmodChar_add]
    congr 1
    ring
  rw [hch]
  unfold zmodChar
  ring

private lemma fiberDFT_quad_form {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} [NeZero k]
    (α : V → V → ZMod k) (hskew : ∀ u v, α v u = -α u v) (f : V × ZMod k → ℂ) :
    (∑ x : V × ZMod k, star (f x) * complexLaplacian (voltageCover G α hskew) f x) =
      (k : ℂ)⁻¹ * ∑ r : ZMod k, ∑ u : V, star (fiberDFT f r u) * twistedLaplacian G α r (fiberDFT f r) u := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  let g := complexLaplacian (voltageCover G α hskew) f
  have hper_u : ∀ u : V,
      (∑ r : ZMod k, star (fiberDFT f r u) * fiberDFT g r u) =
        (k : ℂ) * ∑ a : ZMod k, star (f (u, a)) * g (u, a) := by
    intro u
    unfold fiberDFT
    simp_rw [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ a : ZMod k, ∑ r : ZMod k, ∑ b : ZMod k,
        star (f (u, a)) * zmodChar k r a * (g (u, b) * star (zmodChar k r b))) =
        ∑ a : ZMod k, ∑ b : ZMod k, star (f (u, a)) * g (u, b) *
          ∑ r : ZMod k, zmodChar k (a - b) r := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hch : zmodChar k r a * star (zmodChar k r b) = zmodChar k (a - b) r := by
        rw [zmodChar_star, ← zmodChar_add, sub_eq_add_neg, zmodChar_symm]
      calc
        star (f (u, a)) * zmodChar k r a * (g (u, b) * star (zmodChar k r b))
            = star (f (u, a)) * g (u, b) * (zmodChar k r a * star (zmodChar k r b)) := by ring
        _ = star (f (u, a)) * g (u, b) * zmodChar k (a - b) r := by rw [hch]
    rw [hswap]
    simp_rw [sum_zmodChar]
    have hdiag : ∀ a : ZMod k,
        (∑ b : ZMod k, star (f (u, a)) * g (u, b) * if a - b = 0 then (k : ℂ) else 0) =
          (k : ℂ) * (star (f (u, a)) * g (u, a)) := by
      intro a
      have hiff : ∀ b : ZMod k, a - b = 0 ↔ b = a := fun b => by
        rw [sub_eq_zero, eq_comm]
      simp_rw [hiff]
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl, mul_comm]
      · intro b _ hb; rw [if_neg hb, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hdiag]
  have h1 : (∑ r : ZMod k, ∑ u : V, star (fiberDFT f r u) * twistedLaplacian G α r (fiberDFT f r) u) =
      (k : ℂ) * ∑ x : V × ZMod k, star (f x) * g x := by
    have hfl : ∀ r : ZMod k, twistedLaplacian G α r (fiberDFT f r) = fiberDFT g r := fun r =>
      (fiberDFT_complexLaplacian G α hskew f r).symm
    simp_rw [hfl]
    rw [Finset.sum_comm]
    simp_rw [hper_u, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
  rw [h1]
  field_simp [hk_ne]
  rfl

private lemma twistedLaplacian_conj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} [NeZero k]
    (α : V → V → ZMod k) (r : ZMod k) (ψ : V → ℂ) (u : V) :
    twistedLaplacian G α (-r) (fun v => star (ψ v)) u = star (twistedLaplacian G α r ψ u) := by
  unfold twistedLaplacian
  rw [star_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [star_sub, star_mul']
  have hch : Complex.exp (2 * Real.pi * Complex.I * ((-r).val : ℂ) * ((α u v).val : ℂ) / (k : ℂ)) =
      star (Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * ((α u v).val : ℂ) / (k : ℂ))) := by
    change zmodChar k (-r) (α u v) = star (zmodChar k r (α u v))
    rw [zmodChar_symm (-r), ← zmodChar_star, zmodChar_symm]
  rw [hch, mul_comm]

private lemma cyclic_cover_decomposition (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) [NeZero k]
    (α : V → V → ZMod k) (hskew : ∀ u v, α v u = -α u v) :
    IsGraphCovering (voltageCover G α hskew) G Prod.fst ∧
    HasConstantFiberCard (Prod.fst : V × ZMod k → V) k ∧
    (∀ μ : ℂ,
      (∃ f : V × ZMod k → ℂ, f ≠ 0 ∧ complexLaplacian (voltageCover G α hskew) f = μ • f) ↔
      (∃ r : ZMod k, ∃ ψ : V → ℂ, ψ ≠ 0 ∧ twistedLaplacian G α r ψ = μ • ψ)) ∧
    (∀ c : ℝ,
      (∀ f : V × ZMod k → ℝ, (∑ x, f x = 0) →
        c * (∑ x, (f x) ^ 2) ≤ finDirichletEnergy (voltageCover G α hskew) f) ↔
      (∀ h : V → ℝ, (∑ u, h u = 0) → c * (∑ u, (h u) ^ 2) ≤ finDirichletEnergy G h) ∧
      (∀ r : ZMod k, r ≠ 0 → ∀ ψ : V → ℂ,
        c * (∑ u, ‖ψ u‖ ^ 2) ≤ (∑ u, star (ψ u) * twistedLaplacian G α r ψ u).re)) := by
  obtain ⟨hcov, hfib⟩ := voltageCover_covering G α hskew
  have hk_pos : 0 < k := NeZero.pos k
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  refine ⟨hcov, hfib, ?_, ?_⟩
  · -- Spectrum union
    intro μ
    constructor
    · rintro ⟨f, hf_ne, heig⟩
      have hex : ∃ r : ZMod k, fiberDFT f r ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hf_ne
        ext ⟨u, a⟩
        rw [← fiberDFT_inv f u a]
        simp [hall]
      obtain ⟨r, hr_ne⟩ := hex
      refine ⟨r, fiberDFT f r, hr_ne, ?_⟩
      rw [← fiberDFT_complexLaplacian G α hskew f r, heig]
      ext u
      unfold fiberDFT
      simp [Finset.mul_sum, mul_assoc]
    · rintro ⟨r, ψ, hψ_ne, heig⟩
      let f : V × ZMod k → ℂ := fun x => ψ x.1 * zmodChar k r x.2
      have hf_dft : ∀ s : ZMod k, fiberDFT f s = if s = r then (k : ℂ) • ψ else 0 := by
        intro s
        ext u
        unfold fiberDFT
        have hterm : ∀ a : ZMod k, f (u, a) * star (zmodChar k s a) = ψ u * zmodChar k (r - s) a := by
          intro a; dsimp only [f]
          rw [mul_assoc, zmodChar_mul_star_left]
        simp_rw [hterm, ← Finset.mul_sum, sum_zmodChar]
        by_cases hsr : s = r
        · subst hsr; simp [mul_comm]
        · have hne : r - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsr)
          simp [hsr, hne]
      refine ⟨f, ?_, ?_⟩
      · intro hf0
        apply hψ_ne
        ext u
        have h0 := congrFun hf0 (u, 0)
        simpa [f, zmodChar_zero_right] using h0
      · ext ⟨u, a⟩
        rw [← fiberDFT_inv (complexLaplacian (voltageCover G α hskew) f) u a]
        simp_rw [fiberDFT_complexLaplacian G α hskew f, hf_dft]
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]
          have hlin : twistedLaplacian G α r ((k : ℂ) • ψ) u = (k : ℂ) * twistedLaplacian G α r ψ u := by
            unfold twistedLaplacian
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by simp [Pi.smul_apply]; ring
          rw [hlin, heig]
          simp only [Pi.smul_apply, smul_eq_mul, f]
          field_simp [hk_ne]
        · intro s _ hs; simp [hs, twistedLaplacian]
        · intro hr; exact absurd (Finset.mem_univ r) hr
  · -- Spectral gap characterization
    intro c
    have hreal_energy : ∀ f : V × ZMod k → ℝ,
        (finDirichletEnergy (voltageCover G α hskew) f : ℂ) =
          ∑ x : V × ZMod k, star ((f x : ℂ)) * complexLaplacian (voltageCover G α hskew) (fun y => (f y : ℂ)) x := by
      intro f
      rw [finDirichletEnergy_eq_inner]
      unfold finLaplacian complexLaplacian
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Complex.conj_ofReal]
    constructor
    · intro hcov_gap
      constructor
      · intro h hmean
        have hmean' : ∑ x : V × ZMod k, (h ∘ Prod.fst) x = 0 := by
          show ∑ x : V × ZMod k, h x.1 = 0
          rw [sum_comp_constant_fiber hfib h, hmean, mul_zero]
        have h1 := hcov_gap (h ∘ Prod.fst) hmean'
        dsimp only [Function.comp_apply] at h1
        obtain ⟨hpull, _, _⟩ := finite_cover_pullback (voltageCover G α hskew) G Prod.fst k hk_pos hcov hfib
        rw [(hpull h).1, (hpull h).2.1] at h1
        have h2 : (k : ℝ) * (c * ∑ u : V, (h u) ^ 2) ≤ (k : ℝ) * finDirichletEnergy G h := by linarith
        exact le_of_mul_le_mul_left h2 hk_rpos
      · intro r hr0 ψ
        -- Split into Re and Im of the lifted complex mode g(u, a) = ψ u * zmodChar k r a
        let g : V × ZMod k → ℂ := fun x => ψ x.1 * zmodChar k r x.2
        let fRe : V × ZMod k → ℝ := fun x => (g x).re
        let fIm : V × ZMod k → ℝ := fun x => (g x).im
        have hsum_g : ∑ x : V × ZMod k, g x = 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun u _ => ?_
          dsimp only [g]
          rw [← Finset.mul_sum, sum_zmodChar, if_neg hr0, mul_zero]
        have hmean_re : ∑ x : V × ZMod k, fRe x = 0 := by
          have := congrArg Complex.re hsum_g; simpa [fRe] using this
        have hmean_im : ∑ x : V × ZMod k, fIm x = 0 := by
          have := congrArg Complex.im hsum_g; simpa [fIm] using this
        have hsum_norm : (∑ x : V × ZMod k, (fRe x) ^ 2) + (∑ x : V × ZMod k, (fIm x) ^ 2) =
            (k : ℝ) * ∑ u : V, ‖ψ u‖ ^ 2 := by
          rw [← Finset.sum_add_distrib]
          have hpt : ∀ x : V × ZMod k, (fRe x) ^ 2 + (fIm x) ^ 2 = ‖g x‖ ^ 2 := fun x => by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp only [fRe, fIm]; ring
          simp_rw [hpt, Fintype.sum_prod_type]
          have hnorm_g : ∀ u : V, ∑ a : ZMod k, ‖g (u, a)‖ ^ 2 = (k : ℝ) * ‖ψ u‖ ^ 2 := by
            intro u
            have h1 : ∀ a : ZMod k, ‖g (u, a)‖ ^ 2 = ‖ψ u‖ ^ 2 := by
              intro a; dsimp only [g]
              rw [norm_mul]
              have hch : ‖zmodChar k r a‖ = 1 := by
                unfold zmodChar
                have harg : 2 * Real.pi * Complex.I * (r.val : ℂ) * (a.val : ℂ) / (k : ℂ) =
                    ((2 * Real.pi * (r.val : ℝ) * (a.val : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [harg, Complex.norm_exp_ofReal_mul_I]
              rw [hch, mul_one]
            simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card k, nsmul_eq_mul]
          simp_rw [hnorm_g, ← Finset.mul_sum]
        have henergy_sum : finDirichletEnergy (voltageCover G α hskew) fRe +
            finDirichletEnergy (voltageCover G α hskew) fIm =
            (k : ℝ) * (∑ u : V, star (ψ u) * twistedLaplacian G α r ψ u).re := by
          have hcomplex_eq :
              ((finDirichletEnergy (voltageCover G α hskew) fRe +
                finDirichletEnergy (voltageCover G α hskew) fIm : ℝ) : ℂ).re =
              (∑ x : V × ZMod k, star (g x) * complexLaplacian (voltageCover G α hskew) g x).re := by
            have h1 := hreal_energy fRe
            have h2 := hreal_energy fIm
            rw [Complex.ofReal_re]
            have hre1 : finDirichletEnergy (voltageCover G α hskew) fRe =
                (∑ x : V × ZMod k, star ((fRe x : ℂ)) * complexLaplacian (voltageCover G α hskew) (fun y => (fRe y : ℂ)) x).re := by
              rw [← h1, Complex.ofReal_re]
            have hre2 : finDirichletEnergy (voltageCover G α hskew) fIm =
                (∑ x : V × ZMod k, star ((fIm x : ℂ)) * complexLaplacian (voltageCover G α hskew) (fun y => (fIm y : ℂ)) x).re := by
              rw [← h2, Complex.ofReal_re]
            rw [hre1, hre2, ← Complex.add_re]
            have hg_decomp : ∀ y, g y = (fRe y : ℂ) + (fIm y : ℂ) * Complex.I := fun y =>
              (Complex.re_add_im (g y)).symm
            have hlap_decomp : ∀ x, complexLaplacian (voltageCover G α hskew) g x =
                complexLaplacian (voltageCover G α hskew) (fun y => (fRe y : ℂ)) x +
                complexLaplacian (voltageCover G α hskew) (fun y => (fIm y : ℂ)) x * Complex.I := by
              intro x; unfold complexLaplacian
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => by rw [hg_decomp x, hg_decomp y]; ring
            have hstar_g : ∀ x, star (g x) = (fRe x : ℂ) - (fIm x : ℂ) * Complex.I := by
              intro x; conv_lhs => rw [hg_decomp x]
              simp [Complex.conj_ofReal, Complex.conj_I]; ring
            have hreal_part : ∀ (a b c d : ℝ),
                (((a : ℂ) - (b : ℂ) * Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I)).re = a * c + b * d := by
              intro a b c d; simp
            rw [Complex.add_re, Complex.re_sum, Complex.re_sum, Complex.re_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hstar_g x, hlap_decomp x]
            have hre_lap : complexLaplacian (voltageCover G α hskew) (fun y => (fRe y : ℂ)) x =
                (finLaplacian (voltageCover G α hskew) fRe x : ℂ) := by
              unfold complexLaplacian finLaplacian; push_cast; rfl
            have him_lap : complexLaplacian (voltageCover G α hskew) (fun y => (fIm y : ℂ)) x =
                (finLaplacian (voltageCover G α hskew) fIm x : ℂ) := by
              unfold complexLaplacian finLaplacian; push_cast; rfl
            rw [hre_lap, him_lap, hreal_part]
            simp [Complex.conj_ofReal]
          rw [Complex.ofReal_re] at hcomplex_eq
          rw [hcomplex_eq, fiberDFT_quad_form G α hskew g]
          have hgdft : ∀ s : ZMod k, fiberDFT g s = if s = r then (k : ℂ) • ψ else 0 := by
            intro s; ext u; unfold fiberDFT
            have hterm : ∀ a : ZMod k, g (u, a) * star (zmodChar k s a) = ψ u * zmodChar k (r - s) a := by
              intro a; dsimp only [g]
              rw [mul_assoc, zmodChar_mul_star_left]
            simp_rw [hterm, ← Finset.mul_sum, sum_zmodChar]
            by_cases hsr : s = r
            · subst hsr; simp [mul_comm]
            · have hne : r - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsr)
              simp [hsr, hne]
          simp_rw [hgdft]
          rw [Finset.sum_eq_single r]
          · simp only [↓reduceIte]
            have hlin : ∀ u : V,
                star (((k : ℂ) • ψ) u) * twistedLaplacian G α r ((k : ℂ) • ψ) u =
                  (k : ℂ) ^ 2 * (star (ψ u) * twistedLaplacian G α r ψ u) := by
              intro u
              have htl : twistedLaplacian G α r ((k : ℂ) • ψ) u = (k : ℂ) * twistedLaplacian G α r ψ u := by
                unfold twistedLaplacian; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => by simp [Pi.smul_apply]; ring
              rw [htl]; simp [Pi.smul_apply]; ring
            simp_rw [hlin, ← Finset.mul_sum]
            have hsimp : (k : ℂ)⁻¹ * ((k : ℂ) ^ 2 * ∑ u : V, star (ψ u) * twistedLaplacian G α r ψ u) =
                ((k : ℝ) : ℂ) * ∑ u : V, star (ψ u) * twistedLaplacian G α r ψ u := by
              push_cast; field_simp [hk_ne]
            rw [hsimp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          · intro s _ hs; simp [hs]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        have h1 := hcov_gap fRe hmean_re
        have h2 := hcov_gap fIm hmean_im
        have hadd : c * ((∑ x : V × ZMod k, (fRe x) ^ 2) + ∑ x : V × ZMod k, (fIm x) ^ 2) ≤
            finDirichletEnergy (voltageCover G α hskew) fRe + finDirichletEnergy (voltageCover G α hskew) fIm := by
          linarith
        rw [hsum_norm, henergy_sum] at hadd
        have hcomb : (k : ℝ) * (c * ∑ u : V, ‖ψ u‖ ^ 2) ≤
            (k : ℝ) * (∑ u : V, star (ψ u) * twistedLaplacian G α r ψ u).re := by
          linarith
        exact le_of_mul_le_mul_left hcomb hk_rpos
    · rintro ⟨hbase, htwist⟩ f hmean
      let fc : V × ZMod k → ℂ := fun x => (f x : ℂ)
      have hquad := fiberDFT_quad_form G α hskew fc
      have henergy_eq : finDirichletEnergy (voltageCover G α hskew) f =
          (k : ℝ)⁻¹ * ∑ r : ZMod k,
            (∑ u : V, star (fiberDFT fc r u) * twistedLaplacian G α r (fiberDFT fc r) u).re := by
        have hre := congrArg Complex.re (hreal_energy f)
        rw [Complex.ofReal_re, hquad] at hre
        have hinv : ((k : ℂ)⁻¹ : ℂ) = (((k : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum] at hre
        exact hre
      have hnorm_eq : ∑ x : V × ZMod k, (f x) ^ 2 =
          (k : ℝ)⁻¹ * ∑ r : ZMod k, ∑ u : V, ‖fiberDFT fc r u‖ ^ 2 := by
        have hp := fiberDFT_parseval fc
        have hlhs : ∑ x : V × ZMod k, ‖fc x‖ ^ 2 = ∑ x : V × ZMod k, (f x) ^ 2 :=
          Finset.sum_congr rfl fun x _ => by simp [fc, Complex.norm_real]
        rw [← hlhs]; exact hp
      rw [henergy_eq, hnorm_eq, mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
      by_cases hr0 : r = 0
      · subst hr0
        let h0 : V → ℝ := fun u => ∑ a : ZMod k, f (u, a)
        have hdft0 : ∀ u : V, fiberDFT fc 0 u = (h0 u : ℂ) := by
          intro u; unfold fiberDFT; dsimp only [fc, h0]
          simp [zmodChar_zero_left]
        have hmean0 : ∑ u : V, h0 u = 0 := by
          dsimp only [h0]; rw [← Fintype.sum_prod_type]; exact hmean
        have h0_norm : ∑ u : V, ‖fiberDFT fc 0 u‖ ^ 2 = ∑ u : V, (h0 u) ^ 2 :=
          Finset.sum_congr rfl fun u _ => by rw [hdft0 u]; simp [Complex.norm_real]
        have h0_en : (∑ u : V, star (fiberDFT fc 0 u) * twistedLaplacian G α 0 (fiberDFT fc 0) u).re =
            finDirichletEnergy G h0 := by
          rw [finDirichletEnergy_eq_inner]
          have htl0 : ∀ u : V, twistedLaplacian G α 0 (fiberDFT fc 0) u = (finLaplacian G h0 u : ℂ) := by
            intro u; unfold twistedLaplacian finLaplacian
            simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
              one_mul, hdft0]
            push_cast; rfl
          simp_rw [hdft0, htl0]
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun u _ => by simp [Complex.conj_ofReal]
        rw [h0_norm, h0_en]
        exact hbase h0 hmean0
      · exact htwist r hr0 (fiberDFT fc r)

/-! ### Section 5: Weighted finite-volume lifting theorem (Part 3b) -/

private lemma summable_mul_of_eventuallyConst {V : Type*} {μ f : V → ℝ}
    (hμ : Summable μ) (hf : IsEventuallyConst f) :
    Summable (fun x => μ x * f x) := by
  rcases hf with ⟨c, S, hS⟩
  have hdiff : Summable (fun x => μ x * f x - μ x * c) :=
    summable_of_ne_finset_zero (s := S) (fun x hx => by rw [hS x hx, sub_self])
  have hadd := hdiff.add (hμ.mul_right c)
  exact hadd.congr fun x => by ring

private lemma summable_mul_sq_of_eventuallyConst {V : Type*} {μ f : V → ℝ}
    (hμ : Summable μ) (hf : IsEventuallyConst f) :
    Summable (fun x => μ x * (f x) ^ 2) := by
  rcases hf with ⟨c, S, hS⟩
  exact summable_mul_of_eventuallyConst hμ ⟨c ^ 2, S, fun x hx => by dsimp only; rw [hS x hx]⟩

private lemma summable_comp_constant_fiber {Vh V : Type*} {p : Vh → V} {k : ℕ}
    (hfiber : HasConstantFiberCard p k) {μ : V → ℝ} (hμ_nn : ∀ x, 0 ≤ μ x) (hμ : Summable μ) :
    Summable (fun u : Vh => μ (p u)) := by
  classical
  let e : Vh ≃ Σ x : V, {u : Vh // p u = x} :=
    { toFun := fun u => ⟨p u, ⟨u, rfl⟩⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, ⟨u, hu⟩⟩ => by subst hu; rfl }
  have : ∀ x : V, Fintype {u : Vh // p u = x} := fun x =>
    let F := (hfiber x).choose
    Fintype.ofFinset F (fun u => (hfiber x).choose_spec.1 u)
  rw [← e.symm.summable_iff]
  refine (summable_sigma_of_nonneg
    (f := fun s : Σ x : V, {u : Vh // p u = x} => μ (p (e.symm s)))
    (fun s => hμ_nn (p (e.symm s)))).mpr ⟨fun x => (hasSum_fintype _).summable, ?_⟩
  have hfiber_sum : ∀ x : V, (∑' u : {u : Vh // p u = x}, μ (p (e.symm ⟨x, u⟩))) = (k : ℝ) * μ x := by
    intro x
    let F := (hfiber x).choose
    have hF_mem : ∀ u, u ∈ F ↔ p u = x := (hfiber x).choose_spec.1
    have hF_card : F.card = k := (hfiber x).choose_spec.2
    rw [tsum_fintype]
    have h1 : ∀ u : {u : Vh // p u = x}, μ (p (e.symm ⟨x, u⟩)) = μ x := fun u => congrArg μ u.2
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card {u : Vh // p u = x} = k := by
      have hcard_eq : Fintype.card {u : Vh // p u = x} = F.card := by
        rw [← Fintype.card_coe F]
        exact Fintype.card_congr ⟨fun u => ⟨u.1, (hF_mem u.1).mpr u.2⟩,
          fun u => ⟨u.1, (hF_mem u.1).mp u.2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [hcard_eq, hF_card]
    rw [hcard]
  simp_rw [hfiber_sum]
  exact hμ.mul_left (k : ℝ)

private lemma tsum_fiber_eq {Vh V : Type*} {p : Vh → V} {k : ℕ}
    (hfiber : HasConstantFiberCard p k) {F : Vh → ℝ} (_hF_nn : ∀ u, 0 ≤ F u) (hF : Summable F) :
    (∑' u : Vh, F u) = ∑' x : V, ∑ u ∈ (hfiber x).choose, F u := by
  classical
  let e : Vh ≃ Σ x : V, {u : Vh // u ∈ (hfiber x).choose} :=
    { toFun := fun u => ⟨p u, ⟨u, ((hfiber (p u)).choose_spec.1 u).mpr rfl⟩⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, ⟨u, hu⟩⟩ => by
        have hp : p u = x := ((hfiber x).choose_spec.1 u).mp hu
        subst hp; rfl }
  have hs : Summable (fun s : Σ x : V, {u : Vh // u ∈ (hfiber x).choose} => F s.2.1) :=
    e.symm.summable_iff.mpr hF
  rw [← e.symm.tsum_eq]
  simp only [e, Equiv.coe_fn_symm_mk]
  rw [hs.tsum_sigma' (fun x => (hasSum_fintype _).summable)]
  congr 1; ext x
  rw [tsum_fintype, ← Finset.sum_coe_sort ((hfiber x).choose)]

private lemma weighted_pushforward_ineq {Vh V : Type*} {Gh : SimpleGraph Vh} {G : SimpleGraph V}
    [∀ u, Fintype (Gh.neighborSet u)] [∀ v, Fintype (G.neighborSet v)]
    {p : Vh → V} {k : ℕ} (hc : IsGraphCovering Gh G p) (hfiber : HasConstantFiberCard p k)
    {μ : V → ℝ} (hμ_pos : ∀ x, 0 < μ x) (hμ : Summable μ)
    {w : V → V → ℝ} (hw_nn : ∀ x y, 0 ≤ w x y)
    {h : Vh → ℝ} (hh_ec : IsEventuallyConst h) :
    let g : V → ℝ := fun x => Real.sqrt (∑ u ∈ (hfiber x).choose, (h u) ^ 2)
    IsEventuallyConst g ∧
    (∑' x : V, μ x * (g x) ^ 2) = ∑' u : Vh, μ (p u) * (h u) ^ 2 ∧
    weightedDirichletEnergy G w g ≤ weightedDirichletEnergy Gh (fun u v => w (p u) (p v)) h := by
  classical
  intro g
  rcases hh_ec with ⟨c, S, hS⟩
  have hg_ec : IsEventuallyConst g := by
    refine ⟨Real.sqrt ((k : ℝ) * c ^ 2), S.image p, fun x hx => ?_⟩
    dsimp only [g]
    congr 1
    have hconst : ∀ u ∈ (hfiber x).choose, (h u) ^ 2 = c ^ 2 := by
      intro u hu
      have huS : u ∉ S := fun hmem => hx (Finset.mem_image.mpr ⟨u, hmem, ((hfiber x).choose_spec.1 u).mp hu⟩)
      rw [hS u huS]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, (hfiber x).choose_spec.2, nsmul_eq_mul]
  have hμh : Summable (fun u : Vh => μ (p u)) :=
    summable_comp_constant_fiber hfiber (fun x => (hμ_pos x).le) hμ
  have hnorm : (∑' x : V, μ x * (g x) ^ 2) = ∑' u : Vh, μ (p u) * (h u) ^ 2 := by
    rw [tsum_fiber_eq hfiber (fun u => mul_nonneg (hμ_pos (p u)).le (sq_nonneg _))
      (summable_mul_sq_of_eventuallyConst hμh ⟨c, S, hS⟩)]
    congr 1; ext x
    dsimp only [g]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [((hfiber x).choose_spec.1 u).mp hu]
  -- Energy inequality via finite enclosing sets B and Bh
  let B0 : Finset V := S.image p
  let B : Finset V := B0 ∪ B0.biUnion (fun x => G.neighborFinset x)
  let Bh : Finset Vh := B.biUnion (fun x => (hfiber x).choose)
  have hB : ∀ x ∈ B0, x ∈ B ∧ ∀ y ∈ G.neighborFinset x, y ∈ B := fun x hx =>
    ⟨Finset.mem_union_left _ hx, fun y hy => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)⟩
  have hBh : ∀ u ∈ S, u ∈ Bh ∧ ∀ v ∈ Gh.neighborFinset u, v ∈ Bh := by
    intro u hu
    have hpu : p u ∈ B0 := Finset.mem_image_of_mem p hu
    refine ⟨Finset.mem_biUnion.mpr ⟨p u, (hB _ hpu).1, ((hfiber (p u)).choose_spec.1 u).mpr rfl⟩,
      fun v hv => ?_⟩
    have hpv : p v ∈ B := (hB _ hpu).2 (p v) ((G.mem_neighborFinset _ _).mpr
      (hc.map_adj ((Gh.mem_neighborFinset u v).mp hv)))
    exact Finset.mem_biUnion.mpr ⟨p v, hpv, ((hfiber (p v)).choose_spec.1 v).mpr rfl⟩
  have hge_ec_B0 : ∀ x ∉ B0, g x = Real.sqrt ((k : ℝ) * c ^ 2) := by
    intro x hx
    dsimp only [g]
    congr 1
    have hconst : ∀ u ∈ (hfiber x).choose, (h u) ^ 2 = c ^ 2 := fun u hu => by
      have huS : u ∉ S := fun hmem => hx (Finset.mem_image.mpr ⟨u, hmem, ((hfiber x).choose_spec.1 u).mp hu⟩)
      rw [hS u huS]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, (hfiber x).choose_spec.2, nsmul_eq_mul]
  have hen : weightedDirichletEnergy G w g ≤ weightedDirichletEnergy Gh (fun u v => w (p u) (p v)) h := by
    rw [weightedDirichletEnergy_eq_sum G w hge_ec_B0 hB,
      weightedDirichletEnergy_eq_sum Gh (fun u v => w (p u) (p v)) hS hBh]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hedge : ∀ x ∈ B, ∀ y : {y : V // y ∈ G.neighborFinset x},
        w x y.1 * (g x - g y.1) ^ 2 ≤
          ∑ u ∈ ((hfiber x).choose).attach,
            w x y.1 * (h u.1 - h (liftNeighbor hc u.1 y.1
              (by rw [((hfiber x).choose_spec.1 u.1).mp u.2]; exact (G.mem_neighborFinset x y.1).mp y.2))) ^ 2 := by
      intro x _ ⟨y, hy⟩
      have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn x y)
      let Fx := (hfiber x).choose
      have hgx : g x = Real.sqrt (∑ u ∈ Fx.attach, (h u.1) ^ 2) := by
        dsimp only [g, Fx]
        rw [Finset.sum_attach (s := (hfiber x).choose) (f := fun u => (h u) ^ 2)]
      have hgy : g y = Real.sqrt (∑ u ∈ Fx.attach,
          (h (liftNeighbor hc u.1 y (by rw [((hfiber x).choose_spec.1 u.1).mp u.2]; exact hxy))) ^ 2) := by
        dsimp only [g]
        congr 1
        symm
        refine Finset.sum_bij
          (fun u _ => liftNeighbor hc u.1 y (by rw [((hfiber x).choose_spec.1 u.1).mp u.2]; exact hxy))
          (fun u _ => ((hfiber y).choose_spec.1 _).mpr (liftNeighbor_proj hc u.1 y _))
          (fun u₁ _ u₂ _ heq => by
            have hp1 : p u₁.1 = x := ((hfiber x).choose_spec.1 u₁.1).mp u₁.2
            have hp2 : p u₂.1 = x := ((hfiber x).choose_spec.1 u₂.1).mp u₂.2
            have hadj1 := (liftNeighbor_adj hc u₁.1 y (by rw [hp1]; exact hxy)).symm
            have hadj2 : Gh.Adj (liftNeighbor hc u₁.1 y (by rw [hp1]; exact hxy)) u₂.1 := by
              rw [heq]; exact (liftNeighbor_adj hc u₂.1 y (by rw [hp2]; exact hxy)).symm
            have h1 := liftNeighbor_unique hc
              (by rw [liftNeighbor_proj hc u₁.1 y _]; exact hxy.symm) hadj1 hp1
            have h2 := liftNeighbor_unique hc
              (by rw [liftNeighbor_proj hc u₁.1 y _]; exact hxy.symm) hadj2 hp2
            exact Subtype.ext (h1.trans h2.symm))
          (fun v hv => by
            have hpv : p v = y := ((hfiber y).choose_spec.1 v).mp hv
            have hvx : G.Adj (p v) x := by rw [hpv]; exact hxy.symm
            let u := liftNeighbor hc v x hvx
            have huFx : u ∈ Fx := ((hfiber x).choose_spec.1 u).mpr (liftNeighbor_proj hc v x hvx)
            refine ⟨⟨u, huFx⟩, Finset.mem_attach _ _, ?_⟩
            exact (liftNeighbor_unique hc (by rw [liftNeighbor_proj hc v x hvx]; exact hxy)
              (liftNeighbor_adj hc v x hvx).symm hpv).symm)
          (fun _ _ => rfl)
      rw [hgx, hgy]
      exact l2_reverse_triangle_sq Fx.attach (fun u => h u.1)
        (fun u => h (liftNeighbor hc u.1 y (by rw [((hfiber x).choose_spec.1 u.1).mp u.2]; exact hxy)))
    calc
      ∑ x ∈ B, ∑ y ∈ G.neighborFinset x, w x y * (g x - g y) ^ 2
          = ∑ x ∈ B, ∑ y ∈ (G.neighborFinset x).attach, w x y.1 * (g x - g y.1) ^ 2 :=
            Finset.sum_congr rfl fun x _ => (Finset.sum_attach _ _).symm
      _ ≤ ∑ x ∈ B, ∑ y ∈ (G.neighborFinset x).attach,
            ∑ u ∈ ((hfiber x).choose).attach,
              w x y.1 * (h u.1 - h (liftNeighbor hc u.1 y.1
                (by rw [((hfiber x).choose_spec.1 u.1).mp u.2]; exact (G.mem_neighborFinset x y.1).mp y.2))) ^ 2 :=
            Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y _ => hedge x hx y
      _ = ∑ x ∈ B, ∑ u ∈ ((hfiber x).choose).attach,
            ∑ y ∈ (G.neighborFinset x).attach,
              w x y.1 * (h u.1 - h (liftNeighbor hc u.1 y.1
                (by rw [((hfiber x).choose_spec.1 u.1).mp u.2]; exact (G.mem_neighborFinset x y.1).mp y.2))) ^ 2 :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x ∈ B, ∑ u ∈ (hfiber x).choose,
            ∑ v ∈ Gh.neighborFinset u, w (p u) (p v) * (h u - h v) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_attach ((hfiber x).choose)]
            refine Finset.sum_congr rfl fun ⟨u, hu⟩ _ => ?_
            have hpu : p u = x := ((hfiber x).choose_spec.1 u).mp hu
            rw [sum_neighborFinset_cover hc u (fun v => w (p u) (p v) * (h u - h v) ^ 2)]
            subst hpu
            refine Finset.sum_congr rfl fun ⟨y, hy⟩ _ => by rw [liftNeighbor_proj hc u y]
      _ = ∑ u ∈ Bh, ∑ v ∈ Gh.neighborFinset u, w (p u) (p v) * (h u - h v) ^ 2 := by
            symm
            refine Finset.sum_biUnion fun x₁ _ x₂ _ hne => ?_
            change Disjoint (hfiber x₁).choose (hfiber x₂).choose
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            exact hne ((((hfiber x₁).choose_spec.1 u).mp hu1).symm.trans
              (((hfiber x₂).choose_spec.1 u).mp hu2))
  exact ⟨hg_ec, hnorm, hen⟩

private lemma weighted_finite_volume_lifting (Vh V : Type) (Gh : SimpleGraph Vh) (G : SimpleGraph V)
    [∀ u, Fintype (Gh.neighborSet u)] [∀ v, Fintype (G.neighborSet v)]
    (p : Vh → V) (k : ℕ) (μ : V → ℝ) (w : V → V → ℝ) (K : Finset V) (c_end : ℝ)
    (hk : 0 < k) (hc : IsGraphCovering Gh G p) (hfiber : HasConstantFiberCard p k)
    (hconn : Gh.Connected) (hμ_pos : ∀ x, 0 < μ x) (hμ : Summable μ)
    (hw_symm : ∀ x y, w x y = w y x) (hw_nn : ∀ x y, 0 ≤ w x y)
    (hw_pos : ∀ x y, G.Adj x y → 0 < w x y) (hc_end : 0 < c_end)
    (hend : ∀ h : V → ℝ, IsEventuallyConst h → (∀ x ∈ K, h x = 0) →
      c_end * (∑' x : V, μ x * (h x) ^ 2) ≤ weightedDirichletEnergy G w h) :
    ∃ ch : ℝ, 0 < ch ∧
      ∀ f : Vh → ℝ, IsEventuallyConst f → (∑' u : Vh, μ (p u) * f u = 0) →
        ch * (∑' u : Vh, μ (p u) * (f u) ^ 2) ≤
          weightedDirichletEnergy Gh (fun u v => w (p u) (p v)) f := by
  classical
  let μh : Vh → ℝ := fun u => μ (p u)
  let wh : Vh → Vh → ℝ := fun u v => w (p u) (p v)
  have hμh_pos : ∀ u, 0 < μh u := fun u => hμ_pos (p u)
  have hμh_sum : Summable μh := summable_comp_constant_fiber hfiber (fun x => (hμ_pos x).le) hμ
  -- Case K = ∅: end gap already applies everywhere
  by_cases hK : K.Nonempty
  · let Kh : Finset Vh := K.biUnion (fun x => (hfiber x).choose)
    have hKh_mem : ∀ u : Vh, u ∈ Kh ↔ p u ∈ K := by
      intro u
      simp only [Kh, Finset.mem_biUnion]
      constructor
      · rintro ⟨x, hxK, huFx⟩
        rw [((hfiber x).choose_spec.1 u).mp huFx]; exact hxK
      · intro hpuK
        exact ⟨p u, hpuK, ((hfiber (p u)).choose_spec.1 u).mpr rfl⟩
    have hKh_ne : Kh.Nonempty := by
      obtain ⟨x0, hx0⟩ := hK
      have hne : (hfiber x0).choose.Nonempty := Finset.card_pos.mp (by rw [(hfiber x0).choose_spec.2]; exact hk)
      obtain ⟨u0, hu0⟩ := hne
      exact ⟨u0, (hKh_mem u0).mpr (by rw [((hfiber x0).choose_spec.1 u0).mp hu0]; exact hx0)⟩
    obtain ⟨u0, hu0⟩ := hKh_ne
    -- Build finite connected core Ch containing Kh via walks from u0
    let walkTo : ∀ u : Vh, Gh.Walk u0 u := fun u => (hconn u0 u).some
    let Ch : Finset Vh := Kh ∪ Kh.biUnion (fun u => (walkTo u).support.toFinset)
    have hKh_sub_Ch : Kh ⊆ Ch := Finset.subset_union_left
    have hu0_Ch : u0 ∈ Ch := hKh_sub_Ch hu0
    have hCh_ne : Ch.Nonempty := ⟨u0, hu0_Ch⟩
    -- Build walks between all pairs (u, v) in Ch inside Gh
    let pairWalk : ∀ u v : Vh, Gh.Walk u v := fun u v => (hconn u v).some.toPath.1
    have hpairPath : ∀ u v : Vh, (pairWalk u v).IsPath := fun u v => (hconn u v).some.toPath.2
    -- Collect all edges used by pairWalks for pairs in Ch ×ˢ Ch
    let coreVerts : Finset Vh :=
      Ch ∪ (Ch ×ˢ Ch).biUnion (fun uv => (pairWalk uv.1 uv.2).support.toFinset)
    let Lmax : ℕ := ((Ch ×ˢ Ch).sup (fun uv => (pairWalk uv.1 uv.2).length)) + 1
    -- Minimum positive edge weight on coreVerts
    let coreEdges : Finset (Vh × Vh) :=
      (coreVerts ×ˢ coreVerts).filter (fun e => Gh.Adj e.1 e.2)
    let wmin : ℝ := if hne : coreEdges.Nonempty then
        coreEdges.inf' hne (fun e => wh e.1 e.2)
      else 1
    have hwmin_pos : 0 < wmin := by
      dsimp only [wmin]
      split_ifs with hne
      · rw [Finset.lt_inf'_iff]
        intro e he
        exact hw_pos _ _ (hc.map_adj (Finset.mem_filter.mp he).2)
      · exact one_pos
    have hwmin_le : ∀ u ∈ coreVerts, ∀ v ∈ coreVerts, Gh.Adj u v → wmin ≤ wh u v := by
      intro u hu v hv hadj
      have hmem : (u, v) ∈ coreEdges :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hadj⟩
      dsimp only [wmin]
      rw [dif_pos ⟨(u, v), hmem⟩]
      exact Finset.inf'_le (fun e => wh e.1 e.2) hmem
    -- Core weighted Poincare constant
    let VolC : ℝ := ∑ u ∈ Ch, μh u
    have hVolC_pos : 0 < VolC := Finset.sum_pos (fun u _ => hμh_pos u) hCh_ne
    let Ccore : ℝ := VolC * (Lmax : ℝ) / wmin
    have hCcore_pos : 0 < Ccore := by
      have : (0 : ℝ) < (Lmax : ℝ) := by positivity
      positivity
    -- Core weighted Poincare inequality for any eventually-constant h with weighted mean 0 on Ch
    have hcore_poincare : ∀ h : Vh → ℝ, IsEventuallyConst h → (∑ u ∈ Ch, μh u * h u = 0) →
        ∑ u ∈ Ch, μh u * (h u) ^ 2 ≤ Ccore * weightedDirichletEnergy Gh wh h := by
      intro h ⟨c0, Sh, hSh⟩ hmeanC
      let B : Finset Vh := (Sh ∪ coreVerts) ∪ (Sh ∪ coreVerts).biUnion (fun u => Gh.neighborFinset u)
      have hB : ∀ u ∈ Sh, u ∈ B ∧ ∀ v ∈ Gh.neighborFinset u, v ∈ B := fun u hu =>
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
         fun v hv => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_left _ hu, hv⟩)⟩
      have hE_eq := weightedDirichletEnergy_eq_sum Gh wh hSh hB
      have hpair_le : ∀ u ∈ Ch, ∀ v ∈ Ch,
          (h u - h v) ^ 2 ≤ 2 * ((Lmax : ℝ) / wmin) * weightedDirichletEnergy Gh wh h := by
        intro u hu v hv
        let w := pairWalk u v
        have hp : w.IsPath := hpairPath u v
        have hlen : w.length ≤ Lmax := by
          have hmem : (u, v) ∈ Ch ×ˢ Ch := Finset.mem_product.mpr ⟨hu, hv⟩
          have hsup := Finset.le_sup (f := fun uv : Vh × Vh => (pairWalk uv.1 uv.2).length) hmem
          dsimp only [Lmax, w] at hsup ⊢
          omega
        have hcs : (h u - h v) ^ 2 ≤
            (w.length : ℝ) * ∑ i : Fin w.length, (h (w.getVert i.1) - h (w.getVert (i.1 + 1))) ^ 2 := by
          rw [walk_telescope h w]
          simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin w.length))
            (fun _ => (1 : ℝ)) (fun i => h (w.getVert i.1) - h (w.getVert (i.1 + 1)))
        have hpath_E : wmin * ∑ i : Fin w.length, (h (w.getVert i.1) - h (w.getVert (i.1 + 1))) ^ 2 ≤
            2 * weightedDirichletEnergy Gh wh h := by
          rw [hE_eq, Finset.mul_sum]
          have h2 : 2 * ((1 / 2 : ℝ) * ∑ a ∈ B, ∑ b ∈ Gh.neighborFinset a, wh a b * (h a - h b) ^ 2) =
              ∑ a ∈ B, ∑ b ∈ Gh.neighborFinset a, wh a b * (h a - h b) ^ 2 := by ring
          rw [h2]
          have hvert_core : ∀ k : ℕ, k ≤ w.length → w.getVert k ∈ coreVerts := fun k _ => by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v),
              Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩)
            rw [List.mem_toFinset]
            exact SimpleGraph.Walk.getVert_mem_support w k
          have hterm : ∀ i : Fin w.length,
              wmin * (h (w.getVert i.1) - h (w.getVert (i.1 + 1))) ^ 2 ≤
                ∑ b ∈ Gh.neighborFinset (w.getVert i.1), wh (w.getVert i.1) b * (h (w.getVert i.1) - h b) ^ 2 := by
            intro i
            have hadj : Gh.Adj (w.getVert i.1) (w.getVert (i.1 + 1)) := w.adj_getVert_succ i.2
            have hwle := hwmin_le _ (hvert_core i.1 i.2.le) _ (hvert_core (i.1 + 1) i.2) hadj
            refine le_trans (mul_le_mul_of_nonneg_right hwle (sq_nonneg _)) ?_
            exact Finset.single_le_sum
              (f := fun b => wh (w.getVert i.1) b * (h (w.getVert i.1) - h b) ^ 2)
              (fun b _ => mul_nonneg (hw_nn _ _) (sq_nonneg _))
              ((Gh.mem_neighborFinset _ _).mpr hadj)
          have hinj : Function.Injective (fun i : Fin w.length => w.getVert i.1) := by
            intro i j hij
            dsimp only at hij
            have hnodup : w.support.Nodup := hp.support_nodup
            have hlen_s : w.support.length = w.length + 1 := w.length_support
            have hi : i.1 < w.support.length := by omega
            have hj : j.1 < w.support.length := by omega
            have heq : w.support[i.1]'hi = w.support[j.1]'hj := by
              rw [SimpleGraph.Walk.getVert_eq_support_getElem w i.2.le,
                SimpleGraph.Walk.getVert_eq_support_getElem w j.2.le] at hij
              exact hij
            exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
          calc
            ∑ i : Fin w.length, wmin * (h (w.getVert i.1) - h (w.getVert (i.1 + 1))) ^ 2
                ≤ ∑ i : Fin w.length, ∑ b ∈ Gh.neighborFinset (w.getVert i.1),
                    wh (w.getVert i.1) b * (h (w.getVert i.1) - h b) ^ 2 :=
                  Finset.sum_le_sum fun i _ => hterm i
            _ = ∑ a ∈ Finset.univ.image (fun i : Fin w.length => w.getVert i.1),
                  ∑ b ∈ Gh.neighborFinset a, wh a b * (h a - h b) ^ 2 :=
                  (Finset.sum_image (f := fun a => ∑ b ∈ Gh.neighborFinset a, wh a b * (h a - h b) ^ 2)
                    (fun i _ j _ hij => hinj hij)).symm
            _ ≤ ∑ a ∈ B, ∑ b ∈ Gh.neighborFinset a, wh a b * (h a - h b) ^ 2 := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
                    (fun a _ _ => Finset.sum_nonneg fun b _ => mul_nonneg (hw_nn _ _) (sq_nonneg _))
                  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
                  exact Finset.mem_union_left _ (Finset.mem_union_right _ (hvert_core i.1 i.2.le))
        have hpath_E' : ∑ i : Fin w.length, (h (w.getVert i.1) - h (w.getVert (i.1 + 1))) ^ 2 ≤
            (2 * weightedDirichletEnergy Gh wh h) / wmin := (le_div_iff₀ hwmin_pos).mpr (by linarith)
        calc
          (h u - h v) ^ 2
              ≤ (w.length : ℝ) * ∑ i : Fin w.length, (h (w.getVert i.1) - h (w.getVert (i.1 + 1))) ^ 2 := hcs
          _ ≤ (Lmax : ℝ) * ((2 * weightedDirichletEnergy Gh wh h) / wmin) :=
              mul_le_mul (Nat.cast_le.mpr hlen) hpath_E'
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
          _ = 2 * ((Lmax : ℝ) / wmin) * weightedDirichletEnergy Gh wh h := by ring
      have hvar : (∑ u ∈ Ch, ∑ v ∈ Ch, μh u * μh v * (h u - h v) ^ 2) =
          2 * VolC * ∑ u ∈ Ch, μh u * (h u) ^ 2 := by
        have hexp : ∀ u v, μh u * μh v * (h u - h v) ^ 2 =
            (μh u * (h u) ^ 2) * μh v + μh u * (μh v * (h v) ^ 2) - 2 * ((μh u * h u) * (μh v * h v)) :=
          fun _ _ => by ring
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hmeanC]
        simp only [mul_zero, Finset.sum_const_zero, sub_zero]
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        dsimp only [VolC]
        ring
      have htot : 2 * VolC * ∑ u ∈ Ch, μh u * (h u) ^ 2 ≤
          VolC * VolC * (2 * ((Lmax : ℝ) / wmin) * weightedDirichletEnergy Gh wh h) := by
        rw [← hvar]
        calc
          ∑ u ∈ Ch, ∑ v ∈ Ch, μh u * μh v * (h u - h v) ^ 2
              ≤ ∑ u ∈ Ch, ∑ v ∈ Ch, μh u * μh v * (2 * ((Lmax : ℝ) / wmin) * weightedDirichletEnergy Gh wh h) :=
                Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv =>
                  mul_le_mul_of_nonneg_left (hpair_le u hu v hv) (mul_nonneg (hμh_pos u).le (hμh_pos v).le)
          _ = VolC * VolC * (2 * ((Lmax : ℝ) / wmin) * weightedDirichletEnergy Gh wh h) := by
                have hfac : ∀ u, (∑ v ∈ Ch, μh u * μh v * (2 * ((Lmax : ℝ) / wmin) * weightedDirichletEnergy Gh wh h)) =
                    μh u * (VolC * (2 * ((Lmax : ℝ) / wmin) * weightedDirichletEnergy Gh wh h)) := by
                  intro u; dsimp only [VolC]
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun v _ => by ring
                simp_rw [hfac, ← Finset.sum_mul]
                dsimp only [VolC]; ring
      have hC_eq : VolC * VolC * (2 * ((Lmax : ℝ) / wmin) * weightedDirichletEnergy Gh wh h) =
          2 * VolC * (Ccore * weightedDirichletEnergy Gh wh h) := by
        dsimp only [Ccore]; ring
      rw [hC_eq] at htot
      exact le_of_mul_le_mul_left htot (by positivity : (0 : ℝ) < 2 * VolC)
    -- Boundary weight constant on Kh
    let Cbdry : ℝ := ∑ u ∈ Kh, (∑ v ∈ Gh.neighborFinset u, wh u v) / μh u
    have hCbdry_nn : 0 ≤ Cbdry :=
      Finset.sum_nonneg fun u _ => div_nonneg (Finset.sum_nonneg fun v _ => hw_nn _ _) (hμh_pos u).le
    let Ctot : ℝ := Ccore + (2 + 2 * Cbdry * Ccore) / c_end
    have hCtot_pos : 0 < Ctot := by
      have : 0 ≤ (2 + 2 * Cbdry * Ccore) / c_end := by positivity
      linarith
    refine ⟨Ctot⁻¹, inv_pos.mpr hCtot_pos, fun f hf_ec hf_mean => ?_⟩
    -- Shift f by its weighted average on Ch
    let m : ℝ := (∑ u ∈ Ch, μh u * f u) / VolC
    let h : Vh → ℝ := fun u => f u - m
    have hh_ec : IsEventuallyConst h := by
      rcases hf_ec with ⟨c0, Sf, hSf⟩
      exact ⟨c0 - m, Sf, fun u hu => by dsimp only [h]; rw [hSf u hu]⟩
    have hh_meanC : ∑ u ∈ Ch, μh u * h u = 0 := by
      have h1 : ∀ u ∈ Ch, μh u * h u = μh u * f u - m * μh u := fun u _ => by dsimp only [h]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [m, VolC]
      rw [div_mul_cancel₀ _ hVolC_pos.ne', sub_self]
    have hh_E : weightedDirichletEnergy Gh wh h = weightedDirichletEnergy Gh wh f := by
      unfold weightedDirichletEnergy
      congr 1; congr 1; ext u; refine Finset.sum_congr rfl fun v _ => by dsimp only [h]; ring
    have hcore_bd : ∑ u ∈ Ch, μh u * (h u) ^ 2 ≤ Ccore * weightedDirichletEnergy Gh wh f := by
      rw [← hh_E]; exact hcore_poincare h hh_ec hh_meanC
    -- Define end cutoff hout = 0 on Kh, = h outside Kh
    let hout : Vh → ℝ := fun u => if u ∈ Kh then 0 else h u
    have hout_ec : IsEventuallyConst hout := by
      rcases hh_ec with ⟨c0, Sh, hSh⟩
      exact ⟨c0, Sh ∪ Kh, fun u hu => by
        have h1 : u ∉ Sh := fun hm => hu (Finset.mem_union_left _ hm)
        have h2 : u ∉ Kh := fun hm => hu (Finset.mem_union_right _ hm)
        simp [hout, h2, hSh u h1]⟩
    -- Pushforward of hout vanishes on K
    obtain ⟨hg_ec, hg_norm, hg_en⟩ := weighted_pushforward_ineq hc hfiber hμ_pos hμ hw_nn hout_ec
    have hg_zero_K : ∀ x ∈ K, Real.sqrt (∑ u ∈ (hfiber x).choose, (hout u) ^ 2) = 0 := by
      intro x hx
      have hsum0 : ∑ u ∈ (hfiber x).choose, (hout u) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have huKh : u ∈ Kh := (hKh_mem u).mpr (by rw [((hfiber x).choose_spec.1 u).mp hu]; exact hx)
        simp [hout, huKh]
      rw [hsum0, Real.sqrt_zero]
    have hend_hout : c_end * (∑' u : Vh, μh u * (hout u) ^ 2) ≤ weightedDirichletEnergy Gh wh hout := by
      rw [← hg_norm]
      exact le_trans (hend _ hg_ec hg_zero_K) hg_en
    -- Bound weightedDirichletEnergy Gh wh hout ≤ 2 E(h) + 2 Cbdry * ∑_{u ∈ Ch} μh u (h u)^2
    have hout_E_le : weightedDirichletEnergy Gh wh hout ≤
        2 * weightedDirichletEnergy Gh wh h + 2 * Cbdry * ∑ u ∈ Ch, μh u * (h u) ^ 2 := by
      rcases hh_ec with ⟨c0, Sh, hSh⟩
      let Sbig : Finset Vh := Sh ∪ Kh
      let B : Finset Vh := Sbig ∪ Sbig.biUnion (fun u => Gh.neighborFinset u)
      have hB : ∀ u ∈ Sbig, u ∈ B ∧ ∀ v ∈ Gh.neighborFinset u, v ∈ B := fun u hu =>
        ⟨Finset.mem_union_left _ hu, fun v hv => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hv⟩)⟩
      have hS_h : ∀ u ∉ Sbig, h u = c0 := fun u hu => hSh u (fun hm => hu (Finset.mem_union_left _ hm))
      have hS_hout : ∀ u ∉ Sbig, hout u = c0 := fun u hu => by
        have hKh' : u ∉ Kh := fun hm => hu (Finset.mem_union_right _ hm)
        simp [hout, hKh', hS_h u hu]
      rw [weightedDirichletEnergy_eq_sum Gh wh hS_hout hB, weightedDirichletEnergy_eq_sum Gh wh hS_h hB]
      -- Compare termwise: w(u,v) (hout u - hout v)^2 ≤ 2 w(u,v) (h u - h v)^2 + boundary terms
      have hterm_le : ∀ u ∈ B, ∀ v ∈ Gh.neighborFinset u,
          wh u v * (hout u - hout v) ^ 2 ≤
            2 * (wh u v * (h u - h v) ^ 2) +
              (if u ∈ Kh then 2 * wh u v * (h u) ^ 2 else 0) +
              (if v ∈ Kh then 2 * wh u v * (h v) ^ 2 else 0) := by
        intro u _ v _
        have hwnn : 0 ≤ wh u v := hw_nn _ _
        dsimp only [hout]
        by_cases hu : u ∈ Kh <;> by_cases hv : v ∈ Kh
        · simp only [hu, hv, ↓reduceIte]; nlinarith [sq_nonneg (h u - h v), sq_nonneg (h u), sq_nonneg (h v)]
        · simp only [hu, hv, ↓reduceIte]
          have : (0 - h v) ^ 2 ≤ 2 * (h u - h v) ^ 2 + 2 * (h u) ^ 2 := by nlinarith [sq_nonneg (h u + (h u - h v))]
          nlinarith
        · simp only [hu, hv, ↓reduceIte]
          have : (h u - 0) ^ 2 ≤ 2 * (h u - h v) ^ 2 + 2 * (h v) ^ 2 := by nlinarith [sq_nonneg (h v - (h u - h v))]
          nlinarith
        · simp only [hu, hv, ↓reduceIte]; nlinarith [sq_nonneg (h u - h v)]
      have hbdry1 : (∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, if u ∈ Kh then 2 * wh u v * (h u) ^ 2 else 0) ≤
          2 * Cbdry * ∑ u ∈ Ch, μh u * (h u) ^ 2 := by
        have hKh_sub_B : Kh ⊆ B := fun u hu => (hB u (Finset.mem_union_right _ hu)).1
        have h1 : (∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, if u ∈ Kh then 2 * wh u v * (h u) ^ 2 else 0) =
            ∑ u ∈ Kh, 2 * ((∑ v ∈ Gh.neighborFinset u, wh u v) / μh u) * (μh u * (h u) ^ 2) := by
          have hinner : ∀ u ∈ B,
              (∑ v ∈ Gh.neighborFinset u, if u ∈ Kh then 2 * wh u v * (h u) ^ 2 else 0) =
                if u ∈ Kh then 2 * ((∑ v ∈ Gh.neighborFinset u, wh u v) / μh u) * (μh u * (h u) ^ 2) else 0 := by
            intro u _
            by_cases hu : u ∈ Kh
            · simp only [hu, ↓reduceIte]
              have hμne : μh u ≠ 0 := (hμh_pos u).ne'
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              field_simp [hμne]
            · simp [hu]
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hKh_sub_B]
        rw [h1]
        have hterm_bd : ∀ u ∈ Kh,
            2 * ((∑ v ∈ Gh.neighborFinset u, wh u v) / μh u) * (μh u * (h u) ^ 2) ≤
              2 * ((∑ v ∈ Gh.neighborFinset u, wh u v) / μh u) * (∑ x ∈ Ch, μh x * (h x) ^ 2) := by
          intro u hu
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun v _ => hw_nn _ _) (hμh_pos u).le))
          exact Finset.single_le_sum (f := fun x => μh x * (h x) ^ 2)
            (fun x _ => mul_nonneg (hμh_pos x).le (sq_nonneg _)) (hKh_sub_Ch hu)
        calc
          ∑ u ∈ Kh, 2 * ((∑ v ∈ Gh.neighborFinset u, wh u v) / μh u) * (μh u * (h u) ^ 2)
              ≤ ∑ u ∈ Kh, 2 * ((∑ v ∈ Gh.neighborFinset u, wh u v) / μh u) * (∑ x ∈ Ch, μh x * (h x) ^ 2) :=
                Finset.sum_le_sum hterm_bd
          _ = 2 * Cbdry * ∑ x ∈ Ch, μh x * (h x) ^ 2 := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hbdry2 : (∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, if v ∈ Kh then 2 * wh u v * (h v) ^ 2 else 0) =
          ∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, if u ∈ Kh then 2 * wh u v * (h u) ^ 2 else 0 := by
        have h1 : ∀ F : Vh → Vh → ℝ,
            (∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, if v ∈ Kh then F u v else 0) =
              ∑ u ∈ B, ∑ v ∈ B, if Gh.Adj u v ∧ v ∈ Kh then F u v else 0 := by
          intro F
          refine Finset.sum_congr rfl fun u _ => ?_
          have hsub : (Gh.neighborFinset u).filter (fun v => v ∈ Kh) =
              B.filter (fun v => Gh.Adj u v ∧ v ∈ Kh) := by
            ext v
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            exact ⟨fun ⟨hadj, hvKh⟩ => ⟨(hB v (Finset.mem_union_right _ hvKh)).1, hadj, hvKh⟩,
              fun ⟨_, hadj, hvKh⟩ => ⟨hadj, hvKh⟩⟩
          rw [← Finset.sum_filter, ← Finset.sum_filter, hsub]
        have h2 : ∀ F : Vh → Vh → ℝ,
            (∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, if u ∈ Kh then F u v else 0) =
              ∑ u ∈ B, ∑ v ∈ B, if Gh.Adj u v ∧ u ∈ Kh then F u v else 0 := by
          intro F
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ Kh
          · have hsub : Gh.neighborFinset u = B.filter (fun v => Gh.Adj u v ∧ u ∈ Kh) := by
              ext v
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              exact ⟨fun hadj => ⟨(hB u (Finset.mem_union_right _ hu)).2 v
                ((Gh.mem_neighborFinset u v).mpr hadj), hadj, hu⟩, fun ⟨_, hadj, _⟩ => hadj⟩
            simp_rw [if_pos hu]
            rw [hsub, Finset.sum_filter]
          · simp [hu]
        rw [h1, h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases hcond : Gh.Adj u v ∧ u ∈ Kh
        · have hcond' : Gh.Adj v u ∧ u ∈ Kh := ⟨hcond.1.symm, hcond.2⟩
          rw [if_pos hcond, if_pos hcond']
          dsimp only [wh]
          rw [hw_symm (p v) (p u)]
        · have hcond' : ¬ (Gh.Adj v u ∧ u ∈ Kh) := fun h => hcond ⟨h.1.symm, h.2⟩
          simp [hcond, hcond']
      have hsum_le : (∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, wh u v * (hout u - hout v) ^ 2) ≤
          2 * (∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, wh u v * (h u - h v) ^ 2) +
            4 * Cbdry * ∑ u ∈ Ch, μh u * (h u) ^ 2 := by
        calc
          ∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, wh u v * (hout u - hout v) ^ 2
              ≤ ∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u,
                  (2 * (wh u v * (h u - h v) ^ 2) +
                    (if u ∈ Kh then 2 * wh u v * (h u) ^ 2 else 0) +
                    (if v ∈ Kh then 2 * wh u v * (h v) ^ 2 else 0)) :=
                Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hterm_le u hu v hv
          _ = 2 * (∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, wh u v * (h u - h v) ^ 2) +
                (∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, if u ∈ Kh then 2 * wh u v * (h u) ^ 2 else 0) +
                (∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, if v ∈ Kh then 2 * wh u v * (h v) ^ 2 else 0) := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ 2 * (∑ u ∈ B, ∑ v ∈ Gh.neighborFinset u, wh u v * (h u - h v) ^ 2) +
                4 * Cbdry * ∑ u ∈ Ch, μh u * (h u) ^ 2 := by
                rw [hbdry2]; linarith [hbdry1]
      linarith
    -- Combine core + end bounds for h = f - m
    have hh_split : (∑' u : Vh, μh u * (h u) ^ 2) =
        (∑ u ∈ Kh, μh u * (h u) ^ 2) + ∑' u : Vh, μh u * (hout u) ^ 2 := by
      have hs_in : Summable (fun u : Vh => if u ∈ Kh then μh u * (h u) ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := Kh) (fun u hu => by simp [hu])
      have hs_out : Summable (fun u : Vh => μh u * (hout u) ^ 2) :=
        summable_mul_sq_of_eventuallyConst hμh_sum hout_ec
      have h1 : (∑' u : Vh, if u ∈ Kh then μh u * (h u) ^ 2 else 0) = ∑ u ∈ Kh, μh u * (h u) ^ 2 := by
        rw [tsum_eq_sum (s := Kh) (fun u hu => by simp [hu])]
        exact Finset.sum_congr rfl fun u hu => by simp [hu]
      rw [← h1, ← hs_in.tsum_add hs_out]
      congr 1; ext u; by_cases hu : u ∈ Kh <;> simp [hout, hu]
    have hKh_le_Ch : ∑ u ∈ Kh, μh u * (h u) ^ 2 ≤ ∑ u ∈ Ch, μh u * (h u) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hKh_sub_Ch (fun u _ _ => mul_nonneg (hμh_pos u).le (sq_nonneg _))
    have hend_bd : (∑' u : Vh, μh u * (hout u) ^ 2) ≤
        ((2 + 2 * Cbdry * Ccore) / c_end) * weightedDirichletEnergy Gh wh f := by
      have h1 : c_end * (∑' u : Vh, μh u * (hout u) ^ 2) ≤
          (2 + 2 * Cbdry * Ccore) * weightedDirichletEnergy Gh wh f := by
        calc
          c_end * (∑' u : Vh, μh u * (hout u) ^ 2)
              ≤ weightedDirichletEnergy Gh wh hout := hend_hout
          _ ≤ 2 * weightedDirichletEnergy Gh wh h + 2 * Cbdry * ∑ u ∈ Ch, μh u * (h u) ^ 2 := hout_E_le
          _ ≤ 2 * weightedDirichletEnergy Gh wh f + 2 * Cbdry * (Ccore * weightedDirichletEnergy Gh wh f) := by
                rw [hh_E]; linarith [mul_le_mul_of_nonneg_left hcore_bd (by positivity : (0 : ℝ) ≤ 2 * Cbdry)]
          _ = (2 + 2 * Cbdry * Ccore) * weightedDirichletEnergy Gh wh f := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_end]
      linarith
    -- Variance minimization: ∑' μh u * f u ^ 2 ≤ ∑' μh u * (f u - m) ^ 2
    have hvar_min : (∑' u : Vh, μh u * (f u) ^ 2) ≤ ∑' u : Vh, μh u * (h u) ^ 2 := by
      have hs1 := summable_mul_sq_of_eventuallyConst hμh_sum hf_ec
      have hs2 := (summable_mul_of_eventuallyConst hμh_sum hf_ec).mul_left (-2 * m)
      have hs3 := hμh_sum.mul_right (m ^ 2)
      have hexp : (fun u : Vh => μh u * (h u) ^ 2) =
          fun u => (μh u * (f u) ^ 2 + (-2 * m) * (μh u * f u)) + μh u * m ^ 2 := by
        ext u; dsimp only [h]; ring
      rw [hexp, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_left, hf_mean, mul_zero,
        add_zero, tsum_mul_right]
      have hnn : 0 ≤ (∑' u : Vh, μh u) * m ^ 2 :=
        mul_nonneg (tsum_nonneg fun u => (hμh_pos u).le) (sq_nonneg m)
      linarith
    have htot_le : (∑' u : Vh, μh u * (f u) ^ 2) ≤ Ctot * weightedDirichletEnergy Gh wh f := by
      dsimp only [Ctot]
      linarith [hvar_min, hh_split, hKh_le_Ch, hcore_bd, hend_bd]
    rw [inv_mul_le_iff₀ hCtot_pos]
    exact htot_le
  · -- Case K = ∅
    rw [Finset.not_nonempty_iff_eq_empty] at hK
    subst hK
    refine ⟨c_end, hc_end, fun f hf_ec _ => ?_⟩
    obtain ⟨hg_ec, hg_norm, hg_en⟩ := weighted_pushforward_ineq hc hfiber hμ_pos hμ hw_nn hf_ec
    rw [← hg_norm]
    exact le_trans (hend _ hg_ec (fun x hx => absurd hx (Finset.notMem_empty x))) hg_en

/-! ### Section 6: Sharpness of finite-sheeted hypothesis — Brooks / Kesten dichotomy (Part 4) -/

private lemma lineToCycle_covering {m : ℕ} (hm : 3 ≤ m) :
    IsGraphCovering lineGraph (cycleGraph m) (lineToCycle m (by omega)) := by
  have hm_pos : 0 < m := by omega
  have hm_zpos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
  have hproj_succ : ∀ a : ℤ,
      lineToCycle m hm_pos (a + 1) = cycleSucc hm_pos (lineToCycle m hm_pos a) := by
    intro a
    apply Fin.ext; dsimp only [lineToCycle, cycleSucc]
    have h1 := Int.emod_nonneg a hm_zpos.ne'
    have h2 := Int.emod_lt_of_pos a hm_zpos
    have hmod : (a + 1) % (m : ℤ) = (a % (m : ℤ) + 1) % (m : ℤ) := by
      have h1mod : (1 : ℤ) % (m : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod, h1mod]
    rw [hmod]
    by_cases htop : a % (m : ℤ) + 1 = (m : ℤ)
    · rw [htop, Int.emod_self]
      have hnat : (a % (m : ℤ)).toNat + 1 = m := by omega
      rw [hnat, Nat.mod_self]; rfl
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      have hlt : (a % (m : ℤ)).toNat + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
  have hproj_pred : ∀ a : ℤ,
      lineToCycle m hm_pos (a - 1) = cyclePred hm_pos (lineToCycle m hm_pos a) := by
    intro a
    apply Fin.ext; dsimp only [lineToCycle, cyclePred]
    have h1 := Int.emod_nonneg a hm_zpos.ne'
    have h2 := Int.emod_lt_of_pos a hm_zpos
    have hmod : (a - 1) % (m : ℤ) = (a % (m : ℤ) + ((m : ℤ) - 1)) % (m : ℤ) := by
      have : a - 1 = a + ((m : ℤ) - 1) - (m : ℤ) := by ring
      conv_lhs => rw [this, Int.sub_emod_right, Int.add_emod,
        Int.emod_eq_of_lt (by omega : 0 ≤ (m : ℤ) - 1) (by omega : (m : ℤ) - 1 < (m : ℤ))]
    rw [hmod]
    by_cases h0 : a % (m : ℤ) = 0
    · rw [h0, zero_add, Int.emod_eq_of_lt (by omega) (by omega)]
      have hlt : m - 1 < m := by omega
      simp only [Int.toNat_zero, zero_add]
      rw [Nat.mod_eq_of_lt hlt]; omega
    · have hsub : a % (m : ℤ) + ((m : ℤ) - 1) = (a % (m : ℤ) - 1) + (m : ℤ) := by ring
      rw [hsub, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have hnat : (a % (m : ℤ)).toNat + m - 1 = ((a % (m : ℤ)).toNat - 1) + m := by omega
      have hlt : (a % (m : ℤ)).toNat - 1 < m := by omega
      rw [hnat, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
  constructor
  · intro a b hadj
    rw [← SimpleGraph.mem_neighborFinset, cycleGraph_neighborFinset hm, Finset.mem_insert,
      Finset.mem_singleton]
    rcases hadj with rfl | rfl
    · left; exact hproj_succ a
    · right; have : b = (b + 1) - 1 := by ring
      conv_lhs => rw [this]; exact hproj_pred (b + 1)
  · intro a w hadj
    have hw_mem : w ∈ (cycleGraph m).neighborFinset (lineToCycle m hm_pos a) :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    rw [cycleGraph_neighborFinset hm, Finset.mem_insert, Finset.mem_singleton] at hw_mem
    have hne := cycleSucc_ne_cyclePred hm (lineToCycle m hm_pos a)
    rcases hw_mem with rfl | rfl
    · refine ⟨a + 1, ⟨Or.inl rfl, hproj_succ a⟩, ?_⟩
      rintro b ⟨hbadj, hbp⟩
      rcases hbadj with rfl | hba
      · rfl
      · exfalso
        have hb : b = a - 1 := by omega
        rw [hb, hproj_pred a] at hbp
        exact hne hbp.symm
    · refine ⟨a - 1, ⟨Or.inr (by omega), hproj_pred a⟩, ?_⟩
      rintro b ⟨hbadj, hbp⟩
      rcases hbadj with rfl | hba
      · exfalso
        rw [hproj_succ a] at hbp
        exact hne hbp
      · omega

private lemma lineGraph_zero_bottom {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℤ →₀ ℝ, 0 < l2NormSq f ∧ dirichletEnergy lineGraph f < ε * l2NormSq f := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ε)
  let I : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let f : ℤ →₀ ℝ := Finsupp.onFinset I (fun a => if a ∈ I then (1 : ℝ) else 0) (fun a ha => by
    by_contra hnot; exact ha (by simp [hnot]))
  have hf_apply : ∀ a : ℤ, f a = if a ∈ I then (1 : ℝ) else 0 := fun _ => rfl
  have hf_supp : f.support = I := by
    ext a; simp [Finsupp.mem_support_iff, hf_apply]
  have hl2 : l2NormSq f = (2 * L + 1 : ℝ) := by
    unfold l2NormSq
    rw [hf_supp]
    have h1 : ∀ a ∈ I, (f a) ^ 2 = (1 : ℝ) := fun a ha => by simp [hf_apply, ha]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : I.card = 2 * L + 1 := by
      dsimp only [I]; rw [Int.card_Icc]; omega
    rw [hcard]; push_cast; ring
  have hnb : ∀ a : ℤ, lineGraph.neighborFinset a = {a - 1, a + 1} := by
    intro a; ext b
    rw [SimpleGraph.mem_neighborFinset]
    simp only [lineGraph, Finset.mem_insert, Finset.mem_singleton]
    omega
  let B : Finset ℤ := Finset.Icc (-(L : ℤ) - 1) ((L : ℤ) + 1)
  have hB : ∀ a ∈ f.support, a ∈ B ∧ ∀ b ∈ lineGraph.neighborFinset a, b ∈ B := by
    intro a ha
    rw [hf_supp] at ha
    have ha' : -(L : ℤ) ≤ a ∧ a ≤ (L : ℤ) := Finset.mem_Icc.mp ha
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun b hb => ?_⟩
    rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hb
    rw [Finset.mem_Icc]; omega
  have hen : dirichletEnergy lineGraph f = 2 := by
    rw [dirichletEnergy_eq_sum lineGraph f hB]
    have hterm : ∀ a ∈ B,
        (∑ b ∈ lineGraph.neighborFinset a, (f a - f b) ^ 2) =
          (if a = -(L : ℤ) - 1 then (1 : ℝ) else 0) +
          (if a = -(L : ℤ) then (1 : ℝ) else 0) +
          (if a = (L : ℤ) then (1 : ℝ) else 0) +
          (if a = (L : ℤ) + 1 then (1 : ℝ) else 0) := by
      intro a _
      rw [hnb, Finset.sum_pair (by omega : a - 1 ≠ a + 1)]
      simp only [hf_apply, I, Finset.mem_Icc]
      split_ifs <;> first | omega | norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hm1 : (-(L : ℤ) - 1) ∈ B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm2 : (-(L : ℤ)) ∈ B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm3 : (L : ℤ) ∈ B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm4 : ((L : ℤ) + 1) ∈ B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp [Finset.sum_ite_eq', hm1, hm2, hm3, hm4]
    norm_num
  refine ⟨f, by rw [hl2]; positivity, ?_⟩
  rw [hl2, hen]
  have h1 : 1 < ε * (L : ℝ) := (div_lt_iff₀ hε).mp hL |>.trans_eq (mul_comm _ _)
  nlinarith

private lemma treeProj_eq_head {d : ℕ} (u : TreeVert d) {a : Fin (d + 1)} {rest : List (Fin (d + 1))}
    (hu : u.1 = a :: rest) : treeProj d u = a := by
  unfold treeProj
  split
  · rename_i h; rw [h] at hu; cases hu
  · rename_i b _ h; rw [h] at hu; exact (List.cons.inj hu).1

private lemma tree_covering_complete {d : ℕ} (_hd : 3 ≤ d) :
    IsGraphCovering (regTreeGraph d) (⊤ : SimpleGraph (Fin (d + 1))) (treeProj d) := by
  constructor
  · intro u v hadj
    change treeProj d u ≠ treeProj d v
    rcases hadj with ⟨a, ha⟩ | ⟨a, ha⟩
    · rcases hu : u.1 with _ | ⟨b, rest⟩
      · exact False.elim (by simpa [hu, isTreeWord] using u.2)
      · have hv_word : v.1 = a :: b :: rest := by rw [ha, hu]
        have hab : a ≠ b := by
          have hv2 := v.2
          rw [hv_word] at hv2
          cases rest with
          | nil => exact hv2.1
          | cons c rest' => exact hv2.1
        rw [treeProj_eq_head u hu, treeProj_eq_head v hv_word]
        exact hab.symm
    · rcases hv : v.1 with _ | ⟨b, rest⟩
      · exact False.elim (by simpa [hv, isTreeWord] using v.2)
      · have hu_word : u.1 = a :: b :: rest := by rw [ha, hv]
        have hab : a ≠ b := by
          have hu2 := u.2
          rw [hu_word] at hu2
          cases rest with
          | nil => exact hu2.1
          | cons c rest' => exact hu2.1
        rw [treeProj_eq_head u hu_word, treeProj_eq_head v hv]
        exact hab
  · intro u w hw
    change treeProj d u ≠ w at hw
    rcases hu : u.1 with _ | ⟨b, rest⟩
    · exact False.elim (by simpa [hu, isTreeWord] using u.2)
    · rw [treeProj_eq_head u hu] at hw
      cases rest with
      | nil =>
        have hb0 : b = 0 := by simpa [hu, isTreeWord] using u.2
        have hchild : isTreeWord d (w :: u.1) := by rw [hu]; exact ⟨hw.symm, hb0⟩
        refine ⟨⟨w :: u.1, hchild⟩, ⟨Or.inl ⟨w, rfl⟩, treeProj_eq_head ⟨w :: u.1, hchild⟩ rfl⟩, ?_⟩
        rintro v ⟨hvadj, hvp⟩
        rcases hvadj with ⟨a, ha⟩ | ⟨a, ha⟩
        · rw [treeProj_eq_head v ha] at hvp; subst hvp; exact Subtype.ext ha
        · rw [hu] at ha
          have hv_nil : v.1 = [] := (List.cons.inj ha).2.symm
          exact False.elim (by simpa [hv_nil, isTreeWord] using v.2)
      | cons c rest' =>
        by_cases hwc : w = c
        · subst hwc
          have htail : isTreeWord d (w :: rest') := by
            have hu2 := u.2; rw [hu] at hu2
            cases rest' with
            | nil => exact hu2.2
            | cons e rest'' => exact hu2.2.2
          refine ⟨⟨w :: rest', htail⟩, ⟨Or.inr ⟨b, hu⟩, treeProj_eq_head ⟨w :: rest', htail⟩ rfl⟩, ?_⟩
          rintro v ⟨hvadj, hvp⟩
          rcases hvadj with ⟨a, ha⟩ | ⟨a, ha⟩
          · exfalso
            rw [treeProj_eq_head v ha] at hvp; subst hvp
            have hv2 := v.2; rw [ha, hu] at hv2
            exact hv2.2.1 rfl
          · rw [hu] at ha
            exact Subtype.ext (List.cons.inj ha).2.symm
        · have hchild : isTreeWord d (w :: u.1) := by
            rw [hu]; exact ⟨hw.symm, hwc, by rw [← hu]; exact u.2⟩
          refine ⟨⟨w :: u.1, hchild⟩, ⟨Or.inl ⟨w, rfl⟩, treeProj_eq_head ⟨w :: u.1, hchild⟩ rfl⟩, ?_⟩
          rintro v ⟨hvadj, hvp⟩
          rcases hvadj with ⟨a, ha⟩ | ⟨a, ha⟩
          · rw [treeProj_eq_head v ha] at hvp; subst hvp; exact Subtype.ext ha
          · exfalso
            rw [hu] at ha
            have hv_eq : v.1 = c :: rest' := (List.cons.inj ha).2.symm
            rw [treeProj_eq_head v hv_eq] at hvp; exact hwc hvp.symm

private lemma kesten_tree_gap {d : ℕ} (hd : 3 ≤ d) :
    0 < (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1) ∧
    (∀ f : TreeVert d →₀ ℝ,
      ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * l2NormSq f ≤ dirichletEnergy (regTreeGraph d) f) ∧
    (∃ h : Fin (d + 1) →₀ ℝ,
      0 < l2NormSq h ∧ dirichletEnergy (⊤ : SimpleGraph (Fin (d + 1))) h = 0) := by
  classical
  set r : ℝ := Real.sqrt ((d : ℝ) - 1)
  have hd1_ge2 : (2 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hr_sq : r ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hr_gt1 : 1 < r := by
    have h1 : (1 : ℝ) < (d : ℝ) - 1 := by linarith
    have := Real.sqrt_lt_sqrt (by positivity) h1
    simpa [r] using this
  have hr_pos : 0 < r := by linarith
  have hgap_pos : 0 < (d : ℝ) - 2 * r := by
    have : (d : ℝ) - 2 * r = (r - 1) ^ 2 := by nlinarith [hr_sq]
    rw [this]; positivity
  refine ⟨hgap_pos, ?_, ?_⟩
  · intro f
    let root : TreeVert d := ⟨[0], rfl⟩
    let isNonRoot : TreeVert d → Prop := fun v => v ≠ root
    have htail_word : ∀ v : TreeVert d, isNonRoot v → isTreeWord d v.1.tail := by
      intro v hv
      rcases h1 : v.1 with _ | ⟨a, rest⟩
      · exact False.elim (by simpa [h1, isTreeWord] using v.2)
      · cases rest with
        | nil =>
          exfalso
          have ha0 : a = 0 := by simpa [h1, isTreeWord] using v.2
          exact hv (Subtype.ext (by rw [h1, ha0]))
        | cons b rest' =>
          have hv2 := v.2; rw [h1] at hv2
          cases rest' with
          | nil => exact hv2.2
          | cons c rest'' => exact hv2.2.2
    let parent : ∀ v : TreeVert d, TreeVert d := fun v =>
      if h : isNonRoot v then ⟨v.1.tail, htail_word v h⟩ else root
    have hparent_val : ∀ v : TreeVert d, isNonRoot v → (parent v).1 = v.1.tail := fun v h => by
      simp [parent, h]
    let childrenFinset : TreeVert d → Finset (TreeVert d) := fun u =>
      ((regTreeGraph d).neighborFinset u).filter (fun v => ∃ a, v.1 = a :: u.1)
    have hparent_of_child : ∀ u v : TreeVert d, v ∈ childrenFinset u → isNonRoot v ∧ parent v = u := by
      intro u v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨a, ha⟩
      have hnr : isNonRoot v := by
        intro heq
        have hlen := congrArg (fun x : TreeVert d => x.1.length) heq
        rw [ha] at hlen
        rcases hu : u.1 with _ | ⟨b, rest⟩
        · exact False.elim (by simpa [hu, isTreeWord] using u.2)
        · rw [hu] at hlen; simp [root] at hlen
      refine ⟨hnr, Subtype.ext ?_⟩
      rw [hparent_val v hnr, ha]; rfl
    have hchild_of_parent : ∀ v : TreeVert d, isNonRoot v → v ∈ childrenFinset (parent v) := by
      intro v hnr
      simp only [childrenFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      simp only [regTreeGraph]
      rcases hv : v.1 with _ | ⟨a, rest⟩
      · exact False.elim (by simpa [hv, isTreeWord] using v.2)
      · have hpv : (parent v).1 = rest := by rw [hparent_val v hnr, hv]; rfl
        exact ⟨Or.inl ⟨a, by rw [hpv]⟩, ⟨a, by rw [hpv]⟩⟩
    have hchild_card : ∀ u : TreeVert d, (childrenFinset u).card = if u = root then d else d - 1 := by
      intro u
      have hcov := tree_covering_complete hd
      have hdeg : ((regTreeGraph d).neighborFinset u).card = d := by
        have hsum := sum_neighborFinset_cover hcov u (fun _ => (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_attach] at hsum
        rw [hsum]
        have htop : ((⊤ : SimpleGraph (Fin (d + 1))).neighborFinset (treeProj d u)).card = d := by
          have heq : (⊤ : SimpleGraph (Fin (d + 1))).neighborFinset (treeProj d u) =
              Finset.univ.erase (treeProj d u) := by
            ext x; rw [SimpleGraph.mem_neighborFinset]; simp [ne_comm]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        exact htop
      by_cases hur : u = root
      · rw [if_pos hur]
        have hall : childrenFinset u = (regTreeGraph d).neighborFinset u := by
          ext v
          simp only [childrenFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          simp only [regTreeGraph]
          refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
          · exact ⟨a, ha⟩
          · exfalso; rw [hur] at ha
            have : v.1 = [] := (List.cons.inj ha).2.symm
            exact False.elim (by simpa [this, isTreeWord] using v.2)
        rw [hall, hdeg]
      · rw [if_neg hur]
        have hpar_mem : parent u ∈ (regTreeGraph d).neighborFinset u := by
          have := (Finset.mem_filter.mp (hchild_of_parent u hur)).1
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (((SimpleGraph.mem_neighborFinset _ _ _).mp this).symm)
        have herase : childrenFinset u = ((regTreeGraph d).neighborFinset u).erase (parent u) := by
          ext v
          simp only [childrenFinset, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          simp only [regTreeGraph]
          constructor
          · rintro ⟨hadj, a, ha⟩
            refine ⟨?_, hadj⟩
            intro heq
            have hlen := congrArg (fun x : TreeVert d => x.1.length) heq
            rw [ha, hparent_val u hur] at hlen
            cases hu1 : u.1 with
            | nil => exact False.elim (by simpa [hu1, isTreeWord] using u.2)
            | cons b rest => rw [hu1] at hlen; simp at hlen; omega
          · rintro ⟨hne, ⟨a, ha⟩ | ⟨a, ha⟩⟩
            · exact ⟨Or.inl ⟨a, ha⟩, a, ha⟩
            · exfalso
              apply hne
              exact Subtype.ext (by rw [hparent_val u hur, ha]; rfl)
        rw [herase, Finset.card_erase_of_mem hpar_mem, hdeg]
    -- Enclosing finite set B containing f.support and all neighbors
    let S := f.support
    let B : Finset (TreeVert d) := S ∪ S.biUnion (fun u => (regTreeGraph d).neighborFinset u)
    have hB : ∀ u ∈ S, u ∈ B ∧ ∀ v ∈ (regTreeGraph d).neighborFinset u, v ∈ B := fun u hu =>
      ⟨Finset.mem_union_left _ hu, fun v hv => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hv⟩)⟩
    have hE_eq := dirichletEnergy_eq_sum (regTreeGraph d) f hB
    -- Express dirichletEnergy as sum over non-root vertices in B
    let Bnr : Finset (TreeVert d) := B.filter isNonRoot
    have hsplit_nb : ∀ u ∈ B,
        (∑ v ∈ (regTreeGraph d).neighborFinset u, (f u - f v) ^ 2) =
          (if isNonRoot u then (f u - f (parent u)) ^ 2 else 0) +
          ∑ v ∈ childrenFinset u, (f u - f v) ^ 2 := by
      intro u _
      by_cases hnr : isNonRoot u
      · rw [if_pos hnr]
        have hpar_mem : parent u ∈ (regTreeGraph d).neighborFinset u :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp (hchild_of_parent u hnr)).1).symm)
        have herase : childrenFinset u = ((regTreeGraph d).neighborFinset u).erase (parent u) := by
          ext v
          simp only [childrenFinset, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          simp only [regTreeGraph]
          constructor
          · rintro ⟨hadj, a, ha⟩
            refine ⟨?_, hadj⟩
            intro heq
            have hlen := congrArg (fun x : TreeVert d => x.1.length) heq
            rw [ha, hparent_val u hnr] at hlen
            cases hu1 : u.1 with
            | nil => exact False.elim (by simpa [hu1, isTreeWord] using u.2)
            | cons b rest => rw [hu1] at hlen; simp at hlen; omega
          · rintro ⟨hne, ⟨a, ha⟩ | ⟨a, ha⟩⟩
            · exact ⟨Or.inl ⟨a, ha⟩, a, ha⟩
            · exfalso; apply hne
              exact Subtype.ext (by rw [hparent_val u hnr, ha]; rfl)
        rw [herase, ← Finset.add_sum_erase _ (fun v => (f u - f v) ^ 2) hpar_mem]
      · rw [if_neg hnr, zero_add]
        have hur : u = root := by dsimp only [isNonRoot] at hnr; push Not at hnr; exact hnr
        have hall : childrenFinset u = (regTreeGraph d).neighborFinset u := by
          ext v
          simp only [childrenFinset, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          simp only [regTreeGraph]
          refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
          · exact ⟨a, ha⟩
          · exfalso; rw [hur] at ha
            have : v.1 = [] := (List.cons.inj ha).2.symm
            exact False.elim (by simpa [this, isTreeWord] using v.2)
        rw [hall]
    have hE_edges : dirichletEnergy (regTreeGraph d) f =
        ∑ v ∈ Bnr, (f (parent v) - f v) ^ 2 := by
      rw [hE_eq, Finset.sum_congr rfl hsplit_nb, Finset.sum_add_distrib]
      have hpar_sum : (∑ u ∈ B, if isNonRoot u then (f u - f (parent u)) ^ 2 else 0) =
          ∑ v ∈ Bnr, (f (parent v) - f v) ^ 2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => by ring
      have hchild_sum : (∑ u ∈ B, ∑ v ∈ childrenFinset u, (f u - f v) ^ 2) =
          ∑ v ∈ Bnr, (f (parent v) - f v) ^ 2 := by
        -- Every nonzero edge (u, v) with v ∈ childrenFinset u has v ∈ Bnr and u = parent v ∈ B
        have h1 : (∑ u ∈ B, ∑ v ∈ childrenFinset u, (f u - f v) ^ 2) =
            ∑ u ∈ B, ∑ v ∈ (childrenFinset u).filter (fun v => v ∈ Bnr), (f u - f v) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hvnot => ?_
          have hnr := (hparent_of_child u v hv).1
          have hvNotB : v ∉ B := fun hmem => hvnot (Finset.mem_filter.mpr ⟨hv, Finset.mem_filter.mpr ⟨hmem, hnr⟩⟩)
          have huNotS : u ∉ S := fun huS => hvNotB ((hB u huS).2 v (Finset.mem_filter.mp hv).1)
          have hvNotS : v ∉ S := fun hvS => hvNotB (hB v hvS).1
          rw [Finsupp.notMem_support_iff.mp huNotS, Finsupp.notMem_support_iff.mp hvNotS, sub_self, zero_pow two_ne_zero]
        rw [h1]
        have h2 : (∑ u ∈ B, ∑ v ∈ (childrenFinset u).filter (fun v => v ∈ Bnr), (f u - f v) ^ 2) =
            ∑ u ∈ B, ∑ v ∈ Bnr.filter (fun v => parent v = u), (f (parent v) - f v) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hset : (childrenFinset u).filter (fun v => v ∈ Bnr) = Bnr.filter (fun v => parent v = u) := by
            ext v
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hvch, hvBnr⟩
              exact ⟨hvBnr, (hparent_of_child u v hvch).2⟩
            · rintro ⟨hvBnr, hpar⟩
              have hnr : isNonRoot v := (Finset.mem_filter.mp hvBnr).2
              rw [← hpar]; exact ⟨hchild_of_parent v hnr, hvBnr⟩
          rw [hset]
          refine Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
        rw [h2]
        have h3 : (∑ u ∈ B, ∑ v ∈ Bnr.filter (fun v => parent v = u), (f (parent v) - f v) ^ 2) =
            ∑ v ∈ Bnr.filter (fun v => parent v ∈ B), (f (parent v) - f v) ^ 2 := by
          symm
          rw [← Finset.sum_fiberwise_of_maps_to (t := B) (g := parent)
            (fun v hv => (Finset.mem_filter.mp hv).2)]
          refine Finset.sum_congr rfl fun u hu => ?_
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext v; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨hv1, _⟩, hv2⟩ => ⟨hv1, hv2⟩, fun ⟨hv1, hv2⟩ => ⟨⟨hv1, hv2 ▸ hu⟩, hv2⟩⟩
        rw [h3]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v hvBnr hvnot => ?_
        have hparNotB : parent v ∉ B := fun hmem => hvnot (Finset.mem_filter.mpr ⟨hvBnr, hmem⟩)
        have hnr : isNonRoot v := (Finset.mem_filter.mp hvBnr).2
        have hvNotS : v ∉ S := by
          intro hvS
          have hpar_nb : parent v ∈ (regTreeGraph d).neighborFinset v :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr
              (((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp (hchild_of_parent v hnr)).1).symm)
          exact hparNotB ((hB v hvS).2 (parent v) hpar_nb)
        have hparNotS : parent v ∉ S := fun hpS => hparNotB (hB (parent v) hpS).1
        rw [Finsupp.notMem_support_iff.mp hparNotS, Finsupp.notMem_support_iff.mp hvNotS, sub_self, zero_pow two_ne_zero]
      rw [hpar_sum, hchild_sum]
      ring
    -- Apply AM-GM on every edge in Bnr
    have hamgm : ∀ v ∈ Bnr,
        (1 - 1 / r) * (f (parent v)) ^ 2 + (1 - r) * (f v) ^ 2 ≤ (f (parent v) - f v) ^ 2 := by
      intro v _
      have hsq : 0 ≤ (f (parent v) - r * f v) ^ 2 / r := div_nonneg (sq_nonneg _) hr_pos.le
      have hdiff : (f (parent v) - f v) ^ 2 - ((1 - 1 / r) * (f (parent v)) ^ 2 + (1 - r) * (f v) ^ 2) =
          (f (parent v) - r * f v) ^ 2 / r := by field_simp [hr_pos.ne']; ring
      linarith
    have hsum_parent : (∑ v ∈ Bnr, (1 - 1 / r) * (f (parent v)) ^ 2) =
        ∑ u ∈ S, (if u = root then (d : ℝ) else ((d - 1 : ℕ) : ℝ)) * (1 - 1 / r) * (f u) ^ 2 := by
      have hfilt : (∑ v ∈ Bnr, (1 - 1 / r) * (f (parent v)) ^ 2) =
          ∑ v ∈ Bnr.filter (fun v => parent v ∈ S), (1 - 1 / r) * (f (parent v)) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hvnot => ?_
        have hpNotS : parent v ∉ S := fun hm => hvnot (Finset.mem_filter.mpr ⟨hv, hm⟩)
        rw [Finsupp.notMem_support_iff.mp hpNotS, zero_pow two_ne_zero, mul_zero]
      rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (t := S) (g := parent) (fun v hv => (Finset.mem_filter.mp hv).2)]
      refine Finset.sum_congr rfl fun u huS => ?_
      have hset : (Bnr.filter (fun v => parent v ∈ S)).filter (fun v => parent v = u) = childrenFinset u := by
        ext v
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hvBnr, _⟩, hpar⟩
          rw [← hpar]; exact hchild_of_parent v (Finset.mem_filter.mp hvBnr).2
        · intro hvch
          obtain ⟨hnr, hpar⟩ := hparent_of_child u v hvch
          have hvB : v ∈ B := (hB u huS).2 v (Finset.mem_filter.mp hvch).1
          exact ⟨⟨Finset.mem_filter.mpr ⟨hvB, hnr⟩, hpar ▸ huS⟩, hpar⟩
      rw [hset]
      have hconst : ∀ v ∈ childrenFinset u, (1 - 1 / r) * (f (parent v)) ^ 2 = (1 - 1 / r) * (f u) ^ 2 :=
        fun v hv => by rw [(hparent_of_child u v hv).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hchild_card u]
      split_ifs <;> ring
    have hsum_child : (∑ v ∈ Bnr, (1 - r) * (f v) ^ 2) =
        ∑ u ∈ S, (if u = root then (0 : ℝ) else 1 - r) * (f u) ^ 2 := by
      have h1 : (∑ v ∈ Bnr, (1 - r) * (f v) ^ 2) = ∑ v ∈ S.filter isNonRoot, (1 - r) * (f v) ^ 2 := by
        symm
        refine Finset.sum_subset (fun v hv => ?_) (fun v hv hvnot => ?_)
        · rcases Finset.mem_filter.mp hv with ⟨hvS, hnr⟩
          exact Finset.mem_filter.mpr ⟨(hB v hvS).1, hnr⟩
        · have hvNotS : v ∉ S := fun hm => hvnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hv).2⟩)
          rw [Finsupp.notMem_support_iff.mp hvNotS, zero_pow two_ne_zero, mul_zero]
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by
        by_cases hur : u = root
        · simp [hur]
        · simp [hur]
    rw [hE_edges]
    calc
      ((d : ℝ) - 2 * r) * l2NormSq f
          = ∑ u ∈ S, ((d : ℝ) - 2 * r) * (f u) ^ 2 := by unfold l2NormSq; rw [Finset.mul_sum]
      _ ≤ ∑ u ∈ S, ((if u = root then (d : ℝ) else ((d - 1 : ℕ) : ℝ)) * (1 - 1 / r) +
              (if u = root then (0 : ℝ) else 1 - r)) * (f u) ^ 2 := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            by_cases hur : u = root
            · rw [if_pos hur, if_pos hur, add_zero]
              have hdiff : (d : ℝ) * (1 - 1 / r) - ((d : ℝ) - 2 * r) = ((d : ℝ) - 2) / r := by
                have h2r : 2 * r * r = 2 * ((d : ℝ) - 1) := by nlinarith [hr_sq]
                field_simp [hr_pos.ne']
                linarith [h2r]
              have hd2 : (0 : ℝ) ≤ ((d : ℝ) - 2) / r := by
                have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                exact div_nonneg (by linarith) hr_pos.le
              linarith
            · rw [if_neg hur, if_neg hur]
              have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
              rw [hd1]
              have heq : ((d : ℝ) - 1) * (1 - 1 / r) + (1 - r) = (d : ℝ) - 2 * r := by
                field_simp [hr_pos.ne']
                nlinarith [hr_sq]
              rw [heq]
      _ = (∑ v ∈ Bnr, (1 - 1 / r) * (f (parent v)) ^ 2) + ∑ v ∈ Bnr, (1 - r) * (f v) ^ 2 := by
            rw [hsum_parent, hsum_child, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ v ∈ Bnr, ((1 - 1 / r) * (f (parent v)) ^ 2 + (1 - r) * (f v) ^ 2) :=
            (Finset.sum_add_distrib).symm
      _ ≤ ∑ v ∈ Bnr, (f (parent v) - f v) ^ 2 := Finset.sum_le_sum hamgm
  · -- Base K_{d+1} has nonzero constant function with zero Dirichlet energy
    let h : Fin (d + 1) →₀ ℝ := Finsupp.onFinset Finset.univ (fun _ => (1 : ℝ)) (fun _ _ => Finset.mem_univ _)
    refine ⟨h, ?_, ?_⟩
    · unfold l2NormSq
      have hsupp : h.support = Finset.univ := by ext x; simp [h]
      rw [hsupp]
      simp [h]; positivity
    · unfold dirichletEnergy
      have hzero : ∀ u : Fin (d + 1),
          (∑ v ∈ (⊤ : SimpleGraph (Fin (d + 1))).neighborFinset u, (h u - h v) ^ 2) = 0 := by
        intro u; refine Finset.sum_eq_zero fun v _ => by simp [h]
      simp_rw [hzero]
      simp

end OMA.P_mo_306102

theorem OMA.solution : type_of% @OMA.S_mo_306102.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Vh V Gh G _ _ p hc
    exact OMA.P_mo_306102.universal_bottom_lifting Gh G p hc
  · intro Vh V _ _ _ _ Gh G _ _ p k hk hc hfib
    exact OMA.P_mo_306102.finite_cover_pullback Gh G p k hk hc hfib
  · intro V _ _ G _ D hconn hcard hD hdist
    exact OMA.P_mo_306102.finite_connected_diameter_bound V G D hconn hcard hD hdist
  · intro n hn
    exact OMA.P_mo_306102.spectralGap_cycleGraph hn
  · intro m hm
    exact OMA.P_mo_306102.cycle_shrinkage hm
  · intro V _ _ G _ k _ α hskew
    exact OMA.P_mo_306102.cyclic_cover_decomposition V G k α hskew
  · intro Vh V Gh G _ _ p k μ w K c_end hk hc hfib hconn hμ_pos hμ hw_symm hw_nn hw_pos hc_end hend
    exact OMA.P_mo_306102.weighted_finite_volume_lifting Vh V Gh G p k μ w K c_end
      hk hc hfib hconn hμ_pos hμ hw_symm hw_nn hw_pos hc_end hend
  · intro m hm
    exact ⟨OMA.P_mo_306102.lineToCycle_covering hm,
      (OMA.P_mo_306102.spectralGap_cycleGraph hm).2,
      fun _ hε => OMA.P_mo_306102.lineGraph_zero_bottom hε⟩
  · intro d hd
    obtain ⟨h1, h2, h3⟩ := OMA.P_mo_306102.kesten_tree_gap hd
    exact ⟨OMA.P_mo_306102.tree_covering_complete hd, h1, h2, h3⟩
