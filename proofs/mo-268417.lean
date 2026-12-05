import OMAStatements.S_mo_268417
import Mathlib
open Set Filter
open scoped Topology
private noncomputable def picks {T : Type*} [DecidableEq T] (pick : Finset T → T) (n : ℕ) : T := pick (Finset.univ.image fun i : Fin n => picks pick i.val)
private def liftG {G T : Type*} [Group G] (p : ℕ → T → T) (b : ℕ → T → G) : ℕ → T → G
  | 0, _ => 1
  | n+1, t => liftG p b n (p n t) * b n t
theorem OMA.solution : type_of% @OMA.S_mo_268417.main := by
  classical
  intro X G T _ _ _ _ _ u hclosed hno
  let r (n : ℕ) : ℝ := (1/2:ℝ)^n
  have rp n : 0 < r n := by dsimp [r]; positivity
  by_contra hsep
  have net (k : ℕ) : ∃ F : Finset T, ∀ t : T, ∃ s ∈ F, ∃ g : G, dist (g • u t) (u s) < r k := by
    by_contra! h
    choose pick hp using h
    let t := picks pick
    have step (n : ℕ) (m : Fin n) (g : G) : r k ≤ dist (g • u (t n)) (u (t m)) := by
      rw [show t n = pick (Finset.univ.image fun i : Fin n => t i.val) by exact picks.eq_1 ..]
      exact hp _ _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩) g
    apply hsep
    refine ⟨r k, rp k, t, ?_⟩
    intro m n hmn g
    rcases lt_or_gt_of_ne hmn with h|h
    · have hh := step n ⟨m,h⟩ g⁻¹
      rw [← dist_smul g, smul_inv_smul, dist_comm] at hh
      exact hh
    · exact step m ⟨n,h⟩ g
  choose F p pF b hb using net
  let a := liftG p b
  let v (n : ℕ) (t : T) := a n t • u t
  have edge n t : dist (v (n+1) t) (v n (p n t)) < r n := by
    simpa [v,a,liftG,mul_smul] using hb n t
  have ancestor (k j : ℕ) (t : T) : t ∈ F (k+j) → ∃ s ∈ F k, dist (v (k+j) t) (v k s) ≤ 2*r k - 2*r (k+j) := by
    induction j generalizing t with
    | zero => intro ht; exact ⟨t,ht,by simp⟩
    | succ j ih =>
      intro _
      obtain ⟨s,hs,hds⟩ := ih (p (k+j) t) (pF _ _)
      refine ⟨s,hs,?_⟩
      have hd := dist_triangle (v (k+j+1) t) (v (k+j) (p (k+j) t)) (v k s)
      have he := edge (k+j) t
      change dist (v (k+j+1) t) (v k s) ≤ 2*r k - 2*r (k+j+1)
      have hr : r (k+j+1) = r (k+j) * (1/2) := pow_succ _ _
      rw [hr]; linarith
  let C n := v n '' (F n : Set T)
  have cf n : (C n).Finite := (F n).finite_toSet.image _
  let K := closure (⋃ n, C n)
  have limr : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have kc : IsCompact K := by
    apply isCompact_iff_totallyBounded_isComplete.mpr
    refine ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := (limr.eventually (gt_mem_nhds (show 0 < ε/2 by linarith))).exists
    let D := ⋃ n ∈ Finset.range (k+1), C n
    refine ⟨D,(Finset.range (k+1)).finite_toSet.biUnion (fun i _ => cf i),?_⟩
    rintro x hx
    obtain ⟨n,t,ht,rfl⟩ := mem_iUnion.mp hx
    simp only [mem_iUnion, exists_prop, Metric.mem_ball]
    have memD (i) (hi : i ≤ k) (s) (hs : s ∈ F i) : v i s ∈ D := mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),⟨s,hs,rfl⟩⟩
    by_cases hn : n ≤ k
    · exact ⟨_,memD _ hn _ ht,by simpa using hε⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
      obtain ⟨s,hs,hd⟩ := ancestor k j t ht
      exact ⟨_,memD _ le_rfl _ hs,by have := rp (k+j); change r k < ε/2 at hk; linarith⟩
  have rep (t : T) : ∃ g : G, g • u t ∈ K := by
    let w n := v n (p n t)
    have hw n : w n ∈ K := subset_closure (mem_iUnion.mpr ⟨n,⟨_,pF n t,rfl⟩⟩)
    obtain ⟨x,hx,φ,hφ,hlim⟩ := kc.tendsto_subseq hw
    have hor : x ∈ closure (range fun g : G => g • u t) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      have h1 := (Metric.tendsto_nhds.mp hlim) (ε/2) (by linarith)
      have h2 := (limr.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (show 0 < ε/2 by linarith))
      obtain ⟨i,hi,hr⟩ := (h1.and h2).exists
      refine ⟨_,⟨a (φ i+1) t,rfl⟩,?_⟩
      have he := edge (φ i) t
      have hd := dist_triangle (v (φ i+1) t) (w (φ i)) x
      change dist (w (φ i)) x < ε/2 at hi
      change r (φ i) < ε/2 at hr
      rw [dist_comm]
      change dist (v (φ i+1) t) x < ε
      change dist (v (φ i+1) t) (w (φ i)) < r (φ i) at he
      linarith
    rw [(hclosed t).closure_eq] at hor
    obtain ⟨g,rfl⟩ := hor
    exact ⟨g,hx⟩
  choose g hg using rep
  exact hno ⟨g,kc.of_isClosed_subset isClosed_closure (closure_minimal (range_subset_iff.mpr hg) isClosed_closure)⟩
