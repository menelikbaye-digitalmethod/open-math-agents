import OMAStatements.S_mo_458074
import Mathlib
open Set
 theorem OMA.solution : type_of% @OMA.S_mo_458074.main := by
  intro X _ _ _ hi p a b c q ha hb hc hq hp hbound hom huc
  let K := {x | p x ≤ 1}
  have small (t : ℝ) (ht : 0 < t) (ht' : t < 1) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ K, ∀ y ∈ K, t ≤ p (x-y) → p ((1/2 : ℝ) • (x+y)) ≤ r := by
    let d := max (1/2 : ℝ) (1-c*t^q)
    have hd : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..)
    have hct : 0 < c*t^q := by positivity
    have hd' : d < 1 := max_lt (by norm_num) (by linarith)
    have hqp : 0 < q := by linarith
    have he : 0 < 1/q := by positivity
    refine ⟨d^(1/q), Real.rpow_pos_of_pos hd _, Real.rpow_lt_one hd.le hd' he, ?_⟩
    intro x hx y hy hxy
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (hp _) _) ((huc t ht ht' x y hx hy hxy).trans (le_max_right (1/2) _)) he.le
    rwa [← Real.rpow_mul (hp _), show q*(1/q)=1 by field_simp [hqp.ne'], Real.rpow_one] at h
  have hm : ∀ x ∈ K, ∀ y ∈ K, (1/2 : ℝ) • (x+y) ∈ K := by
    intro x hx y hy
    by_cases h : x = y
    · subst y; simpa [← two_smul ℝ x, smul_smul] using hx
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hv := (hbound (x-y)).2
    have hpos : 0 < p (x-y) := by by_contra! hh; nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le hh]
    obtain ⟨r,_,hr,hh⟩ := small (min (1/2) (p (x-y))) (lt_min (by norm_num) hpos) (lt_of_le_of_lt (min_le_left ..) (by norm_num))
    exact (hh x hx y hy (min_le_right ..)).trans hr.le
  have extendClosed {s : Set (X × X)} (hs : IsClosed s) (h : K ×ˢ K ⊆ s) : closure K ×ˢ closure K ⊆ s := by
    rw [← closure_prod_eq]; exact closure_minimal h hs
  have hm' : ∀ x ∈ closure K, ∀ y ∈ closure K, (1/2:ℝ) • (x+y) ∈ closure K := by
    intro x hx y hy
    exact extendClosed (s := {z | (1/2:ℝ) • (z.1+z.2) ∈ closure K}) (isClosed_closure.preimage (by fun_prop)) (fun z hz => subset_closure (hm _ hz.1 _ hz.2)) (show (x,y) ∈ closure K ×ˢ closure K from ⟨hx,hy⟩)
  have hconv : Convex ℝ (closure K) := by
    intro x hx y hy u v hu hv huv
    let f := fun s : ℝ => (1-s) • x + s • y
    have hf : Continuous f := by dsimp [f]; fun_prop
    let A := f ⁻¹' closure K
    have hA : IsClosed A := isClosed_closure.preimage hf
    have h0 : 0 ∈ A := by simpa [A,f] using hx
    have h1 : 1 ∈ A := by simpa [A,f] using hy
    obtain ⟨l,hl,hmax⟩ := (isCompact_Icc.inter_right hA : IsCompact (Icc 0 v ∩ A)).exists_isMaxOn ⟨0,⟨le_rfl,hv⟩,h0⟩ continuous_id.continuousOn
    obtain ⟨r,hr,hmin⟩ := (isCompact_Icc.inter_right hA : IsCompact (Icc v 1 ∩ A)).exists_isMinOn ⟨1,⟨by linarith,le_rfl⟩,h1⟩ continuous_id.continuousOn
    let m := (l+r)/2
    have hmA : m ∈ A := by
      change f m ∈ closure K
      have he : f m = (1/2:ℝ) • (f l + f r) := by dsimp [f,m]; module
      rw [he]; exact hm' _ hl.2 _ hr.2
    obtain ⟨⟨hl0,hlv⟩,hlA⟩ := hl
    obtain ⟨⟨hvr,hr1⟩,hrA⟩ := hr
    have hlr : l = r := by
      rcases le_total m v with h | h
      · have hh : m ≤ l := hmax (show m ∈ Icc 0 v ∩ A from ⟨⟨by dsimp [m]; linarith,h⟩,hmA⟩); dsimp [m] at hh; linarith
      · have hh : r ≤ m := hmin (show m ∈ Icc v 1 ∩ A from ⟨⟨h,by dsimp [m]; linarith⟩,hmA⟩); dsimp [m] at hh; linarith
    have he : l = v := by linarith
    rw [he] at hlA
    change (1-v) • x + v • y ∈ closure K at hlA
    rwa [show 1-v=u by linarith] at hlA
  have heq : closure (convexHull ℝ K) = closure K := le_antisymm (closure_minimal (convexHull_min subset_closure hconv) isClosed_closure) (closure_mono (subset_convexHull ℝ K))
  change closure (convexHull ℝ K) = closure K ∧ _
  refine ⟨heq, ?_⟩
  intro t ht ht'
  obtain ⟨r,hr,hr',hh⟩ := small t ht ht'
  refine ⟨r,hr,hr',?_⟩
  change ∀ x ∈ closure (convexHull ℝ K), ∀ y ∈ closure (convexHull ℝ K), _ → _ ∈ closure (convexHull ℝ K)
  rw [heq]
  let s : Set (X × X) := {z | ‖z.1-z.2‖ ≤ b*t} ∪ {z | r⁻¹ • ((1/2:ℝ) • (z.1+z.2)) ∈ closure K}
  have hs : IsClosed s := (isClosed_le (by fun_prop) continuous_const).union (isClosed_closure.preimage (by fun_prop))
  have hin : K ×ˢ K ⊆ s := by
    intro z hz
    by_cases h : ‖z.1-z.2‖ ≤ b*t
    · exact Or.inl h
    apply Or.inr; apply subset_closure
    change p _ ≤ 1
    rw [hom _ _ (inv_pos.mpr hr)]
    have hd := (hbound (z.1-z.2)).2
    have hsep : t ≤ p (z.1-z.2) := by by_contra! hn; nlinarith [mul_lt_mul_of_pos_left hn hb]
    simpa [hr.ne'] using mul_le_mul_of_nonneg_left (hh _ hz.1 _ hz.2 hsep) (inv_pos.mpr hr).le
  intro x hx y hy hxy
  exact (extendClosed hs hin (show (x,y) ∈ closure K ×ˢ closure K from ⟨hx,hy⟩)).resolve_left (not_le.mpr hxy)
