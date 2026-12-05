import OMAStatements.S_mo_447325
import Mathlib

open Finset Filter Topology
namespace OMA.S_mo_447325

noncomputable section

private lemma ray {a b : ℝ} (h : ∀ n : ℕ, 0 ≤ b + (n:ℝ)*a) : 0 ≤ a := by
  by_contra! hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (b/(-a))
  have E := (div_lt_iff₀ (neg_pos.mpr hn)).mp hn'
  linarith [h n]

private def w (a b : ℝ) : ℝ := |a-b|⁻¹
private def mass (S : Finset ℝ) (v : ℝ →₀ ℝ) : ℝ :=
  ∑ p ∈ S ×ˢ S, w p.1 p.2 * min (v p.1) (v p.2)

private lemma weight_nonneg (a b : ℝ) : 0 ≤ w a b := inv_nonneg.mpr (abs_nonneg _)

private lemma mass_nonneg (S : Finset ℝ) {v : ℝ →₀ ℝ} (hv : ∀ a, 0 ≤ v a) : 0 ≤ mass S v :=
  sum_nonneg fun p _ => mul_nonneg (weight_nonneg _ _) (le_min (hv _) (hv _))

private lemma mass_congr {S T : Finset ℝ} {v : ℝ →₀ ℝ} (hv : ∀ a, 0 ≤ v a)
    (hs : v.support ⊆ S) (ht : v.support ⊆ T) : mass S v = mass T v := by
  classical
  have H {A B : Finset ℝ} (h1 : v.support ⊆ A) (h2 : A ⊆ B) : mass B v = mass A v := by
    symm
    apply sum_subset
    · intro p hp
      obtain ⟨hpa,hpb⟩ := mem_product.mp hp
      exact mem_product.mpr ⟨h2 hpa,h2 hpb⟩
    · intro p _ hp
      have HH : p.1 ∉ A ∨ p.2 ∉ A := by
        by_contra! h
        exact hp (mem_product.mpr h)
      rcases HH with h|h
      · have hz : v p.1 = 0 := Finsupp.notMem_support_iff.mp (fun hm => h (h1 hm))
        rw [hz,min_eq_left (hv _),mul_zero]
      · have hz : v p.2 = 0 := Finsupp.notMem_support_iff.mp (fun hm => h (h1 hm))
        rw [hz,min_eq_right (hv _),mul_zero]
  exact (H hs subset_union_left).symm.trans (H ht subset_union_right)

private lemma mass_add (S : Finset ℝ) (v u : ℝ →₀ ℝ) :
    mass S v + mass S u ≤ mass S (v+u) := by
  rw [mass,mass,mass,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
  rw [Finsupp.add_apply,Finsupp.add_apply]
  exact le_min (add_le_add (min_le_left ..) (min_le_left ..)) (add_le_add (min_le_right ..) (min_le_right ..))

private lemma mass_smul (S : Finset ℝ) (v : ℝ →₀ ℝ) (a : ℝ) (ha : 0 ≤ a) :
    mass S (a • v) = a * mass S v := by
  rw [mass,mass,mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [Finsupp.smul_apply,smul_eq_mul, ← mul_min_of_nonneg _ _ ha]
  ring

private def P (x : ExampleSpace) : Prop :=
  0 ≤ x.1 ∧ (∀ a, 0 ≤ x.2 a) ∧ ∃ S : Finset ℝ, x.2.support ⊆ S ∧ x.1 ≤ mass S x.2

private lemma p_mass {x : ExampleSpace} (h : P x) {S : Finset ℝ} (hs : x.2.support ⊆ S) :
    x.1 ≤ mass S x.2 := by
  obtain ⟨T,ht,hm⟩ := h.2.2
  exact hm.trans_eq (mass_congr h.2.1 ht hs)

private def exampleCone : Cone ExampleSpace where
  carrier := {x | P x}
  zero_mem := ⟨le_rfl,fun _ => le_rfl,∅,by simp,by simp [mass]⟩
  add_mem := by
    classical
    intro x y hx hy
    change P x at hx
    change P y at hy
    let S := x.2.support ∪ y.2.support
    refine ⟨add_nonneg hx.1 hy.1,fun a => add_nonneg (hx.2.1 a) (hy.2.1 a),S,Finsupp.support_add,?_⟩
    exact (add_le_add (p_mass hx subset_union_left) (p_mass hy subset_union_right)).trans (mass_add S _ _)
  smul_mem := by
    intro a x ha hx
    change P x at hx
    refine ⟨mul_nonneg ha hx.1,fun b => mul_nonneg ha (hx.2.1 b),x.2.support,Finsupp.support_smul,?_⟩
    change a*x.1 ≤ mass _ (a • x.2)
    rw [mass_smul _ _ _ ha]
    exact mul_le_mul_of_nonneg_left (p_mass hx Subset.rfl) ha
  pointed := by
    intro x hx hy
    change P x at hx
    change P (-x) at hy
    apply Prod.ext
    · change x.1 = 0
      have H : 0 ≤ -x.1 := hy.1
      linarith [hx.1]
    · ext a
      change x.2 a = 0
      have H : 0 ≤ -x.2 a := hy.2.1 a
      linarith [hx.2.1 a]

private lemma exampleArch (x y : ExampleSpace) (h : ∀ n : ℕ, P (y+(n:ℝ) • x)) : P x := by
  classical
  refine ⟨ray fun n => (h n).1,fun a => ray fun n => (h n).2.1 a,x.2.support ∪ y.2.support,
    subset_union_left,?_⟩
  let S := x.2.support ∪ y.2.support
  let t (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have h' (n : ℕ) : P (x+t n • y) := by
    have E : t n • (y+((n+1:ℕ):ℝ) • x) = x+t n • y := by
      rw [smul_add,smul_smul,Nat.cast_add,Nat.cast_one]
      have H : t n * ((n:ℝ)+1) = 1 := by dsimp [t]; field_simp
      rw [H,one_smul,add_comm]
    rw [← E]
    exact exampleCone.smul_mem (show 0 ≤ t n by dsimp [t]; positivity) (h (n+1))
  have H (n : ℕ) : x.1+t n*y.1 ≤ mass S (x.2+t n • y.2) := by
    exact p_mass (h' n) (Finsupp.support_add.trans (union_subset_union Subset.rfl Finsupp.support_smul))
  have L : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (s : ℝ) : ℝ := x.1+s*y.1
  let g (s : ℝ) : ℝ := ∑ p ∈ S ×ˢ S, w p.1 p.2 * min (x.2 p.1+s*y.2 p.1) (x.2 p.2+s*y.2 p.2)
  have cf : Continuous f := by dsimp [f]; fun_prop
  have cg : Continuous g := by
    unfold g
    apply continuous_finset_sum
    intro p _
    fun_prop
  have I := le_of_tendsto_of_tendsto' (cf.continuousAt.tendsto.comp L) (cg.continuousAt.tendsto.comp L) H
  simpa [f,g,mass,S] using I

private def axis : ExampleSpace := (1,0)
private def bump (a : ℝ) : ExampleSpace := (0,Finsupp.single a 1)

private lemma bump_pos (a : ℝ) : P (bump a) := by
  classical
  have H (b : ℝ) : 0 ≤ (bump a).2 b := by
    by_cases h : a = b <;> simp [bump,Finsupp.single_apply,h]
  exact ⟨le_rfl,H,_,Subset.rfl,mass_nonneg _ H⟩

private lemma pair_pos {a b : ℝ} (h : a ≠ b) : P (axis + |a-b| • (bump a + bump b)) := by
  classical
  let z := axis + |a-b| • (bump a + bump b)
  have z1 : z.1 = 1 := by simp [z,axis,bump]
  have Hz (c : ℝ) : 0 ≤ z.2 c :=
    by
      change 0 ≤ (0 : ℝ) + |a-b| * ((bump a).2 c + (bump b).2 c)
      rw [zero_add]
      exact mul_nonneg (abs_nonneg (a-b)) (add_nonneg ((bump_pos a).2.1 c) ((bump_pos b).2.1 c))
  let S : Finset ℝ := insert a {b}
  have hs : z.2.support ⊆ S := by
    intro c hc
    by_contra hn
    have ha : a ≠ c := by intro e; exact hn (by simp [S,e])
    have hb : b ≠ c := by intro e; exact hn (by simp [S,e])
    have hz : z.2 c = 0 := by simp [z,axis,bump,Finsupp.single_apply,ha,hb]
    exact (Finsupp.mem_support_iff.mp hc) hz
  refine ⟨by rw [z1]; norm_num,Hz,S,hs,?_⟩
  rw [z1]
  have BA : z.2 a = |a-b| := by simp [z,axis,bump,Finsupp.single_apply,h.symm]
  have BB : z.2 b = |a-b| := by simp [z,axis,bump,Finsupp.single_apply,h]
  have Hm : w a b * min (z.2 a) (z.2 b) = 1 := by
    rw [BA,BB,min_self,w,inv_mul_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr h))]
  rw [← Hm]
  exact single_le_sum (f := fun p : ℝ × ℝ => w p.1 p.2 * min (z.2 p.1) (z.2 p.2))
    (s := S ×ˢ S) (a := (a,b))
    (fun p _ => mul_nonneg (weight_nonneg _ _) (le_min (Hz _) (Hz _))) (mem_product.mpr ⟨by simp [S],by simp [S]⟩)

private lemma axis_not : ¬ P axis := by
  intro h
  obtain ⟨S,_,H⟩ := h.2.2
  have E : (1:ℝ) ≤ 0 := by simpa [axis,mass] using H
  norm_num at E

private lemma all_axis (f : ExampleSpace →ₗ[ℝ] ℝ) (hf : Positive exampleCone f) : 0 ≤ f axis := by
  by_contra! hn
  let c := -f axis
  have hc : 0 < c := neg_pos.mpr hn
  let m (a : ℝ) : ℤ := ⌊f (bump a)⌋ + 1
  let code (a : ℝ) : ℤ × ℤ := (m a,⌊(2*(m a:ℝ)/c)*a⌋)
  have hm (a) : f (bump a) < (m a : ℝ) := by
    dsimp only [m]
    rw [Int.cast_add,Int.cast_one]
    exact Int.lt_floor_add_one _
  have hp (a) : 0 ≤ f (bump a) := hf _ (bump_pos a)
  have inj : Function.Injective code := by
    intro a b E
    by_contra h
    have Em : m a = m b := congrArg Prod.fst E
    have M : 0 < (m a : ℝ) := (hp a).trans_lt (hm a)
    let l := 2*(m a:ℝ)/c
    have lp : 0 < l := by dsimp [l]; positivity
    have Ef : ⌊l*a⌋ = ⌊l*b⌋ := by
      have T := congrArg Prod.snd E
      change ⌊l*a⌋ = ⌊(2*(m b:ℝ)/c)*b⌋ at T
      rwa [← Em] at T
    have dist : |l*a-l*b| < 1 := by
      have aa := Int.floor_le (l*a)
      have ab := Int.lt_floor_add_one (l*a)
      have ba := Int.floor_le (l*b)
      have bb := Int.lt_floor_add_one (l*b)
      rw [← Ef] at ba bb
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have ds : |a-b| * (2*(m a:ℝ)) < c := by
      rw [←mul_sub,abs_mul,abs_of_pos lp] at dist
      have D : |a-b| * (2*(m a:ℝ))/c < 1 := by
        rw [mul_div_assoc,mul_comm]
        exact dist
      simpa only [one_mul] using (div_lt_iff₀ hc).mp D
    have hb : f (bump b) < (m a : ℝ) := by rw [Em]; exact hm b
    have Fp := hf _ (pair_pos h)
    change 0 ≤ f (axis + |a-b| • (bump a+bump b)) at Fp
    simp only [map_add,map_smul,smul_eq_mul] at Fp
    have H := mul_le_mul_of_nonneg_left (show f (bump a)+f (bump b) ≤ 2*(m a:ℝ) by linarith [hm a]) (abs_nonneg (a-b))
    dsimp [c] at ds
    linarith
  apply Cardinal.not_countable_real
  exact Set.countable_of_injective_of_countable_image inj.injOn (Set.to_countable _)

end

end OMA.S_mo_447325

open OMA.S_mo_447325

theorem OMA.solution : type_of% @OMA.S_mo_447325.main := by
  constructor
  · intro V _ _ C h
    refine ⟨?_,?_⟩
    · intro x y H
      apply h x
      intro f hf
      apply ray (b := f y)
      intro n
      simpa only [map_add,map_smul,smul_eq_mul] using (hf _ (H n))
    · intro x H
      have hx : x ∈ C.carrier := h _ fun f hf => (H f hf).symm.le
      have hx' : -x ∈ C.carrier := h _ fun f hf => by rw [map_neg,H f hf,neg_zero]
      exact C.pointed hx hx'
  · refine ⟨exampleCone,⟨exampleArch,?_⟩,fun h => axis_not (h axis all_axis)⟩
    intro x h
    let f : ExampleSpace →ₗ[ℝ] ℝ := LinearMap.fst _ _ _
    let g (a : ℝ) : ExampleSpace →ₗ[ℝ] ℝ := (Finsupp.lapply a).comp (LinearMap.snd _ _ _)
    apply Prod.ext
    · exact h f fun _ hx => hx.1
    · ext a
      exact h (g a) fun _ hx => hx.2.1 a
