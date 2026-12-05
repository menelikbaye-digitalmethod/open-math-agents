import OMAStatements.S_mo_46311

namespace TransfiniteElementary
open OMA.S_mo_46311 Filter Topology

private theorem series {I:Type*} (f:I→ℂ) (hf:Summable f) (z:ℂ) :
    HasSum (fun r:ℕ => coeff f r*z^r) (∏' i,(1+f i*z)) := by
  classical
  let g (s:Finset I) := ∏ i∈s,(f i*z)
  have hg : Summable g := summable_finsetProd_of_summable_norm (hf.mul_right z).norm
  have he := (Equiv.sigmaFiberEquiv (@Finset.card I)).hasSum_iff.mpr hg.hasSum
  rw [tprod_one_add hg]
  apply he.sigma
  intro r
  let P (s:{s:Finset I // s.card=r}) := ∏ i∈s.val,f i
  have hp : Summable P := (summable_finsetProd_of_summable_norm hf.norm).subtype _
  apply (hp.hasSum.mul_right (z^r)).congr_fun
  intro s
  change (∏i∈s.val,(f i*z))=(∏i∈s.val,f i)*z^r
  simp [Finset.prod_mul_distrib,s.property]

private theorem zero_coeff {I:Type*} (k:ℕ) : coeff (fun _:I => 0) (k+1)=0 := by
  classical
  unfold coeff
  calc
    _ = ∑' _: {s:Finset I // s.card=k+1},(0:ℂ) := by
      apply tsum_congr
      intro s
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<s.val.card by rw [s.property]; omega)
      exact Finset.prod_eq_zero hi rfl
    _ = 0 := tsum_zero

private theorem first (a:ℕ→ℂ) (k:ℕ) : block a (0,k)=a k := by simp [block,portion]
private theorem next (a:ℕ→ℂ) (b k:ℕ) : block a (b+1,k)=coeff (portion a b) (k+1) := by
  simp [block,portion]
private theorem future (a:ℕ→ℂ) (i:Ix) (b:ℕ) (h:b < i.1) : portion a b i=0 := by
  induction b with
  | zero => simp [portion,show i.1≠0 by omega]
  | succ b ih => simp [portion,show i.1≠b+1 by omega,ih (by omega)]
private theorem stable (a:ℕ→ℂ) (b:ℕ) (i:Ix) :
    portion a b i=if i.1≤b then block a i else 0 := by
  by_cases h:i.1≤b
  · rw [if_pos h]
    induction b,h using Nat.le_induction with
    | base => rfl
    | succ b hb ih => simpa [portion,show i.1≠b+1 by omega] using ih
  · rw [if_neg h]; exact future _ _ _ (by omega)

private theorem row {b:ℕ} (a:ℕ→ℂ) (h:Summable a) :
    Summable (fun i:Ix => if i.1=b then a i.2 else 0) := by
  let f (i:Ix) := if i.1=b then a i.2 else 0
  apply ((Prod.mk_right_injective b).summable_iff (f:=f) ?_).mp
  · simpa [f,Function.comp_def] using h
  · rintro ⟨j,k⟩ hj
    have ne : j≠b := by rintro rfl; exact hj ⟨k,rfl⟩
    simp [f,ne]

private theorem blocks_summable (a:ℕ→ℂ) (h:Summable a) (b:ℕ) : Summable (portion a b) := by
  induction b with
  | zero => exact row a h
  | succ b ih =>
    have hs : Summable (coeff (portion a b)) := by simpa using (series _ ih 1).summable
    have hnext : Summable (fun k:ℕ => coeff (portion a b) (k+1)) :=
      hs.comp_injective (fun _ _ h => by omega)
    apply (ih.add (row (b:=b+1) _ hnext)).congr
    intro i
    by_cases hh:i.1=b+1
    · simp [portion,hh,future a i b (by omega)]
    · simp [portion,hh]

private theorem vanish {a:ℕ→ℂ} (ha:Summable (block a)) (r:ℕ) :
    coeff (block a) (r+1)=0 := by
  classical
  let J := {s:Finset Ix // s.card=r+1}
  let g (s:J) := ∏i∈s.val,block a i
  let h (b:ℕ) (s:J) := ∏i∈s.val,portion a b i
  have sg : Summable (fun s:J => ‖g s‖) := ((summable_finsetProd_of_summable_norm ha.norm).subtype _).norm
  have point (s:J) : Tendsto (fun b => h b s) atTop (𝓝 (g s)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (s.val.sup Prod.fst)] with b hb
    apply Finset.prod_congr rfl
    intro i hi
    rw [stable,if_pos ((Finset.le_sup (f:=Prod.fst) hi).trans hb)]
  have dom (b:ℕ) (s:J) : ‖h b s‖≤‖g s‖ := by
    dsimp [h,g]; rw [norm_prod,norm_prod]
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro i _
    rw [stable]; split <;> simp
  have lim : Tendsto (fun b => coeff (portion a b) (r+1)) atTop (𝓝 (coeff (block a) (r+1))) :=
    tendsto_tsum_of_dominated_convergence sg point (Eventually.of_forall dom)
  have ss : Summable (fun b:ℕ => block a (b+1,r)) := ha.comp_injective (fun b c h => by
    have hh := congrArg Prod.fst h; dsimp at hh; omega)
  apply tendsto_nhds_unique lim
  simpa only [next] using ss.tendsto_atTop_zero

private theorem constant_coeff {I:Type*} (f:I→ℂ) : coeff f 0=1 := by
  classical
  let e : {s:Finset I // s.card=0} := ⟨∅,rfl⟩
  have un (s:{s:Finset I // s.card=0}) : s=e := Subtype.ext (Finset.card_eq_zero.mp s.property)
  unfold coeff
  rw [tsum_eq_single e (fun s h => (h (un s)).elim)]
  simp [e]

private theorem all_zero {a:ℕ→ℂ} (ha:Summable (block a)) (k:ℕ) : a k=0 := by
  by_contra hk
  let z := -(a k)⁻¹
  have h := series (block a) ha z
  have term (r:ℕ) : coeff (block a) r*z^r=if r=0 then (1:ℂ) else 0 := by
    cases r with
    | zero => simp [constant_coeff]
    | succ n => simp [vanish ha]
  have prod1 : (∏' i,(1+block a i*z))=1 := by
    rw [← h.tsum_eq]; simp_rw [term]; simp
  have prod0 : (∏' i,(1+block a i*z))=0 := by
    apply HasProd.tprod_eq
    change Tendsto (fun s:Finset Ix => ∏i∈s,(1+block a i*z)) atTop (𝓝 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({(0,k)}:Finset Ix)] with s hs
    symm
    apply Finset.prod_eq_zero (hs (Finset.mem_singleton_self _))
    simp [first,z,hk]
  exact one_ne_zero (prod1.symm.trans prod0)

end TransfiniteElementary

open OMA.S_mo_46311 TransfiniteElementary in
theorem OMA.solution : type_of% @OMA.S_mo_46311.main := by
  refine ⟨fun _ f hf z => series f hf z,fun _ r => zero_coeff r,?_⟩
  intro a
  refine ⟨first a,stable a,next a,blocks_summable a,fun h k => all_zero h k,?_⟩
  intro h
  have all (b:ℕ) : portion a b=0 := by
    induction b with
    | zero => funext i; simp [portion,h]
    | succ b ih =>
      funext i; simp [portion,ih,show (0:Ix→ℂ)=(fun _ => 0) by rfl,zero_coeff]
  apply (summable_zero (β:=Ix) (α:=ℂ)).congr
  intro i
  simp [block,all]
