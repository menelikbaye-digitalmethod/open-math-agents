import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R1

/-! Quantitative covering of a finite interval by translates, through repeated
removal of a shift with at least the average number of hits. -/
namespace ProgressionFreeTranslateCover
open Finset Real


private def shifts (A : Finset ℕ) (N x : ℕ) := A.image (fun a => a+N-x)
private def hits (U A : Finset ℕ) (N t : ℕ) := U.filter (fun x => t∈shifts A N x)

set_option maxHeartbeats 2200000 in
private theorem gain {N q : ℕ} {A U : Finset ℕ} (np : 0<N) (room : A⊆Icc 1 N)
    (dense : N≤q*A.card) (site : U⊆Icc 1 N) : ∃ t,(U.card)≤2*q*(hits U A N t).card := by
  classical
  let T := range (2*N)
  let rel (x t : ℕ) := t∈shifts A N x
  have choices (x : ℕ) (hx : x∈U) : (T.bipartiteAbove rel x).card=A.card := by
    have xu := mem_Icc.mp (site hx)
    have eq : T.bipartiteAbove rel x=shifts A N x := by
      ext t
      rw [mem_bipartiteAbove]
      constructor
      · exact And.right
      · intro h
        obtain ⟨a,ha,e⟩ := mem_image.mp h
        have ar := mem_Icc.mp (room ha)
        exact ⟨mem_range.mpr (by omega),h⟩
    rw [eq]
    apply card_image_of_injOn
    intro a ha b hb e
    change a+N-x=b+N-x at e
    omega
  have raw := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=U) (t:=T) rel
  have total : (∑ t∈T,(hits U A N t).card)=U.card*A.card := by
    change (∑ t∈T,(U.bipartiteBelow rel t).card)=_
    rw [←raw,sum_congr rfl choices,sum_const,nsmul_eq_mul]
    simp
  have sum_le : (∑ _t∈T,U.card*A.card)≤∑ t∈T,(2*N)*(hits U A N t).card := by
    conv_rhs => rw [←mul_sum,total]
    simp [T]
  obtain ⟨t,_,bound⟩ := exists_le_of_sum_le (s:=T) (⟨0,mem_range.mpr (by omega)⟩) sum_le
  refine ⟨t,Nat.le_of_mul_le_mul_left ?_ np⟩
  calc
    N*U.card ≤ (q*A.card)*U.card := Nat.mul_le_mul_right _ dense
    _ = q*(U.card*A.card) := by ring
    _ ≤ q*((2*N)*(hits U A N t).card) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

private noncomputable def factor (q : ℕ) : ℝ := 1-1/(2*(q:ℝ))

set_option maxHeartbeats 2200000 in
theorem shrink {N q : ℕ} {A : Finset ℕ} (np : 0<N) (room : A⊆Icc 1 N) (dense : N≤q*A.card)
    (s : ℕ) (U : Finset ℕ) (site : U⊆Icc 1 N) :
    ∃ ts : List ℕ, ∃ R : Finset ℕ, ts.length=s ∧ (R.card:ℝ)≤(U.card:ℝ)*(factor q)^s ∧
      ∀ x∈U,x∉R → ∃ t∈ts, ∃ a∈A, x+t=a+N := by
  classical
  have qp : 0<q := by
    by_contra! no
    have eq : q=0 := by omega
    rw [eq,Nat.zero_mul] at dense
    omega
  have denom : 0<2*(q:ℝ) := by positivity
  have fp : 0≤factor q := by
    dsimp [factor]; apply sub_nonneg.mpr; apply (div_le_one denom).mpr
    have := (by exact_mod_cast qp : (1:ℝ)≤q); linarith
  induction s generalizing U with
  | zero =>
    refine ⟨[],U,rfl,by simp,?_⟩
    intro x hx hn; exact False.elim (hn hx)
  | succ s ih =>
    obtain ⟨t,hit⟩ := gain np room dense site
    let V := U.filter (fun x => t∉shifts A N x)
    have part : (hits U A N t).card+V.card=U.card := card_filter_add_card_filter_not _
    have support : V⊆U := filter_subset _ _
    have cost : (V.card:ℝ)≤U.card*factor q := by
      have a : (U.card:ℝ)≤2*q*((hits U A N t).card:ℝ) := by exact_mod_cast hit
      have b : ((hits U A N t).card:ℝ)+V.card=U.card := by exact_mod_cast part
      unfold factor
      rw [mul_sub,mul_one,mul_one_div]
      have tmp := (div_le_iff₀ denom).mpr (by nlinarith only [a] : (U.card:ℝ)≤(hits U A N t).card*(2*(q:ℝ)))
      linarith
    obtain ⟨ts,R,len,remaining,covered⟩ := ih V (support.trans site)
    refine ⟨t::ts,R,by simp [len],remaining.trans ?_,?_⟩
    · have mult := mul_le_mul_of_nonneg_right cost (pow_nonneg fp s)
      rw [pow_succ]
      nlinarith only [mult]
    · intro x hx hn
      by_cases v : x∈V
      · obtain ⟨d,hd,a,ha,e⟩ := covered x v hn
        exact ⟨d,List.mem_cons_of_mem _ hd,a,ha,e⟩
      · have ok : t∈shifts A N x := by by_contra h; exact v (mem_filter.mpr ⟨hx,h⟩)
        obtain ⟨a,ha,e⟩ := mem_image.mp ok
        have xu := (mem_Icc.mp (site hx)).2
        exact ⟨t,by simp,a,ha,by omega⟩

set_option maxHeartbeats 2200000 in
theorem interval_cover (j q : ℕ) (A : Finset ℕ) (room : A⊆Icc 1 (4^j)) (dense : 4^j≤q*A.card) :
    ∃ t : Fin (4*q*(j+1))→ℕ, ∀ x∈Icc 1 (4^j), ∃ c,∃ a∈A,x+t c=a+4^j := by
  classical
  let s := 4*q*(j+1)
  have np : 0<4^j := pow_pos (by decide) _
  have qp : 0<q := by
    by_contra! no
    have z : q=0 := by omega
    rw [z,Nat.zero_mul] at dense
    omega
  have denom : 0<2*(q:ℝ) := by positivity
  have fp : 0≤factor q := by
    unfold factor
    apply sub_nonneg.mpr
    apply (div_le_one denom).mpr
    have h : (1:ℝ)≤q := by exact_mod_cast qp
    linarith
  have upper : factor q≤exp (-(1/(2*(q:ℝ)))) := by
    unfold factor
    linarith only [add_one_le_exp (-(1/(2*(q:ℝ))))]
  have e : (4:ℝ)≤exp 2 := by
    have h := add_one_le_exp (1:ℝ)
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith only [h,sq_nonneg (exp 1-2)]
  have sm : (s:ℝ)*(-(1/(2*(q:ℝ))))=-2*((j:ℝ)+1) := by
    dsimp [s]
    push_cast
    field_simp
    ring
  have loss : (4:ℝ)^j * (factor q)^s<1 := by
    apply lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (by norm_num) e j) (pow_le_pow_left₀ fp upper s) (pow_nonneg fp s) (pow_nonneg (exp_pos _).le j))
    rw [←exp_nat_mul,←exp_nat_mul,←exp_add,sm]
    apply exp_lt_one_iff.mpr
    linarith
  obtain ⟨ts,R,len,budget,covers⟩ := shrink np room dense s (Icc 1 (4^j)) (fun _ h => h)
  have correct : (Icc 1 (4^j)).card=4^j := by simp
  rw [correct,Nat.cast_pow,Nat.cast_ofNat] at budget
  have small : (R.card:ℝ)<1 := budget.trans_lt loss
  have hcard : R.card<1 := by exact_mod_cast small
  have empty : R=∅ := card_eq_zero.mp (by omega)
  refine ⟨fun i => ts.get ⟨i.val,len.symm ▸ i.isLt⟩,?_⟩
  intro x hx
  obtain ⟨d,hd,a,ha,eq⟩ := covers x hx (by simp [empty])
  obtain ⟨i,ei⟩ := List.mem_iff_get.mp hd
  refine ⟨⟨i.val,by change i.val<s; rw [←len]; exact i.isLt⟩,a,ha,?_⟩
  simpa [←ei] using eq
end ProgressionFreeTranslateCover

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1.H2 := ProgressionFreeTranslateCover.interval_cover
