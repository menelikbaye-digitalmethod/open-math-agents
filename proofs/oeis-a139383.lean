import OMAStatements.S_oeis_a139383

/-!
# Adding a level to a hierarchy of set partitions

Václav Kotěšovec conjectured in 2015 that A139383(n) is asymptotic to
exp(-1) times A261280(n). Heinz's iterated exponential generating functions
and Kruchinin's Stirling recurrence identify the underlying hierarchy counts.
The registered statement uses two different recurrences, one with a finite
fuel parameter. We identify both at positive sizes.

An ordered hierarchy on n+1 leaves is encoded by the levels of its n gaps.
Its branching multiplicities prescribe a weight on each word of gap levels.
Deleting a vacant level identifies the ratio of counts with the weighted
fraction of vacant levels. The two-level avoidance counts control variance.
Coincident cuts at the same branch give a bound on the average log penalty,
ensuring that the weighted fraction has limit exp(-1).
-/
namespace HigherBell
open PowerSeries Finset
noncomputable section

def step : PowerSeries ℚ := exp ℚ-1
def tree : ℕ → PowerSeries ℚ
  | 0 => X
  | h+1 => step.subst (tree h)

theorem step_zero : constantCoeff step=0 := by simp [step]

theorem tree_zero (h:ℕ) : constantCoeff (tree h)=0 := by
  induction h with
  | zero => simp [tree]
  | succ h ih => exact constantCoeff_subst_eq_zero ih step step_zero

theorem tree_has (h:ℕ) : HasSubst (tree h) := .of_constantCoeff_zero' (tree_zero h)
theorem step_has : HasSubst step := .of_constantCoeff_zero' step_zero

theorem tree_right (h:ℕ) : tree (h+1)=(tree h).subst step := by
  induction h with
  | zero => simp [tree,subst_X step_has]
  | succ h ih =>
    calc
      tree ((h+1)+1) = step.subst (tree (h+1)) := rfl
      _ = step.subst ((tree h).subst step : PowerSeries ℚ) := by rw [ih]
      _ = (tree (h+1)).subst step := (subst_comp_subst_apply (R:=ℚ) (S:=ℚ) (T:=ℚ) (tree_has h) step_has step).symm

def jet (f:PowerSeries ℚ) (n:ℕ) : ℚ := n.factorial * coeff n f

theorem jet_deriv (f:PowerSeries ℚ) (n:ℕ) : jet (derivative ℚ f) n = jet f (n+1) := by
  rw [jet,jet,coeff_derivative,Nat.factorial_succ];push_cast;ring

theorem jet_mul (f g:PowerSeries ℚ) (n:ℕ) :
    jet (f*g) n = ∑ i ∈ range (n+1), (n.choose i:ℚ)*jet f i*jet g (n-i) := by
  rw [jet,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (n.choose i : ℚ)*(i.factorial:ℚ)*(n-i).factorial=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hi)
  unfold jet
  linear_combination (coeff i f * coeff (n-i) g) * -h

def seeded (h:ℕ) : PowerSeries ℚ := tree (h+1)+1

theorem seeded_zero (h:ℕ) : jet (seeded h) 0=1 := by simp [jet,seeded,coeff_zero_eq_constantCoeff_apply,tree_zero]
theorem jet_seeded (h n:ℕ) (hn:0<n) : jet (seeded h) n = jet (tree (h+1)) n := by
  simp [jet,seeded,coeff_one,hn.ne']
theorem seeded_exp (h:ℕ) : seeded h = (exp ℚ).subst (tree h) := by
  rw [seeded,tree,step,subst_sub (tree_has h)]
  have e : (1:PowerSeries ℚ).subst (tree h) = 1 := by
    rw [←coe_substAlgHom (tree_has h),map_one]
  rw [e];simp

theorem derivative_seeded (h:ℕ) : derivative ℚ (seeded (h+1)) =
    derivative ℚ (seeded h)*seeded (h+1) := by
  rw [seeded_exp,derivative_subst (tree_has _),derivative_exp,←seeded_exp]
  have E : derivative ℚ (seeded h)=derivative ℚ (tree (h+1)) := by simp [seeded]
  rw [E,mul_comm]
end
end HigherBell

namespace HigherBell
open OMA.S_oeis_a139383 Finset PowerSeries
noncomputable section

theorem F_seeded (h n : ℕ) : (F h n : ℚ) = jet (seeded h) n := by
  induction h generalizing n with
  | zero =>
    rw [seeded_exp,tree,X_subst,jet,coeff_exp]
    simp [F, Nat.factorial_ne_zero]
  | succ h ih =>
    have all (m : ℕ) : ∀ f, m≤f → (PF (F h) f m : ℚ) = jet (seeded (h+1)) m := by
      induction m using Nat.strong_induction_on with
      | h m rec =>
        intro f hmf
        cases m with
        | zero => cases f <;> simp [PF,seeded_zero]
        | succ m =>
          obtain ⟨f,rfl⟩ : ∃g,f=g+1 := ⟨f-1,by omega⟩
          rw [PF, Nat.cast_sum,←jet_deriv,derivative_seeded,jet_mul]
          apply Finset.sum_congr rfl
          intro j hj
          have L := mem_range_succ_iff.mp hj
          rw [Nat.cast_mul,Nat.cast_mul,ih,rec (m-j) (by omega) f (by omega),jet_deriv]
    exact all n n (le_refl n)

theorem F_coeff (h n : ℕ) (hn:0<n) :
    (F h n : ℚ) = (n.factorial:ℚ)*coeff n (tree (h+1)) :=
  (F_seeded h n).trans (jet_seeded h n hn)

end
end HigherBell

namespace HigherBell
open OMA.S_oeis_a139383 Finset PowerSeries
noncomputable section

private theorem step_deriv : derivative ℚ step = step+1 := by simp [step,derivative_exp]

theorem stirling_jet (n i : ℕ) :
    jet (step^i) n = (i.factorial:ℚ)*(S2 n i : ℚ) := by
  induction n generalizing i with
  | zero => cases i <;> simp [jet,coeff_zero_eq_constantCoeff_apply,step_zero,S2]
  | succ n ih =>
    cases i with
    | zero => simp [jet,coeff_one,S2]
    | succ i =>
      have D : derivative ℚ (step^(i+1)) =
          (i+1) • (step^(i+1)+step^i) := by
        rw [PowerSeries.derivative_pow,step_deriv]
        simp [nsmul_eq_mul,pow_succ];ring
      rw [←jet_deriv,D]
      have A : jet ((i+1) • (step^(i+1)+step^i)) n =
        ((i:ℚ)+1)*(jet (step^(i+1)) n+jet (step^i) n) := by
        unfold jet
        rw [map_nsmul, map_add]
        simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one];ring
      rw [A,ih,ih,S2,Nat.factorial_succ]
      push_cast
      ring

theorem jet_subst_step (g:PowerSeries ℚ) (n:ℕ) (hn:0<n) :
    jet (g.subst step) n = ∑ i ∈ Icc 1 n, (S2 n i : ℚ)*jet g i := by
  have sf : Function.support (fun i:ℕ=>coeff i g • coeff n (step ^ i)) ⊆ (Icc 1 n : Finset ℕ) := by
    intro i hi
    rw [Function.mem_support] at hi
    simp only [Finset.mem_coe, Finset.mem_Icc]
    by_cases i0 : i=0
    · subst i;simp [coeff_one,hn.ne'] at hi
    refine ⟨by omega,?_⟩
    by_contra! h
    have ord := le_order_pow_of_constantCoeff_eq_zero i step_zero
    have nlt : (n:ℕ∞) < (i:ℕ∞) := by exact_mod_cast h
    have e := coeff_of_lt_order (R:=ℚ) n (lt_of_lt_of_le nlt ord)
    simp [e] at hi
  rw [jet,coeff_subst' step_has,finsum_eq_sum_of_support_subset _ sf,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_eq_mul,jet]
  have H:=stirling_jet n i
  unfold jet at H
  linear_combination coeff i g * H

theorem Tl_coeff (h n : ℕ) (hn:0<n) :
    (Tl h n : ℚ) = (n.factorial:ℚ)*coeff n (tree (h+1)) := by
  change _ = jet _ n
  induction h generalizing n with
  | zero =>
    simp only [tree,X_subst,step,jet,map_sub,coeff_one,if_neg hn.ne',sub_zero,coeff_exp,Tl]
    simp [Nat.factorial_ne_zero]
  | succ h ih =>
    rw [tree_right (h+1),jet_subst_step _ n hn,Tl,Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_mul,ih _ (mem_Icc.mp hi).1]

end
end HigherBell

namespace HigherBell
open OMA.S_oeis_a139383 PowerSeries
theorem diagonal (n : ℕ) : 
    (a (n+1) : ℚ) = ((n+1).factorial:ℚ)*coeff (n+1) (tree (n+1)) ∧
    (b (n+1) : ℚ) = ((n+1).factorial:ℚ)*coeff (n+1) (tree ((n+1)+1)) := by
  constructor
  · simpa [a] using Tl_coeff n (n+1) (by omega)
  · exact F_coeff (n+1) (n+1) (by omega)
end HigherBell

namespace HigherBell
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section

abbrev Word (n : ℕ) := Fin n → Fin (n+2)
def avoid {n : ℕ} (s : Finset (Fin (n+2))) (w : Word n) : ℝ :=
  if ∀ j, w j ∉ s then 1 else 0
def empty {n : ℕ} (w : Word n) : ℝ := 𝔼 i, avoid {i} w
def vacancy (n : ℕ) : ℝ := (((n:ℝ)+1)/(n+2))^n

theorem avoid_expect {n : ℕ} (s : Finset (Fin (n+2))) :
    (𝔼 w : Word n, avoid s w) = (((n+2-s.card : ℕ):ℝ)/(n+2))^n := by
  let e : {w : Word n // ∀ j, w j ∉ s} ≃ (Fin n → ↥(sᶜ)) :=
    { toFun := fun w i => ⟨w.val i,mem_compl.mpr (w.property i)⟩
      invFun := fun w => ⟨fun i => (w i).val,fun i => mem_compl.mp (w i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.expect_eq_sum_div_card]
  simp only [avoid,Finset.sum_boole,← Fintype.card_subtype, Fintype.card_congr e,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Finset.card_compl,div_pow, Nat.cast_pow,
    Nat.cast_add,Nat.cast_ofNat]

theorem one_vac {n : ℕ} (i : Fin (n+2)) :
    (𝔼 w : Word n, avoid {i} w) = vacancy n := by
  rw [avoid_expect]
  simp [vacancy]

theorem two_vac {n : ℕ} (i j : Fin (n+2)) (h : i ≠ j) :
    (𝔼 w : Word n, avoid {i} w * avoid {j} w) ≤ (vacancy n)^2 := by
  have hmul (w : Word n) : avoid {i} w * avoid {j} w = avoid {i,j} w := by
    simp only [avoid,mem_singleton,mem_insert,not_or]
    split_ifs <;> simp_all <;> grind
  simp_rw [hmul]
  rw [avoid_expect]
  simp only [card_insert_of_notMem (show i ∉ ({j}:Finset _) by simpa using h),card_singleton, Nat.reduceAdd,
    Nat.add_sub_cancel, vacancy]
  rw [←pow_mul, Nat.mul_comm n 2, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  have hn : (0:ℝ)<n+2 := by positivity
  field_simp
  nlinarith

theorem mean_empty (n : ℕ) : (𝔼 w : Word n, empty w) = vacancy n := by
  simp only [empty]
  rw [Finset.expect_comm]
  simp [one_vac]

theorem centered_pair {n : ℕ} (i j : Fin (n+2)) :
    (𝔼 w : Word n, (avoid {i} w-vacancy n)*(avoid {j} w-vacancy n))
      ≤ (if i=j then 1 else 0) := by
  have decomp (w : Word n) :
      (avoid {i} w-vacancy n)*(avoid {j} w-vacancy n) =
        avoid {i} w*avoid {j} w-(avoid {i} w*vacancy n+avoid {j} w*vacancy n)+(vacancy n)^2 := by ring
  simp_rw [decomp]
  rw [Finset.expect_add_distrib,Finset.expect_sub_distrib,Finset.expect_add_distrib,
    ←Finset.expect_mul,←Finset.expect_mul,one_vac,one_vac,Fintype.expect_const]
  split_ifs with h
  · have hup : (𝔼 w : Word n, avoid {i} w * avoid {j} w) ≤ 1 :=
      Finset.expect_le univ_nonempty (by intros; simp only [avoid]; split_ifs <;> norm_num)
    nlinarith [sq_nonneg (vacancy n)]
  · linarith [two_vac i j h, sq (vacancy n)]

theorem empty_variance (n : ℕ) :
    (𝔼 w : Word n, (empty w-vacancy n)^2) ≤ 1/(n+2) := by
  let g (w : Word n) (i : Fin (n+2)) := avoid {i} w-vacancy n
  have calc1 (w : Word n) : empty w-vacancy n = 𝔼 i, g w i := by
    rw [Finset.expect_sub_distrib, Fintype.expect_const]; rfl
  simp_rw [calc1,pow_two,Fintype.expect_mul_expect]
  rw [Finset.expect_comm]
  have inn (i : Fin (n+2)) : (𝔼 w : Word n, 𝔼 j, g w i * g w j) ≤ 1/(n+2) := by
    rw [Finset.expect_comm]
    apply le_trans (Finset.expect_le_expect (fun j _ => centered_pair i j))
    rw [Fintype.expect_eq_sum_div_card]
    simp
  exact Finset.expect_le univ_nonempty (fun i _ => inn i)

end
end HigherBell

namespace HigherBell
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section

def Earlier {n : ℕ} (w : Word n) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun i => i<j ∧ w i=w j ∧ ∀ l, i<l → l<j → w i≤w l
def weight {n : ℕ} (w : Word n) : ℝ := ∏ j, (2:ℝ)/((Earlier w j).card+2)
def mass (n : ℕ) : ℝ := 𝔼 w : Word n, weight w
def tilted (n : ℕ) : ℝ := (𝔼 w : Word n, weight w * empty w)/mass n

theorem weight_pos {n : ℕ} (w : Word n) : 0 < weight w :=
  Finset.prod_pos (fun _ _ => by positivity)
theorem weight_le_one {n : ℕ} (w : Word n) : weight w ≤ 1 := by
  apply Finset.prod_le_one
  · intro i _; positivity
  · intro i _; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) (Earlier w i).card]
theorem mass_pos (n : ℕ) : 0 < mass n := by
  rw [mass,Fintype.expect_eq_sum_div_card]
  apply div_pos
  · exact Finset.sum_pos (fun w _ => weight_pos w) Finset.univ_nonempty
  · exact_mod_cast Fintype.card_pos
end
end HigherBell

namespace HigherBell
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section

theorem tilt_variance (n : ℕ) :
    (tilted n - vacancy n)^2 ≤ 1/(((n:ℝ)+2)*mass n) := by
  let X (w : Word n) := empty w - vacancy n
  have H := Finset.expect_mul_sq_le_sq_mul_sq univ (@weight n) X
  have hW : (𝔼 w : Word n, weight w ^ 2) ≤ mass n := Finset.expect_le_expect
    (fun w _ => by nlinarith [mul_nonneg (weight_pos w).le (sub_nonneg.mpr (weight_le_one w))])
  have hX : 0 ≤ 𝔼 w : Word n, X w^2 := Finset.expect_nonneg (by intros; positivity)
  have pos := mass_pos n
  have hN : (0:ℝ) < n+2 := by positivity
  have hE : (𝔼 w : Word n, weight w * X w) =
      (𝔼 w : Word n, weight w*empty w) - mass n*vacancy n := by
    simp only [X,mul_sub,Finset.expect_sub_distrib,←Finset.expect_mul,mass]
  rw [hE] at H
  have bound := H.trans <| mul_le_mul hW (empty_variance n) hX pos.le
  unfold tilted
  field_simp at bound ⊢
  exact bound

theorem vacancy_limit :
    Tendsto vacancy atTop (𝓝 (Real.exp (-1))) := by
  have hinv := tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(2:ℝ))))
  have h : Tendsto (fun n : ℕ => (n:ℝ)*(-1/((n:ℝ)+2))) atTop (𝓝 (-1)) := by
    have H := (hinv.const_mul 2).sub (tendsto_const_nhds (x:=(1:ℝ)))
    simp only [mul_zero,zero_sub] at H
    apply H.congr
    intro n
    change 2*((n:ℝ)+2)⁻¹-1 = _
    field_simp
    ring
  apply (Real.tendsto_one_add_pow_exp_of_tendsto h).congr
  intro n
  unfold vacancy
  congr 1
  field_simp
  ring

theorem tilt_limit
    (h : Tendsto (fun n : ℕ => ((n:ℝ)+2)*mass n) atTop atTop) :
    Tendsto tilted atTop (𝓝 (Real.exp (-1))) := by
  have sq0 : Tendsto (fun n => (tilted n-vacancy n)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) (fun n => tilt_variance n)
    simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp h
  have a0 := Real.continuous_sqrt.continuousAt.tendsto.comp sq0
  simp only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] at a0
  have d0 : Tendsto (fun n => tilted n-vacancy n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using a0)
  simpa using d0.add vacancy_limit
end
end HigherBell

namespace HigherBell
open Finset
open scoped BigOperators Classical
noncomputable section
def past {n h : ℕ} (w : Fin n → Fin h) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun i => i<j ∧ w i=w j ∧ ∀ l, i<l → l<j → w i≤w l
def gapWeight {n h : ℕ} (w : Fin n → Fin h) : ℝ := ∏ j, 2/((past w j).card+2)
def gapSum (n h : ℕ) : ℝ := ∑ w : Fin n → Fin h, gapWeight w
end
end HigherBell

namespace HigherBell
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section

theorem gapWeight_map {n h h' : ℕ} (e : Fin h ↪o Fin h') (w : Fin n → Fin h) :
    gapWeight (fun a => e (w a)) = gapWeight w := by
  simp [gapWeight,past]

private def omitLevel {n : ℕ} (i : Fin (n+2)) :
    (Fin n → Fin (n+1)) ≃ {w : Word n // ∀ j, w j ∉ ({i}: Finset _)} where
  toFun w := ⟨fun j => i.succAbove (w j),by simp⟩
  invFun w j := i.succAboveOrderIso.symm
    ⟨w.val j, mem_compl.mpr (w.property j)⟩
  left_inv w := by
    funext j
    exact i.succAboveOrderIso.symm_apply_apply (w j)
  right_inv w := by
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (i.succAboveOrderIso.apply_symm_apply
      ⟨w.val j, mem_compl.mpr (w.property j)⟩)

theorem weighted_skip {n : ℕ} (i : Fin (n+2)) :
    (∑ w : Word n, weight w*avoid {i} w) = gapSum n (n+1) := by
  simp only [avoid,mul_ite,mul_one,mul_zero,←Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun w : Word n => ∀ j, w j ∉ ({i}:Finset _)) _ (by simp)]
  unfold gapSum
  symm
  apply Fintype.sum_equiv (omitLevel i)
  intro w
  exact (gapWeight_map i.succAboveOrderEmb w).symm

theorem tilted_ratio (n : ℕ) : tilted n = gapSum n (n+1)/gapSum n (n+2) := by
  have hw : (∑ w : Word n, weight w*empty w) = gapSum n (n+1) := by
    simp only [empty,Finset.mul_expect,←Finset.expect_sum_comm,weighted_skip,Fintype.expect_const]
  unfold tilted mass
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,hw]
  change _ / _ / (gapSum n (n+2) / _) = _
  have hn : (Fintype.card (Word n):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
end
end HigherBell

namespace HigherBell
open Filter Topology Asymptotics OMA.S_oeis_a139383 PowerSeries
open scoped Classical
noncomputable section

theorem finish
    (treeGap : ∀ n h : ℕ, ((coeff (n+1) (tree h) : ℚ) : ℝ) =
      gapSum n h / 2^n)
    (growth : Tendsto (fun n : ℕ => ((n:ℝ)+2)*mass n) atTop atTop) :
    Asymptotics.IsEquivalent atTop (fun n => (a n : ℝ)) (fun n => Real.exp (-1) * b n) := by
  have data (n : ℕ) : (a (n+1):ℝ) = ((n+1).factorial:ℝ)*(gapSum n (n+1)/2^n) ∧
      (b (n+1):ℝ) = ((n+1).factorial:ℝ)*(gapSum n (n+2)/2^n) := by
    obtain ⟨ha,hb⟩ := diagonal n
    constructor
    · rw [←treeGap]
      exact_mod_cast ha
    · rw [←treeGap]
      exact_mod_cast hb
  have sumpos (n : ℕ) : 0 < gapSum n (n+2) := by
    apply Finset.sum_pos (s:=Finset.univ)
    · exact fun w _ => weight_pos w
    · exact Finset.univ_nonempty
  have bp (n : ℕ) : 0 < (b (n+1):ℝ) := by
    rw [(data n).2]
    have := sumpos n
    positivity
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · apply (tendsto_add_atTop_iff_nat 1).mp
    have lim := (tilt_limit growth).div_const (Real.exp (-1))
    rw [div_self (Real.exp_ne_zero _)] at lim
    apply lim.congr
    intro n
    change tilted n / Real.exp (-1) = (a (n+1):ℝ)/(Real.exp (-1)*b (n+1))
    rw [tilted_ratio,(data n).1,(data n).2]
    have hn : (0:ℝ) < (n+1).factorial := by positivity
    field_simp
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact mul_ne_zero (Real.exp_ne_zero _) (bp j).ne'
end
end HigherBell

namespace HigherBell
open Finset
open scoped BigOperators Classical
noncomputable section

-- The word argument here lists the earlier gaps in reverse index order.
def seen (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::v => if b<a then 0 else seen a v + if a=b then 1 else 0

def revPay : List ℕ → ℝ
  | [] => 1
  | a::v => (2/((seen a v : ℝ)+2))*revPay v

def pay (v : List ℕ) : ℝ := revPay v.reverse

theorem seen_zero (u : List ℕ) : seen 0 u = u.count 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => by_cases ha : a=0 <;> simp [seen,ih,ha,Ne.symm]

theorem seen_succ (a : ℕ) (v : List ℕ) : seen (a+1) (v.map Nat.succ) = seen a v := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [seen,ih]

theorem seen_cut (a : ℕ) (v u : List ℕ) : seen (a+1) (v.map Nat.succ ++ 0::u) = seen a v := by
  induction v with
  | nil => simp [seen]
  | cons b v ih => simp [seen,ih]

theorem revPay_succ (v : List ℕ) : revPay (v.map Nat.succ)=revPay v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [revPay,seen_succ,ih]

theorem revPay_cut (v u : List ℕ) : revPay (v.map Nat.succ ++ 0::u)=revPay v*(2/((u.count 0:ℝ)+2))*revPay u := by
  induction v with
  | nil => simp [revPay,seen_zero]
  | cons a v ih => simp [revPay,seen_cut,ih]; ring

theorem pay_succ (v : List ℕ) : pay (v.map Nat.succ)=pay v := by
  simp [pay,← List.map_reverse,revPay_succ]

theorem pay_cut (u v : List ℕ) : pay (u++[0]++v.map Nat.succ) = pay u*(2/((u.count 0:ℝ)+2))*pay v := by
  simp [pay,← List.map_reverse,revPay_cut,List.append_assoc];ring

theorem seen_ofFn {h n : ℕ} (w : Fin n → Fin h) (a : ℕ) :
    seen a (List.ofFn (fun j=>(w j).val)).reverse =
    (univ.filter fun i => (w i).val=a ∧ ∀ l, i<l → a≤(w l).val).card := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,seen]
    rw [ih (fun i=>w i.castSucc),Finset.card_filter,Finset.card_filter,Fin.sum_univ_castSucc]
    have H (i:Fin n) : ¬ (Fin.last n < i.castSucc) := not_lt.mpr (Fin.le_last _)
    simp [Fin.forall_fin_succ',H]
    by_cases ha : (w (Fin.last n)).val<a
    · simp [ha,not_le.mpr ha,Nat.ne_of_lt ha]
    · simp [ha,le_of_not_gt ha,eq_comm]

theorem past_last {h n : ℕ} (w : Fin (n+1) → Fin h) :
    (past w (Fin.last n)).card = seen (w (Fin.last n)).val
      (List.ofFn (fun i : Fin n => (w i.castSucc).val)).reverse := by
  rw [show (List.ofFn (fun i : Fin n => (w i.castSucc).val)) = List.ofFn (fun i=>( (fun x : Fin n => w x.castSucc) i).val) by rfl,
    seen_ofFn (fun i : Fin n => w i.castSucc)]
  simp only [past,Finset.card_filter,Fin.sum_univ_castSucc,Fin.castSucc_lt_last,Fin.forall_fin_succ',
    Fin.castSucc_lt_castSucc_iff,lt_self_iff_false,forall_const,false_implies,implies_true,and_true,
    true_and,false_and,ite_false,add_zero,Fin.val_inj,Fin.le_def]
  apply sum_congr rfl
  intro i _
  by_cases he : w i.castSucc=w (Fin.last n) <;> simp [he]

theorem past_cast {h n : ℕ} (w : Fin (n+1) → Fin h) (j:Fin n) :
    (past w j.castSucc).card=(past (fun i : Fin n=>w i.castSucc) j).card := by
  have H (i:Fin n) : ¬ (Fin.last n < i.castSucc) := not_lt.mpr (Fin.le_last _)
  simp [past,Finset.card_filter, -Finset.sum_boole, Fin.sum_univ_castSucc,Fin.forall_fin_succ',H]

theorem pay_ofFn {h n : ℕ} (w:Fin n→Fin h) :
    pay (List.ofFn fun i => (w i).val)=gapWeight w := by
  induction n with
  | zero => simp [pay,revPay,gapWeight]
  | succ n ih =>
    rw [pay,List.ofFn_succ',List.concat_eq_append,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,revPay]
    rw [←past_last,gapWeight,Fin.prod_univ_castSucc]
    have E := ih (fun i:Fin n=>w i.castSucc)
    unfold pay gapWeight at E
    rw [E]
    simp_rw [past_cast]
    ring
end
end HigherBell

namespace HigherBell
open Finset
noncomputable def sc (h n : ℕ) (f : List ℕ → ℝ) : ℝ :=
  ∑ w : Fin n → Fin h, f (List.ofFn fun j => (w j).val)

@[simp] theorem sc_empty (h : ℕ) (f : List ℕ → ℝ) : sc h 0 f = f [] := by simp [sc]

theorem sc_add (h n : ℕ) (f g : List ℕ → ℝ) :
    sc h n (fun u => f u + g u) = sc h n f + sc h n g := by simp [sc, sum_add_distrib]

theorem sc_snoc (h n : ℕ) (f : List ℕ → ℝ) :
    sc h (n+1) f = sc h n (fun u => ∑ j : Fin h, f (u++[j.val])) := by
  unfold sc
  rw [←(Fin.snocEquiv (fun _ : Fin (n+1) => Fin h)).sum_comp
    (fun w => f (List.ofFn fun j => (w j).val)), Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro j _
  change f (List.ofFn fun i => (Fin.snoc (α:=fun _ : Fin (n+1) => Fin h) w j i).val) = _
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

/-- Classify a word by the position of its last zero; its suffix uses only positive letters. -/
theorem sc_last_zero (h n : ℕ) (f : List ℕ → ℝ) :
    sc (h+1) n f = sc h n (fun v => f (v.map Nat.succ)) +
      ∑ i ∈ range n, sc (h+1) i (fun u => sc h (n-1-i) (fun v => f (u++[0]++v.map Nat.succ))) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let J (u : List ℕ) := ∑ j : Fin h, f (u++[j.val+1])
    have last : sc (h+1) (n+1) f = sc (h+1) n (fun u => f (u++[0])) + sc (h+1) n J := by
      rw [sc_snoc,←sc_add]
      congr 1; funext u
      rw [Fin.sum_univ_succ]; rfl
    rw [last, ih J, sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self,sc_empty,List.map_nil,List.append_nil]
    have first : sc h n (fun v => J (v.map Nat.succ)) = sc h (n+1) (fun v => f (v.map Nat.succ)) := by
      rw [sc_snoc]
      congr 1
      funext v
      simp [J]
    rw [first]
    have body (i : ℕ) (hi : i ∈ range n) :
        sc (h+1) i (fun u => sc h (n-1-i) (fun v => J (u++[0]++v.map Nat.succ))) =
        sc (h+1) i (fun u => sc h (n-i) (fun v => f (u++[0]++v.map Nat.succ))) := by
      have hin := mem_range.mp hi
      have hi' : n-i=(n-1-i)+1 := by omega
      rw [hi']
      congr 1
      funext u
      rw [sc_snoc]
      congr 1
      funext v
      simp [J,List.append_assoc]
    rw [sum_congr rfl body]
    ring
end HigherBell

namespace HigherBell
open PowerSeries Finset
open scoped BigOperators Classical
noncomputable section

def tier (h k n : ℕ) : ℝ := (coeff (n+1) (tree h ^ (k+1)):ℚ) / ((k+1).factorial:ℝ)

theorem ordered (h n : ℕ) : (coeff (n+1) (tree (h+1)):ℚ) = ∑ k ∈ range (n+1), tier h k n := by
  have sf : Function.support (fun i:ℕ => coeff i step • coeff (n+1) (tree h ^i)) ⊆ (range (n+2) : Finset ℕ) := by
    intro i hi
    rw [Function.mem_support] at hi
    simp only [mem_range,mem_coe]
    by_contra! hi'
    have hi'' : ((n+1:ℕ):ℕ∞)<(i:ℕ∞) := by exact_mod_cast (show n+1 < i from by omega)
    have hh:=coeff_of_lt_order (R:=ℚ) (n+1) (lt_of_lt_of_le hi'' (le_order_pow_of_constantCoeff_eq_zero i (tree_zero h)))
    simp [hh] at hi
  rw [tree,coeff_subst' (tree_has h),finsum_eq_sum_of_support_subset _ sf,sum_range_succ']
  simp [step,coeff_one,coeff_exp,smul_eq_mul,tier,div_eq_inv_mul]

theorem tier_zero (h n : ℕ) : tier h 0 n = (coeff (n+1) (tree h) : ℚ) := by simp [tier]

theorem coeff_step_product (f g : PowerSeries ℚ) (hf : constantCoeff f=0) (hg : constantCoeff g=0) (n:ℕ) :
    coeff (n+1) (f*g) = ∑ i ∈ range n, coeff (i+1) f * coeff ((n-1-i)+1) g := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ']
  simp only [coeff_zero_eq_constantCoeff_apply,hf,zero_mul,add_zero]
  rw [sum_range_succ]
  simp only [Nat.sub_self,coeff_zero_eq_constantCoeff_apply,hg,mul_zero,add_zero]
  apply sum_congr rfl
  intro i hi
  have : n+1-(i+1)=(n-1-i)+1 := by have := mem_range.mp hi;omega
  rw [this]

theorem tier_succ (h k n:ℕ) :
    tier h (k+1) n = ∑ i ∈ range n, tier h k i / ((k:ℝ)+2) * (coeff ((n-1-i)+1) (tree h):ℚ) := by
  have hc : constantCoeff (tree h^(k+1))=0 := by simp [tree_zero]
  rw [tier,pow_succ,coeff_step_product _ _ hc (tree_zero h),Rat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [tier,Nat.factorial_succ (k+1),Rat.cast_mul]
  push_cast
  field_simp
  ring
end
end HigherBell

namespace HigherBell
open Finset PowerSeries
open scoped BigOperators Classical
noncomputable section

def fee (u:List ℕ) : ℝ := pay u / 2^u.length
theorem fee_succ (v:List ℕ) : fee (v.map Nat.succ)=fee v := by simp [fee,pay_succ]
theorem fee_cut (u v:List ℕ) : fee (u++[0]++v.map Nat.succ)=fee u / ((u.count 0:ℝ)+2) * fee v := by
  unfold fee
  rw [pay_cut]
  simp [pow_add,pow_succ]
  ring

theorem zeros_succ (v : List ℕ) : (v.map Nat.succ).count 0=0 := by
  induction v with | nil => rfl | cons a v ih => simp [ih]

def part (h k n:ℕ) := sc (h+1) n (fun u=>if u.count 0=k then fee u else 0)

theorem part_zero (h n:ℕ) : part h 0 n=sc h n fee := by
  rw [part,sc_last_zero]
  simp only [zeros_succ,fee_succ,if_true,List.count_append,List.count_singleton_self,add_zero,Nat.add_one_ne_zero,if_false]
  simp [sc]

theorem part_succ (h k n:ℕ) : part h (k+1) n =
    ∑ i ∈ range n, part h k i / ((k:ℝ)+2) * sc h (n-1-i) fee := by
  rw [part,sc_last_zero]
  simp only [zeros_succ,Nat.zero_ne_add_one,ite_false,sc,Finset.sum_const_zero,zero_add,List.count_append,
    List.count_singleton_self,add_zero,Nat.add_right_cancel_iff,fee_cut]
  apply sum_congr rfl
  intro i _
  simp only [part,sc,Finset.sum_div,Finset.sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases he : (List.ofFn fun j => ((w j):ℕ)).count 0=k
  · simp [he,Finset.mul_sum]
  · simp [he]

theorem sum_part (h n:ℕ) : sc (h+1) n fee = ∑ k ∈ range (n+1), part h k n := by
  simp only [part,sc]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have hc : (List.ofFn fun i => ((w i):ℕ)).count 0 ≤ n := by simpa using List.count_le_length (a:=0) (l:=List.ofFn fun i => ((w i):ℕ))
  simp [Finset.sum_ite_eq,hc]

theorem mass_tree (h n:ℕ) : sc h n fee = (coeff (n+1) (tree h):ℚ) := by
  induction h generalizing n with
  | zero =>
    cases n with
    | zero => simp [fee,pay,revPay,tree]
    | succ n => simp [sc,tree,coeff_X]
  | succ h ih =>
    have byCount (k n : ℕ) : part h k n=tier h k n := by
      induction k generalizing n with
      | zero => rw [part_zero,ih,tier_zero]
      | succ k kh =>
        rw [part_succ,tier_succ]
        apply sum_congr rfl
        intro i _
        rw [kh,ih]
    rw [sum_part,ordered]
    exact sum_congr rfl (fun k _ => byCount k n)

theorem gap_tree (n h : ℕ) : (coeff (n+1) (tree h) : ℚ) = gapSum n h / 2^n := by
  rw [←mass_tree]
  simp [sc,fee,pay_ofFn,gapSum,Finset.sum_div]
end
end HigherBell

namespace HigherBell
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section

def slot {n : ℕ} (i j : Fin n) (t : Fin (n+2)) (l : Fin n) : Finset (Fin (n+2)) :=
  if l = i ∨ l = j then {t} else if l ∈ Ioo i j then Ici t else univ

def hit {n : ℕ} (i j : Fin n) (t : Fin (n+2)) (w : Word n) : ℝ :=
  if ∀ l, w l ∈ slot i j t l then 1 else 0

theorem hit_iff {n : ℕ} (w : Word n) (i j : Fin n) (t : Fin (n+2)) (hij : i < j) :
    (∀ l, w l ∈ slot i j t l) ↔ i ∈ Earlier w j ∧ w i = t := by
  constructor
  · intro h
    have hi : w i = t := by simpa [slot] using h i
    have hj : w j = t := by simpa [slot] using h j
    refine ⟨mem_filter.mpr ⟨mem_univ _,hij,hi.trans hj.symm,?_⟩,hi⟩
    intro l hl hl'
    simpa [slot, hl.ne',hl'.ne,mem_Ioo.mpr ⟨hl,hl'⟩,hi] using h l
  · rintro ⟨hh,hi⟩
    obtain ⟨_,_,he,hmid⟩ := mem_filter.mp hh
    intro l
    by_cases e : l=i ∨ l=j
    · rcases e with rfl|rfl <;> simp [slot,hi,←he]
    · by_cases g : l ∈ Ioo i j
      · simpa [slot,e,g,←hi] using hmid l (mem_Ioo.mp g).1 (mem_Ioo.mp g).2
      · simp [slot,e,g]

theorem hit_expect {n : ℕ} (i j : Fin n) (t : Fin (n+2)) (hij : i < j) :
    (𝔼 w : Word n, hit i j t w) = 1/((n:ℝ)+2)^2 *
      ((1 - (t.val:ℝ)/((n:ℝ)+2))^(j.val-i.val-1)) := by
  let S := slot i j t
  let e : {w : Word n // ∀ l, w l ∈ S l} ≃ (∀ l, ↥(S l)) :=
    { toFun := fun w l => ⟨w.val l,w.property l⟩
      invFun := fun w => ⟨fun l => (w l).val,fun l => (w l).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hN : ((n:ℝ)+2) ≠ 0 := by positivity
  rw [Fintype.expect_eq_sum_div_card]
  simp only [hit,Finset.sum_boole,← Fintype.card_subtype]
  rw [Fintype.card_congr e]
  simp only [Fintype.card_pi, Fintype.card_coe,Fintype.card_fin,Nat.cast_prod,Nat.cast_add,Nat.cast_ofNat]
  rw [← prod_div_distrib]
  have hcalc (l : Fin n) : ((S l).card:ℝ)/((n:ℝ)+2) =
      (if l=i then ((n:ℝ)+2)⁻¹ else 1)*(if l=j then ((n:ℝ)+2)⁻¹ else 1)*
      (if l ∈ Ioo i j then 1-(t.val:ℝ)/((n:ℝ)+2) else 1) := by
    by_cases e1 : l=i
    · subst l; simp [S,slot,hij.ne]
    by_cases e2 : l=j
    · subst l; simp [S,slot,hij.ne']
    by_cases h : l ∈ Ioo i j
    · have ht : t.val ≤ n+2 := t.isLt.le
      simp [S,slot,e1,e2,h,Fin.card_Ici,Nat.cast_sub ht]
      field_simp
    · simp [S,slot,e1,e2,h,hN]
  simp_rw [hcalc]
  simp only [prod_mul_distrib,Fintype.prod_ite_eq',Fintype.prod_ite_mem,prod_const,Fin.card_Ioo]
  simp [one_div,pow_two]
end
end HigherBell

namespace HigherBell
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
theorem distance_sum {n : ℕ} (j : Fin n) (q : ℝ) :
    ∑ i : Fin n, (if i<j then q^(j.val-i.val-1) else 0) =
      ∑ d ∈ range j.val, q^d := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun (i:Fin n) _ => j.val-i.val-1)
  · intro i hi
    have h := (mem_filter.mp hi).2
    rw [mem_range]
    omega
  · intro i hi l hl e
    have h := (mem_filter.mp hi).2
    have h' := (mem_filter.mp hl).2
    apply Fin.ext
    omega
  · intro d hd
    have h := mem_range.mp hd
    refine ⟨⟨j.val-d-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · show j.val-d-1<j.val; omega
    · dsimp; omega
  · intro _ _; rfl

theorem levels_bound (n : ℕ) (j : Fin n) :
    ∑ t : Fin (n+2), ∑ d ∈ range j.val, (1-(t.val:ℝ)/((n:ℝ)+2))^d ≤
      n + ((n:ℝ)+2) * (harmonic (n+1):ℝ) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.cast_zero,zero_div,sub_zero,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Fin.val_succ]
  have hx : 0 < (n:ℝ)+2 := by positivity
  have major (i : Fin (n+1)) : ∑ d ∈ range j.val, (1-((i.val+1:ℕ):ℝ)/((n:ℝ)+2))^d ≤ ((n:ℝ)+2) * ((i.val+1:ℕ):ℝ)⁻¹ := by
    let q := 1-((i.val+1:ℕ):ℝ)/((n:ℝ)+2)
    have hi : 0 < ((i.val+1:ℕ):ℝ) := by positivity
    have hib : ((i.val+1:ℕ):ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast (show i.val+1≤n+2 by omega)
    have hq : 0≤q := sub_nonneg.mpr ((div_le_one hx).mpr hib)
    have hgeom := geom_sum_mul_neg q j.val
    change ∑ d ∈ range j.val, q^d ≤ _
    rw [← div_eq_mul_inv,le_div_iff₀ hi]
    have hz : 1-q=((i.val+1:ℕ):ℝ)/((n:ℝ)+2) := by dsimp [q];ring
    rw [hz,←mul_div_assoc] at hgeom
    have z := (div_le_one hx).mp (hgeom.le.trans (sub_le_self _ (pow_nonneg hq _)))
    exact z
  have sum := sum_le_sum (s:=univ) (fun i _ => major i)
  rw [←mul_sum] at sum
  have eq : ∑ i : Fin (n+1), ((i.val+1:ℕ):ℝ)⁻¹ = (harmonic (n+1):ℝ) := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    exact Fin.sum_univ_eq_sum_range (fun v : ℕ => ((v+1:ℕ):ℝ)⁻¹) (n+1)
  rw [eq] at sum
  have jle : (j.val:ℝ)≤n := by exact_mod_cast j.isLt.le
  linarith
end
end HigherBell

namespace HigherBell
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section

def collisions {n : ℕ} (w : Word n) : ℝ := ∑ j, ((Earlier w j).card:ℝ)
private theorem penalty {n : ℕ} (w : Word n) :
    Real.exp (-collisions w/2) ≤ weight w := by
  have eql : -collisions w/2 = ∑ j, -((Earlier w j).card:ℝ)/2 := by
    rw [← Finset.sum_div,Finset.sum_neg_distrib]; rfl
  rw [eql,Real.exp_sum]
  apply Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro j _
  set y := ((Earlier w j).card : ℝ)
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have pos : 0 < Real.exp (y/2) := Real.exp_pos _
  rw [neg_div,Real.exp_neg,← one_div,div_le_div_iff₀ pos (by positivity)]
  linarith [Real.add_one_le_exp (y/2)]

theorem mass_penalty (n : ℕ) :
    Real.exp (-(𝔼 w : Word n, collisions w)/2) ≤ mass n := by
  let v := 𝔼 w : Word n, collisions w
  have point (w : Word n) :
      Real.exp (-v/2)*(1+(v-collisions w)/2) ≤ weight w := by
    apply le_trans _ (penalty w)
    rw [show -(collisions w)/2 = -v/2+(v-collisions w)/2 by ring,Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp ((v-collisions w)/2)]
  have avg := Finset.expect_le_expect (s:=univ) (fun w _ => point w)
  simp only [←Finset.mul_expect,Finset.expect_add_distrib,Fintype.expect_const,
    ←Finset.expect_div,Finset.expect_sub_distrib] at avg
  simpa [v,mass] using avg
end
end HigherBell

namespace HigherBell
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section

private theorem row_count {n : ℕ} (w : Word n) (j : Fin n) :
    ((Earlier w j).card:ℝ) =
    ∑ t : Fin (n+2), ∑ i : Fin n, if i<j then hit i j t w else 0 := by
  rw [sum_comm]
  calc
    _ = ∑ i : Fin n, if i ∈ Earlier w j then (1:ℝ) else 0 := by simp
    _ = _ := by
      apply sum_congr rfl
      intro i _
      by_cases h : i<j
      · simp only [if_pos h,hit,hit_iff w i j _ h]
        by_cases g : i ∈ Earlier w j <;> simp [g]
      · have g : i ∉ Earlier w j := fun h' => h ((mem_filter.mp h').2.1)
        simp [h,g]

private theorem mean_row {n : ℕ} (j : Fin n) :
    (𝔼 w : Word n, ((Earlier w j).card:ℝ)) ≤
      (n+((n:ℝ)+2)*(harmonic (n+1):ℝ))/((n:ℝ)+2)^2 := by
  simp_rw [row_count]
  rw [expect_sum_comm]
  simp_rw [expect_sum_comm]
  have swap (t : Fin (n+2)) (i : Fin n) :
      (𝔼 w : Word n, if i<j then hit i j t w else 0) =
      (1/((n:ℝ)+2)^2)*(if i<j then (1-(t.val:ℝ)/((n:ℝ)+2))^(j.val-i.val-1) else 0) := by
    by_cases h : i<j <;> simp [h, hit_expect]
  simp_rw [swap, ←mul_sum, distance_sum]
  rw [one_div,inv_mul_eq_div]
  gcongr
  exact levels_bound n j

theorem mean_collisions (n : ℕ) :
    (𝔼 w : Word n, collisions w) ≤ 2+Real.log ((n:ℝ)+2) := by
  simp only [collisions]
  rw [expect_sum_comm]
  apply (sum_le_sum (fun j _ => mean_row j)).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp : 0 < (n:ℝ)+2 := by positivity
  have hlog : (harmonic (n+1):ℝ) ≤ 1+Real.log ((n:ℝ)+2) := by
    apply (harmonic_le_one_add_log (n+1)).trans
    apply add_le_add_right
    apply Real.log_le_log (by positivity); push_cast; linarith
  have hpos : 0 ≤ (harmonic (n+1):ℝ) := by unfold harmonic; positivity
  calc
    _ = ((n:ℝ)/((n:ℝ)+2))^2 + (n/((n:ℝ)+2))*(harmonic (n+1):ℝ) := by field_simp
    _ ≤ 1 + (harmonic (n+1):ℝ) := by
      have hr : (n:ℝ)/((n:ℝ)+2) ≤ 1 := (div_le_one hp).mpr (by linarith)
      have hr0 : 0 ≤ (n:ℝ)/((n:ℝ)+2) := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hr0 zero_le_one),
        mul_nonneg (sub_nonneg.mpr hr) hpos]
    _ ≤ _ := by linarith

theorem mass_growth : Tendsto (fun n : ℕ => ((n:ℝ)+2)*mass n) atTop atTop := by
  have H : Tendsto (fun n:ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have HH := Real.tendsto_exp_atTop.comp
    ((Real.tendsto_log_atTop.comp H).atTop_div_const (by norm_num : (0:ℝ)<2))
  apply tendsto_atTop_mono (f:=fun n:ℕ => Real.exp (-1)*Real.exp (Real.log ((n:ℝ)+2)/2)) _ (HH.const_mul_atTop (Real.exp_pos _))
  intro n
  have hn : 0 < (n:ℝ)+2 := by positivity
  have hp := (Real.exp_le_exp.mpr (show -(2+Real.log ((n:ℝ)+2))/2 ≤ -(𝔼 w : Word n, collisions w)/2 by linarith [mean_collisions n])).trans (mass_penalty n)
  calc
    _ = ((n:ℝ)+2)*Real.exp (-(2+Real.log ((n:ℝ)+2))/2) := by
      conv_rhs => lhs; rw [←Real.exp_log hn]
      rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hn.le

end
end HigherBell

theorem OMA.solution : type_of% @OMA.S_oeis_a139383.main :=
  HigherBell.finish HigherBell.gap_tree HigherBell.mass_growth
