import OMAStatements.S_mo_232601
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

namespace Mo232601
noncomputable section
open MvPowerSeries
open scoped PowerSeries

abbrev K := ZMod 2
abbrev R := MvPowerSeries ℕ K
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance domainPS {σ : Type} {A : Type} [CommRing A] [IsDomain A] :
    IsDomain (MvPowerSeries σ A) := NoZeroDivisors.to_isDomain _

def peel : ℕ ≃ Option ℕ where
  toFun | 0 => none | n + 1 => some n
  invFun | none => 0 | some n => n + 1
  left_inv n := by cases n <;> rfl
  right_inv n := by cases n <;> rfl

@[simp] theorem peel_zero : peel 0 = none := rfl
@[simp] theorem peel_succ (n : ℕ) : peel (n+1) = some n := rfl

def unroll : R ≃+* PowerSeries R :=
  ((renameEquiv K peel).trans (optionEquivLeft ℕ K)).toRingEquiv

@[simp] theorem unroll_X_zero : unroll (X 0) = PowerSeries.X := by
  simp [unroll, renameEquiv, rename_X, optionEquivLeft_X_none]
@[simp] theorem unroll_X_succ (n : ℕ) :
    unroll (X (n+1)) = PowerSeries.C (X n) := by
  simp [unroll, renameEquiv, rename_X, optionEquivLeft_X_some]

def psCongr {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    PowerSeries A ≃+* PowerSeries B :=
  { PowerSeries.map e.toRingHom with
    invFun := PowerSeries.map e.symm.toRingHom
    left_inv := by intro f; ext n; simp
    right_inv := by intro f; ext n; simp }

@[simp] theorem coeff_psCongr {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (n : ℕ) (f : PowerSeries A) :
    PowerSeries.coeff n (psCongr e f) = e (PowerSeries.coeff n f) :=
  PowerSeries.coeff_map e.toRingHom n f

def cons : R →+* PowerSeries R := PowerSeries.C
def push : R →+* R := unroll.symm.toRingHom.comp cons
def pop : R →+* R := PowerSeries.constantCoeff.comp unroll.toRingHom

@[simp] theorem pop_push (r : R) : pop (push r) = r := by simp [pop, push, cons]

def succEmb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

theorem coeff_coeff_unroll (f : R) (n : ℕ) (d : ℕ →₀ ℕ) :
    coeff d (PowerSeries.coeff n (unroll f)) =
      coeff (Finsupp.single 0 n + d.embDomain succEmb) f := by
  classical
  change coeff d (PowerSeries.coeff n (optionEquivLeft ℕ K (rename peel f))) = _
  rw [coeff_coeff_optionEquivLeft, ← coeff_embDomain_rename (e := peel.toEmbedding)
    (p := f) (x := Finsupp.single 0 n + d.embDomain succEmb)]
  congr 2
  ext i
  cases i with
  | none =>
    rw [Finsupp.optionElim_apply_none]
    change _ = Finsupp.embDomain peel.toEmbedding _ (peel.toEmbedding 0)
    rw [Finsupp.embDomain_apply_self, Finsupp.add_apply, Finsupp.single_eq_same]
    rw [Finsupp.embDomain_of_notMem_range]
    · simp
    · simp [succEmb]
  | some i =>
    rw [Finsupp.optionElim_apply_some]
    change _ = Finsupp.embDomain peel.toEmbedding _ (peel.toEmbedding (i+1))
    rw [Finsupp.embDomain_apply_self, Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega)]
    change _ = 0 + d.embDomain succEmb (succEmb i)
    rw [Finsupp.embDomain_apply_self, zero_add]

theorem pop_eq_killCompl : pop = (killCompl (R := K) succEmb).toRingHom := by
  ext f d
  change coeff d (PowerSeries.constantCoeff (unroll f)) = coeff d (killCompl succEmb f)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_unroll, coeff_killCompl]
  simp

theorem push_eq_rename : push = (rename (R := K) succEmb).toRingHom := by
  apply RingHom.ext
  intro f
  apply unroll.injective
  change unroll (push f) = unroll (rename succEmb f)
  rw [show unroll (push f) = PowerSeries.C f by simp [push, cons]]
  ext n d
  rw [coeff_coeff_unroll, PowerSeries.coeff_C]
  split_ifs with hn
  · subst n
    simpa using (coeff_embDomain_rename succEmb f d).symm
  · simp only [map_zero]
    symm
    apply coeff_rename_eq_zero (f := succEmb)
    rintro ⟨e, he⟩
    change Finsupp.mapDomain (⇑succEmb) e = _ at he
    rw [← Finsupp.embDomain_eq_mapDomain succEmb] at he
    have hh := DFunLike.congr_fun he 0
    have hskip : (0 : ℕ) ∉ Set.range succEmb := by simp [succEmb]
    simp [Finsupp.embDomain_of_notMem_range succEmb _ 0 hskip] at hh
    exact hn hh.symm

def topEmb : Unit ↪ ℕ := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

theorem sliceTop (f : R) :
    PowerSeries.map (constantCoeff (σ := ℕ) (R := K)) (unroll f) = killCompl topEmb f := by
  ext n
  rw [PowerSeries.coeff_map, ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_unroll]
  change _ = coeff (Finsupp.single () n) (killCompl topEmb f)
  rw [coeff_killCompl, Finsupp.embDomain_single, Finsupp.embDomain_zero, add_zero]
  rfl

scoped instance : UniformSpace K := ⊥
scoped instance : DiscreteUniformity K := ⟨rfl⟩

open scoped WithPiTopology
open WithPiTopology

theorem continuous_kill {σ τ : Type} (e : σ ↪ τ) :
    Continuous (killCompl (R := K) e) := by
  apply continuous_pi
  exact fun d => continuous_coeff K (d.embDomain e)

theorem continuous_push : Continuous push := by
  rw [push_eq_rename]
  change Continuous (rename (R := K) succEmb : R → R)
  simp_rw [show (rename (R := K) succEmb : R → R) = subst (X ∘ succEmb) by
    funext f; exact rename_eq_subst succEmb f]
  exact continuous_subst (R := K) (HasSubst.X_comp (R := K) succEmb)
theorem kill_const {σ τ : Type} (e : σ ↪ τ) (f : MvPowerSeries τ K) :
    constantCoeff (killCompl e f) = constantCoeff f := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero]

@[simp] theorem εpop (f : R) : constantCoeff (pop f) = constantCoeff f := by
  rw [pop_eq_killCompl]
  exact kill_const _ _

@[simp] theorem εpush (f : R) : constantCoeff (push f) = constantCoeff f := by
  rw [push_eq_rename]
  exact constantCoeff_rename succEmb f

end
end Mo232601

/- Triangular changes of variables make a nonzero series regular in one variable. -/
namespace Mo232601
noncomputable section
open MvPowerSeries Finsupp
open scoped Mo232601 WithPiTopology PowerSeries BigOperators
open WithPiTopology

def wt (B : ℕ) (d : ℕ →₀ ℕ) : ℕ := d.sum fun i e => e * B^i

theorem wt_colex {d e : ℕ →₀ ℕ} (h : toColex d < toColex e)
    {B : ℕ} (hB : 1 < B) (hb : d.degree < B) : wt B d < wt B e := by
  classical
  obtain ⟨i,hi,he⟩ := Finsupp.Colex.lt_iff.mp h
  change ∀ j, i < j → d j = e j at hi
  change d i < e i at he
  let s := d.support ∪ e.support
  have his : i ∈ s := Finset.mem_union_right _ (by simp [Finsupp.mem_support_iff]; omega)
  have hs (v : ℕ →₀ ℕ) (hv : v.support ⊆ s) :
      wt B v = (∑ j ∈ s.filter (i < ·), v j * B^j) +
          (v i * B^i + ∑ j ∈ s.filter (· < i), v j * B^j) := by
    calc
      wt B v = ∑ j ∈ s, v j * B^j := Finsupp.sum_of_support_subset v hv _ (by simp)
      _ = (∑ j ∈ s.filter (i < ·), v j * B^j) +
          ∑ j ∈ s.filter (fun j => ¬ i < j), v j * B^j := by
            rw [Finset.sum_filter_add_sum_filter_not]
      _ = _ := by
        have hs' : s.filter (fun j => ¬ i < j) = insert i (s.filter (· < i)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hj,h⟩
            by_cases hji : j = i
            · exact .inl hji
            · exact .inr ⟨hj, by omega⟩
          · rintro (rfl | ⟨hj,h⟩)
            · exact ⟨his, by omega⟩
            · exact ⟨hj, by omega⟩
        rw [hs', Finset.sum_insert (by simp)]
  have heq : (∑ j ∈ s.filter (i < ·), d j * B^j) =
      ∑ j ∈ s.filter (i < ·), e j * B^j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hi j (Finset.mem_filter.mp hj).2]
  have hsmall : (∑ j ∈ s.filter (· < i), d j * B^j) < B^i := by
    cases i with
    | zero => simp
    | succ k =>
      have hdeg : (∑ j ∈ s.filter (· < k+1), d j) ≤ d.degree := by
        rw [Finsupp.degree_apply]
        calc
          _ ≤ ∑ j ∈ s, d j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = _ := (Finset.sum_subset (Finset.subset_union_left : d.support ⊆ s)
            (fun j _ hj => Finsupp.notMem_support_iff.mp hj)).symm
      calc
        _ ≤ ∑ j ∈ s.filter (· < k+1), d j * B^k := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          gcongr <;> omega
        _ = (∑ j ∈ s.filter (· < k+1), d j) * B^k := by rw [Finset.sum_mul]
        _ ≤ d.degree * B^k := Nat.mul_le_mul_right _ hdeg
        _ < _ := by
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
  rw [hs d Finset.subset_union_left, hs e Finset.subset_union_right, heq]
  have hgap : (d i + 1)*B^i ≤ e i * B^i := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul, one_mul] at hgap
  omega

def pows {σ : Type} (j : σ) (B : ℕ) (i : ℕ) : MvPowerSeries σ K := X j ^ (B^i)

theorem hasPows {σ : Type} (j : σ) {B : ℕ} (hB : 1 < B) : HasSubst (pows j B) := by
  classical
  constructor
  · intro i
    simp [pows, zero_pow (show B^i ≠ 0 by positivity)]
  · intro d
    refine (Finset.range (d j+1)).finite_toSet.subset ?_
    intro i hi
    change coeff d (X j ^ B^i : MvPowerSeries σ K) ≠ 0 at hi
    have hd : d = single j (B^i) := by
      by_contra! h
      exact hi (by simp [coeff_X_pow, h])
    have hdj : d j = B^i := by simp [hd]
    simpa [hdj] using (Nat.lt_pow_self (n := i) hB).le

theorem powProd (B : ℕ) (d : ℕ →₀ ℕ) :
    (d.prod fun i n => (pows () B i)^n) = (PowerSeries.X : PowerSeries K)^(wt B d) := by
  simp only [pows, Finsupp.prod, wt, Finsupp.sum, ← pow_mul, Nat.mul_comm]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

theorem pows_nonzero (s : R) (hs : s ≠ 0) :
    ∃ B : ℕ, 1 < B ∧ subst (pows () B) s ≠ 0 := by
  classical
  obtain ⟨d0, hd0⟩ : ∃ d0, coeff d0 s ≠ 0 := by
    by_contra! hh
    apply hs
    ext d
    simpa using hh d
  let t : Set (Colex (ℕ →₀ ℕ)) := {d | coeff (ofColex d) s ≠ 0}
  obtain ⟨w, hw, hmin⟩ := (wellFounded_lt (α := Colex (ℕ →₀ ℕ))).has_min t
    ⟨toColex d0, hd0⟩
  let d := ofColex w
  let B := d.degree+2
  have hB : 1 < B := by simp [B]
  have hd : coeff d s ≠ 0 := hw
  refine ⟨B,hB,?_⟩
  have hh : PowerSeries.coeff (wt B d) (subst (pows () B) s) = coeff d s := by
    change coeff (single () (wt B d)) (subst (pows () B) s) = _
    rw [coeff_subst (hasPows () hB), finsum_eq_single _ d]
    · rw [powProd]
      change coeff d s • PowerSeries.coeff (wt B d) ((PowerSeries.X : PowerSeries K)^(wt B d)) = _
      simp
    · intro e hed
      by_cases he : coeff e s = 0
      · simp [he]
      · have hwe : w < toColex e := lt_of_le_of_ne
            (le_of_not_gt (hmin _ he)) (by intro eq; exact hed (by simpa using (congrArg ofColex eq).symm))
        have hlt := wt_colex (show toColex d < toColex e from hwe) hB (by simp [B])
        rw [powProd]
        change coeff e s • PowerSeries.coeff (wt B d) ((PowerSeries.X : PowerSeries K)^(wt B e)) = _
        simp [PowerSeries.coeff_X_pow, hlt.ne]
  exact fun hz => hd (by simpa [hz] using hh.symm)

theorem algHom_ext_cont {σ τ : Type} {F G : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ i, F (X i) = G (X i)) : F = G := by
  calc
    F = aeval (HasEval.X.map hF) := (aeval_unique hF).symm
    _ = aeval (HasEval.X.map hG) := by congr 1; exact funext h
    _ = G := aeval_unique hG

def drift (B i : ℕ) : R := if i=0 then 0 else X 0 ^ B^i

theorem hasDrift {B : ℕ} (hB : 1 < B) : HasSubst (drift B) := by
  convert (hasPows (0 : ℕ) hB).mul_left (fun i => if i=0 then (0 : R) else 1) using 1
  funext i
  by_cases hi : i=0 <;> simp [drift, hi, pows]

def move {B : ℕ} (hB : 1 < B) (c : R) : R →ₐ[K] R :=
  substAlgHom ((HasSubst.X (S := K)).add ((hasDrift hB).smul c))

theorem move_cont {B : ℕ} (hB : 1 < B) (c : R) : Continuous (move hB c) := by
  rw [move, coe_substAlgHom]
  exact continuous_subst (R := K) ((HasSubst.X (S := K)).add ((hasDrift hB).smul c))

@[simp] theorem move_X {B : ℕ} (hB : 1 < B) (c : R) (i : ℕ) :
    move hB c (X i) = X i + c * drift B i := by
  rw [move, substAlgHom_X]
  rfl

@[simp] theorem move_X0 {B : ℕ} (hB : 1 < B) (c : R) :
    move hB c (X 0) = X 0 := by simp [drift]

theorem move_drift {B : ℕ} (hB : 1 < B) (c : R) (i : ℕ) :
    move hB c (drift B i) = drift B i := by
  by_cases hi : i=0 <;> simp [drift, hi]

def moveEquiv {B : ℕ} (hB : 1 < B) : R ≃+* R := by
  let F := move hB 1
  let G := move hB (-1)
  have hFG : F.comp G = AlgHom.id K R := by
    refine algHom_ext_cont (F := F.comp G) (G := AlgHom.id K R)
      ((move_cont hB 1).comp (move_cont hB (-1))) continuous_id ?_
    intro i
    simp [F,G, move_drift]
  have hGF : G.comp F = AlgHom.id K R := by
    refine algHom_ext_cont (F := G.comp F) (G := AlgHom.id K R)
      ((move_cont hB (-1)).comp (move_cont hB 1)) continuous_id ?_
    intro i
    simp [F,G, move_drift]
  refine { F.toRingHom with
    invFun := G
    left_inv := fun r => DFunLike.congr_fun hGF r
    right_inv := fun r => DFunLike.congr_fun hFG r }

theorem pop_move {B : ℕ} (hB : 1 < B) (c : R) (s : R) :
    pop (move hB c s) = pop s := by
  let e := killCompl (R := K) succEmb
  have he0 : e (X 0) = 0 := killCompl_X_eq_zero (by simp [succEmb])
  have hh : e.comp (move hB c) = e := by
    refine algHom_ext_cont (F := e.comp (move hB c)) (G := e)
      ((continuous_kill succEmb).comp (move_cont hB c)) (continuous_kill succEmb) ?_
    intro i
    change e (move hB c (X i)) = _
    have hd : e (drift B i) = 0 := by
      by_cases hi : i=0 <;> simp [drift, hi, he0, zero_pow (show B^i≠0 by positivity)]
    simp [hd]
  rw [pop_eq_killCompl]
  exact DFunLike.congr_fun hh s

theorem top_move {B : ℕ} (hB : 1 < B) (s : R) :
    killCompl topEmb (move hB 1 s) = subst (pows () B) s := by
  let e := killCompl (R := K) topEmb
  have he0 : e (X 0) = X () := killCompl_X ()
  have h : e.comp (move hB 1) = substAlgHom (hasPows () hB) := by
    refine algHom_ext_cont (F := e.comp (move hB 1)) (G := substAlgHom (hasPows () hB))
      ((continuous_kill topEmb).comp (move_cont hB 1)) ?_ ?_
    · rw [coe_substAlgHom]; exact continuous_subst (R := K) (hasPows () hB)
    · intro i
      change e (move hB 1 (X i)) = _
      rw [substAlgHom_X]
      obtain rfl | hi := eq_or_ne i 0
      · simp [he0, pows, drift]
      · have he : e (X i) = 0 := killCompl_X_eq_zero (by rintro ⟨u, hu⟩; exact hi hu.symm)
        simp [he, he0, pows, drift, hi]
  exact (DFunLike.congr_fun h s).trans (substAlgHom_apply _ _)


theorem normalize (s : R) (hs : s ≠ 0) :
    ∃ e : R ≃+* R, (∀ r, pop (e r) = pop r) ∧
      PowerSeries.map (constantCoeff (σ := ℕ) (R := K)) (unroll (e s)) ≠ 0 := by
  obtain ⟨B,hB,hp⟩ := pows_nonzero s hs
  refine ⟨moveEquiv hB, pop_move hB 1, ?_⟩
  rw [sliceTop]
  exact (top_move hB s).symm ▸ hp

end
end Mo232601

/- The recursive relations give arbitrarily large quotients over the coefficient field. -/
namespace Mo232601
noncomputable section
open MvPowerSeries
open scoped Mo232601 WithPiTopology PowerSeries BigOperators
open WithPiTopology Filter

abbrev x : R := X 1
abbrev y : R := X 0
abbrev a : R := x ^ 3
abbrev b : R := y ^ 3

theorem y_ne : y ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single 0 1)) h
  simpa [coeff_X] using this

theorem x_ne : x ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single 1 1)) h
  simpa [coeff_X] using this

theorem order_push (f : R) : f.order ≤ (push f).order := by
  classical
  apply le_order
  intro d hd
  rw [push_eq_rename]
  change coeff d (rename succEmb f) = 0
  by_cases h : d ∈ Set.range (Finsupp.embDomain succEmb)
  · obtain ⟨e, rfl⟩ := h
    rw [coeff_embDomain_rename]
    exact coeff_of_lt_order (by simpa [Finsupp.embDomain_eq_mapDomain] using hd)
  · apply coeff_rename_eq_zero
    rw [show Finsupp.mapDomain (⇑succEmb) = Finsupp.embDomain succEmb from
      funext fun e => (Finsupp.embDomain_eq_mapDomain succEmb e).symm]
    exact h

def linearStep : R →+ R where
  toFun f := y^2 * push (push f)
  map_zero' := by simp
  map_add' := by simp [mul_add]

theorem step_cont : Continuous linearStep := by
  exact continuous_const.mul (continuous_push.comp continuous_push)

def baseTerm : R := x^2 * push (push a) + x*y * push (push b)

def recurTerm : ℕ → R
  | 0 => baseTerm
  | n+1 => linearStep (recurTerm n)

theorem order_y : y.order = 1 := by
  simpa [y, X, Finsupp.degree_single] using
    (order_monomial_of_ne_zero (d := Finsupp.single (0 : ℕ) 1) (one_ne_zero : (1 : K) ≠ 0))

theorem recur_order (n : ℕ) : (n : ℕ∞) ≤ (recurTerm n).order := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [recurTerm, linearStep, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have h := (ih.trans (order_push _)).trans (order_push _)
    have ho : (y ^ 2).order = 2 := by rw [pow_two, order_mul, order_y]; rfl
    calc
      (↑(n+1) : ℕ∞) ≤ 2 + (n : ℕ∞) := by exact_mod_cast (by omega : n+1 ≤ 2+n)
      _ ≤ (y^2).order + (push (push (recurTerm n))).order := by rw [ho]; exact add_le_add_right h _
      _ ≤ _ := le_order_mul

theorem recur_summable : Summable recurTerm := by
  apply summable_of_tendsto_order_atTop_nhds_top
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro k
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  exact (show (k : ℕ∞) < n by exact_mod_cast (by omega : k < n)).trans_le (recur_order n)

def f : R := ∑' n, recurTerm n

theorem f_eq : f = baseTerm + y^2 * push (push f) := by
  change (∑' n, recurTerm n) = recurTerm 0 + linearStep (∑' n, recurTerm n)
  rw [recur_summable.map_tsum linearStep step_cont]
  exact recur_summable.tsum_eq_zero_add

abbrev S₂ := PowerSeries (PowerSeries R)

def pairE : R ≃+* S₂ := unroll.trans (psCongr unroll)
def x₂ : S₂ := PowerSeries.C PowerSeries.X
def y₂ : S₂ := PowerSeries.X
def C₂ : R →+* S₂ := PowerSeries.C.comp PowerSeries.C

@[simp] theorem pair_x : pairE x = x₂ := by simp [pairE, x₂, psCongr]
@[simp] theorem pair_y : pairE y = y₂ := by simp [pairE, y₂, psCongr]
@[simp] theorem pair_push (r : R) : pairE (push (push r)) = C₂ r := by
  simp [pairE, push, cons, C₂, psCongr]

def m₂ (i j : ℕ) (r : R) : S₂ :=
  PowerSeries.monomial j (PowerSeries.monomial i r)

def c₂ (i j : ℕ) (g : S₂) : R :=
  PowerSeries.coeff i (PowerSeries.coeff j g)

@[simp] theorem c₂_zero (i j : ℕ) : c₂ i j 0 = 0 := by simp [c₂]
@[simp] theorem c₂_add (i j : ℕ) (g h : S₂) : c₂ i j (g+h) = c₂ i j g + c₂ i j h := by
  simp [c₂]

theorem c₂_m₂ (i j u v : ℕ) (r : R) :
    c₂ i j (m₂ u v r) = if i=u ∧ j=v then r else 0 := by
  by_cases h : j=v <;> simp [c₂, m₂, PowerSeries.coeff_monomial, h]

theorem m₂_mul (i j u v : ℕ) (r s : R) :
    m₂ i j r * m₂ u v s = m₂ (i+u) (j+v) (r*s) := by
  simp [m₂, PowerSeries.monomial_mul_monomial]

theorem m₂_eq (i j : ℕ) (r : R) : m₂ i j r = C₂ r * x₂^i * y₂^j := by
  simp [m₂, PowerSeries.monomial_eq_C_mul_X_pow, C₂, x₂, y₂]

@[simp] theorem m₂_00 (r : R) : m₂ 0 0 r = C₂ r := by simp [m₂_eq]
theorem x₂_cub : x₂^3 = m₂ 3 0 1 := by simp [m₂_eq]
theorem y₂_cub : y₂^3 = m₂ 0 3 1 := by simp [m₂_eq]

theorem pair_f : pairE f = m₂ 2 0 a + m₂ 1 1 b + m₂ 0 2 f := by
  conv_lhs => rw [f_eq]
  simp [baseTerm, m₂_eq]
  ring

theorem c₂_m₂_mul (i j u v : ℕ) (r : R) (g : S₂) :
    c₂ i j (m₂ u v r * g) = if u ≤ i ∧ v ≤ j then r * c₂ (i-u) (j-v) g else 0 := by
  simp only [m₂, PowerSeries.monomial_eq_C_mul_X_pow, c₂,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases h : v ≤ j <;> by_cases hu : u ≤ i <;> simp [h, hu, mul_assoc]

theorem c₂_mul (i j : ℕ) (g h : S₂) :
    c₂ i j (g*h) = ∑ p ∈ Finset.antidiagonal i, ∑ q ∈ Finset.antidiagonal j,
      c₂ p.1 q.1 g * c₂ p.2 q.2 h := by
  simp only [c₂, PowerSeries.coeff_mul, map_sum]
  rw [Finset.sum_comm]

@[simp] theorem c₂_00_pair (r : R) : c₂ 0 0 (pairE r) = pop (pop r) := by
  rw [c₂, pairE, RingEquiv.trans_apply, coeff_psCongr]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, pop]

theorem det_ne : a * f - b^2 ≠ 0 := by
  intro h
  let φ : S₂ →+* PowerSeries R := PowerSeries.map PowerSeries.constantCoeff
  have hh := congrArg (fun r => φ (pairE r)) h
  simp only [map_sub, map_mul, map_pow, map_zero, pair_x, pair_y] at hh
  have hx : φ x₂ = 0 := by simp [φ, x₂]
  have hy : φ y₂ = PowerSeries.X := by simp [φ, y₂]
  simp [hx, hy, PowerSeries.X_ne_zero] at hh

def row : Fin 3 → R := ![a,b,f]
def Rel : Submodule R (Fin 3 → R) where
  carrier := {v | a*v 0 + b*v 1 + f*v 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change _ + _ + _ = 0 at hu hv
    change a * (u 0 + v 0) + b * (u 1 + v 1) + f * (u 2 + v 2) = 0
    linear_combination hu + hv
  smul_mem' := by
    intro r v hv
    change _ + _ + _ = 0 at hv
    change a * (r * v 0) + b * (r * v 1) + f * (r * v 2) = 0
    linear_combination r * hv

abbrev Syz := Rel

theorem rel_eq (v : Syz) : a*v.1 0 + b*v.1 1 + f*v.1 2 = 0 := v.2

theorem rel_pair (v : Syz) :
    m₂ 3 0 1 * pairE (v.1 0) + m₂ 0 3 1 * pairE (v.1 1) +
      (m₂ 2 0 a + m₂ 1 1 b + m₂ 0 2 f) * pairE (v.1 2) = 0 := by
  simpa only [map_add, map_mul, map_pow, map_zero, pair_x, pair_y, pair_f, x₂_cub, y₂_cub] using
    congrArg pairE (rel_eq v)

def q (v : Syz) (i j : ℕ) : R := c₂ i j (pairE (v.1 2))

theorem q_low (v : Syz) : q v 0 0 = 0 ∧ q v 1 0 = 0 ∧ q v 0 1 = 0 := by
  have h (i j : ℕ) := congrArg (c₂ i j) (rel_pair v)
  have h00 : a*q v 0 0 = 0 := by
    simpa [q, add_mul, c₂_m₂_mul] using h 2 0
  have h10 : a*q v 0 1 + b*q v 1 0 = 0 := by
    simpa [q, add_mul, c₂_m₂_mul] using h 2 1
  have h01 : b*q v 0 1 + f*q v 1 0 = 0 := by
    simpa [q, add_mul, c₂_m₂_mul] using h 1 2
  have h1 : (a*f-b^2) * q v 1 0 = 0 := by linear_combination a*h01 - b*h10
  have h2 : (a*f-b^2) * q v 0 1 = 0 := by linear_combination f*h10 - b*h01
  exact ⟨(mul_eq_zero.mp h00).resolve_left (pow_ne_zero _ x_ne),
    (mul_eq_zero.mp h1).resolve_left det_ne, (mul_eq_zero.mp h2).resolve_left det_ne⟩

def μ (v : Syz) : Syz :=
  ⟨![q v 0 2,q v 1 1,q v 2 0], by
    have h := congrArg (c₂ 2 2) (rel_pair v)
    change a*q v 0 2 + b*q v 1 1 + f*q v 2 0 = 0
    simpa [q, add_mul, c₂_m₂_mul] using h⟩

theorem e_mem (v : Syz) (i : Fin 3) : constantCoeff (v.1 i) = 0 := by
  have h (i j : ℕ) := congrArg (c₂ i j) (rel_pair v)
  have h0 : c₂ 0 0 (pairE (v.1 0)) = 0 := by
    simpa [add_mul, c₂_m₂_mul, q, show c₂ 1 0 (pairE (v.1 2)) = 0 from (q_low v).2.1] using h 3 0
  have h1 : c₂ 0 0 (pairE (v.1 1)) = 0 := by
    simpa [add_mul, c₂_m₂_mul, q, show c₂ 0 1 (pairE (v.1 2)) = 0 from (q_low v).2.2] using h 0 3
  have e (r : R) (h : c₂ 0 0 (pairE r) = 0) : constantCoeff r = 0 := by
    simpa only [c₂_00_pair, εpop, map_zero] using congrArg constantCoeff h
  fin_cases i
  · exact e _ h0
  · exact e _ h1
  · exact e _ (q_low v).1

def val (v : Syz) : K := constantCoeff (q v 2 1)


theorem q_add (v w : Syz) (i j : ℕ) : q (v+w) i j = q v i j + q w i j := by
  change c₂ i j (pairE (v.1 2 + w.1 2)) = _
  rw [map_add, c₂_add]
  rfl

theorem q_zero (i j : ℕ) : q 0 i j = 0 := by simp [q]

theorem μ_add (v w : Syz) : μ (v+w) = μ v + μ w := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [μ, q_add]

@[simp] theorem μ_zero : μ 0 = 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [μ, q_zero]

theorem val_add (v w : Syz) : val (v+w) = val v + val w := by simp [val, q_add]

@[simp] theorem val_zero : val 0 = 0 := by simp [val, q_zero]

theorem ad0 : Finset.antidiagonal (0 : ℕ) = {(0,0)} := by decide
theorem ad1 : Finset.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
theorem ad2 : Finset.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide

theorem q_smul (r : R) (v : Syz) (i j : ℕ) :
    q (r • v) i j = ∑ p ∈ Finset.antidiagonal i, ∑ t ∈ Finset.antidiagonal j,
      c₂ p.1 t.1 (pairE r) * q v p.2 t.2 := by
  change c₂ i j (pairE (r * v.1 2)) = _
  rw [map_mul, c₂_mul]
  rfl

theorem μ_smul (r : R) (v : Syz) : μ (r • v) = (pop (pop r)) • μ v := by
  obtain ⟨h00,h10,h01⟩ := q_low v
  apply Subtype.ext
  funext i
  fin_cases i <;>
    simp [μ, q_smul, ad0, ad1, ad2, h00,h10,h01]

theorem val_smul (r : R) (v : Syz) : val (r • v) = constantCoeff r * val v := by
  obtain ⟨h00,h10,h01⟩ := q_low v
  have h02 : constantCoeff (q v 0 2) = 0 := e_mem (μ v) 0
  have h11 : constantCoeff (q v 1 1) = 0 := e_mem (μ v) 1
  have h20 : constantCoeff (q v 2 0) = 0 := e_mem (μ v) 2
  simp [val, q_smul, ad1, ad2, h00,h10,h01,h02,h11,h20, add_comm, add_left_comm]

@[simp] theorem m₂_add (i j : ℕ) (r s : R) :
    m₂ i j (r+s) = m₂ i j r + m₂ i j s := by simp [m₂]

@[simp] theorem m₂_zero (i j : ℕ) : m₂ i j 0 = 0 := by simp [m₂]

def tupleRel (u v w : S₂)
    (h : m₂ 3 0 1 * u + m₂ 0 3 1 * v +
        (m₂ 2 0 a + m₂ 1 1 b + m₂ 0 2 f) * w = 0) : Syz :=
  ⟨![pairE.symm u,pairE.symm v,pairE.symm w], by
    change _ * pairE.symm u + _ * pairE.symm v + _ * pairE.symm w = 0
    apply pairE.injective
    simpa only [map_add, map_mul, map_zero, map_pow, pair_x, pair_y, pair_f, x₂_cub, y₂_cub,
      RingEquiv.apply_symm_apply] using h⟩

@[simp] theorem q_tupleRel (u v w : S₂) (h) (i j : ℕ) :
    q (tupleRel u v w h) i j = c₂ i j w := by simp [q, tupleRel]

def liftRel (v : Syz) : Syz :=
  tupleRel
    (-(m₂ 0 1 (a*v.1 1) + m₂ 1 0 (a*v.1 2) + m₂ 0 1 (b*v.1 2)))
    (-(m₂ 1 0 (b*v.1 0) + m₂ 0 1 (f*v.1 0) + m₂ 1 0 (f*v.1 1)))
    (m₂ 0 2 (v.1 0) + m₂ 1 1 (v.1 1) + m₂ 2 0 (v.1 2))
    (by
      simp only [mul_neg, mul_add, add_mul, m₂_mul, one_mul, Nat.reduceAdd]
      have h := congrArg (m₂ 2 2) (rel_eq v)
      simp only [m₂_add, m₂_zero] at h
      linear_combination h)

@[simp] theorem μ_lift (v : Syz) : μ (liftRel v) = v := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [μ, liftRel, c₂_m₂]

@[simp] theorem val_lift (v : Syz) : val (liftRel v) = 0 := by
  simp [val, liftRel, c₂_m₂]

def extra : Syz :=
  tupleRel (-(m₂ 1 1 a + m₂ 0 2 b)) (-m₂ 2 0 f) (m₂ 2 1 1) (by
    simp only [mul_neg, mul_add, add_mul, m₂_mul, one_mul, mul_one, Nat.reduceAdd]
    ring)

@[simp] theorem μ_extra : μ extra = 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [μ, extra, c₂_m₂]

@[simp] theorem val_extra : val extra = 1 := by simp [val, extra, c₂_m₂]

def obs : (n : ℕ) → Syz → (Fin n → K)
  | 0, _ => Fin.elim0
  | n+1, v => Fin.cons (val v) (obs n (μ v))

theorem obs_add (n : ℕ) (v w : Syz) : obs n (v+w) = obs n v + obs n w := by
  induction n generalizing v w with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [obs] using val_add v w
    · simp [obs, μ_add, ih]

theorem obs_smul (n : ℕ) (r : R) (v : Syz) :
    obs n (r • v) = constantCoeff r • obs n v := by
  induction n generalizing r v with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [obs, smul_eq_mul] using val_smul r v
    · simp [obs, μ_smul, ih]

theorem obs_zero (n : ℕ) : obs n 0 = 0 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [obs, ih]

def obsAdd (n : ℕ) : Syz →+ (Fin n → K) :=
  ⟨⟨obs n, obs_zero n⟩, obs_add n⟩

theorem obs_surj (n : ℕ) : Function.Surjective (obs n) := by
  induction n with
  | zero => exact fun z => ⟨0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro z
    obtain ⟨v,hv⟩ := ih (z ∘ Fin.succ)
    refine ⟨liftRel v + (C (σ := ℕ) (z 0)) • extra, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [obs, val_add, val_smul]
    · simp [obs, μ_add, μ_smul, hv]

theorem rel_not_fg : ¬ Rel.FG := by
  classical
  intro hf
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hf
  let G (i : Fin n) : Syz := ⟨g i, by rw [show Syz = Rel from rfl, ← hg]; exact Submodule.subset_span (Set.mem_range_self i)⟩
  let F (d : Fin n → K) : Fin (n+1) → K := ∑ i, d i • obs (n+1) (G i)
  have hF : Function.Surjective F := by
    intro z
    obtain ⟨v, hv⟩ := obs_surj (n+1) z
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (show v.1 ∈ Submodule.span R (Set.range g) by rw [hg]; exact v.2)
    have eq : (∑ i, d i • G i) = v := by
      apply Subtype.ext
      simpa [G] using hd
    refine ⟨fun i => constantCoeff (d i), ?_⟩
    have hc := congrArg (obsAdd (n+1)) eq
    change (obsAdd (n+1)) (∑ i, d i • G i) = obs (n+1) v at hc
    rw [map_sum, hv] at hc
    simpa [F, obsAdd, obs_smul] using hc
  have hc := Fintype.card_le_of_surjective F hF
  simpa [pow_succ] using hc

end
end Mo232601

/- The localization argument adapts Lemmas 5.14–5.16 of Chiu, de Fernex and Docampo,
   Embedding codimension of the space of arcs, https://doi.org/10.1017/fmp.2021.19. -/
namespace Mo232601
noncomputable section
open MvPowerSeries
open scoped Mo232601 WithPiTopology PowerSeries Polynomial BigOperators
open WithPiTopology

theorem closed_fg (I : Ideal R) (hI : I.FG) : IsClosed (I : Set R) := by
  classical
  let : CompactSpace K := Finite.compactSpace
  let : CompactSpace R := Pi.compactSpace
  obtain ⟨n,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  let F (d : Fin n → R) := ∑ i, d i * g i
  have hF : Continuous F :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hset : Set.range F = (I : Set R) := by
    ext t
    change (∃ d, F d = t) ↔ t ∈ I
    rw [← hg, Submodule.mem_span_range_iff_exists_fun]
    rfl
  rw [← hset]
  exact (isCompact_range hF).isClosed

def ordIdeal (n : ℕ) : Ideal R where
  carrier := {r | (n : ℕ∞) ≤ r.order}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (n : ℕ∞) ≤ a.order at ha
    change (n : ℕ∞) ≤ b.order at hb
    exact (le_min ha hb).trans min_order_le_add
  smul_mem' := by
    intro a b hb
    change (n : ℕ∞) ≤ b.order at hb
    exact hb.trans ((le_add_self (a := b.order) (b := a.order)).trans le_order_mul)

theorem order_pow_mem {I : Ideal R} (hI : I ≤ RingHom.ker (constantCoeff (σ := ℕ) (R := K))) :
    ∀ n : ℕ, I^n ≤ ordIdeal n := by
  intro n
  induction n with
  | zero => intro r _; change (↑(0 : ℕ) : ℕ∞) ≤ r.order; simp
  | succ n ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro r hr s hs
    have h1 : (n : ℕ∞) ≤ r.order := ih hr
    have h2 : 1 ≤ s.order := one_le_order_iff_constCoeff_eq_zero.mpr (hI hs)
    change (↑(n+1) : ℕ∞) ≤ (r*s).order
    push_cast
    exact (add_le_add h1 h2).trans le_order_mul

theorem adic_fg (I : Ideal R) (hf : I.FG)
    (hI : I ≤ RingHom.ker (constantCoeff (σ := ℕ) (R := K))) :
    IsAdicComplete I R := by
  let : CompactSpace K := Finite.compactSpace
  let : CompactSpace R := Pi.compactSpace
  have he (n : ℕ) (r s : R) :
      r ≡ s [SMOD (I^n • ⊤ : Submodule R R)] ↔ r-s ∈ I^n := by
    change r ≡ s [SMOD ((I^n : Ideal R) • ⊤ : Ideal R)] ↔ _
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  rw [isAdicComplete_iff]
  constructor
  · constructor
    intro r hr
    ext d
    rw [map_zero]
    have ho : (↑(d.degree+1) : ℕ∞) ≤ r.order := order_pow_mem hI _ (by
      simpa using (he _ _ _).mp (hr (d.degree+1)))
    exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) ho)
  · constructor
    intro seq hseq
    let t (n : ℕ) : Set R := {r | seq n-r ∈ I^n}
    have hc (n : ℕ) : IsClosed (t n) :=
      (closed_fg (I^n) hf.pow).preimage (continuous_const.sub continuous_id)
    have hne (n : ℕ) : (t n).Nonempty := ⟨seq n, by simp [t]⟩
    have hm (n : ℕ) : t (n+1) ⊆ t n := by
      intro r hr
      have h1 := (he _ _ _).mp (hseq (Nat.le_succ n))
      have h2 : seq (n+1)-r ∈ I^n := Ideal.pow_le_pow_right (Nat.le_succ n) hr
      change seq n-r ∈ I^n
      rw [show seq n-r = (seq n-seq (n+1))+(seq (n+1)-r) by ring]
      exact (I^n).add_mem h1 h2
    obtain ⟨L,hL⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      t hm hne (hc 0).isCompact hc
    exact ⟨L, fun n => (he _ _ _).mpr (Set.mem_iInter.mp hL n)⟩

theorem weierDiv (g : PowerSeries R)
    (h : PowerSeries.map (constantCoeff (σ := ℕ) (R := K)) g ≠ 0) (w : PowerSeries R) :
    ∃ u : PowerSeries R, ∃ r : Polynomial R, w = g*u+r := by
  classical
  let d := (PowerSeries.map (constantCoeff (σ := ℕ) (R := K)) g).order.toNat
  have hu : IsUnit (PowerSeries.coeff d g) := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    simpa [d, PowerSeries.coeff_map] using PowerSeries.coeff_order h
  let I : Ideal R := Ideal.span ((fun i => PowerSeries.coeff i g) '' (Finset.range d : Set ℕ))
  have hfg : I.FG := Submodule.fg_span ((Finset.range d).finite_toSet.image _)
  have hI : I ≤ RingHom.ker (constantCoeff (σ := ℕ) (R := K)) := by
    refine Ideal.span_le.mpr ?_
    rintro v ⟨i,hi,rfl⟩
    change constantCoeff (PowerSeries.coeff i g) = 0
    have hz := PowerSeries.coeff_of_lt_order
      (φ := PowerSeries.map (constantCoeff (σ := ℕ) (R := K)) g)
      i (show (i : ℕ∞) < (PowerSeries.map (constantCoeff (σ := ℕ) (R := K)) g).order from by
        have hi' : i < d := Finset.mem_range.mp hi
        exact (ENat.natCast_lt_natCast.mpr hi').trans_le (ENat.natCast_toNat_le_self _))
    simpa only [PowerSeries.coeff_map] using hz
  have : IsAdicComplete I R := adic_fg I hfg hI
  have hQ : (g.map (Ideal.Quotient.mk I)).order = d := by
    apply le_antisymm
    · apply PowerSeries.order_le
      rw [PowerSeries.coeff_map, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      intro hm
      apply one_ne_zero (α := K)
      have ht := I.eq_top_of_isUnit_mem hm hu
      have h1 : (1 : R) ∈ I := by rw [ht]; trivial
      simpa using hI h1
    · apply PowerSeries.le_order
      intro i hi
      rw [PowerSeries.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i,Finset.mem_range.mpr (ENat.natCast_lt_natCast.mp hi),rfl⟩
  have hW : g.IsWeierstrassDivisorAt I := by
    unfold PowerSeries.IsWeierstrassDivisorAt
    simpa only [hQ, ENat.toNat_natCast] using hu
  exact ⟨hW.div w,hW.mod w,(hW.isWeierstrassDivisionAt_div_mod w).eq_mul_add⟩

def drop : ℕ → R →+* R
  | 0 => RingHom.id R
  | n+1 => (drop n).comp pop

def coord : ℕ → Ideal R
  | 0 => ⊥
  | n+1 => RingHom.ker (drop (n+1))
instance coord_prime (n : ℕ) : (coord n).IsPrime := by
  cases n
  · exact Ideal.isPrime_bot
  · exact RingHom.ker_isPrime _

theorem coord_eq_ker (n : ℕ) : coord n = RingHom.ker (drop n) := by
  cases n with
  | zero => ext r; simp [coord, drop]
  | succ n => rfl

@[simp] theorem drop_succ (n : ℕ) (r : R) : drop (n+1) r = drop n (pop r) := rfl

theorem noeth_coord (n : ℕ) : IsNoetherianRing (Localization.AtPrime (coord n)) := by
  classical
  induction n with
  | zero =>
    change IsNoetherianRing (Localization.AtPrime (⊥ : Ideal R))
    let : IsFractionRing R (Localization.AtPrime (⊥ : Ideal R)) := by
      unfold IsFractionRing
      rw [← Ideal.primeCompl_bot]
      infer_instance
    let E := IsLocalization.algEquiv (nonZeroDivisors R)
      (Localization.AtPrime (⊥ : Ideal R)) (FractionRing R)
    exact isNoetherianRing_of_surjective (FractionRing R) _ E.symm.toRingHom E.symm.surjective
  | succ n ih =>
    let A := Localization.AtPrime (coord n)
    let B := Localization.AtPrime (coord (n+1))
    have : IsNoetherianRing A := ih
    let ℓ : R →+* B := algebraMap R B
    have hunit (s : (coord (n+1)).primeCompl) : IsUnit (ℓ s) :=
      IsLocalization.map_units B s
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    by_cases hi : I = ⊥
    · rw [hi]; exact Submodule.fg_bot
    obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    obtain ⟨⟨f,s⟩, hs⟩ := IsLocalization.surj (coord (n+1)).primeCompl z
    change z * ℓ s = ℓ f at hs
    have hfI : ℓ f ∈ I := hs ▸ I.mul_mem_right _ hz
    have hf : f ≠ 0 := by
      intro h
      rw [h, map_zero] at hs
      exact hz0 ((hunit s).mul_left_eq_zero.mp hs)
    obtain ⟨e,he,hreg⟩ := normalize f hf
    let τ : PowerSeries R →+* B := ℓ.comp (e.symm.toRingHom.comp unroll.symm.toRingHom)
    have he' (r : R) : pop (e.symm r) = pop r := by
      simpa using he (e.symm r) |>.symm
    have hp (s : (coord n).primeCompl) : IsUnit (τ (PowerSeries.C s)) := by
      have hmem : e.symm (push s) ∈ (coord (n+1)).primeCompl := by
        change drop (n+1) (e.symm (push s)) ≠ 0
        rw [drop_succ, he', pop_push]
        have hn : (s : R) ∉ coord n := s.2
        intro hz
        exact hn ((coord_eq_ker n).ge hz)
      exact hunit ⟨e.symm (push s),hmem⟩
    let ι : A →+* B := IsLocalization.lift (M := (coord n).primeCompl)
      (S := A) (g := τ.comp PowerSeries.C) hp
    let φ : Polynomial A →+* B := Polynomial.eval₂RingHom ι (τ PowerSeries.X)
    have hφ (r : Polynomial R) : φ (r.map (algebraMap R A)) = τ (r : PowerSeries R) := by
      have hh : φ.comp (Polynomial.mapRingHom (algebraMap R A)) =
          τ.comp Polynomial.coeToPowerSeries.ringHom := by
        apply Polynomial.ringHom_ext
        · intro a
          simp [φ,ι,IsLocalization.lift_eq]
        · simp [φ]
      exact DFunLike.congr_fun hh r
    let I₀ := I.comap φ
    let J := Ideal.span ({ℓ f} : Set B) ⊔ I₀.map φ
    have hJI : J ≤ I := sup_le ((Ideal.span_singleton_le_iff_mem I).mpr hfI) Ideal.map_comap_le
    have hIJ : I ≤ J := by
      intro v hv
      obtain ⟨⟨r,t⟩, ht⟩ := IsLocalization.surj (coord (n+1)).primeCompl v
      change v * ℓ t = ℓ r at ht
      have hr : ℓ r ∈ I := ht ▸ I.mul_mem_right _ hv
      obtain ⟨u,p,hh⟩ := weierDiv (unroll (e f)) hreg (unroll (e r))
      have hh' := congrArg τ hh
      change τ (unroll (e r)) = τ _ at hh'
      have hτ (x : R) : τ (unroll (e x)) = ℓ x := by simp [τ]
      simp only [map_add, map_mul, hτ, ← hφ] at hh'
      have hpI : φ (p.map (algebraMap R A)) ∈ I := by
        rw [← add_sub_cancel_left (ℓ f * τ u) (φ (p.map (algebraMap R A))), ← hh']
        exact I.sub_mem hr (I.mul_mem_right _ hfI)
      have hm : ℓ r ∈ J :=
        hh'.symm ▸ J.add_mem
          (J.mul_mem_right _ ((show Ideal.span ({ℓ f} : Set B) ≤ J from le_sup_left) (Ideal.mem_span_singleton_self _)))
          ((show I₀.map φ ≤ J from le_sup_right) (Ideal.mem_map_of_mem φ (show p.map (algebraMap R A) ∈ I₀ from hpI)))
      rcases hunit t with ⟨u,hu⟩
      rw [← ht, ← hu] at hm
      have hmu := J.mul_mem_right (↑u⁻¹ : B) hm
      simpa [mul_assoc] using hmu
    rw [le_antisymm hIJ hJI]
    exact (Submodule.fg_span_singleton _).sup ((isNoetherianRing_iff_ideal_fg _).mp inferInstance I₀ |>.map _)

theorem coord_height_lt (n : ℕ) : (coord n).height < ⊤ := by
  let B := Localization.AtPrime (coord n)
  have : IsNoetherianRing B := noeth_coord n
  have hh := IsLocalization.height_under (coord n).primeCompl (IsLocalRing.maximalIdeal B)
  rw [IsLocalization.AtPrime.under_maximalIdeal B (coord n)] at hh
  rw [hh]
  exact Ideal.height_lt_top_of_isPrime

end
end Mo232601

/- Substitution into a single variable realizes the relation module as the linear part of a prime. -/
namespace Mo232601
noncomputable section
open MvPowerSeries Finsupp
open scoped Mo232601 PowerSeries BigOperators

def groupVars : (n : ℕ) → R ≃+* MvPowerSeries (Fin n) R
  | 0 => (isEmptyEquiv (Fin 0) R).symm.toRingEquiv
  | n+1 => unroll.trans ((psCongr (groupVars n)).trans (finSuccEquiv R n).symm.toRingEquiv)

theorem const_finSucc {n : ℕ} (v : MvPowerSeries (Fin (n+1)) R) :
    constantCoeff (PowerSeries.constantCoeff (finSuccEquiv R n v)) = constantCoeff v := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv]
  congr 2
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem const_group (n : ℕ) (r : R) : (groupVars n r).constantCoeff = drop n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change constantCoeff ((finSuccEquiv R n).symm (psCongr (groupVars n) (unroll r))) = _
    rw [← const_finSucc, AlgEquiv.apply_symm_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_psCongr, PowerSeries.coeff_zero_eq_constantCoeff_apply, ih]
    rfl

abbrev S₃ := MvPowerSeries (Fin 3) R
def input (i : Fin 3) : PowerSeries R := PowerSeries.C (row i) * PowerSeries.X
theorem hasInput : HasSubst input := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  change PowerSeries.constantCoeff (input i) = 0
  simp [input]

def ev : S₃ →ₐ[R] PowerSeries R := substAlgHom hasInput

theorem ev_C (r : R) : ev (C r) = PowerSeries.C r := by
  exact ev.commutes r

theorem ev_X (i : Fin 3) : ev (X i) = input i := substAlgHom_X hasInput i

def coefProd (d : Fin 3 →₀ ℕ) : R := ∏ i ∈ d.support, row i ^ d i

theorem input_prod (d : Fin 3 →₀ ℕ) :
    (d.prod fun i n => input i ^ n) = PowerSeries.monomial d.degree (coefProd d) := by
  simp only [input, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow,
    ← map_prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, coefProd,
    PowerSeries.monomial_eq_C_mul_X_pow]

theorem ev_coeff (n : ℕ) (z : S₃) :
    PowerSeries.coeff n (ev z) = ∑ᶠ d : Fin 3 →₀ ℕ,
      if n = d.degree then coeff d z * coefProd d else 0 := by
  rw [ev, substAlgHom_apply]
  change coeff (single () n) (subst input z) = _
  rw [coeff_subst hasInput]
  apply finsum_congr
  intro d
  rw [input_prod]
  change coeff d z • PowerSeries.coeff n (PowerSeries.monomial d.degree (coefProd d)) = _
  simp [PowerSeries.coeff_monomial, smul_eq_mul]

theorem ev_const (z : S₃) : PowerSeries.constantCoeff (ev z) = constantCoeff z := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ev_coeff, finsum_eq_single _ 0]
  · simp [coefProd]
  · intro d hd
    simp [eq_comm (a := (0 : ℕ)), Finsupp.degree_eq_zero_iff, hd]

theorem ev_one (z : S₃) :
    PowerSeries.coeff 1 (ev z) = ∑ i : Fin 3, row i * coeff (single i 1) z := by
  classical
  let e : Fin 3 ↪ (Fin 3 →₀ ℕ) := ⟨fun i => single i 1, single_left_injective one_ne_zero⟩
  rw [ev_coeff, finsum_eq_sum_of_support_subset (s := Finset.univ.map e)]
  · simp [coefProd, e, mul_comm]
  · intro d hd
    have hd' : d.degree = 1 := by
      by_contra hh
      simp [Function.mem_support, eq_comm (a := (1 : ℕ)), hh] at hd
    have hr : d ∈ Set.range (fun i : Fin 3 => single i 1) := by
      rw [Finsupp.range_single_one]
      exact hd'
    obtain ⟨i,rfl⟩ := hr
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

def CPrime : Ideal S₃ := RingHom.ker ev.toRingHom
instance cprime_prime : CPrime.IsPrime := RingHom.ker_isPrime _

theorem cprime_const (z : CPrime) : constantCoeff z.1 = 0 := by
  have h : ev z.1 = 0 := z.2
  rw [← ev_const, h, map_zero]

def readRel (z : CPrime) : Syz :=
  ⟨fun i => coeff (single i 1) z.1, by
    change a * coeff (single 0 1) z.1 + b * coeff (single 1 1) z.1 +
      f * coeff (single 2 1) z.1 = 0
    have h : ev z.1 = 0 := z.2
    have hh := ev_one z.1
    rw [h, map_zero, Fin.sum_univ_three] at hh
    exact hh.symm⟩

theorem readRel_add (z w : CPrime) : readRel (z+w) = readRel z + readRel w := by
  apply Subtype.ext
  funext i
  exact map_add (coeff (single i 1)) z.1 w.1

def readAdd : CPrime →+ Syz :=
  ⟨⟨readRel, by apply Subtype.ext; funext i; exact map_zero (coeff (single i 1))⟩, readRel_add⟩

theorem readRel_smul (r : S₃) (z : CPrime) :
    readRel (r • z) = constantCoeff r • readRel z := by
  apply Subtype.ext
  funext i
  change coeff (single i 1) (r * z.1) = constantCoeff r * coeff (single i 1) z.1
  rw [coeff_mul, Finsupp.antidiagonal_single, ad1, Finset.sum_map]
  simp [cprime_const z]

def linSeries (v : Syz) : S₃ := ∑ i, C (v.1 i) * X i

theorem linSeries_mem (v : Syz) : linSeries v ∈ CPrime := by
  change ev (linSeries v) = 0
  have h : ∑ i, v.1 i * row i = 0 := by
    rw [Fin.sum_univ_three]
    simpa [row, mul_comm] using rel_eq v
  calc
    ev (linSeries v) = ∑ i, PowerSeries.C (v.1 i * row i) * PowerSeries.X := by
      rw [linSeries, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, ev_C, ev_X, input, ← mul_assoc, ← map_mul]
    _ = 0 := by rw [← Finset.sum_mul, ← map_sum, h, map_zero, zero_mul]

theorem readRel_surj : Function.Surjective readRel := by
  classical
  intro v
  refine ⟨⟨linSeries v, linSeries_mem v⟩, ?_⟩
  apply Subtype.ext
  funext i
  change coeff (single i 1) (linSeries v) = v.1 i
  simp only [linSeries, map_sum, coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    simp [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), hne.symm]
  · simp

theorem cprime_not_fg : ¬ CPrime.FG := by
  classical
  intro h
  apply rel_not_fg
  obtain ⟨n,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
  let G (i : Fin n) : CPrime := ⟨g i, by
    rw [← hg]
    exact Submodule.subset_span (Set.mem_range_self i)⟩
  refine Submodule.fg_iff_exists_fin_generating_family.mpr ⟨n, fun i => (readRel (G i)).1, ?_⟩
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (readRel (G i)).2)
  · intro u hu
    obtain ⟨z,hz⟩ := readRel_surj ⟨u,hu⟩
    obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun S₃).mp
      (show z.1 ∈ Submodule.span S₃ (Set.range g) by rw [hg]; exact z.2)
    have hh : (∑ i, d i • G i) = z := by
      apply Subtype.ext
      simpa [G] using hd
    have hr := congrArg readAdd hh
    rw [map_sum] at hr
    change (∑ i, readRel (d i • G i)) = readRel z at hr
    simp_rw [readRel_smul] at hr
    rw [hz] at hr
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun i => constantCoeff (d i), by simpa using congrArg Subtype.val hr⟩

def badPrime : Ideal R := CPrime.comap (groupVars 3).toRingHom
instance badPrime_prime : badPrime.IsPrime := Ideal.comap_isPrime (groupVars 3).toRingHom CPrime

theorem badPrime_height : badPrime.height < ⊤ :=
  (Ideal.height_mono (show badPrime ≤ coord 3 from by
    intro t ht
    change drop 3 t = 0
    rw [← const_group]
    exact cprime_const ⟨groupVars 3 t,ht⟩)).trans_lt (coord_height_lt 3)

theorem badPrime_not_fg : ¬ badPrime.FG := by
  intro hf
  apply cprime_not_fg
  have hm := hf.map (groupVars 3).toRingHom
  rwa [badPrime, Ideal.map_comap_of_surjective (groupVars 3).toRingHom (groupVars 3).surjective] at hm

end
end Mo232601

-- Problem: mo-232601
-- Credit: @apullin
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232601.main) := by
  intro h
  exact Mo232601.badPrime_not_fg
    (h 2 Nat.prime_two Mo232601.badPrime inferInstance Mo232601.badPrime_height)
