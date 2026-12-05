import FormalConjectures.ErdosProblems.«940»
import Mathlib

-- Credit: @kumagi

/-!
Reduce the density-zero question to fixed canonical diagonal forms.
The proof separates pure powers from nonconstant canonical coefficients,
using dilation for constant coefficients. For each fixed exponent, a
finite family of coefficient tuples approximates the full sumset uniformly
in the density cutoff. The error is controlled by a summable product of
coefficient weights.

This formalizes the finite-core argument in
https://erdosproblems.ai/wiki/research/erdos_940/finite_core_reduction
using the canonical decomposition from #32732.
-/

namespace Erdos940DensityDecomposition

open Nat

private def IsKernel (r d : ℕ) : Prop :=
  0 < d ∧ ∀ p, d.factorization p = 0 ∨
    r < d.factorization p ∧ d.factorization p < 2 * r

private def kernelExponent (r e : ℕ) : ℕ :=
  if e % r = 0 then 0 else r + e % r

private def baseExponent (r e : ℕ) : ℕ :=
  e / r - if e % r = 0 then 0 else 1

private lemma kernelExponent_range {r e : ℕ} (hr : 0 < r) :
    kernelExponent r e = 0 ∨ r < kernelExponent r e ∧ kernelExponent r e < 2 * r := by
  unfold kernelExponent
  split
  · exact Or.inl rfl
  · have h := Nat.mod_lt e hr
    omega

private lemma exponent_split {r e : ℕ} (hr : 0 < r) (he : e = 0 ∨ r ≤ e) :
    r * baseExponent r e + kernelExponent r e = e := by
  have hDiv := Nat.div_add_mod e r
  by_cases h : e % r = 0
  · simpa [baseExponent, kernelExponent, h] using hDiv
  · have hrle : r ≤ e := by rcases he with rfl | he <;> simp_all
    have hc : 1 ≤ e / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hrle)
    have hstep : r * (e / r - 1) + r = r * (e / r) := by
      calc
        r * (e / r - 1) + r = r * (e / r - 1) + r * 1 := by rw [Nat.mul_one]
        _ = r * ((e / r - 1) + 1) := (Nat.mul_add ..).symm
        _ = _ := by rw [Nat.sub_add_cancel hc]
    simp only [baseExponent, kernelExponent, h, if_false, ← Nat.add_assoc, hstep]
    exact hDiv

private lemma full_valuation {r n p : ℕ} (h : r.Full n) :
    n.factorization p = 0 ∨ r ≤ n.factorization p := by
  by_cases hp : p ∈ n.primeFactors
  · exact Or.inr ((Nat.Prime.pow_dvd_iff_le_factorization
      (Nat.prime_of_mem_primeFactors hp) ((Nat.mem_primeFactors.mp hp).2.2)).mp (h p hp))
  · exact Or.inl (Finsupp.notMem_support_iff.mp hp)

private lemma positive_product (f : ℕ →₀ ℕ) (hf : ∀ p ∈ f.support, p.Prime) :
    0 < f.prod (· ^ ·) := by
  apply Finset.prod_pos
  exact fun p hp => Nat.pow_pos (hf p hp).pos

/-- Canonical rth-power decomposition of every positive r-full integer.
The kernel contains each prime to an exponent in [r+1, 2r-1]. -/
theorem exists_kernel {r n : ℕ} (hr : 0 < r) (hn : 0 < n) (hfull : r.Full n) :
    ∃ ad : ℕ × ℕ, 0 < ad.1 ∧ IsKernel r ad.2 ∧ n = ad.1 ^ r * ad.2 := by
  let f := n.factorization.mapRange (baseExponent r) (by simp [baseExponent])
  let g := n.factorization.mapRange (kernelExponent r) (by simp [kernelExponent])
  let a := f.prod (· ^ ·)
  let d := g.prod (· ^ ·)
  have hf : ∀ p ∈ f.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  have hg : ∀ p ∈ g.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  have hfa : a.factorization = f := Nat.prod_pow_factorization_eq_self hf
  have hgd : d.factorization = g := Nat.prod_pow_factorization_eq_self hg
  have ha : 0 < a := positive_product _ hf
  have hd : 0 < d := positive_product _ hg
  have hdk : IsKernel r d := by
    refine ⟨hd, fun p => ?_⟩
    rw [hgd]
    exact kernelExponent_range hr
  have he : n = a ^ r * d := by
    apply Nat.factorization_inj hn.ne' (Nat.mul_ne_zero (pow_ne_zero _ ha.ne') hd.ne')
    rw [Nat.factorization_mul (pow_ne_zero _ ha.ne') hd.ne', Nat.factorization_pow, hfa, hgd]
    ext p
    exact (exponent_split hr (full_valuation hfull)).symm
  exact ⟨(a,d),ha,hdk,he⟩

/-- Conversely, a product of the indicated types is r-full. -/
theorem full_of_kernel {r a d : ℕ} (_hr : 0 < r) (ha : 0 < a) (hd : IsKernel r d) :
    r.Full (a ^ r * d) := by
  intro p hp
  let n := a ^ r * d
  have hn : n ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ ha.ne') hd.1.ne'
  apply (Nat.Prime.pow_dvd_iff_le_factorization (Nat.prime_of_mem_primeFactors hp) hn).2
  have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [show n = a ^ r * d from rfl, Nat.factorization_mul (pow_ne_zero _ ha.ne') hd.1.ne',
    Nat.factorization_pow] at hpos ⊢
  change 0 < r * a.factorization p + d.factorization p at hpos
  change r ≤ r * a.factorization p + d.factorization p
  rcases hd.2 p with hz | ⟨hp, _⟩
  · have ha' : 0 < a.factorization p := by
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh, hz] at hpos
    simpa [hz] using Nat.le_mul_of_pos_right r ha'
  · omega

end Erdos940DensityDecomposition

namespace Erdos940GeneralCores

open Finset

private def IsCore (r d : ℕ) : Prop :=
  0 < d ∧ ∀ p, d.factorization p = 0 ∨ r < d.factorization p ∧ d.factorization p < 2*r

private abbrev Core (r : ℕ) := {d : ℕ // IsCore r d}

theorem core_decompose {r n : ℕ} (hr : 0 < r) (hn : 0 < n) (h : r.Full n) :
    ∃ (d : Core r) (x : ℕ), 0 < x ∧ n = d.val*x^r := by
  obtain ⟨a,ha⟩ := Erdos940DensityDecomposition.exists_kernel hr hn h
  obtain ⟨hx,hd,hEq⟩ := ha
  exact ⟨⟨a.2,hd⟩,a.1,hx,hEq.trans (mul_comm _ _)⟩

private def powerExponent (r : ℕ) (i : Fin (r-1)) : ℕ := r+1+i.val

private noncomputable def exponentBin (r d : ℕ) (i : Fin (r-1)) : ℕ →₀ ℕ :=
  d.factorization.mapRange (fun e => if e=powerExponent r i then 1 else 0)
    (by rw [if_neg]; unfold powerExponent; omega)

private noncomputable def binBase (r d : ℕ) (i : Fin (r-1)) : ℕ :=
  (exponentBin r d i).prod (· ^ ·)

private theorem binBase_pos (r d : ℕ) (i : Fin (r-1)) : 0 < binBase r d i := by
  unfold binBase Finsupp.prod
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)).pos _

private theorem binBase_factorization (r d : ℕ) (i : Fin (r-1)) :
    (binBase r d i).factorization = exponentBin r d i := by
  exact Nat.prod_pow_factorization_eq_self
    (fun p hp => Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp))

/-- Group the prime factors of a canonical coefficient by their exponent. -/
theorem core_eq_product_powers {r d : ℕ} (hd : IsCore r d) :
    d = ∏ i : Fin (r-1), binBase r d i ^ powerExponent r i := by
  classical
  symm
  apply Nat.factorization_inj
    ((Finset.prod_pos fun i _ => pow_pos (binBase_pos r d i) _).ne') hd.1.ne'
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (binBase_pos r d i).ne')]
  simp only [Nat.factorization_pow,binBase_factorization]
  ext p
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, nsmul_eq_mul, exponentBin, Finsupp.mapRange_apply]
  rcases hd.2 p with hZero | ⟨hLower,hUpper⟩
  · simp only [hZero]
    apply Finset.sum_eq_zero
    intro i _
    have hi : 0 ≠ powerExponent r i := by dsimp [powerExponent]; omega
    rw [if_neg hi, mul_zero]
  · let j : Fin (r-1) := ⟨d.factorization p-r-1, by omega⟩
    have hj : powerExponent r j = d.factorization p := by
      dsimp [powerExponent,j]
      omega
    rw [Finset.sum_eq_single j]
    · rw [hj,if_pos rfl,mul_one]
      rfl
    · intro i _ hij
      have hi : d.factorization p ≠ powerExponent r i := by
        intro he
        apply hij
        apply Fin.ext
        dsimp [powerExponent] at hj he
        omega
      simp [hi]
    · simp

private theorem summable_finite_product {n : ℕ} {A : Fin n → Type*}
    (f : (i : Fin n) → A i → ℝ) (hf : ∀ i, Summable (f i)) :
    Summable (fun a : (i : Fin n) → A i => ∏ i, f i (a i)) := by
  induction n with
  | zero =>
    letI : Unique ((i : Fin 0) → A i) := ⟨⟨fun i => Fin.elim0 i⟩,fun a => funext fun i => Fin.elim0 i⟩
    exact (hasSum_fintype _).summable
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    have hg := ih g (fun i => hf i.succ)
    have hProd := summable_mul_of_summable_norm (hf 0).norm hg.norm
    let e : ((i : Fin (n+1)) → A i) → A 0 × ((i : Fin n) → A i.succ) :=
      fun a => (a 0,fun i => a i.succ)
    have he : Function.Injective e := by
      intro a b h
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrArg Prod.fst h
      · exact congrArg (fun x => x.2 j) h
    simpa only [e,g,Fin.prod_univ_succ,Function.comp_def] using hProd.comp_injective he

private noncomputable def coreWeight (s : ℝ) (d : ℕ) : ℝ := (d : ℝ)^(-s)

theorem coreWeight_nonneg (s : ℝ) (d : ℕ) : 0 ≤ coreWeight s d :=
  Real.rpow_nonneg (by positivity) _

/-- Canonical coefficient weights are summable as soon as s(r+1)>1.
In particular, the critical weight d^(-1/r) is summable. -/
theorem summable_coreWeight {r : ℕ} {s : ℝ} (hs : 0 < s) (hThreshold : 1 < (r+1 : ℝ)*s) :
    Summable (fun d : Core r => coreWeight s d.val) := by
  let f (i : Fin (r-1)) (b : ℕ) := (b : ℝ)^(-((powerExponent r i : ℝ)*s))
  have hf (i : Fin (r-1)) : Summable (f i) := by
    apply Real.summable_nat_rpow.mpr
    have hE : (r+1 : ℝ) ≤ (powerExponent r i : ℝ) := by
      exact_mod_cast (show r+1 ≤ powerExponent r i from Nat.le_add_right _ _)
    linarith [mul_le_mul_of_nonneg_right hE hs.le]
  let e (d : Core r) (i : Fin (r-1)) := binBase r d.val i
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    rw [core_eq_product_powers x.property,core_eq_product_powers y.property]
    exact Finset.prod_congr rfl (fun i _ => congrArg (fun b : ℕ => b^powerExponent r i) (congrFun h i))
  have hProd := (summable_finite_product f hf).comp_injective he
  apply hProd.congr
  intro d
  rw [Function.comp_apply]
  unfold coreWeight
  rw [core_eq_product_powers d.property, Nat.cast_prod, ← Real.finsetProd_rpow]
  · apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)]
    simp [e,f]
  · intro i _
    positivity

theorem summable_critical_coreWeight {r : ℕ} (hr : 0 < r) :
    Summable (fun d : Core r => coreWeight (1/(r : ℝ)) d.val) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  apply summable_coreWeight (by positivity)
  field_simp
  linarith

end Erdos940GeneralCores


namespace Erdos940GeneralCores

open Finset

private def oneCore (r : ℕ) : Core r := ⟨1, by simp [IsCore]⟩

private def Represented (r n : ℕ) : Prop :=
  ∃ S : Multiset ℕ, S.card ≤ r ∧ (∀ x ∈ S, r.Full x) ∧ n = S.sum

private def diagonalValue {r : ℕ} (d : Fin r → Core r) (x : Fin r → ℕ) : ℕ :=
  ∑ i, (d i).val * (x i)^r

theorem represented_iff_diagonal {r n : ℕ} (hr : 0 < r) :
    Represented r n ↔ ∃ (d : Fin r → Core r) (x : Fin r → ℕ), n=diagonalValue d x := by
  constructor
  · rintro ⟨S,hCard,hFull,hSum⟩
    let l := S.toList ++ List.replicate (r-S.card) 0
    have hl : l.length = r := by
      simp [l,Nat.add_sub_of_le hCard]
    let v (i : Fin r) := l.get (Fin.cast hl.symm i)
    have hvMem (i : Fin r) : v i ∈ l := List.get_mem ..
    have hvFull (i : Fin r) : r.Full (v i) := by
      have h := hvMem i
      simp only [l,List.mem_append,Multiset.mem_toList] at h
      rcases h with h | h
      · exact hFull _ h
      · rw [List.eq_of_mem_replicate h]
        simp [Nat.Full]
    let e : Fin r ≃ Fin l.length :=
      ⟨Fin.cast hl.symm, Fin.cast hl, fun i => Fin.ext rfl, fun i => Fin.ext rfl⟩
    have hvSum : (∑ i, v i) = n := by
      calc
        _ = ∑ i : Fin l.length, l.get i :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = l.sum := by rw [← List.sum_ofFn,List.ofFn_get]
        _ = n := by simp [l,hSum]
    have hPoint (i : Fin r) : ∃ (di : Core r) (xi : ℕ), v i=di.val*xi^r := by
      rcases eq_or_ne (v i) 0 with h | h
      · refine ⟨oneCore r,0,?_⟩
        simp [h,hr.ne']
      · obtain ⟨di,xi,_,hi⟩ := core_decompose hr (Nat.pos_of_ne_zero h) (hvFull i)
        exact ⟨di,xi,hi⟩
    choose d x h using hPoint
    refine ⟨d,x,hvSum.symm.trans ?_⟩
    exact Finset.sum_congr rfl (fun i _ => h i)
  · rintro ⟨d,x,hn⟩
    let v (i : Fin r) := (d i).val*(x i)^r
    refine ⟨(List.ofFn v : Multiset ℕ),by simp,?_,?_⟩
    · intro y hy
      change y ∈ List.ofFn v at hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
      by_cases h0 : x i=0
      · simp [v,h0,hr.ne',Nat.Full]
      · rw [show v i=(x i)^r*(d i).val from mul_comm _ _]
        exact Erdos940DensityDecomposition.full_of_kernel hr (Nat.pos_of_ne_zero h0) (d i).property
    · simpa [diagonalValue,v,List.sum_ofFn] using hn

private noncomputable def tupleCoreWeight {r : ℕ} (s : ℝ) (d : Fin r → Core r) : ℝ :=
  ∏ i, coreWeight s (d i).val

theorem summable_tupleCoreWeight {r : ℕ} {s : ℝ} (hs : 0 < s)
    (hThreshold : 1 < (r+1 : ℝ)*s) : Summable (tupleCoreWeight (r := r) s) := by
  unfold tupleCoreWeight
  exact summable_finite_product (A := fun _ : Fin r => Core r)
    (fun _ d => coreWeight s d.val) (fun _ => summable_coreWeight hs hThreshold)

theorem summable_critical_tupleCoreWeight {r : ℕ} (hr : 0 < r) :
    Summable (tupleCoreWeight (r := r) (1/(r : ℝ))) := by
  unfold tupleCoreWeight
  exact summable_finite_product (A := fun _ : Fin r => Core r)
    (fun _ d => coreWeight (1/(r : ℝ)) d.val) (fun _ => summable_critical_coreWeight hr)

end Erdos940GeneralCores


namespace Erdos940GeneralCores

open Finset Filter
open scoped Topology

private def normalizedCoefficients {r : ℕ} (d : Fin r → Core r) (x : Fin r → ℕ) :
    Fin r → Core r :=
  fun i => if x i = 0 then oneCore r else d i

private theorem normalizedValue {r : ℕ} (hr : 0 < r) (d : Fin r → Core r) (x : Fin r → ℕ) :
    diagonalValue (normalizedCoefficients d x) x = diagonalValue d x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = 0 <;> simp [normalizedCoefficients,h,hr.ne']

private noncomputable def coreBox (r X : ℕ) : Finset (Core r) := by
  classical
  let B := (Finset.range (X+1)).filter (IsCore r)
  let e : (↑B : Type) ↪ Core r :=
    ⟨fun d => ⟨d.val,(Finset.mem_filter.mp d.property).2⟩,
      fun a b h => Subtype.ext (congrArg (fun d : Core r => d.val) h)⟩
  exact B.attach.map e

private theorem mem_coreBox {r X : ℕ} (d : Core r) (hd : d.val ≤ X) :
    d ∈ coreBox r X := by
  classical
  unfold coreBox
  exact Finset.mem_map.mpr ⟨⟨d.val,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd),d.property⟩⟩,Finset.mem_attach _ _,rfl⟩

private noncomputable def rootCap {r : ℕ} (X : ℕ) (d : Core r) : ℝ :=
  ((X : ℝ)/(d.val : ℝ))^(1/(r : ℝ))

private noncomputable def rootBox {r : ℕ} (X : ℕ) (d : Fin r → Core r) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i => Finset.range (⌊rootCap X (d i)⌋₊+1)

private theorem summand_le_diagonal {r : ℕ} (d : Fin r → Core r) (x : Fin r → ℕ) (i : Fin r) :
    (d i).val*(x i)^r ≤ diagonalValue d x := by
  unfold diagonalValue
  exact Finset.single_le_sum (f := fun j => (d j).val*(x j)^r)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem mem_rootBox_of_le {r X : ℕ} (hr : 0 < r) (d : Fin r → Core r)
    (x : Fin r → ℕ) (h : diagonalValue d x ≤ X) : x ∈ rootBox X d := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  have hdi : (0 : ℝ) < (d i).val := by exact_mod_cast (d i).property.1
  have hri : (0 : ℝ) < r := by exact_mod_cast hr
  have hMul : (d i).val * (x i)^r ≤ X := (summand_le_diagonal d x i).trans h
  have hPow : (x i : ℝ)^r ≤ (X : ℝ)/(d i).val := by
    apply (le_div_iff₀ hdi).mpr
    rw [mul_comm]
    exact_mod_cast hMul
  unfold rootCap
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hri).mpr
  simpa only [Real.rpow_natCast] using hPow

private theorem card_rootBox_le {r X : ℕ} (hr : 0 < r) (d : Fin r → Core r)
    (hd : ∀ i, (d i).val ≤ X) :
    ((rootBox X d).card : ℝ) ≤ 2^r*(X : ℝ)*tupleCoreWeight (1/(r : ℝ)) d := by
  classical
  have hri : (0 : ℝ) < r := by exact_mod_cast hr
  have hdi (i : Fin r) : (0 : ℝ) < (d i).val := by exact_mod_cast (d i).property.1
  have hCap (i : Fin r) : 1 ≤ rootCap X (d i) := by
    have hDiv : 1 ≤ (X : ℝ)/(d i).val := (le_div_iff₀ (hdi i)).mpr (by simpa using
      (show ((d i).val : ℝ) ≤ (X : ℝ) by exact_mod_cast hd i))
    unfold rootCap
    exact Real.one_le_rpow hDiv (by positivity)
  unfold rootBox
  rw [Fintype.card_piFinset,Nat.cast_prod]
  simp only [Finset.card_range,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ i, 2*rootCap X (d i) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro i _
      have := Nat.floor_le ((by norm_num : (0 : ℝ)≤1).trans (hCap i))
      linarith [hCap i]
    _ = 2^r*(X : ℝ)*tupleCoreWeight (1/(r : ℝ)) d := by
      unfold tupleCoreWeight rootCap coreWeight
      have hTerm (i : Fin r) :
          ((X : ℝ)/(d i).val)^(1/(r : ℝ)) =
            (X : ℝ)^(1/(r : ℝ))*((d i).val : ℝ)^(-(1/(r : ℝ))) := by
        rw [Real.div_rpow (by positivity) (hdi i).le, Real.rpow_neg (hdi i).le, div_eq_mul_inv]
      simp_rw [hTerm, ← mul_assoc]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hri.ne', Real.rpow_one]

end Erdos940GeneralCores

namespace Erdos940GeneralCores

open Finset Filter
open scoped Topology

private def finiteValues {r : ℕ} (D : Finset (Fin r → Core r)) : Set ℕ :=
  {n | ∃ d ∈ D, ∃ x : Fin r → ℕ, n=diagonalValue d x}

private noncomputable def tailBox {r : ℕ} (D : Finset (Fin r → Core r)) (X : ℕ) :
    Finset (Fin r → Core r) := by
  classical
  exact (Fintype.piFinset fun _ : Fin r => coreBox r X).filter (fun d => d ∉ D)

theorem tupleCoreWeight_nonneg {r : ℕ} (s : ℝ) (d : Fin r → Core r) :
    0 ≤ tupleCoreWeight s d :=
  Finset.prod_nonneg (fun i _ => coreWeight_nonneg _ _)

private theorem le_of_mem_coreBox {r X : ℕ} {d : Core r} (h : d ∈ coreBox r X) :
    d.val ≤ X := by
  classical
  unfold coreBox at h
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1)

private theorem ncard_tail_le {r X : ℕ} (hr : 0 < r) (hX : 0 < X)
    (D : Finset (Fin r → Core r)) :
    (({n | Represented r n} \ finiteValues D) ∩ Set.Iio X).ncard ≤
      ∑ d ∈ tailBox D X, (rootBox X d).card := by
  classical
  let T := tailBox D X
  let V := T.biUnion fun d => (rootBox X d).image (diagonalValue d)
  have hSub : (({n | Represented r n} \ finiteValues D) ∩ Set.Iio X) ⊆ (V : Set ℕ) := by
    intro n hn
    obtain ⟨⟨hRep,hOut⟩,hLt⟩ := hn
    obtain ⟨d,x,hEq⟩ := (represented_iff_diagonal hr).mp hRep
    let e := normalizedCoefficients d x
    have he : n = diagonalValue e x := hEq.trans (normalizedValue hr d x).symm
    have hNear : diagonalValue e x ≤ X := he ▸ (le_of_lt hLt)
    have hBound (i : Fin r) : (e i).val ≤ X := by
      by_cases h0 : x i = 0
      · simpa [e,normalizedCoefficients,h0,oneCore] using (show 1 ≤ X from hX)
      · have hPow : 1 ≤ (x i)^r := pow_pos (Nat.pos_of_ne_zero h0) _
        have h := Nat.mul_le_mul_left (e i).val hPow
        rw [mul_one] at h
        exact h.trans ((summand_le_diagonal e x i).trans hNear)
    have hT : e ∈ T := by
      apply Finset.mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr fun i => mem_coreBox _ (hBound i),?_⟩
      exact fun h => hOut ⟨e,h,x,he⟩
    exact Finset.mem_biUnion.mpr ⟨e,hT,
      Finset.mem_image.mpr ⟨x,mem_rootBox_of_le hr _ _ hNear,he.symm⟩⟩
  calc
    _ ≤ V.card := by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hSub V.finite_toSet
    _ ≤ ∑ d ∈ T, ((rootBox X d).image (diagonalValue d)).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_image_le

private theorem densityRatio (S : Set ℕ) (X : ℕ) :
    S.partialDensity Set.univ X = ((S ∩ Set.Iio X).ncard : ℝ)/(X : ℝ) := by
  simp [Set.partialDensity]

private theorem density_tail_le {r X : ℕ} (hr : 0 < r) (hX : 0 < X)
    (D : Finset (Fin r → Core r)) :
    ({n | Represented r n} \ finiteValues D).partialDensity Set.univ X ≤
      2^r*∑ d ∈ tailBox D X, tupleCoreWeight (1/(r : ℝ)) d := by
  classical
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  rw [densityRatio]
  apply (div_le_iff₀ hXR).mpr
  calc
    _ ≤ ∑ d ∈ tailBox D X, ((rootBox X d).card : ℝ) := by
      exact_mod_cast ncard_tail_le hr hX D
    _ ≤ ∑ d ∈ tailBox D X, 2^r*(X : ℝ)*tupleCoreWeight (1/(r : ℝ)) d := by
      apply Finset.sum_le_sum
      intro d hd
      apply card_rootBox_le hr
      intro i
      exact le_of_mem_coreBox (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 i)
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem exists_small_tail_sum {α : Type*} {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hs : Summable w) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Finset α, ∀ T : Finset α, Disjoint D T → (∑ a ∈ T, w a) < ε := by
  classical
  have he : ∀ᶠ D : Finset α in atTop, (∑' a, w a)-ε < ∑ a ∈ D, w a :=
    (tendsto_order.1 hs.hasSum).1 _ (by linarith)
  obtain ⟨D,hD⟩ := eventually_atTop.1 he
  refine ⟨D,fun T hDT => ?_⟩
  have h := hs.sum_le_tsum (D ∪ T) (fun a _ => hw a)
  rw [Finset.sum_union hDT] at h
  linarith [hD D le_rfl]

/-- A finite family of fixed diagonal forms uniformly approximates the
powerful sumset in partial density, for any positive exponent. -/
theorem exists_uniform_finite_approximation {r : ℕ} (hr : 0 < r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Finset (Fin r → Core r), ∀ X : ℕ,
      ({n | Represented r n} \ finiteValues D).partialDensity Set.univ X < ε := by
  have hPow : 0 < (2 : ℝ)^r := by positivity
  obtain ⟨D,hD⟩ := exists_small_tail_sum (tupleCoreWeight_nonneg _)
    (summable_critical_tupleCoreWeight hr) (ε/2^r) (by positivity)
  refine ⟨D,fun X => ?_⟩
  by_cases hX : X = 0
  · simpa [hX,densityRatio] using hε
  have hBound := density_tail_le hr (Nat.pos_of_ne_zero hX) D
  apply hBound.trans_lt
  have hDisj : Disjoint D (tailBox D X) := Finset.disjoint_left.mpr
    (fun _ hd ht => (Finset.mem_filter.mp ht).2 hd)
  have h := hD _ hDisj
  have h' := mul_lt_mul_of_pos_left h hPow
  simpa [mul_div_cancel₀ _ hPow.ne',mul_comm] using h'

end Erdos940GeneralCores


namespace Erdos940GeneralCores

open Finset Filter
open scoped Topology

private def diagonalValues {r : ℕ} (d : Fin r → Core r) : Set ℕ :=
  {n | ∃ x : Fin r → ℕ, n = diagonalValue d x}

private theorem partialDensity_nonneg (S : Set ℕ) (X : ℕ) :
    0 ≤ S.partialDensity Set.univ X := by rw [densityRatio]; positivity

private theorem partialDensity_mono {S T : Set ℕ} (h : S ⊆ T) (X : ℕ) :
    S.partialDensity Set.univ X ≤ T.partialDensity Set.univ X := by
  rw [densityRatio,densityRatio]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
    ((Set.finite_Iio _).inter_of_right _)

private theorem partialDensity_union_le (S T : Set ℕ) (X : ℕ) :
    (S ∪ T).partialDensity Set.univ X ≤
      S.partialDensity Set.univ X+T.partialDensity Set.univ X := by
  rw [densityRatio,densityRatio,densityRatio, ← add_div, Set.union_inter_distrib_right]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_union_le (S ∩ Set.Iio X) (T ∩ Set.Iio X)

private theorem hasDensity_zero_union {S T : Set ℕ} (hS : S.HasDensity 0)
    (hT : T.HasDensity 0) : (S ∪ T).HasDensity 0 := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun X => S.partialDensity Set.univ X+T.partialDensity Set.univ X) atTop (𝓝 0)
      from by simpa using hS.add hT)
  · exact partialDensity_nonneg _
  · exact partialDensity_union_le _ _

private theorem finiteValues_hasDensity_zero {r : ℕ} (D : Finset (Fin r → Core r))
    (h : ∀ d : Fin r → Core r, (diagonalValues d).HasDensity 0) : (finiteValues D).HasDensity 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa [finiteValues] using Set.hasDensity_zero_of_finite Set.finite_empty
  | @insert d D hd ih =>
    have he : finiteValues (insert d D) = diagonalValues d ∪ finiteValues D := by
      ext n
      simp only [finiteValues,diagonalValues,Set.mem_ofPred_eq,Set.mem_union,Finset.mem_insert]
      constructor
      · rintro ⟨a,rfl | ha,x,hx⟩
        · exact Or.inl ⟨x,hx⟩
        · exact Or.inr ⟨a,ha,x,hx⟩
      · rintro (⟨x,hx⟩ | ⟨a,ha,x,hx⟩)
        · exact ⟨d,Or.inl rfl,x,hx⟩
        · exact ⟨a,Or.inr ha,x,hx⟩
    rw [he]
    exact hasDensity_zero_union (h d) ih

/-- For a fixed exponent, the powerful sumset has density zero precisely
when every canonical coefficient tuple gives a density-zero value set. -/
theorem density_zero_iff_canonical_diagonal {r : ℕ} (hr : 0 < r) :
    {n | Represented r n}.HasDensity 0 ↔ ∀ d : Fin r → Core r,
      (diagonalValues d).HasDensity 0 := by
  constructor
  · intro h d
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    · exact partialDensity_nonneg _
    · exact partialDensity_mono (fun n hn =>
        (represented_iff_diagonal hr).mpr ⟨d,hn⟩)
  · intro h
    rw [Set.HasDensity]
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall (fun X => ha.trans_le (partialDensity_nonneg _ X))
    · intro b hb
      obtain ⟨D,hD⟩ := exists_uniform_finite_approximation hr (b/2) (by positivity)
      have hf := finiteValues_hasDensity_zero D h
      have hNear := (tendsto_order.1 hf).2 (b/2) (by positivity)
      filter_upwards [hNear] with X hX
      let S : Set ℕ := {n | Represented r n}
      have hSub : S ⊆ finiteValues D ∪ (S \ finiteValues D) := by
        intro n hn
        by_cases he : n ∈ finiteValues D
        · exact Or.inl he
        · exact Or.inr ⟨hn,he⟩
      have hU := (partialDensity_mono hSub X).trans (partialDensity_union_le _ _ X)
      linarith [hD X]

end Erdos940GeneralCores


namespace Erdos940GeneralCores

open Finset Filter
open scoped Topology

private theorem hasDensity_zero_dilation {S : Set ℕ} (hS : S.HasDensity 0)
    {c : ℕ} (hc : 0 < c) : ((fun n => c*n) '' S).HasDensity 0 := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
  · exact partialDensity_nonneg _
  · intro X
    dsimp only
    rw [densityRatio,densityRatio]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hSub : ((fun n => c*n) '' S) ∩ Set.Iio X ⊆
        (fun n => c*n) '' (S ∩ Set.Iio X) := by
      rintro _ ⟨⟨n,hn,rfl⟩,hLt⟩
      have hLe : n ≤ c*n := by
        simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ c from hc)
      exact ⟨n,⟨hn,lt_of_le_of_lt hLe hLt⟩,rfl⟩
    have hf := (Set.finite_Iio X).inter_of_right S
    exact_mod_cast (Set.ncard_le_ncard hSub (hf.image _)).trans (Set.ncard_image_le hf)

private theorem constant_diagonal_density_zero {r : ℕ} {d : Fin r → Core r} {c : ℕ}
    (hc : 0 < c) (hd : ∀ i, (d i).val = c)
    (h : {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, (x i)^r}.HasDensity 0) :
    (diagonalValues d).HasDensity 0 := by
  have hEq : diagonalValues d = (fun n => c*n) '' {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, (x i)^r} := by
    have hVal (x : Fin r → ℕ) : diagonalValue d x = c*(∑ i, (x i)^r) := by
      rw [diagonalValue,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [hd i])
    ext n
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨∑ i, (x i)^r,⟨x,rfl⟩,(hVal x).symm⟩
    · rintro ⟨m,⟨x,rfl⟩,hm⟩
      exact ⟨x,hm.symm.trans (hVal x).symm⟩
  rw [hEq]
  exact hasDensity_zero_dilation h hc

end Erdos940GeneralCores

namespace OMA.R_Erdos940_erdos_940_R1

open Finset Erdos940GeneralCores

/-- Density zero for sums of pure powers, with the number of summands
equal to the exponent. Zero powers allow fewer summands. -/
def H1 : Prop :=
  ∀ r ≥ 3, {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, (x i)^r}.HasDensity 0

/-- Density zero for each fixed nonconstant canonical coefficient tuple. -/
def H2 : Prop :=
  ∀ r ≥ 3, ∀ a : Fin r → ℕ,
    (∀ i, 0 < a i ∧ ∀ p, (a i).factorization p = 0 ∨
       r < (a i).factorization p ∧ (a i).factorization p < 2*r) →
    (∃ i j, a i ≠ a j) →
    {n : ℕ | ∃ x : Fin r → ℕ, n = ∑ i, a i*(x i)^r}.HasDensity 0

theorem main : H1 → H2 → type_of% @Erdos940.erdos_940 := by
  intro h1 h2 r hr
  have hr' : 0 < r := by omega
  apply (density_zero_iff_canonical_diagonal hr').mpr
  intro d
  by_cases h : ∃ i j, (d i).val ≠ (d j).val
  · exact h2 r hr (fun i => (d i).val) (fun i => (d i).property) h
  · let i₀ : Fin r := ⟨0,hr'⟩
    apply constant_diagonal_density_zero (d i₀).property.1 _ (h1 r hr)
    intro i
    exact not_not.mp (fun hne => h ⟨i,i₀,hne⟩)

end OMA.R_Erdos940_erdos_940_R1
