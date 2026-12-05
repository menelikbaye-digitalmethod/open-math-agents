import OMAStatements.S_oeis_a246073

/-!
STATUS: NEW

The cycle count for two disjoint n-cycles gives a universal lower bound for
Heinz’s permutation sequence. At prime indices, count the residual permutations
whose marked points are fixed or lie in a single prime cycle. Wallis’ formula
gives the exact lower limit 2/√π conjecturally located by Kotešovec.
Source: https://oeis.org/A246073
-/

namespace Heinz
open Equiv.Perm Finset
abbrev P (n : ℕ) := Equiv.Perm (Fin (2*n))
def doubleCount (n : ℕ) : ℕ := (univ.filter fun f : P n => f.cycleType = {n,n}).card

theorem double_card (n : ℕ) (hn : 2 ≤ n) :
    doubleCount n * (2 * n^2) = (2*n).factorial := by
  classical
  have h := card_of_cycleType_mul_eq (Fin (2*n)) {n,n}
  simpa [doubleCount, show n+n=2*n by omega, hn, pow_two, Nat.mul_comm,
    Nat.mul_left_comm, Nat.mul_assoc] using h

theorem lower (n : ℕ) (_hn : 2 ≤ n) : doubleCount n ≤ OMA.S_oeis_a246073.a n := by
  apply card_le_card
  intro f hf
  have hh := (mem_filter.mp hf).2
  have ho : orderOf f = n := by simp [← lcm_cycleType, hh]
  have hp : f^n = 1 := (orderOf_dvd_iff_pow_eq_one).mp (dvd_of_eq ho)
  exact mem_filter.mpr ⟨mem_univ _, fun i _ => by simp [hp]⟩
end Heinz

namespace Heinz
open Finset Equiv.Perm
variable {p : ℕ}

def unmarked (p : ℕ) : Finset (Fin (2*p)) := univ.filter fun x => p ≤ x.val

private theorem marked_cycle {f : P p} {x : Fin (2*p)} (hp : p.Prime)
    (hx : f x ≠ x) (hh : (f^p) x = x) : (f.cycleOf x).support.card = p := by
  have hx' : x ∈ (f.cycleOf x).support := by simp [mem_support, hx]
  have hd := ((f.isCycleOn_support_cycleOf x).pow_apply_eq hx').mp hh
  exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left
    (by have := (isCycle_cycleOf f hx).two_le_card_support; omega)

private theorem double_of_factors {f c d : P p} (hc : c ∈ f.cycleFactorsFinset)
    (hd : d ∈ f.cycleFactorsFinset) (hcd : c ≠ d)
    (sc : c.support.card = p) (sd : d.support.card = p) : f.cycleType = {p,p} := by
  have dis := f.cycleFactorsFinset_pairwise_disjoint hc hd hcd
  have ds := dis.disjoint_support
  have cov : c.support ∪ d.support = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint ds, sc, sd, Fintype.card_fin]; omega
  have fc := mem_cycleFactorsFinset_iff.mp hc
  have fd := mem_cycleFactorsFinset_iff.mp hd
  have hprod : c*d = f := by
    ext x
    have hx : x ∈ c.support ∪ d.support := cov ▸ mem_univ x
    rcases mem_union.mp hx with h | h
    · rw [mul_apply, notMem_support.mp (disjoint_left.mp ds h), fc.2 x h]
    · have dz : d x ∈ d.support := apply_mem_support.mpr h
      rw [mul_apply, notMem_support.mp (disjoint_right.mp ds dz), fd.2 x h]
  rw [← hprod, dis.cycleType_mul, fc.1.cycleType, fd.1.cycleType, sc, sd]
  rfl

theorem classify {f : P p} (hp : p.Prime)
    (good : ∀ x : Fin (2*p), x.val < p → (f^p) x = x) :
    f.cycleType = {p,p} ∨ f.support ⊆ unmarked p ∨
    ∃ c r : P p, f = r*c ∧ c.support.card = p ∧ r.support ⊆ unmarked p \ c.support := by
  classical
  by_cases dub : f.cycleType = {p,p}
  · exact Or.inl dub
  right
  by_cases all : f.support ⊆ unmarked p
  · exact Or.inl all
  right
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp all
  have hxm : x.val < p := by simpa [unmarked] using hx'
  let c := f.cycleOf x
  have hc : c ∈ f.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr hx
  have sc : c.support.card = p := marked_cycle hp (mem_support.mp hx) (good x hxm)
  let r := f*c⁻¹
  have dis : r.Disjoint c := disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  refine ⟨c,r,by simp [r],sc,?_⟩
  intro y hy
  have hyc := disjoint_left.mp dis.disjoint_support hy
  refine mem_sdiff.mpr ⟨?_,hyc⟩
  by_contra hyu
  have hym : y.val < p := by simpa [unmarked] using hyu
  have hyf : y ∈ f.support := by
    have hcy := notMem_support.mp hyc
    have hci : c⁻¹ y = y := c.injective (by simpa using hcy.symm)
    simpa [r,mem_support,mul_apply,hci] using hy
  let d := f.cycleOf y
  have hd : d ∈ f.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr hyf
  have hcd : c ≠ d := by
    intro eq
    apply hyc
    simpa [eq,d,mem_support] using (mem_support.mp hyf)
  exact dub (double_of_factors hc hd hcd sc (marked_cycle hp (mem_support.mp hyf) (good y hym)))

end Heinz

namespace Heinz
open Finset Equiv.Perm
open scoped Pointwise
private theorem card_unmarked {p : ℕ} (hp : 0 < p) : (unmarked p).card = p := by
  let q : Fin (2*p) := ⟨p,by omega⟩
  have eq : unmarked p = Ici q := by ext x; simp [unmarked,q]; rfl
  rw [eq, Fin.card_Ici]
  change 2*p-p = p
  omega

private def cell (p : ℕ) (u m t : Finset (Fin (2*p))) : Finset (P p) :=
  if (m ∪ t).card = p then permsOfFinset (u \ t) * permsOfFinset (m∪t) else ∅

private theorem cell_card {p : ℕ} (u m t : Finset (Fin (2*p))) (hu : u.card = p) (ht : t ⊆ u) :
    (cell p u m t).card ≤ (p-t.card).factorial * p.factorial := by
  unfold cell
  split_ifs with h
  · simpa [card_perms_of_finset, h, card_sdiff_of_subset ht, hu] using
      (card_mul_le (s := permsOfFinset (u \ t)) (t := permsOfFinset (m ∪ t)))
  · simp

private theorem choices {p : ℕ} (u m : Finset (Fin (2*p))) (hu : u.card = p) :
    (u.powerset.biUnion (cell p u m)).card ≤ (p+1)*p.factorial^2 := by
  classical
  calc
    _ ≤ ∑ t ∈ u.powerset, (cell p u m t).card := card_biUnion_le
    _ ≤ ∑ t ∈ u.powerset, (fun j => (p-j).factorial*p.factorial) t.card :=
      sum_le_sum fun t ht => cell_card u m t hu (mem_powerset.mp ht)
    _ = ∑ j ∈ range (p+1), p.choose j * ((p-j).factorial*p.factorial) := by
      simpa [hu, nsmul_eq_mul] using (sum_powerset_apply_card (x := u) (fun j => (p-j).factorial*p.factorial))
    _ ≤ ∑ _j ∈ range (p+1), p.factorial^2 := by
      apply sum_le_sum
      intro j hj
      have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ p by simpa using hj)
      have h' : p.choose j * (p-j).factorial ≤ p.factorial := by
        calc
          _ ≤ p.choose j * j.factorial * (p-j).factorial := by
            gcongr; exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
          _ = _ := h
      rw [← Nat.mul_assoc, pow_two]
      gcongr
    _ = _ := by simp

theorem upper (p : ℕ) (hp : p.Prime) : OMA.S_oeis_a246073.a p ≤
    doubleCount p + p.factorial + (p+1) * 2^p * p.factorial^2 := by
  classical
  let u := unmarked p
  let d := univ.filter fun f : P p => f.cycleType = {p,p}
  let blocks := uᶜ.powerset.biUnion fun m => u.powerset.biUnion (cell p u m)
  have hu : u.card = p := card_unmarked hp.pos
  have huv : uᶜ.card = p := by rw [card_compl,hu,Fintype.card_fin]; omega
  have hb : blocks.card ≤ 2^p * ((p+1)*p.factorial^2) := by
    simpa [blocks,card_powerset,huv] using
      (card_biUnion_le_card_mul uᶜ.powerset (fun m => u.powerset.biUnion (cell p u m))
       ((p+1)*p.factorial^2) (fun m _ => choices u m hu))
  have inside : (univ.filter fun f : P p => ∀ x : Fin (2*p), x.val < p → (f^p) x = x) ⊆
      d ∪ permsOfFinset u ∪ blocks := by
    intro f hf
    rcases classify hp (mem_filter.mp hf).2 with hd | hf | ⟨c,r,hr,hc,hfix⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hd⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_perms_of_finset_iff.mpr
        fun hx => hf (mem_support.mpr hx)))
    · apply mem_union_right
      let m := c.support \ u
      let t := c.support ∩ u
      have eq : m ∪ t = c.support := by ext x; simp [m,t]; tauto
      apply mem_biUnion.mpr
      refine ⟨m, mem_powerset.mpr (by intro x hx; exact mem_compl.mpr (mem_sdiff.mp hx).2), ?_⟩
      apply mem_biUnion.mpr
      refine ⟨t, mem_powerset.mpr inter_subset_right, ?_⟩
      rw [cell, eq, if_pos hc, hr]
      exact mul_mem_mul (mem_perms_of_finset_iff.mpr fun hx => by
        obtain ⟨hx1,hx2⟩ := mem_sdiff.mp (hfix (mem_support.mpr hx))
        exact mem_sdiff.mpr ⟨hx1,fun hh => hx2 (mem_inter.mp hh).1⟩)
        (mem_perms_of_finset_iff.mpr fun hx => mem_support.mpr hx)
  calc
    _ ≤ (d ∪ permsOfFinset u ∪ blocks).card := card_le_card inside
    _ ≤ (d.card + (permsOfFinset u).card) + blocks.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ _ := by
      rw [card_perms_of_finset, hu]
      change doubleCount p + p.factorial + blocks.card ≤ _
      grw [hb]
      exact le_of_eq (by ring)
end Heinz

open Filter Topology Real OMA.S_oeis_a246073
namespace Heinz

private noncomputable def leading (n : ℕ) : ℝ :=
  2 * Real.sqrt n * (2*n).factorial / ((4:ℝ)^n*(n.factorial:ℝ)^2)
private noncomputable def scale (n : ℕ) : ℝ :=
  (n.factorial:ℝ)^2 * (4:ℝ)^n / (4*(n:ℝ)^2*Real.sqrt n)

private theorem leading_limit : Tendsto leading atTop (𝓝 (2/Real.sqrt π)) := by
  have h := (tendsto_add_mul_div_add_mul_atTop_nhds (0:ℝ) 1 4 (d:=2) (by norm_num)).div
    Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)
  have hsq : Tendsto (fun n : ℕ => (leading n)^2) atTop (𝓝 ((2/Real.sqrt π)^2)) := by
    convert h using 1
    · ext n
      simp only [Pi.div_apply, zero_add]
      rw [Real.Wallis.W_eq_factorial_ratio]
      unfold leading
      have hpow : (2:ℝ)^(4*n)=((4:ℝ)^n)^2 := by
        rw [show 4*n=2*(n*2) by ring,pow_mul,pow_mul]
        norm_num
      rw [hpow]
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring
    · congr 1
      field_simp
      nlinarith [Real.sq_sqrt Real.pi_pos.le]
  convert hsq.sqrt using 1
  · ext n
    rw [Real.sqrt_sq (by unfold leading; positivity)]
  · rw [Real.sqrt_sq (by positivity)]

private theorem ratio_scale (n : ℕ) (hn : 2≤n) : ratio n=(a n:ℝ)/scale n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold ratio scale
  simp only [Nat.succ_sub_one,Nat.factorial_succ,pow_succ (4:ℝ),Nat.cast_mul,Nat.cast_succ]
  field_simp

private theorem leading_scale (D : ℕ → ℕ) (n : ℕ) (hn : 2≤n)
    (hc : D n*(2*n^2)=(2*n).factorial) : (D n : ℝ)/scale n=leading n := by
  have h : (D n:ℝ)*(2*(n:ℝ)^2)=((2*n).factorial:ℝ) := by exact_mod_cast hc
  rw [leading, ← h,scale]
  field_simp
  ring

private theorem error_bound (n : ℕ) (hn : 2≤n) :
    ((n.factorial:ℝ)+(n+1)*(2:ℝ)^n*(n.factorial:ℝ)^2)/scale n ≤
      12*(n:ℝ)^4/(2:ℝ)^n := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hf : (1:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hs : Real.sqrt (n:ℝ) ≤ (n:ℝ) := by
    have := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
    nlinarith [Real.sqrt_nonneg (n:ℝ),sq_nonneg ((n:ℝ)-1)]
  have ht : (1:ℝ)≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hfac : (n.factorial:ℝ) ≤ (2:ℝ)^n*(n.factorial:ℝ)^2 :=
    calc _ ≤ (n.factorial:ℝ)^2 := by nlinarith [mul_nonneg (show (0:ℝ)≤n.factorial by positivity) (sub_nonneg.mpr hf)]
         _ ≤ _ := le_mul_of_one_le_left (by positivity) ht
  have hcoef : (n.factorial:ℝ)+(n+1)*(2:ℝ)^n*(n.factorial:ℝ)^2 ≤
      (3*(n:ℝ)) * ((2:ℝ)^n*(n.factorial:ℝ)^2) := by
    nlinarith only [hfac,mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith)
      (show 0 ≤ (2:ℝ)^n*(n.factorial:ℝ)^2 by positivity)]
  apply le_trans (div_le_div_of_nonneg_right hcoef (show 0 ≤ scale n by unfold scale; positivity))
  unfold scale
  rw [show (4:ℝ)^n=((2:ℝ)^n)^2 by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num]
  have hnpos : (0:ℝ)<n := by linarith
  field_simp
  nlinarith only [hs,mul_le_mul_of_nonneg_right hs (show 0≤12*(n:ℝ)^3 by positivity)]

theorem conclude (D : ℕ → ℕ)
    (hc : ∀ n, 2≤n → D n*(2*n^2)=(2*n).factorial)
    (hl : ∀ n, 2≤n → D n≤a n)
    (hu : ∀ p, Nat.Prime p → a p≤D p+p.factorial+(p+1)*2^p*p.factorial^2) :
    ∃ L : ℝ, 1.128 ≤ L ∧ L < 1.129 ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, L - ε < ratio n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n in Filter.atTop, ratio n < L + ε) := by
  have hpi := Real.sq_sqrt Real.pi_pos.le
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  refine ⟨2/Real.sqrt π, ?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hp).mpr
    nlinarith [Real.pi_lt_d4,sq_nonneg (Real.sqrt π - 2/1.128)]
  · apply (div_lt_iff₀ hp).mpr
    by_contra! h
    nlinarith [Real.pi_gt_d4,mul_nonneg (sub_nonneg.mpr h) (show 0≤2+1.129*Real.sqrt π by positivity)]
  · intro ε hε
    filter_upwards [eventually_ge_atTop 2, leading_limit.eventually_const_lt (show 2/Real.sqrt π-ε<2/Real.sqrt π by linarith)] with n hn h
    rw [ratio_scale n hn]
    apply h.trans_le
    rw [← leading_scale D n hn (hc n hn)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl n hn) (by unfold scale; positivity)
  · intro ε hε
    have herr := (tendsto_pow_const_div_const_pow_of_one_lt 4 (r:=(2:ℝ)) (by norm_num)).const_mul 12
    have hadd := leading_limit.add herr
    simp only [mul_zero,add_zero] at hadd
    have h := hadd.eventually_lt_const (show 2/Real.sqrt π < 2/Real.sqrt π+ε by linarith)
    have primes : ∃ᶠ n : ℕ in atTop, n.Prime := frequently_atTop.2 Nat.exists_infinite_primes
    apply (primes.and_eventually h).mono
    intro n h
    obtain ⟨hp,h⟩ := h
    have hn := hp.two_le
    rw [ratio_scale n hn]
    apply lt_of_le_of_lt _ h
    change _ ≤ leading n + 12*((n:ℝ)^4/(2:ℝ)^n)
    have hdiv := div_le_div_of_nonneg_right (show (a n:ℝ) ≤ (D n:ℝ)+(n.factorial:ℝ)+
      ((n:ℝ)+1)*(2:ℝ)^n*(n.factorial:ℝ)^2 by exact_mod_cast hu n hp) (show 0 ≤ scale n by unfold scale; positivity)
    rw [add_assoc,add_div,leading_scale D n hn (hc n hn)] at hdiv
    have he := error_bound n hn
    rw [← mul_div_assoc]
    exact hdiv.trans (add_le_add_right he _)

end Heinz

theorem OMA.solution : type_of% @OMA.S_oeis_a246073.main :=
  Heinz.conclude Heinz.doubleCount Heinz.double_card Heinz.lower Heinz.upper
