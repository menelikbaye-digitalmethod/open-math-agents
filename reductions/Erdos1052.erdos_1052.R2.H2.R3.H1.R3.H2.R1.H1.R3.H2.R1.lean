import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R3
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasLehmer

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R3_H2_R1
open scoped Classical BigOperators

open Finset

private theorem core_incidence_of_balance {a c u : ℕ} {S : Finset ℕ}
    (hodd : Odd c) (hS : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (hbal : u*(∏ p ∈ S, (1+p)) = (2^(a+1)*c)*(∏ p ∈ S,p)) :
    ∀ r ∈ c.primeFactors,
      (S.filter (fun p => r ∣ 1+p)).card ≤ c.factorization r := by
  intro r hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrc : r ∣ c := Nat.dvd_of_mem_primeFactors hr
  have hc : c ≠ 0 := by obtain ⟨k,hk⟩ := hodd; omega
  have hr2 : ¬r ∣ 2 := by
    intro h
    have he : r = 2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h
    obtain ⟨k,hk⟩ := hodd
    obtain ⟨j,hj⟩ : 2 ∣ c := he ▸ hrc
    omega
  have hprod : (∏ p ∈ S,p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hterms : (∏ p ∈ S, (1+p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by omega)
  have hrd : ¬ r ∣ ∏ p ∈ S, p := by
    intro h
    obtain ⟨p, hp, hd⟩ := ((Prime.dvd_finsetProd_iff hrp.prime _).mp h)
    have he : r = p := (Nat.prime_dvd_prime_iff_eq hrp (hS p hp).1).mp hd
    apply (hS p hp).2
    rw [← he]
    exact dvd_mul_of_dvd_right hrc _
  have hrd2 : ¬r ∣ 2^(a+1) := fun h => hr2 (hrp.dvd_of_dvd_pow h)
  have hval : ((2^(a+1)*c)*(∏ p ∈ S,p)).factorization r = c.factorization r := by
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) hc) hprod,
      Finsupp.add_apply, Nat.factorization_mul (pow_ne_zero _ (by decide)) hc,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hrd,
      Nat.factorization_eq_zero_of_not_dvd hrd2, add_zero, zero_add]
  have hd : (∏ p ∈ S, (1+p)) ∣ (2^(a+1)*c)*(∏ p ∈ S,p) := by
    rw [← hbal]
    exact dvd_mul_left _ _
  have hv := (Nat.factorization_le_iff_dvd hterms
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) hc) hprod)).2 hd r
  rw [hval, Nat.factorization_prod_apply (by omega : ∀ p ∈ S, 1+p ≠ 0)] at hv
  apply le_trans _ hv
  rw [Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun p hp => ?_).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  exact (hrp.pow_dvd_iff_le_factorization (by omega)).1 (by simpa using (Finset.mem_filter.mp hp).2)

private theorem core_contact_bound {a c u : ℕ} {S : Finset ℕ}
    (hodd : Odd c) (hS : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (hbal : u*(∏ p ∈ S, (1+p)) = (2^(a+1)*c)*(∏ p ∈ S,p)) :
    (S.filter (fun p => ¬(1+p).Coprime c)).card ≤
      ∑ r ∈ c.primeFactors, c.factorization r := by
  classical
  let T := c.primeFactors.biUnion (fun r => S.filter (fun p => r ∣ 1+p))
  have hsub : S.filter (fun p => ¬(1+p).Coprime c) ⊆ T := by
    intro p hp
    obtain ⟨hpS,hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨r,hr,hrp,hrc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hpc
    have hc : c ≠ 0 := by obtain ⟨k,hk⟩ := hodd; omega
    exact Finset.mem_biUnion.mpr ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrc, hc⟩,
      Finset.mem_filter.mpr ⟨hpS, hrp⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum (core_incidence_of_balance hodd hS hbal)))


private theorem leaf_coprime_core_is_mersenne {a c u p : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime)
    (hbal : u*(∏ q ∈ S, (1+q)) = (2^(a+1)*c)*(∏ q ∈ S,q))
    (hp : p ∈ S) (hleaf : ∀ q ∈ S, ¬q ∣ 1+p)
    (hcore : (1+p).Coprime c) :
    ∃ k ≤ a+1, 1+p = 2^k := by
  have hcop : (1+p).Coprime (∏ q ∈ S,q) :=
    Nat.Coprime.prod_right (fun q hq => ((hS q hq).coprime_iff_not_dvd.2 (hleaf q hq)).symm)
  have hd : 1+p ∣ (2^(a+1)*c)*(∏ q ∈ S,q) := by
    rw [← hbal]
    apply dvd_mul_of_dvd_right
    exact Finset.dvd_prod_of_mem (fun q => 1+q) hp
  have ht := hcore.dvd_of_dvd_mul_right (hcop.dvd_of_dvd_mul_right hd)
  exact (Nat.dvd_prime_pow Nat.prime_two).1 ht


private theorem supplier_unique_under_balance {a c u : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ 2^a*c)
    (hbal : u*(∏ p ∈ S, (1+p)) = (2^(a+1)*c)*(∏ p ∈ S,p))
    {q x y : ℕ} (hq : q ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (h1 : q ∣ 1+x) (h2 : q ∣ 1+y) : x = y := by
  by_contra hne
  have hsub : ({x,y} : Finset ℕ) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [Finset.mem_singleton.mp hz]; exact hy
  have hp : (1+x)*(1+y) ∣ ∏ z ∈ S, (1+z) := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun z => 1+z) hsub
    rwa [Finset.prod_pair hne] at h
  have hsq : q*q ∣ (2^(a+1)*c)*(∏ p ∈ S,p) := by
    rw [← hbal]
    exact ((mul_dvd_mul h1 h2).trans hp).mul_left _
  rw [← Finset.mul_prod_erase S (fun p => p) hq, mul_left_comm] at hsq
  have hd : q ∣ (2^(a+1)*c)*(∏ p ∈ S.erase q,p) :=
    Nat.dvd_of_mul_dvd_mul_left (hS q hq).1.pos hsq
  have hqp := (hS q hq).1
  rcases hqp.dvd_mul.mp hd with h | h
  · rcases hqp.dvd_mul.mp h with h | h
    · have h2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h)
      have h3 := (hS q hq).2.1
      omega
    · exact (hS q hq).2.2 (dvd_mul_of_dvd_right h _)
  · obtain ⟨p,hp,hqd⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp h
    have he := (Nat.prime_dvd_prime_iff_eq hqp
      (hS p (Finset.mem_of_mem_erase hp)).1).mp hqd
    exact Finset.ne_of_mem_erase hp he.symm


open Relation
open scoped Classical

private theorem paths_preserve_descent {E : ℕ → ℕ → Prop}
    (hd : ∀ {p q}, E p q → q < p) {x y : ℕ} (h : ReflTransGen E x y) :
    y ≤ x := by
  induction h with
  | refl => rfl
  | tail h hx ih => exact (hd hx).le.trans ih

private theorem equal_branches_of_common_endpoint {E : ℕ → ℕ → Prop}
    (hd : ∀ {p q}, E p q → q < p)
    (hu : ∀ {p q r}, E p r → E q r → p=q)
    (z p x y : ℕ) (hx : E p x) (hy : E p y)
    (hxz : ReflTransGen E x z) (hyz : ReflTransGen E y z) : x=y := by
  suffices go : ∀ d z x y : ℕ, p-z=d → E p x → E p y →
      ReflTransGen E x z → ReflTransGen E y z → x=y from
    go (p-z) z x y rfl hx hy hxz hyz
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro z x y hdist hx hy hxz hyz
    rcases hxz.cases_tail with hzx | ⟨t, hxt, htz⟩
    · rcases hyz.cases_tail with hzy | ⟨u, hyu, huz⟩
      · omega
      · have h : p=u := hu (hzx.symm ▸ hx) huz
        have hy' := paths_preserve_descent hd hyu
        have hyp := hd hy
        omega
    · rcases hyz.cases_tail with hzy | ⟨u, hyu, huz⟩
      · have h : p=t := hu (hzy.symm ▸ hy) htz
        have hx' := paths_preserve_descent hd hxt
        have hxp := hd hx
        omega
      · have he : t=u := hu htz huz
        have hzt : z < t := hd htz
        have htp : t ≤ p := (paths_preserve_descent hd hxt).trans (hd hx).le
        have htt : p-t < d := by omega
        exact ih (p-t) htt t x y rfl hx hy hxt (he.symm ▸ hyu)

private theorem every_vertex_reaches_leaf {S : Finset ℕ} {E : ℕ → ℕ → Prop}
    (hd : ∀ {p q}, E p q → q < p)
    (x : ℕ) (hx : x ∈ S) :
    ∃ y ∈ S, ReflTransGen E x y ∧ ∀ z ∈ S, ¬ E y z := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hn : ∃ z ∈ S, E x z
    · obtain ⟨z,hz,he⟩ := hn
      obtain ⟨y,hy,hyz,hl⟩ := ih z (hd he) hz
      exact ⟨y,hy,(ReflTransGen.single he).trans hyz,hl⟩
    · exact ⟨x,hx,.refl,by simpa only [not_exists, not_and] using hn⟩

private theorem outdegree_le_reachable_leaves {S : Finset ℕ} (E : ℕ → ℕ → Prop)
    [DecidableRel E] (hd : ∀ {p q}, E p q → q < p)
    (hu : ∀ {p q r}, E p r → E q r → p=q)
    (z : ℕ) :
    (S.filter (E z)).card ≤
      (S.filter (fun x => ReflTransGen E z x ∧ ∀ q ∈ S, ¬E x q)).card := by
  classical
  let X := S.filter (E z)
  have hx (p : X) := every_vertex_reaches_leaf hd p.val (Finset.mem_filter.mp p.property).1
  choose f hfm hpath hleaf using hx
  have hi : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply equal_branches_of_common_endpoint hd hu (f p) z p.val q.val
      (Finset.mem_filter.mp p.property).2 (Finset.mem_filter.mp q.property).2
      (hpath p)
    rw [hpq]
    exact hpath q
  have hsub : X.attach.image f ⊆ S.filter (fun x => ReflTransGen E z x ∧ ∀ q ∈ S, ¬E x q) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr ⟨hfm x,
      (ReflTransGen.single (Finset.mem_filter.mp x.property).2).trans (hpath x), hleaf x⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi, Finset.card_attach] at h
  exact h


open Relation

private def child (S : Finset ℕ) (p q : ℕ) : Prop :=
  q ∈ S ∧ q < p ∧ q ∣ 1+p

private def edge (S : Finset ℕ) (p q : ℕ) : Prop := p ∈ S ∧ child S p q

private def valid (c a : ℕ) (S : Finset ℕ) : Prop :=
  let b := 2^a*c
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Icc 3 u ∧
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) ∧
    (S.filter (fun p => p%4=3)).card + S.card ≤ a+1

private noncomputable def mersenneLeaves (S : Finset ℕ) (r residue : ℕ) : Finset ℕ :=
  S.filter (fun q => ReflTransGen (child S) r q ∧
    (∀ s ∈ S, ¬s ∣ 1+q) ∧ ∃ k : ℕ, 1+q=2^k ∧ k%4=residue)

private theorem odd_supplier_lt {p q : ℕ}
    (hp : p.Prime) (hqp : q.Prime) (h₁ : 3 ≤ p) (h₂ : 3 ≤ q)
    (h : q ∣ 1+p) : q < p := by
  obtain ⟨k,hk⟩ := h
  have hkp : 2 ≤ k := by
    by_contra! hsmall
    interval_cases k
    · simp at hk
    · obtain ⟨v,hv⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨w,hw⟩ := hqp.odd_of_ne_two (by omega)
      simp only [mul_one] at hk
      omega
  have hh := Nat.mul_le_mul_left q hkp
  rw [← hk] at hh
  omega

/-- For a fixed core, bound Mersenne leaves whose prime exponents are one modulo four. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, valid c a S →
    ∀ r ∈ S, r ∣ 2^a+1 → (mersenneLeaves S r 1).card ≤ D

/-- The analogous terminal count for prime exponents three modulo four. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, valid c a S →
    ∀ r ∈ S, r ∣ 2^a+1 → (mersenneLeaves S r 3).card ≤ D

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R3.H2 := by
  classical
  intro h1 h2 c hc hc'
  obtain ⟨D₁,hD1⟩ := h1 c hc hc'
  obtain ⟨D₃,hD3⟩ := h2 c hc hc'
  let B := ∑ r ∈ c.primeFactors, c.factorization r
  refine ⟨(B+1)+D₁+D₃, ?_⟩
  intro a S b u ha hsc hsub hS hbal hledger reaches r hr hdr p hp hreach
  have hv : valid c a S := ⟨ha,hsc,hsub,hS,hbal,hledger⟩
  have hbal' : u*(∏ q ∈ S, (1+q)) = (2^(a+1)*c)*(∏ q ∈ S,q) := by
    rw [hbal, pow_succ]
    dsimp [b]
    ring
  have hS' (q : ℕ) (hq : q ∈ S) : q.Prime ∧ 3 ≤ q ∧ ¬q ∣ 2^a*c :=
    ⟨(hS q hq).1, (mem_Icc.mp (hsub hq)).1, (hS q hq).2⟩
  have hd {x y : ℕ} (h : edge S x y) : y<x := h.2.2.1
  have hu {x y q : ℕ} (h : edge S x q) (h' : edge S y q) : x=y :=
    supplier_unique_under_balance hS' hbal' h.2.1 h.1 h'.1 h.2.2.2 h'.2.2.2
  have hE {q : ℕ} (hq : q∈S) (hqd : q∣1+p) : edge S p q :=
    ⟨hp,hq,odd_supplier_lt (hS' p hp).1 (hS' q hq).1
      (hS' p hp).2.1 (hS' q hq).2.1 hqd,hqd⟩
  let T := S.filter (fun q => ReflTransGen (edge S) p q ∧ ∀ s ∈ S, ¬edge S q s)
  have hout : (S.filter (fun q => q∣1+p)).card ≤ T.card := by
    apply le_trans (card_le_card ?_) (outdegree_le_reachable_leaves (edge S) hd hu p)
    intro q hq
    obtain ⟨hq,hqd⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq, hE hq hqd⟩
  let C := S.filter (fun q => ¬(1+q).Coprime c)
  have hcap : C.card ≤ B := core_contact_bound hc hS hbal'
  have hT : T ⊆ ((C ∪ {3}) ∪ mersenneLeaves S r 1) ∪ mersenneLeaves S r 3 := by
    intro q hq
    obtain ⟨hqS,hqpath,hqleaf⟩ := mem_filter.mp hq
    by_cases hcop : (1+q).Coprime c
    swap
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hqS,hcop⟩)))
    have hqleaf' (s : ℕ) (hs : s∈S) : ¬s ∣ 1+q := by
      intro hsd
      exact hqleaf s hs ⟨hqS, hs, odd_supplier_lt (hS' q hqS).1
        (hS' s hs).1 (hS' q hqS).2.1 (hS' s hs).2.1 hsd, hsd⟩
    have hfull : ReflTransGen (child S) r q :=
      hreach.trans (ReflTransGen.mono (fun _ _ e => e.2) p q hqpath)
    obtain ⟨k,hka,hqk⟩ := leaf_coprime_core_is_mersenne (fun x hx => (hS x hx).1)
      hbal' hqS hqleaf' hcop
    by_cases hk : k=2
    · have hq3 : q=3 := by rw [hk] at hqk; norm_num at hqk; omega
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_singleton.mpr hq3)))
    have hkm : mersenne k = q := by dsimp [mersenne]; omega
    have hkp := Nat.Prime.of_mersenne (hkm.symm ▸ (hS q hqS).1)
    obtain ⟨t,ht⟩ := hkp.odd_of_ne_two hk
    have hres : k%4=1 ∨ k%4=3 := by omega
    rcases hres with hres | hres
    · exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hqS,hfull,hqleaf',k,hqk,hres⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hqS,hfull,hqleaf',k,hqk,hres⟩)
  have hc₁ := hD1 a S hv r hr hdr
  have hc₃ := hD3 a S hv r hr hdr
  apply hout.trans ((card_le_card hT).trans ?_)
  refine (card_union_le _ _).trans ?_
  have h₁ := card_union_le (s := C ∪ {3}) (t := mersenneLeaves S r 1)
  have h₂ := card_union_le (s := C) (t := ({3} : Finset ℕ))
  simp only [card_singleton] at h₂
  omega
end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R3_H2_R1
