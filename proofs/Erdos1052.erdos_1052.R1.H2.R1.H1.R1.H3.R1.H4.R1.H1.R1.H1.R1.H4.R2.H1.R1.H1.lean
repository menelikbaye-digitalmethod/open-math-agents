import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R2_H1_R1
import Mathlib

/-! Graham's prime chains exclude the repeated support `{5, 17, 41, 11489}`
when the exponent of 5 is at least eight and the exponent of 2 is at least ten. -/

namespace Erdos1052FourRepeated

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_nonneg kernel_balance master_gen one_add_le_B two_dvd_of_isUnitaryPerfect)

-- The finite reciprocal-mass argument and the reindexing of Graham's terminal factors
-- are adapted from Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H3.R1.

private theorem expand {S : Finset ℕ} {n : ℕ} (hn : n≠0) (hs : n.primeFactors ⊆ S) :
    n = ∏ p∈S,p^n.factorization p := by
  calc
    n = ∏ p∈n.primeFactors, p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_subset hs
      intro p _ hp
      have he : n.factorization p = 0 := by
        by_contra h
        exact hp ((Nat.support_factorization n) ▸ (Finsupp.mem_support_iff.mpr h))
      simp [he]

private theorem mass {S X : Finset ℕ} (hb : ∀ p ∈ S, 2 ≤ p)
    (hs : ∀ n∈X, n≠0 ∧ n.primeFactors ⊆ S) :
    ∑ n∈X, (fun x : ℕ => 1 / (x:ℚ)) n ≤ ∏ p∈S, (fun p : ℕ => (p:ℚ)/((p:ℚ)-1)) p := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let geom := (fun p : ℕ => (p:ℚ)/((p:ℚ)-1))
  classical
  let m := X.sup (fun n => S.sup (fun p => n.factorization p))
  let f := fun (n : ℕ) (p : S) => n.factorization p.val
  let w := fun (g : S → ℕ) => ∏ p : S,(1/(p.val:ℚ))^(g p)
  have val (n : ℕ) (hn : n∈X) : w (f n) = invNat n := by
    rw [show w (f n) = ∏ p∈S,(1/(p:ℚ))^n.factorization p from
      Finset.prod_coe_sort S (fun p => (1/(p:ℚ))^n.factorization p)]
    simp_rw [one_div,inv_pow,Finset.prod_inv_distrib]
    have ex := congrArg (fun k : ℕ => (k:ℚ)) (expand (hs n hn).1 (hs n hn).2)
    push_cast at ex
    simp [invNat,←ex]
  have inj : Set.InjOn f X := by
    intro x hx y hy heq
    have eqs (p : ℕ) (hp : p∈S) : x.factorization p=y.factorization p := congrFun heq ⟨p,hp⟩
    rw [expand (hs _ hx).1 (hs _ hx).2,expand (hs _ hy).1 (hs _ hy).2]
    exact prod_congr rfl (fun p hp => by rw [eqs p hp])
  let box := Fintype.piFinset (fun _ : S => range (m+1))
  have sub : X.image f ⊆ box := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := (Finset.le_sup (f:=fun z => n.factorization z) p.property).trans
      (Finset.le_sup (f:=fun z => S.sup (fun r => z.factorization r)) hn)
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have geo (p k : ℕ) (hp : 2≤p) : ∑ i∈range k, (1/(p:ℚ))^i ≤ geom p := by
    have hpos : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
    have big : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
    have eq := geom_sum_mul (1/(p:ℚ)) k
    have pos : 0 ≤ (1/(p:ℚ))^k := by positivity
    unfold geom
    apply (le_div_iff₀ (by linarith)).mpr
    let z := ∑ i∈range k, (1/(p:ℚ))^i
    change z * ((p:ℚ)-1) ≤ p
    change z * (1/(p:ℚ)-1) = _ at eq
    have aux : z * ((p:ℚ)-1) = (p:ℚ) - p*(1/(p:ℚ))^k := by
      calc _ = -((p:ℚ) * (z*(1/(p:ℚ)-1))) := by field_simp; ring
           _ = _ := by rw [eq]; ring
    nlinarith [mul_nonneg hpos.le pos]
  calc
    ∑ n∈X, invNat n = ∑ g∈X.image f,w g := by rw [sum_image inj]; exact sum_congr rfl (fun n hn => (val n hn).symm)
    _ ≤ ∑ g∈box,w g := sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p : S, ∑ i∈range (m+1),(1/(p.val:ℚ))^i := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ p : S, geom p.val := prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (fun p _ => geo _ _ (hb _ p.property))
    _ = _ := Finset.prod_coe_sort S geom

private theorem one_sub_sum_le_finite_prod (D : Finset ℕ) (x : ℕ → ℚ)
    (clamp : ∀ d∈D, 0≤x d ∧ x d≤1) :
    1-∑ d∈D,x d ≤ ∏ d∈D,(1-x d) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D absent ih =>
    have ca := clamp a (mem_insert_self ..)
    have rest := fun d (hd : d∈D) => clamp d (mem_insert_of_mem hd)
    have mul := mul_le_mul_of_nonneg_left (ih rest) (sub_nonneg.mpr ca.2)
    have nonnegative := mul_nonneg ca.1 (sum_nonneg fun d hd => (rest d hd).1)
    rw [sum_insert absent, prod_insert absent]
    nlinarith

private theorem gain_bound {D : Finset ℕ} (x g : ℕ → ℚ) {M : ℚ}
    (lo : ∀d∈D, 0≤x d ∧ x d≤1) (pos : ∀d∈D, 0≤g d)
    (unit : ∀d∈D, (1-x d)*g d≤1) (sum : ∑d∈D,x d ≤ M) (small : M<1) :
    (∏d∈D,g d) ≤ 1/(1-M) := by
  have pg : 0 ≤ ∏d∈D,g d := prod_nonneg pos
  have one : (∏d∈D, (1-x d)) * (∏d∈D,g d) ≤ 1 := by
    rw [←prod_mul_distrib]
    calc
      _ ≤ ∏ _d∈D,(1:ℚ) := prod_le_prod (fun d hd => mul_nonneg (sub_nonneg.mpr (lo d hd).2) (pos d hd)) unit
      _ = 1 := by simp
  apply (le_div_iff₀ (show 0<1-M by linarith)).mpr
  rw [mul_comm]
  have h := one_sub_sum_le_finite_prod D x lo
  exact (mul_le_mul_of_nonneg_right (show 1-M ≤ ∏d∈D,(1-x d) by linarith) pg).trans one

private theorem certificate (B M H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ)
    (massUpper pre target : ℚ)
    (bases : ∀p∈B,2 ≤ p)
    (holes : ∀m∈H,m≠0 ∧ m.primeFactors⊆B)
    (actual : ∀ m ∈ M, (2 ≤ m) ∧ (m.primeFactors ⊆ B) ∧ ok m = true)
    (one : ∀m,ok m=true → 1 ≤ weight (2*m-1))
    (price : ∀m∈M,weight (2*m-1) ≤ (m:ℚ)/((m:ℚ)-1))
    (budget : (∏p∈B,(fun p : ℕ => (p:ℚ)/((p:ℚ)-1)) p) ≤ massUpper) (nonneg : 0 ≤ pre)
    (pass : (fun (H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ) (massUpper pre target : ℚ) => let left := massUpper - ∑m∈H,1/(m:ℚ); left < 1 ∧ (∏m∈H.filter (fun m => ok m),weight (2*m-1)) * pre < target*(1-left)) H ok weight massUpper pre target) :
    (∏m∈M,weight (2*m-1))*pre < target := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let T := M.filter (fun m => m∉H)
  let K := M.filter (fun m => m∈H)
  let C := H.filter (fun m => ok m)
  let left := massUpper - ∑m∈H,invNat m
  have passed : left<1 ∧ (∏m∈C,weight (2*m-1))*pre < target*(1-left) := pass
  have dis : Disjoint H T := disjoint_left.mpr fun m hm hT => (mem_filter.mp hT).2 hm
  have all := mass (X:=H∪T) bases (fun m hm => (mem_union.mp hm).elim (holes m) (fun h => by
    have e := actual m (mem_filter.mp h).1
    exact ⟨by omega,e.2.1⟩))
  rw [sum_union dis] at all
  have tailmass : ∑m∈T,invNat m ≤ left := by dsimp [left]; linarith
  have tail (m : ℕ) (hm : m∈T) := actual m (mem_filter.mp hm).1
  have clamp (m : ℕ) (hm : m∈T) : 0 ≤ invNat m ∧ invNat m ≤ 1 := by
    have ht : (2:ℚ) ≤ m := by exact_mod_cast (tail m hm).1
    dsimp [invNat]
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  have unit (m : ℕ) (hm : m∈T) : (1-invNat m)*weight (2*m-1) ≤ 1 := by
    have ht : (2:ℚ) ≤ m := by exact_mod_cast (tail m hm).1
    calc _ ≤ (1-invNat m)*((m:ℚ)/((m:ℚ)-1)) :=
            mul_le_mul_of_nonneg_left (price m (mem_filter.mp hm).1) (sub_nonneg.mpr (clamp m hm).2)
         _ = 1 := by unfold invNat; field_simp [(by linarith : (m:ℚ)≠0),(by linarith : (m:ℚ)-1≠0)]
  have tailbound := gain_bound (D:=T) invNat (fun m => weight (2*m-1)) clamp
    (fun m hm => zero_le_one.trans (one m (tail m hm).2.2)) unit tailmass passed.1
  have sub : K ⊆ C := fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).2,(actual m (mem_filter.mp hm).1).2.2⟩
  have cpos (m : ℕ) (hm : m∈C) : 1 ≤ weight (2*m-1) := one m (mem_filter.mp hm).2
  have cmp : (∏m∈K,weight (2*m-1)) ≤ ∏m∈C,weight (2*m-1) :=
    prod_le_prod_of_subset_of_one_le sub (fun m hm => zero_le_one.trans (cpos m (sub hm)))
      (fun m hm _ => cpos m hm)
  have cpos' : 0 ≤ (∏m∈C,weight (2*m-1))*pre :=
    mul_nonneg (prod_nonneg fun m hm => zero_le_one.trans (cpos m hm)) nonneg
  have tailpos : 0 ≤ ∏m∈T,weight (2*m-1) :=
    prod_nonneg fun m hm => zero_le_one.trans (one m (tail m hm).2.2)
  have split : (∏m∈M,weight (2*m-1)) = (∏m∈K,weight (2*m-1))*(∏m∈T,weight (2*m-1)) :=
    (prod_filter_mul_prod_filter_not M (fun m => m∈H) _).symm
  rw [split]
  calc
    _ = ((∏m∈K,weight (2*m-1))*pre)*(∏m∈T,weight (2*m-1)) := by ring
    _ ≤ ((∏m∈C,weight (2*m-1))*pre)*(∏m∈T,weight (2*m-1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cmp nonneg) tailpos
    _ ≤ ((∏m∈C,weight (2*m-1))*pre)*(1/(1-left)) := mul_le_mul_of_nonneg_left tailbound cpos'
    _ = ((∏m∈C,weight (2*m-1))*pre)/(1-left) := by rw [one_div,div_eq_mul_inv]
    _ < target := (div_lt_iff₀ (by linarith [passed.1])).mpr passed.2

private theorem terminal_half_denominators {α : Type*} [CommMonoid α]
    (L S : Finset ℕ) (weight : ℕ → α) (ok : ℕ → Prop)
    (leaf : ∀q∈L, q.Prime ∧ q≠2 ∧ ∀p, p.Prime → p≠2 → p∣q+1 → p∈S)
    (valid : ∀q∈L, ok q) :
    let M := L.image (fun q => (q+1)/2)
    (∏q∈L,weight q) = (∏m∈M,weight (2*m-1)) ∧
    ∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 S ∧ (2*m-1)∈L ∧ ok (2*m-1) := by
  let f (q : ℕ) := (q+1)/2
  have twice (q : ℕ) (hq : q∈L) : 2*f q=q+1 :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp ((leaf q hq).1.odd_of_ne_two (leaf q hq).2.1).add_one)
  have back (q : ℕ) (hq : q∈L) : 2*f q-1=q := by have := twice q hq; omega
  have inj : Set.InjOn f L := by
    intro q hq r hr eq
    exact (back q hq).symm.trans ((congrArg (fun m => 2*m-1) eq).trans (back r hr))
  change (∏q∈L,weight q) = (∏m∈L.image f,weight (2*m-1)) ∧ _
  constructor
  · rw [prod_image inj]
    exact prod_congr rfl fun q hq => congrArg weight (back q hq).symm
  intro m hm
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  change 2≤f q ∧ (f q).primeFactors⊆insert 2 S ∧ 2*f q-1∈L ∧ ok (2*f q-1)
  have eq := twice q hq
  have le := (leaf q hq).1.two_le
  have nt := (leaf q hq).2.1
  rw [back q hq]
  refine ⟨by omega,?_,hq,valid q hq⟩
  intro p hp
  by_cases p2 : p=2
  · simp [p2]
  have d : p∣q+1 := eq ▸ Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mem_primeFactors hp) 2
  exact mem_insert_of_mem ((leaf q hq).2.2 p (Nat.prime_of_mem_primeFactors hp) p2 d)

private def repeatedPrimes : Finset ℕ := {5, 17, 41, 11489}

private def bases : Finset ℕ := insert 2 repeatedPrimes

private def smallDenominators : Finset ℕ :=
  {1, 2, 4, 5, 8, 10, 16, 17, 20, 25, 32, 34, 40, 41, 50, 64, 68, 80, 82, 85, 100,
    125, 128}

private def terminalWeight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

private def eligible (m : ℕ) : Bool :=
  decide (2 ≤ m ∧ (2 * m - 1).Prime ∧ (2 * m - 1) % 3 = 1)

private theorem terminal_product_bound (L : Finset ℕ)
    (leaf : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q + 1 → p ∈ repeatedPrimes) :
    (∏ q ∈ L, terminalWeight q) * (101 / 100 : ℚ) < 2 := by
  obtain ⟨reindex, smooth⟩ :=
    terminal_half_denominators L repeatedPrimes terminalWeight (fun q => q.Prime ∧ q % 3 = 1)
      (fun q hq => ⟨(leaf q hq).1, (leaf q hq).2.1, (leaf q hq).2.2.2⟩)
      (fun q hq => ⟨(leaf q hq).1, (leaf q hq).2.2.1⟩)
  rw [reindex]
  refine certificate bases _ smallDenominators eligible terminalWeight (109/40) (101/100) 2
    ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) ?_
  · decide +kernel
  · decide +kernel
  · intro m hm
    obtain ⟨hm2, hs, _, hprime, hmod⟩ := smooth m hm
    exact ⟨hm2, hs, decide_eq_true ⟨hm2, hprime, hmod⟩⟩
  · intro m hm
    have he : 2 ≤ m ∧ (2 * m - 1).Prime ∧ (2 * m - 1) % 3 = 1 :=
      of_decide_eq_true hm
    exact (le_add_of_nonneg_right (by positivity)).trans (one_add_le_B he.2.1.two_le)
  · intro m hm
    have hm2 := (smooth m hm).1
    have hcast : ((2 * m - 1 : ℕ) : ℚ) = 2 * (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      push_cast
      rfl
    unfold terminalWeight
    rw [hcast]
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm2
    apply le_of_eq
    field_simp [show (m : ℚ) - 1 ≠ 0 by linarith, show 2 * (m : ℚ) - 1 - 1 ≠ 0 by linarith]
    ring
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
/-- Graham's terminal factors bound the unitary-divisor product for this repeated support. -/
private theorem impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p ∈ repeatedPrimes ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ordinary : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (ha : 10 ≤ padicValNat 2 n) (h5 : 8 ≤ n.factorization 5) : False := by
  classical
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p ∉ repeatedPrimes)
  have source (p : ℕ) (hp : p ∈ repeatedPrimes) := (support p).mp hp
  have zpf {p : ℕ} (hp : p ∈ repeatedPrimes) : p ∈ T := by
    obtain ⟨pp, p2, sq⟩ := source p hp
    exact mem_erase.mpr ⟨p2, Nat.mem_primeFactors.mpr ⟨pp,
      (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq, hn.2.ne'⟩⟩
  have hs (r : ℕ) (hr : r ∈ n.primeFactors) (r2 : r ≠ 2) (out : r ∉ repeatedPrimes) :
      n.factorization r = 1 := by
    have pp := Nat.prime_of_mem_primeFactors hr
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact out ((support r).mpr ⟨pp, r2, (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have actual : T.filter (· ∈ repeatedPrimes) = repeatedPrimes := by
    ext r
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨zpf h, h⟩⟩
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) hs
  change (2 ^ n.factorization 2 + 1) *
      (∏ z ∈ T.filter (· ∈ repeatedPrimes), (1 + z ^ n.factorization z)) *
      (∏ p ∈ P, (p + 1)) = 2 ^ (n.factorization 2 + 1) *
      (∏ z ∈ T.filter (· ∈ repeatedPrimes), z ^ n.factorization z) * (∏ p ∈ P, p) at E
  rw [actual] at E
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ ∏ z ∈ repeatedPrimes, z ^ n.factorization z) :
      c ∈ repeatedPrimes := by
    obtain ⟨r, hr, d⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hc (source r hr).1).mp (hc.dvd_of_dvd_pow d)) ▸ hr
  have pin {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    obtain ⟨pf, out⟩ := mem_filter.mp hp
    obtain ⟨ne, mem⟩ := mem_erase.mp pf
    exact ⟨mem, ne, hs p mem ne out⟩
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primeFactors (pin hp).1, (pin hp).2.1⟩
  have Kpos := Finset.prod_pos (s := repeatedPrimes) (f := fun z => z ^ n.factorization z)
    (fun z hz => pow_pos (source z hz).1.pos _)
  obtain ⟨L, sub, term, lower⟩ := master_gen pp hK Kpos E terminalWeight
    (fun p hp => ⟨one_add_le_B (pp p hp).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  have leaf (q : ℕ) (hq : q ∈ L) : q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q + 1 → p ∈ repeatedPrimes :=
    ⟨(pp q (sub hq)).1, (pp q (sub hq)).2,
    ordinary q (pin (sub hq)).1 (pin (sub hq)).2.1 (pin (sub hq)).2.2, term q hq⟩
  let minExp (z : ℕ) := if z = 5 then 8 else 2
  have power (z : ℕ) (hz : z ∈ repeatedPrimes) :
      (1 + (z : ℚ) ^ n.factorization z) / (z : ℚ) ^ n.factorization z ≤
        1 + 1 / (z : ℚ) ^ minExp z := by
    obtain ⟨pr, _, sq⟩ := source z hz
    have e : minExp z ≤ n.factorization z := by
      by_cases hz5 : z = 5
      · simpa [minExp, hz5] using h5
      · simpa [minExp, hz5] using (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    have one : (1 : ℚ) ≤ z := by exact_mod_cast pr.one_lt.le
    have zp : (0 : ℚ) < z := by linarith
    have h := one_div_le_one_div_of_le (pow_pos zp _) (pow_le_pow_right₀ one e)
    rw [add_div, div_self (pow_pos zp _).ne']
    linarith
  have ratio : ((∏ z ∈ repeatedPrimes, (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ repeatedPrimes, z ^ n.factorization z : ℕ) : ℚ) ≤
        ∏ z ∈ repeatedPrimes, (1 + 1 / (z : ℚ) ^ minExp z) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    exact prod_le_prod (fun z _ => div_nonneg
      (add_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg z) _))
      (pow_nonneg (Nat.cast_nonneg z) _)) power
  have bin : (1 + 1 / (2 : ℚ) ^ n.factorization 2) ≤ 1 + 1 / (2 : ℚ) ^ 10 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha)) 1
  have small : (1 + 1 / (2 : ℚ) ^ 10) *
      (∏ z ∈ repeatedPrimes, (1 + 1 / (z : ℚ) ^ minExp z)) ≤ 101 / 100 := by
    dsimp only [minExp]
    decide +kernel
  have nonnegRatio : 0 ≤ ((∏ z ∈ repeatedPrimes, (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ repeatedPrimes, z ^ n.factorization z : ℕ) : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have nonnegBin : 0 ≤ 1 + 1 / (2 : ℚ) ^ 10 := by norm_num
  have prefactor := (mul_le_mul bin ratio nonnegRatio nonnegBin).trans small
  have Lnonneg : 0 ≤ ∏ q ∈ L, terminalWeight q :=
    prod_nonneg fun q hq => B_nonneg (pp q (sub hq)).1.one_lt.le
  have bound := lower.trans (mul_le_mul_of_nonneg_right prefactor Lnonneg)
  exact (not_lt_of_ge bound) (by simpa only [mul_comm] using terminal_product_bound L leaf)

end Erdos1052FourRepeated

open Erdos1052FourRepeated in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R2_H1_R1.H1 := by
  classical
  refine ⟨130, ?_⟩
  intro n hn S support _ _ _ ha ordinary _ _ _ _ _ hfive hfortyone _ _ card _ h5 hseventeen hlarge
  exfalso
  have sub : repeatedPrimes ⊆ S := by
    intro p hp
    simp only [repeatedPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hfive
    · exact hseventeen
    · exact hfortyone
    · exact hlarge
  have eq : repeatedPrimes = S := Finset.eq_of_subset_of_card_le sub (by
    have hcard : repeatedPrimes.card = 4 := by decide
    rwa [hcard])
  rw [← eq] at support
  exact Erdos1052FourRepeated.impossible hn support ordinary (by omega) (by omega)
