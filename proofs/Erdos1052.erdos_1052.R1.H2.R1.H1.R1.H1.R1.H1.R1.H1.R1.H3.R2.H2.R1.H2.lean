import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
# The residual-17 case of Erdős 1052

This proves H2 of @billylubanski's reduction #48025. Reinserting the seed
prime gives binary coefficient 262144 and odd denominator 138567. The
finite descent follows @drdedge's #44080 and @adammcarter's prime-forest
theorem. A depth-two bound for prime chains, finite dyadic exponent
windows and product-bounded endpoint subsets verify 926 states.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

namespace PrimeChainEnvelope

def base (q : ℕ) : ℚ := ((q : ℚ)+1)/((q : ℚ)-1)
def term (q : ℕ) : ℚ := 1+1/(q : ℚ)
def candidate (q j : ℕ) : ℕ := 2*j*q-1
def excluded (p : ℕ) : Prop :=
  ∃ d ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ), 1 < d ∧ d < p ∧ p % d = 0

instance (p : ℕ) : Decidable (excluded p) := by unfold excluded; infer_instance

private theorem prime_allowed {p : ℕ} (hp : p.Prime) : ¬ excluded p := by
  rintro ⟨d,_,hlt,hhi,hmod⟩
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private theorem cand_mono (q : ℕ) {i j : ℕ} (hij : i ≤ j) : candidate q i ≤ candidate q j := by
  unfold candidate
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hij)) 1

private theorem cand_ge {q j : ℕ} (hq : 2 ≤ q) (hj : 0 < j) : 2 ≤ candidate q j := by
  have h := cand_mono q (show 1 ≤ j by omega)
  change 2*1*q-1 ≤ candidate q j at h
  omega

/-- The final interval starts at multiplier L. The preceding candidates are
    inspected separately with the supplied bound f. -/
def maxTail (q L : ℕ) (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => base (candidate q L)
  | n+1 => if excluded (candidate q (n+1)) then maxTail q L f n
    else max (f (candidate q (n+1))) (maxTail q L f n)

private theorem tail_step (q L n : ℕ) (f : ℕ → ℚ) :
    maxTail q L f n ≤ maxTail q L f (n+1) := by
  simp only [maxTail]
  split
  · exact le_rfl
  · exact le_max_right _ _

private theorem base_le_tail (q L n : ℕ) (f : ℕ → ℚ) :
    base (candidate q L) ≤ maxTail q L f n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (tail_step q L n f)

private theorem entry_le {q L j : ℕ} {f : ℕ → ℚ} (hj : 0 < j)
    (ok : ¬ excluded (candidate q j)) : ∀ n, j ≤ n → f (candidate q j) ≤ maxTail q L f n := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro h
    rcases Nat.eq_or_lt_of_le h with eq | lt
    · subst j
      simpa only [maxTail, if_neg ok] using le_max_left (f (candidate q (n+1))) (maxTail q L f n)
    · exact (ih (by omega)).trans (tail_step q L n f)

private theorem tail_le {q L n : ℕ} {f : ℕ → ℚ} {cap : ℚ}
    (hb : base (candidate q L) ≤ cap)
    (h : ∀ j, 0 < j → j ≤ n → ¬ excluded (candidate q j) → f (candidate q j) ≤ cap) :
    maxTail q L f n ≤ cap := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    have prior := ih (fun j hj hn ok => h j hj (by omega) ok)
    simp only [maxTail]
    split
    · exact prior
    · exact max_le (h (n+1) (by omega) le_rfl (by assumption)) prior

def bound (L : ℕ) : ℕ → ℕ → ℚ
  | 0, q => base q
  | d+1, q => term q * maxTail q L (bound L d) (L-1)

private theorem term_nonneg (q : ℕ) : 0 ≤ term q := by unfold term; positivity

theorem bound_le_base {L : ℕ} (hL : 0 < L) :
    ∀ d q, 2 ≤ q → bound L d q ≤ base q := by
  intro d
  induction d with
  | zero => intros; exact le_rfl
  | succ d ih =>
    intro q hq
    have hc : 2 ≤ candidate q 1 := cand_ge hq (by decide)
    have tail : maxTail q L (bound L d) (L-1) ≤ base (candidate q 1) := by
      apply tail_le (B_anti hc (cand_mono q hL))
      intro j hj _ _
      exact (ih _ (cand_ge hq hj)).trans (B_anti hc (cand_mono q hj))
    calc
      bound L (d+1) q ≤ term q * base (candidate q 1) := mul_le_mul_of_nonneg_left tail (term_nonneg q)
      _ ≤ base q := B_step hq (by unfold candidate; omega)

theorem term_le_bound {L : ℕ} (hL : 0 < L) (d q : ℕ) (hq : 2 ≤ q) : term q ≤ bound L d q := by
  cases d with
  | zero => exact one_add_le_B hq
  | succ d =>
    have hb : 1 ≤ base (candidate q L) := by
      have t := one_add_le_B (cand_ge hq hL)
      have pos : (0 : ℚ) ≤ 1 / (candidate q L : ℚ) := by positivity
      unfold base
      linarith
    have h := hb.trans (base_le_tail q L (L-1) (bound L d))
    simpa only [bound, mul_one] using mul_le_mul_of_nonneg_left h (term_nonneg q)

theorem depth_decreases {L : ℕ} (hL : 0 < L) :
    ∀ d q, 2 ≤ q → bound L (d+1) q ≤ bound L d q := by
  intro d
  induction d with
  | zero => exact bound_le_base hL 1
  | succ d ih =>
    intro q hq
    change term q * maxTail q L (bound L (d+1)) (L-1) ≤ term q * maxTail q L (bound L d) (L-1)
    apply mul_le_mul_of_nonneg_left _ (term_nonneg q)
    apply tail_le (base_le_tail q L (L-1) (bound L d))
    intro j hj hmax ok
    exact (ih _ (cand_ge hq hj)).trans (entry_le hj ok _ hmax)

theorem edge {L q p : ℕ} (hL : 0 < L) (d : ℕ)
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2) (hd : q ∣ p+1) :
    term q * bound L d p ≤ bound L d q := by
  cases d with
  | zero => exact B_step hq.two_le (two_mul_le hq hq2 hp hp2 hd)
  | succ d =>
    have h2 : 2 ∣ p+1 := by
      rcases hp.eq_two_or_odd with e | e
      · exact (hp2 e).elim
      · omega
    have cop := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
    obtain ⟨j,hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd cop h2 hd
    have eq : p+1 = 2*j*q := by rw [hj]; ac_rfl
    have pos : 0 < j := by
      by_contra! h
      have e : j=0 := by omega
      simp [e] at eq
    have ep : p = candidate q j := by unfold candidate; omega
    have inner : bound L d p ≤ maxTail q L (bound L d) (L-1) := by
      by_cases small : j < L
      · rw [ep]
        exact entry_le pos (ep ▸ prime_allowed hp) _ (by omega)
      · have ord : candidate q L ≤ p := ep ▸ cand_mono q (by omega)
        exact (bound_le_base hL d p hp.two_le).trans
          ((B_anti (cand_ge hq.two_le hL) ord).trans (base_le_tail q L (L-1) (bound L d)))
    exact mul_le_mul_of_nonneg_left ((depth_decreases hL d p hp.two_le).trans inner) (term_nonneg q)

/-- In the distinguished-seed form of the unitary-perfect balance, every
    ordinary terminal may use the finite-depth envelope. -/
theorem seed_leaves {Lmax depth a K K' s : ℕ} {N P : Finset ℕ}
    (hL : 0 < Lmax) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ q : ℕ, q.Prime → q ∣ K → q ∈ N) (hK0 : 0 < K)
    (E : (2^a+1)*K'*(∏ q ∈ P, (q+1)) = 2^(a+1)*K*(∏ q ∈ P,q))
    (hs : s ∈ P) (hsN : s ∉ N) (hseed : s ∣ 2^a+1) :
    ∃ V : Finset ℕ, V ⊆ P ∧
      (∀ q ∈ V, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ N) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((K':ℚ)/K)*
        (∏ q ∈ V, if q=s then term q else bound Lmax depth q) := by
  classical
  have noFeed := (facts hP hK E).2.2.2.1 s (hP s hs).1 (hP s hs).2 hsN hseed
  refine master_gen hP hK hK0 E
    (fun q => if q=s then term q else bound Lmax depth q) ?_ ?_
  · intro q hq
    by_cases he : q=s
    · simp only [if_pos he]
      exact ⟨le_rfl, one_add_le_B (hP q hq).1.two_le⟩
    · simp only [if_neg he]
      exact ⟨term_le_bound hL depth q (hP q hq).1.two_le,
        bound_le_base hL depth q (hP q hq).1.two_le⟩
  · intro p hp c hc hd _ _
    by_cases ce : c=s
    · subst c
      exact (noFeed p hp hd).elim
    · simp only [if_neg ce]
      have smaller : (if p=s then term p else bound Lmax depth p) ≤ bound Lmax depth p := by
        split
        · exact term_le_bound hL depth p (hP p hp).1.two_le
        · exact le_rfl
      exact (mul_le_mul_of_nonneg_left smaller (term_nonneg c)).trans
        (edge hL depth (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd)

def cost (L depth q : ℕ) : ℚ := bound L depth q - 1

theorem cost_nonneg {L q : ℕ} (hL : 0 < L) (depth : ℕ) (hq : 2 ≤ q) :
    0 ≤ cost L depth q := by
  have t := term_le_bound hL depth q hq
  have n : 0 ≤ 1 / (q:ℚ) := by positivity
  unfold term at t
  unfold cost
  linarith

theorem cost_le_universal {L q : ℕ} (hL : 0 < L) (depth : ℕ) (hq : 2 ≤ q) :
    cost L depth q ≤ 2 / ((q:ℚ)-1) := by
  have t := bound_le_base hL depth q hq
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  have hn : (q:ℚ)-1 ≠ 0 := by linarith
  calc
    cost L depth q ≤ base q - 1 := sub_le_sub_right t 1
    _ = 2 / ((q:ℚ)-1) := by unfold base; field_simp [hn]; ring

/- The product-to-sum step follows @drdedge's #44080. -/
theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

theorem gap_of_prod {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

/-- At any prefix, the remaining forest must supply at least this additive deficit. -/
theorem forest_gap {Lmax depth a K K' s : ℕ} {N P : Finset ℕ}
    (hL : 0 < Lmax) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ q : ℕ, q.Prime → q ∣ K → q ∈ N) (hK0 : 0 < K)
    (E : (2^a+1)*K'*(∏ q ∈ P, (q+1)) = 2^(a+1)*K*(∏ q ∈ P,q))
    (hs : s ∈ P) (hsN : s ∉ N) (hseed : s ∣ 2^a+1)
    (ha100 : 100 ≤ a) (hx1 : ((K':ℚ)/K)/2 ≤ 1) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q+1 → d ∈ N) ∧
      1-((K':ℚ)/K)/2-1/(2:ℚ)^100 ≤
        ∑q∈L,(if q=s then 1/(q:ℚ) else cost Lmax depth q) := by
  obtain ⟨L,hLP,hshape,lower⟩ := seed_leaves (depth := depth) hL hP hK hK0 E hs hsN hseed
  refine ⟨L,hLP,hshape,?_⟩
  let x : ℚ := ((K':ℚ)/K)/2
  let d : ℚ := 1/(2:ℚ)^a
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hw (q) (hq:q∈L) : 1 ≤ (if q=s then term q else bound Lmax depth q) := by
    have pos : 0 ≤ 1/(q:ℚ) := by positivity
    have v : (1:ℚ) ≤ 1+1/(q:ℚ) := by linarith
    by_cases e:q=s
    · simpa only [if_pos e, term] using v
    · simpa only [if_neg e] using v.trans (term_le_bound hL depth q (hP q (hLP hq)).1.two_le)
  have hn : 1 ≤ ((1+d)*x)*(∏q∈L,(if q=s then term q else bound Lmax depth q)) := by
    dsimp [d,x]
    linarith only [lower]
  have gap := gap_of_prod hw (mul_nonneg (by linarith : 0≤1+d) hx0) hn
  have hd : d ≤ 1/(2:ℚ)^100 := one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha100)
  have err := (mul_le_of_le_one_right hd0 hx1).trans hd
  have g : 1 - x - 1/(2:ℚ)^100 ≤ ∑q∈L,((if q=s then term q else bound Lmax depth q)-1) := by
    change d*x ≤ _ at err
    linarith only [gap,err]
  convert g using 1
  apply Finset.sum_congr rfl
  intro q hq
  by_cases e:q=s
  · simp [e, term]
  · simp [e, cost]

end PrimeChainEnvelope

namespace SeventeenFrontier
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem step_shape {y b : ℕ} {X : Finset ℕ}
    (px : ∀ x∈X, x.Prime) (n2 : 2∉X) (n3 : 3∉X) (even : 2∣y+1)
    (oddD : (y+1) / 2^((y+1).factorization 2) ∣ 3^b * ∏ x∈X,x) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter (fun x => x∣y+1),x := by
  classical
  let k := (y+1).factorization 2
  let t := (y+1)/2^k
  have split : y+1 = 2^k*t := (Nat.ordProj_mul_ordCompl_eq_self (y+1) 2).symm
  have kp : 1≤k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
  obtain ⟨d,e,hd,he,ht⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy : y+1 = 2^k*3^j*e := by rw [split,ht,mul_assoc]
  have sq : Squarefree (∏x∈X,x) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (px p hp) (px q hq)).mpr ne)
  have free : Squarefree e := sq.squarefree_of_dvd he
  have nx : (∏x∈X,x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (px x hx).ne_zero)
  have sub := Nat.primeFactors_mono he nx
  rw [Nat.primeFactors_prod px] at sub
  have filt : X.filter (fun x => x∣y+1) = e.primeFactors := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,dy⟩ := mem_filter.mp hx
      have c2 := (Nat.coprime_primes (px x hx) Nat.prime_two).mpr (fun h => n2 (h ▸ hx))
      have c3 := (Nat.coprime_primes (px x hx) Nat.prime_three).mpr (fun h => n3 (h ▸ hx))
      rw [eqy] at dy
      exact Nat.mem_primeFactors.mpr ⟨px x hx,
        ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr ⟨sub hx,?_⟩
      rw [eqy]
      exact (Nat.dvd_of_mem_primeFactors hx).trans (dvd_mul_left _ _)
  refine ⟨k,j,kp,hj,?_⟩
  rw [filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy

end SeventeenFrontier

namespace SeventeenFrontier
open Finset


/-- Across an arbitrary selection of ordinary terminals, the seed uses one
    copy of 3 before any of the selected odd parts can be charged. -/
theorem budget {a c D s : ℕ} {P X T : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (hs : s∈P) (use3 : 3∣s+1)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (sub : T⊆P.erase s) (term : ∀y∈T,∀q∈P,¬q∣y+1) :
    (∏y∈T,((y+1)/2^((y+1).factorization 2))) ∣ 3^c*(∏f∈X,f) := by
  classical
  let v := ∏y∈T,((y+1)/2^((y+1).factorization 2))
  have divshift (y : ℕ) : ((y+1)/2^((y+1).factorization 2)) ∣ y+1 := Nat.ordCompl_dvd _ _
  have h : v ∣ ∏q∈P.erase s,(q+1) :=
    (Finset.prod_dvd_prod_of_dvd (fun q : ℕ => (q+1)/2^((q+1).factorization 2)) (fun q => q+1) (fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have d : 3*v ∣ ∏q∈P,(q+1) := by
    rw [←Finset.mul_prod_erase P (fun q => q+1) hs]
    exact Nat.mul_dvd_mul use3 h
  have d' := d.trans (dvd_mul_left (∏q∈P,(q+1)) ((2^a+1)*D))
  rw [E] at d'
  have cop2 : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have copq (q) (hq : q∈P) : (3*v).Coprime q := by
    apply Nat.Coprime.mul_left
    · exact (Nat.coprime_primes Nat.prime_three (pr q hq).1).mpr
        (by have := (pr q hq).2; omega)
    · apply Nat.coprime_prod_left_iff.mpr
      intro y hy
      exact (((pr q hq).1.coprime_iff_not_dvd).mpr
        (fun d => term y hy q hq (d.trans (divshift y)))).symm
  have rem := ((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d')
  have powCop : (3*v).Coprime (2^(a+1)) :=
    ((show Nat.Coprime 3 2 by decide).mul_left cop2).pow_right _
  have odd := powCop.dvd_of_dvd_mul_left rem
  rw [pow_succ] at odd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
    (by simpa [mul_left_comm,mul_comm,mul_assoc,v] using odd)

theorem least_has_no_child {P : Finset ℕ} {y : ℕ} (pr : ∀q∈P,q.Prime ∧ 3<q)
    (hy : y∈P) (least : ∀q∈P,y≤q) : ∀q∈P,¬q∣y+1 := by
  intro q hq d
  have y2 : y≠2 := by have := (pr y hy).2; omega
  have q2 : q≠2 := by have := (pr q hq).2; omega
  have t := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr q hq).1 q2 (pr y hy).1 y2 d
  have := least q hq
  have := (pr q hq).2
  omega

theorem next_ordinary {a c D s y : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (ordinary : y≠s) (least : ∀q∈P,y≤q) :
    ∃ k j : ℕ, 1≤k ∧ j≤c ∧ y+1=2^k*3^j*(∏f∈X.filter (fun f => f∣y+1),f) := by
  have only : ({y}:Finset ℕ) ⊆ P.erase s := by
    simpa only [Finset.singleton_subset_iff,Finset.mem_erase] using And.intro ordinary hy
  have d := budget pr hs use3 E only (fun z hz => by
    have eq := Finset.mem_singleton.mp hz
    exact eq ▸ least_has_no_child pr hy least)
  have odd := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := odd; omega
  apply step_shape px x2 x3 even
  simpa using d

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- Removing a listed prime from the balance consumes its odd successor
    divisors and introduces that prime as a fresh endpoint. -/
theorem successor_balance {a c D p k j : ℕ} {P X U : Finset ℕ}
    (hp : p∈P) (newp : p∉X) (sub : U⊆X) (budget : j≤c)
    (pos : ∀q∈X,0<q) (shape : p+1=2^k*3^j*(∏q∈U,q))
    (E : (2^a+1)*D*(∏q∈P,(q+1)) = 2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) :
    let X' := insert p (X \ U)
    (2^a+1)*(D*2^k)*(∏q∈P.erase p,(q+1)) =
      2^(a+1)*(3^(c-j+1)*(∏f∈X',f))*(∏q∈P.erase p,q) := by
  classical
  intro X'
  have fresh : p∉X \ U := fun h => newp (Finset.mem_sdiff.mp h).1
  have prodX : (∏f∈X',f)=p*∏f∈X \ U,f := Finset.prod_insert fresh
  have expo : 3^(c+1) = 3^j*3^(c-j+1) := by
    rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase P (fun q=>q+1) hp,←Finset.mul_prod_erase P (fun q=>q) hp,
      shape,expo,←Finset.prod_sdiff (f:=fun q=>q) sub] at E
  have denpos : 0 < 3^j * (∏q∈U,q) := Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun q h => pos q (sub h)))
  rw [prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- Any nonnegative set of endpoint prices and a price per unit of 3-adic
    valuation give an upper bound on the combined weight of the leaves. -/
theorem price_bound {S X : Finset ℕ} {c : ℕ} {rate : ℚ}
    {charge : ℕ → ℕ} {uses : ℕ → Finset ℕ} {weight price : ℕ → ℚ}
    (rate0 : 0≤rate) (price0 : ∀f∈X,0≤price f)
    (within : ∀y∈S,uses y⊆X)
    (unique : ∀f∈X,∀y∈S,∀z∈S,f∈uses y → f∈uses z → y=z)
    (total : (∑y∈S,charge y) ≤ c)
    (localBound : ∀y∈S,weight y ≤ (charge y:ℚ)*rate+∑f∈uses y,price f) :
    (∑y∈S,weight y) ≤ (c:ℚ)*rate+∑f∈X,price f := by
  classical
  have rows (y) (hy:y∈S) : (∑f∈uses y,price f) =
      ∑f∈X,if f∈uses y then price f else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun h => ⟨within y hy h,h⟩,fun h => h.2⟩
  have cols (f) (hf:f∈X) : (∑y∈S,if f∈uses y then price f else 0) ≤ price f := by
    rw [←Finset.sum_filter]
    have card : (S.filter (fun y => f∈uses y)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun y hy z hz =>
        unique f hf y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
          (mem_filter.mp hy).2 (mem_filter.mp hz).2)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (price0 f hf)).trans_eq (one_mul _)
  have endpoints : (∑y∈S,∑f∈uses y,price f) ≤ ∑f∈X,price f := by
    simp_rw [Finset.sum_congr rfl rows, Finset.sum_comm (s:=S) (t:=X)]
    exact Finset.sum_le_sum cols
  have numeric : (∑y∈S,(charge y:ℚ)) ≤ (c:ℚ) := by exact_mod_cast total
  calc
    (∑y∈S,weight y) ≤ ∑y∈S,((charge y:ℚ)*rate+∑f∈uses y,price f) :=
      Finset.sum_le_sum localBound
    _ ≤ (c:ℚ)*rate+∑f∈X,price f := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right numeric rate0) endpoints

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- A distinguished prime either has the exact short shape tested by the
    generator, or exceeds six times the lower bound, minus one. -/
theorem seed_alternatives {a c D s m : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (x2 : 2∉X) (x3 : 3∉X) (hs : s∈P)
    (res : s%2097152=1) (mod3 : s%3=2) (floorP : ∀q∈P,m≤q)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) :
    6*m ≤ s+1 ∨ ∃ j : ℕ,1≤j ∧ j≤c+1 ∧
      s+1=2*3^j*(∏f∈X.filter (fun f=>f∣s+1),f) := by
  classical
  have even : 2∣s+1 := by omega
  have div3 : 3∣s+1 := by omega
  by_cases child : ∃q∈P,q∣s+1
  · left
    obtain ⟨q,hq,dq⟩ := child
    have q2 : q≠2 := by have := (pr q hq).2; omega
    have q3 : q≠3 := by have := (pr q hq).2; omega
    have cp : q.Coprime (2*3) :=
      ((Nat.coprime_primes (pr q hq).1 Nat.prime_two).mpr q2).mul_right
        ((Nat.coprime_primes (pr q hq).1 Nat.prime_three).mpr q3)
    have dd : 2*3∣s+1 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd even div3
    have le := Nat.le_of_dvd (Nat.succ_pos s) (cp.mul_dvd_of_dvd_of_dvd dq dd)
    have := floorP q hq
    omega
  · right
    let t := (s+1)/2^((s+1).factorization 2)
    have dt : t∣s+1 := Nat.ordCompl_dvd _ _
    have no : ¬2∣t := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero s)
    have c2 := ((Nat.prime_two.coprime_iff_not_dvd.mpr no).symm).pow_right (a+1)
    have cP : t.Coprime (∏q∈P,q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact ((pr q hq).1.coprime_iff_not_dvd.mpr
        (fun d => child ⟨q,hq,d.trans dt⟩)).symm
    have d := (dt.trans (Finset.dvd_prod_of_mem (fun q=>q+1) hs)).mul_left ((2^a+1)*D)
    rw [E] at d
    have oddPart := c2.dvd_of_dvd_mul_left (cP.dvd_of_dvd_mul_right d)
    obtain ⟨k,j,kp,jb,eq⟩ := step_shape px x2 x3 even oddPart
    have k1 : k=1 := by
      by_contra! other
      have le : 2≤k := by omega
      have four : 4∣s+1 := eq ▸
        (((pow_dvd_pow 2 le).mul_right (3^j)).mul_right _)
      omega
    have j1 : 1≤j := by
      by_contra! none
      have j0 : j=0 := by omega
      rw [j0,k1,pow_one,pow_zero,mul_one] at eq
      rw [eq] at div3
      have hit := (Nat.prime_three.dvd_mul.mp div3).resolve_left (by decide)
      obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hit
      have f3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (px f (mem_filter.mp hf).1)).mp df
      exact x3 (f3 ▸ (mem_filter.mp hf).1)
    exact ⟨j,j1,jb,by simpa [k1] using eq⟩

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- The integer divisibility budget supplies the two packing constraints:
    total 3-adic charge and disjoint endpoint masks. -/
theorem allocation {S X : Finset ℕ} {c : ℕ} {u : ℕ → ℕ}
    (nonzero : ∀q∈S,u q≠0)
    (prime : ∀f∈X,f.Prime) (no3 : 3∉X)
    (mass : (∏q∈S,u q) ∣ 3^c*(∏f∈X,f)) :
    (∑q∈S,(u q).factorization 3) ≤ c ∧
    ∀f∈X,∀q∈S,∀r∈S,f∣u q → f∣u r → q=r := by
  classical
  have xNZ : (∏f∈X,f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (prime f hf).ne_zero)
  have uNZ : (∏q∈S,u q) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have cNZ : (3:ℕ)^c ≠ 0 := by positivity
  have bounded := (Nat.factorization_le_iff_dvd uNZ (Nat.mul_ne_zero cNZ xNZ)).mpr mass
  have cop3 : ¬3∣∏f∈X,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime f hf)).mp df
    exact no3 (eq ▸ hf)
  constructor
  · have b := bounded 3
    rw [Nat.factorization_prod_apply nonzero,Nat.factorization_mul cNZ xNZ,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop3] at b
    simpa [Nat.factorization_pow, Nat.prime_three.factorization_self] using b
  · have sq : Squarefree (∏f∈X,f) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
        (fun p hp => (prime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
    intro f hf q hq r hr dq dr
    by_contra diff
    have sub : ({q,r}:Finset ℕ)⊆S := by simp [insert_subset_iff,hq,hr]
    have both : f*f ∣ ∏y∈S,u y := by
      have d := Finset.prod_dvd_prod_of_subset _ _ u sub
      rw [Finset.prod_pair diff] at d
      exact (Nat.mul_dvd_mul dq dr).trans d
    have c3 := ((Nat.coprime_primes (prime f hf) Nat.prime_three).mpr (fun e=>no3 (e ▸ hf))).pow_right c
    have repeatD := (c3.mul_left c3).dvd_of_dvd_mul_left (both.trans mass)
    exact (Nat.squarefree_iff_prime_squarefree.mp sq f (prime f hf)) repeatD

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- A rational price for each endpoint and one for each remaining factor of
    three can exclude an entire suffix of possible least primes. -/
theorem exclude_by_price {a c D s e : ℕ} {P X : Finset ℕ} {cost : ℕ → ℚ} {rate seedCap : ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x3 : 3∉X)
    (apart : ∀q∈P,q∉X) (hs : s∈P) (seed : s∣2^a+1) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (large : 100≤a) (below : ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1)
    (he : 2≤e) (expFloor : ∀q∈P,∀k:ℕ,q+1=2^k → e≤k)
    (cs : 1/(s:ℚ) ≤ seedCap) (pr0 : ∀f∈X,0≤cost f) (rate0 : 0≤rate)
    (cover : ∀q∈P, q≠s → (∀r∈P,¬r∣q+1) → (¬ ∃ k : ℕ, q+1=2^k) →
      PrimeChainEnvelope.cost 6 2 q ≤ ((((q+1)/2^((q+1).factorization 2))).factorization 3:ℚ)*rate+
        ∑f∈X.filter (fun f=>f∣((q+1)/2^((q+1).factorization 2))),cost f)
    (tooSmall : seedCap+8/(3*((2:ℚ)^e-2))+((c:ℚ)*rate+∑f∈X,cost f) <
      1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100) : False := by
  classical
  let N := insert 3 X
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1, by have := (pr q hq).2; omega⟩
  have nk (p : ℕ) (hp : p.Prime) (d : p∣3^(c+1)*(∏f∈X,f)) : p∈N := by
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨q,hq,dq⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq hp (px q hq)).mp dq
      exact mem_insert_of_mem (eq ▸ hq)
  have positive : 0<3^(c+1)*(∏f∈X,f) := Nat.mul_pos (by positivity) (prod_pos fun f hf => (px f hf).pos)
  have out (q) (hq:q∈P) : q∉N := by
    exact fun h => (mem_insert.mp h).elim (by have := (pr q hq).2; omega) (apart q hq)
  obtain ⟨L,sub,leaf,gap⟩ := PrimeChainEnvelope.forest_gap (Lmax := 6) (depth := 2) (by decide) pp nk positive balance hs (out s hs) seed large below
  let O := L.erase s
  let M := O.filter (fun q => ∃k:ℕ,q+1=2^k)
  let T := O.filter (fun q => ¬ ∃k:ℕ,q+1=2^k)
  have oP (q) (hq:q∈O) := sub (mem_of_mem_erase hq)
  have ot (q) (hq:q∈T) := (mem_filter.mp hq : q∈O ∧ ¬ ∃k:ℕ,q+1=2^k)
  have tP : T⊆P.erase s := fun q h => mem_erase.mpr ⟨ne_of_mem_erase (ot q h).1,oP q (ot q h).1⟩
  have term (q) (hq:q∈T) (r) (hr:r∈P) (d:r∣q+1) : False :=
    out r hr (leaf q (mem_of_mem_erase (ot q hq).1) r (pp r hr).1 (pp r hr).2 d)
  have nz (q) (_:q∈T) : ((q+1)/2^((q+1).factorization 2))≠0 := fun z =>
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)) (by change 2∣((q+1)/2^((q+1).factorization 2)); rw [z]; exact dvd_zero _)
  obtain ⟨charge,one⟩ := allocation nz px x3 (budget pr hs use3 balance tP term)
  let W := fun q : ℕ => PrimeChainEnvelope.cost 6 2 q
  have tB : (∑q∈T,W q) ≤ (c:ℚ)*rate+∑f∈X,cost f := by
    apply price_bound rate0 pr0 (fun q _ => Finset.filter_subset _ X)
      (fun f hf q hq r hr dq dr => one f hf q hq r hr (mem_filter.mp dq).2 (mem_filter.mp dr).2) charge
    intro q hq
    exact cover q (oP q (ot q hq).1) (ne_of_mem_erase (ot q hq).1) (term q hq) (ot q hq).2
  have mB : (∑q∈M,W q) ≤ 8/(3*((2:ℚ)^e-2)) := by
    apply le_trans (b := ∑q∈M,2/((q:ℚ)-1))
    · exact Finset.sum_le_sum fun q hq =>
        PrimeChainEnvelope.cost_le_universal (by decide : 0<6) 2 (pr q (oP q (mem_filter.mp hq).1)).1.two_le
    apply mersenne_excess_sum he
    intro q hq
    obtain ⟨qo,k,eq⟩ := mem_filter.mp hq
    have qP := oP q qo
    have qp := (pr q qP).1
    have big := (pr q qP).2
    have primeK := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by rintro rfl; norm_num at eq; omega) (by convert qp using 1; omega)).2
    have nk2 : k≠2 := by rintro rfl; norm_num at eq; omega
    exact ⟨k,expFloor q qP k eq,primeK.mod_two_eq_one_iff_ne_two.mpr nk2,eq⟩
  have split : (∑q∈M,W q)+(∑q∈T,W q) = ∑q∈O,W q := sum_filter_add_sum_filter_not ..
  let v (q : ℕ) : ℚ := if q=s then 1/(q:ℚ) else W q
  have so : (∑q∈O,v q)=(∑q∈O,W q) := sum_congr rfl (fun q h=> by simp [v,ne_of_mem_erase h])
  have all : (∑q∈L,v q) ≤ seedCap + ∑q∈O,W q := by
    by_cases sl : s∈L
    · rw [←Finset.add_sum_erase L v sl]
      change v s + (∑q∈O,v q) ≤ _
      rw [so]
      exact add_le_add (by simpa [v] using cs) le_rfl
    · have oeq : O=L := Finset.erase_eq_of_notMem sl
      rw [←oeq,so]
      have z : 0≤1/(s:ℚ) := by positivity
      linarith
  change _ ≤ ∑q∈L,v q at gap
  linarith only [gap,all,split,mB,tB,tooSmall]

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- For a terminal, identify exactly the two resource coordinates used in
    the finite enumeration and bound the dyadic exponent by the window. -/
theorem terminal_coordinates {a c D s y H : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (ordinary : y≠s) (terminal : ∀q∈P,¬q∣y+1) (small : y≤H) :
    let j := (((y+1)/2^((y+1).factorization 2))).factorization 3
    let U := X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2)))
    ∃ k : ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f) := by
  classical
  dsimp only
  have sub : ({y}:Finset ℕ)⊆P.erase s := singleton_subset_iff.mpr (mem_erase.mpr ⟨ordinary,hy⟩)
  have mass := budget pr hs use3 balance sub (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have rd : ((y+1)/2^((y+1).factorization 2)) ∣ 3^c*(∏f∈X,f) := by simpa using mass
  have op := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := op; omega
  obtain ⟨k,j,kpos,jbound,shape⟩ := step_shape px x2 x3 even rd
  let U := X.filter (fun f=>f∣y+1)
  have form : y+1=2^k*(3^j*(∏f∈U,f)) := by simpa [U,mul_assoc] using shape
  have noPower (t) (ht:t.Prime) (missing:t∉X) : ¬t∣∏f∈U,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (ht.prime.dvd_finsetProd_iff _).mp d
    have fx := (mem_filter.mp hf).1
    exact missing (((Nat.prime_dvd_prime_iff_eq ht (px f fx)).mp df) ▸ fx)
  have odd : ¬2∣3^j*(∏f∈U,f) := fun d => (Nat.prime_two.dvd_mul.mp d).elim
    (fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)) (noPower 2 Nat.prime_two x2)
  have om : ((y+1)/2^((y+1).factorization 2)) = 3^j*(∏f∈U,f) := by
    rw [form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz : (∏f∈U,f)≠0 := prod_ne_zero_iff.mpr (fun f hf => (px f (mem_filter.mp hf).1).ne_zero)
  have jm : (((y+1)/2^((y+1).factorization 2))).factorization 3=j := by
    rw [om,Nat.factorization_mul (by positivity) unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (noPower 3 Nat.prime_three x3)]
    simp [Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um : X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2))) = U := by
    ext f
    simp only [U,mem_filter]
    constructor
    · rintro ⟨fx,fd⟩
      exact ⟨fx,fd.trans (Nat.ordCompl_dvd _ _)⟩
    · rintro ⟨fx,fd⟩
      have cp : f.Coprime 2 := (Nat.coprime_primes (px f fx) Nat.prime_two).mpr (fun e=>x2 (e ▸ fx))
      rw [form] at fd
      exact ⟨fx,om ▸ (cp.pow_right k).dvd_of_dvd_mul_left fd⟩
  have posR : 0<3^j*(∏f∈U,f) := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero unz)
  have l : 2^k≤H+1 := (Nat.le_mul_of_pos_right _ posR).trans (form ▸ (by omega : y+1≤H+1))
  rw [jm,um]
  exact ⟨k,kpos,(Nat.le_log2 (by omega)).mpr l,jbound,mem_powerset.mpr (filter_subset _ _),
    by simpa [mul_assoc] using form⟩

end SeventeenFrontier



namespace SeventeenFrontier
open Finset

/-- A non-Mersenne terminal spends either a unit of 3 or an endpoint. -/
theorem terminal_spends {y c : ℕ} {X : Finset ℕ}
    (px : ∀f∈X,f.Prime) (nonM : ¬∃ k : ℕ,y+1=2^k)
    (ledger : ((y+1)/2^((y+1).factorization 2)) ∣ 3^c*(∏f∈X,f)) :
    1≤(((y+1)/2^((y+1).factorization 2))).factorization 3 ∨ ∃f∈X,f∣((y+1)/2^((y+1).factorization 2)) := by
  have nz : ((y+1)/2^((y+1).factorization 2))≠0 := fun eq => (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))
    (by change 2∣((y+1)/2^((y+1).factorization 2)); rw [eq]; exact dvd_zero _)
  have ne : ((y+1)/2^((y+1).factorization 2))≠1 := by
    intro eq
    apply nonM
    refine ⟨(y+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (y+1) 2
    change 2^((y+1).factorization 2)*((y+1)/2^((y+1).factorization 2)) = y+1 at h
    simpa [eq] using h.symm
  let f := (((y+1)/2^((y+1).factorization 2))).minFac
  have pf := Nat.minFac_prime ne
  have fd : f∣((y+1)/2^((y+1).factorization 2)) := Nat.minFac_dvd _
  rcases pf.dvd_mul.mp (fd.trans ledger) with d|d
  · have eq : f=3 := (Nat.prime_dvd_prime_iff_eq pf Nat.prime_three).mp (pf.dvd_of_dvd_pow d)
    exact Or.inl (Nat.prime_three.factorization_pos_of_dvd nz (eq ▸ fd))
  · obtain ⟨g,hg,dg⟩ := (pf.prime.dvd_finsetProd_iff _).mp d
    have eq : f=g := (Nat.prime_dvd_prime_iff_eq pf (px g hg)).mp dg
    exact Or.inr ⟨f,eq ▸ hg,fd⟩

/-- Finite window checks and a single price for each out-of-window resource
    suffice for the universal terminal predicate in the pruning theorem. -/
theorem terminal_price_from_window {a c D s lo H y : ℕ} {P X : Finset ℕ}
    {rate cut : ℚ} {price : ℕ→ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (cut0 : 0≤cut) (cr : cut≤rate) (cp : ∀f∈X,cut≤price f)
    (tail : ∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite : ∀ k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,
      let q := 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ) → lo≤q → q≤H → q.Prime → (j:ℕ)≠0 ∨ U.Nonempty →
        PrimeChainEnvelope.cost 6 2 q ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (ordinary : y≠s) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    PrimeChainEnvelope.cost 6 2 y ≤ ((((y+1)/2^((y+1).factorization 2))).factorization 3:ℚ)*rate +
      ∑f∈X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2))),price f := by
  classical
  let U := X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2)))
  let j := (((y+1)/2^((y+1).factorization 2))).factorization 3
  have st : ({y}:Finset ℕ)⊆P.erase s := singleton_subset_iff.mpr (mem_erase.mpr ⟨ordinary,hy⟩)
  have ledger := budget pr hs use3 balance st (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have used := terminal_spends px nonM (by simpa using ledger)
  by_cases small : y≤H
  · obtain ⟨k,kg,kH,jc,us,sh⟩ := terminal_coordinates pr px x2 x3 hs use3 balance hy ordinary terminal small
    have z : 2^k*3^j*(∏f∈U,f)-1=y := by change y+1=2^k*3^j*(∏f∈U,f) at sh; omega
    have check := finite ⟨k,by omega⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
    dsimp only at check
    rw [z] at check
    apply check kg floorY small (pr y hy).1
    rcases used with h|⟨f,hf,d⟩
    · exact Or.inl (Nat.ne_of_gt h)
    · exact Or.inr ⟨f,mem_filter.mpr ⟨hf,d⟩⟩
  · have r0 := cut0.trans cr
    have prices (f) (hf:f∈U) : 0≤price f := cut0.trans (cp f (mem_filter.mp hf).1)
    have sum0 : 0≤∑f∈U,price f := sum_nonneg prices
    apply ((PrimeChainEnvelope.cost_le_universal (by decide : 0 < 6) 2 (pr y hy).1.two_le).trans (tail y (by omega))).trans
    rcases used with h|⟨f,hf,df⟩
    · have hj : (1:ℚ)≤(j:ℚ) := by exact_mod_cast h
      have large := mul_le_mul_of_nonneg_right hj r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith
    · have hfU : f∈U := mem_filter.mpr ⟨hf,df⟩
      have large := Finset.single_le_sum prices hfU
      have jpos : 0≤(j:ℚ)*rate := mul_nonneg (by positivity) r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith [cp f hf]

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

set_option maxHeartbeats 1800000 in
theorem finite_cut {b c D z H e : ℕ} {X : Finset ℕ} {cost : ℕ→ℚ} {rate : ℚ}
    (he : 2 ≤ e)
    (Hmin : 2 ≤ H)
    (affordable : ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1)
    (charge_base : 2/((H:ℚ)-1) ≤ rate)
    (endpoint_base : ∀f∈X,2/((H:ℚ)-1) ≤ cost f)
    (noSmallMersenne : ∀k : Fin e,let q:=2^k.val-1
    q<z ∨ ¬q.Prime ∨ q∈({31,61}:Finset ℕ))
    (noSeed : ∀j : Fin (c+2),∀U∈X.powerset,let q:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U
    1 ≤ j.val → z ≤ q → q ≤ H → q%2097152=1 → q.Prime → False)
    (priced : ∀k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,let q:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) k j U
    1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
      PrimeChainEnvelope.cost 6 2 q ≤ (j.val:ℚ)*rate+∑f∈U,cost f)
    (close : (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ) + (8:ℚ)/(3*((2:ℚ)^e-2))+
      ((c:ℚ)*rate+∑f∈X,cost f) < 1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100)
    {a s : ℕ} {P : Finset ℕ}
    (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({31,61}:Finset ℕ))
    (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
    (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
    (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (allBig : ∀q∈P,z ≤ q) : False := by
  classical
  have pr (q) (hq:q∈P) := And.intro (primes q hq).1 (primes q hq).2.1
  have px (q) (hq:q∈X) := (endpoints q hq).1
  have x2 : 2∉X := fun hx=>by have := (endpoints 2 hx).2.1; omega
  have x3 : 3∉X := fun hx=>by have := (endpoints 3 hx).2.1; omega
  have apart (q) (hq:q∈P) : q∉X := fun qx => (Nat.not_le_of_lt (above q hq)) (endpoints q qx).2.2
  have use3 : 3∣s+1 := by clear * - seed_mod; omega
  have expBound (q) (hq:q∈P) (k:ℕ) (eq:q+1=2^k) : e ≤ k := by
    by_contra! smaller
    have test := noSmallMersenne ⟨k,smaller⟩
    dsimp only at test
    rw [show 2^k-1=q by omega] at test
    exact test.elim (Nat.not_lt_of_ge (allBig q hq))
      (fun h=>h.elim (fun np=>np (pr q hq).1) ((primes q hq).2.2))
  have sBound : max 2097153 (min H (6*z-1)) ≤ s := by
    apply max_le seed_floor
    rcases seed_alternatives pr px x2 x3 seed_mem seed_res seed_mod allBig balance with h|⟨j,jp,jc,sh⟩
    · exact (min_le_right _ _).trans (by omega)
    · by_contra! bad
      let U := X.filter (fun f=>f∣s+1)
      have eq : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U=s := by
        change s+1=2*3^j*(∏f∈U,f) at sh
        dsimp only
        rw [pow_one,←sh]; omega
      have test := noSeed ⟨j,by omega⟩ U (mem_powerset.mpr (filter_subset _ _))
      dsimp only at test
      dsimp only at eq
      rw [eq] at test
      exact test jp (allBig _ seed_mem) (bad.le.trans (min_le_left _ _)) seed_res (pr _ seed_mem).1
  have sPos : (0:ℚ)< (max 2097153 (min H (6*z-1)):ℕ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0<2097153) (le_max_left 2097153 (min H (6*z-1))))
  have seedCap : 1/(s:ℚ) ≤ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ) :=
    one_div_le_one_div_of_le sPos (by exact_mod_cast sBound)
  have den : 0<(H:ℚ)-1 := by
    have lb : (2:ℚ) ≤ H := by exact_mod_cast Hmin
    linarith
  have cut0 : 0 ≤ 2/((H:ℚ)-1) := by positivity
  apply exclude_by_price pr px x3 apart seed_mem seed_div use3 balance large
    affordable he expBound seedCap (fun f hf=>cut0.trans (endpoint_base f hf))
    (cut0.trans charge_base) _ close
  intro y hy neq term nonM
  apply terminal_price_from_window pr px x2 x3 seed_mem use3 balance cut0
    charge_base endpoint_base _ priced hy neq term nonM (allBig y hy)
  intro q lh
  have qt : (H:ℚ)<q := by exact_mod_cast lh
  rw [div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) den]
  linarith

theorem full_cut {b c D : ℕ} {X : Finset ℕ}
    (full : 2*(3^(c+1)*(∏f∈X,f)) ≤ D) {a s : ℕ} {P : Finset ℕ}
    (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({31,61}:Finset ℕ))
    (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
    (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
    (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) : False := by
  let K := 3^(c+1)*(∏f∈X,f)
  have kp : 0<K := Nat.mul_pos (by positivity) (prod_pos (fun f hf => (endpoints f hf).1.pos))
  have pp : 0<∏q∈P,q := prod_pos (fun q hq=>(primes q hq).1.pos)
  have greater : 2^a*(2*K) < (2^a+1)*D :=
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega : 0<2*K)).trans_le
      (Nat.mul_le_mul_left _ full)
  have lifts : (∏q∈P,q) ≤ ∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  have strict := (Nat.mul_lt_mul_of_pos_right greater pp).trans_le
    (Nat.mul_le_mul_left _ lifts)
  have bal := balance
  change (2^a+1)*D*(∏q∈P,(q+1)) = 2^(a+1)*K*(∏q∈P,q) at bal
  rw [bal,pow_succ] at strict
  simpa only [mul_assoc,lt_self_iff_false] using strict

end SeventeenFrontier

open Finset

namespace SeventeenCertificate

def ordinary (k j : ℕ) (U : Finset ℕ) : ℕ := 2^k*3^j*(∏f∈U,f)-1

abbrev Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop

def Step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({31,61}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=ordinary 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=ordinary k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   PrimeChainEnvelope.cost 6 2 q ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=ordinary k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({31,61}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))


abbrev State := ℕ × ℕ × ℕ × Finset ℕ
def Forest : Family
  | 0 => fun _ _ _ _ => False
  | n+1 => fun b c D X => Step (fun _ => Forest n) n b c D X

def Composite (ds : List ℕ) (q : ℕ) : Prop :=
  q < 2 ∨ ∃ d∈ds, 1 < d ∧ d < q ∧ q%d = 0

instance (ds : List ℕ) (q : ℕ) : Decidable (Composite ds q) := by
  unfold Composite
  infer_instance

theorem prime_survives (ds : List ℕ) {q : ℕ} (hp : q.Prime) : ¬ Composite ds q := by
  rintro (hlt | ⟨d,_,hlo,hhi,hd⟩)
  · exact (not_lt_of_ge hp.two_le) hlt
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega

def Local (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1
    q<z ∨ q∈({31,61}:Finset ℕ) ∨ Composite ds q) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=ordinary 1 j U
    1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite ds q) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=ordinary k j U
    1 ≤ k.val → z ≤ q → q ≤ H → j.val≠0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f ∨ Composite ds q ∨ PrimeChainEnvelope.cost 6 2 q ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
    ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=ordinary k j U
    1 ≤ k.val → b<y → y<z → y∉({31,61}:Finset ℕ) →
    (y,c-j.val,D*2^k.val,insert y (X \ U)) ∈ kids ∨ Composite ds y

set_option synthInstance.maxSize 2048 in
instance (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) :
    Decidable (Local ds b c D X z H e cost rate kids) := by
  dsimp only [Local]
  infer_instance

theorem verified {l b c D z H e : ℕ} {X : Finset ℕ} (ds : List ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State)
    (h : Local ds b c D X z H e cost rate kids)
    (next : ∀ s∈kids, Forest l s.1 s.2.1 s.2.2.1 s.2.2.2) :
    Forest (l+1) b c D X := by
  change Step Forest l b c D X
  obtain ⟨he,hH,hr,hbase,hprice,hm,hd,hfee,hgap,hkid⟩ := h
  right
  refine ⟨z,H,e,cost,rate,he,hH,hr,hbase,hprice,?_,?_,?_,hgap,?_⟩
  · intro k
    rcases hm k with ha|ha|ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl (fun hp => prime_survives ds hp ha))
  · dsimp only
    intro j U hU hj hlo hhi hmod hp
    exact prime_survives ds hp (hd j U hU hj hlo hhi hmod)
  · dsimp only
    intro k j U hU hk hlo hhi hp hordinary
    rcases hfee k j U hU hk hlo hhi hordinary with cheap | excluded | sharp
    · exact (PrimeChainEnvelope.cost_le_universal (by decide : 0 < 6) 2 hp.two_le).trans cheap
    · exact (prime_survives ds hp excluded).elim
    · exact sharp
  · dsimp only
    intro k j U hU hk hlo hhi hp hn
    exact next _ ((hkid k j U hU hk hlo hhi hn).resolve_right (prime_survives ds hp))

theorem enough {l b c D : ℕ} {X : Finset ℕ} (h : 2*(3^(c+1)*(∏f∈X,f)) ≤ D) :
    Forest (l+1) b c D X :=
  Or.inl h

open SeventeenFrontier

set_option maxHeartbeats 2400000 in
theorem sound {l b c D : ℕ} {X : Finset ℕ} (w : Forest l b c D X) :
    ∀ {a s : ℕ} {P : Finset ℕ}
  (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({31,61}:Finset ℕ))
  (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
  (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
  (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
  (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)), False := by
  induction l generalizing b c D X with
  | zero => exact False.elim (show False from w)
  | succ l ih =>
    intro a s P large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
    rcases w with full | ⟨z,H,e,cost,rate,he,hH,aff,cr,ce,me,se,tab,cl,sub⟩
    · exact full_cut full large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
    have tail : (∀q∈P,z ≤ q) → False := by
      apply finite_cut he hH aff cr ce me _ tab cl large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
      intro j U hu
      dsimp only
      intro jp lo hi res
      exact se j U hu jp ((min_le_right _ _).trans lo) (hi.trans (le_max_right _ _)) res
    have noSeed (j : Fin (c+2)) (U : Finset ℕ) (hu : U∈X.powerset) :
        let y:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U
        1 ≤ j.val → b<y → y<z → y%2097152=1 → ¬y.Prime := by
      dsimp only
      intro jp lo hi res
      exact se j U hu jp ((min_le_left _ _).trans lo) ((Nat.le_pred_of_lt hi).trans (le_max_left _ _)) res
    let p := P.min' ⟨s,seed_mem⟩
    have pm : p∈P := P.min'_mem _
    have least (q) (hq:q∈P) : p ≤ q := P.min'_le q hq
    have small : p<z := by
      by_contra! h
      exact tail (fun q hq => h.trans (least q hq))
    have gt := above p pm
    have pr (q) (hq:q∈P) := And.intro (primes q hq).1 (primes q hq).2.1
    have px (f) (hf:f∈X) := (endpoints f hf).1
    have no2 : 2∉X := fun h => (by have hh := (endpoints 2 h).2.1; exact (by decide : ¬3<2) hh)
    have no3 : 3∉X := fun h => (by exact (lt_irrefl _) (endpoints 3 h).2.1)
    have use3 : 3∣s+1 := by clear * - seed_mod; omega
    by_cases isSeed : p=s
    · have m (q) (hq:q∈P) : s ≤ q := isSeed ▸ least q hq
      rcases seed_alternatives pr px no2 no3 seed_mem seed_res seed_mod m balance with bad|⟨j,jp,jc,sh⟩
      · clear * - bad seed_floor; omega
      · let U := X.filter (fun f=>f∣s+1)
        have y : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U=s := by
          change s+1=2*3^j*(∏f∈U,f) at sh
          dsimp only
          rw [pow_one,←sh]; omega
        have bad := noSeed ⟨j,by omega⟩ U (mem_powerset.mpr (filter_subset _ _))
        dsimp only at bad
        dsimp only at y
        rw [y,←isSeed] at bad
        exact bad jp gt small (isSeed ▸ seed_res) (pr p pm).1
    · obtain ⟨k,kp,kz,jc,us,sh⟩ := terminal_coordinates pr px no2 no3 seed_mem use3 balance
          pm isSeed (least_has_no_child pr pm least) (Nat.le_of_lt small)
      let j := (((p+1)/2^((p+1).factorization 2))).factorization 3
      let U := X.filter (fun f=>f∣((p+1)/2^((p+1).factorization 2)))
      have shape : p+1=2^k*3^j*(∏f∈U,f) := sh
      have y : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) k j U=p := by dsimp only; rw [←shape]; omega
      have next := sub ⟨k,Nat.lt_succ_of_le kz⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
      dsimp only [ordinary] at next
      dsimp only at y
      rw [y] at next
      have child := next kp gt small (pr p pm).1 (primes p pm).2.2
      have fresh : p∉X := fun h => (Nat.not_le_of_lt gt) (endpoints p h).2.2
      refine ih child (a:=a) (P:=P.erase p) (s:=s) large (fun q hq=>primes q (mem_of_mem_erase hq))
        (fun q hq => lt_of_le_of_ne (least q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm)
        ?_ (mem_erase.mpr ⟨Ne.symm isSeed,seed_mem⟩) seed_div seed_mod seed_res seed_floor ?_
      · intro f hf
        rcases mem_insert.mp hf with rfl|h
        · exact ⟨(pr p pm).1,(pr p pm).2,le_rfl⟩
        · have hX := endpoints f (mem_sdiff.mp h).1
          exact ⟨hX.1,hX.2.1,hX.2.2.trans (Nat.le_of_lt gt)⟩
      · exact successor_balance pm fresh (mem_powerset.mp us) jc
          (fun f h => (px f h).pos) shape balance


/-- A compact certificate reuses named states when several branches meet. -/
abbrev Good (l : ℕ) (s : State) : Prop := Forest l s.1 s.2.1 s.2.2.1 s.2.2.2

private def prices (xs : List (ℕ × ℚ)) (fallback : ℚ) (p : ℕ) : ℚ :=
  match xs with
  | [] => fallback
  | (x,w)::rest => if p=x then w else prices rest fallback p

private theorem replay {l : ℕ} {s : State} (z H e : ℕ) (ds : List ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State)
    (localCheck : Local ds s.1 s.2.1 s.2.2.1 s.2.2.2 z H e cost rate kids)
    (next : ∀ t ∈ kids, Good l t) : Good (l+1) s :=
  verified ds cost rate kids localCheck next

private theorem emptyChildren {l : ℕ} : ∀ t ∈ ([] : List State), Good l t := by simp

private theorem addChild {l : ℕ} {s : State} {xs : List State}
    (first : Good l s) (tail : ∀ t ∈ xs, Good l t) :
    ∀ t ∈ s :: xs, Good l t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact first
  · exact tail t h


private theorem small_prime : ∀ q : Fin 20, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
    q.val ∈ ({5,7,11,13,17,19,31,61} : Finset ℕ) := by decide

set_option maxHeartbeats 1600000 in
theorem from_root (root : Good 24 (19,0,262144,({11,13,17,19}:Finset ℕ))) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H2 := by
  classical
  refine ⟨0,?_⟩
  intro m r t Q hm hdiv hr hr3 hr2 hrt members _ balance
  exfalso
  have hm100 : 100 ≤ m := (by decide : 100 ≤ 1048576).trans
    (Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 64) hm) hdiv)
  have hrlo : 2097153 ≤ r := by
    clear * - hr hr2
    by_contra! small
    have h1 : r = 1 := by omega
    exact hr.ne_one h1
  have hrQ : r ∉ Q := fun h => (members r h).2.2.2.1 rfl
  let P := insert r Q
  have aboveQ (q : ℕ) (hq : q ∈ Q) : 19 < q := by
    obtain ⟨hp,h2,h3,_,hbad⟩ := members q hq
    by_contra! small
    exact hbad (small_prime ⟨q,Nat.lt_succ_of_le small⟩ hp h2 h3)
  have pr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 3 < p ∧ p ∉ ({31,61}:Finset ℕ) := by
    rcases mem_insert.mp hp with rfl|h
    · refine ⟨hr,lt_of_lt_of_le (by decide : 3 < 2097153) hrlo,?_⟩
      have h31 : p ≠ 31 := ne_of_gt (lt_of_lt_of_le (by decide : 31 < 2097153) hrlo)
      have h61 : p ≠ 61 := ne_of_gt (lt_of_lt_of_le (by decide : 61 < 2097153) hrlo)
      simp [h31,h61]
    · have hs : ({31,61}:Finset ℕ) ⊆ {5,7,11,13,17,19,31,61} := by decide
      exact ⟨(members p h).1,lt_trans (by decide : 3 < 19) (aboveQ p h),fun he => (members p h).2.2.2.2 (hs he)⟩
  have above (q : ℕ) (hq : q ∈ P) : 19 < q := by
    rcases mem_insert.mp hq with rfl|h
    · exact lt_of_lt_of_le (by decide : 19 < 2097153) hrlo
    · exact aboveQ q h
  have ends : ∀ f ∈ ({11,13,17,19}:Finset ℕ), f.Prime ∧ 3 < f ∧ f ≤ 19 := by decide
  have bal : (2^m+1)*262144*(∏p∈P,(p+1)) =
      2^(m+1)*(3^(0+1)*(∏f ∈ ({11,13,17,19}:Finset ℕ),f))*(∏p∈P,p) := by
    have k : 3^(0+1)*(∏f ∈ ({11,13,17,19}:Finset ℕ),f) = 138567 := by decide
    simp only [P,prod_insert hrQ,k]
    calc
      (2^m+1)*262144*((r+1)*∏p∈Q,(p+1)) =
          r*(262144*(2^m+1+t)*(∏p∈Q,(p+1))) := by rw [←hrt]; ring
      _ = _ := by rw [balance]; ring
  exact sound root hm100 pr above ends (mem_insert_self _ _) ⟨t,hrt.symm⟩ hr3 hr2 hrlo bal

end SeventeenCertificate


/-! Structurally recursive sorting for the short lists of prime endpoints. -/
namespace ResidualEndpointOrder

variable (r : ℕ → ℕ → Prop) [DecidableRel r] [IsTrans ℕ r] [Std.Antisymm r] [Std.Total r]

def ordered (s : Multiset ℕ) : List ℕ :=
  Quot.liftOn s (List.insertionSort r) fun a b perm =>
    ((List.perm_insertionSort r a).trans (perm.trans (List.perm_insertionSort r b).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort r a) (List.pairwise_insertionSort r b)

theorem agrees (s : Multiset ℕ) : ordered r s = s.sort r := by
  refine Quot.inductionOn s ?_
  intro xs
  exact (List.mergeSort_eq_insertionSort r xs).symm

def ascending (X : Finset ℕ) : List ℕ := ordered (·≤·) X.val
def descending (X : Finset ℕ) : List ℕ := ordered (·≥·) X.val

theorem descending_eq (X : Finset ℕ) : descending X = X.sort (·≥·) :=
  agrees (·≥·) X.val


end ResidualEndpointOrder


/-! Exact exponent intervals for testing an ordinary prime of the form
  2^k * 3^j * product(U) - 1. -/
open Finset
open SeventeenCertificate

namespace ResidualExponentWindow

def rowBase (j : ℕ) (U : Finset ℕ) : ℕ := 3^j * ∏ f∈U, f
def rowLog (lo v : ℕ) : ℕ := ((lo+1)/v).log2
def lower (lo v : ℕ) : ℕ := max 1 (rowLog lo v)

private theorem log_le {a b : ℕ} (h : a≤b) : a.log2≤b.log2 := by
  by_cases zero : a=0
  · simp [zero]
  · apply (Nat.le_log2 (by omega : b≠0)).mpr
    exact (Nat.log2_self_le zero).trans h

theorem bounds {lo hi v k : ℕ} (hv : 0<v) (hk : 1≤k)
    (small : lo≤2^k*v-1) (big : 2^k*v-1≤hi) :
    lower lo v ≤ k ∧ k ≤ rowLog hi v := by
  have pos : 0<2^k*v := Nat.mul_pos (by positivity) hv
  have small' : lo+1 ≤ 2^k*v := by omega
  have big' : 2^k*v ≤ hi+1 := by omega
  have h₁ : (lo+1)/v ≤ 2^k := by
    simpa only [Nat.mul_div_cancel _ hv] using (Nat.div_le_div_right small' : (lo+1)/v ≤ 2^k*v/v)
  have h₂ := (Nat.le_div_iff_mul_le hv).mpr big'
  exact ⟨max_le hk (by simpa only [rowLog,Nat.log2_two_pow] using log_le h₁),
    by simpa only [rowLog,Nat.log2_two_pow] using log_le h₂⟩

def InWindow (lo hi v : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ i : Fin (rowLog hi v + 1 - lower lo v), P (lower lo v + i.val)

instance (lo hi v : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Decidable (InWindow lo hi v P) := by unfold InWindow; infer_instance

theorem checked {lo hi v k : ℕ} {P : ℕ → Prop} (hv : 0<v) (hk : 1≤k)
    (small : lo≤2^k*v-1) (big : 2^k*v-1≤hi) (passed : InWindow lo hi v P) : P k := by
  obtain ⟨low,high⟩ := bounds hv hk small big
  have r := passed ⟨k-lower lo v, by omega⟩
  rwa [show lower lo v+(k-lower lo v)=k by omega] at r

def priceCut (H : ℕ) (price : ℚ) : ℕ :=
  if 0 < price then min H (⌈2/price⌉₊ + 1) else H

theorem above_price {H q : ℕ} {price : ℚ} (within : q≤H) (above : priceCut H price < q) :
    2/((q:ℚ)-1) ≤ price := by
  by_cases hp : 0 < price
  · have lt : min H (⌈2/price⌉₊ + 1) < q := by simpa only [priceCut,if_pos hp] using above
    have hi : ⌈2/price⌉₊+1 < q := by
      by_contra! le
      exact (Nat.not_lt_of_ge (le_min within le)) lt
    have ceil_le : ((⌈2/price⌉₊:ℕ):ℚ) + 1 < (q:ℚ) := by exact_mod_cast hi
    have nc : 0 ≤ ((⌈2/price⌉₊:ℕ):ℚ) := by positivity
    have t : (2:ℚ)/price ≤ q-1 := (Nat.le_ceil _).trans (by linarith)
    exact (div_le_iff₀ (by linarith : 0<(q:ℚ)-1)).mpr
      (by simpa only [mul_comm] using (div_le_iff₀ hp).mp t)
  · simp only [priceCut,if_neg hp] at above
    omega

theorem ordinary_eq (k j : ℕ) (U : Finset ℕ) : ordinary k j U = 2^k*rowBase j U-1 := by
  simp only [ordinary,rowBase,Nat.mul_assoc]

end ResidualExponentWindow


/-! Enumerate only endpoint subsets whose product can still lie in the prime
window. Removing a chosen positive endpoint divides the remaining budget. -/
open Finset SeventeenCertificate

namespace ResidualSubsetWindow

def visit : List ℕ → ℕ → List (Finset ℕ)
  | [], _ => [∅]
  | f::fs, cap =>
    visit fs cap ++ if 0<f ∧ f≤cap then (visit fs (cap/f)).map (insert f) else []

theorem visit_complete {fs : List ℕ} {U : Finset ℕ} {cap : ℕ}
    (positive : ∀ f∈fs, 0<f) (inc : ∀ f∈U, f∈fs) (small : (∏ f∈U,f) ≤ cap) :
    U∈visit fs cap := by
  induction fs generalizing U cap with
  | nil =>
    have empty : U=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro f hf
      simpa using inc f hf)
    simp [empty,visit]
  | cons f fs ih =>
    have tail : ∀ y∈fs, 0<y := fun y hy => positive y (List.mem_cons_of_mem _ hy)
    have pf : 0<f := positive f List.mem_cons_self
    by_cases hf : f∈U
    · have sub : ∀ y∈U.erase f, y∈fs := by
        intro y hy
        exact (List.mem_cons.mp (inc y (Finset.mem_of_mem_erase hy))).resolve_left (Finset.ne_of_mem_erase hy)
      have rest : 0 < ∏ y∈U.erase f,y := Finset.prod_pos fun y hy => tail y (sub y hy)
      have mult : f*(∏ y∈U.erase f,y)=∏ y∈U,y := mul_prod_erase U id hf
      have cost : f≤cap := (Nat.le_mul_of_pos_right _ rest).trans (by rw [mult]; exact small)
      have rem : (∏ y∈U.erase f,y)≤cap/f := (Nat.le_div_iff_mul_le pf).mpr
        (by rw [mul_comm, mult]; exact small)
      have child := ih tail sub rem
      simp only [visit,if_pos (And.intro pf cost),List.mem_append,List.mem_map]
      exact Or.inr ⟨U.erase f,child,insert_erase hf⟩
    · have sub : ∀ y∈U, y∈fs := by
        intro y hy
        rcases List.mem_cons.mp (inc y hy) with rfl | same
        · exact (hf hy).elim
        · exact same
      exact List.mem_append_left _ (ih tail sub small)

def choices (X : Finset ℕ) (cap : ℕ) : List (Finset ℕ) :=
  visit (ResidualEndpointOrder.descending X) cap

theorem covered {X U : Finset ℕ} {cap : ℕ} (positive : ∀ f∈X, 0<f)
    (sub : U∈X.powerset) (small : (∏ f∈U,f)≤cap) : U∈choices X cap := by
  unfold choices
  rw [ResidualEndpointOrder.descending_eq]
  exact visit_complete (fun f hf => positive f ((X.mem_sort (·≥·)).mp hf))
    (fun _ hf => (X.mem_sort (·≥·)).mpr ((mem_powerset.mp sub) hf)) small

theorem product_le {k j H : ℕ} {U : Finset ℕ} (hk : 1≤k) (h : ordinary k j U≤H) :
    (∏ f∈U,f) ≤ (H+1)/2 := by
  have hpow : 2≤2^k := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) hk
  have hc : 2≤2^k*3^j := hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have prod := Nat.mul_le_mul_right (∏ f∈U,f) hc
  have big : (2^k*3^j)*(∏ f∈U,f)≤H+1 := by unfold ordinary at h; omega
  exact (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by simpa only [Nat.mul_comm 2] using prod.trans big)

end ResidualSubsetWindow


/-! A finite check for terminal prices and successor states. Subsets are
enumerated in decreasing endpoint order up to the allowed product. Each
surviving subset determines a finite interval of dyadic exponents. -/
open Finset
open SeventeenCertificate
open ResidualExponentWindow ResidualSubsetWindow

namespace SeventeenRows

def WindowLocal (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State) : Prop :=
  let K := 3^(c+1)*(∏ f∈X, f)
  let rows := choices X ((max (z-1) H+1)/2)
  (∀ f∈X, 0<f) ∧ 2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q := 2^k.val-1
    q<z ∨ q∈({31,61}:Finset ℕ) ∨ Composite ds q) ∧
  (∀ j : Fin (c+2), 1≤j.val → ∀ U∈rows, let q:=ordinary 1 j U
    min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite ds q) ∧
  (∀ j : Fin (c+1), ∀ U∈rows, j.val≠0 ∨ U.Nonempty → ordinary 1 j U ≤ H →
    let v := rowBase j U
    let fee := (j.val:ℚ)*rate+∑f∈U,cost f
    let hi := priceCut H fee
    0<v ∧ (ordinary 1 j U ≤ hi →
      InWindow z hi v (fun k =>
        let q := 2^k*v-1
        z≤q → q≤hi →
          2/((q:ℚ)-1)≤fee ∨ Composite ds q ∨ PrimeChainEnvelope.cost 6 2 q ≤ fee))) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
    ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ j : Fin (c+1), ∀ U∈rows, ordinary 1 j U < z →
    let v := rowBase j U
    0<v ∧
      InWindow (b+1) (z-1) v (fun k =>
        let y := 2^k*v-1
        b<y → y<z → y∉({31,61}:Finset ℕ) →
          (y,c-j.val,D*2^k,insert y (X \ U)) ∈ kids ∨ Composite ds y)

set_option synthInstance.maxSize 4096 in
instance (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State) :
    Decidable (WindowLocal ds b c D X z H e cost rate kids) := by
  dsimp only [WindowLocal]
  infer_instance

private theorem first_le {k : ℕ} (hk : 1≤k) (j : ℕ) (U : Finset ℕ) :
    ordinary 1 j U ≤ ordinary k j U := by
  unfold ordinary
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0<2) hk))) 1

theorem sufficient {ds : List ℕ} {b c D z H e : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} {kids : List State}
    (h : WindowLocal ds b c D X z H e cost rate kids) :
    Local ds b c D X z H e cost rate kids := by
  obtain ⟨posX,he,hH,hr,hbase,hprice,hm,hd,hfee,hgap,hkid⟩ := h
  refine ⟨he,hH,hr,hbase,hprice,hm,?_,?_,hgap,?_⟩
  · intro j U hU
    dsimp only
    intro hj lo hi congr
    exact hd j hj U (covered posX hU (product_le (by decide : 1≤1) hi)) lo hi congr
  · intro k j U hU
    dsimp only
    intro hk hz hh use
    let fee := (j.val:ℚ)*rate+∑f∈U,cost f
    by_cases within : ordinary k j U ≤ priceCut H fee
    · obtain ⟨pos,ok⟩ := hfee j U (covered posX hU (product_le hk (hh.trans (le_max_right _ _)))) use ((first_le hk j U).trans hh)
      have row := ok ((first_le hk j U).trans within)
      rw [ordinary_eq] at hz within ⊢
      exact (checked pos hk hz within row) hz within
    · exact Or.inl (above_price hh (Nat.lt_of_not_ge within))
  · intro k j U hU
    dsimp only
    intro hk hb hz ordinaryLeaf
    have withinZ : ordinary k j U ≤ z-1 := by omega
    obtain ⟨pos,row⟩ := hkid j U (covered posX hU (product_le hk (withinZ.trans (le_max_left _ _)))) (lt_of_le_of_lt (first_le hk j U) hz)
    rw [ordinary_eq] at hb hz ordinaryLeaf ⊢
    have low : b+1 ≤ 2^k.val*rowBase j U-1 := by omega
    have high : 2^k.val*rowBase j U-1 ≤ z-1 := by omega
    exact (checked pos hk low high row) hb hz ordinaryLeaf

end SeventeenRows


/-! Data carried by a finite descent certificate. Each branch records its
dyadic exponent, ternary valuation and subset of endpoints. All child states
and prices are reconstructed from those data. -/
open Finset
open SeventeenCertificate
open SeventeenRows

namespace SeventeenTrace

abbrev Key := ℕ × State

inductive Trace where
  | boundary
  | full
  | node (z factor exp mesh mask divisorIndex : ℕ) (amounts : List ℕ)
      (branches : List (ℕ × ℕ × ℕ × Trace))

/-- Bit i selects the ith endpoint of the increasing list. -/
def subsetByMask : List ℕ → ℕ → Finset ℕ
  | [], _ => ∅
  | q::xs, mask => if mask%2=1 then insert q (subsetByMask xs (mask/2))
                    else subsetByMask xs (mask/2)

def child (s : State) (r : ℕ × ℕ × ℕ × Trace) : State :=
  let (_,c,D,X) := s
  let (k,j,mask,_) := r
  let U := subsetByMask (ResidualEndpointOrder.ascending X) mask
  let q := ordinary k j U
  (q,c-j,D*2^k,insert q (X \ U))

/-- A missing price takes the common tail price. A selected price is the
specified integral multiple of one dyadic subdivision of the spendable gap. -/
def amountsByMask : List ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | q::xs, mask, amounts =>
    if mask%2=1 then (q,amounts.headD 0)::amountsByMask xs (mask/2) amounts.tail
    else amountsByMask xs (mask/2) amounts

def lookup (unit scale : ℚ) (q : ℕ) : List (ℕ × ℕ) → ℚ
  | [] => unit
  | (f,n)::xs => if q=f then n*scale else lookup unit scale q xs

structure Parameters where
  z : ℕ
  H : ℕ
  exp : ℕ
  divisors : List ℕ
  price : ℕ → ℚ

structure DivisorTable where
  common : List ℕ
  extra : Array (List ℕ)

def parameters (table : DivisorTable) (s : State)
    (z factor exp mesh mask divisorIndex : ℕ) (amounts : List ℕ) : Parameters :=
  let (b,c,D,X) := s
  let K := 3^(c+1)*(∏ f∈X, f)
  let raw : ℚ := 1-((D:ℚ)/K)/2-1/(2:ℚ)^100
  let H := max b (max 2 ⌈((factor*(c+X.card+2):ℕ):ℚ)/raw⌉₊)
  let cap := raw - (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ) - 8/(3*((2:ℚ)^exp-2))
  let prices := amountsByMask (0::ResidualEndpointOrder.ascending X) mask amounts
  ⟨z,H,exp,table.common ++ table.extra[divisorIndex]?.getD [],fun q => lookup (2/((H:ℚ)-1)) (cap/2^mesh) q prices⟩

def row (p : Parameters) (s : State) (kids : List State) : Bool :=
  decide (WindowLocal p.divisors s.1 s.2.1 s.2.2.1 s.2.2.2 p.z p.H p.exp p.price (p.price 0) kids)

theorem row_sound {l : ℕ} {p : Parameters} {s : State} {kids : List State}
    (v : row p s kids = true) (next : ∀ t∈kids, Good l t) : Good (l+1) s :=
  verified p.divisors p.price (p.price 0) kids (sufficient (of_decide_eq_true v)) next

def abundant (s : State) : Bool :=
  let (_, c, D, X) := s
  decide (2 * (3^(c+1) * (∏ f ∈ X, f)) ≤ D)

def eval (table : DivisorTable) (known : List Key) : ℕ → State → Trace → Bool
  | 0, _, _ => false
  | l+1, s, .boundary => decide ((l+1,s)∈known)
  | _+1, s, .full => abundant s
  | l+1, s, .node z factor exp mesh mask divisorIndex amounts branches =>
    row (parameters table s z factor exp mesh mask divisorIndex amounts) s (branches.map (child s)) &&
      branches.all (fun b => eval table known l (child s b) b.2.2.2)

def Proven (known : List Key) : Prop := ∀ entry∈known, Good entry.1 entry.2

theorem none_proven : Proven [] := by simp [Proven]

theorem add_proven {l : ℕ} {s : State} {xs : List Key}
    (h : Good l s) (tail : Proven xs) : Proven ((l,s)::xs) := by
  intro entry he
  rcases List.mem_cons.mp he with rfl | hr
  · exact h
  · exact tail entry hr

theorem sound {table : DivisorTable} {known : List Key} {l : ℕ} {s : State} {t : Trace}
    (v : eval table known l s t = true) (done : Proven known) : Good l s := by
  induction l generalizing s t with
  | zero => simp [eval] at v
  | succ l ih =>
    cases t with
    | boundary =>
      simp only [eval] at v
      exact done (l+1,s) (of_decide_eq_true v)
    | full =>
      obtain ⟨b,c,D,X⟩ := s
      simp only [eval,abundant] at v
      exact enough (of_decide_eq_true v)
    | node z factor exp mesh mask divisorIndex amounts branches =>
      rw [eval, Bool.and_eq_true] at v
      apply row_sound v.1
      intro state member
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp member
      exact ih ((List.all_eq_true.mp v.2) b hb)

end SeventeenTrace

open Finset
open SeventeenCertificate
open SeventeenTrace

namespace SeventeenData

/- Rows contain the cutoff, window factor, Mersenne exponent, dyadic mesh,
   price mask, divisor-table index, and price numerators. A branch triple
   specifies the dyadic exponent, ternary exponent, and endpoint mask. -/
private def divisorTable : DivisorTable := ⟨[3,5,7,31,233,13,47,11,17,23,19,29,41,43,71,127,223,431,2351,6361,13367,37,83,743,137,97,131,79,229,59,761,53,1447,9241,113,317,5197,937,569,61,167,2609,457,89,101,157,2767,107,181,28627,73,67,257,331,8941,2699,173,739,1531,2069,383,839,307,1381], #[
  [],
  [523],
  [337],
  [139],
  [3673],
  [503,509],
  [751],
  [509,751],
  [283],
  [509],
  [467,953],
  [467],
  [541],
  [587],
  [587,1307],
  [1307],
  [379],
  [379,491],
  [163],
  [673],
  [673,1721],
  [881],
  [881,1109],
  [1109],
  [251,373],
  [149],
  [149,1709],
  [149,251],
  [1709,2029,6089,31883],
  [33601],
  [199],
  [2633],
  [1699,2633,4603,33601],
  [4603,33601],
  [1867],
  [251,373,479],
  [15919],
  [953],
  [179,269,953],
  [269,683,881],
  [269],
  [4507],
  [163,277,3023,3571,4507,161411],
  [163,1091,3571,13291,18041],
  [1511],
  [8221],
  [2243],
  [149,653,2243,179951],
  [277,1511,3023],
  [149,163,1091,1511,7949,179951],
  [149,179951],
  [449,3023],
  [449,1091,1511,2153],
  [277],
  [449,1091,2153],
  [269,4451,4507],
  [1987,2437,4451,4507],
  [1987,2437],
  [4451,4507],
  [337,479,1987],
  [337,479,1987,71719,179951],
  [347,179951],
  [4451],
  [277,37831],
  [653,2243],
  [337,409,449,1511,2153,3023,71719,80513,230081],
  [337,449,1091,1511,2153,3167,71719,80513,230081],
  [277,337],
  [269,479,881],
  [683,3583],
  [4987],
  [677,1103],
  [503,677],
  [277,65437],
  [65437],
  [677],
  [269,683],
  [149,337],
  [1999],
  [653,1999,2243],
  [5059],
  [479],
  [479,881],
  [983],
  [149,269,881],
  [347],
  [263],
  [241],
  [241,523],
  [523,541],
  [397],
  [397,661,1483,2543],
  [7247],
  [397,1483],
  [439],
  [251],
  [439,1747],
  [241,439,1033,6229],
  [419,509,1033,3821,4999,6229,17957],
  [419,509,3821,6229,9967],
  [109,419,509,3821,6229,9967,17957,25097],
  [109,25097,36761],
  [1033,6229],
  [1747],
  [1583],
  [1733],
  [1051,1733,7247,25097],
  [719,7247,25097],
  [25097],
  [149,25097],
  [251,2731],
  [251,1051],
  [397,1051],
  [607],
  [139,607,1213],
  [293,1583,7247,25097],
  [509,3821,9967],
  [397,509,3821,8237,9967],
  [397,1187,1483],
  [1187,25097],
  [1187,7247],
  [179],
  [179,1973],
  [2053],
  [811],
  [109,263],
  [109]]⟩

private def s36 : State := (4327,0,536870912,{13,37,43,4327})
private def t36 : Trace :=
  .node 8192 5 17 2 2 0 [3] [(7,0,4,.node 524288 5 31 2 6 0 [2,1] [(13,0,0,.full),
  (5,0,3,.full),
  (1,0,5,.full),
  (17,0,0,.full),
  (9,0,3,.node 524288 5 31 0 0 0 [] [(19,0,0,.node 1048574 5 31 2 24 0 [2,1] [(1,0,8,.full)])]),
  (1,0,10,.node 524288 5 31 0 0 1 [] [(19,0,0,.node 524288 5 31 2 16 1 [3] [])]),
  (19,0,0,.node 572312 5 31 3 38 0 [1,2,3] [(3,0,9,.node 1048574 15 31 5 26 0 [10,1,20] [(1,0,4,.node 1144622 5 31 1 2 0 [1] [(1,0,4,.node 1144622 15 31 4 6 2 [14,1] [])])])])]),
  (13,0,0,.node 16382 5 17 2 34 0 [2,1] [(5,0,3,.node 1048448 5 31 1 2 3 [1] [(1,0,4,.full),
  (1,0,8,.full),
  (3,0,8,.full),
  (17,0,0,.full),
  (5,0,4,.full),
  (1,0,3,.full),
  (5,0,8,.full),
  (19,0,0,.full),
  (7,0,4,.node 5953952 5 31 1 4 3 [1] [(1,0,8,.full),
  (5,0,3,.node 5953952 5 31 1 8 4 [1] [])])]),
  (1,0,16,.node 524288 5 31 1 4 5 [1] [(7,0,5,.full),
  (1,0,9,.full),
  (17,0,0,.full),
  (3,0,7,.full),
  (9,0,3,.node 524288 5 31 2 18 0 [2,1] [(1,0,3,.full),
  (19,0,0,.full)]),
  (1,0,12,.node 524288 5 31 1 2 6 [1] [(19,0,0,.node 3940352 5 31 2 42 7 [1,1,1] [(1,0,16,.full),
  (13,0,3,.node 3940352 5 31 2 10 8 [1,1] [])])]),
  (19,0,0,.node 524288 5 31 4 84 9 [4,1,7] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n36 : Good 19 s36 :=
  sound (known := []) (table := divisorTable) (t := t36) (by decide +kernel) none_proven

private def s81 : State := (30781,0,4503599627370496,{541,5503,8191,30781})
private def t81 : Trace :=
  .node 246248 5 19 1 8 0 [1] [(1,0,8,.node 1048448 5 31 1 2 0 [1] [(7,0,1,.full),
  (1,0,8,.full),
  (17,0,0,.full),
  (5,0,4,.full),
  (3,0,8,.full),
  (19,0,0,.node 16777184 5 31 0 0 10 [] [(7,0,4,.full),
  (1,0,16,.full),
  (13,0,1,.full),
  (5,0,16,.full)]),
  (7,0,4,.node 2096894 5 31 1 2 0 [1] [(1,0,8,.node 2096894 15 31 3 2 11 [7] [])])]),
  (7,0,1,.node 524288 5 31 2 20 0 [2,1] [(17,0,0,.full),
  (1,0,8,.full),
  (3,0,4,.full),
  (5,0,2,.full),
  (19,0,0,.node 1048574 5 31 1 16 0 [1] [(7,0,2,.node 2096894 5 31 5 24 12 [22,3] [(1,0,8,.full),
  (1,0,16,.node 2215904 5 31 1 16 12 [1] [(5,0,4,.full)])]),
  (1,0,16,.node 1048574 15 31 2 16 12 [3] [])])]),
  (17,0,0,.node 262112 5 19 1 8 0 [1] [(3,0,8,.node 524288 5 31 1 8 13 [1] [(5,0,4,.node 524288 5 31 2 10 14 [1,1] [(1,0,16,.node 4194272 5 31 1 2 15 [1] [(19,0,0,.full),
  (5,0,4,.node 4194272 5 31 5 34 15 [23,3] [])]),
  (19,0,0,.node 4194272 5 31 2 66 15 [2,1] [(1,0,32,.full),
  (5,0,4,.node 4194272 15 31 6 98 15 [45,10,5] [])])]),
  (19,0,0,.node 524288 5 31 5 90 0 [3,12,3,9] [])]),
  (5,0,4,.node 524222 15 19 3 18 0 [3,2] [(1,0,16,.node 524288 5 31 2 18 0 [1,1] [(19,0,0,.node 524288 5 31 4 82 0 [3,2,7] [])])])]),
  (3,0,8,.node 246248 15 19 3 10 13 [1,6] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n81 : Good 16 s81 :=
  sound (known := []) (table := divisorTable) (t := t81) (by decide +kernel) none_proven

private def s8 : State := (541,0,67108864,{13,37,43,541})
private def t8 : Trace :=
  .node 8192 5 17 1 2 0 [1] [(1,0,5,.full),
  (7,0,1,.full),
  (1,0,6,.node 25448 5 17 1 4 0 [1] [(3,0,2,.full),
  (1,0,4,.full),
  (13,0,0,.full),
  (3,0,4,.node 50894 5 17 2 4 0 [3] [(1,0,4,.node 50894 40 17 6 4 0 [61] [])])]),
  (3,0,3,.node 8192 5 17 1 4 0 [1] [(3,0,2,.full),
  (7,0,1,.full),
  (13,0,0,.node 69248 5 17 4 18 0 [5,6] [(1,0,8,.full),
  (7,0,2,.node 131072 15 19 5 26 16 [2,12,17] [(17,0,0,.node 138494 5 19 3 8 0 [5] [(1,0,8,.node 524288 5 31 2 10 16 [1,1] [(5,0,4,.node 524288 5 31 2 10 16 [1,1] [(1,0,16,.node 524288 5 31 4 10 16 [9,3] [(19,0,0,.node 1323368 15 31 5 72 17 [23,6] [(1,0,32,.full),
  (3,0,3,.full)])]),
  (19,0,0,.node 1048574 5 31 2 10 16 [2,1] [(1,0,32,.node 1323368 5 31 1 8 17 [1] [(3,0,3,.node 2646734 5 31 1 2 0 [1] [(1,0,16,.node 4194272 5 31 0 0 18 [] [(5,0,1,.node 4194272 5 31 3 32 18 [5] [])])])])])]),
  (19,0,0,.node 524288 5 31 4 74 16 [3,5,4] [])])])])])]),
  (3,0,8,.boundary),
  (7,0,4,.node 8192 5 17 3 10 0 [5,1] [(13,0,0,.node 16382 5 17 1 8 0 [1] [(5,0,3,.node 69248 5 17 2 24 0 [1,2] [(1,0,4,.full),
  (1,0,8,.boundary),
  (7,0,1,.node 131072 5 19 2 20 0 [1,2] [(3,0,4,.node 131072 5 19 4 12 0 [5,7] [(17,0,0,.node 138494 5 19 1 4 0 [1] [(1,0,4,.node 138494 15 19 6 28 0 [51,3,3] [])])]),
  (17,0,0,.node 131072 5 19 5 28 0 [9,4,13] [])])]),
  (1,0,16,.node 16382 15 17 5 30 0 [2,3,23,2] [])])]),
  (13,0,0,.node 15392 5 17 2 48 0 [1,2] [(5,0,3,.node 16382 5 17 2 20 0 [1,2] [(1,0,4,.node 16382 5 17 2 12 0 [1,2] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8 : Good 20 s8 :=
  sound (known := [(19,s36),(16,s81)]) (table := divisorTable) (t := t8) (by decide +kernel) (add_proven n36 (add_proven n81 none_proven))

private def s130 : State := (73,0,4194304,{11,13,67,73})
private def t130 : Trace :=
  .node 8192 5 17 3 26 0 [3,1,3] [(3,0,2,.full),
  (7,0,0,.full),
  (2,0,3,.full),
  (7,0,2,.full),
  (1,0,6,.full),
  (5,0,4,.node 36608 15 17 7 28 0 [41,33,47] [(4,0,3,.full),
  (3,0,6,.full),
  (13,0,0,.full),
  (6,0,3,.full),
  (7,0,4,.full),
  (5,0,6,.node 131072 5 19 0 0 0 [] [(1,0,4,.node 524288 5 31 2 2 0 [3] [(2,0,3,.full),
  (17,0,0,.full),
  (19,0,0,.node 6034688 5 31 1 16 19 [1] [(1,0,8,.full),
  (6,0,3,.full),
  (8,0,3,.node 6034688 5 31 1 4 20 [1] [])])]),
  (2,0,3,.node 131072 5 19 0 0 21 [] [(17,0,0,.node 4194272 5 31 0 0 22 [] [(19,0,0,.full),
  (5,0,4,.node 4194272 5 31 1 8 23 [1] [])])]),
  (17,0,0,.node 131072 5 19 0 0 21 [] [])]),
  (8,0,3,.node 131072 5 19 1 2 0 [1] [(17,0,0,.node 131072 5 19 10 2 0 [717] [])])]),
  (4,0,3,.node 9782 5 17 3 6 0 [5,2] [(13,0,0,.full),
  (7,0,2,.full),
  (1,0,3,.full)]),
  (3,0,6,.node 8192 5 17 3 12 0 [3,3] [(13,0,0,.node 9344 15 17 6 28 0 [3,25,34] [(7,0,2,.node 16382 5 17 0 0 0 [] [(1,0,2,.node 16382 5 17 1 4 0 [1] [(1,0,2,.node 131072 5 19 0 0 0 [] [(17,0,0,.node 524288 5 31 2 10 0 [2,1] [(19,0,0,.node 720764 5 31 8 106 0 [49,57,24,98] [(2,0,9,.node 1048574 5 31 2 12 0 [2,1] [(1,0,8,.node 1783424 5 31 1 8 0 [1] [(7,0,2,.node 4194272 5 31 0 0 0 [] [(5,0,2,.node 33554168 5 31 0 0 16 [] [(3,0,16,.node 33554168 5 31 1 2 16 [1] [])])])])])])])])]),
  (1,0,4,.node 16382 5 17 0 0 0 [] [])])])]),
  (3,0,10,.node 8192 5 17 1 4 0 [1] [(13,0,0,.node 8192 5 17 4 28 0 [3,2,9] [])]),
  (13,0,0,.node 9152 5 17 3 56 0 [1,3,3] [(6,0,3,.node 9782 5 17 5 26 0 [5,15,8] [(7,0,2,.node 16382 5 17 2 10 0 [1,2] [(1,0,2,.node 18302 5 17 1 2 0 [1] [(1,0,2,.node 34304 5 17 1 16 0 [1] [(9,0,1,.node 34304 15 17 7 24 0 [73,39] [])])])]),
  (1,0,3,.node 16382 5 17 1 4 0 [1] [(1,0,1,.node 16382 5 17 2 2 0 [3] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n130 : Good 21 s130 :=
  sound (known := []) (table := divisorTable) (t := t130) (by decide +kernel) none_proven

private def s237 : State := (524287,0,147573952589676412928,{11,73,103,8191,69247,524287})
private def t237 : Trace :=
  .node 1048448 5 31 4 98 0 [2,4,7] [(7,0,6,.node 1048574 5 31 3 40 0 [3,3] [(7,0,2,.node 2096894 5 31 3 12 0 [5,1] [(1,0,4,.node 46137212 5 31 1 2 24 [1] [(1,0,4,.full),
  (1,0,8,.full),
  (5,0,2,.full),
  (2,0,9,.node 2147483648 5 56 3 2 25 [5] [(11,0,4,.full),
  (31,0,0,.full)]),
  (2,0,17,.node 8588877824 5 57 1 2 0 [1] [(1,0,8,.full),
  (31,0,0,.full),
  (13,0,4,.node 8588877824 5 57 2 2 0 [3] [])])]),
  (1,0,8,.node 2215904 5 31 1 8 0 [1] [(1,0,8,.full),
  (5,0,2,.node 738197504 5 31 1 2 26 [1] [(5,0,2,.full),
  (2,0,5,.full),
  (5,0,8,.full),
  (26,0,1,.node 738197504 5 31 1 16 0 [1] [])])]),
  (1,0,16,.node 2215904 5 31 1 8 0 [1] [(5,0,2,.node 16777184 5 31 3 2 27 [5] [(5,0,2,.full)])])]),
  (1,0,8,.node 1924862 5 31 6 10 0 [11,40] [(1,0,8,.node 2215904 5 31 1 2 0 [1] [(5,0,4,.node 738197504 5 31 1 8 28 [1] [(6,0,3,.full),
  (2,0,5,.full),
  (5,0,8,.full),
  (26,0,1,.node 738197504 5 31 3 20 29 [3,1] [])])])])]),
  (7,0,8,.node 1048574 5 31 5 82 0 [5,10,11] [(1,0,16,.node 2096894 15 31 8 30 0 [85,9,7,145] [(1,0,16,.node 2215904 5 31 6 14 0 [41,4,7] [(5,0,8,.node 18563072 5 31 5 14 0 [10,9,7] [(12,0,3,.full),
  (14,0,5,.node 18563072 5 31 2 34 0 [2,1] [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n237 : Good 16 s237 :=
  sound (known := []) (table := divisorTable) (t := t237) (by decide +kernel) none_proven

private def s199 : State := (69247,0,281474976710656,{11,73,103,8191,69247})
private def t199 : Trace :=
  .node 524288 5 31 3 52 30 [3,3,1] [(17,0,0,.full),
  (1,0,16,.full),
  (11,0,2,.full),
  (11,0,4,.node 9281492 5 31 2 36 0 [2,1] [(5,0,4,.full),
  (19,0,0,.full),
  (7,0,4,.full),
  (5,0,8,.full),
  (12,0,3,.full),
  (6,0,5,.full),
  (2,0,17,.node 38273024 5 31 0 0 31 [] [(19,0,1,.node 2147483648 5 56 1 4 32 [1] [(31,0,0,.node 2147483648 5 56 1 4 33 [1] [])])])]),
  (5,0,6,.node 2215904 5 31 2 18 0 [1,1] [(5,0,2,.full),
  (19,0,0,.full),
  (7,0,2,.full),
  (5,0,4,.node 5766464 5 31 2 8 0 [3] [(6,0,3,.node 7699424 5 31 0 0 34 [] [(5,0,1,.full)])])]),
  (5,0,8,.node 2215904 5 31 1 2 0 [1] [(8,0,5,.full),
  (1,0,16,.full),
  (19,0,0,.full),
  (7,0,6,.node 677551424 5 31 1 2 35 [1] [(1,0,8,.full),
  (5,0,2,.full),
  (6,0,9,.node 677551424 5 31 0 0 0 [] [])]),
  (5,0,8,.node 2215904 5 31 3 2 0 [5] [])]),
  (8,0,5,.node 1048448 5 31 1 8 0 [1] [(19,0,0,.full),
  (1,0,8,.full),
  (7,0,2,.node 2215904 5 31 0 0 0 [] [(1,0,8,.full),
  (5,0,2,.node 42346862 5 31 1 4 36 [1] [(19,0,1,.full),
  (1,0,3,.full)])])]),
  (19,0,0,.boundary)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n199 : Good 17 s199 :=
  sound (known := [(16,s237)]) (table := divisorTable) (t := t199) (by decide +kernel) (add_proven n237 none_proven)

private def s275 : State := (149503,0,590295810358705651712,{11,103,541,8191,131071,149503})
private def t275 : Trace :=
  .node 524288 5 31 3 56 0 [1,3,1] [(11,0,2,.node 5766464 5 31 2 18 37 [2,1] [(5,0,4,.full),
  (19,0,0,.full),
  (7,0,4,.full),
  (5,0,8,.node 37125968 5 31 1 2 38 [1] [(13,0,2,.full),
  (6,0,5,.full),
  (2,0,17,.full),
  (3,0,32,.full),
  (4,0,17,.full)]),
  (13,0,2,.node 67108352 5 31 2 66 39 [1,2] [(6,0,3,.full),
  (2,0,17,.full),
  (4,0,17,.node 141819872 5 31 1 16 0 [1] [(9,0,2,.full),
  (5,0,8,.full)]),
  (9,0,4,.node 67108352 15 31 6 98 40 [8,39,11] [])]),
  (6,0,5,.node 5766464 5 31 1 4 34 [1] [])]),
  (5,0,8,.node 2451812 5 31 2 24 0 [2,1] [(8,0,3,.full),
  (1,0,32,.full),
  (19,0,0,.full),
  (2,0,7,.node 2451812 5 31 2 18 0 [2,1] [])]),
  (8,0,3,.node 1048448 5 31 2 10 0 [2,1] [(19,0,0,.full),
  (1,0,16,.full),
  (7,0,2,.node 4194272 5 31 2 2 0 [3] [(1,0,16,.node 4431872 5 31 2 20 0 [1,1] [(5,0,2,.full),
  (13,0,1,.full)]),
  (5,0,2,.node 4431872 5 31 1 32 0 [1] [(13,0,1,.node 4431872 5 31 3 52 21 [1,4,1] [])])])]),
  (19,0,0,.node 1048448 5 31 4 170 0 [1,2,2,7] [(7,0,8,.node 1048574 5 31 4 154 0 [2,3,3,5] [(1,0,32,.node 2096894 5 31 7 26 0 [28,42,33] [(1,0,32,.node 4194272 5 31 3 10 0 [1,5] [(2,0,7,.node 4194272 5 31 2 34 0 [1,1] [(5,0,1,.node 19614488 15 31 3 48 0 [1,6] [(3,0,8,.node 33554168 5 31 0 0 0 [] [(3,0,8,.full)])])]),
  (5,0,8,.node 4431872 5 31 2 134 0 [1,1,1] [(13,0,4,.node 4431872 5 31 2 70 21 [1,1,1] [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n275 : Good 16 s275 :=
  sound (known := []) (table := divisorTable) (t := t275) (by decide +kernel) none_proven

private def s353 : State := (738197503,0,340282366920938463463374607431768211456,{73,541,210943,262111,1048573,33554167,738197503})
private def t353 : Trace :=
  .node 2147483648 5 56 6 22 41 [20,8,23] [(3,0,6,.full),
  (5,0,32,.node 18152947712 5 59 0 0 42 [] [(7,0,5,.full),
  (11,0,16,.full),
  (31,0,0,.full),
  (7,0,9,.full),
  (5,0,10,.full),
  (25,0,2,.node 18152947712 5 59 2 8 43 [1] [])]),
  (7,0,5,.node 4537665632 5 57 1 2 0 [1] [(11,0,4,.node 18152947712 5 59 2 36 44 [1,1] [(31,0,0,.full),
  (1,0,16,.full),
  (5,0,3,.full),
  (25,0,1,.full)]),
  (31,0,0,.node 18152947712 5 59 2 68 45 [1,1] [(1,0,32,.full),
  (5,0,3,.full),
  (25,0,1,.full)]),
  (1,0,32,.node 4537665632 5 57 3 2 46 [5] [(5,0,3,.node 1527375729960 5 61 0 0 47 [] [])]),
  (5,0,3,.node 4537665632 5 57 0 0 0 [] [])]),
  (11,0,16,.node 4537665632 15 57 5 6 0 [21,8] [(31,0,0,.node 18152947712 5 59 1 2 48 [1] [(7,0,9,.full),
  (5,0,10,.full),
  (1,0,17,.full),
  (25,0,2,.node 313532612462 5 61 1 8 49 [1] [(1,0,65,.node 313532612462 5 61 2 132 50 [1,1] [])])]),
  (7,0,9,.node 18152947712 5 59 0 0 51 [] [(25,0,1,.node 18152947712 5 59 0 0 52 [] [])]),
  (5,0,10,.node 4898908382 5 57 0 0 53 [] [(1,0,5,.node 4898908382 5 57 1 32 0 [1] [])])]),
  (31,0,0,.node 4537665632 15 57 5 6 0 [21,8] [(7,0,9,.node 18152947712 5 59 0 0 51 [] [(25,0,1,.node 18152947712 5 59 0 0 54 [] [])]),
  (5,0,10,.node 4898908382 5 57 0 0 53 [] [(1,0,9,.node 4898908382 5 57 1 64 0 [1] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n353 : Good 10 s353 :=
  sound (known := []) (table := divisorTable) (t := t353) (by decide +kernel) none_proven

private def s332 : State := (33554167,0,5070602400912917605986812821504,{11,73,541,210943,262111,1048573,33554167})
private def t332 : Trace :=
  .node 2147477504 15 31 4 44 55 [5,3,5] [(4,0,9,.full),
  (19,0,2,.full),
  (2,0,33,.full),
  (16,0,3,.full),
  (8,0,7,.full),
  (5,0,10,.node 4537665632 5 57 1 4 56 [1] [(26,0,1,.full),
  (1,0,32,.full),
  (5,0,16,.full),
  (11,0,8,.full),
  (31,0,0,.full),
  (5,0,6,.node 4537665632 5 57 1 2 57 [1] [])]),
  (3,0,34,.node 2147483648 5 56 3 4 58 [5] [(26,0,1,.full),
  (3,0,6,.full),
  (5,0,16,.full),
  (31,0,0,.node 5021287172 5 57 1 4 59 [1] [(5,0,10,.node 94488534272 5 61 0 0 60 [] [(8,0,5,.node 94488534272 5 61 0 0 61 [] [])]),
  (2,0,7,.node 5021287172 5 57 0 0 0 [] [])])]),
  (26,0,1,.boundary),
  (3,0,12,.node 2147483648 5 56 1 4 62 [1] [(5,0,16,.node 2449165184 5 56 0 0 63 [] [(11,0,8,.full),
  (31,0,0,.full),
  (7,0,6,.full)]),
  (11,0,8,.node 2147483648 5 56 3 4 0 [5] [(31,0,0,.node 4898908382 5 57 1 2 63 [1] [(7,0,6,.full),
  (1,0,10,.node 4898908382 5 57 3 66 0 [3,1] [])])]),
  (31,0,0,.node 2147483648 5 56 3 4 0 [5] [])]),
  (5,0,64,.node 2147483648 5 56 2 44 41 [1,1,1] [(7,0,10,.node 3942102782 5 56 1 4 0 [1] [(11,0,8,.node 4537665632 5 57 1 4 0 [1] [(31,0,0,.full),
  (1,0,16,.node 4537665632 5 57 4 4 46 [11] [(5,0,6,.full)]),
  (5,0,6,.node 4537665632 5 57 0 0 0 [] [])]),
  (31,0,0,.node 4537665632 5 57 1 4 0 [1] [(1,0,32,.node 4537665632 5 57 6 4 64 [43] [(5,0,6,.full)]),
  (5,0,6,.node 4537665632 5 57 0 0 0 [] [])]),
  (1,0,32,.node 3942102782 5 56 4 4 46 [11] [])]),
  (11,0,32,.node 2147483648 5 56 4 46 0 [2,3,2,6] [(31,0,0,.node 4537665632 5 57 2 10 63 [1,1] [(7,0,18,.node 18152947712 5 59 0 0 65 [] [(2,0,7,.full),
  (25,0,2,.node 18152947712 5 59 0 0 66 [] [])]),
  (5,0,20,.node 4537665632 5 57 0 0 67 [] [])])]),
  (31,0,0,.node 2147483648 5 56 4 46 0 [2,3,2,6] [])]),
  (7,0,10,.node 2147483648 5 56 2 68 0 [1,2] [(11,0,8,.node 2147483648 5 56 4 36 0 [5,7] [(31,0,0,.node 3942102782 5 56 1 4 0 [1] [(1,0,16,.node 3942102782 5 56 4 4 46 [11] [])])]),
  (31,0,0,.node 2147483648 5 56 4 68 0 [5,7] [])]),
  (11,0,32,.node 2147483648 5 56 2 44 0 [1,1,1] [(31,0,0,.node 2147483648 5 56 2 44 0 [1,1,1] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n332 : Good 11 s332 :=
  sound (known := [(10,s353)]) (table := divisorTable) (t := t332) (by decide +kernel) (add_proven n353 none_proven)

private def s435 : State := (4431871,0,162259276829213363391578010288128,{11,73,131071,210943,262111,1048573,4431871})
private def t435 : Trace :=
  .node 52625408 5 31 2 136 68 [2,1] [(2,0,9,.full),
  (1,0,10,.node 141819872 5 31 5 66 69 [19,5] [(2,0,9,.full),
  (9,0,2,.full),
  (5,0,16,.node 738197504 5 31 3 48 0 [2,3] [(26,0,1,.node 738197504 15 31 2 24 0 [1,2] [])])]),
  (4,0,9,.node 67108352 5 31 5 34 70 [3,19] [(19,0,1,.full),
  (9,0,2,.node 2147477504 5 31 3 18 0 [2,3] [(5,0,8,.full),
  (3,0,32,.node 2147483648 15 56 5 18 0 [13,16] [(3,0,5,.full),
  (11,0,4,.node 2269117952 5 56 3 2 71 [5] [(31,0,0,.node 5420391182 5 57 1 2 71 [1] [(9,0,4,.full),
  (7,0,3,.full),
  (1,0,9,.node 5420391182 5 57 0 0 72 [] [])]),
  (9,0,4,.node 5420391182 5 57 0 0 73 [] [(7,0,3,.full),
  (1,0,5,.node 5420391182 5 57 0 0 74 [] [])])]),
  (31,0,0,.node 2269117952 5 56 4 2 75 [11] [(9,0,8,.node 5420391182 5 57 0 0 73 [] [(7,0,3,.full),
  (1,0,9,.node 5420391182 5 57 0 0 74 [] [])])])]),
  (3,0,5,.node 2147483648 5 56 1 4 0 [1] [(31,0,0,.node 2147483648 5 56 3 4 0 [5] [])]),
  (11,0,4,.node 2147477504 15 31 4 10 0 [6,7] [])])]),
  (19,0,2,.node 67108352 5 31 4 66 76 [2,9] [(2,0,17,.full),
  (9,0,2,.node 738197504 5 31 2 48 40 [1,1] [(5,0,16,.full),
  (2,0,17,.full),
  (3,0,64,.node 2147477504 40 31 3 32 77 [7] [(26,0,1,.node 2147483648 15 56 6 16 0 [57] [(11,0,4,.node 2269117952 5 56 0 0 75 [] [(31,0,0,.full),
  (9,0,4,.full)]),
  (31,0,0,.node 2269117952 5 56 0 0 75 [] [(9,0,8,.full)])]),
  (11,0,8,.node 2147483648 5 56 1 16 25 [1] [(31,0,0,.node 2147483648 5 56 3 16 25 [5] [])])]),
  (26,0,1,.node 2147477504 5 31 7 16 0 [57] [(11,0,4,.node 2147477504 15 31 2 8 0 [3] [])])])]),
  (2,0,33,.node 92274422 5 31 2 34 70 [1,2] [(9,0,2,.node 492762848 5 31 3 82 0 [1,1,3] [(1,0,16,.full),
  (5,0,8,.node 2147483648 5 56 1 2 0 [1] [(5,0,3,.full),
  (3,0,16,.full),
  (7,0,3,.node 2147483648 5 56 5 32 0 [23] [(31,0,0,.node 3942102782 5 56 0 0 78 [] [(1,0,16,.node 3942102782 5 56 1 4 79 [1] [])])]),
  (31,0,0,.node 2147483648 5 56 3 2 0 [5] [])]),
  (5,0,3,.node 492762848 15 31 3 52 0 [1,4,2] [])]),
  (1,0,32,.node 141819872 5 31 1 2 0 [1] [(5,0,16,.node 492762848 5 31 1 2 80 [1] [(5,0,5,.node 492762848 15 31 2 32 80 [3] [])])])]),
  (16,0,3,.node 67108352 5 31 1 32 0 [1] [(9,0,1,.node 141819872 5 31 1 64 0 [1] [(5,0,8,.node 536866808 5 31 1 8 0 [1] [(3,0,16,.node 2147477504 5 31 0 0 0 [] [(11,0,4,.node 2147477504 15 31 0 0 0 [] [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n435 : Good 12 s435 :=
  sound (known := []) (table := divisorTable) (t := t435) (by decide +kernel) none_proven

private def s274 : State := (131071,0,288230376151711744,{11,73,103,541,8191,131071})
private def t274 : Trace :=
  .node 290048 5 19 4 36 30 [3,5] [(11,0,2,.boundary),
  (11,0,4,.node 524288 5 31 2 24 0 [1,1] [(5,0,8,.node 524288 5 31 2 26 0 [1,1,1] [(1,0,32,.node 1737692 5 31 7 26 0 [34,41,32] [(19,0,0,.full),
  (2,0,7,.node 1737692 5 31 2 2 0 [3] [])]),
  (19,0,0,.node 1737692 15 31 8 158 0 [73,9,82,64,17] [(1,0,64,.node 4431872 5 31 5 54 0 [15,5,3,4] [(2,0,7,.full),
  (12,0,3,.full),
  (5,0,8,.node 46137212 15 31 5 78 81 [23,4,2,1] [(13,0,4,.full),
  (2,0,9,.full),
  (6,0,7,.full),
  (1,0,10,.full),
  (3,0,64,.boundary),
  (4,0,9,.node 612366632 5 31 1 16 41 [1] [(19,0,1,.full),
  (3,0,9,.node 612366632 5 31 1 2 0 [1] [])]),
  (19,0,2,.node 738197504 5 31 2 36 40 [1,1] [(2,0,17,.full),
  (26,0,1,.node 738197504 5 31 3 18 0 [3,2] [])]),
  (2,0,33,.node 92274422 5 31 3 10 41 [3,1] [(1,0,32,.full)])]),
  (13,0,4,.boundary)]),
  (2,0,7,.node 1737692 5 31 4 18 0 [9,3] [])])]),
  (19,0,0,.node 524288 5 31 4 184 0 [2,6,1,4] [])]),
  (5,0,6,.node 524288 5 31 1 8 0 [1] [(5,0,4,.node 524288 5 31 2 12 0 [1,1] [(1,0,16,.node 524288 5 31 2 28 0 [1,1,1] [(19,0,0,.full)]),
  (19,0,0,.node 1048574 5 31 2 28 0 [1,1,1] [(1,0,32,.node 4194272 5 31 2 20 81 [2,1] [(5,0,4,.node 4431872 5 31 2 72 81 [2,1] [(13,0,2,.node 4431872 5 31 3 38 82 [1,4,1] [])])])])]),
  (19,0,0,.node 524288 5 31 3 76 0 [1,3,2] [])]),
  (5,0,16,.node 524222 40 19 7 60 81 [73,13,19,15] [(8,0,5,.node 524288 5 31 3 44 0 [1,1,5] [(1,0,8,.node 580094 5 31 2 12 0 [1,1] [(19,0,0,.node 4194272 5 31 7 70 0 [8,81,17] [(1,0,8,.full),
  (1,0,32,.full),
  (5,0,4,.node 4431872 5 31 2 98 0 [1,1,1] [(13,0,2,.node 16777184 5 31 3 102 21 [2,1,3,1] [(5,0,8,.node 33554168 5 31 3 38 0 [4,1,1] [(3,0,8,.node 33554168 40 31 10 86 0 [641,173,169,24] [])])])])]),
  (1,0,8,.node 4194272 5 31 1 4 83 [1] [(5,0,4,.node 4194272 5 31 5 36 83 [23,3] [])])]),
  (19,0,0,.node 580094 5 31 6 76 0 [11,8,33] [(1,0,16,.node 4194272 5 31 2 36 83 [2,1] [(1,0,16,.full),
  (5,0,4,.node 4194272 40 31 7 86 83 [8,89,19,10] [])])])]),
  (1,0,32,.node 524288 5 31 2 20 0 [1,1] [(19,0,0,.node 524288 15 31 6 188 0 [25,4,7,5,20] [])])]),
  (8,0,5,.node 524288 5 31 2 40 0 [1,2] [(19,0,0,.node 524288 5 31 6 108 0 [4,17,23,13] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n274 : Good 17 s274 :=
  sound (known := [(16,s275),(11,s332),(12,s435)]) (table := divisorTable) (t := t274) (by decide +kernel) (add_proven n275 (add_proven n332 (add_proven n435 none_proven)))

private def s191 : State := (541,0,268435456,{11,73,103,541})
private def t191 : Trace :=
  .node 13184 5 17 2 18 0 [2,1] [(3,0,4,.full),
  (3,0,8,.full),
  (13,0,0,.node 149504 15 19 5 40 30 [14,15] [(7,0,2,.full),
  (7,0,4,.full),
  (1,0,16,.full),
  (4,0,5,.full),
  (7,0,8,.boundary),
  (17,0,0,.boundary),
  (11,0,2,.node 290048 5 19 1 16 0 [1] [(11,0,2,.node 262112 40 19 4 14 0 [1,3,11] [(5,0,4,.node 524288 5 31 1 4 0 [1] [(1,0,16,.node 524288 5 31 1 4 0 [1] [(19,0,0,.node 4431872 15 31 5 66 0 [18,11] [(1,0,32,.full),
  (13,0,2,.node 37125968 5 31 2 66 84 [1,2] [(2,0,5,.full),
  (5,0,16,.full),
  (2,0,9,.full),
  (4,0,5,.node 141819872 5 31 1 16 0 [1] [(5,0,8,.full)])])])]),
  (19,0,0,.node 524288 15 31 4 70 0 [1,4,10] [])])]),
  (5,0,8,.node 290048 15 19 4 40 0 [2,11] [(8,0,3,.node 524288 5 31 1 16 0 [1] [(1,0,4,.node 524288 5 31 4 10 0 [2,11] [(19,0,0,.node 1048574 5 31 1 2 0 [1] [(1,0,4,.full),
  (1,0,16,.node 1048574 15 31 3 2 0 [7] [])])]),
  (19,0,0,.node 580094 5 31 2 34 0 [1,2] [(1,0,8,.node 1048574 5 31 1 2 83 [1] [(1,0,8,.node 1048574 5 31 3 2 83 [5] [])])])])]),
  (8,0,3,.node 524288 5 31 2 20 0 [1,1] [(19,0,0,.node 524288 5 31 3 52 0 [2,3,2] [])])])]),
  (7,0,2,.node 69248 5 17 4 4 0 [7] [(7,0,2,.full),
  (4,0,3,.full),
  (7,0,4,.node 138494 5 19 1 4 0 [1] [(17,0,0,.node 210944 40 19 8 50 0 [216,21,11] [(1,0,8,.node 524288 5 31 1 2 0 [1] [(11,0,2,.node 4194272 5 31 1 2 0 [1] [(19,0,0,.full),
  (4,0,3,.full),
  (5,0,4,.node 24374768 5 31 4 34 85 [5,7] [(2,0,9,.full),
  (4,0,5,.node 24374768 5 31 7 10 0 [11,97] [])])]),
  (8,0,3,.node 580094 5 31 1 4 0 [1] [(19,0,0,.full),
  (1,0,8,.full)]),
  (19,0,0,.node 524288 5 31 4 82 0 [4,2,7] [])]),
  (11,0,2,.node 210944 15 19 4 26 0 [5,5,3] [])]),
  (1,0,8,.node 138494 15 19 7 6 0 [9,107] [])])]),
  (7,0,4,.node 13184 5 17 4 12 86 [3,9] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n191 : Good 19 s191 :=
  sound (known := [(17,s199),(17,s274)]) (table := divisorTable) (t := t191) (by decide +kernel) (add_proven n199 (add_proven n274 none_proven))

private def s581 : State := (16381,0,281474976710656,{73,127,541,571,16381})
private def t581 : Trace :=
  .node 131072 15 19 8 22 0 [93,102,48] [(1,0,3,.full),
  (7,0,4,.node 149504 5 19 4 8 87 [9] [(3,0,3,.full),
  (17,0,0,.node 524288 5 31 2 96 88 [1,1] [(1,0,16,.full),
  (11,0,1,.full),
  (9,0,4,.node 524288 5 31 4 112 88 [7,4,2] [(19,0,0,.full)]),
  (19,0,0,.node 524288 5 31 6 228 1 [8,13,7,25] [])]),
  (1,0,16,.node 524288 5 31 0 0 88 [] [(11,0,1,.full),
  (9,0,4,.node 524288 5 31 1 32 88 [1] [(19,0,0,.node 9355232 5 31 4 74 89 [3,4,6] [(1,0,32,.full),
  (5,0,16,.node 16777184 5 31 4 10 12 [5,7] [(5,0,16,.node 33548288 5 31 7 38 0 [65,32,9] [(11,0,4,.node 38273024 5 31 2 18 90 [1,1] [(19,0,1,.node 38273024 15 31 3 10 91 [1,5] [])])])])])]),
  (19,0,0,.node 524288 5 31 2 68 1 [1,2] [])]),
  (11,0,1,.node 524288 5 31 1 16 0 [1] [(9,0,2,.node 524288 5 31 1 8 0 [1] [(19,0,0,.node 2215904 5 31 2 100 0 [1,1,1] [(1,0,32,.full),
  (5,0,4,.node 9355232 5 31 2 36 0 [1,1] [(5,0,8,.node 9355232 5 31 4 20 0 [5,7] [])])])]),
  (19,0,0,.node 524288 5 31 3 82 0 [1,2,3] [])])]),
  (3,0,3,.node 131072 5 19 1 4 0 [1] [(17,0,0,.node 524288 5 31 1 2 0 [1] [(9,0,2,.node 524288 5 31 2 18 0 [1,1] [(19,0,0,.node 4194272 5 31 6 102 0 [31,5,12,7] [(1,0,32,.full),
  (5,0,8,.node 4431872 5 31 3 116 0 [1,3,2,1] [(13,0,1,.node 9355232 5 31 2 50 21 [1,1,1] [(5,0,4,.node 9355232 5 31 8 26 0 [65,97,50] [])])])])]),
  (19,0,0,.node 524288 5 31 3 98 0 [1,1,3] [])])]),
  (17,0,0,.node 137414 15 19 5 26 0 [18,1,10] [(1,0,6,.node 149504 15 19 3 20 0 [5,1] [(11,0,1,.node 524288 5 31 0 0 0 [] [(9,0,1,.node 524288 5 31 2 36 0 [1,1] [(19,0,0,.node 9355232 5 31 3 70 0 [2,1,3] [(1,0,32,.full),
  (5,0,2,.node 33548288 5 31 6 68 0 [5,43] [(5,0,8,.full),
  (5,0,16,.node 281421824 15 31 0 0 92 [] [(11,0,1,.full),
  (3,0,16,.full),
  (11,0,2,.full)]),
  (11,0,1,.node 33554168 5 31 1 2 90 [1] [(3,0,16,.node 1073733344 5 31 0 0 93 [] [(11,0,1,.full),
  (5,0,32,.node 1073733344 15 31 1 8 0 [1] [])])])]),
  (5,0,16,.node 9355232 5 31 6 38 0 [18,7,27] [])])]),
  (19,0,0,.node 524288 5 31 2 72 0 [1,2] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n581 : Good 16 s581 :=
  sound (known := []) (table := divisorTable) (t := t581) (by decide +kernel) none_proven

private def s637 : State := (131071,0,4722366482869645213696,{571,8191,18541,69247,131071})
private def t637 : Trace :=
  .node 292352 5 19 1 4 0 [1] [(1,0,8,.node 524288 5 31 2 12 0 [2,1] [(5,0,2,.node 2373248 5 31 2 12 0 [1,1] [(9,0,1,.full),
  (1,0,16,.full),
  (19,0,0,.full),
  (7,0,2,.node 2373248 5 31 5 36 0 [13,11] [])]),
  (9,0,1,.node 1048448 5 31 5 44 0 [15,7,3] [(19,0,0,.full),
  (7,0,1,.node 2373248 15 31 5 22 0 [7,15,8] [(1,0,16,.node 9355232 5 31 8 6 0 [181,26] [(7,0,1,.full),
  (5,0,2,.full),
  (5,0,8,.node 9492992 5 31 2 6 0 [1,2] [(9,0,1,.full)])]),
  (7,0,1,.node 4746494 5 31 5 10 0 [3,21] [(5,0,1,.node 33554168 5 31 0 0 0 [] [(1,0,8,.full),
  (5,0,2,.full),
  (3,0,16,.full)]),
  (1,0,16,.node 67108352 5 31 0 0 0 [] [(5,0,4,.full),
  (9,0,1,.node 67108352 5 31 2 48 0 [1,1] [])])])])]),
  (19,0,0,.node 1048448 5 31 4 88 0 [4,2,7] [(7,0,2,.node 1048574 5 31 5 76 0 [11,5,10] [(1,0,16,.node 2096894 15 31 3 12 0 [5,2] [(1,0,16,.node 2373248 5 31 2 12 0 [1,2] [(7,0,2,.node 4194272 15 31 6 68 0 [4,55] [(5,0,2,.node 4746494 15 31 2 64 0 [3] [(1,0,16,.full)])])])])])])]),
  (5,0,2,.node 524222 5 19 2 12 0 [1,1] [(9,0,1,.node 524288 5 31 2 6 0 [1,1] [(1,0,8,.node 524288 5 31 2 14 0 [1,1,1] [(19,0,0,.node 2373248 5 31 3 90 0 [1,2,1,1] [(1,0,32,.node 9355232 5 31 3 10 0 [5,1] [(5,0,2,.full),
  (7,0,1,.full),
  (5,0,4,.node 33554168 15 31 5 34 0 [27,2] [(5,0,4,.full),
  (9,0,1,.full),
  (3,0,32,.full)]),
  (5,0,8,.node 9492992 5 31 2 10 0 [1,1] [(9,0,1,.node 9492992 15 31 3 36 94 [5,2] [])])]),
  (5,0,2,.node 2373248 5 31 8 46 0 [46,103,50,27] [(7,0,1,.node 4746494 5 31 4 22 0 [1,7,4] [(5,0,1,.node 16777184 5 31 1 64 0 [1] [(1,0,16,.full),
  (5,0,1,.full),
  (5,0,4,.node 33554168 5 31 0 0 0 [] [(3,0,16,.node 33554168 5 31 1 64 0 [1] [])])]),
  (1,0,32,.node 9355232 15 31 4 18 0 [3,11] [(5,0,2,.node 67108352 5 31 2 96 0 [1,1] [(5,0,4,.full),
  (9,0,1,.node 299367392 5 31 3 80 0 [3,3] [(5,0,16,.node 536866808 5 31 1 16 0 [1] [(3,0,16,.node 536866808 15 31 6 24 0 [7,49] [])])])])])])]),
  (7,0,1,.node 4194272 5 31 3 104 0 [2,1,3] [(5,0,2,.node 4194272 15 31 8 116 0 [67,37,123,19] [])])])]),
  (19,0,0,.node 1048574 5 31 2 14 0 [1,1,1] [(1,0,32,.node 1048574 5 31 5 46 0 [11,9,5,3] [])])]),
  (1,0,16,.node 524288 5 31 2 12 0 [1,1] [(19,0,0,.node 524288 5 31 4 92 0 [3,3,2,5] [])])]),
  (9,0,1,.node 292352 15 19 10 30 0 [497,214,173,87] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n637 : Good 14 s637 :=
  sound (known := []) (table := divisorTable) (t := t637) (by decide +kernel) none_proven

private def s1 : State := (37,0,524288,{11,13,17,37})
private def t1 : Trace :=
  .node 128 5 13 1 8 0 [1] [(2,0,1,.node 272 5 13 2 6 0 [1,1] [(2,0,2,.full),
  (1,0,4,.full),
  (3,0,1,.full),
  (7,0,0,.full),
  (4,0,2,.node 542 5 13 2 10 0 [2,1] [(1,0,8,.boundary)])]),
  (2,0,4,.node 128 5 13 1 2 0 [1] [(1,0,4,.boundary),
  (3,0,2,.node 128 5 13 3 26 0 [2,2,3] [(7,0,0,.full)]),
  (7,0,0,.node 128 5 13 3 22 0 [3,1,1] [])]),
  (1,0,8,.node 128 5 13 2 10 0 [1,2] [(3,0,2,.node 272 5 13 5 22 0 [13,7,9] [(7,0,0,.full),
  (4,0,2,.node 824 5 13 0 0 0 [] [(1,0,8,.boundary),
  (3,0,4,.node 824 5 13 2 6 0 [1,2] [])])]),
  (7,0,0,.node 272 5 13 3 14 0 [3,1,2] [(4,0,4,.node 542 5 13 2 6 0 [2,1] [(1,0,16,.node 572 5 13 4 44 0 [7,2,3] [(2,0,3,.node 8192 5 17 5 10 0 [22,5] [(3,0,4,.full),
  (3,0,8,.full),
  (13,0,0,.node 18542 5 17 3 42 0 [2,3,1] [(7,0,1,.full),
  (1,0,16,.boundary),
  (1,0,3,.node 69248 15 17 3 12 0 [3,4] [(7,0,1,.node 138494 5 19 4 6 0 [5,7] [(17,0,0,.boundary),
  (1,0,8,.node 262112 15 19 4 14 0 [9,4,2] [(5,0,2,.node 292352 40 19 4 20 0 [4,11] [(9,0,1,.node 524288 5 31 1 2 0 [1] [(1,0,4,.node 524288 5 31 1 2 0 [1] [(19,0,0,.node 1048574 5 31 2 10 0 [2,1] [(1,0,16,.node 2373248 5 31 2 10 0 [1,1] [(7,0,1,.node 4746494 5 31 4 4 0 [11] [(1,0,16,.node 9355232 5 31 0 0 0 [] [(5,0,2,.full)])])])])]),
  (19,0,0,.node 524288 5 31 2 34 0 [1,2] [])])])])])])])])])])])]),
  (3,0,2,.node 128 5 13 2 20 0 [2,1] [(7,0,0,.node 128 5 13 4 20 0 [9,3] [])]),
  (7,0,0,.node 128 5 13 1 8 0 [1] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1 : Good 23 s1 :=
  sound (known := [(20,s8),(21,s130),(19,s191),(16,s581),(14,s637)]) (table := divisorTable) (t := t1) (by decide +kernel) (add_proven n8 (add_proven n130 (add_proven n191 (add_proven n581 (add_proven n637 none_proven)))))

private def s725 : State := (131071,0,4722366482869645213696,{19,127,5503,13183,34303,131071})
private def t725 : Trace :=
  .node 524288 5 31 2 68 0 [2,1] [(3,0,16,.full),
  (1,0,9,.node 1397762 5 31 3 48 0 [3,3] [(19,0,0,.full),
  (1,0,3,.node 4007624 5 31 5 20 0 [23,4] [(1,0,8,.node 64121984 5 31 2 20 0 [1,2] [(3,0,4,.full),
  (5,0,2,.full),
  (1,0,8,.full),
  (7,0,4,.node 64121984 5 31 4 12 0 [6,7] [])]),
  (3,0,4,.node 4194272 5 31 2 12 95 [1,2] [(5,0,2,.full)])])]),
  (19,0,0,.node 1397762 5 31 3 196 0 [3,2,1] [(1,0,64,.node 4194272 5 31 3 70 96 [2,3,1] [(1,0,6,.full),
  (1,0,10,.full),
  (5,0,32,.node 39845888 5 31 2 6 97 [1,1] [(3,0,10,.full),
  (5,0,17,.full),
  (3,0,64,.node 106229912 15 31 5 204 98 [23,2,2,3] [(3,0,18,.full),
  (21,0,1,.full),
  (3,0,7,.node 106229912 5 31 5 24 0 [7,13] [])]),
  (3,0,18,.node 69703694 5 31 0 0 99 [] [(21,0,1,.full),
  (1,0,32,.node 2147483648 5 56 2 68 100 [1,1] [(11,0,8,.node 2147483648 5 56 2 36 101 [2,1] [(31,0,0,.node 2147483648 5 56 5 38 101 [3,16,5] [])]),
  (31,0,0,.node 2147483648 5 56 2 68 101 [2,1] [])])]),
  (21,0,1,.node 39845888 5 31 3 2 102 [5] [])])]),
  (1,0,6,.node 2795522 15 31 12 114 0 [421,2474,648,398] [(1,0,32,.node 16777184 5 31 3 82 103 [3,1,2] [(5,0,8,.full),
  (1,0,32,.full),
  (5,0,16,.node 20856224 5 31 4 50 0 [6,3,4] [(5,0,5,.node 20856224 15 31 3 12 104 [3,4] [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n725 : Good 16 s725 :=
  sound (known := []) (table := divisorTable) (t := t725) (by decide +kernel) none_proven

private def s814 : State := (274423,0,36893488147419103232,{19,43,127,13183,16381,274423})
private def t814 : Trace :=
  .node 524288 40 31 10 110 0 [474,371,60,10,101] [(9,0,3,.node 524288 5 31 1 16 105 [1] [(19,0,0,.node 1048574 5 31 4 82 105 [4,7,1] [(1,0,32,.node 3348482 5 31 2 10 105 [1,1] [(3,0,8,.node 557627282 15 31 2 34 106 [1,2] [(1,0,3,.full),
  (3,0,3,.full),
  (11,0,4,.full),
  (5,0,5,.full),
  (1,0,33,.node 2147483648 5 56 0 0 107 [] [(11,0,8,.node 2147483648 5 56 0 0 108 [] [(31,0,0,.node 2147483648 5 56 0 0 109 [] [])]),
  (31,0,0,.node 2147483648 5 56 0 0 108 [] [])])]),
  (1,0,3,.node 3348482 5 31 1 2 0 [1] [])])])]),
  (1,0,9,.node 524288 5 31 7 50 0 [78,21,12] [(19,0,0,.node 1048574 5 31 2 48 0 [2,1] [(7,0,3,.node 4007624 5 31 2 50 0 [1,1,1] [(1,0,8,.full),
  (3,0,2,.full),
  (3,0,4,.node 16777184 15 31 6 18 95 [27,32] [(5,0,4,.node 22368224 15 31 3 2 95 [7] [(5,0,4,.node 33548288 5 31 0 0 95 [] [(11,0,1,.full)])])])]),
  (1,0,32,.node 2195384 5 31 4 42 0 [3,1,7] [(3,0,8,.node 4007624 5 31 2 10 0 [2,1] [(3,0,8,.node 11184128 5 31 1 8 110 [1] [(11,0,3,.node 33548288 5 31 0 0 111 [] [(1,0,16,.node 33548288 5 31 0 0 111 [] [(11,0,1,.full)]),
  (11,0,1,.node 33548288 5 31 0 0 112 [] [])])])])])])]),
  (19,0,0,.node 699008 5 31 3 208 0 [1,2,3] [(1,0,17,.node 1048574 15 31 7 126 0 [5,5,18,34,5,59] [(7,0,3,.node 2195384 5 31 2 40 0 [1,1] [(1,0,4,.full),
  (1,0,8,.full),
  (3,0,2,.node 2195384 5 31 2 20 0 [2,1] [])]),
  (1,0,16,.node 1244954 5 31 7 30 0 [9,9,33,62] [(1,0,16,.node 3348482 40 31 11 78 0 [1519,137,323,40] [(3,0,8,.full),
  (1,0,6,.node 3348482 15 31 3 18 0 [6,1] [])])])]),
  (7,0,6,.node 699008 15 31 4 120 0 [1,4,9,1] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n814 : Good 15 s814 :=
  sound (known := []) (table := divisorTable) (t := t814) (by decide +kernel) none_proven

private def s774 : State := (34303,0,4611686018427387904,{19,43,127,13183,16381,34303})
private def t774 : Trace :=
  .node 524288 5 31 2 6 86 [1,1] [(17,0,0,.node 699008 5 31 3 150 0 [1,1,2,2] [(1,0,7,.full),
  (3,0,32,.full),
  (9,0,3,.full),
  (1,0,9,.full),
  (19,0,0,.full),
  (1,0,17,.node 13393928 5 31 2 36 113 [2,1] [(7,0,3,.full),
  (1,0,32,.full),
  (1,0,6,.full),
  (5,0,16,.full),
  (3,0,5,.full),
  (11,0,3,.node 22368254 15 31 3 8 0 [7] [(1,0,16,.full)]),
  (3,0,6,.node 13393928 5 31 5 40 114 [19,3] [])]),
  (7,0,6,.node 4194272 5 31 3 106 103 [2,2,1,2] [(5,0,16,.node 33554168 5 31 3 2 103 [5] [(5,0,9,.node 33554168 15 31 0 0 115 [] [(5,0,4,.full),
  (11,0,2,.full),
  (3,0,8,.full)]),
  (5,0,16,.node 159354368 5 31 0 0 116 [] [(11,0,4,.full),
  (3,0,16,.full),
  (21,0,1,.full),
  (9,0,5,.node 159354368 5 31 1 16 0 [1] [])]),
  (11,0,4,.node 39845888 5 31 0 0 117 [] [(3,0,16,.full),
  (21,0,1,.node 2147483648 5 56 1 2 118 [1] [(31,0,0,.node 2147483648 5 56 1 2 119 [1] [])])]),
  (3,0,32,.node 39845888 5 31 1 2 0 [1] [(21,0,1,.node 2147483648 5 56 1 2 120 [1] [(5,0,16,.full),
  (31,0,0,.node 2147483648 5 56 1 2 119 [1] [])])])])])]),
  (1,0,7,.node 524288 5 31 0 0 0 [] [(3,0,4,.node 2195384 5 31 0 0 0 [] [(19,0,0,.full),
  (3,0,8,.node 2195384 5 31 1 4 0 [1] [])]),
  (19,0,0,.node 524288 5 31 1 32 0 [1] [])]),
  (3,0,32,.boundary),
  (9,0,3,.node 418304 15 19 1 2 105 [1] []),
  (1,0,9,.node 524288 5 31 1 2 0 [1] [(19,0,0,.node 524288 5 31 4 98 0 [7,1,4] [])]),
  (19,0,0,.node 524288 5 31 4 134 0 [5,5,3] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n774 : Good 16 s774 :=
  sound (known := [(15,s814)]) (table := divisorTable) (t := t774) (by decide +kernel) (add_proven n814 none_proven)

private def s867 : State := (823,0,2147483648,{43,67,151,823})
private def t867 : Trace :=
  .node 8192 5 17 1 4 0 [1] [(5,0,2,.full),
  (5,0,4,.node 9662 5 17 2 20 0 [2,1] [(7,0,1,.full),
  (13,0,0,.full),
  (1,0,8,.node 131072 5 19 5 10 3 [15,10] [(9,0,2,.full),
  (1,0,6,.node 524288 5 31 1 8 0 [1] [(17,0,0,.full),
  (19,0,0,.node 524288 5 31 3 24 0 [3,3] [])]),
  (17,0,0,.node 441128 15 19 4 42 0 [3,6,3] [(3,0,5,.node 524288 5 31 1 8 121 [1] [(19,0,0,.node 524288 15 31 5 56 122 [6,3,21] [])]),
  (3,0,6,.node 524288 5 31 1 16 0 [1] [(19,0,0,.node 524288 15 31 5 56 0 [3,15,12] [])])])])]),
  (7,0,1,.node 8192 5 17 1 2 0 [1] [(13,0,0,.node 131072 5 19 2 34 0 [1,2] [(1,0,16,.full),
  (1,0,3,.full),
  (9,0,1,.full),
  (1,0,5,.node 262112 5 19 2 24 0 [1,1] [(17,0,0,.node 524288 5 31 3 24 0 [3,3] [(5,0,4,.node 882248 5 31 3 26 0 [1,3,2] [(1,0,16,.full),
  (19,0,0,.full),
  (3,0,4,.node 6647624 5 31 1 8 123 [1] [(5,0,4,.full),
  (3,0,3,.node 6647624 5 31 1 2 0 [1] [])])]),
  (19,0,0,.node 1048448 5 31 3 112 0 [1,1,3] [(3,0,8,.node 1048448 5 31 5 48 0 [5,19] [(7,0,4,.node 2096894 5 31 3 26 0 [1,3,1] [(1,0,8,.node 6647624 5 31 1 8 0 [1] [(1,0,16,.full),
  (5,0,4,.full),
  (3,0,3,.node 6647624 5 31 1 2 0 [1] [])]),
  (1,0,32,.node 2096894 5 31 6 26 0 [16,29,8] [])])]),
  (7,0,4,.node 1048574 5 31 4 88 0 [3,3,5] [(1,0,16,.node 2096894 5 31 3 26 0 [1,3,2] [(1,0,16,.node 3528992 5 31 2 18 0 [1,2] [(5,0,4,.node 3528992 40 31 6 74 0 [22,33,7] [])])])])])]),
  (5,0,4,.node 524222 5 19 4 8 0 [7] [(1,0,8,.node 524222 40 19 6 10 0 [5,53] [])])]),
  (17,0,0,.node 262112 5 19 3 42 0 [3,1,2] [(5,0,16,.node 441128 15 19 4 108 124 [2,3,1,8] [(3,0,5,.node 524222 15 19 3 40 0 [1,5] [(1,0,8,.node 524288 5 31 1 16 0 [1] [(19,0,0,.node 524288 5 31 4 88 0 [2,6,5] [])])])])])])]),
  (13,0,0,.node 16382 5 17 1 4 0 [1] [(1,0,16,.node 16382 5 17 1 4 0 [1] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n867 : Good 19 s867 :=
  sound (known := []) (table := divisorTable) (t := t867) (by decide +kernel) none_proven

private def s715 : State := (103,0,33554432,{19,43,67,103})
private def t715 : Trace :=
  .node 152 5 13 3 26 0 [3,1,2] [(7,0,0,.node 8192 5 17 2 24 0 [1,2] [(3,0,1,.full),
  (5,0,1,.full),
  (3,0,8,.full),
  (5,0,4,.full),
  (7,0,2,.node 26162 5 17 1 4 0 [1] [(13,0,0,.full),
  (7,0,4,.node 68072 5 17 1 4 86 [1] [(9,0,2,.node 274424 5 19 3 6 86 [3,2] [(17,0,0,.boundary),
  (3,0,16,.node 524288 5 31 2 36 0 [1,1] [(1,0,9,.node 524288 5 31 2 10 0 [1,1] [(19,0,0,.node 1048574 5 31 3 26 0 [4,2,1] [(1,0,16,.node 1397762 5 31 2 24 0 [1,1] [(1,0,3,.node 1397762 40 31 8 22 0 [95,55,101] [])])])]),
  (19,0,0,.node 524288 5 31 2 100 0 [1,1,1] [])])]),
  (3,0,6,.node 68072 15 17 1 2 125 [1] [])]),
  (1,0,12,.node 34304 5 17 3 16 0 [5] [(9,0,2,.node 52322 5 17 1 16 0 [1] [(1,0,4,.node 52322 15 17 3 24 40 [5,1] [])])])]),
  (13,0,0,.node 16382 5 17 2 24 0 [1,2] [(7,0,8,.node 16382 5 17 3 40 86 [4,1] [(1,0,16,.node 68072 5 17 2 16 86 [1] [(9,0,4,.boundary),
  (3,0,12,.node 131072 5 19 1 2 125 [1] [(17,0,0,.node 131072 5 19 1 2 126 [1] [])])])]),
  (1,0,32,.node 26162 5 17 2 24 0 [2,1] [(1,0,24,.node 34304 5 17 3 32 0 [5] [(9,0,4,.node 52322 5 17 1 32 0 [1] [(1,0,8,.node 131072 5 19 1 16 40 [1] [(17,0,0,.node 131072 5 19 3 18 0 [2,3] [])])])])])])]),
  (3,0,1,.node 2144 5 13 2 18 0 [1,2] [(3,0,4,.boundary),
  (5,0,2,.node 2144 15 13 9 14 0 [149,61,284] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n715 : Good 21 s715 :=
  sound (known := [(16,s725),(16,s774),(19,s867)]) (table := divisorTable) (t := t715) (by decide +kernel) (add_proven n725 (add_proven n774 (add_proven n867 none_proven)))

private def s0 : State := (19,0,262144,{11,13,17,19})
private def t0 : Trace :=
  .node 68 5 7 3 28 0 [3,2,2] [(1,0,8,.boundary),
  (2,0,1,.node 128 5 13 2 12 0 [1,1] [(2,0,2,.node 128 5 13 1 4 0 [1] [(3,0,1,.boundary),
  (7,0,0,.node 128 15 13 10 30 0 [92,827,24,59] [])]),
  (3,0,1,.node 128 5 13 3 6 0 [3,3] [(7,0,0,.node 152 5 13 3 22 0 [4,2,1] [(3,0,2,.node 272 5 13 2 10 0 [1,1] [(4,0,1,.node 272 15 13 6 54 0 [4,21,6,31] [])])])]),
  (7,0,0,.node 128 5 13 2 12 0 [1,2] [])]),
  (2,0,4,.node 104 5 7 1 8 0 [1] [(3,0,2,.node 128 5 13 1 4 0 [1] [(7,0,0,.node 128 5 13 2 20 0 [2,1] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n0 : Good 24 s0 :=
  sound (known := [(23,s1),(21,s715)]) (table := divisorTable) (t := t0) (by decide +kernel) (add_proven n1 (add_proven n715 none_proven))

end SeventeenData

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H2 :=
  SeventeenCertificate.from_root SeventeenData.n0
