import OMAReductions.R_oeis_a350520_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Tactic.LinearCombination

/-!
# Degree and derivative restrictions on binary compositional-square collisions

For n = 2^k and b = deg(f−g)>0, the term indexed by j in a composition
difference has degree n*j−(n−b)*2^v₂(j). Different positive indices have
different degrees. This forces a sparse support in both polynomials. When
2b ≤ n, the chain rule then forces both derivatives to be one. The peak
indices in degree 32 leave two nonlinear cases, which are distinguished by
coefficients 64 and 144, or by coefficient 684. Frobenius transfers this
calculation to smaller degrees, and descent handles inseparable polynomials.
Hugo Pfoertner stated the comparison conjecture in OEIS A350520. The odd-part
degree estimate and the Frobenius descent come from @darylmartis's merged
parent reduction. The published numerical verification stopped at degree 16.
https://github.com/lefttosolve2/open-math-agents/pull/87482#issuecomment-7255836462

In degree 64 the chain rule rules out every positive odd difference degree.
The highest non-Frobenius terms reduce the remaining cases to a family of
8192 inputs or degree difference 44 with tails of degree 48. In the latter
case, coefficient 2736 of the second iterate recovers input coefficient 44.
In the finite family, bit-parallel verification recovers the twelve positive
optional coefficients from 29 coefficients of the second iterate.

In degree 128, a finite comparison of leading degrees leaves a short list of possible collisions.
For the small differences, three applications of Frobenius square root and formal
differentiation force both inputs to be affine additive. For the large differences,
individual coefficients of the self-composition recover the disputed input coefficient.
The resulting count is 2^128 minus 2^63.
-/

open Polynomial OMA.R_oeis_a350520_R1

namespace OMA.R_oeis_a350520_R1_H2_R1

private theorem vtwo_odd_mul (a oddPart : ℕ) (h : Odd oddPart) :
    ((2:ℕ)^a * oddPart).factorization 2 = a := by
  have hpos : oddPart ≠ 0 := by obtain ⟨z,hz⟩ := h; omega
  have hnd : ¬ 2 ∣ oddPart := by obtain ⟨z,hz⟩ := h; omega
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hpos, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

/-- The degrees attached to exponents 2^s (2u+1) are distinct for different exponents. -/
theorem degree_index_injective {k b s t u v : ℕ} (hb : 0 < b) (hbn : b < 2^k)
    (h : 2^s * (2^(k+1)*u + b) = 2^t * (2^(k+1)*v + b)) : s = t ∧ u = v := by
  obtain ⟨r,m,hm,hbr⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  have hmpos : 1 ≤ m := by obtain ⟨z,hz⟩ := hm; omega
  have hsmall : 2^r ≤ b := by
    rw [hbr]
    simpa using Nat.mul_le_mul_left (2^r) hmpos
  have hr : r < k := by
    by_contra! hn
    exact (Nat.not_le_of_lt hbn) ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hsmall)
  have scale (x a : ℕ) :
      2^a * (2^(k+1)*x + b) = 2^(a+r) * (2^(k-r)*x*2+m) := by
    have hk : k+1 = r+(k-r)+1 := by omega
    rw [hbr, hk, pow_succ, pow_add, pow_add]
    ring
  have oddTerm (x : ℕ) : Odd (2^(k-r)*x*2 + m) := by
    obtain ⟨z,hz⟩ := hm
    exact ⟨2^(k-r)*x+z, by omega⟩
  have hj := congrArg (fun w : ℕ => w.factorization 2) h
  rw [scale u s, scale v t, vtwo_odd_mul _ _ (oddTerm u), vtwo_odd_mul _ _ (oddTerm v)] at hj
  have hst : s = t := by omega
  subst t
  have hsum := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := s)) h
  have huv : 2^(k+1)*u = 2^(k+1)*v := by omega
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := k+1)) huv⟩

theorem degree_at_index {k b j s u : ℕ} (hb : b ≤ 2^k)
    (hj : j = 2^s * (2*u+1)) :
    2^k*j - (2^k-b)*2^(j.factorization 2) = 2^s*(2^(k+1)*u+b) := by
  rw [hj, vtwo_odd_mul _ _ (show Odd (2*u+1) from ⟨u,rfl⟩)]
  have he : (2^k-b)*2^s + 2^s*(2^(k+1)*u+b) = 2^k*(2^s*(2*u+1)) := by
    calc
      _ = 2^s*(2^(k+1)*u + ((2^k-b)+b)) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hb, pow_succ]; ring
  omega

/-- No two positive exponents give the same degree in the difference of powers. -/
theorem collision_degrees_injective {k b i j : ℕ} (hb : 0 < b) (hbn : b < 2^k)
    (hi : 0 < i) (hj : 0 < j)
    (h : 2^k*i - (2^k-b)*2^(i.factorization 2) =
         2^k*j - (2^k-b)*2^(j.factorization 2)) : i = j := by
  obtain ⟨s,_,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
  obtain ⟨t,_,⟨v,rfl⟩,ht⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  rw [degree_at_index hbn.le hs, degree_at_index hbn.le ht] at h
  obtain ⟨rfl,rfl⟩ := degree_index_injective hb hbn h
  exact hs.trans ht.symm

/-- A composition-degree bound restricts odd and non-additive exponents in the support. -/
theorem restrict_support_index {n b j : ℕ} (hb : 0 < b) (hn : b < n) (hj : 0 < j)
    (h : n*j-(n-b)*2^(j.factorization 2) ≤ n*b) :
    (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) := by
  obtain ⟨s,_,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hv : j.factorization 2 = s := by
    rw [hs, vtwo_odd_mul _ _ (show Odd (2*u+1) from ⟨u,rfl⟩)]
  rw [hv] at h
  have hp : 0 < (2:ℕ)^s := Nat.pow_pos (by decide : 0 < 2)
  have hmul : (n-b)*2^s < n*2^s := Nat.mul_lt_mul_of_pos_right (by omega) hp
  have hlt : n*j < n*(b+2^s) := by rw [Nat.mul_add]; omega
  have hjlt : j < b+2^s := by
    by_contra! hge
    exact (Nat.not_le_of_lt hlt) (Nat.mul_le_mul_left n hge)
  constructor
  · intro ho
    have hz : s = 0 := by
      have hf : j.factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        obtain ⟨w, hw⟩ := ho
        omega
      omega
    simpa [hz] using hjlt
  · intro hnp
    have hu : u ≠ 0 := by
      rintro rfl
      exact hnp s (by simpa using hs)
    have hsmall := Nat.mul_le_mul_left (2^s) (show 3 ≤ 2*u+1 by omega)
    omega

/-- The exact degree of a difference of equal powers over the binary field.
The odd part uses the geometric-sum estimate from the parent reduction.
The power of two acts by Frobenius. -/
theorem power_difference_degree {k b j : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
    (hd : (f-g).natDegree = b) (hb : 0 < b) (hn : b < 2^k) (hj : 0 < j) :
    (f^j-g^j).natDegree = 2^k*j - (2^k-b)*2^(j.factorization 2) := by
  obtain ⟨s,_,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hne : f ≠ g := by
    rintro rfl
    simp at hd
    omega
  have hodd : Odd (2*u+1) := ⟨u,rfl⟩
  have hm : (f^(2*u+1)-g^(2*u+1)).natDegree = 2^k*((2*u+1)-1) + (f-g).natDegree :=
    le_antisymm (powerSubBound hf.natDegree_eq hg.natDegree_eq _) (powerSubOdd hf hg hodd hne)
  rw [degree_at_index hn.le hs]
  have hor : j = (2*u+1)*2^s := hs.trans (Nat.mul_comm ..)
  rw [hor, pow_mul, pow_mul, ← sub_pow_char_pow (f^(2*u+1)) (g^(2*u+1)) s,
    natDegree_pow, hm, hd]
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

theorem binary_comp_expansion (u v : (ZMod 2)[X]) :
    u.comp v = ∑ a ∈ u.support, v^a := by
  classical
  conv_lhs => lhs; rw [u.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(binary _).resolve_left (mem_support_iff.mp hi), C_1, one_mul]

/-- The top degree cannot cancel when the summands have pairwise distinct
degrees. Binary coefficients let us sum only the powers in the support. -/
theorem index_le_comp_difference {k b : ℕ} {f g : (ZMod 2)[X]}
    (hb : 0 < b) (hbn : b < 2^k)
    (hp : ∀ j : ℕ, 0 < j → (f^j-g^j).natDegree =
      2^k*j-(2^k-b)*2^(j.factorization 2))
    (u : (ZMod 2)[X]) {j : ℕ} (hj : 0 < j) (hj' : j ∈ u.support) :
    2^k*j-(2^k-b)*2^(j.factorization 2) ≤ (u.comp f-u.comp g).natDegree := by
  classical
  rw [binary_comp_expansion u f, binary_comp_expansion u g, ← Finset.sum_sub_distrib, natDegree_sum_eq_of_disjoint]
  · rw [← hp j hj]
    exact Finset.le_sup (f := fun a : ℕ => (f^a-g^a).natDegree) hj'
  · intro a ha d hd had he
    have ha' : 0 < a := Nat.pos_of_ne_zero (fun e => ha.2 (by simp [e]))
    have hd' : 0 < d := Nat.pos_of_ne_zero (fun e => hd.2 (by simp [e]))
    change (f^a-g^a).natDegree = (f^d-g^d).natDegree at he
    rw [hp a ha', hp d hd'] at he
    exact had (collision_degrees_injective hb hbn ha' hd' he)

/-- For either polynomial in a collision, odd support is at most b and all
nonlinear exponents are strictly smaller than 3b/2. -/
theorem collision_support {k b : ℕ} {f g : (ZMod 2)[X]}
    (hb : 0 < b) (hbn : b < 2^k) (hg : g.natDegree = 2^k)
    (hdeg : (f-g).natDegree = b) (he : f.comp f = g.comp g)
    (hp : ∀ j : ℕ, 0 < j → (f^j-g^j).natDegree =
      2^k*j-(2^k-b)*2^(j.factorization 2))
    {j : ℕ} (hj : 0 < j) (hjs : j ∈ f.support) :
    (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) := by
  apply restrict_support_index hb hbn hj
  have hh := index_le_comp_difference hb hbn hp f hj hjs
  rw [he, ← sub_comp, natDegree_comp, hg, ← natDegree_neg (g-f), neg_sub, hdeg, Nat.mul_comm b (2^k)] at hh
  exact hh

private lemma deriv_bounded {b : ℕ} (hb : 0 < b) (f : (ZMod 2)[X])
    (hs : ∀ j ∈ f.support, Odd j → j ≤ b) : f.derivative.natDegree < b := by
  suffices f.derivative.natDegree ≤ b-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_derivative]
  rcases Nat.even_or_odd (i+1) with ⟨t,ht⟩ | hodd
  · have hx : (i : ZMod 2)+1 = 0 := by
      rw [← Nat.cast_add_one, ht, Nat.cast_add, CharTwo.add_self_eq_zero]
    rw [hx, mul_zero]
  · have hnot : i+1 ∉ f.support := by intro h; have := hs _ h hodd; omega
    rw [notMem_support_iff.mp hnot, zero_mul]

private lemma difference_upper {n b : ℕ} {f g : (ZMod 2)[X]}
    (hf : f.natDegree = n) (hg : g.natDegree = n) (hb : (f-g).natDegree = b)
    (p : (ZMod 2)[X]) :
    (p.comp f-p.comp g).natDegree ≤ n*(p.natDegree-1)+b := by
  classical
  rw [binary_comp_expansion p f, binary_comp_expansion p g, ← Finset.sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h := powerSubBound hf hg i
  rw [hb] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left n
    (Nat.sub_le_sub_right (le_natDegree_of_mem_supp _ hi) 1)) b)

/-- In the lower half of the difference-degree range, a separable collision
forces both formal derivatives to be one. -/
theorem small_derivative_one {k b : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
    (hd : (f-g).natDegree = b) (hb : 0 < b) (hhalf : 2*b ≤ 2^k)
    (hdf : f.derivative ≠ 0) (he : f.comp f = g.comp g) :
    f.derivative = 1 ∧ g.derivative = 1 := by
  have hbn : b < 2^k := by omega
  have hpf : ∀ j : ℕ, 0 < j → (f^j-g^j).natDegree =
      2^k*j-(2^k-b)*2^(j.factorization 2) := fun j hj => power_difference_degree hf hg hd hb hbn hj
  have hlow := deriv_bounded hb f (fun j hj ho => (collision_support hb hbn hg.1 hd he hpf
    (j := j) (by obtain ⟨z,hz⟩ := ho; omega) hj).1 ho)
  let p := f.derivative
  let q := g.derivative
  have chain : p * p.comp f = q * q.comp g := by
    simpa only [derivative_comp] using congrArg derivative he
  have nz (r v : (ZMod 2)[X]) (hr : r ≠ 0) (hv : v.natDegree = 2^k) : r.comp v ≠ 0 := by
    intro hh
    rcases comp_eq_zero_iff.mp hh with h | h
    · exact hr h
    · have := congrArg natDegree h.2
      simp [hv] at this
  have p0 : p ≠ 0 := hdf
  have pf0 := nz p f p0 hf.1
  have nzprod : p * p.comp f ≠ 0 := mul_ne_zero p0 pf0
  have q0 : q ≠ 0 := by intro h; rw [chain,h,zero_mul] at nzprod; contradiction
  have qg0 := nz q g q0 hg.1
  have hdeq : p.natDegree = q.natDegree := by
    have h := congrArg natDegree chain
    simp only [natDegree_mul p0 pf0, natDegree_mul q0 qg0, natDegree_comp, hf.1,hg.1] at h
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (2^k))
    simpa only [Nat.mul_succ, Nat.add_comm] using h
  have heqp : p = q := by
    by_contra hpq
    have hne : p-q ≠ 0 := sub_ne_zero.mpr hpq
    have hpdeg : 0 < p.natDegree := by
      by_contra! hh
      have hpz : p.natDegree = 0 := by omega
      have hqz : q.natDegree = 0 := by omega
      exact hpq (((P_monic p p0).natDegree_eq_zero.mp hpz).trans
        ((P_monic q q0).natDegree_eq_zero.mp hqz).symm)
    have hdlt := (show IsMonicOfDegree p p.natDegree from ⟨rfl,P_monic p p0⟩).natDegree_sub_lt
      hpdeg.ne' (show IsMonicOfDegree q p.natDegree from ⟨hdeq.symm,P_monic q q0⟩)
    have heq : (p-q)*p.comp f = q*(q.comp g-p.comp f) := by
      rw [sub_mul,mul_sub,chain]
    have hrep : q.comp g-p.comp f = (q-p).comp g+(p.comp g-p.comp f) := by
      rw [sub_comp]; ring
    have hupper := natDegree_add_le ((q-p).comp g) (p.comp g-p.comp f)
    rw [← hrep,natDegree_comp,hg.1,← natDegree_neg (q-p),neg_sub] at hupper
    have hu := difference_upper hf.1 hg.1 hd p
    rw [← natDegree_neg (p.comp g-p.comp f),neg_sub] at hupper
    have hprod := natDegree_mul_le (p := q) (q := q.comp g-p.comp f)
    rw [← heq,natDegree_mul hne pf0,natDegree_comp,hf.1,← hdeq] at hprod
    have hm : p.natDegree < b := hlow
    have hn : 1 < 2^k := by omega
    rcases le_max_iff.mp hupper with hl | hl
    · have hh := Nat.mul_pos (show 0 < p.natDegree-(p-q).natDegree by omega)
          (show 0 < 2^k-1 by omega)
      have ha := Nat.sub_add_cancel hdlt.le
      have hn' := Nat.sub_add_cancel (show 1 ≤ 2^k by omega)
      nlinarith only [hh,hprod,hl,ha,hn',congrArg (fun a => a*(2^k-1)) ha,
        congrArg (fun a => p.natDegree*a) hn',congrArg (fun a => (p-q).natDegree*a) hn']
    · have ha := Nat.sub_add_cancel (show 1 ≤ p.natDegree by omega)
      nlinarith only [hu,hl,hprod,hm,hhalf,congrArg (fun a => 2^k*a) ha]
  have hcomp : p.comp f = p.comp g := by
    rw [← heqp] at chain
    exact mul_left_cancel₀ p0 chain
  have hpdeg : p.natDegree = 0 := by
    by_contra hp
    have hj := index_le_comp_difference hb hbn hpf p (Nat.pos_of_ne_zero hp)
      (natDegree_mem_support_of_nonzero p0)
    rw [hcomp,sub_self,natDegree_zero,← hpf _ (Nat.pos_of_ne_zero hp)] at hj
    have hge := power_difference_degree hf hg hd hb hbn (Nat.pos_of_ne_zero hp)
    obtain ⟨s,m,⟨u,rfl⟩,hx⟩ := Nat.exists_eq_two_pow_mul_odd hp
    rw [hge, degree_at_index hbn.le hx] at hj
    have : 0 < 2^s*(2^(k+1)*u+b) := Nat.mul_pos (by positivity) (by omega)
    omega
  exact ⟨(P_monic p p0).natDegree_eq_zero.mp hpdeg,
    heqp.symm.trans ((P_monic p p0).natDegree_eq_zero.mp hpdeg)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
/-- Classify all inputs, including inseparable ones, in degrees 4, 8, 16 and 32. -/
theorem through_degree32 :
    ∀ n ∈ [4,8,16,32], ∀ f g : (ZMod 2)[X], IsMonicOfDegree f n →
      IsMonicOfDegree g n → f.comp f = g.comp g → (f-g).natDegree = 0 := by
  let D (k w j : ℕ) : ℕ := 2^k*j-(2^k-w)*2^(j.factorization 2)

  have frob_comp (p : (ZMod 2)[X]) (k : ℕ) : p.comp (X^(2^k) : (ZMod 2)[X]) = p^(2^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hx : (X^(2^(k+1)) : (ZMod 2)[X]) = (X^2).comp (X^(2^k)) := by
        rw [pow_comp,X_comp, ← pow_mul, pow_succ]
      rw [hx,← comp_assoc, show p.comp (X^2) = p^2 from expand_as_square p, pow_comp,ih,
        ← pow_mul,pow_succ]

  /- Removing the leading Frobenius turns an equality of iterates into an equality
  of two composition differences with different inner difference degrees. -/
  have collision_peak_identity {k : ℕ} {f g u : (ZMod 2)[X]}
      (hf : f = X^(2^k)+u) (he : f.comp f = g.comp g) :
      u.comp f-u.comp g = (f-g).comp g-(f-g).comp (X^(2^k)) := by
    have hff : f.comp f = f^(2^k)+u.comp f := by
      conv_lhs => lhs; rw [hf]
      simp [add_comp,pow_comp]
    have hfg : f.comp g = g^(2^k)+u.comp g := by
      conv_lhs => lhs; rw [hf]
      simp [add_comp,pow_comp]
    have hgf : (f-g)^(2^k) = f^(2^k)-g^(2^k) := sub_pow_char_pow _ _ _
    rw [frob_comp, hgf, sub_comp, ← he, hff,hfg]
    simp only [CharTwo.sub_eq_add]
    simp [add_assoc,add_left_comm,add_comm]
    rw [← add_assoc (g^(2^k)) (g^(2^k)), CharTwo.add_self_eq_zero, zero_add,
      ← add_assoc (f^(2^k)) (f^(2^k)), CharTwo.add_self_eq_zero, zero_add]

  have positive_term {k w j : ℕ} (hw : 0 < w) (hwn : w < 2^k) (hj : 0 < j) :
      0 < D k w j := by
    obtain ⟨s,m,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
    dsimp only [D]; rw [degree_at_index hwn.le hs]
    exact Nat.mul_pos (by positivity) (by omega)

  /- A positive composition difference attains its highest degree at a supported
  positive exponent of the outer polynomial. -/
  have peak_index {k w : ℕ} {f g p : (ZMod 2)[X]}
      (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
      (hd : (f-g).natDegree = w) (hw : 0 < w) (hwn : w < 2^k)
      (hp : 0 < p.natDegree) :
      ∃ j ∈ p.support, 0 < j ∧
        (p.comp f-p.comp g).natDegree = D k w j ∧
        ∀ i ∈ p.support, 0 < i → D k w i ≤ D k w j := by
    classical
    have hpower (j : ℕ) (hj : 0 < j) :
        (f^j-g^j).natDegree = D k w j := power_difference_degree hf hg hd hw hwn hj
    have hlower (i : ℕ) (hi : i ∈ p.support) (hp' : 0 < i) :
        D k w i ≤ (p.comp f-p.comp g).natDegree :=
      index_le_comp_difference hw hwn hpower p hp' hi
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have hlead := natDegree_mem_support_of_nonzero hp0
    have pos := (positive_term hw hwn hp).trans_le (hlower _ hlead hp)
    let T (j : ℕ) := (f^j-g^j).natDegree
    obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup p.support ⟨p.natDegree, hlead⟩ T
    have hupper : (p.comp f-p.comp g).natDegree ≤ T j := by
      rw [binary_comp_expansion p f,binary_comp_expansion p g,← Finset.sum_sub_distrib]
      apply natDegree_sum_le_of_forall_le
      intro i hi
      exact hmax ▸ Finset.le_sup (f := T) hi
    have hjpos : 0 < j := by
      by_contra! h
      have h0 : j = 0 := by omega
      simp [T,h0] at hupper
      omega
    have hmax' : (p.comp f-p.comp g).natDegree = D k w j :=
      (hupper.trans_eq (hpower j hjpos)).antisymm (hlower j hj hjpos)
    exact ⟨j,hj,hjpos,hmax',fun i hi hpos => hmax' ▸ hlower i hi hpos⟩

  have D_strict {k b s j : ℕ} (h : s < b) (hb : b < 2^k) (hj : 0 < j) :
      D k s j < D k b j := by
    obtain ⟨e,_,⟨u,rfl⟩,hu⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
    dsimp only [D]; rw [degree_at_index (h.trans hb).le hu,degree_at_index hb.le hu]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

  /- Numeric peaks when the larger tail has the same degree as the difference.
  The peak index on the smaller-weight side cannot exceed the smaller tail. -/
  let LowerPeak (k b s : ℕ) : Prop :=
    ∃ i j, 0 < i ∧ i ≤ b ∧ 0 < j ∧ j ≤ s ∧ D k b i = D k s j ∧
      D k b b ≤ D k b i ∧ D k s b ≤ D k b i

  /- Numeric peaks when the two tails have the same degree. -/
  let HigherPeak (k b l : ℕ) : Prop :=
    ∃ i j, 0 < i ∧ i ≤ l ∧ 0 < j ∧ j ≤ b ∧ D k b i = D k l j ∧
      D k b l ≤ D k b i ∧ D k l b ≤ D k b i

  have tail_patterns {k b : ℕ} {f g u v : (ZMod 2)[X]}
      (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
      (hfu : f = X^(2^k)+u) (hgv : g = X^(2^k)+v)
      (hcol : f.comp f = g.comp g) (hb : 0 < b) (hdeg : (f-g).natDegree = b)
      (hlo : 0 < v.natDegree) (hord : v.natDegree ≤ u.natDegree)
      (hu : u.natDegree < 2^k) :
      (v.natDegree < b ∧ u.natDegree = b ∧ LowerPeak k b v.natDegree) ∨
      (b < v.natDegree ∧ u.natDegree = v.natDegree ∧ HigherPeak k b v.natDegree) := by
    have he := collision_peak_identity hfu hcol
    have hz : f-g = u-v := by rw [hfu,hgv]; ring
    have hvw : (g-X^(2^k)).natDegree = v.natDegree := by rw [hgv,add_sub_cancel_left]
    have hun : u ≠ 0 := by rintro rfl; simp at hord; omega
    have hvn : v ≠ 0 := by rintro rfl; simp at hlo
    have hhn : f-g ≠ 0 := by intro e; rw [e,natDegree_zero] at hdeg; omega
    have hbn : b<2^k := by rw [←hdeg]; exact hf.natDegree_sub_lt (by positivity) hg
    obtain ⟨i,hi,hip,hw,hmax⟩ := peak_index hf hg hdeg hb hbn (hlo.trans_le hord)
    obtain ⟨j,hj,hjp,hr,hmax'⟩ := peak_index hg (isMonicOfDegree_X_pow (ZMod 2) (2^k)) hvw hlo
      (hord.trans_lt hu) (show 0 < (f-g).natDegree by omega)
    have hpeak : D k b i = D k v.natDegree j := by rw [←hw,←hr,he]
    have hi' := le_natDegree_of_mem_supp _ hi
    have hj' := le_natDegree_of_mem_supp _ hj
    have topu := hmax _ (natDegree_mem_support_of_nonzero hun) (hlo.trans_le hord)
    have toph := hmax' _ (natDegree_mem_support_of_nonzero hhn) (show 0 < (f-g).natDegree by omega)
    rw [hdeg,← hpeak] at toph
    by_cases hl : v.natDegree < u.natDegree
    · have hub : u.natDegree = b := by
        rw [hz,natDegree_sub_eq_left_of_natDegree_lt hl] at hdeg
        exact hdeg
      have hjs : j ≤ v.natDegree := by
        by_contra! hx
        have hjnz := mem_support_iff.mp hj
        rw [hz, coeff_sub,coeff_eq_zero_of_natDegree_lt hx,sub_zero] at hjnz
        have hh := hmax j (mem_support_iff.mpr hjnz) hjp
        rw [hpeak] at hh
        have hsmall : v.natDegree < b := hl.trans_eq hub
        exact (Nat.not_le_of_lt (D_strict hsmall hbn hjp)) hh
      refine Or.inl ⟨hl.trans_eq hub,hub,i,j,hip,hi'.trans_eq hub,hjp,hjs,hpeak,?_,toph⟩
      simpa [hub] using topu
    · have huv : u.natDegree = v.natDegree := by omega
      have hmono (p : (ZMod 2)[X]) (hnp : p ≠ 0) : p.Monic := P_monic p hnp
      have hlt := (show IsMonicOfDegree u v.natDegree from ⟨huv,hmono u hun⟩).natDegree_sub_lt
        hlo.ne' (show IsMonicOfDegree v v.natDegree from ⟨rfl,hmono v hvn⟩)
      rw [← hz,hdeg] at hlt
      exact Or.inr ⟨hlt,huv,i,j,hip,hi'.trans_eq huv,hjp,hj'.trans_eq hdeg,hpeak,huv ▸ topu,toph⟩

  /- Only the five possible powers of two dividing a positive exponent below
  32 occur in the finite degree check. -/
  let weight (i : ℕ) : ℕ :=
    if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else 16

  have weight_ok (i : Fin 32) (hi : 0 < i.val) :
      2^(i.val.factorization 2) = weight i.val := by
    obtain ⟨t,m,⟨u,hm⟩,ht⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
    have hodd : ¬ 2 ∣ m := by omega
    have hm0 : 0 < m := by omega
    have hval : i.val.factorization 2 = t := by
      rw [ht,Nat.factorization_mul (by positivity) hm0.ne',Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hodd,add_zero]
    have hsmall : t ≤ 4 := by
      by_contra! h
      have h5 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ t by omega)
      have hh := Nat.mul_le_mul_left (2^t) hm0
      have hi32 := i.isLt
      omega
    rw [hval]
    have he := i.isLt
    interval_cases t <;> norm_num [weight] at * <;> split_ifs <;> omega

  let degree (b j : ℕ) := 32*j-(32-b)*weight j
  have degree_ok (b i : Fin 32) (hi : 0 < i.val) :
      D 5 b i = degree b i := by
    simp only [D,degree,weight_ok i hi]
    rfl

  let GoodPair (b l : ℕ) : Prop :=
    b = 1 ∨ b = 2 ∨ b = 4 ∨ (b = 8 ∧ l = 16) ∨ (b = 22 ∧ l = 24)

  let instGood (b l : ℕ) : Decidable (GoodPair b l) := by unfold GoodPair; infer_instance

  /- Check only the indices whose degree can reach the two leading terms.
  The preliminary upper bound uses D(w,j) ≤ 32(j−1)+w. -/
  let checkPair (b l : Fin 32) : Bool :=
    let w := b.val
    let s := l.val
    let same := w < s
    let a := if same then s else w
    let z := if same then w else s
    let top := max (degree w a) (degree s w)
    if w = 0 ∨ s = 0 ∨ w = s ∨ (same ∧ GoodPair w s) ∨ 32*(z-1)+s < top then true else
      (List.range (a+1)).all fun i =>
        if i = 0 ∨ degree w i < top then true else
          (List.range (z+1)).all fun j => decide (j = 0 ∨ degree w i ≠ degree s j)

  have allPairs : ∀ b l : Fin 32, checkPair b l = true := by
    dsimp only [checkPair,GoodPair,degree,weight,instGood]
    decide


  have degree_upper {l j : ℕ} (hl : l < 32) (hj : 0 < j) :
      degree l j ≤ 32*(j-1)+l := by
    have hw : 1 ≤ weight j := by unfold weight; split_ifs <;> decide
    have h := Nat.mul_le_mul_left (32-l) hw
    unfold degree
    omega

  have checked {b l i j : Fin 32} (hb : 0 < b.val) (hl : 0 < l.val)
      (hd : b.val ≠ l.val) (hng : ¬(b.val < l.val ∧ GoodPair b l))
      (hi : 0 < i.val) (hj : 0 < j.val)
      (him : i.val ≤ if b.val < l.val then l.val else b.val)
      (hjm : j.val ≤ if b.val < l.val then b.val else l.val)
      (eq : D 5 b i = D 5 l j)
      (ht1 : D 5 b (if b.val < l.val then l.val else b.val) ≤ D 5 b i)
      (ht2 : D 5 l b ≤ D 5 b i) : False := by
    let a := if b.val < l.val then l.val else b.val
    let z := if b.val < l.val then b.val else l.val
    let top := max (degree b a) (degree l b)
    have ha : D 5 b a = degree b a := by
      dsimp [a]; split
      · exact degree_ok b l hl
      · exact degree_ok b b hb
    have htop : top ≤ degree b i := by
      apply max_le
      · rw [← ha,← degree_ok b i hi]
        exact ht1
      · rw [← degree_ok l b hb,← degree_ok b i hi]
        exact ht2
    rw [degree_ok b i hi,degree_ok l j hj] at eq
    have hu := degree_upper l.isLt hj
    have hz : j.val ≤ z := hjm
    have stop : ¬ (b.val = 0 ∨ l.val = 0 ∨ b.val = l.val ∨
        (b.val < l.val ∧ GoodPair b l) ∨ 32*(z-1)+l.val < top) := by
      intro h
      rcases h with h | h | h | h | h
      · exact hb.ne' h
      · exact hl.ne' h
      · exact hd h
      · exact hng h
      · have hbound : top ≤ 32*(z-1)+l.val := calc
          top ≤ degree b i := htop
          _ = degree l j := eq
          _ ≤ 32*(j.val-1)+l.val := hu
          _ ≤ 32*(z-1)+l.val := Nat.add_le_add_right
            (Nat.mul_le_mul_left 32 (Nat.sub_le_sub_right hz 1)) _
        exact (not_lt_of_ge hbound) h
    have h := allPairs b l
    change (if b.val = 0 ∨ l.val = 0 ∨ b.val = l.val ∨
        (b.val < l.val ∧ GoodPair b l) ∨ 32*(z-1)+l.val < top then true else
        (List.range (a+1)).all fun x => if x = 0 ∨ degree b x < top then true else
          (List.range (z+1)).all fun y => decide (y = 0 ∨ degree b x ≠ degree l y)) = true at h
    rw [if_neg stop,List.all_eq_true] at h
    have hix : i.val ≤ a := him
    have h' := h i.val (List.mem_range.mpr (by omega))
    rw [if_neg (by omega),List.all_eq_true] at h'
    have h'' := h' j.val (List.mem_range.mpr (by omega))
    simp [Nat.ne_of_gt hj,eq] at h''

  have lower_empty {b s : ℕ} (hs : 0 < s) (hb : s < b) (hn : b < 32) :
      ¬ LowerPeak 5 b s := by
    rintro ⟨i,j,hi,him,hj,hjm,he,ht1,ht2⟩
    let B : Fin 32 := ⟨b,hn⟩
    let S : Fin 32 := ⟨s,by omega⟩
    let I : Fin 32 := ⟨i,by omega⟩
    let J : Fin 32 := ⟨j,by omega⟩
    have hfalse : ¬ B.val < S.val := by dsimp [B,S]; omega
    exact checked (b:=B) (l:=S) (i:=I) (j:=J) (by dsimp [B]; omega) hs
      (by dsimp [B,S]; omega) (fun h => hfalse h.1) hi hj
      (by simp only [if_neg hfalse]; exact him) (by simp only [if_neg hfalse]; exact hjm) he
      (by simp only [if_neg hfalse]; exact ht1) ht2

  have higher_good {b l : ℕ} (hb : 0 < b) (hl : b < l) (hn : l < 32) :
      HigherPeak 5 b l → GoodPair b l := by
    rintro ⟨i,j,hi,him,hj,hjm,he,ht1,ht2⟩
    by_contra hbad
    let B : Fin 32 := ⟨b,by omega⟩
    let L : Fin 32 := ⟨l,hn⟩
    let I : Fin 32 := ⟨i,by omega⟩
    let J : Fin 32 := ⟨j,by omega⟩
    have htrue : B.val < L.val := hl
    exact checked (b:=B) (l:=L) (i:=I) (j:=J) hb (by dsimp [L]; omega)
      htrue.ne (fun h => hbad h.2) hi hj (by simp only [if_pos htrue]; exact him)
      (by simp only [if_pos htrue]; exact hjm) he (by simp only [if_pos htrue]; exact ht1) ht2

  let frobSupport (f : (ZMod 2)[X]) : Prop :=
    ∀ j ∈ f.support, ∃ r : ℕ, j = 2^r

  have frobSub (f : (ZMod 2)[X]) (hf : frobSupport f) (u v : (ZMod 2)[X]) :
      f.comp (u-v) = f.comp u - f.comp v := by
    rw [binary_comp_expansion, binary_comp_expansion f u, binary_comp_expansion f v,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨r,rfl⟩ := hf i hi
    exact sub_pow_char_pow u v r

  have frobAdd (f : (ZMod 2)[X]) (hf : frobSupport f) (u v : (ZMod 2)[X]) :
      f.comp (u+v) = f.comp u + f.comp v := by
    simpa only [CharTwo.sub_eq_add] using frobSub f hf u v

  have frobX (p : (ZMod 2)[X]) (r : ℕ) : p.comp (X^(2^r) : (ZMod 2)[X]) = p^(2^r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hx : (X^(2^(r+1)) : (ZMod 2)[X]) = (X^2).comp (X^(2^r)) := by
        rw [pow_comp,X_comp, ← pow_mul, pow_succ]
      rw [hx,← comp_assoc, show p.comp (X^2) = p^2 from expand_as_square p, pow_comp,ih,
        ← pow_mul,pow_succ]

  have frobDoubleSum (f g : (ZMod 2)[X]) (hf : frobSupport f) :
      f.comp g = ∑ i ∈ f.support, ∑ j ∈ g.support, (X^(i*j) : (ZMod 2)[X]) := by
    rw [binary_comp_expansion]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨r,rfl⟩ := hf i hi
    rw [← frobX, binary_comp_expansion]
    simp only [pow_mul]

  have frobComm (f g : (ZMod 2)[X]) (hf : frobSupport f) (hg : frobSupport g) :
      f.comp g = g.comp f := by
    rw [frobDoubleSum f g hf, frobDoubleSum g f hg, Finset.sum_comm]
    simp only [Nat.mul_comm]

  have clearConst (f : (ZMod 2)[X]) (hf : ∀ j ∈ f.support, 0 < j → ∃ r : ℕ, j = 2^r) :
      frobSupport (f.erase 0) := by
    intro j hj
    rw [support_erase] at hj
    exact hf j (Finset.mem_erase.mp hj).2 (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)

  have affine_repr (f : (ZMod 2)[X]) : f = C (f.coeff 0) + f.erase 0 :=
    (f.monomial_add_erase 0).symm

  have affine_iterate (f : (ZMod 2)[X]) (hf : frobSupport (f.erase 0)) :
      ∃ c : ZMod 2, f.comp f = (f.erase 0).comp (f.erase 0) + C c := by
    use f.coeff 0 + (f.erase 0).eval (f.coeff 0)
    calc
      f.comp f = (C (f.coeff 0) + f.erase 0).comp f := congrArg (fun p : (ZMod 2)[X] => p.comp f) (affine_repr f)
      _ = C (f.coeff 0) + (f.erase 0).comp f := by rw [add_comp, C_comp]
      _ = C (f.coeff 0) + (f.erase 0).comp (C (f.coeff 0) + f.erase 0) :=
        congrArg (fun p : (ZMod 2)[X] => C (f.coeff 0) + (f.erase 0).comp p) (affine_repr f)
      _ = _ := by rw [frobAdd _ hf, comp_C, map_add]; abel

  /- With only a constant and Frobenius monomials in each polynomial, equality of
  the second iterates forces their nonconstant terms to agree. -/
  have affine_additive_rigidity {f g : (ZMod 2)[X]}
      (hf : ∀ j ∈ f.support, 0 < j → ∃ r : ℕ, j = 2^r)
      (hg : ∀ j ∈ g.support, 0 < j → ∃ r : ℕ, j = 2^r)
      (he : f.comp f = g.comp g) : (f-g).natDegree = 0 := by
    let F := f.erase 0
    let G := g.erase 0
    have hF : frobSupport F := clearConst f hf
    have hG : frobSupport G := clearConst g hg
    obtain ⟨a,ha⟩ := affine_iterate f hF
    obtain ⟨b,hb⟩ := affine_iterate g hG
    have hes : F.comp F + C a = G.comp G + C b := ha.symm.trans (he.trans hb)
    have hq : (F-G).comp (F-G) = C (b-a) := by
      rw [sub_comp, frobSub F hF, frobSub G hG, frobComm F G hF hG, map_sub]
      have cancel (u v w : (ZMod 2)[X]) : u-v-(v-w) = u-w := by
        simp only [CharTwo.sub_eq_add]
        calc u+v+(v+w) = u+(v+v)+w := by ac_rfl
             _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
      rw [cancel, sub_eq_sub_iff_add_eq_add, add_comm (C b)]
      exact hes
    have deg : (F-G).natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hq
      rw [natDegree_comp, natDegree_C] at h
      exact (Nat.mul_eq_zero.mp h).elim id id
    have hd : f-g = (F-G) + C (f.coeff 0 - g.coeff 0) := by
      conv_lhs => rw [affine_repr f, affine_repr g]
      rw [map_sub]; dsimp [F,G]; abel
    rw [hd]
    exact Nat.eq_zero_of_le_zero ((natDegree_add_le ..).trans (by simp [deg]))

  have mul_degree_lt {p q : (ZMod 2)[X]} {a b d : ℕ}
      (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) (hd : a+b<d) :
      (p*q).coeff d = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le.trans (Nat.add_le_add hp hq)).trans_lt hd)

  have power_eight_684 (p : (ZMod 2)[X]) : (p^8).coeff 684 = 0 := by
    change (p^(2^3)).coeff 684 = 0
    rw [← map_iterateFrobenius_expand, coeff_map, coeff_expand (by decide : 0 < 2^3)]
    simp

  have power_twenty_two {f q : (ZMod 2)[X]} (hf : f = X^32+q)
      (hq : q.natDegree ≤ 24) : (f^22).coeff 684 = f.coeff 22 := by
    have hfd : f.natDegree ≤ 32 := by
      rw [hf]
      apply (natDegree_add_le ..).trans
      simp [hq.trans (by decide : 24 ≤ 32)]
    have h4 : f^4 = X^128+q^4 := by
      rw [hf]
      calc
        _ = (X^32)^4+q^4 := add_pow_char_pow (X^32 : (ZMod 2)[X]) q 2 2
        _ = _ := congrArg (fun y : (ZMod 2)[X] => y+q^4) ((pow_mul X 32 4).symm)
    have h16 : f^16 = X^512+q^16 := by
      rw [hf]
      calc
        _ = (X^32)^16+q^16 := add_pow_char_pow (X^32 : (ZMod 2)[X]) q 2 4
        _ = _ := congrArg (fun y : (ZMod 2)[X] => y+q^16) ((pow_mul X 32 16).symm)
    have hsup {u : (ZMod 2)[X]} {a : ℕ} (hu : u.natDegree ≤ a) (k : ℕ) :
        (u^k).natDegree ≤ k*a := by
      rw [natDegree_pow]; exact Nat.mul_le_mul_left k hu
    have htail : (q^16*f^6).coeff 684=0 :=
      mul_degree_lt (hsup hq 16) (hsup hfd 6) (by decide)
    have htail' : (q^4*f^2).coeff 172=0 :=
      mul_degree_lt (hsup hq 4) (hsup hfd 2) (by decide)
    rw [show f^22 = f^16*f^6 from (pow_add f 16 6), h16, add_mul, coeff_add, htail,
      add_zero, coeff_X_pow_mul', if_pos (by decide : 512 ≤ 684)]
    change (f^6).coeff 172 = _
    rw [show f^6 = f^4*f^2 from (pow_add f 4 2), h4, add_mul, coeff_add, htail',
      add_zero, coeff_X_pow_mul', if_pos (by decide : 128 ≤ 172)]
    change (f^2).coeff 44 = f.coeff 22
    rw [← map_frobenius_expand, coeff_map, coeff_expand (by decide : 0 < 2)]
    have h : ∀ x : ZMod 2, frobenius (ZMod 2) 2 x=x := by decide
    simpa using h (f.coeff 22)

  /- The 684th coefficient of the second iterate recovers the 22nd input
  coefficient. It works for arbitrary tails of degree at most 22. -/
  have coeff_684 {f r : (ZMod 2)[X]} (hf : f = X^32+X^24+r)
      (hr : r.natDegree ≤ 22) : (f.comp f).coeff 684 = f.coeff 22 := by
    have hr24 : (X^24+r).natDegree ≤ 24 := (natDegree_add_le ..).trans (by
      simp [hr.trans (by decide : 22 ≤ 24)])
    have hf' : f=X^32+(X^24+r) := by rw [hf,add_assoc]
    have hf32 : f.natDegree ≤ 32 := by
      rw [hf']; apply (natDegree_add_le ..).trans
      simp [hr24.trans (by decide : 24 ≤ 32)]
    have h22 := power_twenty_two hf' hr24
    have hfc : f.coeff 22 = r.coeff 22 := by rw [hf]; simp [coeff_X_pow]
    have hrcomp : (r.comp f).coeff 684 = f.coeff 22 := by
      rw [binary_comp_expansion, finsetSum_coeff, Finset.sum_eq_single 22, h22]
      · intro i hi hne
        have hid := le_natDegree_of_mem_supp _ hi
        have hsmall : i ≤ 21 := by omega
        apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_pow]
        exact (Nat.mul_le_mul hsmall hf32).trans_lt (by decide)
      · intro hn
        rw [h22, hfc]
        exact notMem_support_iff.mp hn
    have h32 : (f^32).coeff 684=0 := by
      convert power_eight_684 (f^4) using 1; rw [← pow_mul]
    have h24 : (f^24).coeff 684=0 := by
      convert power_eight_684 (f^3) using 1; rw [← pow_mul]
    calc
      (f.comp f).coeff 684 = ((X^32+X^24+r).comp f).coeff 684 :=
        congrArg (fun t : (ZMod 2)[X] => (t.comp f).coeff 684) hf
      _ = _ := by simp only [add_comp, pow_comp, X_comp, coeff_add, h32, h24, zero_add, hrcomp]

  have coeff_binary_frob (f : (ZMod 2)[X]) (s d : ℕ) :
      (f^(2^s)).coeff d = if 2^s ∣ d then f.coeff (d / (2^s)) else 0 := by
    rw [← map_iterateFrobenius_expand, coeff_map, coeff_expand (by positivity), iterateFrobenius_def]
    let a : ZMod 2 := if 2^s ∣ d then f.coeff (d / (2^s)) else 0
    change a^(2^s)=a
    have h : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
    rcases h a with he | he <;> rw [he] <;> simp

  let shortTail (a b c d e : ZMod 2) (z : (ZMod 2)[X]) : (ZMod 2)[X] :=
    z^32+z^16+C e*z^8+C d*z^6+C c*z^4+C b*z^2+z+C a

  have eval_shortTail (a b c d e : ZMod 2) (z : (ZMod 2)[X]) :
      (shortTail a b c d e X).comp z = shortTail a b c d e z := by
    simp [shortTail]

  /- In the sparse family with degrees 32 and 16, the sum of two output
  coefficients recovers the eighth input coefficient. -/
  have coeff_eight_shortTail (a b c d e : ZMod 2) :
      let f := shortTail a b c d e X
      (f.comp f).coeff 64 + (f.comp f).coeff 144 = e := by
    let f := shortTail a b c d e X
    change (f.comp f).coeff 64 + (f.comp f).coeff 144 = e
    have h2 (j : ℕ) := coeff_binary_frob f 1 j
    have h4 (j : ℕ) := coeff_binary_frob f 2 j
    have h8 (j : ℕ) := coeff_binary_frob f 3 j
    have h16 (j : ℕ) := coeff_binary_frob f 4 j
    have h32 (j : ℕ) := coeff_binary_frob f 5 j
    simp only [Nat.reducePow] at h2 h4 h8 h16 h32
    have h3 : f^3 = shortTail a b c d e X * f^2 := by rw [show 3 = 1+2 by decide, pow_add,pow_one]
    have h3c (n : ℕ) : (f^3).coeff n =
        (if 32≤n then (f^2).coeff (n-32) else 0) +
        (if 16≤n then (f^2).coeff (n-16) else 0) +
        e*(if 8≤n then (f^2).coeff (n-8) else 0) +
        d*(if 6≤n then (f^2).coeff (n-6) else 0) +
        c*(if 4≤n then (f^2).coeff (n-4) else 0) +
        b*(if 2≤n then (f^2).coeff (n-2) else 0) +
        (if 1≤n then (f^2).coeff (n-1) else 0) + a*(f^2).coeff n := by
      rw [h3]
      conv_lhs => dsimp only [shortTail]; rw [← pow_one (X : (ZMod 2)[X])]
      simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul', ← pow_mul,
        one_mul]
    have h6 (j : ℕ) : (f^6).coeff j =
        if 2 ∣ j then (f^3).coeff (j/2) else 0 := by
      rw [show 6=3*2 by decide,pow_mul]
      exact coeff_binary_frob (f^3) 1 j
    have hsmall (n : ℕ) : f.coeff n =
        (if n=32 then 1 else 0)+(if n=16 then 1 else 0)+
        (if n=8 then e else 0)+(if n=6 then d else 0)+
        (if n=4 then c else 0)+(if n=2 then b else 0)+
        (if n=1 then 1 else 0)+(if n=0 then a else 0) := by
      simp only [f, shortTail, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_X, coeff_C, show (1=n) ↔ (n=1) from eq_comm]
    have hfcomp : f.comp f = shortTail a b c d e f := eval_shortTail a b c d e f
    rw [hfcomp]
    simp only [shortTail, coeff_add, coeff_C_mul, coeff_C, h32, h16, h8, h6, h4, h2, h3c, hsmall]
    norm_num
    exact (show ∀ a b c d e : ZMod 2,
        b + c + e*e + d*(a+e+a) + c + b + d*e = e by decide) a b c d e

  have binary_head {p : (ZMod 2)[X]} {n : ℕ} (hn : n ≠ 0) (hp : p.natDegree=n) :
      p.coeff n = 1 := by
    have pp : p ≠ 0 := by rintro rfl; simp at hp; omega
    have h : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr pp
    exact (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) _ |>.resolve_left (hp ▸ h)

  have degree_excluded_of_equal_coeff {f g : (ZMod 2)[X]} {n : ℕ} (hn : n ≠ 0)
      (hh : f.coeff n = g.coeff n) : (f-g).natDegree ≠ n := by
    intro he
    have hl := binary_head hn he
    rw [coeff_sub, hh, sub_self] at hl
    exact zero_ne_one hl

  have short_of_conditions {f : (ZMod 2)[X]} (hf : (f-X^32).natDegree = 16)
      (hd : f.derivative=1) (hs : ∀ j∈f.support, 0<j → D 5 8 j ≤ 32*8) :
      f = shortTail (f.coeff 0) (f.coeff 2) (f.coeff 4) (f.coeff 6) (f.coeff 8) X := by
    have h16 := binary_head (by decide : 16≠0) hf
    simp [coeff_sub,coeff_X_pow] at h16
    have h1 := congrArg (fun q : (ZMod 2)[X] => q.coeff 0) hd
    simp [coeff_derivative] at h1
    have ho (t : ℕ) (ht : 0<t) : f.coeff (2*t+1) = 0 := by
      have hh := congrArg (fun q : (ZMod 2)[X] => q.coeff (2*t)) hd
      have hh0 : 2*t≠0 := by omega
      simpa [coeff_derivative, coeff_one, hh0, Nat.cast_mul,
        show (2:ZMod 2)=0 by decide] using hh
    have even_hole (n : ℕ) (hn : 0<n) (hn' : 32*8 < D 5 8 n) : f.coeff n=0 := by
      by_contra! hz
      exact (Nat.not_lt_of_ge (hs n (mem_support_iff.mpr hz) hn)) hn'
    have h10 := even_hole 10 (by decide) (by
      dsimp only [D]; rw [ degree_at_index (s:=1) (u:=2) (by decide) (by decide)]
      decide)
    have h12 := even_hole 12 (by decide) (by
      dsimp only [D]; rw [ degree_at_index (s:=2) (u:=1) (by decide) (by decide)]
      decide)
    have h14 := even_hole 14 (by decide) (by
      dsimp only [D]; rw [ degree_at_index (s:=1) (u:=3) (by decide) (by decide)]
      decide)
    have h3 := ho 1 (by decide)
    have h5 := ho 2 (by decide)
    have h7 := ho 3 (by decide)
    have h9 := ho 4 (by decide)
    have h11 := ho 5 (by decide)
    have h13 := ho 6 (by decide)
    have h15 := ho 7 (by decide)
    norm_num at h3 h5 h7 h9 h11 h13 h15
    ext j
    by_cases hj : 16<j
    · have ha : (f-X^32).coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have ha' := sub_eq_zero.mp (show f.coeff j - (X^32 : (ZMod 2)[X]).coeff j = 0 by
        simpa only [coeff_sub] using ha)
      have hz0 : j≠0 := by omega
      have hz1 : 1≠j := by omega
      have hz2 : j≠2 := by omega
      have hz4 : j≠4 := by omega
      have hz6 : j≠6 := by omega
      have hz8 : j≠8 := by omega
      have hz16 : j≠16 := by omega
      simpa [shortTail, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_X, coeff_C,
        hz0,hz1,hz2,hz4,hz6,hz8,hz16] using ha'
    · have hu : j≤16 := by omega
      interval_cases j <;> simp [shortTail, coeff_add, coeff_X_pow,
        coeff_X, coeff_C, h1,h3,h5,h7,h9,h10,h11,h12,h13,h14,h15,h16]

  have exclude_eight {f g : (ZMod 2)[X]}
      (hf : (f-X^32).natDegree=16) (hg : (g-X^32).natDegree=16)
      (df : f.derivative=1) (dg : g.derivative=1)
      (sf : ∀ j∈f.support, 0<j → D 5 8 j ≤ 32*8)
      (sg : ∀ j∈g.support, 0<j → D 5 8 j ≤ 32*8)
      (he : f.comp f=g.comp g) : (f-g).natDegree ≠ 8 := by
    have recover (p : (ZMod 2)[X]) (hp : (p-X^32).natDegree=16) (dp : p.derivative=1)
        (sp : ∀ j∈p.support, 0<j → D 5 8 j ≤ 32*8) :
        (p.comp p).coeff 64 + (p.comp p).coeff 144 = p.coeff 8 := by
      have shape := short_of_conditions hp dp sp
      exact (congrArg (fun t : (ZMod 2)[X] => (t.comp t).coeff 64+(t.comp t).coeff 144) shape).trans
          (coeff_eight_shortTail ..)
    apply degree_excluded_of_equal_coeff (by decide)
    rw [←recover f hf df sf, ←recover g hg dg sg, he]

  have tall_of_conditions {f : (ZMod 2)[X]} (hf : (f-X^32).natDegree=24)
      (hs : ∀ j∈f.support, Odd j → j≤22) :
      ∃ r : (ZMod 2)[X], f=X^32+X^24+r ∧ r.natDegree≤22 := by
    let q := f-X^32
    have hq : q.natDegree=24 := hf
    refine ⟨q-X^24, by dsimp [q]; ring, ?_⟩
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_sub]
    by_cases ha : n=23
    · subst n
      have hz : f.coeff 23=0 := by
        by_contra! hh
        have := hs _ (mem_support_iff.mpr hh) (by decide : Odd 23)
        omega
      simp [q,coeff_sub,coeff_X_pow,hz]
    by_cases ha' : n=24
    · subst n
      rw [binary_head (by decide : 24≠0) hq]
      simp [coeff_X_pow]
    · have hz : q.coeff n=0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hz,coeff_X_pow,ha']

  have exclude_twenty_two {f g : (ZMod 2)[X]}
      (hf : (f-X^32).natDegree=24) (hg : (g-X^32).natDegree=24)
      (sf : ∀ j∈f.support, Odd j → j≤22) (sg : ∀ j∈g.support, Odd j → j≤22)
      (he : f.comp f=g.comp g) : (f-g).natDegree ≠ 22 := by
    obtain ⟨r,hr,hrd⟩ := tall_of_conditions hf sf
    obtain ⟨s,hs,hsd⟩ := tall_of_conditions hg sg
    apply degree_excluded_of_equal_coeff (by decide)
    rw [←coeff_684 hr hrd, ←coeff_684 hs hsd, he]

  have small_sparse_affine {b : ℕ} {p : (ZMod 2)[X]} (hb : b ≤ 4) (hd : p.derivative = 1)
      (hs : ∀ j ∈ p.support, 0 < j → (∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) :
      ∀ j ∈ p.support, 0 < j → ∃ r : ℕ, j = 2^r := by
    intro j hj hpos
    by_contra! h
    have hbound := hs j hj hpos h
    have hnz := mem_support_iff.mp hj
    have changeCoeff (i : ℕ) := congrArg (fun t : (ZMod 2)[X] => t.coeff i) hd
    have hbig : j ≤ 5 := by omega
    interval_cases j
    · exact h 0 rfl
    · exact h 1 rfl
    · have hx := changeCoeff 2
      norm_num [coeff_derivative] at hx
      exact hnz (by simpa [coeff_one,show (3:ZMod 2)=1 by decide] using hx)
    · exact h 2 rfl
    · have hx := changeCoeff 4
      norm_num [coeff_derivative] at hx
      exact hnz (by simpa [coeff_one,show (5:ZMod 2)=1 by decide] using hx)

  have exact_support {b : ℕ} {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 32)
      (hg : IsMonicOfDegree g 32) (hb : 0 < b) (hbn : b < 32)
      (hdeg : (f-g).natDegree = b) (he : f.comp f = g.comp g) :
      ∀ j ∈ f.support, 0 < j → D 5 b j ≤ 32*b := by
    intro j hj hp
    have pow (i : ℕ) (hi : 0 < i) := power_difference_degree (k:=5) hf hg hdeg hb hbn hi
    have hl := index_le_comp_difference (k:=5) hb hbn pow f hp hj
    rw [he,←sub_comp,natDegree_comp,hg.1,←natDegree_neg (g-f),neg_sub,hdeg,Nat.mul_comm b 32] at hl
    exact hl

  have ordered_collision {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 32)
      (hg : IsMonicOfDegree g 32) (hfd : f.derivative ≠ 0) (hgd : g.derivative ≠ 0)
      (he : f.comp f = g.comp g) (hord : (g-X^32).natDegree ≤ (f-X^32).natDegree) :
      (f-g).natDegree = 0 := by
    by_contra hn
    let b := (f-g).natDegree
    have hb : 0 < b := Nat.pos_of_ne_zero hn
    have hng : (g-f).natDegree = b := by rw [←natDegree_neg (g-f),neg_sub]
    let u := f-X^32
    let v := g-X^32
    have hfu : f = X^32+u := by dsimp [u]; ring
    have hgv : g = X^32+v := by dsimp [v]; ring
    have hv : 0 < v.natDegree := by
      by_contra! hl
      have hh := eq_C_of_natDegree_eq_zero (show v.natDegree = 0 by omega)
      apply hgd
      rw [hgv,hh,derivative_add,derivative_C,add_zero,derivative_pow]
      norm_num [derivative_X]
      decide
    have hu : u.natDegree < 32 := hf.natDegree_sub_X_pow (by decide)
    have hbn : b < 32 := hf.natDegree_sub_lt (by decide) hg
    have hfsp := exact_support hf hg hb hbn rfl he
    have hgsp := exact_support hg hf hb hbn hng he.symm
    rcases tail_patterns (k:=5) hf hg hfu hgv he hb rfl hv hord hu with
      ⟨hl,heq,po⟩ | ⟨hl,heq,po⟩
    · exact lower_empty hv hl hbn po
    · have pair := higher_good hb hl (hord.trans_lt hu) po
      have hsma (hsmall : b ≤ 4) : False := by
        have hder := small_derivative_one (k:=5) hf hg (b:=b) rfl hb (by norm_num; omega) hfd he
        have aff (p : (ZMod 2)[X]) (hp : p.derivative=1)
            (hs : ∀ j ∈ p.support, 0 < j → D 5 b j ≤ 32*b) :
            ∀ j ∈ p.support, 0 < j → ∃ s : ℕ, j = 2^s :=
          small_sparse_affine hsmall hp (fun j hj hpos =>
            (restrict_support_index (n:=32) hb hbn hpos (hs j hj hpos)).2)
        exact hn (affine_additive_rigidity (aff f hder.1 hfsp) (aff g hder.2 hgsp) he)
      rcases pair with h | h | h | ⟨h,hv'⟩ | ⟨h,hv'⟩
      · exact hsma (by omega)
      · exact hsma (by omega)
      · exact hsma (by omega)
      · have hder := small_derivative_one (k:=5) hf hg (b:=b) rfl hb (by norm_num; omega) hfd he
        exact exclude_eight (heq.trans hv') hv' hder.1 hder.2 (h ▸ hfsp) (h ▸ hgsp) he h
      · have oddSp (p : (ZMod 2)[X]) (hs : ∀ j ∈ p.support, 0 < j → D 5 b j ≤ 32*b) :
            ∀ j ∈ p.support, Odd j → j ≤ 22 := by
          intro j hj ho
          have hpos : 0 < j := by obtain ⟨m,hm⟩ := ho; omega
          have hh := (restrict_support_index (n:=32) hb hbn hpos (hs j hj hpos)).1 ho
          omega
        exact exclude_twenty_two (heq.trans hv') hv' (oddSp f hfsp) (oddSp g hgsp) he h

  /- Equal second iterates in separable degree 32 differ at most by a constant. -/
  have degree32_separable {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 32)
      (hg : IsMonicOfDegree g 32) (hfd : f.derivative ≠ 0) (he : f.comp f = g.comp g) :
      (f-g).natDegree = 0 := by
    have hgd : g.derivative ≠ 0 := fun hh =>
      hfd (collision_derivative_zero (by rw [hf.1]; decide) he.symm hh)
    rcases Nat.le_total (g-X^32).natDegree (f-X^32).natDegree with h | h
    · exact ordered_collision hf hg hfd hgd he h
    · rw [←natDegree_neg (f-g),neg_sub]
      exact ordered_collision hg hf hgd hfd he.symm h

  /- The peak classification alone bounds a collision by eight unless the
  684th coefficient already distinguishes the inputs. This bound allows
  inseparable inputs provided their post-leading tails are not constant. -/
  have lifted_bound_ordered {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 32)
      (hg : IsMonicOfDegree g 32) (hg' : 0 < (g-X^32).natDegree)
      (he : f.comp f=g.comp g) (hord : (g-X^32).natDegree ≤ (f-X^32).natDegree) :
      (f-g).natDegree ≤ 8 := by
    by_contra! hlarge
    let b := (f-g).natDegree
    let u := f-X^32
    let v := g-X^32
    have hb : 0<b := by dsimp [b]; omega
    have hbn : b<32 := hf.natDegree_sub_lt (by decide) hg
    have hu : u.natDegree<32 := hf.natDegree_sub_X_pow (by decide)
    have hfu : f=X^32+u := by dsimp [u]; ring
    have hgv : g=X^32+v := by dsimp [v]; ring
    rcases tail_patterns (k:=5) hf hg hfu hgv he hb (b:=b) rfl hg' hord hu with
      ⟨hl,_,hlo⟩ | ⟨hl,huv,hhi⟩
    · exact lower_empty hg' hl hbn hlo
    · have hpair := higher_good hb hl (hord.trans_lt hu) hhi
      have hh : b=22 ∧ v.natDegree=24 := by
        change 8 < b at hlarge
        rcases hpair with h | h | h | ⟨h,_⟩ | h <;> first | exact h | omega
      obtain ⟨hb22,hv⟩ := hh
      have hgb : (g-f).natDegree = b := by rw [←natDegree_neg (g-f),neg_sub]
      have oddSp {p q : (ZMod 2)[X]} (hp : IsMonicOfDegree p 32) (hq : IsMonicOfDegree q 32)
          (hd : (p-q).natDegree=b) (hee : p.comp p=q.comp q) :
          ∀ j∈p.support, Odd j → j≤22 := by
        intro j hj ho
        have pos : 0<j := by obtain ⟨x,hx⟩ := ho; omega
        have hs := exact_support hp hq hb hbn hd hee j hj pos
        exact hb22 ▸ (restrict_support_index (n:=32) hb hbn pos hs).1 ho
      exact exclude_twenty_two (huv.trans hv) hv (oddSp hf hg rfl he)
        (oddSp hg hf hgb he.symm) he hb22

  have lifted_bound {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 32)
      (hg : IsMonicOfDegree g 32) (hf' : 0 < (f-X^32).natDegree)
      (hg' : 0 < (g-X^32).natDegree) (he : f.comp f=g.comp g) :
      (f-g).natDegree ≤ 8 := by
    rcases Nat.le_total (g-X^32).natDegree (f-X^32).natDegree with h | h
    · exact lifted_bound_ordered hf hg hg' he h
    · rw [←natDegree_neg (f-g),neg_sub]
      exact lifted_bound_ordered hg hf hf' he.symm h

  have lifted_iterates {f g : (ZMod 2)[X]} (s : ℕ) (h : f.comp f = g.comp g) :
      (f^(2^s)).comp (f^(2^s)) = (g^(2^s)).comp (g^(2^s)) := by
    induction s with
    | zero => simpa using h
    | succ s ih => rw [pow_succ,pow_mul,pow_mul,sqComp_square,sqComp_square,ih]

  /- Lift a putative smaller-degree collision to degree 32 by Frobenius.
  The bound eight then descends to four, where the original separable pair
  consists of affine additive polynomials. -/
  have lower_separable {k s : ℕ} (hk : 0<k) (hs : 0<s)
      (scale : 2^k*2^s=32) {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f (2^k))
      (hg : IsMonicOfDegree g (2^k)) (df : f.derivative ≠ 0)
      (he : f.comp f = g.comp g) : (f-g).natDegree = 0 := by
    let b := (f-g).natDegree
    by_contra hbad
    have hb : 0<b := Nat.pos_of_ne_zero hbad
    have hbn : b<2^k := hf.natDegree_sub_lt (by positivity) hg
    have dg : g.derivative ≠ 0 := fun h =>
      df (collision_derivative_zero (by rw [hf.1]; positivity) he.symm h)
    have tail (p : (ZMod 2)[X]) (hp : p.derivative≠0) : 0<(p-X^(2^k)).natDegree := by
      by_contra! h
      have hc := eq_C_of_natDegree_eq_zero (show (p-X^(2^k)).natDegree=0 by omega)
      have eqp : p=X^(2^k)+C ((p-X^(2^k)).coeff 0) := by rw [←hc]; ring
      apply hp
      rw [eqp,derivative_add,derivative_C,add_zero]
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
      rw [pow_succ,pow_mul,derivative_pow]
      simp
      left
      decide
    have lift (p : (ZMod 2)[X]) (hp : p.derivative≠0) : 0<(p^(2^s)-X^32).natDegree := by
      rw [←scale,pow_mul,←sub_pow_char_pow,natDegree_pow]
      exact Nat.mul_pos (by positivity) (tail p hp)
    have hB := lifted_bound (scale ▸ hf.pow (2^s)) (scale ▸ hg.pow (2^s))
      (lift f df) (lift g dg) (lifted_iterates s he)
    rw [←sub_pow_char_pow, natDegree_pow] at hB
    change 2^s*b≤8 at hB
    have hs2 : 2≤2^s := Nat.le_self_pow hs.ne' 2
    have h2b := Nat.mul_le_mul_right b hs2
    have hsmall : b≤4 := by omega
    have hhalf : 2*b≤2^k := by
      by_contra! h
      have hh := Nat.mul_lt_mul_of_pos_right h (show 0<2^s by positivity)
      rw [scale] at hh
      have heq : 2*b*2^s=2*(2^s*b) := by ring
      omega
    have dd := small_derivative_one hf hg rfl hb hhalf df he
    have aff {p q : (ZMod 2)[X]} (hp : IsMonicOfDegree p (2^k)) (hq : IsMonicOfDegree q (2^k))
        (hd : (p-q).natDegree=b) (he' : p.comp p=q.comp q) (dp : p.derivative=1) :
        ∀ j∈p.support, 0<j → ∃ r : ℕ, j=2^r :=
      small_sparse_affine hsmall dp (fun j hj hj' =>
        (collision_support hb hbn hq.1 hd he'
          (fun _ hi => power_difference_degree hp hq hd hb hbn hi) hj' hj).2)
    have hgb : (g-f).natDegree=b := by rw [←natDegree_neg (g-f),neg_sub]
    exact hbad (affine_additive_rigidity (aff hf hg rfl he dd.1) (aff hg hf hgb he.symm dd.2) he)

  let collisionAt (n : ℕ) := ∀ f g : (ZMod 2)[X], IsMonicOfDegree f n →
    IsMonicOfDegree g n → f.comp f=g.comp g → (f-g).natDegree=0

  have descend_to (n : ℕ) (hn : 0<n)
      (hsep : ∀ f g : (ZMod 2)[X], IsMonicOfDegree f n → IsMonicOfDegree g n →
        f.derivative≠0 → f.comp f=g.comp g → (f-g).natDegree=0)
      (ih : collisionAt (n/2)) : collisionAt n := by
    intro f g hf hg he
    by_cases hd : f.derivative=0
    · apply inseparable_descent hn ⟨hf.2,hf.1⟩ ⟨hg.2,hg.1⟩ he hd
      exact fun u hu v hv h => ih u v ⟨hu.2,hu.1⟩ ⟨hv.2,hv.1⟩ h
    · exact hsep f g hf hg hd he

  /- The complete collision classifications, including the inseparable inputs. -/
  have through_degree32 :
      ∀ n ∈ [4,8,16,32], ∀ f g : (ZMod 2)[X], IsMonicOfDegree f n →
        IsMonicOfDegree g n → f.comp f = g.comp g → (f-g).natDegree=0 := by
    have base : collisionAt 2 := fun _ _ hf hg he => quadraticCollision hf hg he
    have four := descend_to 4 (by decide)
      (fun _ _ hf hg hdf he => lower_separable (k:=2) (s:=3) (by decide) (by decide) (by decide) hf hg hdf he) base
    have eight := descend_to 8 (by decide)
      (fun _ _ hf hg hdf he => lower_separable (k:=3) (s:=2) (by decide) (by decide) (by decide) hf hg hdf he) four
    have sixteen := descend_to 16 (by decide)
      (fun _ _ hf hg hdf he => lower_separable (k:=4) (s:=1) (by decide) (by decide) (by decide) hf hg hdf he) eight
    have thirtyTwo := descend_to 32 (by decide)
      (fun _ _ hf hg hdf he => degree32_separable hf hg hdf he) sixteen
    intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact four
    · exact eight
    · exact sixteen
    · exact thirtyTwo
  exact through_degree32

set_option maxHeartbeats 8000000 in
/-- The even-degree fiber count of @darylmartis in the merged parent reduction, localized
to the one degree whose collision classification is supplied. Its special
pairs are the two constant translates of X+A(X²+X). -/
theorem even_image_of_classification (k₀ : ℕ)
    (hc : ∀ f g : (ZMod 2)[X], IsMonicOfDegree f (2*(k₀+1)) →
      IsMonicOfDegree g (2*(k₀+1)) → f.comp f=g.comp g → (f-g).natDegree=0) :
    OMA.S_oeis_a350520.a (2*(k₀+1)) = 2^(2*(k₀+1))-2^k₀ := by
  let dom (n : ℕ) : Set (ZMod 2)[X] := {f | f.Monic ∧ f.natDegree = n}
  let T : (ZMod 2)[X] := X + 1
  let Y : (ZMod 2)[X] := X ^ 2 + X
  let special (n : ℕ) : Set (ZMod 2)[X] := {f | f ∈ dom n ∧ f.comp T = f + 1}

  have dom_card (n : ℕ) : (dom n).ncard = 2 ^ n := by
    change Nat.card {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} = _
    rw [Nat.card_congr ((monicEquivDegreeLT (R := ZMod 2) n).trans
        (degreeLTEquiv (ZMod 2) n).toEquiv)]
    simp [Nat.card_eq_fintype_card]

  have poly_normal (f : (ZMod 2)[X]) : ∃ a b : (ZMod 2)[X], f = a.comp Y + X * b.comp Y := by
    induction f using Polynomial.recOnHorner with
    | M0 => exact ⟨0, 0, by simp⟩
    | MC p c _ _ ih =>
      obtain ⟨a,b,rfl⟩ := ih
      exact ⟨a + C c,b, by simp [add_comp]; ring⟩
    | MX p _ ih =>
      obtain ⟨a,b,rfl⟩ := ih
      refine ⟨X * b, a + b, ?_⟩
      simp only [mul_comp, X_comp, add_comp]
      unfold Y
      linear_combination -X * CharTwo.add_self_eq_zero (b.comp (X ^ 2 + X))

  have Y_deg : Y.natDegree = 2 := by
    unfold Y
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp

  have Y_shift : Y.comp T = Y := by
    simp only [Y, pow_comp, X_comp, add_comp, T]
    linear_combination X * CharTwo.add_self_eq_zero (1 : (ZMod 2)[X]) + CharTwo.add_self_eq_zero (1 : (ZMod 2)[X])

  have affine_normal (f : (ZMod 2)[X]) (hf : f.comp T = f + 1) :
      ∃ a : (ZMod 2)[X], f = X + a.comp Y := by
    obtain ⟨a,b,rfl⟩ := poly_normal f
    rw [add_comp, mul_comp, comp_assoc, comp_assoc, Y_shift, X_comp] at hf
    have hb : b.comp Y = 1 := by unfold T at hf; linear_combination hf
    exact ⟨a, by rw [hb, mul_one, add_comm]⟩

  have affine_deg (p : (ZMod 2)[X]) (hp : p.natDegree ≠ 0) :
      (X + p.comp Y).natDegree = 2 * p.natDegree := by
    have h : (p.comp Y).natDegree = p.natDegree * 2 := by rw [natDegree_comp, Y_deg]
    rw [natDegree_add_eq_right_of_natDegree_lt, h, Nat.mul_comm]
    rw [natDegree_X, h]
    omega

  have affine_pos {f a : (ZMod 2)[X]} {n : ℕ} (hn : 1 < n) (hf : f.natDegree = n)
      (ha : f = X + a.comp Y) : a.natDegree ≠ 0 := by
    intro h
    rw [ha, eq_C_of_natDegree_eq_zero h, C_comp, natDegree_X_add_C] at hf
    omega

  have special_even (n : ℕ) (hn : 0 < n) :
      special (2*n) = (fun a : (ZMod 2)[X] => X + a.comp Y) '' dom n := by
    ext f
    constructor
    · rintro ⟨⟨hm,hd⟩, hs⟩
      obtain ⟨a,ha⟩ := affine_normal f hs
      have hp := affine_pos (by omega) hd ha
      have he := affine_deg a hp
      rw [← ha, hd] at he
      exact ⟨a, ⟨P_monic a (by rintro rfl; simp at hp), by omega⟩, ha.symm⟩
    · rintro ⟨a, ⟨hm, hd⟩, rfl⟩
      have he := affine_deg a (by omega)
      refine ⟨⟨P_monic _ ?_, by simpa [hd] using he⟩, ?_⟩
      · intro h
        change X + a.comp Y = 0 at h
        rw [h, natDegree_zero, hd] at he
        omega
      · change (X + a.comp Y).comp T = X + a.comp Y + 1
        rw [add_comp, comp_assoc, Y_shift, X_comp]
        unfold T
        ring

  have special_even_card (n : ℕ) (hn : 0 < n) :
      (special (2*n)).ncard = 2 ^ n := by
    rw [special_even n hn, Set.InjOn.ncard_image, dom_card]
    intro a _ b _ hab
    exact comp_inj (by rw [Y_deg]; decide) (add_left_cancel hab)

  let sqComp (f : (ZMod 2)[X]) := f.comp f
  let discarded (n : ℕ) : Set (ZMod 2)[X] := {f | f ∈ special n ∧ f.coeff 0 = 1}

  have toggle_dom {n : ℕ} (hn : 0 < n) {f : (ZMod 2)[X]} (hf : f ∈ dom n) : f+1 ∈ dom n := by
    have hd : (f+1).natDegree = n := by
      rw [natDegree_add_eq_left_of_natDegree_lt, hf.2]
      simpa [hf.2]
    exact ⟨P_monic _ (by intro h; rw [h, natDegree_zero] at hd; omega), hd⟩

  have toggle_special {n : ℕ} (hn : 0 < n) {f : (ZMod 2)[X]} (hf : f ∈ special n) :
      f+1 ∈ special n :=
    ⟨toggle_dom hn hf.1, by simp only [add_comp, one_comp, hf.2]⟩

  have toggle_constant (f : (ZMod 2)[X]) : (f+1).coeff 0 = f.coeff 0 + 1 := by simp

  have toggle_sq {n : ℕ} {f : (ZMod 2)[X]} (hf : f ∈ special n) : sqComp (f+1) = sqComp f := by
    have he := congrArg (fun q : (ZMod 2)[X] => q.comp f) hf.2
    simp only [comp_assoc, T, add_comp, X_comp, one_comp] at he
    simp only [sqComp, add_comp, one_comp, he, CharTwo.add_cancel_right]

  have dom_finite (n : ℕ) : (dom n).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [dom_card]; positivity)

  have special_split (n : ℕ) (hn : 0 < n) : (special n).ncard = 2 * (discarded n).ncard := by
    have ho : discarded n ⊆ special n := fun _ h => h.1
    have hf : (special n).Finite := (dom_finite n).subset fun _ h => h.1
    have he : Set.BijOn (fun f : (ZMod 2)[X] => f+1) (discarded n) (special n \ discarded n) := by
      refine ⟨?_, fun _ _ _ _ h => add_right_cancel h, ?_⟩
      · intro f h
        refine ⟨toggle_special hn h.1, ?_⟩
        intro h'
        have := h'.2
        rw [toggle_constant, h.2, CharTwo.add_self_eq_zero] at this
        exact zero_ne_one this
      · intro f h
        have h0 : f.coeff 0 = 0 := by
          have h1 : f.coeff 0 ≠ 1 := fun he => h.2 ⟨h.1, he⟩
          exact (binary _).resolve_right h1
        exact ⟨f+1, ⟨toggle_special hn h.1, by simp [h0]⟩,
          CharTwo.add_cancel_right ..⟩
    have hc := Set.ncard_sdiff_add_ncard_of_subset ho hf
    rw [← he.ncard_eq] at hc
    omega

  have image_representatives (n : ℕ) (hn : 0 < n) :
      sqComp '' dom n = sqComp '' (dom n \ discarded n) := by
    apply Set.Subset.antisymm _ (Set.image_mono (fun _ h => h.1))
    rintro _ ⟨f,hf,rfl⟩
    by_cases ho : f ∈ discarded n
    · refine ⟨f+1, ⟨toggle_dom hn hf, ?_⟩, toggle_sq ho.1⟩
      intro h'
      have := h'.2
      rw [toggle_constant, ho.2, CharTwo.add_self_eq_zero] at this
      exact zero_ne_one this
    · exact ⟨f, ⟨hf,ho⟩, rfl⟩

  have image_card (n : ℕ) (hn : 0 < n)
      (hcoll : ∀ f ∈ dom n, ∀ g ∈ dom n, sqComp f = sqComp g →
        f = g ∨ (g = f+1 ∧ f ∈ special n)) :
      (sqComp '' dom n).ncard = 2^n - (discarded n).ncard := by
    have hsub : discarded n ⊆ dom n := fun _ h => h.1.1
    have hinj : Set.InjOn sqComp (dom n \ discarded n) := by
      intro f hf g hg he
      rcases hcoll f hf.1 g hg.1 he with h | ⟨rfl,hs⟩
      · exact h
      · exfalso
        have hf1 : f.coeff 0 ≠ 1 := fun h => hf.2 ⟨hs,h⟩
        have hg1 : f.coeff 0 + 1 ≠ 1 := by
          intro h
          exact hg.2 ⟨toggle_special hn hs, (toggle_constant f).trans h⟩
        exact hg1 (by rw [(binary _).resolve_right hf1, zero_add])
    rw [image_representatives _ hn, hinj.ncard_image, Set.ncard_sdiff' hsub (dom_finite n), dom_card]

  let collision (n : ℕ) := ∀ f ∈ dom n, ∀ g ∈ dom n, sqComp f = sqComp g →
    f = g ∨ (g = f+1 ∧ f ∈ special n)

  have collision_of_constant (n : ℕ) (hn : 0 < n)
      (hc : ∀ f ∈ dom n, ∀ g ∈ dom n, sqComp f = sqComp g → (g-f).natDegree = 0) :
      collision n := by
    intro f hf g hg he
    have h := eq_C_of_natDegree_eq_zero (hc f hf g hg he)
    rcases binary ((g-f).coeff 0) with h0 | h1
    · rw [h0, C_0] at h
      exact Or.inl (sub_eq_zero.mp h).symm
    · rw [h1, C_1] at h
      have hgf : g = f+1 := by linear_combination h
      refine Or.inr ⟨hgf, hf, ?_⟩
      apply comp_inj (show 0 < f.natDegree by rw [hf.2]; exact hn)
      rw [hgf] at he
      change f.comp f = (f+1).comp (f+1) at he
      rw [add_comp, one_comp] at he
      change (f.comp T).comp f = (f+1).comp f
      have hT : T.comp f = f+1 := by simp [T,add_comp]
      rw [comp_assoc, hT, add_comp, one_comp, he, CharTwo.add_cancel_right]

  have even_count (k : ℕ) (h : collision (2*(k+1))) :
      (sqComp '' dom (2*(k+1))).ncard = 2^(2*(k+1)) - 2^k := by
    have hs := special_split (2*(k+1)) (by omega)
    rw [special_even_card (k+1) (by omega), pow_succ] at hs
    rw [image_card _ (by omega) h]
    omega

  apply even_count
  apply collision_of_constant _ (by omega)
  exact fun f hf g hg he => hc g f ⟨hg.2,hg.1⟩ ⟨hf.2,hf.1⟩ he.symm

/-- The number of distinct second iterates of monic binary degree-32 inputs. -/
theorem image_count_32 : OMA.S_oeis_a350520.a 32 = 4294934528 := by
  have h := even_image_of_classification 15 (through_degree32 32 (by decide))
  exact h.trans (by decide)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 16384 in
theorem degree64_of_sparse_collision
    (low : ∀ f g : (ZMod 2)[X], (f.coeff 64=1 ∧ f.coeff 1=1 ∧ ∀ j : ℕ,
      j ∉ ([0,1,2,4,6,8,10,12,14,16,18,20,24,32,64] : List ℕ) → f.coeff j=0) →
      (g.coeff 64=1 ∧ g.coeff 1=1 ∧ ∀ j : ℕ,
      j ∉ ([0,1,2,4,6,8,10,12,14,16,18,20,24,32,64] : List ℕ) → g.coeff j=0) →
      f.comp f=g.comp g → (f-g).natDegree=0) :
    ∀ f g : (ZMod 2)[X], IsMonicOfDegree f 64 → IsMonicOfDegree g 64 →
      f.comp f=g.comp g → (f-g).natDegree=0 := by
  let D (k w j : ℕ) : ℕ := 2^k*j-(2^k-w)*2^(j.factorization 2)

  have frob_comp (p : (ZMod 2)[X]) (k : ℕ) : p.comp (X^(2^k) : (ZMod 2)[X]) = p^(2^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hx : (X^(2^(k+1)) : (ZMod 2)[X]) = (X^2).comp (X^(2^k)) := by
        rw [pow_comp,X_comp, ← pow_mul, pow_succ]
      rw [hx,← comp_assoc, show p.comp (X^2) = p^2 from expand_as_square p, pow_comp,ih,
        ← pow_mul,pow_succ]

  /- Removing the leading Frobenius turns an equality of iterates into an equality
  of two composition differences with different inner difference degrees. -/
  have collision_peak_identity {k : ℕ} {f g u : (ZMod 2)[X]}
      (hf : f = X^(2^k)+u) (he : f.comp f = g.comp g) :
      u.comp f-u.comp g = (f-g).comp g-(f-g).comp (X^(2^k)) := by
    have hff : f.comp f = f^(2^k)+u.comp f := by
      conv_lhs => lhs; rw [hf]
      simp [add_comp,pow_comp]
    have hfg : f.comp g = g^(2^k)+u.comp g := by
      conv_lhs => lhs; rw [hf]
      simp [add_comp,pow_comp]
    have hgf : (f-g)^(2^k) = f^(2^k)-g^(2^k) := sub_pow_char_pow _ _ _
    rw [frob_comp, hgf, sub_comp, ← he, hff,hfg]
    simp only [CharTwo.sub_eq_add]
    simp [add_assoc,add_left_comm,add_comm]
    rw [← add_assoc (g^(2^k)) (g^(2^k)), CharTwo.add_self_eq_zero, zero_add,
      ← add_assoc (f^(2^k)) (f^(2^k)), CharTwo.add_self_eq_zero, zero_add]

  have positive_term {k w j : ℕ} (hw : 0 < w) (hwn : w < 2^k) (hj : 0 < j) :
      0 < D k w j := by
    obtain ⟨s,m,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
    dsimp only [D]; rw [degree_at_index hwn.le hs]
    exact Nat.mul_pos (by positivity) (by omega)

  /- A positive composition difference attains its highest degree at a supported
  positive exponent of the outer polynomial. -/
  have peak_index {k w : ℕ} {f g p : (ZMod 2)[X]}
      (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
      (hd : (f-g).natDegree = w) (hw : 0 < w) (hwn : w < 2^k)
      (hp : 0 < p.natDegree) :
      ∃ j ∈ p.support, 0 < j ∧
        (p.comp f-p.comp g).natDegree = D k w j ∧
        ∀ i ∈ p.support, 0 < i → D k w i ≤ D k w j := by
    classical
    have hpower (j : ℕ) (hj : 0 < j) :
        (f^j-g^j).natDegree = D k w j := power_difference_degree hf hg hd hw hwn hj
    have hlower (i : ℕ) (hi : i ∈ p.support) (hp' : 0 < i) :
        D k w i ≤ (p.comp f-p.comp g).natDegree :=
      index_le_comp_difference hw hwn hpower p hp' hi
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have hlead := natDegree_mem_support_of_nonzero hp0
    have pos := (positive_term hw hwn hp).trans_le (hlower _ hlead hp)
    let T (j : ℕ) := (f^j-g^j).natDegree
    obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup p.support ⟨p.natDegree, hlead⟩ T
    have hupper : (p.comp f-p.comp g).natDegree ≤ T j := by
      rw [binary_comp_expansion p f,binary_comp_expansion p g,← Finset.sum_sub_distrib]
      apply natDegree_sum_le_of_forall_le
      intro i hi
      exact hmax ▸ Finset.le_sup (f := T) hi
    have hjpos : 0 < j := by
      by_contra! h
      have h0 : j = 0 := by omega
      simp [T,h0] at hupper
      omega
    have hmax' : (p.comp f-p.comp g).natDegree = D k w j :=
      (hupper.trans_eq (hpower j hjpos)).antisymm (hlower j hj hjpos)
    exact ⟨j,hj,hjpos,hmax',fun i hi hpos => hmax' ▸ hlower i hi hpos⟩

  have D_strict {k b s j : ℕ} (h : s < b) (hb : b < 2^k) (hj : 0 < j) :
      D k s j < D k b j := by
    obtain ⟨e,_,⟨u,rfl⟩,hu⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
    dsimp only [D]; rw [degree_at_index (h.trans hb).le hu,degree_at_index hb.le hu]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

  /- Numeric peaks when the larger tail has the same degree as the difference.
  The peak index on the smaller-weight side cannot exceed the smaller tail. -/
  let LowerPeak (k b s : ℕ) : Prop :=
    ∃ i j, 0 < i ∧ i ≤ b ∧ 0 < j ∧ j ≤ s ∧ D k b i = D k s j ∧
      D k b b ≤ D k b i ∧ D k s b ≤ D k b i

  /- Numeric peaks when the two tails have the same degree. -/
  let HigherPeak (k b l : ℕ) : Prop :=
    ∃ i j, 0 < i ∧ i ≤ l ∧ 0 < j ∧ j ≤ b ∧ D k b i = D k l j ∧
      D k b l ≤ D k b i ∧ D k l b ≤ D k b i

  have tail_patterns {k b : ℕ} {f g u v : (ZMod 2)[X]}
      (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
      (hfu : f = X^(2^k)+u) (hgv : g = X^(2^k)+v)
      (hcol : f.comp f = g.comp g) (hb : 0 < b) (hdeg : (f-g).natDegree = b)
      (hlo : 0 < v.natDegree) (hord : v.natDegree ≤ u.natDegree)
      (hu : u.natDegree < 2^k) :
      (v.natDegree < b ∧ u.natDegree = b ∧ LowerPeak k b v.natDegree) ∨
      (b < v.natDegree ∧ u.natDegree = v.natDegree ∧ HigherPeak k b v.natDegree) := by
    have he := collision_peak_identity hfu hcol
    have hz : f-g = u-v := by rw [hfu,hgv]; ring
    have hvw : (g-X^(2^k)).natDegree = v.natDegree := by rw [hgv,add_sub_cancel_left]
    have hun : u ≠ 0 := by rintro rfl; simp at hord; omega
    have hvn : v ≠ 0 := by rintro rfl; simp at hlo
    have hhn : f-g ≠ 0 := by intro e; rw [e,natDegree_zero] at hdeg; omega
    have hbn : b<2^k := by rw [←hdeg]; exact hf.natDegree_sub_lt (by positivity) hg
    obtain ⟨i,hi,hip,hw,hmax⟩ := peak_index hf hg hdeg hb hbn (hlo.trans_le hord)
    obtain ⟨j,hj,hjp,hr,hmax'⟩ := peak_index hg (isMonicOfDegree_X_pow (ZMod 2) (2^k)) hvw hlo
      (hord.trans_lt hu) (show 0 < (f-g).natDegree by omega)
    have hpeak : D k b i = D k v.natDegree j := by rw [←hw,←hr,he]
    have hi' := le_natDegree_of_mem_supp _ hi
    have hj' := le_natDegree_of_mem_supp _ hj
    have topu := hmax _ (natDegree_mem_support_of_nonzero hun) (hlo.trans_le hord)
    have toph := hmax' _ (natDegree_mem_support_of_nonzero hhn) (show 0 < (f-g).natDegree by omega)
    rw [hdeg,← hpeak] at toph
    by_cases hl : v.natDegree < u.natDegree
    · have hub : u.natDegree = b := by
        rw [hz,natDegree_sub_eq_left_of_natDegree_lt hl] at hdeg
        exact hdeg
      have hjs : j ≤ v.natDegree := by
        by_contra! hx
        have hjnz := mem_support_iff.mp hj
        rw [hz, coeff_sub,coeff_eq_zero_of_natDegree_lt hx,sub_zero] at hjnz
        have hh := hmax j (mem_support_iff.mpr hjnz) hjp
        rw [hpeak] at hh
        have hsmall : v.natDegree < b := hl.trans_eq hub
        exact (Nat.not_le_of_lt (D_strict hsmall hbn hjp)) hh
      refine Or.inl ⟨hl.trans_eq hub,hub,i,j,hip,hi'.trans_eq hub,hjp,hjs,hpeak,?_,toph⟩
      simpa [hub] using topu
    · have huv : u.natDegree = v.natDegree := by omega
      have hmono (p : (ZMod 2)[X]) (hnp : p ≠ 0) : p.Monic := P_monic p hnp
      have hlt := (show IsMonicOfDegree u v.natDegree from ⟨huv,hmono u hun⟩).natDegree_sub_lt
        hlo.ne' (show IsMonicOfDegree v v.natDegree from ⟨rfl,hmono v hvn⟩)
      rw [← hz,hdeg] at hlt
      exact Or.inr ⟨hlt,huv,i,j,hip,hi'.trans_eq huv,hjp,hj'.trans_eq hdeg,hpeak,huv ▸ topu,toph⟩

  have deriv_bounded {b : ℕ} (hb : 0 < b) (f : (ZMod 2)[X])
      (hs : ∀ j ∈ f.support, Odd j → j ≤ b) : f.derivative.natDegree < b := by
    suffices f.derivative.natDegree ≤ b-1 by omega
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_derivative]
    rcases Nat.even_or_odd (i+1) with ⟨t,ht⟩ | hodd
    · have hx : (i : ZMod 2)+1 = 0 := by
        rw [← Nat.cast_add_one, ht, Nat.cast_add, CharTwo.add_self_eq_zero]
      rw [hx, mul_zero]
    · have hnot : i+1 ∉ f.support := by intro h; have := hs _ h hodd; omega
      rw [notMem_support_iff.mp hnot, zero_mul]

  /- The chain rule makes the two nonzero derivatives have the same degree. -/
  have derivative_degree_eq {k : ℕ} {f g : (ZMod 2)[X]}
      (hf : f.natDegree = 2^k) (hg : g.natDegree = 2^k)
      (hdf : f.derivative ≠ 0) (he : f.comp f = g.comp g) :
      g.derivative ≠ 0 ∧ f.derivative.natDegree = g.derivative.natDegree := by
    let p := f.derivative
    let q := g.derivative
    have chain : p * p.comp f = q * q.comp g := by
      simpa only [derivative_comp] using congrArg derivative he
    have nz (r v : (ZMod 2)[X]) (hr : r ≠ 0) (hv : v.natDegree = 2^k) : r.comp v ≠ 0 := by
      intro hh
      rcases comp_eq_zero_iff.mp hh with h | h
      · exact hr h
      · have := congrArg natDegree h.2
        simp [hv] at this
    have p0 : p ≠ 0 := hdf
    have pf0 := nz p f p0 hf
    have nzprod : p * p.comp f ≠ 0 := mul_ne_zero p0 pf0
    have q0 : q ≠ 0 := by intro h; rw [chain,h,zero_mul] at nzprod; contradiction
    have qg0 := nz q g q0 hg
    refine ⟨q0, ?_⟩
    have h := congrArg natDegree chain
    simp only [natDegree_mul p0 pf0, natDegree_mul q0 qg0, natDegree_comp, hf,hg] at h
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (2^k))
    simpa only [Nat.mul_succ, Nat.add_comm] using h

  /- A positive difference degree in a separable binary compositional-square
  collision cannot be odd. This does not require a lower-half bound on b. -/
  have collision_difference_not_odd {k b : ℕ} {f g : (ZMod 2)[X]}
      (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
      (hd : (f-g).natDegree = b) (hb : 0 < b)
      (hdf : f.derivative ≠ 0) (he : f.comp f = g.comp g) : ¬ Odd b := by
    intro hodd
    have hbn : b < 2^k := hd ▸ hf.natDegree_sub_lt (by positivity) hg
    have hpf : ∀ j : ℕ, 0 < j → (f^j-g^j).natDegree =
        2^k*j-(2^k-b)*2^(j.factorization 2) :=
      fun _ hj => power_difference_degree hf hg hd hb hbn hj
    have hpBound : f.derivative.natDegree < b := deriv_bounded hb f (fun j hj ho =>
      (collision_support hb hbn hg.1 hd he hpf
        (j := j) (by obtain ⟨z,hz⟩ := ho; omega) hj).1 ho)
    obtain ⟨hq0, hdeg⟩ := derivative_degree_eq hf.1 hg.1 hdf he
    have hcoeff : f.derivative.coeff (b-1) = g.derivative.coeff (b-1) := by
      by_cases htop : f.derivative.natDegree = b-1
      · have htop' : g.derivative.natDegree = b-1 := hdeg.symm.trans htop
        rw [←htop, (P_monic _ hdf).coeff_natDegree]
        rw [htop, ←htop', (P_monic _ hq0).coeff_natDegree]
      · have hpLt : f.derivative.natDegree < b-1 := by omega
        have hqLt : g.derivative.natDegree < b-1 := by omega
        rw [coeff_eq_zero_of_natDegree_lt hpLt, coeff_eq_zero_of_natDegree_lt hqLt]
    have hzero : (f-g).derivative.coeff (b-1) = 0 := by
      rw [derivative_sub, coeff_sub, hcoeff, sub_self]
    have hfg0 : f-g ≠ 0 := by
      intro h
      rw [h,natDegree_zero] at hd
      omega
    have hone : (f-g).derivative.coeff (b-1) = 1 := by
      rw [coeff_derivative, ←Nat.cast_add_one, show b-1+1=b by omega,
        ←hd, (P_monic _ hfg0).coeff_natDegree, hd, hodd.natCast_zmod_two, one_mul]
    rw [hzero] at hone
    exact zero_ne_one hone

  /- Only the six possible powers of two dividing a positive exponent below
  64 occur in the finite degree check. -/
  let weight (i : ℕ) : ℕ :=
    if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else 32

  have weight_ok (i : Fin 64) (hi : 0 < i.val) :
      2^(i.val.factorization 2) = weight i.val := by
    obtain ⟨t,m,⟨u,hm⟩,ht⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
    have hodd : ¬ 2 ∣ m := by omega
    have hm0 : 0 < m := by omega
    have hval : i.val.factorization 2 = t := by
      rw [ht,Nat.factorization_mul (by positivity) hm0.ne',Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hodd,add_zero]
    have hsmall : t ≤ 5 := by
      by_contra! h
      have h6 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ t by omega)
      have hh := Nat.mul_le_mul_left (2^t) hm0
      have hi64 := i.isLt
      omega
    rw [hval]
    have he := i.isLt
    interval_cases t <;> norm_num [weight] at * <;> split_ifs <;> omega

  let degree (b j : ℕ) := 64*j-(64-b)*weight j
  have degree_ok (b i : Fin 64) (hi : 0 < i.val) :
      D 6 b i = degree b i := by
    simp only [D,degree,weight_ok i hi]
    rfl

  let GoodPair (b l : ℕ) : Prop :=
    b % 2 = 1 ∨ (b ≤ 20 ∧ l ≤ 32) ∨ (b = 44 ∧ l = 48)

  let instGood (b l : ℕ) : Decidable (GoodPair b l) := by unfold GoodPair; infer_instance

  /- Check only the indices whose degree can reach the two leading terms.
  The preliminary upper bound uses D(w,j) ≤ 64(j−1)+w. -/
  let checkPair (b l : Fin 64) : Bool :=
    let w := b.val
    let s := l.val
    let same := w < s
    let a := if same then s else w
    let z := if same then w else s
    let top := max (degree w a) (degree s w)
    if w = 0 ∨ s = 0 ∨ w = s ∨ GoodPair w s ∨ 64*(z-1)+s < top then true else
      (List.range (a+1)).all fun i =>
        if i = 0 ∨ degree w i < top then true else
          (List.range (z+1)).all fun j => decide (j = 0 ∨ degree w i ≠ degree s j)

  have allPairs : ∀ b l : Fin 64, checkPair b l = true := by
    dsimp only [checkPair,GoodPair,degree,weight,instGood]
    decide


  have degree_upper {l j : ℕ} (hl : l < 64) (hj : 0 < j) :
      degree l j ≤ 64*(j-1)+l := by
    have hw : 1 ≤ weight j := by unfold weight; split_ifs <;> decide
    have h := Nat.mul_le_mul_left (64-l) hw
    unfold degree
    omega

  have checked {b l i j : Fin 64} (hb : 0 < b.val) (hl : 0 < l.val)
      (hd : b.val ≠ l.val) (hng : ¬GoodPair b l)
      (hi : 0 < i.val) (hj : 0 < j.val)
      (him : i.val ≤ if b.val < l.val then l.val else b.val)
      (hjm : j.val ≤ if b.val < l.val then b.val else l.val)
      (eq : D 6 b i = D 6 l j)
      (ht1 : D 6 b (if b.val < l.val then l.val else b.val) ≤ D 6 b i)
      (ht2 : D 6 l b ≤ D 6 b i) : False := by
    let a := if b.val < l.val then l.val else b.val
    let z := if b.val < l.val then b.val else l.val
    let top := max (degree b a) (degree l b)
    have ha : D 6 b a = degree b a := by
      dsimp [a]; split
      · exact degree_ok b l hl
      · exact degree_ok b b hb
    have htop : top ≤ degree b i := by
      apply max_le
      · rw [← ha,← degree_ok b i hi]
        exact ht1
      · rw [← degree_ok l b hb,← degree_ok b i hi]
        exact ht2
    rw [degree_ok b i hi,degree_ok l j hj] at eq
    have hu := degree_upper l.isLt hj
    have hz : j.val ≤ z := hjm
    have stop : ¬ (b.val = 0 ∨ l.val = 0 ∨ b.val = l.val ∨
        GoodPair b l ∨ 64*(z-1)+l.val < top) := by
      intro h
      rcases h with h | h | h | h | h
      · exact hb.ne' h
      · exact hl.ne' h
      · exact hd h
      · exact hng h
      · have hbound : top ≤ 64*(z-1)+l.val := calc
          top ≤ degree b i := htop
          _ = degree l j := eq
          _ ≤ 64*(j.val-1)+l.val := hu
          _ ≤ 64*(z-1)+l.val := Nat.add_le_add_right
            (Nat.mul_le_mul_left 64 (Nat.sub_le_sub_right hz 1)) _
        exact (not_lt_of_ge hbound) h
    have h := allPairs b l
    change (if b.val = 0 ∨ l.val = 0 ∨ b.val = l.val ∨
        GoodPair b l ∨ 64*(z-1)+l.val < top then true else
        (List.range (a+1)).all fun x => if x = 0 ∨ degree b x < top then true else
          (List.range (z+1)).all fun y => decide (y = 0 ∨ degree b x ≠ degree l y)) = true at h
    rw [if_neg stop,List.all_eq_true] at h
    have hix : i.val ≤ a := him
    have h' := h i.val (List.mem_range.mpr (by omega))
    rw [if_neg (by omega),List.all_eq_true] at h'
    have h'' := h' j.val (List.mem_range.mpr (by omega))
    simp [Nat.ne_of_gt hj,eq] at h''

  have lower_good {b s : ℕ} (hs : 0 < s) (hb : s < b) (hn : b < 64) :
      LowerPeak 6 b s → GoodPair b s := by
    rintro ⟨i,j,hi,him,hj,hjm,he,ht1,ht2⟩
    by_contra hbad
    let B : Fin 64 := ⟨b,hn⟩
    let S : Fin 64 := ⟨s,by omega⟩
    let I : Fin 64 := ⟨i,by omega⟩
    let J : Fin 64 := ⟨j,by omega⟩
    have hfalse : ¬ B.val < S.val := by dsimp [B,S]; omega
    exact checked (b:=B) (l:=S) (i:=I) (j:=J) (by dsimp [B]; omega) hs
      (by dsimp [B,S]; omega) hbad hi hj
      (by simp only [if_neg hfalse]; exact him) (by simp only [if_neg hfalse]; exact hjm) he
      (by simp only [if_neg hfalse]; exact ht1) ht2

  have higher_good {b l : ℕ} (hb : 0 < b) (hl : b < l) (hn : l < 64) :
      HigherPeak 6 b l → GoodPair b l := by
    rintro ⟨i,j,hi,him,hj,hjm,he,ht1,ht2⟩
    by_contra hbad
    let B : Fin 64 := ⟨b,by omega⟩
    let L : Fin 64 := ⟨l,hn⟩
    let I : Fin 64 := ⟨i,by omega⟩
    let J : Fin 64 := ⟨j,by omega⟩
    have htrue : B.val < L.val := hl
    exact checked (b:=B) (l:=L) (i:=I) (j:=J) hb (by dsimp [L]; omega)
      htrue.ne hbad hi hj (by simp only [if_pos htrue]; exact him)
      (by simp only [if_pos htrue]; exact hjm) he (by simp only [if_pos htrue]; exact ht1) ht2

  have high_odd {f : (ZMod 2)[X]} (hf : f.natDegree = 64)
      (h : (f-X^64).natDegree ≤ 48) {t d : ℕ} (ht : 0<t) (hd : 32<d) :
      (f^(2*t+1)).coeff (128*t+d) = f.coeff d := by
    let q := f^t - (X^64)^t
    have hx : (X^64 : (ZMod 2)[X]).natDegree = 64 := by simp
    have hq : q.natDegree ≤ 64*(t-1)+48 := (powerSubBound hf hx t).trans (by omega)
    have hqt : (q^2*f).natDegree ≤ 128*t+32 := by
      apply (natDegree_mul_le ..).trans
      rw [natDegree_pow,hf]
      omega
    have small : (q^2*f).coeff (128*t+d)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have sum : (X^64)^t+q=f^t := by dsimp [q]; ring
    have rep : f^(2*t+1) = X^(128*t)*f + q^2*f := by
      rw [pow_succ,Nat.mul_comm 2 t,pow_mul,←sum,show ((X^64)^t+q)^2 = ((X^64)^t)^2+q^2 from add_pow_char_pow _ _ 2 1]
      rw [add_mul,←pow_mul,←pow_mul]
      ring_nf
    rw [rep,coeff_add,small,add_zero,coeff_X_pow_mul',if_pos (by omega)]
    simp

  have frobCoeff (f : (ZMod 2)[X]) (s d : ℕ) :
      (f^(2^s)).coeff d = if 2^s ∣ d then f.coeff (d / (2^s)) else 0 := by
    rw [← map_iterateFrobenius_expand, coeff_map, coeff_expand (by positivity), iterateFrobenius_def]
    let a : ZMod 2 := if 2^s ∣ d then f.coeff (d/(2^s)) else 0
    change a^(2^s)=a
    have h : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
    rcases h a with he | he <;> rw [he] <;> simp

  /- The 2736th output coefficient recovers the 44th input coefficient
  whenever the only terms above degree 44 have degrees 48 and 64. -/
  have coeff_2736 {f r : (ZMod 2)[X]} (hf : f=X^64+X^48+r)
      (hdeg : f.natDegree=64) (hr : r.natDegree≤44) :
      (f.comp f).coeff 2736 = f.coeff 44 := by
    have h : (f-X^64).natDegree ≤ 48 := by
      have hrp : f-X^64 = X^48+r := by rw [hf]; ring
      rw [hrp]
      exact (natDegree_add_le ..).trans (by simp; omega)
    have p43 := high_odd hdeg h (t:=21) (d:=48) (by decide) (by decide)
    have p11 := high_odd hdeg h (t:=5) (d:=44) (by decide) (by decide)
    have p3 := high_odd hdeg h (t:=1) (d:=43) (by decide) (by decide)
    have h64 : (f^64).coeff 2736=0 := by
      change (f^(2^6)).coeff 2736=0
      rw [frobCoeff,if_neg (by decide)]
    have h48 : (f^48).coeff 2736=f.coeff 43 := by
      change (f^(3*2^4)).coeff 2736=_
      rw [pow_mul,frobCoeff,if_pos (by decide)]
      exact p3
    have h44 : (f^44).coeff 2736=f.coeff 44 := by
      change (f^(11*2^2)).coeff 2736=_
      rw [pow_mul,frobCoeff,if_pos (by decide)]
      exact p11
    have r48 : r.coeff 48=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have f48 : f.coeff 48=1 := by simp [hf,coeff_add,coeff_X_pow,r48]
    have f44 : f.coeff 44=r.coeff 44 := by simp [hf,coeff_add,coeff_X_pow]
    have f43 : f.coeff 43=r.coeff 43 := by simp [hf,coeff_add,coeff_X_pow]
    let s := r - (C (r.coeff 44)*X^44+C (r.coeff 43)*X^43)
    have hs : s.natDegree≤42 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rcases (show i = 43 ∨ i = 44 ∨ 44 < i from by omega) with rfl|rfl|hbig
      · simp [s,coeff_sub,coeff_add]
      · simp [s,coeff_sub,coeff_add]
      · have h1 : i≠44 := by omega
        have h2 : i≠43 := by omega
        simp [s,coeff_sub,coeff_add,h1,h2,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hbig)]
    have hsc : (s.comp f).coeff 2736=0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_comp,hdeg]; omega)
    have rep : f = X^64+X^48+(C (r.coeff 44)*X^44+C (r.coeff 43)*X^43)+s := by
      rw [hf]; dsimp [s]; ring
    calc
      _ = ((X^64+X^48+(C (r.coeff 44)*X^44+C (r.coeff 43)*X^43)+s).comp f).coeff 2736 :=
        congrArg (fun z : (ZMod 2)[X] => (z.comp f).coeff 2736) rep
      _ = _ := by
        simp only [add_comp,mul_comp,C_comp,pow_comp,X_comp,coeff_add,coeff_C_mul,hsc,h64,h48,h44,p43,
          f48,f44,f43,mul_one,add_zero,zero_add]
        exact (show ∀ a b : ZMod 2, a+(b*b+a)=b by decide) _ _

  have support64 {b : ℕ} {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 64)
      (hg : IsMonicOfDegree g 64) (hb : 0<b) (hbn : b<64)
      (hd : (f-g).natDegree=b) (he : f.comp f=g.comp g) :
      ∀ j∈f.support, 0<j → D 6 b j ≤ 64*b := by
    intro j hj hp
    have pow (i : ℕ) (hi : 0 < i) := power_difference_degree (k:=6) hf hg hd hb hbn hi
    have hl := index_le_comp_difference (k:=6) hb hbn pow f hp hj
    rw [he,←sub_comp,natDegree_comp,hg.1,←natDegree_neg (g-f),neg_sub,hd,Nat.mul_comm b 64] at hl
    exact hl

  have binary_top {p : (ZMod 2)[X]} {n : ℕ} (hn : 0<n) (hp : p.natDegree=n) :
      p.coeff n=1 := by
    have pp : p≠0 := by rintro rfl; simp at hp; omega
    have h : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr pp
    exact (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) _ |>.resolve_left (hp ▸ h)

  have high_shape {f : (ZMod 2)[X]} (ht : (f-X^64).natDegree=48)
      (hs : ∀ j∈f.support, 0<j → D 6 44 j ≤ 64*44) :
      ∃ r : (ZMod 2)[X], f=X^64+X^48+r ∧ r.natDegree≤44 := by
    let q := f-X^64
    have hq : q.natDegree=48 := ht
    refine ⟨q-X^48, by dsimp [q]; ring, ?_⟩
    have gap (j : ℕ) (hj : 44<j) (hj' : j<48) : f.coeff j=0 := by
      by_contra! hc
      have hh := hs j (mem_support_iff.mpr hc) (by omega)
      have ex : 64*44 < D 6 44 j := by
        interval_cases j
        · dsimp only [D]; rw [degree_at_index (s:=0) (u:=22) (by decide) (by decide)]; decide
        · dsimp only [D]; rw [degree_at_index (s:=1) (u:=11) (by decide) (by decide)]; decide
        · dsimp only [D]; rw [degree_at_index (s:=0) (u:=23) (by decide) (by decide)]; decide
      omega
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub]
    by_cases h1 : i<48
    · have h48 : i ≠ 48 := by omega
      have h64 : i ≠ 64 := by omega
      simp [q,coeff_sub,coeff_X_pow,gap i hi h1,h48,h64]
    by_cases he : i=48
    · subst i; simp [binary_top (by decide : 0<48) hq,coeff_X_pow]
    · have h48 : i ≠ 48 := by omega
      simp [coeff_eq_zero_of_natDegree_lt (show q.natDegree < i from by omega),coeff_X_pow,h48]

  have exclude44 {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 64)
      (hg : IsMonicOfDegree g 64) (tf : (f-X^64).natDegree=48)
      (tg : (g-X^64).natDegree=48) (he : f.comp f=g.comp g) : (f-g).natDegree≠44 := by
    intro hb
    have hr : (g-f).natDegree=44 := by rw [←natDegree_neg (g-f),neg_sub,hb]
    obtain ⟨u,hu,hud⟩ := high_shape tf (support64 hf hg (by decide) (by decide) hb he)
    obtain ⟨v,hv,hvd⟩ := high_shape tg (support64 hg hf (by decide) (by decide) hr he.symm)
    have same : f.coeff 44=g.coeff 44 := by rw [←coeff_2736 hu hf.1 hud,←coeff_2736 hv hg.1 hvd,he]
    have hh := binary_top (by decide : 0<44) hb
    rw [coeff_sub,same,sub_self] at hh
    exact zero_ne_one hh

  /- Sufficient low-tail test for degree 64. The only possibilities outside
  this family are excluded by the odd degree argument and coefficient 2736. -/
  have degree64_of_low_family (F : (ZMod 2)[X] → Prop)
      (capture : ∀ {b : ℕ} {f : (ZMod 2)[X]}, IsMonicOfDegree f 64 →
        (f-X^64).natDegree ≤ 32 → f.derivative = 1 → 0 < b → b ≤ 20 →
        (∀ j ∈ f.support, 0 < j → D 6 b j ≤ 64*b) → F f)
      (finite_check : ∀ f g : (ZMod 2)[X], F f → F g → f.comp f=g.comp g → (f-g).natDegree=0) :
      ∀ f g : (ZMod 2)[X], IsMonicOfDegree f 64 → IsMonicOfDegree g 64 →
        f.comp f = g.comp g → (f-g).natDegree=0 := by
    have ordered {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 64) (hg : IsMonicOfDegree g 64)
        (df : f.derivative≠0) (dg : g.derivative≠0) (he : f.comp f = g.comp g)
        (hord : (g-X^64).natDegree ≤ (f-X^64).natDegree) : (f-g).natDegree = 0 := by
      by_contra hn
      let b := (f-g).natDegree
      have hb : 0 < b := Nat.pos_of_ne_zero hn
      have hbn : b < 64 := hf.natDegree_sub_lt (by decide) hg
      have hgb : (g-f).natDegree=b := by rw [←natDegree_neg (g-f),neg_sub]
      let u := f-X^64
      let v := g-X^64
      have hfu : f=X^64+u := by dsimp [u]; ring
      have hgv : g=X^64+v := by dsimp [v]; ring
      have hv : 0 < v.natDegree := by
        by_contra! h
        have hh := eq_C_of_natDegree_eq_zero (show v.natDegree=0 from by omega)
        apply dg
        rw [hgv,hh,derivative_add,derivative_C,add_zero,derivative_pow]
        norm_num [derivative_X]
        decide
      have hu : u.natDegree < 64 := hf.natDegree_sub_X_pow (by decide)
      have notOdd := collision_difference_not_odd (k:=6) hf hg (b:=b) rfl hb df he
      have no : b%2≠1 := fun h => notOdd (Nat.odd_iff.mpr h)
      have low (hmax : b≤20) (ht : u.natDegree≤32) : False := by
        have der := small_derivative_one (k:=6) hf hg rfl hb
          (by norm_num; omega) df he
        have ff := capture hf ht der.1 hb hmax (support64 hf hg hb hbn rfl he)
        have gg := capture hg (hord.trans ht) der.2 hb hmax (support64 hg hf hb hbn hgb he.symm)
        exact hn (finite_check f g ff gg he)
      rcases tail_patterns (k:=6) hf hg hfu hgv he hb (b:=b) rfl hv hord hu with
        ⟨hl,heq,hlo⟩ | ⟨hl,heq,hhi⟩
      · rcases lower_good hv hl hbn hlo with ho | ⟨hs,_⟩ | ⟨hb44,hv48⟩
        · exact no ho
        · exact low hs (by omega)
        · omega
      · rcases higher_good hb hl (hord.trans_lt hu) hhi with ho | ⟨hs,ht⟩ | ⟨hb44,hv48⟩
        · exact no ho
        · exact low hs (heq.trans_le ht)
        · exact exclude44 hf hg (heq.trans hv48) hv48 he hb44
    intro f g hf hg he
    by_cases hdf : f.derivative=0
    · apply inseparable_descent (by decide : 0<64) ⟨hf.2,hf.1⟩ ⟨hg.2,hg.1⟩ he hdf
      intro p hp q hq hc
      exact through_degree32 32 (by decide) p q ⟨hp.2,hp.1⟩ ⟨hq.2,hq.1⟩ hc
    have hdg := (derivative_degree_eq (k:=6) hf.1 hg.1 hdf he).1
    rcases Nat.le_total (g-X^64).natDegree (f-X^64).natDegree with h | h
    · exact ordered hf hg hdf hdg he h
    · rw [←natDegree_neg (f-g),neg_sub]
      exact ordered hg hf hdg hdf he.symm h

  /- The leading term, linear term, and thirteen optional binary coefficients. -/
  let LowFamily (f : (ZMod 2)[X]) : Prop :=
    f.coeff 64 = 1 ∧ f.coeff 1 = 1 ∧
    ∀ j : ℕ, j ∉ ([0,1,2,4,6,8,10,12,14,16,18,20,24,32,64] : List ℕ) → f.coeff j = 0



  /- The low difference-degree case has only the thirteen optional even slots. -/
  have low_family {b : ℕ} {f : (ZMod 2)[X]}
      (hf : IsMonicOfDegree f 64) (ht : (f-X^64).natDegree ≤ 32)
      (hd : f.derivative = 1) (hb : 0 < b) (hb20 : b ≤ 20)
      (hs : ∀ j ∈ f.support, 0 < j → D 6 b j ≤ 64*b) : LowFamily f := by
    have h64 : f.coeff 64 = 1 := hf.1 ▸ hf.2.coeff_natDegree
    have h1 := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hd
    simp [coeff_derivative] at h1
    have odd_zero (j : ℕ) (hj : 1 < j) (ho : Odd j) : f.coeff j = 0 := by
      have h := congrArg (fun p : (ZMod 2)[X] => p.coeff (j-1)) hd
      have hne : j-1 ≠ 0 := by omega
      simp only [coeff_derivative, coeff_one, if_neg hne] at h
      rw [←Nat.cast_add_one, show j-1+1=j by omega, ho.natCast_zmod_two, mul_one] at h
      exact h
    have hole (j : ℕ) (hj : 0 < j) (hh : 64*b < D 6 b j) : f.coeff j = 0 := by
      by_contra hz
      exact (Nat.not_lt_of_ge (hs j (mem_support_iff.mpr hz) hj)) hh
    have h22 : f.coeff 22 = 0 := hole 22 (by decide) (by
      dsimp only [D]; rw [ degree_at_index (s:=1) (u:=5) (by norm_num; omega) (by decide)]
      norm_num
      omega)
    have h26 : f.coeff 26 = 0 := hole 26 (by decide) (by
      dsimp only [D]; rw [ degree_at_index (s:=1) (u:=6) (by norm_num; omega) (by decide)]
      norm_num
      omega)
    have h28 : f.coeff 28 = 0 := hole 28 (by decide) (by
      dsimp only [D]; rw [ degree_at_index (s:=2) (u:=3) (by norm_num; omega) (by decide)]
      norm_num
      omega)
    have h30 : f.coeff 30 = 0 := hole 30 (by decide) (by
      dsimp only [D]; rw [ degree_at_index (s:=1) (u:=7) (by norm_num; omega) (by decide)]
      norm_num
      omega)
    refine ⟨h64,h1,?_⟩
    intro j hj
    by_cases hjHigh : 32 < j
    · have hz : (f-X^64).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hne : j ≠ 64 := by intro he; subst j; simp at hj
      simpa [coeff_sub, coeff_X_pow, hne] using hz
    · have hjLow : j ≤ 32 := by omega
      interval_cases j <;> simp at hj <;> first
      | assumption
      | exact odd_zero _ (by decide) (by decide)


  exact degree64_of_low_family LowFamily low_family low

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 16384 in
/-- In the finite sparse family, 29 output coefficients recover all
positive input coefficients. Each Boolean circuit is checked on all 8192
inputs at once, with a separate proof that each bit computes the original
polynomial coefficient. -/
theorem sparse64_collision : ∀ f g : (ZMod 2)[X], (f.coeff 64=1 ∧ f.coeff 1=1 ∧ ∀ j : ℕ,
      j ∉ ([0,1,2,4,6,8,10,12,14,16,18,20,24,32,64] : List ℕ) → f.coeff j=0) →
      (g.coeff 64=1 ∧ g.coeff 1=1 ∧ ∀ j : ℕ,
      j ∉ ([0,1,2,4,6,8,10,12,14,16,18,20,24,32,64] : List ℕ) → g.coeff j=0) →
      f.comp f=g.comp g → (f-g).natDegree=0 := by

  let Uses (m r : Nat) := (r &&& m) = r
  let useDec (m r : Nat) : Decidable (Uses m r) := inferInstanceAs (Decidable (_ = _))
  have uses_bits (m r : Nat) : Uses m r ↔ ∀ i, r.testBit i = true → m.testBit i = true := by
    constructor
    · intro h i hi
      have he := congrArg (fun x : Nat => x.testBit i) h
      simpa [Nat.testBit_and,hi] using he
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      cases hr : r.testBit i
      · simp [Nat.testBit_and,hr]
      · simp [Nat.testBit_and,hr,h i hr]
  have uses_or (m a b : Nat) : Uses m (a ||| b) ↔ Uses m a ∧ Uses m b := by
    simp only [uses_bits,Nat.testBit_or,Bool.or_eq_true]
    aesop
  have uses_zero (m : Nat) : Uses m 0 := by simp [Uses]

  let value (m : Nat) (z : (Polynomial (ZMod 2))) (ls : List (Nat × Nat)) : (Polynomial (ZMod 2)) :=
    ls.foldr (fun t tail => (if Uses m t.2 then z^t.1 else 0)+tail) 0

  have value_append (m : Nat) (z : (Polynomial (ZMod 2))) (as bs : List (Nat × Nat)) :
      value m z (as++bs) = value m z as + value m z bs := by
    induction as with
    | nil => simp [value]
    | cons t as ih => rcases t with ⟨d,k⟩; simp [value,ih,add_assoc]

  let tagged (t : (Nat × Nat)) (as : List (Nat × Nat)) : List (Nat × Nat) :=
    as.map fun a => (t.1+a.1,t.2 ||| a.2)

  have value_tagged (m : Nat) (z : (Polynomial (ZMod 2))) (t : (Nat × Nat)) (as : List (Nat × Nat)) :
      value m z (tagged t as) = (if Uses m t.2 then z^t.1 else 0)*value m z as := by
    induction as with
    | nil => simp [value,tagged]
    | cons s as ih =>
      rcases t with ⟨td,tk⟩
      rcases s with ⟨d,k⟩
      by_cases ht : Uses m tk <;> by_cases hk : Uses m k <;>
        simp [tagged,value,uses_or,ht,hk,mul_add,pow_add] at ih ⊢ <;> assumption

  let multiply (as bs : List (Nat × Nat)) := as.flatMap (fun t => tagged t bs)

  have value_mul (m : Nat) (z : (Polynomial (ZMod 2))) (as bs : List (Nat × Nat)) :
      value m z (multiply as bs) = value m z as * value m z bs := by
    induction as with
    | nil => simp [value,multiply]
    | cons t as ih =>
      rcases t with ⟨d,k⟩
      unfold multiply at ih ⊢
      simp only [List.flatMap_cons,value_append,value_tagged,ih,value,List.foldr_cons,add_mul]

  let stretch (s : Nat) (as : List (Nat × Nat)) := as.map fun t => (t.1*2^s,t.2)

  have value_stretch (m : Nat) (z : (Polynomial (ZMod 2))) (s : Nat) (as : List (Nat × Nat)) :
      value m z (stretch s as) = (value m z as)^(2^s) := by
    induction as with
    | nil => simp [stretch,value]
    | cons t as ih =>
      rcases t with ⟨d,k⟩
      by_cases h : Uses m k <;>
       simp [stretch,value,h,←ih,add_pow_char_pow,pow_mul]

  let exponent (ss : List Nat) : Nat := ss.foldr (fun s n => 2^s+n) 0

  let products (base : List (Nat × Nat)) (ss : List Nat) : List (Nat × Nat) :=
    ss.foldr (fun s ls => multiply (stretch s base) ls) [(0,0)]

  have value_products (m : Nat) (z : (Polynomial (ZMod 2))) (base : List (Nat × Nat)) (ss : List Nat) :
      value m z (products base ss) = (value m z base)^(exponent ss) := by
    induction ss with
    | nil => simp [exponent,products,value,uses_zero]
    | cons s ss ih =>
      change value m z (multiply (stretch s base) (products base ss)) = (value m z base)^(2^s+exponent ss)
      rw [value_mul,value_stretch,ih,pow_add]

  let programs : List (List Nat × Nat) :=
    [([],1),([0],0),([1],2),([2],4),([1,2],8),([3],16),([1,3],32),
     ([2,3],64),([1,2,3],128),([4],256),([1,4],512),([2,4],1024),
     ([3,4],2048),([5],4096),([6],0)]

  let slots (ps : List (List Nat × Nat)) : List (Nat × Nat) := ps.map fun r => (exponent r.1,r.2)
  let expandPrograms (base : List (Nat × Nat)) (ps : List (List Nat × Nat)) : List (Nat × Nat) :=
    ps.flatMap fun r => tagged (0,r.2) (products base r.1)

  have expanded (m : Nat) (z : (Polynomial (ZMod 2))) (base : List (Nat × Nat)) (ps : List (List Nat × Nat)) :
      value m z (expandPrograms base ps) = value m (value m z base) (slots ps) := by
    induction ps with
    | nil => simp [expandPrograms,value,slots]
    | cons t ps ih =>
      rcases t with ⟨ss,k⟩
      unfold expandPrograms slots at ih ⊢
      simp only [List.flatMap_cons,value_append,value_tagged,ih,
        List.map_cons,value,List.foldr_cons,value_products,pow_zero]
      split <;> simp_all

  have value_comp (m : Nat) (f : (Polynomial (ZMod 2))) (ts : List (Nat × Nat)) :
      (value m X ts).comp f = value m f ts := by
    induction ts with
    | nil => simp [value]
    | cons t ts ih =>
      rcases t with ⟨d,k⟩
      by_cases h : Uses m k <;> simp [value,h,add_comp,pow_comp,ih]

  let lowPolynomial (m : Nat) : (Polynomial (ZMod 2)) := value m X (slots programs)
  let termExpansion : List (Nat × Nat) := expandPrograms (slots programs) programs

  have low_iterate (m : Nat) : (lowPolynomial m).comp (lowPolynomial m) = value m X termExpansion := by
    dsimp only [lowPolynomial,termExpansion]; rw [value_comp,expanded]

  let bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

  let requirements (n : Nat) (ts : List (Nat × Nat)) : List Nat :=
    ts.foldr (fun t rs => if n=t.1 then t.2::rs else rs) []

  let parity (m : Nat) (rs : List Nat) : Bool :=
    rs.foldr (fun r b => xor (decide (Uses m r)) b) false

  have bitValue_xor (a b : Bool) : bitValue (xor a b) = bitValue a + bitValue b := by
    cases a <;> cases b <;> decide

  have bitValue_inj : Function.Injective bitValue := by
    intro a b h
    cases a <;> cases b <;> first | rfl | norm_num [bitValue] at h

  have value_coeff (m n : Nat) (ts : List (Nat × Nat)) :
      (value m X ts).coeff n = bitValue (parity m (requirements n ts)) := by
    induction ts with
    | nil => simp [value,requirements,parity,bitValue]
    | cons t ts ih =>
      rcases t with ⟨d,r⟩
      by_cases h : n=d
      · subst d
        by_cases hu : Uses m r <;> cases hp : parity m (requirements n ts) <;>
          simp [value,requirements,parity,coeff_add,coeff_X_pow,hu,ih,hp,bitValue] <;> decide
      · by_cases hu : Uses m r <;>
          simp [value,requirements,coeff_add,coeff_X_pow,h,hu,ih]

  have low_coeff (m n : Nat) :
      (lowPolynomial m).coeff n = bitValue (parity m (requirements n (slots programs))) :=
    value_coeff m n _

  have iterate_coeff (m n : Nat) :
      ((lowPolynomial m).comp (lowPolynomial m)).coeff n =
      bitValue (parity m (requirements n termExpansion)) := by
    rw [low_iterate,value_coeff]

  let signature (m : Nat) (rs : List (List Nat)) : Nat :=
    rs.foldr (fun r t => (parity m r).toNat+2*t) 0

  have signature_congr {m m' : Nat} {ds : List Nat}
      (he : (lowPolynomial m).comp (lowPolynomial m) = (lowPolynomial m').comp (lowPolynomial m')) :
      signature m (ds.map (fun n => requirements n termExpansion)) =
      signature m' (ds.map (fun n => requirements n termExpansion)) := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      have h := congrArg (fun p : (Polynomial (ZMod 2)) => p.coeff d) he
      change ((lowPolynomial m).comp (lowPolynomial m)).coeff d = _ at h
      rw [iterate_coeff,iterate_coeff] at h
      simp only [List.map_cons,signature,List.foldr_cons,ih,bitValue_inj h]

  have requirements_append (n : Nat) (as bs : List (Nat × Nat)) :
      requirements n (as++bs) = requirements n as ++ requirements n bs := by
    induction as with
    | nil => rfl
    | cons t as ih =>
      rcases t with ⟨d,k⟩
      by_cases h : n=d
      · subst d; simp [requirements,ih]
      · simp [requirements,h,ih]

  have requirements_tagged (n : Nat) (t : (Nat × Nat)) (as : List (Nat × Nat)) :
      requirements n (tagged t as) = if t.1≤n then
        (requirements (n-t.1) as).map (fun r => t.2 ||| r) else [] := by
    rcases t with ⟨d,k⟩
    induction as with
    | nil => simp [requirements,tagged]
    | cons a as ih =>
      rcases a with ⟨e,r⟩
      change requirements n ((d+e,k|||r)::tagged (d,k) as) = _
      by_cases h : d≤n
      · have hiff : n=d+e ↔ n-d=e := by omega
        by_cases he : n-d=e <;> simp [requirements,ih,h,hiff,he]
      · have hne : n≠d+e := by omega
        simp [requirements,ih,h,hne]

  let pickProducts (n : Nat) (base : List (Nat × Nat)) (rest : Nat → List Nat) : List Nat :=
    base.flatMap fun t => if t.1≤n then (rest (n-t.1)).map (fun r => t.2 ||| r) else []

  have requirements_product (n : Nat) (as bs : List (Nat × Nat)) :
      requirements n (multiply as bs) = pickProducts n as (fun i => requirements i bs) := by
    induction as with
    | nil => rfl
    | cons t ts ih =>
      change requirements n (tagged t bs ++ multiply ts bs) = _
      rw [requirements_append,requirements_tagged,ih]
      rfl

  let gatherDegree (base : List (Nat × Nat)) (ss : List Nat) : Nat → List Nat :=
    ss.foldr (fun s next n => pickProducts n (stretch s base) next)
      (fun n => if n=0 then [0] else [])

  have requirements_products (base : List (Nat × Nat)) (ss : List Nat) (n : Nat) :
      requirements n (products base ss) = gatherDegree base ss n := by
    induction ss generalizing n with
    | nil => simp [products,gatherDegree,requirements]
    | cons s ss ih =>
      change requirements n (multiply (stretch s base) (products base ss)) =
        pickProducts n (stretch s base) (gatherDegree base ss)
      rw [requirements_product]
      simp only [ih]

  let rawRows (base : List (Nat × Nat)) (ps : List (List Nat × Nat)) (n : Nat) :=
    ps.flatMap fun p => (gatherDegree base p.1 n).map (fun r => p.2 ||| r)

  have rawRows_correct (base : List (Nat × Nat)) (ps : List (List Nat × Nat)) (n : Nat) :
      requirements n (expandPrograms base ps) = rawRows base ps n := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      change requirements n (tagged (0,p.2) (products base p.1) ++ expandPrograms base ps) = _
      rw [requirements_append,requirements_tagged,ih]
      simp only [Nat.zero_le,if_true,Nat.sub_zero,requirements_products]
      rfl

  have requirements_expansion (n : Nat) :
      requirements n termExpansion = rawRows (slots programs) programs n :=
    rawRows_correct _ _ _

  let degrees : List Nat := [118,896,1026,1028,26,514,516,34,258,130,66,4,18,1088,768,1056,1024,520,1040,194,10,672,38,64,256,16,544,80,576]

  let rows : List (List Nat) := [
      [128],
      [128,2048,128],
      [512],
      [514,1024],
      [8,130,132,137],
      [32,129,4224,4608],
      [34,64,129,131,4226,4610,5120],
      [24,36,133,134,136,145,514],
      [8,4128,4225,2432,3200,4480,129,768],
      [4104,288,385,132,208,224,400,1160,2180,4225,528],
      [264,48,145,140,148,194,128,385,516],
      [4,2,4,9,11,35,65,129,131,515,1025],
      [512,12,34,131,130,133,512],
      [4608,1280,2064],
      [64,129,4224,5120,6144,2304,6144,64],
      [768,1040,2052],
      [256,513,1025,2049,6144,4096,256],
      [36,66,131,130,133,4228,4612,5122,6144],
      [528,1028,2050],
      [2080,2177,1168,704,384,1152,2240,4240,576],
      [32,10,32,129,131],
      [4480,6272,144,7168,2080],
      [132],
      [0,4098,260,265,140,88,104,280,1032,2060,4105,16,49,56,292,2082,4129,81,76,84,66,192,321,145,141,149,195,129,385,142,140,166,196,133,136,153,148,146,176,209,198,202,208,225,132,389,390,392,401,1154,1156,1161,2179,2178,2181,4225,260,517,770,2560,4609,1029,1042,1088,1281,2053,2054,2056,2065,4098,0],
      [4,9,4104,4112,4129,6176,288,4161,2368,3136,4416,65,4225,2433,3201,4481,129,2180,2256,1168,2704,4240,2272,1728,2448,1408,1920,2432,4544,3208,1152,1664,2180,3264,2944,3456,2176,6304,6273,5264,4800,4480,5248,6336,4240,385,132,208,224,400,1160,2180,4225,256,769,896,4672,528,1281,1168,1344,3104,5136,1025,2305,2180,2128,2144,2320,3080,2052,6145,4112,4],
      [256,18,4,13,14,8,25,18,35,36,49,67,66,69,131,131,133,130,133,135,137,145,256,513,529,1025,1029,2049,2051],
      [288,80,145,140,148,194,128,385,4480,1152,4864,5136,1536,6148,3072,6656,2050],
      [1028,1033,524,280,200,328,1064,2072,4108,48,33,48,296,2084,4130,97,84,88,68,322,576,1089,161,149,153,197,387,641,1153,150,140,164,134,388,645,152,145,156,148,210,144,401,202,204,226,192,193,136,393,388,402,416,449,1158,1162,1168,1185,2181,2182,2184,2193,4227,4226,4229,532,2562,4608,1028,1090,1280,1025,2054,2058,2064,2081],
      [4128,320,385,132,208,224,400,1160,2180,4225,4224,2176,4608,5376,1024,6160,2048,7168,2052,4608]]

  have row0 : rawRows (slots programs) programs 118 = [128] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row1 : rawRows (slots programs) programs 896 = [128,2048,128] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row2 : rawRows (slots programs) programs 1026 = [512] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row3 : rawRows (slots programs) programs 1028 = [514,1024] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row4 : rawRows (slots programs) programs 26 = [8,130,132,137] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row5 : rawRows (slots programs) programs 514 = [32,129,4224,4608] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row6 : rawRows (slots programs) programs 516 = [34,64,129,131,4226,4610,5120] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row7 : rawRows (slots programs) programs 34 = [24,36,133,134,136,145,514] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row8 : rawRows (slots programs) programs 258 = [8,4128,4225,2432,3200,4480,129,768] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row9 : rawRows (slots programs) programs 130 = [4104,288,385,132,208,224,400,1160,2180,4225,528] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row10 : rawRows (slots programs) programs 66 = [264,48,145,140,148,194,128,385,516] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row11 : rawRows (slots programs) programs 4 = [4,2,4,9,11,35,65,129,131,515,1025] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row12 : rawRows (slots programs) programs 18 = [512,12,34,131,130,133,512] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row13 : rawRows (slots programs) programs 1088 = [4608,1280,2064] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row14 : rawRows (slots programs) programs 768 = [64,129,4224,5120,6144,2304,6144,64] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row15 : rawRows (slots programs) programs 1056 = [768,1040,2052] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row16 : rawRows (slots programs) programs 1024 = [256,513,1025,2049,6144,4096,256] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row17 : rawRows (slots programs) programs 520 = [36,66,131,130,133,4228,4612,5122,6144] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row18 : rawRows (slots programs) programs 1040 = [528,1028,2050] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row19 : rawRows (slots programs) programs 194 = [2080,2177,1168,704,384,1152,2240,4240,576] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row20 : rawRows (slots programs) programs 10 = [32,10,32,129,131] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row21 : rawRows (slots programs) programs 672 = [4480,6272,144,7168,2080] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row22 : rawRows (slots programs) programs 38 = [132] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row23 : rawRows (slots programs) programs 64 = [0,4098,260,265,140,88,104,280,1032,2060,4105,16,49,56,292,2082,4129,81,76,84,66,192,321,145,141,149,195,129,385,142,140,166,196,133,136,153,148,146,176,209,198,202,208,225,132,389,390,392,401,1154,1156,1161,2179,2178,2181,4225,260,517,770,2560,4609,1029,1042,1088,1281,2053,2054,2056,2065,4098,0] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row24 : rawRows (slots programs) programs 256 = [4,9,4104,4112,4129,6176,288,4161,2368,3136,4416,65,4225,2433,3201,4481,129,2180,2256,1168,2704,4240,2272,1728,2448,1408,1920,2432,4544,3208,1152,1664,2180,3264,2944,3456,2176,6304,6273,5264,4800,4480,5248,6336,4240,385,132,208,224,400,1160,2180,4225,256,769,896,4672,528,1281,1168,1344,3104,5136,1025,2305,2180,2128,2144,2320,3080,2052,6145,4112,4] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row25 : rawRows (slots programs) programs 16 = [256,18,4,13,14,8,25,18,35,36,49,67,66,69,131,131,133,130,133,135,137,145,256,513,529,1025,1029,2049,2051] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row26 : rawRows (slots programs) programs 544 = [288,80,145,140,148,194,128,385,4480,1152,4864,5136,1536,6148,3072,6656,2050] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row27 : rawRows (slots programs) programs 80 = [1028,1033,524,280,200,328,1064,2072,4108,48,33,48,296,2084,4130,97,84,88,68,322,576,1089,161,149,153,197,387,641,1153,150,140,164,134,388,645,152,145,156,148,210,144,401,202,204,226,192,193,136,393,388,402,416,449,1158,1162,1168,1185,2181,2182,2184,2193,4227,4226,4229,532,2562,4608,1028,1090,1280,1025,2054,2058,2064,2081] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have row28 : rawRows (slots programs) programs 576 = [4128,320,385,132,208,224,400,1160,2180,4225,4224,2176,4608,5376,1024,6160,2048,7168,2052,4608] := by
    dsimp only [rawRows,slots,programs,exponent,gatherDegree,pickProducts,stretch]
    decide +kernel

  have rows_correct : degrees.map (fun n => requirements n termExpansion) = rows := by
    simp only [degrees,List.map_cons,List.map_nil,requirements_expansion,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,rows]

  let joinWord (width lo hi : Nat) := (lo % 2^width) ||| (hi <<< width)

  have joinWord_bit (width lo hi m : Nat) : (joinWord width lo hi).testBit m =
      if m<width then lo.testBit m else hi.testBit (m-width) := by
    by_cases h : m<width <;> simp [joinWord,h,show (m≥width) ↔ ¬m<width by omega]

  have uses_split {m r n : Nat} (hr : r<2^(n+1)) : Uses m r ↔
      Uses (m % 2^n) (r % 2^n) ∧ (r.testBit n=true → m.testBit n=true) := by
    simp only [uses_bits]
    constructor
    · intro h
      refine ⟨?_,h n⟩
      intro i hi
      simpa only [Nat.testBit_mod_two_pow,Bool.and_eq_true] using
        And.intro ((Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_mod_two_pow] using hi)).1)
          (h i ((Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_mod_two_pow] using hi)).2))
    · rintro ⟨h,hN⟩ i hi
      rcases lt_trichotomy i n with ilt | rfl | igt
      · simpa [Nat.testBit_mod_two_pow,ilt] using h i (by simp [Nat.testBit_mod_two_pow,ilt,hi])
      · exact hN hi
      · have hl : r<2^i := lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hl] at hi

  let truthCore (n r : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun i rec t => let w := rec (t % 2^i); joinWord (2^i) (if t.testBit i then 0 else w) w) n r

  have truthCore_succ (n r : Nat) : truthCore (n+1) r =
      joinWord (2^n) (if r.testBit n then 0 else truthCore n (r % 2^n)) (truthCore n (r % 2^n)) := rfl

  have truthCore_correct {n m r : Nat} (hm : m<2^n) (hr : r<2^n) :
      (truthCore n r).testBit m = decide (Uses m r) := by
    induction n generalizing m r with
    | zero =>
      simp only [Nat.pow_zero] at hm hr
      have h0 : m=0 := by omega
      have h1 : r=0 := by omega
      subst m; subst r; dsimp only [truthCore,Uses]; decide
    | succ n ih =>
      rw [truthCore_succ,joinWord_bit]
      have hpow : 0<2^n := Nat.two_pow_pos n
      have hs := uses_split (m:=m) hr
      by_cases hl : m<2^n
      · rw [if_pos hl]
        rw [Nat.mod_eq_of_lt hl] at hs
        have hmb := Nat.testBit_lt_two_pow hl
        cases hh : r.testBit n <;> simp [hh,hmb,hs,ih hl (Nat.mod_lt _ hpow)]
      · rw [if_neg hl]
        have hsuc : 2^(n+1) = 2^n * 2 := pow_succ _ _
        have ht : m-2^n < 2^n := by omega
        have hmod : m%2^n=m-2^n := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt ht]
        have hmb : m.testBit n=true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) hm
        rw [ih ht (Nat.mod_lt _ hpow)]
        simp [hs,hmod,hmb]

  have truthCore_bound (n r : Nat) : truthCore n r < 2^(2^n) := by
    induction n generalizing r with
    | zero => exact (by decide : 1<2)
    | succ n ih =>
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      have hsuc : 2^(n+1)=2^n*2 := pow_succ _ _
      rw [truthCore_succ,joinWord_bit,if_neg (by omega)]
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (ih _) (Nat.pow_le_pow_right (by decide) (by omega))

  let truthFast (n r : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
      (fun i rec t => (rec (t % 2^i)) * ((2^(2^i)) + if t.testBit i then 0 else 1)) n r

  have truthFast_eq (n r : Nat) : truthFast n r = truthCore n r := by
    induction n generalizing r with
    | zero => rfl
    | succ n ih =>
      change truthFast n (r%2^n) * (2^(2^n) + if r.testBit n then 0 else 1) = _
      rw [ih,truthCore_succ]
      have hw := truthCore_bound n (r%2^n)
      cases ht : r.testBit n
      · simp only [Bool.false_eq_true,if_false,joinWord,Nat.mod_eq_of_lt hw]
        rw [Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt hw,Nat.shiftLeft_eq,Nat.mul_add,Nat.mul_one]
      · simp [joinWord,Nat.shiftLeft_eq]

  let truthWord (bits r : Nat) : Nat := if r<2^bits then truthFast bits r else 0

  have truthWord_correct {bits m r : Nat} (hm : m<2^bits) :
      (truthWord bits r).testBit m = decide (Uses m r) := by
    by_cases h : r<2^bits
    · simp [truthWord,h,truthFast_eq,truthCore_correct hm h]
    · have hn : ¬Uses m r := by
        intro he
        have hu : r &&& m ≤ m := Nat.and_le_right
        rw [show r &&& m=r from he] at hu
        omega
      simp [truthWord,h,hn]

  let rowWord (bits : Nat) (rs : List Nat) : Nat := rs.foldr (fun r acc => truthWord bits r ^^^ acc) 0

  have rowWord_correct {bits m : Nat} (hm : m<2^bits) (rs : List Nat) :
      (rowWord bits rs).testBit m = parity m rs := by
    induction rs with
    | nil => simp [rowWord,parity]
    | cons r rs ih =>
      change (truthWord bits r ^^^ rowWord bits rs).testBit m = _
      simp [parity,Nat.testBit_xor,ih,truthWord_correct hm]

  have truthWord_input {bits m : Nat} (hm : m<2^bits) (k : Nat) :
      (truthWord bits (2^k)).testBit m = m.testBit k := by
    rw [truthWord_correct hm]
    have hu : Uses m (2^k) ↔ m.testBit k=true := by simp [uses_bits,Nat.testBit_two_pow]
    simp [hu]

  let plane0 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
  let plane1 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let plane2 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let plane3 : Nat := 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let plane4 : Nat := 0x693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00693c693c693c693c693c693c693c693cff00ff00ff00ff00ff00ff00ff00ff00
  let plane5 : Nat := 0x55555555aaaaaaaa55555555aaaaaaaa00000000ffffffff00000000ffffffff55555555aaaaaaaa55555555aaaaaaaa00000000ffffffff00000000ffffffffaaaaaaaa55555555aaaaaaaa55555555ffffffff00000000ffffffff00000000aaaaaaaa55555555aaaaaaaa55555555ffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaa00000000ffffffff00000000ffffffff55555555aaaaaaaa55555555aaaaaaaa00000000ffffffff00000000ffffffffaaaaaaaa55555555aaaaaaaa55555555ffffffff00000000ffffffff00000000aaaaaaaa55555555aaaaaaaa55555555ffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaa00000000ffffffff00000000ffffffff55555555aaaaaaaa55555555aaaaaaaa00000000ffffffff00000000ffffffffaaaaaaaa55555555aaaaaaaa55555555ffffffff00000000ffffffff00000000aaaaaaaa55555555aaaaaaaa55555555ffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaa00000000ffffffff00000000ffffffff55555555aaaaaaaa55555555aaaaaaaa00000000ffffffff00000000ffffffffaaaaaaaa55555555aaaaaaaa55555555ffffffff00000000ffffffff00000000aaaaaaaa55555555aaaaaaaa55555555ffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaa55555555aaaaaaaaffffffff00000000ffffffff00000000
  let plane6 : Nat := 0xeeeeeeee2222222211111111dddddddd00000000ccccccccffffffff33333333eeeeeeee2222222211111111dddddddd00000000ccccccccffffffff3333333322222222eeeeeeeedddddddd11111111cccccccc0000000033333333ffffffff22222222eeeeeeeedddddddd11111111cccccccc0000000033333333ffffffff11111111ddddddddeeeeeeee22222222ffffffff3333333300000000cccccccc11111111ddddddddeeeeeeee22222222ffffffff3333333300000000ccccccccdddddddd1111111122222222eeeeeeee33333333ffffffffcccccccc00000000dddddddd1111111122222222eeeeeeee33333333ffffffffcccccccc00000000eeeeeeee2222222211111111dddddddd00000000ccccccccffffffff33333333eeeeeeee2222222211111111dddddddd00000000ccccccccffffffff3333333322222222eeeeeeeedddddddd11111111cccccccc0000000033333333ffffffff22222222eeeeeeeedddddddd11111111cccccccc0000000033333333ffffffff11111111ddddddddeeeeeeee22222222ffffffff3333333300000000cccccccc11111111ddddddddeeeeeeee22222222ffffffff3333333300000000ccccccccdddddddd1111111122222222eeeeeeee33333333ffffffffcccccccc00000000dddddddd1111111122222222eeeeeeee33333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc0000000011111111ddddddddeeeeeeee2222222233333333ffffffffcccccccc00000000
  let plane7 : Nat := 0xf6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33ccccccf6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33cccccc3a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff0000003a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff000000f6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33ccccccf6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33cccccc3a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff0000003a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff000000f6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33ccccccf6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33cccccc3a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff0000003a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff000000f6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33ccccccf6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33cccccc3a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff0000003a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff000000f6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33ccccccf6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33cccccc3a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff0000003a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff000000f6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33ccccccf6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33cccccc3a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff0000003a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff000000f6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33ccccccf6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33cccccc3a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff0000003a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff000000f6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33ccccccf6f6a35c060653acf6f6a35c060653acc33c3c3c33ccccccc33c3c3c33cccccc3a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff0000003a3a6f90caca9f603a3a6f90caca9f600ff0f0f0ff0000000ff0f0f0ff000000
  let plane8 : Nat := 0xff00ffff00ff0000ff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff00ff00ff0000ff00ffff00ff0000ff00ff00ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff00aa55aa55aa55aa55aa55aa55aa55aa5500ff00ff00ff00ff00ff00ff00ff00ffaa55aa55aa55aa55aa55aa55aa55aa55ff00ff00ff00ff00ff00ff00ff00ff0055aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff00aa55aa55aa55aa55aa55aa55aa55aa55ff00ff00ff00ff00ff00ff00ff00ff0055aa55aa55aa55aa55aa55aa55aa55aa00ff00ff00ff00ff00ff00ff00ff00ff55aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff00aa55aa55aa55aa55aa55aa55aa55aa55ff00ff00ff00ff00ff00ff00ff00ff0055aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff00aa55aa55aa55aa55aa55aa55aa55aa5500ff00ff00ff00ff00ff00ff00ff00ff55aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff0055aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff0055aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff00aa55aa55aa55aa55aa55aa55aa55aa5500ff00ff00ff00ff00ff00ff00ff00ff55aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff0055aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff0055aa55aa55aa55aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff00
  let plane9 : Nat := 0xffff0000ffff0000ffffffff00000000ff0000ff00ffff00ff0000ff00ffff0055555555aaaaaaaa5555aaaa5555aaaa00ffff0000ffff0000ffff0000ffff0000000000000000000000ffffffff000000ff00ffff00ff0000ff00ffff00ff00aaaa55555555aaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000ff00ffff00ff00ff0000ff00ffff00ff0000ff00ffff00aa55aa5555aa55aaaa5555aaaa5555aa00ffff0000ffff0000ffff0000ffff00ff00ff00ff00ff00ff0000ff00ffff0000ff00ffff00ff0000ff00ffff00ff0055aaaa55aa5555aa55aa55aa55aa55aaff00ff00ff00ff00ff00ff00ff00ff000f0ff0f00f0ff0f00f0f0f0ff0f0f0f0ff0000ff00ffff00ff0000ff00ffff00a5a5a5a55a5a5a5aa5a55a5aa5a55a5a00ffff0000ffff0000ffff0000ffff00f0f0f0f0f0f0f0f0f0f00f0f0f0ff0f000ff00ffff00ff0000ff00ffff00ff005a5aa5a5a5a55a5a5a5a5a5a5a5a5a5aff00ff00ff00ff00ff00ff00ff00ff00f00f0ff0f00f0ff0f00ff00f0ff00ff0ff0000ff00ffff00ff0000ff00ffff005aa55aa5a55aa55a5aa5a55a5aa5a55a00ffff0000ffff0000ffff0000ffff000ff00ff00ff00ff00ff0f00ff00f0ff000ff00ffff00ff0000ff00ffff00ff00a55a5aa55aa5a55aa55aa55aa55aa55aff00ff00ff00ff00ff00ff00ff00ff00aa5555aaaa5555aaaa55aa5555aa55aa0000ffffffff00000000ffffffff000000ff00ffff00ff0000ffff0000ffff00ffff0000ffff0000ffff0000ffff000055aa55aa55aa55aa55aaaa55aa5555aaffffffff00000000ffffffff00000000ff0000ff00ffff00ff00ff00ff00ff00000000000000000000000000000000005555aaaa5555aaaa55555555aaaaaaaa0000ffffffff00000000ffffffff0000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000aaaaaaaaaaaaaaaaaaaa55555555aaaaffffffff00000000ffffffff000000000000ffffffff00000000000000000000000000000000000000000000000000005aa5a55a5aa5a55a5aa55aa5a55aa55a0000ffffffff00000000ffffffff0000f00ff00f0ff00ff0f00f0ff0f00f0ff0ffff0000ffff0000ffff0000ffff0000a55aa55aa55aa55aa55a5aa55aa5a55affffffff00000000ffffffff000000000ff0f00ff00f0ff00ff00ff00ff00ff000000000000000000000000000000000a5a55a5aa5a55a5aa5a5a5a55a5a5a5a0000ffffffff00000000ffffffff00000f0f0f0ff0f0f0f00f0ff0f00f0ff0f0ffff0000ffff0000ffff0000ffff00005a5a5a5a5a5a5a5a5a5aa5a5a5a55a5affffffff00000000ffffffff00000000f0f00f0f0f0ff0f0f0f0f0f0f0f0f0f000000000000000000000000000000000
  let plane10 : Nat := 0xc3cc66693c3366690f00aaa5f0ffaaa5f00f0ff00ff00ff0f00f0ff00ff00ff0966633c3699933c35aaaff0fa555ff0f0f0ff0f0f0f0f0f00f0ff0f0f0f0f0f0333c9699ccc39699fff05a55000f5a5500ffff00ff00ff0000ffff00ff00ff006696c3339969c333aa5a0fff55a50fffffff000000000000ffff000000000000c3cc66693c3366690f00aaa5f0ffaaa5f00f0ff00ff00ff0f00f0ff00ff00ff0966633c3699933c35aaaff0fa555ff0f0f0ff0f0f0f0f0f00f0ff0f0f0f0f0f0333c9699ccc39699fff05a55000f5a5500ffff00ff00ff0000ffff00ff00ff006696c3339969c333aa5a0fff55a50fffffff000000000000ffff000000000000c3cc66693c3366690f00aaa5f0ffaaa5f00f0ff00ff00ff0f00f0ff00ff00ff0966633c3699933c35aaaff0fa555ff0f0f0ff0f0f0f0f0f00f0ff0f0f0f0f0f0333c9699ccc39699fff05a55000f5a5500ffff00ff00ff0000ffff00ff00ff006696c3339969c333aa5a0fff55a50fffffff000000000000ffff000000000000c3cc66693c3366690f00aaa5f0ffaaa5f00f0ff00ff00ff0f00f0ff00ff00ff0966633c3699933c35aaaff0fa555ff0f0f0ff0f0f0f0f0f00f0ff0f0f0f0f0f0333c9699ccc39699fff05a55000f5a5500ffff00ff00ff0000ffff00ff00ff006696c3339969c333aa5a0fff55a50fffffff000000000000ffff000000000000c3cc66693c3366690f00aaa5f0ffaaa5f00f0ff00ff00ff0f00f0ff00ff00ff0966633c3699933c35aaaff0fa555ff0f0f0ff0f0f0f0f0f00f0ff0f0f0f0f0f0333c9699ccc39699fff05a55000f5a5500ffff00ff00ff0000ffff00ff00ff006696c3339969c333aa5a0fff55a50fffffff000000000000ffff000000000000c3cc66693c3366690f00aaa5f0ffaaa5f00f0ff00ff00ff0f00f0ff00ff00ff0966633c3699933c35aaaff0fa555ff0f0f0ff0f0f0f0f0f00f0ff0f0f0f0f0f0333c9699ccc39699fff05a55000f5a5500ffff00ff00ff0000ffff00ff00ff006696c3339969c333aa5a0fff55a50fffffff000000000000ffff000000000000c3cc66693c3366690f00aaa5f0ffaaa5f00f0ff00ff00ff0f00f0ff00ff00ff0966633c3699933c35aaaff0fa555ff0f0f0ff0f0f0f0f0f00f0ff0f0f0f0f0f0333c9699ccc39699fff05a55000f5a5500ffff00ff00ff0000ffff00ff00ff006696c3339969c333aa5a0fff55a50fffffff000000000000ffff000000000000c3cc66693c3366690f00aaa5f0ffaaa5f00f0ff00ff00ff0f00f0ff00ff00ff0966633c3699933c35aaaff0fa555ff0f0f0ff0f0f0f0f0f00f0ff0f0f0f0f0f0333c9699ccc39699fff05a55000f5a5500ffff00ff00ff0000ffff00ff00ff006696c3339969c333aa5a0fff55a50fffffff000000000000ffff000000000000
  let plane11 : Nat := 0xcceeccee4466446666446644eecceecceecceecc6644664444664466cceecceecceeccee4466446666446644eecceecceecceecc6644664444664466cceeccee44664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446644664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446666446644eecceecccceeccee4466446644664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446644664466cceecceeeecceecc66446644eecceecc6644664444664466cceecceecceeccee4466446666446644eecceecceecceecc6644664444664466cceecceecceeccee4466446666446644eecceecccceeccee4466446666446644eecceecceecceecc6644664444664466cceecceecceeccee4466446666446644eecceecceecceecc6644664444664466cceeccee44664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446644664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446666446644eecceecccceeccee4466446644664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446644664466cceecceeeecceecc66446644eecceecc6644664444664466cceecceecceeccee4466446666446644eecceecceecceecc6644664444664466cceecceecceeccee4466446666446644eecceecccceeccee4466446666446644eecceecceecceecc6644664444664466cceecceecceeccee4466446666446644eecceecceecceecc6644664444664466cceeccee44664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446644664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446666446644eecceecccceeccee4466446644664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446644664466cceecceeeecceecc66446644eecceecc6644664444664466cceecceecceeccee4466446666446644eecceecceecceecc6644664444664466cceecceecceeccee4466446666446644eecceecccceeccee4466446666446644eecceecceecceecc6644664444664466cceecceecceeccee4466446666446644eecceecceecceecc6644664444664466cceeccee44664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446644664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446666446644eecceecccceeccee4466446644664466cceecceeeecceecc6644664466446644eecceecccceeccee4466446644664466cceecceeeecceecc66446644eecceecc6644664444664466cceecceecceeccee4466446666446644eecceecceecceecc6644664444664466cceecceecceeccee4466446666446644eecceecc
  let plane12 : Nat := 0xd828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000d828d82814e414e4d828d82814e414e43ccc3cccf000f0003ccc3cccf000f000
  let plane13 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let plane14 : Nat := 0x5555555555555555555555555555555500000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffff5555555555555555555555555555555500000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffff5555555555555555555555555555555500000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffff5555555555555555555555555555555500000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffff555555555555555555555555555555550000000000000000000000000000000055555555555555555555555555555555000000000000000000000000000000005555555555555555555555555555555500000000000000000000000000000000555555555555555555555555555555550000000000000000000000000000000055555555555555555555555555555555ffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000055555555555555555555555555555555ffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000055555555555555555555555555555555ffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000055555555555555555555555555555555ffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000
  let plane15 : Nat := 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let plane16 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let plane17 : Nat := 0xebebebeb1b1b1b1b27272727d7d7d7d7ffffffff0f0f0f0f33333333c3c3c3c3ebebebeb1b1b1b1b27272727d7d7d7d7ffffffff0f0f0f0f33333333c3c3c3c31b1b1b1bebebebebd7d7d7d7272727270f0f0f0fffffffffc3c3c3c3333333331b1b1b1bebebebebd7d7d7d7272727270f0f0f0fffffffffc3c3c3c33333333327272727d7d7d7d7ebebebeb1b1b1b1b33333333c3c3c3c3ffffffff0f0f0f0f27272727d7d7d7d7ebebebeb1b1b1b1b33333333c3c3c3c3ffffffff0f0f0f0fd7d7d7d7272727271b1b1b1bebebebebc3c3c3c3333333330f0f0f0fffffffffd7d7d7d7272727271b1b1b1bebebebebc3c3c3c3333333330f0f0f0fffffffff14141414e4e4e4e4d8d8d8d82828282800000000f0f0f0f0cccccccc3c3c3c3c14141414e4e4e4e4d8d8d8d82828282800000000f0f0f0f0cccccccc3c3c3c3ce4e4e4e41414141428282828d8d8d8d8f0f0f0f0000000003c3c3c3ccccccccce4e4e4e41414141428282828d8d8d8d8f0f0f0f0000000003c3c3c3cccccccccd8d8d8d82828282814141414e4e4e4e4cccccccc3c3c3c3c00000000f0f0f0f0d8d8d8d82828282814141414e4e4e4e4cccccccc3c3c3c3c00000000f0f0f0f028282828d8d8d8d8e4e4e4e4141414143c3c3c3cccccccccf0f0f0f00000000028282828d8d8d8d8e4e4e4e4141414143c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000d8d8d8d82828282814141414e4e4e4e43c3c3c3cccccccccf0f0f0f000000000
  let plane18 : Nat := 0xc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let plane19 : Nat := 0xaaaaaaaa5555555555555555aaaaaaaa00000000ffffffffffffffff0000000055555555aaaaaaaaaaaaaaaa5555555500000000ffffffffffffffff00000000aaaaaaaa5555555555555555aaaaaaaaffffffff00000000ffffffff0000000055555555aaaaaaaaaaaaaaaa55555555ffffffff00000000ffffffff00000000aaaa55555555aaaa5555aaaaaaaa555500000000ffffffffffffffff000000005555aaaaaaaa5555aaaa55555555aaaa00000000ffffffffffffffff00000000aaaa55555555aaaa5555aaaaaaaa5555ffffffff00000000ffffffff000000005555aaaaaaaa5555aaaa55555555aaaaffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffffffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ffffffffffffffff00000000000000000000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000000000000000000000000000000000005555aaaaaaaa5555aaaa55555555aaaa00000000ffffffffffffffff00000000aaaa55555555aaaa5555aaaaaaaa555500000000ffffffffffffffff000000005555aaaaaaaa5555aaaa55555555aaaaffffffff00000000ffffffff00000000aaaa55555555aaaa5555aaaaaaaa5555ffffffff00000000ffffffff0000000055555555aaaaaaaaaaaaaaaa5555555500000000ffffffffffffffff00000000aaaaaaaa5555555555555555aaaaaaaa00000000ffffffffffffffff0000000055555555aaaaaaaaaaaaaaaa55555555ffffffff00000000ffffffff00000000aaaaaaaa5555555555555555aaaaaaaaffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffffffffffffffff00000000000000000000ffff0000ffff0000ffff0000ffffffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let plane20 : Nat := 0xee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00ee22ee22ee22ee22ee22ee22ee22ee22cc00cc00cc00cc00cc00cc00cc00cc00
  let plane21 : Nat := 0xffff00000000ffffffff00000000ffff00000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff000000000000ffffffff00000000ffffffffffff00000000ffffffff00000000ffff00000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff000000000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff0000ffffffff00000000ffffffff00000000ffff00000000ffffffff00000000ffffffffffff00000000ffffffff000000000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff00000000ffff00000000ffffffff00000000ffffffffffff00000000ffffffff000000000000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000000000000000000000000000000000000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff000000000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff000000000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff000000000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff000000000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff000000000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff000000000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff000000000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000
  let plane22 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000
  let plane23 : Nat := 0xc06cca3369c5c9cf87177d477b142b113535a35c0909caca06f635c5c5caa353363069c56f699ac9dbe1741bd712d2bd5c09356090c5ac06c5600953f6ac6f35f955f30a50fcf0f6be2e447e422d12280c0c9a653030f3f33fcf0cfcfcf39a6ac3c59c309a9c6f3c2e1481ee22e72748a9fcc095653059f33095fca603599ac0906956fa39c0550628ed1e71d4ee4827f30ca9a9cf30c03f3f30c0cffc0c5659cc9f5fa695c6acaadeb1bd87d2421b21309a953ffc560c59560c56f365c03095a9506fc300f96c3f11d42748edd7711eca359090f609f9060609f9f6c5356f60396aaa536033595f2b44487227b7eed4c56f60ca09a3f9aca3f9a3069035c560d2717284b714bdb4950ac5f0a5c55f6ac3ccff0f333c5a55f00f6996ffff33cc242dd172b1b8eeb2c9fcccac09c3a6c6aaf06933aaf03c9933995500cc99ffaa14b7b44271d27b7253cc0336630399ac050a39c9f5fa9c9336c9af503939f50a2e27db78bbb2e4b8c3f6c6a603c9accca0fa6339a0fa369339935f0ac693f5a08274ee4de711217d3af0a6c60a3f3c5c05f5f5faf50550a0c9c99c9cc639c6c6de82e7114b17d8d1ccac05300c936f5ac663c96cc6639cc6a0f50aa05ff5a00a44b2288b21d7e7bbfc366000ccf9fa9ac333333c33c396660f0f5a5a00ff0000d488ed1b411dd2dbc6a60f3a06996550cc69c366cc6996ccaaff00aa55ffaa00c0c6ca99c3c563cf87bd7dedd11481119f35095c09a3ca60acf69fc5c560a3f9369a696fc56930c9db4b74b17d1278bdf6099f60906facac6f60a353f6066f9f5355590a5056f05c142eee7e428712820ca69acf9a3059f33f650c5656f3306a69c536309a366f9684142bee224d27e2a956c03fcf30f3f3303ffc0ca95930c090c3565093c0ff0628471edb7eeee227590c03a9cf9ac09595306acffca656f3cc355f0c3fc606aade1bbd2d7842b1219a9a3f3ffcfc0cf3fc0cfcf3656a303f0350c5c300536c95bbd48d48ed7d71b4ca9f903a5c09530606a3f95c6f35c560936a0053609959f58144e272271dee7ec5c56060a3a353aca353a3ac3a356f60d2db722e1d1417b495a0c55a0fc5f56a69cc550f33965aff5a0fc396ff5533662487d1d81bb844b2c956cc06a3c30cc600f0c333aa5a3c339999ff00cc33ff00beb71e4271787bd8f9cca93663a9990605a039635ffa36933663affa93395f0a84277178bb18e41269f66ca60363ac66a05063930afa9c9339395fa06c935fa082deeee74d118b7d3a5aa66ca03f965caff55ffaf5af500a63c9369cc693c66cde28e7bbe11772d1cc06059aa693c55a6c63636cc6c99c6c0af5a0a05f5fa0a0eeb2828b217de7115636ca00cc53fa30c399339699c33c660fa55af0aaffaa007e88471b41b7d2716ca6a53a063365faccc3c3cc66693cccaa550000ffff0000
  let plane24 : Nat := 0x55ff55ff00aa00aa55ffaa00ff5500aa5af05af0f05af05aa50f5af0f05a0fa555ffaa00ff5500aa55ff55ff00aa00aaf05a0fa5a50f5af0f05af05a5af05af000aa00aa55ff55ffff5500aa55ffaa00f05a0fa55af0a50ff05af05aa50fa50f55ffaa00ff5500aaaa00aa00ff55ff55f05af05aa50fa50f0fa5f05aa50f5af0ffaaffaa55005500ffaa0055aaff5500a5f05a0ff0a50f5a5a0f5a0ff0a5f0a55500aaff0055ffaaaaffaaff005500555a0f5a0ff0a5f0a5a5f05a0ff0a50f5a55005500ffaaffaa5500aaff0055ffaa0f5a0f5a5a0f5a0f0f5af0a5a5f05a0f5500aaff0055ffaaaaffaaff005500555a0fa5f0f0a50f5a5a0f5a0f0f5a0f5a0fa5f05aa50f5af00fa50fa55af05af0aaffaaffffaaffaa55005500005500550fa50fa55af05af0f05a0fa55af0a50faaffaaff0055005555005500ffaaffaa5af05af0f05af05aa50f5af0f05a0fa50055ffaa5500aaff0055ffaa5500aafff05a0fa5a50f5af0f05af05a5af05af0aaff55000055ffaaaaff55000055ffaa0f5af0a5a5f05a0f0f5a0f5a5a0f5a0faaff5500ffaa0055aaff5500ffaa00555a0f5a0f0f5a0f5a5a0fa5f0f0a50f5affaa00555500aaff0055ffaaaaff5500a5f0a5f00f5a0f5aa5f05a0ff0a50f5a0055005555005500ffaaffaaaaffaaffa5f05a0ff0a50f5aa5f0a5f00f5a0f5affaaffaa55005500ffaaffaa55005500ffaaffaa00550055aaff5500aaff55000f5af0a5f0a50f5a5a0f5a0f5a0f5a0faaff5500aaff5500ffaaffaa005500555a0f5a0f5a0f5a0f0f5af0a5f0a50f5aaaffaaff550055000055ffaa0055ffaa5a0f5a0fa5f0a5f00f5af0a50f5af0a5aaff5500aaff550000550055ffaaffaaa5f05a0fa5f05a0ff0a5f0a50f5a0f5aaa00aa00aa00aa00ff5500aa00aaff550fa5f05a0fa5f05a5af05af0a50fa50f55ffaa00aa0055ffff55ff55ff55ff550fa50fa5f05af05aa50f5af0a50f5af000aa00aa00aa00aa55ffaa00aa0055ff5af05af05af05af00fa5f05af05a0fa555ffaa00aa0055ffff55ff55ff55ff55f05a0fa50fa5f05a5af05af05af05af05a0fa5f05a0fa5f0f0a5f0a50f5a0f5aaa0055ff55ffaa00ff5500aa00aaff550f5a0f5af0a5f0a55a0fa5f05a0fa5f055ffaa0055ffaa00ff5500aaff5500aa0f5a0f5a0f5a0f5a5a0fa5f0a5f05a0fff55ff5500aa00aaaa00aa0055ff55fff0a50f5a0f5af0a55a0f5a0f5a0f5a0faa00aa00aa00aa0000aa00aa00aa00aaa50f5af0a50f5af00fa50fa5f05af05a55ffaa00aa0055ffff5500aa00aaff55a50fa50f5af05af00fa5f05a0fa5f05aff5500aaff5500aa55ffaa0055ffaa000fa50fa50fa50fa5a50f5af05af0a50f00aa00aaff55ff55aa00aa0055ff55ff5af0a50fa50f5af0f05af05af05af05a00aa00aa00aa00aaaa00aa00aa00aa00
  let plane25 : Nat := 0x970897a245daefda73ec7346a13e0b3edbee71ee093c09963f0a950aedd8ed72970897a245daefda73ec7346a13e0b3edbee71ee093c09963f0a950aedd8ed7297083d0845da457073ecd9eca13ea194dbeedb44093ca33c3f0a3fa0edd847d897083d0845da457073ecd9eca13ea194dbeedb44093ca33c3f0a3fa0edd847d89d029da84fd0e5d079e6794cab340134d1e47be40336039c35009f00e7d2e7789d029da84fd0e5d079e6794cab340134d1e47be40336039c35009f00e7d2e7789d0237024fd04f7a79e6d3e6ab34ab9ed1e4d14e0336a936350035aae7d24dd29d0237024fd04f7a79e6d3e6ab34ab9ed1e4d14e0336a936350035aae7d24dd2b52ab58067f8cdf851ce5164831c291cf9cc53cc2b1e2bb41d28b728cffacf50b52ab58067f8cdf851ce5164831c291cf9cc53cc2b1e2bb41d28b728cffacf50b52a1f2a67f8675251cefbce831c83b6f9ccf9662b1e811e1d281d82cffa65fab52a1f2a67f8675251cefbce831c83b6f9ccf9662b1e811e1d281d82cffa65fabf20bf8a6df2c7f25bc45b6e89162316f3c659c6211421be1722bd22c5f0c55abf20bf8a6df2c7f25bc45b6e89162316f3c659c6211421be1722bd22c5f0c55abf2015206df26d585bc4f1c4891689bcf3c6f36c21148b1417221788c5f06ff0bf2015206df26d585bc4f1c4891689bcf3c6f36c21148b1417221788c5f06ff0970897a245daefda73ec7346a13e0b3edbee71ee093c09963f0a950aedd8ed72970897a245daefda73ec7346a13e0b3edbee71ee093c09963f0a950aedd8ed7297083d0845da457073ecd9eca13ea194dbeedb44093ca33c3f0a3fa0edd847d897083d0845da457073ecd9eca13ea194dbeedb44093ca33c3f0a3fa0edd847d89d029da84fd0e5d079e6794cab340134d1e47be40336039c35009f00e7d2e7789d029da84fd0e5d079e6794cab340134d1e47be40336039c35009f00e7d2e7789d0237024fd04f7a79e6d3e6ab34ab9ed1e4d14e0336a936350035aae7d24dd29d0237024fd04f7a79e6d3e6ab34ab9ed1e4d14e0336a936350035aae7d24dd2b52ab58067f8cdf851ce5164831c291cf9cc53cc2b1e2bb41d28b728cffacf50b52ab58067f8cdf851ce5164831c291cf9cc53cc2b1e2bb41d28b728cffacf50b52a1f2a67f8675251cefbce831c83b6f9ccf9662b1e811e1d281d82cffa65fab52a1f2a67f8675251cefbce831c83b6f9ccf9662b1e811e1d281d82cffa65fabf20bf8a6df2c7f25bc45b6e89162316f3c659c6211421be1722bd22c5f0c55abf20bf8a6df2c7f25bc45b6e89162316f3c659c6211421be1722bd22c5f0c55abf2015206df26d585bc4f1c4891689bcf3c6f36c21148b1417221788c5f06ff0bf2015206df26d585bc4f1c4891689bcf3c6f36c21148b1417221788c5f06ff0
  let plane26 : Nat := 0xf000aa5a0fff55a5c33366963ccc9969c3c3c3c33c3c3c3c3c3cc3c3c3c33c3ca555ff0fa555ff0f966633c3966633c3c3c3c3c3c3c3c3c33c3cc3c33c3cc3c30fff55a5f000aa5a3ccc9969c33366963c3c3c3cc3c3c3c3c3c33c3c3c3cc3c3a555ff0fa555ff0f966633c3966633c3c3c3c3c3c3c3c3c33c3cc3c33c3cc3c3f00055a50fffaa5ac33399693ccc66963c3cc3c3c3c33c3cc3c3c3c33c3c3c3ca55500f0a55500f09666cc3c9666cc3c3c3cc3c33c3cc3c3c3c3c3c3c3c3c3c3f00055a50fffaa5ac33399693ccc66963c3cc3c3c3c33c3cc3c3c3c33c3c3c3c5aaaff0f5aaaff0f699933c3699933c3c3c33c3cc3c33c3c3c3c3c3c3c3c3c3ccc3c966633c36999ff0f5aaa00f0a555ffffffff000000000000ffffffff00009969c3339969c333aa5a0fffaa5a0fffffffffffffffffff0000ffff0000ffffcc3c966633c36999ff0f5aaa00f0a555ffffffff000000000000ffffffff000066963ccc66963ccc55a5f00055a5f0000000000000000000ffff0000ffff000033c39666cc3c699900f05aaaff0fa555ffff00000000ffff00000000ffffffff6696c3336696c33355a50fff55a50fffffff0000ffff00000000000000000000cc3c699933c39666ff0fa55500f05aaa0000ffffffff0000ffffffff000000006696c3336696c33355a50fff55a50fffffff0000ffff0000000000000000000000f0a555ff0f5aaa33c36999cc3c9666cccc33333333cccc33333333cccccccc55a5f00055a5f00066963ccc66963ccc3333cccc3333ccccccccccccccccccccff0f5aaa00f0a555cc3c966633c369993333cccccccc3333cccccccc33333333aa5a0fffaa5a0fff9969c3339969c333cccc3333cccc33333333333333333333ff0f5aaa00f0a555cc3c966633c36999cccc33333333cccc33333333ccccccccaa5a0fffaa5a0fff9969c3339969c3333333cccc3333ccccccccccccccccccccff0f5aaa00f0a555cc3c966633c36999cccc33333333cccc33333333ccccccccaa5a0fffaa5a0fff9969c3339969c3333333cccc3333cccccccccccccccccccc33c39666cc3c699900f05aaaff0fa555ffff00000000ffff00000000ffffffff6696c3336696c33355a50fff55a50fff0000ffff0000ffffffffffffffffffffcc3c699933c39666ff0fa55500f05aaa0000ffffffff0000ffffffff0000000099693ccc99693cccaa5af000aa5af000ffff0000ffff0000000000000000000033c39666cc3c699900f05aaaff0fa5550000ffffffff0000ffffffff000000006696c3336696c33355a50fff55a50fffffff0000ffff0000000000000000000033c39666cc3c699900f05aaaff0fa5550000ffffffff0000ffffffff000000006696c3336696c33355a50fff55a50fffffff0000ffff00000000000000000000
  let plane27 : Nat := 0xf66069a5a3353cf095c0c939a6f3fa0a0c6a0c959afc9a03f395fc9acfa9c0a62be82d4b7e4278e1d12e14b1e2e2277dc0593fa6a9cf56300c6afc65cf563f5930565f6365030a36ac0900009f3a3333c056305956c0a6cfc0563fa9fc6a0395edde1b8db8744e27e8e7dd88db2bee440c65036a65f36afc3fa93f56fc95fc6a636c0356639303a966aac5ac0033a3356a596aa603cf0330f3c0fccf30fc3ff3411bb847411bb847ddbbe7dbbbdd81bd5995a66acf0330fcf3c003cfcffc3ff3a55a3590a5a5356f5f630c9539fa6a0ca665566acff33ffcc0033ffc033ffcc0872d8e81872d8e81e4722ee28214488495a99aa6033f0c30c003c0fcfc3ffcc059036c93560c639c3aa3cc0f53caa56696c396c35a0f5a0f693c66cc0f5a00aa848b287d8b7b278d7e4d118717db78115af0a5f0693c963c96c366330fa5ff5553f996995cf69996cfa6c9faa6cfa093963366c35affaa0f96336933f0550f558e71d2778181dd878b481472e2de7de45a0055f069cc663c69cc69ccf0aaf0aacc0f066096aa5cc5c9c9c09af50afc59f0f0f0f0c33cc33c69696699f00fffffee78bd71b422e72b72d8e2ed4ee4ded1c33c3c3c0ff0f0f0696999990f0fffffc6f5fc6a9c50a6cf3cccc56f000ff9acf00000f0c3cc333c966669660f00f000e482477bbed81d2187dde718bbe1db24c3cccc3c0f0000f096669666f000f000d1b74e72482ed7ebb217eeee4de81111cf59cfa6950395fc30a63fa9c056cf590c3f0a9c955993faf6f9336609f9cc66036afc95a63059cfcf593f56c0a930a6e87e874b71e71ed27421d8288bde27d7fc9a0c95a6c056cffc9a03650c6af39535f6c3a5ac905ac330cf05a0cfcffaa030a93fa695f39afc0365039a0c950c6a44bb24818888e8b2417de27beb28482ea96aa9950c300ccf30f33ffc3f03300c66cc9f90aa00535cfa6cc00c50c66aa69aa66559c0fc3f0330f3c0fcc003300c7d72edb8b141218b874bd4bd2d1e7ee89aa96aa63ff3cffcfccf0330f33f0cc05f0556a993c99a653c5af6ca96f05c60a965a66af33ffc30fccffc300c3f0cc07ed44b44bd1788871d74ebd8b8d14e7d55f055f055f055f0aa0fa5ff00a50f55a35c0faa6060cc96599a3650fcc0930a99c366c366c399c355f0a500005af0aa8bd14eb148128d72178e11d2b22bb477aaff5a0faaff5a0faaff55ff0055ff5556590a5f9565c9635360cc5af63a690066cc693c99cc963c5500550000aa00aaebd821b77db1b7deee1ee74d1e11174233c333c3ccc3ccc3aa5aa5aafff0f000c9af9aa65f390c30550fc53aa5ff35ca000fff0f000fff0faa5a5aaa00f0f0001edd244288b4b22be4e41d4714ebed48cccc3c3c33ccc33caaaa55aaff0000003caa9f53aa3c09c55ff53f30af05cfc0ff00f0f0ff00f0f0aaaaaaaa00000000
  let plane28 : Nat := 0xff0f00f0ff0f00ff00ff00f0ff00ff00f0ff0f0f0f00f0ff0f00f0f0f0ff0f05aa55aa55aa55aa55aa5a55aa55a5aa50f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0ff0f00f0ff0f00ff00ff00f0ff00ff00f0ff0f0f0f00f0ff0f00f0f0f0ff0f05aa55aa55aa55aa55aa5a55aa55a5aa50f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f00f0ff0f0f0f0f0f00f0f0f0ff0f00f0f0f0ff0f00f0ff0f0f0f00f0fa5a5a5a5a5a5a5a5a5a55a5a5a5aa5a50f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f00f0ff0f0f0f0f0f00f0f0f0ff0f00f0f0f0ff0f00f0ff0f0f0f00f0fa5a5a5a5a5a5a5a5a5a55a5a5a5aa5a50f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0ff00ff00ff00ff0f00f0ff00ff0f00f00000000ffffffffffffffff000000005aa5a55a5aa5a55a5aa55aa5a55aa55a00000000ffffffff00000000ffffffff0ff00ff00ff00ff0f00f0ff00ff0f00f00000000ffffffffffffffff000000005aa5a55a5aa5a55a5aa55aa5a55aa55a00000000ffffffff00000000fffffffff0f0f0f0f0f0f0f00f0ff0f0f0f00f0f00000000ffffffffffffffff000000005a5aa5a55a5aa5a55a5a5a5aa5a5a5a5ffffffff00000000ffffffff00000000f0f0f0f0f0f0f0f00f0ff0f0f0f00f0f00000000ffffffffffffffff000000005a5aa5a55a5aa5a55a5a5a5aa5a5a5a5ffffffff00000000ffffffff000000005aa55aa5a55aa55aa55a5aa5a55a5aa50f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f00f0ff00ff0f00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f05aa55aa5a55aa55aa55a5aa5a55a5aa50f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f00f0ff00ff0f00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f05a5a5a5aa5a5a5a5a5a55a5aa5a55a5af0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f00f0f0f0ff0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f5a5a5a5aa5a5a5a5a5a55a5aa5a55a5af0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f00f0f0f0ff0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f5aa55aa5a55aa55aa55a5aa5a55a5aa50000000000000000fffffffffffffffff00f0ff00ff0f00ff00ff00ff00ff00fffffffffffffffffffffffffffffffff5aa55aa5a55aa55aa55a5aa5a55a5aa50000000000000000fffffffffffffffff00f0ff00ff0f00ff00ff00ff00ff00fffffffffffffffffffffffffffffffff5a5a5a5aa5a5a5a5a5a55a5aa5a55a5affffffffffffffff0000000000000000f0f00f0f0f0ff0f0f0f0f0f0f0f0f0f0000000000000000000000000000000005a5a5a5aa5a5a5a5a5a55a5aa5a55a5affffffffffffffff0000000000000000f0f00f0f0f0ff0f0f0f0f0f0f0f0f0f000000000000000000000000000000000

  let rowPlanes : List Nat := [plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28]

  have planeCert0 : rowWord 13 [128] = plane0 := by
    dsimp only [rowWord,truthWord,truthFast,plane0]
    decide +kernel

  have planeCert1 : rowWord 13 [128,2048,128] = plane1 := by
    dsimp only [rowWord,truthWord,truthFast,plane1]
    decide +kernel

  have planeCert2 : rowWord 13 [512] = plane2 := by
    dsimp only [rowWord,truthWord,truthFast,plane2]
    decide +kernel

  have planeCert3 : rowWord 13 [514,1024] = plane3 := by
    dsimp only [rowWord,truthWord,truthFast,plane3]
    decide +kernel

  have planeCert4 : rowWord 13 [8,130,132,137] = plane4 := by
    dsimp only [rowWord,truthWord,truthFast,plane4]
    decide +kernel

  have planeCert5 : rowWord 13 [32,129,4224,4608] = plane5 := by
    dsimp only [rowWord,truthWord,truthFast,plane5]
    decide +kernel

  have planeCert6 : rowWord 13 [34,64,129,131,4226,4610,5120] = plane6 := by
    dsimp only [rowWord,truthWord,truthFast,plane6]
    decide +kernel

  have planeCert7 : rowWord 13 [24,36,133,134,136,145,514] = plane7 := by
    dsimp only [rowWord,truthWord,truthFast,plane7]
    decide +kernel

  have planeCert8 : rowWord 13 [8,4128,4225,2432,3200,4480,129,768] = plane8 := by
    dsimp only [rowWord,truthWord,truthFast,plane8]
    decide +kernel

  have planeCert9 : rowWord 13 [4104,288,385,132,208,224,400,1160,2180,4225,528] = plane9 := by
    dsimp only [rowWord,truthWord,truthFast,plane9]
    decide +kernel

  have planeCert10 : rowWord 13 [264,48,145,140,148,194,128,385,516] = plane10 := by
    dsimp only [rowWord,truthWord,truthFast,plane10]
    decide +kernel

  have planeCert11 : rowWord 13 [4,2,4,9,11,35,65,129,131,515,1025] = plane11 := by
    dsimp only [rowWord,truthWord,truthFast,plane11]
    decide +kernel

  have planeCert12 : rowWord 13 [512,12,34,131,130,133,512] = plane12 := by
    dsimp only [rowWord,truthWord,truthFast,plane12]
    decide +kernel

  have planeCert13 : rowWord 13 [4608,1280,2064] = plane13 := by
    dsimp only [rowWord,truthWord,truthFast,plane13]
    decide +kernel

  have planeCert14 : rowWord 13 [64,129,4224,5120,6144,2304,6144,64] = plane14 := by
    dsimp only [rowWord,truthWord,truthFast,plane14]
    decide +kernel

  have planeCert15 : rowWord 13 [768,1040,2052] = plane15 := by
    dsimp only [rowWord,truthWord,truthFast,plane15]
    decide +kernel

  have planeCert16 : rowWord 13 [256,513,1025,2049,6144,4096,256] = plane16 := by
    dsimp only [rowWord,truthWord,truthFast,plane16]
    decide +kernel

  have planeCert17 : rowWord 13 [36,66,131,130,133,4228,4612,5122,6144] = plane17 := by
    dsimp only [rowWord,truthWord,truthFast,plane17]
    decide +kernel

  have planeCert18 : rowWord 13 [528,1028,2050] = plane18 := by
    dsimp only [rowWord,truthWord,truthFast,plane18]
    decide +kernel

  have planeCert19 : rowWord 13 [2080,2177,1168,704,384,1152,2240,4240,576] = plane19 := by
    dsimp only [rowWord,truthWord,truthFast,plane19]
    decide +kernel

  have planeCert20 : rowWord 13 [32,10,32,129,131] = plane20 := by
    dsimp only [rowWord,truthWord,truthFast,plane20]
    decide +kernel

  have planeCert21 : rowWord 13 [4480,6272,144,7168,2080] = plane21 := by
    dsimp only [rowWord,truthWord,truthFast,plane21]
    decide +kernel

  have planeCert22 : rowWord 13 [132] = plane22 := by
    dsimp only [rowWord,truthWord,truthFast,plane22]
    decide +kernel

  have planeCert23 : rowWord 13 [0,4098,260,265,140,88,104,280,1032,2060,4105,16,49,56,292,2082,4129,81,76,84,66,192,321,145,141,149,195,129,385,142,140,166,196,133,136,153,148,146,176,209,198,202,208,225,132,389,390,392,401,1154,1156,1161,2179,2178,2181,4225,260,517,770,2560,4609,1029,1042,1088,1281,2053,2054,2056,2065,4098,0] = plane23 := by
    dsimp only [rowWord,truthWord,truthFast,plane23]
    decide +kernel

  have planeCert24 : rowWord 13 [4,9,4104,4112,4129,6176,288,4161,2368,3136,4416,65,4225,2433,3201,4481,129,2180,2256,1168,2704,4240,2272,1728,2448,1408,1920,2432,4544,3208,1152,1664,2180,3264,2944,3456,2176,6304,6273,5264,4800,4480,5248,6336,4240,385,132,208,224,400,1160,2180,4225,256,769,896,4672,528,1281,1168,1344,3104,5136,1025,2305,2180,2128,2144,2320,3080,2052,6145,4112,4] = plane24 := by
    dsimp only [rowWord,truthWord,truthFast,plane24]
    decide +kernel

  have planeCert25 : rowWord 13 [256,18,4,13,14,8,25,18,35,36,49,67,66,69,131,131,133,130,133,135,137,145,256,513,529,1025,1029,2049,2051] = plane25 := by
    dsimp only [rowWord,truthWord,truthFast,plane25]
    decide +kernel

  have planeCert26 : rowWord 13 [288,80,145,140,148,194,128,385,4480,1152,4864,5136,1536,6148,3072,6656,2050] = plane26 := by
    dsimp only [rowWord,truthWord,truthFast,plane26]
    decide +kernel

  have planeCert27 : rowWord 13 [1028,1033,524,280,200,328,1064,2072,4108,48,33,48,296,2084,4130,97,84,88,68,322,576,1089,161,149,153,197,387,641,1153,150,140,164,134,388,645,152,145,156,148,210,144,401,202,204,226,192,193,136,393,388,402,416,449,1158,1162,1168,1185,2181,2182,2184,2193,4227,4226,4229,532,2562,4608,1028,1090,1280,1025,2054,2058,2064,2081] = plane27 := by
    dsimp only [rowWord,truthWord,truthFast,plane27]
    decide +kernel

  have planeCert28 : rowWord 13 [4128,320,385,132,208,224,400,1160,2180,4225,4224,2176,4608,5376,1024,6160,2048,7168,2052,4608] = plane28 := by
    dsimp only [rowWord,truthWord,truthFast,plane28]
    decide +kernel

  have rowPlanes_correct : rows.map (rowWord 13) = rowPlanes :=
    congrArg₂ List.cons planeCert0 (congrArg₂ List.cons planeCert1 (congrArg₂ List.cons planeCert2 (congrArg₂ List.cons planeCert3 (congrArg₂ List.cons planeCert4 (congrArg₂ List.cons planeCert5 (congrArg₂ List.cons planeCert6 (congrArg₂ List.cons planeCert7 (congrArg₂ List.cons planeCert8 (congrArg₂ List.cons planeCert9 (congrArg₂ List.cons planeCert10 (congrArg₂ List.cons planeCert11 (congrArg₂ List.cons planeCert12 (congrArg₂ List.cons planeCert13 (congrArg₂ List.cons planeCert14 (congrArg₂ List.cons planeCert15 (congrArg₂ List.cons planeCert16 (congrArg₂ List.cons planeCert17 (congrArg₂ List.cons planeCert18 (congrArg₂ List.cons planeCert19 (congrArg₂ List.cons planeCert20 (congrArg₂ List.cons planeCert21 (congrArg₂ List.cons planeCert22 (congrArg₂ List.cons planeCert23 (congrArg₂ List.cons planeCert24 (congrArg₂ List.cons planeCert25 (congrArg₂ List.cons planeCert26 (congrArg₂ List.cons planeCert27 (congrArg₂ List.cons planeCert28 (rfl)))))))))))))))))))))))))))))

  have low_comp_planes {m n : Nat} (hm : m<8192) (hn : n<8192)
      (he : (lowPolynomial m).comp (lowPolynomial m) = (lowPolynomial n).comp (lowPolynomial n)) :
      ∀ w ∈ rowPlanes, w.testBit m = w.testBit n := by
    intro w hw
    rw [← rowPlanes_correct] at hw
    obtain ⟨rs,hrs,rfl⟩ := List.mem_map.mp hw
    rw [← rows_correct] at hrs
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hrs
    rw [rowWord_correct (by exact hm),rowWord_correct (by exact hn)]
    have h := congrArg (fun p : (Polynomial (ZMod 2)) => p.coeff d) he
    change ((lowPolynomial m).comp (lowPolynomial m)).coeff d = _ at h
    rw [iterate_coeff,iterate_coeff] at h
    exact bitValue_inj h

  /- A postfix program pushes the constants 0 and 1 with opcodes 0 and 1.
  Opcode 2 complements the top. Opcodes 3+2j load feature j, and 4+2j
  select the next-to-top or top according to feature j. Each bit lane is
  an independent Boolean evaluation. -/
  let circuitStep (ones : Nat) (env : List Nat) (s : List Nat) (op : Nat) : List Nat :=
    if op=0 then 0::s else if op=1 then ones::s else if op=2 then
      (ones ^^^ s.headD 0)::s.tail
    else if (op-3)%2=0 then env[(op-3)/2]?.getD 0 :: s
    else
      let z := env[(op-3)/2]?.getD 0
      ((z &&& s.tail.headD 0) ||| ((ones ^^^ z) &&& s.headD 0)) :: s.tail.tail

  let circuitValue (ones : Nat) (env ops : List Nat) : Nat :=
    (ops.foldl (circuitStep ones env) []).headD 0

  have defaultBit (a b : Nat) (s : List Nat)
      (h : ∀ z ∈ s, z.testBit a=z.testBit b) (i : Nat) :
      (s[i]?.getD 0).testBit a = (s[i]?.getD 0).testBit b := by
    cases he : s[i]? with
    | none => simp
    | some v => exact h v (List.mem_of_getElem? he)

  have headBit (a b : Nat) (s : List Nat)
      (h : ∀ z ∈ s, z.testBit a=z.testBit b) :
      (s.headD 0).testBit a = (s.headD 0).testBit b := by
    cases s with
    | nil => simp
    | cons t ts => exact h t List.mem_cons_self

  have tailBit (a b : Nat) (s : List Nat)
      (h : ∀ z ∈ s, z.testBit a=z.testBit b) :
      ∀ z ∈ s.tail, z.testBit a=z.testBit b := by
    cases s with
    | nil => simp
    | cons t ts => exact fun z hz => h z (List.mem_cons_of_mem t hz)

  have circuit_congr {a b ones : Nat} {env : List Nat} (ops : List Nat)
      (ho : ones.testBit a=ones.testBit b) (he : ∀ z ∈ env, z.testBit a=z.testBit b) :
      (circuitValue ones env ops).testBit a=(circuitValue ones env ops).testBit b := by
    have step (s : List Nat) (hs : ∀ z ∈ s, z.testBit a=z.testBit b) (op : Nat) :
        ∀ z ∈ circuitStep ones env s op, z.testBit a=z.testBit b := by
      have ht := tailBit a b s hs
      have hh := headBit a b s hs
      have hh' := headBit a b s.tail ht
      have he' := defaultBit a b env he ((op-3)/2)
      unfold circuitStep
      split
      · simpa [hs] using (show (0:Nat).testBit a=(0:Nat).testBit b ∧
            ∀ z ∈ s, z.testBit a=z.testBit b from ⟨by simp,hs⟩)
      split
      · simpa only [List.forall_mem_cons] using And.intro ho hs
      split
      · simp only [List.forall_mem_cons,Nat.testBit_xor,hh,ho]
        exact ⟨True.intro,ht⟩
      split
      · simpa only [List.forall_mem_cons] using And.intro he' hs
      · simp only [List.forall_mem_cons,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
          hh,hh',he',ho]
        exact ⟨True.intro,tailBit a b s.tail ht⟩
    have folds (xs : List Nat) (s : List Nat) (hs : ∀ z ∈ s,z.testBit a=z.testBit b) :
        ∀ z ∈ xs.foldl (circuitStep ones env) s, z.testBit a=z.testBit b := by
      induction xs generalizing s with
      | nil => exact hs
      | cons x xs ih => exact ih _ (step s hs x)
    exact headBit a b _ (folds ops [] (by simp))

  let ones : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  have ones_eq : ones = truthWord 13 0 := by
    dsimp only [ones,truthWord,truthFast]
    decide +kernel

  let in_1 : Nat := 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  have input_eq_1 : in_1 = truthWord 13 (2^1) := by
    dsimp only [in_1,truthWord,truthFast]
    decide +kernel

  let in_2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  have input_eq_2 : in_2 = truthWord 13 (2^2) := by
    dsimp only [in_2,truthWord,truthFast]
    decide +kernel

  let in_3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  have input_eq_3 : in_3 = truthWord 13 (2^3) := by
    dsimp only [in_3,truthWord,truthFast]
    decide +kernel

  let in_4 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  have input_eq_4 : in_4 = truthWord 13 (2^4) := by
    dsimp only [in_4,truthWord,truthFast]
    decide +kernel

  let in_5 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  have input_eq_5 : in_5 = truthWord 13 (2^5) := by
    dsimp only [in_5,truthWord,truthFast]
    decide +kernel

  let in_6 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  have input_eq_6 : in_6 = truthWord 13 (2^6) := by
    dsimp only [in_6,truthWord,truthFast]
    decide +kernel

  let in_7 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000
  have input_eq_7 : in_7 = truthWord 13 (2^7) := by
    dsimp only [in_7,truthWord,truthFast]
    decide +kernel

  let in_8 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000
  have input_eq_8 : in_8 = truthWord 13 (2^8) := by
    dsimp only [in_8,truthWord,truthFast]
    decide +kernel

  let in_9 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have input_eq_9 : in_9 = truthWord 13 (2^9) := by
    dsimp only [in_9,truthWord,truthFast]
    decide +kernel

  let in_10 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have input_eq_10 : in_10 = truthWord 13 (2^10) := by
    dsimp only [in_10,truthWord,truthFast]
    decide +kernel

  let in_11 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have input_eq_11 : in_11 = truthWord 13 (2^11) := by
    dsimp only [in_11,truthWord,truthFast]
    decide +kernel

  let in_12 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have input_eq_12 : in_12 = truthWord 13 (2^12) := by
    dsimp only [in_12,truthWord,truthFast]
    decide +kernel

  let program_7 : List Nat := [3]

  have check_7 : circuitValue ones (rowPlanes ++ []) program_7 = in_7 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_7,in_7]
    decide +kernel

  let program_9 : List Nat := [7]

  have check_9 : circuitValue ones (rowPlanes ++ [in_7]) program_9 = in_9 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_9,in_7,in_9]
    decide +kernel

  let program_11 : List Nat := [5]

  have check_11 : circuitValue ones (rowPlanes ++ [in_7,in_9]) program_11 = in_11 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_11,in_7,in_9,in_11]
    decide +kernel

  let program_10 : List Nat := [1,1,47,0,20,38,0,16,0,12,0,13,16,0,11,2,0,20,50,1,39,2,18,54,38,28,0,44,1,4,0,32,6,0,1,0,0,1,0,41,2,28,0,60,12,44,4,32,6,36,1,1,1,0,1,0,1,27,58,54,20,42,30,6,0,31,6,36,16,0,4,3,2,53,1,14,0,4,12,1,1,3,2,48,54,3,2,0,45,1,16,4,5,2,0,32,38,42,12,11,1,3,2,54,1,12,48,18,28,44,26,1,8,53,2,0,6,0,1,31,52,20,1,6,38,1,16,0,14,1,3,44,48,1,12,1,1,3,2,0,32,19,1,48,1,1,15,2,0,56,34,48,0,31,2,12,20,38,42,6,30,0,1,0,0,15,1,12,60,50,38,1,30,6,1,31,0,14,1,31,2,12,0,6,52,1,24,16,40,1,4,1,0,1,5,38,0,42,1,16,12,4,44,23,2,1,14,1,12,0,1,0,0,21,2,1,50,60,20,32,1,30,6,40,1,4,3,44,18,36,28,1,0,0,51,1,18,29,2,50,12,1,14,1,1,17,22,0,58,20,0,12,0,14,38,16,1,4,0,32,6,0,1,0,1,41,2,0,60,44,4,1,14,13,0,28,38,32,6,36,26,0,8,10]

  have check_10 : circuitValue ones (rowPlanes ++ [in_7,in_9,in_11]) program_10 = in_10 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_10,in_7,in_9,in_11,in_10]
    decide +kernel

  let program_3 : List Nat := [0,1,0,1,35,2,6,38,0,18,12,28,1,1,45,30,0,20,1,28,39,2,0,48,1,11,2,24,38,50,0,17,1,12,34,0,28,11,1,30,1,50,27,2,0,24,58,54,6,11,1,42,0,14,1,11,2,50,38,1,52,32,36,8,1,68,1,0,1,0,13,2,1,1,0,11,1,24,28,0,20,14,50,1,36,32,1,0,19,12,50,1,0,23,2,0,12,1,18,20,32,0,36,58,31,0,36,14,54,6,40,8,68,10,0,0,23,2,0,6,11,2,1,6,1,56,32,54,8,1,28,1,7,2,0,40,1,53,50,0,18,1,32,6,12,0,7,2,40,1,0,0,17,36,8,1,0,5,2,58,40,50,12,28,14,38,1,68,1,10,16,47,2,1,12,1,1,1,0,35,35,2,8,1,34,1,7,2,34,20,1,46,6,38,1,10,0,1,35,2,0,8,13,2,1,40,57,2,24,20,6,38,0,10,16,0,18,48,12,28,26,1,4,0,0,0,0,0,67,2,1,32,1,14,1,58,38,6,7,1,40,0,6,7,1,40,32,36,0,54,28,48,26,1,4,0,0,1,0,67,2,10,1,32,0,14,1,38,16,6,1,7,40,0,68,1,10,0,6,1,7,40,0,68,1,10,32,36,0,28,26,0,48,12,44]

  have check_3 : circuitValue ones (rowPlanes ++ [in_7,in_9,in_11,in_10]) program_3 = in_3 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_3,in_7,in_9,in_11,in_10,in_3]
    decide +kernel

  let program_1 : List Nat := [69,1,3,44,48,1,12,0,1,7,40,10,0,0,1,31,10,16,8,1,12,1,1,3,18,9,2,0,68,30,0,8,12,48,1,14,1,13,20,1,12,0,16,1,3,44,31,2,1,10,0,13,4,0,18,70,0,1,67,30,0,14,20,1,7,32,1,10,4,16,12,48,38,6,0,39,2,1,10,8,0,6,17,2,1,22,9,1,56,60,0,6,1,32,21,1,60,9,2,54,0,1,7,2,1,30,0,42,68,54,1,53,50,0,6,38,16,20,14,1,3,44,48,1,7,1,24,7,0,10,16,33,2,56,0,6,7,1,6,9,68,53,0,42,15,1,42,50,1,6,30,32,7,2,0,40,14,1,18,0,70,1,1,15,2,10,0,6,42,0,8,0,18,45,2,7,2,0,6,38,1,37,8,0,6,1,10,1,56,16,14,4,48,12,36,28,1,0,1,0,1,0,1,47,12,0,18,36,40,8,68,10,0,14,0,1,47,2,47,12,38,0,18,8,1,10,1,68,16,28,0,70,1,4,0,1,1,1,67,2,0,10,42,0,8,4,15,0,47,2,46,36,7,0,24,1,20,3,36,6,0,1,1,0,45,2,0,16,42,36,0,8,4,48,32,1,3,8,0,0,9,52,42,24,1,6,38,47,2,1,0,67,2,1,10,5,21,1,6,36,21,2,1,6,30,32,46,4,12,14,54,1,3,16,11,2,11,48,36,0,11,2,0,4,60,3,36,1,14,6,13,47,12,0,1,0,31,2,3,36,1,60,16,46,48,1,10,8,0,13,2,0,15,2,32,0,52,6,8,1,47,12,54,1,10,1,11,2,0,48,10,68,40,38,18,28,70,44,26]

  have check_1 : circuitValue ones (rowPlanes ++ [in_7,in_9,in_11,in_10,in_3]) program_1 = in_1 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_1,in_7,in_9,in_11,in_10,in_3,in_1]
    decide +kernel

  let program_2 : List Nat := [1,0,19,1,46,45,2,19,2,0,6,10,39,2,0,6,30,32,0,8,7,2,7,18,12,0,0,0,1,5,2,56,32,30,1,20,22,0,12,23,1,20,0,22,1,12,18,1,8,14,1,72,19,2,0,46,45,17,1,6,10,0,23,18,1,6,30,32,1,8,1,23,0,22,1,6,0,0,19,2,1,18,22,1,6,10,30,0,23,0,22,10,9,6,0,1,37,16,10,0,6,0,52,30,36,46,0,8,14,0,44,1,71,2,24,0,39,2,0,24,6,1,0,1,7,2,0,40,38,6,0,32,46,5,10,20,1,0,13,1,6,22,32,0,8,7,2,0,7,2,6,0,40,46,0,10,24,34,0,21,2,0,1,7,6,36,40,46,1,10,16,39,2,0,24,1,0,1,0,7,2,10,40,14,38,6,5,2,5,40,23,0,8,1,9,1,22,0,23,0,16,1,8,32,6,56,23,1,22,60,14,72,36,26,1,9,2,50,5,2,5,1,32,57,57,2,50,57,57,2,50,36,26,40,0,31,6,0,10,38,34,0,0,1,33,56,22,1,10,6,1,40,0,8,0,1,0,1,0,59,2,59,50,51,51,2,50,36,14,0,56,58,6,40,8,24,0,7,1,14,22,1,0,0,1,29,2,0,24,10,32,14,38,6,0,9,2,0,6,1,40,0,8,46,7,2,0,40,24,36,26,72,54,18,12,28,4,48]

  have check_2 : circuitValue ones (rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1]) program_2 = in_2 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_2,in_7,in_9,in_11,in_10,in_3,in_1,in_2]
    decide +kernel

  let program_12 : List Nat := [15,1,4,0,26,0,72,0,15,2,1,4,26,1,72,74,15,1,4,0,26,1,72,14,0,15,2,1,4,26,1,72,15,1,4,0,26,0,72,74,0,15,2,1,4,26,0,72,14,38,1,67,30,1,37,40,1,3,38,45,14,22,0,0,11,2,1,46,40,38,54,1,16,0,72,0,26,31,2,31,4,44,8,1,67,30,1,8,10,6,1,15,2,4,0,26,15,0,4,15,42,15,1,4,46,54,0,72,1,15,2,1,4,56,15,2,0,4,3,2,3,16,10,8,15,2,0,4,42,15,2,1,4,46,1,72,74,15,1,4,15,0,4,3,2,1,68,1,3,2,16,15,15,2,4,8,22,42,46,1,72,14,15,2,0,4,15,2,1,4,46,3,2,3,16,1,10,54,1,72,0,3,3,2,16,34,1,3,2,16,42,15,1,4,46,0,72,74,15,2,1,4,3,2,1,16,3,2,3,16,42,46,0,72,14,38,7,2,0,32,1,68,7,2,0,10,0,32,30,6,36]

  have check_12 : circuitValue ones (rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1,in_2]) program_12 = in_12 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_12,in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12]
    decide +kernel

  let program_5 : List Nat := [0,5,2,0,8,32,1,5,1,32,30,68,0,76,1,47,12,0,47,2,12,28,0,75,8,72,0,53,1,16,1,12,1,10,28,0,26,0,18,1,72,0,6,1,19,2,0,10,42,0,19,2,0,10,42,22,1,28,1,26,0,72,1,6,8,0,0,1,1,11,2,8,1,16,50,20,1,10,0,6,1,1,9,2,56,52,1,6,32,28,0,26,1,72,76,44,36,75,2,1,8,4,1,5,1,8,32,0,5,2,0,32,30,68,1,76,1,47,12,0,47,2,12,28,1,75,2,8,72,1,19,22,0,16,0,10,0,58,1,28,1,26,0,72,1,6,0,0,19,2,1,10,1,52,28,0,26,18,1,72,0,6,8,1,0,15,0,60,0,12,8,20,0,10,1,6,1,7,0,34,54,0,16,0,12,0,10,0,6,32,1,28,1,26,0,72,76,44,36,75,0,8,4,14]

  have check_5 : circuitValue ones (rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12]) program_5 = in_5 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_5,in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12,in_5]
    decide +kernel

  let program_6 : List Nat := [0,75,2,26,75,1,26,10,29,0,36,14,75,2,1,68,5,2,0,58,1,5,76,32,1,68,67,2,0,44,10,26,16,0,4,0,75,10,0,4,13,0,10,1,9,2,14,44,72,1,75,2,10,1,4,1,36,9,2,0,44,1,43,10,14,72,16,8,1,75,0,14,0,8,72,0,71,1,44,26,10,1,0,9,2,44,72,67,2,1,22,1,38,14,36,0,75,2,1,8,1,7,0,38,36,14,72,1,31,2,72,71,2,0,14,76,10,16,1,4,78,5,2,0,16,1,15,0,10,15,1,10,26,6,78,35,8,1,76,75,2,1,8,75,75,2,16,0,40,1,0,1,7,2,26,52,18,15,1,76,0,52,60,0,0,43,60,26,58,12,75,75,2,16,0,12,1,10,7,2,44,1,40,24,6,1,77,0,8,36,0,76,71,0,14,71,2,1,14,16,6,68,30,1,0,0,15,2,1,10,54,1,58,44,57,1,18,24,6,0,15,2,6,78,1,35,10,8,0,76,1,13,2,1,72,40,0,9,2,1,6,48,0,14,38,9,0,26,1,76,78,13,2,1,72,7,1,76,1,9,0,6,44,26,0,14,36,16,30,32,0,71,71,2,16,71,1,16,26,8,1,78,1,6,4,46,71,2,1,20,3,2,68,71,0,4,10,19,2,9,2,0,4,0,72,46,32,0,76,9,0,4,0,13,2,0,9,20,24,38,19,2,9,1,4,46,32,8,1,76,75,0,10,72,78,77,2,1,12,77,2,0,12,28,0,72,77,2,1,72,76,77,77,2,76,0,4,0,7,14,11,26,1,13,78,29,2,20,54,1,4,28,1,72,10,44,9,1,4,9,0,4,25,2,25,32,8,6,1,76,43,2,43,10,0,76,0,1,9,8,36,1,4,29,0,4,6,1,76,14,72,0,9,2,1,32,26,7,1,4,14,0,1,71,44,10,0,4,68,71,2,0,14,76,78,16,42]

  have check_6 : circuitValue ones (rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12,in_5]) program_6 = in_6 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_6,in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12,in_5,in_6]
    decide +kernel

  let program_4 : List Nat := [75,3,2,32,7,2,1,4,68,31,2,1,8,0,76,0,4,14,1,0,1,31,2,0,14,25,1,52,16,0,53,18,0,26,50,42,22,0,10,8,3,2,0,32,0,68,76,30,1,27,1,8,0,72,1,27,8,1,72,18,68,7,2,0,18,4,1,69,2,43,1,60,32,1,43,2,32,28,68,12,0,7,40,1,9,2,26,0,72,54,29,2,0,13,60,1,13,2,16,26,8,18,0,19,2,0,14,1,8,56,0,26,0,29,8,1,42,68,52,1,4,0,0,1,59,26,0,9,16,58,42,1,68,30,0,4,53,2,71,16,0,42,1,10,0,30,0,1,31,31,2,30,4,44,29,0,36,1,34,1,9,2,34,74,58,24,8,12,22,1,76,78,1,1,0,15,2,0,22,0,23,1,60,22,14,19,2,1,17,2,16,60,23,2,1,18,0,44,1,16,27,22,14,19,72,12,69,2,49,2,1,48,32,37,0,16,21,2,1,28,0,1,53,50,16,20,80,18,26,1,17,56,1,19,0,50,21,18,54,12,0,0,23,0,20,1,12,14,1,32,50,21,2,0,80,1,27,24,1,18,20,56,26,58,8,68,40,0,42,1,76,6,9,2,0,6,9,1,6,74,9,2,1,6,68,73,1,68,73,2,0,68,10,73,0,68,6,40,9,2,0,30,1,74,1,6,8,1,1,1,13,2,10,0,13,10,16,42,0,19,14,52,1,68,30,31,4,3,2,0,32,18,0,11,2,1,14,11,0,14,22,4,78,1,8,67,0,40,1,76,0,8,0,67,40,1,76,1,8,10,1,1,3,2,0,22,78,76,0,8,30,74,0,1,0,0,1,17,48,0,50,16,69,69,2,78,0,1,69,14,18,44,28,69,2,0,78,20,1,56,1,0,77,2,70,0,79,2,54,0,57,2,1,54,38,28,20,56,24,10,8,30,0,76,73,2,1,68,73,0,68,40,0,8,73,2,1,68,67,1,78,1,74,73,0,78,18,21,1,8,12,19,2,1,0,21,1,20,52,56,8,15,2,0,42,12,7,2,0,56,7,2,55,18,59,2,22,16,14,0,11,1,14,8,1,0,1,15,2,14,11,0,36,22,52,13,2,0,18,28,68,56,50,24,40,10,4,6,34,46]

  have check_4 : circuitValue ones (rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12,in_5,in_6]) program_4 = in_4 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_4,in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12,in_5,in_6,in_4]
    decide +kernel

  let program_8 : List Nat := [35,2,0,8,0,1,21,14,0,0,7,2,50,18,1,70,13,2,1,76,44,20,42,1,13,2,8,0,75,75,2,36,8,70,1,1,77,2,14,16,20,52,1,4,68,1,0,35,2,10,0,4,8,1,0,37,2,50,15,0,52,18,0,8,1,26,1,72,0,19,0,10,0,8,52,1,26,0,72,44,36,0,4,76,32,0,23,2,0,14,1,22,0,16,1,26,1,10,0,1,21,14,52,1,26,0,10,44,1,4,1,51,2,22,0,26,0,10,77,0,14,1,22,0,26,1,10,44,0,4,32,68,1,76,1,8,82,67,2,0,34,1,76,1,8,6,0,0,21,2,58,0,16,1,26,36,1,6,67,2,0,20,76,81,0,6,8,0,1,25,2,8,82,0,56,1,72,1,35,2,0,40,82,76,0,81,2,1,76,68,6,5,2,0,8,1,28,11,48,1,11,2,1,6,0,5,2,12,28,52,18,1,72,1,26,1,35,2,0,40,82,0,6,76,42,10,77,2,0,82,0,6,1,35,2,7,2,0,42,6,76,11,35,2,25,0,6,42,76,0,21,2,12,1,82,11,0,58,46,28,18,10,0,55,2,1,82,36,1,6,0,81,28,81,0,6,1,10,14,8,20,1,0,1,15,18,0,81,2,81,42,14,28,53,1,48,56,1,41,2,22,13,54,0,13,48,27,1,14,54,20,58,6,1,76,10,72,44,5,2,0,8,1,76,1,68,4,35,81,0,6,8,1,4,0,0,51,50,1,16,0,26,0,10,23,2,1,16,0,26,1,10,44,1,8,36,0,4,27,0,4,1,24,41,2,1,41,2,0,4,24,60,14,41,1,4,82,1,37,22,0,70,21,1,38,24,1,4,80,41,2,1,18,0,80,41,2,1,48,60,0,0,13,2,70,16,0,4,1,81,2,0,42,60,0,4,1,13,2,1,60,1,13,16,3,60,70,52,22,20,24,56,6,68,1,81,0,6,36,0,4,13,2,1,46,3,0,36,1,74,22,1,6,5,0,48,5,1,4,35,1,6,52,35,0,18,1,1,0,0,23,1,12,16,14,4,60,6,3,1,6,0,3,2,14,0,24,60,52,22,8,34,68,76,32,30]

  have check_8 : circuitValue ones (rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12,in_5,in_6,in_4]) program_8 = in_8 := by
    dsimp only [circuitValue,circuitStep,ones,rowPlanes,plane0,plane1,plane2,plane3,plane4,plane5,plane6,plane7,plane8,plane9,plane10,plane11,plane12,plane13,plane14,plane15,plane16,plane17,plane18,plane19,plane20,plane21,plane22,plane23,plane24,plane25,plane26,plane27,plane28,program_8,in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12,in_5,in_6,in_4,in_8]
    decide +kernel

  have se {m n : Nat} (hm : m<8192) (hn : n<8192)
      (hs : (lowPolynomial m).comp (lowPolynomial m) = (lowPolynomial n).comp (lowPolynomial n)) :
      m/2=n/2 := by
    have hrow := low_comp_planes hm hn hs
    have hones : ones.testBit m = ones.testBit n := by
      rw [ones_eq,truthWord_correct hm,truthWord_correct hn]
      simp [uses_zero]
    have src_7 : ∀ w∈(rowPlanes ++ []), w.testBit m=w.testBit n := by
      simpa using hrow
    have bit_7 := circuit_congr program_7 hones src_7
    rw [check_7] at bit_7
    have src_9 : ∀ w∈(rowPlanes ++ [in_7]), w.testBit m=w.testBit n := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hrow w h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        subst w; exact bit_7
    have bit_9 := circuit_congr program_9 hones src_9
    rw [check_9] at bit_9
    have src_11 : ∀ w∈(rowPlanes ++ [in_7,in_9]), w.testBit m=w.testBit n := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hrow w h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl
        · exact bit_7
        · exact bit_9
    have bit_11 := circuit_congr program_11 hones src_11
    rw [check_11] at bit_11
    have src_10 : ∀ w∈(rowPlanes ++ [in_7,in_9,in_11]), w.testBit m=w.testBit n := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hrow w h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl
        · exact bit_7
        · exact bit_9
        · exact bit_11
    have bit_10 := circuit_congr program_10 hones src_10
    rw [check_10] at bit_10
    have src_3 : ∀ w∈(rowPlanes ++ [in_7,in_9,in_11,in_10]), w.testBit m=w.testBit n := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hrow w h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact bit_7
        · exact bit_9
        · exact bit_11
        · exact bit_10
    have bit_3 := circuit_congr program_3 hones src_3
    rw [check_3] at bit_3
    have src_1 : ∀ w∈(rowPlanes ++ [in_7,in_9,in_11,in_10,in_3]), w.testBit m=w.testBit n := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hrow w h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact bit_7
        · exact bit_9
        · exact bit_11
        · exact bit_10
        · exact bit_3
    have bit_1 := circuit_congr program_1 hones src_1
    rw [check_1] at bit_1
    have src_2 : ∀ w∈(rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1]), w.testBit m=w.testBit n := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hrow w h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact bit_7
        · exact bit_9
        · exact bit_11
        · exact bit_10
        · exact bit_3
        · exact bit_1
    have bit_2 := circuit_congr program_2 hones src_2
    rw [check_2] at bit_2
    have src_12 : ∀ w∈(rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1,in_2]), w.testBit m=w.testBit n := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hrow w h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact bit_7
        · exact bit_9
        · exact bit_11
        · exact bit_10
        · exact bit_3
        · exact bit_1
        · exact bit_2
    have bit_12 := circuit_congr program_12 hones src_12
    rw [check_12] at bit_12
    have src_5 : ∀ w∈(rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12]), w.testBit m=w.testBit n := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hrow w h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact bit_7
        · exact bit_9
        · exact bit_11
        · exact bit_10
        · exact bit_3
        · exact bit_1
        · exact bit_2
        · exact bit_12
    have bit_5 := circuit_congr program_5 hones src_5
    rw [check_5] at bit_5
    have src_6 : ∀ w∈(rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12,in_5]), w.testBit m=w.testBit n := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hrow w h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact bit_7
        · exact bit_9
        · exact bit_11
        · exact bit_10
        · exact bit_3
        · exact bit_1
        · exact bit_2
        · exact bit_12
        · exact bit_5
    have bit_6 := circuit_congr program_6 hones src_6
    rw [check_6] at bit_6
    have src_4 : ∀ w∈(rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12,in_5,in_6]), w.testBit m=w.testBit n := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hrow w h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact bit_7
        · exact bit_9
        · exact bit_11
        · exact bit_10
        · exact bit_3
        · exact bit_1
        · exact bit_2
        · exact bit_12
        · exact bit_5
        · exact bit_6
    have bit_4 := circuit_congr program_4 hones src_4
    rw [check_4] at bit_4
    have src_8 : ∀ w∈(rowPlanes ++ [in_7,in_9,in_11,in_10,in_3,in_1,in_2,in_12,in_5,in_6,in_4]), w.testBit m=w.testBit n := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact hrow w h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact bit_7
        · exact bit_9
        · exact bit_11
        · exact bit_10
        · exact bit_3
        · exact bit_1
        · exact bit_2
        · exact bit_12
        · exact bit_5
        · exact bit_6
        · exact bit_4
    have bit_8 := circuit_congr program_8 hones src_8
    rw [check_8] at bit_8
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two,Nat.testBit_div_two]
    by_cases small : i < 12
    · interval_cases i
      · simpa only [input_eq_1,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_1
      · simpa only [input_eq_2,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_2
      · simpa only [input_eq_3,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_3
      · simpa only [input_eq_4,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_4
      · simpa only [input_eq_5,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_5
      · simpa only [input_eq_6,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_6
      · simpa only [input_eq_7,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_7
      · simpa only [input_eq_8,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_8
      · simpa only [input_eq_9,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_9
      · simpa only [input_eq_10,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_10
      · simpa only [input_eq_11,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_11
      · simpa only [input_eq_12,truthWord_input (bits:=13) hm,truthWord_input (bits:=13) hn] using bit_12
    · have hj : 13 ≤ i+1 := by omega
      have hbig : 8192 ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide : 0 < 2) hj
      rw [Nat.testBit_lt_two_pow (hm.trans_le hbig),Nat.testBit_lt_two_pow (hn.trans_le hbig)]

  have uses_pos {m n r : Nat} (h : m/2 = n/2) (hr : r%2=0) : Uses m r ↔ Uses n r := by
    simp only [uses_bits]
    have hbits (i : Nat) (hi : r.testBit i = true) : m.testBit i = n.testBit i := by
      cases i with
      | zero => simp [Nat.testBit_zero,hr] at hi
      | succ i => rw [Nat.testBit_add_one,Nat.testBit_add_one,h]
    constructor
    · intro hm i hi; rw [←hbits i hi]; exact hm i hi
    · intro hn i hi; rw [hbits i hi]; exact hn i hi

  have value_same {m n : Nat} (h : m/2=n/2) (z : (Polynomial (ZMod 2))) (ts : List (Nat × Nat)) :
      (∀ t ∈ ts, t.2 % 2 = 0) → value m z ts = value n z ts := by
    induction ts with
    | nil => intro; rfl
    | cons t ts ih =>
      intro he
      rcases t with ⟨d,k⟩
      have hn : ∀ t ∈ ts, t.2%2=0 := fun t ht => he t (List.mem_cons_of_mem _ ht)
      change (if Uses m k then z^d else 0) + value m z ts =
        (if Uses n k then z^d else 0) + value n z ts
      simp only [uses_pos h (he (d,k) List.mem_cons_self),ih hn]

  have diffConstant_of_half {m n : Nat} (h : m/2 = n/2) :
      (lowPolynomial m-lowPolynomial n).natDegree = 0 := by
    let ts := (slots programs).tail
    have even : ∀ t ∈ ts, t.2 % 2 = 0 := by
      simp [ts,slots,programs,exponent]
    have same := value_same h (X : (Polynomial (ZMod 2))) ts even
    have f (a : Nat) : lowPolynomial a = (if Uses a 1 then 1 else 0) + value a X ts := by rfl
    rw [f m,f n,same,add_sub_add_right_eq_sub]
    by_cases hm : Uses m 1 <;> by_cases hn : Uses n 1 <;> simp [hm,hn]

  /- The leading term, linear term, and thirteen optional binary coefficients. -/
  let LowFamily (f : (ZMod 2)[X]) : Prop :=
    f.coeff 64 = 1 ∧ f.coeff 1 = 1 ∧
    ∀ j : ℕ, j ∉ ([0,1,2,4,6,8,10,12,14,16,18,20,24,32,64] : List ℕ) → f.coeff j = 0



  /- Encode a finite Boolean vector as the low bits of a bounded natural. -/
  have exists_bit_encoding (n : ℕ) (v : Fin n → Bool) :
      ∃ m : ℕ, m < 2^n ∧ ∀ i : Fin n, m.testBit i.val = v i := by
    induction n with
    | zero => exact ⟨0, by decide, fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨m,hm,hv⟩ := ih (fun i => v i.succ)
      refine ⟨Nat.bit (v 0) m, ?_, ?_⟩
      · rw [Nat.bit_val, pow_succ]
        cases h : v 0 <;> simp [h] <;> omega
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Nat.testBit_bit_zero _ _
        · change (Nat.bit (v 0) m).testBit (j.val+1) = v j.succ
          rw [Nat.testBit_add_one, Nat.bit_div_two]
          exact hv j

  have uses_pow_iff (m i : ℕ) : Uses m (2^i) ↔ m.testBit i = true := by
    rw [uses_bits]
    simp [Nat.testBit_two_pow]


  let lowIndex : Fin 13 → ℕ := fun i => ([0,2,4,6,8,10,12,14,16,18,20,24,32] : List Nat)[i.val]?.getD 0

  have requirements_lowIndex (i : Fin 13) :
      requirements (lowIndex i) (slots programs) = [2^i.val] := by
    fin_cases i <;> rfl

  /- Every polynomial in the low family is one of the 8192 symbolic inputs. -/
  have exists_mask {f : (ZMod 2)[X]} (hf : LowFamily f) :
      ∃ m : ℕ, m < 8192 ∧ f = lowPolynomial m := by
    obtain ⟨m,hm,hv⟩ := exists_bit_encoding 13 (fun i => decide (f.coeff (lowIndex i) = 1))
    refine ⟨m,by norm_num at hm; exact hm,?_⟩
    have henc (i : Fin 13) : bitValue (decide (Uses m (2^i.val))) = f.coeff (lowIndex i) := by
      have hu : Uses m (2^i.val) ↔ f.coeff (lowIndex i) = 1 := by
        rw [uses_pow_iff,hv i]
        simp
      rcases (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) (f.coeff (lowIndex i)) with h | h <;>
        simp [bitValue,hu,h]
    ext j
    rw [low_coeff]
    by_cases hj64 : j = 64
    · subst j
      rw [show requirements 64 (slots programs) = [0] from rfl]
      simpa [parity,bitValue,uses_zero] using hf.1
    by_cases hj1 : j = 1
    · subst j
      rw [show requirements 1 (slots programs) = [0] from rfl]
      simpa [parity,bitValue,uses_zero] using hf.2.1
    by_cases hj : j ∈ ([0,2,4,6,8,10,12,14,16,18,20,24,32] : List ℕ)
    · have hin : j ∈ List.ofFn lowIndex := by
        change j ∈ ([0,2,4,6,8,10,12,14,16,18,20,24,32] : List ℕ)
        exact hj
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hin
      rw [requirements_lowIndex]
      simpa [parity] using (henc i).symm
    · have hoff : j ∉ ([0,1,2,4,6,8,10,12,14,16,18,20,24,32,64] : List ℕ) := by
        simpa [hj1,hj64] using hj
      rw [hf.2.2 j hoff]
      have hreq : requirements j (slots programs) = [] := by
        have noTerms (ts : List (Nat × Nat)) (ht : j ∉ ts.map Prod.fst) :
            requirements j ts = [] := by
          induction ts with
          | nil => rfl
          | cons t ts ih =>
            have hh : j ≠ t.1 := fun h => ht (by simp [h])
            have ht' : j ∉ ts.map Prod.fst := fun h => ht (List.mem_cons_of_mem _ h)
            change (if j=t.1 then t.2::requirements j ts else requirements j ts) = []
            rw [if_neg hh,ih ht']
        exact noTerms _ hoff
      rw [hreq]
      rfl

  intro f g hf hg h
  obtain ⟨m,hm,rfl⟩ := exists_mask (f:=f) hf
  obtain ⟨n,hn,rfl⟩ := exists_mask (f:=g) hg
  exact diffConstant_of_half (se hm hn h)

/-- Equal second iterates of monic binary degree-64 inputs differ by a constant. -/
theorem degree64_collision : ∀ f g : (ZMod 2)[X], IsMonicOfDegree f 64 →
    IsMonicOfDegree g 64 → f.comp f=g.comp g → (f-g).natDegree=0 :=
  degree64_of_sparse_collision sparse64_collision

/-- The unrestricted number of distinct second iterates in degree 64. -/
theorem image_count_64 : OMA.S_oeis_a350520.a 64 = 18446744071562067968 :=
  (even_image_of_classification 31 degree64_collision).trans (by decide)

end OMA.R_oeis_a350520_R1_H2_R1

open Polynomial OMA.R_oeis_a350520_R1 OMA.R_oeis_a350520_R1_H2_R1

namespace OMA.A350520.Degree128


set_option maxHeartbeats 650000 in
private lemma frob_comp (p : (ZMod 2)[X]) (k : ℕ) : p.comp (X^(2^k) : (ZMod 2)[X]) = p^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : (X^(2^(k+1)) : (ZMod 2)[X]) = (X^2).comp (X^(2^k)) := by
      rw [pow_comp,X_comp, ← pow_mul, pow_succ]
    rw [hx,← comp_assoc, show p.comp (X^2) = p^2 from expand_as_square p, pow_comp,ih,
      ← pow_mul,pow_succ]

set_option maxHeartbeats 650000 in
/-- Removing the leading Frobenius turns an equality of iterates into an equality
of two composition differences with different inner difference degrees. -/
theorem collision_peak_identity {k : ℕ} {f g u : (ZMod 2)[X]}
    (hf : f = X^(2^k)+u) (he : f.comp f = g.comp g) :
    u.comp f-u.comp g = (f-g).comp g-(f-g).comp (X^(2^k)) := by
  have hff : f.comp f = f^(2^k)+u.comp f := by
    conv_lhs => lhs; rw [hf]
    simp [add_comp,pow_comp]
  have hfg : f.comp g = g^(2^k)+u.comp g := by
    conv_lhs => lhs; rw [hf]
    simp [add_comp,pow_comp]
  have hgf : (f-g)^(2^k) = f^(2^k)-g^(2^k) := sub_pow_char_pow _ _ _
  rw [frob_comp, hgf, sub_comp, ← he, hff,hfg]
  simp only [CharTwo.sub_eq_add]
  simp [add_assoc,add_left_comm,add_comm]
  rw [← add_assoc (g^(2^k)) (g^(2^k)), CharTwo.add_self_eq_zero, zero_add,
    ← add_assoc (f^(2^k)) (f^(2^k)), CharTwo.add_self_eq_zero, zero_add]

set_option maxHeartbeats 650000 in
theorem positive_term {k w j : ℕ} (hw : 0 < w) (hwn : w < 2^k) (hj : 0 < j) :
    0 < (2^k*j-(2^k-w)*2^(Nat.factorization j 2)) := by
  obtain ⟨s,m,⟨u,rfl⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  rw [degree_at_index hwn.le hs]
  exact Nat.mul_pos (by positivity) (by omega)

set_option maxHeartbeats 650000 in
/-- A positive composition difference attains its highest degree at a supported
positive exponent of the outer polynomial. -/
theorem peak_index {k w : ℕ} {f g p : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
    (hd : (f-g).natDegree = w) (hw : 0 < w) (hwn : w < 2^k)
    (hp : 0 < p.natDegree) :
    ∃ j ∈ p.support, 0 < j ∧
      (p.comp f-p.comp g).natDegree = (2^k*j-(2^k-w)*2^(Nat.factorization j 2)) ∧
      ∀ i ∈ p.support, 0 < i → (2^k*i-(2^k-w)*2^(Nat.factorization i 2)) ≤ (2^k*j-(2^k-w)*2^(Nat.factorization j 2)) := by
  classical
  have hpower (j : ℕ) (hj : 0 < j) :
      (f^j-g^j).natDegree = (2^k*j-(2^k-w)*2^(Nat.factorization j 2)) := power_difference_degree hf hg hd hw hwn hj
  have hlower (i : ℕ) (hi : i ∈ p.support) (hp' : 0 < i) :
      (2^k*i-(2^k-w)*2^(Nat.factorization i 2)) ≤ (p.comp f-p.comp g).natDegree :=
    index_le_comp_difference hw hwn hpower p hp' hi
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hlead := natDegree_mem_support_of_nonzero hp0
  have pos := (positive_term hw hwn hp).trans_le (hlower _ hlead hp)
  let T (j : ℕ) := (f^j-g^j).natDegree
  obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup p.support ⟨p.natDegree, hlead⟩ T
  have hupper : (p.comp f-p.comp g).natDegree ≤ T j := by
    rw [binary_comp_expansion p f,binary_comp_expansion p g,← Finset.sum_sub_distrib]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact hmax ▸ Finset.le_sup (f := T) hi
  have hjpos : 0 < j := by
    by_contra! h
    have h0 : j = 0 := by omega
    simp [T,h0] at hupper
    omega
  have hmax' : (p.comp f-p.comp g).natDegree = (2^k*j-(2^k-w)*2^(Nat.factorization j 2)) :=
    (hupper.trans_eq (hpower j hjpos)).antisymm (hlower j hj hjpos)
  exact ⟨j,hj,hjpos,hmax',fun i hi hpos => hmax' ▸ hlower i hi hpos⟩

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1 OMA.R_oeis_a350520_R1_H2_R1

namespace OMA.A350520.Degree128

set_option maxHeartbeats 650000 in
private lemma frobSub (f : (ZMod 2)[X]) (hf : (∀ j ∈ f.support, ∃ r : ℕ, j=2^r)) (u v : (ZMod 2)[X]) :
    f.comp (u-v) = f.comp u - f.comp v := by
  rw [binary_comp_expansion, binary_comp_expansion f u, binary_comp_expansion f v,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨r,rfl⟩ := hf i hi
  exact sub_pow_char_pow u v r

set_option maxHeartbeats 650000 in
private lemma frobAdd (f : (ZMod 2)[X]) (hf : (∀ j ∈ f.support, ∃ r : ℕ, j=2^r)) (u v : (ZMod 2)[X]) :
    f.comp (u+v) = f.comp u + f.comp v := by
  simpa only [CharTwo.sub_eq_add] using frobSub f hf u v

set_option maxHeartbeats 650000 in
private lemma frobDoubleSum (f g : (ZMod 2)[X]) (hf : (∀ j ∈ f.support, ∃ r : ℕ, j=2^r)) :
    f.comp g = ∑ i ∈ f.support, ∑ j ∈ g.support, (X^(i*j) : (ZMod 2)[X]) := by
  rw [binary_comp_expansion]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨r,rfl⟩ := hf i hi
  rw [← frob_comp, binary_comp_expansion]
  simp only [pow_mul]

set_option maxHeartbeats 650000 in
private lemma frobComm (f g : (ZMod 2)[X]) (hf : (∀ j ∈ f.support, ∃ r : ℕ, j=2^r)) (hg : (∀ j ∈ g.support, ∃ r : ℕ, j=2^r)) :
    f.comp g = g.comp f := by
  rw [frobDoubleSum f g hf, frobDoubleSum g f hg, Finset.sum_comm]
  simp only [Nat.mul_comm]

set_option maxHeartbeats 650000 in
private lemma clearConst (f : (ZMod 2)[X]) (hf : ∀ j ∈ f.support, 0 < j → ∃ r : ℕ, j = 2^r) :
    (∀ j ∈ (f.erase 0).support, ∃ r : ℕ, j=2^r) := by
  intro j hj
  rw [support_erase] at hj
  exact hf j (Finset.mem_erase.mp hj).2 (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)

set_option maxHeartbeats 650000 in
private lemma affine_repr (f : (ZMod 2)[X]) : f = C (f.coeff 0) + f.erase 0 :=
  (f.monomial_add_erase 0).symm

set_option maxHeartbeats 650000 in
private lemma affine_iterate (f : (ZMod 2)[X]) (hf : (∀ j ∈ (f.erase 0).support, ∃ r : ℕ, j=2^r)) :
    ∃ c : ZMod 2, f.comp f = (f.erase 0).comp (f.erase 0) + C c := by
  use f.coeff 0 + (f.erase 0).eval (f.coeff 0)
  calc
    f.comp f = (C (f.coeff 0) + f.erase 0).comp f := congrArg (fun p : (ZMod 2)[X] => p.comp f) (affine_repr f)
    _ = C (f.coeff 0) + (f.erase 0).comp f := by rw [add_comp, C_comp]
    _ = C (f.coeff 0) + (f.erase 0).comp (C (f.coeff 0) + f.erase 0) :=
      congrArg (fun p : (ZMod 2)[X] => C (f.coeff 0) + (f.erase 0).comp p) (affine_repr f)
    _ = _ := by rw [frobAdd _ hf, comp_C, map_add]; abel

set_option maxHeartbeats 650000 in
/-- With only a constant and Frobenius monomials in each polynomial, equality of
the second iterates forces their nonconstant terms to agree. -/
theorem affine_additive_rigidity {f g : (ZMod 2)[X]}
    (hf : ∀ j ∈ f.support, 0 < j → ∃ r : ℕ, j = 2^r)
    (hg : ∀ j ∈ g.support, 0 < j → ∃ r : ℕ, j = 2^r)
    (he : f.comp f = g.comp g) : (f-g).natDegree = 0 := by
  let F := f.erase 0
  let G := g.erase 0
  have hF : (∀ j ∈ F.support, ∃ r : ℕ, j=2^r) := clearConst f hf
  have hG : (∀ j ∈ G.support, ∃ r : ℕ, j=2^r) := clearConst g hg
  obtain ⟨a,ha⟩ := affine_iterate f hF
  obtain ⟨b,hb⟩ := affine_iterate g hG
  have hes : F.comp F + C a = G.comp G + C b := ha.symm.trans (he.trans hb)
  have hq : (F-G).comp (F-G) = C (b-a) := by
    rw [sub_comp, frobSub F hF, frobSub G hG, frobComm F G hF hG, map_sub]
    have cancel (u v w : (ZMod 2)[X]) : u-v-(v-w) = u-w := by
      simp only [CharTwo.sub_eq_add]
      calc u+v+(v+w) = u+(v+v)+w := by ac_rfl
           _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
    rw [cancel, sub_eq_sub_iff_add_eq_add, add_comm (C b)]
    exact hes
  have deg : (F-G).natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hq
    rw [natDegree_comp, natDegree_C] at h
    exact (Nat.mul_eq_zero.mp h).elim id id
  have hd : f-g = (F-G) + C (f.coeff 0 - g.coeff 0) := by
    conv_lhs => rw [affine_repr f, affine_repr g]
    rw [map_sub]; dsimp [F,G]; abel
  rw [hd]
  exact Nat.eq_zero_of_le_zero ((natDegree_add_le ..).trans (by simp [deg]))

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1 OMA.R_oeis_a350520_R1_H2_R1

namespace OMA.A350520.Degree128

set_option maxHeartbeats 650000 in
private lemma binary_monic {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic :=
  (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) p.leadingCoeff |>.resolve_left
    (leadingCoeff_ne_zero.mpr hp)

set_option maxHeartbeats 650000 in
private lemma D_small (j : ℕ) (hj : 1 ≤ j) (h7 : j ≤ 7) :
    ((2^7*j-(2^7-32)*2^(Nat.factorization j 2)) = 128 → j=4) ∧
    (∀ t, (2^7*j-(2^7-32)*2^(Nat.factorization j 2)) = 128*t → j=4 ∧ t=1) ∧
    ((2^7*j-(2^7-32)*2^(Nat.factorization j 2)) ≤ 128 → j=1 ∨ j=2 ∨ j=4) := by
  have test : ∀ t : Fin 8, let j : Nat := t.val; let deg := (2^7*j-(2^7-32)*2^(Nat.factorization j 2)); 0<j →
    ((j=1 ∧ deg=32) ∨
     (j=2 ∧ deg=64) ∨
     (j=3 ∧ deg=288) ∨
     (j=4 ∧ deg=128) ∨
     (j=5 ∧ deg=544) ∨
     (j=6 ∧ deg=576) ∨
     (j=7 ∧ deg=800)) := by decide +kernel
  obtain ⟨hjv,hv⟩ | ⟨hjv,hv⟩ | ⟨hjv,hv⟩ | ⟨hjv,hv⟩ | ⟨hjv,hv⟩ | ⟨hjv,hv⟩ | ⟨hjv,hv⟩ := test ⟨j,by omega⟩ hj
  all_goals
    change (2^7*j-(2^7-32)*2^(Nat.factorization j 2))=_ at hv
    rw [hv]
    change j=_ at hjv
    exact ⟨by omega, fun t ht => by omega, by omega⟩

set_option maxHeartbeats 650000 in
/-- The only possible nonconstant outer polynomials of degree at most seven
in this near-invariance identity have additive support and differ linearly. -/
theorem low_outer_structure {f g U V : (ZMod 2)[X]} {c : ZMod 2}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree = 32)
    (hU : U.natDegree ≤ 7) (hV : V.natDegree ≤ 7)
    (he : U.comp f - V.comp g = U-V+C c) :
    (U.natDegree=0 ∧ V.natDegree=0) ∨
    ((U-V).natDegree=1 ∧ U.coeff 4=1 ∧ V.coeff 4=1 ∧
      (∀ j ∈ U.support, j=0 ∨ j=1 ∨ j=2 ∨ j=4) ∧
      (∀ j ∈ V.support, j=0 ∨ j=1 ∨ j=2 ∨ j=4)) := by
  have hrhs : (U-V+C c).natDegree ≤ 7 := by
    apply natDegree_add_le_of_degree_le
    · exact natDegree_sub_le_of_le hU hV
    · simp
  have huv : U.natDegree = V.natDegree := by
    rcases lt_trichotomy U.natDegree V.natDegree with h | h | h
    · have hh : (U.comp f-V.comp g).natDegree = V.natDegree*128 := by
        apply (natDegree_sub_eq_right_of_natDegree_lt ?_).trans
          (by rw [natDegree_comp,hg.1])
        simp only [natDegree_comp,hf.1,hg.1]
        omega
      rw [he] at hh
      omega
    · exact h
    · have hh : (U.comp f-V.comp g).natDegree = U.natDegree*128 := by
        apply (natDegree_sub_eq_left_of_natDegree_lt ?_).trans
          (by rw [natDegree_comp,hf.1])
        simp only [natDegree_comp,hf.1,hg.1]
        omega
      rw [he] at hh
      omega
  by_cases h0 : U.natDegree=0
  · exact Or.inl ⟨h0,huv ▸ h0⟩
  have hu : 0<U.natDegree := Nat.pos_of_ne_zero h0
  have u0 : U ≠ 0 := by intro h; simp [h] at hu
  have v0 : V ≠ 0 := by intro h; simp [h] at huv; omega
  have hdiff : (U-V).natDegree < U.natDegree :=
    (show IsMonicOfDegree U U.natDegree from ⟨rfl,binary_monic u0⟩).natDegree_sub_lt
      hu.ne' ⟨huv.symm,binary_monic v0⟩
  have rep : U.comp f-U.comp g = (V-U).comp g+(U-V)+C c := by
    rw [sub_comp,add_assoc,←he]
    abel
  have negdeg : (V-U).natDegree = (U-V).natDegree := by
    rw [←natDegree_neg (U-V),neg_sub]
  have vrep : V.comp f-V.comp g = (V-U).comp f+(U-V)+C c := by
    rw [sub_comp,add_assoc,←he]
    abel
  have bigdeg : (U.comp f-U.comp g).natDegree = 128*(U-V).natDegree := by
    by_cases ht0 : (U-V).natDegree=0
    · have small : (U.comp f-U.comp g).natDegree ≤ 0 := by
        rw [rep]
        apply natDegree_add_le_of_degree_le
        · apply natDegree_add_le_of_degree_le
          · simp only [natDegree_comp,hg.1,negdeg,ht0,zero_mul,le_refl]
          · omega
        · simp
      rw [ht0]
      omega
    · rw [rep]
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · rw [natDegree_add_eq_left_of_natDegree_lt]
        · rw [natDegree_comp,hg.1,negdeg,Nat.mul_comm]
        · rw [natDegree_comp,hg.1,negdeg]; omega
      · rw [natDegree_C,natDegree_add_eq_left_of_natDegree_lt]
        · rw [natDegree_comp,hg.1,negdeg]; omega
        · rw [natDegree_comp,hg.1,negdeg]; omega
  obtain ⟨j,hj,hjpos,hjpeak,hmax⟩ := peak_index (k:=7) hf hg hd
    (by decide) (by decide) hu
  have j7 : j≤7 := (le_natDegree_of_mem_supp _ hj).trans hU
  have jt : j=4 ∧ (U-V).natDegree=1 :=
    (D_small j (by omega) j7).2.1 _ (hjpeak.symm.trans bigdeg)
  obtain ⟨rfl,ht⟩ := jt
  have hfour : (2^7*4-(2^7-32)*2^(Nat.factorization 4 2)) = 128 := by
    rw [degree_at_index (s:=2) (u:=0) (by decide) (by decide)]
    norm_num
  have shapeU : ∀ j ∈ U.support, j=0 ∨ j=1 ∨ j=2 ∨ j=4 := by
    intro j hj
    by_cases hz : j=0
    · exact Or.inl hz
    · exact Or.inr ((D_small j (by omega)
        ((le_natDegree_of_mem_supp _ hj).trans hU)).2.2
        (by simpa only [hfour] using hmax j hj (by omega)))
  have udeg : U.natDegree=4 := by
    have hlo := le_natDegree_of_mem_supp _ hj
    have hsh := shapeU _ (natDegree_mem_support_of_nonzero u0)
    omega
  have vdeg : V.natDegree=4 := huv.symm.trans udeg
  have vbound : (V.comp f-V.comp g).natDegree ≤ 128 := by
    rw [vrep]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · simp only [natDegree_comp,hf.1,negdeg,ht,one_mul,le_refl]
      · omega
    · simp
  have hpow (i : ℕ) (hi : 0 < i) : (f^i-g^i).natDegree = (2^7*i-(2^7-32)*2^(Nat.factorization i 2)) :=
    power_difference_degree (k:=7) hf hg hd (by decide) (by decide) hi
  have shapeV : ∀ j ∈ V.support, j=0 ∨ j=1 ∨ j=2 ∨ j=4 := by
    intro j hj
    by_cases hz : j=0
    · exact Or.inl hz
    · have hi := index_le_comp_difference (k:=7) (b:=32)
        (by decide) (by decide) hpow V (by omega : 0 < j) hj
      exact Or.inr ((D_small j (by omega)
        ((le_natDegree_of_mem_supp _ hj).trans hV)).2.2 (hi.trans vbound))
  exact Or.inr ⟨ht,udeg ▸ (binary_monic u0).coeff_natDegree,
    vdeg ▸ (binary_monic v0).coeff_natDegree,shapeU,shapeV⟩

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1
namespace OMA.A350520.Degree128

set_option maxHeartbeats 650000 in
/-- In the next extraction stages even the exceptional outer exponent four
is unavailable. The additive constant error does not change the conclusion. -/
theorem low_outer_degree3_constant {f g U V : (ZMod 2)[X]} {c : ZMod 2}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree = 32)
    (hU : U.natDegree ≤ 3) (hV : V.natDegree ≤ 3)
    (he : U.comp f - V.comp g = U-V+C c) :
    U.natDegree=0 ∧ V.natDegree=0 := by
  rcases low_outer_structure hf hg hd (by omega) (by omega) he with h | h
  · exact h
  · have hn : U.coeff 4 ≠ 0 := h.2.1 ▸ one_ne_zero
    have := le_natDegree_of_ne_zero hn
    omega

set_option maxHeartbeats 650000 in
private lemma binary_frob_coeff (f : (ZMod 2)[X]) (s d : ℕ) :
    (f^(2^s)).coeff d = if 2^s ∣ d then f.coeff (d/(2^s)) else 0 := by
  rw [←map_iterateFrobenius_expand,coeff_map,coeff_expand (by positivity),
    iterateFrobenius_def]
  let a : ZMod 2 := if 2^s ∣ d then f.coeff (d/(2^s)) else 0
  change a^(2^s)=a
  have h : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
  rcases h a with h | h <;> rw [h] <;> simp

set_option maxHeartbeats 650000 in
private lemma four_shape {U : (ZMod 2)[X]}
    (hs : ∀ j ∈ U.support, j=0 ∨ j=1 ∨ j=2 ∨ j=4) :
    U = C (U.coeff 0)+C (U.coeff 1)*X^1+
      C (U.coeff 2)*X^2+C (U.coeff 4)*X^4 := by
  ext j
  by_cases h0 : j=0
  · subst j; simp
  by_cases h1 : j=1
  · subst j; simp
  by_cases h2 : j=2
  · subst j; simp
  by_cases h4 : j=4
  · subst j; simp
  have hj : j ∉ U.support := by intro h; rcases hs j h with h | h | h | h <;> contradiction
  simp [notMem_support_iff.mp hj,coeff_C,coeff_X_pow,coeff_X,h0,h2,h4,Ne.symm h1]

set_option maxHeartbeats 650000 in
private lemma coeff18_small_comp {U f : (ZMod 2)[X]}
    (hs : ∀ j ∈ U.support, j=0 ∨ j=1 ∨ j=2 ∨ j=4)
    (hdf : f.derivative=1) :
    (U.comp f).coeff 18 = U.coeff 1*f.coeff 18 := by
  have h9 : f.coeff 9=0 := by
    have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 8) hdf
    simpa only [coeff_derivative,show 8+1=9 by rfl,coeff_one,
      if_neg (by decide : ¬8=0),show ((8:ℕ):ZMod 2)+1=1 by decide,mul_one] using h
  have h2 : (f^2).coeff 18=0 := by
    change (f^(2^1)).coeff 18=0
    rw [binary_frob_coeff]
    simpa using h9
  have h4 : (f^4).coeff 18=0 := by
    change (f^(2^2)).coeff 18=0
    rw [binary_frob_coeff]
    norm_num
  conv_lhs => lhs; rw [four_shape hs]
  simp only [add_comp,mul_comp,C_comp,pow_comp,X_comp,coeff_add,coeff_C_mul,
    pow_one,h2,h4,mul_zero,add_zero]
  simp

set_option maxHeartbeats 650000 in
/-- The first square-root derivative extraction is also constant: a hypothetical
exceptional fourth outer coefficient reads the forbidden input coefficient 18. -/
theorem low_outer_constant {f g U V : (ZMod 2)[X]} {c : ZMod 2}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree = 32)
    (hU : U.natDegree ≤ 7) (hV : V.natDegree ≤ 7)
    (he : U.comp f - V.comp g = U-V+C c)
    (hdf : f.derivative=1) (hdg : g.derivative=1)
    (hbridgeU : U.coeff 4=f.coeff 18) (hbridgeV : V.coeff 4=g.coeff 18) :
    U.natDegree=0 ∧ V.natDegree=0 := by
  rcases low_outer_structure hf hg hd hU hV he with h | ⟨ht,hu4,hv4,hsU,hsV⟩
  · exact h
  have u180 : U.coeff 18=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have v180 : V.coeff 18=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f181 : f.coeff 18=1 := hbridgeU.symm.trans hu4
  have g181 : g.coeff 18=1 := hbridgeV.symm.trans hv4
  have he18 := congrArg (fun p : (ZMod 2)[X] => p.coeff 18) he
  rw [coeff_sub,coeff18_small_comp hsU hdf,coeff18_small_comp hsV hdg,
    f181,g181,mul_one,mul_one,coeff_add,coeff_sub,u180,v180] at he18
  have hzero : (U-V).coeff 1=0 := by simpa [coeff_sub] using he18
  have hn : U-V ≠ 0 := by intro h; simp [h] at ht
  have hone : (U-V).coeff 1=1 := ht ▸ (binary_monic hn).coeff_natDegree
  exact False.elim (zero_ne_one (hzero.symm.trans hone))

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1
namespace OMA.A350520.Degree128


set_option maxHeartbeats 650000 in
lemma root_coeff (p : (ZMod 2)[X]) (i : ℕ) : (contract 2 p).coeff i=p.coeff (2*i) := by
  rw [coeff_contract (by decide),Nat.mul_comm]

set_option maxHeartbeats 650000 in
lemma binary_sq (a : ZMod 2) : a^2=a := by
  rcases (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) a with h | h <;> rw [h] <;> simp

set_option maxHeartbeats 650000 in
lemma second_derivative (p : (ZMod 2)[X]) : p.derivative.derivative=0 := by
  change derivative^[2] p=0
  rw [iterate_derivative_eq_factorial_smul_sum]
  change 2 • _ = (0 : (ZMod 2)[X])
  rw [two_nsmul,CharTwo.add_self_eq_zero]

set_option maxHeartbeats 650000 in
lemma root_sq {p : (ZMod 2)[X]} (h : p.derivative=0) : (contract 2 p)^2=p := by
  rw [←expand_as_square,expand_contract 2 h (by decide)]

set_option maxHeartbeats 650000 in
lemma root_derivative_sq (p : (ZMod 2)[X]) : (contract 2 p.derivative)^2=p.derivative :=
  root_sq (second_derivative p)

set_option maxHeartbeats 650000 in
lemma root_derivative_coeff (p : (ZMod 2)[X]) (i : ℕ) :
    (contract 2 p.derivative).coeff i=p.coeff (2*i+1) := by
  rw [root_coeff,coeff_derivative]
  have hc : ((2*i:ℕ):ZMod 2)+1=1 := by
    rw [Nat.cast_mul,show ((2:ℕ):ZMod 2)=0 by decide,zero_mul,zero_add]
  rw [hc,mul_one]

set_option maxHeartbeats 650000 in
lemma root_decomposition {p : (ZMod 2)[X]} {a : ZMod 2}
    (h : p.derivative=C a) : p=C a*X+(contract 2 p)^2 := by
  have hd : (p-C a*X).derivative=0 := by simp [h]
  have hr : contract 2 (p-C a*X)=contract 2 p := by
    ext i
    rw [root_coeff,root_coeff,coeff_sub,coeff_C_mul,coeff_X]
    simp [show ¬1=2*i by omega]
  have hs := root_sq hd
  rw [hr] at hs
  rw [hs]
  ring

set_option maxHeartbeats 650000 in
lemma derivative_of_root_constant {p : (ZMod 2)[X]}
    (h : (contract 2 p.derivative).natDegree=0) : p.derivative=C (p.coeff 1) := by
  have hc := eq_C_of_natDegree_eq_zero h
  rw [root_derivative_coeff] at hc
  simpa only [zero_mul,zero_add,←C_pow,binary_sq] using
    (root_derivative_sq p).symm.trans (congrArg (fun q : (ZMod 2)[X] => q^2) hc)

set_option maxHeartbeats 650000 in
/-- Differentiation followed by the unique binary square root transports the
functional identity and preserves its constant error. -/
lemma derivative_extraction {f g p q H : (ZMod 2)[X]} {c : ZMod 2}
    (hdf : f.derivative=1) (hdg : g.derivative=1)
    (he : p.comp f-q.comp g=p-q+H) (hH : H.derivative=C c) :
    (contract 2 p.derivative).comp f-(contract 2 q.derivative).comp g =
      contract 2 p.derivative-contract 2 q.derivative+C c := by
  have he' := congrArg derivative he
  simp only [derivative_sub,derivative_add,derivative_comp,hdf,hdg,one_mul,hH] at he'
  apply square_inj
  rw [show ((contract 2 p.derivative).comp f-(contract 2 q.derivative).comp g)^2 =
      ((contract 2 p.derivative).comp f)^2-((contract 2 q.derivative).comp g)^2 from
      sub_pow_char_pow (p:=2) _ _ 1,
    show (contract 2 p.derivative-contract 2 q.derivative+C c)^2 =
      (contract 2 p.derivative-contract 2 q.derivative)^2+(C c)^2 from add_pow_char_pow _ _ 2 1,
    show (contract 2 p.derivative-contract 2 q.derivative)^2 =
      (contract 2 p.derivative)^2-(contract 2 q.derivative)^2 from sub_pow_char_pow (p:=2) _ _ 1,
    ←pow_comp,←pow_comp,root_derivative_sq,root_derivative_sq,←C_pow,binary_sq]
  exact he'

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1
namespace OMA.A350520.Degree128

set_option maxHeartbeats 650000 in
lemma square_sub (p q : (ZMod 2)[X]) : (p-q)^2=p^2-q^2 :=
  sub_pow_char_pow (p:=2) p q 1

set_option maxHeartbeats 650000 in
lemma square_add (p q : (ZMod 2)[X]) : (p+q)^2=p^2+q^2 :=
  add_pow_char_pow p q 2 1

set_option maxHeartbeats 650000 in
lemma square_scalar (a : ZMod 2) (p : (ZMod 2)[X]) : (C a*p)^2=C a*p^2 := by
  rw [mul_pow,←C_pow,binary_sq]

set_option maxHeartbeats 650000 in
lemma root_collision_identity {f g P Q : (ZMod 2)[X]}
    (hf : f=X+P^2) (hg : g=X+Q^2) (he : f.comp f=g.comp g) :
    P.comp f-Q.comp g=P-Q := by
  have hff : f.comp f=f+(P.comp f)^2 := by
    conv_lhs => lhs; rw [hf]
    simp only [add_comp,X_comp,pow_comp]
  have hgg : g.comp g=g+(Q.comp g)^2 := by
    conv_lhs => lhs; rw [hg]
    simp only [add_comp,X_comp,pow_comp]
  have hsq : (P.comp f)^2-(Q.comp g)^2=-(P^2-Q^2) := by
    rw [hff,hgg] at he
    linear_combination he-hf+hg
  apply square_inj
  rw [square_sub,square_sub,hsq,CharTwo.neg_eq]

set_option maxHeartbeats 650000 in
lemma descent_one {f g P Q R S : (ZMod 2)[X]} {a b : ZMod 2}
    (hf : f=X+P^2) (hg : g=X+Q^2)
    (hP : P=C a*X+R^2) (hQ : Q=C b*X+S^2)
    (he : P.comp f-Q.comp g=P-Q) :
    R.comp f-S.comp g=R-S-C a*P+C b*Q := by
  have hp : P.comp f=C a*f+(R.comp f)^2 := by
    rw [hP,add_comp,mul_comp,C_comp,X_comp,pow_comp]
  have hq : Q.comp g=C b*g+(S.comp g)^2 := by
    rw [hQ,add_comp,mul_comp,C_comp,X_comp,pow_comp]
  have hs : (R.comp f)^2-(S.comp g)^2=R^2-S^2-C a*P^2+C b*Q^2 := by
    rw [hp,hq] at he
    linear_combination he-C a*hf+C b*hg+hP-hQ
  apply square_inj
  rw [square_sub,square_add,square_sub,square_sub,square_scalar,square_scalar,hs]

set_option maxHeartbeats 650000 in
lemma descent_two {f g P Q R S T W : (ZMod 2)[X]} {a b r s : ZMod 2}
    (hf : f=X+P^2) (hg : g=X+Q^2)
    (hP : P=C a*X+R^2) (hQ : Q=C b*X+S^2)
    (hR : R=C r*X+T^2) (hS : S=C s*X+W^2) (hab : a=b)
    (he : R.comp f-S.comp g=R-S-C a*P+C b*Q) :
    T.comp f-W.comp g=T-W-C r*P+C s*Q-C a*R+C b*S := by
  have hr : R.comp f=C r*f+(T.comp f)^2 := by
    rw [hR,add_comp,mul_comp,C_comp,X_comp,pow_comp]
  have hs : S.comp g=C s*g+(W.comp g)^2 := by
    rw [hS,add_comp,mul_comp,C_comp,X_comp,pow_comp]
  have hsq : (T.comp f)^2-(W.comp g)^2=
      T^2-W^2-C r*P^2+C s*Q^2-C a*R^2+C b*S^2 := by
    rw [hr,hs] at he
    have hc : C a=C b := congrArg C hab
    linear_combination he-C r*hf+C s*hg+hR-hS-C a*hP+C b*hQ-
      (C a+C b)*X*hc
  apply square_inj
  simp only [square_sub,square_add,square_scalar]
  exact hsq

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1
namespace OMA.A350520.Degree128

set_option maxHeartbeats 650000 in
lemma roots_coeff (f : (ZMod 2)[X]) (n i : ℕ) :
    (((contract 2)^[n]) f).coeff i=f.coeff (2^n*i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',root_coeff,ih]
    congr 1
    rw [pow_succ]
    ring

set_option maxHeartbeats 650000 in
lemma roots_derivative_coeff (f : (ZMod 2)[X]) (n i : ℕ) :
    (contract 2 (((contract 2)^[n]) f).derivative).coeff i=f.coeff (2^n*(2*i+1)) := by
  rw [root_derivative_coeff,roots_coeff]

set_option maxHeartbeats 650000 in
lemma roots_derivative_bound {f : (ZMod 2)[X]} (ht : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0)) {n B : ℕ}
    (hidx : ∀ i : ℕ, B < i → 32 < 2^n*(2*i+1) ∧
      2^n*(2*i+1)≠64 ∧ 2^n*(2*i+1)≠128) :
    (contract 2 (((contract 2)^[n]) f).derivative).natDegree ≤ B := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [roots_derivative_coeff]
  exact ht _ (hidx i hi).1 (hidx i hi).2.1 (hidx i hi).2.2

set_option maxHeartbeats 650000 in
lemma first_bound {f : (ZMod 2)[X]} (ht : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0)) :
    (contract 2 (contract 2 f).derivative).natDegree ≤ 7 := by
  apply roots_derivative_bound (n:=1) ht
  intro i hi
  norm_num
  omega

set_option maxHeartbeats 650000 in
lemma second_bound {f : (ZMod 2)[X]} (ht : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0)) :
    (contract 2 (contract 2 (contract 2 f)).derivative).natDegree ≤ 3 := by
  apply roots_derivative_bound (n:=2) ht
  intro i hi
  norm_num
  omega

set_option maxHeartbeats 650000 in
lemma third_bound {f : (ZMod 2)[X]} (ht : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0)) :
    (contract 2 (contract 2 (contract 2 (contract 2 f))).derivative).natDegree ≤ 1 := by
  apply roots_derivative_bound (n:=3) ht
  intro i hi
  norm_num
  omega

set_option maxHeartbeats 650000 in
lemma first_derivatives {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree=32) (htf : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0)) (htg : (∀ j : ℕ, 32<j → j≠64 → j≠128 → g.coeff j=0))
    (hdf : f.derivative=1) (hdg : g.derivative=1) (he : f.comp f=g.comp g) :
    (contract 2 f).derivative=C (f.coeff 2) ∧ (contract 2 g).derivative=C (g.coeff 2) := by
  have hfrep : f=X+(contract 2 f)^2 := by
    simpa using root_decomposition (a:=1) (by simpa using hdf)
  have hgrep : g=X+(contract 2 g)^2 := by
    simpa using root_decomposition (a:=1) (by simpa using hdg)
  have hex := root_collision_identity hfrep hgrep he
  have hdex := derivative_extraction hdf hdg (H:=0)
    (by simpa using hex) (c:=0) (by simp)
  have hbu : (contract 2 (contract 2 f).derivative).coeff 4=f.coeff 18 := by
    rw [root_derivative_coeff,root_coeff]
  have hbv : (contract 2 (contract 2 g).derivative).coeff 4=g.coeff 18 := by
    rw [root_derivative_coeff,root_coeff]
  obtain ⟨hu,hv⟩ := low_outer_constant hf hg hd (first_bound htf) (first_bound htg)
    hdex hdf hdg hbu hbv
  exact ⟨by simpa only [root_coeff] using derivative_of_root_constant hu,
    by simpa only [root_coeff] using derivative_of_root_constant hv⟩

set_option maxHeartbeats 650000 in
lemma constant_identity_error {f g U V : (ZMod 2)[X]} {c : ZMod 2}
    (hU : U.natDegree=0) (hV : V.natDegree=0)
    (he : U.comp f-V.comp g=U-V+C c) : c=0 := by
  rw [eq_C_of_natDegree_eq_zero hU,eq_C_of_natDegree_eq_zero hV,C_comp,C_comp] at he
  have hc : C c=(0 : (ZMod 2)[X]) := by linear_combination -he
  simpa using congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hc

set_option maxHeartbeats 2400000 in
/-- Three square-root/derivative descents remove all nonlinear slots below 32. -/
theorem tower_of_constants {f g : (ZMod 2)[X]}
    (htf : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0)) (htg : (∀ j : ℕ, 32<j → j≠64 → j≠128 → g.coeff j=0))
    (hdf : f.derivative=1) (hdg : g.derivative=1) (he : f.comp f=g.comp g)
    (h1 : (contract 2 f).derivative=C (f.coeff 2) ∧ (contract 2 g).derivative=C (g.coeff 2))
    (h3 : ∀ {U V : (ZMod 2)[X]} {c : ZMod 2}, U.natDegree≤3 → V.natDegree≤3 →
      U.comp f-V.comp g=U-V+C c → U.natDegree=0 ∧ V.natDegree=0) :
    (∀ n ∈ ([1,2,3] : List ℕ), (((contract 2)^[n]) f).derivative=C (f.coeff (2^n))) ∧
    (∀ n ∈ ([1,2,3] : List ℕ), (((contract 2)^[n]) g).derivative=C (g.coeff (2^n))) := by
  generalize hρ : (contract 2 : (ZMod 2)[X] → (ZMod 2)[X])=ρ at *
  have root_coeffAux := @root_coeff
  have root_decompositionAux := @root_decomposition
  have second_boundAux := @second_bound
  have third_boundAux := @third_bound
  have derivative_extractionAux := @derivative_extraction
  have derivative_of_root_constantAux := @derivative_of_root_constant
  simp only [hρ] at root_coeffAux root_decompositionAux second_boundAux third_boundAux derivative_extractionAux derivative_of_root_constantAux
  let P := ρ f
  let Q := ρ g
  let R := ρ P
  let S := ρ Q
  let T := ρ R
  let W := ρ S
  let a := f.coeff 2
  let b := g.coeff 2
  let r := f.coeff 4
  let s := g.coeff 4
  obtain ⟨hPd,hQd⟩ := h1
  change P.derivative=C a at hPd
  change Q.derivative=C b at hQd
  have hfrep : f=X+P^2 := by simpa using root_decompositionAux (a:=1) (by simpa using hdf)
  have hgrep : g=X+Q^2 := by simpa using root_decompositionAux (a:=1) (by simpa using hdg)
  have hPrep : P=C a*X+R^2 := root_decompositionAux hPd
  have hQrep : Q=C b*X+S^2 := root_decompositionAux hQd
  have hex1 := root_collision_identity hfrep hgrep he
  have hex2 := descent_one hfrep hgrep hPrep hQrep hex1
  have hH2 : (-C a*P+C b*Q).derivative=C (b-a) := by
    simp only [derivative_add,derivative_C_mul,hPd,hQd,
      ←C_mul,←C_neg,←C_add]
    congr 1
    have hfield : ∀ a b : ZMod 2, -a*a+b*b=b-a := by decide
    exact hfield a b
  have hex2' := derivative_extractionAux (p:=R) (q:=S) hdf hdg (H:= -C a*P+C b*Q)
    (by simpa only [sub_eq_add_neg,neg_mul,add_assoc] using hex2) hH2
  obtain ⟨hu2,hv2⟩ := h3 (U:=ρ R.derivative) (V:=ρ S.derivative)
    (second_boundAux htf) (second_boundAux htg) hex2'
  have hab : a=b := (sub_eq_zero.mp (constant_identity_error hu2 hv2 hex2')).symm
  have hRd : R.derivative=C r := by
    simpa only [R,P,r,root_coeffAux] using derivative_of_root_constantAux hu2
  have hSd : S.derivative=C s := by
    simpa only [S,Q,s,root_coeffAux] using derivative_of_root_constantAux hv2
  have hRrep : R=C r*X+T^2 := root_decompositionAux hRd
  have hSrep : S=C s*X+W^2 := root_decompositionAux hSd
  have hex3 := descent_two hfrep hgrep hPrep hQrep hRrep hSrep hab hex2
  have hH3 : (-C r*P+C s*Q-C a*R+C b*S).derivative=C (0:ZMod 2) := by
    simp only [derivative_add,derivative_sub,derivative_C_mul,
      hPd,hQd,hRd,hSd,←C_mul,←C_neg,←C_add,←C_sub]
    congr 1
    have hfield : ∀ a b r s : ZMod 2, -r*a+s*b-a*r+b*s=0 := by decide
    exact hfield a b r s
  have hex3' := derivative_extractionAux (p:=T) (q:=W) hdf hdg (H:= -C r*P+C s*Q-C a*R+C b*S)
    (by simpa only [sub_eq_add_neg,neg_mul,add_assoc] using hex3) hH3
  have hu3b : (ρ T.derivative).natDegree ≤ 3 :=
    (third_boundAux htf).trans (by decide : 1≤3)
  have hv3b : (ρ W.derivative).natDegree ≤ 3 :=
    (third_boundAux htg).trans (by decide : 1≤3)
  obtain ⟨hu3,hv3⟩ := h3 (U:=ρ T.derivative) (V:=ρ W.derivative) hu3b hv3b hex3'
  have hTd : T.derivative=C (f.coeff 8) := by
    simpa only [T,R,P,root_coeffAux] using derivative_of_root_constantAux hu3
  have hWd : W.derivative=C (g.coeff 8) := by
    simpa only [W,S,Q,root_coeffAux] using derivative_of_root_constantAux hv3
  constructor
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact hPd
    · exact hRd
    · exact hTd
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact hQd
    · exact hSd
    · exact hWd

set_option maxHeartbeats 650000 in
theorem derivative_tower {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree=32) (htf : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0)) (htg : (∀ j : ℕ, 32<j → j≠64 → j≠128 → g.coeff j=0))
    (hdf : f.derivative=1) (hdg : g.derivative=1) (he : f.comp f=g.comp g) :
    (∀ n ∈ ([1,2,3] : List ℕ), (((contract 2)^[n]) f).derivative=C (f.coeff (2^n))) ∧
    (∀ n ∈ ([1,2,3] : List ℕ), (((contract 2)^[n]) g).derivative=C (g.coeff (2^n))) := by
  apply tower_of_constants htf htg hdf hdg he (first_derivatives hf hg hd htf htg hdf hdg he)
  intro U V c hu hv hx
  exact low_outer_degree3_constant hf hg hd hu hv hx

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1
namespace OMA.A350520.Degree128

set_option maxHeartbeats 650000 in
/-- Constancy of the first three extracted derivatives eliminates every
nonlinear index at most 32; above that only the two additive slots remain. -/
lemma affine_of_derivative_tower {f : (ZMod 2)[X]} (ht : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0))
    (hdf : f.derivative=1)
    (hd : ∀ n ∈ ([1,2,3] : List ℕ), (((contract 2)^[n]) f).derivative=C (f.coeff (2^n))) :
    ∀ j ∈ f.support, 0 < j → ∃ n : ℕ, j=2^n := by
  intro j hj hjpos
  have hjnz := mem_support_iff.mp hj
  by_cases j64 : j=64
  · exact ⟨6,j64⟩
  by_cases j128 : j=128
  · exact ⟨7,j128⟩
  have j32 : j≤32 := by
    by_contra! h
    exact hjnz (ht j h j64 j128)
  obtain ⟨n,m,⟨i,hi⟩,hjm⟩ := Nat.exists_eq_two_pow_mul_odd hjpos.ne'
  have hjform : j=2^n*(2*i+1) := by
    rw [hjm,hi]
  by_cases hi0 : i=0
  · exact ⟨n,by simpa [hi0] using hjform⟩
  have hn3 : n≤3 := by
    by_contra! hn
    have hp := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤n by omega)
    have hm := Nat.mul_le_mul_left (2^n) (show 3≤2*i+1 by omega)
    norm_num at hp
    omega
  obtain ⟨a,ha⟩ : ∃ a : ZMod 2, (((contract 2)^[n]) f).derivative=C a := by
    by_cases hn0 : n=0
    · subst n
      exact ⟨1,by simpa only [Function.iterate_zero_apply,C_1] using hdf⟩
    · refine ⟨f.coeff (2^n),hd n ?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  have hz : (contract 2 (((contract 2)^[n]) f).derivative).coeff i=0 := by
    rw [ha,contract_C,coeff_C,if_neg hi0]
  rw [roots_derivative_coeff,←hjform] at hz
  exact False.elim (hjnz hz)

set_option maxHeartbeats 650000 in
/-- The sparse degree-128 collision branch with difference degree 32 is empty.
This proof uses square-root derivatives and exact degree comparisons only. -/
theorem exclude_low32 {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree=32) (htf : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0)) (htg : (∀ j : ℕ, 32<j → j≠64 → j≠128 → g.coeff j=0))
    (hdf : f.derivative=1) (hdg : g.derivative=1) (he : f.comp f=g.comp g) : False := by
  obtain ⟨hft,hgt⟩ := derivative_tower hf hg hd htf htg hdf hdg he
  have ha := OMA.A350520.Degree128.affine_additive_rigidity
    (affine_of_derivative_tower htf hdf hft)
    (affine_of_derivative_tower htg hdg hgt) he
  omega

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1 OMA.R_oeis_a350520_R1_H2_R1
namespace OMA.A350520.Degree128

set_option maxHeartbeats 650000 in
/-- The exact collision-degree bound leaves no nonadditive support above 32. -/
theorem low_tail_of_collision {b : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree=b) (hb : 0 < b) (hb32 : b≤32)
    (he : f.comp f=g.comp g) : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0) := by
  intro j hj32 hj64 hj128
  by_contra hj0
  have hj := mem_support_iff.mpr hj0
  have hjdeg : j≤128 := hf.1 ▸ le_natDegree_of_mem_supp _ hj
  have hbn : b<2^7 := by norm_num; omega
  have hpow (i : ℕ) (hi : 0 < i) : (f^i-g^i).natDegree=(2^7*i-(2^7-b)*2^(Nat.factorization i 2)) :=
    power_difference_degree (k:=7) hf hg hd hb hbn hi
  have hD : (2^7*j-(2^7-b)*2^(Nat.factorization j 2))≤128*b := by
    have h := index_le_comp_difference hb hbn hpow f (by omega : 0 < j) hj
    rw [he,←sub_comp,natDegree_comp,hg.1,←natDegree_neg (g-f),neg_sub,hd] at h
    simpa only [Nat.mul_comm] using h
  obtain ⟨s,m,⟨u,hu⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : j≠0)
  rw [hu] at hs
  have hs7 : s≤7 := by
    have hp : 2^s≤j := by
      have hh := Nat.mul_le_mul_left (2^s) (show 1≤2*u+1 by omega)
      simpa only [mul_one,←hs] using hh
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.le 8 s from h)
    norm_num at hh
    omega
  rw [degree_at_index (s:=s) (u:=u) (by norm_num; omega) hs] at hD
  interval_cases s <;> norm_num at hs hD <;> omega

set_option maxHeartbeats 650000 in
theorem low_tails_of_collision {b : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree=b) (hb : 0 < b) (hb32 : b≤32)
    (he : f.comp f=g.comp g) : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0) ∧ (∀ j : ℕ, 32<j → j≠64 → j≠128 → g.coeff j=0) := by
  have hgd : (g-f).natDegree=b := by rw [←natDegree_neg (g-f),neg_sub]; exact hd
  exact ⟨low_tail_of_collision hf hg hd hb hb32 he,
    low_tail_of_collision hg hf hgd hb hb32 he.symm⟩

set_option maxHeartbeats 650000 in
/-- No separable degree-128 collision has difference degree exactly 32. -/
theorem exclude_difference32 {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree=32) (hdf : f.derivative≠0)
    (he : f.comp f=g.comp g) : False := by
  obtain ⟨htf,htg⟩ := low_tails_of_collision hf hg hd (by decide) (by decide) he
  obtain ⟨hfd,hgd⟩ := small_derivative_one (k:=7) hf hg hd
    (by decide) (by decide) hdf he
  exact exclude_low32 hf hg hd htf htg hfd hgd he

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1 OMA.R_oeis_a350520_R1_H2_R1
namespace OMA.A350520.Degree128

set_option maxHeartbeats 650000 in
private lemma D_no128 {b j t : ℕ} (hb : 0 < b) (hb16 : b ≤ 16)
    (hj : 1 ≤ j) (hj7 : j ≤ 7) (he : (2^7*j-(2^7-b)*2^(Nat.factorization j 2))=128*t) : False := by
  have h1 : (2^7*1-(2^7-b)*2^(Nat.factorization 1 2)) = b := by
    rw [degree_at_index (s:=0) (u:=0) (by norm_num; omega) (by decide)]
    ring
  have h2 : (2^7*2-(2^7-b)*2^(Nat.factorization 2 2)) = 2*b := by
    rw [degree_at_index (s:=1) (u:=0) (by norm_num; omega) (by decide)]
    ring
  have h3 : (2^7*3-(2^7-b)*2^(Nat.factorization 3 2)) = 256+b := by
    rw [degree_at_index (s:=0) (u:=1) (by norm_num; omega) (by decide)]
    ring
  have h4 : (2^7*4-(2^7-b)*2^(Nat.factorization 4 2)) = 4*b := by
    rw [degree_at_index (s:=2) (u:=0) (by norm_num; omega) (by decide)]
    ring
  have h5 : (2^7*5-(2^7-b)*2^(Nat.factorization 5 2)) = 512+b := by
    rw [degree_at_index (s:=0) (u:=2) (by norm_num; omega) (by decide)]
    ring
  have h6 : (2^7*6-(2^7-b)*2^(Nat.factorization 6 2)) = 512+2*b := by
    rw [degree_at_index (s:=1) (u:=1) (by norm_num; omega) (by decide)]
    ring
  have h7 : (2^7*7-(2^7-b)*2^(Nat.factorization 7 2)) = 768+b := by
    rw [degree_at_index (s:=0) (u:=3) (by norm_num; omega) (by decide)]
    ring
  interval_cases j <;> simp only [h1,h2,h3,h4,h5,h6,h7] at he <;> omega

set_option maxHeartbeats 650000 in
/-- For positive difference degree at most 16, no positive outer index at most
seven can supply the degree of a composed positive difference. -/
theorem small_outer_constant {f g U V : (ZMod 2)[X]} {c : ZMod 2} {b : ℕ}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree=b) (hb : 0 < b) (hb16 : b≤16)
    (hU : U.natDegree≤7) (hV : V.natDegree≤7)
    (he : U.comp f-V.comp g=U-V+C c) :
    U.natDegree=0 ∧ V.natDegree=0 := by
  have hrhs : (U-V+C c).natDegree ≤ 7 := by
    apply natDegree_add_le_of_degree_le
    · exact natDegree_sub_le_of_le hU hV
    · simp
  have huv : U.natDegree = V.natDegree := by
    rcases lt_trichotomy U.natDegree V.natDegree with h | h | h
    · have hh : (U.comp f-V.comp g).natDegree = V.natDegree*128 := by
        apply (natDegree_sub_eq_right_of_natDegree_lt ?_).trans
          (by rw [natDegree_comp,hg.1])
        simp only [natDegree_comp,hf.1,hg.1]
        omega
      rw [he] at hh
      omega
    · exact h
    · have hh : (U.comp f-V.comp g).natDegree = U.natDegree*128 := by
        apply (natDegree_sub_eq_left_of_natDegree_lt ?_).trans
          (by rw [natDegree_comp,hf.1])
        simp only [natDegree_comp,hf.1,hg.1]
        omega
      rw [he] at hh
      omega
  by_cases h0 : U.natDegree=0
  · exact ⟨h0,huv ▸ h0⟩
  have hu : 0<U.natDegree := Nat.pos_of_ne_zero h0
  have rep : U.comp f-U.comp g = (V-U).comp g+(U-V)+C c := by
    rw [sub_comp,add_assoc,←he]
    abel
  have negdeg : (V-U).natDegree = (U-V).natDegree := by
    rw [←natDegree_neg (U-V),neg_sub]
  have bigdeg : (U.comp f-U.comp g).natDegree = 128*(U-V).natDegree := by
    by_cases ht0 : (U-V).natDegree=0
    · have small : (U.comp f-U.comp g).natDegree ≤ 0 := by
        rw [rep]
        apply natDegree_add_le_of_degree_le
        · apply natDegree_add_le_of_degree_le
          · simp only [natDegree_comp,hg.1,negdeg,ht0,zero_mul,le_refl]
          · omega
        · simp
      rw [ht0]
      omega
    · rw [rep]
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · rw [natDegree_add_eq_left_of_natDegree_lt]
        · rw [natDegree_comp,hg.1,negdeg,Nat.mul_comm]
        · rw [natDegree_comp,hg.1,negdeg]; omega
      · rw [natDegree_C,natDegree_add_eq_left_of_natDegree_lt]
        · rw [natDegree_comp,hg.1,negdeg]; omega
        · rw [natDegree_comp,hg.1,negdeg]; omega
  obtain ⟨j,hj,hjpos,hjpeak,hmax⟩ := peak_index (k:=7) hf hg hd
    hb (by norm_num; omega) hu
  have j7 : j≤7 := (le_natDegree_of_mem_supp _ hj).trans hU
  exact False.elim (D_no128 hb hb16 (by omega) j7 (hjpeak.symm.trans bigdeg))

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1 OMA.R_oeis_a350520_R1_H2_R1
namespace OMA.A350520.Degree128

set_option maxHeartbeats 650000 in
lemma small_first_derivatives {w : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree=w) (hb : 0 < w) (hb16 : w≤16) (htf : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0)) (htg : (∀ j : ℕ, 32<j → j≠64 → j≠128 → g.coeff j=0))
    (hdf : f.derivative=1) (hdg : g.derivative=1) (he : f.comp f=g.comp g) :
    (contract 2 f).derivative=C (f.coeff 2) ∧ (contract 2 g).derivative=C (g.coeff 2) := by
  have hfrep : f=X+(contract 2 f)^2 := by
    simpa using root_decomposition (a:=1) (by simpa using hdf)
  have hgrep : g=X+(contract 2 g)^2 := by
    simpa using root_decomposition (a:=1) (by simpa using hdg)
  have hex := root_collision_identity hfrep hgrep he
  have hdex := derivative_extraction hdf hdg (H:=0)
    (by simpa using hex) (c:=0) (by simp)
  obtain ⟨hu,hv⟩ := small_outer_constant hf hg hd hb hb16
    (first_bound htf) (first_bound htg) hdex
  exact ⟨by simpa only [root_coeff] using derivative_of_root_constant hu,
    by simpa only [root_coeff] using derivative_of_root_constant hv⟩

set_option maxHeartbeats 2400000 in
/-- Three square-root/derivative descents remove all nonlinear slots below 32. -/
theorem small_derivative_tower {w : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree=w) (hb : 0 < w) (hb16 : w≤16) (htf : (∀ j : ℕ, 32<j → j≠64 → j≠128 → f.coeff j=0)) (htg : (∀ j : ℕ, 32<j → j≠64 → j≠128 → g.coeff j=0))
    (hdf : f.derivative=1) (hdg : g.derivative=1) (he : f.comp f=g.comp g) :
    (∀ n ∈ ([1,2,3] : List ℕ), (((contract 2)^[n]) f).derivative=C (f.coeff (2^n))) ∧
    (∀ n ∈ ([1,2,3] : List ℕ), (((contract 2)^[n]) g).derivative=C (g.coeff (2^n))) := by
  apply tower_of_constants htf htg hdf hdg he (small_first_derivatives hf hg hd hb hb16 htf htg hdf hdg he)
  intro U V c hu hv hx
  exact small_outer_constant hf hg hd hb hb16 (by omega) (by omega) hx

set_option maxHeartbeats 650000 in
/-- All positive difference degrees at most 16 are excluded analytically. -/
theorem exclude_difference_le16 {f g : (ZMod 2)[X]} {w : ℕ}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hd : (f-g).natDegree=w) (hw : 0 < w) (hw16 : w≤16)
    (hdf : f.derivative≠0) (he : f.comp f=g.comp g) : False := by
  obtain ⟨htf,htg⟩ := low_tails_of_collision hf hg hd hw (by omega) he
  obtain ⟨hfd,hgd⟩ := small_derivative_one (k:=7) hf hg hd hw (by norm_num; omega) hdf he
  obtain ⟨hft,hgt⟩ := small_derivative_tower hf hg hd hw hw16 htf htg hfd hgd he
  have hz := OMA.A350520.Degree128.affine_additive_rigidity
    (affine_of_derivative_tower htf hfd hft)
    (affine_of_derivative_tower htg hgd hgt) he
  omega

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1 OMA.R_oeis_a350520_R1_H2_R1

namespace OMA.A350520.Degree128

/- The square-tail argument extends the degree-64 high-coefficient lemma. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma high_odd {f : (ZMod 2)[X]} (hf : f.natDegree = 128)
    {l : ℕ} (h : (f-X^128).natDegree ≤ l) {t d : ℕ}
    (ht : 0<t) (hd : 2*l < 128+d) :
    (f^(2*t+1)).coeff (256*t+d) = f.coeff d := by
  let q := f^t - (X^128)^t
  have hx : (X^128 : (ZMod 2)[X]).natDegree = 128 := by simp
  have hq : q.natDegree ≤ 128*(t-1)+l := (powerSubBound hf hx t).trans (by omega)
  have hqt : (q^2*f).natDegree < 256*t+d := by
    apply lt_of_le_of_lt (natDegree_mul_le ..)
    rw [natDegree_pow,hf]
    omega
  have small : (q^2*f).coeff (256*t+d)=0 := coeff_eq_zero_of_natDegree_lt hqt
  have sum : (X^128)^t+q=f^t := by dsimp [q]; ring
  have rep : f^(2*t+1) = X^(256*t)*f + q^2*f := by
    rw [pow_succ,Nat.mul_comm 2 t,pow_mul,←sum,
      show ((X^128)^t+q)^2 = ((X^128)^t)^2+q^2 from add_pow_char_pow _ _ 2 1]
    rw [add_mul,←pow_mul,←pow_mul]
    ring_nf
  rw [rep,coeff_add,small,add_zero,coeff_X_pow_mul',if_pos (by omega)]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma frobCoeff (f : (ZMod 2)[X]) (s d : ℕ) :
    (f^(2^s)).coeff d = if 2^s ∣ d then f.coeff (d / (2^s)) else 0 := by
  rw [← map_iterateFrobenius_expand, coeff_map, coeff_expand (by positivity),
    iterateFrobenius_def]
  let a : ZMod 2 := if 2^s ∣ d then f.coeff (d/(2^s)) else 0
  change a^(2^s)=a
  have h : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
  rcases h a with he | he <;> rw [he] <;> simp

/- The first coefficient of a squared odd power below its leading term,
isolated from all other outer exponents in a self-composition. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem high_readout {f : (ZMod 2)[X]} {b l : ℕ}
    (hf : f.natDegree = 128) (htail : (f-X^128).natDegree ≤ l)
    (hbmod : b % 4 = 2) (hblo : 64 < b) (hbhi : b < 128)
    (hgap : 2*l < 128+b)
    (hsupp : ∀ j ∈ f.support, b < j → 8 ∣ j) :
    (f.comp f).coeff (128*b - 2*(128-b)) = f.coeff b := by
  let M := 128*b - 2*(128-b)
  have hM : M = 2*(256*(b/4)+b) := by dsimp [M]; omega
  have hM8 : ¬ 8 ∣ M := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [M]
    omega
  have hp : (f^b).coeff M = f.coeff b := by
    have he : b = (2*(b/4)+1)*2 := by omega
    conv_lhs => rw [he, pow_mul]
    change ((f^(2*(b/4)+1))^(2^1)).coeff M = _
    rw [frobCoeff, if_pos (by rw [hM]; exact dvd_mul_right 2 _)]
    change (f^(2*(b/4)+1)).coeff (M/2) = f.coeff b
    rw [show M/2 = 256*(b/4)+b by omega]
    exact high_odd hf htail (by omega) hgap
  have hz : ∀ j ∈ f.support, j ≠ b → (f^j).coeff M = 0 := by
    intro j hj hne
    rcases lt_or_gt_of_ne hne with hjb | hbj
    · apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_pow,hf]
      dsimp [M]
      omega
    · obtain ⟨k, hk⟩ := hsupp j hj hbj
      rw [hk, Nat.mul_comm 8 k, pow_mul]
      change ((f^k)^(2^3)).coeff M = 0
      rw [frobCoeff]
      simp only [show 2^3 = 8 by decide, if_neg hM8]
  change (f.comp f).coeff M = _
  rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_C_mul]
  rw [Finset.sum_eq_single b]
  · rw [hp]
    have hbit : f.coeff b = 0 ∨ f.coeff b = 1 := by
      have h : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
      exact h _
    rcases hbit with h | h <;> rw [h] <;> simp
  · intro j hj hne
    rw [hz j hj hne, mul_zero]
  · intro hb
    have hc : f.coeff b = 0 := by simpa only [mem_support_iff, not_not] using hb
    rw [hc, zero_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem coeff9364 {f : (ZMod 2)[X]} (hf : f.natDegree = 128)
    (htail : (f-X^128).natDegree ≤ 80)
    (hsupp : ∀ j ∈ f.support, 74 < j → 8 ∣ j) :
    (f.comp f).coeff 9364 = f.coeff 74 :=
  high_readout hf htail (by decide) (by decide) (by decide) (by decide) hsupp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem coeff10924_tail88 {f : (ZMod 2)[X]} (hf : f.natDegree = 128)
    (htail : (f-X^128).natDegree ≤ 88)
    (hsupp : ∀ j ∈ f.support, 86 < j → 8 ∣ j) :
    (f.comp f).coeff 10924 = f.coeff 86 :=
  high_readout hf htail (by decide) (by decide) (by decide) (by decide) hsupp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem coeff10924_tail96 {f : (ZMod 2)[X]} (hf : f.natDegree = 128)
    (htail : (f-X^128).natDegree ≤ 96)
    (hsupp : ∀ j ∈ f.support, 86 < j → 8 ∣ j) :
    (f.comp f).coeff 10924 = f.coeff 86 :=
  high_readout hf htail (by decide) (by decide) (by decide) (by decide) hsupp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem coeff14044 {f : (ZMod 2)[X]} (hf : f.natDegree = 128)
    (htail : (f-X^128).natDegree ≤ 112)
    (hsupp : ∀ j ∈ f.support, 110 < j → 8 ∣ j) :
    (f.comp f).coeff 14044 = f.coeff 110 :=
  high_readout hf htail (by decide) (by decide) (by decide) (by decide) hsupp

/- Only five outer powers can reach these output indices. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma top_sum {f : (ZMod 2)[X]} {n : ℕ} (hn : 128*85 < n)
    (hd : f.natDegree=128) (gap : ∀ j ∈ f.support, 88 < j → j=96 ∨ j=128) :
    (f.comp f).coeff n =
      f.coeff 86*(f^86).coeff n + f.coeff 87*(f^87).coeff n +
      f.coeff 88*(f^88).coeff n + f.coeff 96*(f^96).coeff n +
      f.coeff 128*(f^128).coeff n := by
  classical
  let S : Finset ℕ := {86,87,88,96,128}
  let term (j : ℕ) := f.coeff j*(f^j).coeff n
  have hsmall (j : ℕ) (hj : j≤85) : term j=0 := by
    have h : (f^j).coeff n=0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow,hd]; omega)
    simp [term,h]
  have cut : ∑ j ∈ f.support, term j = ∑ j ∈ S, term j := by
    calc
      _ = ∑ j ∈ f.support ∩ S, term j := by
        symm; apply Finset.sum_subset Finset.inter_subset_left
        intro j hj h
        apply hsmall
        by_contra! hh
        have : j ∈ S := by
          by_cases hb : 88<j
          · rcases gap j hj hb with rfl|rfl <;> decide
          · rcases (show j=86 ∨ j=87 ∨ j=88 by omega) with rfl|rfl|rfl <;> decide
        exact h (Finset.mem_inter.mpr ⟨hj,this⟩)
      _ = _ := by
        apply Finset.sum_subset Finset.inter_subset_right
        intro j hj h
        have zz : f.coeff j = 0 := by
          by_contra! hc
          exact h (Finset.mem_inter.mpr ⟨mem_support_iff.mpr hc,hj⟩)
        simp [term,zz]
  rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_C_mul]
  change ∑ j ∈ f.support, term j = _
  rw [cut]
  simp [S,term,add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem coeff11096 {f : (ZMod 2)[X]} (hd : f.natDegree=128)
    (ht : (f-X^128).natDegree ≤ 96) (gap : ∀ j ∈ f.support, 88<j → j=96 ∨ j=128) :
    (f.comp f).coeff 11096 = f.coeff 87 * f.coeff 88 := by
  have a : (f^86).coeff 11096=0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow, hd]; decide)
  have b : (f^87).coeff 11096=f.coeff 88 := high_odd hd ht (t:=43) (d:=88) (by decide) (by decide)
  have zero107 : f.coeff 107=0 := by
    by_contra! h
    rcases gap 107 (mem_support_iff.mpr h) (by decide) with h1|h2 <;> omega
  have c : (f^88).coeff 11096=0 := by
    change (f^(11*2^3)).coeff 11096=0
    rw [pow_mul,frobCoeff,if_pos (by decide)]
    exact (high_odd hd ht (t:=5) (d:=107) (by decide) (by decide)).trans zero107
  have d : (f^96).coeff 11096=0 := by
    change (f^(3*2^5)).coeff 11096=0
    rw [pow_mul,frobCoeff,if_neg (by decide)]
  have e : (f^128).coeff 11096=0 := by
    change (f^(2^7)).coeff 11096=0
    rw [frobCoeff,if_neg (by decide)]
  rw [top_sum (by decide) hd gap,a,b,c,d,e]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem coeff10944_of_zero {f : (ZMod 2)[X]} (hd : f.natDegree=128)
    (ht : (f-X^128).natDegree ≤96) (gap : ∀ j ∈ f.support, 88<j → j=96 ∨ j=128)
    (h87 : f.coeff 87=0) :
    (f.comp f).coeff 10944=f.coeff 88 := by
  have a : (f^86).coeff 10944=f.coeff 96 := by
    change (f^(43*2^1)).coeff 10944=_
    rw [pow_mul,frobCoeff,if_pos (by decide)]
    exact high_odd hd ht (t:=21) (d:=96) (by decide) (by decide)
  have b : (f^88).coeff 10944=f.coeff 88 := by
    change (f^(11*2^3)).coeff 10944=_
    rw [pow_mul,frobCoeff,if_pos (by decide)]
    exact high_odd hd ht (t:=5) (d:=88) (by decide) (by decide)
  have c : (f^96).coeff 10944=f.coeff 86 := by
    change (f^(3*2^5)).coeff 10944=_
    rw [pow_mul,frobCoeff,if_pos (by decide)]
    exact high_odd hd ht (t:=1) (d:=86) (by decide) (by decide)
  have e : (f^128).coeff 10944=0 := by
    change (f^(2^7)).coeff 10944=0
    rw [frobCoeff,if_neg (by decide)]
  rw [top_sum (by decide) hd gap,a,b,c,e,h87]
  simp only [zero_mul,mul_zero,add_zero]
  exact (show ∀ a b c : ZMod 2, a*c+b*b+c*a=b by decide) _ _ _


/- Reading the neighboring coefficient tells us which reconstruction of coefficient 88 to use. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem coeff11104 {f : (ZMod 2)[X]} (hd : f.natDegree=128)
    (ht : (f-X^128).natDegree ≤96) (gap : ∀ j ∈ f.support, 88<j → j=96 ∨ j=128)
    (h96 : f.coeff 96=1) : (f.comp f).coeff 11104 = f.coeff 87 := by
  have vanish (j : ℕ) (lo : 88<j) (h : j≠96) (h' : j≠128) : f.coeff j=0 := by
    by_contra! nz
    exact (gap j (mem_support_iff.mpr nz) lo).elim h h'
  have a : (f^86).coeff 11104=0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow,hd]; decide)
  have b : (f^87).coeff 11104=f.coeff 96 := high_odd hd ht (t:=43) (d:=96) (by decide) (by decide)
  have c : (f^88).coeff 11104=0 := by
    change (f^(11*2^3)).coeff 11104=0
    rw [pow_mul,frobCoeff,if_pos (by decide)]
    exact (high_odd hd ht (t:=5) (d:=108) (by decide) (by decide)).trans
      (vanish 108 (by decide) (by decide) (by decide))
  have d : (f^96).coeff 11104=0 := by
    change (f^(3*2^5)).coeff 11104=0
    rw [pow_mul,frobCoeff,if_pos (by decide)]
    exact (high_odd hd ht (t:=1) (d:=91) (by decide) (by decide)).trans
      (vanish 91 (by decide) (by decide) (by decide))
  have e : (f^128).coeff 11104=0 := by
    change (f^(2^7)).coeff 11104=0
    rw [frobCoeff,if_neg (by decide)]
  rw [top_sum (by decide) hd gap,a,b,c,d,e,h96]
  simp

/- The self-composition determines coefficient 88, including when coefficient 87 is nonzero. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem recover88 {f : (ZMod 2)[X]} (hd : f.natDegree=128)
    (ht : (f-X^128).natDegree ≤96) (gap : ∀ j ∈ f.support, 88<j → j=96 ∨ j=128)
    (h96 : f.coeff 96=1) :
    (if (f.comp f).coeff 11104=0 then (f.comp f).coeff 10944 else (f.comp f).coeff 11096)
      = f.coeff 88 := by
  rw [coeff11104 hd ht gap h96]
  split_ifs with h
  · exact coeff10944_of_zero hd ht gap h
  · rw [coeff11096 hd ht gap,(show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ h,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma tail_coeff {f : (ZMod 2)[X]} {j : ℕ} (hj : j≠128) :
    (f-X^128).coeff j = f.coeff j := by
  rw [coeff_sub,coeff_X_pow,if_neg (by omega),sub_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma finite_shape {f g : (ZMod 2)[X]} {b l : ℕ} (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (hd : (f-g).natDegree=b)
    (he : f.comp f=g.comp g) (ht : (f-X^128).natDegree≤l)
    (bounds : 0<b ∧ b<128)
    (cut : ∀ j : ℕ, b<j → j≤l → ¬8∣j → 128*b<(fun k b j : ℕ => 2^k*j-(2^k-b)*2^(j.factorization 2)) 7 b j) :
    ∀ j ∈ f.support, b<j → 8∣j := by
  intro j hj hi
  by_contra no
  have neq : j≠128 := by rintro rfl; exact no (by decide)
  have h : (f-X^128).coeff j≠0 := by rw [tail_coeff neq]; exact mem_support_iff.mp hj
  have bound : j ≤ l := (le_natDegree_of_mem_supp (p:=f-X^128) j (mem_support_iff.mpr h)).trans ht
  have hpow (i : ℕ) (hi : 0 < i) : (f^i-g^i).natDegree=(fun k b j : ℕ => 2^k*j-(2^k-b)*2^(j.factorization 2)) 7 b i :=
    power_difference_degree hf hg hd bounds.1 bounds.2 hi
  have hD := index_le_comp_difference (k:=7) bounds.1 bounds.2 hpow f (by omega : 0 < j) hj
  rw [he,←sub_comp,natDegree_comp,hg.1,←natDegree_neg (g-f),neg_sub,hd,Nat.mul_comm b 128] at hD
  exact (cut j hi bound no).not_ge hD

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cut74_80 (j : ℕ) (lo : 74<j) (hi : j≤80) (nd : ¬8∣j) :
    128*74<(fun k b j : ℕ => 2^k*j-(2^k-b)*2^(j.factorization 2)) 7 74 j := by
  interval_cases j
  · dsimp only; rw [degree_at_index (s:=0) (u:=37) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=2) (u:=9) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=0) (u:=38) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=1) (u:=19) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=0) (u:=39) (by decide) (by decide)]; decide
  · exact (nd (by decide)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cut86_88 (j : ℕ) (lo : 86<j) (hi : j≤88) (nd : ¬8∣j) :
    128*86<(fun k b j : ℕ => 2^k*j-(2^k-b)*2^(j.factorization 2)) 7 86 j := by
  interval_cases j
  · dsimp only; rw [degree_at_index (s:=0) (u:=43) (by decide) (by decide)]; decide
  · exact (nd (by decide)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cut86_96 (j : ℕ) (lo : 86<j) (hi : j≤96) (nd : ¬8∣j) :
    128*86<(fun k b j : ℕ => 2^k*j-(2^k-b)*2^(j.factorization 2)) 7 86 j := by
  interval_cases j
  · dsimp only; rw [degree_at_index (s:=0) (u:=43) (by decide) (by decide)]; decide
  · exact (nd (by decide)).elim
  · dsimp only; rw [degree_at_index (s:=0) (u:=44) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=1) (u:=22) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=0) (u:=45) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=2) (u:=11) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=0) (u:=46) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=1) (u:=23) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=0) (u:=47) (by decide) (by decide)]; decide
  · exact (nd (by decide)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cut88_96 (j : ℕ) (lo : 88<j) (hi : j≤96) (nd : ¬8∣j) :
    128*88<(fun k b j : ℕ => 2^k*j-(2^k-b)*2^(j.factorization 2)) 7 88 j := by
  interval_cases j
  · dsimp only; rw [degree_at_index (s:=0) (u:=44) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=1) (u:=22) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=0) (u:=45) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=2) (u:=11) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=0) (u:=46) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=1) (u:=23) (by decide) (by decide)]; decide
  · dsimp only; rw [degree_at_index (s:=0) (u:=47) (by decide) (by decide)]; decide
  · exact (nd (by decide)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cut110_112 (j : ℕ) (lo : 110<j) (hi : j≤112) (nd : ¬8∣j) :
    128*110<(fun k b j : ℕ => 2^k*j-(2^k-b)*2^(j.factorization 2)) 7 110 j := by
  interval_cases j
  · dsimp only; rw [degree_at_index (s:=0) (u:=55) (by decide) (by decide)]; decide
  · exact (nd (by decide)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma disagrees {f g : (ZMod 2)[X]} {b : ℕ} (hb : 0<b)
    (hd : (f-g).natDegree=b) : f.coeff b ≠ g.coeff b := by
  intro eq
  have hfg : f-g≠0 := by intro h; simp [h] at hd; omega
  apply (leadingCoeff_ne_zero.mpr hfg)
  rw [Polynomial.leadingCoeff,hd,coeff_sub,eq,sub_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma top96 {f : (ZMod 2)[X]} (ht : (f-X^128).natDegree=96) : f.coeff 96=1 := by
  have nz : f-X^128≠0 := by rintro h; simp [h] at ht
  have h : (f-X^128).coeff (f-X^128).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr nz
  rw [ht,tail_coeff (by decide)] at h
  exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude74_80 {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (hd : (f-g).natDegree=74)
    (ht : (f-X^128).natDegree≤80) (ht' : (g-X^128).natDegree≤80)
    (he : f.comp f=g.comp g) : False := by
  have hd' : (g-f).natDegree=74 := by rw [←natDegree_neg (g-f),neg_sub,hd]
  have a := coeff9364 hf.1 ht (finite_shape hf hg hd he ht (by decide) cut74_80)
  have b := coeff9364 hg.1 ht' (finite_shape hg hf hd' he.symm ht' (by decide) cut74_80)
  exact disagrees (by decide) hd (a.symm.trans (he ▸ b))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude86_88 {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (hd : (f-g).natDegree=86)
    (ht : (f-X^128).natDegree≤88) (ht' : (g-X^128).natDegree≤88)
    (he : f.comp f=g.comp g) : False := by
  have hd' : (g-f).natDegree=86 := by rw [←natDegree_neg (g-f),neg_sub,hd]
  have a := coeff10924_tail88 hf.1 ht (finite_shape hf hg hd he ht (by decide) cut86_88)
  have b := coeff10924_tail88 hg.1 ht' (finite_shape hg hf hd' he.symm ht' (by decide) cut86_88)
  exact disagrees (by decide) hd (a.symm.trans (he ▸ b))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude86_96 {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (hd : (f-g).natDegree=86)
    (ht : (f-X^128).natDegree≤96) (ht' : (g-X^128).natDegree≤96)
    (he : f.comp f=g.comp g) : False := by
  have hd' : (g-f).natDegree=86 := by rw [←natDegree_neg (g-f),neg_sub,hd]
  have a := coeff10924_tail96 hf.1 ht (finite_shape hf hg hd he ht (by decide) cut86_96)
  have b := coeff10924_tail96 hg.1 ht' (finite_shape hg hf hd' he.symm ht' (by decide) cut86_96)
  exact disagrees (by decide) hd (a.symm.trans (he ▸ b))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude110_112 {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (hd : (f-g).natDegree=110)
    (ht : (f-X^128).natDegree≤112) (ht' : (g-X^128).natDegree≤112)
    (he : f.comp f=g.comp g) : False := by
  have hd' : (g-f).natDegree=110 := by rw [←natDegree_neg (g-f),neg_sub,hd]
  have a := coeff14044 hf.1 ht (finite_shape hf hg hd he ht (by decide) cut110_112)
  have b := coeff14044 hg.1 ht' (finite_shape hg hf hd' he.symm ht' (by decide) cut110_112)
  exact disagrees (by decide) hd (a.symm.trans (he ▸ b))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem gap88 {f : (ZMod 2)[X]} (ht : (f-X^128).natDegree≤96)
    (hs : ∀ j ∈ f.support, 88<j → 8∣j) :
    ∀ j ∈ f.support, 88<j → j=96 ∨ j=128 := by
  intro j hj hi
  by_cases eq : j=128
  · exact Or.inr eq
  have hn : (f-X^128).coeff j≠0 := by rw [tail_coeff eq]; exact mem_support_iff.mp hj
  have ub : j ≤ 96 := (le_natDegree_of_mem_supp (p:=f-X^128) j (mem_support_iff.mpr hn)).trans ht
  have hdiv := hs j hj hi
  exact Or.inl (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude88_96 {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (hd : (f-g).natDegree=88)
    (ht : (f-X^128).natDegree=96) (ht' : (g-X^128).natDegree=96)
    (he : f.comp f=g.comp g) : False := by
  have hd' : (g-f).natDegree=88 := by rw [←natDegree_neg (g-f),neg_sub,hd]
  have a := recover88 hf.1 ht.le (gap88 ht.le (finite_shape hf hg hd he ht.le (by decide) cut88_96)) (top96 ht)
  have b := recover88 hg.1 ht'.le (gap88 ht'.le (finite_shape hg hf hd' he.symm ht'.le (by decide) cut88_96)) (top96 ht')
  apply disagrees (by decide) hd
  rw [←a,←b,he]

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1 OMA.R_oeis_a350520_R1_H2_R1

namespace OMA.A350520.Degree128

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_root_coeff (p : (ZMod 2)[X]) (i : ℕ) : ((contract 2) p).coeff i=p.coeff (2*i) := by
  rw [coeff_contract (by decide),Nat.mul_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_binary_sq (a : ZMod 2) : a^2=a := by
  rcases (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) a with h | h <;> rw [h] <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_second_derivative (p : (ZMod 2)[X]) : p.derivative.derivative=0 := by
  change derivative^[2] p=0
  rw [iterate_derivative_eq_factorial_smul_sum]
  change 2 • _ = (0 : (ZMod 2)[X])
  rw [two_nsmul,CharTwo.add_self_eq_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_root_sq {p : (ZMod 2)[X]} (h : p.derivative=0) : ((contract 2) p)^2=p := by
  rw [←expand_as_square,expand_contract 2 h (by decide)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_root_derivative_sq (p : (ZMod 2)[X]) : ((contract 2) p.derivative)^2=p.derivative :=
  central_root_sq (central_second_derivative p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_root_derivative_coeff (p : (ZMod 2)[X]) (i : ℕ) :
    ((contract 2) p.derivative).coeff i=p.coeff (2*i+1) := by
  rw [central_root_coeff,coeff_derivative]
  have hc : ((2*i:ℕ):ZMod 2)+1=1 := by
    rw [Nat.cast_mul,show ((2:ℕ):ZMod 2)=0 by decide,zero_mul,zero_add]
  rw [hc,mul_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_root_decomposition {p : (ZMod 2)[X]} {a : ZMod 2}
    (h : p.derivative=C a) : p=C a*X+((contract 2) p)^2 := by
  have hd : (p-C a*X).derivative=0 := by simp [h]
  have hr : (contract 2) (p-C a*X)=(contract 2) p := by
    ext i
    rw [central_root_coeff,central_root_coeff,coeff_sub,coeff_C_mul,coeff_X]
    simp [show ¬1=2*i by omega]
  have hs := central_root_sq hd
  rw [hr] at hs
  rw [hs]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_derivative_of_root_constant {p : (ZMod 2)[X]}
    (h : ((contract 2) p.derivative).natDegree=0) : p.derivative=C (p.coeff 1) := by
  have hc := eq_C_of_natDegree_eq_zero h
  rw [central_root_derivative_coeff] at hc
  simpa only [zero_mul,zero_add,←C_pow,central_binary_sq] using
    (central_root_derivative_sq p).symm.trans (congrArg (fun q : (ZMod 2)[X] => q^2) hc)

/- Differentiation followed by the unique binary square (contract 2) transports the
functional identity and preserves its constant error. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_derivative_extraction {f g p q H : (ZMod 2)[X]} {c : ZMod 2}
    (hdf : f.derivative=1) (hdg : g.derivative=1)
    (he : p.comp f-q.comp g=p-q+H) (hH : H.derivative=C c) :
    ((contract 2) p.derivative).comp f-((contract 2) q.derivative).comp g =
      (contract 2) p.derivative-(contract 2) q.derivative+C c := by
  have he' := congrArg derivative he
  simp only [derivative_sub,derivative_add,derivative_comp,hdf,hdg,one_mul,hH] at he'
  apply square_inj
  rw [show (((contract 2) p.derivative).comp f-((contract 2) q.derivative).comp g)^2 =
      (((contract 2) p.derivative).comp f)^2-(((contract 2) q.derivative).comp g)^2 from
      sub_pow_char_pow (p:=2) _ _ 1,
    show ((contract 2) p.derivative-(contract 2) q.derivative+C c)^2 =
      ((contract 2) p.derivative-(contract 2) q.derivative)^2+(C c)^2 from add_pow_char_pow _ _ 2 1,
    show ((contract 2) p.derivative-(contract 2) q.derivative)^2 =
      ((contract 2) p.derivative)^2-((contract 2) q.derivative)^2 from sub_pow_char_pow (p:=2) _ _ 1,
    ←pow_comp,←pow_comp,central_root_derivative_sq,central_root_derivative_sq,←C_pow,central_binary_sq]
  exact he'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_square_sub (p q : (ZMod 2)[X]) : (p-q)^2=p^2-q^2 :=
  sub_pow_char_pow (p:=2) p q 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_square_add (p q : (ZMod 2)[X]) : (p+q)^2=p^2+q^2 :=
  add_pow_char_pow p q 2 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_square_scalar (a : ZMod 2) (p : (ZMod 2)[X]) : (C a*p)^2=C a*p^2 := by
  rw [mul_pow,←C_pow,central_binary_sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma central_root_collision_identity {f g P Q : (ZMod 2)[X]}
    (hf : f=X+P^2) (hg : g=X+Q^2) (he : f.comp f=g.comp g) :
    P.comp f-Q.comp g=P-Q := by
  have hff : f.comp f=f+(P.comp f)^2 := by
    conv_lhs => lhs; rw [hf]
    simp only [add_comp,X_comp,pow_comp]
  have hgg : g.comp g=g+(Q.comp g)^2 := by
    conv_lhs => lhs; rw [hg]
    simp only [add_comp,X_comp,pow_comp]
  have hsq : (P.comp f)^2-(Q.comp g)^2=-(P^2-Q^2) := by
    rw [hff,hgg] at he
    linear_combination he-hf+hg
  apply square_inj
  rw [central_square_sub,central_square_sub,hsq,CharTwo.neg_eq]



set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem capped_ninth {p f : (ZMod 2)[X]} (hf : IsMonicOfDegree f 128)
    (hp : p.natDegree≤9) : (p.comp f).coeff 1152=p.coeff 9 := by
  by_cases e : p.natDegree=9
  · have h := coeff_comp_degree_mul_degree (p:=p) (q:=f) (show f.natDegree≠0 by rw [hf.1]; decide)
    rw [hf.1,e,hf.leadingCoeff_eq,one_pow,mul_one] at h
    simpa [Polynomial.leadingCoeff,e] using h
  · rw [coeff_eq_zero_of_natDegree_lt (p:=p.comp f) (by rw [natDegree_comp,hf.1]; omega),
        coeff_eq_zero_of_natDegree_lt (p:=p) (by omega)]

/- In a collision of difference degree at most 40, a first (contract 2) derivative has degree ≤ 9. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem center_bound {f g : (ZMod 2)[X]} {b : ℕ} (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (hd : (f-g).natDegree=b) (hb : 0<b) (hb' : b≤40)
    (he : f.comp f=g.comp g) : ((contract 2) ((contract 2) f).derivative).natDegree≤9 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [central_root_derivative_coeff,central_root_coeff]
  by_contra! h
  let j := 2*(2*i+1)
  have mem : j ∈ f.support := mem_support_iff.mpr h
  have hbn : b<2^7 := by norm_num; omega
  have fact : j.factorization 2=1 := by
    dsimp [j]
    rw [Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*i+1)]
    simp [Nat.Prime.factorization_self Nat.prime_two]
  have hh := OMA.R_oeis_a350520_R1_H2_R1.index_le_comp_difference (k:=7) hb hbn
    (fun _ hi => OMA.R_oeis_a350520_R1_H2_R1.power_difference_degree hf hg hd hb hbn hi) f (j:=j)
    (by dsimp [j]; omega) mem
  rw [he, ←sub_comp,natDegree_comp,hg.1,←natDegree_neg (g-f),neg_sub,hd,fact] at hh
  norm_num at hh
  dsimp [j] at hh
  omega

/- The top coefficient of the extracted derivative forces agreement at input index 38. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem coeff38_eq {f g : (ZMod 2)[X]} {b : ℕ} (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (hd : (f-g).natDegree=b) (hb : 0<b) (hb' : b≤40)
    (hdf : f.derivative=1) (hdg : g.derivative=1) (he : f.comp f=g.comp g) :
    f.coeff 38=g.coeff 38 := by
  let U := (contract 2) ((contract 2) f).derivative
  let V := (contract 2) ((contract 2) g).derivative
  have hu : U.natDegree≤9 := center_bound hf hg hd hb hb' he
  have hd' : (g-f).natDegree=b := by rw [←natDegree_neg (g-f),neg_sub,hd]
  have hv : V.natDegree≤9 := center_bound hg hf hd' hb hb' he.symm
  have hf' : f=X+((contract 2) f)^2 := by simpa using central_root_decomposition (a:=1) (by simpa using hdf)
  have hg' : g=X+((contract 2) g)^2 := by simpa using central_root_decomposition (a:=1) (by simpa using hdg)
  have hh := central_derivative_extraction hdf hdg (H:=0)
    (by simpa using central_root_collision_identity hf' hg' he) (c:=0) (by simp)
  have h : U.comp f-V.comp g=U-V := by simpa [U,V] using hh
  have eq := congrArg (fun s : (ZMod 2)[X] => s.coeff 1152) h
  simp only [coeff_sub,capped_ninth hf hu,capped_ninth hg hv,
    coeff_eq_zero_of_natDegree_lt (p:=U) (by omega : U.natDegree<1152),
    coeff_eq_zero_of_natDegree_lt (p:=V) (by omega : V.natDegree<1152),sub_self] at eq
  have co := sub_eq_zero.mp eq
  change ((contract 2) ((contract 2) f).derivative).coeff 9=((contract 2) ((contract 2) g).derivative).coeff 9 at co
  rw [central_root_derivative_coeff,central_root_derivative_coeff,central_root_coeff,central_root_coeff] at co
  exact co

/- The derivative-one collision cannot have difference degree 38. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude38 {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (hd : (f-g).natDegree=38)
    (hdf : f.derivative=1) (hdg : g.derivative=1) (he : f.comp f=g.comp g) : False := by
  have eq := coeff38_eq hf hg hd (by decide) (by decide) hdf hdg he
  have nz : f-g≠0 := by intro h; simp [h] at hd
  apply (leadingCoeff_ne_zero.mpr nz)
  rw [Polynomial.leadingCoeff,hd,coeff_sub,eq,sub_self]

/- At difference degree 40, the only numerical peak would require this forbidden index. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_peak40 {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (hd : (f-g).natDegree=40)
    (hdf : f.derivative=1) (hdg : g.derivative=1) (he : f.comp f=g.comp g) :
    38 ∉ (f-g).support := by
  have eq := coeff38_eq hf hg hd (by decide) (by decide) hdf hdg he
  exact notMem_support_iff.mpr (by rw [coeff_sub,eq,sub_self])

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1 OMA.R_oeis_a350520_R1_H2_R1

namespace OMA.A350520.Degree128

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_weight_ok (i : Fin 128) (hi : 0  <  i.val) :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  2^(i.val.factorization 2) = weight i.val := by
  intro weight
  obtain ⟨t,m,⟨u,hm⟩,ht⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
  have hodd : ¬ 2 ∣ m := by omega
  have hm0 : 0  <  m := by omega
  have hval : i.val.factorization 2 = t := by
    rw [ht,Nat.factorization_mul (by positivity) hm0.ne',Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hodd,add_zero]
  have hsmall : t  ≤  6 := by
    by_contra! h
    have h7 := Nat.pow_le_pow_right (by decide : 0  <  2) (show 7  ≤  t by omega)
    have hh := Nat.mul_le_mul_left (2^t) hm0
    have hi128 := i.isLt
    omega
  rw [hval]
  have he := i.isLt
  interval_cases t <;> norm_num [weight] at * <;> split_ifs <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_degree_ok (b i : Fin 128) (hi : 0 < i.val) :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
  (128*(i.val)-(128-(b.val))*2^((i.val).factorization 2)) = degree b i := by
  intro weight degree
  have hw : 2^(i.val.factorization 2)=weight i.val := screen_weight_ok i hi
  simp only [degree,hw]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_packet0 :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
  let GoodPair : ℕ → ℕ → Prop := fun b l => b % 2 = 1 ∨ b ≤ 16 ∨ b = 32 ∨ (b = 38 ∧ l = 48) ∨
    (b = 74 ∧ l = 80) ∨ (b = 86 ∧ (l = 88 ∨ l = 96)) ∨
    (b = 88 ∧ l = 96) ∨ (b = 110 ∧ l = 112);
  let GoodPeak : ℕ → ℕ → ℕ → ℕ → Prop := fun b l i j => GoodPair b l ∨ (b = 40 ∧ l = 64 ∧ i = 48 ∧ j = 38) ∨
    (b = 64 ∧ ((l = 40 ∧ i = 35 ∧ j = 40) ∨ (l = 52 ∧ i = 39 ∧ j = 48)));
  let checkPair : ℕ → ℕ → Bool := fun w s =>
    let a := if w < s then s else w
    let z := if w < s then w else s
    let top := max (degree w a) (degree s w)
    if w=0 ∨ s=0 ∨ w=s ∨ GoodPair w s ∨ 128*(z-1)+s < top then true else
      (List.range (z+1)).all fun j =>
        let M := degree s j
        if j=0 ∨ M < top then true else
          (List.range 7).all fun e =>
            let N := M+(128-w)*2^e
            let i := N/128
            decide (N%128≠0 ∨ i=0 ∨ a < i ∨ weight i≠2^e ∨ GoodPeak w s i j);
  ∀ b : Fin 16, ∀ l : Fin 128, checkPair (16*0+b.val) l.val=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_packet1 :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
  let GoodPair : ℕ → ℕ → Prop := fun b l => b % 2 = 1 ∨ b ≤ 16 ∨ b = 32 ∨ (b = 38 ∧ l = 48) ∨
    (b = 74 ∧ l = 80) ∨ (b = 86 ∧ (l = 88 ∨ l = 96)) ∨
    (b = 88 ∧ l = 96) ∨ (b = 110 ∧ l = 112);
  let GoodPeak : ℕ → ℕ → ℕ → ℕ → Prop := fun b l i j => GoodPair b l ∨ (b = 40 ∧ l = 64 ∧ i = 48 ∧ j = 38) ∨
    (b = 64 ∧ ((l = 40 ∧ i = 35 ∧ j = 40) ∨ (l = 52 ∧ i = 39 ∧ j = 48)));
  let checkPair : ℕ → ℕ → Bool := fun w s =>
    let a := if w < s then s else w
    let z := if w < s then w else s
    let top := max (degree w a) (degree s w)
    if w=0 ∨ s=0 ∨ w=s ∨ GoodPair w s ∨ 128*(z-1)+s < top then true else
      (List.range (z+1)).all fun j =>
        let M := degree s j
        if j=0 ∨ M < top then true else
          (List.range 7).all fun e =>
            let N := M+(128-w)*2^e
            let i := N/128
            decide (N%128≠0 ∨ i=0 ∨ a < i ∨ weight i≠2^e ∨ GoodPeak w s i j);
  ∀ b : Fin 16, ∀ l : Fin 128, checkPair (16*1+b.val) l.val=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_packet2 :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
  let GoodPair : ℕ → ℕ → Prop := fun b l => b % 2 = 1 ∨ b ≤ 16 ∨ b = 32 ∨ (b = 38 ∧ l = 48) ∨
    (b = 74 ∧ l = 80) ∨ (b = 86 ∧ (l = 88 ∨ l = 96)) ∨
    (b = 88 ∧ l = 96) ∨ (b = 110 ∧ l = 112);
  let GoodPeak : ℕ → ℕ → ℕ → ℕ → Prop := fun b l i j => GoodPair b l ∨ (b = 40 ∧ l = 64 ∧ i = 48 ∧ j = 38) ∨
    (b = 64 ∧ ((l = 40 ∧ i = 35 ∧ j = 40) ∨ (l = 52 ∧ i = 39 ∧ j = 48)));
  let checkPair : ℕ → ℕ → Bool := fun w s =>
    let a := if w < s then s else w
    let z := if w < s then w else s
    let top := max (degree w a) (degree s w)
    if w=0 ∨ s=0 ∨ w=s ∨ GoodPair w s ∨ 128*(z-1)+s < top then true else
      (List.range (z+1)).all fun j =>
        let M := degree s j
        if j=0 ∨ M < top then true else
          (List.range 7).all fun e =>
            let N := M+(128-w)*2^e
            let i := N/128
            decide (N%128≠0 ∨ i=0 ∨ a < i ∨ weight i≠2^e ∨ GoodPeak w s i j);
  ∀ b : Fin 16, ∀ l : Fin 128, checkPair (16*2+b.val) l.val=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_packet3 :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
  let GoodPair : ℕ → ℕ → Prop := fun b l => b % 2 = 1 ∨ b ≤ 16 ∨ b = 32 ∨ (b = 38 ∧ l = 48) ∨
    (b = 74 ∧ l = 80) ∨ (b = 86 ∧ (l = 88 ∨ l = 96)) ∨
    (b = 88 ∧ l = 96) ∨ (b = 110 ∧ l = 112);
  let GoodPeak : ℕ → ℕ → ℕ → ℕ → Prop := fun b l i j => GoodPair b l ∨ (b = 40 ∧ l = 64 ∧ i = 48 ∧ j = 38) ∨
    (b = 64 ∧ ((l = 40 ∧ i = 35 ∧ j = 40) ∨ (l = 52 ∧ i = 39 ∧ j = 48)));
  let checkPair : ℕ → ℕ → Bool := fun w s =>
    let a := if w < s then s else w
    let z := if w < s then w else s
    let top := max (degree w a) (degree s w)
    if w=0 ∨ s=0 ∨ w=s ∨ GoodPair w s ∨ 128*(z-1)+s < top then true else
      (List.range (z+1)).all fun j =>
        let M := degree s j
        if j=0 ∨ M < top then true else
          (List.range 7).all fun e =>
            let N := M+(128-w)*2^e
            let i := N/128
            decide (N%128≠0 ∨ i=0 ∨ a < i ∨ weight i≠2^e ∨ GoodPeak w s i j);
  ∀ b : Fin 16, ∀ l : Fin 128, checkPair (16*3+b.val) l.val=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_packet4 :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
  let GoodPair : ℕ → ℕ → Prop := fun b l => b % 2 = 1 ∨ b ≤ 16 ∨ b = 32 ∨ (b = 38 ∧ l = 48) ∨
    (b = 74 ∧ l = 80) ∨ (b = 86 ∧ (l = 88 ∨ l = 96)) ∨
    (b = 88 ∧ l = 96) ∨ (b = 110 ∧ l = 112);
  let GoodPeak : ℕ → ℕ → ℕ → ℕ → Prop := fun b l i j => GoodPair b l ∨ (b = 40 ∧ l = 64 ∧ i = 48 ∧ j = 38) ∨
    (b = 64 ∧ ((l = 40 ∧ i = 35 ∧ j = 40) ∨ (l = 52 ∧ i = 39 ∧ j = 48)));
  let checkPair : ℕ → ℕ → Bool := fun w s =>
    let a := if w < s then s else w
    let z := if w < s then w else s
    let top := max (degree w a) (degree s w)
    if w=0 ∨ s=0 ∨ w=s ∨ GoodPair w s ∨ 128*(z-1)+s < top then true else
      (List.range (z+1)).all fun j =>
        let M := degree s j
        if j=0 ∨ M < top then true else
          (List.range 7).all fun e =>
            let N := M+(128-w)*2^e
            let i := N/128
            decide (N%128≠0 ∨ i=0 ∨ a < i ∨ weight i≠2^e ∨ GoodPeak w s i j);
  ∀ b : Fin 16, ∀ l : Fin 128, checkPair (16*4+b.val) l.val=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_packet5 :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
  let GoodPair : ℕ → ℕ → Prop := fun b l => b % 2 = 1 ∨ b ≤ 16 ∨ b = 32 ∨ (b = 38 ∧ l = 48) ∨
    (b = 74 ∧ l = 80) ∨ (b = 86 ∧ (l = 88 ∨ l = 96)) ∨
    (b = 88 ∧ l = 96) ∨ (b = 110 ∧ l = 112);
  let GoodPeak : ℕ → ℕ → ℕ → ℕ → Prop := fun b l i j => GoodPair b l ∨ (b = 40 ∧ l = 64 ∧ i = 48 ∧ j = 38) ∨
    (b = 64 ∧ ((l = 40 ∧ i = 35 ∧ j = 40) ∨ (l = 52 ∧ i = 39 ∧ j = 48)));
  let checkPair : ℕ → ℕ → Bool := fun w s =>
    let a := if w < s then s else w
    let z := if w < s then w else s
    let top := max (degree w a) (degree s w)
    if w=0 ∨ s=0 ∨ w=s ∨ GoodPair w s ∨ 128*(z-1)+s < top then true else
      (List.range (z+1)).all fun j =>
        let M := degree s j
        if j=0 ∨ M < top then true else
          (List.range 7).all fun e =>
            let N := M+(128-w)*2^e
            let i := N/128
            decide (N%128≠0 ∨ i=0 ∨ a < i ∨ weight i≠2^e ∨ GoodPeak w s i j);
  ∀ b : Fin 16, ∀ l : Fin 128, checkPair (16*5+b.val) l.val=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_packet6 :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
  let GoodPair : ℕ → ℕ → Prop := fun b l => b % 2 = 1 ∨ b ≤ 16 ∨ b = 32 ∨ (b = 38 ∧ l = 48) ∨
    (b = 74 ∧ l = 80) ∨ (b = 86 ∧ (l = 88 ∨ l = 96)) ∨
    (b = 88 ∧ l = 96) ∨ (b = 110 ∧ l = 112);
  let GoodPeak : ℕ → ℕ → ℕ → ℕ → Prop := fun b l i j => GoodPair b l ∨ (b = 40 ∧ l = 64 ∧ i = 48 ∧ j = 38) ∨
    (b = 64 ∧ ((l = 40 ∧ i = 35 ∧ j = 40) ∨ (l = 52 ∧ i = 39 ∧ j = 48)));
  let checkPair : ℕ → ℕ → Bool := fun w s =>
    let a := if w < s then s else w
    let z := if w < s then w else s
    let top := max (degree w a) (degree s w)
    if w=0 ∨ s=0 ∨ w=s ∨ GoodPair w s ∨ 128*(z-1)+s < top then true else
      (List.range (z+1)).all fun j =>
        let M := degree s j
        if j=0 ∨ M < top then true else
          (List.range 7).all fun e =>
            let N := M+(128-w)*2^e
            let i := N/128
            decide (N%128≠0 ∨ i=0 ∨ a < i ∨ weight i≠2^e ∨ GoodPeak w s i j);
  ∀ b : Fin 16, ∀ l : Fin 128, checkPair (16*6+b.val) l.val=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_packet7 :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
  let GoodPair : ℕ → ℕ → Prop := fun b l => b % 2 = 1 ∨ b ≤ 16 ∨ b = 32 ∨ (b = 38 ∧ l = 48) ∨
    (b = 74 ∧ l = 80) ∨ (b = 86 ∧ (l = 88 ∨ l = 96)) ∨
    (b = 88 ∧ l = 96) ∨ (b = 110 ∧ l = 112);
  let GoodPeak : ℕ → ℕ → ℕ → ℕ → Prop := fun b l i j => GoodPair b l ∨ (b = 40 ∧ l = 64 ∧ i = 48 ∧ j = 38) ∨
    (b = 64 ∧ ((l = 40 ∧ i = 35 ∧ j = 40) ∨ (l = 52 ∧ i = 39 ∧ j = 48)));
  let checkPair : ℕ → ℕ → Bool := fun w s =>
    let a := if w < s then s else w
    let z := if w < s then w else s
    let top := max (degree w a) (degree s w)
    if w=0 ∨ s=0 ∨ w=s ∨ GoodPair w s ∨ 128*(z-1)+s < top then true else
      (List.range (z+1)).all fun j =>
        let M := degree s j
        if j=0 ∨ M < top then true else
          (List.range 7).all fun e =>
            let N := M+(128-w)*2^e
            let i := N/128
            decide (N%128≠0 ∨ i=0 ∨ a < i ∨ weight i≠2^e ∨ GoodPeak w s i j);
  ∀ b : Fin 16, ∀ l : Fin 128, checkPair (16*7+b.val) l.val=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_allPairs :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
  let GoodPair : ℕ → ℕ → Prop := fun b l => b % 2 = 1 ∨ b ≤ 16 ∨ b = 32 ∨ (b = 38 ∧ l = 48) ∨
    (b = 74 ∧ l = 80) ∨ (b = 86 ∧ (l = 88 ∨ l = 96)) ∨
    (b = 88 ∧ l = 96) ∨ (b = 110 ∧ l = 112);
  let GoodPeak : ℕ → ℕ → ℕ → ℕ → Prop := fun b l i j => GoodPair b l ∨ (b = 40 ∧ l = 64 ∧ i = 48 ∧ j = 38) ∨
    (b = 64 ∧ ((l = 40 ∧ i = 35 ∧ j = 40) ∨ (l = 52 ∧ i = 39 ∧ j = 48)));
  let checkPair : ℕ → ℕ → Bool := fun w s =>
    let a := if w < s then s else w
    let z := if w < s then w else s
    let top := max (degree w a) (degree s w)
    if w=0 ∨ s=0 ∨ w=s ∨ GoodPair w s ∨ 128*(z-1)+s < top then true else
      (List.range (z+1)).all fun j =>
        let M := degree s j
        if j=0 ∨ M < top then true else
          (List.range 7).all fun e =>
            let N := M+(128-w)*2^e
            let i := N/128
            decide (N%128≠0 ∨ i=0 ∨ a < i ∨ weight i≠2^e ∨ GoodPeak w s i j);
  ∀ b l : Fin 128, checkPair b.val l.val=true := by
  intro weight degree GoodPair GoodPeak checkPair
  have block (q : Fin 8) (r : Fin 16) (l : Fin 128) :
      checkPair (16*q.val+r.val) l.val=true := by
    fin_cases q
    · exact screen_packet0 r l
    · exact screen_packet1 r l
    · exact screen_packet2 r l
    · exact screen_packet3 r l
    · exact screen_packet4 r l
    · exact screen_packet5 r l
    · exact screen_packet6 r l
    · exact screen_packet7 r l
  intro b l
  let q : Fin 8 := ⟨b.val/16,by have := b.isLt; omega⟩
  let r : Fin 16 := ⟨b.val%16,Nat.mod_lt _ (by decide)⟩
  have h := block q r l
  have he : 16*q.val+r.val=b.val := by dsimp [q,r]; omega
  simpa only [he] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private lemma screen_weight_exponent (i : Fin 128) (hi : 0  <  i.val) :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
    ∃ e : Fin 7, weight i=2^e.val ∧ weight i ≤ i.val := by
  intro weight
  obtain ⟨t,m,hm,ht⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
  have hm0 : 0 < m := by obtain ⟨u,hu⟩ := hm; omega
  have hnot : ¬2∣m := by obtain ⟨u,hu⟩ := hm; omega
  have hv : i.val.factorization 2=t := by
    rw [ht,Nat.factorization_mul (by positivity) hm0.ne',Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hnot,add_zero]
  have hle : 2^t ≤ i.val := by
    have hh := Nat.mul_le_mul_left (2^t) (show 1 ≤ m by omega)
    simpa only [mul_one,←ht] using hh
  have ht7 : t < 7 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0  <  2) h
    have hi128 := i.isLt
    norm_num at hh
    omega
  have hw0 : 2^(i.val.factorization 2)=weight i.val := screen_weight_ok i hi
  have hw : weight i=2^t := by rw [←hw0,hv]
  exact ⟨⟨t,ht7⟩,hw,hw.symm ▸ hle⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private lemma screen_degree_restore (b i : Fin 128) (hi : 0  <  i.val) :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
    degree b i+(128-b.val)*weight i=128*i.val := by
  intro weight degree
  obtain ⟨e,he,hle⟩ := screen_weight_exponent i hi
  have hsub : (128-b.val)*weight i ≤ 128*i.val := by
    exact (Nat.mul_le_mul_right (weight i) (Nat.sub_le 128 b.val)).trans
      (Nat.mul_le_mul_left 128 hle)
  exact Nat.sub_add_cancel hsub

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private lemma screen_degree_upper {l j : ℕ} (hl : l  <  128) (hj : 0  <  j) :
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64;
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j;
    degree l j  ≤  128*(j-1)+l := by
  intro weight degree
  have hw : 1  ≤  weight j := by unfold weight; split_ifs <;> decide
  have h := Nat.mul_le_mul_left (128-l) hw
  unfold degree
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem screen_checked {b l i j : Fin 128} (hb : 0  <  b.val) (hl : 0  <  l.val)
    (hd : b.val  ≠  l.val) (hi : 0  <  i.val) (hj : 0  <  j.val)
    (him : i.val  ≤  if b.val  <  l.val then l.val else b.val)
    (hjm : j.val  ≤  if b.val  <  l.val then b.val else l.val)
    (eq : (128*(i.val)-(128-(b.val))*2^((i.val).factorization 2)) = (128*(j.val)-(128-(l.val))*2^((j.val).factorization 2)))
    (ht1 : (128*(if b.val < l.val then l.val else b.val)-(128-(b.val))*2^((if b.val < l.val then l.val else b.val).factorization 2))  ≤  (128*(i.val)-(128-(b.val))*2^((i.val).factorization 2)))
    (ht2 : (128*(b.val)-(128-(l.val))*2^((b.val).factorization 2))  ≤  (128*(i.val)-(128-(b.val))*2^((i.val).factorization 2))) : (((b.val) % 2 = 1 ∨ (b.val) ≤ 16 ∨ (b.val) = 32 ∨ ((b.val) = 38 ∧ (l.val) = 48) ∨
    ((b.val) = 74 ∧ (l.val) = 80) ∨ ((b.val) = 86 ∧ ((l.val) = 88 ∨ (l.val) = 96)) ∨
    ((b.val) = 88 ∧ (l.val) = 96) ∨ ((b.val) = 110 ∧ (l.val) = 112)) ∨ ((b.val) = 40 ∧ (l.val) = 64 ∧ (i.val) = 48 ∧ (j.val) = 38) ∨
    ((b.val) = 64 ∧ (((l.val) = 40 ∧ (i.val) = 35 ∧ (j.val) = 40) ∨ ((l.val) = 52 ∧ (i.val) = 39 ∧ (j.val) = 48)))) := by
  let weight : ℕ → ℕ := fun i => if i % 2 = 1 then 1 else if i % 4 = 2 then 2 else if i % 8 = 4 then 4
    else if i % 16 = 8 then 8 else if i % 32 = 16 then 16 else if i % 64 = 32 then 32 else 64
  let degree : ℕ → ℕ → ℕ := fun b j => 128*j-(128-b)*weight j
  let GoodPair : ℕ → ℕ → Prop := fun b l => b % 2 = 1 ∨ b ≤ 16 ∨ b = 32 ∨ (b = 38 ∧ l = 48) ∨
    (b = 74 ∧ l = 80) ∨ (b = 86 ∧ (l = 88 ∨ l = 96)) ∨
    (b = 88 ∧ l = 96) ∨ (b = 110 ∧ l = 112)
  let GoodPeak : ℕ → ℕ → ℕ → ℕ → Prop := fun b l i j => GoodPair b l ∨ (b = 40 ∧ l = 64 ∧ i = 48 ∧ j = 38) ∨
    (b = 64 ∧ ((l = 40 ∧ i = 35 ∧ j = 40) ∨ (l = 52 ∧ i = 39 ∧ j = 48)))
  let checkPair : ℕ → ℕ → Bool := fun w s =>
    let a := if w < s then s else w
    let z := if w < s then w else s
    let top := max (degree w a) (degree s w)
    if w=0 ∨ s=0 ∨ w=s ∨ GoodPair w s ∨ 128*(z-1)+s < top then true else
      (List.range (z+1)).all fun j =>
        let M := degree s j
        if j=0 ∨ M < top then true else
          (List.range 7).all fun e =>
            let N := M+(128-w)*2^e
            let i := N/128
            decide (N%128≠0 ∨ i=0 ∨ a < i ∨ weight i≠2^e ∨ GoodPeak w s i j)
  change GoodPeak b l i j
  have local_degree_ok (B I : Fin 128) (hI : 0 < I.val) :
      128*I.val-(128-B.val)*2^(I.val.factorization 2)=degree B I := screen_degree_ok B I hI
  by_cases hg : GoodPair b l
  · exact Or.inl hg
  let a := if b.val  <  l.val then l.val else b.val
  let z := if b.val  <  l.val then b.val else l.val
  let top := max (degree b a) (degree l b)
  have ha : (128*(a)-(128-(b.val))*2^((a).factorization 2))=degree b a := by
    dsimp [a]; split
    · exact local_degree_ok b l hl
    · exact local_degree_ok b b hb
  have htop : top  ≤  degree b i := by
    apply max_le
    · rw [←ha,←local_degree_ok b i hi]
      exact ht1
    · rw [←local_degree_ok l b hb,←local_degree_ok b i hi]
      exact ht2
  rw [local_degree_ok b i hi,local_degree_ok l j hj] at eq
  have hu : degree l j ≤ 128*(j.val-1)+l.val := screen_degree_upper l.isLt hj
  have hz : j.val ≤ z := hjm
  have stop : ¬(b.val=0 ∨ l.val=0 ∨ b.val=l.val ∨ GoodPair b l ∨
      128*(z-1)+l.val < top) := by
    intro h
    rcases h with h | h | h | h | h
    · exact hb.ne' h
    · exact hl.ne' h
    · exact hd h
    · exact hg h
    · have hbound : top ≤ 128*(z-1)+l.val := calc
        top ≤ degree b i := htop
        _=degree l j := eq
        _ ≤ 128*(j.val-1)+l.val := hu
        _ ≤ 128*(z-1)+l.val := Nat.add_le_add_right
          (Nat.mul_le_mul_left 128 (Nat.sub_le_sub_right hz 1)) _
      exact (not_lt_of_ge hbound) h
  have h := screen_allPairs b l
  change (if b.val=0 ∨ l.val=0 ∨ b.val=l.val ∨ GoodPair b l ∨
      128*(z-1)+l.val < top then true else
      (List.range (z+1)).all fun y =>
        if y=0 ∨ degree l y < top then true else
          (List.range 7).all fun e =>
            decide ((degree l y+(128-b.val)*2^e)%128 ≠ 0 ∨
              (degree l y+(128-b.val)*2^e)/128=0 ∨
              a < (degree l y+(128-b.val)*2^e)/128 ∨
              weight ((degree l y+(128-b.val)*2^e)/128) ≠ 2^e ∨
              GoodPeak b l ((degree l y+(128-b.val)*2^e)/128) y))=true at h
  rw [if_neg stop,List.all_eq_true] at h
  have hjcheck := h j.val (List.mem_range.mpr (by omega))
  rw [if_neg (by omega),List.all_eq_true] at hjcheck
  obtain ⟨e,hew,hle⟩ := screen_weight_exponent i hi
  change weight i=2^e.val at hew
  have hecheck := hjcheck e.val (List.mem_range.mpr e.isLt)
  have hrestore : degree l j+(128-b.val)*2^e.val=128*i.val := by
    rw [←hew,←eq]
    exact screen_degree_restore b i hi
  have hdiv : (degree l j+(128-b.val)*2^e.val)/128=i.val := by rw [hrestore]; omega
  have hmod : (degree l j+(128-b.val)*2^e.val)%128=0 := by rw [hrestore]; omega
  simp only [decide_eq_true_eq,hdiv] at hecheck
  rcases hecheck with h | h | h | h | h
  · exact False.elim (h hmod)
  · exact False.elim (hi.ne' h)
  · exact False.elim (Nat.not_lt_of_ge him h)
  · exact False.elim (h hew)
  · exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
/-- Complete finite classification, preserving both numerical witnesses. -/
theorem checked_peak {b l i j : ℕ} (hb : 0  <  b) (hl : 0  <  l) (hd : b ≠ l)
    (hbn : b < 128) (hln : l < 128) (hi : 0  <  i) (hj : 0  <  j)
    (him : i ≤ if b < l then l else b) (hjm : j ≤ if b < l then b else l)
    (he : (128*(i)-(128-(b))*2^((i).factorization 2))=(128*(j)-(128-(l))*2^((j).factorization 2)))
    (ht1 : (128*(if b < l then l else b)-(128-(b))*2^((if b < l then l else b).factorization 2)) ≤ (128*(i)-(128-(b))*2^((i).factorization 2)))
    (ht2 : (128*(b)-(128-(l))*2^((b).factorization 2)) ≤ (128*(i)-(128-(b))*2^((i).factorization 2))) : (((b) % 2 = 1 ∨ (b) ≤ 16 ∨ (b) = 32 ∨ ((b) = 38 ∧ (l) = 48) ∨
    ((b) = 74 ∧ (l) = 80) ∨ ((b) = 86 ∧ ((l) = 88 ∨ (l) = 96)) ∨
    ((b) = 88 ∧ (l) = 96) ∨ ((b) = 110 ∧ (l) = 112)) ∨ ((b) = 40 ∧ (l) = 64 ∧ (i) = 48 ∧ (j) = 38) ∨
    ((b) = 64 ∧ (((l) = 40 ∧ (i) = 35 ∧ (j) = 40) ∨ ((l) = 52 ∧ (i) = 39 ∧ (j) = 48)))) := by
  have hin : i < 128 := by split_ifs at him <;> omega
  have hjn : j < 128 := by split_ifs at hjm <;> omega
  exact screen_checked (b:=⟨b,hbn⟩) (l:=⟨l,hln⟩) (i:=⟨i,hin⟩) (j:=⟨j,hjn⟩)
    hb hl hd hi hj him hjm he ht1 ht2

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1 OMA.R_oeis_a350520_R1_H2_R1
namespace OMA.A350520.Degree128

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private lemma screen_D_strict {k b s j : ℕ} (h : s  <  b) (hb : b  <  2^k) (hj : 0  <  j) :
    (2^k*(j)-(2^k-(s))*2^((j).factorization 2))  <  (2^k*(j)-(2^k-(b))*2^((j).factorization 2)) := by
  obtain ⟨e,_,⟨u,rfl⟩,hu⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  rw [degree_at_index (h.trans hb).le hu,degree_at_index hb.le hu]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
/-- The classified peak witnesses retain their original polynomial support. -/
theorem tail_patterns_supported {b : ℕ} {f g u v : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (hfu : f=X^128+u) (hgv : g=X^128+v)
    (hcol : f.comp f=g.comp g) (hb : 0  <  b) (hdeg : (f-g).natDegree=b)
    (hlo : 0  <  v.natDegree) (hord : v.natDegree ≤ u.natDegree)
    (hu : u.natDegree < 128) :
    ∃ i∈u.support, ∃ j∈(f-g).support, (((b) % 2 = 1 ∨ (b) ≤ 16 ∨ (b) = 32 ∨ ((b) = 38 ∧ (v.natDegree) = 48) ∨
    ((b) = 74 ∧ (v.natDegree) = 80) ∨ ((b) = 86 ∧ ((v.natDegree) = 88 ∨ (v.natDegree) = 96)) ∨
    ((b) = 88 ∧ (v.natDegree) = 96) ∨ ((b) = 110 ∧ (v.natDegree) = 112)) ∨ ((b) = 40 ∧ (v.natDegree) = 64 ∧ (i) = 48 ∧ (j) = 38) ∨
    ((b) = 64 ∧ (((v.natDegree) = 40 ∧ (i) = 35 ∧ (j) = 40) ∨ ((v.natDegree) = 52 ∧ (i) = 39 ∧ (j) = 48)))) ∧
      ((v.natDegree < b ∧ u.natDegree=b) ∨
        (b < v.natDegree ∧ u.natDegree=v.natDegree)) := by
  have he := collision_peak_identity (k:=7) hfu hcol
  change u.comp f-u.comp g=(f-g).comp g-(f-g).comp (X^128) at he
  have hz : f-g = u-v := by rw [hfu,hgv]; ring
  have hvw : (g-X^(128)).natDegree = v.natDegree := by rw [hgv,add_sub_cancel_left]
  have hun : u  ≠  0 := by rintro rfl; simp at hord; omega
  have hvn : v  ≠  0 := by rintro rfl; simp at hlo
  have hhn : f-g  ≠  0 := by intro e; rw [e,natDegree_zero] at hdeg; omega
  have hbn : b < 128 := by rw [←hdeg]; exact hf.natDegree_sub_lt (by positivity) hg
  obtain ⟨i,hi,hip,hw,hmax⟩ := peak_index (k:=7) hf hg hdeg hb hbn (hlo.trans_le hord)
  obtain ⟨j,hj,hjp,hr,hmax'⟩ := peak_index (k:=7) hg (isMonicOfDegree_X_pow (ZMod 2) (128)) hvw hlo
    (hord.trans_lt hu) (show 0  <  (f-g).natDegree by omega)
  simp only [show (2:ℕ)^7=128 by decide] at hw hmax hr hmax'
  have hpeak : (128*(i)-(128-(b))*2^((i).factorization 2)) = (128*(j)-(128-(v.natDegree))*2^((j).factorization 2)) := by rw [←hw,←hr,he]
  have hi' := le_natDegree_of_mem_supp _ hi
  have hj' := le_natDegree_of_mem_supp _ hj
  have topu := hmax _ (natDegree_mem_support_of_nonzero hun) (hlo.trans_le hord)
  have toph := hmax' _ (natDegree_mem_support_of_nonzero hhn) (show 0  <  (f-g).natDegree by omega)
  rw [hdeg,← hpeak] at toph
  by_cases hl : v.natDegree < u.natDegree
  · have hub : u.natDegree=b := by
      rw [hz,natDegree_sub_eq_left_of_natDegree_lt hl] at hdeg
      exact hdeg
    have hjs : j ≤ v.natDegree := by
      by_contra! hx
      have hjnz := mem_support_iff.mp hj
      rw [hz,coeff_sub,coeff_eq_zero_of_natDegree_lt hx,sub_zero] at hjnz
      have hh := hmax j (mem_support_iff.mpr hjnz) hjp
      rw [hpeak] at hh
      have hsmall : v.natDegree < b := hl.trans_eq hub
      exact (Nat.not_le_of_lt (screen_D_strict (k:=7) hsmall hbn hjp)) hh
    have hfalse : ¬b < v.natDegree := by omega
    have hgnum : (((b) % 2 = 1 ∨ (b) ≤ 16 ∨ (b) = 32 ∨ ((b) = 38 ∧ (v.natDegree) = 48) ∨
    ((b) = 74 ∧ (v.natDegree) = 80) ∨ ((b) = 86 ∧ ((v.natDegree) = 88 ∨ (v.natDegree) = 96)) ∨
    ((b) = 88 ∧ (v.natDegree) = 96) ∨ ((b) = 110 ∧ (v.natDegree) = 112)) ∨ ((b) = 40 ∧ (v.natDegree) = 64 ∧ (i) = 48 ∧ (j) = 38) ∨
    ((b) = 64 ∧ (((v.natDegree) = 40 ∧ (i) = 35 ∧ (j) = 40) ∨ ((v.natDegree) = 52 ∧ (i) = 39 ∧ (j) = 48)))) := checked_peak hb hlo (by omega)
      hbn (hord.trans_lt hu) hip hjp
      (by rw [if_neg hfalse]; exact hi'.trans_eq hub)
      (by rw [if_neg hfalse]; exact hjs) hpeak
      (by rw [if_neg hfalse]; simpa only [hub] using topu) toph
    exact ⟨i,hi,j,hj,hgnum,Or.inl ⟨hl.trans_eq hub,hub⟩⟩
  · have huv : u.natDegree=v.natDegree := by omega
    have hmono (p : (ZMod 2)[X]) (hnp : p ≠ 0) : p.Monic := P_monic p hnp
    have hlt := (show IsMonicOfDegree u v.natDegree from ⟨huv,hmono u hun⟩).natDegree_sub_lt
      hlo.ne' (show IsMonicOfDegree v v.natDegree from ⟨rfl,hmono v hvn⟩)
    rw [←hz,hdeg] at hlt
    have hgnum : (((b) % 2 = 1 ∨ (b) ≤ 16 ∨ (b) = 32 ∨ ((b) = 38 ∧ (v.natDegree) = 48) ∨
    ((b) = 74 ∧ (v.natDegree) = 80) ∨ ((b) = 86 ∧ ((v.natDegree) = 88 ∨ (v.natDegree) = 96)) ∨
    ((b) = 88 ∧ (v.natDegree) = 96) ∨ ((b) = 110 ∧ (v.natDegree) = 112)) ∨ ((b) = 40 ∧ (v.natDegree) = 64 ∧ (i) = 48 ∧ (j) = 38) ∨
    ((b) = 64 ∧ (((v.natDegree) = 40 ∧ (i) = 35 ∧ (j) = 40) ∨ ((v.natDegree) = 52 ∧ (i) = 39 ∧ (j) = 48)))) := checked_peak hb hlo hlt.ne
      hbn (hord.trans_lt hu) hip hjp
      (by rw [if_pos hlt]; exact hi'.trans_eq huv)
      (by rw [if_pos hlt]; exact hj'.trans_eq hdeg) hpeak
      (by rw [if_pos hlt]; simpa only [huv] using topu) toph
    exact ⟨i,hi,j,hj,hgnum,Or.inr ⟨hlt,huv⟩⟩


end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1 OMA.R_oeis_a350520_R1_H2_R1

namespace OMA.A350520.Degree128

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma nondiff_binary_monic {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic :=
  (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) p.leadingCoeff |>.resolve_left
    (leadingCoeff_ne_zero.mpr hp)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private lemma nondiff_deriv_bounded {b : ℕ} (hb : 0 < b) (f : (ZMod 2)[X])
    (hs : ∀ j ∈ f.support, Odd j → j ≤ b) : f.derivative.natDegree < b := by
  suffices f.derivative.natDegree ≤ b-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_derivative]
  rcases Nat.even_or_odd (i+1) with ⟨t,ht⟩ | hodd
  · have hx : (i : ZMod 2)+1 = 0 := by
      rw [← Nat.cast_add_one, ht, Nat.cast_add, CharTwo.add_self_eq_zero]
    rw [hx, mul_zero]
  · have hnot : i+1 ∉ f.support := by intro h; have := hs _ h hodd; omega
    rw [notMem_support_iff.mp hnot, zero_mul]

/- The chain rule makes the two nonzero derivatives have the same degree. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem derivative_degree_eq {k : ℕ} {f g : (ZMod 2)[X]}
    (hf : f.natDegree = 2^k) (hg : g.natDegree = 2^k)
    (hdf : f.derivative ≠ 0) (he : f.comp f = g.comp g) :
    g.derivative ≠ 0 ∧ f.derivative.natDegree = g.derivative.natDegree := by
  let p := f.derivative
  let q := g.derivative
  have chain : p * p.comp f = q * q.comp g := by
    simpa only [derivative_comp] using congrArg derivative he
  have nz (r v : (ZMod 2)[X]) (hr : r ≠ 0) (hv : v.natDegree = 2^k) : r.comp v ≠ 0 := by
    intro hh
    rcases comp_eq_zero_iff.mp hh with h | h
    · exact hr h
    · have := congrArg natDegree h.2
      simp [hv] at this
  have p0 : p ≠ 0 := hdf
  have pf0 := nz p f p0 hf
  have nzprod : p * p.comp f ≠ 0 := mul_ne_zero p0 pf0
  have q0 : q ≠ 0 := by intro h; rw [chain,h,zero_mul] at nzprod; contradiction
  have qg0 := nz q g q0 hg
  refine ⟨q0, ?_⟩
  have h := congrArg natDegree chain
  simp only [natDegree_mul p0 pf0, natDegree_mul q0 qg0, natDegree_comp, hf,hg] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (2^k))
  simpa only [Nat.mul_succ, Nat.add_comm] using h

/- A positive difference degree in a separable binary compositional-square
collision cannot be odd. This does not require a lower-half bound on b. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem collision_difference_not_odd {k b : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f (2^k)) (hg : IsMonicOfDegree g (2^k))
    (hd : (f-g).natDegree = b) (hb : 0 < b)
    (hdf : f.derivative ≠ 0) (he : f.comp f = g.comp g) : ¬ Odd b := by
  intro hodd
  have hbn : b < 2^k := hd ▸ hf.natDegree_sub_lt (by positivity) hg
  have hpf : ∀ j : ℕ, 0 < j → (f^j-g^j).natDegree =
      2^k*j-(2^k-b)*2^(j.factorization 2) :=
    fun _ hj => power_difference_degree hf hg hd hb hbn hj
  have hpBound : f.derivative.natDegree < b := nondiff_deriv_bounded hb f (fun j hj ho =>
    (collision_support hb hbn hg.1 hd he hpf
      (j := j) (by obtain ⟨z,hz⟩ := ho; omega) hj).1 ho)
  obtain ⟨hq0, hdeg⟩ := derivative_degree_eq hf.1 hg.1 hdf he
  have hcoeff : f.derivative.coeff (b-1) = g.derivative.coeff (b-1) := by
    by_cases htop : f.derivative.natDegree = b-1
    · have htop' : g.derivative.natDegree = b-1 := hdeg.symm.trans htop
      rw [←htop, (nondiff_binary_monic hdf).coeff_natDegree]
      rw [htop, ←htop', (nondiff_binary_monic hq0).coeff_natDegree]
    · have hpLt : f.derivative.natDegree < b-1 := by omega
      have hqLt : g.derivative.natDegree < b-1 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hpLt, coeff_eq_zero_of_natDegree_lt hqLt]
  have hzero : (f-g).derivative.coeff (b-1) = 0 := by
    rw [derivative_sub, coeff_sub, hcoeff, sub_self]
  have hfg0 : f-g ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    omega
  have hone : (f-g).derivative.coeff (b-1) = 1 := by
    rw [coeff_derivative, ←Nat.cast_add_one, show b-1+1=b by omega,
      ←hd, (nondiff_binary_monic hfg0).coeff_natDegree, hd, hodd.natCast_zmod_two, one_mul]
  rw [hzero] at hone
  exact zero_ne_one hone

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem odd_tail {f : (ZMod 2)[X]} (hdf : f.derivative=1) {i : ℕ}
    (hi : i=35 ∨ i=39) : i ∉ (f-X^128).support := by
  rcases hi with rfl|rfl
  · have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 34) hdf
    norm_num [coeff_derivative] at h
    rw [show (35:ZMod 2)=1 by decide,mul_one,coeff_one,if_neg (by decide)] at h
    exact notMem_support_iff.mpr (by simpa [coeff_sub,coeff_X_pow] using h)
  · have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 38) hdf
    norm_num [coeff_derivative] at h
    rw [show (39:ZMod 2)=1 by decide,mul_one,coeff_one,if_neg (by decide)] at h
    exact notMem_support_iff.mpr (by simpa [coeff_sub,coeff_X_pow] using h)

/- All remaining arithmetic peak possibilities contradict the input coefficients. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem reject_peak {f g u v : (ZMod 2)[X]} {b i j : ℕ} (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (he : f.comp f=g.comp g) (df : f.derivative≠0)
    (hd : (f-g).natDegree=b) (hb : 0<b) (hu : u=f-X^128) (hv : v=g-X^128)
    (hi : i∈u.support) (hj : j∈(f-g).support)
    (c : (b%2=1 ∨ b≤16 ∨ b=32 ∨ (b=38 ∧ v.natDegree=48) ∨
      (b=74 ∧ v.natDegree=80) ∨ (b=86 ∧ (v.natDegree=88 ∨ v.natDegree=96)) ∨
      (b=88 ∧ v.natDegree=96) ∨ (b=110 ∧ v.natDegree=112)) ∨
      (b=40 ∧ v.natDegree=64 ∧ i=48 ∧ j=38) ∨
      (b=64 ∧ ((v.natDegree=40 ∧ i=35 ∧ j=40) ∨ (v.natDegree=52 ∧ i=39 ∧ j=48))))
    (order : (v.natDegree<b ∧ u.natDegree=b) ∨ (b<v.natDegree ∧ u.natDegree=v.natDegree)) : False := by
  subst u v
  have der (h : b≤64) := OMA.R_oeis_a350520_R1_H2_R1.small_derivative_one (k:=7)
    hf hg hd hb (by norm_num; omega) df he
  rcases c with (odd | small | eq32 | ⟨eq38,_⟩ | ⟨eq74,l⟩ | ⟨eq86,l|l⟩ | ⟨eq88,l⟩ | ⟨eq110,l⟩) |
    ⟨eq40,_,_,rfl⟩ | ⟨eq64,(⟨_,eqi,_⟩|⟨_,eqi,_⟩)⟩
  · exact collision_difference_not_odd (k:=7) hf hg hd hb df he (Nat.odd_iff.mpr odd)
  · exact exclude_difference_le16 hf hg hd hb small df he
  · exact exclude_difference32 hf hg (hd.trans eq32) df he
  · exact exclude38 hf hg (hd.trans eq38) (der (by omega)).1 (der (by omega)).2 he
  · exact exclude74_80 hf hg (hd.trans eq74) (by omega) l.le he
  · exact exclude86_88 hf hg (hd.trans eq86) (by omega) l.le he
  · exact exclude86_96 hf hg (hd.trans eq86) (by omega) l.le he
  · exact exclude88_96 hf hg (hd.trans eq88) (by omega) l he
  · exact exclude110_112 hf hg (hd.trans eq110) (by omega) l.le he
  · exact exclude_peak40 hf hg (hd.trans eq40) (der (by omega)).1 (der (by omega)).2 he hj
  · exact odd_tail (der (by omega)).1 (Or.inl eqi) hi
  · exact odd_tail (der (by omega)).1 (Or.inr eqi) hi

/- Any collision of monic binary polynomials of degree 128 has constant difference. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem degree128_from64
    (small : ∀ f g : (ZMod 2)[X], IsMonicOfDegree f 64 → IsMonicOfDegree g 64 →
      f.comp f=g.comp g → (f-g).natDegree=0)
    (f g : (ZMod 2)[X]) (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
    (he : f.comp f=g.comp g) : (f-g).natDegree=0 := by
  have ordered {f g : (ZMod 2)[X]} (hf : IsMonicOfDegree f 128) (hg : IsMonicOfDegree g 128)
      (df : f.derivative≠0) (dg : g.derivative≠0) (he : f.comp f=g.comp g)
      (hord : (g-X^128).natDegree≤(f-X^128).natDegree) : (f-g).natDegree=0 := by
    by_contra hn
    let b := (f-g).natDegree
    have hb : 0<b := Nat.pos_of_ne_zero hn
    let u := f-X^128
    let v := g-X^128
    have hfu : f=X^128+u := by dsimp [u]; ring
    have hgv : g=X^128+v := by dsimp [v]; ring
    have hv : 0<v.natDegree := by
      by_contra! h
      have hh := eq_C_of_natDegree_eq_zero (show v.natDegree=0 by omega)
      apply dg
      rw [hgv,hh,derivative_add,derivative_C,add_zero,derivative_pow]
      norm_num [derivative_X]
      decide
    have hu : u.natDegree<128 := hf.natDegree_sub_X_pow (by decide)
    obtain ⟨i,hi,j,hj,hc,ho⟩ := tail_patterns_supported hf hg hfu hgv he hb (b:=b) rfl hv hord hu
    exact reject_peak hf hg he df rfl hb (u:=u) (v:=v) rfl rfl hi hj hc ho
  by_cases hdf : f.derivative=0
  · apply inseparable_descent (by decide : 0<128) ⟨hf.2,hf.1⟩ ⟨hg.2,hg.1⟩ he hdf
    intro p hp q hq hc
    exact small p q ⟨hp.2,hp.1⟩ ⟨hq.2,hq.1⟩ hc
  have hdg := (derivative_degree_eq (k:=7) hf.1 hg.1 hdf he).1
  rcases Nat.le_total (g-X^128).natDegree (f-X^128).natDegree with h|h
  · exact ordered hf hg hdf hdg he h
  · rw [←natDegree_neg (f-g),neg_sub]
    exact ordered hg hf hdg hdf he.symm h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem degree128_collision (f g : (ZMod 2)[X]) (hf : IsMonicOfDegree f 128)
    (hg : IsMonicOfDegree g 128) (he : f.comp f=g.comp g) : (f-g).natDegree=0 :=
  degree128_from64 OMA.R_oeis_a350520_R1_H2_R1.degree64_collision f g hf hg he

/- Number of distinct self-compositions of monic degree-128 polynomials over the binary field. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem image_count_128 : OMA.S_oeis_a350520.a 128 =
    340282366920938463454151235394913435648 :=
  (even_image_of_classification 63 degree128_collision).trans (by decide)

end OMA.A350520.Degree128

open Polynomial OMA.R_oeis_a350520_R1
namespace OMA.R_oeis_a350520_R1_H2_R1

/-- Exclude a collision of sparse polynomials of the form X plus a polynomial
in X². Their formal derivatives are both one. -/
def H1 : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∀ f g : (ZMod 2)[X],
    IsMonicOfDegree f (2^k) → IsMonicOfDegree g (2^k) →
    ∀ b : ℕ, (f-g).natDegree = b → 0 < b → b < 2^k →
    (∀ p : (ZMod 2)[X], p = f ∨ p = g → ∀ j ∈ p.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b)) → f.derivative = 1 → g.derivative = 1 →
    f.comp f ≠ g.comp g

/-- Exclude collisions with a nonconstant derivative. It suffices to consider
sparse pairs whose difference has degree strictly greater than half the degree. -/
def H2 : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∀ f g : (ZMod 2)[X],
    IsMonicOfDegree f (2^k) → IsMonicOfDegree g (2^k) →
    ∀ b : ℕ, (f-g).natDegree = b → b < 2^k → 2^k < 2*b →
    (∀ p : (ZMod 2)[X], p = f ∨ p = g → ∀ j ∈ p.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b)) → f.derivative ≠ 0 →
    ¬(f.derivative = 1 ∧ g.derivative = 1) → f.comp f ≠ g.comp g

theorem main : H1 → H2 → OMA.R_oeis_a350520_R1.H2 := by
  intro hone hlarge k hk f g hfm hfn hgm hgn hdn he
  by_cases h7 : k=7
  · subst k
    exact OMA.A350520.Degree128.degree128_collision f g ⟨hfn,hfm⟩ ⟨hgn,hgm⟩ he
  by_cases hsmall : k < 7
  · have hmax : k ≤ 6 := by omega
    by_cases ha : k=6
    · subst k; exact degree64_collision f g ⟨hfn,hfm⟩ ⟨hgn,hgm⟩ he
    · have hs : 2^k ∈ [4,8,16,32] := by interval_cases k <;> first | decide | omega
      exact through_degree32 (2^k) hs f g ⟨hfn,hfm⟩ ⟨hgn,hgm⟩ he
  have hk8 : 8 ≤ k := by omega
  by_contra hb'
  let b := (f-g).natDegree
  have hb : 0 < b := Nat.pos_of_ne_zero hb'
  have hf : IsMonicOfDegree f (2^k) := ⟨hfn,hfm⟩
  have hg : IsMonicOfDegree g (2^k) := ⟨hgn,hgm⟩
  have hbn : b < 2^k := hf.natDegree_sub_lt (by positivity) hg
  have hgb : (g-f).natDegree = b := by
    rw [← natDegree_neg (g-f),neg_sub]
  have sparse {u v : (ZMod 2)[X]} (hu : IsMonicOfDegree u (2^k))
      (hv : IsMonicOfDegree v (2^k)) (hd : (u-v).natDegree = b)
      (he' : u.comp u = v.comp v) : ∀ j ∈ u.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) :=
    fun _ hj hp => collision_support hb hbn hv.1 hd he'
      (fun _ hi => power_difference_degree hu hv hd hb hbn hi) hp hj
  have sf := sparse hf hg rfl he
  have sg := sparse hg hf hgb he.symm
  have both (p : (ZMod 2)[X]) (h : p = f ∨ p = g) : ∀ j ∈ p.support, 0 < j →
      (Odd j → j ≤ b) ∧ ((∀ s : ℕ, j ≠ 2^s) → 2*j < 3*b) := by
    rcases h with rfl | rfl
    · exact sf
    · exact sg
  by_cases hu : f.derivative = 1 ∧ g.derivative = 1
  · exact hone k hk8 f g hf hg b rfl hb hbn both hu.1 hu.2 he
  · have hgt : 2^k < 2*b := Nat.lt_of_not_ge (fun hhalf =>
      hu (small_derivative_one hf hg rfl hb hhalf hdn he))
    exact hlarge k hk8 f g hf hg b rfl hbn hgt both hdn hu he

end OMA.R_oeis_a350520_R1_H2_R1
