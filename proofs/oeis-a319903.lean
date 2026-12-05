import OMAStatements.S_oeis_a319903

-- Credit: @l0rinc

/-!
# Inversions of ordinary and absolute eighth powers modulo an odd prime

This proves both of Zhi-Wei Sun's conjectures recorded in OEIS A319903.
For half-groups of even order, pair the fibers and compare with the known
folded fourth-power signs. When the prime is one modulo sixteen, use
Eisenstein's floor-sum sign and a norm over roots of unity to evaluate the
remaining sign. For half-groups of odd order, cubing the folded squaring
permutation preserves its sign. Passing to ordinary residues introduces the
quadratic excess, evaluated by the signed Dirichlet class-number formula.

Each section credits the earlier results it uses. Fedor Petrov discussed
the ordinary p ≡ 1 (mod 8) case in https://mathoverflow.net/questions/335562.
-/

/-!
# Eighth powers, absolute residues and the quadratic excess

For primes congruent to one modulo four, comparing orbits of the folded
fourth-power map yields the ordinary signs and all folded signs except the
one modulo sixteen case, where fusion of fibers requires a separate count.
For primes congruent to three modulo four, folded squaring is a permutation.
Unfolding its third iterate gives an ordinary sign expressed by the quadratic
excess. Dirichlet's formula identifies that excess with the reduced-form count.

Source: Zhi-Wei Sun's conjectures in https://oeis.org/A319903 .
-/

namespace A319903Steps
open OMA.S_oeis_a319903

/-- When eight divides the half-order, the folded eighth-power inversion sign is positive. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 16 = 1 → N' p % 2 = 0

/-- Dirichlet's quadratic excess for primes congruent to seven modulo eight. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 7 →
    (∑ x ∈ Finset.Icc 1 ((p - 1) / 2), jacobiSym (x : ℤ) p) = (h p : ℤ)

/-- In a half-group of even order, comparing fibers with those of the folded
fourth-power map gives ordinary parity and the indicated folded parities. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime →
    (p % 8 = 1 → (N p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p])) ∧
    (p % 8 = 5 → N p % 2 = (p - 5) / 8 % 2 ∧ N' p % 2 = (p + 1) / 8 % 2) ∧
    (p % 16 = 9 → (N' p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p]))

/-- In a half-group of odd order, ordinary parity is controlled by the
quadratic excess and the folded sign is the sign of squaring. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 →
    N' p % 2 = (p + 1) / 8 % 2 ∧ (p % 8 = 3 → N p % 2 = 0) ∧
      (p % 8 = 7 → (2 * (N p : ℤ) -
        ((∑ x ∈ Finset.Icc 1 ((p - 1) / 2), jacobiSym (x : ℤ) p) + 1)) % 4 = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a319903.main := by
  intro h1 h2 h3 h4 p hp hne
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hne)
  obtain ⟨hc1, hc5, hc9⟩ := h3 p hp
  refine ⟨⟨hc1, fun h => (h4 p hp (by omega)).2.1 h, fun h => (hc5 h).1, ?_⟩, hc9, ?_⟩
  · intro h7
    have hx := (h4 p hp (by omega)).2.2 h7
    rw [h2 p hp h7] at hx
    omega
  · intro hn
    rcases (show p % 16 = 1 ∨ p % 8 = 5 ∨ p % 4 = 3 by omega) with ha | ha | ha
    · rw [h1 p hp ha]
      omega
    · exact (hc5 ha).2
    · exact (h4 p hp ha).1

end A319903Steps

section

/-!
# The octic folded-inversion parity for primes congruent to 1 modulo 16

This proves the corresponding infinite case of Zhi-Wei Sun's second conjecture
in OEIS A319903. Conjecture source: https://oeis.org/A319903 .

The cyclic group of exponents is partitioned into the equal fibers of the
folded eighth-power map. Orient the cross-fiber edges by representatives of
reciprocal ratios. Eisenstein's lemma gives the sign associated with each
ratio and the product over primitive roots computes their combined sign.

The elementary residue lemmas are adapted from Ben McIlwain’s merged A319894 proof.
-/

namespace A319903Proof
open Finset

/-- Representatives of the nontrivial reciprocal pairs of exponents for p = 16t+1. -/
def octicReps (t : ℕ) := (Ico 1 (4*t)).filter fun i => ¬ t ∣ i

private theorem prod_one_minus_powers {K : Type*} [Field K] {m : ℕ} {z : K}
    (hm : 0 < m) (hz : IsPrimitiveRoot z m) :
    ∏ i ∈ Ico 1 m, (1-z^i) = m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [Finset.prod_Ico_eq_prod_range]
  simpa [add_comm] using hz.prod_one_sub_pow_eq_order

private theorem prod_nonkernel {K : Type*} [Field K] {t : ℕ} (ht : 0<t) {z : K}
    (hz : IsPrimitiveRoot z (8*t)) (h8 : (8:K)≠0) :
    ∏ i ∈ (Ico 1 (8*t)).filter (fun i => ¬ t ∣ i), (1-z^i) = t := by
  let s := Ico 1 (8*t)
  have whole := prod_one_minus_powers (by omega : 0<8*t) hz
  have hzt : IsPrimitiveRoot (z^t) 8 := by
    convert hz.pow_of_dvd (by omega : t≠0) (dvd_mul_left t 8) using 1
    simp [Nat.mul_div_cancel _ ht]
  have small := prod_one_minus_powers (by decide : 0<8) hzt
  have form : ∏ i ∈ s.filter (t ∣ ·), (1-z^i) =
      ∏ j ∈ Ico 1 8, (1-(z^t)^j) := by
    symm
    apply prod_bij (fun j _ => t*j)
    · intro j hj
      obtain ⟨lj,uj⟩ := mem_Ico.mp hj
      apply mem_filter.mpr
      exact ⟨mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩, dvd_mul_right ..⟩
    · intro a ha b hb e
      exact Nat.eq_of_mul_eq_mul_left ht e
    · intro i hi
      obtain ⟨hi,⟨j,rfl⟩⟩ := mem_filter.mp hi
      obtain ⟨li,ui⟩ := mem_Ico.mp hi
      exact ⟨j,mem_Ico.mpr ⟨by by_contra! e; interval_cases j; simp at li,by nlinarith⟩,rfl⟩
    · intro j hj
      rw [pow_mul]
  rw [small] at form
  have hsplit := Finset.prod_filter_mul_prod_filter_not s (fun i => t ∣ i) (fun i => 1-z^i)
  rw [form] at hsplit
  change _ = ∏ i ∈ Ico 1 (8*t), (1-z^i) at hsplit
  rw [whole, Nat.cast_mul, Nat.cast_ofNat] at hsplit
  exact mul_left_cancel₀ h8 hsplit

private theorem octic_rep_bounds {t k : ℕ} (hk : k∈octicReps t) :
    0<k ∧ k<4*t ∧ ¬t∣k := by
  simpa [octicReps, Nat.succ_le_iff, and_assoc] using hk

private theorem reverse_mem {m k : ℕ} (ht : 0 < m) (hk : k∈octicReps m) :
    4*m-k ∈ octicReps m := by
  obtain ⟨hk1,hk2,hd⟩ := octic_rep_bounds hk
  apply mem_filter.mpr
  refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  intro h
  exact hd ((Nat.dvd_sub_iff_right (by omega : k ≤ 4*m) (dvd_mul_left m 4)).mp h)

private theorem octic_sum_reps {t : ℕ} (ht : 0<t) :
    ∑ x ∈ octicReps t, x = 2*t*(octicReps t).card := by
  let s := octicReps t
  have h : ∑ i ∈ s, (4*t-i) = ∑ i ∈ s,i := by
    apply sum_bij (fun i _ => 4*t-i)
    · intro i hi; exact reverse_mem ht hi
    · intro i hi j hj he
      have := (octic_rep_bounds hi).2.1; have := (octic_rep_bounds hj).2.1; omega
    · intro j hj
      have := (octic_rep_bounds hj).2.1
      exact ⟨4*t-j,reverse_mem ht hj, by omega⟩
    · intros; rfl
  have h2 : (∑ i ∈ s, i) + (∑ i ∈ s, (4*t-i)) = s.card * (4*t) := by
    rw [← sum_add_distrib]
    apply Finset.sum_const_nat
    intro i hi
    have := (octic_rep_bounds hi).2.1
    omega
  change ∑ i ∈ s, i = 2*t*s.card
  rw [h] at h2
  nlinarith [h2]

/-- The product of the nontrivial reciprocal representatives has square
controlled by the index and the product of the representatives themselves. -/
theorem octic_product_square {K : Type*} [Field K] {t : ℕ} (ht : 0<t) {z : K}
    (hz : IsPrimitiveRoot z (8*t)) (h8 : (8:K)≠0) :
    (∏ k ∈ octicReps t, (1-z^k))^2 =
      (-1:K)^(octicReps t).card * (t:K) * z^(2*t*(octicReps t).card) := by
  let s := octicReps t
  let b := s.image (fun k => 8*t-k)
  have hb {k} : k ∈ b ↔ 4*t < k ∧ k < 8*t ∧ ¬t∣k := by
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2,h3⟩ := octic_rep_bounds hj
      refine ⟨by omega, by omega, ?_⟩
      exact fun h => h3 ((Nat.dvd_sub_iff_right (by omega : j ≤ 8*t) (dvd_mul_left t 8)).mp h)
    · rintro ⟨h1,h2,h3⟩
      refine mem_image.mpr ⟨8*t-k,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,?_⟩,by omega⟩
      exact fun h => h3 ((Nat.dvd_sub_iff_right (by omega : k ≤ 8*t) (dvd_mul_left t 8)).mp h)
  have hdisj : Disjoint s b := by
    rw [Finset.disjoint_left]
    intro k hs hb'
    have := (octic_rep_bounds hs).2.1
    have := (hb.mp hb').1
    omega
  have hwhole : s ∪ b = (Ico 1 (8*t)).filter fun k => ¬t∣k := by
    ext k
    rw [Finset.mem_union, hb, mem_filter,mem_Ico]
    change (k∈octicReps t ∨ _) ↔ _
    rw [octicReps, mem_filter,mem_Ico]
    have : t ∣ 4*t := dvd_mul_left t 4
    constructor
    · rintro (⟨⟨h1,h2⟩,hh⟩ | ⟨h1,h2,hh⟩) <;> exact ⟨⟨by omega,by omega⟩,hh⟩
    · rintro ⟨⟨h1,h2⟩,hh⟩
      have hne : k≠4*t := by rintro rfl; contradiction
      by_cases k<4*t
      · exact Or.inl ⟨⟨h1,by omega⟩,hh⟩
      · exact Or.inr ⟨by omega,h2,hh⟩
  have inv : ∀ k ∈ s, z^(8*t-k)*z^k = 1 := by
    intro k hk
    have := (octic_rep_bounds hk).2.1
    rw [← pow_add,show 8*t-k+k=8*t by omega,hz.pow_eq_one]
  have hprod : (∏ k ∈ b, (1-z^k))*(∏ k ∈ s,z^k) =
      (-1:K)^s.card * (∏ k ∈ s, (1-z^k)) := by
    dsimp only [b]
    rw [prod_image (fun i hi j hj h => by
      have := (octic_rep_bounds hi).2.1; have := (octic_rep_bounds hj).2.1; omega)]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    simp only [sub_mul, one_mul, inv i hi]
    ring
  have htotal := prod_nonkernel ht hz h8
  rw [← hwhole,prod_union hdisj] at htotal
  have hdbl : (-1:K)^s.card * (-1:K)^s.card=1 := by rw [← mul_pow]; simp
  have hzprod : ∏ k ∈ s,z^k = z^(2*t*s.card) := by
    rw [Finset.prod_pow_eq_pow_sum, octic_sum_reps ht]
  rw [hzprod] at hprod
  change (∏ k ∈ s, (1-z^k))^2 = _
  linear_combination
    (-1:K)^s.card * z^(2*t*s.card) * htotal -
    (-1:K)^s.card * (∏ k ∈ s,(1-z^k)) * hprod -
    (∏ k ∈ s,(1-z^k))^2 * hdbl

/-- The reciprocal-pair product has quadratic character +1 when p = 16t+1. -/
theorem octic_product_euler {p t : ℕ} [Fact p.Prime] (ht : 0<t) (hp : p=16*t+1)
    {z : ZMod p} (hz : IsPrimitiveRoot z (8*t)) :
    (∏ k ∈ octicReps t, (1-z^k))^(p/2) = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by norm_num at h ⊢; exact h)
    have := Nat.le_of_dvd (by decide : 0<2) h'
    omega
  have h8 : (8 : ZMod p)≠0 := by
    have : (2:ZMod p)^3≠0 := pow_ne_zero _ h2
    norm_num at this ⊢; exact this
  have htt : (16:ZMod p)*(t:ZMod p) = -1 := by
    have h : ((16*t+1:ℕ):ZMod p)=0 := by rw [←hp]; simp
    push_cast at h
    linear_combination h
  have hf := ZMod.pow_card_sub_one_eq_one (a := (2:ZMod p)) h2
  have h16 : (16:ZMod p)^(4*t)=1 := by
    rw [show (16:ZMod p)=(2:ZMod p)^4 by norm_num, ← pow_mul]
    convert hf using 2 <;> omega
  have htp : (t:ZMod p)^(4*t) = 1 := by
    have h := congrArg (fun y : ZMod p => y^(4*t)) htt
    simp only [mul_pow, h16,one_mul] at h
    rw [show 4*t=2*(2*t) by ring, pow_mul] at h ⊢
    simpa using h
  have hw := octic_product_square ht hz h8
  rw [show p/2=2*(4*t) by omega, pow_mul, hw, mul_pow, mul_pow, htp, mul_one]
  rw [← pow_mul, ← pow_mul, show (octicReps t).card*(4*t) =
        2*(2*t*(octicReps t).card) by ring,
      show (2*t*(octicReps t).card)*(4*t) = (8*t)*(t*(octicReps t).card) by ring,
      pow_mul, pow_mul z (8*t), hz.pow_eq_one]
  simp

end A319903Proof

namespace A319903Proof
open Finset

private def orderEndpoints (e : ℕ × ℕ) : ℕ × ℕ :=
  if e.1 < e.2 then e else e.swap

private theorem endpoints_eq {a b : ℕ × ℕ} (h : orderEndpoints a = orderEndpoints b) :
    a=b ∨ a=b.swap := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  unfold orderEndpoints at h
  split at h <;> split at h <;> simp_all [Prod.ext_iff, and_comm]

/-- Compare an inversion count with any orientation of the unordered pairs
on which the labels differ. Each reversal contributes one sign. -/
theorem orientation_formula {β : Type*} [DecidableEq β]
    (S : Finset ℕ) (D : Finset β) (E : β → ℕ × ℕ) (f : ℕ → ℕ)
    (valid : ∀ b∈D, (E b).1 ∈ S ∧ (E b).2 ∈ S ∧ f (E b).1 ≠ f (E b).2)
    (unique : ∀ b ∈ D, ∀ c ∈ D, E b = E c ∨ E b = (E c).swap → b=c)
    (covers : ∀ x∈S, ∀ y∈S, x<y → f y < f x → ∃ b∈D, E b=(x,y) ∨ E b=(y,x)) :
    (-1:ℤ)^((S ×ˢ S).filter (fun ij => ij.1 < ij.2 ∧ f ij.2 < f ij.1)).card =
       (-1:ℤ)^(D.filter (fun b => (E b).2 < (E b).1)).card *
       (-1:ℤ)^(D.filter (fun b => f (E b).2 < f (E b).1)).card := by
  let downs := fun b => f (orderEndpoints (E b)).2 < f (orderEndpoints (E b)).1
  let T := (S ×ˢ S).filter (fun ij => ij.1 < ij.2 ∧ f ij.2 < f ij.1)
  have hcard : (D.filter downs).card = T.card := by
    apply card_bij (fun b _ => orderEndpoints (E b))
    · intro b hb
      rcases mem_filter.mp hb with ⟨hb,hd⟩
      obtain ⟨h1,h2,hne⟩ := valid b hb
      change f (orderEndpoints (E b)).2 < f (orderEndpoints (E b)).1 at hd
      have hn : (E b).1 ≠ (E b).2 := fun h => hne (congrArg f h)
      apply mem_filter.mpr
      unfold orderEndpoints at hd ⊢
      split <;> (simp_all [mem_product] <;> omega)
    · intro b hb c hc h
      exact unique b (mem_filter.mp hb).1 c (mem_filter.mp hc).1 (endpoints_eq h)
    · rintro ⟨x,y⟩ h
      obtain ⟨ht,hlt,hd⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp ht
      obtain ⟨b,hb,he|he⟩ := covers x hx y hy hlt hd
      · exact ⟨b,mem_filter.mpr ⟨hb, by simpa [downs,he,orderEndpoints,hlt] using hd⟩,
          by simp [he,orderEndpoints,hlt]⟩
      · have hyx := Nat.not_lt.mpr (Nat.le_of_lt hlt)
        exact ⟨b,mem_filter.mpr ⟨hb,by simpa [downs,he,orderEndpoints,hyx] using hd⟩,
          by simp [he,orderEndpoints,hyx]⟩
  change (-1:ℤ)^T.card = _
  rw [← hcard]
  simp only [card_filter, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b hb
  have hn := (valid b hb).2.2
  have hh : (E b).1 ≠ (E b).2 := fun h => hn (congrArg f h)
  rcases lt_or_gt_of_ne hh with h | h <;> rcases lt_or_gt_of_ne hn with k | k <;>
    simp [downs,orderEndpoints,h,k,not_lt_of_gt,ne_of_gt,lt_asymm]

end A319903Proof

namespace A319903Proof
open Finset

private theorem one_wrap {m n : ℕ} (hm : 0 < m) (hn : n < 2*m) :
    n%m = if n < m then n else n-m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem periodic_gap {t i j : ℕ} (h : t ∣ j-i) (hij : i ≤ j) :
    i%t=j%t := (Nat.modEq_iff_dvd' hij).mpr h

theorem cyclic_orientation {t : ℕ} (ht : 0 < t) (S : Finset ℕ) (index f : ℕ → ℕ)
    (rangeEq : S = (range (8*t)).image index)
    (idx : ∀ i j, index i=index j ↔ i%(8*t)=j%(8*t))
    (tag : ∀ i j, f (index i)=f (index j) ↔ i%t=j%t) :
    (-1:ℤ)^((S ×ˢ S).filter (fun ij => ij.1 < ij.2 ∧ f ij.2 < f ij.1)).card =
      ∏ k ∈ octicReps t, (-1:ℤ)^((range (8*t)).filter (fun i => index (i+k) < index i)).card := by
  let m := 8*t
  let A := octicReps t
  let D := A ×ˢ range m
  let E := fun v : ℕ×ℕ => (index v.2, index (v.2+v.1))
  have hM : 0 < m := by dsimp [m]; omega
  have hA {k} (h : k∈A) : 0 < k ∧ k < 4*t ∧ ¬t∣k := by
    simpa [A,octicReps,Nat.succ_le_iff,and_assoc] using h
  have hS (j : ℕ) : index j ∈ S := by
    rw [rangeEq]
    exact mem_image.mpr ⟨j%m,mem_range.mpr (Nat.mod_lt _ hM), (idx ..).mpr (Nat.mod_mod ..)⟩
  have htag' {k i : ℕ} (h : k∈A) : f (index i) ≠ f (index (i+k)) := by
    intro he
    have hm' : t ∣ i+k-i := (Nat.modEq_iff_dvd' (by omega : i ≤ i+k)).mp ((tag ..).mp he)
    exact (hA h).2.2 (by simpa using hm')
  have uniq {i j k l : ℕ} (hi : i < m) (hj : j < m) (hk : k∈A) (hl : l∈A)
      (he : (index i,index (i+k))=(index j,index (j+l)) ∨
            (index i,index (i+k))=(index (j+l),index j)) : k=l ∧ i=j := by
    obtain ⟨hk1,hk2,_⟩ := hA hk
    obtain ⟨hl1,hl2,_⟩ := hA hl
    have hw1 := one_wrap hM (n:=i+k) (by dsimp [m] at *; omega)
    have hw2 := one_wrap hM (n:=j+l) (by dsimp [m] at *; omega)
    rcases he with he|he
    all_goals
      obtain ⟨e1,e2⟩ := Prod.mk.inj he
      apply (idx ..).mp at e1
      apply (idx ..).mp at e2
      change _%m=_%m at e1 e2
      simp only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,hw1,hw2] at e1 e2
      dsimp [m] at *
      split_ifs at * <;> omega
  have cover {i j : ℕ} (hi : i < m) (hj : j < m) (hn : f (index i)≠f (index j)) :
      ∃ b∈D, E b=(index i,index j) ∨ E b=(index j,index i) := by
    have inds {a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≤ b) (hneq : f (index a)≠f (index b)) :
        ∃ v∈D, E v=(index a,index b) ∨ E v=(index b,index a) := by
      let d := b-a
      have hd : ¬ t ∣ d := fun h => hneq ((tag ..).mpr (periodic_gap h hab))
      have hdlt : d < m := by dsimp [d]; omega
      have hdpos : 0 < d := by by_contra! h; exact hd ((show d=0 by omega) ▸ dvd_zero t)
      have hmid : d≠4*t := by intro h; exact hd (h ▸ dvd_mul_left t 4)
      by_cases hh : d < 4*t
      · refine ⟨(d,a), mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hdpos,hh⟩,hd⟩,mem_range.mpr ha⟩,
          Or.inl ?_⟩
        dsimp [E,d]; rw [Nat.add_sub_of_le hab]
      · have hd' : ¬ t ∣ m-d := fun h => hd ((Nat.dvd_sub_iff_right (by omega : d ≤ m) (dvd_mul_left t 8)).mp h)
        refine ⟨(m-d,b),mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by dsimp [m] at *; omega⟩,hd'⟩,
          mem_range.mpr hb⟩,Or.inr ?_⟩
        dsimp [E]; congr 1
        apply (idx ..).mpr
        change (b+(m-d))%m=a%m
        rw [show b+(m-d)=a+m by dsimp [d]; omega,Nat.add_mod_right]
    rcases le_total i j with le | le
    · exact inds hi hj le hn
    · obtain ⟨v,hv,h⟩ := inds hj hi le hn.symm
      exact ⟨v,hv,h.symm⟩
  have H := orientation_formula S D E f (fun v hv =>
    ⟨hS _,hS _, htag' (mem_product.mp hv).1⟩) (by
      rintro ⟨k,i⟩ hb ⟨l,j⟩ hc h
      obtain ⟨hk,hi⟩ := mem_product.mp hb
      obtain ⟨hl,hj⟩ := mem_product.mp hc
      exact Prod.ext_iff.mpr (uniq (mem_range.mp hi) (mem_range.mp hj) hk hl h)) (by
      intro x hx y hy hxy hfy
      rw [rangeEq] at hx hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact cover (mem_range.mp hi) (mem_range.mp hj) (ne_of_gt hfy))
  rw [H]
  let h := 4*t
  have shift (i : ℕ) : f (index (i+h))=f (index i) := by
    apply (tag ..).mpr
    simpa [h] using Nat.add_mul_mod_self_right i 4 t
  have evenK (k : ℕ) :
      (-1:ℤ)^((range m).filter (fun i => f (index (i+k)) < f (index i))).card = 1 := by
    let g := fun i => if f (index (i+k)) < f (index i) then 1 else 0
    have triv (i : ℕ) : g (h+i) = g i := by
      unfold g
      rw [show h+i+k=i+k+h by omega,shift, add_comm h i,shift]
    have heq : m=h+h := by dsimp [m,h]; omega
    rw [Finset.card_filter]
    change (-1:ℤ)^(∑ i ∈ range m, g i)=1
    rw [heq, sum_range_add, show (∑ i ∈ range h,g (h+i))=∑ i ∈ range h,g i from
      Finset.sum_congr rfl (fun i _ => triv i), ← two_mul,pow_mul]
    simp
  simp only [card_filter, ← prod_pow_eq_pow_sum, D,prod_product,E]
  have HH (k : ℕ) : (∏ i ∈ range m, (-1:ℤ)^(if f (index (i+k)) < f (index i) then 1 else 0 : ℕ)) = 1 := by
    simpa only [card_filter, ← prod_pow_eq_pow_sum] using evenK k
  simp only [HH,prod_const_one,mul_one,A,m]

end A319903Proof

namespace A319903Proof
open Finset OMA.S_oeis_a319903

private theorem quotient_span {p u x : ℕ} (hp : 0<p) (hu : 1≤u)
    (hx : x≤p/2) (hnz : ¬ p ∣ x*(u+1)) :
    x*(u+1)/p = x*(u-1)/p + if R (u*x) p < x then 1 else 0 := by
  let a := x*(u-1)
  let r := a%p
  let q := a/p
  have hr : r<p := Nat.mod_lt _ hp
  have ha : a = r + q*p := (Nat.mod_add_div' _ _).symm
  have hux : u*x = (r + x) + q*p := by
    have he : u*x = a + x := by dsimp [a]; rw [mul_comm u x, ← Nat.mul_succ]; congr 1; omega
    omega
  have hux2 : x*(u+1) = (r+2*x) + q*p := by rw [Nat.mul_add, Nat.mul_one, mul_comm x u,hux]; omega
  have hn : r+2*x ≠ p := by
    intro he; apply hnz; refine ⟨q+1, ?_⟩; rw [hux2,he]; ring
  change x*(u+1)/p = q+_
  rw [hux2,Nat.add_mul_div_right _ _ hp]
  unfold R
  rw [hux,Nat.add_mul_mod_self_right]
  by_cases small : r+2*x < p
  · rw [Nat.div_eq_of_lt small, Nat.mod_eq_of_lt (by omega : r+x<p)]
    split <;> simp_all [min_lt_iff] <;> omega
  · have hdiv : (r+2*x)/p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv]
    by_cases h : r+x<p
    · rw [Nat.mod_eq_of_lt h]; split <;> simp_all [min_lt_iff] <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ r+x),
          Nat.mod_eq_of_lt (by omega : r+x-p<p)]
      split <;> simp_all [min_lt_iff] <;> omega

/-- The parity of the number of downward moves under multiplication by an even
representative in the group of residues modulo sign. -/
theorem downward_sign {p u : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hu : 2≤u) (heu : Even u) (hn1 : (↑(u-1) : ZMod p) ≠ 0)
    (hn2 : (↑(u+1) : ZMod p) ≠ 0) :
    (-1 : ℤ) ^ ((Ico 1 (p/2+1)).filter (fun x => R (u*x) p < x)).card =
      legendreSym p ((u : ℤ)^2-1) := by
  have pp : p.Prime := Fact.out
  have he1 := ZMod.eisenstein_lemma hp (a := u-1) (by rcases heu with ⟨w,hw⟩; omega) hn1
  have he2 := ZMod.eisenstein_lemma hp (a := u+1) (by rcases heu with ⟨w,hw⟩; omega) hn2
  let s := Ico 1 (p/2+1)
  have hs : ∑ x ∈ s, x*(u+1)/p = (∑ x ∈ s, x*(u-1)/p)
       + (s.filter fun x => R (u*x) p < x).card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hx
    apply quotient_span pp.pos (by omega) (by omega)
    intro hd
    rcases pp.dvd_mul.mp hd with h | h
    · have := Nat.le_of_dvd (by omega : 0<x) h; omega
    · exact hn2 ((ZMod.natCast_eq_zero_iff ..).2 h)
  have hid : (u : ℤ)^2-1 = (↑(u+1) : ℤ)*(↑(u-1) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1≤u)]; push_cast; ring
  rw [hid,legendreSym.mul,he1,he2]
  change (-1 : ℤ)^_ = (-1)^ (∑ x ∈ s, x*(u+1)/p) * (-1)^ (∑ x ∈ s, x*(u-1)/p)
  rw [hs,pow_add]
  have hsq : (-1 : ℤ)^(∑ x ∈ s, x*(u-1)/p) * (-1)^(∑ x ∈ s, x*(u-1)/p) = 1 := by
    rw [← mul_pow]; simp
  linear_combination - ((-1 : ℤ)^(s.filter fun x => R (u*x) p < x).card) * hsq

end A319903Proof

/-! The residue facts up to `R_eq_iff_zmod` are adapted from the merged proof of
OEIS A319894 in the Open Math Agents repository. -/
namespace A319903Proof
open Finset OMA.S_oeis_a319903

lemma R_le_half {k p : ℕ} (hp : p % 2 = 1) (hp0 : 0 < p) : R k p ≤ (p - 1) / 2 := by
  unfold R
  have hlt : k % p < p := Nat.mod_lt k hp0
  omega

lemma R_pos {k p : ℕ} (hk : ¬ p ∣ k) (hp0 : 0 < p) : 1 ≤ R k p := by
  unfold R
  have hm0 : k % p ≠ 0 := fun h => hk (Nat.dvd_of_mod_eq_zero h)
  have hlt : k % p < p := Nat.mod_lt k hp0
  omega

lemma R_mem_Icc {k p : ℕ} (hp : p % 2 = 1) (hp0 : 0 < p) (hk : ¬ p ∣ k) :
    R k p ∈ Icc 1 ((p - 1) / 2) :=
  mem_Icc.mpr ⟨R_pos hk hp0, R_le_half hp hp0⟩

lemma R_eq_self {x p : ℕ} (hx : x ≤ (p - 1) / 2) (hp : p % 2 = 1) : R x p = x := by
  unfold R
  have hxp : x < p := by omega
  rw [Nat.mod_eq_of_lt hxp]
  omega

lemma R_zmod_eq {k p : ℕ} (hp0 : 0 < p) :
    (R k p : ZMod p) = (k : ZMod p) ∨ (R k p : ZMod p) = -(k : ZMod p) := by
  unfold R
  have hlt : k % p < p := Nat.mod_lt k hp0
  by_cases h : k % p ≤ p - k % p
  · rw [min_eq_left h]
    left
    simp [ZMod.natCast_mod]
  · rw [min_eq_right (le_of_not_ge h)]
    right
    have hsub : ((p - k % p : ℕ) : ZMod p) = (p : ZMod p) - (k % p : ZMod p) :=
      Nat.cast_sub (le_of_lt hlt)
    rw [hsub, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

lemma R_eq_iff_zmod {a b p : ℕ} (hp0 : 0 < p) (hp : p % 2 = 1) :
    R a p = R b p ↔ (a : ZMod p) = (b : ZMod p) ∨ (a : ZMod p) = -(b : ZMod p) := by
  have : NeZero p := ⟨by omega⟩
  constructor
  · intro hab
    rcases R_zmod_eq (k := a) hp0 with ha | ha <;>
    rcases R_zmod_eq (k := b) hp0 with hb | hb <;>
    rw [hab] at ha
    · left; exact ha.symm.trans hb
    · right; exact ha.symm.trans hb
    · right
      exact neg_eq_iff_eq_neg.mp (ha.symm.trans hb)
    · left
      have h1 : -(a : ZMod p) = -(b : ZMod p) := ha.symm.trans hb
      exact neg_inj.mp h1
  · intro hab
    have hle_a := R_le_half (k := a) hp hp0
    have hle_b := R_le_half (k := b) hp hp0
    have hz : (R a p : ZMod p) = (R b p : ZMod p) ∨ (R a p : ZMod p) = -(R b p : ZMod p) := by
      rcases R_zmod_eq (k := a) hp0 with ha | ha <;>
      rcases R_zmod_eq (k := b) hp0 with hb | hb <;>
      rw [ha, hb]
      · exact hab
      · rcases hab with h | h <;> [right; left] <;> simp [h]
      · rcases hab with h | h <;> [right; left] <;> simp [h]
      · rcases hab with h | h <;> [left; right] <;> simp [h]
    rcases hz with h | h
    · have hval := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    · have h0 : ((R a p + R b p : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [h, neg_add_cancel]
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hsum : R a p + R b p < p := by omega
      have : R a p + R b p = 0 := Nat.eq_zero_of_dvd_of_lt h0 hsum
      omega


private theorem root_pow_iff {p d : ℕ} [Fact p.Prime] {z : ZMod p} (h : IsPrimitiveRoot z d)
    (hd : 0<d) (i j : ℕ) : z^i=z^j ↔ i%d=j%d := by
  have hperiod (k : ℕ) : z^k=z^(k%d) := by
    conv_lhs => rw [← Nat.mod_add_div k d, pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]
  rw [hperiod i,hperiod j]
  exact ⟨h.pow_inj (Nat.mod_lt _ hd) (Nat.mod_lt _ hd), fun hh => congrArg (z^·) hh⟩

private theorem residue_eq_iff_sq {a b p : ℕ} [Fact p.Prime] (hp : p%2=1) :
    R a p=R b p ↔ (a:ZMod p)^2=(b:ZMod p)^2 := by
  rw [R_eq_iff_zmod (Nat.Prime.pos Fact.out) hp, sq_eq_sq_iff_eq_or_eq_neg]

/-- For a prime congruent to 1 modulo 16, folding eighth powers gives an
even number of inversions. -/
theorem folded_eighth_mod_sixteen {p : ℕ} (pp : p.Prime) (hp : p%16=1) :
    N' p%2=0 := by
  letI : Fact p.Prime := ⟨pp⟩
  let t := p/16
  have hP : p=16*t+1 := by dsimp [t]; omega
  have ht : 0<t := by have := pp.two_le; omega
  have hodd : p%2=1 := by omega
  have H : (p-1)/2 = 8*t := by omega
  obtain ⟨v,hv⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  let g : ZMod p := v
  have hgv : orderOf v=16*t := by rwa [Nat.card_eq_fintype_card,ZMod.card_units,show p-1=16*t by omega] at hv
  have hg : IsPrimitiveRoot g (16*t) := IsPrimitiveRoot.coe_units_iff.mpr (hgv ▸ IsPrimitiveRoot.orderOf v)
  have hgz : g≠0 := Units.ne_zero v
  have z2 : IsPrimitiveRoot (g^2) (8*t) := by
    convert hg.pow_of_dvd (by decide : 2≠0) (by exact ⟨8*t,by ring⟩) using 1
    omega
  have z16 : IsPrimitiveRoot (g^16) t := by
    convert hg.pow_of_dvd (by decide : 16≠0) (dvd_mul_right 16 t) using 1
    omega
  let index := fun i : ℕ => R (g^i).val p
  let f := fun x : ℕ => R (x^8) p
  have hsquare (i : ℕ) : (index i : ZMod p)^2=(g^2)^i := by
    rcases R_zmod_eq (k:=(g^i).val) pp.pos with h|h <;>
      simp only [ZMod.natCast_zmod_val] at h <;> dsimp [index] <;>
      rw [h] <;> simp [←pow_mul,mul_comm]
  have idx (i j : ℕ) : index i=index j ↔ i%(8*t)=j%(8*t) := by
    dsimp [index]
    rw [residue_eq_iff_sq hodd]; simp only [ZMod.natCast_zmod_val]
    rw [← pow_mul, ← pow_mul, mul_comm i 2, mul_comm j 2, pow_mul, pow_mul]
    exact root_pow_iff z2 (by omega) i j
  have tag (i j : ℕ) : f (index i)=f (index j) ↔ i%t=j%t := by
    dsimp [f]
    rw [residue_eq_iff_sq hodd]
    push_cast
    have h (i : ℕ) : ((index i : ZMod p)^8)^2=(g^16)^i := by
      calc
        _ = ((index i : ZMod p)^2)^8 := by ring
        _ = ((g^2)^i)^8 := by rw [hsquare]
        _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [h,h]; exact root_pow_iff z16 ht i j
  let S := Icc 1 (8*t)
  have hS : S=(range (8*t)).image index := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · rintro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      apply mem_Icc.mpr
      have hn : ¬ p ∣ (g^i).val := by
        intro hh; have h := (ZMod.natCast_eq_zero_iff ..).mpr hh
        simp only [ZMod.natCast_zmod_val] at h
        exact pow_ne_zero i hgz h
      exact ⟨R_pos hn pp.pos, H ▸ R_le_half hodd pp.pos⟩
    · rw [card_image_of_injOn,card_range]
      · dsimp [S]; rw [Nat.card_Icc]; omega
      · intro i hi j hj he
        simpa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] using (idx i j).mp he
  have hcycle := cyclic_orientation ht S index f hS idx tag

  have h2 : (2:ZMod p) ≠ 0 := by
    intro hh
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by norm_num at hh ⊢; exact hh)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  let u (k : ℕ) := 2*((g^k)/2).val
  have ucast (k : ℕ) : (u k : ZMod p)=g^k := by
    dsimp [u]; rw [Nat.cast_mul,ZMod.natCast_zmod_val]; push_cast; field_simp
  have hshift (k i : ℕ) : index (i+k) = R (u k * index i) p := by
    dsimp [index]
    rw [residue_eq_iff_sq hodd]
    simp only [ZMod.natCast_zmod_val,Nat.cast_mul, mul_pow,ucast,pow_add]
    change _ = (g^k)^2*(index i : ZMod p)^2
    rw [hsquare]; simp only [←pow_mul, mul_comm i 2]; ring
  have hper (k : ℕ) (hk : k∈octicReps t) :
      (-1:ℤ)^((range (8*t)).filter (fun i => index (i+k) < index i)).card =
        legendreSym p (((u k : ℕ):ℤ)^2-1) := by
    have hk' := (Finset.mem_filter.mp hk).1
    obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk'
    have nsq : (g^k)^2 ≠ 1 := by
      have hh := z2.pow_ne_one_of_pos_of_lt (by omega : k≠0) (by omega : k<8*t)
      simpa only [←pow_mul,mul_comm 2 k] using hh
    have uk2 : 2≤u k := by
      by_contra! h
      have h0 : u k=0 := by dsimp [u] at *; omega
      have h1 := ucast k
      rw [h0] at h1
      exact pow_ne_zero k hgz (by simpa using h1.symm)
    have nm : (↑(u k-1):ZMod p)≠0 := by
      rw [Nat.cast_sub (by omega : 1≤u k),ucast]; push_cast
      intro h; exact nsq (by rw [sub_eq_zero.mp h]; simp)
    have np : (↑(u k+1):ZMod p)≠0 := by
      push_cast; rw [ucast]; intro h
      have h' : g^k = -1 := by linear_combination h
      exact nsq (by rw [h']; norm_num)
    rw [← downward_sign (by omega : p≠2) uk2 ⟨((g^k)/2).val,by dsimp [u]; omega⟩ nm np]
    congr 1
    have hI : Ico 1 (p/2+1)=S := by ext x; simp [S]; omega
    rw [hI, hS]
    apply card_bij (fun i _ => index i)
    · intro i hi
      have hi' := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_image_of_mem index hi'.1,?_⟩
      rw [← hshift]; exact hi'.2
    · intro i hi j hj he
      simpa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] using (idx i j).mp he
    · intro x hx
      obtain ⟨hi,hh⟩ := mem_filter.mp hx
      obtain ⟨i,hri,rfl⟩ := mem_image.mp hi
      exact ⟨i,mem_filter.mpr ⟨hri,by rwa [hshift]⟩, rfl⟩
  change (-1:ℤ)^((S ×ˢ S).filter (fun ij => ij.1 < ij.2 ∧ f ij.2 < f ij.1)).card = _ at hcycle
  have hN : (-1:ℤ)^(N' p) = ∏ k ∈ octicReps t, legendreSym p (((u k : ℕ):ℤ)^2-1) := by
    unfold N'
    rw [H]; exact hcycle.trans (prod_congr rfl hper)
  have hF : (∏ k ∈ octicReps t, (legendreSym p (((u k : ℕ):ℤ)^2-1) : ZMod p))=1 := by
    simp only [legendreSym.eq_pow,Int.cast_sub,Int.cast_one,Int.cast_pow,Int.cast_natCast,ucast,
      Finset.prod_pow]
    have hh := octic_product_euler ht hP z2
    have hneg : ∀ k : ℕ, (g^k)^2-1 = (-1)*(1-(g^2)^k) := by
      intro k; rw [← pow_mul, ← pow_mul, mul_comm k 2]; ring
    simp only [hneg,prod_mul_distrib,prod_const,mul_pow,hh,mul_one]
    rw [←pow_mul]
    have he : (octicReps t).card*(p/2) = 2*((octicReps t).card*(4*t)) := by
      rw [show p/2=8*t by omega];ring
    rw [he,pow_mul]; simp
  have hcast := congrArg (Int.cast (R:=ZMod p)) hN
  push_cast at hcast
  rw [hF] at hcast
  by_contra! hh
  have h1 : N' p%2=1 := by omega
  rw [neg_one_pow_eq_pow_mod_two, h1, pow_one] at hcast
  apply h2
  linear_combination -hcast

end A319903Proof

theorem A319903Steps.step1 : A319903Steps.H1 := by
  intro p hp h
  exact A319903Proof.folded_eighth_mod_sixteen hp h

end

section

/-!
# Comparison with folded fourth powers

The eighth-power comparison is proved here by relabeling fibers of even size.
The fourth-power evaluation below is due to Ben McIlwain in the project's
merged proof of OEIS A319894, reproduced because a proof module cannot import
other proof submissions. Zhi-Wei Sun formulated both conjectures on OEIS.
See https://oeis.org/A319894 and https://oeis.org/A319903 .
-/

namespace OMA.S_oeis_a319894

/-- `R(k, p)`: the absolute least residue of `k` modulo `p`, in `0, ..., (p-1)/2` for odd `p`. -/
def R (k p : ℕ) : ℕ := min (k % p) (p - k % p)

/-- `r(p)`: the number of pairs `1 ≤ i < j ≤ (p-1)/2` with `R(i^4, p) > R(j^4, p)`. -/
def r (p : ℕ) : ℕ :=
  ((Finset.Icc 1 ((p - 1) / 2) ×ˢ Finset.Icc 1 ((p - 1) / 2)).filter
    (fun ij => ij.1 < ij.2 ∧ R (ij.2 ^ 4) p < R (ij.1 ^ 4) p)).card

end OMA.S_oeis_a319894

/-!
Proof of OEIS A319894 (Zhi-Wei Sun conjecture on inversions of fourth powers under the absolute
least residue modulo an odd prime p).

Case p ≡ 3 (mod 4): i ↦ R(i^2, p) is a permutation τ of {1, ..., (p-1)/2}, and i ↦ R(i^4, p) is
τ ∘ τ, whose inversion count has even parity.

Case p ≡ 5 (mod 8): φ(i) = R(a*i, p) (with a^2 ≡ -1 mod p) is a fixed-point-free involution on
{1, ..., 2m} splitting it into m = (p-1)/4 orbits. Every two distinct orbits have distinct
R(i^4, p) values, so r(p) ≡ crossings(φ) (mod 2). Using the floor-sum identity
inv(R(c*-, n)) = |S_+| * |S_-| for odd n and gcd(c, n) = 1, we get inv(φ) = m^2, hence
crossings(φ) ≡ m(m-1)/2 ≡ (p-5)/8 (mod 2).

Case p ≡ 1 (mod 8): ψ(i) = R(b*i, p) (with b^4 ≡ -1 mod p) groups the 2m = 4k φ-orbits into
k = (p-1)/8 quads. r(p) ≡ crossings(φ) + same_quad_cross ≡ k + same_quad_cross (mod 2).
Evaluating the Galois-invariant product ∏_Q 16 * Δ_Q^{cos} in ℂ gives (-1)^same_quad_cross * p =
legendreSym p (a - 1) * p = legendreSym p (a + 1) * p, and (a + 1)^2 ≡ 2 * b^2 (mod p) ties
(-1)^(k + same_quad_cross) to the quadratic character of √2 mod p, i.e. 2 being a quartic residue.
-/

namespace A319894Proof

open Finset OMA.S_oeis_a319894

/-! ## Basic properties of `R` and `r` -/

lemma R_le_half {k p : ℕ} (hp : p % 2 = 1) (hp0 : 0 < p) : R k p ≤ (p - 1) / 2 := by
  unfold R
  have hlt : k % p < p := Nat.mod_lt k hp0
  omega

lemma R_pos {k p : ℕ} (hk : ¬ p ∣ k) (hp0 : 0 < p) : 1 ≤ R k p := by
  unfold R
  have hm0 : k % p ≠ 0 := fun h => hk (Nat.dvd_of_mod_eq_zero h)
  have hlt : k % p < p := Nat.mod_lt k hp0
  omega

lemma R_mem_Icc {k p : ℕ} (hp : p % 2 = 1) (hp0 : 0 < p) (hk : ¬ p ∣ k) :
    R k p ∈ Icc 1 ((p - 1) / 2) :=
  mem_Icc.mpr ⟨R_pos hk hp0, R_le_half hp hp0⟩

lemma R_eq_self {x p : ℕ} (hx : x ≤ (p - 1) / 2) (hp : p % 2 = 1) : R x p = x := by
  unfold R
  have hxp : x < p := by omega
  rw [Nat.mod_eq_of_lt hxp]
  omega

lemma R_zmod_eq {k p : ℕ} (hp0 : 0 < p) :
    (R k p : ZMod p) = (k : ZMod p) ∨ (R k p : ZMod p) = -(k : ZMod p) := by
  unfold R
  have hlt : k % p < p := Nat.mod_lt k hp0
  by_cases h : k % p ≤ p - k % p
  · rw [min_eq_left h]
    left
    simp [ZMod.natCast_mod]
  · rw [min_eq_right (le_of_not_ge h)]
    right
    have hsub : ((p - k % p : ℕ) : ZMod p) = (p : ZMod p) - (k % p : ZMod p) :=
      Nat.cast_sub (le_of_lt hlt)
    rw [hsub, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

lemma R_eq_iff_zmod {a b p : ℕ} (hp0 : 0 < p) (hp : p % 2 = 1) :
    R a p = R b p ↔ (a : ZMod p) = (b : ZMod p) ∨ (a : ZMod p) = -(b : ZMod p) := by
  have : NeZero p := ⟨by omega⟩
  constructor
  · intro hab
    rcases R_zmod_eq (k := a) hp0 with ha | ha <;>
    rcases R_zmod_eq (k := b) hp0 with hb | hb <;>
    rw [hab] at ha
    · left; exact ha.symm.trans hb
    · right; exact ha.symm.trans hb
    · right
      exact neg_eq_iff_eq_neg.mp (ha.symm.trans hb)
    · left
      have h1 : -(a : ZMod p) = -(b : ZMod p) := ha.symm.trans hb
      exact neg_inj.mp h1
  · intro hab
    have hle_a := R_le_half (k := a) hp hp0
    have hle_b := R_le_half (k := b) hp hp0
    have hz : (R a p : ZMod p) = (R b p : ZMod p) ∨ (R a p : ZMod p) = -(R b p : ZMod p) := by
      rcases R_zmod_eq (k := a) hp0 with ha | ha <;>
      rcases R_zmod_eq (k := b) hp0 with hb | hb <;>
      rw [ha, hb]
      · exact hab
      · rcases hab with h | h <;> [right; left] <;> simp [h]
      · rcases hab with h | h <;> [right; left] <;> simp [h]
      · rcases hab with h | h <;> [left; right] <;> simp [h]
    rcases hz with h | h
    · have hval := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    · have h0 : ((R a p + R b p : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [h, neg_add_cancel]
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hsum : R a p + R b p < p := by omega
      have : R a p + R b p = 0 := Nat.eq_zero_of_dvd_of_lt h0 hsum
      omega

lemma R_pow_sq {k p : ℕ} (hp0 : 0 < p) (hp : p % 2 = 1) :
    R (R k p ^ 2) p = R (k ^ 2) p := by
  rw [R_eq_iff_zmod hp0 hp]
  rcases R_zmod_eq (k := k) hp0 with h | h
  · left; push_cast; rw [h]
  · left; push_cast; rw [h, neg_sq]

lemma R_pow_four_of_R_eq {a b p : ℕ} (hp0 : 0 < p) (hp : p % 2 = 1) (h : R a p = R b p) :
    R (a ^ 4) p = R (b ^ 4) p := by
  rw [R_eq_iff_zmod hp0 hp] at h ⊢
  rcases h with h | h
  · left; push_cast; rw [h]
  · left; push_cast; rw [h]; ring

lemma R_mul_R_left {a b p : ℕ} (hp0 : 0 < p) (hp : p % 2 = 1) :
    R (R a p * b) p = R (a * b) p := by
  rw [R_eq_iff_zmod hp0 hp]
  rcases R_zmod_eq (k := a) hp0 with h | h
  · left; push_cast; rw [h]
  · right; push_cast; rw [h, neg_mul]

lemma R_mul_R_right {a b p : ℕ} (hp0 : 0 < p) (hp : p % 2 = 1) :
    R (a * R b p) p = R (a * b) p := by
  rw [mul_comm a (R b p), mul_comm a b]
  exact R_mul_R_left hp0 hp

lemma Icc_zmod_eq_or_neg_eq {x y p : ℕ} (_hx1 : 1 ≤ x) (hx2 : x ≤ (p - 1) / 2)
    (_hy1 : 1 ≤ y) (hy2 : y ≤ (p - 1) / 2) (hp : p % 2 = 1)
    (hz : (x : ZMod p) = (y : ZMod p) ∨ (x : ZMod p) = -(y : ZMod p)) : x = y := by
  have hp0 : 0 < p := by omega
  have hrx : R x p = x := R_eq_self hx2 hp
  have hry : R y p = y := R_eq_self hy2 hp
  rw [← hrx, ← hry]
  exact (R_eq_iff_zmod hp0 hp).mpr hz

/-! ## Inversion count and permutation parity -/

def orderedPairs (h : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 h ×ˢ Icc 1 h).filter (fun ij => ij.1 < ij.2)

lemma mem_orderedPairs {h : ℕ} {ij : ℕ × ℕ} :
    ij ∈ orderedPairs h ↔ ij.1 ∈ Icc 1 h ∧ ij.2 ∈ Icc 1 h ∧ ij.1 < ij.2 := by
  simp only [orderedPairs, Finset.mem_filter, Finset.mem_product]
  tauto

def invCount (h : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((Icc 1 h ×ˢ Icc 1 h).filter (fun ij => ij.1 < ij.2 ∧ f ij.2 < f ij.1)).card

lemma r_eq_invCount (p : ℕ) : r p = invCount ((p - 1) / 2) (fun i => R (i ^ 4) p) := rfl

lemma invCount_eq_filter_orderedPairs (h : ℕ) (f : ℕ → ℕ) :
    invCount h f = ((orderedPairs h).filter (fun ij => f ij.2 < f ij.1)).card := by
  unfold invCount orderedPairs
  congr 1
  ext ij
  simp only [Finset.mem_filter, Finset.mem_product]
  tauto

private lemma prod_diff_comp (h : ℕ) (φ : ℕ → ℚ) (f : ℕ → ℕ)
    (hf_mem : ∀ i ∈ Icc 1 h, f i ∈ Icc 1 h)
    (hf_inj : Set.InjOn f (Icc 1 h)) :
    (∏ ij ∈ orderedPairs h, (φ (f ij.2) - φ (f ij.1))) =
      ((-1 : ℚ) ^ invCount h f) *
        ∏ ij ∈ orderedPairs h, (φ ij.2 - φ ij.1) := by
  let g : ℕ × ℕ → ℕ × ℕ := fun ij =>
    if f ij.1 < f ij.2 then (f ij.1, f ij.2) else (f ij.2, f ij.1)
  have hsurj : ∀ x ∈ Icc 1 h, ∃ y ∈ Icc 1 h, f y = x := by
    have hcard : (Icc 1 h).image f = Icc 1 h := by
      apply eq_of_subset_of_card_le
      · intro z hz
        rcases mem_image.mp hz with ⟨y, hy, rfl⟩
        exact hf_mem y hy
      · rw [card_image_of_injOn hf_inj]
    intro x hx
    rw [← hcard] at hx
    exact mem_image.mp hx
  have hprod_eq :
      ∏ ij ∈ orderedPairs h, (φ (g ij).2 - φ (g ij).1) =
        ∏ ij ∈ orderedPairs h, (φ ij.2 - φ ij.1) := by
    refine Finset.prod_bij (fun ij _ => g ij) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ij hij
      rw [mem_orderedPairs] at hij ⊢
      have hne : f ij.1 ≠ f ij.2 := fun heq => Nat.ne_of_lt hij.2.2 (hf_inj hij.1 hij.2.1 heq)
      dsimp only [g]
      split_ifs with hlt
      · exact ⟨hf_mem _ hij.1, hf_mem _ hij.2.1, hlt⟩
      · exact ⟨hf_mem _ hij.2.1, hf_mem _ hij.1, lt_of_le_of_ne (le_of_not_gt hlt) hne.symm⟩
    · intro ab hab cd hcd heq
      rw [mem_orderedPairs] at hab hcd
      dsimp only [g] at heq
      split_ifs at heq with h1 h2
      · exact Prod.ext (hf_inj hab.1 hcd.1 (congrArg Prod.fst heq))
          (hf_inj hab.2.1 hcd.2.1 (congrArg Prod.snd heq))
      · have h12 := hf_inj hab.1 hcd.2.1 (congrArg Prod.fst heq)
        have h21 := hf_inj hab.2.1 hcd.1 (congrArg Prod.snd heq)
        omega
      · have h21 := hf_inj hab.2.1 hcd.1 (congrArg Prod.fst heq)
        have h12 := hf_inj hab.1 hcd.2.1 (congrArg Prod.snd heq)
        omega
      · exact Prod.ext (hf_inj hab.1 hcd.1 (congrArg Prod.snd heq))
          (hf_inj hab.2.1 hcd.2.1 (congrArg Prod.fst heq))
    · intro uv huv
      rw [mem_orderedPairs] at huv
      obtain ⟨i, hi, hfi⟩ := hsurj uv.1 huv.1
      obtain ⟨j, hj, hfj⟩ := hsurj uv.2 huv.2.1
      have hij_ne : i ≠ j := by rintro rfl; rw [hfi] at hfj; exact Nat.ne_of_lt huv.2.2 hfj
      rcases lt_or_gt_of_ne hij_ne with hij | hij
      · refine ⟨(i, j), mem_orderedPairs.mpr ⟨hi, hj, hij⟩, ?_⟩
        dsimp only [g]
        rw [if_pos (by rw [hfi, hfj]; exact huv.2.2), hfi, hfj]
      · refine ⟨(j, i), mem_orderedPairs.mpr ⟨hj, hi, hij⟩, ?_⟩
        dsimp only [g]
        rw [if_neg (by rw [hfi, hfj]; exact not_lt_of_gt huv.2.2), hfi, hfj]
  rw [← hprod_eq]
  have hsplit : ∀ ij ∈ orderedPairs h,
      (φ (f ij.2) - φ (f ij.1)) =
        (if f ij.2 < f ij.1 then (-1 : ℚ) else 1) * (φ (g ij).2 - φ (g ij).1) := by
    intro ij hij
    rw [mem_orderedPairs] at hij
    have hne : f ij.1 ≠ f ij.2 := fun heq => Nat.ne_of_lt hij.2.2 (hf_inj hij.1 hij.2.1 heq)
    dsimp only [g]
    by_cases hlt : f ij.1 < f ij.2
    · rw [if_neg (not_lt_of_gt hlt), if_pos hlt]; ring
    · rw [if_pos (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm), if_neg hlt]; ring
  calc ∏ ij ∈ orderedPairs h, (φ (f ij.2) - φ (f ij.1))
      = (∏ ij ∈ orderedPairs h, if f ij.2 < f ij.1 then (-1 : ℚ) else 1) *
          ∏ ij ∈ orderedPairs h, (φ (g ij).2 - φ (g ij).1) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl hsplit
    _ = (-1 : ℚ) ^ invCount h f * ∏ ij ∈ orderedPairs h, (φ (g ij).2 - φ (g ij).1) := by
          congr 1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            invCount_eq_filter_orderedPairs]

/-! ## Exact inversion count of `i ↦ R (c * i) n` -/

lemma R_mul_lt_iff_floor_parity {n h c i j : ℕ} (hn : n = 2 * h + 1)
    (hc : Nat.Coprime c n) (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ h) :
    R (c * j) n < R (c * i) n ↔ ((c * (j + i)) / n + (c * (j - i)) / n) % 2 = 1 := by
  have hn0 : 0 < n := by omega
  have hc0 : 0 < c := by
    by_contra h0
    have hc_eq : c = 0 := by omega
    rw [hc_eq, Nat.coprime_zero_left] at hc
    omega
  have hdvd : ∀ k, 1 ≤ k → k ≤ n - 1 → ¬ n ∣ c * k := by
    intro k hk1 hk2 hd
    have hnk : n ∣ k := hc.symm.dvd_of_dvd_mul_left hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hnk (by omega)) (by omega)
  have hnd_i := hdvd i (by omega) (by omega)
  have hnd_j := hdvd j (by omega) (by omega)
  have hnd_sub := hdvd (j - i) (by omega) (by omega)
  have hnd_add := hdvd (j + i) (by omega) (by omega)
  set qi := (c * i) / n
  set a := (c * i) % n
  set qj := (c * j) / n
  set b := (c * j) % n
  have hi_eq : c * i = qi * n + a := by rw [mul_comm qi n, Nat.div_add_mod]
  have hj_eq : c * j = qj * n + b := by rw [mul_comm qj n, Nat.div_add_mod]
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => hnd_i (Nat.dvd_of_mod_eq_zero h0))
  have ha2 : a ≤ n - 1 := by have := Nat.mod_lt (c * i) hn0; omega
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => hnd_j (Nat.dvd_of_mod_eq_zero h0))
  have hb2 : b ≤ n - 1 := by have := Nat.mod_lt (c * j) hn0; omega
  have hlt_mul : c * i < c * j := Nat.mul_lt_mul_of_pos_left hij hc0
  have hab_ne : a ≠ b := by
    intro heq
    apply hnd_sub
    have hdiff : c * (j - i) = (qj - qi) * n := by
      have hqi_le : qi ≤ qj := by nlinarith
      zify [Nat.le_of_lt hij, hqi_le]
      linarith
    exact ⟨qj - qi, by rw [hdiff, mul_comm]⟩
  have hab_sum_ne : a + b ≠ n := by
    intro heq
    apply hnd_add
    have hsum : c * (j + i) = (qj + qi + 1) * n := by
      rw [mul_add, hj_eq, hi_eq]
      linarith
    exact ⟨qj + qi + 1, by rw [hsum, mul_comm]⟩
  have hq_add : (c * (j + i)) / n = qj + qi + (if n < a + b then 1 else 0) := by
    have hmul_sum : (qj + qi) * n = qj * n + qi * n := add_mul qj qi n
    split_ifs with hgt
    · have hsum : c * (j + i) = (a + b - n) + (qj + qi + 1) * n := by
        have h1 : (qj + qi + 1) * n = qj * n + qi * n + n := by ring
        rw [mul_add, hj_eq, hi_eq, h1]
        omega
      rw [hsum, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega)]
      omega
    · have hsum : c * (j + i) = (a + b) + (qj + qi) * n := by
        rw [mul_add, hj_eq, hi_eq, hmul_sum]; ring
      rw [hsum, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega)]
      omega
  have hqi_le : qi ≤ qj := Nat.div_le_div_right (le_of_lt hlt_mul)
  have hq_sub : (c * (j - i)) / n = qj - qi - (if b < a then 1 else 0) := by
    split_ifs with hlt
    · have hqi_lt : qi < qj := by
        by_contra hge
        have heq : qi = qj := by omega
        rw [heq] at hi_eq
        omega
      have hdiff : c * (j - i) = (n + b - a) + (qj - qi - 1) * n := by
        have h1 : (qj - qi) * n = (qj - qi - 1) * n + n := by
          have hsub : qj - qi = (qj - qi - 1) + 1 := by omega
          conv_lhs => rw [hsub, add_mul, one_mul]
        have h2 : qj * n - qi * n = (qj - qi) * n := (Nat.sub_mul qj qi n).symm
        have hcj_ge : c * i ≤ c * j := le_of_lt hlt_mul
        rw [Nat.mul_sub_left_distrib, hj_eq, hi_eq]
        omega
      rw [hdiff, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega), zero_add]
    · have hba : a ≤ b := by omega
      have hdiff : c * (j - i) = (b - a) + (qj - qi) * n := by
        zify [Nat.le_of_lt hij, hqi_le, hba]
        have h1 : (c : ℤ) * i = (qi : ℤ) * n + a := by exact_mod_cast hi_eq
        have h2 : (c : ℤ) * j = (qj : ℤ) * n + b := by exact_mod_cast hj_eq
        linear_combination h2 - h1
      rw [hdiff, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega), zero_add, Nat.sub_zero]
  have hqi_lt_if : b < a → qi < qj := by
    intro hlt
    by_contra hge
    have heq : qi = qj := by omega
    rw [heq] at hi_eq
    omega
  rw [hq_add, hq_sub]
  unfold R
  change min b (n - b) < min a (n - a) ↔ _
  by_cases hgt : n < a + b <;> by_cases hlt : b < a
  · have hq1 : qi < qj := hqi_lt_if hlt
    simp only [hgt, hlt, ↓reduceIte]
    omega
  · simp only [hgt, hlt, ↓reduceIte]
    omega
  · have hq1 : qi < qj := hqi_lt_if hlt
    simp only [hgt, hlt, ↓reduceIte]
    omega
  · simp only [hgt, hlt, ↓reduceIte]
    omega

lemma inv_R_eq_mul (n h c : ℕ) (hn : n = 2 * h + 1) (hpos : 0 < h) (hc : Nat.Coprime c n) :
    invCount h (fun i => R (c * i) n) =
      ((Icc 1 h).filter (fun i => (c * i) % n ≤ h)).card *
      ((Icc 1 h).filter (fun i => h < (c * i) % n)).card := by
  have hn0 : 0 < n := by omega
  have h_odd : n % 2 = 1 := by omega
  have hc0 : 0 < c := by
    by_contra h0
    have hc_eq : c = 0 := by omega
    rw [hc_eq, Nat.coprime_zero_left] at hc
    omega
  have hdvd : ∀ k, 1 ≤ k → k ≤ n - 1 → ¬ n ∣ c * k := by
    intro k hk1 hk2 hd
    have hnk : n ∣ k := hc.symm.dvd_of_dvd_mul_left hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hnk (by omega)) (by omega)
  let η : ℕ → ℤ := fun k => if ((c * k) / n) % 2 = 0 then 1 else -1
  let s : ℤ := if c % 2 = 0 then -1 else 1
  have hs2 : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have h_η_symm : ∀ k, 1 ≤ k → k ≤ n - 1 → η (n - k) = s * η k := by
    intro k hk1 hk2
    have hnd := hdvd k hk1 hk2
    set q := (c * k) / n
    set r := (c * k) % n
    have hk_eq : c * k = q * n + r := by rw [mul_comm q n, Nat.div_add_mod]
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hr2 : r ≤ n - 1 := by have := Nat.mod_lt (c * k) hn0; omega
    have hq_lt : q + 1 ≤ c := by
      have hck_lt : c * k < c * n := Nat.mul_lt_mul_of_pos_left (by omega) hc0
      have hqn_lt : q * n < c * n := by omega
      exact Nat.lt_of_mul_lt_mul_right hqn_lt
    have hsub_eq : c * (n - k) = (n - r) + (c - q - 1) * n := by
      have h1 : c * n = (c - q) * n + q * n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : (c - q) * n = (c - q - 1) * n + n := by
        have hsub : c - q = (c - q - 1) + 1 := by omega
        conv_lhs => rw [hsub, add_mul, one_mul]
      rw [Nat.mul_sub_left_distrib, hk_eq]
      omega
    have hdiv : (c * (n - k)) / n = c - q - 1 := by
      rw [hsub_eq, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega), zero_add]
    dsimp only [η, s]
    rw [hdiv]
    by_cases hc2 : c % 2 = 0 <;> by_cases hq2 : q % 2 = 0
    · rw [if_pos hc2, if_pos hq2, if_neg (by omega)]; ring
    · rw [if_pos hc2, if_neg hq2, if_pos (by omega)]; ring
    · rw [if_neg hc2, if_pos hq2, if_pos (by omega)]; ring
    · rw [if_neg hc2, if_neg hq2, if_neg (by omega)]; ring
  have h_η_double : ∀ i ∈ Icc 1 h,
      (η (2 * i) = 1 ↔ (c * i) % n ≤ h) ∧ (η (2 * i) = -1 ↔ h < (c * i) % n) := by
    intro i hi
    have hi_le : i ≤ h := (mem_Icc.mp hi).2
    set q := (c * i) / n
    set r := (c * i) % n
    have hi_eq : c * i = q * n + r := by rw [mul_comm q n, Nat.div_add_mod]
    have hr_lt : r < n := Nat.mod_lt (c * i) hn0
    have hdiv2 : (c * (2 * i)) / n = 2 * q + (if r ≤ h then 0 else 1) := by
      have h2ci : c * (2 * i) = 2 * (c * i) := by ring
      have hmul2 : (2 * q) * n = 2 * (q * n) := by ring
      split_ifs with hle
      · have h2i_eq : c * (2 * i) = 2 * r + (2 * q) * n := by rw [h2ci, hi_eq, hmul2]; ring
        rw [h2i_eq, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega)]
        omega
      · have h2i_eq : c * (2 * i) = (2 * r - n) + (2 * q + 1) * n := by
          have h1 : (2 * q + 1) * n = 2 * (q * n) + n := by ring
          rw [h2ci, hi_eq, h1]
          omega
        rw [h2i_eq, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega)]
        omega
    dsimp only [η]
    rw [hdiv2]
    by_cases hle : r ≤ h
    · rw [if_pos hle, if_pos (by omega)]
      exact ⟨by simp [hle], by simp; omega⟩
    · rw [if_neg hle, if_neg (by omega)]
      exact ⟨by simp; omega, by simp [show h < r by omega]⟩
  have h_η_R2 : ∀ i ∈ Icc 1 h,
      η (2 * i) = (if (R (2 * i) n) % 2 = 0 then 1 else s) * η (R (2 * i) n) := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hi2 : i ≤ h := (mem_Icc.mp hi).2
    by_cases h2i : 2 * i ≤ h
    · have hR : R (2 * i) n = 2 * i := R_eq_self (by omega) h_odd
      rw [hR, if_pos (by omega), one_mul]
    · have hR : R (2 * i) n = n - 2 * i := by
        unfold R
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hR_odd : (R (2 * i) n) % 2 = 1 := by omega
      have hsym := h_η_symm (2 * i) (by omega) (by omega)
      rw [hR, if_neg (by omega), hsym, ← mul_assoc, hs2, one_mul]
  -- Bijection on orderedPairs h for the RHS via u ↦ R (2 * u) n
  have hR2_mem : ∀ i ∈ Icc 1 h, R (2 * i) n ∈ Icc 1 h := by
    intro i hi
    have hi1 := (mem_Icc.mp hi).1
    have hi2 := (mem_Icc.mp hi).2
    rw [show h = (n - 1) / 2 by omega]
    apply R_mem_Icc h_odd hn0
    intro hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hd (by omega)) (by omega)
  have hR2_inj : Set.InjOn (fun i => R (2 * i) n) (Icc 1 h) := by
    intro i hi j hj hij
    rw [R_eq_iff_zmod hn0 h_odd] at hij
    have h2 : (2 : ZMod n) * ((i : ZMod n) - j) = 0 ∨ (2 : ZMod n) * ((i : ZMod n) + j) = 0 := by
      rcases hij with heq | heq <;> [left; right] <;> push_cast at heq <;> linear_combination heq
    have hcop2 : Nat.Coprime 2 n := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr h_odd
    have hu2 : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop2
    rcases h2 with hsub | hadd
    · have hsub' : (i : ZMod n) = j := sub_eq_zero.mp (hu2.mul_right_eq_zero.mp hsub)
      exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
        (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) h_odd (Or.inl hsub')
    · have hadd' : (i : ZMod n) = -j := eq_neg_of_add_eq_zero_left (hu2.mul_right_eq_zero.mp hadd)
      exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
        (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) h_odd (Or.inr hadd')
  have hR2_surj : ∀ u ∈ Icc 1 h, ∃ i ∈ Icc 1 h, R (2 * i) n = u := by
    have hcard : (Icc 1 h).image (fun i => R (2 * i) n) = Icc 1 h := by
      apply eq_of_subset_of_card_le
      · intro z hz; rcases mem_image.mp hz with ⟨i, hi, rfl⟩; exact hR2_mem i hi
      · rw [card_image_of_injOn hR2_inj]
    intro u hu; rw [← hcard] at hu; exact mem_image.mp hu
  let f2 : ℕ × ℕ → ℕ × ℕ := fun ij =>
    if R (2 * ij.1) n < R (2 * ij.2) n then (R (2 * ij.1) n, R (2 * ij.2) n)
    else (R (2 * ij.2) n, R (2 * ij.1) n)
  have h_rhs_sum :
      (∑ ij ∈ orderedPairs h, η (2 * ij.1) * η (2 * ij.2)) =
        ∑ uv ∈ orderedPairs h,
          (if uv.1 % 2 = uv.2 % 2 then 1 else s) * (η uv.1 * η uv.2) := by
    refine Finset.sum_bij (fun ij _ => f2 ij) ?_ ?_ ?_ ?_
    · intro ij hij
      rw [mem_orderedPairs] at hij ⊢
      have hne : R (2 * ij.1) n ≠ R (2 * ij.2) n :=
        fun h => Nat.ne_of_lt hij.2.2 (hR2_inj hij.1 hij.2.1 h)
      dsimp only [f2]
      split_ifs with hlt
      · exact ⟨hR2_mem _ hij.1, hR2_mem _ hij.2.1, hlt⟩
      · exact ⟨hR2_mem _ hij.2.1, hR2_mem _ hij.1, lt_of_le_of_ne (le_of_not_gt hlt) hne.symm⟩
    · intro ab hab cd hcd heq
      rw [mem_orderedPairs] at hab hcd
      dsimp only [f2] at heq
      split_ifs at heq with h1 h2
      · exact Prod.ext (hR2_inj hab.1 hcd.1 (congrArg Prod.fst heq))
          (hR2_inj hab.2.1 hcd.2.1 (congrArg Prod.snd heq))
      · have h12 := hR2_inj hab.1 hcd.2.1 (congrArg Prod.fst heq)
        have h21 := hR2_inj hab.2.1 hcd.1 (congrArg Prod.snd heq)
        omega
      · have h21 := hR2_inj hab.2.1 hcd.1 (congrArg Prod.fst heq)
        have h12 := hR2_inj hab.1 hcd.2.1 (congrArg Prod.snd heq)
        omega
      · exact Prod.ext (hR2_inj hab.1 hcd.1 (congrArg Prod.snd heq))
          (hR2_inj hab.2.1 hcd.2.1 (congrArg Prod.fst heq))
    · intro uv huv
      rw [mem_orderedPairs] at huv
      obtain ⟨i, hi, hfi⟩ := hR2_surj uv.1 huv.1
      obtain ⟨j, hj, hfj⟩ := hR2_surj uv.2 huv.2.1
      have hij_ne : i ≠ j := by rintro rfl; rw [hfi] at hfj; exact Nat.ne_of_lt huv.2.2 hfj
      rcases lt_or_gt_of_ne hij_ne with hij | hij
      · exact ⟨(i, j), mem_orderedPairs.mpr ⟨hi, hj, hij⟩,
          by dsimp only [f2]; rw [if_pos (by rw [hfi, hfj]; exact huv.2.2), hfi, hfj]⟩
      · exact ⟨(j, i), mem_orderedPairs.mpr ⟨hj, hi, hij⟩,
          by dsimp only [f2]; rw [if_neg (by rw [hfi, hfj]; exact not_lt_of_gt huv.2.2), hfi, hfj]⟩
    · intro ij hij
      rw [mem_orderedPairs] at hij
      rw [h_η_R2 ij.1 hij.1, h_η_R2 ij.2 hij.2.1]
      dsimp only [f2]
      by_cases hlt : R (2 * ij.1) n < R (2 * ij.2) n
      · simp only [hlt, ↓reduceIte]
        by_cases h1 : (R (2 * ij.1) n) % 2 = 0 <;> by_cases h2 : (R (2 * ij.2) n) % 2 = 0
        · rw [if_pos h1, if_pos h2, if_pos (by omega)]; ring
        · rw [if_pos h1, if_neg h2, if_neg (by omega)]; ring
        · rw [if_neg h1, if_pos h2, if_neg (by omega)]; ring
        · rw [if_neg h1, if_neg h2, if_pos (by omega)]
          calc (s * η (R (2 * ij.1) n)) * (s * η (R (2 * ij.2) n))
              = (s * s) * (η (R (2 * ij.1) n) * η (R (2 * ij.2) n)) := by ring
            _ = 1 * (η (R (2 * ij.1) n) * η (R (2 * ij.2) n)) := by rw [hs2]
      · simp only [hlt, ↓reduceIte]
        by_cases h1 : (R (2 * ij.1) n) % 2 = 0 <;> by_cases h2 : (R (2 * ij.2) n) % 2 = 0
        · rw [if_pos h1, if_pos h2, if_pos (by omega)]; ring
        · rw [if_pos h1, if_neg h2, if_neg (by omega)]; ring
        · rw [if_neg h1, if_pos h2, if_neg (by omega)]; ring
        · rw [if_neg h1, if_neg h2, if_pos (by omega)]
          calc (s * η (R (2 * ij.1) n)) * (s * η (R (2 * ij.2) n))
              = (s * s) * (η (R (2 * ij.1) n) * η (R (2 * ij.2) n)) := by ring
            _ = 1 * (η (R (2 * ij.2) n) * η (R (2 * ij.1) n)) := by rw [hs2]; ring
  -- Bijection on orderedPairs h for the LHS via (i, j) ↦ sorted (j - i, R (j + i) n)
  let g1 : ℕ × ℕ → ℕ × ℕ := fun ij =>
    if ij.2 + ij.1 ≤ h then (ij.2 - ij.1, ij.2 + ij.1)
    else (min (ij.2 - ij.1) (n - (ij.2 + ij.1)), max (ij.2 - ij.1) (n - (ij.2 + ij.1)))
  have h_lhs_sum :
      (∑ ij ∈ orderedPairs h, η (ij.2 + ij.1) * η (ij.2 - ij.1)) =
        ∑ uv ∈ orderedPairs h,
          (if uv.1 % 2 = uv.2 % 2 then 1 else s) * (η uv.1 * η uv.2) := by
    refine Finset.sum_bij (fun ij _ => g1 ij) ?_ ?_ ?_ ?_
    · intro ij hij
      rw [mem_orderedPairs] at hij ⊢
      have hi1 := (mem_Icc.mp hij.1).1
      have hi2 := (mem_Icc.mp hij.1).2
      have hj1 := (mem_Icc.mp hij.2.1).1
      have hj2 := (mem_Icc.mp hij.2.1).2
      have hij_lt := hij.2.2
      dsimp only [g1]
      split_ifs with hle
      · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, hle⟩, by omega⟩
      · have hne : ij.2 - ij.1 ≠ n - (ij.2 + ij.1) := by omega
        refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
    · intro ab hab cd hcd heq
      rw [mem_orderedPairs] at hab hcd
      have ha1 := (mem_Icc.mp hab.1).1; have ha2 := (mem_Icc.mp hab.1).2
      have hb1 := (mem_Icc.mp hab.2.1).1; have hb2 := (mem_Icc.mp hab.2.1).2
      have hc1 := (mem_Icc.mp hcd.1).1; have hc2 := (mem_Icc.mp hcd.1).2
      have hd1 := (mem_Icc.mp hcd.2.1).1; have hd2 := (mem_Icc.mp hcd.2.1).2
      have hab_lt := hab.2.2; have hcd_lt := hcd.2.2
      dsimp only [g1] at heq
      split_ifs at heq with h1 h2
      · have hf := congrArg Prod.fst heq
        have hs := congrArg Prod.snd heq
        exact Prod.ext (by omega) (by omega)
      · exfalso
        have hf := congrArg Prod.fst heq
        have hs := congrArg Prod.snd heq
        omega
      · exfalso
        have hf := congrArg Prod.fst heq
        have hs := congrArg Prod.snd heq
        omega
      · have hf := congrArg Prod.fst heq
        have hs := congrArg Prod.snd heq
        dsimp only at hf hs
        have hsum_eq : min (ab.2 - ab.1) (n - (ab.2 + ab.1)) +
            max (ab.2 - ab.1) (n - (ab.2 + ab.1)) =
            min (cd.2 - cd.1) (n - (cd.2 + cd.1)) +
            max (cd.2 - cd.1) (n - (cd.2 + cd.1)) := by rw [hf, hs]
        rw [min_add_max, min_add_max] at hsum_eq
        rcases le_or_gt (ab.2 - ab.1) (n - (ab.2 + ab.1)) with hA | hA <;>
        rcases le_or_gt (cd.2 - cd.1) (n - (cd.2 + cd.1)) with hC | hC
        · rw [min_eq_left hA, min_eq_left hC] at hf
          rw [max_eq_right hA, max_eq_right hC] at hs
          exact Prod.ext (by omega) (by omega)
        · rw [min_eq_left hA, min_eq_right (le_of_lt hC)] at hf
          exfalso; omega
        · rw [min_eq_right (le_of_lt hA), min_eq_left hC] at hf
          exfalso; omega
        · rw [min_eq_right (le_of_lt hA), min_eq_right (le_of_lt hC)] at hf
          rw [max_eq_left (le_of_lt hA), max_eq_left (le_of_lt hC)] at hs
          exact Prod.ext (by omega) (by omega)
    · intro uv huv
      rw [mem_orderedPairs] at huv
      have hu1 := (mem_Icc.mp huv.1).1; have hu2 := (mem_Icc.mp huv.1).2
      have hv1 := (mem_Icc.mp huv.2.1).1; have hv2 := (mem_Icc.mp huv.2.1).2
      have huv_lt := huv.2.2
      by_cases hpar : uv.1 % 2 = uv.2 % 2
      · refine ⟨((uv.2 - uv.1) / 2, (uv.2 + uv.1) / 2), ?_, ?_⟩
        · rw [mem_orderedPairs]
          exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · dsimp only [g1]
          rw [if_pos (by omega)]
          ext <;> dsimp only <;> omega
      · refine ⟨((n - uv.2 - uv.1) / 2, (n - uv.2 + uv.1) / 2), ?_, ?_⟩
        · rw [mem_orderedPairs]
          exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · dsimp only [g1]
          rw [if_neg (by omega)]
          have hd1 : (n - uv.2 + uv.1) / 2 - (n - uv.2 - uv.1) / 2 = uv.1 := by omega
          have hd2 : n - ((n - uv.2 + uv.1) / 2 + (n - uv.2 - uv.1) / 2) = uv.2 := by omega
          rw [hd1, hd2, min_eq_left (le_of_lt huv_lt), max_eq_right (le_of_lt huv_lt)]
    · intro ij hij
      rw [mem_orderedPairs] at hij
      have hi1 := (mem_Icc.mp hij.1).1; have hi2 := (mem_Icc.mp hij.1).2
      have hj1 := (mem_Icc.mp hij.2.1).1; have hj2 := (mem_Icc.mp hij.2.1).2
      have hij_lt := hij.2.2
      dsimp only [g1]
      by_cases hle : ij.2 + ij.1 ≤ h
      · simp only [hle, ↓reduceIte]
        rw [if_pos (by omega)]
        ring
      · simp only [hle, ↓reduceIte]
        have hne_par : (min (ij.2 - ij.1) (n - (ij.2 + ij.1))) % 2 ≠
            (max (ij.2 - ij.1) (n - (ij.2 + ij.1))) % 2 := by
          rcases le_total (ij.2 - ij.1) (n - (ij.2 + ij.1)) with h1 | h1
          · rw [min_eq_left h1, max_eq_right h1]; omega
          · rw [min_eq_right h1, max_eq_left h1]; omega
        rw [if_neg hne_par]
        have hsym := h_η_symm (n - (ij.2 + ij.1)) (by omega) (by omega)
        rw [show n - (n - (ij.2 + ij.1)) = ij.2 + ij.1 by omega] at hsym
        rw [hsym]
        rcases le_total (ij.2 - ij.1) (n - (ij.2 + ij.1)) with h1 | h1
        · rw [min_eq_left h1, max_eq_right h1]; ring
        · rw [min_eq_right h1, max_eq_left h1]; ring
  have h_sum_eq :
      (∑ ij ∈ orderedPairs h, η (ij.2 + ij.1) * η (ij.2 - ij.1)) =
        ∑ ij ∈ orderedPairs h, η (2 * ij.1) * η (2 * ij.2) :=
    h_lhs_sum.trans h_rhs_sum.symm
  -- Convert sum equality of {-1, 1} values into equality of counts of -1 terms
  have h_pm_count : ∀ (f : ℕ × ℕ → ℤ),
      (∀ x ∈ orderedPairs h, f x = 1 ∨ f x = -1) →
      (∑ x ∈ orderedPairs h, f x) =
        ((orderedPairs h).card : ℤ) - 2 * (((orderedPairs h).filter (fun x => f x = -1)).card : ℤ) := by
    intro f hf
    have hsplit := Finset.sum_filter_add_sum_filter_not (orderedPairs h) (fun x => f x = -1) f
    have h1 : (∑ x ∈ (orderedPairs h).filter (fun x => f x = -1), f x) =
        -(((orderedPairs h).filter (fun x => f x = -1)).card : ℤ) := by
      calc ∑ x ∈ (orderedPairs h).filter (fun x => f x = -1), f x
          = ∑ _ ∈ (orderedPairs h).filter (fun x => f x = -1), (-1 : ℤ) :=
              Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = -(((orderedPairs h).filter (fun x => f x = -1)).card : ℤ) := by simp
    have h2 : (∑ x ∈ (orderedPairs h).filter (fun x => ¬ f x = -1), f x) =
        (((orderedPairs h).filter (fun x => ¬ f x = -1)).card : ℤ) := by
      calc ∑ x ∈ (orderedPairs h).filter (fun x => ¬ f x = -1), f x
          = ∑ _ ∈ (orderedPairs h).filter (fun x => ¬ f x = -1), (1 : ℤ) := by
              refine Finset.sum_congr rfl (fun x hx => ?_)
              rcases Finset.mem_filter.mp hx with ⟨hx0, hne⟩
              rcases hf x hx0 with hpos | hneg
              · exact hpos
              · exact absurd hneg hne
        _ = (((orderedPairs h).filter (fun x => ¬ f x = -1)).card : ℤ) := by simp
    have hcard := Finset.card_filter_add_card_filter_not (fun x => f x = -1) (s := orderedPairs h)
    omega
  have hL_pm : ∀ ij ∈ orderedPairs h, η (ij.2 + ij.1) * η (ij.2 - ij.1) = 1 ∨
      η (ij.2 + ij.1) * η (ij.2 - ij.1) = -1 := by
    intro ij _
    dsimp only [η]
    split_ifs <;> norm_num
  have hR_pm : ∀ ij ∈ orderedPairs h, η (2 * ij.1) * η (2 * ij.2) = 1 ∨
      η (2 * ij.1) * η (2 * ij.2) = -1 := by
    intro ij _
    dsimp only [η]
    split_ifs <;> norm_num
  rw [h_pm_count _ hL_pm, h_pm_count _ hR_pm] at h_sum_eq
  have hcard_eq : ((orderedPairs h).filter (fun ij => η (ij.2 + ij.1) * η (ij.2 - ij.1) = -1)).card =
      ((orderedPairs h).filter (fun ij => η (2 * ij.1) * η (2 * ij.2) = -1)).card := by omega
  have h_lhs_card :
      ((orderedPairs h).filter (fun ij => η (ij.2 + ij.1) * η (ij.2 - ij.1) = -1)).card =
        invCount h (fun i => R (c * i) n) := by
    rw [invCount_eq_filter_orderedPairs]
    congr 1
    ext ij
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hij, hcond⟩ <;> refine ⟨hij, ?_⟩
    · rw [mem_orderedPairs] at hij
      rw [R_mul_lt_iff_floor_parity hn hc (mem_Icc.mp hij.1).1 hij.2.2 (mem_Icc.mp hij.2.1).2]
      dsimp only [η] at hcond
      split_ifs at hcond with h1 h2 <;> norm_num at hcond <;> omega
    · rw [mem_orderedPairs] at hij
      rw [R_mul_lt_iff_floor_parity hn hc (mem_Icc.mp hij.1).1 hij.2.2 (mem_Icc.mp hij.2.1).2] at hcond
      dsimp only [η]
      split_ifs with h1 h2 <;> omega
  have h_rhs_card :
      ((orderedPairs h).filter (fun ij => η (2 * ij.1) * η (2 * ij.2) = -1)).card =
        ((Icc 1 h).filter (fun i => (c * i) % n ≤ h)).card *
        ((Icc 1 h).filter (fun i => h < (c * i) % n)).card := by
    let Sp := (Icc 1 h).filter (fun i => (c * i) % n ≤ h)
    let Sm := (Icc 1 h).filter (fun i => h < (c * i) % n)
    have hbij : ((orderedPairs h).filter (fun ij => η (2 * ij.1) * η (2 * ij.2) = -1)).card =
        (Sp ×ˢ Sm).card := by
      refine Finset.card_bij (fun ij _ => if (c * ij.1) % n ≤ h then (ij.1, ij.2) else (ij.2, ij.1))
        ?_ ?_ ?_
      · intro ij hij
        rw [Finset.mem_filter, mem_orderedPairs] at hij
        rcases hij with ⟨⟨hi, hj, hij⟩, hneg⟩
        have hdi := h_η_double ij.1 hi
        have hdj := h_η_double ij.2 hj
        dsimp only [Sp, Sm]
        rw [Finset.mem_product]
        by_cases hci : (c * ij.1) % n ≤ h
        · rw [if_pos hci]
          have h1 : η (2 * ij.1) = 1 := hdi.1.mpr hci
          have h2 : η (2 * ij.2) = -1 := by rw [h1, one_mul] at hneg; exact hneg
          exact ⟨Finset.mem_filter.mpr ⟨hi, hci⟩, Finset.mem_filter.mpr ⟨hj, hdj.2.mp h2⟩⟩
        · rw [if_neg hci]
          have h1 : η (2 * ij.1) = -1 := hdi.2.mpr (by omega)
          have h2 : η (2 * ij.2) = 1 := by
            rw [h1] at hneg
            linear_combination -hneg
          exact ⟨Finset.mem_filter.mpr ⟨hj, hdj.1.mp h2⟩, Finset.mem_filter.mpr ⟨hi, by dsimp only; omega⟩⟩
      · intro ab hab cd hcd heq
        rw [Finset.mem_filter, mem_orderedPairs] at hab hcd
        split_ifs at heq with h1 h2
        · exact heq
        · have hf := congrArg Prod.fst heq
          have hs := congrArg Prod.snd heq
          dsimp only at hf hs
          omega
        · have hf := congrArg Prod.fst heq
          have hs := congrArg Prod.snd heq
          dsimp only at hf hs
          omega
        · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro xy hxy
        rw [Finset.mem_product] at hxy
        rcases hxy with ⟨hx, hy⟩
        rw [Finset.mem_filter] at hx hy
        have hne : xy.1 ≠ xy.2 := by intro h; rw [h] at hx; omega
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · refine ⟨(xy.1, xy.2), ?_, ?_⟩
          · rw [Finset.mem_filter, mem_orderedPairs]
            exact ⟨⟨hx.1, hy.1, hlt⟩,
              by rw [(h_η_double xy.1 hx.1).1.mpr hx.2, (h_η_double xy.2 hy.1).2.mpr hy.2]; norm_num⟩
          · simp only [hx.2, ↓reduceIte]
        · refine ⟨(xy.2, xy.1), ?_, ?_⟩
          · rw [Finset.mem_filter, mem_orderedPairs]
            exact ⟨⟨hy.1, hx.1, hlt⟩,
              by rw [(h_η_double xy.2 hy.1).2.mpr hy.2, (h_η_double xy.1 hx.1).1.mpr hx.2]; norm_num⟩
          · have hnot : ¬ (c * xy.2) % n ≤ h := by omega
            simp only [hnot, ↓reduceIte]
    rw [hbij, Finset.card_product]
  rw [← h_lhs_card, ← h_rhs_card, hcard_eq]

/-! ## Case p ≡ 5 (mod 8) and shared `φ` involution machinery -/

lemma exists_nat_sq_eq_neg_one {p : ℕ} (hp_prime : p.Prime) (hp1 : p % 4 = 1) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ (p - 1) / 2 ∧ (a : ZMod p) ^ 2 = -1 ∧ Nat.Coprime a p := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hz_sq : z ^ 2 = -1 := by rw [sq, ← hz]
  have hz_ne0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hz_sq
    have h10 : (-1 : ZMod p) ≠ 0 := by
      intro hneg
      have : (1 : ZMod p) = 0 := neg_eq_zero.mp hneg
      exact one_ne_zero this
    exact h10 hz_sq.symm
  have hz_dvd : ¬ p ∣ z.val := by
    intro hd
    rw [← ZMod.natCast_eq_zero_iff] at hd
    simp only [ZMod.natCast_zmod_val] at hd
    exact hz_ne0 hd
  refine ⟨R z.val p, R_pos hz_dvd hp0, R_le_half hp_odd hp0, ?_, ?_⟩
  · have hRz := R_zmod_eq (k := z.val) hp0
    simp only [ZMod.natCast_zmod_val] at hRz
    rcases hRz with h | h <;> rw [h]
    · exact hz_sq
    · rw [neg_sq]; exact hz_sq
  · have hlt : R z.val p < p := by have := R_le_half (k := z.val) hp_odd hp0; omega
    have hpos : 0 < R z.val p := R_pos hz_dvd hp0
    exact (Nat.coprime_comm.mpr (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)))

lemma inv_R_a_eq_sq {p a : ℕ} (hp_prime : p.Prime) (hp1 : p % 4 = 1)
    (ha_cop : Nat.Coprime a p) (ha_sq : (a : ZMod p) ^ 2 = -1) :
    invCount ((p - 1) / 2) (fun i => R (a * i) p) = ((p - 1) / 4) ^ 2 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  have hp5 : 5 ≤ p := by have := hp_prime.two_le; omega
  let h := (p - 1) / 2
  let m := (p - 1) / 4
  have hh : h = 2 * m := by omega
  have hm0 : 0 < m := by omega
  have hpos : 0 < h := by omega
  have hn : p = 2 * h + 1 := by omega
  let φ : ℕ → ℕ := fun i => R (a * i) p
  let Sp := (Icc 1 h).filter (fun i => (a * i) % p ≤ h)
  let Sm := (Icc 1 h).filter (fun i => h < (a * i) % p)
  have hφ_mem : ∀ i ∈ Icc 1 h, φ i ∈ Icc 1 h := by
    intro i hi
    apply R_mem_Icc hp_odd hp0
    intro hd
    have hpi : p ∣ i := ha_cop.symm.dvd_of_dvd_mul_left hd
    have := (mem_Icc.mp hi).1
    have := (mem_Icc.mp hi).2
    exact absurd (Nat.eq_zero_of_dvd_of_lt hpi (by omega)) (by omega)
  have hφ_invol : ∀ i ∈ Icc 1 h, φ (φ i) = i := by
    intro i hi
    have h2_mem := hφ_mem _ (hφ_mem i hi)
    have heq_mul : φ (φ i) = R (a * (a * i)) p := by
      dsimp only [φ]
      exact R_mul_R_right hp0 hp_odd
    have hrz : (R (a * (a * i)) p : ZMod p) = (i : ZMod p) ∨
        (R (a * (a * i)) p : ZMod p) = -(i : ZMod p) := by
      rcases R_zmod_eq (k := a * (a * i)) hp0 with h | h <;> rw [h]
      · right; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
      · left; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
    rw [← heq_mul] at hrz
    exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp h2_mem).1 (by have := (mem_Icc.mp h2_mem).2; omega)
      (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hp_odd hrz
  have h_swap : ∀ i ∈ Icc 1 h, (i ∈ Sp ↔ φ i ∈ Sm) := by
    intro i hi
    have hi1 := (mem_Icc.mp hi).1
    have hi2 := (mem_Icc.mp hi).2
    have hnd : ¬ p ∣ a * i := by
      intro hd
      have := ha_cop.symm.dvd_of_dvd_mul_left hd
      exact absurd (Nat.eq_zero_of_dvd_of_lt this (by omega)) (by omega)
    have hnd2 : ¬ p ∣ a * φ i := by
      intro hd
      have := ha_cop.symm.dvd_of_dvd_mul_left hd
      have h1 := (mem_Icc.mp (hφ_mem i hi)).1
      have h2 := (mem_Icc.mp (hφ_mem i hi)).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt this (by omega)) (by omega)
    dsimp only [Sp, Sm]
    rw [Finset.mem_filter, Finset.mem_filter]
    have hphi_mem := hφ_mem i hi
    constructor
    · intro ⟨_, hle⟩
      refine ⟨hphi_mem, ?_⟩
      have hφ_eq : φ i = (a * i) % p := by
        dsimp only [φ, R]
        exact min_eq_left (by omega)
      have hmod : (((a * φ i) % p : ℕ) : ZMod p) = -(i : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, hφ_eq, ZMod.natCast_mod, Nat.cast_mul,
          ← mul_assoc, ← sq, ha_sq]
        ring
      have hsum : (((a * φ i) % p + i : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add, hmod, neg_add_cancel]
      rw [ZMod.natCast_eq_zero_iff] at hsum
      have hlt : (a * φ i) % p + i < 2 * p := by
        have := Nat.mod_lt (a * φ i) hp0; omega
      have hpos_m : 0 < (a * φ i) % p :=
        Nat.pos_of_ne_zero (fun h0 => hnd2 (Nat.dvd_of_mod_eq_zero h0))
      have heq : (a * φ i) % p + i = p := by
        rcases hsum with ⟨k, hk⟩
        have hk1 : k = 1 := by
          by_contra hne
          have h0_or_ge2 : k = 0 ∨ 2 ≤ k := by omega
          rcases h0_or_ge2 with rfl | hk2
          · omega
          · have h2p : 2 * p ≤ p * k := by rw [mul_comm 2 p]; exact Nat.mul_le_mul_left p hk2
            omega
        rw [hk1, mul_one] at hk
        exact hk
      omega
    · intro ⟨_, hlt⟩
      refine ⟨hi, ?_⟩
      by_contra hnot
      have hgt : h < (a * i) % p := by omega
      have hφ_eq : φ i = p - (a * i) % p := by
        dsimp only [φ, R]
        exact min_eq_right (by omega)
      have hmod : (((a * φ i) % p : ℕ) : ZMod p) = (i : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, hφ_eq, Nat.cast_sub (le_of_lt (Nat.mod_lt (a * i) hp0)),
          ZMod.natCast_self, zero_sub, ZMod.natCast_mod, Nat.cast_mul]
        linear_combination -(i : ZMod p) * ha_sq
      have hval := congrArg ZMod.val hmod
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp0), ZMod.val_natCast_of_lt (by omega)] at hval
      omega
  have hSp_eq_Sm : Sp.card = Sm.card := by
    refine Finset.card_bij (fun i _ => φ i) ?_ ?_ ?_
    · intro i hi; exact (h_swap i (Finset.mem_filter.mp hi).1).mp hi
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).1
      have hj' := (Finset.mem_filter.mp hj).1
      rw [← hφ_invol i hi', ← hφ_invol j hj', hij]
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).1
      refine ⟨φ y, (h_swap (φ y) (hφ_mem y hy')).mpr ?_, hφ_invol y hy'⟩
      rwa [hφ_invol y hy']
  have hsum_card : Sp.card + Sm.card = h := by
    have := Finset.card_filter_add_card_filter_not (fun i => (a * i) % p ≤ h) (s := Icc 1 h)
    have hsm : (Icc 1 h).filter (fun i => ¬ (a * i) % p ≤ h) = Sm := by
      ext i; simp only [Sm, Finset.mem_filter, not_le]
    rw [hsm] at this
    simpa [Nat.card_Icc] using this
  have hm_eq : Sp.card = m ∧ Sm.card = m := by omega
  rw [inv_R_eq_mul p h a hn hpos ha_cop, hm_eq.1, hm_eq.2, sq]

lemma crossings_mod_two {p a : ℕ} (hp_prime : p.Prime) (hp1 : p % 4 = 1)
    (ha_cop : Nat.Coprime a p) (ha_sq : (a : ZMod p) ^ 2 = -1) :
    let h := (p - 1) / 2
    let m := (p - 1) / 4
    let φ := fun i => R (a * i) p
    let Reps := (Icc 1 h).filter (fun i => i < φ i)
    ((Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2 ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card % 2 =
      (m * (m - 1) / 2) % 2 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  set h := (p - 1) / 2
  set m := (p - 1) / 4
  set φ : ℕ → ℕ := fun i => R (a * i) p
  set Reps := (Icc 1 h).filter (fun i => i < φ i)
  have hφ_mem : ∀ i ∈ Icc 1 h, φ i ∈ Icc 1 h := by
    intro i hi
    have hi1 := (mem_Icc.mp hi).1
    have hi2 := (mem_Icc.mp hi).2
    show φ i ∈ Icc 1 ((p - 1) / 2)
    apply R_mem_Icc hp_odd hp0
    intro hd
    have := ha_cop.symm.dvd_of_dvd_mul_left hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt this (by omega)) (by omega)
  have hφ_invol : ∀ i ∈ Icc 1 h, φ (φ i) = i := by
    intro i hi
    have h2_mem := hφ_mem _ (hφ_mem i hi)
    have heq_mul : φ (φ i) = R (a * (a * i)) p := by
      dsimp only [φ]
      exact R_mul_R_right hp0 hp_odd
    have hrz : (R (a * (a * i)) p : ZMod p) = (i : ZMod p) ∨
        (R (a * (a * i)) p : ZMod p) = -(i : ZMod p) := by
      rcases R_zmod_eq (k := a * (a * i)) hp0 with h | h <;> rw [h]
      · right; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
      · left; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
    rw [← heq_mul] at hrz
    exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp h2_mem).1 (by have := (mem_Icc.mp h2_mem).2; omega)
      (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hp_odd hrz
  have hφ_ne : ∀ i ∈ Icc 1 h, φ i ≠ i := by
    intro i hi heq
    have hRi : R i p = i := R_eq_self (by have := (mem_Icc.mp hi).2; omega) hp_odd
    have hR_eq : R (a * i) p = R i p := by dsimp only [φ] at heq; rw [heq, hRi]
    have hz := (R_eq_iff_zmod hp0 hp_odd).mp hR_eq
    have hi0 : (i : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    have hp2 : p ≠ 2 := by omega
    rcases hz with h1 | h1
    · have ha1 : (a : ZMod p) = 1 := by
        apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1, one_pow]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
    · have ha1 : (a : ZMod p) = -1 := by
        apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1, neg_one_sq]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
  have hReps_card : Reps.card = m := by
    let Reps' := (Icc 1 h).filter (fun i => φ i < i)
    have hbij : Reps.card = Reps'.card := by
      refine Finset.card_bij (fun i _ => φ i) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hφ_mem i hi.1, by rw [hφ_invol i hi.1]; exact hi.2⟩
      · intro i hi j hj hij
        rw [Finset.mem_filter] at hi hj
        rw [← hφ_invol i hi.1, ← hφ_invol j hj.1, hij]
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨φ y, Finset.mem_filter.mpr ⟨hφ_mem y hy.1, ?_⟩, hφ_invol y hy.1⟩
        rw [hφ_invol y hy.1]; exact hy.2
    have hdisj : Disjoint Reps Reps' := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      rw [Finset.mem_filter] at hi hi'
      omega
    have hunion : Reps ∪ Reps' = Icc 1 h := by
      ext i
      simp only [Reps, Reps', Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        rcases lt_or_gt_of_ne (hφ_ne i hi).symm with hlt | hlt
        · left; exact ⟨hi, hlt⟩
        · right; exact ⟨hi, hlt⟩
    have hsum : Reps.card + Reps'.card = h := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
      omega
    omega
  -- Partition orderedPairs h into intra-orbit (m) and inter-orbit over Reps x Reps (x < y)
  let rep : ℕ → ℕ := fun u => if u < φ u then u else φ u
  have h_rep_mem : ∀ u ∈ Icc 1 h, rep u ∈ Reps := by
    intro u hu
    dsimp only [rep, Reps]
    rw [Finset.mem_filter]
    by_cases hlt : u < φ u
    · rw [if_pos hlt]; exact ⟨hu, hlt⟩
    · rw [if_neg hlt]
      have hne := hφ_ne u hu
      exact ⟨hφ_mem u hu, by rw [hφ_invol u hu]; omega⟩
  have h_rep_eq_cases : ∀ u ∈ Icc 1 h, rep u = u ∨ rep u = φ u := by
    intro u hu
    dsimp only [rep]
    split_ifs <;> tauto
  have h_eq_rep_iff : ∀ u v, u ∈ Icc 1 h → v ∈ Icc 1 h → u < v →
      (rep u = rep v ↔ v = φ u) := by
    intro u v hu hv huv
    have hu1 := h_rep_eq_cases u hu
    have hv1 := h_rep_eq_cases v hv
    constructor
    · intro heq
      dsimp only [rep] at heq
      split_ifs at heq with h1 h2
      · omega
      · rw [heq, hφ_invol v hv]
      · exact heq.symm
      · have hφu := hφ_invol u hu
        have hφv := hφ_invol v hv
        rw [← hφu, ← hφv, heq] at huv
        omega
    · rintro rfl
      dsimp only [rep]
      by_cases h1 : u < φ u
      · rw [if_pos h1, if_neg (by rw [hφ_invol u hu]; omega), hφ_invol u hu]
      · have h2 : φ u < u := lt_of_le_of_ne (le_of_not_gt h1) (hφ_ne u hu)
        rw [if_neg h1, if_pos (by rw [hφ_invol u hu]; exact h2)]
  let Rpairs := (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2)
  let Nest := Rpairs.filter (fun xy => φ xy.2 < φ xy.1)
  let Cross := Rpairs.filter (fun xy => xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)
  let invs := (orderedPairs h).filter (fun ij => φ ij.2 < φ ij.1)
  let invs_intra := invs.filter (fun ij => ij.2 = φ ij.1)
  let invs_inter := invs.filter (fun ij => ij.2 ≠ φ ij.1)
  have h_invs_split : invs.card = invs_intra.card + invs_inter.card := by
    have hdisj : Disjoint invs_intra invs_inter := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hunion : invs_intra ∪ invs_inter = invs := by
      ext ij
      simp only [invs_intra, invs_inter, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h_intra_card : invs_intra.card = m := by
    rw [← hReps_card]
    refine Finset.card_bij (fun ij _ => ij.1) ?_ ?_ ?_
    · intro ij hij
      rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs] at hij
      rcases hij with ⟨⟨⟨hi, _, hlt⟩, _⟩, heq⟩
      rw [Finset.mem_filter]
      exact ⟨hi, by rw [← heq]; exact hlt⟩
    · intro ab hab cd hcd heq
      rw [Finset.mem_filter] at hab hcd
      exact Prod.ext heq (by rw [hab.2, hcd.2, heq])
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨(x, φ x), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs]
      exact ⟨⟨⟨hx.1, hφ_mem x hx.1, hx.2⟩, by rw [hφ_invol x hx.1]; exact hx.2⟩, rfl⟩
  let proj : ℕ × ℕ → ℕ × ℕ := fun ij => (min (rep ij.1) (rep ij.2), max (rep ij.1) (rep ij.2))
  have h_proj_mem : ∀ ij ∈ invs_inter, proj ij ∈ Rpairs := by
    intro ij hij
    rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs] at hij
    rcases hij with ⟨⟨⟨hi, hj, hij⟩, _⟩, hne⟩
    have hne_rep : rep ij.1 ≠ rep ij.2 := by
      intro heq
      exact hne ((h_eq_rep_iff ij.1 ij.2 hi hj hij).mp heq)
    dsimp only [proj, Rpairs]
    rw [Finset.mem_filter, Finset.mem_product]
    rcases lt_or_gt_of_ne hne_rep with hlt | hlt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact ⟨⟨h_rep_mem ij.1 hi, h_rep_mem ij.2 hj⟩, hlt⟩
    · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
      exact ⟨⟨h_rep_mem ij.2 hj, h_rep_mem ij.1 hi⟩, hlt⟩
  have h_fiber_card : ∀ xy ∈ Rpairs,
      (invs_inter.filter (fun ij => proj ij = xy)).card =
        (if φ xy.2 < φ xy.1 then 4 else if xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 2 else 0) := by
    intro xy hxy
    dsimp only [Rpairs] at hxy
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    rcases hxy with ⟨⟨hx, hy⟩, hxy_lt⟩
    rw [Finset.mem_filter] at hx hy
    have hx_mem := hx.1; have hx_lt := hx.2
    have hy_mem := hy.1; have hy_lt := hy.2
    have hφx_mem := hφ_mem xy.1 hx_mem
    have hφy_mem := hφ_mem xy.2 hy_mem
    have hφx_ne_x := hφ_ne xy.1 hx_mem
    have hφy_ne_y := hφ_ne xy.2 hy_mem
    have hφ_ne_xy : φ xy.1 ≠ φ xy.2 := fun h => Nat.ne_of_lt hxy_lt (by rw [← hφ_invol xy.1 hx_mem, ← hφ_invol xy.2 hy_mem, h])
    have hφx_ne_y : φ xy.1 ≠ xy.2 := fun h => by rw [← h] at hy_lt; rw [hφ_invol xy.1 hx_mem] at hy_lt; omega
    have hφy_ne_x : φ xy.2 ≠ xy.1 := fun h => by omega
    have h_elem : ∀ ij, ij ∈ invs_inter.filter (fun ij => proj ij = xy) ↔
        ij ∈ invs_inter ∧
        ((ij = (xy.1, xy.2)) ∨ (ij = (xy.1, φ xy.2)) ∨
         (ij = (xy.2, φ xy.1)) ∨ (ij = (φ xy.1, xy.2)) ∨
         (ij = (φ xy.1, φ xy.2)) ∨ (ij = (φ xy.2, φ xy.1))) := by
      intro ij
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hij, hproj⟩
        refine ⟨hij, ?_⟩
        rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs] at hij
        rcases hij with ⟨⟨⟨hi, hj, hij_lt⟩, _⟩, _⟩
        have h1 : rep ij.1 = xy.1 ∧ rep ij.2 = xy.2 ∨ rep ij.1 = xy.2 ∧ rep ij.2 = xy.1 := by
          dsimp only [proj] at hproj
          rcases le_total (rep ij.1) (rep ij.2) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hproj
            left; exact ⟨congrArg Prod.fst hproj, congrArg Prod.snd hproj⟩
          · rw [min_eq_right hle, max_eq_left hle] at hproj
            right; exact ⟨congrArg Prod.snd hproj, congrArg Prod.fst hproj⟩
        have h_in_pair : ∀ u x, u ∈ Icc 1 h → x ∈ Reps → rep u = x → u = x ∨ u = φ x := by
          intro u x hu hx' hru
          rw [Finset.mem_filter] at hx'
          rcases h_rep_eq_cases u hu with h | h
          · left; rw [← hru, h]
          · right; rw [← hru, h, hφ_invol u hu]
        rcases h1 with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · have hu := h_in_pair ij.1 xy.1 hi (Finset.mem_filter.mpr hx) r1
          have hv := h_in_pair ij.2 xy.2 hj (Finset.mem_filter.mpr hy) r2
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · left; exact Prod.ext hu hv
          · right; left; exact Prod.ext hu hv
          · right; right; right; left; exact Prod.ext hu hv
          · right; right; right; right; left; exact Prod.ext hu hv
        · have hu := h_in_pair ij.1 xy.2 hi (Finset.mem_filter.mpr hy) r1
          have hv := h_in_pair ij.2 xy.1 hj (Finset.mem_filter.mpr hx) r2
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exfalso; rw [hu, hv] at hij_lt; omega
          · right; right; left; exact Prod.ext hu hv
          · exfalso; rw [hu, hv] at hij_lt; omega
          · right; right; right; right; right; exact Prod.ext hu hv
      · rintro ⟨hij, hcases⟩
        refine ⟨hij, ?_⟩
        have hrx : rep xy.1 = xy.1 := by dsimp only [rep]; rw [if_pos hx_lt]
        have hry : rep xy.2 = xy.2 := by dsimp only [rep]; rw [if_pos hy_lt]
        have hrφx : rep (φ xy.1) = xy.1 := by
          dsimp only [rep]; rw [if_neg (by rw [hφ_invol xy.1 hx_mem]; omega), hφ_invol xy.1 hx_mem]
        have hrφy : rep (φ xy.2) = xy.2 := by
          dsimp only [rep]; rw [if_neg (by rw [hφ_invol xy.2 hy_mem]; omega), hφ_invol xy.2 hy_mem]
        dsimp only [proj]
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hrx, hry, hrφx, hrφy]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_right (le_of_lt hxy_lt), max_eq_left (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_right (le_of_lt hxy_lt), max_eq_left (le_of_lt hxy_lt)]
    have h_mem_invs : ∀ u v, u ∈ Icc 1 h → v ∈ Icc 1 h →
        ((u, v) ∈ invs_inter ↔ u < v ∧ φ v < φ u ∧ v ≠ φ u) := by
      intro u v hu hv
      simp only [invs_inter, invs, Finset.mem_filter, mem_orderedPairs]
      tauto
    by_cases hnest : φ xy.2 < φ xy.1
    · rw [if_pos hnest]
      have hset : invs_inter.filter (fun ij => proj ij = xy) =
          {(xy.1, xy.2), (xy.1, φ xy.2), (xy.2, φ xy.1), (φ xy.2, φ xy.1)} := by
        ext ij
        rw [h_elem ij]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
          · left; rfl
          · right; left; rfl
          · right; right; left; rfl
          · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
          · exfalso; rw [h_mem_invs _ _ hφx_mem hφy_mem] at hij; omega
          · right; right; right; rfl
        · rintro (rfl | rfl | rfl | rfl)
          · refine ⟨(h_mem_invs _ _ hx_mem hy_mem).mpr ⟨hxy_lt, hnest, hφx_ne_y.symm⟩, Or.inl rfl⟩
          · refine ⟨(h_mem_invs _ _ hx_mem hφy_mem).mpr ⟨by omega, ?_, ?_⟩, Or.inr (Or.inl rfl)⟩
            · rw [hφ_invol xy.2 hy_mem]; omega
            · exact hφ_ne_xy.symm
          · refine ⟨(h_mem_invs _ _ hy_mem hφx_mem).mpr ⟨by omega, ?_, hφ_ne_xy⟩, Or.inr (Or.inr (Or.inl rfl))⟩
            · rw [hφ_invol xy.1 hx_mem]; omega
          · refine ⟨(h_mem_invs _ _ hφy_mem hφx_mem).mpr ⟨hnest, ?_, ?_⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
            · rw [hφ_invol xy.1 hx_mem, hφ_invol xy.2 hy_mem]; exact hxy_lt
            · rw [hφ_invol xy.2 hy_mem]; exact hφx_ne_y
      rw [hset]
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega)]
      rw [Finset.card_singleton]
    · rw [if_neg hnest]
      have hφ_gt : φ xy.1 < φ xy.2 := lt_of_le_of_ne (le_of_not_gt hnest) hφ_ne_xy
      by_cases hcross : xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2
      · rw [if_pos hcross]
        have hset : invs_inter.filter (fun ij => proj ij = xy) =
            {(xy.1, φ xy.2), (xy.2, φ xy.1)} := by
          ext ij
          rw [h_elem ij]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
            · exfalso; rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
            · left; rfl
            · right; rfl
            · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
            · exfalso; rw [h_mem_invs _ _ hφx_mem hφy_mem, hφ_invol xy.1 hx_mem, hφ_invol xy.2 hy_mem] at hij; omega
            · exfalso; rw [h_mem_invs _ _ hφy_mem hφx_mem] at hij; omega
          · rintro (rfl | rfl)
            · refine ⟨(h_mem_invs _ _ hx_mem hφy_mem).mpr ⟨by omega, ?_, ?_⟩, Or.inr (Or.inl rfl)⟩
              · rw [hφ_invol xy.2 hy_mem]; exact hcross.1
              · exact hφ_ne_xy.symm
            · refine ⟨(h_mem_invs _ _ hy_mem hφx_mem).mpr ⟨hcross.1, ?_, hφ_ne_xy⟩, Or.inr (Or.inr (Or.inl rfl))⟩
              · rw [hφ_invol xy.1 hx_mem]; omega
        rw [hset, Finset.card_pair (by intro he; have := congrArg Prod.fst he; have := congrArg Prod.snd he; omega)]
      · rw [if_neg hcross]
        have hdisj : φ xy.1 < xy.2 := by
          have : φ xy.1 ≠ xy.2 := hφx_ne_y
          omega
        have hset : invs_inter.filter (fun ij => proj ij = xy) = ∅ := by
          ext ij
          simp only [Finset.notMem_empty, iff_false]
          intro h
          rw [h_elem ij] at h
          rcases h with ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
          · rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
          · rw [h_mem_invs _ _ hx_mem hφy_mem, hφ_invol xy.2 hy_mem] at hij; omega
          · rw [h_mem_invs _ _ hy_mem hφx_mem] at hij; omega
          · rw [h_mem_invs _ _ hφx_mem hy_mem, hφ_invol xy.1 hx_mem] at hij; omega
          · rw [h_mem_invs _ _ hφx_mem hφy_mem, hφ_invol xy.1 hx_mem, hφ_invol xy.2 hy_mem] at hij; omega
          · rw [h_mem_invs _ _ hφy_mem hφx_mem, hφ_invol xy.1 hx_mem, hφ_invol xy.2 hy_mem] at hij; omega
        rw [hset, Finset.card_empty]
  have h_inter_eq : invs_inter.card = 4 * Nest.card + 2 * Cross.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Rpairs) (fun ij hij => h_proj_mem ij hij)]
    have hsum_congr : (∑ xy ∈ Rpairs, (invs_inter.filter (fun ij => proj ij = xy)).card) =
        ∑ xy ∈ Rpairs, (if φ xy.2 < φ xy.1 then 4 else if xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 2 else 0) :=
      Finset.sum_congr rfl h_fiber_card
    rw [hsum_congr]
    have hsplit_ite : ∀ xy ∈ Rpairs,
        (if φ xy.2 < φ xy.1 then 4 else if xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 2 else 0) =
          (if φ xy.2 < φ xy.1 then 4 else 0) +
          (if xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 2 else 0) := by
      intro xy _
      by_cases h1 : φ xy.2 < φ xy.1
      · simp only [h1, ↓reduceIte]; rw [if_neg (by omega)]
      · simp only [h1, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl hsplit_ite, Finset.sum_add_distrib]
    have h4 : (∑ xy ∈ Rpairs, (if φ xy.2 < φ xy.1 then 4 else 0)) = 4 * Nest.card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ xy ∈ Rpairs, (if xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 2 else 0)) = 2 * Cross.card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h4, h2]
  have h_inv_split : invCount h φ = m + 4 * Nest.card + 2 * Cross.card := by
    rw [invCount_eq_filter_orderedPairs]
    change invs.card = _
    rw [h_invs_split, h_intra_card, h_inter_eq]
    ring
  rw [inv_R_a_eq_sq hp_prime hp1 ha_cop ha_sq] at h_inv_split
  change m ^ 2 = m + 4 * Nest.card + 2 * Cross.card at h_inv_split
  have hm_sq : m * (m - 1) = 2 * (m * (m - 1) / 2) := by
    have heven : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (m - 1), by rw [hk]; ring⟩
      · exact ⟨m * k, by rw [hk, show 2 * k + 1 - 1 = 2 * k by omega]; ring⟩
    exact (Nat.mul_div_cancel' heven).symm
  have hp5 : 5 ≤ p := by have := hp_prime.two_le; omega
  have h_m_le : m ≤ m ^ 2 := by
    have hm1 : 1 ≤ m := by omega
    nlinarith
  have h_2cross : 2 * Cross.card + 4 * Nest.card = 2 * (m * (m - 1) / 2) := by
    have hm2 : m ^ 2 - m = m * (m - 1) := by
      zify [show 1 ≤ m by omega, h_m_le]
      ring
    have hsub : 2 * Cross.card + 4 * Nest.card = m ^ 2 - m := by omega
    conv_lhs => rw [hsub, hm2, hm_sq]
  have h_cross_eq : Cross.card + 2 * Nest.card = m * (m - 1) / 2 := by omega
  have h_cross_mod : Cross.card % 2 = (Cross.card + 2 * Nest.card) % 2 := by omega
  have hCross_eq : Cross = (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2 ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2) := by
    ext xy; simp only [Cross, Rpairs, Finset.mem_filter]; tauto
  dsimp only
  rw [← hCross_eq, h_cross_mod, h_cross_eq]

lemma invCount_eq_mod_two_of_phi_inv (h : ℕ) (φ f : ℕ → ℕ)
    (hφ_mem : ∀ i ∈ Icc 1 h, φ i ∈ Icc 1 h)
    (hφ_invol : ∀ i ∈ Icc 1 h, φ (φ i) = i)
    (hφ_ne : ∀ i ∈ Icc 1 h, φ i ≠ i)
    (hf_inv : ∀ i ∈ Icc 1 h, f (φ i) = f i) :
    let Reps := (Icc 1 h).filter (fun i => i < φ i)
    let Rpairs := (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2)
    invCount h f % 2 =
      (Rpairs.filter (fun xy => f xy.1 ≠ f xy.2 ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card % 2 := by
  dsimp only
  set Reps := (Icc 1 h).filter (fun i => i < φ i)
  set Rpairs := (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2)
  let rep : ℕ → ℕ := fun u => if u < φ u then u else φ u
  have h_rep_mem : ∀ u ∈ Icc 1 h, rep u ∈ Reps := by
    intro u hu
    dsimp only [rep, Reps]
    rw [Finset.mem_filter]
    by_cases hlt : u < φ u
    · rw [if_pos hlt]; exact ⟨hu, hlt⟩
    · rw [if_neg hlt]
      have hne := hφ_ne u hu
      exact ⟨hφ_mem u hu, by rw [hφ_invol u hu]; omega⟩
  have h_rep_eq_cases : ∀ u ∈ Icc 1 h, rep u = u ∨ rep u = φ u := by
    intro u hu; dsimp only [rep]; split_ifs <;> tauto
  have h_eq_rep_iff : ∀ u v, u ∈ Icc 1 h → v ∈ Icc 1 h → u < v → (rep u = rep v ↔ v = φ u) := by
    intro u v hu hv huv
    constructor
    · intro heq
      dsimp only [rep] at heq
      split_ifs at heq with h1 h2
      · omega
      · rw [heq, hφ_invol v hv]
      · exact heq.symm
      · have hφu := hφ_invol u hu
        have hφv := hφ_invol v hv
        rw [← hφu, ← hφv, heq] at huv
        omega
    · rintro rfl
      dsimp only [rep]
      by_cases h1 : u < φ u
      · rw [if_pos h1, if_neg (by rw [hφ_invol u hu]; omega), hφ_invol u hu]
      · have h2 : φ u < u := lt_of_le_of_ne (le_of_not_gt h1) (hφ_ne u hu)
        rw [if_neg h1, if_pos (by rw [hφ_invol u hu]; exact h2)]
  let invs := (orderedPairs h).filter (fun ij => f ij.2 < f ij.1)
  let proj : ℕ × ℕ → ℕ × ℕ := fun ij => (min (rep ij.1) (rep ij.2), max (rep ij.1) (rep ij.2))
  have h_proj_mem : ∀ ij ∈ invs, proj ij ∈ Rpairs := by
    intro ij hij
    rw [Finset.mem_filter, mem_orderedPairs] at hij
    rcases hij with ⟨⟨hi, hj, hij⟩, hflt⟩
    have hne : ij.2 ≠ φ ij.1 := by
      intro heq
      rw [heq, hf_inv ij.1 hi] at hflt
      omega
    have hne_rep : rep ij.1 ≠ rep ij.2 := fun h => hne ((h_eq_rep_iff ij.1 ij.2 hi hj hij).mp h)
    dsimp only [proj, Rpairs]
    rw [Finset.mem_filter, Finset.mem_product]
    rcases lt_or_gt_of_ne hne_rep with hlt | hlt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact ⟨⟨h_rep_mem ij.1 hi, h_rep_mem ij.2 hj⟩, hlt⟩
    · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
      exact ⟨⟨h_rep_mem ij.2 hj, h_rep_mem ij.1 hi⟩, hlt⟩
  have h_fiber_mod : ∀ xy ∈ Rpairs,
      (invs.filter (fun ij => proj ij = xy)).card % 2 =
        if f xy.1 ≠ f xy.2 ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 1 else 0 := by
    intro xy hxy
    dsimp only [Rpairs] at hxy
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    rcases hxy with ⟨⟨hx, hy⟩, hxy_lt⟩
    rw [Finset.mem_filter] at hx hy
    have hx_mem := hx.1; have hx_lt := hx.2
    have hy_mem := hy.1; have hy_lt := hy.2
    have hφx_mem := hφ_mem xy.1 hx_mem
    have hφy_mem := hφ_mem xy.2 hy_mem
    have hφx_ne_x := hφ_ne xy.1 hx_mem
    have hφy_ne_y := hφ_ne xy.2 hy_mem
    have hφ_ne_xy : φ xy.1 ≠ φ xy.2 :=
      fun h => Nat.ne_of_lt hxy_lt (by rw [← hφ_invol xy.1 hx_mem, ← hφ_invol xy.2 hy_mem, h])
    have hφx_ne_y : φ xy.1 ≠ xy.2 :=
      fun h => by rw [← h] at hy_lt; rw [hφ_invol xy.1 hx_mem] at hy_lt; omega
    have hφy_ne_x : φ xy.2 ≠ xy.1 := fun h => by omega
    have hfx : f (φ xy.1) = f xy.1 := hf_inv xy.1 hx_mem
    have hfy : f (φ xy.2) = f xy.2 := hf_inv xy.2 hy_mem
    have h_elem : ∀ ij, ij ∈ invs.filter (fun ij => proj ij = xy) ↔
        ij ∈ invs ∧
        ((ij = (xy.1, xy.2)) ∨ (ij = (xy.1, φ xy.2)) ∨
         (ij = (xy.2, φ xy.1)) ∨ (ij = (φ xy.1, xy.2)) ∨
         (ij = (φ xy.1, φ xy.2)) ∨ (ij = (φ xy.2, φ xy.1))) := by
      intro ij
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hij, hproj⟩
        refine ⟨hij, ?_⟩
        rw [Finset.mem_filter, mem_orderedPairs] at hij
        rcases hij with ⟨⟨hi, hj, hij_lt⟩, _⟩
        have h1 : rep ij.1 = xy.1 ∧ rep ij.2 = xy.2 ∨ rep ij.1 = xy.2 ∧ rep ij.2 = xy.1 := by
          dsimp only [proj] at hproj
          rcases le_total (rep ij.1) (rep ij.2) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hproj
            left; exact ⟨congrArg Prod.fst hproj, congrArg Prod.snd hproj⟩
          · rw [min_eq_right hle, max_eq_left hle] at hproj
            right; exact ⟨congrArg Prod.snd hproj, congrArg Prod.fst hproj⟩
        have h_in_pair : ∀ u x, u ∈ Icc 1 h → x ∈ Reps → rep u = x → u = x ∨ u = φ x := by
          intro u x hu _ hru
          rcases h_rep_eq_cases u hu with h | h
          · left; rw [← hru, h]
          · right; rw [← hru, h, hφ_invol u hu]
        rcases h1 with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · have hu := h_in_pair ij.1 xy.1 hi (Finset.mem_filter.mpr hx) r1
          have hv := h_in_pair ij.2 xy.2 hj (Finset.mem_filter.mpr hy) r2
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · left; exact Prod.ext hu hv
          · right; left; exact Prod.ext hu hv
          · right; right; right; left; exact Prod.ext hu hv
          · right; right; right; right; left; exact Prod.ext hu hv
        · have hu := h_in_pair ij.1 xy.2 hi (Finset.mem_filter.mpr hy) r1
          have hv := h_in_pair ij.2 xy.1 hj (Finset.mem_filter.mpr hx) r2
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exfalso; rw [hu, hv] at hij_lt; omega
          · right; right; left; exact Prod.ext hu hv
          · exfalso; rw [hu, hv] at hij_lt; omega
          · right; right; right; right; right; exact Prod.ext hu hv
      · rintro ⟨hij, hcases⟩
        refine ⟨hij, ?_⟩
        have hrx : rep xy.1 = xy.1 := by dsimp only [rep]; rw [if_pos hx_lt]
        have hry : rep xy.2 = xy.2 := by dsimp only [rep]; rw [if_pos hy_lt]
        have hrφx : rep (φ xy.1) = xy.1 := by
          dsimp only [rep]; rw [if_neg (by rw [hφ_invol xy.1 hx_mem]; omega), hφ_invol xy.1 hx_mem]
        have hrφy : rep (φ xy.2) = xy.2 := by
          dsimp only [rep]; rw [if_neg (by rw [hφ_invol xy.2 hy_mem]; omega), hφ_invol xy.2 hy_mem]
        dsimp only [proj]
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hrx, hry, hrφx, hrφy]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_right (le_of_lt hxy_lt), max_eq_left (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_right (le_of_lt hxy_lt), max_eq_left (le_of_lt hxy_lt)]
    have h_mem_invs : ∀ u v, u ∈ Icc 1 h → v ∈ Icc 1 h →
        ((u, v) ∈ invs ↔ u < v ∧ f v < f u) := by
      intro u v hu hv
      simp only [invs, Finset.mem_filter, mem_orderedPairs]
      tauto
    by_cases hfeq : f xy.1 = f xy.2
    · rw [if_neg (by tauto)]
      have hset : invs.filter (fun ij => proj ij = xy) = ∅ := by
        ext ij
        simp only [Finset.notMem_empty, iff_false]
        intro hmem
        rw [h_elem ij] at hmem
        rcases hmem with ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
        · rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
        · rw [h_mem_invs _ _ hx_mem hφy_mem, hfy] at hij; omega
        · rw [h_mem_invs _ _ hy_mem hφx_mem, hfx] at hij; omega
        · rw [h_mem_invs _ _ hφx_mem hy_mem, hfx] at hij; omega
        · rw [h_mem_invs _ _ hφx_mem hφy_mem, hfx, hfy] at hij; omega
        · rw [h_mem_invs _ _ hφy_mem hφx_mem, hfx, hfy] at hij; omega
      rw [hset, Finset.card_empty]
    · have hne_f : f xy.1 ≠ f xy.2 := hfeq
      rcases lt_or_gt_of_ne hne_f with hf_lt | hf_gt
      · -- f xy.1 < f xy.2: inversions come from (v, u) ∈ {y, φ y} × {x, φ x} with v < u
        by_cases hcross : xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2
        · rw [if_pos ⟨hne_f, hcross⟩]
          have hset : invs.filter (fun ij => proj ij = xy) = {(xy.2, φ xy.1)} := by
            ext ij; rw [h_elem ij]; simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
              · exfalso; rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
              · exfalso; rw [h_mem_invs _ _ hx_mem hφy_mem, hfy] at hij; omega
              · rfl
              · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
              · exfalso; rw [h_mem_invs _ _ hφx_mem hφy_mem] at hij; omega
              · exfalso; rw [h_mem_invs _ _ hφy_mem hφx_mem] at hij; omega
            · rintro rfl
              exact ⟨(h_mem_invs _ _ hy_mem hφx_mem).mpr ⟨hcross.1, by rw [hfx]; exact hf_lt⟩,
                Or.inr (Or.inr (Or.inl rfl))⟩
          rw [hset, Finset.card_singleton]
        · rw [if_neg (by tauto)]
          by_cases hnest : φ xy.2 < φ xy.1
          · have hset : invs.filter (fun ij => proj ij = xy) =
                {(xy.2, φ xy.1), (φ xy.2, φ xy.1)} := by
              ext ij; rw [h_elem ij]; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
                · exfalso; rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
                · exfalso; rw [h_mem_invs _ _ hx_mem hφy_mem, hfy] at hij; omega
                · left; rfl
                · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
                · exfalso; rw [h_mem_invs _ _ hφx_mem hφy_mem] at hij; omega
                · right; rfl
              · rintro (rfl | rfl)
                · exact ⟨(h_mem_invs _ _ hy_mem hφx_mem).mpr ⟨by omega, by rw [hfx]; exact hf_lt⟩,
                    Or.inr (Or.inr (Or.inl rfl))⟩
                · exact ⟨(h_mem_invs _ _ hφy_mem hφx_mem).mpr ⟨hnest, by rw [hfx, hfy]; exact hf_lt⟩,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
            rw [hset, Finset.card_pair (by intro he; have := congrArg Prod.fst he; have := congrArg Prod.snd he; omega)]
          · have hdisj : φ xy.1 < xy.2 := by
              have hφ_gt : φ xy.1 < φ xy.2 := lt_of_le_of_ne (le_of_not_gt hnest) hφ_ne_xy
              omega
            have hset : invs.filter (fun ij => proj ij = xy) = ∅ := by
              ext ij; simp only [Finset.notMem_empty, iff_false]; intro hmem; rw [h_elem ij] at hmem
              rcases hmem with ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
              · rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
              · rw [h_mem_invs _ _ hx_mem hφy_mem, hfy] at hij; omega
              · rw [h_mem_invs _ _ hy_mem hφx_mem] at hij; omega
              · rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
              · rw [h_mem_invs _ _ hφx_mem hφy_mem] at hij; omega
              · rw [h_mem_invs _ _ hφy_mem hφx_mem] at hij; omega
            rw [hset, Finset.card_empty]
      · -- f xy.2 < f xy.1: inversions come from (u, v) ∈ {x, φ x} × {y, φ y} with u < v
        by_cases hcross : xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2
        · rw [if_pos ⟨hne_f, hcross⟩]
          have hset : invs.filter (fun ij => proj ij = xy) =
              {(xy.1, xy.2), (xy.1, φ xy.2), (φ xy.1, φ xy.2)} := by
            ext ij; rw [h_elem ij]; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
              · left; rfl
              · right; left; rfl
              · exfalso; rw [h_mem_invs _ _ hy_mem hφx_mem, hfx] at hij; omega
              · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
              · right; right; rfl
              · exfalso; rw [h_mem_invs _ _ hφy_mem hφx_mem, hfx, hfy] at hij; omega
            · rintro (rfl | rfl | rfl)
              · exact ⟨(h_mem_invs _ _ hx_mem hy_mem).mpr ⟨hxy_lt, hf_gt⟩, Or.inl rfl⟩
              · exact ⟨(h_mem_invs _ _ hx_mem hφy_mem).mpr ⟨by omega, by rw [hfy]; exact hf_gt⟩,
                  Or.inr (Or.inl rfl)⟩
              · exact ⟨(h_mem_invs _ _ hφx_mem hφy_mem).mpr ⟨hcross.2, by rw [hfx, hfy]; exact hf_gt⟩,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
          rw [hset]
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
          rw [Finset.card_pair (by intro he; have := congrArg Prod.fst he; have := congrArg Prod.snd he; omega)]
        · rw [if_neg (by tauto)]
          by_cases hnest : φ xy.2 < φ xy.1
          · have hset : invs.filter (fun ij => proj ij = xy) = {(xy.1, xy.2), (xy.1, φ xy.2)} := by
              ext ij; rw [h_elem ij]; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
                · left; rfl
                · right; rfl
                · exfalso; rw [h_mem_invs _ _ hy_mem hφx_mem, hfx] at hij; omega
                · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
                · exfalso; rw [h_mem_invs _ _ hφx_mem hφy_mem] at hij; omega
                · exfalso; rw [h_mem_invs _ _ hφy_mem hφx_mem, hfx, hfy] at hij; omega
              · rintro (rfl | rfl)
                · exact ⟨(h_mem_invs _ _ hx_mem hy_mem).mpr ⟨hxy_lt, hf_gt⟩, Or.inl rfl⟩
                · exact ⟨(h_mem_invs _ _ hx_mem hφy_mem).mpr ⟨by omega, by rw [hfy]; exact hf_gt⟩,
                    Or.inr (Or.inl rfl)⟩
            rw [hset, Finset.card_pair (by intro he; have := congrArg Prod.fst he; have := congrArg Prod.snd he; omega)]
          · have hdisj : φ xy.1 < xy.2 := by
              have hφ_gt : φ xy.1 < φ xy.2 := lt_of_le_of_ne (le_of_not_gt hnest) hφ_ne_xy
              omega
            have hset : invs.filter (fun ij => proj ij = xy) =
                {(xy.1, xy.2), (xy.1, φ xy.2), (φ xy.1, xy.2), (φ xy.1, φ xy.2)} := by
              ext ij; rw [h_elem ij]; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
                · left; rfl
                · right; left; rfl
                · exfalso; rw [h_mem_invs _ _ hy_mem hφx_mem, hfx] at hij; omega
                · right; right; left; rfl
                · right; right; right; rfl
                · exfalso; rw [h_mem_invs _ _ hφy_mem hφx_mem, hfx, hfy] at hij; omega
              · rintro (rfl | rfl | rfl | rfl)
                · exact ⟨(h_mem_invs _ _ hx_mem hy_mem).mpr ⟨hxy_lt, hf_gt⟩, Or.inl rfl⟩
                · exact ⟨(h_mem_invs _ _ hx_mem hφy_mem).mpr ⟨by omega, by rw [hfy]; exact hf_gt⟩,
                    Or.inr (Or.inl rfl)⟩
                · exact ⟨(h_mem_invs _ _ hφx_mem hy_mem).mpr ⟨hdisj, by rw [hfx]; exact hf_gt⟩,
                    Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
                · exact ⟨(h_mem_invs _ _ hφx_mem hφy_mem).mpr ⟨by omega, by rw [hfx, hfy]; exact hf_gt⟩,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
            rw [hset]
            rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
            rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
            rw [Finset.card_pair (by intro he; have := congrArg Prod.fst he; have := congrArg Prod.snd he; omega)]
  rw [invCount_eq_filter_orderedPairs]
  change invs.card % 2 = _
  rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Rpairs) (fun ij hij => h_proj_mem ij hij)]
  rw [Finset.sum_nat_mod]
  have hsum : (∑ xy ∈ Rpairs, (invs.filter (fun ij => proj ij = xy)).card % 2) =
      ∑ xy ∈ Rpairs, (if f xy.1 ≠ f xy.2 ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 1 else 0) :=
    Finset.sum_congr rfl h_fiber_mod
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]

theorem case_mod8_eq_5 {p : ℕ} (hp_prime : p.Prime) (hp8 : p % 8 = 5) :
    r p % 2 = (p - 5) / 8 % 2 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp1 : p % 4 = 1 := by omega
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  obtain ⟨a, ha1, ha2, ha_sq, ha_cop⟩ := exists_nat_sq_eq_neg_one hp_prime hp1
  set h := (p - 1) / 2
  set m := (p - 1) / 4
  set φ : ℕ → ℕ := fun i => R (a * i) p
  set Reps := (Icc 1 h).filter (fun i => i < φ i)
  set Rpairs := (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2)
  have hφ_mem : ∀ i ∈ Icc 1 h, φ i ∈ Icc 1 h := by
    intro i hi
    show φ i ∈ Icc 1 ((p - 1) / 2)
    apply R_mem_Icc hp_odd hp0
    intro hd
    have hpi := ha_cop.symm.dvd_of_dvd_mul_left hd
    have hi1 := (mem_Icc.mp hi).1; have hi2 := (mem_Icc.mp hi).2
    exact absurd (Nat.eq_zero_of_dvd_of_lt hpi (by omega)) (by omega)
  have hφ_invol : ∀ i ∈ Icc 1 h, φ (φ i) = i := by
    intro i hi
    have h2_mem := hφ_mem _ (hφ_mem i hi)
    have heq_mul : φ (φ i) = R (a * (a * i)) p := by
      dsimp only [φ]; exact R_mul_R_right hp0 hp_odd
    have hrz : (R (a * (a * i)) p : ZMod p) = (i : ZMod p) ∨
        (R (a * (a * i)) p : ZMod p) = -(i : ZMod p) := by
      rcases R_zmod_eq (k := a * (a * i)) hp0 with h | h <;> rw [h]
      · right; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
      · left; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
    rw [← heq_mul] at hrz
    exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp h2_mem).1 (by have := (mem_Icc.mp h2_mem).2; omega)
      (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hp_odd hrz
  have hφ_ne : ∀ i ∈ Icc 1 h, φ i ≠ i := by
    intro i hi heq
    have hRi : R i p = i := R_eq_self (by have := (mem_Icc.mp hi).2; omega) hp_odd
    have hR_eq : R (a * i) p = R i p := by dsimp only [φ] at heq; rw [heq, hRi]
    have hz := (R_eq_iff_zmod hp0 hp_odd).mp hR_eq
    have hi0 : (i : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    have hp2 : p ≠ 2 := by omega
    rcases hz with h1 | h1
    · have ha1' : (a : ZMod p) = 1 := by apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1', one_pow]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
    · have ha1' : (a : ZMod p) = -1 := by apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1', neg_one_sq]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
  have hf_inv : ∀ i ∈ Icc 1 h, R (φ i ^ 4) p = R (i ^ 4) p := by
    intro i _
    dsimp only [φ]
    rw [R_pow_four_of_R_eq hp0 hp_odd (R_eq_self (R_le_half hp_odd hp0) hp_odd)]
    rw [R_eq_iff_zmod hp0 hp_odd]
    left; push_cast; rw [mul_pow, show (a : ZMod p) ^ 4 = ((a : ZMod p) ^ 2) ^ 2 by ring, ha_sq]
    ring
  have hf_ne : ∀ xy ∈ Rpairs, R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p := by
    intro xy hxy heq
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    rcases hxy with ⟨⟨hx, hy⟩, hxy_lt⟩
    rw [Finset.mem_filter] at hx hy
    rw [R_eq_iff_zmod hp0 hp_odd] at heq
    have hy0 : (xy.2 : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hy.1).1; have := (mem_Icc.mp hy.1).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    rcases heq with h4 | h4
    · have hdiff : ((xy.1 : ZMod p) ^ 2 - (xy.2 : ZMod p) ^ 2) *
          ((xy.1 : ZMod p) ^ 2 - (a : ZMod p) ^ 2 * (xy.2 : ZMod p) ^ 2) = 0 := by
        push_cast at h4; rw [ha_sq]; linear_combination h4
      rcases mul_eq_zero.mp hdiff with hsq1 | hsq2
      · have h12 : ((xy.1 : ZMod p) - xy.2) * ((xy.1 : ZMod p) + xy.2) = 0 := by linear_combination hsq1
        rcases mul_eq_zero.mp h12 with hs | ha'
        · have heq' := Icc_zmod_eq_or_neg_eq (mem_Icc.mp hx.1).1 (by have := (mem_Icc.mp hx.1).2; omega)
            (mem_Icc.mp hy.1).1 (by have := (mem_Icc.mp hy.1).2; omega) hp_odd (Or.inl (sub_eq_zero.mp hs))
          omega
        · have heq' := Icc_zmod_eq_or_neg_eq (mem_Icc.mp hx.1).1 (by have := (mem_Icc.mp hx.1).2; omega)
            (mem_Icc.mp hy.1).1 (by have := (mem_Icc.mp hy.1).2; omega) hp_odd (Or.inr (eq_neg_of_add_eq_zero_left ha'))
          omega
      · have h12 : ((xy.1 : ZMod p) - a * xy.2) * ((xy.1 : ZMod p) + a * xy.2) = 0 := by linear_combination hsq2
        rcases mul_eq_zero.mp h12 with hs | ha'
        · have hz : (xy.1 : ZMod p) = (R (a * xy.2) p : ZMod p) ∨
              (xy.1 : ZMod p) = -(R (a * xy.2) p : ZMod p) := by
            rcases R_zmod_eq (k := a * xy.2) hp0 with hr | hr <;> rw [hr]
            · left; push_cast; exact sub_eq_zero.mp hs
            · right; push_cast; linear_combination hs
          have hφy_mem := hφ_mem xy.2 hy.1
          have heq' := Icc_zmod_eq_or_neg_eq (mem_Icc.mp hx.1).1 (by have := (mem_Icc.mp hx.1).2; omega)
            (mem_Icc.mp hφy_mem).1 (by have := (mem_Icc.mp hφy_mem).2; omega) hp_odd hz
          change xy.1 = φ xy.2 at heq'
          have hφx : φ xy.1 = xy.2 := by rw [heq', hφ_invol xy.2 hy.1]
          omega
        · have hz : (xy.1 : ZMod p) = (R (a * xy.2) p : ZMod p) ∨
              (xy.1 : ZMod p) = -(R (a * xy.2) p : ZMod p) := by
            rcases R_zmod_eq (k := a * xy.2) hp0 with hr | hr <;> rw [hr]
            · right; push_cast; exact eq_neg_of_add_eq_zero_left ha'
            · left; push_cast; linear_combination ha'
          have hφy_mem := hφ_mem xy.2 hy.1
          have heq' := Icc_zmod_eq_or_neg_eq (mem_Icc.mp hx.1).1 (by have := (mem_Icc.mp hx.1).2; omega)
            (mem_Icc.mp hφy_mem).1 (by have := (mem_Icc.mp hφy_mem).2; omega) hp_odd hz
          change xy.1 = φ xy.2 at heq'
          have hφx : φ xy.1 = xy.2 := by rw [heq', hφ_invol xy.2 hy.1]
          omega
    · -- (xy.1 : ZMod p)^4 = -(xy.2 : ZMod p)^4 contradicts p % 8 = 5!
      let z : (ZMod p)ˣ := Units.mk0 ((xy.1 : ZMod p) / xy.2) (by
        apply div_ne_zero _ hy0
        intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
        have := (mem_Icc.mp hx.1).1; have := (mem_Icc.mp hx.1).2
        exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega))
      have hz4 : (z : ZMod p) ^ 4 = -1 := by
        change ((xy.1 : ZMod p) / xy.2) ^ 4 = -1
        push_cast at h4 ⊢
        field_simp
        rw [h4]
      have hz8 : z ^ 8 = 1 := by
        ext; push_cast; rw [show (z : ZMod p) ^ 8 = ((z : ZMod p) ^ 4) ^ 2 by ring, hz4]; ring
      have hz4_ne : z ^ 4 ≠ 1 := by
        intro h1
        have hval : (-1 : ZMod p) = 1 := by rw [← hz4, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -hval
        rw [ZMod.natCast_eq_zero_iff] at h20
        have hp2 : p ≠ 2 := by omega
        exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
      have hord : orderOf z = 8 := by
        have hdvd : orderOf z ∣ 8 := orderOf_dvd_of_pow_eq_one hz8
        have hndvd : ¬ orderOf z ∣ 4 := fun hd => hz4_ne (orderOf_dvd_iff_pow_eq_one.mp hd)
        have hpos : 0 < orderOf z := orderOf_pos z
        have hle : orderOf z ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
        interval_cases hord_v : orderOf z <;> simp_all
      have hdvd_card : orderOf z ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
      rw [ZMod.card_units, hord] at hdvd_card
      omega
  have h1 := invCount_eq_mod_two_of_phi_inv h φ (fun i => R (i ^ 4) p) hφ_mem hφ_invol hφ_ne hf_inv
  have hfilter_eq :
      Rpairs.filter (fun xy => R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2) =
        Rpairs.filter (fun xy => xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2) := by
    ext xy
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxy, _, hc⟩; exact ⟨hxy, hc⟩
    · rintro ⟨hxy, hc⟩; exact ⟨hxy, hf_ne xy hxy, hc⟩
  have hc := crossings_mod_two hp_prime hp1 ha_cop ha_sq
  dsimp only at hc
  have hCross_def : ({xy ∈ Rpairs | xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2}) =
      ({xy ∈ {i ∈ Icc 1 ((p - 1) / 2) | i < R (a * i) p} ×ˢ {i ∈ Icc 1 ((p - 1) / 2) | i < R (a * i) p} |
        xy.1 < xy.2 ∧ xy.2 < R (a * xy.1) p ∧ R (a * xy.1) p < R (a * xy.2) p}) := by
    ext xy; simp only [Rpairs, Reps, Finset.mem_filter]; dsimp only [h, φ]; tauto
  rw [r_eq_invCount, h1, hfilter_eq, hCross_def, hc]
  have hm_eq_nat : (p - 1) / 4 = m := rfl
  rw [hm_eq_nat]
  have hm_odd : m = 2 * ((p - 5) / 8) + 1 := by omega
  have hm_prod : m * (m - 1) / 2 = (2 * ((p - 5) / 8) + 1) * ((p - 5) / 8) := by
    rw [hm_odd]
    have : 2 * ((p - 5) / 8) + 1 - 1 = 2 * ((p - 5) / 8) := by omega
    rw [this]
    have : (2 * ((p - 5) / 8) + 1) * (2 * ((p - 5) / 8)) =
        2 * ((2 * ((p - 5) / 8) + 1) * ((p - 5) / 8)) := by ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  rw [hm_prod, Nat.mul_mod, show (2 * ((p - 5) / 8) + 1) % 2 = 1 by omega, one_mul, Nat.mod_mod]

/-! ## Case p ≡ 1 (mod 8) -/

private lemma prod_one_sub_zeta_pow {p : ℕ} (hp_prime : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) :
    ∏ j ∈ Ico 1 p, (1 - ζ ^ j) = (p : ℂ) := by
  have hp0 : 0 < p := hp_prime.pos
  have : NeZero p := ⟨by omega⟩
  have hroots : Polynomial.nthRootsFinset p (1 : ℂ) = (Finset.range p).image (fun j => ζ ^ j) := by
    symm
    apply eq_of_subset_of_card_le
    · intro ξ hξ
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hξ
      rw [Polynomial.mem_nthRootsFinset hp0, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [Finset.card_image_of_injOn]
      · rw [Finset.card_range, Polynomial.nthRootsFinset]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots p (1 : ℂ))
      · intro i hi j hj hij
        rw [Finset.coe_range, Set.mem_Iio] at hi hj
        exact hζ.pow_inj hi hj hij
  have hpoly : (Polynomial.X : Polynomial ℂ) ^ p - 1 =
      ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    rw [Polynomial.X_pow_sub_one_eq_prod hp0 hζ, hroots, Finset.prod_image]
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hζ.pow_inj hi hj hij
  have hrange : Finset.range p = insert 0 (Ico 1 p) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not_mem : 0 ∉ Ico 1 p := by simp
  rw [hrange, Finset.prod_insert h0_not_mem, pow_zero, map_one] at hpoly
  have hgeom : (Polynomial.X : Polynomial ℂ) ^ p - 1 =
      (Polynomial.X - 1) * ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
    rw [mul_comm, geom_sum_mul]
  rw [hgeom] at hpoly
  have hcancel : (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℂ) ^ i) =
      ∏ j ∈ Ico 1 p, (Polynomial.X - Polynomial.C (ζ ^ j)) :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 1) hpoly
  have heval := congrArg (Polynomial.eval 1) hcancel
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_C] at heval
  exact heval.symm

private noncomputable def zpowZMod {p : ℕ} (ζ : ℂ) (u : ZMod p) : ℂ := ζ ^ u.val

private lemma zpowZMod_zero {p : ℕ} {ζ : ℂ} : zpowZMod (p := p) ζ 0 = 1 := by
  simp [zpowZMod, ZMod.val_zero]

private lemma zpowZMod_natCast {p : ℕ} {ζ : ℂ} (hp0 : 0 < p) (hζ : ζ ^ p = 1) (n : ℕ) :
    zpowZMod (p := p) ζ (n : ZMod p) = ζ ^ n := by
  have : NeZero p := ⟨by omega⟩
  dsimp only [zpowZMod]
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma zpowZMod_add {p : ℕ} {ζ : ℂ} (hp0 : 0 < p) (hζ : ζ ^ p = 1) (u v : ZMod p) :
    zpowZMod (p := p) ζ (u + v) = zpowZMod ζ u * zpowZMod ζ v := by
  have : NeZero p := ⟨by omega⟩
  dsimp only [zpowZMod]
  rw [ZMod.val_add]
  have hmod : ζ ^ ((u.val + v.val) % p) = ζ ^ (u.val + v.val) := by
    have h1 : u.val + v.val = p * ((u.val + v.val) / p) + (u.val + v.val) % p :=
      (Nat.div_add_mod (u.val + v.val) p).symm
    conv_rhs => rw [h1, pow_add, pow_mul, hζ, one_pow, one_mul]
  rw [hmod, pow_add]

private lemma zpowZMod_neg {p : ℕ} {ζ : ℂ} (hp0 : 0 < p) (hζ : ζ ^ p = 1) (u : ZMod p) :
    zpowZMod (p := p) ζ (-u) = (zpowZMod ζ u)⁻¹ := by
  have hne : zpowZMod (p := p) ζ u ≠ 0 := by
    dsimp only [zpowZMod]
    apply pow_ne_zero
    intro h0
    rw [h0, zero_pow (by omega)] at hζ
    exact zero_ne_one hζ
  apply eq_inv_of_mul_eq_one_left
  rw [← zpowZMod_add hp0 hζ, neg_add_cancel, zpowZMod_zero]

private lemma two_cos_eq_zpowZMod {p : ℕ} (hp0 : 0 < p) (k : ℕ) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
    2 * (Real.cos (2 * Real.pi * (k : ℝ) / p) : ℂ) =
      zpowZMod (p := p) ζ (k : ZMod p) + zpowZMod (p := p) ζ (-(k : ZMod p)) := by
  dsimp only
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : ζ ^ p = 1 := (Complex.isPrimitiveRoot_exp p (by omega)).pow_eq_one
  rw [zpowZMod_neg hp0 hζ, zpowZMod_natCast hp0 hζ]
  have hcos : (Real.cos (2 * Real.pi * (k : ℝ) / p) : ℂ) =
      (Complex.exp ((2 * Real.pi * (k : ℝ) / p : ℝ) * Complex.I) +
       Complex.exp (-((2 * Real.pi * (k : ℝ) / p : ℝ) * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
    ring_nf
  rw [hcos]
  have hexp : Complex.exp (((2 * Real.pi * (k : ℝ) / p : ℝ) : ℂ) * Complex.I) = ζ ^ k := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.exp_neg, hexp]
  ring

private lemma two_cos_sub_two_cos {p : ℕ} (hp0 : 0 < p) (u v : ZMod p) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
    let e := zpowZMod (p := p) ζ
    (e u + e (-u)) - (e v + e (-v)) = -e (-v) * (e (v - u) - 1) * (e (v + u) - 1) := by
  dsimp only
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : ζ ^ p = 1 := (Complex.isPrimitiveRoot_exp p (by omega)).pow_eq_one
  set e := zpowZMod (p := p) ζ
  have h1 : e (-v) * e (v + u) = e u := by
    dsimp only [e]; rw [← zpowZMod_add hp0 hζ]; congr 1; ring
  have h2 : e (-v) * e (v - u) = e (-u) := by
    rw [← zpowZMod_add hp0 hζ]; congr 1; ring
  have h3 : e (v - u) * e (v + u) = e (v + v) := by
    rw [← zpowZMod_add hp0 hζ]; congr 1; ring
  have h4 : e (-v) * e (v + v) = e v := by
    rw [← zpowZMod_add hp0 hζ]; congr 1; ring
  calc (e u + e (-u)) - (e v + e (-v))
      = -(e v) + e u + e (-u) - e (-v) := by ring
    _ = -(e (-v) * e (v + v)) + e (-v) * e (v + u) + e (-v) * e (v - u) - e (-v) := by
        rw [h1, h2, h4]
    _ = -(e (-v) * (e (v - u) * e (v + u))) + e (-v) * e (v + u) + e (-v) * e (v - u) - e (-v) := by
        rw [h3]
    _ = -e (-v) * (e (v - u) - 1) * (e (v + u) - 1) := by ring

private lemma neg_one_pow_mul_neg_iff {n : ℕ} {B : ℝ} (hB : 0 < B) :
    (-1 : ℝ) ^ n * B < 0 ↔ n % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [neg_one_pow_eq_pow_mod_two, h, pow_zero, one_mul]
    constructor
    · intro hlt; exact absurd hlt (not_lt.mpr (le_of_lt hB))
    · intro h1; exact absurd h1 (by omega)
  · rw [neg_one_pow_eq_pow_mod_two, h, pow_one]
    exact ⟨fun _ => rfl, fun _ => mul_neg_of_neg_of_pos (by norm_num) hB⟩

private lemma mod8_zmod_legendre {p b : ℕ} (hp_prime : p.Prime) (hp8 : p % 8 = 1)
    (hb0_4 : (b : ZMod p) ^ 4 = -1)
    (QuadReps : Finset ℕ) (hQuad_card : QuadReps.card = (p - 1) / 8)
    (hr₀_bij : Set.BijOn (fun xr : ℕ × Fin 4 => R ((xr.1 : ZMod p) * (b : ZMod p) ^ xr.2.val).val p)
      ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4)) : Finset _) : Set (ℕ × Fin 4)) (Icc 1 ((p - 1) / 2)))
    (hr₁_bij : Set.BijOn (fun xr : ℕ × Fin 4 => R (((xr.1 : ZMod p) * ((b : ZMod p) - 1) * (-(b : ZMod p)) ^ xr.2.val)).val p)
      ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4)) : Finset _) : Set (ℕ × Fin 4)) (Icc 1 ((p - 1) / 2)))
    (hr₂_bij : Set.BijOn (fun xr : ℕ × Fin 4 => R (((xr.1 : ZMod p) * ((b : ZMod p) + 1) * (b : ZMod p) ^ xr.2.val)).val p)
      ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4)) : Finset _) : Set (ℕ × Fin 4)) (Icc 1 ((p - 1) / 2)))
    (hr_parity : r p % 2 = ((p - 1) / 8 +
      (((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) - 1) * (-(b : ZMod p)) ^ xr.2.val).val)).card +
       ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) + 1) * (b : ZMod p) ^ xr.2.val).val)).card)) % 2) :
    r p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  have hp17 : 17 ≤ p := by
    have h2 : 2 ≤ p := hp_prime.two_le
    have h9 : p ≠ 9 := by intro h9; rw [h9] at hp_prime; norm_num at hp_prime
    omega
  set h := (p - 1) / 2
  set m := (p - 1) / 4
  set k := (p - 1) / 8
  let b₀ : ZMod p := (b : ZMod p)
  have hb0_ne0 : b₀ ≠ 0 := by
    intro h0; dsimp only [b₀] at h0; rw [h0, zero_pow (by norm_num)] at hb0_4
    exact one_ne_zero (neg_eq_zero.mp hb0_4.symm)
  let a₀ : ZMod p := b₀ ^ 2
  have ha0_sq : a₀ ^ 2 = -1 := by dsimp only [a₀, b₀]; rw [← pow_mul]; exact hb0_4
  have hb0_pows_ne : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → b₀ ^ r ≠ 1 ∧ b₀ ^ r ≠ -1 := by
    intro r hr1 hr3
    have hsq_ne : a₀ ≠ 1 ∧ a₀ ≠ -1 := by
      constructor <;> intro h1
      · have : (-1 : ZMod p) = 1 := by rw [← ha0_sq, h1]; ring
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at h20; have := Nat.le_of_dvd (by norm_num) h20; omega
      · have : (-1 : ZMod p) = 1 := by rw [← ha0_sq, h1]; ring
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at h20; have := Nat.le_of_dvd (by norm_num) h20; omega
    interval_cases r
    · constructor <;> intro h1
      · apply hsq_ne.1; dsimp only [a₀]; rw [pow_one] at h1; rw [h1, one_pow]
      · apply hsq_ne.1; dsimp only [a₀]; rw [pow_one] at h1; rw [h1, neg_one_sq]
    · exact hsq_ne
    · constructor <;> intro h1
      · have h3 : b₀ = -1 := by
          calc b₀ = b₀ * 1 := (mul_one _).symm
            _ = b₀ * b₀ ^ 3 := by rw [h1]
            _ = b₀ ^ 4 := by ring
            _ = -1 := hb0_4
        apply hsq_ne.1; dsimp only [a₀]; rw [h3, neg_one_sq]
      · have h3 : b₀ = 1 := by
          calc b₀ = -b₀ * (-1) := by ring
            _ = -b₀ * b₀ ^ 3 := by rw [h1]
            _ = -(b₀ ^ 4) := by ring
            _ = -(-1) := by rw [hb0_4]
            _ = 1 := by ring
        apply hsq_ne.1; dsimp only [a₀]; rw [h3, one_pow]
  let s₁ : Finset (ℕ × Fin 4) := QuadReps ×ˢ (Finset.univ : Finset (Fin 4))
  let f₁ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ - 1) * (-b₀) ^ xr.2.val
  let f₂ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ + 1) * b₀ ^ xr.2.val
  let N₁ : ℕ := (s₁.filter (fun xr => h < (f₁ xr).val)).card
  let N₂ : ℕ := (s₁.filter (fun xr => h < (f₂ xr).val)).card
  -- Half-factorial in ZMod p
  let H : ZMod p := ∏ r ∈ Icc 1 h, (r : ZMod p)
  have hH_sq : H ^ 2 = -1 := by
    have hwil := ZMod.wilsons_lemma p
    have hfact_eq : ((p - 1).factorial : ZMod p) = ∏ j ∈ Icc 1 (p - 1), (j : ZMod p) := by
      have h_ico : (p - 1).factorial = ∏ j ∈ Icc 1 (p - 1), j := by
        clear hwil
        induction p - 1 with
        | zero => simp
        | succ n ih =>
          rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih, mul_comm]
      rw [h_ico, Nat.cast_prod]
    have hsplit_p : Icc 1 (p - 1) = Icc 1 h ∪ Icc (h + 1) (p - 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj_p : Disjoint (Icc 1 h) (Icc (h + 1) (p - 1)) :=
      Finset.disjoint_left.mpr (fun x h1 h2 => by rw [Finset.mem_Icc] at h1 h2; omega)
    have htop_prod : (∏ j ∈ Icc (h + 1) (p - 1), (j : ZMod p)) = (-1 : ZMod p) ^ h * H := by
      have hbij : (∏ j ∈ Icc (h + 1) (p - 1), (j : ZMod p)) =
          ∏ r ∈ Icc 1 h, (-(r : ZMod p)) := by
        refine Finset.prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 h1 j2 h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
        · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨p - r, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          have : (p - j : ℕ) + j = p := by omega
          have hz : (j : ZMod p) + ((p - j : ℕ) : ZMod p) = 0 := by
            rw [← Nat.cast_add, add_comm, this, ZMod.natCast_self]
          exact eq_neg_of_add_eq_zero_left hz
      rw [hbij]
      have h_mul : (∏ r ∈ Icc 1 h, (-(r : ZMod p))) = ∏ r ∈ Icc 1 h, ((-1 : ZMod p) * (r : ZMod p)) := by
        apply Finset.prod_congr rfl; intro r _; ring
      rw [h_mul, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, show h + 1 - 1 = h by omega]
    rw [hfact_eq, hsplit_p, Finset.prod_union hdisj_p, htop_prod] at hwil
    have hh_even : (-1 : ZMod p) ^ h = 1 := by
      rw [show h = 2 * m by omega, pow_mul]; ring
    rw [hh_even, one_mul, ← sq] at hwil
    change H ^ 2 = -1 at hwil
    exact hwil
  have hR_zmod_side : ∀ (u : ZMod p) (r : ℕ), r ∈ Icc 1 h → R u.val p = r →
      (¬ h < u.val → u = (r : ZMod p)) ∧ (h < u.val → u = -(r : ZMod p)) := by
    intro u r hr hRu
    have hr1 := (mem_Icc.mp hr).1; have hr2 := (mem_Icc.mp hr).2
    have hu_lt : u.val < p := ZMod.val_lt u
    have hu_ne0 : u.val ≠ 0 := by
      intro h0; rw [h0] at hRu; dsimp only [R] at hRu; simp at hRu; omega
    constructor
    · intro hle
      rw [R_eq_self (by omega) hp_odd] at hRu
      rw [← hRu, ZMod.natCast_zmod_val]
    · intro hgt
      have hRu' : R u.val p = p - u.val := by
        dsimp only [R]; rw [Nat.mod_eq_of_lt hu_lt, min_eq_right (by omega)]
      rw [hRu'] at hRu
      have hsum : u.val + r = p := by omega
      have hsum_z : u + (r : ZMod p) = 0 := by
        calc u + (r : ZMod p) = (u.val : ZMod p) + (r : ZMod p) := by rw [ZMod.natCast_zmod_val]
          _ = ((u.val + r : ℕ) : ZMod p) := by push_cast; ring
          _ = (p : ZMod p) := by rw [hsum]
          _ = 0 := ZMod.natCast_self p
      exact eq_neg_of_add_eq_zero_left hsum_z
  have h_prod_bij_sign : ∀ (g : ℕ × Fin 4 → ZMod p)
      (hg_bij : Set.BijOn (fun xr => R (g xr).val p) (s₁ : Set (ℕ × Fin 4)) (Icc 1 h)),
      (∏ xr ∈ s₁, g xr) = (-1 : ZMod p) ^ (s₁.filter (fun xr => h < (g xr).val)).card * H := by
    intro g hg_bij
    have hcongr : (∏ xr ∈ s₁, g xr) =
        ∏ xr ∈ s₁, ((if h < (g xr).val then (-1 : ZMod p) else 1) * (R (g xr).val p : ZMod p)) := by
      apply Finset.prod_congr rfl
      intro xr hxr
      have hr := hg_bij.mapsTo hxr
      have hs := hR_zmod_side (g xr) (R (g xr).val p) hr rfl
      by_cases hgt : h < (g xr).val
      · rw [if_pos hgt, neg_one_mul]; exact hs.2 hgt
      · rw [if_neg hgt, one_mul]; exact hs.1 hgt
    rw [hcongr, Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_filter_mul_prod_filter_not s₁ (fun xr => h < (g xr).val)]
      have h1 : (∏ xr ∈ s₁.filter (fun xr => h < (g xr).val),
          if h < (g xr).val then (-1 : ZMod p) else 1) =
          (-1 : ZMod p) ^ (s₁.filter (fun xr => h < (g xr).val)).card := by
        rw [← Finset.prod_const (b := (-1 : ZMod p))]
        apply Finset.prod_congr rfl; intro xr hxr; rw [if_pos (Finset.mem_filter.mp hxr).2]
      have h2 : (∏ xr ∈ s₁.filter (fun xr => ¬ h < (g xr).val),
          if h < (g xr).val then (-1 : ZMod p) else 1) = 1 :=
        Finset.prod_eq_one (fun xr hxr => if_neg (Finset.mem_filter.mp hxr).2)
      rw [h1, h2, mul_one]
    · refine Finset.prod_bij (fun xr _ => R (g xr).val p)
        (fun xr hxr => hg_bij.mapsTo hxr)
        (fun xr1 h1 xr2 h2 heq => hg_bij.injOn h1 h2 heq)
        (fun r hr => by obtain ⟨xr, hxr, hfxr⟩ := hg_bij.surjOn hr; exact ⟨xr, hxr, hfxr⟩)
        (fun _ _ => rfl)
  have hf1_prod_zmod : (∏ xr ∈ s₁, f₁ xr) = (-1 : ZMod p) ^ N₁ * H :=
    h_prod_bij_sign f₁ hr₁_bij
  have hf2_prod_zmod : (∏ xr ∈ s₁, f₂ xr) = (-1 : ZMod p) ^ N₂ * H :=
    h_prod_bij_sign f₂ hr₂_bij
  let P_x : ZMod p := ∏ x ∈ QuadReps, (x : ZMod p)
  have hPx_8 : P_x ^ 8 = -(-1 : ZMod p) ^ k := by
    let f₀ : ℕ × Fin 4 → ℕ := fun xr => R ((xr.1 : ZMod p) * b₀ ^ xr.2.val).val p
    have hH2_bij : H ^ 2 = ∏ xr ∈ s₁, (f₀ xr : ZMod p) ^ 2 := by
      have h1 : H ^ 2 = ∏ r ∈ Icc 1 h, (r : ZMod p) ^ 2 := by
        dsimp only [H]; rw [sq, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro r _; ring
      rw [h1]
      symm
      refine Finset.prod_bij (fun xr _ => f₀ xr) (fun xr hxr => hr₀_bij.mapsTo hxr)
        (fun xr1 h1 xr2 h2 heq => hr₀_bij.injOn h1 h2 heq)
        (fun r hr => by obtain ⟨xr, hxr, hfxr⟩ := hr₀_bij.surjOn hr; exact ⟨xr, hxr, hfxr⟩)
        (fun _ _ => rfl)
    have hsq_eq : (∏ xr ∈ s₁, (f₀ xr : ZMod p) ^ 2) =
        ∏ xr ∈ s₁, ((xr.1 : ZMod p) * b₀ ^ xr.2.val) ^ 2 := by
      apply Finset.prod_congr rfl
      intro xr _
      have hR := R_zmod_eq (k := ((xr.1 : ZMod p) * b₀ ^ xr.2.val).val) hp0
      simp only [ZMod.natCast_zmod_val] at hR
      rcases hR with h | h <;> dsimp only [f₀] <;> rw [h]
      ring
    rw [hH_sq, hsq_eq] at hH2_bij
    have hcalc : (∏ xr ∈ s₁, ((xr.1 : ZMod p) * b₀ ^ xr.2.val) ^ 2) =
        P_x ^ 8 * (-1 : ZMod p) ^ k := by
      dsimp only [s₁]
      rw [Finset.prod_product]
      have h_inner : ∀ x : ℕ, (∏ r : Fin 4, ((x : ZMod p) * b₀ ^ r.val) ^ 2) =
          (x : ZMod p) ^ 8 * (-1 : ZMod p) := by
        intro x
        rw [Fin.prod_univ_four]
        calc ((x : ZMod p) * b₀ ^ 0) ^ 2 * ((x : ZMod p) * b₀ ^ 1) ^ 2 *
              ((x : ZMod p) * b₀ ^ 2) ^ 2 * ((x : ZMod p) * b₀ ^ 3) ^ 2
            = (x : ZMod p) ^ 8 * (b₀ ^ 4) ^ 3 := by ring
          _ = (x : ZMod p) ^ 8 * (-1 : ZMod p) ^ 3 := by rw [hb0_4]
          _ = (x : ZMod p) ^ 8 * (-1 : ZMod p) := by ring
      have hc2 : (∏ x ∈ QuadReps, ∏ r : Fin 4, ((x : ZMod p) * b₀ ^ r.val) ^ 2) =
          ∏ x ∈ QuadReps, ((x : ZMod p) ^ 8 * (-1 : ZMod p)) :=
        Finset.prod_congr rfl (fun x _ => h_inner x)
      rw [hc2, Finset.prod_mul_distrib, Finset.prod_const, hQuad_card]
      congr 1
      dsimp only [P_x]
      rw [← Finset.prod_pow]
    rw [hcalc] at hH2_bij
    have hk_eq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
      rw [← mul_pow, show (-1 : ZMod p) * (-1 : ZMod p) = 1 by ring, one_pow]
    calc P_x ^ 8 = P_x ^ 8 * ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) := by rw [hk_eq, mul_one]
      _ = (P_x ^ 8 * (-1 : ZMod p) ^ k) * (-1 : ZMod p) ^ k := by ring
      _ = (-1 : ZMod p) * (-1 : ZMod p) ^ k := by rw [← hH2_bij]
      _ = -(-1 : ZMod p) ^ k := by ring
  have hf12_prod_alg : (∏ xr ∈ s₁, f₁ xr) * (∏ xr ∈ s₁, f₂ xr) = -((a₀ - 1) ^ h) := by
    have hp1_alg : (∏ xr ∈ s₁, f₁ xr) = P_x ^ 4 * (b₀ - 1) ^ h * (-a₀) ^ k := by
      dsimp only [s₁, f₁]
      rw [Finset.prod_product]
      have h_in : ∀ x : ℕ, (∏ r : Fin 4, (x : ZMod p) * (b₀ - 1) * (-b₀) ^ r.val) =
          (x : ZMod p) ^ 4 * (b₀ - 1) ^ 4 * (-a₀) := by
        intro x
        rw [Fin.prod_univ_four]
        calc ((x : ZMod p) * (b₀ - 1) * (-b₀) ^ 0) * ((x : ZMod p) * (b₀ - 1) * (-b₀) ^ 1) *
              ((x : ZMod p) * (b₀ - 1) * (-b₀) ^ 2) * ((x : ZMod p) * (b₀ - 1) * (-b₀) ^ 3)
            = (x : ZMod p) ^ 4 * (b₀ - 1) ^ 4 * (b₀ ^ 4 * b₀ ^ 2) := by ring
          _ = (x : ZMod p) ^ 4 * (b₀ - 1) ^ 4 * (-1 * a₀) := by rw [hb0_4]
          _ = (x : ZMod p) ^ 4 * (b₀ - 1) ^ 4 * (-a₀) := by ring
      rw [Finset.prod_congr rfl (fun x _ => h_in x), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, hQuad_card]
      dsimp only [P_x]
      rw [← Finset.prod_pow, ← pow_mul, show 4 * k = h by omega]
    have hp2_alg : (∏ xr ∈ s₁, f₂ xr) = P_x ^ 4 * (b₀ + 1) ^ h * (-a₀) ^ k := by
      dsimp only [s₁, f₂]
      rw [Finset.prod_product]
      have h_in : ∀ x : ℕ, (∏ r : Fin 4, (x : ZMod p) * (b₀ + 1) * b₀ ^ r.val) =
          (x : ZMod p) ^ 4 * (b₀ + 1) ^ 4 * (-a₀) := by
        intro x
        rw [Fin.prod_univ_four]
        calc ((x : ZMod p) * (b₀ + 1) * b₀ ^ 0) * ((x : ZMod p) * (b₀ + 1) * b₀ ^ 1) *
              ((x : ZMod p) * (b₀ + 1) * b₀ ^ 2) * ((x : ZMod p) * (b₀ + 1) * b₀ ^ 3)
            = (x : ZMod p) ^ 4 * (b₀ + 1) ^ 4 * (b₀ ^ 4 * b₀ ^ 2) := by ring
          _ = (x : ZMod p) ^ 4 * (b₀ + 1) ^ 4 * (-1 * a₀) := by rw [hb0_4]
          _ = (x : ZMod p) ^ 4 * (b₀ + 1) ^ 4 * (-a₀) := by ring
      rw [Finset.prod_congr rfl (fun x _ => h_in x), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, hQuad_card]
      dsimp only [P_x]
      rw [← Finset.prod_pow, ← pow_mul, show 4 * k = h by omega]
    rw [hp1_alg, hp2_alg]
    have ha_k : (-a₀) ^ k * (-a₀) ^ k = (-1 : ZMod p) ^ k := by
      rw [← mul_pow, show (-a₀) * (-a₀) = a₀ ^ 2 by ring, ha0_sq]
    have hk_sq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
      rw [← mul_pow, show (-1 : ZMod p) * (-1 : ZMod p) = 1 by ring, one_pow]
    calc (P_x ^ 4 * (b₀ - 1) ^ h * (-a₀) ^ k) * (P_x ^ 4 * (b₀ + 1) ^ h * (-a₀) ^ k)
        = P_x ^ 8 * ((b₀ - 1) * (b₀ + 1)) ^ h * ((-a₀) ^ k * (-a₀) ^ k) := by rw [mul_pow]; ring
      _ = (-(-1 : ZMod p) ^ k) * (b₀ ^ 2 - 1) ^ h * (-1 : ZMod p) ^ k := by
          rw [hPx_8, ha_k]; congr 2; ring
      _ = -(b₀ ^ 2 - 1) ^ h * ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) := by ring
      _ = -((a₀ - 1) ^ h) := by rw [hk_sq, mul_one]
  have hN_pow_eq : (-1 : ZMod p) ^ (N₁ + N₂) = (a₀ - 1) ^ h := by
    have hprod_eq : (-1 : ZMod p) ^ N₁ * H * ((-1 : ZMod p) ^ N₂ * H) = -((a₀ - 1) ^ h) := by
      rw [← hf1_prod_zmod, ← hf2_prod_zmod, hf12_prod_alg]
    have h_lhs : (-1 : ZMod p) ^ N₁ * H * ((-1 : ZMod p) ^ N₂ * H) = -((-1 : ZMod p) ^ (N₁ + N₂)) := by
      calc (-1 : ZMod p) ^ N₁ * H * ((-1 : ZMod p) ^ N₂ * H)
          = ((-1 : ZMod p) ^ N₁ * (-1 : ZMod p) ^ N₂) * H ^ 2 := by ring
        _ = (-1 : ZMod p) ^ (N₁ + N₂) * (-1) := by rw [← pow_add, hH_sq]
        _ = -((-1 : ZMod p) ^ (N₁ + N₂)) := by ring
    rw [h_lhs] at hprod_eq
    exact neg_inj.mp hprod_eq
  have hp_div2 : p / 2 = h := by omega
  have h_leg_neg1 : legendreSym p (-1) = 1 := by
    have hsq_neg1 : IsSquare (-1 : ZMod p) := ⟨a₀, by rw [← sq]; exact ha0_sq.symm⟩
    have hne0 : ((-1 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have : (1 : ZMod p) = 0 := by simp at h0
      exact one_ne_zero this
    exact (legendreSym.eq_one_iff p hne0).mpr (by simpa using hsq_neg1)
  have h_leg_two : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, hp8]
    decide
  let c₀ : ZMod p := b₀ + b₀⁻¹
  have hc0_sq : c₀ ^ 2 = 2 := by
    have hb2_inv : (b₀ ^ 2)⁻¹ = -(b₀ ^ 2) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      calc -(b₀ ^ 2) * b₀ ^ 2 = -(b₀ ^ 4) := by ring
        _ = -(-1) := by rw [hb0_4]
        _ = 1 := by ring
    calc c₀ ^ 2 = (b₀ + b₀⁻¹) ^ 2 := rfl
      _ = b₀ ^ 2 + 2 * (b₀ * b₀⁻¹) + (b₀ ^ 2)⁻¹ := by ring
      _ = b₀ ^ 2 + 2 * 1 + -(b₀ ^ 2) := by rw [mul_inv_cancel₀ hb0_ne0, hb2_inv]
      _ = 2 := by ring
  have hc0_ne0 : c₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hc0_sq
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; exact hc0_sq.symm
    rw [ZMod.natCast_eq_zero_iff] at h20
    have := Nat.le_of_dvd (by norm_num) h20
    omega
  have ha0_plus_sq : (a₀ + 1) ^ 2 = (b₀ * c₀) ^ 2 := by
    calc (a₀ + 1) ^ 2 = (b₀ ^ 2 + 1) ^ 2 := rfl
      _ = b₀ ^ 4 + 2 * b₀ ^ 2 + 1 := by ring
      _ = -1 + 2 * b₀ ^ 2 + 1 := by rw [hb0_4]
      _ = b₀ ^ 2 * 2 := by ring
      _ = b₀ ^ 2 * c₀ ^ 2 := by rw [hc0_sq]
      _ = (b₀ * c₀) ^ 2 := by ring
  have h_leg_a0_sub : legendreSym p ((a₀ - 1).val : ℤ) = legendreSym p ((a₀ + 1).val : ℤ) := by
    have hmul : (((a₀ - 1).val : ℤ) * ((a₀ + 1).val : ℤ) : ZMod p) = (-2 : ℤ) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      calc (a₀ - 1) * (a₀ + 1) = a₀ ^ 2 - 1 := by ring
        _ = -1 - 1 := by rw [ha0_sq]
        _ = (-2 : ZMod p) := by push_cast; ring
    have hneg2 : legendreSym p (-2) = 1 := by
      rw [show (-2 : ℤ) = (-1) * 2 by ring, legendreSym.mul, h_leg_neg1, h_leg_two]; ring
    have hleg_mul : legendreSym p (((a₀ - 1).val : ℤ) * ((a₀ + 1).val : ℤ)) = 1 := by
      have h1 := legendreSym.eq_pow p (((a₀ - 1).val : ℤ) * ((a₀ + 1).val : ℤ))
      have h2 := legendreSym.eq_pow p (-2)
      rw [Int.cast_mul, hmul, ← h2, hneg2] at h1
      have h_ne : (-1 : ZMod p) ≠ 1 ∧ (-1 : ZMod p) ≠ 0 ∧ (1 : ZMod p) ≠ 0 := by
        refine ⟨?_, ?_, one_ne_zero⟩
        · intro h1'; have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -h1'
          rw [ZMod.natCast_eq_zero_iff] at h20; have := Nat.le_of_dvd (by norm_num) h20; omega
        · intro h0; exact one_ne_zero (neg_eq_zero.mp h0)
      by_cases hz : (((((a₀ - 1).val : ℤ) * ((a₀ + 1).val : ℤ)) : ZMod p) = 0)
      · rw [(legendreSym.eq_zero_iff p _).mpr (by simpa only [Int.cast_mul] using hz)] at h1
        simp at h1
      · by_cases hsq : IsSquare (((((a₀ - 1).val : ℤ) * ((a₀ + 1).val : ℤ)) : ZMod p))
        · exact (legendreSym.eq_one_iff p (by simpa only [Int.cast_mul] using hz)).mpr
            (by simpa only [Int.cast_mul] using hsq)
        · rw [(legendreSym.eq_neg_one_iff p).mpr (by simpa only [Int.cast_mul] using hsq)] at h1
          simp at h1; exact absurd h1 h_ne.1
    rw [legendreSym.mul] at hleg_mul
    by_cases h1 : legendreSym p ((a₀ - 1).val : ℤ) = 1
    · rw [h1, one_mul] at hleg_mul; rw [h1, hleg_mul]
    · have ha_sub_ne0 : ((a₀ - 1 : ZMod p) ≠ 0) := by
        intro h0; exact (hb0_pows_ne 2 (by omega) (by omega)).1 (sub_eq_zero.mp h0)
      have ha_sub_neg1 : legendreSym p ((a₀ - 1).val : ℤ) = -1 := by
        apply (legendreSym.eq_neg_one_iff p).mpr
        intro hsq
        exact h1 ((legendreSym.eq_one_iff p (by simpa using ha_sub_ne0)).mpr hsq)
      have ha_add_neg1 : legendreSym p ((a₀ + 1).val : ℤ) = -1 := by
        rw [ha_sub_neg1] at hleg_mul; linear_combination -hleg_mul
      rw [ha_sub_neg1, ha_add_neg1]
  have h_leg_a0_plus : legendreSym p ((a₀ + 1).val : ℤ) =
      legendreSym p (b₀.val : ℤ) * legendreSym p (c₀.val : ℤ) := by
    have h_or : a₀ + 1 = b₀ * c₀ ∨ a₀ + 1 = -(b₀ * c₀) := sq_eq_sq_iff_eq_or_eq_neg.mp ha0_plus_sq
    have h_bc_ne0 : ((b₀ * c₀ : ZMod p) ≠ 0) := mul_ne_zero hb0_ne0 hc0_ne0
    have h_ap_ne0 : ((a₀ + 1 : ZMod p) ≠ 0) := fun h0 =>
      (hb0_pows_ne 2 (by omega) (by omega)).2 (add_eq_zero_iff_eq_neg.mp h0)
    have hsq_iff : IsSquare (((a₀ + 1).val : ℤ) : ZMod p) ↔
        IsSquare (((((b₀.val : ℤ) * (c₀.val : ℤ) : ℤ)) : ZMod p)) := by
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      rcases h_or with h | h
      · rw [h]
      · rw [h]
        constructor <;> rintro ⟨w, hw⟩
        · refine ⟨a₀ * w, ?_⟩
          calc b₀ * c₀ = -(-(b₀ * c₀)) := by ring
            _ = -(w * w) := by rw [← hw]
            _ = a₀ ^ 2 * (w * w) := by rw [ha0_sq]; ring
            _ = (a₀ * w) * (a₀ * w) := by ring
        · refine ⟨a₀ * w, ?_⟩
          calc -(b₀ * c₀) = -(w * w) := by rw [← hw]
            _ = a₀ ^ 2 * (w * w) := by rw [ha0_sq]; ring
            _ = (a₀ * w) * (a₀ * w) := by ring
    have h_mul_ne0 : ((((b₀.val : ℤ) * (c₀.val : ℤ) : ℤ)) : ZMod p) ≠ 0 := by
      simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using h_bc_ne0
    have h_ap_z : (((a₀ + 1).val : ℤ) : ZMod p) ≠ 0 := by simpa using h_ap_ne0
    rw [← legendreSym.mul]
    by_cases hsq : IsSquare (((a₀ + 1).val : ℤ) : ZMod p)
    · rw [(legendreSym.eq_one_iff p h_ap_z).mpr hsq,
        (legendreSym.eq_one_iff p h_mul_ne0).mpr (hsq_iff.mp hsq)]
    · rw [(legendreSym.eq_neg_one_iff p).mpr hsq,
        (legendreSym.eq_neg_one_iff p).mpr (fun hs => hsq (hsq_iff.mpr hs))]
  have h_leg_r : ((-1 : ℤ) ^ r p : ZMod p) = (legendreSym p (c₀.val : ℤ) : ZMod p) := by
    have hpow_N : ((legendreSym p ((a₀ - 1).val : ℤ) : ℤ) : ZMod p) = (-1 : ZMod p) ^ (N₁ + N₂) := by
      rw [legendreSym.eq_pow, hp_div2, hN_pow_eq]; push_cast; simp
    have hpow_b : ((legendreSym p (b₀.val : ℤ) : ℤ) : ZMod p) = (-1 : ZMod p) ^ k := by
      rw [legendreSym.eq_pow, hp_div2]; push_cast; simp only [ZMod.natCast_zmod_val]
      rw [show h = 4 * k by omega, pow_mul, hb0_4]
    have hneg_r : ((-1 : ℤ) ^ r p : ZMod p) = (-1 : ZMod p) ^ (k + (N₁ + N₂)) := by
      push_cast
      rw [neg_one_pow_eq_pow_mod_two (n := r p), hr_parity, ← neg_one_pow_eq_pow_mod_two]
    rw [hneg_r, pow_add, ← hpow_b, ← hpow_N, h_leg_a0_sub, h_leg_a0_plus]
    push_cast
    have h_leg_b_sq : (legendreSym p (b₀.val : ℤ)) ^ 2 = 1 := by
      have hb_ne0 : ((b₀.val : ℤ) : ZMod p) ≠ 0 := by simpa using hb0_ne0
      by_cases hsq : IsSquare ((b₀.val : ℤ) : ZMod p)
      · rw [(legendreSym.eq_one_iff p hb_ne0).mpr hsq]; ring
      · rw [(legendreSym.eq_neg_one_iff p).mpr hsq]; ring
    calc ((legendreSym p (b₀.val : ℤ) : ZMod p)) *
          ((legendreSym p (b₀.val : ℤ) : ZMod p) * (legendreSym p (c₀.val : ℤ) : ZMod p))
        = ((legendreSym p (b₀.val : ℤ) ^ 2 : ℤ) : ZMod p) * (legendreSym p (c₀.val : ℤ) : ZMod p) := by
            push_cast; ring
      _ = (legendreSym p (c₀.val : ℤ) : ZMod p) := by rw [h_leg_b_sq]; simp
  have hc0_z : ((c₀.val : ℤ) : ZMod p) ≠ 0 := by simpa using hc0_ne0
  have h_r_iff_c0 : r p % 2 = 0 ↔ IsSquare c₀ := by
    have h_ne_neg1_1 : (-1 : ZMod p) ≠ 1 := by
      intro h1'; have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -h1'
      rw [ZMod.natCast_eq_zero_iff] at h20; have := Nat.le_of_dvd (by norm_num) h20; omega
    have h_c0_sq : IsSquare ((c₀.val : ℤ) : ZMod p) ↔ IsSquare c₀ := by
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [Int.cast_neg, Int.cast_one] at h_leg_r
    rcases Nat.mod_two_eq_zero_or_one (r p) with hr0 | hr1 <;>
    by_cases hsq : IsSquare c₀
    · exact ⟨fun _ => hsq, fun _ => hr0⟩
    · exfalso
      rw [neg_one_pow_eq_pow_mod_two, hr0, pow_zero] at h_leg_r
      rw [(legendreSym.eq_neg_one_iff p).mpr (fun hs => hsq (h_c0_sq.mp hs))] at h_leg_r
      exact h_ne_neg1_1 (by simpa using h_leg_r.symm)
    · exfalso
      rw [neg_one_pow_eq_pow_mod_two, hr1, pow_one] at h_leg_r
      rw [(legendreSym.eq_one_iff p hc0_z).mpr (h_c0_sq.mpr hsq)] at h_leg_r
      exact h_ne_neg1_1 (by simpa using h_leg_r)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h hsq⟩
  rw [h_r_iff_c0]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(y.val : ℤ), ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [show y ^ 4 = (y * y) ^ 2 by ring, ← hy, hc0_sq]
  · rintro ⟨x, hx⟩
    rw [← ZMod.intCast_eq_intCast_iff] at hx
    push_cast at hx
    have hsq_eq : ((x : ZMod p) ^ 2) ^ 2 = c₀ ^ 2 := by
      rw [← pow_mul, hc0_sq]; simpa using hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h1
    · exact ⟨(x : ZMod p), by rw [← sq]; exact h1.symm⟩
    · refine ⟨a₀ * (x : ZMod p), ?_⟩
      calc c₀ = -(-(c₀)) := by ring
        _ = -((x : ZMod p) ^ 2) := by rw [← h1]
        _ = a₀ ^ 2 * (x : ZMod p) ^ 2 := by rw [ha0_sq]; ring
        _ = (a₀ * (x : ZMod p)) * (a₀ * (x : ZMod p)) := by ring

private lemma mod_two_of_add_eq {A B C k : ℕ} (h1 : A = B + C) (h2 : A % 2 = k % 2) :
    B % 2 = (k + C) % 2 := by
  omega

private lemma mod8_complex_sign {p b : ℕ} (hp_prime : p.Prime) (hp8 : p % 8 = 1)
    (hb0_4 : (b : ZMod p) ^ 4 = -1)
    (QuadReps QuadReps_cross : Finset ℕ)
    (φ ψ : ℕ → ℕ)
    (hψ_def : ∀ i, ψ i = R (b * i) p)
    (hφ_eq_b2 : ∀ i, φ i = R (b ^ 2 * i) p)
    (hψ_3 : ∀ i, φ (ψ i) = R (b ^ 3 * i) p)
    (Δ : ℕ → ℝ)
    (hΔ_def : ∀ x, Δ x =
      (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
      (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)) *
      (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
      (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)))
    (hP_neg_iff : (∏ x ∈ QuadReps, (16 * Δ x)) < 0 ↔ QuadReps_cross.card % 2 = 1)
    (hr₁_bij : Set.BijOn (fun xr : ℕ × Fin 4 =>
      R ((xr.1 : ZMod p) * ((b : ZMod p) - 1) * (-(b : ZMod p)) ^ xr.2.val).val p)
      ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4)) : Finset (ℕ × Fin 4)) : Set (ℕ × Fin 4))
      (Icc 1 ((p - 1) / 2)))
    (hr₂_bij : Set.BijOn (fun xr : ℕ × Fin 4 =>
      R ((xr.1 : ZMod p) * ((b : ZMod p) + 1) * (b : ZMod p) ^ xr.2.val).val p)
      ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4)) : Finset (ℕ × Fin 4)) : Set (ℕ × Fin 4))
      (Icc 1 ((p - 1) / 2))) :
    QuadReps_cross.card % 2 =
      (((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) - 1) * (-(b : ZMod p)) ^ xr.2.val).val)).card +
       ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) + 1) * (b : ZMod p) ^ xr.2.val).val)).card) % 2 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  set h := (p - 1) / 2
  let b₀ : ZMod p := (b : ZMod p)
  let s₁ : Finset (ℕ × Fin 4) := QuadReps ×ˢ Finset.univ
  let f₁ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ - 1) * (-b₀) ^ xr.2.val
  let f₂ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ + 1) * b₀ ^ xr.2.val
  let r₁ : ℕ × Fin 4 → ℕ := fun xr => R (f₁ xr).val p
  let r₂ : ℕ × Fin 4 → ℕ := fun xr => R (f₂ xr).val p
  let P_real : ℝ := ∏ x ∈ QuadReps, (16 * Δ x)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ_prim : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (by omega)
  have hζ : ζ ^ p = 1 := hζ_prim.pow_eq_one
  let e : ZMod p → ℂ := zpowZMod (p := p) ζ
  have he_add : ∀ u v, e (u + v) = e u * e v := fun u v => zpowZMod_add hp0 hζ u v
  have he_zero : e 0 = 1 := zpowZMod_zero
  have he_prod : ∀ {α : Type} (S : Finset α) (g : α → ZMod p),
      (∏ a ∈ S, e (g a)) = e (∑ a ∈ S, g a) := by
    intro α S g
    induction S using Finset.cons_induction with
    | empty => simp [he_zero]
    | cons a S ha ih => rw [Finset.prod_cons, Finset.sum_cons, he_add, ih]
  have he_zmod_cos : ∀ u : ℕ, (2 * (Real.cos (2 * Real.pi * (u : ℝ) / p) : ℂ)) =
      e (u : ZMod p) + e (-(u : ZMod p)) := by
    intro u; exact two_cos_eq_zpowZMod hp0 u
  have he_R_cos : ∀ z : ℕ, (e (R z p : ZMod p) + e (-(R z p : ZMod p))) =
      e (z : ZMod p) + e (-(z : ZMod p)) := by
    intro z
    rcases R_zmod_eq (k := z) hp0 with h | h <;> rw [h]
    rw [neg_neg, add_comm]
  have hΔ_complex : ∀ x : ℕ, (16 * Δ x : ℂ) =
      e (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p)) *
        (∏ r : Fin 4, (e (f₁ (x, r)) - 1)) * (∏ r : Fin 4, (e (f₂ (x, r)) - 1)) := by
    intro x
    have h16 : (16 * Δ x : ℂ) =
        (2 * (Real.cos (2 * Real.pi * (x : ℝ) / p) : ℂ) - 2 * (Real.cos (2 * Real.pi * (ψ x : ℝ) / p) : ℂ)) *
        (2 * (Real.cos (2 * Real.pi * (x : ℝ) / p) : ℂ) - 2 * (Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p) : ℂ)) *
        (2 * (Real.cos (2 * Real.pi * (φ x : ℝ) / p) : ℂ) - 2 * (Real.cos (2 * Real.pi * (ψ x : ℝ) / p) : ℂ)) *
        (2 * (Real.cos (2 * Real.pi * (φ x : ℝ) / p) : ℂ) - 2 * (Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p) : ℂ)) := by
      rw [hΔ_def x]; push_cast; ring
    rw [h16, he_zmod_cos x, he_zmod_cos (ψ x), he_zmod_cos (φ (ψ x)), he_zmod_cos (φ x)]
    have h_ψ : e (ψ x : ZMod p) + e (-(ψ x : ZMod p)) =
        e (b₀ * (x : ZMod p)) + e (-(b₀ * (x : ZMod p))) := by
      rw [hψ_def x, he_R_cos (b * x)]; push_cast; rfl
    have h_φ : e (φ x : ZMod p) + e (-(φ x : ZMod p)) =
        e (b₀ ^ 2 * (x : ZMod p)) + e (-(b₀ ^ 2 * (x : ZMod p))) := by
      rw [hφ_eq_b2, he_R_cos (b ^ 2 * x)]; push_cast; rfl
    have h_φψ : e (φ (ψ x) : ZMod p) + e (-(φ (ψ x) : ZMod p)) =
        e (b₀ ^ 3 * (x : ZMod p)) + e (-(b₀ ^ 3 * (x : ZMod p))) := by
      rw [hψ_3, he_R_cos (b ^ 3 * x)]; push_cast; rfl
    rw [h_ψ, h_φ, h_φψ]
    rw [two_cos_sub_two_cos hp0 _ _, two_cos_sub_two_cos hp0 _ _,
      two_cos_sub_two_cos hp0 _ _, two_cos_sub_two_cos hp0 _ _]
    change _ = e (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p)) *
        (∏ r : Fin 4, (e (f₁ (x, r)) - 1)) * (∏ r : Fin 4, (e (f₂ (x, r)) - 1))
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    have hf1_0 : f₁ (x, 0) = b₀ * x - x := by dsimp only [f₁]; simp; ring
    have hf1_1 : f₁ (x, 1) = b₀ * x - b₀ ^ 2 * x := by dsimp only [f₁]; simp; ring
    have hf1_2 : f₁ (x, 2) = b₀ ^ 3 * x - b₀ ^ 2 * x := by dsimp only [f₁]; simp; ring
    have hf1_3 : f₁ (x, 3) = b₀ ^ 3 * x + x := by
      dsimp only [f₁]; simp
      calc (x : ZMod p) * (b₀ - 1) * (-b₀) ^ 3
          = (x : ZMod p) * (-(b₀ ^ 4) + b₀ ^ 3) := by ring
        _ = (x : ZMod p) * (-(-1) + b₀ ^ 3) := by rw [hb0_4]
        _ = b₀ ^ 3 * x + x := by ring
    have hf2_0 : f₂ (x, 0) = b₀ * x + x := by dsimp only [f₂]; simp; ring
    have hf2_1 : f₂ (x, 1) = b₀ * x + b₀ ^ 2 * x := by dsimp only [f₂]; simp; ring
    have hf2_2 : f₂ (x, 2) = b₀ ^ 3 * x + b₀ ^ 2 * x := by dsimp only [f₂]; simp; ring
    have hf2_3 : f₂ (x, 3) = b₀ ^ 3 * x - x := by
      dsimp only [f₂]; simp
      calc (x : ZMod p) * (b₀ + 1) * b₀ ^ 3
          = (x : ZMod p) * (b₀ ^ 4 + b₀ ^ 3) := by ring
        _ = (x : ZMod p) * (-1 + b₀ ^ 3) := by rw [hb0_4]
        _ = b₀ ^ 3 * x - x := by ring
    rw [hf1_0, hf1_1, hf1_2, hf1_3, hf2_0, hf2_1, hf2_2, hf2_3]
    have hpre : (-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x))) * (-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x))) =
        e (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p)) := by
      rw [show (-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x))) * (-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x))) =
        e (-(b₀ * x)) * e (-(b₀ ^ 3 * x)) * e (-(b₀ * x)) * e (-(b₀ ^ 3 * x)) by ring]
      rw [← he_add, ← he_add, ← he_add]
      congr 1; ring
    calc (-e (-(b₀ * x)) * (e (b₀ * x - x) - 1) * (e (b₀ * x + x) - 1)) *
          (-e (-(b₀ ^ 3 * x)) * (e (b₀ ^ 3 * x - x) - 1) * (e (b₀ ^ 3 * x + x) - 1)) *
          (-e (-(b₀ * x)) * (e (b₀ * x - b₀ ^ 2 * x) - 1) * (e (b₀ * x + b₀ ^ 2 * x) - 1)) *
          (-e (-(b₀ ^ 3 * x)) * (e (b₀ ^ 3 * x - b₀ ^ 2 * x) - 1) * (e (b₀ ^ 3 * x + b₀ ^ 2 * x) - 1))
        = ((-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x))) * (-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x)))) *
            ((e (b₀ * x - x) - 1) * (e (b₀ * x - b₀ ^ 2 * x) - 1) *
              (e (b₀ ^ 3 * x - b₀ ^ 2 * x) - 1) * (e (b₀ ^ 3 * x + x) - 1)) *
            ((e (b₀ * x + x) - 1) * (e (b₀ * x + b₀ ^ 2 * x) - 1) *
              (e (b₀ ^ 3 * x + b₀ ^ 2 * x) - 1) * (e (b₀ ^ 3 * x - x) - 1)) := by ring
      _ = e (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p)) * _ * _ := by rw [hpre]
  let inv₁ : ℕ → ℕ × Fin 4 := fun r =>
    if hr : r ∈ Icc 1 h then Classical.choose (hr₁_bij.surjOn hr) else (0, 0)
  let inv₂ : ℕ → ℕ × Fin 4 := fun r =>
    if hr : r ∈ Icc 1 h then Classical.choose (hr₂_bij.surjOn hr) else (0, 0)
  have hinv₁_spec : ∀ r ∈ Icc 1 h, inv₁ r ∈ s₁ ∧ r₁ (inv₁ r) = r := by
    intro r hr; dsimp only [inv₁]; rw [dif_pos hr]
    exact Classical.choose_spec (hr₁_bij.surjOn hr)
  have hinv₂_spec : ∀ r ∈ Icc 1 h, inv₂ r ∈ s₁ ∧ r₂ (inv₂ r) = r := by
    intro r hr; dsimp only [inv₂]; rw [dif_pos hr]
    exact Classical.choose_spec (hr₂_bij.surjOn hr)
  have hinv₁_r₁ : ∀ xr ∈ s₁, inv₁ (r₁ xr) = xr := by
    intro xr hxr
    have hr := hr₁_bij.mapsTo hxr
    have hspec := hinv₁_spec (r₁ xr) hr
    exact hr₁_bij.injOn hspec.1 hxr hspec.2
  have hinv₂_r₂ : ∀ xr ∈ s₁, inv₂ (r₂ xr) = xr := by
    intro xr hxr
    have hr := hr₂_bij.mapsTo hxr
    have hspec := hinv₂_spec (r₂ xr) hr
    exact hr₂_bij.injOn hspec.1 hxr hspec.2
  let u₁ : ℕ → ZMod p := fun r => f₁ (inv₁ r)
  let u₂ : ℕ → ZMod p := fun r => f₂ (inv₂ r)
  have hR_zmod_side : ∀ (u : ZMod p) (r : ℕ), r ∈ Icc 1 h → R u.val p = r →
      (¬ h < u.val → u = (r : ZMod p)) ∧ (h < u.val → u = -(r : ZMod p)) := by
    intro u r hr hRu
    have hr1 := (mem_Icc.mp hr).1; have hr2 := (mem_Icc.mp hr).2
    have hu_lt : u.val < p := ZMod.val_lt u
    have hu_ne0 : u.val ≠ 0 := by
      intro h0; rw [h0] at hRu; dsimp only [R] at hRu; simp at hRu; omega
    constructor
    · intro hle
      have hRu' : R u.val p = u.val := R_eq_self (by omega) hp_odd
      rw [hRu'] at hRu
      rw [← hRu, ZMod.natCast_zmod_val]
    · intro hgt
      have hRu' : R u.val p = p - u.val := by
        dsimp only [R]; rw [Nat.mod_eq_of_lt hu_lt, min_eq_right (by omega)]
      rw [hRu'] at hRu
      have hsum : u.val + r = p := by omega
      have hsum_z : u + (r : ZMod p) = 0 := by
        calc u + (r : ZMod p) = (u.val : ZMod p) + (r : ZMod p) := by rw [ZMod.natCast_zmod_val]
          _ = ((u.val + r : ℕ) : ZMod p) := by push_cast; ring
          _ = (p : ZMod p) := by rw [hsum]
          _ = 0 := ZMod.natCast_self p
      exact eq_neg_of_add_eq_zero_left hsum_z
  have hu₁_R : ∀ r ∈ Icc 1 h, R (u₁ r).val p = r := fun r hr => (hinv₁_spec r hr).2
  have hu₂_R : ∀ r ∈ Icc 1 h, R (u₂ r).val p = r := fun r hr => (hinv₂_spec r hr).2
  have hpair_prod : ∀ r ∈ Icc 1 h,
      (e (u₁ r) - 1) * (e (u₂ r) - 1) =
        (if (h < (u₁ r).val ↔ h < (u₂ r).val) then -e (u₁ r) else 1) *
          ((1 - ζ ^ r) * (1 - ζ ^ (p - r))) := by
    intro r hr
    have hr1 := (mem_Icc.mp hr).1; have hr2 := (mem_Icc.mp hr).2
    have h1 := hR_zmod_side (u₁ r) r hr (hu₁_R r hr)
    have h2 := hR_zmod_side (u₂ r) r hr (hu₂_R r hr)
    have hζ_pr : ζ ^ r * ζ ^ (p - r) = 1 := by
      have hrp : r ≤ p := le_trans hr2 (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
      rw [← pow_add, Nat.add_sub_cancel' hrp, hζ]
    have he_pos : e (r : ZMod p) = ζ ^ r := zpowZMod_natCast hp0 hζ r
    have he_neg : e (-(r : ZMod p)) = ζ ^ (p - r) := by
      dsimp only [e]
      rw [zpowZMod_neg hp0 hζ]
      change (e (r : ZMod p))⁻¹ = ζ ^ (p - r)
      rw [he_pos]
      exact (eq_inv_of_mul_eq_one_left (mul_comm (ζ ^ r) (ζ ^ (p - r)) ▸ hζ_pr)).symm
    by_cases hs1 : h < (u₁ r).val <;> by_cases hs2 : h < (u₂ r).val
    · have hc : h < (u₁ r).val ↔ h < (u₂ r).val := ⟨fun _ => hs2, fun _ => hs1⟩
      rw [if_pos hc, h1.2 hs1, h2.2 hs2, he_neg]
      calc (ζ ^ (p - r) - 1) * (ζ ^ (p - r) - 1)
          = -(1 - ζ ^ (p - r)) * (ζ ^ (p - r) - ζ ^ (p - r) * ζ ^ r) := by
              rw [mul_comm (ζ ^ (p - r)) (ζ ^ r), hζ_pr]; ring
        _ = -ζ ^ (p - r) * ((1 - ζ ^ r) * (1 - ζ ^ (p - r))) := by ring
    · have hnc : ¬ (h < (u₁ r).val ↔ h < (u₂ r).val) := fun hiff => hs2 (hiff.mp hs1)
      rw [if_neg hnc, h1.2 hs1, h2.1 hs2, he_neg, he_pos]; ring
    · have hnc : ¬ (h < (u₁ r).val ↔ h < (u₂ r).val) := fun hiff => hs1 (hiff.mpr hs2)
      rw [if_neg hnc, h1.1 hs1, h2.2 hs2, he_pos, he_neg]; ring
    · have hc : h < (u₁ r).val ↔ h < (u₂ r).val := ⟨fun ha => absurd ha hs1, fun ha => absurd ha hs2⟩
      rw [if_pos hc, h1.1 hs1, h2.1 hs2, he_pos]
      calc (ζ ^ r - 1) * (ζ ^ r - 1)
          = -(1 - ζ ^ r) * (ζ ^ r - ζ ^ r * ζ ^ (p - r)) := by rw [hζ_pr]; ring
        _ = -ζ ^ r * ((1 - ζ ^ r) * (1 - ζ ^ (p - r))) := by ring
  let same_sign : ℕ := ((Icc 1 h).filter (fun r => h < (u₁ r).val ↔ h < (u₂ r).val)).card
  have hP_complex : (P_real : ℂ) = (-1 : ℂ) ^ same_sign *
      e ((∑ x ∈ QuadReps, (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p))) +
         (∑ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then u₁ r else 0))) *
      (p : ℂ) := by
    have hP_cast : (P_real : ℂ) = ∏ x ∈ QuadReps, (16 * Δ x : ℂ) := by
      dsimp only [P_real]; push_cast; rfl
    rw [hP_cast]
    have hcongr : (∏ x ∈ QuadReps, (16 * Δ x : ℂ)) =
        ∏ x ∈ QuadReps, (e (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p)) *
          (∏ r : Fin 4, (e (f₁ (x, r)) - 1)) * (∏ r : Fin 4, (e (f₂ (x, r)) - 1))) :=
      Finset.prod_congr rfl (fun x _ => hΔ_complex x)
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      he_prod QuadReps (fun x : ℕ => -2 * (b₀ + b₀ ^ 3) * (x : ZMod p))]
    have hp1_eq : (∏ x ∈ QuadReps, ∏ r : Fin 4, (e (f₁ (x, r)) - 1)) =
        ∏ r ∈ Icc 1 h, (e (u₁ r) - 1) := by
      rw [← Finset.prod_product']
      change (∏ xr ∈ s₁, (e (f₁ xr) - 1)) = ∏ r ∈ Icc 1 h, (e (u₁ r) - 1)
      refine Finset.prod_bij (fun xr _ => r₁ xr) (fun xr hxr => hr₁_bij.mapsTo hxr)
        (fun xr₁ h1 xr₂ h2 heq => hr₁_bij.injOn h1 h2 heq)
        (fun r hr => ⟨inv₁ r, (hinv₁_spec r hr).1, (hinv₁_spec r hr).2⟩)
        (fun xr hxr => by dsimp only [u₁]; rw [hinv₁_r₁ xr hxr])
    have hp2_eq : (∏ x ∈ QuadReps, ∏ r : Fin 4, (e (f₂ (x, r)) - 1)) =
        ∏ r ∈ Icc 1 h, (e (u₂ r) - 1) := by
      rw [← Finset.prod_product']
      change (∏ xr ∈ s₁, (e (f₂ xr) - 1)) = ∏ r ∈ Icc 1 h, (e (u₂ r) - 1)
      refine Finset.prod_bij (fun xr _ => r₂ xr) (fun xr hxr => hr₂_bij.mapsTo hxr)
        (fun xr₁ h1 xr₂ h2 heq => hr₂_bij.injOn h1 h2 heq)
        (fun r hr => ⟨inv₂ r, (hinv₂_spec r hr).1, (hinv₂_spec r hr).2⟩)
        (fun xr hxr => by dsimp only [u₂]; rw [hinv₂_r₂ xr hxr])
    rw [hp1_eq, hp2_eq, mul_assoc, ← Finset.prod_mul_distrib]
    have hprod_pair : (∏ r ∈ Icc 1 h, (e (u₁ r) - 1) * (e (u₂ r) - 1)) =
        (∏ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then -e (u₁ r) else 1)) *
        (∏ r ∈ Icc 1 h, ((1 - ζ ^ r) * (1 - ζ ^ (p - r)))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl hpair_prod
    have hsign_prod : (∏ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then -e (u₁ r) else 1)) =
        (-1 : ℂ) ^ same_sign *
          e (∑ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then u₁ r else 0)) := by
      have hsplit : (∏ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then -e (u₁ r) else 1)) =
          ∏ r ∈ Icc 1 h, ((if (h < (u₁ r).val ↔ h < (u₂ r).val) then (-1 : ℂ) else 1) *
            e (if (h < (u₁ r).val ↔ h < (u₂ r).val) then u₁ r else 0)) := by
        apply Finset.prod_congr rfl; intro r _
        split_ifs <;> simp [he_zero]
      rw [hsplit, Finset.prod_mul_distrib, he_prod]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hzeta_prod : (∏ r ∈ Icc 1 h, ((1 - ζ ^ r) * (1 - ζ ^ (p - r)))) = (p : ℂ) := by
      rw [Finset.prod_mul_distrib]
      have htop : (∏ r ∈ Icc 1 h, (1 - ζ ^ (p - r))) = ∏ j ∈ Icc (h + 1) (p - 1), (1 - ζ ^ j) := by
        refine Finset.prod_bij (fun r _ => p - r) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
        · intro r₁ h1 r₂ h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨p - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      rw [htop, ← Finset.prod_union (Finset.disjoint_left.mpr (fun x h1 h2 => by
        rw [Finset.mem_Icc] at h1 h2; omega))]
      have hunion : Icc 1 h ∪ Icc (h + 1) (p - 1) = Ico 1 p := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hunion]
      exact prod_one_sub_zeta_pow hp_prime hζ_prim
    rw [hprod_pair, hsign_prod, hzeta_prod, he_add]
    ring
  set E : ZMod p := (∑ x ∈ QuadReps, (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p))) +
    (∑ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then u₁ r else 0))
  have heE_eq1 : e E = 1 := by
    have he_norm : ‖e E‖ = 1 := by
      dsimp only [e, zpowZMod, ζ]
      rw [← Complex.exp_nat_mul]
      have hre : ((E.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I / p) =
          ↑((E.val : ℝ) * (2 * Real.pi / p)) * Complex.I := by
        push_cast; ring
      rw [hre, Complex.norm_exp_ofReal_mul_I]
    have hP_norm : |P_real| = (p : ℝ) := by
      have h1 : ‖(P_real : ℂ)‖ = |(P_real : ℝ)| := Complex.norm_real P_real
      rw [← h1, hP_complex, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        he_norm, one_mul, Complex.norm_natCast]
    have hP_cases : P_real = (p : ℝ) ∨ P_real = -(p : ℝ) := abs_eq (by positivity) |>.mp hP_norm
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hP_div : (-1 : ℂ) ^ same_sign * e E = 1 ∨ (-1 : ℂ) ^ same_sign * e E = -1 := by
      rcases hP_cases with h | h
      · left; apply mul_right_cancel₀ hp_ne; rw [← hP_complex, h]; simp
      · right; apply mul_right_cancel₀ hp_ne; rw [← hP_complex, h]; simp
    have heE_cases : e E = 1 ∨ e E = -1 := by
      rcases hP_div with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one same_sign with hs | hs <;>
      rw [neg_one_pow_eq_pow_mod_two, hs] at h
      · left; simpa using h
      · right; linear_combination -h
      · right; simpa using h
      · left; linear_combination -h
    rcases heE_cases with h | h
    · exact h
    · exfalso
      have he_pow_p : (e E) ^ p = 1 := by
        dsimp only [e, zpowZMod]; rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
      rw [h, (Nat.odd_iff.mpr hp_odd).neg_one_pow] at he_pow_p
      norm_num at he_pow_p
  have hP_real_eq : P_real = (-1 : ℝ) ^ same_sign * p := by
    apply Complex.ofReal_injective
    rw [hP_complex, heE_eq1, mul_one]
    push_cast; rfl
  have hQuad_cross_parity : QuadReps_cross.card % 2 = same_sign % 2 := by
    have hneg_iff : P_real < 0 ↔ same_sign % 2 = 1 := by
      rw [hP_real_eq]
      exact neg_one_pow_mul_neg_iff (n := same_sign) (Nat.cast_pos.mpr hp0)
    have hiff := hP_neg_iff.symm.trans hneg_iff
    rcases Nat.mod_two_eq_zero_or_one QuadReps_cross.card with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one same_sign with h2 | h2
    · rw [h1, h2]
    · exfalso; have h1' := hiff.mpr h2; rw [h1] at h1'; exact Nat.zero_ne_one h1'
    · exfalso; have h2' := hiff.mp h1; rw [h2] at h2'; exact Nat.zero_ne_one h2'
    · rw [h1, h2]
  let N₁ : ℕ := (s₁.filter (fun xr => h < (f₁ xr).val)).card
  let N₂ : ℕ := (s₁.filter (fun xr => h < (f₂ xr).val)).card
  have hN1_eq : N₁ = ((Icc 1 h).filter (fun r => h < (u₁ r).val)).card := by
    dsimp only [N₁]
    refine Finset.card_bij (fun xr _ => r₁ xr) ?_ ?_ ?_
    · intro xr hxr
      rw [Finset.mem_filter] at hxr ⊢
      refine ⟨hr₁_bij.mapsTo hxr.1, ?_⟩
      dsimp only [u₁]; rw [hinv₁_r₁ xr hxr.1]; exact hxr.2
    · intro xr₁ h1 xr₂ h2 heq
      exact hr₁_bij.injOn (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq
    · intro r hr
      rw [Finset.mem_filter] at hr
      exact ⟨inv₁ r, Finset.mem_filter.mpr ⟨(hinv₁_spec r hr.1).1, hr.2⟩, (hinv₁_spec r hr.1).2⟩
  have hN2_eq : N₂ = ((Icc 1 h).filter (fun r => h < (u₂ r).val)).card := by
    dsimp only [N₂]
    refine Finset.card_bij (fun xr _ => r₂ xr) ?_ ?_ ?_
    · intro xr hxr
      rw [Finset.mem_filter] at hxr ⊢
      refine ⟨hr₂_bij.mapsTo hxr.1, ?_⟩
      dsimp only [u₂]; rw [hinv₂_r₂ xr hxr.1]; exact hxr.2
    · intro xr₁ h1 xr₂ h2 heq
      exact hr₂_bij.injOn (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq
    · intro r hr
      rw [Finset.mem_filter] at hr
      exact ⟨inv₂ r, Finset.mem_filter.mpr ⟨(hinv₂_spec r hr.1).1, hr.2⟩, (hinv₂_spec r hr.1).2⟩
  have hsame_parity : same_sign % 2 = (N₁ + N₂) % 2 := by
    rw [hN1_eq, hN2_eq]
    have htot : (∑ r ∈ Icc 1 h, ((if (h < (u₁ r).val ↔ h < (u₂ r).val) then 1 else 0) +
        (if h < (u₁ r).val then 1 else 0) + (if h < (u₂ r).val then 1 else 0))) % 2 =
        (∑ r ∈ Icc 1 h, 1) % 2 := by
      have hz : ((∑ r ∈ Icc 1 h, ((if (h < (u₁ r).val ↔ h < (u₂ r).val) then 1 else 0) +
          (if h < (u₁ r).val then 1 else 0) + (if h < (u₂ r).val then 1 else 0)) : ℕ) : ZMod 2) =
          ((∑ r ∈ Icc 1 h, (1 : ℕ) : ℕ) : ZMod 2) := by
        push_cast
        apply Finset.sum_congr rfl
        intro r _
        by_cases a1 : h < (u₁ r).val <;> by_cases a2 : h < (u₂ r).val <;> simp [a1, a2] <;> decide
      have h2 := congrArg ZMod.val hz
      simpa only [ZMod.val_natCast] using h2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at htot
    have h_card_ite : ∀ (P : ℕ → Prop) [DecidablePred P],
        (∑ r ∈ Icc 1 h, if P r then 1 else 0) = ((Icc 1 h).filter P).card := by
      intro P _
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h_card_ite, h_card_ite, h_card_ite] at htot
    change (same_sign + ((Icc 1 h).filter (fun r => h < (u₁ r).val)).card +
      ((Icc 1 h).filter (fun r => h < (u₂ r).val)).card) % 2 = (h + 1 - 1) % 2 at htot
    have hh_even : (h + 1 - 1) % 2 = 0 := by omega
    rw [hh_even] at htot
    have h_m : ∀ {a b c : ℕ}, (a + b + c) % 2 = 0 → a % 2 = (b + c) % 2 := fun hh => by omega
    exact h_m htot
  rw [hQuad_cross_parity, hsame_parity]

private lemma case_mod8_eq_1_with_ba {p b a : ℕ} (hp_prime : p.Prime) (hp8 : p % 8 = 1)
    (hb1 : 1 ≤ b) (hb2 : b ≤ (p - 1) / 2) (hb_cop : Nat.Coprime b p)
    (hb0_4 : (b : ZMod p) ^ 4 = -1)
    (ha_eq : a = R (b ^ 2) p)
    (_ha1 : 1 ≤ a) (_ha2 : a ≤ (p - 1) / 2) (ha_cop : Nat.Coprime a p)
    (ha_sq : (a : ZMod p) ^ 2 = -1) :
    r p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp1 : p % 4 = 1 := by omega
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  have hp17 : 17 ≤ p := by
    have h2 : 2 ≤ p := hp_prime.two_le
    have h9 : p ≠ 9 := by
      intro h9
      rw [h9] at hp_prime
      norm_num at hp_prime
    omega
  set h := (p - 1) / 2
  set m := (p - 1) / 4
  set k := (p - 1) / 8
  have hk0 : 0 < k := by omega
  let b₀ : ZMod p := (b : ZMod p)
  have hb0_ne0 : b₀ ≠ 0 := by
    intro h0; dsimp only [b₀] at h0; rw [h0, zero_pow (by norm_num)] at hb0_4
    exact one_ne_zero (neg_eq_zero.mp hb0_4.symm)
  let a₀ : ZMod p := b₀ ^ 2
  have ha0_sq : a₀ ^ 2 = -1 := by dsimp only [a₀]; rw [← pow_mul]; exact hb0_4
  have hb0_pows_ne : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → b₀ ^ r ≠ 1 ∧ b₀ ^ r ≠ -1 := by
    intro r hr1 hr3
    have hsq_ne : a₀ ≠ 1 ∧ a₀ ≠ -1 := by
      constructor <;> intro h1
      · have : (-1 : ZMod p) = 1 := by rw [← ha0_sq, h1]; ring
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at h20
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h20
        omega
      · have : (-1 : ZMod p) = 1 := by rw [← ha0_sq, h1]; ring
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at h20
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h20
        omega
    interval_cases r
    · constructor <;> intro h1
      · apply hsq_ne.1; dsimp only [a₀]; rw [pow_one] at h1; rw [h1, one_pow]
      · apply hsq_ne.1; dsimp only [a₀]; rw [pow_one] at h1; rw [h1, neg_one_sq]
    · exact hsq_ne
    · constructor <;> intro h1
      · have h3 : b₀ = -1 := by
          calc b₀ = b₀ * 1 := (mul_one _).symm
            _ = b₀ * b₀ ^ 3 := by rw [h1]
            _ = b₀ ^ 4 := by ring
            _ = -1 := hb0_4
        apply hsq_ne.1; dsimp only [a₀]; rw [h3, neg_one_sq]
      · have h3 : b₀ = 1 := by
          calc b₀ = -b₀ * (-1) := by ring
            _ = -b₀ * b₀ ^ 3 := by rw [h1]
            _ = -(b₀ ^ 4) := by ring
            _ = -(-1) := by rw [hb0_4]
            _ = 1 := by ring
        apply hsq_ne.1; dsimp only [a₀]; rw [h3, one_pow]
  -- Step 2: φ and ψ orbit properties
  let φ : ℕ → ℕ := fun i => R (a * i) p
  let ψ : ℕ → ℕ := fun i => R (b * i) p
  have hφ_eq_b2 : ∀ i, φ i = R (b ^ 2 * i) p := by
    intro i; dsimp only [φ]; rw [ha_eq]; exact R_mul_R_left hp0 hp_odd
  have hφ_mem : ∀ i ∈ Icc 1 h, φ i ∈ Icc 1 h := by
    intro i hi
    show φ i ∈ Icc 1 ((p - 1) / 2)
    apply R_mem_Icc hp_odd hp0
    intro hd
    have hpi := ha_cop.symm.dvd_of_dvd_mul_left hd
    have hi1 := (mem_Icc.mp hi).1; have hi2 := (mem_Icc.mp hi).2
    exact absurd (Nat.eq_zero_of_dvd_of_lt hpi (by omega)) (by omega)
  have hψ_mem : ∀ i ∈ Icc 1 h, ψ i ∈ Icc 1 h := by
    intro i hi
    show ψ i ∈ Icc 1 ((p - 1) / 2)
    apply R_mem_Icc hp_odd hp0
    intro hd
    have hpi := hb_cop.symm.dvd_of_dvd_mul_left hd
    have hi1 := (mem_Icc.mp hi).1; have hi2 := (mem_Icc.mp hi).2
    exact absurd (Nat.eq_zero_of_dvd_of_lt hpi (by omega)) (by omega)
  have hφ_invol : ∀ i ∈ Icc 1 h, φ (φ i) = i := by
    intro i hi
    have h2_mem := hφ_mem _ (hφ_mem i hi)
    have heq_mul : φ (φ i) = R (a * (a * i)) p := by
      dsimp only [φ]; exact R_mul_R_right hp0 hp_odd
    have hrz : (R (a * (a * i)) p : ZMod p) = (i : ZMod p) ∨
        (R (a * (a * i)) p : ZMod p) = -(i : ZMod p) := by
      rcases R_zmod_eq (k := a * (a * i)) hp0 with hr | hr <;> rw [hr]
      · right; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
      · left; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
    rw [← heq_mul] at hrz
    exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp h2_mem).1 (by have := (mem_Icc.mp h2_mem).2; omega)
      (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hp_odd hrz
  have hφ_ne : ∀ i ∈ Icc 1 h, φ i ≠ i := by
    intro i hi heq
    have hRi : R i p = i := R_eq_self (by have := (mem_Icc.mp hi).2; omega) hp_odd
    have hR_eq : R (a * i) p = R i p := by dsimp only [φ] at heq; rw [heq, hRi]
    have hz := (R_eq_iff_zmod hp0 hp_odd).mp hR_eq
    have hi0 : (i : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    rcases hz with h1 | h1
    · have ha1' : (a : ZMod p) = 1 := by apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1', one_pow]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h20; omega
    · have ha1' : (a : ZMod p) = -1 := by apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1', neg_one_sq]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h20; omega
  have hψ_sq : ∀ i, ψ (ψ i) = φ i := by
    intro i; dsimp only [ψ]; rw [R_mul_R_right hp0 hp_odd, ← mul_assoc, ← sq, hφ_eq_b2]
  have hψ_comm : ∀ i, ψ (φ i) = φ (ψ i) := by
    intro i; dsimp only [ψ]; rw [hφ_eq_b2, hφ_eq_b2, R_mul_R_right hp0 hp_odd, R_mul_R_right hp0 hp_odd]
    rw [mul_left_comm]
  have hψ_3 : ∀ i, φ (ψ i) = R (b ^ 3 * i) p := by
    intro i; rw [hφ_eq_b2]; dsimp only [ψ]; rw [R_mul_R_right hp0 hp_odd, ← mul_assoc, show b ^ 2 * b = b ^ 3 by ring]
  have hf_inv : ∀ i ∈ Icc 1 h, R (φ i ^ 4) p = R (i ^ 4) p := by
    intro i _
    dsimp only [φ]
    rw [R_pow_four_of_R_eq hp0 hp_odd (R_eq_self (R_le_half hp_odd hp0) hp_odd)]
    rw [R_eq_iff_zmod hp0 hp_odd]
    left; push_cast; rw [mul_pow, show (a : ZMod p) ^ 4 = ((a : ZMod p) ^ 2) ^ 2 by ring, ha_sq]; ring
  have hf_psi : ∀ i, R (ψ i ^ 4) p = R (i ^ 4) p := by
    intro i
    dsimp only [ψ]
    rw [R_pow_four_of_R_eq hp0 hp_odd (R_eq_self (R_le_half hp_odd hp0) hp_odd)]
    rw [R_eq_iff_zmod hp0 hp_odd]
    right; push_cast; rw [mul_pow]; change b₀ ^ 4 * (i : ZMod p) ^ 4 = _; rw [hb0_4]; ring
  have h_quad_eq_iff : ∀ x y, x ∈ Icc 1 h → y ∈ Icc 1 h →
      (R (x ^ 4) p = R (y ^ 4) p ↔
        y = x ∨ y = ψ x ∨ y = φ x ∨ y = φ (ψ x)) := by
    intro x y hx hy
    have hy0 : (y : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hy).1; have := (mem_Icc.mp hy).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    have hx0 : (x : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hx).1; have := (mem_Icc.mp hx).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    constructor
    · intro heq
      rw [R_eq_iff_zmod hp0 hp_odd] at heq
      have hz8 : ((y : ZMod p) / x) ^ 8 = 1 := by
        rcases heq with h4 | h4 <;> push_cast at h4
        · have hdiv : ((y : ZMod p) / x) ^ 4 = 1 := by field_simp; exact h4.symm
          rw [show ((y : ZMod p) / x) ^ 8 = (((y : ZMod p) / x) ^ 4) ^ 2 by ring, hdiv]; ring
        · have hdiv : ((y : ZMod p) / x) ^ 4 = -1 := by field_simp; rw [h4]; ring
          rw [show ((y : ZMod p) / x) ^ 8 = (((y : ZMod p) / x) ^ 4) ^ 2 by ring, hdiv]; ring
      let z := (y : ZMod p) / x
      have hfact : (z - 1) * (z + 1) * (z - b₀ ^ 2) * (z + b₀ ^ 2) *
          (z - b₀) * (z + b₀) * (z - b₀ ^ 3) * (z + b₀ ^ 3) = 0 := by
        have h1 : (z - 1) * (z + 1) * (z - b₀ ^ 2) * (z + b₀ ^ 2) = z ^ 4 - 1 := by
          calc (z - 1) * (z + 1) * (z - b₀ ^ 2) * (z + b₀ ^ 2)
              = (z ^ 2 - 1) * (z ^ 2 - b₀ ^ 4) := by ring
            _ = (z ^ 2 - 1) * (z ^ 2 + 1) := by rw [hb0_4]; ring
            _ = z ^ 4 - 1 := by ring
        have h2 : (z - b₀) * (z + b₀) * (z - b₀ ^ 3) * (z + b₀ ^ 3) = z ^ 4 + 1 := by
          calc (z - b₀) * (z + b₀) * (z - b₀ ^ 3) * (z + b₀ ^ 3)
              = (z ^ 2 - b₀ ^ 2) * (z ^ 2 - b₀ ^ 6) := by ring
            _ = (z ^ 2 - b₀ ^ 2) * (z ^ 2 - b₀ ^ 4 * b₀ ^ 2) := by ring
            _ = (z ^ 2 - b₀ ^ 2) * (z ^ 2 + b₀ ^ 2) := by rw [hb0_4]; ring
            _ = z ^ 4 - b₀ ^ 4 := by ring
            _ = z ^ 4 + 1 := by rw [hb0_4]; ring
        calc (z - 1) * (z + 1) * (z - b₀ ^ 2) * (z + b₀ ^ 2) *
              (z - b₀) * (z + b₀) * (z - b₀ ^ 3) * (z + b₀ ^ 3)
            = ((z - 1) * (z + 1) * (z - b₀ ^ 2) * (z + b₀ ^ 2)) *
              ((z - b₀) * (z + b₀) * (z - b₀ ^ 3) * (z + b₀ ^ 3)) := by ring
          _ = (z ^ 4 - 1) * (z ^ 4 + 1) := by rw [h1, h2]
          _ = z ^ 8 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hz8
      have h_zmod_pow : ∀ r : ℕ, ((y : ZMod p) = b₀ ^ r * x ∨ (y : ZMod p) = -(b₀ ^ r * x)) →
          y = R (b ^ r * x) p := by
        intro r hrz
        have hr_mem : R (b ^ r * x) p ∈ Icc 1 h := by
          show R (b ^ r * x) p ∈ Icc 1 ((p - 1) / 2)
          apply R_mem_Icc hp_odd hp0
          intro hd
          have hzx : (b₀ ^ r * x : ZMod p) = 0 := by
            dsimp only [b₀]
            rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
            exact hd
          rcases mul_eq_zero.mp hzx with hb_z | hx_z
          · exact pow_ne_zero r hb0_ne0 hb_z
          · exact hx0 hx_z
        have hRr := R_zmod_eq (k := b ^ r * x) hp0
        push_cast at hRr
        change (R (b ^ r * x) p : ZMod p) = b₀ ^ r * x ∨ (R (b ^ r * x) p : ZMod p) = -(b₀ ^ r * x) at hRr
        have hz_eq : (y : ZMod p) = (R (b ^ r * x) p : ZMod p) ∨
            (y : ZMod p) = -(R (b ^ r * x) p : ZMod p) := by
          rcases hrz with h1 | h1 <;> rcases hRr with h2 | h2
          · left; rw [h1, h2]
          · right; rw [h1, h2, neg_neg]
          · right; rw [h1, h2]
          · left; rw [h1, h2]
        exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp hy).1 (by have := (mem_Icc.mp hy).2; omega)
          (mem_Icc.mp hr_mem).1 (by have := (mem_Icc.mp hr_mem).2; omega) hp_odd hz_eq
      have hz_mul : ∀ c : ZMod p, (z = c → (y : ZMod p) = c * x) ∧ (z = -c → (y : ZMod p) = -(c * x)) := by
        intro c
        constructor <;> intro hc
        · dsimp only [z] at hc; exact (div_eq_iff hx0).mp hc
        · dsimp only [z] at hc; rw [(div_eq_iff hx0).mp hc]; ring
      simp only [mul_eq_zero] at hfact
      rcases hfact with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · left
        have hy' := h_zmod_pow 0 (Or.inl (by simpa using (hz_mul 1).1 (sub_eq_zero.mp h)))
        rw [pow_zero, one_mul, R_eq_self (by have := (mem_Icc.mp hx).2; omega) hp_odd] at hy'
        exact hy'
      · left
        have hy' := h_zmod_pow 0 (Or.inr (by simpa using (hz_mul 1).2 (add_eq_zero_iff_eq_neg.mp h)))
        rw [pow_zero, one_mul, R_eq_self (by have := (mem_Icc.mp hx).2; omega) hp_odd] at hy'
        exact hy'
      · right; right; left; rw [hφ_eq_b2]; exact h_zmod_pow 2 (Or.inl ((hz_mul (b₀ ^ 2)).1 (sub_eq_zero.mp h)))
      · right; right; left; rw [hφ_eq_b2]; exact h_zmod_pow 2 (Or.inr ((hz_mul (b₀ ^ 2)).2 (add_eq_zero_iff_eq_neg.mp h)))
      · right; left
        have hy' := h_zmod_pow 1 (Or.inl (by simpa using (hz_mul b₀).1 (sub_eq_zero.mp h)))
        rw [pow_one] at hy'; exact hy'
      · right; left
        have hy' := h_zmod_pow 1 (Or.inr (by simpa using (hz_mul b₀).2 (add_eq_zero_iff_eq_neg.mp h)))
        rw [pow_one] at hy'; exact hy'
      · right; right; right; rw [hψ_3]; exact h_zmod_pow 3 (Or.inl ((hz_mul (b₀ ^ 3)).1 (sub_eq_zero.mp h)))
      · right; right; right; rw [hψ_3]; exact h_zmod_pow 3 (Or.inr ((hz_mul (b₀ ^ 3)).2 (add_eq_zero_iff_eq_neg.mp h)))
    · rintro (rfl | rfl | rfl | rfl)
      · rfl
      · exact (hf_psi x).symm
      · exact (hf_inv x hx).symm
      · rw [hf_inv _ (hψ_mem x hx), hf_psi]
  -- Step 3: Reduce r(p) % 2 to (k + QuadReps_cross.card) % 2
  set Reps := (Icc 1 h).filter (fun i => i < φ i)
  set Rpairs := (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2)
  set QuadReps := Reps.filter (fun x => x < ψ x ∧ x < φ (ψ x))
  set QuadReps_cross := QuadReps.filter (fun x => min (ψ x) (φ (ψ x)) < φ x ∧ φ x < max (ψ x) (φ (ψ x)))
  have h_inv_r := invCount_eq_mod_two_of_phi_inv h φ (fun i => R (i ^ 4) p) hφ_mem hφ_invol hφ_ne hf_inv
  dsimp only at h_inv_r
  have h_cross_split :
      (Rpairs.filter (fun xy => xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card =
        (Rpairs.filter (fun xy => R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card +
        (Rpairs.filter (fun xy => R (xy.1 ^ 4) p = R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun xy => R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p)
      (s := Rpairs.filter (fun xy => xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2))]
    congr 1 <;> [congr 1; congr 1] <;> ext xy <;> simp only [Finset.mem_filter, not_not] <;> tauto
  have h_quad_cross_eq :
      (Rpairs.filter (fun xy => R (xy.1 ^ 4) p = R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card =
        QuadReps_cross.card := by
    refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
    · intro xy hxy
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hxy
      rcases hxy with ⟨⟨⟨hx, hy⟩, hxy_lt⟩, heq4, hcross⟩
      rw [Finset.mem_filter] at hx hy
      have hquad := (h_quad_eq_iff xy.1 xy.2 hx.1 hy.1).mp heq4
      have hφx_ne_y : φ xy.1 ≠ xy.2 := fun h => by rw [← h, hφ_invol xy.1 hx.1] at hy; omega
      have hy_cases : xy.2 = ψ xy.1 ∨ xy.2 = φ (ψ xy.1) := by
        rcases hquad with h | h | h | h
        · omega
        · left; exact h
        · omega
        · right; exact h
      have hxy_min : xy.1 < ψ xy.1 ∧ xy.1 < φ (ψ xy.1) := by
        rcases hy_cases with h | h
        · have hφy : φ xy.2 = φ (ψ xy.1) := by rw [h]
          exact ⟨by omega, by rw [← hφy]; omega⟩
        · have hφy : φ xy.2 = ψ xy.1 := by rw [h, hφ_invol _ (hψ_mem xy.1 hx.1)]
          exact ⟨by rw [← hφy]; omega, by omega⟩
      have hmin_max : min (ψ xy.1) (φ (ψ xy.1)) = xy.2 ∧ max (ψ xy.1) (φ (ψ xy.1)) = φ xy.2 := by
        rcases hy_cases with h | h
        · have hlt : ψ xy.1 < φ (ψ xy.1) := by rw [← h]; exact hy.2
          rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), h]; exact ⟨rfl, rfl⟩
        · have hlt : φ (ψ xy.1) < ψ xy.1 := by
            rw [← h]; conv_rhs => rw [← hφ_invol _ (hψ_mem xy.1 hx.1), ← h]
            exact hy.2
          rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt), h, hφ_invol _ (hψ_mem xy.1 hx.1)]; exact ⟨rfl, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_filter.mpr hx, hxy_min⟩, by rw [hmin_max.1, hmin_max.2]; exact hcross⟩
    · intro ab hab cd hcd heq
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hab hcd
      rcases hab with ⟨⟨⟨hax, hay⟩, hab_lt⟩, heq4a, _⟩
      rcases hcd with ⟨⟨⟨hcx, hcy⟩, hcd_lt⟩, heq4c, _⟩
      rw [Finset.mem_filter] at hax hay hcx hcy
      have hqa := (h_quad_eq_iff ab.1 ab.2 hax.1 hay.1).mp heq4a
      have hqc := (h_quad_eq_iff cd.1 cd.2 hcx.1 hcy.1).mp heq4c
      have hy_a : ab.2 = ψ ab.1 ∨ ab.2 = φ (ψ ab.1) := by
        rcases hqa with h | h | h | h <;> [omega; exact Or.inl h; omega; exact Or.inr h]
      have hy_c : cd.2 = ψ cd.1 ∨ cd.2 = φ (ψ cd.1) := by
        rcases hqc with h | h | h | h <;> [omega; exact Or.inl h; omega; exact Or.inr h]
      have hb2_eq : ab.2 = min (ψ ab.1) (φ (ψ ab.1)) := by
        rcases hy_a with h | h
        · have hlt : ψ ab.1 < φ (ψ ab.1) := by rw [← h]; exact hay.2
          rw [min_eq_left (le_of_lt hlt), h]
        · have hlt : φ (ψ ab.1) < ψ ab.1 := by
            rw [← h]; conv_rhs => rw [← hφ_invol _ (hψ_mem ab.1 hax.1), ← h]
            exact hay.2
          rw [min_eq_right (le_of_lt hlt), h]
      have hd2_eq : cd.2 = min (ψ cd.1) (φ (ψ cd.1)) := by
        rcases hy_c with h | h
        · have hlt : ψ cd.1 < φ (ψ cd.1) := by rw [← h]; exact hcy.2
          rw [min_eq_left (le_of_lt hlt), h]
        · have hlt : φ (ψ cd.1) < ψ cd.1 := by
            rw [← h]; conv_rhs => rw [← hφ_invol _ (hψ_mem cd.1 hcx.1), ← h]
            exact hcy.2
          rw [min_eq_right (le_of_lt hlt), h]
      exact Prod.ext heq (by rw [hb2_eq, hd2_eq, heq])
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hx
      rcases hx with ⟨⟨hx_reps, hx_lt⟩, hcross⟩
      let y := min (ψ x) (φ (ψ x))
      have hψ_ne : ψ x ≠ φ (ψ x) := (hφ_ne (ψ x) (hψ_mem x hx_reps.1)).symm
      have hy_mem : y ∈ Reps := by
        dsimp only [y]
        rw [Finset.mem_filter]
        rcases lt_or_gt_of_ne hψ_ne with hlt | hlt
        · rw [min_eq_left (le_of_lt hlt)]; exact ⟨hψ_mem x hx_reps.1, hlt⟩
        · rw [min_eq_right (le_of_lt hlt)]
          exact ⟨hφ_mem _ (hψ_mem x hx_reps.1), by rw [hφ_invol _ (hψ_mem x hx_reps.1)]; exact hlt⟩
      have hφy_eq : φ y = max (ψ x) (φ (ψ x)) := by
        dsimp only [y]
        rcases lt_or_gt_of_ne hψ_ne with hlt | hlt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt), hφ_invol _ (hψ_mem x hx_reps.1)]
      have hxy_lt : x < y := lt_min hx_lt.1 hx_lt.2
      have heq4 : R (x ^ 4) p = R (y ^ 4) p := by
        rw [h_quad_eq_iff x y hx_reps.1 ((Finset.mem_filter.mp hy_mem).1)]
        rcases lt_or_gt_of_ne hψ_ne with hlt | hlt
        · right; left; dsimp only [y]; rw [min_eq_left (le_of_lt hlt)]
        · right; right; right; dsimp only [y]; rw [min_eq_right (le_of_lt hlt)]
      refine ⟨(x, y), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨Finset.mem_filter.mpr hx_reps, hy_mem⟩, hxy_lt⟩, heq4, by rw [← hφy_eq] at hcross; exact hcross⟩
  have hcross_total := crossings_mod_two hp_prime hp1 ha_cop ha_sq
  dsimp only at hcross_total
  have hm_k : m * (m - 1) / 2 % 2 = k % 2 := by
    have hm_eq : m = 2 * k := by omega
    rw [hm_eq]
    have hprod : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
      have : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    rw [hprod, Nat.mul_mod, show (2 * k - 1) % 2 = 1 by omega, mul_one, Nat.mod_mod]
  have hr_mod : r p % 2 = (k + QuadReps_cross.card) % 2 := by
    have hCross_def : ({xy ∈ Rpairs | xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2}) =
        ({xy ∈ {i ∈ Icc 1 ((p - 1) / 2) | i < R (a * i) p} ×ˢ {i ∈ Icc 1 ((p - 1) / 2) | i < R (a * i) p} |
          xy.1 < xy.2 ∧ xy.2 < R (a * xy.1) p ∧ R (a * xy.1) p < R (a * xy.2) p}) := by
      ext xy; simp only [Rpairs, Reps, Finset.mem_filter, Finset.mem_product, and_assoc]; rfl
    have hInv_def : ({xy ∈ {xy ∈ {i ∈ Icc 1 h | i < φ i} ×ˢ {i ∈ Icc 1 h | i < φ i} | xy.1 < xy.2} |
          R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2}) =
        ({xy ∈ Rpairs | R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2}) := by
      ext xy; simp only [Rpairs, Reps, Finset.mem_filter]
    have hm_eq_nat : (p - 1) / 4 = m := rfl
    have hcross_mod_k : (Rpairs.filter (fun xy => xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card % 2 = k % 2 := by
      rw [hCross_def, hcross_total, hm_eq_nat]
      exact hm_k
    rw [hInv_def] at h_inv_r
    rw [h_quad_cross_eq] at h_cross_split
    rw [r_eq_invCount, h_inv_r]
    exact mod_two_of_add_eq h_cross_split hcross_mod_k
  -- Step 4: Bijection of QuadReps x Fin 4 onto Icc 1 h (and QuadReps.card = k)
  let s₁ : Finset (ℕ × Fin 4) := QuadReps ×ˢ (Finset.univ : Finset (Fin 4))
  have h_quad_bij : ∀ (g_pow : ℕ → ZMod p) (c₀ : ZMod p) (hc₀ : c₀ ≠ 0),
      (∀ r : Fin 4, g_pow r.val = c₀ * b₀ ^ r.val ∨ g_pow r.val = c₀ * (-b₀) ^ r.val) →
      s₁.card = h ∧
      ∀ f_map : ℕ × Fin 4 → ℕ,
        (∀ xr, f_map xr = R ((xr.1 : ZMod p) * g_pow xr.2.val).val p) →
        Set.BijOn f_map (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) := by
    intro g_pow c₀ hc₀ hg_pow
    have hmaps : ∀ f_map : ℕ × Fin 4 → ℕ,
        (∀ xr, f_map xr = R ((xr.1 : ZMod p) * g_pow xr.2.val).val p) →
        Set.MapsTo f_map (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) := by
      intro f_map hf_map ⟨x, r⟩ hxr
      rw [Finset.mem_coe] at hxr ⊢
      have hxr' : x ∈ QuadReps := (Finset.mem_product.mp hxr).1
      rw [Finset.mem_filter, Finset.mem_filter] at hxr'
      have hx_mem := hxr'.1.1
      have hx0 : (x : ZMod p) ≠ 0 := by
        intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
        have := (mem_Icc.mp hx_mem).1; have := (mem_Icc.mp hx_mem).2
        exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
      have hg_ne0 : g_pow r.val ≠ 0 := by
        rcases hg_pow r with h | h <;> rw [h]
        · exact mul_ne_zero hc₀ (pow_ne_zero _ hb0_ne0)
        · exact mul_ne_zero hc₀ (pow_ne_zero _ (neg_ne_zero.mpr hb0_ne0))
      have hdvd : ¬ p ∣ ((x : ZMod p) * g_pow r.val).val := by
        intro hd
        rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at hd
        exact mul_ne_zero hx0 hg_ne0 hd
      rw [hf_map (x, r)]
      exact R_mem_Icc hp_odd hp0 hdvd
    have hinj : ∀ f_map : ℕ × Fin 4 → ℕ,
        (∀ xr, f_map xr = R ((xr.1 : ZMod p) * g_pow xr.2.val).val p) →
        Set.InjOn f_map (s₁ : Set (ℕ × Fin 4)) := by
      intro f_map hf_map ⟨x₁, r₁⟩ h1 ⟨x₂, r₂⟩ h2 heq
      rw [Finset.mem_coe] at h1 h2
      have hx1_q := (Finset.mem_product.mp h1).1
      have hx2_q := (Finset.mem_product.mp h2).1
      rw [Finset.mem_filter, Finset.mem_filter] at hx1_q hx2_q
      have hx1_mem := hx1_q.1.1; have hx2_mem := hx2_q.1.1
      rw [hf_map (x₁, r₁), hf_map (x₂, r₂), R_eq_iff_zmod hp0 hp_odd] at heq
      simp only [ZMod.natCast_zmod_val] at heq
      have hg_sign : ∀ r : Fin 4, g_pow r.val = c₀ * b₀ ^ r.val ∨ g_pow r.val = -(c₀ * b₀ ^ r.val) := by
        intro r
        rcases hg_pow r with h | h
        · exact Or.inl h
        · rw [h, neg_pow]
          rcases Nat.mod_two_eq_zero_or_one r.val with hm | hm
          · left; rw [neg_one_pow_eq_pow_mod_two, hm, pow_zero, one_mul]
          · right; rw [neg_one_pow_eq_pow_mod_two, hm, pow_one]; ring
      have hc₀_or : (x₁ : ZMod p) * b₀ ^ r₁.val = (x₂ : ZMod p) * b₀ ^ r₂.val ∨
          (x₁ : ZMod p) * b₀ ^ r₁.val = -((x₂ : ZMod p) * b₀ ^ r₂.val) := by
        rcases hg_sign r₁ with hg1 | hg1 <;> rcases hg_sign r₂ with hg2 | hg2 <;>
        rw [hg1, hg2] at heq <;> rcases heq with heq | heq
        · left; apply mul_left_cancel₀ hc₀; linear_combination heq
        · right; apply mul_left_cancel₀ hc₀; linear_combination heq
        · right; apply mul_left_cancel₀ hc₀; linear_combination heq
        · left; apply mul_left_cancel₀ hc₀; linear_combination heq
        · right; apply mul_left_cancel₀ hc₀; linear_combination -heq
        · left; apply mul_left_cancel₀ hc₀; linear_combination -heq
        · left; apply mul_left_cancel₀ hc₀; linear_combination -heq
        · right; apply mul_left_cancel₀ hc₀; linear_combination -heq
      have h4_eq : R (x₁ ^ 4) p = R (x₂ ^ 4) p := by
        rw [R_eq_iff_zmod hp0 hp_odd]
        have hpow4 : ((x₁ : ZMod p) * b₀ ^ r₁.val) ^ 4 = ((x₂ : ZMod p) * b₀ ^ r₂.val) ^ 4 := by
          rcases hc₀_or with h | h
          · rw [h]
          · rw [h, neg_pow, show (-1 : ZMod p) ^ 4 = 1 by ring, one_mul]
        simp only [mul_pow, ← pow_mul] at hpow4
        rw [show r₁.val * 4 = 4 * r₁.val by ring, show r₂.val * 4 = 4 * r₂.val by ring,
          pow_mul, pow_mul, hb0_4] at hpow4
        push_cast
        have hneg1_sq : ∀ n : ℕ, (-1 : ZMod p) ^ n = if n % 2 = 0 then 1 else -1 := by
          intro n; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [neg_one_pow_eq_pow_mod_two, h] <;> simp
        rw [hneg1_sq r₁.val, hneg1_sq r₂.val] at hpow4
        rcases Nat.mod_two_eq_zero_or_one r₁.val with hr1 | hr1 <;>
        rcases Nat.mod_two_eq_zero_or_one r₂.val with hr2 | hr2 <;>
        simp only [hr1, hr2, ↓reduceIte, one_ne_zero, mul_one, mul_neg_one] at hpow4
        · left; exact hpow4
        · right; exact hpow4
        · right; exact (neg_inj.mp (by rw [neg_neg]; exact hpow4.symm)).symm
        · left; exact neg_inj.mp hpow4
      have hx_eq : x₁ = x₂ := by
        dsimp only at hx1_q hx2_q
        have hq := (h_quad_eq_iff x₁ x₂ hx1_mem hx2_mem).mp h4_eq
        rcases hq with h | h | h | h
        · exact h.symm
        · exfalso
          have hφ2 : φ (ψ x₂) = x₁ := by rw [h, hψ_sq, hφ_invol x₁ hx1_mem]
          have := hx2_q.2.2; have := hx1_q.2.1; omega
        · exfalso
          have hφ2 : φ x₂ = x₁ := by rw [h, hφ_invol x₁ hx1_mem]
          have := hx2_q.1.2; have := hx1_q.1.2; omega
        · exfalso
          have hψ2 : ψ x₂ = x₁ := by rw [h, hψ_comm, hψ_sq, hφ_invol x₁ hx1_mem]
          have := hx2_q.2.1; have := hx1_q.2.2; omega
      subst hx_eq
      have hx1_0 : (x₁ : ZMod p) ≠ 0 := by
        intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
        have := (mem_Icc.mp hx1_mem).1; have := (mem_Icc.mp hx1_mem).2
        exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
      have hb_or : b₀ ^ r₁.val = b₀ ^ r₂.val ∨ b₀ ^ r₁.val = -(b₀ ^ r₂.val) := by
        rcases hc₀_or with h | h
        · left; exact mul_left_cancel₀ hx1_0 h
        · right; apply mul_left_cancel₀ hx1_0; linear_combination h
      have hr_eq : r₁ = r₂ := by
        rcases lt_trichotomy r₁.val r₂.val with hlt | heqr | hgt
        · exfalso
          have hpow : b₀ ^ r₁.val * 1 = b₀ ^ r₁.val * b₀ ^ (r₂.val - r₁.val) ∨
              b₀ ^ r₁.val * 1 = b₀ ^ r₁.val * (-(b₀ ^ (r₂.val - r₁.val))) := by
            rcases hb_or with h | h
            · left; rw [mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact h
            · right; rw [mul_one, mul_neg, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact h
          have hd_ne := hb0_pows_ne (r₂.val - r₁.val) (by omega) (by omega)
          rcases hpow with h | h
          · exact hd_ne.1 (mul_left_cancel₀ (pow_ne_zero _ hb0_ne0) h).symm
          · apply hd_ne.2
            have hneg1 : 1 = -(b₀ ^ (r₂.val - r₁.val)) := mul_left_cancel₀ (pow_ne_zero _ hb0_ne0) h
            rw [← neg_inj, neg_neg]; exact hneg1.symm
        · exact Fin.ext heqr
        · exfalso
          have hpow : b₀ ^ r₂.val * 1 = b₀ ^ r₂.val * b₀ ^ (r₁.val - r₂.val) ∨
              b₀ ^ r₂.val * 1 = b₀ ^ r₂.val * (-(b₀ ^ (r₁.val - r₂.val))) := by
            rcases hb_or with h | h
            · left; rw [mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]; exact h.symm
            · right; rw [mul_one, mul_neg, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
              calc b₀ ^ r₂.val = -(-b₀ ^ r₂.val) := (neg_neg _).symm
                _ = -(b₀ ^ r₁.val) := by rw [← h]
          have hd_ne := hb0_pows_ne (r₁.val - r₂.val) (by omega) (by omega)
          rcases hpow with h | h
          · exact hd_ne.1 (mul_left_cancel₀ (pow_ne_zero _ hb0_ne0) h).symm
          · apply hd_ne.2
            have hneg1 : 1 = -(b₀ ^ (r₁.val - r₂.val)) := mul_left_cancel₀ (pow_ne_zero _ hb0_ne0) h
            rw [← neg_inj, neg_neg]; exact hneg1.symm
      exact Prod.ext rfl hr_eq
    let f₀ : ℕ × Fin 4 → ℕ := fun xr => R ((xr.1 : ZMod p) * b₀ ^ xr.2.val).val p
    have hf₀_surj : Set.SurjOn f₀ (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) := by
      intro y hy
      have hrep_of : ∀ z ∈ Icc 1 h, ∃ w ∈ Reps, w = z ∨ w = φ z := by
        intro z hz
        by_cases hlt : z < φ z
        · exact ⟨z, Finset.mem_filter.mpr ⟨hz, hlt⟩, Or.inl rfl⟩
        · have hz_ne := (hφ_ne z hz).symm
          exact ⟨φ z, Finset.mem_filter.mpr ⟨hφ_mem z hz, by rw [hφ_invol z hz]; omega⟩, Or.inr rfl⟩
      obtain ⟨x₀, hx₀_reps, hx₀_or⟩ := hrep_of y hy
      have hx₀_mem : x₀ ∈ Icc 1 h := (Finset.mem_filter.mp hx₀_reps).1
      have hx₀_lt : x₀ < φ x₀ := (Finset.mem_filter.mp hx₀_reps).2
      obtain ⟨x₁, hx₁_reps, hx₁_or⟩ := hrep_of (ψ x₀) (hψ_mem x₀ hx₀_mem)
      have hx₁_mem : x₁ ∈ Icc 1 h := (Finset.mem_filter.mp hx₁_reps).1
      have hx₁_lt : x₁ < φ x₁ := (Finset.mem_filter.mp hx₁_reps).2
      have hψx0_mem : ψ x₀ ∈ Icc 1 h := hψ_mem x₀ hx₀_mem
      have hx1_ne_x0 : x₁ ≠ x₀ := by
        intro heq
        have hx0_0 : (x₀ : ZMod p) ≠ 0 := by
          intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
          have := (mem_Icc.mp hx₀_mem).1; have := (mem_Icc.mp hx₀_mem).2
          exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
        have hor : x₀ = ψ x₀ ∨ x₀ = φ (ψ x₀) := by
          rcases hx₁_or with h | h
          · rw [heq] at h; exact Or.inl h
          · rw [heq] at h; exact Or.inr h
        rcases hor with h | h
        · have hR : R (b * x₀) p = R x₀ p := by
            have hψ' : ψ x₀ = x₀ := h.symm
            change R (b * x₀) p = x₀ at hψ'
            rw [hψ', R_eq_self (by have := (mem_Icc.mp hx₀_mem).2; omega) hp_odd]
          rcases (R_eq_iff_zmod hp0 hp_odd).mp hR with hz | hz
          · apply (hb0_pows_ne 1 (by omega) (by omega)).1
            rw [pow_one]; apply mul_right_cancel₀ hx0_0; push_cast at hz; linear_combination hz
          · apply (hb0_pows_ne 1 (by omega) (by omega)).2
            rw [pow_one]; apply mul_right_cancel₀ hx0_0; push_cast at hz; linear_combination hz
        · have hR : R (b ^ 3 * x₀) p = R x₀ p := by
            rw [← hψ_3, ← h, R_eq_self (by have := (mem_Icc.mp hx₀_mem).2; omega) hp_odd]
          rcases (R_eq_iff_zmod hp0 hp_odd).mp hR with hz | hz
          · apply (hb0_pows_ne 3 (by omega) (by omega)).1
            apply mul_right_cancel₀ hx0_0; push_cast at hz; linear_combination hz
          · apply (hb0_pows_ne 3 (by omega) (by omega)).2
            apply mul_right_cancel₀ hx0_0; push_cast at hz; linear_combination hz
      let x := min x₀ x₁
      have hx_quad : x ∈ QuadReps := by
        rw [Finset.mem_filter]
        rcases lt_or_gt_of_ne hx1_ne_x0.symm with hlt | hlt
        · have hx_eq : x = x₀ := min_eq_left (le_of_lt hlt)
          rw [hx_eq]
          refine ⟨hx₀_reps, ?_⟩
          rcases hx₁_or with h | h
          · exact ⟨by rw [← h]; exact hlt, lt_trans hlt (by rw [← h]; exact hx₁_lt)⟩
          · have hψ_eq : ψ x₀ = φ x₁ := by rw [h, hφ_invol _ hψx0_mem]
            exact ⟨lt_trans hlt (by rw [← hψ_eq] at hx₁_lt; exact hx₁_lt), by rw [← h]; exact hlt⟩
        · have hx_eq : x = x₁ := min_eq_right (le_of_lt hlt)
          rw [hx_eq]
          refine ⟨hx₁_reps, ?_⟩
          have hpair : (ψ x₁ = x₀ ∧ φ (ψ x₁) = φ x₀) ∨ (ψ x₁ = φ x₀ ∧ φ (ψ x₁) = x₀) := by
            rcases hx₁_or with h | h
            · right; rw [h, hψ_sq, hφ_invol x₀ hx₀_mem]; exact ⟨rfl, rfl⟩
            · left; rw [h, hψ_comm, hψ_sq, hφ_invol x₀ hx₀_mem]; exact ⟨rfl, rfl⟩
          rcases hpair with ⟨hp1', hp2'⟩ | ⟨hp1', hp2'⟩
          · exact ⟨by rw [hp1']; exact hlt, by rw [hp2']; exact lt_trans hlt hx₀_lt⟩
          · exact ⟨by rw [hp1']; exact lt_trans hlt hx₀_lt, by rw [hp2']; exact hlt⟩
      have hx_mem : x ∈ Icc 1 h := (Finset.mem_filter.mp (Finset.mem_filter.mp hx_quad).1).1
      have h4_yx : R (x ^ 4) p = R (y ^ 4) p := by
        have h4_x0_y : R (x₀ ^ 4) p = R (y ^ 4) p := by
          rcases hx₀_or with h | h <;> rw [h]
          exact hf_inv y hy
        have h4_x1_x0 : R (x₁ ^ 4) p = R (x₀ ^ 4) p := by
          rcases hx₁_or with h | h
          · rw [h, hf_psi]
          · rw [h, hf_inv _ hψx0_mem, hf_psi]
        rcases le_total x₀ x₁ with hle | hle
        · dsimp only [x]; rw [min_eq_left hle]; exact h4_x0_y
        · dsimp only [x]; rw [min_eq_right hle]; exact h4_x1_x0.trans h4_x0_y
      have hq := (h_quad_eq_iff x y hx_mem hy).mp h4_yx
      have hr_pow : ∀ r : ℕ, R ((x : ZMod p) * b₀ ^ r).val p = R (b ^ r * x) p := by
        intro r
        rw [R_eq_iff_zmod hp0 hp_odd]
        left; push_cast; rw [ZMod.natCast_zmod_val]; change (x : ZMod p) * b₀ ^ r = b₀ ^ r * x; ring
      have hr_set : ∃ r : Fin 4, f₀ (x, r) = y := by
        have hy_R : R y p = y := R_eq_self (by have := (mem_Icc.mp hy).2; omega) hp_odd
        rcases hq with rfl | rfl | rfl | rfl
        · refine ⟨0, ?_⟩
          dsimp only [f₀]; rw [show (0 : Fin 4).val = 0 from rfl, hr_pow 0, pow_zero, one_mul, hy_R]
        · refine ⟨1, ?_⟩
          dsimp only [f₀]; rw [show (1 : Fin 4).val = 1 from rfl, hr_pow 1, pow_one]
        · refine ⟨2, ?_⟩
          dsimp only [f₀]; rw [show (2 : Fin 4).val = 2 from rfl, hr_pow 2, hφ_eq_b2]
        · refine ⟨3, ?_⟩
          dsimp only [f₀]; rw [show (3 : Fin 4).val = 3 from rfl, hr_pow 3, hψ_3]
      obtain ⟨r, hr⟩ := hr_set
      exact ⟨(x, r), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hx_quad, Finset.mem_univ r⟩), hr⟩
    have hcard_ge : h ≤ s₁.card := by
      have hsub : Icc 1 h ⊆ s₁.image f₀ := by
        intro y hy
        obtain ⟨xr, hxr, rfl⟩ := hf₀_surj hy
        exact Finset.mem_image_of_mem f₀ hxr
      calc h = (Icc 1 h).card := by rw [Nat.card_Icc]; omega
        _ ≤ (s₁.image f₀).card := Finset.card_le_card hsub
        _ ≤ s₁.card := Finset.card_image_le
    have hcard_eq : s₁.card = h := by
      have h1 : ∀ f_map : ℕ × Fin 4 → ℕ,
          (∀ xr, f_map xr = R ((xr.1 : ZMod p) * g_pow xr.2.val).val p) →
          s₁.card ≤ h := by
        intro f_map hf_map
        calc s₁.card
            ≤ (Icc 1 h).card := Finset.card_le_card_of_injOn f_map (hmaps f_map hf_map) (hinj f_map hf_map)
          _ = h := by rw [Nat.card_Icc]; omega
      exact le_antisymm (h1 _ (fun _ => rfl)) hcard_ge
    refine ⟨hcard_eq, ?_⟩
    intro f_map hf_map
    have h_img_eq : s₁.image f_map = Icc 1 h := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨xr, hxr, rfl⟩ := Finset.mem_image.mp hy
        exact hmaps f_map hf_map hxr
      · rw [Finset.card_image_of_injOn (hinj f_map hf_map), hcard_eq, Nat.card_Icc]; omega
    refine ⟨hmaps f_map hf_map, hinj f_map hf_map, ?_⟩
    intro y hy
    rw [← h_img_eq, Finset.coe_image] at hy
    exact hy
  -- Step 5: Real cosine product & Complex cyclotomic factorization
  have h_b0_sub_ne : b₀ - 1 ≠ 0 := fun h0 => (hb0_pows_ne 1 (by omega) (by omega)).1 (by rw [pow_one]; exact sub_eq_zero.mp h0)
  have h_b0_add_ne : b₀ + 1 ≠ 0 := fun h0 => (hb0_pows_ne 1 (by omega) (by omega)).2 (by rw [pow_one]; exact add_eq_zero_iff_eq_neg.mp h0)
  let f₁ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ - 1) * (-b₀) ^ xr.2.val
  let f₂ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ + 1) * b₀ ^ xr.2.val
  let r₁ : ℕ × Fin 4 → ℕ := fun xr => R (f₁ xr).val p
  let r₂ : ℕ × Fin 4 → ℕ := fun xr => R (f₂ xr).val p
  have hr₀_spec := h_quad_bij (fun r => b₀ ^ r) 1 one_ne_zero (fun r => Or.inl (by ring))
  have hr₁_spec := h_quad_bij (fun r => (b₀ - 1) * (-b₀) ^ r) (b₀ - 1) h_b0_sub_ne (fun r => Or.inr rfl)
  have hr₂_spec := h_quad_bij (fun r => (b₀ + 1) * b₀ ^ r) (b₀ + 1) h_b0_add_ne (fun r => Or.inl rfl)
  have hs₁_card : s₁.card = h := hr₁_spec.1
  have hQuad_card : QuadReps.card = k := by
    have h4 : s₁.card = QuadReps.card * 4 := by
      dsimp only [s₁]; rw [Finset.card_product, Finset.card_fin]
    omega
  have hr₀_bij : Set.BijOn (fun xr : ℕ × Fin 4 => R ((xr.1 : ZMod p) * b₀ ^ xr.2.val).val p)
      (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) :=
    hr₀_spec.2 _ (fun _ => rfl)
  have hr₁_bij : Set.BijOn r₁ (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) :=
    hr₁_spec.2 r₁ (fun xr => by dsimp only [r₁, f₁]; rw [mul_assoc])
  have hr₂_bij : Set.BijOn r₂ (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) :=
    hr₂_spec.2 r₂ (fun xr => by dsimp only [r₂, f₂]; rw [mul_assoc])
  let Δ : ℕ → ℝ := fun x =>
    (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
    (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)) *
    (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
    (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p))
  have hcos_ord : ∀ u v, u ∈ Icc 1 h → v ∈ Icc 1 h →
      (u < v → Real.cos (2 * Real.pi * (v : ℝ) / p) < Real.cos (2 * Real.pi * (u : ℝ) / p)) ∧
      (v < u → Real.cos (2 * Real.pi * (u : ℝ) / p) < Real.cos (2 * Real.pi * (v : ℝ) / p)) := by
    intro u v hu hv
    have hu_mem : 2 * Real.pi * (u : ℝ) / p ∈ Set.Icc 0 Real.pi := by
      have hu1 := (mem_Icc.mp hu).1; have hu2 := (mem_Icc.mp hu).2
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < p)]
        have : (2 : ℝ) * u ≤ p := by exact_mod_cast (show 2 * u ≤ p by omega)
        nlinarith only [Real.pi_pos, this]
    have hv_mem : 2 * Real.pi * (v : ℝ) / p ∈ Set.Icc 0 Real.pi := by
      have hv1 := (mem_Icc.mp hv).1; have hv2 := (mem_Icc.mp hv).2
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < p)]
        have : (2 : ℝ) * v ≤ p := by exact_mod_cast (show 2 * v ≤ p by omega)
        nlinarith only [Real.pi_pos, this]
    constructor <;> intro hlt
    · apply Real.strictAntiOn_cos hu_mem hv_mem
      have : (u : ℝ) < (v : ℝ) := by exact_mod_cast hlt
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this (by positivity)) (by positivity)
    · apply Real.strictAntiOn_cos hv_mem hu_mem
      have : (v : ℝ) < (u : ℝ) := by exact_mod_cast hlt
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this (by positivity)) (by positivity)
  have hΔ_sign : ∀ x ∈ QuadReps,
      (x ∈ QuadReps_cross → 16 * Δ x < 0) ∧ (x ∉ QuadReps_cross → 0 < 16 * Δ x) := by
    intro x hx
    have hx_reps := (Finset.mem_filter.mp hx).1
    have hx_mem := (Finset.mem_filter.mp hx_reps).1
    have hx_lt := (Finset.mem_filter.mp hx).2
    have hψ_mem' := hψ_mem x hx_mem
    have hφψ_mem' := hφ_mem _ hψ_mem'
    have hφx_mem' := hφ_mem x hx_mem
    have h1 : 0 < Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p) :=
      sub_pos.mpr ((hcos_ord x (ψ x) hx_mem hψ_mem').1 hx_lt.1)
    have h2 : 0 < Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p) :=
      sub_pos.mpr ((hcos_ord x (φ (ψ x)) hx_mem hφψ_mem').1 hx_lt.2)
    have hφx_ne1 : φ x ≠ ψ x := by
      intro heq
      have := congrArg φ heq
      rw [hφ_invol x hx_mem] at this
      omega
    have hφx_ne2 : φ x ≠ φ (ψ x) := by
      intro heq
      have := congrArg φ heq
      rw [hφ_invol x hx_mem, hφ_invol _ hψ_mem'] at this
      omega
    have hψ_ne : ψ x ≠ φ (ψ x) := (hφ_ne _ hψ_mem').symm
    constructor
    · intro hcross
      have hc := (Finset.mem_filter.mp hcross).2
      have h34_neg :
          (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
          (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)) < 0 := by
        rcases lt_or_gt_of_ne hψ_ne with hlt | hlt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hc
          have ha : Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p) < 0 :=
            sub_neg.mpr ((hcos_ord (ψ x) (φ x) hψ_mem' hφx_mem').1 hc.1)
          have hb : 0 < Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p) :=
            sub_pos.mpr ((hcos_ord (φ x) (φ (ψ x)) hφx_mem' hφψ_mem').1 hc.2)
          exact mul_neg_of_neg_of_pos ha hb
        · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] at hc
          have ha : 0 < Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p) :=
            sub_pos.mpr ((hcos_ord (φ x) (ψ x) hφx_mem' hψ_mem').1 hc.2)
          have hb : Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p) < 0 :=
            sub_neg.mpr ((hcos_ord (φ (ψ x)) (φ x) hφψ_mem' hφx_mem').1 hc.1)
          exact mul_neg_of_pos_of_neg ha hb
      have hpos12 : 0 < (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
          (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)) :=
        mul_pos h1 h2
      have hΔ_neg : Δ x < 0 := by
        dsimp only [Δ]; rw [mul_assoc]; exact mul_neg_of_pos_of_neg hpos12 h34_neg
      exact mul_neg_of_pos_of_neg (by norm_num) hΔ_neg
    · intro hncross
      have hnc : ¬ (min (ψ x) (φ (ψ x)) < φ x ∧ φ x < max (ψ x) (φ (ψ x))) := by
        intro hc; exact hncross (Finset.mem_filter.mpr ⟨hx, hc⟩)
      have h34_pos :
          0 < (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
          (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)) := by
        rcases lt_or_gt_of_ne hφx_ne1 with hlt1 | hlt1 <;> rcases lt_or_gt_of_ne hφx_ne2 with hlt2 | hlt2
        · exact mul_pos (sub_pos.mpr ((hcos_ord (φ x) (ψ x) hφx_mem' hψ_mem').1 hlt1))
            (sub_pos.mpr ((hcos_ord (φ x) (φ (ψ x)) hφx_mem' hφψ_mem').1 hlt2))
        · exfalso; apply hnc; exact ⟨lt_of_eq_of_lt (min_eq_right (le_of_lt (lt_trans hlt2 hlt1))) hlt2,
            lt_of_lt_of_eq hlt1 (max_eq_left (le_of_lt (lt_trans hlt2 hlt1))).symm⟩
        · exfalso; apply hnc; exact ⟨lt_of_eq_of_lt (min_eq_left (le_of_lt (lt_trans hlt1 hlt2))) hlt1,
            lt_of_lt_of_eq hlt2 (max_eq_right (le_of_lt (lt_trans hlt1 hlt2))).symm⟩
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr ((hcos_ord (ψ x) (φ x) hψ_mem' hφx_mem').1 hlt1))
            (sub_neg.mpr ((hcos_ord (φ (ψ x)) (φ x) hφψ_mem' hφx_mem').1 hlt2))
      have hΔ_pos : 0 < Δ x := by
        dsimp only [Δ]; rw [mul_assoc]; exact mul_pos (mul_pos h1 h2) h34_pos
      exact mul_pos (by norm_num) hΔ_pos
  let P_real : ℝ := ∏ x ∈ QuadReps, (16 * Δ x)
  have hP_neg_iff : P_real < 0 ↔ QuadReps_cross.card % 2 = 1 := by
    have hsplit : P_real = (∏ x ∈ QuadReps.filter (fun x => x ∈ QuadReps_cross), (16 * Δ x)) *
        (∏ x ∈ QuadReps.filter (fun x => x ∉ QuadReps_cross), (16 * Δ x)) := by
      dsimp only [P_real]
      exact (Finset.prod_filter_mul_prod_filter_not QuadReps (fun x => x ∈ QuadReps_cross) (fun x => 16 * Δ x)).symm
    have hfilt_eq : QuadReps.filter (fun x => x ∈ QuadReps_cross) = QuadReps_cross := by
      ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨_, hx⟩; exact hx
      · intro hx; exact ⟨(Finset.mem_filter.mp hx).1, hx⟩
    have hpos_rest : 0 < ∏ x ∈ QuadReps.filter (fun x => x ∉ QuadReps_cross), (16 * Δ x) := by
      apply Finset.prod_pos
      intro x hx
      rw [Finset.mem_filter] at hx
      exact (hΔ_sign x hx.1).2 hx.2
    have hneg_prod : (∏ x ∈ QuadReps_cross, (16 * Δ x)) =
        (-1 : ℝ) ^ QuadReps_cross.card * ∏ x ∈ QuadReps_cross, (-(16 * Δ x)) := by
      have h1 : (∏ x ∈ QuadReps_cross, (-(16 * Δ x))) = ∏ x ∈ QuadReps_cross, ((-1 : ℝ) * (16 * Δ x)) := by
        apply Finset.prod_congr rfl; intro x _; ring
      rw [h1]
      conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by ring, one_pow, one_mul]
    have hpos_neg : 0 < ∏ x ∈ QuadReps_cross, (-(16 * Δ x)) := by
      apply Finset.prod_pos
      intro x hx
      exact neg_pos.mpr ((hΔ_sign x (Finset.mem_filter.mp hx).1).1 hx)
    rw [hsplit, hfilt_eq, hneg_prod, mul_assoc]
    exact neg_one_pow_mul_neg_iff (mul_pos hpos_neg hpos_rest)
  have hQuad_cross_N := mod8_complex_sign hp_prime hp8 hb0_4 QuadReps QuadReps_cross
    φ ψ (fun _ => rfl) hφ_eq_b2 hψ_3 Δ (fun _ => rfl) hP_neg_iff hr₁_bij hr₂_bij
  have hr_N : r p % 2 = ((p - 1) / 8 +
      (((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) - 1) * (-(b : ZMod p)) ^ xr.2.val).val)).card +
       ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) + 1) * (b : ZMod p) ^ xr.2.val).val)).card)) % 2 := by
    rw [hr_mod, Nat.add_mod, hQuad_cross_N, ← Nat.add_mod]
  exact mod8_zmod_legendre hp_prime hp8 hb0_4 QuadReps hQuad_card hr₀_bij hr₁_bij hr₂_bij hr_N

theorem case_mod8_eq_1 {p : ℕ} (hp_prime : p.Prime) (hp8 : p % 8 = 1) :
    r p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  have hp17 : 17 ≤ p := by
    have h2 : 2 ≤ p := hp_prime.two_le
    have h9 : p ≠ 9 := by
      intro h9; rw [h9] at hp_prime; norm_num at hp_prime
    omega
  set k := (p - 1) / 8
  have hk0 : 0 < k := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = 8 * k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    omega
  set b_u : (ZMod p)ˣ := g ^ k
  have hord_bu : orderOf b_u = 8 := by
    rw [orderOf_pow, hord_g, Nat.gcd_eq_right (dvd_mul_left k 8), Nat.mul_div_cancel _ hk0]
  have hbu8 : b_u ^ 8 = 1 := by rw [← hord_bu]; exact pow_orderOf_eq_one b_u
  have hbu4_ne1 : b_u ^ 4 ≠ 1 := by
    intro h4; have hd := orderOf_dvd_of_pow_eq_one h4; rw [hord_bu] at hd; omega
  have hbu4_val : (b_u : ZMod p) ^ 4 = -1 := by
    have hsq : ((b_u : ZMod p) ^ 4) ^ 2 = 1 := by
      rw [← pow_mul, ← Units.val_pow_eq_pow_val, hbu8, Units.val_one]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exfalso; apply hbu4_ne1; ext; push_cast; exact h1
    · exact h1
  have hbu_dvd : ¬ p ∣ (b_u : ZMod p).val := by
    intro hd; rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at hd; exact b_u.ne_zero hd
  let b : ℕ := R (b_u : ZMod p).val p
  have hb1 : 1 ≤ b := R_pos hbu_dvd hp0
  have hb2 : b ≤ (p - 1) / 2 := R_le_half hp_odd hp0
  have hb_cop : Nat.Coprime b p :=
    Nat.coprime_comm.mpr (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hb0_4 : (b : ZMod p) ^ 4 = -1 := by
    have hRb := R_zmod_eq (k := (b_u : ZMod p).val) hp0
    simp only [ZMod.natCast_zmod_val] at hRb
    rcases hRb with h1 | h1 <;> rw [h1]
    · exact hbu4_val
    · rw [neg_pow, show (-1 : ZMod p) ^ 4 = 1 by ring, one_mul]; exact hbu4_val
  let a : ℕ := R (b ^ 2) p
  have ha_dvd : ¬ p ∣ b ^ 2 := by
    intro hd; have hpb : p ∣ b := hp_prime.dvd_of_dvd_pow hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hpb (by omega)) (by omega)
  have ha1 : 1 ≤ a := R_pos ha_dvd hp0
  have ha2 : a ≤ (p - 1) / 2 := R_le_half hp_odd hp0
  have ha_cop : Nat.Coprime a p :=
    Nat.coprime_comm.mpr (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have ha_sq : (a : ZMod p) ^ 2 = -1 := by
    have hRa := R_zmod_eq (k := b ^ 2) hp0
    push_cast at hRa
    rcases hRa with h1 | h1 <;> rw [h1]
    · rw [← pow_mul]; exact hb0_4
    · rw [neg_sq, ← pow_mul]; exact hb0_4
  exact case_mod8_eq_1_with_ba hp_prime hp8 hb1 hb2 hb_cop hb0_4 rfl ha1 ha2 ha_cop ha_sq

end A319894Proof



namespace A319903Proof
open Finset OMA.S_oeis_a319903

/-- Reordering the target fibers preserves inversion parity when a
fixed-point-free involution acts inside each fiber. -/
theorem relabel_inversion {S : Finset ℕ} {f h phi : ℕ → ℕ}
    (fib : ∀ x∈S, ∀ y∈S, f x=f y ↔ h x=h y)
    (closed : ∀ x∈S, phi x∈S)
    (fixed : ∀ x∈S, phi x≠x)
    (invol : ∀ x∈S, phi (phi x)=x)
    (pres : ∀ x∈S, f (phi x)=f x) :
    (-1:ℤ)^((S ×ˢ S).filter (fun ij => ij.1 < ij.2 ∧ h ij.2 < h ij.1)).card =
    (-1:ℤ)^((S ×ˢ S).filter (fun ij => ij.1 < ij.2 ∧ f ij.2 < f ij.1)).card := by
  let D := (S ×ˢ S).filter (fun ij : ℕ×ℕ => f ij.1 < f ij.2)
  have valid x (hx : x∈D) := mem_filter.mp hx
  have symmD (x : ℕ × ℕ) (hx : x∈D) : x.swap ∉ D := by
    intro hy
    exact (not_lt_of_gt (valid x hx).2) (valid _ hy).2
  have hon := orientation_formula S D id h (fun x hx => by
    obtain ⟨h1,hf⟩ := valid x hx
    obtain ⟨hx,hy⟩ := mem_product.mp h1
    exact ⟨hx,hy,fun he => (ne_of_lt hf) ((fib x.1 hx x.2 hy).mpr he)⟩) (by
    intro x hx y hy hh
    rcases hh with he | he
    · exact he
    · exfalso; exact symmD y hy (he ▸ hx)) (by
    intro x hx y hy hxy hhy
    have neq : f x≠f y := fun he => ne_of_gt hhy ((fib x hx y hy).mp he)
    rcases lt_or_gt_of_ne neq with hi|hi
    · exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hi⟩,Or.inl rfl⟩
    · exact ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,hi⟩,Or.inr rfl⟩)
  rw [hon]
  simp only [id_eq]
  let U := D.filter fun ij => h ij.2 < h ij.1
  have inv_even : (-1:ℤ)^U.card=1 := by
    rw [← Finset.prod_const (s:=U)]
    apply Finset.prod_involution (fun ij _ => (phi ij.1,ij.2))
    · intros; norm_num
    · intro x hx _ he
      have := mem_product.mp (valid x (mem_filter.mp hx).1).1
      exact fixed x.1 this.1 (congrArg Prod.fst he)
    · intro x hx
      obtain ⟨hxD,hd⟩ := mem_filter.mp hx
      obtain ⟨hS,hh⟩ := valid x hxD
      obtain ⟨h1,h2⟩ := mem_product.mp hS
      have hp := pres _ h1
      have hq := (fib _ (closed _ h1) _ h1).mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨closed _ h1,h2⟩,by simpa [hp] using hh⟩,
        by simpa [hq] using hd⟩
    · intro x hx
      have := mem_product.mp (valid x (mem_filter.mp hx).1).1
      exact Prod.ext (invol _ this.1) rfl
  rw [inv_even,mul_one]
  congr 1
  apply card_bij (fun ij _ => ij.swap)
  · intro x hx
    obtain ⟨hxD,hlt⟩ := mem_filter.mp hx
    obtain ⟨hS,hh⟩ := valid x hxD
    obtain ⟨h1,h2⟩ := mem_product.mp hS
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,hlt,hh⟩
  · intro x hx y hy he; exact Prod.swap_injective he
  · intro x hx
    obtain ⟨hS,h1,h2⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hS
    exact ⟨x.swap,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,h2⟩,h1⟩,rfl⟩

end A319903Proof

namespace A319903Bridge
open Finset OMA.S_oeis_a319894 A319894Proof
open OMA.S_oeis_a319903 (N N')

private theorem equiv_quartic {p : ℕ} (hp_prime : p.Prime) (hp1 : p%4=1) (F : ℕ→ℕ)
    (fib : ∀ x∈Icc 1 ((p-1)/2), ∀ y∈Icc 1 ((p-1)/2),
      R (x^4) p = R (y^4) p ↔ F x=F y) :
    (-1:ℤ)^(((Icc 1 ((p-1)/2)) ×ˢ (Icc 1 ((p-1)/2))).filter
      (fun ij => ij.1 < ij.2 ∧ F ij.2 < F ij.1)).card = (-1:ℤ)^(r p) := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  obtain ⟨a, ha1, ha2, ha_sq, ha_cop⟩ := exists_nat_sq_eq_neg_one hp_prime hp1
  set h := (p - 1) / 2
  set φ : ℕ → ℕ := fun i => R (a * i) p
  have hφ_mem : ∀ i ∈ Icc 1 h, φ i ∈ Icc 1 h := by
    intro i hi
    show φ i ∈ Icc 1 ((p - 1) / 2)
    apply R_mem_Icc hp_odd hp0
    intro hd
    have hpi := ha_cop.symm.dvd_of_dvd_mul_left hd
    have hi1 := (mem_Icc.mp hi).1; have hi2 := (mem_Icc.mp hi).2
    exact absurd (Nat.eq_zero_of_dvd_of_lt hpi (by omega)) (by omega)
  have hφ_invol : ∀ i ∈ Icc 1 h, φ (φ i) = i := by
    intro i hi
    have h2_mem := hφ_mem _ (hφ_mem i hi)
    have heq_mul : φ (φ i) = R (a * (a * i)) p := by
      dsimp only [φ]; exact R_mul_R_right hp0 hp_odd
    have hrz : (R (a * (a * i)) p : ZMod p) = (i : ZMod p) ∨
        (R (a * (a * i)) p : ZMod p) = -(i : ZMod p) := by
      rcases R_zmod_eq (k := a * (a * i)) hp0 with h | h <;> rw [h]
      · right; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
      · left; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
    rw [← heq_mul] at hrz
    exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp h2_mem).1 (by have := (mem_Icc.mp h2_mem).2; omega)
      (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hp_odd hrz
  have hφ_ne : ∀ i ∈ Icc 1 h, φ i ≠ i := by
    intro i hi heq
    have hRi : R i p = i := R_eq_self (by have := (mem_Icc.mp hi).2; omega) hp_odd
    have hR_eq : R (a * i) p = R i p := by dsimp only [φ] at heq; rw [heq, hRi]
    have hz := (R_eq_iff_zmod hp0 hp_odd).mp hR_eq
    have hi0 : (i : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    have hp2 : p ≠ 2 := by omega
    rcases hz with h1 | h1
    · have ha1' : (a : ZMod p) = 1 := by apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1', one_pow]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
    · have ha1' : (a : ZMod p) = -1 := by apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1', neg_one_sq]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
  have hf_inv : ∀ i ∈ Icc 1 h, R (φ i ^ 4) p = R (i ^ 4) p := by
    intro i _
    dsimp only [φ]
    rw [R_pow_four_of_R_eq hp0 hp_odd (R_eq_self (R_le_half hp_odd hp0) hp_odd)]
    rw [R_eq_iff_zmod hp0 hp_odd]
    left; push_cast; rw [mul_pow, show (a : ZMod p) ^ 4 = ((a : ZMod p) ^ 2) ^ 2 by ring, ha_sq]
    ring
  exact A319903Proof.relabel_inversion fib hφ_mem hφ_ne hφ_invol hf_inv

private theorem mod_two_of_sign {a b : ℕ} (h : (-1:ℤ)^a=(-1:ℤ)^b) : a%2=b%2 := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n:=b)] at h
  have h1 := Nat.mod_lt a (by decide : 0<2)
  have h2 := Nat.mod_lt b (by decide : 0<2)
  interval_cases a%2 <;> interval_cases b%2 <;> norm_num at *

theorem ordinary_mod_four {p : ℕ} (pp : p.Prime) (hp : p%4=1) : N p%2 = r p%2 := by
  have : Fact p.Prime := ⟨pp⟩
  apply mod_two_of_sign
  apply equiv_quartic pp hp (fun x => x^8%p)
  intro x _ y _
  rw [R_eq_iff_zmod pp.pos (by omega)]
  change _ ↔ x^8≡y^8 [MOD p]
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  simp only [show (8:ℕ)=4*2 by decide,pow_mul, sq_eq_sq_iff_eq_or_eq_neg]

theorem folded_raw {p : ℕ} (pp : p.Prime) (hp : p%8=5 ∨ p%16=9) :
    N' p%2 = r p%2 := by
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨t,ht,ht8⟩ : ∃ t : ℕ, Odd t ∧ p-1 ∣ 8*t := by
    rcases hp with h|h
    · exact ⟨(p-1)/4,⟨(p-1)/8,by omega⟩,2,by omega⟩
    · exact ⟨(p-1)/8,⟨(p-1)/16,by omega⟩,1,by omega⟩
  have pow8 {x : ℕ} (hx : x∈Icc 1 ((p-1)/2)) : ((x : ZMod p)^8)^t=1 := by
    have hn : (x:ZMod p)≠0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff ..).mp hz
      obtain ⟨h1,h2⟩ := mem_Icc.mp hx
      exact Nat.not_dvd_of_pos_of_lt h1 (by have := pp.pos; omega) hd
    obtain ⟨j,hj⟩ := ht8
    rw [←pow_mul,hj,pow_mul,ZMod.pow_card_sub_one_eq_one hn,one_pow]
  have hne : (1:ZMod p)≠ -1 := by
    intro h
    have h0 : ((2:ℕ):ZMod p)=0 := by push_cast; linear_combination h
    have h2 := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff ..).mp h0)
    omega
  apply mod_two_of_sign
  apply equiv_quartic pp (by omega) (fun x => R (x^8) p)
  intro x hx y hy
  rw [R_eq_iff_zmod pp.pos (by omega), R_eq_iff_zmod pp.pos (by omega)]
  push_cast
  have he : (x:ZMod p)^8=(y:ZMod p)^8 ↔
      (x:ZMod p)^4=(y:ZMod p)^4 ∨ (x:ZMod p)^4= -(y:ZMod p)^4 := by
    simp only [show (8:ℕ)=4*2 by decide,pow_mul,sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · exact fun h => Or.inl (he.mpr h)
  · rintro (h|h)
    · exact he.mp h
    · exfalso
      have e := congrArg (fun z : ZMod p => z^t) h
      exact hne (by simpa only [ht.neg_pow, pow8 hx, pow8 hy] using e)

end A319903Bridge

open A319894Proof A319903Bridge in
theorem A319903Steps.step3 : A319903Steps.H3 := by
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [ordinary_mod_four hp (by omega)]
    exact case_mod8_eq_1 hp h
  · intro h
    rw [ordinary_mod_four hp (by omega), folded_raw hp (Or.inl h), case_mod8_eq_5 hp h]
    exact ⟨rfl, by omega⟩
  · intro h
    rw [folded_raw hp (Or.inr h)]
    exact case_mod8_eq_1 hp (by omega)

end

section

/-!
# The odd-order half-group

The eighth-power map on folded residues is the third iterate of squaring.
Its sign is therefore the sign of squaring. The ordinary eighth-power map
composes it with the unique quadratic-residue lift of every folded class.

The proof of the folded square sign is the odd-order part of @nijv's
merged A319480 proof (PR #83871). The finite label-sign and quadratic-excess
lemmas are adapted from i-kacba's proposed A319882 reduction (PR #118670).
See https://github.com/lefttosolve2/open-math-agents/pull/118670 .
-/

namespace FoldedSquareSign_a319903

/-- R(k,p): the unique r in 0..(p-1)/2 with k ≡ r or -r (mod p). -/
def R (k p : ℕ) : ℕ := min (k % p) (p - k % p)

/-- Number of pairs (i,j) with 0 < i < j < p/2 and R(i^2,p) > R(j^2,p). -/
def N (p : ℕ) : ℕ :=
  ((Finset.Ioo 0 p ×ˢ Finset.Ioo 0 p).filter
    (fun x => x.1 < x.2 ∧ 2 * x.2 < p ∧ R (x.2 ^ 2) p < R (x.1 ^ 2) p)).card

end FoldedSquareSign_a319903

-- This section adapts the merged A319480 proof by @nijv.

namespace FoldedSquareSign_a319903_Proof

open FoldedSquareSign_a319903

/-! ### Part 1: Properties of `R` and `Rz` on `ZMod p` -/

private def Rz {p : ℕ} (x : ZMod p) : ℕ := min x.val (p - x.val)

private lemma R_eq_Rz {p : ℕ} [NeZero p] (k : ℕ) : R k p = Rz (k : ZMod p) := by
  simp [R, Rz, ZMod.val_natCast]

private lemma neg_val_of_ne_zero {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  have hlt : x.val < p := x.val_lt
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  have hcast : ((p - x.val : ℕ) : ZMod p) = -x := by
    rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma Rz_neg {p : ℕ} [NeZero p] (x : ZMod p) : Rz (-x) = Rz x := by
  by_cases hx : x = 0
  · subst hx; simp [Rz]
  · simp only [Rz, neg_val_of_ne_zero hx]
    have hlt : x.val < p := x.val_lt
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
    omega

private lemma Rz_pos_and_le {p : ℕ} [NeZero p] (hodd : p % 2 = 1) {x : ZMod p} (hx : x ≠ 0) :
    1 ≤ Rz x ∧ Rz x ≤ (p - 1) / 2 := by
  have hlt : x.val < p := x.val_lt
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  simp only [Rz]
  omega

private lemma Rz_natCast_of_le {p : ℕ} [NeZero p] {a : ℕ} (ha : a ≤ (p - 1) / 2) :
    Rz (a : ZMod p) = a := by
  have hp : 0 < p := NeZero.pos p
  have halt : a < p := by omega
  simp only [Rz, ZMod.val_natCast, Nat.mod_eq_of_lt halt]
  omega

private lemma Rz_eq_iff {p : ℕ} [NeZero p] {x y : ZMod p} :
    Rz x = Rz y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hxlt : x.val < p := x.val_lt
    have hylt : y.val < p := y.val_lt
    simp only [Rz] at h
    have hcases : x.val = y.val ∨ (x.val ≠ 0 ∧ y.val ≠ 0 ∧ y.val = p - x.val) := by omega
    rcases hcases with heq | ⟨hx0, hy0, hsub⟩
    · left; exact ZMod.val_injective p heq
    · right
      have hyne : y ≠ 0 := fun h0 => hy0 (by simp [h0])
      apply ZMod.val_injective p
      rw [neg_val_of_ne_zero hyne]
      omega
  · rintro (rfl | rfl)
    · rfl
    · exact Rz_neg y

private lemma Rz_cast_eq_or_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    (Rz x : ZMod p) = x ∨ (Rz x : ZMod p) = -x := by
  simp only [Rz]
  by_cases h : x.val ≤ p - x.val
  · left; rw [min_eq_left h, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right (le_of_not_ge h)]
    have hle : x.val ≤ p := le_of_lt x.val_lt
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]

private lemma Rz_cast_sq {p : ℕ} [NeZero p] (x : ZMod p) :
    ((Rz x : ZMod p) ^ 2) = x ^ 2 := by
  rcases Rz_cast_eq_or_neg x with h | h
  · rw [h]
  · rw [h, neg_sq]

private lemma Rz_neg_one_pow_mul {p : ℕ} [NeZero p] (q : ℕ) (x : ZMod p) :
    Rz ((-1 : ZMod p) ^ q * x) = Rz x := by
  rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, Rz_neg]

private lemma N_eq_Icc_card {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    N p = ((Finset.Icc 1 ((p - 1) / 2) ×ˢ Finset.Icc 1 ((p - 1) / 2)).filter
      (fun x => x.1 < x.2 ∧ R (x.2 ^ 2) p < R (x.1 ^ 2) p)).card := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  unfold N
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, Finset.mem_Icc]
  omega

/-! ### Part 2: Parity of permutation inversions via multiplicative sign -/

private def upper (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun x => x.1 < x.2)

private def invCount {n : ℕ} (f : Equiv.Perm (Fin n)) : ℕ :=
  ((upper n).filter (fun x => f x.2 < f x.1)).card

private def ordSign {n : ℕ} (a b : Fin n) : ℤ :=
  if a < b then 1 else -1

private def invSign {n : ℕ} (f : Equiv.Perm (Fin n)) : ℤ :=
  ∏ x ∈ upper n, ordSign (f x.1) (f x.2)

private lemma invSign_eq_neg_one_pow {n : ℕ} (f : Equiv.Perm (Fin n)) :
    invSign f = (-1 : ℤ) ^ invCount f := by
  unfold invSign invCount
  have hsplit : ∀ x ∈ upper n,
      ordSign (f x.1) (f x.2) = if f x.2 < f x.1 then (-1 : ℤ) else 1 := by
    intro x hx
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx
    have hne : f x.1 ≠ f x.2 := f.injective.ne (ne_of_lt hx)
    unfold ordSign
    split_ifs with h1 h2 h2
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · rfl
    · rfl
    · exact absurd (lt_or_gt_of_ne hne) (by tauto)
  rw [Finset.prod_congr rfl hsplit]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private lemma invSign_mul {n : ℕ} (f g : Equiv.Perm (Fin n)) :
    invSign (f * g) = invSign f * invSign g := by
  unfold invSign
  have hpt : ∀ x ∈ upper n,
      ordSign ((f * g) x.1) ((f * g) x.2) =
        ordSign (f (min (g x.1) (g x.2))) (f (max (g x.1) (g x.2))) *
        ordSign (g x.1) (g x.2) := by
    intro x hx
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx
    have hne : g x.1 ≠ g x.2 := g.injective.ne (ne_of_lt hx)
    have hfne : f (g x.1) ≠ f (g x.2) := f.injective.ne hne
    simp only [Equiv.Perm.mul_apply]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      simp [ordSign, hlt]
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      have hnot : ¬ g x.1 < g x.2 := not_lt.mpr (le_of_lt hgt)
      simp only [ordSign, hnot, ↓reduceIte, mul_neg, mul_one]
      rcases lt_or_gt_of_ne hfne with h1 | h2
      · have hnot2 : ¬ f (g x.2) < f (g x.1) := not_lt.mpr (le_of_lt h1)
        simp [h1, hnot2]
      · have hnot1 : ¬ f (g x.1) < f (g x.2) := not_lt.mpr (le_of_lt h2)
        simp [h2, hnot1]
  rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_bij (fun x _ => (min (g x.1) (g x.2), max (g x.1) (g x.2)))
  · intro x hx
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx ⊢
    have hne : g x.1 ≠ g x.2 := g.injective.ne (ne_of_lt hx)
    exact lt_of_le_of_ne (min_le_max) (by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact ne_of_lt h
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact ne_of_lt h)
  · intro x hx y hy hxy
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have hxne : g x.1 ≠ g x.2 := g.injective.ne (ne_of_lt hx)
    have hyne : g y.1 ≠ g y.2 := g.injective.ne (ne_of_lt hy)
    rcases lt_or_gt_of_ne hxne with hx1 | hx2 <;> rcases lt_or_gt_of_ne hyne with hy1 | hy2
    · rw [min_eq_left (le_of_lt hx1), max_eq_right (le_of_lt hx1),
          min_eq_left (le_of_lt hy1), max_eq_right (le_of_lt hy1)] at hxy
      exact Prod.ext (g.injective hxy.1) (g.injective hxy.2)
    · rw [min_eq_left (le_of_lt hx1), max_eq_right (le_of_lt hx1),
          min_eq_right (le_of_lt hy2), max_eq_left (le_of_lt hy2)] at hxy
      have h1 := g.injective hxy.1
      have h2 := g.injective hxy.2
      exact absurd (lt_trans (h1 ▸ hx) (h2 ▸ hy)) (lt_irrefl _)
    · rw [min_eq_right (le_of_lt hx2), max_eq_left (le_of_lt hx2),
          min_eq_left (le_of_lt hy1), max_eq_right (le_of_lt hy1)] at hxy
      have h1 := g.injective hxy.1
      have h2 := g.injective hxy.2
      exact absurd (lt_trans (h2 ▸ hx) (h1 ▸ hy)) (lt_irrefl _)
    · rw [min_eq_right (le_of_lt hx2), max_eq_left (le_of_lt hx2),
          min_eq_right (le_of_lt hy2), max_eq_left (le_of_lt hy2)] at hxy
      exact Prod.ext (g.injective hxy.2) (g.injective hxy.1)
  · intro u hu
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hu
    refine ⟨(min (g⁻¹ u.1) (g⁻¹ u.2), max (g⁻¹ u.1) (g⁻¹ u.2)), ?_, ?_⟩
    · simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      have hne : g⁻¹ u.1 ≠ g⁻¹ u.2 := g⁻¹.injective.ne (ne_of_lt hu)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
    · have hne : g⁻¹ u.1 ≠ g⁻¹ u.2 := g⁻¹.injective.ne (ne_of_lt hu)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
        simp [min_eq_left (le_of_lt hu), max_eq_right (le_of_lt hu)]
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
        simp [min_eq_right (le_of_lt hu), max_eq_left (le_of_lt hu)]
  · intro x _; rfl

private lemma invSign_one (n : ℕ) : invSign (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [invSign_eq_neg_one_pow]
  have : invCount (1 : Equiv.Perm (Fin n)) = 0 := by
    rw [invCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx
    simp only [Equiv.Perm.coe_one, id_eq]
    exact not_lt.mpr (le_of_lt hx)
  rw [this, pow_zero]

private lemma invCount_conj_mod_two {n : ℕ} (φ D : Equiv.Perm (Fin n)) :
    invCount (φ * D * φ⁻¹) % 2 = invCount D % 2 := by
  have h1 : invSign (φ * D * φ⁻¹) = invSign D := by
    rw [invSign_mul, invSign_mul]
    have h2 : invSign φ * invSign φ⁻¹ = 1 := by
      rw [← invSign_mul, mul_inv_cancel, invSign_one]
    calc invSign φ * invSign D * invSign φ⁻¹
        = invSign D * (invSign φ * invSign φ⁻¹) := by ring
      _ = invSign D * 1 := by rw [h2]
      _ = invSign D := mul_one _
  rw [invSign_eq_neg_one_pow, invSign_eq_neg_one_pow] at h1
  have hpow : ∀ a : ℕ, (-1 : ℤ) ^ a = (-1 : ℤ) ^ (a % 2) := fun a => by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hmod : ∀ a b : ℕ, (-1 : ℤ) ^ a = (-1 : ℤ) ^ b → a % 2 = b % 2 := by
    intro a b hab
    rw [hpow a, hpow b] at hab
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · rw [ha, hb]
    · rw [ha, hb] at hab; norm_num at hab
    · rw [ha, hb] at hab; norm_num at hab
    · rw [ha, hb]
  exact hmod _ _ h1

/-! ### Part 3: Case `p % 4 = 3` -/

private lemma sum_range_succ_eq (t : ℕ) :
    ∑ b ∈ Finset.range t, (b + 1) = t * (t + 1) / 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hev : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    have heq : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

private lemma case_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    N p % 2 = ((p + 1) / 8) % 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := by omega
  set m := (p - 1) / 2 with hm_def
  set t := (p - 3) / 4 with ht_def
  have hm_eq : m = 2 * t + 1 := by omega
  have hp_eq : p = 2 * m + 1 := by omega
  have hm_pos : 0 < m := by omega
  have hno_sq : ¬ ∃ x : ZMod p, x ^ 2 = -1 := by
    rintro ⟨x, hx⟩
    have hsq : IsSquare (-1 : ZMod p) := ⟨x, by rw [← sq, hx]⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  -- 1. Squaring permutation σ on Fin m
  have hσ_bound : ∀ i : Fin m, 1 ≤ R ((i.1 + 1) ^ 2) p ∧ R ((i.1 + 1) ^ 2) p ≤ m := by
    intro i
    rw [R_eq_Rz]
    have hne : (((i.1 + 1) ^ 2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_pow]
      apply pow_ne_zero 2
      intro h0
      have hdvd : p ∣ i.1 + 1 := (ZMod.natCast_eq_zero_iff (i.1 + 1) p).mp h0
      have hpos : 0 < i.1 + 1 := Nat.succ_pos _
      have hlt : i.1 + 1 < p := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
    exact Rz_pos_and_le hodd hne
  let σ_fun : Fin m → Fin m := fun i => ⟨R ((i.1 + 1) ^ 2) p - 1, by
    have := (hσ_bound i).1; have := (hσ_bound i).2; omega⟩
  have hσ_inj : Function.Injective σ_fun := by
    intro i j hij
    have heq : R ((i.1 + 1) ^ 2) p = R ((j.1 + 1) ^ 2) p := by
      have h1 := (hσ_bound i).1
      have h2 := (hσ_bound j).1
      have hval : (σ_fun i).1 = (σ_fun j).1 := congrArg Fin.val hij
      dsimp [σ_fun] at hval
      omega
    rw [R_eq_Rz, R_eq_Rz, Rz_eq_iff, Nat.cast_pow, Nat.cast_pow] at heq
    have hjne : ((j.1 + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (j.1 + 1) p).mp h0
      exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (by omega)
    rcases heq with hsq | hneg
    · have hpm : ((i.1 + 1 : ℕ) : ZMod p) = ((j.1 + 1 : ℕ) : ZMod p) ∨
          ((i.1 + 1 : ℕ) : ZMod p) = -((j.1 + 1 : ℕ) : ZMod p) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      have hR : Rz ((i.1 + 1 : ℕ) : ZMod p) = Rz ((j.1 + 1 : ℕ) : ZMod p) := Rz_eq_iff.mpr hpm
      rw [Rz_natCast_of_le (by omega), Rz_natCast_of_le (by omega)] at hR
      exact Fin.ext (by omega)
    · exfalso
      apply hno_sq
      refine ⟨((i.1 + 1 : ℕ) : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p)⁻¹, ?_⟩
      rw [mul_pow, hneg, neg_mul, ← mul_pow, mul_inv_cancel₀ hjne, one_pow]
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  -- Relate N p to invCount σ
  have hN_eq : N p = invCount σ := by
    rw [N_eq_Icc_card hp hp2]
    unfold invCount
    apply Finset.card_bij (fun x hx =>
      (⟨x.1 - 1, by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx; omega⟩,
       ⟨x.2 - 1, by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx; omega⟩))
    · intro ⟨a, b⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      have ha1 : a - 1 + 1 = a := by omega
      have hb1 : b - 1 + 1 = b := by omega
      have hba : (σ ⟨b - 1, by omega⟩).1 = R (b ^ 2) p - 1 := by
        simp [σ, σ_fun, hb1]
      have haa : (σ ⟨a - 1, by omega⟩).1 = R (a ^ 2) p - 1 := by
        simp [σ, σ_fun, ha1]
      have hpos_b : 1 ≤ R (b ^ 2) p := by simpa [hb1] using (hσ_bound ⟨b - 1, by omega⟩).1
      have hpos_a : 1 ≤ R (a ^ 2) p := by simpa [ha1] using (hσ_bound ⟨a - 1, by omega⟩).1
      exact ⟨Fin.mk_lt_mk.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro ⟨i, j⟩ hij
      simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hij
      refine ⟨(i.1 + 1, j.1 + 1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hlt : (σ j).1 < (σ i).1 := hij.2
        have hpos_i := (hσ_bound i).1
        have hpos_j := (hσ_bound j).1
        dsimp [σ, σ_fun] at hlt
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega⟩
      · ext <;> simp
  -- 2. Doubling permutation D on Fin m
  have hmod2 : ∀ k < m, (2 * k) % m = if k ≤ t then 2 * k else 2 * k - m := by
    intro k hk
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  let D_fun : Fin m → Fin m := fun k => ⟨(2 * k.1) % m, Nat.mod_lt _ hm_pos⟩
  have hD_inj : Function.Injective D_fun := by
    intro a b hab
    have hval : (2 * a.1) % m = (2 * b.1) % m := congrArg Fin.val hab
    rw [hmod2 a.1 a.2, hmod2 b.1 b.2] at hval
    split_ifs at hval <;> exact Fin.ext (by omega)
  let D : Equiv.Perm (Fin m) := Equiv.ofBijective D_fun (Finite.injective_iff_bijective.mp hD_inj)
  -- 3. Primitive root g and conjugacy φ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = 2 * m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
    omega
  have hgm : ((g : ZMod p) ^ m) = -1 := by
    have hsq : ((g : ZMod p) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm m 2]
      have : g ^ (2 * m) = 1 := hord ▸ pow_orderOf_eq_one g
      simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) this
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · exfalso
      have hgm1 : g ^ m = 1 := Units.ext (by simpa using h1)
      have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hgm1
      rw [hord] at hdvd
      exact absurd (Nat.le_of_dvd hm_pos hdvd) (by omega)
    · exact hneg
  have hφ_bound : ∀ k : Fin m, 1 ≤ Rz ((g : ZMod p) ^ k.1) ∧ Rz ((g : ZMod p) ^ k.1) ≤ m := by
    intro k
    exact Rz_pos_and_le hodd (pow_ne_zero k.1 g.ne_zero)
  let φ_fun : Fin m → Fin m := fun k => ⟨Rz ((g : ZMod p) ^ k.1) - 1, by
    have := (hφ_bound k).1; have := (hφ_bound k).2; omega⟩
  have hφ_inj : Function.Injective φ_fun := by
    intro i j hij
    wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    have heq : Rz ((g : ZMod p) ^ i.1) = Rz ((g : ZMod p) ^ j.1) := by
      have h1 := (hφ_bound i).1
      have h2 := (hφ_bound j).1
      have hval : (φ_fun i).1 = (φ_fun j).1 := congrArg Fin.val hij
      dsimp [φ_fun] at hval
      omega
    rw [Rz_eq_iff] at heq
    have hsq : (g ^ i.1) ^ 2 = (g ^ j.1) ^ 2 := by
      apply Units.ext
      push_cast
      rcases heq with h | h
      · rw [h]
      · rw [h, neg_sq]
    have hpow : g ^ (2 * i.1) = g ^ (2 * j.1) := by
      simpa [← pow_mul, mul_comm] using hsq
    have hdiff : g ^ (2 * (j.1 - i.1)) = 1 := by
      have hadd : 2 * i.1 + 2 * (j.1 - i.1) = 2 * j.1 := by omega
      have hmul : g ^ (2 * i.1) * g ^ (2 * (j.1 - i.1)) = g ^ (2 * i.1) * 1 := by
        rw [← pow_add, hadd, hpow, mul_one]
      exact mul_left_cancel hmul
    have hdvd : 2 * m ∣ 2 * (j.1 - i.1) := hord ▸ orderOf_dvd_of_pow_eq_one hdiff
    rcases Nat.eq_zero_or_pos (j.1 - i.1) with h0 | hpos
    · exact Fin.ext (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  let φ : Equiv.Perm (Fin m) := Equiv.ofBijective φ_fun (Finite.injective_iff_bijective.mp hφ_inj)
  -- Conjugacy: σ = φ * D * φ⁻¹
  have hconj_app : ∀ k : Fin m, σ (φ k) = φ (D k) := by
    intro k
    apply Fin.ext
    have h1 : (φ k).1 + 1 = Rz ((g : ZMod p) ^ k.1) := by
      have := (hφ_bound k).1; dsimp [φ, φ_fun]; omega
    have hL : (σ (φ k)).1 = Rz ((g : ZMod p) ^ (2 * k.1)) - 1 := by
      dsimp [σ, σ_fun]
      rw [h1, R_eq_Rz, Nat.cast_pow, Rz_cast_sq, ← pow_mul, mul_comm]
    have hR : (φ (D k)).1 = Rz ((g : ZMod p) ^ ((2 * k.1) % m)) - 1 := rfl
    rw [hL, hR]
    congr 1
    have hdiv : 2 * k.1 = m * ((2 * k.1) / m) + (2 * k.1) % m := (Nat.div_add_mod _ _).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, hgm, Rz_neg_one_pow_mul]
  have hconj : σ = φ * D * φ⁻¹ := by
    apply Equiv.ext
    intro k
    have := hconj_app (φ⁻¹ k)
    simpa [Equiv.Perm.mul_apply] using this
  -- 4. Compute invCount D = t * (t + 1) / 2
  have hinvD : invCount D = t * (t + 1) / 2 := by
    rw [← sum_range_succ_eq t]
    have hcard_sigma : (Finset.sigma (Finset.range t) (fun b => Finset.range (b + 1))).card =
        ∑ b ∈ Finset.range t, (b + 1) := by
      rw [Finset.card_sigma]
      simp
    rw [← hcard_sigma]
    unfold invCount
    apply Finset.card_bij (fun x _ => ⟨2 * t - x.2.1, t - x.1.1⟩)
    · intro ⟨i, j⟩ hij
      simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hij
      simp only [Finset.mem_sigma, Finset.mem_range]
      have hlt : (2 * j.1) % m < (2 * i.1) % m := hij.2
      rw [hmod2 j.1 j.2, hmod2 i.1 i.2] at hlt
      have hij_lt : i.1 < j.1 := hij.1
      have hi_lt := i.2; have hj_lt := j.2
      split_ifs at hlt <;> omega
    · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
      simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
      have hlt1 : (2 * j1.1) % m < (2 * i1.1) % m := h1.2
      have hlt2 : (2 * j2.1) % m < (2 * i2.1) % m := h2.2
      rw [hmod2 j1.1 j1.2, hmod2 i1.1 i1.2] at hlt1
      rw [hmod2 j2.1 j2.2, hmod2 i2.1 i2.2] at hlt2
      have hi1j1 : i1.1 < j1.1 := h1.1
      have hi2j2 : i2.1 < j2.1 := h2.1
      have hi1_lt : i1.1 < m := i1.2
      have hj1_lt : j1.1 < m := j1.2
      have hi2_lt : i2.1 < m := i2.2
      have hj2_lt : j2.1 < m := j2.2
      have heq1 : 2 * t - j1.1 = 2 * t - j2.1 := congrArg Sigma.fst heq
      have heq2 : t - i1.1 = t - i2.1 := congrArg Sigma.snd heq
      split_ifs at hlt1 hlt2 <;>
        exact Prod.ext (Fin.ext (show i1.1 = i2.1 by omega)) (Fin.ext (show j1.1 = j2.1 by omega))
    · intro ⟨b, a⟩ hab
      simp only [Finset.mem_sigma, Finset.mem_range] at hab
      refine ⟨(⟨t - a, by omega⟩, ⟨2 * t - b, by omega⟩), ?_, ?_⟩
      · simp only [upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨Fin.mk_lt_mk.mpr (by omega), ?_⟩
        change (2 * (2 * t - b)) % m < (2 * (t - a)) % m
        rw [hmod2 (2 * t - b) (by omega), hmod2 (t - a) (by omega)]
        split_ifs <;> omega
      · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
  -- 5. Conclude mod 2
  rw [hN_eq, hconj, invCount_conj_mod_two, hinvD]
  set q := t / 4
  have ht_mod : t = 4 * q + t % 4 := (Nat.div_add_mod t 4).symm
  rcases (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega) with h | h | h | h
  · have ht_eq : t = 4 * q := by omega
    have hprod : t * (t + 1) = 2 * (2 * q * (4 * q + 1)) := by rw [ht_eq]; ring
    rw [hprod, Nat.mul_div_cancel_left _ (by norm_num)]
    have : 2 * q * (4 * q + 1) = 2 * (q * (4 * q + 1)) := by ring
    omega
  · have ht_eq : t = 4 * q + 1 := by omega
    have hprod : t * (t + 1) = 2 * ((4 * q + 1) * (2 * q + 1)) := by rw [ht_eq]; ring
    rw [hprod, Nat.mul_div_cancel_left _ (by norm_num)]
    have : (4 * q + 1) * (2 * q + 1) = 2 * (4 * q ^ 2 + 3 * q) + 1 := by ring
    omega
  · have ht_eq : t = 4 * q + 2 := by omega
    have hprod : t * (t + 1) = 2 * ((2 * q + 1) * (4 * q + 3)) := by rw [ht_eq]; ring
    rw [hprod, Nat.mul_div_cancel_left _ (by norm_num)]
    have : (2 * q + 1) * (4 * q + 3) = 2 * (4 * q ^ 2 + 5 * q + 1) + 1 := by ring
    omega
  · have ht_eq : t = 4 * q + 3 := by omega
    have hprod : t * (t + 1) = 2 * ((4 * q + 3) * (2 * q + 2)) := by rw [ht_eq]; ring
    rw [hprod, Nat.mul_div_cancel_left _ (by norm_num)]
    have : (4 * q + 3) * (2 * q + 2) = 2 * ((4 * q + 3) * (q + 1)) := by ring
    omega


end FoldedSquareSign_a319903_Proof

open Finset Equiv Function

namespace A319903Excess

def R (k p : ℕ) : ℕ := min (k % p) (p - k % p)

theorem rep_le (a p : ℕ) (hp : p % 2 = 1) : R a p ≤ (p - 1) / 2 := by
  unfold R
  have hm := Nat.mod_lt a (show 0 < p by omega)
  omega

theorem rep_sign (a p : ℕ) [Fact p.Prime] :
    (R a p : ZMod p) = (a : ZMod p) ∨ (R a p : ZMod p) = -(a : ZMod p) := by
  have hm : ((a % p : ℕ) : ZMod p) = a := (ZMod.natCast_mod a p)
  unfold R
  by_cases h : a % p ≤ p - a % p
  · exact Or.inl (by rw [min_eq_left h, hm])
  · right
    rw [min_eq_right (by omega : p - a % p ≤ a % p),
      Nat.cast_sub ((Nat.mod_lt a (Fact.out : p.Prime).pos).le), ZMod.natCast_self, hm, zero_sub]

theorem reps_unique {p a b : ℕ} (hp : 0 < p)
    (ha : a ≤ (p - 1) / 2) (hb : b ≤ (p - 1) / 2)
    (h : (a : ZMod p) = b ∨ (a : ZMod p) = -(b : ZMod p)) : a = b := by
  rcases h with h | h
  · simpa [ZMod.val_natCast_of_lt (show a < p by omega),
      ZMod.val_natCast_of_lt (show b < p by omega)] using congrArg ZMod.val h
  · have hz : ((a + b : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    by_contra hne
    have hsum : 0 < a + b := by omega
    have := Nat.le_of_dvd hsum hd
    omega

theorem rep_pos {p a : ℕ} [Fact p.Prime] (h : (a : ZMod p) ≠ 0) : 0 < R a p := by
  by_contra! hn
  have hz : R a p = 0 := by omega
  rcases rep_sign a p with h' | h'
  · exact h (by simpa [hz] using h'.symm)
  · exact h (by simpa [hz] using h'.symm)

theorem fin_cast_ne_zero {p : ℕ} (hp : 0 < p) (i : Fin ((p - 1) / 2)) :
    ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have := Nat.le_of_dvd (Nat.succ_pos i.val) hd
  omega

theorem odd_of_fin {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) : p % 2 = 1 := by
  have hi := i.isLt
  rcases (Fact.out : p.Prime).eq_two_or_odd with he | ho
  · omega
  · exact ho

def squareRep {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    Fin ((p - 1) / 2) :=
  ⟨R ((i.val + 1) ^ 2) p - 1, by
    have hpos := rep_pos (a := (i.val + 1) ^ 2) (p := p)
      (by rw [Nat.cast_pow]; exact pow_ne_zero _ (fin_cast_ne_zero (Fact.out : p.Prime).pos i))
    have hle := rep_le ((i.val + 1) ^ 2) p (odd_of_fin i)
    omega⟩

theorem succ_squareRep {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    (squareRep i).val + 1 = R ((i.val + 1) ^ 2) p := by
  have hpos := rep_pos (a := (i.val + 1) ^ 2) (p := p)
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ (fin_cast_ne_zero (Fact.out : p.Prime).pos i))
  change _ - 1 + 1 = _
  omega

theorem squareRep_injective {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    Injective (squareRep (p := p)) := by
  intro i j hij
  have hrep : R ((i.val + 1) ^ 2) p = R ((j.val + 1) ^ 2) p := by
    rw [← succ_squareRep i, ← succ_squareRep j, hij]
  have hsign :
      ((i.val + 1 : ℕ) : ZMod p) ^ 2 = ((j.val + 1 : ℕ) : ZMod p) ^ 2 ∨
      ((i.val + 1 : ℕ) : ZMod p) ^ 2 = -(((j.val + 1 : ℕ) : ZMod p) ^ 2) := by
    rcases rep_sign ((i.val + 1) ^ 2) p with h | h <;>
      rcases rep_sign ((j.val + 1) ^ 2) p with k | k <;>
      rw [hrep] at h <;>
      simp only [Nat.cast_pow] at h k <;>
      first | exact Or.inl (h.symm.trans k) | exact Or.inr (h.symm.trans k)
            | exact Or.inl (neg_injective (h.symm.trans k))
            | exact Or.inr (neg_eq_iff_eq_neg.mp (h.symm.trans k))
  have hrep' : i.val + 1 = j.val + 1 := by
    apply reps_unique (Fact.out : p.Prime).pos (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt j.isLt)
    rcases hsign with h | h
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp h
    · exfalso
      apply (ZMod.exists_sq_eq_neg_one_iff.not.mpr (not_not.mpr hp))
      have hj := fin_cast_ne_zero (Fact.out : p.Prime).pos j
      refine ⟨((i.val + 1 : ℕ) : ZMod p) / ((j.val + 1 : ℕ) : ZMod p), ?_⟩
      rw [← pow_two, div_pow, h, neg_div, div_self (pow_ne_zero _ hj)]
  exact Fin.ext (Nat.succ.inj hrep')

theorem rep_square_square {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    (squareRep (squareRep i)).val + 1 = R ((i.val + 1) ^ 4) p := by
  rw [succ_squareRep, succ_squareRep]
  apply reps_unique (Fact.out : p.Prime).pos (rep_le _ _ (odd_of_fin i)) (rep_le _ _ (odd_of_fin i))
  have h := rep_sign (R ((i.val + 1) ^ 2) p ^ 2) p
  have k := rep_sign ((i.val + 1) ^ 4) p
  have hk : ((R ((i.val + 1) ^ 2) p ^ 2 : ℕ) : ZMod p) =
      ((((i.val + 1) ^ 4 : ℕ)) : ZMod p) := by
    rw [Nat.cast_pow]
    rcases rep_sign ((i.val + 1) ^ 2) p with u | u <;>
      rw [u, Nat.cast_pow, Nat.cast_pow] <;> ring
  rw [hk] at h
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl (h.trans k.symm)
  · exact Or.inr (h.trans (by simpa using congrArg Neg.neg k.symm))
  · exact Or.inr (h.trans (congrArg Neg.neg k.symm))
  · exact Or.inl (h.trans k.symm)

def invPairs (I : Finset ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (I ×ˢ I).filter (fun xy => xy.1 < xy.2 ∧ f xy.2 < f xy.1)


theorem same_rep_iff {p a b : ℕ} [Fact p.Prime] (hp : p % 2 = 1) :
    R a p = R b p ↔ (a : ZMod p) = b ∨ (a : ZMod p) = -(b : ZMod p) := by
  have ha := rep_sign a p
  have hb := rep_sign b p
  constructor
  · intro h
    rw [h] at ha
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (ha.symm.trans hb)
    · exact Or.inr (ha.symm.trans hb)
    · exact Or.inr (neg_eq_iff_eq_neg.mp (ha.symm.trans hb))
    · exact Or.inl (neg_injective (ha.symm.trans hb))
  · intro h
    refine reps_unique (Fact.out : p.Prime).pos (rep_le a p hp) (rep_le b p hp) ?_
    rcases h with h | h <;> rw [h] at ha <;>
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      (try simp only [neg_neg] at ha) <;>
      first | exact Or.inl (ha.trans hb.symm) | exact Or.inr (ha.trans (congrArg Neg.neg hb.symm))
            | exact Or.inr (ha.trans (by simpa using congrArg Neg.neg hb.symm))

def indices (p : ℕ) : Finset ℕ := Finset.Icc 1 ((p - 1) / 2)

def squared (p x : ℕ) : ℕ := R (x ^ 2) p


theorem cast_ne_zero_of_mem {p x : ℕ} (hx : x ∈ indices p) : (x : ZMod p) ≠ 0 := by
  intro hz
  simp only [indices, Finset.mem_Icc] at hx
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have := Nat.le_of_dvd (show 0 < x by omega) hd
  omega

def labelInv {m : ℕ} (L : Fin m → ℕ) : Finset (Σ _ : Fin m, Fin m) :=
  (Equiv.Perm.finPairsLT m).filter (fun a => L a.1 < L a.2)

def labelSign {m : ℕ} (L : Fin m → ℕ) : ℤˣ :=
  ∏ a ∈ Equiv.Perm.finPairsLT m, if L a.1 < L a.2 then -1 else 1

theorem labelSign_pow {m : ℕ} (L : Fin m → ℕ) :
    labelSign L = (-1 : ℤˣ) ^ (labelInv L).card := by
  simp [labelSign, labelInv, Finset.prod_ite]

theorem labelSign_perm {m : ℕ} {L : Fin m → ℕ} (hL : Injective L) (e : Equiv.Perm (Fin m)) :
    labelSign (fun x => L (e x)) = labelSign L * Equiv.Perm.signAux e := by
  let s := Equiv.Perm.finPairsLT m
  calc
    (∏ a ∈ s, if L (e a.1) < L (e a.2) then (-1 : ℤˣ) else 1) =
        ∏ a ∈ s, (if L (Equiv.Perm.signBijAux e a).1 < L (Equiv.Perm.signBijAux e a).2 then -1 else 1) *
          (if e a.1 ≤ e a.2 then -1 else 1) := by
      apply Finset.prod_congr rfl
      rintro ⟨a, b⟩ hab
      have hab' := Equiv.Perm.mem_finPairsLT.mp hab
      have hne := e.injective.ne hab'.ne
      have hLne := hL.ne hne
      by_cases he : e b < e a
      · simp [Equiv.Perm.signBijAux, he, he.not_ge]
      · have h' : e a < e b := lt_of_le_of_ne (le_of_not_gt he) hne.symm
        rcases lt_or_gt_of_ne hLne with ht | ht <;>
          simp [Equiv.Perm.signBijAux, he, h'.le, ht, ht.not_gt]
    _ = labelSign L * Equiv.Perm.signAux e := by
      rw [Finset.prod_mul_distrib]
      congr 1
      unfold labelSign
      exact Finset.prod_nbij (Equiv.Perm.signBijAux e) Equiv.Perm.signBijAux_mem
        Equiv.Perm.signBijAux_injOn Equiv.Perm.signBijAux_surj (fun _ _ => rfl)

theorem labelInv_indices {p : ℕ} (L : ℕ → ℕ) :
    (labelInv (fun i : Fin ((p - 1) / 2) => L (i.val + 1))).card = (invPairs (indices p) L).card := by
  let m := (p - 1) / 2
  refine Finset.card_nbij (fun a : Σ _ : Fin m, Fin m => (a.2.val + 1, a.1.val + 1)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    have h' : j < i ∧ L (i.val + 1) < L (j.val + 1) := by
      simpa [labelInv, Equiv.Perm.mem_finPairsLT] using h
    simp only [Finset.mem_coe, invPairs, indices, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, Nat.succ_le_of_lt j.isLt⟩, ⟨by omega, Nat.succ_le_of_lt i.isLt⟩⟩,
      Nat.succ_lt_succ h'.1, h'.2⟩
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    exact Sigma.ext (Fin.ext (by simpa using congrArg Prod.snd h))
      (heq_of_eq (Fin.ext (by simpa using congrArg Prod.fst h)))
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_coe, invPairs, indices, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
    obtain ⟨⟨⟨hi, hi'⟩, ⟨hj, hj'⟩⟩, hij, hr⟩ := h
    let i' : Fin m := ⟨i - 1, by dsimp [m]; omega⟩
    let j' : Fin m := ⟨j - 1, by dsimp [m]; omega⟩
    have hi'' : i'.val + 1 = i := by dsimp [i']; omega
    have hj'' : j'.val + 1 = j := by dsimp [j']; omega
    refine ⟨⟨j', i'⟩, ?_, Prod.ext hi'' hj''⟩
    simp only [Finset.mem_coe, labelInv, Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
    exact ⟨by change i'.val < j'.val; omega, by simpa only [hi'', hj''] using hr⟩

def chi (p x : ℕ) : ℤ := jacobiSym (x : ℤ) p

theorem chi_field {p x : ℕ} [Fact p.Prime] :
    chi p x = quadraticChar (ZMod p) (x : ZMod p) := by
  simp [chi, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]

theorem chi_neg_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    quadraticChar (ZMod p) (-1) = -1 :=
  (quadraticChar_neg_one_iff_not_isSquare).mpr (fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) hp)

def unfoldValue (p x : ℕ) : ℕ := if chi p x = -1 then p - x else x

theorem unfold_inv_iff {p a b : ℕ} (ha : a ∈ indices p) (hb : b ∈ indices p)
    (hab : a < b) : unfoldValue p b < unfoldValue p a ↔ chi p a = -1 := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  unfold unfoldValue
  split_ifs <;> omega

theorem unfold_injective {p : ℕ} : Set.InjOn (unfoldValue p) (indices p : Set ℕ) := by
  intro a ha b hb h
  have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
  unfold unfoldValue at h
  split_ifs at h <;> omega


def evenNonresidues (p : ℕ) : Finset ℕ :=
  (indices p).filter (fun x => x % 2 = 0 ∧ chi p x = -1)

theorem unfolded_count {p : ℕ} (hp : p % 4 = 3) :
    (invPairs (indices p) (unfoldValue p)).card % 2 = (evenNonresidues p).card % 2 := by
  let I := indices p
  let N := I.filter fun x => chi p x = -1
  let P := invPairs I (unfoldValue p)
  have hsem (x y : ℕ) : (x, y) ∈ P ↔ x ∈ N ∧ y ∈ I ∧ x < y := by
    simp only [P, invPairs, N, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy, hv⟩
      exact ⟨⟨hx, (unfold_inv_iff hx hy hxy).mp hv⟩, hy, hxy⟩
    · rintro ⟨⟨hx, hn⟩, hy, hxy⟩
      exact ⟨⟨hx, hy⟩, hxy, (unfold_inv_iff hx hy hxy).mpr hn⟩
  have hmaps : ∀ xy ∈ P, xy.1 ∈ N := by
    rintro ⟨x, y⟩ h
    exact ((hsem x y).mp h).1
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber (x : ℕ) (hx : x ∈ N) : (P.filter (fun xy => xy.1 = x)).card = (p - 1) / 2 - x := by
    have hx' := Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ hx)
    rw [← show (Finset.Ioc x ((p - 1) / 2)).card = (p - 1) / 2 - x by simp]
    apply Finset.card_nbij' Prod.snd (fun y => (x, y))
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_coe, Finset.mem_filter, hsem, Finset.mem_Ioc] at hab ⊢
      obtain ⟨⟨_, hb, hlt⟩, rfl⟩ := hab
      exact ⟨hlt, (Finset.mem_Icc.mp hb).2⟩
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, hsem, Finset.mem_Ioc] at hy ⊢
      exact ⟨⟨hx, Finset.mem_Icc.mpr ⟨by omega, hy.2⟩, hy.1⟩, True.intro⟩
    · rintro ⟨a, b⟩ h
      exact Prod.ext (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2.symm rfl
    · intro y _; rfl
  change P.card % 2 = _
  rw [show P.card = (∑ x ∈ N, ((p - 1) / 2 - x)) from hsum.trans (Finset.sum_congr rfl hfiber)]
  rw [Finset.sum_nat_mod]
  have hs : (∑ x ∈ N, (((p - 1) / 2 - x) % 2)) = (evenNonresidues p).card := by
    have he : evenNonresidues p = N.filter (fun x => x % 2 = 0) := by
      ext x
      simp only [evenNonresidues, N, I, Finset.mem_filter]
      tauto
    calc
      _ = ∑ x ∈ N, (if x % 2 = 0 then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' := Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ hx)
        split_ifs <;> omega
      _ = _ := by rw [he, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]; simp
  rw [hs]

def low (p : ℕ) : Finset ℕ := Icc 1 (((p - 1) / 2) / 2)

def high (p : ℕ) : Finset ℕ := Ioc (((p - 1) / 2) / 2) ((p - 1) / 2)

def evens (p : ℕ) : Finset ℕ := (indices p).filter (fun x => x % 2 = 0)

def odds (p : ℕ) : Finset ℕ := (indices p).filter (fun x => x % 2 ≠ 0)

theorem double_maps (p : ℕ) : Set.BijOn (fun x : ℕ => 2 * x)
    (low p : Set ℕ) (evens p : Set ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, low, evens, indices, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    omega
  · intro x _ y _ h
    change 2 * x = 2 * y at h
    omega
  · intro x hx
    simp only [Finset.mem_coe, evens, indices, Finset.mem_filter, Finset.mem_Icc] at hx
    refine ⟨x / 2, ?_, by change 2 * (x / 2) = x; omega⟩
    simp only [Finset.mem_coe, low, Finset.mem_Icc]
    omega

theorem reflect_double_maps {p : ℕ} (hp : p % 4 = 3) :
    Set.BijOn (fun x : ℕ => p - 2 * x) (high p : Set ℕ) (odds p : Set ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, high, odds, indices, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx ⊢
    omega
  · intro x hx y hy he
    change p - 2 * x = p - 2 * y at he
    simp only [Finset.mem_coe, high, Finset.mem_Ioc] at hx hy
    omega
  · intro x hx
    simp only [Finset.mem_coe, odds, indices, Finset.mem_filter, Finset.mem_Icc] at hx
    refine ⟨(p - x) / 2, ?_, by change p - 2 * ((p - x) / 2) = x; omega⟩
    simp only [Finset.mem_coe, high, Finset.mem_Ioc]
    omega

theorem sum_chi_evens {p : ℕ} [Fact p.Prime] :
    ∑ x ∈ evens p, chi p x = chi p 2 * ∑ x ∈ low p, chi p x := by
  rw [Finset.mul_sum]
  symm
  have hb := double_maps p
  apply Finset.sum_nbij (fun x => 2 * x) hb.mapsTo hb.injOn hb.surjOn
  intro x hx
  simp [chi_field, Nat.cast_mul, map_mul]

theorem sum_chi_odds {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ x ∈ odds p, chi p x = -(chi p 2 * ∑ x ∈ high p, chi p x) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  symm
  have hb := reflect_double_maps hp
  apply Finset.sum_nbij (fun x => p - 2 * x) hb.mapsTo hb.injOn hb.surjOn
  intro x hx
  have hx' := Finset.mem_Ioc.mp hx
  simp only [chi_field, Nat.cast_sub (show 2 * x ≤ p by omega), Nat.cast_mul, ZMod.natCast_self, zero_sub]
  conv_rhs => rw [← neg_one_mul, map_mul, chi_neg_one hp, map_mul, neg_one_mul]

theorem sum_half_partition (p : ℕ) :
    (∑ x ∈ indices p, chi p x) = (∑ x ∈ low p, chi p x) + (∑ x ∈ high p, chi p x) := by
  have hsplit : low p ∪ high p = indices p := by
    ext x
    simp only [Finset.mem_union, low, high, indices, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (low p) (high p) := by
    rw [Finset.disjoint_left]
    simp only [low, high, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hsplit, Finset.sum_union hdisj]

theorem excess_relation {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (∑ x ∈ low p, chi p x) + (∑ x ∈ high p, chi p x) =
      chi p 2 * (∑ x ∈ low p, chi p x) - chi p 2 * (∑ x ∈ high p, chi p x) := by
  rw [← sum_half_partition]
  have hh := Finset.sum_filter_add_sum_filter_not (s := indices p) (fun x : ℕ => x % 2 = 0) (chi p)
  change (∑ x ∈ evens p, chi p x) + (∑ x ∈ odds p, chi p x) = _ at hh
  rw [← hh, sum_chi_evens, sum_chi_odds hp, sub_eq_add_neg]

theorem nonresidue_count {p : ℕ} [Fact p.Prime] :
    2 * ((evenNonresidues p).card : ℤ) =
      (((p - 1) / 2 / 2 : ℕ) : ℤ) - chi p 2 * (∑ x ∈ low p, chi p x) := by
  have hsum : (∑ x ∈ evens p, chi p x) = ((evens p).card : ℤ) - 2 * ((evenNonresidues p).card : ℤ) := by
    have hsign (x : ℕ) (hx : x ∈ evens p) :
        chi p x = 1 - 2 * (if chi p x = -1 then 1 else 0) := by
      have hx' : x ∈ indices p := Finset.mem_of_mem_filter _ hx
      have hz := cast_ne_zero_of_mem hx'
      have hc := quadraticChar_dichotomy hz
      rw [← chi_field] at hc
      rcases hc with h | h <;> norm_num [h]
    rw [Finset.sum_congr rfl hsign, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have he : (evens p).filter (fun x => chi p x = -1) = evenNonresidues p := by
      ext x
      simp [evens, evenNonresidues, and_assoc]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const, he]
    simp
  have hb := double_maps p
  have hcard := Finset.card_nbij _ hb.mapsTo hb.injOn hb.surjOn
  change (low p).card = (evens p).card at hcard
  rw [show (low p).card = (p - 1) / 2 / 2 by simp [low, Nat.card_Icc]] at hcard
  rw [sum_chi_evens, ← hcard] at hsum
  omega

theorem chi_two_cases {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (p % 8 = 3 → chi p 2 = -1) ∧ (p % 8 = 7 → chi p 2 = 1) := by
  have hp2 : p ≠ 2 := by omega
  rw [chi_field]
  have hcast : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := (Fact.out : p.Prime).two_le
    omega
  change (_ → quadraticChar (ZMod p) (2 : ZMod p) = _) ∧ _
  constructor
  · intro h
    apply (quadraticChar_neg_one_iff_not_isSquare).mpr
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  · intro h
    apply (quadraticChar_one_iff_isSquare hcast).mpr
    exact (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h)


end A319903Excess
namespace A319903Bridge
open Finset Equiv Function A319903Excess
open OMA.S_oeis_a319903 (N N')
theorem raw_eighth_unfold {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) {x : ℕ}
    (hx : x ∈ indices p) : (x^8 % p) = unfoldValue p ((R (x^8) p)) := by
  have hpp := (Fact.out : p.Prime).pos
  have ho : p % 2 = 1 := by omega
  let a := (R (x^8) p)
  let u := (x : ZMod p) ^ 8
  have hu : u ≠ 0 := pow_ne_zero _ (cast_ne_zero_of_mem hx)
  have hs : IsSquare u := by
    refine ⟨(x : ZMod p) ^ 4, ?_⟩
    change (x : ZMod p) ^ 8 = (x : ZMod p) ^ 4 * (x : ZMod p) ^ 4
    ring
  have hc : quadraticChar (ZMod p) u = 1 := (quadraticChar_one_iff_isSquare hu).mpr hs
  have hle := rep_le (x ^ 8) p ho
  change a ≤ (p - 1) / 2 at hle
  have hval : u.val = (x^8 % p) := by
    change ((x : ZMod p) ^ 8).val = _
    rw [← Nat.cast_pow, ZMod.val_natCast]
  have hsign := rep_sign (x ^ 8) p
  simp only [Nat.cast_pow] at hsign
  change (a : ZMod p) = u ∨ (a : ZMod p) = -u at hsign
  rcases hsign with h | h
  · have hchi : chi p a ≠ -1 := by rw [chi_field, h, hc]; norm_num
    rw [← hval, unfoldValue, if_neg hchi, ← h, ZMod.val_natCast_of_lt (by omega)]
  · have hchi : chi p a = -1 := by
      rw [chi_field, h, ← neg_one_mul, map_mul, chi_neg_one hp, hc, mul_one]
    have hcast : ((p - a : ℕ) : ZMod p) = u := by
      rw [Nat.cast_sub (show a ≤ p by omega), ZMod.natCast_self, zero_sub, h, neg_neg]
    have hap : a ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at h
      exact hu (by simpa using h.symm)
    rw [← hval, unfoldValue, if_pos hchi, ← hcast, ZMod.val_natCast_of_lt (by omega)]

private theorem units_sign_mod {a b : ℕ} (h : (-1:ℤˣ)^a=(-1:ℤˣ)^b) : a%2=b%2 := by
  rw [Int.units_pow_eq_pow_mod_two (-1) a,Int.units_pow_eq_pow_mod_two (-1) b] at h
  rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;>
    rcases (show b%2=0 ∨ b%2=1 by omega) with hb|hb <;> first | omega | norm_num [ha,hb] at h

private theorem squares_parity {p : ℕ} (pp : p.Prime) (h4 : p%4=3) :
    (invPairs (indices p) (squared p)).card % 2 = (p+1)/8%2 := by
  have eq : (invPairs (indices p) (squared p)).card = FoldedSquareSign_a319903.N p := by
    unfold FoldedSquareSign_a319903.N invPairs
    congr 1
    ext ⟨a,b⟩
    simp only [Finset.mem_filter,Finset.mem_product,indices,Finset.mem_Icc,Finset.mem_Ioo]
    change _ ∧ a<b ∧ R (b^2) p < R (a^2) p ↔ _ ∧ a<b ∧ 2*b<p ∧ R (b^2) p < R (a^2) p
    omega
  rw [eq]
  exact FoldedSquareSign_a319903_Proof.case_mod_four_eq_three pp h4

/-- On absolute residues modulo a prime congruent to three modulo four,
squaring is a permutation. Iterating it three times has its original sign.
Returning to ordinary residues composes with the quadratic-residue lift. -/
theorem odd_comparison {p : ℕ} (pp : p.Prime) (h4 : p%4=3) :
    N' p%2=(p+1)/8%2 ∧
    N p%2=((invPairs (indices p) (unfoldValue p)).card + (p+1)/8)%2 := by
  let : Fact p.Prime := ⟨pp⟩
  let m := (p - 1) / 2
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective squareRep
    (Finite.injective_iff_bijective.mp (squareRep_injective h4))
  let J (i : Fin m) := i.val+1
  let U (i : Fin m) := unfoldValue p (i.val+1)
  have hmem (i : Fin m) : i.val+1 ∈ indices p :=
    mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt i.isLt⟩
  have injJ : Injective J := fun _ _ h => Fin.ext (Nat.succ.inj h)
  have injU : Injective U := by
    intro i j h
    exact Fin.ext (Nat.succ.inj (unfold_injective (Finset.mem_coe.mpr (hmem i))
      (Finset.mem_coe.mpr (hmem j)) h))
  have jSign : labelSign J=1 := by
    unfold labelSign
    apply prod_eq_one
    intro a ha
    exact if_neg (by have h := Equiv.Perm.mem_finPairsLT.mp ha;
                     change a.1.val+1 < a.2.val+1 → False; change a.2.val<a.1.val at h; omega)
  have cube (i : Fin m) : J ((e*e*e) i) = R ((i.val+1)^8) p := by
    change (squareRep (squareRep (squareRep i))).val+1=_
    rw [succ_squareRep, rep_square_square]
    apply (same_rep_iff (by omega : p%2=1)).mpr
    left
    rw [Nat.cast_pow]
    rcases rep_sign ((i.val+1)^4) p with h|h <;> rw [h] <;> push_cast <;> ring
  have sign3 : Equiv.Perm.signAux (e*e*e) = Equiv.Perm.signAux e := by
    rw [Equiv.Perm.signAux_mul, Equiv.Perm.signAux_mul, Int.units_mul_self, one_mul]
  have h1 := labelSign_perm injJ e
  have h3 := labelSign_perm injJ (e*e*e)
  have hu := labelSign_perm injU (e*e*e)
  rw [jSign,one_mul] at h1
  rw [jSign,one_mul,sign3,←h1] at h3
  rw [sign3,←h1] at hu
  have eJ : (fun i => J (e i)) = (fun i : Fin m => squared p (i.val+1)) :=
    funext succ_squareRep
  have eU : (fun i => U ((e*e*e) i)) = (fun i : Fin m => (i.val+1)^8%p) := by
    funext i
    change unfoldValue p (J ((e*e*e) i)) = _
    rw [cube,←raw_eighth_unfold h4 (hmem i)]
  rw [funext cube,eJ,labelSign_pow,labelSign_pow,labelInv_indices (fun x => R (x^8) p),
    labelInv_indices] at h3
  rw [eU,eJ,labelSign_pow,labelSign_pow,labelSign_pow,labelInv_indices (fun x => x^8%p),
    labelInv_indices (unfoldValue p),labelInv_indices,←pow_add] at hu
  have hfold : N' p%2=(invPairs (indices p) (squared p)).card%2 := units_sign_mod h3
  have hraw : N p%2=((invPairs (indices p) (unfoldValue p)).card +
      (invPairs (indices p) (squared p)).card)%2 := units_sign_mod hu
  have known := squares_parity pp h4
  exact ⟨hfold.trans known,by omega⟩

/-- The elementary quadratic-excess form of the ordinary parity result. -/
theorem odd_excess {p : ℕ} (pp : p.Prime) (h4 : p%4=3) :
    (N' p%2=(p+1)/8%2) ∧ (p%8=3 → N p%2=0) ∧
    (p%8=7 → (2*(N p:ℤ) - ((∑ x ∈ Icc 1 ((p-1)/2), jacobiSym (x:ℤ) p) + 1))%4=0) := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨hf,hr⟩ := odd_comparison pp h4
  have hu := unfolded_count h4
  have hc := nonresidue_count (p:=p)
  have he := excess_relation h4
  refine ⟨hf,?_,?_⟩
  · intro h3
    have ht := (chi_two_cases h4).1 h3
    rw [ht,neg_one_mul,neg_one_mul] at he
    have hl : ∑ x ∈ low p, chi p x = 0 := by omega
    rw [hl,mul_zero,sub_zero] at hc
    omega
  · intro h7
    have ht := (chi_two_cases h4).2 h7
    rw [ht,one_mul,one_mul] at he
    have hh : ∑ x ∈ high p, chi p x = 0 := by omega
    change (2*(N p:ℤ) - ((∑ x ∈ indices p, chi p x) + 1))%4=0
    rw [sum_half_partition,hh,add_zero]
    rw [ht,one_mul] at hc
    omega

end A319903Bridge

theorem A319903Steps.step4 : A319903Steps.H4 := by
  intro p hp h
  exact A319903Bridge.odd_excess hp h

end

section

/-!
# The Dirichlet quadratic excess for primes congruent to seven modulo eight

The binary quadratic form argument and the Abel limit for the Dirichlet
L-value are adapted from the merged A002143 proof by @PrimordialAA.
At 2 the prime now splits. Writing an odd residue as 2t+1 gives
the polynomial t²+t+(p+1)/4, whose two roots modulo 2 each lift uniquely
at every subsequent power. The signed quadratic Gauss sum comes from
the Landsberg–Schaar argument in the merged A329649 proof by @Jakeybakeypants.
Finally doubling and reflecting the half-interval express the weighted
sum of the character as minus p times its quadratic excess.
-/

namespace DyadicRoots
open Finset

def roots (c m : ℕ) := (range m).filter fun t => m ∣ t*t+t+c

private theorem doubling (c m : ℕ) (hm : 0 < m) (he : 2 ∣ m) :
    (roots c (2*m)).card = (roots c m).card := by
  let F (t : ℕ) := t*t+t+c
  have inc (t : ℕ) : F (t+m) = F t + m*(2*t+m+1) := by dsimp [F]; ring
  have halves (t : ℕ) (ht : m ∣ F t) : 2*m ∣ F (t+m) ↔ ¬2*m ∣ F t := by
    obtain ⟨q,hq⟩ := ht
    rw [inc, hq, ← Nat.mul_add, mul_comm 2 m]
    simp only [Nat.mul_dvd_mul_iff_left hm]
    omega
  have remval (t : ℕ) (ht : t < 2*m) : t%m = if t < m then t else t-m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : m ≤ t),Nat.mod_eq_of_lt (by omega : t-m < m)]
  have small (t : ℕ) (ht : t∈roots c (2*m)) : t%m∈roots c m := by
    simp only [roots,mem_filter,mem_range] at ht ⊢
    refine ⟨Nat.mod_lt _ hm,?_⟩
    have ha : m ∣ F t := (dvd_mul_left m 2).trans ht.2
    change m ∣ F (t%m)
    have hr := remval t ht.1
    by_cases h : t < m
    · simpa [Nat.mod_eq_of_lt h] using ha
    · rw [if_neg h] at hr
      have hb : t = t%m+m := by omega
      have hz := inc (t%m)
      rw [←hb] at hz
      rw [hz] at ha
      exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr ha
  apply Finset.card_bij (fun t _ => t%m) small
  · intro a ha b hb hab
    obtain ⟨ha_lt,had⟩ := (Finset.mem_filter.mp ha)
    obtain ⟨hb_lt,hbd⟩ := (Finset.mem_filter.mp hb)
    simp only [mem_range] at ha_lt hb_lt
    change 2*m ∣ F a at had
    change 2*m ∣ F b at hbd
    have h0 := (Finset.mem_filter.mp (small a ha)).2
    change m ∣ F (a%m) at h0
    have hma := remval a ha_lt
    have hmb := remval b hb_lt
    by_cases h1 : a < m <;> by_cases h2 : b < m <;> simp only [h1,h2,↓reduceIte] at hma hmb
    · omega
    · have hx : b=a+m := by omega
      have hy : a%m=a := Nat.mod_eq_of_lt h1
      rw [hy] at h0
      exact False.elim ((halves a h0).mp (hx ▸ hbd) had)
    · have hx : a=b+m := by omega
      have hy : a%m=b := by omega
      rw [hy] at h0
      exact False.elim ((halves b h0).mp (hx ▸ had) hbd)
    · omega
  · intro t ht
    obtain ⟨hlt,hd⟩ := Finset.mem_filter.mp ht
    have ht_m := Finset.mem_range.mp hlt
    change m ∣ F t at hd
    by_cases h : 2*m ∣ F t
    · exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩,Nat.mod_eq_of_lt ht_m⟩
    · exact ⟨t+m,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(halves t hd).mpr h⟩,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt ht_m]⟩

theorem card (c : ℕ) (hc : 2 ∣ c) {k : ℕ} (hk : 1 ≤ k) : (roots c (2^k)).card = 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hs : roots c 2 = range 2 := by
      ext t
      simp only [roots,mem_filter,mem_range,and_iff_left_iff_imp]
      intro ht
      interval_cases t <;> omega
    simp [hs]
  | succ n hn ih =>
    rw [pow_succ',doubling _ _ (by positivity) (dvd_pow_self _ (by omega : n ≠ 0)),ih]

end DyadicRoots

namespace DyadicRoots

theorem quad_count {p k : ℕ} (h8 : p % 8 = 7) (hk : 1 ≤ k) :
    ((Finset.range (2 * 2^k)).filter (fun b => 4 * 2^k ∣ b^2+p)).card = 2 := by
  let c := (p+1)/4
  have hc : 4*c = p+1 := by dsimp [c]; omega
  have he : 2 ∣ c := by dsimp [c]; omega
  let m := 2^k
  change ((Finset.range (2*m)).filter _).card=2
  have ident (t : ℕ) : 4*(t*t+t+c)=(2*t+1)^2+p := by nlinarith [hc]
  refine Eq.trans ?_ (card c he hk)
  apply Eq.symm
  apply Finset.card_bij (fun t _ => 2*t+1)
  · intro t ht
    obtain ⟨hlt,hd⟩ := Finset.mem_filter.mp ht
    have hh : t < m := Finset.mem_range.mp hlt
    change m ∣ t*t+t+c at hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ident t ▸ Nat.mul_dvd_mul_left 4 hd⟩
  · intro a _ b _ hab
    omega
  · intro b hb
    obtain ⟨hlt,hd⟩ := Finset.mem_filter.mp hb
    have hb_lt := Finset.mem_range.mp hlt
    change 4*m ∣ b^2+p at hd
    have even := (show 2 ∣ 4*m by exact ⟨2*m,by ring⟩).trans hd
    have bodd : b % 2 = 1 := by
      by_contra! h
      have ha : b = 2*(b/2) := by omega
      have hsq : b^2 = 2*(2*(b/2)^2) := calc
        b^2 = (2*(b/2))^2 := congrArg (fun x : ℕ => x^2) ha
        _ = _ := by ring
      rw [hsq] at even
      omega
    have hb' : 2*(b/2)+1=b := by omega
    have hf := ident (b/2)
    rw [hb'] at hf
    rw [← hf] at hd
    exact ⟨b/2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) hd⟩,hb'⟩

end DyadicRoots

namespace QuadraticSign
open Finset Filter
open scoped BigOperators Topology

noncomputable def quadSum (p : ℕ) : ℂ :=
  ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ))

lemma cexp_two_pi_I_mul_div_mod (m : ℕ) (hm : 0 < m) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((n % m : ℕ) : ℂ) / (m : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdiv : (n : ℂ) = (m : ℂ) * ((n / m : ℕ) : ℂ) + ((n % m : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod n m).symm
  rw [hdiv]
  have hsplit : 2 * Real.pi * Complex.I * ((m : ℂ) * ((n / m : ℕ) : ℂ) + ((n % m : ℕ) : ℂ)) / (m : ℂ) =
      ((n / m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * ((n % m : ℕ) : ℂ) / (m : ℂ) := by
    field_simp
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

lemma sum_roots_of_unity_zero {m : ℕ} (hm : 1 < m) :
    ∑ a ∈ range m, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hpow : ∀ a : ℕ, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) = ζ ^ a := by
    intro a
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hζm : ζ ^ m = 1 := by
    rw [← hpow m]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : 2 * Real.pi * Complex.I * (m : ℂ) / (m : ℂ) = 2 * Real.pi * Complex.I := by
      field_simp
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h
    have hre : ζ.re = 1 := by rw [h]; simp
    have harg : 2 * Real.pi * Complex.I / (m : ℂ) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hcos : ζ.re = Real.cos (2 * Real.pi / (m : ℝ)) := by
      dsimp only [ζ]
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [hcos] at hre
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h0 : 0 < 2 * Real.pi / (m : ℝ) := by positivity
    have hle : 2 * Real.pi / (m : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < m)]; nlinarith [Real.pi_pos]
    have hlt : Real.cos (2 * Real.pi / (m : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h0.le, hle⟩ h0
    rw [Real.cos_zero] at hlt
    linarith
  have hgeom : (ζ - 1) * ∑ a ∈ range m, ζ ^ a = 0 := by
    rw [mul_comm, geom_sum_mul, hζm, sub_self]
  have hsum : ∑ a ∈ range m, ζ ^ a = 0 := (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)
  simpa only [hpow] using hsum

lemma quadSum_eq_gaussSum {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    quadSum p = ∑ a ∈ range p, (jacobiSym (a : ℤ) p : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hcard_sq : ∀ a ∈ range p,
      ((((range p).filter (fun r => r ^ 2 % p = a)).card : ℕ) : ℂ) =
        (1 : ℂ) + (jacobiSym (a : ℤ) p : ℂ) := by
    intro a ha
    have ha_lt : a < p := mem_range.mp ha
    by_cases ha0 : a = 0
    · subst ha0
      have hfilt : (range p).filter (fun r => r ^ 2 % p = 0) = {0} := by
        ext r; simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hr, hmod⟩
          have hdvd : p ∣ r ^ 2 := Nat.dvd_of_mod_eq_zero hmod
          have : p ∣ r := hp.dvd_of_dvd_pow hdvd
          obtain ⟨k, rfl⟩ := this
          cases k with
          | zero => simp
          | succ k => nlinarith
        · rintro rfl; exact ⟨hp_pos, by simp⟩
      rw [hfilt, card_singleton, Nat.cast_zero, jacobiSym.zero_left hp.one_lt]
      simp
    · have ha_zmod : (a : ZMod p) ≠ 0 := by
        intro h
        have := (ZMod.natCast_eq_zero_iff a p).mp h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) this
        omega
      by_cases hsq : IsSquare (a : ZMod p)
      · have hleg : jacobiSym (a : ℤ) p = 1 := by
          rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff' p ha_zmod]; exact hsq
        rw [hleg]
        obtain ⟨x, hx⟩ := hsq
        have hx0 : x ≠ 0 := by intro h0; subst h0; simp at hx; exact ha_zmod hx
        have hx_ne_neg : x ≠ -x := by
          intro h
          have h2x : (2 : ZMod p) * x = 0 := by
            have : x + x = 0 := by rw [← sub_eq_zero]; simpa [sub_neg_eq_add] using congr_arg (fun y => y - (-x)) h
            simpa [two_mul] using this
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h2
            have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
            have := Nat.le_of_dvd (by decide) this
            omega
          exact (mul_eq_zero.mp h2x).elim h2ne hx0
        have hval_ne : x.val ≠ (-x).val := fun h => hx_ne_neg (ZMod.val_injective p h)
        have hfilt : (range p).filter (fun r => r ^ 2 % p = a) = {x.val, (-x).val} := by
          ext r; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hr, hmod⟩
            have hrz : (r : ZMod p) ^ 2 = (a : ZMod p) := by
              have h1 : ((r ^ 2 % p : ℕ) : ZMod p) = (a : ZMod p) := by rw [hmod]
              simpa [ZMod.natCast_mod] using h1
            have hprod : ((r : ZMod p) - x) * ((r : ZMod p) + x) = 0 := by
              rw [show ((r : ZMod p) - x) * ((r : ZMod p) + x) = (r : ZMod p) ^ 2 - x * x by ring,
                hrz, ← hx, sub_self]
            rcases mul_eq_zero.mp hprod with h1 | h2
            · left
              have : (r : ZMod p) = x := sub_eq_zero.mp h1
              rw [← this, ZMod.val_natCast_of_lt hr]
            · right
              have : (r : ZMod p) = -x := eq_neg_of_add_eq_zero_left h2
              rw [← this, ZMod.val_natCast_of_lt hr]
          · rintro (rfl | rfl)
            · refine ⟨x.val_lt, ?_⟩
              have h1 : ((x.val ^ 2 : ℕ) : ZMod p) = (a : ZMod p) := by
                push_cast; rw [ZMod.natCast_zmod_val, sq, ← hx]
              have h2 := congr_arg ZMod.val h1
              rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt ha_lt] at h2
            · refine ⟨(-x).val_lt, ?_⟩
              have h1 : (((-x).val ^ 2 : ℕ) : ZMod p) = (a : ZMod p) := by
                push_cast; rw [ZMod.natCast_zmod_val, neg_sq, sq, ← hx]
              have h2 := congr_arg ZMod.val h1
              rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt ha_lt] at h2
        rw [hfilt, card_pair hval_ne]; norm_num
      · have hleg : jacobiSym (a : ℤ) p = -1 := by
          rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff']; exact hsq
        rw [hleg]
        have hfilt : (range p).filter (fun r => r ^ 2 % p = a) = ∅ := by
          rw [filter_eq_empty_iff]
          intro r _ hmod
          apply hsq
          refine ⟨(r : ZMod p), ?_⟩
          have h1 : ((r ^ 2 % p : ℕ) : ZMod p) = (a : ZMod p) := by rw [hmod]
          rw [ZMod.natCast_mod] at h1
          simpa [sq] using h1.symm
        rw [hfilt, card_empty]; norm_num
  have hgroup : quadSum p = ∑ a ∈ range p,
      ((((range p).filter (fun r => r ^ 2 % p = a)).card : ℕ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) := by
    unfold quadSum
    have h1 : ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) =
        ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 % p : ℕ) : ℂ) / (p : ℂ)) :=
      sum_congr rfl fun r _ => cexp_two_pi_I_mul_div_mod p hp_pos (r ^ 2)
    rw [h1]
    have hfib := sum_fiberwise_of_maps_to (s := range p) (t := range p)
      (g := fun r => r ^ 2 % p)
      (f := fun r => Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 % p : ℕ) : ℂ) / (p : ℂ)))
      (fun r _ => mem_range.mpr (Nat.mod_lt _ hp_pos))
    rw [← hfib]
    refine sum_congr rfl fun a _ => ?_
    calc ∑ r ∈ (range p).filter (fun r => r ^ 2 % p = a),
            Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 % p : ℕ) : ℂ) / (p : ℂ))
        = ∑ _r ∈ (range p).filter (fun r => r ^ 2 % p = a),
            Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) :=
          sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hgroup]
  have hrewrite : ∑ a ∈ range p,
      ((((range p).filter (fun r => r ^ 2 % p = a)).card : ℕ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) =
      (∑ a ∈ range p, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ))) +
      (∑ a ∈ range p, (jacobiSym (a : ℤ) p : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [hcard_sq a ha]; ring
  rw [hrewrite, sum_roots_of_unity_zero hp.one_lt, zero_add]

lemma summable_real_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  let f : ℤ → ℝ := fun n => Real.exp (-c * (n : ℝ) ^ 2)
  have hgeom : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ => f n) := by
    refine hgeom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    dsimp only [f]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hnsq : (n : ℝ) ≤ ((n : ℤ) : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
    have h1 := (summable_nat_add_iff 1).mpr hnat
    exact h1.congr fun n => by dsimp only [f]; congr 1; push_cast; ring
  exact Summable.of_nat_of_neg_add_one (f := f) hnat hneg

lemma tendsto_theta_unshifted :
    Tendsto (fun a : ℝ => ∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hbound : ∀ᶠ a : ℝ in 𝓝[>] 0,
      1 ≤ ∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2) ∧
      ∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2) ≤
        1 + 2 * (Real.exp (-Real.pi / a) / (1 - Real.exp (-Real.pi / a))) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_pos : 0 < a := ha
    have hc : 0 < Real.pi / a := div_pos Real.pi_pos ha_pos
    let f : ℤ → ℝ := fun m => Real.exp (-Real.pi / a * (m : ℝ) ^ 2)
    have hsum : Summable f := by
      simpa [f, neg_div] using summable_real_exp_neg_sq hc
    have hnat : Summable (fun n : ℕ => f n) :=
      hsum.comp_injective Int.ofNat_injective
    have hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
      hsum.comp_injective fun i j h => by omega
    have hsplit : ∑' m : ℤ, f m =
        1 + 2 * ∑' n : ℕ, f (n + 1 : ℕ) := by
      rw [tsum_of_nat_of_neg_add_one (f := f) hnat hneg, hnat.tsum_eq_zero_add]
      have h0 : f (0 : ℕ) = 1 := by simp [f]
      have heq : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f (n + 1 : ℕ) :=
        tsum_congr fun n => by dsimp only [f]; congr 1; push_cast; ring
      rw [h0, heq]; ring
    change 1 ≤ ∑' m : ℤ, f m ∧ ∑' m : ℤ, f m ≤ _
    rw [hsplit]
    constructor
    · have hnn : 0 ≤ ∑' n : ℕ, f (n + 1 : ℕ) :=
        tsum_nonneg fun _ => (Real.exp_pos _).le
      linarith
    · set r := Real.exp (-Real.pi / a)
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith)
      have hgeom : Summable (fun n : ℕ => r * r ^ n) :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left r
      have hle : ∑' n : ℕ, f (n + 1 : ℕ) ≤ ∑' n : ℕ, r * r ^ n := by
        refine ((summable_nat_add_iff 1).mpr hnat).tsum_le_tsum (fun n => ?_) hgeom
        dsimp only [f, r]
        rw [← pow_succ', ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hnsq : ((n + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have : -Real.pi / a = -(Real.pi / a) := neg_div _ _
        rw [this]
        nlinarith
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv] at hle
      linarith
  have hlim_r : Tendsto (fun a : ℝ => Real.exp (-Real.pi / a)) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun a : ℝ => a⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun a : ℝ => Real.pi * a⁻¹) (𝓝[>] 0) atTop :=
      (tendsto_const_mul_atTop_of_pos Real.pi_pos).mpr hinv
    have hneg : Tendsto (fun a : ℝ => -Real.pi / a) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp hmul).congr fun a => by dsimp only [Function.comp_apply]; ring
    exact Real.tendsto_exp_atBot.comp hneg
  have hlim_hi : Tendsto (fun a : ℝ => 1 + 2 * (Real.exp (-Real.pi / a) / (1 - Real.exp (-Real.pi / a))))
      (𝓝[>] 0) (𝓝 1) := by
    have hsub : Tendsto (fun a : ℝ => 1 - Real.exp (-Real.pi / a)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hlim_r
    have hdiv : Tendsto (fun a : ℝ => Real.exp (-Real.pi / a) / (1 - Real.exp (-Real.pi / a)))
        (𝓝[>] 0) (𝓝 0) := by
      have h := hlim_r.div hsub one_ne_zero
      rw [zero_div] at h
      exact h
    simpa using tendsto_const_nhds.add (hdiv.const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

lemma tendsto_sqrt_mul_theta_shift {p : ℕ} (hp : 0 < p) (r : ℕ) (hr : r < p) :
    Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hmain : Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
    have hcomp : Tendsto (fun t : ℝ => t * (p : ℝ) ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const ((p : ℝ) ^ 2)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        show 0 < t * (p : ℝ) ^ 2; positivity
    have htheta := tendsto_theta_unshifted.comp hcomp
    have hscaled : Tendsto (fun t : ℝ => (1 / (p : ℝ)) *
        ∑' m : ℤ, Real.exp (-Real.pi / (t * (p : ℝ) ^ 2) * (m : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
      simpa using htheta.const_mul (1 / (p : ℝ))
    refine hscaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have ha_pos : 0 < t * (p : ℝ) ^ 2 := by positivity
    have hpois := Real.tsum_exp_neg_mul_int_sq ha_pos
    have hrew : (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2)) =
        ∑' q : ℤ, Real.exp (-Real.pi * (t * (p : ℝ) ^ 2) * (q : ℝ) ^ 2) :=
      tsum_congr fun q => by congr 1; ring
    rw [hrew, hpois]
    have hsqrt_eq : (t * (p : ℝ) ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt t * (p : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul ht_pos.le, Real.sqrt_sq hp_pos.le]
    rw [hsqrt_eq]
    have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp
  have hsand : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) - 2) ≤
        Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) ∧
      Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) ≤
        Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) + 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hpt_pos : 0 < Real.pi * t := mul_pos Real.pi_pos ht_pos
    have hexp_le : ∀ x y : ℝ, y ≤ x → Real.exp (-Real.pi * t * x) ≤ Real.exp (-Real.pi * t * y) := by
      intro x y hxy
      apply Real.exp_le_exp.mpr
      have : -Real.pi * t * x = -(Real.pi * t) * x := by ring
      have : -Real.pi * t * y = -(Real.pi * t) * y := by ring
      nlinarith
    let f0 : ℤ → ℝ := fun q => Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2)
    let fr : ℤ → ℝ := fun q => Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2)
    have hsum0 : Summable f0 := by
      have := summable_real_exp_neg_sq (show 0 < Real.pi * t * (p : ℝ) ^ 2 by positivity)
      exact this.congr fun q => by dsimp only [f0]; congr 1; ring
    have hnat0 : Summable (fun n : ℕ => f0 n) := hsum0.comp_injective Int.ofNat_injective
    have hneg0 : Summable (fun n : ℕ => f0 (-((n : ℤ) + 1))) :=
      hsum0.comp_injective fun i j h => by omega
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hr_le : (r : ℝ) ≤ p := by exact_mod_cast hr.le
    have hnat_r : Summable (fun n : ℕ => fr n) := by
      refine hnat0.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => hexp_le _ _ ?_)
      have hn : (0 : ℝ) ≤ (p : ℝ) * ((n : ℤ) : ℝ) := by positivity
      nlinarith
    have hneg_r : Summable (fun n : ℕ => fr (-((n : ℤ) + 1))) := by
      refine hnat0.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      dsimp only [fr, f0]
      have hval : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) + r = -((p : ℝ) * n + ((p : ℝ) - r)) := by
        push_cast; ring
      rw [hval, neg_sq]
      refine hexp_le _ _ ?_
      have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
      push_cast; nlinarith
    have hle_nat : ∑' n : ℕ, fr n ≤ ∑' n : ℕ, f0 n :=
      hnat_r.tsum_le_tsum (fun n => hexp_le _ _ (by
        have hn : (0 : ℝ) ≤ (p : ℝ) * ((n : ℤ) : ℝ) := by positivity
        nlinarith)) hnat0
    have hge_nat : ∑' n : ℕ, f0 (n + 1 : ℕ) ≤ ∑' n : ℕ, fr n :=
      ((summable_nat_add_iff 1).mpr hnat0).tsum_le_tsum (fun n => hexp_le _ _ (by
        have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
        push_cast; nlinarith)) hnat_r
    have hle_neg : ∑' n : ℕ, fr (-((n : ℤ) + 1)) ≤ ∑' n : ℕ, f0 n :=
      hneg_r.tsum_le_tsum (fun n => by
        dsimp only [fr, f0]
        have hval : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) + r = -((p : ℝ) * n + ((p : ℝ) - r)) := by
          push_cast; ring
        rw [hval, neg_sq]
        refine hexp_le _ _ ?_
        have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
        push_cast; nlinarith) hnat0
    have hge_neg : ∑' n : ℕ, f0 (-((n : ℤ) + 1)) ≤ ∑' n : ℕ, fr (-((n : ℤ) + 1)) :=
      hneg0.tsum_le_tsum (fun n => by
        dsimp only [fr, f0]
        have hval : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) + r = -((p : ℝ) * n + ((p : ℝ) - r)) := by
          push_cast; ring
        have hval0 : (p : ℝ) * ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((p : ℝ) * n + p) := by
          push_cast; ring
        rw [hval, hval0, neg_sq, neg_sq]
        refine hexp_le _ _ ?_
        have hn : (0 : ℝ) ≤ (p : ℝ) * n := by positivity
        nlinarith) hneg_r
    have hsplit_r := tsum_of_nat_of_neg_add_one (f := fr) hnat_r hneg_r
    have hsplit_0 := tsum_of_nat_of_neg_add_one (f := f0) hnat0 hneg0
    have hnat0_shift := hnat0.tsum_eq_zero_add
    have h0_eq : f0 (0 : ℕ) = 1 := by simp [f0]
    have hneg0_eq : (∑' n : ℕ, f0 (-((n : ℤ) + 1))) = ∑' n : ℕ, f0 (n + 1 : ℕ) :=
      tsum_congr fun n => by dsimp only [f0]; congr 1; push_cast; ring
    have hlo : (∑' q : ℤ, f0 q) - 2 ≤ ∑' q : ℤ, fr q := by
      linarith [hsplit_r, hsplit_0, hnat0_shift, h0_eq, hge_nat, hge_neg]
    have hhi : ∑' q : ℤ, fr q ≤ (∑' q : ℤ, f0 q) + 2 := by
      linarith [hsplit_r, hsplit_0, hnat0_shift, h0_eq, hneg0_eq, hle_nat, hle_neg]
    exact ⟨mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg t),
      mul_le_mul_of_nonneg_left hhi (Real.sqrt_nonneg t)⟩
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlo_lim : Tendsto (fun t : ℝ => Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) - 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
    have : Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) -
        2 * Real.sqrt t) (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
      simpa using hmain.sub (hsqrt0.const_mul 2)
    exact this.congr fun t => by ring
  have hhi_lim : Tendsto (fun t : ℝ => Real.sqrt t * (∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) + 2))
      (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
    have : Tendsto (fun t : ℝ => Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q) ^ 2) +
        2 * Real.sqrt t) (𝓝[>] 0) (𝓝 (1 / (p : ℝ))) := by
      simpa using hmain.add (hsqrt0.const_mul 2)
    exact this.congr fun t => by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hsand.mono fun _ h => h.1) (hsand.mono fun _ h => h.2)

def intModEquiv (m : ℕ) (hm : 0 < m) : Fin m × ℤ ≃ ℤ where
  toFun := fun x => (m : ℤ) * x.2 + (x.1.val : ℤ)
  invFun := fun n => (⟨(n % (m : ℤ)).toNat, by
    have hnn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
    have hlt : n % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos n (by omega)
    omega⟩, n / (m : ℤ))
  left_inv := fun ⟨r, q⟩ => by
    ext
    · dsimp only
      have hr : (0 : ℤ) ≤ r.val := Nat.cast_nonneg _
      have hrlt : (r.val : ℤ) < m := by exact_mod_cast r.isLt
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr hrlt]
      omega
    · dsimp only
      have hr : (0 : ℤ) ≤ r.val := Nat.cast_nonneg _
      have hrlt : (r.val : ℤ) < m := by exact_mod_cast r.isLt
      rw [add_comm, mul_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hr hrlt, zero_add]
  right_inv := fun n => by
    dsimp only
    have hnn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
    have hto : ((n % (m : ℤ)).toNat : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg hnn
    rw [hto, add_comm, Int.emod_add_mul_ediv]

lemma tsum_int_split {m : ℕ} (hm : 0 < m) {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = ∑ r ∈ range m, ∑' q : ℤ, f ((m : ℤ) * q + (r : ℤ)) := by
  let he := intModEquiv m hm
  rw [← he.tsum_eq]
  have hprod : Summable (fun x : Fin m × ℤ => f (he x)) := hf.comp_injective he.injective
  have hinner : ∀ r : Fin m, Summable (fun q : ℤ => f (he (r, q))) :=
    fun r => hprod.comp_injective (fun _ _ h => by simpa using h)
  rw [hprod.tsum_prod' hinner, tsum_fintype]
  change ∑ b : Fin m, ∑' q : ℤ, f ((m : ℤ) * q + (b.val : ℤ)) = _
  exact Fin.sum_univ_eq_sum_range (fun r => ∑' q : ℤ, f ((m : ℤ) * q + (r : ℤ))) m

lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin := Real.abs_sin_le_abs (x := θ / 2)
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [abs_div, h2] at hsin
  linarith

lemma mul_exp_neg_half_le_two {x : ℝ} (_hx : 0 ≤ x) :
    x * Real.exp (-x / 2) ≤ 2 := by
  have h1 : x / 2 ≤ Real.exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2); linarith
  have hpos : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hneg : Real.exp (-x / 2) = (Real.exp (x / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, mul_inv_le_iff₀ hpos]
  linarith

lemma cpow_neg_I_half {p : ℕ} (hp : 0 < p) :
    (((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ) =
      (1 - Complex.I) / (Real.sqrt p : ℂ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hs_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  set z : ℂ := (((-(2 / (p : ℝ)) : ℝ) : ℂ)) * Complex.I
  set w : ℂ := (1 - Complex.I) / (Real.sqrt p : ℂ)
  have hz_ne : z ≠ 0 := by
    dsimp only [z]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    have : (-(2 / (p : ℝ)) : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have hz_im : z.im = -(2 / (p : ℝ)) := by dsimp only [z]; simp
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have harg_lt : z.arg < Real.pi := by
    have hlt := Complex.arg_le_pi z
    rcases eq_or_lt_of_le hlt with heq | hlt'
    · exfalso
      have h1 := (Complex.arg_eq_pi_iff.mp heq).2
      have h2 : (0 : ℝ) < 2 / (p : ℝ) := by positivity
      linarith
    · exact hlt'
  have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    rw [Complex.mul_im]
    simp [Complex.log_im]
    ring
  have hw_sq : w ^ 2 = z := by
    dsimp only [w, z]
    have hsq : ((Real.sqrt p : ℂ)) ^ 2 = (p : ℂ) := by
      exact_mod_cast Real.sq_sqrt hp_pos.le
    rw [div_pow, hsq]
    have h1 : (1 - Complex.I) ^ 2 = -2 * Complex.I := by ring_nf; simp [Complex.I_sq]; ring
    rw [h1]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    push_cast
    field_simp
  have hz_cpow_sq : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
    · norm_num
    · rw [him]; linarith [Real.pi_pos]
    · rw [him]; linarith [Real.pi_pos]
  have hprod : (z ^ (1 / 2 : ℂ) - w) * (z ^ (1 / 2 : ℂ) + w) = 0 := by
    rw [show (z ^ (1 / 2 : ℂ) - w) * (z ^ (1 / 2 : ℂ) + w) = (z ^ (1 / 2 : ℂ)) ^ 2 - w ^ 2 by ring,
      hz_cpow_sq, hw_sq, sub_self]
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hneg : z ^ (1 / 2 : ℂ) = -w := eq_neg_of_add_eq_zero_left h2
    have hre_neg : (z ^ (1 / 2 : ℂ)).re < 0 := by
      rw [hneg]
      have : (-w).re = -(1 / Real.sqrt p) := by
        dsimp only [w]
        rw [Complex.neg_re, Complex.div_ofReal_re]
        simp
      rw [this]
      linarith [div_pos one_pos hs_pos]
    have hre_pos : 0 < (z ^ (1 / 2 : ℂ)).re := by
      rw [Complex.cpow_def_of_ne_zero hz_ne]
      have hlog : (Complex.log z * (1 / 2 : ℂ)).re = Real.log ‖z‖ / 2 := by
        rw [Complex.mul_re]
        simp [Complex.log_re]
        ring
      rw [Complex.exp_re, hlog, him]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    linarith

lemma landsberg_lim_LHS {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        ∑' n : ℤ, Complex.exp (-Real.pi * ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * quadSum p)) := by
  let a : ℝ → ℂ := fun t => (t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I
  have hterm : ∀ r ∈ range p,
      Tendsto (fun t : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) *
          ((Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) * ((1 / (p : ℝ) : ℝ) : ℂ))) := by
    intro r hr
    have hreal := tendsto_sqrt_mul_theta_shift hp_pos r (mem_range.mp hr)
    exact ((Complex.continuous_ofReal.tendsto (1 / (p : ℝ))).comp hreal).const_mul _
  have hsum_lim : Tendsto (fun t : ℝ =>
      ∑ r ∈ range p, Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) *
        ((Real.sqrt t * ∑' q : ℤ, Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * quadSum p)) := by
    have h := tendsto_finsetSum (range p) hterm
    convert h using 2
    unfold quadSum; rw [mul_sum]
    exact sum_congr rfl fun r _ => by ring
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hsumm : Summable (fun n : ℤ => Complex.exp (-Real.pi * a t * (n : ℂ) ^ 2)) := by
    refine Summable.of_norm ?_
    have hbase := summable_real_exp_neg_sq (show 0 < Real.pi * t by positivity)
    refine hbase.congr fun n => ?_
    rw [Complex.norm_exp]
    congr 1
    have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    dsimp only [a]; rw [hnc]
    simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.sub_im]
    ring
  change _ = (Real.sqrt t : ℂ) * ∑' n : ℤ, Complex.exp (-Real.pi * a t * (n : ℂ) ^ 2)
  rw [tsum_int_split hp_pos hsumm, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have hsplit_q : ∀ q : ℤ,
      Complex.exp (-Real.pi * a t * (((p : ℤ) * q + (r : ℤ) : ℤ) : ℂ) ^ 2) =
        Complex.exp (2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ)) *
          ((Real.exp (-Real.pi * t * ((p : ℝ) * q + r) ^ 2) : ℝ) : ℂ) := by
    intro q
    have hexp_eq : -Real.pi * a t * (((p : ℤ) * q + (r : ℤ) : ℤ) : ℂ) ^ 2 =
        ((p * q ^ 2 + 2 * q * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * ((r ^ 2 : ℕ) : ℂ) / (p : ℂ) +
          ((-Real.pi * t * ((p : ℝ) * q + r) ^ 2 : ℝ) : ℂ) := by
      dsimp only [a]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      push_cast
      field_simp
      ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.ofReal_exp]
  simp_rw [hsplit_q, tsum_mul_left]
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  ring

lemma landsberg_inv_a {p : ℕ} (hp_pos : 0 < p) {t : ℝ} (ht : 0 < t) :
    (1 : ℂ) / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I +
        ((-((p : ℝ) / 2) * t ^ 2 / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have hden_pos : 0 < t ^ 2 + 4 / (p : ℝ) ^ 2 := by positivity
  have ha_ne : ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at hre
    linarith
  rw [div_eq_iff ha_ne]
  have hp0 : (p : ℝ) ≠ 0 := hp_rpos.ne'
  have hden0 : t ^ 2 + 4 / (p : ℝ) ^ 2 ≠ 0 := hden_pos.ne'
  apply Complex.ext
  · simp only [Complex.one_re, Complex.mul_re, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.add_im, Complex.sub_im]
    field_simp; ring
  · simp only [Complex.one_im, Complex.mul_im, Complex.add_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.add_re, Complex.sub_re]
    field_simp; ring

lemma landsberg_u_props {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)) (𝓝[>] 0) (𝓝[>] 0) ∧
    Tendsto (fun t : ℝ => Real.sqrt t / Real.sqrt (t / (t ^ 2 + 4 / (p : ℝ) ^ 2)))
      (𝓝[>] 0) (𝓝 (2 / (p : ℝ))) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hden : Tendsto (fun t : ℝ => t ^ 2 + 4 / (p : ℝ) ^ 2) (𝓝[>] 0) (𝓝 (4 / (p : ℝ) ^ 2)) := by
        have h1 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa using h1.add tendsto_const_nhds
      have hnum : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
      have hd0 : (4 / (p : ℝ) ^ 2) ≠ 0 := by positivity
      have hdiv := hnum.div hden hd0
      rw [zero_div] at hdiv
      exact hdiv
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      show 0 < u t
      dsimp only [u]; positivity
  have hsqrt_ratio : Tendsto (fun t : ℝ => Real.sqrt t / Real.sqrt (u t)) (𝓝[>] 0) (𝓝 (2 / (p : ℝ))) := by
    have hcont : Tendsto (fun t : ℝ => Real.sqrt (t ^ 2 + 4 / (p : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 (2 / (p : ℝ))) := by
      have h1 : Tendsto (fun t : ℝ => t ^ 2 + 4 / (p : ℝ) ^ 2) (𝓝[>] 0) (𝓝 (4 / (p : ℝ) ^ 2)) := by
        simpa using (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
      have h2 := (Real.continuous_sqrt.tendsto (4 / (p : ℝ) ^ 2)).comp h1
      have hsq : Real.sqrt (4 / (p : ℝ) ^ 2) = 2 / (p : ℝ) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hp_rpos.le,
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rwa [hsq] at h2
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hden_pos : 0 < t ^ 2 + 4 / (p : ℝ) ^ 2 := by positivity
    dsimp only [u]
    rw [Real.sqrt_div ht_pos.le, div_div_eq_mul_div, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr ht_pos).ne']
  exact ⟨hu_tend, hsqrt_ratio⟩

lemma landsberg_lim_Main {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        ∑' n : ℤ, Complex.exp (-Real.pi *
          (((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p))) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  obtain ⟨hu_tend, hsqrt_ratio⟩ := landsberg_u_props hp_pos
  have hlim_u : Tendsto (fun t : ℝ =>
      ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q) ^ 2) : ℝ) : ℂ) +
      (-Complex.I) ^ p *
        ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((1 / 2 : ℝ) : ℂ) + (-Complex.I) ^ p * ((1 / 2 : ℝ) : ℂ))) := by
    have h0 := (tendsto_sqrt_mul_theta_shift (p := 2) (by decide) 0 (by decide)).comp hu_tend
    have h1 := (tendsto_sqrt_mul_theta_shift (p := 2) (by decide) 1 (by decide)).comp hu_tend
    have h0c : Tendsto (fun t : ℝ =>
        ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q) ^ 2) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((1 / 2 : ℝ) : ℂ))) := by
      have := (Complex.continuous_ofReal.tendsto (1 / (2 : ℝ))).comp h0
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.cast_zero, add_zero] using this
    have h1c : Tendsto (fun t : ℝ =>
        ((Real.sqrt (u t) * ∑' q : ℤ, Real.exp (-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((1 / 2 : ℝ) : ℂ))) := by
      have := (Complex.continuous_ofReal.tendsto (1 / (2 : ℝ))).comp h1
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.cast_one] using this
    exact h0c.add (h1c.const_mul _)
  have hrat_c : Tendsto (fun t : ℝ => ((Real.sqrt t / Real.sqrt (u t) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((2 / (p : ℝ) : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.tendsto (2 / (p : ℝ))).comp hsqrt_ratio
  have hprod := hrat_c.mul hlim_u
  have htarget : ((2 / (p : ℝ) : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + (-Complex.I) ^ p * ((1 / 2 : ℝ) : ℂ)) =
      ((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p) := by push_cast; ring
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hu_pos : 0 < u t := by dsimp only [u]; positivity
  have hsumm : Summable (fun n : ℤ =>
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)) := by
    refine Summable.of_norm ?_
    refine (summable_real_exp_neg_sq (show 0 < Real.pi * u t by positivity)).congr fun n => ?_
    rw [Complex.norm_exp]; congr 1
    have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hnc]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
    ring
  change _ = (Real.sqrt t : ℂ) * ∑' n : ℤ, Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)
  rw [tsum_int_split (m := 2) (by decide) hsumm, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  have heven : ∀ q : ℤ,
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 0 : ℤ) : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * u t * ((2 : ℝ) * q) ^ 2) : ℝ) : ℂ) := by
    intro q
    have harg : -Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 0 : ℤ) : ℂ) ^ 2 =
        ((-(p : ℤ) * q ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          ((-Real.pi * u t * ((2 : ℝ) * q) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.ofReal_exp]
  have hodd : ∀ q : ℤ,
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 1 : ℤ) : ℂ) ^ 2) =
      (-Complex.I) ^ p * ((Real.exp (-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2) : ℝ) : ℂ) := by
    intro q
    have hnegI : Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I * (p : ℂ)) = (-Complex.I) ^ p := by
      rw [show -(Real.pi / 2 : ℂ) * Complex.I * (p : ℂ) = (p : ℂ) * (-(Real.pi / 2 : ℂ) * Complex.I) by ring,
        Complex.exp_nat_mul]
      congr 1
      rw [show -(Real.pi / 2 : ℂ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      push_cast; ring
    have harg : -Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) *
        (((2 : ℤ) * q + 1 : ℤ) : ℂ) ^ 2 =
        ((-(p : ℤ) * (q ^ 2 + q) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (-(Real.pi / 2 : ℂ) * Complex.I * (p : ℂ)) +
          ((-Real.pi * u t * ((2 : ℝ) * q + 1) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      hnegI, Complex.ofReal_exp]
  simp_rw [heven, hodd, tsum_mul_left]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_tsum, Complex.ofReal_tsum]
  have hsu_ne : (Real.sqrt (u t) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hu_pos).ne'
  push_cast
  field_simp

lemma landsberg_err_pointwise {p : ℕ} (hp_pos : 0 < p) {t : ℝ} (ht_pos : 0 < t) (n : ℤ) :
    ‖Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
      Complex.exp (-Real.pi *
        (((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)‖ ≤
    (p : ℝ) * t * Real.exp (-Real.pi * (t / (t ^ 2 + 4 / (p : ℝ) ^ 2) / 2) * (n : ℝ) ^ 2) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  set a : ℂ := (t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I
  set u : ℝ := t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  set δ : ℝ := -((p : ℝ) / 2) * t ^ 2 / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  have hden_pos : 0 < t ^ 2 + 4 / (p : ℝ) ^ 2 := by positivity
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hfactor : Complex.exp (-Real.pi / a * (n : ℂ) ^ 2) -
      Complex.exp (-Real.pi * ((u : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) =
      Complex.exp (-Real.pi * ((u : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) *
        (Complex.exp (Complex.I * ((-Real.pi * δ * (n : ℝ) ^ 2 : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    have h1 := landsberg_inv_a hp_pos ht_pos
    rw [show -Real.pi / a = -Real.pi * ((1 : ℂ) / a) by ring]
    dsimp only [a, u, δ] at h1 ⊢
    rw [h1]
    push_cast; ring
  rw [hfactor, norm_mul, Complex.norm_exp]
  have hre_eq : (-Real.pi * ((u : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2).re =
      -Real.pi * u * (n : ℝ) ^ 2 := by
    have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hnc]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
    ring
  rw [hre_eq]
  have hsin := norm_cexp_I_mul_sub_one_le (-Real.pi * δ * (n : ℝ) ^ 2)
  have habs : |-Real.pi * δ * (n : ℝ) ^ 2| = Real.pi * |δ| * (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg (n : ℝ))]
  have hratio : |δ| = ((p : ℝ) / 2) * t * u := by
    dsimp only [δ, u]
    rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) / 2), abs_of_nonneg (sq_nonneg t)]
    ring
  have hhalf := mul_exp_neg_half_le_two (show 0 ≤ Real.pi * u * (n : ℝ) ^ 2 by positivity)
  have hsplit_e : Real.exp (-Real.pi * u * (n : ℝ) ^ 2) =
      Real.exp (-(Real.pi * u * (n : ℝ) ^ 2) / 2) * Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-Real.pi * u * (n : ℝ) ^ 2) *
          ‖Complex.exp (Complex.I * ((-Real.pi * δ * (n : ℝ) ^ 2 : ℝ) : ℂ)) - 1‖
      ≤ Real.exp (-Real.pi * u * (n : ℝ) ^ 2) * (Real.pi * |δ| * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (habs ▸ hsin) (Real.exp_pos _).le
    _ = ((p : ℝ) / 2 * t) *
          (Real.pi * u * (n : ℝ) ^ 2 * Real.exp (-(Real.pi * u * (n : ℝ) ^ 2) / 2)) *
          Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by
        rw [hratio, hsplit_e]; ring
    _ ≤ ((p : ℝ) / 2 * t) * 2 * Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhalf (by positivity)) (Real.exp_pos _).le
    _ = (p : ℝ) * t * Real.exp (-Real.pi * (u / 2) * (n : ℝ) ^ 2) := by ring

lemma landsberg_lim_Err {p : ℕ} (hp_pos : 0 < p) :
    Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) *
        ∑' n : ℤ, (Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
          Complex.exp (-Real.pi *
            (((t / (t ^ 2 + 4 / (p : ℝ) ^ 2) : ℝ) : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  obtain ⟨hu_tend, hsqrt_ratio⟩ := landsberg_u_props hp_pos
  have hbd_lim : Tendsto (fun t : ℝ =>
      (p : ℝ) * t * (Real.sqrt t / Real.sqrt (u t)) * Real.sqrt 2 *
        (Real.sqrt (u t / 2) * ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hu2 : Tendsto (fun t : ℝ => u t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_nhdsWithin_iff.mp hu_tend).1.div_const 2
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        show 0 < u t / 2
        dsimp only [u]; positivity
    have hth1 : Tendsto (fun t : ℝ => Real.sqrt (u t / 2) *
        ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have h := (tendsto_sqrt_mul_theta_shift (p := 1) (by decide) 0 (by decide)).comp hu2
      simpa only [Function.comp_def, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, div_one] using h
    have ht0 : Tendsto (fun t : ℝ => (p : ℝ) * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul (p : ℝ)
    have h1 := ((ht0.mul hsqrt_ratio).mul_const (Real.sqrt 2)).mul hth1
    simpa using h1
  refine squeeze_zero_norm' ?_ hbd_lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have hu_pos : 0 < u t := by dsimp only [u]; positivity
  have hpt : ∀ n : ℤ,
      ‖Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)‖ ≤
      (p : ℝ) * t * Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2) :=
    fun n => landsberg_err_pointwise hp_pos ht_pos n
  have hsumm_dom : Summable (fun n : ℤ => (p : ℝ) * t * Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) :=
    ((summable_real_exp_neg_sq (show 0 < Real.pi * (u t / 2) by positivity)).congr
      fun n => by congr 1; ring).mul_left _
  have hsumm_err : Summable (fun n : ℤ =>
      ‖Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)‖) :=
    hsumm_dom.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
  have htri : ‖∑' n : ℤ, (Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))‖ ≤
      ∑' n : ℤ, (p : ℝ) * t * Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2) :=
    (norm_tsum_le_tsum_norm hsumm_err).trans (hsumm_err.tsum_le_tsum hpt hsumm_dom)
  rw [tsum_mul_left] at htri
  calc Real.sqrt t * ‖∑' n : ℤ, (Complex.exp (-Real.pi / ((t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2) -
          Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))‖
      ≤ Real.sqrt t * ((p : ℝ) * t * ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg t)
    _ = (p : ℝ) * t * (Real.sqrt t / Real.sqrt (u t)) * Real.sqrt 2 *
        (Real.sqrt (u t / 2) * ∑' n : ℤ, Real.exp (-Real.pi * (u t / 2) * (n : ℝ) ^ 2)) := by
        rw [Real.sqrt_div hu_pos.le]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        have hsu : Real.sqrt (u t) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        field_simp

lemma landsberg_schaar_prime {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    quadSum p = if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * (Real.sqrt p : ℂ) := by
  have hp_pos : 0 < p := hp.pos
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  let a : ℝ → ℂ := fun t => (t : ℂ) - ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I
  let u : ℝ → ℝ := fun t => t / (t ^ 2 + 4 / (p : ℝ) ^ 2)
  let LHS : ℝ → ℂ := fun t => (Real.sqrt t : ℂ) * ∑' n : ℤ, Complex.exp (-Real.pi * a t * (n : ℂ) ^ 2)
  let MainSum : ℝ → ℂ := fun t =>
    ∑' n : ℤ, Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)
  let ErrSum : ℝ → ℂ := fun t =>
    ∑' n : ℤ, (Complex.exp (-Real.pi / a t * (n : ℂ) ^ 2) -
      Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2))
  have hlim_LHS : Tendsto LHS (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * quadSum p)) :=
    landsberg_lim_LHS hp_pos
  have hlim_Main : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * MainSum t) (𝓝[>] 0)
      (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p))) :=
    landsberg_lim_Main hp_pos
  have hlim_Err : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * ErrSum t) (𝓝[>] 0) (𝓝 0) :=
    landsberg_lim_Err hp_pos
  have hlim_a : Tendsto a (𝓝[>] 0) (𝓝 (((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
    have ht0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsub := ht0.sub (tendsto_const_nhds (x := ((2 / (p : ℝ) : ℝ) : ℂ) * Complex.I))
    simpa [a] using hsub
  have hslit : (((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    right; simp; exact hp_pos.ne'
  have hlim_inv_sqrt : Tendsto (fun t : ℝ => (1 : ℂ) / (a t) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.sqrt p : ℂ) * (1 + Complex.I) / 2)) := by
    have hc : Tendsto (fun t : ℝ => (a t) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
        (𝓝 ((((-(2 / (p : ℝ)) : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ))) :=
      hlim_a.cpow tendsto_const_nhds hslit
    rw [cpow_neg_I_half hp_pos] at hc
    have hw_ne : (1 - Complex.I) / (Real.sqrt p : ℂ) ≠ 0 := by
      refine div_ne_zero ?_ (by exact_mod_cast (Real.sqrt_pos.mpr hp_rpos).ne')
      intro h0; have := congr_arg Complex.re h0; simp at this
    have hdiv := (tendsto_const_nhds (x := (1 : ℂ))).div hc hw_ne
    have hsimp : (1 : ℂ) / ((1 - Complex.I) / (Real.sqrt p : ℂ)) =
        (Real.sqrt p : ℂ) * (1 + Complex.I) / 2 := by
      have h1 : (1 - Complex.I) * (1 + Complex.I) = 2 := by ring_nf; simp [Complex.I_sq]; norm_num
      have hne : (1 - Complex.I : ℂ) ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this
      field_simp
      rw [← h1]; ring
    rwa [hsimp] at hdiv
  have hlim_RHS : Tendsto LHS (𝓝[>] 0)
      (𝓝 (((Real.sqrt p : ℂ) * (1 + Complex.I) / 2) *
        (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p)))) := by
    have hsum_me : Tendsto (fun t : ℝ => (Real.sqrt t : ℂ) * MainSum t + (Real.sqrt t : ℂ) * ErrSum t)
        (𝓝[>] 0) (𝓝 (((1 / (p : ℝ) : ℝ) : ℂ) * (1 + (-Complex.I) ^ p))) := by
      simpa using hlim_Main.add hlim_Err
    have hprod := hlim_inv_sqrt.mul hsum_me
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hu_pos : 0 < u t := by dsimp only [u]; positivity
    have hare : 0 < (a t).re := by dsimp only [a]; simp [ht_pos]
    have hpois := Complex.tsum_exp_neg_mul_int_sq hare
    have hsumm1 : Summable (fun n : ℤ => Complex.exp (-Real.pi / a t * (n : ℂ) ^ 2)) := by
      refine Summable.of_norm ?_
      refine (summable_real_exp_neg_sq (show 0 < Real.pi * u t by positivity)).congr fun n => ?_
      rw [Complex.norm_exp]; congr 1
      have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [show -Real.pi / a t = -Real.pi * ((1 : ℂ) / a t) by ring]
      dsimp only [a, u]
      rw [landsberg_inv_a hp_pos ht_pos, hnc]
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
      ring
    have hsumm2 : Summable (fun n : ℤ =>
        Complex.exp (-Real.pi * ((u t : ℂ) + (((p : ℝ) / 2 : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ 2)) := by
      refine Summable.of_norm ?_
      refine (summable_real_exp_neg_sq (show 0 < Real.pi * u t by positivity)).congr fun n => ?_
      rw [Complex.norm_exp]; congr 1
      have hnc : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hnc]
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.add_im]
      ring
    have hdecomp : (∑' n : ℤ, Complex.exp (-Real.pi / a t * (n : ℂ) ^ 2)) = MainSum t + ErrSum t := by
      dsimp only [MainSum, ErrSum]
      rw [← hsumm2.tsum_add (hsumm1.sub hsumm2)]
      exact tsum_congr fun n => by ring
    dsimp only [LHS]
    rw [hpois, hdecomp]
    ring
  have heq := tendsto_nhds_unique hlim_LHS hlim_RHS
  have hp_inv_ne : ((1 / (p : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (1 / (p : ℝ)) ≠ 0 := by positivity
    exact_mod_cast this
  have hcancel : quadSum p = (Real.sqrt p : ℂ) * (1 + Complex.I) * (1 + (-Complex.I) ^ p) / 2 := by
    apply mul_left_cancel₀ hp_inv_ne
    rw [heq]; ring
  rw [hcancel]
  have hp4_cases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4_cases with h1 | h3
  · rw [if_pos h1]
    have hpow : (-Complex.I) ^ p = -Complex.I := by
      have : p = 4 * (p / 4) + 1 := by omega
      rw [this, pow_add, pow_mul, show (-Complex.I) ^ 4 = 1 by ring_nf; simp]
      simp
    rw [hpow]
    have : (1 + Complex.I) * (1 + -Complex.I) = 2 := by ring_nf; simp [Complex.I_sq]; norm_num
    rw [mul_assoc, this]; ring
  · rw [if_neg (by omega : p % 4 ≠ 1)]
    have hpow : (-Complex.I) ^ p = Complex.I := by
      have : p = 4 * (p / 4) + 3 := by omega
      rw [this, pow_add, pow_mul, show (-Complex.I) ^ 4 = 1 by ring_nf; simp]
      ring_nf; simp
    rw [hpow]
    have : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by ring_nf; simp [Complex.I_sq]
    rw [mul_assoc, this]; ring


end QuadraticSign

namespace ClassSeven

open Real Complex Filter Finset
open scoped Topology

/-! ### Part 1: Legendre symbol helpers and trigonometric identity -/

lemma legendreSym_congr (p : ℕ) [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    legendreSym p a = legendreSym p b := by
  simp only [legendreSym, h]

lemma abs_legendreSym_le_one (p : ℕ) [Fact p.Prime] (a : ℤ) :
    |(legendreSym p a : ℝ)| ≤ 1 := by
  by_cases h : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr h]; simp
  · rcases legendreSym.eq_one_or_neg_one p h with h1 | h1 <;> rw [h1] <;> norm_num

lemma legendre_neg_one_of_mod8 (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    legendreSym p (-1) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have h4 : p % 4 = 3 := by omega
  have hodd : p % 2 = 1 := by omega
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
  simp [h4, hodd]

lemma legendre_two_of_mod8 (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    legendreSym p 2 = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := by omega
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  simp [h8, hodd]

lemma legendre_sub_self (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) {r : ℕ} (hr : r ≤ p) :
    legendreSym p ((p - r : ℕ) : ℤ) = -legendreSym p (r : ℤ) := by
  have h1 : (((p - r : ℕ) : ℤ) : ZMod p) = -((r : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, Nat.cast_sub hr, ZMod.natCast_self, zero_sub, Int.cast_natCast]
  have h2 : legendreSym p ((p - r : ℕ) : ℤ) = legendreSym p (-(r : ℤ)) :=
    legendreSym_congr p (by simpa using h1)
  rw [h2, show -(r : ℤ) = (-1) * (r : ℤ) by ring, legendreSym.mul, legendre_neg_one_of_mod8 p h8]
  ring

lemma sum_legendre_Icc_eq_zero (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p r : ℝ) = 0 := by
  have hrev : ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p r : ℝ) =
      ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p ((p - r : ℕ) : ℤ) : ℝ) := by
    refine Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr
      exact ⟨p - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [Finset.mem_Icc] at hr
      rw [Nat.sub_sub_self (by omega)]
  have hneg : ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p ((p - r : ℕ) : ℤ) : ℝ) =
      -∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p r : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_Icc] at hr
    rw [legendre_sub_self p h8 (by omega)]
    push_cast
    ring
  linarith

noncomputable def sineGauss (p : ℕ) [Fact p.Prime] : ℝ :=
  ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p r : ℝ) * Real.sin (2 * π * (r : ℝ) / p)

/-- Complex exponential `e(x) = exp(2π i x)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

lemma eC_nat_mul (n : ℕ) (x : ℝ) : eC (n * x) = eC x ^ n := by
  simp only [eC, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
  congr 1; ring

lemma eC_eq_cos_add_sin_mul_I (x : ℝ) :
    eC x = (Real.cos (2 * π * x) : ℂ) + (Real.sin (2 * π * x) : ℂ) * Complex.I := by
  simp only [eC]
  rw [show (2 : ℂ) * π * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma eC_im (x : ℝ) : (eC x).im = Real.sin (2 * π * x) := by
  rw [eC_eq_cos_add_sin_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

lemma eC_re (x : ℝ) : (eC x).re = Real.cos (2 * π * x) := by
  rw [eC_eq_cos_add_sin_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  simp only [eC]
  rw [show (2 : ℂ) * π * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * π * x)

lemma sineGauss_shift (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) (a : ℤ) :
    ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p r : ℝ) * Real.sin (2 * π * (a * r : ℤ) / p) =
      (legendreSym p a : ℝ) * sineGauss p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  by_cases ha : (p : ℤ) ∣ a
  · obtain ⟨k, rfl⟩ := ha
    have hleg : legendreSym p ((p : ℤ) * k) = 0 := by
      rw [legendreSym.eq_zero_iff]; simp
    rw [hleg, Int.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have harg : 2 * π * (((p : ℤ) * k * r : ℤ) : ℝ) / p = ((k * r : ℤ) : ℝ) * (2 * π) := by
      push_cast; field_simp [hp0]
    rw [harg]
    have : Real.sin (((k * r : ℤ) : ℝ) * (2 * π)) = 0 := by
      simpa using Real.sin_add_int_mul_two_pi 0 (k * r)
    rw [this, mul_zero]
  · set a0 : ℕ := (a % (p : ℤ)).toNat
    have ha_mod_pos : 0 < a % (p : ℤ) := by
      have hnn := Int.emod_nonneg a (Int.natCast_ne_zero.mpr hp.ne_zero)
      have hne : a % (p : ℤ) ≠ 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
      omega
    have ha0_pos : 1 ≤ a0 := by omega
    have ha0_lt : a0 < p := by
      have := Int.emod_lt_of_pos a (Int.natCast_pos.mpr hp_pos); omega
    have ha0_cast : (a0 : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg (by omega)
    have hleg_a : legendreSym p a = legendreSym p (a0 : ℤ) := by
      rw [ha0_cast, legendreSym.mod]
    have ha0_ne0 : (a0 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff a0 p).mp h
      have := Nat.le_of_dvd (by omega) hd; omega
    have ha0_ne0' : ((a0 : ℤ) : ZMod p) ≠ 0 := by simpa using ha0_ne0
    have hleg_sq : (legendreSym p (a0 : ℤ) : ℝ) ^ 2 = 1 := by
      rcases legendreSym.eq_one_or_neg_one p ha0_ne0' with h | h <;> rw [h] <;> norm_num
    rw [hleg_a, sineGauss, Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => (a0 * r) % p) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Icc] at hr ⊢
      have hndvd : ¬ p ∣ a0 * r := fun h => by
        rcases hp.dvd_mul.mp h with h1 | h2
        · have := Nat.le_of_dvd (by omega) h1; omega
        · have := Nat.le_of_dvd (by omega) h2; omega
      have hpos : 0 < (a0 * r) % p := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      have hlt := Nat.mod_lt (a0 * r) hp_pos; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_Icc] at hr₁ hr₂
      have hz : (a0 : ZMod p) * (r₁ : ZMod p) = (a0 : ZMod p) * (r₂ : ZMod p) := by
        have h' : (((a0 * r₁) % p : ℕ) : ZMod p) = (((a0 * r₂) % p : ℕ) : ZMod p) := congrArg Nat.cast heq
        simpa [ZMod.natCast_mod] using h'
      have hr_eq := mul_left_cancel₀ ha0_ne0 hz
      have hmod : r₁ % p = r₂ % p := by rw [← ZMod.val_natCast, ← ZMod.val_natCast, hr_eq]
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      set v : ZMod p := (a0 : ZMod p)⁻¹ * (u : ZMod p)
      have hv0 : v ≠ 0 := by
        apply mul_ne_zero (inv_ne_zero ha0_ne0)
        intro h
        have hd := (ZMod.natCast_eq_zero_iff u p).mp h
        have := Nat.le_of_dvd (by omega) hd; omega
      have hv_pos : 1 ≤ v.val := Nat.pos_of_ne_zero (fun h => hv0 ((ZMod.val_eq_zero v).mp h))
      refine ⟨v.val, Finset.mem_Icc.mpr ⟨hv_pos, by have := v.val_lt; omega⟩, ?_⟩
      have h1 : (((a0 * v.val) : ℕ) : ZMod p) = (u : ZMod p) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        simp [v, mul_inv_cancel_left₀ ha0_ne0]
      have h2 : (((a0 * v.val) : ℕ) : ZMod p).val = (u : ZMod p).val := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast] at h2
      exact h2.trans (Nat.mod_eq_of_lt (by omega))
    · intro r _
      have hsin : Real.sin (2 * π * ((a * (r : ℤ) : ℤ) : ℝ) / p) =
          Real.sin (2 * π * ((a0 * r % p : ℕ) : ℝ) / p) := by
        have hcong : (p : ℤ) ∣ (a * (r : ℤ) - ((a0 * r % p : ℕ) : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have ha_zm : (a : ZMod p) = (a0 : ZMod p) := by
            have := congrArg (Int.cast (R := ZMod p)) ha0_cast
            simpa [ZMod.intCast_mod] using this.symm
          push_cast
          rw [ha_zm, sub_self]
        obtain ⟨k, hk⟩ := hcong
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        set m0 : ℕ := a0 * r % p
        have hkr : ((a * (r : ℤ) : ℤ) : ℝ) = (m0 : ℝ) + (p : ℝ) * (k : ℝ) := by
          have hz : a * (r : ℤ) = (m0 : ℤ) + (p : ℤ) * k := by linarith
          have hr' := congrArg (Int.cast (R := ℝ)) hz
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hr'
        have harg : 2 * π * ((a * (r : ℤ) : ℤ) : ℝ) / p =
            2 * π * (m0 : ℝ) / p + k * (2 * π) := by
          rw [hkr]; field_simp [hp0]
        rw [harg, Real.sin_add_int_mul_two_pi]
      have hleg_r : (legendreSym p (r : ℤ) : ℝ) =
          (legendreSym p (a0 : ℤ) : ℝ) * (legendreSym p ((a0 * r % p : ℕ) : ℤ) : ℝ) := by
        have h1 : legendreSym p ((a0 * r % p : ℕ) : ℤ) =
            legendreSym p (a0 : ℤ) * legendreSym p (r : ℤ) := by
          rw [← legendreSym.mul]
          exact legendreSym_congr p (by simp)
        rw [h1]; push_cast
        calc
          (legendreSym p (r : ℤ) : ℝ)
              = (legendreSym p (a0 : ℤ) : ℝ) ^ 2 * (legendreSym p (r : ℤ) : ℝ) := by
                  rw [hleg_sq, one_mul]
          _ = (legendreSym p (a0 : ℤ) : ℝ) * ((legendreSym p (a0 : ℤ) : ℝ) * (legendreSym p (r : ℤ) : ℝ)) := by
                  ring
      rw [hsin, hleg_r, mul_assoc]

noncomputable def LPartial (p : ℕ) [Fact p.Prime] (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (legendreSym p n : ℝ) / n

/-- Partial sum of `χ_p` up to `N`. -/
noncomputable def chiSum (p : ℕ) [Fact p.Prime] (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (legendreSym p n : ℝ)

lemma sum_legendre_block_eq_zero (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) (m : ℕ) :
    ∑ k ∈ Finset.range p, (legendreSym p ((m + k : ℕ) : ℤ) : ℝ) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have h0 : ∑ k ∈ Finset.range p, (legendreSym p (k : ℤ) : ℝ) = 0 := by
    have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp [sum_legendre_Icc_eq_zero p h8]
  rw [← h0]
  refine Finset.sum_bij (fun k _ => (m + k) % p) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_range] at hk₁ hk₂
    have hz : ((m + k₁ : ℕ) : ZMod p) = ((m + k₂ : ℕ) : ZMod p) := by
      have h' : (((m + k₁) % p : ℕ) : ZMod p) = (((m + k₂) % p : ℕ) : ZMod p) := congrArg Nat.cast heq
      simpa [ZMod.natCast_mod] using h'
    push_cast at hz
    have hkeq : (k₁ : ZMod p) = (k₂ : ZMod p) := add_left_cancel hz
    have hmod : k₁ % p = k₂ % p := by rw [← ZMod.val_natCast, ← ZMod.val_natCast, hkeq]
    rwa [Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hmod
  · intro u hu
    simp only [Finset.mem_range] at hu
    set v : ZMod p := (u : ZMod p) - (m : ZMod p)
    refine ⟨v.val, Finset.mem_range.mpr v.val_lt, ?_⟩
    have h1 : ((m + v.val : ℕ) : ZMod p) = (u : ZMod p) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; simp [v]
    have h2 : ((m + v.val : ℕ) : ZMod p).val = (u : ZMod p).val := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu] at h2
    exact h2
  · intro k _
    congr 1
    exact legendreSym_congr p (by simp)

lemma abs_chiSum_le (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) (N : ℕ) :
    |chiSum p N| ≤ p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hlt : N < p
    · calc
        |chiSum p N| ≤ ∑ n ∈ Finset.Icc 1 N, |(legendreSym p n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => abs_legendreSym_le_one p (n : ℤ)
        _ = (N : ℝ) := by simp
        _ ≤ (p : ℝ) := by exact_mod_cast hlt.le
    · have hge : p ≤ N := Nat.le_of_not_lt hlt
      have hsplit : chiSum p N = chiSum p (N - p) +
          ∑ k ∈ Finset.range p, (legendreSym p (((N - p + 1) + k : ℕ) : ℤ) : ℝ) := by
        simp only [chiSum]
        have hIcc : Finset.Icc 1 N = Finset.Icc 1 (N - p) ∪ Finset.Icc (N - p + 1) N := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (N - p)) (Finset.Icc (N - p + 1) N) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hIcc, Finset.sum_union hdisj]
        congr 1
        refine Finset.sum_bij (fun x _ => x - (N - p + 1)) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Icc] at hx₁ hx₂; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨N - p + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro x hx; simp only [Finset.mem_Icc] at hx
          rw [show N - p + 1 + (x - (N - p + 1)) = x by omega]
      rw [hsplit, sum_legendre_block_eq_zero p h8, add_zero]
      exact ih (N - p) (by omega)

/-- Summation by parts on `Icc (M + 1) N` against a nonincreasing nonnegative function `f`. -/
lemma abel_sum_Icc_bound (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7)
    {M N : ℕ} (hMN : M ≤ N) {f : ℕ → ℝ}
    (hf_nonneg : ∀ n, 0 ≤ f n) (hf_anti : ∀ n, M + 1 ≤ n → f (n + 1) ≤ f n) :
    |∑ n ∈ Finset.Icc (M + 1) N, (legendreSym p n : ℝ) * f n| ≤ 2 * (p : ℝ) * f (M + 1) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  by_cases hEq : M = N
  · subst hEq
    have : Finset.Icc (M + 1) M = ∅ := by ext x; simp
    rw [this, Finset.sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hp0) (hf_nonneg _)
  have hlt : M < N := Nat.lt_of_le_of_ne hMN hEq
  have hdiff : ∀ n : ℕ, 1 ≤ n → (legendreSym p n : ℝ) = chiSum p n - chiSum p (n - 1) := by
    intro n hn
    simp only [chiSum]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have habel : ∑ n ∈ Finset.Icc (M + 1) N, (legendreSym p n : ℝ) * f n =
      chiSum p N * f N - chiSum p M * f (M + 1) +
        ∑ n ∈ Finset.Icc (M + 1) (N - 1), chiSum p n * (f n - f (n + 1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M + 1 ≤ N by omega)
    clear hMN hEq hlt
    induction k with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel]
      have hEmp : Finset.Icc (M + 1) M = ∅ := by ext x; simp
      rw [hEmp, Finset.sum_empty, add_zero, hdiff (M + 1) (by omega), Nat.add_sub_cancel]
      ring
    | succ k ih =>
      have hIcc1 : Finset.Icc (M + 1) (M + 1 + (k + 1)) =
          insert (M + 1 + (k + 1)) (Finset.Icc (M + 1) (M + 1 + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc (M + 1) (M + 1 + (k + 1) - 1) =
          insert (M + 1 + k) (Finset.Icc (M + 1) (M + 1 + k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        hdiff (M + 1 + (k + 1)) (by omega)]
      have hsub : M + 1 + (k + 1) - 1 = M + 1 + k := by omega
      rw [hsub, show M + 1 + k + 1 = M + 1 + (k + 1) by omega]
      ring
  rw [habel]
  have htele : ∑ n ∈ Finset.Icc (M + 1) (N - 1), (f n - f (n + 1)) = f (M + 1) - f N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M + 1 ≤ N by omega)
    clear hMN hEq hlt habel hf_anti
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc2 : Finset.Icc (M + 1) (M + 1 + (k + 1) - 1) =
          insert (M + 1 + k) (Finset.Icc (M + 1) (M + 1 + k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        show M + 1 + k + 1 = M + 1 + (k + 1) by omega]
      ring
  have hsum_bound : |∑ n ∈ Finset.Icc (M + 1) (N - 1), chiSum p n * (f n - f (n + 1))| ≤
      (p : ℝ) * (f (M + 1) - f N) := by
    calc
      |∑ n ∈ Finset.Icc (M + 1) (N - 1), chiSum p n * (f n - f (n + 1))|
          ≤ ∑ n ∈ Finset.Icc (M + 1) (N - 1), |chiSum p n * (f n - f (n + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc (M + 1) (N - 1), (p : ℝ) * (f n - f (n + 1)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            simp only [Finset.mem_Icc] at hn
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hf_anti n hn.1))]
            exact mul_le_mul_of_nonneg_right (abs_chiSum_le p h8 n) (sub_nonneg.mpr (hf_anti n hn.1))
      _ = (p : ℝ) * ∑ n ∈ Finset.Icc (M + 1) (N - 1), (f n - f (n + 1)) := by rw [← Finset.mul_sum]
      _ = (p : ℝ) * (f (M + 1) - f N) := by rw [htele]
  have h1 : |chiSum p N * f N| ≤ (p : ℝ) * f N := by
    rw [abs_mul, abs_of_nonneg (hf_nonneg N)]
    exact mul_le_mul_of_nonneg_right (abs_chiSum_le p h8 N) (hf_nonneg N)
  have h2 : |chiSum p M * f (M + 1)| ≤ (p : ℝ) * f (M + 1) := by
    rw [abs_mul, abs_of_nonneg (hf_nonneg (M + 1))]
    exact mul_le_mul_of_nonneg_right (abs_chiSum_le p h8 M) (hf_nonneg (M + 1))
  have htri1 := abs_add_le (chiSum p N * f N - chiSum p M * f (M + 1))
    (∑ n ∈ Finset.Icc (M + 1) (N - 1), chiSum p n * (f n - f (n + 1)))
  have htri2 := abs_sub (chiSum p N * f N) (chiSum p M * f (M + 1))
  linarith

lemma cauchySeq_LPartial (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    CauchySeq (LPartial p) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (p : ℝ) / ε)
  refine ⟨N₀, fun m hm n hn => ?_⟩
  wlog hle : m ≤ n generalizing m n
  · rw [Real.dist_eq, abs_sub_comm]
    exact this n hn m hm (le_of_not_ge hle)
  rw [Real.dist_eq, abs_sub_comm]
  have hsub : LPartial p n - LPartial p m =
      ∑ k ∈ Finset.Icc (m + 1) n, (legendreSym p k : ℝ) * ((k : ℝ)⁻¹) := by
    simp only [LPartial, div_eq_mul_inv]
    have hIcc : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hIcc, Finset.sum_union hdisj]; ring
  rw [hsub]
  have hb := abel_sum_Icc_bound p h8 hle (f := fun k : ℕ => (k : ℝ)⁻¹)
    (fun k => inv_nonneg.mpr (Nat.cast_nonneg k))
    (fun k hk => inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k))
  have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hgt : 2 * (p : ℝ) / ε < ((m + 1 : ℕ) : ℝ) := by
    have : (N₀ : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show N₀ < m + 1 by omega)
    linarith
  have hlt : 2 * (p : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹) < ε := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
    exact (div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm _ _)
  exact lt_of_le_of_lt hb hlt

/-- The limit value `L(1, χ_p) = lim_{N → ∞} ∑_{n=1}^N (n/p)/n`. -/
noncomputable def LVal (p : ℕ) [Fact p.Prime] : ℝ :=
  limUnder atTop (LPartial p)

lemma tendsto_LPartial (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    Tendsto (LPartial p) atTop (𝓝 (LVal p)) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_LPartial p h8)).choose_spec |> fun h => by
    have heq : LVal p = (cauchySeq_tendsto_of_complete (cauchySeq_LPartial p h8)).choose :=
      tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, h⟩) h
    rwa [heq]

/-- Abel power series `F_p(t) = ∑' n, (n/p)/n * t^n` for `0 < t < 1`. -/
noncomputable def abelF (p : ℕ) [Fact p.Prime] (t : ℝ) : ℝ :=
  ∑' n : ℕ, (legendreSym p n : ℝ) / n * t ^ n

lemma summable_abelF (p : ℕ) [Fact p.Prime] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun n : ℕ => (legendreSym p n : ℝ) / n * t ^ n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => t ^ n)
    (summable_geometric_of_lt_one ht0 ht1) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (pow_nonneg ht0 n)]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hchi := abs_legendreSym_le_one p (n : ℤ)
    have hdiv : |(legendreSym p n : ℝ)| / |(n : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), div_le_one (by linarith)]
      linarith
    nlinarith [pow_nonneg ht0 n]

lemma abelF_eq_one_sub_mul_tsum (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    abelF p t = (1 - t) * ∑' n : ℕ, LPartial p n * t ^ n := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n, |LPartial p n| ≤ B := by
    obtain ⟨C, hC⟩ := (tendsto_LPartial p h8).bddAbove_range
    obtain ⟨D, hD⟩ := (tendsto_LPartial p h8).bddBelow_range
    refine ⟨max |C| |D| + 1, fun n => ?_⟩
    have h1 : LPartial p n ≤ C := hC ⟨n, rfl⟩
    have h2 : D ≤ LPartial p n := hD ⟨n, rfl⟩
    rw [abs_le]
    constructor <;> linarith [le_abs_self C, neg_abs_le D, le_max_left |C| |D|, le_max_right |C| |D|]
  have hsumL : Summable (fun n : ℕ => LPartial p n * t ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => B * t ^ n)
      ((summable_geometric_of_lt_one ht0 ht1).mul_left B) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 n)]
    exact mul_le_mul_of_nonneg_right (hB n) (pow_nonneg ht0 n)
  have hsumL_shift : Summable (fun n : ℕ => LPartial p n * t ^ (n + 1)) := by
    simpa [pow_succ, mul_assoc] using hsumL.mul_right t
  have hL0 : LPartial p 0 = 0 := by simp [LPartial]
  have hstep : ∀ n : ℕ, (legendreSym p ((n + 1 : ℕ) : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) * t ^ (n + 1) =
      LPartial p (n + 1) * t ^ (n + 1) - LPartial p n * t ^ (n + 1) := by
    intro n
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [LPartial]
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have h1 : abelF p t = ∑' n : ℕ, (legendreSym p ((n + 1 : ℕ) : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) * t ^ (n + 1) := by
    rw [abelF, (summable_abelF p ht0 ht1).tsum_eq_zero_add]
    simp only [Nat.cast_zero, div_zero, zero_mul, zero_add]
  have h2 : (∑' n : ℕ, LPartial p (n + 1) * t ^ (n + 1)) = ∑' n : ℕ, LPartial p n * t ^ n := by
    rw [hsumL.tsum_eq_zero_add, hL0, zero_mul, zero_add]
  have h3 : (∑' n : ℕ, LPartial p n * t ^ (n + 1)) = t * ∑' n : ℕ, LPartial p n * t ^ n := by
    simp_rw [pow_succ', ← mul_assoc, mul_comm _ t, mul_assoc]
    rw [tsum_mul_left]
  rw [h1]
  simp_rw [hstep]
  have hsum_succ : Summable (fun n : ℕ => LPartial p (n + 1) * t ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsumL
  rw [hsum_succ.tsum_sub hsumL_shift, h2, h3]
  ring

lemma tendsto_abelF (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    Tendsto (abelF p) (𝓝[<] 1) (𝓝 (LVal p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_LPartial p h8) (ε / 2) (by linarith)
  set C : ℝ := ∑ n ∈ Finset.range N₀, |LPartial p n - LVal p|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set δ : ℝ := min (1 / 2) (ε / (2 * (C + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with t ⟨htlo, ht1⟩
  have ht0 : 0 ≤ t := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  have h1t : 0 < 1 - t := by linarith
  rw [Real.dist_eq, abelF_eq_one_sub_mul_tsum p h8 ht0 ht1]
  have hgeom : (1 - t) * ∑' n : ℕ, t ^ n = 1 := by
    rw [tsum_geometric_of_lt_one ht0 ht1]; field_simp [h1t.ne']
  have hL : Summable (fun n : ℕ => LPartial p n * t ^ n) := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n, |LPartial p n| ≤ M := by
      obtain ⟨U, hU⟩ := (tendsto_LPartial p h8).bddAbove_range
      obtain ⟨L, hL'⟩ := (tendsto_LPartial p h8).bddBelow_range
      refine ⟨max |U| |L| + 1, fun n => ?_⟩
      have h1 : LPartial p n ≤ U := hU ⟨n, rfl⟩
      have h2 : L ≤ LPartial p n := hL' ⟨n, rfl⟩
      rw [abs_le]; constructor <;> linarith [le_abs_self U, neg_abs_le L, le_max_left |U| |L|, le_max_right |U| |L|]
    refine Summable.of_norm_bounded (g := fun n : ℕ => M * t ^ n)
      ((summable_geometric_of_lt_one ht0 ht1).mul_left M) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 n)]
    exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg ht0 n)
  have hV : Summable (fun n : ℕ => LVal p * t ^ n) :=
    (summable_geometric_of_lt_one ht0 ht1).mul_left (LVal p)
  have hsum_diff : Summable (fun n : ℕ => (LPartial p n - LVal p) * t ^ n) := by
    simpa [sub_mul] using hL.sub hV
  have hrew : (1 - t) * (∑' n : ℕ, LPartial p n * t ^ n) - LVal p =
      (1 - t) * ∑' n : ℕ, (LPartial p n - LVal p) * t ^ n := by
    have hsub : (∑' n : ℕ, (LPartial p n - LVal p) * t ^ n) =
        (∑' n : ℕ, LPartial p n * t ^ n) - (∑' n : ℕ, LVal p * t ^ n) := by
      simp_rw [sub_mul]; exact hL.tsum_sub hV
    rw [hsub, tsum_mul_left, mul_sub]
    have : (1 - t) * (LVal p * ∑' n : ℕ, t ^ n) = LVal p := by
      rw [← mul_assoc, mul_comm (1 - t), mul_assoc, hgeom, mul_one]
    linarith
  rw [hrew, abs_mul, abs_of_pos h1t]
  rw [← hsum_diff.sum_add_tsum_nat_add N₀]
  have hhead : |∑ n ∈ Finset.range N₀, (LPartial p n - LVal p) * t ^ n| ≤ C := by
    calc
      |∑ n ∈ Finset.range N₀, (LPartial p n - LVal p) * t ^ n|
          ≤ ∑ n ∈ Finset.range N₀, |(LPartial p n - LVal p) * t ^ n| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N₀, |LPartial p n - LVal p| := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 n)]
            have htpow : t ^ n ≤ 1 := pow_le_one₀ ht0 ht1.le
            nlinarith [abs_nonneg (LPartial p n - LVal p)]
  have htail_bound_pt : ∀ k : ℕ, |(LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)| ≤ (ε / 2) * t ^ k := by
    intro k
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 _)]
    have hk := hN₀ (k + N₀) (by omega)
    rw [Real.dist_eq] at hk
    have hpow : t ^ (k + N₀) ≤ t ^ k := by
      rw [pow_add]; nlinarith [pow_nonneg ht0 k, pow_le_one₀ ht0 ht1.le (n := N₀)]
    nlinarith [pow_nonneg ht0 (k + N₀)]
  have htail_sum : Summable (fun k : ℕ => ‖(LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa only [Real.norm_eq_abs] using htail_bound_pt k)
      ((summable_geometric_of_lt_one ht0 ht1).mul_left (ε / 2))
  have htail : |∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)| ≤
      (ε / 2) * ∑' k : ℕ, t ^ k := by
    calc
      |∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)|
          = ‖∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖(LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)‖ := norm_tsum_le_tsum_norm htail_sum
      _ ≤ ∑' k : ℕ, (ε / 2) * t ^ k :=
            htail_sum.tsum_le_tsum (fun k => by simpa only [Real.norm_eq_abs] using htail_bound_pt k)
              ((summable_geometric_of_lt_one ht0 ht1).mul_left _)
      _ = (ε / 2) * ∑' k : ℕ, t ^ k := tsum_mul_left
  have htri := abs_add_le (∑ n ∈ Finset.range N₀, (LPartial p n - LVal p) * t ^ n)
    (∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀))
  have htail_mul : (1 - t) * ((ε / 2) * ∑' k : ℕ, t ^ k) = ε / 2 := by
    rw [← mul_assoc, mul_comm (1 - t), mul_assoc, hgeom, mul_one]
  have hhead_mul : (1 - t) * C < ε / 2 := by
    have hlt1 : 1 - t < ε / (2 * (C + 1)) := lt_of_lt_of_le (by linarith) (min_le_right _ _)
    have hmul : (1 - t) * (C + 1) < ε / 2 := by
      have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (C + 1) by linarith)).mp hlt1
      linarith
    nlinarith
  calc
    (1 - t) * |∑ n ∈ Finset.range N₀, (LPartial p n - LVal p) * t ^ n +
        ∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)|
        ≤ (1 - t) * (C + (ε / 2) * ∑' k : ℕ, t ^ k) :=
          mul_le_mul_of_nonneg_left (le_trans htri (add_le_add hhead htail)) h1t.le
    _ = (1 - t) * C + (1 - t) * ((ε / 2) * ∑' k : ℕ, t ^ k) := mul_add _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

lemma one_sub_eC_mem_slitPlane {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 - eC x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.sub_re, Complex.one_re, eC_re]
  have hcos : Real.cos (2 * π * x) < 1 := by
    by_contra h
    have hge : 1 ≤ Real.cos (2 * π * x) := not_lt.mp h
    have heq : Real.cos (2 * π * x) = 1 := le_antisymm (Real.cos_le_one _) hge
    rw [Real.cos_eq_one_iff] at heq
    obtain ⟨k, hk⟩ := heq
    have hkx : (k : ℝ) = x := by nlinarith [Real.pi_pos]
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
    have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  linarith

lemma neg_log_one_sub_eC_im {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (-Complex.log (1 - eC x)).im = π / 2 - π * x := by
  rw [Complex.neg_im, Complex.log_im]
  set θ : ℝ := π * x
  have hθ0 : 0 < θ := mul_pos Real.pi_pos hx0
  have hθ1 : θ < π := by nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hfac : 1 - eC x = ((2 * Real.sin θ : ℝ) : ℂ) * Complex.exp (((θ - π / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [eC_eq_cos_add_sin_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    have h2 : 2 * π * x = 2 * θ := by simp only [θ]; ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul]
    have hsc := Real.sin_sq_add_cos_sq θ
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero]
      nlinarith
    · simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero, zero_sub]
      ring
  rw [hfac, Complex.arg_real_mul _ (by linarith), Complex.arg_exp_mul_I]
  have hmem : θ - π / 2 ∈ Set.Ioc (-π) (-π + 2 * π) := ⟨by linarith, by linarith⟩
  rw [(toIocMod_eq_self Real.two_pi_pos).mpr hmem]
  simp only [θ]; ring

lemma sineGauss_mul_LVal (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    sineGauss p * LVal p = -(π / p) * ∑ a ∈ Finset.Icc 1 (p - 1), (a : ℝ) * (legendreSym p a : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hFt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      sineGauss p * abelF p t =
        ∑ a ∈ Finset.Icc 1 (p - 1),
          (legendreSym p a : ℝ) * (-Complex.log (1 - (t : ℂ) * eC ((a : ℝ) / p))).im := by
    intro t ⟨ht0, ht1⟩
    rw [abelF, ← tsum_mul_left]
    have hterm : ∀ n : ℕ,
        sineGauss p * ((legendreSym p n : ℝ) / n * t ^ n) =
        ∑ a ∈ Finset.Icc 1 (p - 1),
          (legendreSym p a : ℝ) * (Real.sin (2 * π * (n * a : ℤ) / p) * (t ^ n / n)) := by
      intro n
      have hs := sineGauss_shift p h8 (n : ℤ)
      calc
        sineGauss p * ((legendreSym p n : ℝ) / n * t ^ n)
            = ((legendreSym p n : ℝ) * sineGauss p) * (t ^ n / n) := by ring
        _ = (∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p a : ℝ) * Real.sin (2 * π * (n * a : ℤ) / p)) * (t ^ n / n) := by
            rw [← hs]
        _ = ∑ a ∈ Finset.Icc 1 (p - 1),
              (legendreSym p a : ℝ) * (Real.sin (2 * π * (n * a : ℤ) / p) * (t ^ n / n)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hterm]
    have hsum_a : ∀ a ∈ Finset.Icc 1 (p - 1),
        Summable (fun n : ℕ => (legendreSym p a : ℝ) * (Real.sin (2 * π * (n * a : ℤ) / p) * (t ^ n / n))) := by
      intro a _
      refine Summable.of_norm_bounded (g := fun n : ℕ => t ^ n)
        (summable_geometric_of_lt_one ht0.le ht1) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg (pow_nonneg ht0.le n)]
      by_cases hn : n = 0
      · subst hn; simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hchi := abs_legendreSym_le_one p (a : ℤ)
        have hsin : |Real.sin (2 * π * (n * a : ℤ) / p)| ≤ 1 := Real.abs_sin_le_one _
        have hdiv : t ^ n / |(n : ℝ)| ≤ t ^ n := by
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
          exact div_le_self (pow_nonneg ht0.le n) hn1
        have hprod : |(legendreSym p a : ℝ)| * |Real.sin (2 * π * (n * a : ℤ) / p)| ≤ 1 := by
          nlinarith [abs_nonneg (legendreSym p a : ℝ), abs_nonneg (Real.sin (2 * π * (n * a : ℤ) / p))]
        nlinarith [pow_nonneg ht0.le n, div_nonneg (pow_nonneg ht0.le n) (abs_nonneg (n : ℝ))]
    rw [Summable.tsum_finsetSum hsum_a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_mul_left]
    congr 1
    set z : ℂ := (t : ℂ) * eC ((a : ℝ) / p)
    have hznorm : ‖z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, norm_eC, mul_one]
      exact ht1
    have hlog := Complex.hasSum_taylorSeries_neg_log hznorm
    have him : ∑' n : ℕ, (z ^ n / (n : ℂ)).im = (-Complex.log (1 - z)).im := by
      simpa only [Complex.imCLM_apply] using (Complex.imCLM.hasSum hlog).tsum_eq
    rw [← him]
    refine tsum_congr fun n => ?_
    simp only [z, mul_pow, ← eC_nat_mul]
    rw [show ((t : ℂ) ^ n * eC ((n : ℕ) * ((a : ℝ) / p))) / (n : ℂ) =
      (((t ^ n / n : ℝ) : ℂ)) * eC ((n : ℕ) * ((a : ℝ) / p)) by push_cast; ring]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, eC_im]
    rw [mul_comm]; congr 2; push_cast; ring
  have hlim_lhs : Tendsto (fun t => sineGauss p * abelF p t) (𝓝[<] 1) (𝓝 (sineGauss p * LVal p)) :=
    (tendsto_abelF p h8).const_mul (sineGauss p)
  have hlim_rhs : Tendsto
      (fun t : ℝ => ∑ a ∈ Finset.Icc 1 (p - 1),
        (legendreSym p a : ℝ) * (-Complex.log (1 - (t : ℂ) * eC ((a : ℝ) / p))).im)
      (𝓝[<] 1)
      (𝓝 (∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p a : ℝ) * (π / 2 - π * ((a : ℝ) / p)))) := by
    refine tendsto_finsetSum _ fun a ha => ?_
    simp only [Finset.mem_Icc] at ha
    have ha0 : 0 < (a : ℝ) / p := div_pos (Nat.cast_pos.mpr (by omega)) hp_pos
    have ha1 : (a : ℝ) / p < 1 := by
      rw [div_lt_one hp_pos]; exact_mod_cast (show a < p by omega)
    have hslit := one_sub_eC_mem_slitPlane ha0 ha1
    have hcont : ContinuousAt (fun t : ℝ => (-Complex.log (1 - (t : ℂ) * eC ((a : ℝ) / p))).im) 1 := by
      have h1 : ContinuousAt (fun t : ℝ => (1 : ℂ) - (t : ℂ) * eC ((a : ℝ) / p)) 1 :=
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have h2 : ContinuousAt Complex.log ((1 : ℂ) - ((1 : ℝ) : ℂ) * eC ((a : ℝ) / p)) := by
        simpa only [Complex.ofReal_one, one_mul] using continuousAt_clog hslit
      have h3 : ContinuousAt (fun t : ℝ => Complex.log ((1 : ℂ) - (t : ℂ) * eC ((a : ℝ) / p))) 1 :=
        ContinuousAt.comp (g := Complex.log) (f := fun t : ℝ => (1 : ℂ) - (t : ℂ) * eC ((a : ℝ) / p)) h2 h1
      exact Complex.continuous_im.continuousAt.comp h3.neg
    have htend : Tendsto (fun t : ℝ => (-Complex.log (1 - (t : ℂ) * eC ((a : ℝ) / p))).im)
        (𝓝[<] 1) (𝓝 (π / 2 - π * ((a : ℝ) / p))) := by
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa [one_mul, neg_log_one_sub_eC_im ha0 ha1] using h
    exact htend.const_mul _
  have heq : sineGauss p * LVal p =
      ∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p a : ℝ) * (π / 2 - π * ((a : ℝ) / p)) := by
    refine tendsto_nhds_unique (hlim_lhs.congr' ?_) hlim_rhs
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hFt t ht
  rw [heq]
  have hsum_split : ∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p a : ℝ) * (π / 2 - π * ((a : ℝ) / p)) =
      (π / 2) * ∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p a : ℝ) -
      (π / p) * ∑ a ∈ Finset.Icc 1 (p - 1), (a : ℝ) * (legendreSym p a : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => by ring
    · refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsum_split, sum_legendre_Icc_eq_zero p h8, mul_zero, zero_sub]
  ring


end ClassSeven

namespace ClassSevenForms

open Finset

/-- Reduced primitive positive definite forms of discriminant `-p`. -/
noncomputable def RedForms (p : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) p ×ˢ Finset.Icc (-(p : ℤ)) p ×ˢ Finset.Icc (1 : ℤ) p).filter fun t =>
    t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(p : ℤ) ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
      Int.gcd (Int.gcd t.1 t.2.1) t.2.2 = 1 ∧
      ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1)

/-- Positive definite integer binary quadratic form of discriminant `-p`. -/
def IsPosForm (p : ℕ) (f : ℤ × ℤ × ℤ) : Prop :=
  0 < f.1 ∧ f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(p : ℤ)

/-- Reduced positive definite form of discriminant `-p`. -/
def IsRedForm (p : ℕ) (f : ℤ × ℤ × ℤ) : Prop :=
  IsPosForm p f ∧ |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 ∧ ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1)

/-- Evaluate `a x^2 + b x y + c y^2`. -/
def evalForm (f : ℤ × ℤ × ℤ) (x y : ℤ) : ℤ := f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2

/-- Action of `M = [[α, β], [γ, δ]]` on `f = (a, b, c)`. -/
def actForm (f : ℤ × ℤ × ℤ) (α β γ δ : ℤ) : ℤ × ℤ × ℤ :=
  (evalForm f α γ,
   2 * f.1 * α * β + f.2.1 * (α * δ + β * γ) + 2 * f.2.2 * γ * δ,
   evalForm f β δ)

lemma evalForm_actForm (f : ℤ × ℤ × ℤ) (α β γ δ x y : ℤ) :
    evalForm (actForm f α β γ δ) x y = evalForm f (α * x + β * y) (γ * x + δ * y) := by
  simp only [actForm, evalForm]; ring

lemma disc_actForm (f : ℤ × ℤ × ℤ) (α β γ δ : ℤ) (hdet : α * δ - β * γ = 1) :
    (actForm f α β γ δ).2.1 ^ 2 - 4 * (actForm f α β γ δ).1 * (actForm f α β γ δ).2.2 =
      f.2.1 ^ 2 - 4 * f.1 * f.2.2 := by
  simp only [actForm, evalForm]
  have h : (2 * f.1 * α * β + f.2.1 * (α * δ + β * γ) + 2 * f.2.2 * γ * δ) ^ 2 -
      4 * (f.1 * α ^ 2 + f.2.1 * α * γ + f.2.2 * γ ^ 2) *
        (f.1 * β ^ 2 + f.2.1 * β * δ + f.2.2 * δ ^ 2) =
      (f.2.1 ^ 2 - 4 * f.1 * f.2.2) * (α * δ - β * γ) ^ 2 := by ring
  rw [h, hdet, one_pow, mul_one]

lemma actForm_comp (f : ℤ × ℤ × ℤ) (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℤ) :
    actForm (actForm f α₁ β₁ γ₁ δ₁) α₂ β₂ γ₂ δ₂ =
      actForm f (α₁ * α₂ + β₁ * γ₂) (α₁ * β₂ + β₁ * δ₂)
                (γ₁ * α₂ + δ₁ * γ₂) (γ₁ * β₂ + δ₁ * δ₂) := by
  simp only [actForm, evalForm]; ext <;> ring

lemma actForm_id (f : ℤ × ℤ × ℤ) : actForm f 1 0 0 1 = f := by
  rcases f with ⟨a, b, c⟩; simp [actForm, evalForm]

lemma actForm_neg_id (f : ℤ × ℤ × ℤ) : actForm f (-1) 0 0 (-1) = f := by
  rcases f with ⟨a, b, c⟩; simp [actForm, evalForm]

lemma actForm_inv_cancel (f : ℤ × ℤ × ℤ) (α β γ δ : ℤ) (hdet : α * δ - β * γ = 1) :
    actForm (actForm f α β γ δ) δ (-β) (-γ) α = f := by
  rw [actForm_comp]
  have h1 : α * δ + β * (-γ) = 1 := by linarith
  have h2 : α * (-β) + β * α = 0 := by ring
  have h3 : γ * δ + δ * (-γ) = 0 := by ring
  have h4 : γ * (-β) + δ * α = 1 := by linarith
  rw [h1, h2, h3, h4, actForm_id]

lemma evalForm_pos_of_posForm {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} {x y : ℤ}
    (hf : IsPosForm p f) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < evalForm f x y := by
  have hid : 4 * f.1 * evalForm f x y = (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
    simp only [evalForm]; nlinarith [hf.2]
  have hpos : 0 < (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
    rcases hxy with hx | hy
    · by_cases hy0 : y = 0
      · subst hy0; simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
        exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hf.1.ne') hx)
      · have : 0 < (p : ℤ) * y ^ 2 := mul_pos (Int.natCast_pos.mpr hp) (sq_pos_of_ne_zero hy0)
        nlinarith [sq_nonneg (2 * f.1 * x + f.2.1 * y)]
    · have : 0 < (p : ℤ) * y ^ 2 := mul_pos (Int.natCast_pos.mpr hp) (sq_pos_of_ne_zero hy)
      nlinarith [sq_nonneg (2 * f.1 * x + f.2.1 * y)]
  nlinarith [hf.1]

lemma actForm_isPosForm {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} {α β γ δ : ℤ}
    (hf : IsPosForm p f) (hdet : α * δ - β * γ = 1) :
    IsPosForm p (actForm f α β γ δ) := by
  refine ⟨?_, ?_⟩
  · have hne : α ≠ 0 ∨ γ ≠ 0 := by
      by_contra h
      have h1 : α = 0 := not_not.mp (not_or.mp h).1
      have h2 : γ = 0 := not_not.mp (not_or.mp h).2
      rw [h1, h2] at hdet; norm_num at hdet
    exact evalForm_pos_of_posForm hp hf hne
  · rw [disc_actForm f α β γ δ hdet, hf.2]

lemma isPosForm_c_pos {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} (hf : IsPosForm p f) : 0 < f.2.2 := by
  have : 4 * f.1 * f.2.2 = f.2.1 ^ 2 + (p : ℤ) := by linarith [hf.2]
  have hpz : (0 : ℤ) < p := Int.natCast_pos.mpr hp
  nlinarith [hf.1, sq_nonneg f.2.1]

lemma isPosForm_gcd_eq_one {p : ℕ} (hp : p.Prime) {f : ℤ × ℤ × ℤ} (hf : IsPosForm p f) :
    Int.gcd (Int.gcd f.1 f.2.1) f.2.2 = 1 := by
  set d : ℕ := Int.gcd (Int.gcd f.1 f.2.1) f.2.2
  have hd_ab : (d : ℤ) ∣ Int.gcd f.1 f.2.1 := Int.gcd_dvd_left _ _
  have hd_c : (d : ℤ) ∣ f.2.2 := Int.gcd_dvd_right _ _
  have hd_a : (d : ℤ) ∣ f.1 := dvd_trans hd_ab (Int.gcd_dvd_left _ _)
  have hd_b : (d : ℤ) ∣ f.2.1 := dvd_trans hd_ab (Int.gcd_dvd_right _ _)
  obtain ⟨a', ha'⟩ := hd_a
  obtain ⟨b', hb'⟩ := hd_b
  obtain ⟨c', hc'⟩ := hd_c
  have hdsq : (d : ℤ) ^ 2 ∣ (p : ℤ) := by
    refine ⟨4 * a' * c' - b' ^ 2, ?_⟩
    have := hf.2; rw [ha', hb', hc'] at this; linarith
  have hdsq_nat : d ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hdsq)
  rcases hp.eq_one_or_self_of_dvd d (dvd_trans (dvd_pow_self d (by norm_num)) hdsq_nat) with h1 | hdp
  · exact h1
  · exfalso; rw [hdp] at hdsq_nat
    have := Nat.le_of_dvd hp.pos hdsq_nat
    nlinarith [hp.two_le]

lemma mem_RedForms_iff {p : ℕ} (hp : p.Prime) (f : ℤ × ℤ × ℤ) :
    f ∈ RedForms p ↔ IsRedForm p f := by
  rcases f with ⟨a, b, c⟩
  simp only [RedForms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, IsRedForm, IsPosForm]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hdisc, hba, hac, _, hbdry⟩
    exact ⟨⟨by omega, hdisc⟩, hba, hac, hbdry⟩
  · rintro ⟨⟨ha0, hdisc⟩, hba, hac, hbdry⟩
    have hc0 : 0 < c := isPosForm_c_pos hp.pos (f := (a, b, c)) ⟨ha0, hdisc⟩
    have hgcd := isPosForm_gcd_eq_one hp (f := (a, b, c)) ⟨ha0, hdisc⟩
    have hba2 : b ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos ha0]; exact hba)
    have ha_le : a ≤ p := by
      have : 3 * a ^ 2 ≤ (p : ℤ) := by nlinarith
      nlinarith
    have hb_lo : -(p : ℤ) ≤ b := by have := abs_le.mp hba; omega
    have hb_hi : b ≤ p := by have := abs_le.mp hba; omega
    have hc_le : c ≤ p := by
      have : 4 * a * c = b ^ 2 + (p : ℤ) := by linarith
      have : 3 * a ^ 2 ≤ (p : ℤ) := by nlinarith
      have : 4 * c ≤ 4 * a * c := by nlinarith
      nlinarith
    exact ⟨⟨⟨by omega, ha_le⟩, ⟨hb_lo, hb_hi⟩, ⟨by omega, hc_le⟩⟩, hdisc, hba, hac, hgcd, hbdry⟩

/-- Every positive definite form of discriminant `-p` is `SL₂(ℤ)`-equivalent to a reduced form. -/
theorem exists_redForm_equiv {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} (hf : IsPosForm p f) :
    ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ IsRedForm p (actForm f α β γ δ) := by
  suffices ∀ (n : ℕ) (f : ℤ × ℤ × ℤ), f.1.toNat = n → IsPosForm p f →
      ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ IsRedForm p (actForm f α β γ δ) by
    exact this f.1.toNat f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hfn hf
    rcases f with ⟨a, b, c⟩
    simp only [IsPosForm] at hf
    set k : ℤ := (a - b) / (2 * a)
    set b1 : ℤ := b + 2 * a * k
    have hT_det : (1 : ℤ) * 1 - k * 0 = 1 := by ring
    set f1 := actForm (a, b, c) 1 k 0 1
    have hf1 : IsPosForm p f1 := actForm_isPosForm hp hf hT_det
    set c1 : ℤ := f1.2.2
    have hf1_eq : f1 = (a, b1, c1) := by
      simp only [f1, actForm, evalForm, b1, c1]; ext <;> ring
    have hb1_bounds : -a < b1 ∧ b1 ≤ a := by
      have h2a : 0 < 2 * a := by linarith [hf.1]
      have hrem := Int.emod_nonneg (a - b) h2a.ne'
      have hlt := Int.emod_lt_of_pos (a - b) h2a
      have hdiv := Int.mul_ediv_add_emod (a - b) (2 * a)
      have hb1_eq : b1 = a - (a - b) % (2 * a) := by simp only [b1, k]; linarith
      omega
    have hb1_abs : |b1| ≤ a := abs_le.mpr ⟨by omega, hb1_bounds.2⟩
    have hc1_pos : 0 < c1 := isPosForm_c_pos hp hf1
    by_cases hac : a ≤ c1
    · by_cases hflip : a = c1 ∧ b1 < 0
      · refine ⟨k, -1, 1, 0, by ring, ?_⟩
        have hcomp : actForm (a, b, c) k (-1) 1 0 = actForm f1 0 (-1) 1 0 := by
          simp only [f1, actForm_comp]; congr 1 <;> ring
        have hS : actForm f1 0 (-1) 1 0 = (c1, -b1, a) := by
          rw [hf1_eq]; simp only [actForm, evalForm]; ext <;> ring
        rw [hcomp, hS]
        refine ⟨⟨hc1_pos, ?_⟩, ?_, ?_, ?_⟩
        · dsimp only; have := hf1.2; rw [hf1_eq] at this; linarith
        · dsimp only; rw [abs_neg]; omega
        · dsimp only; omega
        · dsimp only; intro _; omega
      · refine ⟨1, k, 0, 1, hT_det, ?_⟩
        change IsRedForm p f1
        rw [hf1_eq]
        refine ⟨by rwa [← hf1_eq], hb1_abs, hac, ?_⟩
        dsimp only
        rintro (habs | heq)
        · rcases (abs_eq hf.1.le).mp habs with hpos | hneg <;> omega
        · by_contra hlt; exact hflip ⟨heq, not_le.mp hlt⟩
    · have hc1_lt : c1 < a := not_le.mp hac
      have hS_det : (0 : ℤ) * 0 - (-1) * 1 = 1 := by ring
      set f2 := actForm f1 0 (-1) 1 0
      have hf2 : IsPosForm p f2 := actForm_isPosForm hp hf1 hS_det
      have hf2_eq : f2 = (c1, -b1, a) := by
        simp only [f2]; rw [hf1_eq]; simp only [actForm, evalForm]; ext <;> ring
      have hlt_nat : f2.1.toNat < n := by rw [hf2_eq]; simp only; omega
      obtain ⟨α₂, β₂, γ₂, δ₂, hdet₂, hred₂⟩ := ih f2.1.toNat hlt_nat f2 rfl hf2
      refine ⟨k * α₂ + (-1) * γ₂, k * β₂ + (-1) * δ₂, α₂, β₂, ?_, ?_⟩
      · linear_combination hdet₂
      · have hcomp : actForm (a, b, c) (k * α₂ + (-1) * γ₂) (k * β₂ + (-1) * δ₂) α₂ β₂ =
            actForm f2 α₂ β₂ γ₂ δ₂ := by
          simp only [f2, f1, actForm_comp]; congr 1 <;> ring
        rw [hcomp]; exact hred₂

lemma evalForm_ge_c_of_redForm {p : ℕ} {f : ℤ × ℤ × ℤ} {x y : ℤ}
    (hf : IsRedForm p f) (hy : y ≠ 0) : f.2.2 ≤ evalForm f x y := by
  rcases f with ⟨a, b, c⟩
  simp only [IsRedForm, IsPosForm, evalForm] at hf ⊢
  have ha0 : 0 < a := hf.1.1
  have hba : |b| ≤ a := hf.2.1
  have hac : a ≤ c := hf.2.2.1
  have hxy : -(|b| * |x| * |y|) ≤ b * x * y := by
    have h1 := neg_abs_le (b * x * y); rw [abs_mul, abs_mul] at h1; exact h1
  have hba_xy : |b| * |x| * |y| ≤ a * |x| * |y| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hba (abs_nonneg x)) (abs_nonneg y)
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hx_nn : 0 ≤ |x| := abs_nonneg x
  have hy1 : 1 ≤ |y| := Int.one_le_abs hy
  have hy2_ge : 1 ≤ |y| ^ 2 := by nlinarith
  by_cases hle : |x| ≤ |y|
  · have h1 : a * |x| ^ 2 - a * |x| * |y| + a * |y| ^ 2 ≥ a := by
      have hid : a * |x| ^ 2 - a * |x| * |y| + a * |y| ^ 2 =
          a * (|y| - |x|) ^ 2 + a * |x| * |y| := by ring
      have hsq : 0 ≤ a * (|y| - |x|) ^ 2 := mul_nonneg ha0.le (sq_nonneg _)
      by_cases hx0 : |x| = 0
      · rw [hx0]; nlinarith
      · have hx1 : 1 ≤ |x| := by omega
        have hprod : 1 ≤ |x| * |y| := by nlinarith
        nlinarith
    have h2 : (c - a) * |y| ^ 2 ≥ c - a := by nlinarith
    nlinarith
  · have h1 : |y| ≤ |x| := by omega
    have h2 : 0 ≤ a * |x| * (|x| - |y|) := mul_nonneg (mul_nonneg ha0.le hx_nn) (by omega)
    have h3 : c ≤ c * |y| ^ 2 := by nlinarith
    nlinarith

lemma redForm_equiv_eq_and_unit {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {f f' : ℤ × ℤ × ℤ} {α β γ δ : ℤ}
    (hf : IsRedForm p f) (hf' : IsRedForm p f')
    (hdet : α * δ - β * γ = 1) (hact : actForm f α β γ δ = f') :
    f' = f ∧ ((α = 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 1) ∨ (α = -1 ∧ β = 0 ∧ γ = 0 ∧ δ = -1)) := by
  have hmain : ∀ {f f' : ℤ × ℤ × ℤ} {α β γ δ : ℤ},
      IsRedForm p f → IsRedForm p f' →
      α * δ - β * γ = 1 → actForm f α β γ δ = f' → f'.1 ≤ f.1 →
      f' = f ∧ ((α = 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 1) ∨ (α = -1 ∧ β = 0 ∧ γ = 0 ∧ δ = -1)) := by
    intro f f' α β γ δ hf hf' hdet hact hle
    rcases f with ⟨a, b, c⟩
    rcases f' with ⟨a', b', c'⟩
    have ha'_eq : evalForm (a, b, c) α γ = a' := by
      have := congrArg Prod.fst hact; simpa [actForm] using this
    have hb'_eq : 2 * a * α * β + b * (α * δ + β * γ) + 2 * c * γ * δ = b' := by
      have := congrArg (fun t => t.2.1) hact; simpa [actForm] using this
    have hc'_eq : evalForm (a, b, c) β δ = c' := by
      have := congrArg (fun t => t.2.2) hact; simpa [actForm] using this
    by_cases hγ : γ = 0
    · subst hγ
      have hαδ : α * δ = 1 := by linarith
      have hα_cases : (α = 1 ∧ δ = 1) ∨ (α = -1 ∧ δ = -1) :=
        Int.mul_eq_one_iff_eq_one_or_neg_one.mp hαδ
      have ha_eq : a' = a := by
        rw [← ha'_eq, evalForm]
        rcases hα_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
      have hβ0 : β = 0 := by
        have hb_rel : b' = b + 2 * a * (α * β) := by
          rcases hα_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
        have ha0 : 0 < a := hf.1.1
        have hba : |b| ≤ a := hf.2.1
        have hba' : |b'| ≤ a := by rw [← ha_eq]; exact hf'.2.1
        have hb_gt : -a < b := by
          have := abs_le.mp hba
          by_contra h
          have hneg : b = -a := by omega
          have h0 : 0 ≤ b := hf.2.2.2 (Or.inl (by rw [hneg, abs_neg, abs_of_pos ha0]))
          omega
        have hb'_gt : -a < b' := by
          have := abs_le.mp hba'
          by_contra h
          have hneg : b' = -a := by omega
          have h0 : 0 ≤ b' := hf'.2.2.2 (Or.inl (by rw [hneg, ha_eq, abs_neg, abs_of_pos ha0]))
          omega
        have hdiff : |b' - b| < 2 * a := by
          have := abs_le.mp hba; have := abs_le.mp hba'; rw [abs_lt]; omega
        have hαβ0 : α * β = 0 := by
          have h1 : |2 * a * (α * β)| < 2 * a := by
            have : b' - b = 2 * a * (α * β) := by linarith
            rwa [← this]
          rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * a)] at h1
          have h2 : |α * β| < 1 := by nlinarith
          have h3 : 0 ≤ |α * β| := abs_nonneg _
          exact abs_eq_zero.mp (by omega)
        rcases mul_eq_zero.mp hαβ0 with hα0 | hβ
        · rcases hα_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · exact hβ
      subst hβ0
      rcases hα_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [actForm_id] at hact; exact ⟨hact.symm, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · rw [actForm_neg_id] at hact; exact ⟨hact.symm, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · exfalso
      have hge := evalForm_ge_c_of_redForm (x := α) hf hγ
      dsimp only at hge hle
      have hac : a ≤ c := hf.2.2.1
      have ha_eq_c : a = c := by omega
      have ha'_eq_a : a' = a := by omega
      have ha0 : 0 < a := hf.1.1
      have hb_nn : 0 ≤ b := hf.2.2.2 (Or.inr ha_eq_c)
      have hb_pos : 0 < b := by
        by_contra h
        have hb0 : b = 0 := by omega
        have h4 : 4 * a ^ 2 = (p : ℤ) := by
          have hdisc := hf.1.2; dsimp only at hdisc; rw [hb0, ← ha_eq_c] at hdisc; nlinarith
        have h2nat : 2 ∣ p := Int.natCast_dvd_natCast.mp ⟨2 * a ^ 2, by push_cast; linarith⟩
        rcases hp.eq_one_or_self_of_dvd 2 h2nat with h1 | h2p <;> omega
      have hb_lt : b < a := by
        have hle_b : b ≤ a := (abs_le.mp hf.2.1).2
        by_contra h
        have hba : b = a := by omega
        have h3 : 3 * a ^ 2 = (p : ℤ) := by
          have hdisc := hf.1.2; dsimp only at hdisc; rw [hba, ← ha_eq_c] at hdisc; nlinarith
        have h3nat : 3 ∣ p := Int.natCast_dvd_natCast.mp ⟨a ^ 2, by push_cast; linarith⟩
        rcases hp.eq_one_or_self_of_dvd 3 h3nat with h1 | h3p <;> omega
      have hα0 : α = 0 := by
        by_contra hα_ne
        have hα1 : 1 ≤ |α| := Int.one_le_abs hα_ne
        have hγ1 : 1 ≤ |γ| := Int.one_le_abs hγ
        have hxy : -(b * |α| * |γ|) ≤ b * α * γ := by
          have h1 := neg_abs_le (b * α * γ)
          rw [abs_mul, abs_mul, abs_of_pos hb_pos] at h1; exact h1
        have hstrict : a < evalForm (a, b, c) α γ := by
          simp only [evalForm, ← ha_eq_c]
          have hsq1 : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
          have hsq2 : γ ^ 2 = |γ| ^ 2 := (sq_abs γ).symm
          have hsq_nn : 0 ≤ (|α| - |γ|) ^ 2 := sq_nonneg _
          have hprod : 1 ≤ |α| * |γ| := by nlinarith
          nlinarith
        omega
      subst hα0
      have hβγ : β * γ = -1 := by linarith
      have hb'_rel : b' = -b + 2 * a * (γ * δ) := by
        rw [← ha_eq_c] at hb'_eq
        linear_combination -hb'_eq + b * hβγ
      have hba' : |b'| ≤ a := by rw [← ha'_eq_a]; exact hf'.2.1
      have hγδ0 : γ * δ = 0 := by
        have hbounds := abs_le.mp hba'
        by_cases hpos : 1 ≤ γ * δ
        · have : 2 * a * (γ * δ) ≥ 2 * a := by nlinarith
          omega
        · by_cases hneg : γ * δ ≤ -1
          · have : 2 * a * (γ * δ) ≤ -2 * a := by nlinarith
            omega
          · omega
      have hδ0 : δ = 0 := (mul_eq_zero.mp hγδ0).resolve_left hγ
      subst hδ0
      have hb'_eq_neg : b' = -b := by linarith
      have hc'_eq_a : c' = a := by
        rw [← hc'_eq, evalForm]
        have hβ_sq : β ^ 2 = 1 := by
          rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp hβγ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
        rw [hβ_sq]; ring
      have hb'_nn : 0 ≤ b' := hf'.2.2.2 (Or.inr (show a' = c' by omega))
      omega
  by_cases hle : f'.1 ≤ f.1
  · exact hmain hf hf' hdet hact hle
  · have hdet_inv : δ * α - (-β) * (-γ) = 1 := by linarith
    have hact_inv : actForm f' δ (-β) (-γ) α = f := by
      rw [← hact]; exact actForm_inv_cancel f α β γ δ hdet
    obtain ⟨heq, hunit⟩ := hmain hf' hf hdet_inv hact_inv (by omega)
    refine ⟨heq.symm, ?_⟩
    rcases hunit with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega, by omega⟩

/-! ### Representation sets and bijection for primitive representations -/

/-- All representations `(f, (x, y))` of `n` by reduced forms of discriminant `-p`. -/
noncomputable def repSet (p n : ℕ) : Finset ((ℤ × ℤ × ℤ) × ℤ × ℤ) :=
  (RedForms p ×ˢ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ
      Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter fun t =>
    evalForm t.1 t.2.1 t.2.2 = (n : ℤ)

/-- Primitive representations `(f, (x, y))` of `n` (`gcd(x, y) = 1`). -/
noncomputable def primRepSet (p n : ℕ) : Finset ((ℤ × ℤ × ℤ) × ℤ × ℤ) :=
  (repSet p n).filter fun t => Int.gcd t.2.1 t.2.2 = 1

/-- Roots `b ∈ [0, 2n)` of `b^2 + p ≡ 0 (mod 4n)`. -/
def quadRootSet (p n : ℕ) : Finset ℕ :=
  (Finset.range (2 * n)).filter fun b => 4 * n ∣ b ^ 2 + p

lemma rep_coords_bound {p n : ℕ} (hp : p.Prime) {f : ℤ × ℤ × ℤ} {x y : ℤ}
    (hf : IsRedForm p f) (heval : evalForm f x y = (n : ℤ)) :
    |x| ≤ 2 * (n : ℤ) ∧ |y| ≤ 2 * (n : ℤ) := by
  have hmem := (mem_RedForms_iff hp f).mpr hf
  simp only [RedForms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
  have ha_le : f.1 ≤ p := hmem.1.1.2
  have hc_le : f.2.2 ≤ p := hmem.1.2.2.2
  have hpy : (p : ℤ) * y ^ 2 ≤ 4 * f.1 * (n : ℤ) := by
    have : 4 * f.1 * evalForm f x y = (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
      simp only [evalForm]; nlinarith [hf.1.2]
    rw [heval] at this; nlinarith [sq_nonneg (2 * f.1 * x + f.2.1 * y)]
  have hpx : (p : ℤ) * x ^ 2 ≤ 4 * f.2.2 * (n : ℤ) := by
    have : 4 * f.2.2 * evalForm f x y = (f.2.1 * x + 2 * f.2.2 * y) ^ 2 + (p : ℤ) * x ^ 2 := by
      simp only [evalForm]; nlinarith [hf.1.2]
    rw [heval] at this; nlinarith [sq_nonneg (f.2.1 * x + 2 * f.2.2 * y)]
  have hpz : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  have hy2 : y ^ 2 ≤ 4 * (n : ℤ) := by nlinarith
  have hx2 : x ^ 2 ≤ 4 * (n : ℤ) := by nlinarith
  constructor
  · have : |x| ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by
      rw [sq_abs]
      by_cases hn0 : n = 0
      · subst hn0; simp at hx2 ⊢; nlinarith [sq_nonneg x]
      · have hn1 : (1 : ℤ) ≤ n := by omega
        nlinarith
    nlinarith [abs_nonneg x]
  · have : |y| ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by
      rw [sq_abs]
      by_cases hn0 : n = 0
      · subst hn0; simp at hy2 ⊢; nlinarith [sq_nonneg y]
      · have hn1 : (1 : ℤ) ≤ n := by omega
        nlinarith
    nlinarith [abs_nonneg y]

lemma mem_repSet_iff {p n : ℕ} (hp : p.Prime) (t : (ℤ × ℤ × ℤ) × ℤ × ℤ) :
    t ∈ repSet p n ↔ t.1 ∈ RedForms p ∧ evalForm t.1 t.2.1 t.2.2 = (n : ℤ) := by
  simp only [repSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hf, _, _⟩, hev⟩; exact ⟨hf, hev⟩
  · rintro ⟨hf, hev⟩
    have hb := rep_coords_bound hp ((mem_RedForms_iff hp t.1).mp hf) hev
    exact ⟨⟨hf, abs_le.mp hb.1, abs_le.mp hb.2⟩, hev⟩

theorem primRepSet_card_eq_two_mul_quadRootSet_card {p n : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hn : 0 < n) :
    (primRepSet p n).card = 2 * (quadRootSet p n).card := by
  have hbez : ∀ (x y : ℤ), Int.gcd x y = 1 → ∃ β δ : ℤ, x * δ - β * y = 1 := by
    intro x y h
    refine ⟨-Int.gcdB x y, Int.gcdA x y, ?_⟩
    have := Int.gcd_eq_gcd_ab x y
    rw [h] at this; push_cast at this; linarith
  let φ : ((ℤ × ℤ × ℤ) × ℤ × ℤ) → ℕ := fun t =>
    if h : Int.gcd t.2.1 t.2.2 = 1 then
      let β := (hbez t.2.1 t.2.2 h).choose
      let δ := (hbez t.2.1 t.2.2 h).choose_spec.choose
      (((actForm t.1 t.2.1 β t.2.2 δ).2.1) % (2 * (n : ℤ))).toNat
    else 0
  have hφ_indep : ∀ (f : ℤ × ℤ × ℤ) (x y β₁ δ₁ β₂ δ₂ : ℤ),
      evalForm f x y = (n : ℤ) →
      x * δ₁ - β₁ * y = 1 → x * δ₂ - β₂ * y = 1 →
      (actForm f x β₁ y δ₁).2.1 % (2 * (n : ℤ)) =
        (actForm f x β₂ y δ₂).2.1 % (2 * (n : ℤ)) := by
    intro f x y β₁ δ₁ β₂ δ₂ hev hd1 hd2
    set k : ℤ := δ₁ * β₂ - β₁ * δ₂
    have hβ2 : β₂ = β₁ + k * x := by simp only [k]; linear_combination -β₂ * hd1 + β₁ * hd2
    have hδ2 : δ₂ = δ₁ + k * y := by simp only [k]; linear_combination -δ₂ * hd1 + δ₁ * hd2
    have hshift : (actForm f x β₂ y δ₂).2.1 = (actForm f x β₁ y δ₁).2.1 + 2 * (n : ℤ) * k := by
      rw [hβ2, hδ2]; simp only [actForm, evalForm] at hev ⊢; linear_combination 2 * k * hev
    rw [hshift]; simp [Int.add_mul_emod_self_left]
  have hφ_mem : ∀ t ∈ primRepSet p n, φ t ∈ quadRootSet p n := by
    intro t ht
    simp only [primRepSet, Finset.mem_filter, mem_repSet_iff hp] at ht
    rcases ht with ⟨⟨hf, hev⟩, hgcd⟩
    have hred := (mem_RedForms_iff hp t.1).mp hf
    simp only [φ, dif_pos hgcd]
    set β := (hbez t.2.1 t.2.2 hgcd).choose
    set δ := (hbez t.2.1 t.2.2 hgcd).choose_spec.choose
    have hdet : t.2.1 * δ - β * t.2.2 = 1 := (hbez t.2.1 t.2.2 hgcd).choose_spec.choose_spec
    set f' := actForm t.1 t.2.1 β t.2.2 δ
    have hdisc : f'.2.1 ^ 2 - 4 * (n : ℤ) * f'.2.2 = -(p : ℤ) := by
      have h1 := disc_actForm t.1 t.2.1 β t.2.2 δ hdet
      have hf1 : f'.1 = (n : ℤ) := hev
      change f'.2.1 ^ 2 - 4 * f'.1 * f'.2.2 = t.1.2.1 ^ 2 - 4 * t.1.1 * t.1.2.2 at h1
      rw [hf1, hred.1.2] at h1; exact h1
    set r : ℤ := f'.2.1 % (2 * (n : ℤ))
    have h2n_pos : (0 : ℤ) < 2 * (n : ℤ) := by omega
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ h2n_pos.ne'
    have hr_lt : r < 2 * (n : ℤ) := Int.emod_lt_of_pos _ h2n_pos
    simp only [quadRootSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hcast : ((r.toNat : ℤ)) = r := Int.toNat_of_nonneg hr_nn
    have h4n_dvd : (4 * (n : ℤ)) ∣ r ^ 2 + (p : ℤ) := by
      set q : ℤ := f'.2.1 / (2 * (n : ℤ))
      have hq : f'.2.1 = 2 * (n : ℤ) * q + r := by
        simp only [q, r]; linarith [Int.mul_ediv_add_emod f'.2.1 (2 * (n : ℤ))]
      refine ⟨f'.2.2 - (n : ℤ) * q ^ 2 - q * r, ?_⟩
      rw [hq] at hdisc; linarith
    exact Int.natCast_dvd_natCast.mp (by push_cast; rwa [hcast])
  rw [Finset.card_eq_sum_card_fiberwise hφ_mem]
  have hfiber : ∀ b ∈ quadRootSet p n, ({t ∈ primRepSet p n | φ t = b}).card = 2 := by
    intro b hb
    simp only [quadRootSet, Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hb_lt, ⟨c_nat, hc_nat⟩⟩ := hb
    have hpos : IsPosForm p ((n : ℤ), (b : ℤ), (c_nat : ℤ)) := by
      refine ⟨by omega, ?_⟩
      have hz : ((b ^ 2 + p : ℕ) : ℤ) = ((4 * n * c_nat : ℕ) : ℤ) := congrArg Nat.cast hc_nat
      push_cast at hz; linarith
    obtain ⟨α, β, γ, δ, hdet, hred⟩ := exists_redForm_equiv hp.pos hpos
    set f := actForm ((n : ℤ), (b : ℤ), (c_nat : ℤ)) α β γ δ
    have hf_mem : f ∈ RedForms p := (mem_RedForms_iff hp f).mpr hred
    have hinv_det : δ * α - (-β) * (-γ) = 1 := by linarith
    have hinv_act : actForm f δ (-β) (-γ) α = ((n : ℤ), (b : ℤ), (c_nat : ℤ)) :=
      actForm_inv_cancel ((n : ℤ), (b : ℤ), (c_nat : ℤ)) α β γ δ hdet
    set t₁ : (ℤ × ℤ × ℤ) × ℤ × ℤ := (f, (δ, -γ))
    set t₂ : (ℤ × ℤ × ℤ) × ℤ × ℤ := (f, (-δ, γ))
    have ht1_ne_t2 : t₁ ≠ t₂ := by
      intro heq
      have h1 : δ = -δ := congrArg (fun t => t.2.1) heq
      have h2 : -γ = γ := congrArg (fun t => t.2.2) heq
      have hδ0 : δ = 0 := by omega
      have hγ0 : γ = 0 := by omega
      rw [hδ0, hγ0] at hdet; norm_num at hdet
    have hgcd_d_g : Int.gcd δ (-γ) = 1 := by
      have hdvd : ((Int.gcd δ (-γ) : ℕ) : ℤ) ∣ 1 := by
        rw [← hinv_det]
        exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left δ (-γ)) α)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right δ (-γ)) (-β))
      exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd))
    have ht1_mem : t₁ ∈ ({t ∈ primRepSet p n | φ t = b} : Finset _) := by
      simp only [Finset.mem_filter, primRepSet, mem_repSet_iff hp]
      have hev1 : evalForm f δ (-γ) = (n : ℤ) := by
        have := congrArg Prod.fst hinv_act; simpa [actForm] using this
      refine ⟨⟨⟨hf_mem, hev1⟩, hgcd_d_g⟩, ?_⟩
      change (if h : Int.gcd δ (-γ) = 1 then _ else 0) = b
      rw [dif_pos hgcd_d_g]
      dsimp only
      have hmod := hφ_indep f δ (-γ)
        ((hbez δ (-γ) hgcd_d_g).choose) ((hbez δ (-γ) hgcd_d_g).choose_spec.choose)
        (-β) α hev1 ((hbez δ (-γ) hgcd_d_g).choose_spec.choose_spec) hinv_det
      rw [hmod, hinv_act]
      have hbmod : (b : ℤ) % (2 * (n : ℤ)) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hbmod]; omega
    have hgcd_neg : Int.gcd (-δ) γ = 1 := by
      have : Int.gcd (-δ) γ = Int.gcd δ (-γ) := by simp [Int.gcd]
      rw [this]; exact hgcd_d_g
    have ht2_mem : t₂ ∈ ({t ∈ primRepSet p n | φ t = b} : Finset _) := by
      simp only [Finset.mem_filter, primRepSet, mem_repSet_iff hp]
      have hinv_act2 : actForm f (-δ) β γ (-α) = ((n : ℤ), (b : ℤ), (c_nat : ℤ)) := by
        rw [← actForm_neg_id f, actForm_comp]
        convert hinv_act using 1; ring
      have hev2 : evalForm f (-δ) γ = (n : ℤ) := by
        have := congrArg Prod.fst hinv_act2; simpa [actForm] using this
      refine ⟨⟨⟨hf_mem, hev2⟩, hgcd_neg⟩, ?_⟩
      change (if h : Int.gcd (-δ) γ = 1 then _ else 0) = b
      rw [dif_pos hgcd_neg]
      dsimp only
      have hdet2 : (-δ) * (-α) - β * γ = 1 := by linarith
      have hmod := hφ_indep f (-δ) γ
        ((hbez (-δ) γ hgcd_neg).choose) ((hbez (-δ) γ hgcd_neg).choose_spec.choose)
        β (-α) hev2 ((hbez (-δ) γ hgcd_neg).choose_spec.choose_spec) hdet2
      rw [hmod, hinv_act2]
      have hbmod : (b : ℤ) % (2 * (n : ℤ)) = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hbmod]; omega
    have hset_eq : ({t ∈ primRepSet p n | φ t = b} : Finset _) = {t₁, t₂} := by
      ext t
      constructor
      · intro ht
        simp only [Finset.mem_filter, primRepSet, mem_repSet_iff hp] at ht
        rcases ht with ⟨⟨⟨hft_mem, hevt⟩, hgcd_t⟩, hφt⟩
        have hred_t := (mem_RedForms_iff hp t.1).mp hft_mem
        simp only [φ, dif_pos hgcd_t] at hφt
        set βt := (hbez t.2.1 t.2.2 hgcd_t).choose
        set δt := (hbez t.2.1 t.2.2 hgcd_t).choose_spec.choose
        have hdet_t : t.2.1 * δt - βt * t.2.2 = 1 := (hbez t.2.1 t.2.2 hgcd_t).choose_spec.choose_spec
        set ft := actForm t.1 t.2.1 βt t.2.2 δt
        have h2n_pos : (0 : ℤ) < 2 * (n : ℤ) := by omega
        have hft_mod : ft.2.1 % (2 * (n : ℤ)) = (b : ℤ) := by
          have hnn := Int.emod_nonneg ft.2.1 h2n_pos.ne'; omega
        set q : ℤ := ft.2.1 / (2 * (n : ℤ))
        have hft_b : ft.2.1 = (b : ℤ) + 2 * (n : ℤ) * q := by
          simp only [q]; linarith [Int.mul_ediv_add_emod ft.2.1 (2 * (n : ℤ))]
        set β' := βt + (-q) * t.2.1
        set δ' := δt + (-q) * t.2.2
        have hdet' : t.2.1 * δ' - β' * t.2.2 = 1 := by simp only [β', δ']; linear_combination hdet_t
        have hact' : actForm t.1 t.2.1 β' t.2.2 δ' = ((n : ℤ), (b : ℤ), (c_nat : ℤ)) := by
          have hcomp : actForm t.1 t.2.1 β' t.2.2 δ' = actForm ft 1 (-q) 0 1 := by
            simp only [ft, actForm_comp, β', δ']; congr 1 <;> ring
          have h1 : (actForm t.1 t.2.1 β' t.2.2 δ').1 = (n : ℤ) := hevt
          have h2 : (actForm t.1 t.2.1 β' t.2.2 δ').2.1 = (b : ℤ) := by
            rw [hcomp]; simp only [actForm, evalForm]
            have hft1 : ft.1 = (n : ℤ) := hevt
            rw [hft1, hft_b]; ring
          have hdisc' := disc_actForm t.1 t.2.1 β' t.2.2 δ' hdet'
          rw [h1, h2, hred_t.1.2] at hdisc'
          have h3 : (actForm t.1 t.2.1 β' t.2.2 δ').2.2 = (c_nat : ℤ) := by
            have := hpos.2; nlinarith
          exact Prod.ext h1 (Prod.ext h2 h3)
        set M11 := t.2.1 * α + β' * γ
        set M12 := t.2.1 * β + β' * δ
        set M21 := t.2.2 * α + δ' * γ
        set M22 := t.2.2 * β + δ' * δ
        have hMdet : M11 * M22 - M12 * M21 = 1 := by
          simp only [M11, M12, M21, M22]
          have : (t.2.1 * α + β' * γ) * (t.2.2 * β + δ' * δ) -
              (t.2.1 * β + β' * δ) * (t.2.2 * α + δ' * γ) =
              (t.2.1 * δ' - β' * t.2.2) * (α * δ - β * γ) := by ring
          rw [this, hdet', hdet, mul_one]
        have hMact : actForm t.1 M11 M12 M21 M22 = f := by
          simp only [f, ← hact', actForm_comp, M11, M12, M21, M22]
        obtain ⟨hf_eq, hunit⟩ := redForm_equiv_eq_and_unit hp hp3 hred_t hred hMdet hMact
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hunit with ⟨h11, h12, h21, h22⟩ | ⟨h11, h12, h21, h22⟩
        · left
          have hx : t.2.1 = δ := by
            have : M11 * δ - M12 * γ = t.2.1 * (α * δ - β * γ) := by simp only [M11, M12]; ring
            rw [h11, h12, hdet] at this; linarith
          have hy : t.2.2 = -γ := by
            have : M21 * δ - M22 * γ = t.2.2 * (α * δ - β * γ) := by simp only [M21, M22]; ring
            rw [h21, h22, hdet] at this; linarith
          exact Prod.ext hf_eq.symm (Prod.ext hx hy)
        · right
          have hx : t.2.1 = -δ := by
            have : M11 * δ - M12 * γ = t.2.1 * (α * δ - β * γ) := by simp only [M11, M12]; ring
            rw [h11, h12, hdet] at this; linarith
          have hy : t.2.2 = γ := by
            have : M21 * δ - M22 * γ = t.2.2 * (α * δ - β * γ) := by simp only [M21, M22]; ring
            rw [h21, h22, hdet] at this; linarith
          exact Prod.ext hf_eq.symm (Prod.ext hx hy)
      · intro ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact ht1_mem
        · exact ht2_mem
    rw [hset_eq, Finset.card_pair ht1_ne_t2]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Part 3b: Grouping by gcd and multiplicativity of quadratic root count -/

lemma repSet_card_eq_sum_primRepSet_card {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (repSet p n).card =
      ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), (primRepSet p (n / d ^ 2)).card := by
  have hmaps : ∀ t ∈ repSet p n, Int.gcd t.2.1 t.2.2 ∈ n.divisors.filter (fun d => d ^ 2 ∣ n) := by
    intro t ht
    rw [mem_repSet_iff hp] at ht
    set d := Int.gcd t.2.1 t.2.2
    have hne : t.2.1 ≠ 0 ∨ t.2.2 ≠ 0 := by
      by_contra h
      have hx : t.2.1 = 0 := not_not.mp (not_or.mp h).1
      have hy : t.2.2 = 0 := not_not.mp (not_or.mp h).2
      have := ht.2; rw [hx, hy] at this; simp [evalForm] at this; omega
    have hd_pos : 0 < d := by
      rcases hne with hx | hy
      · exact Nat.pos_of_ne_zero fun h => hx (Int.gcd_eq_zero_iff.mp h).1
      · exact Nat.pos_of_ne_zero fun h => hy (Int.gcd_eq_zero_iff.mp h).2
    have hdx0 : (d : ℤ) ∣ t.2.1 := Int.gcd_dvd_left t.2.1 t.2.2
    have hdy0 : (d : ℤ) ∣ t.2.2 := Int.gcd_dvd_right t.2.1 t.2.2
    obtain ⟨x', hx'⟩ := hdx0
    obtain ⟨y', hy'⟩ := hdy0
    have hev : (d : ℤ) ^ 2 * evalForm t.1 x' y' = (n : ℤ) := by
      have hscal : (d : ℤ) ^ 2 * evalForm t.1 x' y' = evalForm t.1 ((d : ℤ) * x') ((d : ℤ) * y') := by
        simp only [evalForm]; ring
      rw [hscal, ← hx', ← hy', ht.2]
    have hev_pos : 0 < evalForm t.1 x' y' := by
      have hd2_pos : (0 : ℤ) < (d : ℤ) ^ 2 := sq_pos_of_pos (Int.natCast_pos.mpr hd_pos)
      nlinarith
    have hd2_dvd : d ^ 2 ∣ n := by
      refine ⟨(evalForm t.1 x' y').toNat, ?_⟩
      have hz : ((d ^ 2 * (evalForm t.1 x' y').toNat : ℕ) : ℤ) = (n : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hev_pos.le]; exact hev
      exact_mod_cast hz.symm
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self d (by norm_num)) hd2_dvd, hn.ne'⟩, hd2_dvd⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  rcases hd with ⟨⟨_, _⟩, hd2⟩
  have hd_pos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    rw [hd0] at hd2; simp at hd2; omega
  refine Finset.card_bij (fun t _ => (t.1, (t.2.1 / (d : ℤ), t.2.2 / (d : ℤ)))) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, mem_repSet_iff hp] at ht
    rcases ht with ⟨⟨hf, hev⟩, hgcd⟩
    simp only [primRepSet, Finset.mem_filter, mem_repSet_iff hp]
    have hdx : (d : ℤ) ∣ t.2.1 := hgcd ▸ Int.gcd_dvd_left t.2.1 t.2.2
    have hdy : (d : ℤ) ∣ t.2.2 := hgcd ▸ Int.gcd_dvd_right t.2.1 t.2.2
    have hmul_x : (d : ℤ) * (t.2.1 / (d : ℤ)) = t.2.1 := Int.mul_ediv_cancel' hdx
    have hmul_y : (d : ℤ) * (t.2.2 / (d : ℤ)) = t.2.2 := Int.mul_ediv_cancel' hdy
    have hev' : evalForm t.1 (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) = ((n / d ^ 2 : ℕ) : ℤ) := by
      have h1 : (d : ℤ) ^ 2 * evalForm t.1 (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) = (n : ℤ) := by
        have hscal : (d : ℤ) ^ 2 * evalForm t.1 (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) =
            evalForm t.1 ((d : ℤ) * (t.2.1 / (d : ℤ))) ((d : ℤ) * (t.2.2 / (d : ℤ))) := by
          simp only [evalForm]; ring
        rw [hscal, hmul_x, hmul_y, hev]
      have h2 : (d : ℤ) ^ 2 * ((n / d ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hd2
      have hd2_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hd_pos.ne')
      exact mul_left_cancel₀ hd2_ne (h1.trans h2.symm)
    have hgcd' : Int.gcd (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) = 1 := by
      have h1 : Int.gcd ((d : ℤ) * (t.2.1 / (d : ℤ))) ((d : ℤ) * (t.2.2 / (d : ℤ))) =
          d * Int.gcd (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) := by
        rw [Int.gcd_mul_left]; simp
      rw [hmul_x, hmul_y, hgcd] at h1
      exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
    exact ⟨⟨hf, hev'⟩, hgcd'⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_filter] at ht₁ ht₂
    have hdx1 : (d : ℤ) ∣ t₁.2.1 := ht₁.2 ▸ Int.gcd_dvd_left _ _
    have hdy1 : (d : ℤ) ∣ t₁.2.2 := ht₁.2 ▸ Int.gcd_dvd_right _ _
    have hdx2 : (d : ℤ) ∣ t₂.2.1 := ht₂.2 ▸ Int.gcd_dvd_left _ _
    have hdy2 : (d : ℤ) ∣ t₂.2.2 := ht₂.2 ▸ Int.gcd_dvd_right _ _
    have hf_eq : t₁.1 = t₂.1 := (Prod.mk.inj heq).1
    have hxy_eq := Prod.mk.inj (Prod.mk.inj heq).2
    have hx_eq : t₁.2.1 / (d : ℤ) = t₂.2.1 / (d : ℤ) := hxy_eq.1
    have hy_eq : t₁.2.2 / (d : ℤ) = t₂.2.2 / (d : ℤ) := hxy_eq.2
    have hx : t₁.2.1 = t₂.2.1 := by
      rw [← Int.mul_ediv_cancel' hdx1, ← Int.mul_ediv_cancel' hdx2, hx_eq]
    have hy : t₁.2.2 = t₂.2.2 := by
      rw [← Int.mul_ediv_cancel' hdy1, ← Int.mul_ediv_cancel' hdy2, hy_eq]
    exact Prod.ext hf_eq (Prod.ext hx hy)
  · intro u hu
    simp only [primRepSet, Finset.mem_filter, mem_repSet_iff hp] at hu
    rcases hu with ⟨⟨hf, hev⟩, hgcd⟩
    refine ⟨(u.1, ((d : ℤ) * u.2.1, (d : ℤ) * u.2.2)), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_repSet_iff hp]
      have hev' : evalForm u.1 ((d : ℤ) * u.2.1) ((d : ℤ) * u.2.2) = (n : ℤ) := by
        have hscal : evalForm u.1 ((d : ℤ) * u.2.1) ((d : ℤ) * u.2.2) =
            (d : ℤ) ^ 2 * evalForm u.1 u.2.1 u.2.2 := by simp only [evalForm]; ring
        rw [hscal, hev]
        exact_mod_cast Nat.mul_div_cancel' hd2
      have hgcd' : Int.gcd ((d : ℤ) * u.2.1) ((d : ℤ) * u.2.2) = d := by
        rw [Int.gcd_mul_left, hgcd]; simp
      exact ⟨⟨hf, hev'⟩, hgcd'⟩
    · have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
      simp [Int.mul_ediv_cancel_left _ hd_ne]

/-- Solutions `b ∈ ZMod m` to `b^2 = -p`. -/
def quadRootZMod (p m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter fun b : ZMod m => b ^ 2 = -(p : ZMod m)

lemma two_mul_quadRootSet_card (p m : ℕ) (hm : 0 < m) :
    haveI : NeZero (4 * m) := ⟨by omega⟩
    2 * (quadRootSet p m).card = (quadRootZMod p (4 * m)).card := by
  haveI : NeZero (4 * m) := ⟨by omega⟩
  have hmaps : ∀ x ∈ quadRootZMod p (4 * m), x.val % (2 * m) ∈ quadRootSet p m := by
    intro x hx
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [quadRootSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    have hx_dvd : 4 * m ∣ x.val ^ 2 + p := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast
      rw [ZMod.natCast_zmod_val, hx, neg_add_cancel]
    have hdiff : x.val = x.val % (2 * m) + (2 * m) * (x.val / (2 * m)) :=
      (Nat.mod_add_div x.val (2 * m)).symm
    set r := x.val % (2 * m)
    set q := x.val / (2 * m)
    have hsq : x.val ^ 2 + p = (r ^ 2 + p) + 4 * m * (r * q + m * q ^ 2) := by
      rw [hdiff]; ring
    rw [hsq] at hx_dvd
    exact (Nat.dvd_add_left ⟨r * q + m * q ^ 2, rfl⟩).mp hx_dvd
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ b ∈ quadRootSet p m,
      ({x ∈ quadRootZMod p (4 * m) | x.val % (2 * m) = b}).card = 2 := by
    intro b hb
    simp only [quadRootSet, Finset.mem_filter, Finset.mem_range] at hb
    rcases hb with ⟨hb_lt, hdvd⟩
    set x₁ : ZMod (4 * m) := (b : ZMod (4 * m))
    set x₂ : ZMod (4 * m) := ((b + 2 * m : ℕ) : ZMod (4 * m))
    have hx1_val : x₁.val = b := by
      simp only [x₁, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have hx2_val : x₂.val = b + 2 * m := by
      simp only [x₂, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have hne : x₁ ≠ x₂ := by
      intro h; have := congrArg ZMod.val h; rw [hx1_val, hx2_val] at this; omega
    have hx1_sq : x₁ ^ 2 = -(p : ZMod (4 * m)) := by
      have h0 : ((b ^ 2 + p : ℕ) : ZMod (4 * m)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have h1 : x₁ ^ 2 + (p : ZMod (4 * m)) = 0 := by simpa [x₁] using h0
      exact eq_neg_of_add_eq_zero_left h1
    have hx2_sq : x₂ ^ 2 = -(p : ZMod (4 * m)) := by
      have hdvd2 : 4 * m ∣ (b + 2 * m) ^ 2 + p := by
        have : (b + 2 * m) ^ 2 + p = (b ^ 2 + p) + 4 * m * (b + m) := by ring
        rw [this]; exact dvd_add hdvd ⟨b + m, rfl⟩
      have h0 : (((b + 2 * m) ^ 2 + p : ℕ) : ZMod (4 * m)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
      have h1 : x₂ ^ 2 + (p : ZMod (4 * m)) = 0 := by simpa [x₂] using h0
      exact eq_neg_of_add_eq_zero_left h1
    have heq : ({x ∈ quadRootZMod p (4 * m) | x.val % (2 * m) = b} : Finset _) = {x₁, x₂} := by
      ext x
      simp only [Finset.mem_filter, quadRootZMod, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hmod⟩
        have hlt : x.val < 4 * m := x.val_lt
        have hq_lt : x.val / (2 * m) < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hdiv := Nat.mod_add_div x.val (2 * m)
        rw [hmod] at hdiv
        have hq : x.val / (2 * m) = 0 ∨ x.val / (2 * m) = 1 := by
          generalize hqv : x.val / (2 * m) = qv at hq_lt ⊢; omega
        rcases hq with hq0 | hq1
        · left; apply ZMod.val_injective; rw [hq0, mul_zero, add_zero] at hdiv; rw [hx1_val, hdiv]
        · right; apply ZMod.val_injective; rw [hq1, mul_one] at hdiv; rw [hx2_val, hdiv]
      · rintro (rfl | rfl)
        · exact ⟨hx1_sq, by rw [hx1_val]; exact Nat.mod_eq_of_lt hb_lt⟩
        · exact ⟨hx2_sq, by rw [hx2_val, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hb_lt⟩
    rw [heq, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma quadRootZMod_mul (p : ℕ) {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : Nat.Coprime m₁ m₂) :
    (quadRootZMod p (m₁ * m₂)).card = (quadRootZMod p m₁).card * (quadRootZMod p m₂).card := by
  let e := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
    have hmap : e (x ^ 2) = e (-(p : ZMod (m₁ * m₂))) := congrArg e hx
    simp only [map_pow, map_neg, map_natCast] at hmap
    exact ⟨congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
  · intro x₁ _ x₂ _ h; exact e.injective h
  · intro y hy
    simp only [quadRootZMod, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    simp only [map_pow, map_neg, map_natCast, e.apply_symm_apply]
    exact Prod.ext hy.1 hy.2

lemma quadRootZMod_four {p : ℕ} (h4 : p % 4 = 3) : (quadRootZMod p 4).card = 2 := by
  have hp4 : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod p 4, h4]; rfl
  have hneg : -(p : ZMod 4) = 1 := by rw [hp4]; decide
  have heq : quadRootZMod p 4 = {(1 : ZMod 4), (3 : ZMod 4)} := by
    ext x
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and, hneg,
      Finset.mem_insert, Finset.mem_singleton]
    revert x; decide
  rw [heq]; decide

lemma quadRootSet_card_of_odd {p m : ℕ} [NeZero m] (h4 : p % 4 = 3) (hodd : Odd m) :
    (quadRootSet p m).card = (quadRootZMod p m).card := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hcop : Nat.Coprime 4 m := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => by obtain ⟨k, hk⟩ := hodd; omega)).pow_left 2
  have h := two_mul_quadRootSet_card p m hm
  rw [quadRootZMod_mul p hcop, quadRootZMod_four h4] at h
  omega

lemma quadRootZMod_card_congr {p m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁ = m₂) :
    (quadRootZMod p m₁).card = (quadRootZMod p m₂).card := by
  subst h; rfl

lemma quadRootSet_card_mul {p : ℕ} (h4 : p % 4 = 3) {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcop : Nat.Coprime m₁ m₂) :
    (quadRootSet p (m₁ * m₂)).card = (quadRootSet p m₁).card * (quadRootSet p m₂).card := by
  have hodd_one : Odd m₁ ∨ Odd m₂ := by
    by_contra h
    have he1 : 2 ∣ m₁ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (not_or.mp h).1)
    have he2 : 2 ∣ m₂ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (not_or.mp h).2)
    have hd := Nat.dvd_gcd he1 he2
    rw [hcop.gcd_eq_one] at hd; omega
  have hstep : ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b → Odd b →
      (quadRootSet p (a * b)).card = (quadRootSet p a).card * (quadRootSet p b).card := by
    intro a b ha hb hcab hb_odd
    have : NeZero a := ⟨ha.ne'⟩
    have : NeZero b := ⟨hb.ne'⟩
    have : NeZero (4 * a) := ⟨by omega⟩
    have : NeZero (4 * (a * b)) := ⟨by positivity⟩
    have h4b : Nat.Coprime 4 b := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h => by obtain ⟨k, hk⟩ := hb_odd; omega)).pow_left 2
    have h4ab : Nat.Coprime (4 * a) b := h4b.mul_left hcab
    have h1 := two_mul_quadRootSet_card p (a * b) (Nat.mul_pos ha hb)
    have h2 := two_mul_quadRootSet_card p a ha
    have h3 := quadRootSet_card_of_odd (p := p) h4 hb_odd
    have hcongr : (quadRootZMod p (4 * (a * b))).card = (quadRootZMod p ((4 * a) * b)).card :=
      quadRootZMod_card_congr (mul_assoc 4 a b).symm
    have hmul := quadRootZMod_mul p h4ab
    rw [hcongr, hmul, ← h2, ← h3] at h1
    nlinarith
  rcases hodd_one with ho1 | ho2
  · rw [mul_comm, hstep hm₂ hm₁ hcop.symm ho1, mul_comm]
  · exact hstep hm₁ hm₂ hcop ho2

lemma quadRootSet_card_one {p : ℕ} (h4 : p % 4 = 3) : (quadRootSet p 1).card = 1 := by
  have h := quadRootSet_card_of_odd (p := p) (m := 1) h4 odd_one
  rw [h]
  have heq : quadRootZMod p 1 = {0} := by
    ext x
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim x 0, fun _ => Subsingleton.elim _ _⟩
  rw [heq]; simp

lemma quadRootSet_card_two_pow {p k : ℕ} (h8 : p % 8 = 7) (hk : 1 ≤ k) :
    (quadRootSet p (2 ^ k)).card = 2 := DyadicRoots.quad_count h8 hk

lemma quadRootSet_card_p {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) :
    (quadRootSet p p).card = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [quadRootSet_card_of_odd h4 (Nat.odd_iff.mpr (by omega))]
  have heq : quadRootZMod p p = {(0 : ZMod p)} := by
    ext x
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ZMod.natCast_self, neg_zero, sq_eq_zero_iff]
  rw [heq]; simp

lemma quadRootSet_card_p_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    (quadRootSet p (p ^ k)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  simp only [quadRootSet, Finset.mem_filter] at hb
  have hp2 : p ^ 2 ∣ 4 * p ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨4 * p ^ j, ?_⟩; ring
  have hp2_sum : p ^ 2 ∣ b ^ 2 + p := dvd_trans hp2 hb.2
  have hp_sum : p ∣ b ^ 2 + p := dvd_trans (dvd_pow_self p (by norm_num)) hp2_sum
  have hp_b2 : p ∣ b ^ 2 := (Nat.dvd_add_left (dvd_refl p)).mp hp_sum
  have hp_b : p ∣ b := hp.dvd_of_dvd_pow hp_b2
  obtain ⟨r, rfl⟩ := hp_b
  have hp2_b2 : p ^ 2 ∣ (p * r) ^ 2 := ⟨r ^ 2, by ring⟩
  have hp2_p : p ^ 2 ∣ p := (Nat.dvd_add_right hp2_b2).mp hp2_sum
  have := Nat.le_of_dvd hp.pos hp2_p
  nlinarith [hp.two_le]

lemma quadRootZMod_prime_odd {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h4 : p % 4 = 3) (hq2 : q ≠ 2) (hqp : q ≠ p) :
    ((quadRootZMod p q).card : ℤ) = 1 + legendreSym p q := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hrec : legendreSym q (-(p : ℤ)) = legendreSym p q := by
    have hqr := legendreSym.quadratic_reciprocity hq2 hp2 hqp
    rw [show -(p : ℤ) = (-1) * (p : ℤ) by ring, legendreSym.mul, legendreSym.at_neg_one hq2]
    have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    have h1 : (-1 : ℤ) ^ (q / 2 * (p / 2)) = (-1 : ℤ) ^ (q / 2) := by
      have hp_half : p / 2 % 2 = 1 := by omega
      rw [mul_comm, pow_mul]
      have : ((-1 : ℤ) ^ (p / 2)) = -1 := by
        rw [neg_one_pow_eq_pow_mod_two, hp_half, pow_one]
      rw [this]
    have h2 : ZMod.χ₄ q = (-1 : ℤ) ^ (q / 2) := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      have : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases this with hq1 | hq3
      · have hq2' : q / 2 % 2 = 0 := by omega
        simp [hq_odd, hq1, neg_one_pow_eq_pow_mod_two, hq2']
      · have hq2' : q / 2 % 2 = 1 := by omega
        simp [hq_odd, hq3, neg_one_pow_eq_pow_mod_two, hq2']
    have hqp_ne0 : ((p : ℤ) : ZMod q) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff p q).mp (by simpa using h)
      rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
      · exact hq.ne_one h1
      · exact hqp h2
    have hsq : legendreSym q (p : ℤ) * legendreSym q (p : ℤ) = 1 := by
      rcases legendreSym.eq_one_or_neg_one q hqp_ne0 with h | h <;> rw [h] <;> norm_num
    calc
      ZMod.χ₄ q * legendreSym q (p : ℤ)
          = (-1 : ℤ) ^ (q / 2 * (p / 2)) * legendreSym q (p : ℤ) := by rw [h2, h1]
      _ = (legendreSym p (q : ℤ) * legendreSym q (p : ℤ)) * legendreSym q (p : ℤ) := by rw [← hqr]
      _ = legendreSym p (q : ℤ) * (legendreSym q (p : ℤ) * legendreSym q (p : ℤ)) := by ring
      _ = legendreSym p (q : ℤ) := by rw [hsq, mul_one]
  have hne0 : ((-(p : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp (by simpa using neg_eq_zero.mp (by simpa using h))
    rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
    · exact hq.ne_one h1
    · exact hqp h2
  rw [← hrec]
  rcases legendreSym.eq_one_or_neg_one q hne0 with h1 | hm1
  · rw [h1]
    obtain ⟨u, hu⟩ := (legendreSym.eq_one_iff q hne0).mp h1
    have hu_sq : u ^ 2 = -(p : ZMod q) := by simpa [sq] using hu.symm
    have hu_ne0 : u ≠ 0 := fun h => hne0 (by rw [hu, h, mul_zero])
    have hu_ne_neg : u ≠ -u := by
      intro h
      have h2u : (2 : ZMod q) * u = 0 := by linear_combination h
      have h2ne : (2 : ZMod q) ≠ 0 := by
        intro h2z
        have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
        exact hq2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) hd) hq.two_le)
      exact hu_ne0 ((mul_eq_zero.mp h2u).resolve_left h2ne)
    have heq : quadRootZMod p q = {u, -u} := by
      ext x
      simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hfac : (x - u) * (x + u) = 0 := by linear_combination hx - hu_sq
        rcases mul_eq_zero.mp hfac with hs | ha
        · left; exact sub_eq_zero.mp hs
        · right; exact eq_neg_of_add_eq_zero_left ha
      · rintro (rfl | rfl)
        · exact hu_sq
        · rw [neg_sq]; exact hu_sq
    rw [heq, Finset.card_pair hu_ne_neg]; norm_num
  · rw [hm1]
    have hempty : quadRootZMod p q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hsq : IsSquare ((-(p : ℤ) : ℤ) : ZMod q) := ⟨x, by simpa [sq] using hx.symm⟩
      have := (legendreSym.eq_one_iff q hne0).mpr hsq
      omega
    rw [hempty]; simp

lemma quadRootZMod_prime_pow_hensel {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqp : q ≠ p) (hk : 1 ≤ k) :
    haveI : NeZero (q ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hq.ne_zero⟩
    haveI : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
    (quadRootZMod p (q ^ (k + 1))).card = (quadRootZMod p (q ^ k)).card := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
  haveI : NeZero (q ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hq.ne_zero⟩
  let proj : ZMod (q ^ (k + 1)) →+* ZMod (q ^ k) :=
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q ^ k))
  have hmaps : ∀ x ∈ quadRootZMod p (q ^ (k + 1)), proj x ∈ quadRootZMod p (q ^ k) := by
    intro x hx
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have := congrArg proj hx
    simpa [map_pow, map_neg, map_natCast] using this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ r ∈ quadRootZMod p (q ^ k),
      ({x ∈ quadRootZMod p (q ^ (k + 1)) | proj x = r}).card = 1 := by
    intro r hr
    simp only [quadRootZMod, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    set r0 : ℕ := r.val
    have hr0_lt : r0 < q ^ k := r.val_lt
    have hr0_dvd : q ^ k ∣ r0 ^ 2 + p := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast
      rw [ZMod.natCast_zmod_val, hr, neg_add_cancel]
    set s : ℕ := (r0 ^ 2 + p) / q ^ k
    have hs_eq : r0 ^ 2 + p = q ^ k * s := (Nat.mul_div_cancel' hr0_dvd).symm
    have h2r0_ne : ((2 * r0 : ℕ) : ZMod q) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff (2 * r0) q).mp h
      rcases hq.dvd_mul.mp hd with h2 | hr0
      · exact hq2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) h2) hq.two_le)
      · have hq_sum : q ∣ r0 ^ 2 + p := dvd_trans (dvd_pow_self q (by omega)) hr0_dvd
        have hq_r2 : q ∣ r0 ^ 2 := dvd_trans hr0 (dvd_pow_self r0 (by norm_num))
        have hq_p : q ∣ p := (Nat.dvd_add_right hq_r2).mp hq_sum
        rcases hp.eq_one_or_self_of_dvd q hq_p with h1 | h2
        · exact hq.ne_one h1
        · exact hqp h2
    set tZ : ZMod q := -(s : ZMod q) * ((2 * r0 : ℕ) : ZMod q)⁻¹
    set t0 : ℕ := tZ.val
    have ht0_lt : t0 < q := tZ.val_lt
    set lift0 : ZMod (q ^ (k + 1)) := ((r0 + t0 * q ^ k : ℕ) : ZMod (q ^ (k + 1)))
    have hcond : ∀ t : ℕ, t < q →
        (q ^ (k + 1) ∣ (r0 + t * q ^ k) ^ 2 + p ↔ t = t0) := by
      intro t ht
      have hexp : (r0 + t * q ^ k) ^ 2 + p =
          q ^ k * (s + 2 * r0 * t) + q ^ (k + 1) * (t ^ 2 * q ^ (k - 1)) := by
        have h2k : q ^ (2 * k) = q ^ (k + 1) * q ^ (k - 1) := by
          rw [← pow_add]; congr 1; omega
        calc
          (r0 + t * q ^ k) ^ 2 + p = (r0 ^ 2 + p) + 2 * r0 * t * q ^ k + t ^ 2 * (q ^ k) ^ 2 := by ring
          _ = q ^ k * s + 2 * r0 * t * q ^ k + t ^ 2 * q ^ (2 * k) := by rw [hs_eq, ← pow_mul, mul_comm k 2]
          _ = q ^ k * (s + 2 * r0 * t) + q ^ (k + 1) * (t ^ 2 * q ^ (k - 1)) := by rw [h2k]; ring
      rw [hexp, Nat.dvd_add_left ⟨t ^ 2 * q ^ (k - 1), rfl⟩,
        pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hq.pos k), ← ZMod.natCast_eq_zero_iff]
      push_cast
      constructor
      · intro h
        have ht_eq : (t : ZMod q) = tZ := by
          have hmul : ((2 * r0 : ℕ) : ZMod q) * (t : ZMod q) = -(s : ZMod q) := by
            push_cast; linear_combination h
          have := congrArg (· * ((2 * r0 : ℕ) : ZMod q)⁻¹) hmul
          simp only [tZ]
          rw [mul_comm (((2 * r0 : ℕ) : ZMod q)), mul_assoc, mul_inv_cancel₀ h2r0_ne, mul_one] at this
          exact this
        have hval : (t : ZMod q).val = tZ.val := congrArg ZMod.val ht_eq
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt ht] at hval
      · rintro rfl
        have htz : (t0 : ZMod q) = tZ := ZMod.natCast_zmod_val tZ
        rw [htz]; simp only [tZ]
        have : (2 : ZMod q) * (r0 : ZMod q) = ((2 * r0 : ℕ) : ZMod q) := by push_cast; rfl
        rw [this]
        have hmul : ((2 * r0 : ℕ) : ZMod q) * (-(s : ZMod q) * ((2 * r0 : ℕ) : ZMod q)⁻¹) = -(s : ZMod q) := by
          rw [mul_comm (-(s : ZMod q)), ← mul_assoc, mul_inv_cancel₀ h2r0_ne, one_mul]
        rw [hmul, add_neg_cancel]
    have hset : ({x ∈ quadRootZMod p (q ^ (k + 1)) | proj x = r} : Finset _) = {lift0} := by
      ext x
      simp only [Finset.mem_filter, quadRootZMod, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hx_sq, hx_proj⟩
        have hx_lt : x.val < q ^ k * q := by simpa [pow_succ] using x.val_lt
        have hx_mod : x.val % q ^ k = r0 := by
          have h1 : proj (x.val : ZMod (q ^ (k + 1))) = r := by rwa [ZMod.natCast_zmod_val]
          have h2 : (x.val : ZMod (q ^ k)) = r := by simpa [proj] using h1
          have h3 := congrArg ZMod.val h2
          rwa [ZMod.val_natCast] at h3
        set t : ℕ := x.val / q ^ k
        have ht_lt : t < q := Nat.div_lt_of_lt_mul (by linarith)
        have hx_eq : x.val = r0 + t * q ^ k := by
          have := Nat.mod_add_div x.val (q ^ k); rw [hx_mod, mul_comm] at this; exact this.symm
        have hdvd : q ^ (k + 1) ∣ (r0 + t * q ^ k) ^ 2 + p := by
          rw [← hx_eq, ← ZMod.natCast_eq_zero_iff]; push_cast
          rw [ZMod.natCast_zmod_val, hx_sq, neg_add_cancel]
        have ht_eq : t = t0 := (hcond t ht_lt).mp hdvd
        apply ZMod.val_injective
        rw [hx_eq, ht_eq]
        simp only [lift0, ZMod.val_natCast]
        have hlt_lift : r0 + t0 * q ^ k < q ^ (k + 1) := by
          rw [pow_succ]
          have : (t0 + 1) * q ^ k ≤ q * q ^ k := Nat.mul_le_mul_right _ ht0_lt
          nlinarith
        exact (Nat.mod_eq_of_lt hlt_lift).symm
      · rintro rfl
        refine ⟨?_, ?_⟩
        · have hdvd := (hcond t0 ht0_lt).mpr rfl
          have h0 : (((r0 + t0 * q ^ k) ^ 2 + p : ℕ) : ZMod (q ^ (k + 1))) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
          have h1 : lift0 ^ 2 + (p : ZMod (q ^ (k + 1))) = 0 := by simpa [lift0] using h0
          exact eq_neg_of_add_eq_zero_left h1
        · have hproj_nat : proj lift0 = ((r0 + t0 * q ^ k : ℕ) : ZMod (q ^ k)) := by
            simp only [lift0, map_natCast]
          rw [hproj_nat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
          exact ZMod.natCast_zmod_val r
    rw [hset]; simp
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_one]

lemma quadRootSet_card_odd_prime_pow {p q k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h4 : p % 4 = 3) (hq2 : q ≠ 2) (hqp : q ≠ p) (hk : 1 ≤ k) :
    ((quadRootSet p (q ^ k)).card : ℤ) = 1 + legendreSym p q := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
  have hodd : Odd (q ^ k) := Odd.pow (Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hq2))
  rw [quadRootSet_card_of_odd h4 hodd]
  have hind : ∀ j : ℕ, ∀ [NeZero (q ^ (j + 1))],
      ((quadRootZMod p (q ^ (j + 1))).card : ℤ) = 1 + legendreSym p q := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [quadRootZMod_card_congr (pow_one q)]
      exact quadRootZMod_prime_odd (p := p) (q := q) h4 hq2 hqp
    | succ j ih =>
      intro _
      have : NeZero (q ^ (j + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
      rw [quadRootZMod_prime_pow_hensel hp hq hq2 hqp (by omega : 1 ≤ j + 1)]
      exact ih
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have : NeZero (q ^ (j + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  rw [quadRootZMod_card_congr (show q ^ (1 + j) = q ^ (j + 1) by rw [add_comm])]
  exact hind j

lemma legendreSym_pow (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    legendreSym p (a ^ k) = (legendreSym p a) ^ k := by
  induction k with
  | zero => simp [legendreSym.at_one]
  | succ k ih => rw [pow_succ, pow_succ, legendreSym.mul, ih]

lemma sum_neg_one_pow_range (e : ℕ) :
    ∑ i ∈ Finset.range (e + 1), (-1 : ℤ) ^ i = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      have hpow : (-1 : ℤ) ^ (k + 1) = -1 := by rw [neg_one_pow_eq_pow_mod_two, hk1, pow_one]
      simp [hk, hk1, hpow]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      have hpow : (-1 : ℤ) ^ (k + 1) = 1 := by rw [neg_one_pow_eq_pow_mod_two, hk1, pow_zero]
      simp [hk, hk1, hpow]

lemma nat_gcd_mul_of_coprime (d a b : ℕ) (hcop : Nat.Coprime a b) :
    Nat.gcd d (a * b) = Nat.gcd d a * Nat.gcd d b := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  have hcg : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
  apply Nat.dvd_antisymm
  · have ha : Nat.gcd d (a * b) ∣ Nat.gcd (d * b) (a * b) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) b) (Nat.gcd_dvd_right _ _)
    rw [Nat.gcd_mul_right] at ha
    have hd1 : Nat.gcd d a ∣ Nat.gcd d (a * b) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left d a) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d a) b)
    have hda_pos : 0 < Nat.gcd d a := Nat.pos_of_ne_zero fun h => hd0 (Nat.gcd_eq_zero_iff.mp h).1
    have hda : Nat.gcd d (a * b) / Nat.gcd d a ∣ b :=
      (Nat.mul_dvd_mul_iff_left hda_pos).mp (by rwa [Nat.mul_div_cancel' hd1])
    have hdb : Nat.gcd d (a * b) / Nat.gcd d a ∣ Nat.gcd d b :=
      Nat.dvd_gcd (dvd_trans (Nat.div_dvd_of_dvd hd1) (Nat.gcd_dvd_left _ _)) hda
    rw [← Nat.mul_div_cancel' hd1]
    exact Nat.mul_dvd_mul_left _ hdb
  · exact hcg.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) b))
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) a))

/-- Final Part 3 theorem: `R(n) = 2 * ∑_{d | n} legendreSym p d` for all `n ≥ 1`. -/
theorem repSet_card_eq_two_mul_sum_legendre {p n : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (h8 : p % 8 = 7) (hn : 0 < n) :
    ((repSet p n).card : ℤ) = 2 * ∑ d ∈ n.divisors, legendreSym p d := by
  have hp : p.Prime := Fact.out
  have h4 : p % 4 = 3 := by omega
  set F : ℕ → ℤ := fun m =>
    ∑ d ∈ m.divisors.filter (fun d => d ^ 2 ∣ m), ((quadRootSet p (m / d ^ 2)).card : ℤ)
  set G : ℕ → ℤ := fun m => ∑ d ∈ m.divisors, legendreSym p d
  have hLHS : ((repSet p n).card : ℤ) = 2 * F n := by
    rw [repSet_card_eq_sum_primRepSet_card hp hn]
    simp only [F, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 0 < d := by
      by_contra h
      have hd0 : d = 0 := by omega
      rw [hd0] at hd; simp at hd
    have hq_pos : 0 < n / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hn hd.2) (pow_pos hd_pos 2)
    rw [primRepSet_card_eq_two_mul_quadRootSet_card hp hp3 hq_pos]
    push_cast; rfl
  rw [hLHS]; congr 1
  have hF_mul : ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b → F (a * b) = F a * F b := by
    intro a b ha hb hcop
    dsimp only [F]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun (xy : ℕ × ℕ) _ => xy.1 * xy.2) ?_ ?_ ?_ ?_).symm
    · intro xy hxy
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hxy ⊢
      rcases hxy with ⟨⟨⟨h1, _⟩, h1sq⟩, ⟨⟨h2, _⟩, h2sq⟩⟩
      exact ⟨⟨mul_dvd_mul h1 h2, (Nat.mul_pos ha hb).ne'⟩, by rw [mul_pow]; exact mul_dvd_mul h1sq h2sq⟩
    · intro xy₁ hxy₁ xy₂ hxy₂ heq
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hxy₁ hxy₂
      have hc1 : Nat.Coprime xy₁.1 xy₂.2 := hcop.coprime_dvd_left hxy₁.1.1.1 |>.coprime_dvd_right hxy₂.2.1.1
      have hc2 : Nat.Coprime xy₂.1 xy₁.2 := hcop.coprime_dvd_left hxy₂.1.1.1 |>.coprime_dvd_right hxy₁.2.1.1
      have hd1 : xy₁.1 ∣ xy₂.1 := hc1.dvd_of_dvd_mul_right ⟨xy₁.2, heq.symm⟩
      have hd2 : xy₂.1 ∣ xy₁.1 := hc2.dvd_of_dvd_mul_right ⟨xy₂.2, heq⟩
      have h1 : xy₁.1 = xy₂.1 := Nat.dvd_antisymm hd1 hd2
      have hpos1 : 0 < xy₁.1 := Nat.pos_of_dvd_of_pos hxy₁.1.1.1 ha
      have h2 : xy₁.2 = xy₂.2 := Nat.eq_of_mul_eq_mul_left hpos1 (h1 ▸ heq)
      exact Prod.ext h1 h2
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      set d₁ := Nat.gcd d a
      set d₂ := Nat.gcd d b
      have hd_eq : d = d₁ * d₂ := by
        have := nat_gcd_mul_of_coprime d a b hcop
        rw [Nat.gcd_eq_left hd.1.1] at this; exact this
      have hd1_sq : d₁ ^ 2 ∣ a := by
        have h1 : d₁ ^ 2 ∣ a * b := dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d a) 2) hd.2
        have hc : Nat.Coprime (d₁ ^ 2) b := (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).pow_left 2
        exact hc.dvd_of_dvd_mul_right h1
      have hd2_sq : d₂ ^ 2 ∣ b := by
        have h2 : d₂ ^ 2 ∣ a * b := dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d b) 2) hd.2
        have hc : Nat.Coprime (d₂ ^ 2) a := (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right d b)).pow_left 2
        exact hc.dvd_of_dvd_mul_left h2
      refine ⟨(d₁, d₂), ?_, hd_eq.symm⟩
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨Nat.gcd_dvd_right d a, ha.ne'⟩, hd1_sq⟩, ⟨⟨Nat.gcd_dvd_right d b, hb.ne'⟩, hd2_sq⟩⟩
    · intro xy hxy
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hxy
      rcases hxy with ⟨⟨⟨h1, _⟩, h1sq⟩, ⟨⟨h2, _⟩, h2sq⟩⟩
      have hdiv_eq : a * b / (xy.1 * xy.2) ^ 2 = (a / xy.1 ^ 2) * (b / xy.2 ^ 2) := by
        rw [mul_pow]
        have h1pos : 0 < xy.1 ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos h1 ha) 2
        have h2pos : 0 < xy.2 ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos h2 hb) 2
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos h1pos h2pos) (by
          rw [Nat.mul_div_cancel' (mul_dvd_mul h1sq h2sq)]
          calc
            a * b = (xy.1 ^ 2 * (a / xy.1 ^ 2)) * (xy.2 ^ 2 * (b / xy.2 ^ 2)) := by
              rw [Nat.mul_div_cancel' h1sq, Nat.mul_div_cancel' h2sq]
            _ = xy.1 ^ 2 * xy.2 ^ 2 * (a / xy.1 ^ 2 * (b / xy.2 ^ 2)) := by ring)
      have hqa : 0 < a / xy.1 ^ 2 := Nat.div_pos (Nat.le_of_dvd ha h1sq) (pow_pos (Nat.pos_of_dvd_of_pos h1 ha) 2)
      have hqb : 0 < b / xy.2 ^ 2 := Nat.div_pos (Nat.le_of_dvd hb h2sq) (pow_pos (Nat.pos_of_dvd_of_pos h2 hb) 2)
      have hqcop : Nat.Coprime (a / xy.1 ^ 2) (b / xy.2 ^ 2) :=
        hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1sq) |>.coprime_dvd_right (Nat.div_dvd_of_dvd h2sq)
      rw [hdiv_eq, quadRootSet_card_mul h4 hqa hqb hqcop]; push_cast; rfl
  have hG_mul : ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b → G (a * b) = G a * G b := by
    intro a b ha hb hcop
    dsimp only [G]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun (xy : ℕ × ℕ) _ => xy.1 * xy.2) ?_ ?_ ?_ ?_).symm
    · intro xy hxy
      simp only [Finset.mem_product, Nat.mem_divisors] at hxy ⊢
      exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, (Nat.mul_pos ha hb).ne'⟩
    · intro xy₁ hxy₁ xy₂ hxy₂ heq
      simp only [Finset.mem_product, Nat.mem_divisors] at hxy₁ hxy₂
      have hc1 : Nat.Coprime xy₁.1 xy₂.2 := hcop.coprime_dvd_left hxy₁.1.1 |>.coprime_dvd_right hxy₂.2.1
      have hc2 : Nat.Coprime xy₂.1 xy₁.2 := hcop.coprime_dvd_left hxy₂.1.1 |>.coprime_dvd_right hxy₁.2.1
      have h1 : xy₁.1 = xy₂.1 := Nat.dvd_antisymm
        (hc1.dvd_of_dvd_mul_right ⟨xy₁.2, heq.symm⟩) (hc2.dvd_of_dvd_mul_right ⟨xy₂.2, heq⟩)
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hxy₁.1.1 ha) (h1 ▸ heq))
    · intro d hd
      simp only [Nat.mem_divisors] at hd
      refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
      · simp only [Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right d a, ha.ne'⟩, ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩
      · have := nat_gcd_mul_of_coprime d a b hcop
        rw [Nat.gcd_eq_left hd.1] at this; exact this.symm
    · intro xy _
      rw [Nat.cast_mul, legendreSym.mul]
  have hFG_pp : ∀ (q e : ℕ), q.Prime → F (q ^ e) = G (q ^ e) := by
    intro q e hq
    haveI : Fact q.Prime := ⟨hq⟩
    have hG_val : G (q ^ e) = ∑ i ∈ Finset.range (e + 1), (legendreSym p q) ^ i := by
      simp only [G, Nat.divisors_prime_pow hq, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, legendreSym_pow]
    have hF_val : F (q ^ e) = ∑ j ∈ Finset.range (e / 2 + 1), ((quadRootSet p (q ^ (e - 2 * j))).card : ℤ) := by
      simp only [F]
      refine (Finset.sum_bij (fun j _ => q ^ j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        simp only [Finset.mem_range, Finset.mem_filter, Nat.mem_divisors] at hj ⊢
        refine ⟨⟨pow_dvd_pow q (by omega), (pow_pos hq.pos e).ne'⟩, ?_⟩
        rw [← pow_mul, mul_comm]; exact pow_dvd_pow q (by omega)
      · intro j₁ _ j₂ _ heq
        exact Nat.pow_right_injective hq.two_le heq
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd.1.1
        have h2j : 2 * j ≤ e := by
          have hd2 : q ^ (2 * j) ∣ q ^ e := by
            have := hd.2; rw [← pow_mul, mul_comm] at this; exact this
          exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hd2
        exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      · intro j hj
        simp only [Finset.mem_range] at hj
        have hdiv : q ^ e / (q ^ j) ^ 2 = q ^ (e - 2 * j) := by
          rw [← pow_mul, mul_comm j 2]; exact Nat.pow_div (by omega) hq.pos
        rw [hdiv]
    rw [hF_val, hG_val]
    by_cases hq2 : q = 2
    · subst hq2
      have hleg2 : legendreSym p ((2 : ℕ) : ℤ) = 1 := by
        exact ClassSeven.legendre_two_of_mod8 p h8
      rw [hleg2]
      have hRHS' : ∑ i ∈ Finset.range (e + 1), (1 : ℤ) ^ i = (e + 1 : ℤ) := by simp
      rw [hRHS']
      by_cases hev : e % 2 = 0
      · rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self,
          show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4]
        have hrest : ∑ j ∈ Finset.range (e / 2), ((quadRootSet p (2 ^ (e - 2 * j))).card : ℤ) =
            ∑ _j ∈ Finset.range (e / 2), (2 : ℤ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_range] at hj
          rw [quadRootSet_card_two_pow h8 (by omega)]; norm_num
        rw [hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; omega
      · have hrest : ∑ j ∈ Finset.range (e / 2 + 1), ((quadRootSet p (2 ^ (e - 2 * j))).card : ℤ) =
            ∑ _j ∈ Finset.range (e / 2 + 1), (2 : ℤ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_range] at hj
          rw [quadRootSet_card_two_pow h8 (by omega)]; norm_num
        rw [hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; omega
    · by_cases hqp : q = p
      · rcases hqp with rfl
        have hlegp : legendreSym q (q : ℤ) = 0 := by rw [legendreSym.eq_zero_iff]; simp
        rw [hlegp]
        have hRHS' : ∑ i ∈ Finset.range (e + 1), (0 : ℤ) ^ i = 1 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ hi; simp [zero_pow hi]
          · intro h; simp at h
        have hLHS' : ∑ j ∈ Finset.range (e / 2 + 1), ((quadRootSet q (q ^ (e - 2 * j))).card : ℤ) = 1 := by
          rw [Finset.sum_eq_single (e / 2)]
          · by_cases hev : e % 2 = 0
            · rw [show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4]; simp
            · rw [show e - 2 * (e / 2) = 1 by omega, pow_one, quadRootSet_card_p hq h4]; simp
          · intro j hj hne
            simp only [Finset.mem_range] at hj
            rw [quadRootSet_card_p_pow hq (by omega)]; simp
          · intro h; simp at h
        rw [hLHS', hRHS']
      · have hq_ne0 : ((q : ℤ) : ZMod p) ≠ 0 := by
          intro h
          have hd := (ZMod.natCast_eq_zero_iff q p).mp (by simpa using h)
          rcases hq.eq_one_or_self_of_dvd p hd with h1 | h2
          · exact hp.ne_one h1
          · exact hqp h2.symm
        rcases legendreSym.eq_one_or_neg_one p hq_ne0 with h1 | hm1
        · rw [h1]
          have hRHS' : ∑ i ∈ Finset.range (e + 1), (1 : ℤ) ^ i = (e + 1 : ℤ) := by simp
          rw [hRHS']
          by_cases hev : e % 2 = 0
          · rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self,
              show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4]
            have hrest : ∑ j ∈ Finset.range (e / 2), ((quadRootSet p (q ^ (e - 2 * j))).card : ℤ) =
                ∑ _j ∈ Finset.range (e / 2), (2 : ℤ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [Finset.mem_range] at hj
              rw [quadRootSet_card_odd_prime_pow h4 hq2 hqp (by omega), h1]; norm_num
            rw [hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; omega
          · have hrest : ∑ j ∈ Finset.range (e / 2 + 1), ((quadRootSet p (q ^ (e - 2 * j))).card : ℤ) =
                ∑ _j ∈ Finset.range (e / 2 + 1), (2 : ℤ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [Finset.mem_range] at hj
              rw [quadRootSet_card_odd_prime_pow h4 hq2 hqp (by omega), h1]; norm_num
            rw [hrest, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; omega
        · rw [hm1, sum_neg_one_pow_range]
          split_ifs with hev
          · rw [Finset.sum_eq_single (e / 2)]
            · rw [show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4]; simp
            · intro j hj hne
              simp only [Finset.mem_range] at hj
              rw [quadRootSet_card_odd_prime_pow h4 hq2 hqp (by omega), hm1]; norm_num
            · intro h; simp at h
          · refine Finset.sum_eq_zero fun j hj => ?_
            simp only [Finset.mem_range] at hj
            rw [quadRootSet_card_odd_prime_pow h4 hq2 hqp (by omega), hm1]; norm_num
  clear hLHS
  have hmain : ∀ k : ℕ, 0 < k → F k = G k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk1 : k = 1
      · subst hk1; simpa using hFG_pp 2 0 Nat.prime_two
      · set q := k.minFac
        have hq : q.Prime := Nat.minFac_prime hk1
        set e := k.factorization q
        have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hq hk.ne' (Nat.minFac_dvd k)
        have hqe_dvd : q ^ e ∣ k := Nat.ordProj_dvd k q
        set m := k / q ^ e
        have hkm : k = q ^ e * m := (Nat.mul_div_cancel' hqe_dvd).symm
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hk hqe_dvd) (pow_pos hq.pos e)
        have hcop : Nat.Coprime (q ^ e) m := by
          refine Nat.Coprime.pow_left e (hq.coprime_iff_not_dvd.mpr fun hqm => ?_)
          have hqe1 : q ^ (e + 1) ∣ k := by
            obtain ⟨r, hr⟩ := hqm; refine ⟨r, ?_⟩; rw [hkm, hr, pow_succ]; ring
          have hle := (hq.pow_dvd_iff_le_factorization hk.ne').mp hqe1
          omega
        have hm_lt : m < k := by
          have hqe_gt : 1 < q ^ e := one_lt_pow₀ hq.one_lt he_pos.ne'
          nlinarith
        rw [hkm, hF_mul (pow_pos hq.pos e) hm_pos hcop, hG_mul (pow_pos hq.pos e) hm_pos hcop,
          hFG_pp q e hq, ih m hm_lt hm_pos]
  exact hmain n hn

end ClassSevenForms

open scoped Real BigOperators
open Filter Topology

namespace ClassSevenEllipse

/-! ### Step 4A: Hyperbola asymptotic for ∑_{n=1}^X R(n) / X → 2 * L(1, χ) -/

lemma floor_div_approx (X d : ℕ) (hd : 0 < d) :
    |(((X / d : ℕ) : ℝ)) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : (X / d : ℕ) * d ≤ X := Nat.div_mul_le_self X d
  have h2 : X < ((X / d : ℕ) + 1) * d := by
    have := Nat.lt_div_mul_add (a := X) hd
    linarith
  have h1R : ((X / d : ℕ) : ℝ) * (d : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
  have h2R : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h2
  have hle1 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr h1R
  have hlt2 : (X : ℝ) / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr h2R
  rw [abs_le]
  constructor <;> linarith

lemma sum_Icc_sum_divisors_eq (X : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, f d =
      ∑ d ∈ Finset.Icc 1 X, f d * ((X / d : ℕ) : ℝ) := by
  calc
    ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, f d
        = ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X, if d ∣ n then f d else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          simp only [Finset.mem_Icc] at hn
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hdn, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn.1, le_trans (Nat.le_of_dvd hn.1 hdn) hn.2⟩, hdn⟩
          · rintro ⟨_, hdn⟩
            exact ⟨hdn, by omega⟩
    _ = ∑ d ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, if d ∣ n then f d else 0 :=
          Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 X, f d * ((X / d : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          simp only [Finset.mem_Icc] at hd
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          have hcard : (Finset.filter (fun n => d ∣ n) (Finset.Icc 1 X)).card = X / d := by
            have hIcc : (Finset.Icc 1 (X / d)).card = X / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
            rw [← hIcc]
            refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
            · intro n hn
              simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd.1, Nat.div_le_div_right hn.1.2⟩
            · intro n₁ hn₁ n₂ hn₂ heq
              simp only [Finset.mem_filter] at hn₁ hn₂
              rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
            · intro k hk
              simp only [Finset.mem_Icc] at hk
              refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd.1⟩
              simp only [Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨by nlinarith [hd.1, hk.1],
                le_trans (Nat.mul_le_mul_left d hk.2) (Nat.mul_div_le X d)⟩, dvd_mul_right d k⟩
          rw [hcard]

lemma tendsto_hyperbola_sum {p : ℕ} [Fact p.Prime]
    (LVal : ℝ)
    (hL : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (legendreSym p n : ℝ) / (n : ℝ)) atTop (𝓝 LVal))
    (habel : ∀ {M N : ℕ} {f : ℕ → ℝ}, M < N →
      (∀ n, M + 1 ≤ n → n ≤ N → 0 ≤ f n) →
      (∀ n, M + 1 ≤ n → n + 1 ≤ N → f (n + 1) ≤ f n) →
      |∑ n ∈ Finset.Icc (M + 1) N, (legendreSym p n : ℝ) * f n| ≤ 2 * (p : ℝ) * f (M + 1)) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Icc 1 X, (2 : ℝ) * ∑ d ∈ n.divisors, (legendreSym p d : ℝ)) / (X : ℝ))
      atTop (𝓝 (2 * LVal)) := by
  have hsqrt_tendsto : Tendsto (fun X : ℕ => Nat.sqrt X) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * b, fun n hn => ?_⟩
    exact Nat.le_sqrt.mpr hn
  have hL_sqrt : Tendsto (fun X : ℕ =>
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (legendreSym p d : ℝ) / (d : ℝ)) atTop (𝓝 LVal) :=
    hL.comp hsqrt_tendsto
  have hdiff_zero : Tendsto (fun X : ℕ =>
      (∑ d ∈ Finset.Icc 1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (legendreSym p d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    have hbound : ∀ X : ℕ, 1 ≤ X →
        |(∑ d ∈ Finset.Icc 1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
          ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (legendreSym p d : ℝ) / (d : ℝ)| ≤
        (2 * (p : ℝ) + 1) / Real.sqrt (X : ℝ) := by
      intro X hX
      set M := Nat.sqrt X
      have hMX : M ≤ X := Nat.sqrt_le_self X
      have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg M) (Nat.cast_nonneg X), sq]
        exact_mod_cast Nat.sqrt_le X
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
      have hsplit : ∑ d ∈ Finset.Icc 1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) =
          (∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) +
          (∑ d ∈ Finset.Icc (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) := by
        have hunion : Finset.Icc 1 X = Finset.Icc 1 M ∪ Finset.Icc (M + 1) X := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hunion, Finset.sum_union]
        rw [Finset.disjoint_left]
        intro d hd1 hd2; simp only [Finset.mem_Icc] at hd1 hd2; omega
      have hhead : |∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
          (X : ℝ) * ∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) / (d : ℝ)| ≤ (M : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc
          |∑ d ∈ Finset.Icc 1 M, ((legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
              (X : ℝ) * ((legendreSym p d : ℝ) / (d : ℝ)))|
              ≤ ∑ d ∈ Finset.Icc 1 M, |(legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
                  (X : ℝ) * ((legendreSym p d : ℝ) / (d : ℝ))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              simp only [Finset.mem_Icc] at hd
              have hfac : (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
                  (X : ℝ) * ((legendreSym p d : ℝ) / (d : ℝ)) =
                  (legendreSym p d : ℝ) * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) := by ring
              rw [hfac, abs_mul]
              have hleg : |(legendreSym p d : ℝ)| ≤ 1 := by
                by_cases h0 : ((d : ℤ) : ZMod p) = 0
                · rw [(legendreSym.eq_zero_iff p d).mpr h0]; norm_num
                · rcases legendreSym.eq_one_or_neg_one p h0 with h | h <;> rw [h] <;> norm_num
              have hfl := floor_div_approx X d hd.1
              nlinarith [abs_nonneg (legendreSym p d : ℝ), abs_nonneg (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ))]
          _ = (M : ℝ) := by simp
      have htail : |∑ d ∈ Finset.Icc (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)| ≤
          2 * (p : ℝ) * Real.sqrt (X : ℝ) := by
        by_cases hlt : M < X
        · have hb := habel hlt (f := fun d => ((X / d : ℕ) : ℝ))
            (fun d _ _ => Nat.cast_nonneg _)
            (fun d _ _ => Nat.cast_le.mpr (Nat.div_le_div_left (by omega) (by omega)))
          have hdiv_le : ((X / (M + 1) : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
            have hM1 : Real.sqrt (X : ℝ) < (M + 1 : ℝ) := by
              rw [Real.sqrt_lt' (by positivity), sq]
              have := Nat.lt_succ_sqrt X
              exact_mod_cast this
            have hle1 : ((X / (M + 1) : ℕ) : ℝ) ≤ (X : ℝ) / (M + 1 : ℝ) := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self X (M + 1)
            have hle2 : (X : ℝ) / (M + 1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              calc
                (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg X)).symm
                _ ≤ Real.sqrt (X : ℝ) * (M + 1 : ℝ) := by nlinarith
            exact le_trans hle1 hle2
          have hp_nn : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
          exact le_trans hb (mul_le_mul_of_nonneg_left hdiv_le hp_nn)
        · have hempty : Finset.Icc (M + 1) X = ∅ := by
            rw [Finset.Icc_eq_empty_iff]; omega
          rw [hempty, Finset.sum_empty, abs_zero]
          positivity
      have hrew : (∑ d ∈ Finset.Icc 1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
          ∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) / (d : ℝ) =
          ((∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
            (X : ℝ) * ∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) / (d : ℝ)) +
          (∑ d ∈ Finset.Icc (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ))) / (X : ℝ) := by
        rw [hsplit]; field_simp [hX_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hX_pos]
      calc
        |(∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
            (X : ℝ) * ∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) / (d : ℝ)) +
          (∑ d ∈ Finset.Icc (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ))| / (X : ℝ)
            ≤ (|∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
                (X : ℝ) * ∑ d ∈ Finset.Icc 1 M, (legendreSym p d : ℝ) / (d : ℝ)| +
              |∑ d ∈ Finset.Icc (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)|) / (X : ℝ) := by
              gcongr; exact abs_add_le _ _
        _ ≤ ((M : ℝ) + 2 * (p : ℝ) * Real.sqrt (X : ℝ)) / (X : ℝ) := by gcongr
        _ ≤ (Real.sqrt (X : ℝ) + 2 * (p : ℝ) * Real.sqrt (X : ℝ)) / (X : ℝ) := by gcongr
        _ = (2 * (p : ℝ) + 1) / Real.sqrt (X : ℝ) := by
            rw [div_eq_div_iff hX_pos.ne' hsqrt_pos.ne']
            have hXeq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg X)
            linear_combination (2 * (p : ℝ) + 1) * hXeq
    have hrhs : Tendsto (fun X : ℕ => (2 * (p : ℝ) + 1) / Real.sqrt (X : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := 2 * (p : ℝ) + 1)).div_atTop hsq
    refine squeeze_zero_norm' (a := fun X : ℕ => (2 * (p : ℝ) + 1) / Real.sqrt (X : ℝ)) ?_ hrhs
    filter_upwards [eventually_ge_atTop 1] with X hX
    exact hbound X hX
  have hsum_tendsto : Tendsto (fun X : ℕ =>
      (∑ d ∈ Finset.Icc 1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ))
      atTop (𝓝 LVal) := by
    have := hdiff_zero.add hL_sqrt
    simpa [sub_add_cancel] using this
  have h2 := hsum_tendsto.const_mul (2 : ℝ)
  refine h2.congr fun X => ?_
  rw [← Finset.mul_sum, sum_Icc_sum_divisors_eq, mul_div_assoc]

/-! ### Step 4B: 1D Riemann sum on ellipses → 2π / √p per reduced form -/

lemma card_int_Icc_real_approx {u v : ℝ} (huv : u ≤ v) :
    |((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℝ) - (v - u)| ≤ 1 := by
  by_cases hle : ⌈u⌉ ≤ ⌊v⌋
  · have hcard : ((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℝ) = (⌊v⌋ : ℝ) - (⌈u⌉ : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ ⌊v⌋ + 1 - ⌈u⌉ := by omega
      have hz : ((⌊v⌋ + 1 - ⌈u⌉).toNat : ℤ) = ⌊v⌋ + 1 - ⌈u⌉ := Int.toNat_of_nonneg hnn
      have hr : (((⌊v⌋ + 1 - ⌈u⌉).toNat : ℕ) : ℝ) = ((⌊v⌋ + 1 - ⌈u⌉ : ℤ) : ℝ) := by
        exact_mod_cast hz
      rw [hr]; push_cast; ring
    rw [hcard]
    have h1 : (⌊v⌋ : ℝ) ≤ v := Int.floor_le v
    have h2 : v - 1 < (⌊v⌋ : ℝ) := by linarith [Int.lt_floor_add_one v]
    have h3 : u ≤ (⌈u⌉ : ℝ) := Int.le_ceil u
    have h4 : (⌈u⌉ : ℝ) < u + 1 := Int.ceil_lt_add_one u
    rw [abs_le]; constructor <;> linarith
  · have hlt : ⌊v⌋ < ⌈u⌉ := not_le.mp hle
    have hempty : Finset.Icc ⌈u⌉ ⌊v⌋ = ∅ := Finset.Icc_eq_empty_of_lt hlt
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr huv)]
    have h1 : (⌊v⌋ : ℝ) + 1 ≤ (⌈u⌉ : ℝ) := by exact_mod_cast hlt
    have h2 : v < (⌊v⌋ : ℝ) + 1 := Int.lt_floor_add_one v
    have h3 : (⌈u⌉ : ℝ) < u + 1 := Int.ceil_lt_add_one u
    linarith

lemma integral_sqrt_one_sub_sq_zero_one :
    ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) = π / 4 := by
  have hfull : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) = π / 2 := integral_sqrt_one_sub_sq
  have hcont : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  have heven : ∫ t in (-1 : ℝ)..0, Real.sqrt (1 - t ^ 2) = ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) := by
    have := intervalIntegral.integral_comp_neg (f := fun t : ℝ => Real.sqrt (1 - t ^ 2)) (a := 0) (b := 1)
    simpa [neg_sq] using this.symm
  linarith

lemma riemann_sqrt_one_sub_sq_approx {R : ℝ} (hR : 1 ≤ R) :
    |(1 / R) * ∑ y ∈ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ),
        Real.sqrt (1 - ((y : ℝ) / R) ^ 2) - π / 2| ≤ 1 / R := by
  set Y : ℕ := ⌊R⌋₊
  set g : ℝ → ℝ := fun t => Real.sqrt (1 - t ^ 2)
  have hR_pos : 0 < R := by linarith
  have hcont : Continuous g := Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hg_anti : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → g t ≤ g s := by
    intro s t hs hst
    apply Real.sqrt_le_sqrt
    nlinarith
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => Real.sqrt_nonneg _
  have hY_le : (Y : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hR_lt : R < (Y + 1 : ℝ) := Nat.lt_floor_add_one R
  -- Step 1: Lower bound π / 4 ≤ (1 / R) * ∑_{k=0}^Y g(k / R)
  have hlower : π / 4 ≤ (1 / R) * ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) := by
    have hstep : ∀ k ∈ Finset.range (Y + 1),
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t ≤ (1 / R) * g ((k : ℝ) / R) := by
      intro k _
      have hab : (k : ℝ) / R ≤ ((k + 1 : ℕ) : ℝ) / R := by
        apply div_le_div_of_nonneg_right _ hR_pos.le; push_cast; linarith
      have hbd : ∀ t ∈ Set.Icc ((k : ℝ) / R) (((k + 1 : ℕ) : ℝ) / R), g t ≤ g ((k : ℝ) / R) := by
        intro t ht
        exact hg_anti (div_nonneg (Nat.cast_nonneg k) hR_pos.le) ht.1
      calc
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t
            ≤ ∫ _t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g ((k : ℝ) / R) := by
              refine intervalIntegral.integral_mono_on hab
                (hcont.intervalIntegrable _ _) intervalIntegrable_const hbd
        _ = (((k + 1 : ℕ) : ℝ) / R - (k : ℝ) / R) * g ((k : ℝ) / R) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = (1 / R) * g ((k : ℝ) / R) := by push_cast; ring
    have hsum_int : ∑ k ∈ Finset.range (Y + 1),
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t =
        ∫ t in (0 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t := by
      have htel := intervalIntegral.sum_integral_adjacent_intervals
        (f := g) (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ) / R) (n := Y + 1)
        (fun k _ => hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      simpa using htel
    have hge_int : π / 4 ≤ ∫ t in (0 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t := by
      rw [← integral_sqrt_one_sub_sq_zero_one]
      have h1le : (1 : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) / R := by
        rw [one_le_div hR_pos]; exact_mod_cast hR_lt.le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) 1 (((Y + 1 : ℕ) : ℝ) / R))
      have htail_nn : 0 ≤ ∫ t in (1 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t :=
        intervalIntegral.integral_nonneg h1le fun t _ => hg_nn t
      linarith
    calc
      π / 4 ≤ ∫ t in (0 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t := hge_int
      _ = ∑ k ∈ Finset.range (Y + 1), ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t :=
          hsum_int.symm
      _ ≤ ∑ k ∈ Finset.range (Y + 1), (1 / R) * g ((k : ℝ) / R) := Finset.sum_le_sum hstep
      _ = (1 / R) * ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) := (Finset.mul_sum _ _ _).symm
  -- Step 2: Upper bound (1 / R) * ∑_{k=0}^Y g(k / R) ≤ π / 4 + 1 / R
  have hupper : (1 / R) * ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) ≤ π / 4 + 1 / R := by
    have hsplit0 : ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) =
        g 0 + ∑ k ∈ Finset.range Y, g (((k + 1 : ℕ) : ℝ) / R) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hg0 : g 0 = 1 := by simp [g]
    have hstep : ∀ k ∈ Finset.range Y,
        (1 / R) * g (((k + 1 : ℕ) : ℝ) / R) ≤
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t := by
      intro k _
      have hab : (k : ℝ) / R ≤ ((k + 1 : ℕ) : ℝ) / R := by
        apply div_le_div_of_nonneg_right _ hR_pos.le; push_cast; linarith
      have hbd : ∀ t ∈ Set.Icc ((k : ℝ) / R) (((k + 1 : ℕ) : ℝ) / R),
          g (((k + 1 : ℕ) : ℝ) / R) ≤ g t := by
        intro t ht
        exact hg_anti (le_trans (div_nonneg (Nat.cast_nonneg k) hR_pos.le) ht.1) ht.2
      calc
        (1 / R) * g (((k + 1 : ℕ) : ℝ) / R)
            = (((k + 1 : ℕ) : ℝ) / R - (k : ℝ) / R) * g (((k + 1 : ℕ) : ℝ) / R) := by
              push_cast; ring
        _ = ∫ _t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g (((k + 1 : ℕ) : ℝ) / R) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t :=
              intervalIntegral.integral_mono_on hab intervalIntegrable_const
                (hcont.intervalIntegrable _ _) hbd
    have hsum_int : ∑ k ∈ Finset.range Y,
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t =
        ∫ t in (0 : ℝ)..((Y : ℝ) / R), g t := by
      have htel := intervalIntegral.sum_integral_adjacent_intervals
        (f := g) (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ) / R) (n := Y)
        (fun k _ => hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      simpa using htel
    have hle_int : ∫ t in (0 : ℝ)..((Y : ℝ) / R), g t ≤ π / 4 := by
      rw [← integral_sqrt_one_sub_sq_zero_one]
      have hY1 : (Y : ℝ) / R ≤ 1 := (div_le_one hR_pos).mpr hY_le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 ((Y : ℝ) / R))
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) ((Y : ℝ) / R) 1)
      have htail_nn : 0 ≤ ∫ t in ((Y : ℝ) / R)..1, g t :=
        intervalIntegral.integral_nonneg hY1 fun t _ => hg_nn t
      linarith
    have hsum_le : (1 / R) * ∑ k ∈ Finset.range Y, g (((k + 1 : ℕ) : ℝ) / R) ≤ π / 4 := by
      calc
        (1 / R) * ∑ k ∈ Finset.range Y, g (((k + 1 : ℕ) : ℝ) / R)
            = ∑ k ∈ Finset.range Y, (1 / R) * g (((k + 1 : ℕ) : ℝ) / R) := Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.range Y, ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t :=
            Finset.sum_le_sum hstep
        _ = ∫ t in (0 : ℝ)..((Y : ℝ) / R), g t := hsum_int
        _ ≤ π / 4 := hle_int
    rw [hsplit0, hg0, mul_add, mul_one]
    linarith
  -- Step 3: Pair negative and positive y
  have hsym : ∑ y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ), g ((y : ℝ) / R) =
      2 * (∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R)) - 1 := by
    have hunion : Finset.Icc (-(Y : ℤ)) (Y : ℤ) =
        Finset.Icc (-(Y : ℤ)) (-1) ∪ Finset.Icc (0 : ℤ) (Y : ℤ) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(Y : ℤ)) (-1)) (Finset.Icc (0 : ℤ) (Y : ℤ)) := by
      rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
    have hpos : ∑ y ∈ Finset.Icc (0 : ℤ) (Y : ℤ), g ((y : ℝ) / R) =
        ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) := by
      refine Finset.sum_bij (fun y _ => y.toNat) ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_Icc, Finset.mem_range] at hy ⊢; omega
      · intro y₁ hy₁ y₂ hy₂ heq; simp only [Finset.mem_Icc] at hy₁ hy₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        refine ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro y hy; simp only [Finset.mem_Icc] at hy
        have : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy.1
        rw [this]
    have hneg : ∑ y ∈ Finset.Icc (-(Y : ℤ)) (-1), g ((y : ℝ) / R) =
        ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) - 1 := by
      have h0 : ∑ k ∈ Finset.range (Y + 1), g ((k : ℝ) / R) =
          1 + ∑ k ∈ Finset.Icc 1 Y, g ((k : ℝ) / R) := by
        rw [Finset.sum_range_succ']
        have hg0 : g ((0 : ℕ) / R) = 1 := by simp [g]
        rw [hg0, add_comm]
        congr 1
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
          exact ⟨k - 1, by omega, by omega⟩
        · intro k _; rfl
      rw [h0, add_sub_cancel_left]
      refine Finset.sum_bij (fun y _ => (-y).toNat) ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
      · intro y₁ hy₁ y₂ hy₂ heq; simp only [Finset.mem_Icc] at hy₁ hy₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        refine ⟨-(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro y hy; simp only [Finset.mem_Icc] at hy
        have : (((-y).toNat : ℕ) : ℝ) = -(y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [this, neg_div]
        simp only [g, neg_sq]
    rw [hpos, hneg]; ring
  rw [hsym, mul_sub, mul_one, ← mul_assoc, mul_comm (1 / R) 2, mul_assoc]
  rw [abs_le]; constructor <;> linarith

/-- Boxed ellipse set of lattice points `(x, y)` with `a*x^2 + b*x*y + c*y^2 ≤ X`. -/
noncomputable def ellipseBox (a b c : ℤ) (X : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-2 * (X : ℤ)) (2 * (X : ℤ)) ×ˢ Finset.Icc (-2 * (X : ℤ)) (2 * (X : ℤ))).filter
    (fun xy : ℤ × ℤ => a * xy.1 ^ 2 + b * xy.1 * xy.2 + c * xy.2 ^ 2 ≤ (X : ℤ))

lemma ellipseBox_card_fiber_eq {p : ℕ} {a b c : ℤ} {X : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = -(p : ℤ))
    (hba : |b| ≤ a) (hac : a ≤ c) (hXp : p ≤ X) :
    (ellipseBox a b c X).card =
      ∑ y ∈ Finset.Icc (-(⌊Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))⌋₊ : ℤ))
        (⌊Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))⌋₊ : ℤ),
        (Finset.Icc
          ⌈(-(b : ℝ) * (y : ℝ) - Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌉
          ⌊(-(b : ℝ) * (y : ℝ) + Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌋).card := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have ha_pos : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hX1 : 1 ≤ X := le_trans hp hXp
  have h4a_le_p : (a : ℤ) ≤ (p : ℤ) := by
    have hb2 : b ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha])
    nlinarith
  set R : ℝ := Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 4 * (a : ℝ) * (X : ℝ) / (p : ℝ) := Real.sq_sqrt (by positivity)
  set Y : ℕ := ⌊R⌋₊
  have hY_le : (Y : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hmaps : ∀ xy ∈ ellipseBox a b c X, xy.2 ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ) := by
    intro xy hxy
    simp only [ellipseBox, Finset.mem_filter] at hxy
    have hcs : (2 * a * xy.1 + b * xy.2) ^ 2 + (p : ℤ) * xy.2 ^ 2 ≤ 4 * a * (X : ℤ) := by
      nlinarith [hxy.2, hdisc]
    have hpy : (p : ℝ) * (xy.2 : ℝ) ^ 2 ≤ 4 * (a : ℝ) * (X : ℝ) := by
      have h1 : (p : ℤ) * xy.2 ^ 2 ≤ 4 * a * (X : ℤ) := by nlinarith [sq_nonneg (2 * a * xy.1 + b * xy.2)]
      exact_mod_cast h1
    have hy_sq : (xy.2 : ℝ) ^ 2 ≤ R ^ 2 := by rw [hR_sq, le_div_iff₀ hp_pos]; linarith
    have hy_abs : |(xy.2 : ℝ)| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR_pos.le]; exact Real.sqrt_le_sqrt hy_sq
    have hy_nat : xy.2.natAbs ≤ Y := by
      refine Nat.le_floor ?_
      have : (xy.2.natAbs : ℝ) = |(xy.2 : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      linarith
    simp only [Finset.mem_Icc]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [Finset.mem_Icc] at hy
  have hy_abs : |(y : ℝ)| ≤ R := by
    have : |(y : ℝ)| ≤ (Y : ℝ) := abs_le.mpr ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
    linarith
  have hdisc_nn : 0 ≤ 4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2 := by
    have hsq : (y : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hy_abs]
    rw [hR_sq, le_div_iff₀ hp_pos] at hsq; linarith
  set D := Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
  set u := (-(b : ℝ) * (y : ℝ) - D) / (2 * (a : ℝ))
  set v := (-(b : ℝ) * (y : ℝ) + D) / (2 * (a : ℝ))
  refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
  · intro xy hxy
    simp only [Finset.mem_filter, ellipseBox] at hxy
    rcases hxy with ⟨⟨_, hev⟩, rfl⟩
    have hcs : (2 * (a : ℝ) * (xy.1 : ℝ) + (b : ℝ) * (xy.2 : ℝ)) ^ 2 ≤ D ^ 2 := by
      rw [Real.sq_sqrt hdisc_nn]
      have hz : (2 * a * xy.1 + b * xy.2) ^ 2 + (p : ℤ) * xy.2 ^ 2 ≤ 4 * a * (X : ℤ) := by
        nlinarith [hev, hdisc]
      have hr : (2 * (a : ℝ) * (xy.1 : ℝ) + (b : ℝ) * (xy.2 : ℝ)) ^ 2 +
          (p : ℝ) * (xy.2 : ℝ) ^ 2 ≤ 4 * (a : ℝ) * (X : ℝ) := by exact_mod_cast hz
      linarith
    have habs : |2 * (a : ℝ) * (xy.1 : ℝ) + (b : ℝ) * (xy.2 : ℝ)| ≤ D :=
      abs_le_of_sq_le_sq hcs (Real.sqrt_nonneg _)
    have hbounds := abs_le.mp habs
    have hu : u ≤ (xy.1 : ℝ) := by rw [div_le_iff₀ (by linarith)]; linarith
    have hv : (xy.1 : ℝ) ≤ v := by rw [le_div_iff₀ (by linarith)]; linarith
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hu, Int.le_floor.mpr hv⟩
  · intro xy₁ hxy₁ xy₂ hxy₂ heq
    simp only [Finset.mem_filter] at hxy₁ hxy₂
    exact Prod.ext heq (hxy₁.2.trans hxy₂.2.symm)
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    have hu : u ≤ (x : ℝ) := le_trans (Int.le_ceil u) (Int.cast_le.mpr hx.1)
    have hv : (x : ℝ) ≤ v := le_trans (Int.cast_le.mpr hx.2) (Int.floor_le v)
    have hlin1 : -D ≤ 2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ) := by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (a : ℝ))).mp hu; linarith
    have hlin2 : 2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ) ≤ D := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (a : ℝ))).mp hv; linarith
    have hcsR : (2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ)) ^ 2 + (p : ℝ) * (y : ℝ) ^ 2 ≤
        4 * (a : ℝ) * (X : ℝ) := by
      have hsq : (2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ)) ^ 2 ≤ D ^ 2 := by
        nlinarith only [hlin1, hlin2]
      rw [Real.sq_sqrt hdisc_nn] at hsq; linarith
    have hcsZ : (2 * a * x + b * y) ^ 2 + (p : ℤ) * y ^ 2 ≤ 4 * a * (X : ℤ) := by exact_mod_cast hcsR
    have hev : a * x ^ 2 + b * x * y + c * y ^ 2 ≤ (X : ℤ) := by
      nlinarith only [hcsZ, hdisc, ha]
    have hX1Z : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast hX1
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
    have hy_box : -2 * (X : ℤ) ≤ y ∧ y ≤ 2 * (X : ℤ) := by
      have hy2 : y ^ 2 ≤ 4 * (X : ℤ) := by
        have h1 : (p : ℤ) * y ^ 2 ≤ 4 * a * (X : ℤ) := by
          nlinarith only [hcsZ, sq_nonneg (2 * a * x + b * y)]
        nlinarith only [h1, h4a_le_p, hpZ, hX1Z]
      have h4X : 4 * (X : ℤ) ≤ (2 * (X : ℤ)) ^ 2 := by nlinarith only [hX1Z]
      exact abs_le.mp (abs_le_of_sq_le_sq (le_trans hy2 h4X) (by omega))
    have hx_box : -2 * (X : ℤ) ≤ x ∧ x ≤ 2 * (X : ℤ) := by
      have haX : (1 : ℤ) ≤ a * (X : ℤ) := by nlinarith only [ha, hX1Z]
      have hlinZ : (2 * a * x + b * y) ^ 2 ≤ (2 * a * (X : ℤ)) ^ 2 := by
        have h1 : (2 * a * x + b * y) ^ 2 ≤ 4 * a * (X : ℤ) := by
          nlinarith only [hcsZ, hpZ, sq_nonneg y]
        have h2 : 4 * a * (X : ℤ) ≤ (2 * a * (X : ℤ)) ^ 2 := by nlinarith only [haX]
        exact le_trans h1 h2
      have hlin_abs : |2 * a * x + b * y| ≤ 2 * a * (X : ℤ) :=
        abs_le_of_sq_le_sq hlinZ (by nlinarith only [ha, hX1Z])
      have hlin_b := abs_le.mp hlin_abs
      have hby : |b * y| ≤ 2 * a * (X : ℤ) := by
        rw [abs_mul]
        have hyabs : |y| ≤ 2 * (X : ℤ) := abs_le.mpr hy_box
        have hmul := mul_le_mul hba hyabs (abs_nonneg y) (by omega)
        linarith
      have hby_b := abs_le.mp hby
      have h2ax_lo : -(4 * a * (X : ℤ)) ≤ 2 * a * x := by linarith
      have h2ax_hi : 2 * a * x ≤ 4 * a * (X : ℤ) := by linarith
      exact ⟨by nlinarith only [ha, h2ax_lo], by nlinarith only [ha, h2ax_hi]⟩
    refine ⟨(x, y), ?_, rfl⟩
    simp only [Finset.mem_filter, ellipseBox, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hx_box, hy_box⟩, hev⟩, trivial⟩

lemma ellipseBox_card_approx {p : ℕ} {a b c : ℤ} {X : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = -(p : ℤ))
    (hba : |b| ≤ a) (hac : a ≤ c) (hXp : p ≤ X) :
    |(((ellipseBox a b c X).card - 1 : ℕ) : ℝ) / (X : ℝ) - 2 * π / Real.sqrt (p : ℝ)| ≤
      (2 * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ) +
        4 / (Real.sqrt (p : ℝ) * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have ha_pos : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hsqrt_p : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hX1 : 1 ≤ X := le_trans hp hXp
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hE_pos : 1 ≤ (ellipseBox a b c X).card := by
    apply Finset.card_pos.mpr
    refine ⟨(0, 0), ?_⟩
    simp only [ellipseBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp⟩
  set R : ℝ := Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))
  have hR_ge1 : 1 ≤ R := by
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hp_pos]
    have h1a : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hpX : (p : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXp
    nlinarith
  have hR_pos : 0 < R := by linarith
  have hR_sq : R ^ 2 = 4 * (a : ℝ) * (X : ℝ) / (p : ℝ) := Real.sq_sqrt (by positivity)
  set Y : ℕ := ⌊R⌋₊
  have hY_le : (Y : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have h4aX : 4 * (a : ℝ) * (X : ℝ) = (p : ℝ) * R ^ 2 := by rw [hR_sq]; field_simp [hp_pos.ne']
  have hE_card := ellipseBox_card_fiber_eq hp ha hdisc hba hac hXp
  set S : ℝ := (1 / R) * ∑ y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ), Real.sqrt (1 - ((y : ℝ) / R) ^ 2)
  have hfiber_approx : |((ellipseBox a b c X).card : ℝ) -
      (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S| ≤ 2 * (Y : ℝ) + 1 := by
    rw [hE_card, Nat.cast_sum]
    simp only [S]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hle_sum : ∑ y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ),
        |((Finset.Icc
            ⌈(-(b : ℝ) * (y : ℝ) - Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌉
            ⌊(-(b : ℝ) * (y : ℝ) + Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌋).card : ℝ) -
          (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * ((1 / R) * Real.sqrt (1 - ((y : ℝ) / R) ^ 2))| ≤
        ∑ _y ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ), (1 : ℝ) := by
      refine Finset.sum_le_sum fun y _ => ?_
      set D := Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
      set u := (-(b : ℝ) * (y : ℝ) - D) / (2 * (a : ℝ))
      set v := (-(b : ℝ) * (y : ℝ) + D) / (2 * (a : ℝ))
      have huv : u ≤ v := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith [Real.sqrt_nonneg (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)]
      have hD_eq : D = Real.sqrt (p : ℝ) * R * Real.sqrt (1 - ((y : ℝ) / R) ^ 2) := by
        have hrad : 4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2 =
            ((p : ℝ) * R ^ 2) * (1 - ((y : ℝ) / R) ^ 2) := by
          rw [h4aX]; field_simp [hR_pos.ne']
        change Real.sqrt (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2) = _
        rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul hp_pos.le, Real.sqrt_sq hR_pos.le]
      have hvu : v - u = (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * ((1 / R) * Real.sqrt (1 - ((y : ℝ) / R) ^ 2)) := by
        have hvu1 : v - u = D / (a : ℝ) := by simp only [u, v]; field_simp [ha_pos.ne']; ring
        rw [hvu1, hD_eq]
        have hp_eq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        rw [div_eq_iff ha_pos.ne']
        have h1 : (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * ((1 / R) * Real.sqrt (1 - ((y : ℝ) / R) ^ 2)) * (a : ℝ) =
            (4 * (a : ℝ) * (X : ℝ)) / (Real.sqrt (p : ℝ) * R) * Real.sqrt (1 - ((y : ℝ) / R) ^ 2) := by ring
        rw [h1, h4aX]
        congr 1
        rw [eq_div_iff (mul_ne_zero hsqrt_p.ne' hR_pos.ne')]
        linear_combination R ^ 2 * hp_eq
      rw [← hvu]
      exact card_int_Icc_real_approx huv
    refine le_trans hle_sum ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
    have hnn : 0 ≤ (Y : ℤ) + 1 - (-(Y : ℤ)) := by omega
    have hz : (((Y : ℤ) + 1 - (-(Y : ℤ))).toNat : ℤ) = (Y : ℤ) + 1 - (-(Y : ℤ)) :=
      Int.toNat_of_nonneg hnn
    have hr : ((((Y : ℤ) + 1 - (-(Y : ℤ))).toNat : ℕ) : ℝ) = (((Y : ℤ) + 1 - (-(Y : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast hz
    rw [hr]; push_cast; ring_nf; rfl
  have hriem := riemann_sqrt_one_sub_sq_approx hR_ge1
  have hcast_sub : (((ellipseBox a b c X).card - 1 : ℕ) : ℝ) = ((ellipseBox a b c X).card : ℝ) - 1 := by
    rw [Nat.cast_sub hE_pos, Nat.cast_one]
  rw [hcast_sub]
  have hrew : (((ellipseBox a b c X).card : ℝ) - 1) / (X : ℝ) - 2 * π / Real.sqrt (p : ℝ) =
      ((((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S) - 1) / (X : ℝ) +
        (4 / Real.sqrt (p : ℝ)) * (S - π / 2) := by
    field_simp [hX_pos.ne', hsqrt_p.ne']; ring
  rw [hrew]
  have h4p : 0 < 4 / Real.sqrt (p : ℝ) := by positivity
  calc
    |((((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S) - 1) / (X : ℝ) +
        (4 / Real.sqrt (p : ℝ)) * (S - π / 2)|
        ≤ |((((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S) - 1) / (X : ℝ)| +
            |(4 / Real.sqrt (p : ℝ)) * (S - π / 2)| := abs_add_le _ _
    _ = |(((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S) - 1| / (X : ℝ) +
            (4 / Real.sqrt (p : ℝ)) * |S - π / 2| := by
          rw [abs_div, abs_of_pos hX_pos, abs_mul, abs_of_pos h4p]
    _ ≤ (|((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S| + 1) / (X : ℝ) +
            (4 / Real.sqrt (p : ℝ)) * (1 / R) := by
          gcongr
          · simpa only [abs_one] using
              abs_sub (((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / Real.sqrt (p : ℝ)) * S) 1
    _ ≤ (2 * (Y : ℝ) + 1 + 1) / (X : ℝ) + (4 / Real.sqrt (p : ℝ)) * (1 / R) := by gcongr
    _ ≤ (2 * R + 2) / (X : ℝ) + 4 / (Real.sqrt (p : ℝ) * R) := by
          have h1 : (4 / Real.sqrt (p : ℝ)) * (1 / R) = 4 / (Real.sqrt (p : ℝ) * R) := by ring
          have h2 : 2 * (Y : ℝ) + 1 + 1 ≤ 2 * R + 2 := by linarith
          rw [h1]; gcongr

/-- Lattice point count in the ellipse `a*x^2 + b*x*y + c*y^2 ≤ X` divided by `X` tends to `2π / √p`. -/
lemma tendsto_ellipse_card_div {p : ℕ} {a b c : ℤ}
    (hp : 0 < p) (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = -(p : ℤ))
    (hba : |b| ≤ a) (hac : a ≤ c) :
    Tendsto (fun X : ℕ => (((ellipseBox a b c X).card - 1 : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 (2 * π / Real.sqrt (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have ha_pos : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hsqrt_p : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hR_tendsto : Tendsto (fun X : ℕ => Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))) atTop atTop := by
    have hlin : Tendsto (fun X : ℕ => (4 * (a : ℝ) / (p : ℝ)) * (X : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have hlin' : Tendsto (fun X : ℕ => 4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) atTop atTop :=
      hlin.congr fun X => by ring
    exact Real.tendsto_sqrt_atTop.comp hlin'
  have ht1 : Tendsto (fun X : ℕ =>
      (2 * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ)) atTop (𝓝 0) := by
    have hsqrt_X : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have ha1 : Tendsto (fun X : ℕ => (2 * Real.sqrt (4 * (a : ℝ) / (p : ℝ))) / Real.sqrt (X : ℝ))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * Real.sqrt (4 * (a : ℝ) / (p : ℝ)))).div_atTop hsqrt_X
    have ha2 : Tendsto (fun X : ℕ => (2 : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have hsum := ha1.add ha2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
    have hsqrt_X_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
    have hmul : Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) =
        Real.sqrt (4 * (a : ℝ) / (p : ℝ)) * Real.sqrt (X : ℝ) := by
      rw [show 4 * (a : ℝ) * (X : ℝ) / (p : ℝ) = (4 * (a : ℝ) / (p : ℝ)) * (X : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    rw [hmul, add_div]
    congr 1
    rw [div_eq_div_iff hsqrt_X_pos.ne' hX_pos.ne']
    have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
    linear_combination (2 * Real.sqrt (4 * (a : ℝ) / (p : ℝ))) * hsqX.symm
  have ht2 : Tendsto (fun X : ℕ =>
      4 / (Real.sqrt (p : ℝ) * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)))) atTop (𝓝 0) := by
    have hden : Tendsto (fun X : ℕ =>
        Real.sqrt (p : ℝ) * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop hsqrt_p hR_tendsto
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).div_atTop hden
  have hrhs : Tendsto (fun X : ℕ =>
      (2 * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ) +
      4 / (Real.sqrt (p : ℝ) * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)))) atTop (𝓝 0) := by
    simpa using ht1.add ht2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun X : ℕ =>
      (2 * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ) +
      4 / (Real.sqrt (p : ℝ) * Real.sqrt (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)))) ?_ hrhs
  filter_upwards [eventually_ge_atTop p] with X hXp
  simpa only [Real.norm_eq_abs, abs_abs] using ellipseBox_card_approx hp ha hdisc hba hac hXp

end ClassSevenEllipse

namespace ClassSevenLimits

open scoped Real BigOperators
open Filter Topology
open ClassSeven ClassSevenForms ClassSevenEllipse

lemma sum_repSet_card_eq_sum_ellipseBox {p : ℕ} (hp : p.Prime) (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (repSet p n).card =
      ∑ f ∈ RedForms p, ((ellipseBox f.1 f.2.1 f.2.2 X).card - 1) := by
  have hzero_mem : ∀ f ∈ RedForms p, ((0 : ℤ), (0 : ℤ)) ∈ ellipseBox f.1 f.2.1 f.2.2 X := by
    intro f _
    simp only [ellipseBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp⟩
  have hrhs : ∑ f ∈ RedForms p, ((ellipseBox f.1 f.2.1 f.2.2 X).card - 1) =
      ∑ f ∈ RedForms p, ((ellipseBox f.1 f.2.1 f.2.2 X).erase (0, 0)).card := by
    refine Finset.sum_congr rfl fun f hf => ?_
    exact (Finset.card_erase_of_mem (hzero_mem f hf)).symm
  rw [hrhs, ← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_bij
    (fun (s : Σ _ : ℕ, (ℤ × ℤ × ℤ) × ℤ × ℤ) _ => (⟨s.2.1, s.2.2⟩ : Σ _ : ℤ × ℤ × ℤ, ℤ × ℤ))
    ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_Icc, mem_repSet_iff hp] at hs
    rcases hs with ⟨⟨hn1, hnX⟩, hf, hev⟩
    simp only [Finset.mem_sigma, Finset.mem_erase, ellipseBox, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    refine ⟨hf, ?_, ?_, ?_⟩
    · intro h0
      rw [h0] at hev
      simp only [evalForm] at hev
      omega
    · have hb := rep_coords_bound hp ((mem_RedForms_iff hp s.2.1).mp hf) hev
      have hxb := abs_le.mp hb.1
      have hyb := abs_le.mp hb.2
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · change evalForm s.2.1 s.2.2.1 s.2.2.2 ≤ (X : ℤ)
      rw [hev]; exact_mod_cast hnX
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_sigma, mem_repSet_iff hp] at hs₁ hs₂
    have hf_eq : s₁.2.1 = s₂.2.1 := congrArg Sigma.fst heq
    have hxy_eq : s₁.2.2 = s₂.2.2 := by
      have := (Sigma.mk.inj_iff.mp heq).2
      exact eq_of_heq this
    have hn_eq : s₁.1 = s₂.1 := by
      have hz : (s₁.1 : ℤ) = (s₂.1 : ℤ) := by
        rw [← hs₁.2.2, ← hs₂.2.2, hf_eq, hxy_eq]
      exact_mod_cast hz
    cases s₁; cases s₂
    dsimp only at hn_eq hf_eq hxy_eq
    subst hn_eq
    congr 1
    exact Prod.ext hf_eq hxy_eq
  · intro u hu
    simp only [Finset.mem_sigma, Finset.mem_erase, ellipseBox, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc] at hu
    rcases hu with ⟨hf, hne0, _, hev_le⟩
    have hred := (mem_RedForms_iff hp u.1).mp hf
    have hev_le' : evalForm u.1 u.2.1 u.2.2 ≤ (X : ℤ) := hev_le
    have hev_pos : 0 < evalForm u.1 u.2.1 u.2.2 := by
      have ha0 : 0 < u.1.1 := hred.1.1
      have hdisc := hred.1.2
      have hcs : 4 * u.1.1 * evalForm u.1 u.2.1 u.2.2 =
          (2 * u.1.1 * u.2.1 + u.1.2.1 * u.2.2) ^ 2 + (p : ℤ) * u.2.2 ^ 2 := by
        simp only [evalForm]; nlinarith [hdisc]
      have hp0 : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
      have hpos_rhs : 0 < (2 * u.1.1 * u.2.1 + u.1.2.1 * u.2.2) ^ 2 + (p : ℤ) * u.2.2 ^ 2 := by
        by_cases hy0 : u.2.2 = 0
        · have hx0 : u.2.1 ≠ 0 := fun hx => hne0 (Prod.ext hx hy0)
          rw [hy0]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          have : 2 * u.1.1 * u.2.1 ≠ 0 := by
            intro h; rcases mul_eq_zero.mp h with h1 | h2
            · omega
            · exact hx0 h2
          exact sq_pos_of_ne_zero this
        · have : 0 < (p : ℤ) * u.2.2 ^ 2 := mul_pos hp0 (sq_pos_of_ne_zero hy0)
          nlinarith [sq_nonneg (2 * u.1.1 * u.2.1 + u.1.2.1 * u.2.2)]
      nlinarith
    set n : ℕ := (evalForm u.1 u.2.1 u.2.2).toNat
    have hn_cast : (n : ℤ) = evalForm u.1 u.2.1 u.2.2 := Int.toNat_of_nonneg hev_pos.le
    refine ⟨⟨n, (u.1, u.2)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, mem_repSet_iff hp]
    refine ⟨⟨by omega, by omega⟩, hf, hn_cast.symm⟩

theorem dirichlet_class_number_formula (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (h8 : p % 8 = 7) :
    LVal p = ((RedForms p).card : ℝ) * π / Real.sqrt (p : ℝ) := by
  have hp : p.Prime := Fact.out
  have h1 : Tendsto (fun X : ℕ =>
      ((∑ n ∈ Finset.Icc 1 X, (repSet p n).card : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 (2 * LVal p)) := by
    have hhyp := tendsto_hyperbola_sum (p := p) (LVal p) (tendsto_LPartial p h8)
      (fun {M N f} hlt hnn hanti => by
        have hf_all : ∀ n, 0 ≤ (if M + 1 ≤ n ∧ n ≤ N then f n else 0) := by
          intro n; split_ifs with h
          · exact hnn n h.1 h.2
          · exact le_rfl
        have hanti_all : ∀ n, M + 1 ≤ n →
            (if M + 1 ≤ n + 1 ∧ n + 1 ≤ N then f (n + 1) else 0) ≤
            (if M + 1 ≤ n ∧ n ≤ N then f n else 0) := by
          intro n hn
          by_cases h1 : M + 1 ≤ n + 1 ∧ n + 1 ≤ N <;> by_cases h2 : M + 1 ≤ n ∧ n ≤ N
          · simp only [h1, h2, and_self, ↓reduceIte]; exact hanti n hn h1.2
          · omega
          · simp only [h1, h2, and_self, ↓reduceIte]; exact hnn n h2.1 h2.2
          · simp only [h1, h2, ↓reduceIte, le_rfl]
        have hb := abel_sum_Icc_bound p h8 hlt.le hf_all hanti_all
        have hsum_eq : ∑ n ∈ Finset.Icc (M + 1) N, (legendreSym p n : ℝ) *
            (if M + 1 ≤ n ∧ n ≤ N then f n else 0) =
            ∑ n ∈ Finset.Icc (M + 1) N, (legendreSym p n : ℝ) * f n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          simp only [Finset.mem_Icc] at hn; simp [hn.1, hn.2]
        rw [hsum_eq] at hb
        simpa [show M + 1 ≤ M + 1 ∧ M + 1 ≤ N by omega] using hb)
    refine hhyp.congr fun X => ?_
    congr 1
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    have hz := repSet_card_eq_two_mul_sum_legendre (p := p) (n := n) hp3 h8 hn.1
    have hr : (((repSet p n).card : ℤ) : ℝ) = ((2 * ∑ d ∈ n.divisors, legendreSym p d : ℤ) : ℝ) := by
      exact_mod_cast hz
    simpa [Int.cast_sum] using hr.symm
  have h2 : Tendsto (fun X : ℕ =>
      ((∑ n ∈ Finset.Icc 1 X, (repSet p n).card : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 (((RedForms p).card : ℝ) * (2 * π / Real.sqrt (p : ℝ)))) := by
    have hsum : Tendsto (fun X : ℕ =>
        ∑ f ∈ RedForms p, (((ellipseBox f.1 f.2.1 f.2.2 X).card - 1 : ℕ) : ℝ) / (X : ℝ))
        atTop (𝓝 (∑ _f ∈ RedForms p, (2 * π / Real.sqrt (p : ℝ)))) := by
      refine tendsto_finsetSum _ fun f hf => ?_
      have hred := (mem_RedForms_iff hp f).mp hf
      exact tendsto_ellipse_card_div hp.pos hred.1.1 hred.1.2 hred.2.1 hred.2.2.1
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    refine hsum.congr fun X => ?_
    rw [sum_repSet_card_eq_sum_ellipseBox hp X, Nat.cast_sum, Finset.sum_div]
  have heq : 2 * LVal p = ((RedForms p).card : ℝ) * (2 * π / Real.sqrt (p : ℝ)) :=
    tendsto_nhds_unique h1 h2
  linarith [show ((RedForms p).card : ℝ) * (2 * π / Real.sqrt (p : ℝ)) =
    2 * (((RedForms p).card : ℝ) * π / Real.sqrt (p : ℝ)) by ring]

end ClassSevenLimits

namespace ClassSeven
open Real Finset

private theorem splitSum {I J : Finset ℕ} (F : ℕ → ℝ) {g h : ℕ → ℕ}
    (hg : Set.InjOn g I) (hh : Set.InjOn h I)
    (hd : Disjoint (I.image g) (I.image h)) (he : J = I.image g ∪ I.image h) :
    ∑ r ∈ J, F r = ∑ x ∈ I, F (g x) + ∑ x ∈ I, F (h x) := by
  rw [he, Finset.sum_union hd, Finset.sum_image (by exact hg), Finset.sum_image (by exact hh)]

theorem weighted_half (p : ℕ) [Fact p.Prime] (h8 : p%8=7) :
    ∑ x ∈ Icc 1 (p-1), (x:ℝ) * (legendreSym p x : ℝ) =
      -(p:ℝ) * ∑ x ∈ Icc 1 ((p-1)/2), (legendreSym p x : ℝ) := by
  let m:ℕ := (p-1)/2
  let I := Icc 1 m
  let J := Icc 1 (p-1)
  let X (r : ℕ) : ℝ := (legendreSym p r : ℝ)
  let F (r : ℕ) := (r:ℝ)*X r
  have p_eq : p=2*m+1 := by dsimp [m]; omega
  have hsum (k : ℕ) (hk : k=1 ∨ k=2) :
      ∑ r ∈ J, F r = (2*k : ℕ) * (∑ x ∈ I, (x:ℝ)*X x) - (p:ℝ) * ∑ x ∈ I, X x := by
    have hg : Set.InjOn (fun x => k*x) I := by
      intro a _ b _ h
      rcases hk with rfl|rfl <;> simp_all
    have hh : Set.InjOn (fun x => p-k*x) I := by
      intro a ha b hb h; simp only [I,Finset.mem_coe,mem_Icc] at ha hb
      rcases hk with rfl|rfl <;> (try dsimp at h) <;> omega
    have hd : Disjoint (I.image (fun x => k*x)) (I.image (fun x => p-k*x)) := by
      rw [Finset.disjoint_left]
      rintro _ hx hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,h⟩ := Finset.mem_image.mp hy
      simp only [I,mem_Icc] at ha hb
      rcases hk with rfl|rfl <;> omega
    have he : J = I.image (fun x => k*x) ∪ I.image (fun x => p-k*x) := by
      ext r
      simp only [I,J,mem_Icc,mem_union,mem_image]
      constructor
      · rintro ⟨lo,hi⟩
        rcases hk with rfl|rfl
        · by_cases h : r ≤ m
          · exact Or.inl ⟨r,⟨lo,h⟩,by omega⟩
          · exact Or.inr ⟨p-r,⟨by omega,by omega⟩,by omega⟩
        · by_cases h : r%2=0
          · exact Or.inl ⟨r/2,⟨by omega,by omega⟩,by omega⟩
          · exact Or.inr ⟨(p-r)/2,⟨by omega,by omega⟩,by omega⟩
      · rintro (⟨x,⟨l,u⟩,rfl⟩|⟨x,⟨l,u⟩,rfl⟩) <;> rcases hk with rfl|rfl <;> omega
    rw [splitSum F hg hh hd he, ←Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hxt := Finset.mem_Icc.mp hx
    have hkp : k*x ≤ p := by rcases hk with rfl|rfl <;> omega
    have hc : X (k*x) = X x := by
      rcases hk with rfl|rfl
      · simp
      · simp [X,legendreSym.mul,legendre_two_of_mod8 p h8]
    have hn : X (p-k*x) = -X x := by
      change (legendreSym p ((p - k*x : ℕ) : ℤ) : ℝ) = -X x
      rw [legendre_sub_self p h8 hkp, Int.cast_neg]
      exact congrArg Neg.neg hc
    dsimp only [F]
    rw [hc,hn,Nat.cast_sub hkp,Nat.cast_mul,Nat.cast_mul]
    push_cast
    ring
  have h1 := hsum 1 (Or.inl rfl)
  have h2 := hsum 2 (Or.inr rfl)
  norm_num at h1 h2
  change ∑r∈J, F r = -_ * ∑x∈I, X x
  linarith

end ClassSeven

namespace ClassSeven
open Finset Real

theorem sineGauss_positive_branch (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 7) :
    sineGauss p = Real.sqrt p := by
  have hp : p.Prime := Fact.out
  have hodd : p%2=1 := by omega
  have he := (QuadraticSign.quadSum_eq_gaussSum hp hodd).symm.trans
    (QuadraticSign.landsberg_schaar_prime hp hodd)
  rw [if_neg (by omega : ¬ p%4=1)] at he
  have ex (a : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (a:ℂ) / (p:ℂ)) =
      eC ((a:ℝ)/p) := by simp only [eC,Complex.ofReal_div,Complex.ofReal_natCast]; congr 1; ring
  simp_rw [ex] at he
  have hi := congrArg Complex.im he
  rw [Complex.im_sum] at hi
  simp only [Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add,one_mul,
    eC_im] at hi
  have parts : range p = insert 0 (Icc 1 (p-1)) := by
    ext r; simp only [mem_range,mem_insert,mem_Icc]; omega
  rw [parts,Finset.sum_insert (by simp)] at hi
  simp only [Nat.cast_zero, zero_div,mul_zero,Real.sin_zero,zero_add] at hi
  rw [sineGauss]
  convert hi using 1
  apply Finset.sum_congr rfl
  intro x _
  rw [jacobiSym.legendreSym.to_jacobiSym]
  congr 2
  ring

end ClassSeven

namespace ClassSeven

theorem reduced_form_count {p : ℕ} (hp : p.Prime) :
    OMA.S_oeis_a319903.h p = (ClassSevenForms.RedForms p).card := by
  unfold OMA.S_oeis_a319903.h
  rw [← Set.ncard_coe_finset]
  congr 1
  ext f
  rw [Set.mem_ofPred_eq,Finset.mem_coe,ClassSevenForms.mem_RedForms_iff hp]
  change _ ↔ (0 < f.1 ∧ _) ∧ _ ∧ _ ∧ _
  constructor
  · rintro ⟨hd,h1,h2,h3⟩
    have hn : 0 ≤ f.1 := (abs_nonneg _).trans h1
    have hpz : 0 < (p:ℤ) := by exact_mod_cast hp.pos
    have hpos : 0 < f.1 := by
      by_contra! he
      have h0 : f.1=0 := by omega
      rw [h0] at hd
      nlinarith [sq_nonneg f.2.1]
    exact ⟨⟨hpos,hd⟩,h1,h2,fun he => by by_contra! h; have := h3 h; tauto⟩
  · rintro ⟨⟨_,hd⟩,h1,h2,h3⟩
    exact ⟨hd,h1,h2,fun hb => ⟨fun h => (not_le.mpr hb) (h3 (Or.inl h)),fun h => (not_le.mpr hb) (h3 (Or.inr h))⟩⟩

theorem dirichlet_excess (p : ℕ) (hp : p.Prime) (h8 : p%8=7) :
    (∑ x ∈ Finset.Icc 1 ((p-1)/2), jacobiSym (x:ℤ) p) = (OMA.S_oeis_a319903.h p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := sineGauss_mul_LVal p h8
  rw [sineGauss_positive_branch p h8,ClassSevenLimits.dirichlet_class_number_formula p (by omega) h8,
    ←reduced_form_count hp,weighted_half p h8] at h
  have hs : Real.sqrt (p:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp [hs,hp0] at h
  have hcancel := h.symm
  simp_rw [jacobiSym.legendreSym.to_jacobiSym] at hcancel
  exact_mod_cast hcancel

end ClassSeven

theorem A319903Steps.step2 : A319903Steps.H2 := ClassSeven.dirichlet_excess

end

theorem OMA.solution : type_of% @OMA.S_oeis_a319903.main :=
  A319903Steps.main A319903Steps.step1 A319903Steps.step2 A319903Steps.step3 A319903Steps.step4
