import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R1
import Mathlib

/-!
# Certify small primes in a residue block; seek large-prime completions

Credit: @leonli7cb-netizen. Unlike the factorial progression in the first
reduction of this step, the low digits need not all be p-1. Let m=k+1.
For each p in the small-prime range choose a depth d and a common residue a
modulo a modulus M divisible by p^d. If r=a mod p^d is at least m, the
p-valuation of every window factor is already determined by r. Test the cost
of that small window against the carries in the first d positions of r+r.
Every lift to the progression inherits the result, even if d exceeds the full
Legendre summation length of the lift. For m=11, p=7 and d=2, residues 11 and
12 modulo 49 both pass; neither is the all-maximal-digit residue.

The first goal is only about producing finite residue certificates with a
modulus supported on small primes. The second is only about supplying a lift
meeting the large-prime constraints for each such certified progression. This
robust extension condition is sufficient, not asserted necessary. Neither a
new witness for all k nor positive density is claimed. The familiar all-minus-
one construction and factorial reflection have precedents in the first
reduction of this step and in Erdos396.erdos_396.R1.H2.R1.H3.R4.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R1_H2_R3

open Finset

/-- Produce the progression using only bounded checks on its small-prime digits. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ M a : ℕ, 0 < M ∧ a < M ∧
    (∀ q : ℕ, q.Prime → q ∣ M → q ≤ k+1) ∧
    ∀ p : ℕ, p.Prime → p ≤ k+1 → ∃ d : ℕ, p^d ∣ M ∧
      let r := a % p^d
      k+1 ≤ r ∧
        (∑ i ∈ range (k+1), (r-i).factorization p) ≤
        ∑ j ∈ Icc 1 d, ((2*r)/p^j - 2*(r/p^j))

/-- Extend a certified progression at large primes only, using one common lift. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ M a : ℕ, 0 < M → a < M →
    (∀ q : ℕ, q.Prime → q ∣ M → q ≤ k+1) →
    (∀ p : ℕ, p.Prime → p ≤ k+1 → ∃ d : ℕ, p^d ∣ M ∧
      let r := a % p^d
      k+1 ≤ r ∧
        (∑ i ∈ range (k+1), (r-i).factorization p) ≤
        ∑ j ∈ Icc 1 d, ((2*r)/p^j - 2*(r/p^j))) →
    ∃ n : ℕ, k+1 ≤ n ∧ n ≡ a [MOD M] ∧
      ∀ p : ℕ, p.Prime → k+1 < p → ∀ i : ℕ, i ≤ k → p ∣ n-i →
        (n-i).factorization p ≤
          ∑ j ∈ Icc 1 (Nat.log p (2*n)), ((2*n)/p^j - 2*(n/p^j))

theorem cost_in_block {p d n i : ℕ} (hp : p.Prime)
    (hi : i < n % p^d) : (n-i).factorization p = (n % p^d-i).factorization p := by
  let r := n % p^d
  have hr : r < p^d := Nat.mod_lt _ (pow_pos hp.pos _)
  have hrn : r ≤ n := Nat.mod_le ..
  have hir : i < r := hi
  have hres : r-i ≡ n-i [MOD p^d] := Nat.ModEq.sub_right hir.le (by omega) (Nat.mod_modEq ..)
  have notlow : ¬ p^d ∣ r-i := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have notn : ¬ p^d ∣ n-i := fun h => notlow ((hres.dvd_iff dvd_rfl).mpr h)
  have vr : (r-i).factorization p < d := by
    by_contra! h
    exact notlow ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h)
  have vn : (n-i).factorization p < d := by
    by_contra! h
    exact notn ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h)
  apply le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization (by omega : r-i ≠ 0)).mp
    exact (hres.dvd_iff (pow_dvd_pow p vn.le)).mpr (Nat.ordProj_dvd (n-i) p)
  · apply (hp.pow_dvd_iff_le_factorization (by omega : n-i ≠ 0)).mp
    exact (hres.dvd_iff (pow_dvd_pow p vr.le)).mp (Nat.ordProj_dvd (r-i) p)

private theorem digit_cost (n D : ℕ) (hD : 0 < D) :
    (2*n)/D - 2*(n/D) = (2*(n%D))/D := by
  have h : 2*n = D*(2*(n/D)) + 2*(n%D) := by
    calc
      2*n = 2*(D*(n/D)+n%D) := congrArg (fun x : ℕ => 2*x) (Nat.div_add_mod n D).symm
      _ = _ := by ring
  rw [h, Nat.mul_add_div hD, Nat.add_sub_cancel_left]

private theorem prefix_le {n p d : ℕ} (hp : p.Prime) :
    (∑ j ∈ Icc 1 d, ((2*(n%p^d))/p^j - 2*((n%p^d)/p^j))) ≤
      ∑ j ∈ Icc 1 (Nat.log p (2*n)), ((2*n)/p^j - 2*(n/p^j)) := by
  classical
  let f (j : ℕ) := (2*n)/p^j - 2*(n/p^j)
  let L := Nat.log p (2*n)
  have he : (∑ j ∈ Icc 1 d, ((2*(n%p^d))/p^j - 2*((n%p^d)/p^j))) =
      ∑ j ∈ Icc 1 d, f j := by
    apply sum_congr rfl; intro j hj
    have hd := (mem_Icc.mp hj).2
    dsimp [f]
    rw [digit_cost _ _ (pow_pos hp.pos _), digit_cost _ _ (pow_pos hp.pos _),
      Nat.mod_mod_of_dvd n (pow_dvd_pow p hd)]
  rw [he]
  change (∑ j ∈ Icc 1 d, f j) ≤ ∑ j ∈ Icc 1 L, f j
  by_cases h : d ≤ L
  · exact sum_le_sum_of_subset (fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans h⟩)
  · apply le_of_eq
    symm
    apply sum_subset (fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (by omega)⟩)
    intro j hj hn
    have hLj : L < j := by
      by_contra! hbad
      exact hn (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,hbad⟩)
    have hext : 2*n < p^j := by
      by_cases h0 : n = 0
      · subst n; simp [pow_pos hp.pos]
      · exact (Nat.log_lt_iff_lt_pow hp.one_lt (by omega : 2*n ≠ 0)).mp hLj
    simp [f,Nat.div_eq_of_lt hext]

private theorem window_cost {n m p : ℕ} (hm : m ≤ n) :
    (m.factorial).factorization p + (n.choose m).factorization p =
      ∑ i ∈ range m, (n-i).factorization p := by
  have h := congrArg (fun x : ℕ => x.factorization p) (Nat.descFactorial_eq_factorial_mul_choose n m)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_ne_zero hm), Finsupp.add_apply] at h
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (by intro i hi; have := mem_range.mp hi; omega)] at h
  exact h.symm

theorem certified_lift {n m p d : ℕ} (hp : p.Prime) (hm : m ≤ n % p^d)
    (hcert : (∑ i ∈ range m, (n%p^d-i).factorization p) ≤
      ∑ j ∈ Icc 1 d, ((2*(n%p^d))/p^j - 2*((n%p^d)/p^j))) :
    (m.factorial).factorization p + (n.choose m).factorization p ≤
      ∑ j ∈ Icc 1 (Nat.log p (2*n)), ((2*n)/p^j - 2*(n/p^j)) := by
  rw [window_cost (hm.trans (Nat.mod_le ..))]
  calc
    _ = ∑ i ∈ range m, (n%p^d-i).factorization p := by
      apply sum_congr rfl; intro i hi
      exact cost_in_block hp ((mem_range.mp hi).trans_le hm)
    _ ≤ _ := hcert.trans (prefix_le hp)

theorem nonterminal_examples :
    ∀ r ∈ ({11,12} : Finset ℕ),
      (∑ i ∈ range 11, (r-i).factorization 7) ≤
      ∑ j ∈ Icc 1 2, ((2*r)/7^j - 2*(r/7^j)) := by
  intro r hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl | rfl <;> decide +kernel

private theorem top_residue {u D : ℕ} (hD : 0 < D) (hu : 0 < u) (hd : D ∣ u) :
    (u-1) % D = D-1 := by
  obtain ⟨v,hv⟩ := hd
  have hpos : 0 < v := Nat.pos_of_ne_zero (by
    intro hz
    exact hu.ne' (by simpa [hz] using hv))
  have hsum : u = D*(v-1)+D := by
    have h := congrArg (fun w : ℕ => D*w) (show v-1+1=v by omega)
    simpa only [Nat.mul_add, Nat.mul_one, ← hv] using h.symm
  rw [show u-1 = (D-1)+D*(v-1) by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]

private theorem reflected_power {p d b : ℕ} (hp : p.Prime) (hb : 0 < b) (hsmall : b < p^d) :
    (p^d-b).factorization p = b.factorization p := by
  let c := p^d-b
  have hc : 0 < c := by dsimp [c]; omega
  have hcl : c < p^d := by dsimp [c]; omega
  have hsum : c+b=p^d := Nat.sub_add_cancel hsmall.le
  have heights (x : ℕ) (hx : 0 < x) (hxl : x < p^d) : x.factorization p < d := by
    by_contra! h
    exact (Nat.not_dvd_of_pos_of_lt hx hxl) ((hp.pow_dvd_iff_le_factorization hx.ne').mpr h)
  have hbv := heights b hb hsmall
  have hcv := heights c hc hcl
  change c.factorization p = b.factorization p
  apply le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization hb.ne').mp
    exact (Nat.dvd_add_iff_right (Nat.ordProj_dvd c p)).mpr
      (hsum ▸ (pow_dvd_pow p hcv.le))
  · apply (hp.pow_dvd_iff_le_factorization hc.ne').mp
    exact (Nat.dvd_add_iff_left (Nat.ordProj_dvd b p)).mpr
      (hsum ▸ (pow_dvd_pow p hbv.le))

/-- A certified progression exists at every width. The all-minus-one choice
is a baseline; the lifting theorem above also accepts nonterminal residues. -/
theorem certificate_exists : H1 := by
  intro k hk
  let m := k+1
  let M := m.factorial^m
  have hM : 0 < M := pow_pos (Nat.factorial_pos m) m
  refine ⟨M,M-1,hM,by omega,?_,?_⟩
  · intro q hq hdiv
    exact hq.dvd_factorial.mp (hq.dvd_of_dvd_pow hdiv)
  · intro p hp hpm
    let : Fact p.Prime := ⟨hp⟩
    have hpm' : p ≤ m := hpm
    have hpd : p^m ∣ M := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpm') m
    refine ⟨m,hpd,?_⟩
    dsimp only
    rw [top_residue (pow_pos hp.pos _) hM hpd]
    have hlarge : m < p^m := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le m)
    refine ⟨by change m ≤ p^m-1; omega, ?_⟩
    have term (i : ℕ) (hi : i ∈ range m) : (p^m-1-i).factorization p = (i+1).factorization p := by
      have hi' := mem_range.mp hi
      rw [show p^m-1-i = p^m-(i+1) by omega]
      exact reflected_power hp (by omega) (by omega)
    have fact : m.factorial.factorization p = ∑ i ∈ range m, (i+1).factorization p := by
      conv_lhs => rw [← prod_range_add_one_eq_factorial m]
      exact Nat.factorization_prod_apply (by intro i _; omega)
    have bound : m.factorial.factorization p ≤ m := by
      rw [Nat.factorization_def _ hp]; exact padicValNat_factorial_le p m
    have unit (j : ℕ) (hj : j ∈ Icc 1 m) :
        (2*(p^m-1))/p^j - 2*((p^m-1)/p^j) = 1 := by
      obtain ⟨hj1,hjm⟩ := mem_Icc.mp hj
      have htwo : 2 ≤ p^j := by
        calc 2 ≤ p := hp.two_le
             _ = p^1 := (pow_one p).symm
             _ ≤ p^j := Nat.pow_le_pow_right hp.pos hj1
      have hpos : 0 < p^j := by omega
      rw [digit_cost _ _ hpos, top_residue hpos (pow_pos hp.pos m) (pow_dvd_pow p hjm)]
      rw [show 2*(p^j-1) = (p^j-2)+p^j*1 by rw [Nat.mul_one]; omega,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega)]
    change (∑ i ∈ range m, (p^m-1-i).factorization p) ≤ _
    calc
      _ = ∑ i ∈ range m, (i+1).factorization p := sum_congr rfl term
      _ = m.factorial.factorization p := fact.symm
      _ ≤ m := bound
      _ = ∑ j ∈ Icc 1 m, ((2*(p^m-1))/p^j - 2*((p^m-1)/p^j)) := by
        rw [sum_congr rfl unit]; simp [Nat.card_Icc]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R1.H2 := by
  intro h₁ h₂ k hk
  obtain ⟨M,a,hM,ha,hpr,hcert⟩ := h₁ k hk
  obtain ⟨n,hn,hna,hbig⟩ := h₂ k hk M a hM ha hpr hcert
  refine ⟨n,hn,?_,hbig⟩
  intro p hp hpk
  obtain ⟨d,hdiv,hr,hpay⟩ := hcert p hp hpk
  have hmod : n % p^d = a % p^d := hna.of_dvd hdiv
  apply certified_lift (n := n) (m := k+1) (d := d) hp
  · rw [hmod]; exact hr
  · rw [hmod]; exact hpay

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R1_H2_R3
