import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Stackcalw
-- H2 := ∃ B : ℕ, ∀ Q : Finset ℕ,     (∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) →     let b := ∑ p ∈ Q, (p + 1).factorization 2     Odd (b + 7) → (b + 7).factorization 3 = 1 →     (∑ p ∈ Q, (p + 1).factorization 3) = 3 →     (2 ^ (b + 7) + 1) * (∏ p ∈ Q, (p + 1)) = 2 ^ b * 243 * (∏ p ∈ Q, p) →     Q ≠ ∅ → b + 7 ≤ B
--
-- This step follows from Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2,
-- already proved by @NonEstSpes (proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.lean, PR 44930).
-- Everything before the final theorem is that proof (credit @NonEstSpes and the sources it names),
-- copied with its last theorem renamed OMAParent.parentSolution; only the final theorem is new.

/-!
# The residual 243 balance at 3 exactly dividing the binary exponent

Two different prime divisors of the binary seed are 3 modulo 8. Each
requires either its own unit of successor valuation at 3 or a unique
prime equal to 2 modulo 3. This criterion, inspired by @aroth01's
special-root argument on board note 89547, is applied to every prefix
of the ordered support. The abundance of the unseen part is bounded by
the disjoint-path estimate of the registered ancestor. The interval
enumeration and every arithmetic leaf are checked by the Lean kernel.
The work was described in notes 203622 and 209073.
-/

namespace Residual1539


def cap (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)
def weight : ℕ → ℚ
  | 3 => 1/1
  | 7 => 96/77
  | 11 => 9/8
  | 13 => 12/11
  | 31 => 256/243
  | 43 => 33/32
  | 61 => 248/243
  | 103 => 78/77
  | 127 => 96/95
  | p => cap p

lemma cap_antitone {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) : cap k ≤ cap j := by
  have h : (2 : ℚ) ≤ j := by exact_mod_cast hj
  have g : (j : ℚ) ≤ k := by exact_mod_cast hjk
  unfold cap
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma wt_upper (p : ℕ) : weight p ≤ cap p := by
  unfold weight
  split <;> first | exact le_rfl | norm_num [cap]

lemma wt_lower {p : ℕ} (hp : 5 ≤ p) : 1 + 1/(p : ℚ) ≤ weight p := by
  unfold weight
  split <;> try (expose_names; first | omega | norm_num)
  have h5 : (5 : ℚ) ≤ p := by exact_mod_cast hp
  unfold cap
  rw [le_div_iff₀ (by linarith)]
  have hp0 : (0 : ℚ) < p := by linarith
  field_simp
  nlinarith

lemma step {c p : ℕ} (hc : 5 ≤ c) (hp : p.Prime) (hd : c ∣ p+1)
    (hdbl : 2*c ≤ p+1) : (1+1/(c : ℚ))*weight p ≤ weight c := by
  have hm (j : ℕ) (h : j ≤ p) (hj : 2 ≤ j) : weight p ≤ cap j :=
    (wt_upper _).trans (cap_antitone hj h)
  by_cases h7 : c = 7
  · subst c
    by_cases hh : p = 13
    · subst p; norm_num [weight,cap]
    have hj : 27 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 3 := by omega
      have hpval : p = 7*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 27 hj (by decide)) (show 0 ≤ 1 + 1/(7:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h11 : c = 11
  · subst c
    by_cases hh : p = 43
    · subst p; norm_num [weight,cap]
    have hj : 65 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 11*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 65 hj (by decide)) (show 0 ≤ 1 + 1/(11:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h13 : c = 13
  · subst c
    by_cases hh : p = 103
    · subst p; norm_num [weight,cap]
    have hj : 155 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 11 := by omega
      have hpval : p = 13*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 155 hj (by decide)) (show 0 ≤ 1 + 1/(13:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h31 : c = 31
  · subst c
    by_cases hh : p = 61
    · subst p; norm_num [weight,cap]
    have hj : 123 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 3 := by omega
      have hpval : p = 31*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 123 hj (by decide)) (show 0 ≤ 1 + 1/(31:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h43 : c = 43
  · subst c
    have hj : 257 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 43*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 257 hj (by decide)) (show 0 ≤ 1 + 1/(43:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h61 : c = 61
  · subst c
    have hj : 487 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 7 := by omega
      have hpval : p = 61*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 487 hj (by decide)) (show 0 ≤ 1 + 1/(61:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h103 : c = 103
  · subst c
    have hj : 617 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 103*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 617 hj (by decide)) (show 0 ≤ 1 + 1/(103:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  by_cases h127 : c = 127
  · subst c
    have hj : 761 ≤ p := by
      by_contra! h
      obtain ⟨t,ht⟩ := hd
      have htl : 2 ≤ t := by omega
      have htu : t ≤ 5 := by omega
      have hpval : p = 127*t-1 := by omega
      rw [hpval] at hp
      interval_cases t <;> norm_num at hp <;> omega
    have hbound := mul_le_mul_of_nonneg_left (hm 761 hj (by decide)) (show 0 ≤ 1 + 1/(127:ℚ) by norm_num)
    exact hbound.trans (by norm_num [weight,cap])
  have h3 : c ≠ 3 := by omega
  have he : weight c = cap c := by unfold weight; split <;> first | rfl | omega
  rw [he]
  apply (mul_le_mul_of_nonneg_left (wt_upper p) (show (0:ℚ) ≤ 1+1/(c:ℚ) by exact add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg _)))).trans
  have hc' : (5 : ℚ) ≤ c := by exact_mod_cast hc
  have hd' : 2*(c : ℚ) ≤ p+1 := by exact_mod_cast hdbl
  have heq : 1+1/(c : ℚ) = (c+1)/c := by field_simp
  unfold cap
  rw [heq, div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith : (0:ℚ) < c) (by linarith : (0:ℚ) < p-1)) (by linarith)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ (c:ℚ)+1) (by linarith : 0 ≤ (p:ℚ)+1-2*c)]

end Residual1539

namespace ExceptionalLeaf

theorem unique_three {Q : Finset ℕ}
    (hv : (∑ p ∈ Q, (p+1).factorization 3) = 1) :
    ∃! q : ℕ, q ∈ Q ∧ 3 ∣ q+1 := by
  classical
  have hpos : ∃ p ∈ Q, 0 < (p+1).factorization 3 := by
    by_contra! hz
    have z : (∑ p ∈ Q, (p+1).factorization 3) = 0 :=
      Finset.sum_eq_zero (fun p hp ↦ Nat.eq_zero_of_le_zero (hz p hp))
    omega
  obtain ⟨q,hq,hqpos⟩ := hpos
  have hqd : 3 ∣ q+1 := by
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  refine ⟨q,⟨hq,hqd⟩,?_⟩
  rintro p ⟨hp,hpd⟩
  by_contra hne
  have hppos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) hpd
  have Herase := Finset.sum_erase_add Q (fun x : ℕ ↦ (x+1).factorization 3) hq
  have Hle : (p+1).factorization 3 ≤ ∑ x ∈ Q.erase q, (x+1).factorization 3 :=
    Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization 3) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne,hp⟩)
  have heq : (∑ x ∈ Q.erase q, (x+1).factorization 3) + (q+1).factorization 3 = 1 :=
    Herase.trans hv
  have hlow : 1 + 1 ≤ (∑ x ∈ Q.erase q, (x+1).factorization 3) + (q+1).factorization 3 :=
    Nat.add_le_add (Nat.le_trans hppos Hle) hqpos
  rw [heq] at hlow
  omega

theorem classify {Q : Finset ℕ} {q : ℕ} (hq : q ∈ Q)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ 1)
    (hprimes : ∀ r : ℕ, r.Prime → r ∣ q+1 → r = 2 ∨ r = 3)
    (hnon : ¬ ∃ j : ℕ, q+1 = 2^j) :
    q+1 = 3 * 2^((q+1).factorization 2) := by
  have hle : (q+1).factorization 3 ≤ 1 := by
    exact (Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization 3)
      (fun _ _ ↦ Nat.zero_le _) hq).trans hv
  have hz (r : ℕ) (h2 : r ≠ 2) (h3 : r ≠ 3) : (q+1).factorization r = 0 := by
    by_cases hp : r.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ (hprimes r hp hd).elim h2 h3)
    · exact Nat.factorization_eq_zero_of_not_prime _ hp
  have hs : (q+1).factorization 3 = 1 := by
    by_contra hne
    have h0 : (q+1).factorization 3 = 0 := by omega
    apply hnon
    refine ⟨(q+1).factorization 2, Nat.eq_of_factorization_eq (Nat.succ_ne_zero q) (pow_ne_zero _ (by decide : 2 ≠ 0)) ?_⟩
    intro r
    rw [Nat.prime_two.factorization_pow]
    by_cases hr : r=2
    · subst r; simp
    · by_cases h3 : r=3
      · subst r; simpa using h0
      · simpa [hr,Ne.symm hr] using hz r hr h3
  apply Nat.eq_of_factorization_eq (Nat.succ_ne_zero q) (by positivity)
  intro r
  rw [Nat.factorization_mul (by decide : 3 ≠ 0) (pow_ne_zero _ (by decide : 2 ≠ 0)),
    Nat.prime_three.factorization,Nat.prime_two.factorization_pow,Finsupp.add_apply]
  by_cases h2 : r=2
  · subst r; simp
  by_cases h3 : r=3
  · subst r; simpa using hs
  simpa [h2,h3,Ne.symm h2,Ne.symm h3] using hz r h2 h3

theorem eleven_or_large {q j : ℕ} (h2 : q ≠ 2) (h5 : q ≠ 5) (h23 : q ≠ 23)
    (h : q+1 = 3*2^j) : q = 11 ∨ 47 ≤ q := by
  by_cases hj : 4 ≤ j
  · have hl : 2^4 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
    omega
  · interval_cases j <;> norm_num at h <;> omega

end ExceptionalLeaf

namespace ExceptionalLeaf
open Residual1539

theorem leaf_product {Q E : Finset ℕ} (hsub : E ⊆ Q)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ 1)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,5,19,23,137,547} : Finset ℕ))
    (hfac : ∀ q ∈ E, ∀ c : ℕ, c.Prime → c ∣ q+1 → c = 2 ∨ c = 3)
    (hnon : ∀ q ∈ E, ¬ ∃ j : ℕ, q+1 = 2^j) :
    (∏ q ∈ E, weight q) ≤ max (weight 11) (48/46 : ℚ) := by
  classical
  by_cases h : E.Nonempty
  · obtain ⟨q,hq⟩ := h
    have hc := classify (hsub hq) hv (hfac q hq) (hnon q hq)
    have hd : 3 ∣ q+1 := by rw [hc]; exact dvd_mul_right .. 
    have hpos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
    have hle := Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization 3)
      (fun _ _ ↦ Nat.zero_le _) (hsub hq)
    obtain ⟨p,hp,hu⟩ := unique_three (Q := Q) (Nat.le_antisymm hv (hpos.trans_le hle))
    have heq (r : ℕ) (hr : r ∈ E) : r = p := by
      have hh := classify (hsub hr) hv (hfac r hr) (hnon r hr)
      exact hu _ ⟨hsub hr,⟨_,hh⟩⟩
    have hsingle : E = {q} := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_singleton.mpr ((heq x hx).trans (heq q hq).symm)
      · rintro hx
        exact (Finset.mem_singleton.mp hx) ▸ hq
    rw [hsingle,Finset.prod_singleton]
    have hq' := (hQ q (hsub hq)).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hq'
    rcases eleven_or_large hq'.1 hq'.2.2.1 hq'.2.2.2.2.1
      (classify (hsub hq) hv (hfac q hq) (hnon q hq)) with h11 | h47
    · rw [h11]; exact le_max_left _ _
    · apply le_trans ((wt_upper _).trans (cap_antitone (j := 47) (by decide) h47))
      apply le_trans _ (le_max_right _ _)
      norm_num [cap]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.prod_empty]
    exact le_trans (by norm_num : (1:ℚ) ≤ 48/46) (le_max_right _ _)

end ExceptionalLeaf

namespace Residual1539

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem residual_paths (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 5, 19, 23, 137, 547} : Finset ℕ))
    (hv : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 1)
    (hchildren : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
      c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q) :
    (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤
      (weight 7 * weight 31 * weight 127 * (2048 / 2047)) *
        max (weight 11) (48 / 46 : ℚ) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have large {c : ℕ} (hc : c.Prime) (h2 : c ≠ 2) (h3 : c ≠ 3) : 5 ≤ c := by
    have := hc.two_le
    rcases hc.eq_two_or_odd with he | ho
    · contradiction
    · omega
  have h2 {p} (hp : p ∈ Q) : p ≠ 2 := by
    rintro rfl
    exact (hQ 2 hp).2 (by simp)
  have h3 {p} (hp : p ∈ Q) : p ≠ 3 := by
    rintro rfl
    exact (hQ 3 hp).2 (by simp)
  have hbig {p} (hp : p ∈ Q) : 5 ≤ p := large (hQ _ hp).1 (h2 hp) (h3 hp)
  have hchild {p} (hp : p ∈ Q) (hg1 : g p ≠ 1) :
      g p ∈ Q ∧ ∀ r ∈ Q, g p ∣ r+1 → r = p := by
    obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hg1
    apply hchildren (g p) hc (large hc hc2 (by simpa only [Finset.mem_singleton] using hc3)) p hp (hg p).1
  have hdbl {p} (hp : p ∈ Q) (hc : g p ∈ Q) : 2*g p ≤ p+1 :=
    two_mul_le (hQ _ hc).1 (h2 hc) (hQ p hp).1 (h2 hp) (hg p).1
  let L := Q.filter (fun q ↦ g q ∉ Q)
  have hL : L ⊆ Q := Finset.filter_subset _ _
  have pos {p} (hp : p ∈ Q) : 0 < weight p := by
    have hx := wt_lower (hbig hp)
    have hn : (0 : ℚ) ≤ 1 / (p : ℚ) := one_div_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  have hpath : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤ ∏ q ∈ L, weight q := by
    apply path_bound g weight Q.card Q rfl (fun p hp ↦ (hQ p hp).1.pos)
    · intro p hp hc
      have := hdbl hp hc
      have := hbig hc
      omega
    · intro p hp p' hp' hc heq
      have hn := (hQ _ hc).1.ne_one
      exact ((hchild hp hn).2 p' hp' (heq ▸ (hg p').1)).symm
    · exact fun p hp ↦ wt_lower (hbig hp)
    · exact fun p hp hc ↦ step (hbig hc) (hQ p hp).1 (hg p).1 (hdbl hp hc)
  have hfac {q} (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (hd : c ∣ q+1) :
      c = 2 ∨ c = 3 := by
    by_cases htwo : c = 2
    · exact Or.inl htwo
    · right
      have hone : g q = 1 := by
        by_contra hn
        exact (Finset.mem_filter.mp hq).2 (hchild (hL hq) hn).1
      simpa only [Finset.mem_singleton] using (hg q).2.1 hone c hc htwo hd
  let M := L.filter (fun q ↦ ∃ j : ℕ, q+1 = 2^j)
  let E := L.filter (fun q ↦ ¬ ∃ j : ℕ, q+1 = 2^j)
  have hmL : M ⊆ L := Finset.filter_subset _ _
  have heL : E ⊆ L := Finset.filter_subset _ _
  have hM := mersenne_bound weight M (fun q hq ↦ (hQ q (hL (hmL hq))).1)
    (fun q hq ↦ (Finset.mem_filter.mp hq).2)
    (fun q hq ↦ ⟨pos (hL (hmL hq)), wt_upper q⟩)
    (by norm_num [weight])
  have hE := ExceptionalLeaf.leaf_product (heL.trans hL) hv hQ
    (fun q hq ↦ hfac (heL hq)) (fun q hq ↦ (Finset.mem_filter.mp hq).2)
  have hsplit : (∏ q ∈ M, weight q) * (∏ q ∈ E, weight q) = ∏ q ∈ L, weight q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q ↦ ∃ j : ℕ, q+1 = 2^j) weight
  rw [show weight 3 = 1 by norm_num [weight], one_mul] at hM
  apply hpath.trans
  rw [← hsplit]
  exact mul_le_mul hM hE (Finset.prod_nonneg (fun q hq ↦ (pos (hL (heL hq))).le))
    (by norm_num [weight])
end Residual1539

namespace Residual243
open Finset
theorem balance {a b : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (c : ℕ) (hc : c.Prime) (hc5 : 5 ≤ c)
    (hE : (2 ^ a + 1) * (∏ p ∈ Q, (p+1)) = 2 ^ b * 243 * (∏ p ∈ Q, p)) :
    (2 ^ a + 1).factorization c + (∑ p ∈ Q, (p+1).factorization c) =
      (if c ∈ Q then 1 else 0) := by
  classical
  have hpQ : 0 < ∏ p ∈ Q, p := Finset.prod_pos (fun p hp ↦ (hQ p hp).pos)
  have hsQ : 0 < ∏ p ∈ Q, (p+1) := Finset.prod_pos (fun p _ ↦ Nat.succ_pos p)
  have h2 : ((2:ℕ)^b).factorization c = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_pow h)
    omega
  have h243 : (243 : ℕ).factorization c = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [show (243:ℕ)=3^5 by decide]
    intro h
    have := Nat.le_of_dvd (by decide : 0<3) (hc.dvd_of_dvd_pow h)
    omega
  have hprod : (∏ p ∈ Q, p).factorization c = if c ∈ Q then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p hp ↦ (hQ p hp).ne_zero)]
    calc (∑ p ∈ Q, p.factorization c) = ∑ p ∈ Q, (if p = c then 1 else 0) := by
           apply Finset.sum_congr rfl
           intro p hp
           rw [(hQ p hp).factorization, Finsupp.single_apply]
         _ = _ := by simp
  have he := congrArg (fun n : ℕ ↦ n.factorization c) hE
  change ((2 ^ a + 1) * (∏ p ∈ Q, (p+1))).factorization c =
    (2 ^ b * 243 * (∏ p ∈ Q, p)).factorization c at he
  rw [Nat.factorization_mul (a := 2^a + 1) (by positivity) hsQ.ne',
      Nat.factorization_mul (a := 2^b * 243) (by positivity) hpQ.ne',
      Nat.factorization_mul (a := 2^b) (b := 243) (by positivity) (by decide)] at he
  simpa only [Finsupp.add_apply, h2, h243, hprod, zero_add,
    Nat.factorization_prod_apply (g := fun p : ℕ ↦ p+1) (fun p _ ↦ Nat.succ_ne_zero p)] using he

theorem closure {a b : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
      c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q := by
  intro c hc hc5 q hq hd
  have hb := balance hQ c hc hc5 hE
  have hpos : 0 < (q+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd
  have hle : (q+1).factorization c ≤ ∑ p ∈ Q, (p+1).factorization c :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((x+1).factorization c)) hq
  have hmem : c ∈ Q := by
    by_contra h
    rw [if_neg h] at hb
    omega
  rw [if_pos hmem] at hb
  refine ⟨hmem, ?_⟩
  intro r hr hrd
  by_contra hne
  have hrpos : 0 < (r+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero r) hrd
  have hrle : (r+1).factorization c ≤ ∑ p ∈ Q.erase q, (p+1).factorization c :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le ((x+1).factorization c)) (Finset.mem_erase.mpr ⟨hne,hr⟩)
  have hsplit := Finset.sum_erase_add Q (fun p : ℕ ↦ (p+1).factorization c) hq
  omega

theorem seed {a b c : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    (hc : c.Prime) (hc5 : 5 ≤ c) (hd : c ∣ 2^a+1) :
    c ∈ Q ∧ ∀ r ∈ Q, ¬ c ∣ r+1 := by
  have hv := balance hQ c hc hc5 hE
  have hpos : 0 < (2^a+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have hm : c ∈ Q := by by_contra h; rw [if_neg h] at hv; omega
  refine ⟨hm,?_⟩
  rw [if_pos hm] at hv
  intro r hr h
  have hpos' : 0 < (r+1).factorization c := hc.factorization_pos_of_dvd (Nat.succ_ne_zero r) h
  have hle := Finset.single_le_sum (f := fun x : ℕ ↦ (x+1).factorization c)
    (fun _ _ ↦ Nat.zero_le _) hr
  omega

end Residual243

namespace Residual243
open Finset

theorem product_contradiction {Q : Finset ℕ} {b : ℕ}
    (hb : 4 ≤ b) (hQ : ∀ p ∈ Q, 0 < p)
    (hprod : ∏ p ∈ Q, (1+1/(p:ℚ)) ≤ 1893/1000)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) : False := by
  have hratio : (∏ p ∈ Q, (1+1/(p:ℚ))) =
      (∏ p ∈ Q, ((p:ℚ)+1)) / ∏ p ∈ Q, (p:ℚ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hpos : (0:ℚ) < p := by exact_mod_cast hQ p h
    field_simp
  rw [hratio, div_le_iff₀ (Finset.prod_pos fun p h => by exact_mod_cast hQ p h)] at hprod
  have hE' : ((2:ℚ)^(b+7)+1) * (∏ p ∈ Q, ((p:ℚ)+1)) =
      2^b * 243 * (∏ p ∈ Q, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) hE
  have hp : 0 < ∏ p ∈ Q, (p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hQ p h
  have hz : (2:ℚ)^4 ≤ 2^b := pow_le_pow_right₀ (by norm_num) hb
  have hr : (2:ℚ)^(b+7)+1 ≤ (2049/16)*2^b := by rw [pow_add]; norm_num at hz ⊢; linarith
  have hf : (0:ℚ) ≤ ∏ p ∈ Q, ((p:ℚ)+1) := Finset.prod_nonneg fun p _ => by positivity
  have h₁ := mul_le_mul_of_nonneg_right hr hf
  have h₂ := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (2049/16:ℚ)*2^b by positivity)
  have h₃ := mul_pos (show 0 < (2:ℚ)^b by positivity) hp
  linarith

private theorem strip {Q F : Finset ℕ} {b : ℕ} (hb : 4 ≤ b)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    (hfour : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (sub : F ⊆ Q) (h5 : 5 ∈ F) (h19 : 19 ∈ F)
    (cost : 3 ≤ ∑ p ∈ F, (p+1).factorization 3)
    (ratio : ∏ p ∈ F, (1+1/(p:ℚ)) ≤ 1266/1000)
    (taken : ∀ c ∈ F, c ∣ 2^(b+7)+1 ∨ ∃ q ∈ F, c ∣ q+1) : False := by
  classical
  let R := Q \ F
  have qr : R ⊆ Q := Finset.sdiff_subset
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  have forbidden (c : ℕ) (hp : c.Prime) (large : 5 ≤ c) (r : ℕ) (hr : r ∈ R) (div : c ∣ r+1) : c ∈ R := by
    obtain ⟨mem,uniq⟩ := hc c hp large r (qr hr) div
    refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
    intro hF
    rcases taken c hF with hd | ⟨q,hq,hdiv⟩
    · exact (seed prime hE hp large hd).2 r (qr hr) div
    · exact (Finset.mem_sdiff.mp hr).2 (uniq q (sub hq) hdiv ▸ hq)
  have hR (p : ℕ) (hr : p ∈ R) : p.Prime ∧ p ∉ ({2,3,5,19,23,137,547} : Finset ℕ) := by
    obtain ⟨h,hs⟩ := hQ p (qr hr)
    have hf := (Finset.mem_sdiff.mp hr).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs ⊢
    exact ⟨h,hs.1,hs.2.1,fun e => hf (e ▸ h5),fun e => hf (e ▸ h19),hs.2.2⟩
  have budget : ∑ p ∈ R, (p+1).factorization 3 ≤ 1 := by
    have eq := Finset.sum_sdiff (f := fun x : ℕ => (x+1).factorization 3) sub
    change (∑ p ∈ R, (p+1).factorization 3) + (∑ p ∈ F, (p+1).factorization 3) = _ at eq
    omega
  have rp := Residual1539.residual_paths R hR budget (fun c hp h5 r hr hd =>
    ⟨forbidden c hp h5 r hr hd,fun s hs hsd => (hc c hp h5 r (qr hr) hd).2 s (qr hs) hsd⟩)
  have rb : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ 299/200 :=
    rp.trans (by norm_num [Residual1539.weight])
  apply product_contradiction hb (fun p hp => (prime p hp).pos) _ hE
  rw [← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub]
  exact (mul_le_mul rb ratio (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)).trans (by norm_num)


/-- For odd exponents on the residual 243 balance, neither 11 nor 13
can divide the exponent. This uses only an upper bound of four on the
total three-adic valuation of the successors. -/
theorem exclude_eleven_thirteen {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7))
    (hfour : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 11 ∣ b+7 ∧ ¬ 13 ∣ b+7 := by
  have pr := fun p hp => (hQ p hp).1
  have hc := closure pr hE
  have lift {d c : ℕ} (hseed : c ∣ 2^d+1) (hd : d ∣ b+7) : c ∣ 2^(b+7)+1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk] at ha ⊢
    rw [pow_mul]
    exact hseed.trans (by simpa only [one_pow] using (Nat.odd_mul.mp ha).2.nat_add_dvd_pow_add_pow (2^d) 1)
  have lower {d : ℕ} (h : d ∣ b+7) : d ≤ b+7 := Nat.le_of_dvd (by omega) h
  have val5 : 1 ≤ (5+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have val683 : 2 ≤ (683+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  constructor
  · intro h11
    have hs := lift (d:=11) (c:=683) (by decide) h11
    have hp := (seed pr hE (by norm_num : Nat.Prime 683) (by decide) hs).1
    have h19 := (hc 19 (by decide) (by decide) 683 hp (by decide)).1
    have h5 := (hc 5 (by decide) (by decide) 19 h19 (by decide)).1
    have lo := lower h11
    apply strip (F:={5,19,683}) (by omega) hQ hE hfour (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption)
      (by decide) (by decide)
      (by norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at val5 val683 ⊢ <;> omega)
      (by norm_num [Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton])
    intro c h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact Or.inr ⟨19,by decide,by decide⟩
    · exact Or.inr ⟨683,by decide,by decide⟩
    · exact Or.inl hs
  · intro h13
    have hs := lift (d:=13) (c:=2731) (by decide) h13
    have hp := (seed pr hE (by norm_num : Nat.Prime 2731) (by decide) hs).1
    have h683 := (hc 683 (by norm_num) (by decide) 2731 hp (by decide)).1
    have h19 := (hc 19 (by decide) (by decide) 683 h683 (by decide)).1
    have h5 := (hc 5 (by decide) (by decide) 19 h19 (by decide)).1
    have lo := lower h13
    apply strip (F:={5,19,683,2731}) (by omega) hQ hE hfour (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
      (by decide) (by decide)
      (by norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at val5 val683 ⊢ <;> omega)
      (by norm_num [Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton])
    intro c h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Or.inr ⟨19,by decide,by decide⟩
    · exact Or.inr ⟨683,by decide,by decide⟩
    · exact Or.inr ⟨2731,by decide,by decide⟩
    · exact Or.inl hs
end Residual243

namespace Residual1539
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem residual_fifteen (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 7} : Finset ℕ))
    (hv : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 1)
    (hchildren : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ q ∈ Q, c ∣ q+1 →
      c ∈ Q ∧ ∀ r ∈ Q, c ∣ r+1 → r = q) :
    (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤
      (weight 31 * weight 127 * (2048 / 2047)) * (4/3) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have large {c : ℕ} (hc : c.Prime) (h2 : c ≠ 2) (h3 : c ≠ 3) : 5 ≤ c := by
    have := hc.two_le
    rcases hc.eq_two_or_odd with he | ho
    · contradiction
    · omega
  have h2 {p} (hp : p ∈ Q) : p ≠ 2 := by
    rintro rfl
    exact (hQ 2 hp).2 (by simp)
  have h3 {p} (hp : p ∈ Q) : p ≠ 3 := by
    rintro rfl
    exact (hQ 3 hp).2 (by simp)
  have hbig {p} (hp : p ∈ Q) : 5 ≤ p := large (hQ _ hp).1 (h2 hp) (h3 hp)
  have hchild {p} (hp : p ∈ Q) (hg1 : g p ≠ 1) :
      g p ∈ Q ∧ ∀ r ∈ Q, g p ∣ r+1 → r = p := by
    obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hg1
    apply hchildren (g p) hc (large hc hc2 (by simpa only [Finset.mem_singleton] using hc3)) p hp (hg p).1
  have hdbl {p} (hp : p ∈ Q) (hc : g p ∈ Q) : 2*g p ≤ p+1 :=
    two_mul_le (hQ _ hc).1 (h2 hc) (hQ p hp).1 (h2 hp) (hg p).1
  let L := Q.filter (fun q ↦ g q ∉ Q)
  have hL : L ⊆ Q := Finset.filter_subset _ _
  let w := fun x : ℕ => if x = 5 then (4/3 : ℚ) else if x = 7 then 1 else weight x
  have wold (x : ℕ) : w x ≤ weight x := by
    by_cases h : x=5
    · subst x; norm_num [w,weight,cap]
    by_cases h' : x=7
    · subst x; norm_num [w,weight]
    simp [w,h,h']
  have wlow {x} (hx : x ∈ Q) : 1+1/(x:ℚ) ≤ w x := by
    have h7 : x ≠ 7 := fun h => (hQ x hx).2 (by simp [h])
    by_cases h : x=5
    · subst x; norm_num [w]
    simpa [w,h,h7] using wt_lower (hbig hx)
  have wstep {q c} (hq : q ∈ Q) (hc : c ∈ Q) (hd : c ∣ q+1) (dbl : 2*c ≤ q+1) :
      (1+1/(c:ℚ))*w q ≤ w c := by
    have h7 : c ≠ 7 := fun h => (hQ c hc).2 (by simp [h])
    by_cases h5 : c=5
    · subst c
      have bound : 19 ≤ q := by
        by_contra! h
        have hp := (hQ q hq).1
        interval_cases q <;> first | omega | (norm_num at hp; done) | (norm_num at hd; done)
      have h := (wold q).trans ((wt_upper q).trans (cap_antitone (by decide : 2 ≤ 19) bound))
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 1+1/5)).trans (by norm_num [w,cap])
    calc
      _ ≤ (1+1/(c:ℚ))*weight q := mul_le_mul_of_nonneg_left (wold q) (by positivity)
      _ ≤ weight c := step (hbig hc) (hQ q hq).1 hd dbl
      _ = _ := by simp [w,h5,h7]
  have pos {p} (hp : p ∈ Q) : 0 < w p := by
    have hx := wlow hp
    have hn : (0 : ℚ) ≤ 1 / (p : ℚ) := one_div_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  have hpath : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤ ∏ q ∈ L, w q := by
    apply path_bound g w Q.card Q rfl (fun p hp ↦ (hQ p hp).1.pos)
    · intro p hp hc
      have := hdbl hp hc
      have := hbig hc
      omega
    · intro p hp p' hp' hc heq
      have hn := (hQ _ hc).1.ne_one
      exact ((hchild hp hn).2 p' hp' (heq ▸ (hg p').1)).symm
    · exact fun p hp ↦ wlow hp
    · exact fun p hp hc ↦ wstep hp hc (hg p).1 (hdbl hp hc)
  have hfac {q} (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (hd : c ∣ q+1) :
      c = 2 ∨ c = 3 := by
    by_cases htwo : c = 2
    · exact Or.inl htwo
    · right
      have hone : g q = 1 := by
        by_contra hn
        exact (Finset.mem_filter.mp hq).2 (hchild (hL hq) hn).1
      simpa only [Finset.mem_singleton] using (hg q).2.1 hone c hc htwo hd
  let M := L.filter (fun q ↦ ∃ j : ℕ, q+1 = 2^j)
  let E := L.filter (fun q ↦ ¬ ∃ j : ℕ, q+1 = 2^j)
  have hmL : M ⊆ L := Finset.filter_subset _ _
  have heL : E ⊆ L := Finset.filter_subset _ _
  have hM := mersenne_bound w M (fun q hq ↦ (hQ q (hL (hmL hq))).1)
    (fun q hq ↦ (Finset.mem_filter.mp hq).2)
    (fun q hq ↦ ⟨pos (hL (hmL hq)), (wold q).trans (wt_upper q)⟩)
    (by norm_num [w,weight])
  have hE : (∏ q ∈ E, w q) ≤ 4/3 := by
    by_cases hn : E.Nonempty
    · obtain ⟨q,hq⟩ := hn
      have tr (x : ℕ) (hx : x ∈ E) : 3 ∣ x+1 := by
        have e := ExceptionalLeaf.classify (hL (heL hx)) hv (hfac (heL hx)) (Finset.mem_filter.mp hx).2
        rw [e]; exact dvd_mul_right ..
      have val := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (tr q hq)
      have le := Finset.single_le_sum (f:=fun x : ℕ => (x+1).factorization 3) (fun _ _ => Nat.zero_le _) (hL (heL hq))
      obtain ⟨u,_,hu⟩ := ExceptionalLeaf.unique_three (Q:=Q) (Nat.le_antisymm hv (by exact val.trans_le le))
      have uniq (x : ℕ) (hx : x ∈ E) := hu x ⟨hL (heL hx),tr x hx⟩
      have eq : E = {q} := by
        ext x
        constructor
        · intro hx; exact Finset.mem_singleton.mpr ((uniq x hx).trans (uniq q hq).symm)
        · intro hx; exact Finset.mem_singleton.mp hx ▸ hq
      rw [eq,Finset.prod_singleton]
      by_cases h5 : q=5
      · subst q; norm_num [w]
      have hlo := hbig (hL (heL hq))
      have hp := (hQ q (hL (heL hq))).1
      have seven : 7 ≤ q := by
        by_contra! h
        have : q=6 := by omega
        subst q; norm_num at hp
      exact ((wold q).trans ((wt_upper q).trans (cap_antitone (by decide : 2 ≤ 7) seven))).trans (by norm_num [cap])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.prod_empty]; norm_num
  have hsplit : (∏ q ∈ M, w q) * (∏ q ∈ E, w q) = ∏ q ∈ L, w q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q ↦ ∃ j : ℕ, q+1 = 2^j) w
  have hMb : (∏ q ∈ M, w q) ≤ weight 31 * weight 127 * (2048/2047) := by
    simpa [w,weight] using hM
  apply hpath.trans
  rw [← hsplit]
  exact mul_le_mul hMb hE (Finset.prod_nonneg (fun q hq ↦ (pos (hL (heL hq))).le))
    (by norm_num [w,weight])
end Residual1539

namespace Residual243
open Finset
theorem exclude_fifteen {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7)) (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 3)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 15 ∣ b+7 := by
  classical
  intro hd
  have lo : 15 ≤ b+7 := Nat.le_of_dvd (by omega) hd
  obtain ⟨k,hk⟩ := hd
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift (c : ℕ) (h : c ∣ 2^15+1) : c ∣ 2^(b+7)+1 := by
    rw [hk,pow_mul]
    exact h.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^15) 1)
  have prime := fun p hp => (hQ p hp).1
  have hc := closure prime hE
  have hs11 := lift 11 (by decide)
  have hs331 := lift 331 (by decide)
  have h11 := (seed prime hE (by norm_num : Nat.Prime 11) (by decide) hs11).1
  have h331 := (seed prime hE (by norm_num : Nat.Prime 331) (by decide) hs331).1
  have h83 := (hc 83 (by norm_num) (by decide) 331 h331 (by decide)).1
  have h7 := (hc 7 (by norm_num) (by decide) 83 h83 (by decide)).1
  let F : Finset ℕ := {7,11,83,331}
  have sub : F ⊆ Q := by intro x hx; simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have taken : ∀ c ∈ F, c ∣ 2^(b+7)+1 ∨ ∃ q ∈ F, c ∣ q+1 := by
    intro c h
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Or.inr ⟨83,by decide,by decide⟩
    · exact Or.inl hs11
    · exact Or.inr ⟨331,by decide,by decide⟩
    · exact Or.inl hs331
  have p11 : 1 ≤ (11+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have p83 : 1 ≤ (83+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have cost : 2 ≤ ∑ p ∈ F, (p+1).factorization 3 := by
    norm_num [F,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at p11 p83 ⊢
    omega
  have ratio : (∏ p ∈ F, (1+1/(p:ℚ))) ≤ 127/100 := by
    norm_num [F,Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton]
  let R := Q \ F
  have qr : R ⊆ Q := Finset.sdiff_subset
  have forbidden (c : ℕ) (hp : c.Prime) (large : 5 ≤ c) (r : ℕ) (hr : r ∈ R) (div : c ∣ r+1) : c ∈ R := by
    obtain ⟨mem,uniq⟩ := hc c hp large r (qr hr) div
    refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
    intro hF
    rcases taken c hF with hd | ⟨q,hq,hdiv⟩
    · exact (seed prime hE hp large hd).2 r (qr hr) div
    · exact (Finset.mem_sdiff.mp hr).2 (uniq q (sub hq) hdiv ▸ hq)
  have hR (p : ℕ) (hr : p ∈ R) : p.Prime ∧ p ∉ ({2,3,7} : Finset ℕ) := by
    obtain ⟨h,hs⟩ := hQ p (qr hr)
    have hf := (Finset.mem_sdiff.mp hr).2
    simp only [F,Finset.mem_insert,Finset.mem_singleton,not_or] at hs hf ⊢
    exact ⟨h,hs.1,hs.2.1,hf.1⟩
  have left : ∑ p ∈ R, (p+1).factorization 3 ≤ 1 := by
    have eq := Finset.sum_sdiff (f := fun x : ℕ => (x+1).factorization 3) sub
    change (∑ p ∈ R, (p+1).factorization 3) + (∑ p ∈ F, (p+1).factorization 3) = _ at eq
    omega
  have rp := Residual1539.residual_fifteen R hR left (fun c hp h5 r hr hd =>
    ⟨forbidden c hp h5 r hr hd,fun q hq hsd => (hc c hp h5 r (qr hr) hd).2 q (qr hq) hsd⟩)
  have rb : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ 143/100 := rp.trans (by norm_num [Residual1539.weight])
  apply product_contradiction (by omega) (fun p hp => (prime p hp).pos) _ hE
  rw [← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub]
  exact (mul_le_mul rb ratio (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)).trans (by norm_num)
end Residual243

namespace Residual243
theorem exclude_twentyone {Q : Finset ℕ} {b : ℕ}
    (prime : ∀ p ∈ Q, p.Prime) (ha : Odd (b+7))
    (budget : ∑ p ∈ Q, (p+1).factorization 3 ≤ 3)
    (E : (2^(b+7)+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p)) :
    ¬ 21 ∣ b+7 := by
  classical
  rintro ⟨k,hk⟩
  have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift (c : ℕ) (h : c ∣ 2^21+1) : c ∣ 2^(b+7)+1 := by
    rw [hk,pow_mul]
    exact h.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^21) 1)
  have hc := closure prime E
  have h43 := (seed prime E (by norm_num : Nat.Prime 43) (by decide) (lift 43 (by decide))).1
  have h5419 := (seed prime E (by norm_num : Nat.Prime 5419) (by decide) (lift 5419 (by decide))).1
  have h11 := (hc 11 (by decide) (by decide) 43 h43 (by decide)).1
  have h5 := (hc 5 (by decide) (by decide) 5419 h5419 (by decide)).1
  have h271 := (hc 271 (by norm_num) (by decide) 5419 h5419 (by decide)).1
  have h17 := (hc 17 (by decide) (by decide) 271 h271 (by decide)).1
  have sub : ({5,11,17} : Finset ℕ) ⊆ Q := by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3) sub (by intros; omega)
  have p5 : 1 ≤ (5+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have p11 : 1 ≤ (11+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have p17 : 2 ≤ (17+1:ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton] at le p5 p11 p17
  omega
end Residual243

namespace ResidualCyclo

theorem cast_pow_neg {p e : ℕ} (h : p ∣ 2^e+1) : (2 : ZMod p)^e = -1 := by
  have hzero := (ZMod.natCast_eq_zero_iff (2^e+1) p).mpr h
  push_cast at hzero
  exact eq_neg_of_add_eq_zero_left hzero

theorem prime_classes {p e : ℕ} (hp : p.Prime) (he : Odd e) (h : p ∣ 2^e+1) :
    p%8=1 ∨ p%8=3 := by
  have hepos : 0 < e := he.pos
  have hp2 : p ≠ 2 := by
    rintro rfl
    have ht := dvd_pow_self 2 hepos.ne'
    omega
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hp2).mp
  obtain ⟨k,hk⟩ := he
  refine ⟨(2:ZMod p)^(k+1),?_⟩
  have hpow := cast_pow_neg h
  calc
    (-2 : ZMod p) = 2 * (2:ZMod p)^e := by rw [hpow]; ring
    _ = (2:ZMod p)^(e+1) := (pow_succ' ..).symm
    _ = (2:ZMod p)^(k+1) * 2^(k+1) := by rw [← pow_add]; congr 1; omega

private theorem prime_product_one : ∀ m : ℕ, m ≠ 0 →
    (∀ p, p.Prime → p ∣ m → p%8=1) → m%8=1 := by
  apply Nat.recOnMul
  · simp
  · intro _ _; decide
  · intro p hp _ hall
    exact hall p hp dvd_rfl
  · intro x y hx hy hm hall
    rw [Nat.mul_mod,hx (left_ne_zero_of_mul hm) (fun p hp hd => hall p hp (hd.trans (dvd_mul_right ..))),
      hy (right_ne_zero_of_mul hm) (fun p hp hd => hall p hp (hd.trans (dvd_mul_left ..)))]

theorem extract {m e : ℕ} (hm : m%8=3) (he : Odd e) (hd : m ∣ 2^e+1) :
    ∃ p, p.Prime ∧ p ∣ m ∧ p%8=3 := by
  by_contra! h
  have hh := prime_product_one m (by omega) fun p hp hd' =>
    (prime_classes hp he (hd'.trans hd)).resolve_right (h p hp hd')
  omega

theorem residues9 {l : ℕ} (hl : l.Prime) (h17 : 17 ≤ l) : 2^l%9=2 ∨ 2^l%9=5 := by
  have hl2 := hl.odd_of_ne_two (by omega)
  have h3 : ¬3 ∣ l := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp h
    omega
  obtain ⟨k,hk⟩ := hl2
  have hmod : l%6=1 ∨ l%6=5 := by omega
  have hpow : 2^l%9=2^(l%6)%9 := by
    conv_lhs => rw [← Nat.div_add_mod l 6,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  rcases hmod with h|h <;> rw [hpow,h] <;> decide

theorem factors {l : ℕ} (hl : l.Prime) (h17 : 17 ≤ l) :
    let x := 2^l
    let y := x^2-x+1
    ∃ p r, p.Prime ∧ r.Prime ∧ p%8=3 ∧ r%8=3 ∧ p≠3 ∧ r≠3 ∧ p≠r ∧
      p ∣ (x+1)/3 ∧ r ∣ y/3 ∧ p ∣ x+1 ∧ r ∣ y ∧ r ∣ 2^(3*l)+1 := by
  dsimp only
  let x := 2^l
  let y := x^2-x+1
  have hx : 1 ≤ x := Nat.one_le_two_pow
  have hx2 : x ≤ x^2 := by simpa [pow_two] using Nat.mul_le_mul_left x hx
  have hx3 : 3 ∣ x+1 := by
    rcases residues9 hl h17 with h|h <;> dsimp [x] <;> omega
  have hy9 : y%9=3 := by
    have hsum : y+x = x*x+1 := by dsimp [y]; rw [← pow_two]; omega
    have hh := congrArg (·%9) hsum
    rw [Nat.add_mod,Nat.add_mod (x*x) 1,Nat.mul_mod] at hh
    rcases residues9 hl h17 with h|h <;> change x%9 = _ at h <;> rw [h] at hh <;> omega
  have hy3 : 3 ∣ y := by omega
  have hx8 : 8 ∣ x := pow_dvd_pow 2 (show 3 ≤ l by omega)
  have hy8 : y%8 = 1 := by
    obtain ⟨k,hk⟩ := hx8
    have h : y = 8*(k*(x-1))+1 := by
      dsimp [y]
      have heq : x*(x-1) = x^2-x := by rw [Nat.mul_sub,pow_two,mul_one]
      rw [← heq]
      nth_rw 1 [hk]
      ring
    omega
  have c1 : (x+1)/3 %8=3 := by omega
  have c2 : y/3 %8=3 := by omega
  have prod : (x+1)*y = 2^(3*l)+1 := by
    rw [Nat.mul_comm 3 l,pow_mul]
    change (x+1)*y = x^3+1
    have eq : y + x = x*x+1 := by dsimp [y]; rw [← pow_two]; omega
    nlinarith only [congrArg (fun t : ℕ => (x+1)*t) eq,eq]
  have ho := hl.odd_of_ne_two (show l≠2 by omega)
  have hd1 := Nat.div_dvd_of_dvd hx3
  have hd2 := Nat.div_dvd_of_dvd hy3
  obtain ⟨p,hp,hpd,hp8⟩ := extract c1 ho hd1
  obtain ⟨r,hr,hrd,hr8⟩ := extract c2 ((by decide : Odd 3).mul ho)
    (hd2.trans (prod ▸ dvd_mul_left y (x+1)))
  have hra : r ∣ y := hrd.trans hd2
  have hpa : p ∣ x+1 := hpd.trans hd1
  have hr3 : r≠3 := by rintro rfl; omega
  have hp3 : p≠3 := by
    rintro rfl
    rcases residues9 hl h17 with h|h <;> change x%9 = _ at h <;> omega
  have disj : p ≠ r := by
    rintro rfl
    have e : y+2*(x+1) = (x+1)*x+3 := by
      have hy : y+x = x*x+1 := by dsimp [y]; rw [← pow_two]; omega
      nlinarith only [hy]
    have hsum := Nat.dvd_add hra (dvd_mul_of_dvd_right hpa 2)
    rw [e] at hsum
    have hp' := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpa x)).mp hsum
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp')
  exact ⟨p,r,hp,hr,hp8,hr8,hp3,hr3,disj,hpd,hrd,hpa,hra,hra.trans (prod ▸ dvd_mul_left y (x+1))⟩

end ResidualCyclo

namespace ResidualCyclo
private theorem odd_pow_succ_dvd {d a : ℕ} (hd : d ∣ a) (ha : Odd a) :
    2^d+1 ∣ 2^a+1 := by
  obtain ⟨z,rfl⟩ := hd
  have hz := (Nat.odd_mul.mp ha).2
  rw [pow_mul]
  simpa only [one_pow] using hz.nat_add_dvd_pow_add_pow (2^d) 1

theorem two_roots {l a : ℕ} (hl : l.Prime) (h17 : 17 ≤ l) (ha : Odd a)
    (h3 : 3 ∣ a) (hla : l ∣ a/3) :
    ∃ p r, p.Prime ∧ r.Prime ∧ p%8=3 ∧ r%8=3 ∧ p≠3 ∧ r≠3 ∧ p≠r ∧
      p ∣ 2^a+1 ∧ r ∣ 2^a+1 := by
  obtain ⟨p,r,hp,hr,hp8,hr8,hp3,hr3,hne,_,_,hpd,_,hrd⟩ := factors hl h17
  have h3l : 3*l ∣ a := by
    have hh := Nat.mul_dvd_mul_left 3 hla
    rwa [Nat.mul_div_cancel' h3] at hh
  exact ⟨p,r,hp,hr,hp8,hr8,hp3,hr3,hne,hpd.trans (odd_pow_succ_dvd
    ((dvd_mul_left l 3).trans h3l) ha),hrd.trans (odd_pow_succ_dvd h3l ha)⟩
end ResidualCyclo

namespace ResidualCyclo
private theorem period_pow {m h : ℕ} (hm : 2^h % m = 1) (k : ℕ) :
    2^k % m = 2^(k%h) % m := by
  conv_lhs => rw [← Nat.div_add_mod k h,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod,hm]
  simp

theorem root_size {p a : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp3 : p%3=1)
    (hd : p ∣ 2^a+1) (h9 : ¬ 9 ∣ a) (h7 : ¬ 7 ∣ a) : 44 ≤ p := by
  by_contra! h
  have alt : p=19 ∨ p=43 := by omega
  rcases alt with rfl|rfl
  · have hh := period_pow (m:=19) (h:=18) (by decide) a
    have data : ∀ j : Fin 18, (2^j.val)%19=18 → j.val=9 := by decide
    have hrem := data ⟨a%18,Nat.mod_lt _ (by decide)⟩ (by change 2^(a%18)%19=18; omega)
    change a%18=9 at hrem
    omega
  · have hh := period_pow (m:=43) (h:=14) (by decide) a
    have data : ∀ j : Fin 14, (2^j.val)%43=42 → j.val=7 := by decide
    have hrem := data ⟨a%14,Nat.mod_lt _ (by decide)⟩ (by change 2^(a%14)%43=42; omega)
    change a%14=7 at hrem
    omega
end ResidualCyclo

namespace Search243
def products (B : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | q :: qs =>
    let ds := products B qs
    ds ++ ((ds.map (q * ·)).filter (· ≤ B))

def firstDouble (N : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | f+1,b => if N ≤ b then b else firstDouble N f (2*b)

def raw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => ((List.range (k+1)).map fun j =>
    firstDouble (N+1) (2*N).log2 (2*(3^j*z)) - 1)
def avail (X : List ℕ) := X.filter fun q => X.all fun p => (p+1)%q != 0
def cost (n : ℕ) : ℕ := if n%27=0 then 3 else if n%9=0 then 2 else if n%3=0 then 1 else 0
def budget (X : List ℕ) : ℕ := 3 - (X.map fun p => cost (p+1)).sum
def score (X : List ℕ) : ℕ := budget X + ((avail X).filter fun q =>
  q%3==2 || (q%3==1 && q%8==3 && decide (44≤q))).length
def num (X : List ℕ) : ℕ := (X.map (·+1)).prod
def goodUpper (X : List ℕ) (N : ℕ) : Prop :=
  128*(2^64+1)*num X*(N+1)^((avail X).length+budget X+1) <
  243*2^64*X.prod*(N-1)^((avail X).length+budget X)*(N-3)

instance (X : List ℕ) (N : ℕ) : Decidable (goodUpper X N) := by unfold goodUpper; infer_instance

inductive Cert where
  | cap | over | under
  | jump (M : ℕ) (factors : List ℕ) (next : Cert)
  | split (yes no : Cert)

def screen (N M : ℕ) (fs : List ℕ) (p : ℕ) : Bool :=
  decide (p<N ∨ M≤p ∨ p=23 ∨ p=137 ∨ p=547) ||
  fs.any fun d => decide (1<d ∧ d<p ∧ p%d=0)

def check (X : List ℕ) (N : ℕ) : Cert → Bool
  | .cap => decide (score X < 2)
  | .over => decide (243*X.prod ≤ 128*num X)
  | .under => decide (goodUpper X N)
  | .jump M fs t => decide (N≤M ∧ M≤2*N-1) &&
      (raw N (budget X) (avail X)).all (screen N M fs) && check X M t
  | .split a b => check (N::X) (N+1) a && check X (N+1) b

end Search243

namespace Search243
open Finset

/-- Products of subsets of a list, restricted as they are generated. -/

theorem mem_products {B : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ p ∈ F, p ∈ O) (pos : ∀ p ∈ F, 0<p)
    (cap : ∏ p ∈ F,p ≤ B) : (∏ p ∈ F,p) ∈ products B O := by
  induction O generalizing F with
  | nil =>
    have nil : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using sub p hp
    simp [nil,products]
  | cons q qs ih =>
    by_cases hq : q ∈ F
    · have ss : ∀ p ∈ F.erase q, p ∈ qs := by
        intro p hp
        exact (List.mem_cons.mp (sub p (mem_of_mem_erase hp))).resolve_left (ne_of_mem_erase hp)
      have eq := Finset.mul_prod_erase F (fun p : ℕ => p) hq
      have hle : ∏ p ∈ F.erase q,p ≤ ∏ p ∈ F,p := by
        rw [← eq]
        exact Nat.le_mul_of_pos_left _ (pos q hq)
      have hm := ih (F.erase q) ss (fun p hp => pos p (mem_of_mem_erase hp)) (hle.trans cap)
      apply List.mem_append_right _ (List.mem_filter.mpr ⟨?_,by simpa using cap⟩)
      exact List.mem_map.mpr ⟨_,hm,eq⟩
    · apply List.mem_append_left
      apply ih F _ pos cap
      intro p hp
      exact (List.mem_cons.mp (sub p hp)).resolve_left (fun eq => hq (eq ▸ hp))

/-- All doubles of b, in increasing order until the first one reaching N.
Only the first can occur in [N,2N). -/

theorem firstDouble_eq {b N i f : ℕ} (hf : i ≤ f)
    (lo : N ≤ 2^i*b) (hi : 2^i*b < 2*N) : firstDouble N f b = 2^i*b := by
  induction i generalizing f b with
  | zero =>
    simp only [pow_zero,one_mul] at *
    cases f <;> simp [firstDouble,lo]
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      have hb : b < N := by
        have hp : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ] at hi
        nlinarith
      rw [firstDouble,if_neg (by omega : ¬ N ≤ b)]
      rw [show 2^(i+1)*b = 2^i*(2*b) from by ring] at *
      exact ih (by omega) lo hi


theorem mem_raw {N k j i z p : ℕ} {O : List ℕ}
    (hN : N ≤ p) (hhi : p < 2*N-1) (hj : j ≤ k) (hi : 0 < i)
    (hz : z ∈ products N O) (eq : p+1=2^i*(3^j*z)) : p ∈ raw N k O := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have pos : 0 < 3^j*z := by by_contra! h; rw [show 3^j*z=0 from by omega, mul_zero] at eq; omega
  have e : 2^i*(2*(3^j*z)) = p+1 := by rw [eq,pow_succ]; ring
  have hpow : 2^i ≤ 2*N := (Nat.le_mul_of_pos_right _ (by positivity : 0<2*(3^j*z))).trans (by omega)
  have hf : i ≤ (2*N).log2 := (Nat.le_log2 (by omega)).mpr hpow
  have hh := firstDouble_eq (b:=2*(3^j*z)) hf (by omega : N+1≤2^i*(2*(3^j*z)))
    (by omega : 2^i*(2*(3^j*z))<2*(N+1))
  apply List.mem_flatMap.mpr
  refine ⟨z,hz,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩
  omega

end Search243

namespace Search243
open Finset
theorem shape {O : List ℕ} {k N p : ℕ} (hp : p.Prime) (hl : N ≤ p) (hN : 4≤N)
    (hu : p<2*N-1) (hk : (p+1).factorization 3 ≤ k)
    (small : ∀ c, c.Prime → 5≤c → c ∣ p+1 → c∈O ∧ (p+1).factorization c=1) :
    p ∈ raw N k O := by
  classical
  let n := p+1
  let F := n.primeFactors.filter fun q => q≠2 ∧ q≠3
  have hn : n ≠ 0 := by dsimp [n]; omega
  have primeF {c} (hc : c ∈ F) : c.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hc).1
  have hF {c} (hc : c ∈ F) : c ∈ O ∧ n.factorization c=1 := by
    obtain ⟨hpc,h2,h3⟩ := mem_filter.mp hc
    exact small c (primeF hc) (by have := (primeF hc).two_le; have := (primeF hc).eq_two_or_odd; omega)
      (Nat.dvd_of_mem_primeFactors hpc)
  have n2 : 2 ∉ F := by simp [F]
  have n3 : 3 ∉ F := by simp [F]
  have df := Nat.prod_primeFactors_pow_factorization hn
  have en : n.primeFactors ⊆ insert 2 (insert 3 F) := by
    intro c hc
    by_cases h2 : c=2
    · simp [h2]
    by_cases h3 : c=3
    · simp [h3]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,h2,h3⟩))
  have pe := Finset.prod_subset (f:=fun c => c^n.factorization c) en (by
    intro c _ hn'
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using hn'
    simp [z])
  have split : n = 2^n.factorization 2*(3^n.factorization 3*(∏ c ∈ F,c)) := by
    calc
      n = _ := df.trans pe
      _ = _ := by
        rw [prod_insert (by simp [n2]),prod_insert n3]
        congr 2
        exact prod_congr rfl fun c hc => by simp [(hF hc).2]
  have even : 2 ∣ n := by
    obtain ⟨a,h⟩ := hp.odd_of_ne_two (by omega)
    dsimp [n]
    exact ⟨a+1,by omega⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd hn even
  have wz : (2:ℕ) ≤ 2^n.factorization 2 :=
    (show 2^1 ≤ 2^n.factorization 2 from Nat.pow_le_pow_right (by decide) pos)
  have w3 : 1 ≤ 3^n.factorization 3 := Nat.one_le_pow _ _ (by decide)
  have bound : (∏ c ∈ F,c) ≤ N := by
    change p+1 = _ at split
    have le := Nat.mul_le_mul wz (Nat.mul_le_mul_right (∏ c ∈ F,c) w3)
    rw [one_mul, ← split] at le
    omega
  exact mem_raw hl hu hk pos (mem_products O F (fun c hc => (hF hc).1)
    (fun c hc => (primeF hc).pos) bound) split
end Search243

namespace Search243
open Finset
def Prefix (Q : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop :=
  X.Nodup ∧ ∀ q, q ∈ X ↔ q ∈ Q ∧ q < N

structure Rules (Q : Finset ℕ) : Prop where
  start : Prefix Q [] 5
  prime : ∀ q ∈ Q, q.Prime
  clean : ∀ q ∈ Q, q ≠ 23 ∧ q ≠ 137 ∧ q ≠ 547
  capacity : ∀ X N, Prefix Q X N → 2 ≤ score X
  excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod
  deficit : ∀ X N, 4 ≤ N → Prefix Q X N → ¬ goodUpper X N
  scan : ∀ X N, 4≤N → Prefix Q X N → ∀ q∈Q, N≤q → q<2*N-1 → q ∈ raw N (budget X) (avail X)

theorem sound {Q : Finset ℕ} (R : Rules Q) (t : Cert) (X : List ℕ) (N : ℕ)
    (hN : 4≤N) (h : Prefix Q X N) (valid : check X N t = true) : False := by
  induction t generalizing X N with
  | cap => exact (Nat.not_lt_of_le (R.capacity X N h)) (of_decide_eq_true valid)
  | «over» => exact (Nat.not_le.mpr (R.excess X N h)) (of_decide_eq_true valid)
  | «under» => exact R.deficit X N hN h (of_decide_eq_true valid)
  | jump M fs t ih =>
    obtain ⟨⟨hm,table⟩,go⟩ := (show (_ ∧ _) ∧ _ by simpa only [check,Bool.and_eq_true] using valid)
    obtain ⟨hl,hu⟩ := of_decide_eq_true hm
    apply ih X M (hN.trans hl) ⟨h.1,?_⟩ go
    intro p
    rw [h.2]
    constructor
    · exact fun ⟨hq,hp⟩ => ⟨hq,hp.trans_le hl⟩
    rintro ⟨hq,hp⟩
    refine ⟨hq,?_⟩
    by_contra! hn
    have hr := R.scan X N hN h p hq hn (hp.trans_le hu)
    have ht := List.all_eq_true.mp table p hr
    simp only [screen,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ht
    obtain ⟨h23,h137,h547⟩ := R.clean p hq
    rcases ht with hbad | ⟨d,_,hd,hp',hm⟩
    · omega
    have hdvd := Nat.dvd_of_mod_eq_zero hm
    rcases (Nat.dvd_prime (R.prime p hq)).mp hdvd with rfl|rfl <;> omega
  | split a b ia ib =>
    obtain ⟨ha,hb⟩ := (show _ ∧ _ by simpa only [check,Bool.and_eq_true] using valid)
    by_cases hn : N ∈ Q
    · apply ia (N::X) (N+1) (by omega) ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl N) ((h.2 N).mp hx).2,h.1⟩,?_⟩ ha
      intro q
      simp only [List.mem_cons,h.2]
      constructor
      · rintro (rfl | ⟨hq,lt⟩)
        · exact ⟨hn,by omega⟩
        · exact ⟨hq,by omega⟩
      · rintro ⟨hq,lt⟩
        by_cases he : q=N
        · exact Or.inl he
        · exact Or.inr ⟨hq,by omega⟩
    · apply ib X (N+1) (by omega) ⟨h.1,?_⟩ hb
      intro q
      rw [h.2]
      constructor
      · rintro ⟨hq,lt⟩; exact ⟨hq,by omega⟩
      · rintro ⟨hq,lt⟩
        have : q≠N := fun e => hn (e ▸ hq)
        exact ⟨hq,by omega⟩
end Search243

namespace Residual243
open Finset

/-- The prime-factor lemma from the upstream R1.H2.R1 reduction. -/
private theorem capacity_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

def openPrefix (X : Finset ℕ) : Finset ℕ :=
  X.filter (fun q => ∀ p ∈ X, ¬ q ∣ p+1)

/-- Every binary source either uses its own slot or has a unique charged prime
factor of its successor. Internal sources of residue one use an eligible open slot. -/
theorem capacity {a b : ℕ} {Q X R : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hX : X ⊆ Q)
    (hE : (2^a+1)*(∏ p ∈ Q, (p+1)) = 2^b*243*(∏ p ∈ Q, p))
    (hR : ∀ p ∈ R, p.Prime ∧ p ∣ 2^a+1 ∧ p%8=3 ∧ 5≤p ∧ (p%3=1 → 44≤p)) :
    R.card ≤ (∑ q ∈ Q \ X, (q+1).factorization 3) +
      ((openPrefix X).filter (fun q => q%3=2)).card +
      ((openPrefix X).filter (fun p => p%3=1 ∧ p%8=3 ∧ 44≤p)).card := by
  classical
  let A := (Q \ X).filter (fun q => q%3=2)
  let B := (openPrefix X).filter (fun q => q%3=2)
  let C := (openPrefix X).filter (fun p => p%3=1 ∧ p%8=3 ∧ 44≤p)
  have src (p) (hp : p ∈ R) : p ∈ Q ∧ ∀ r ∈ Q, ¬p ∣ r+1 :=
    seed hQ hE (hR p hp).1 (hR p hp).2.2.2.1 (hR p hp).2.1
  have assign (p) (hp : p ∈ R) : ∃ q ∈ A ∪ B ∪ C,
      q=p ∨ (q.Prime ∧ 5≤q ∧ q ∣ p+1) := by
    obtain ⟨prime,_,mod8,_,h44⟩ := hR p hp
    obtain ⟨pq,safe⟩ := src p hp
    have h3 : ¬3 ∣ p := by
      intro hd
      have he := (Nat.dvd_prime prime).mp hd
      omega
    by_cases px : p ∈ X
    · have po : p ∈ openPrefix X := mem_filter.mpr ⟨px,fun r hr => safe r (hX hr)⟩
      refine ⟨p,?_,Or.inl rfl⟩
      by_cases p2 : p%3=2
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨po,p2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨po,by omega,mod8,h44 (by omega)⟩)
    · by_cases p2 : p%3=2
      · exact ⟨p,mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨pq,px⟩,p2⟩)),Or.inl rfl⟩
      · obtain ⟨q,hq,hd,hm⟩ := capacity_prime_mod3 ((p+1)/4) (by omega)
        have he : p+1=4*((p+1)/4) := by omega
        have h5 : 5≤q := by
          by_contra! h
          have := hq.two_le
          have eq : q=2 := by omega
          rw [eq] at hd
          omega
        have hd' : q ∣ p+1 := he ▸ dvd_mul_of_dvd_right hd 4
        obtain ⟨qq,unique⟩ := closure hQ hE q hq h5 p pq hd'
        refine ⟨q,mem_union_left _ ?_,Or.inr ⟨hq,h5,hd'⟩⟩
        by_cases qx : q ∈ X
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨qx,?_⟩,hm⟩)
          intro r hr dv
          exact px (unique r (hX hr) dv ▸ hr)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨qq,qx⟩,hm⟩)
  choose f hf hrole using assign
  let rep (p : ℕ) := if h : p ∈ R then f p h else p
  have inj : (R : Set ℕ).InjOn rep := by
    intro p hp r hr he
    change p ∈ R at hp
    change r ∈ R at hr
    simp only [rep,dif_pos hp,dif_pos hr] at he
    have h₁ := hrole p hp
    have h₂ := hrole r hr
    rw [← he] at h₂
    rcases h₁ with ep | ⟨hq,h5,hd⟩ <;> rcases h₂ with er | ⟨_,_,hd'⟩
    · exact ep.symm.trans er
    · exact False.elim ((src p hp).2 r (src r hr).1 (ep ▸ hd'))
    · exact False.elim ((src r hr).2 p (src p hp).1 (er ▸ hd))
    · exact ((closure hQ hE _ hq h5 p (src p hp).1 hd).2 r (src r hr).1 hd').symm
  have count := card_le_card_of_injOn (s := R) (t := A ∪ B ∪ C) rep
    (fun p hp => by simpa [rep,show p ∈ R from hp] using hf p hp) inj
  have charged : A.card ≤ ∑ q ∈ Q \ X, (q+1).factorization 3 := by
    calc A.card = ∑ _q ∈ A, 1 := by simp
         _ ≤ ∑ q ∈ A, (q+1).factorization 3 := by
           apply sum_le_sum
           intro q hq
           exact (by decide : Nat.Prime 3).factorization_pos_of_dvd (Nat.succ_ne_zero _)
             (by have := (mem_filter.mp hq).2; omega)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  have u := card_union_le A B
  have v := card_union_le (A ∪ B) C
  change R.card ≤ _ + B.card + C.card
  omega

end Residual243

namespace FrontierTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem bound (Q O : Finset ℕ) (N k : ℕ) (hN : 4 ≤ N)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤
      (((N:ℚ)+1)/((N:ℚ)-1))^(O.card+k) * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  let B := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have props (q : ℕ) (h : g q ≠ 1) : (g q).Prime ∧ 5 ≤ g q := by
    obtain ⟨hp,h2,h3⟩ := (hg q).2.2.1 h
    have odd := hp.eq_two_or_odd.resolve_left h2
    have hz : g q ≠ 3 := fun hz => h3 (Finset.mem_singleton.mpr hz)
    have := hp.two_le
    exact ⟨hp,by omega⟩
  have memChild {q} (hq : q ∈ Q) (h : g q ≠ 1) :=
    child _ (props q h).1 (props q h).2 q hq (hg q).1
  have nontriv {q} (hm : g q ∈ Q) : g q ≠ 1 := (hQ _ hm).ne_one
  have small {q} (hq : q ∈ Q) (hm : g q ∈ Q) : 2*g q ≤ q+1 := by
    have hqr := hge q hq
    have hgr := hge _ hm
    exact two_mul_le (hQ _ hm) (by omega) (hQ q hq) (by omega) (hg q).1
  let L := Q.filter (fun q => g q ∉ Q)
  have lQ : L ⊆ Q := Finset.filter_subset _ _
  have hpath : (∏ q ∈ Q,(1+1/(q:ℚ))) ≤ ∏ q ∈ L,B q :=
    path_bound g B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun q hq hm => by have := small hq hm; have := (hQ _ hm).two_le; omega)
      (fun q hq r hr hm he => ((memChild hq (nontriv hm)).2 r hr (he ▸ (hg r).1)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq hm => B_step (hQ _ hm).two_le (small hq hm))
  let A := L.filter (fun q => g q ≠ 1)
  let C := L.filter (fun q => ¬g q ≠ 1)
  let D := C.filter (fun q => 3 ∣ q+1)
  let M := C.filter (fun q => ¬3 ∣ q+1)
  have aL : A ⊆ L := Finset.filter_subset _ _
  have cL : C ⊆ L := Finset.filter_subset _ _
  have dQ : D ⊆ Q := (Finset.filter_subset _ _).trans (cL.trans lQ)
  have mC : M ⊆ C := Finset.filter_subset _ _
  have haCard : A.card ≤ O.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      have h := (memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).1
      exact h.resolve_left (Finset.mem_filter.mp (aL hq)).2
    · intro q hq r hr he
      exact ((memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).2 r (lQ (aL hr))
        (he ▸ (hg r).1)).symm
  have hdCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg dQ (by simp)
    _ ≤ k := hv
  have pow2 (q : ℕ) (hq : q ∈ M) : q+1 = 2^(q+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q)
    intro c hc hd
    by_contra h2
    have hg1 := not_not.mp (Finset.mem_filter.mp (mC hq)).2
    have e := Finset.mem_singleton.mp ((hg q).2.1 hg1 c hc h2 hd)
    exact (Finset.mem_filter.mp hq).2 (e ▸ hd)
  have hM : (∏ q ∈ M, B q) ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ _ rfl hN (fun q hq => hge q (lQ (cL (mC hq))))
    intro q hq r hr hlt
    have eq := pow2 q hq
    have er := pow2 r hr
    have hlt' : (q+1).primeFactorsList.length < (r+1).primeFactorsList.length := by
      by_contra! hle
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlt')
    rw [pow_succ] at h
    omega
  have ratN : (4:ℚ) ≤ N := by exact_mod_cast hN
  have b1 : 1 ≤ B N := by dsimp [B]; rw [le_div_iff₀ (by linarith)]; linarith
  have major (T : Finset ℕ) (hT : T ⊆ Q) (j : ℕ) (hj : T.card ≤ j) :
      (∏ q ∈ T, B q) ≤ B N ^ j := by
    refine le_trans ?_ (pow_le_pow_right₀ b1 hj)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (hT hq)).pos)
      (fun q hq => B_anti (by omega) (hge q (hT hq)))
  have hm0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (lQ (cL (mC hq)))).pos
  have hd0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (dQ hq)).pos
  apply hpath.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => g q ≠ 1) B]
  change (∏ q ∈ A,B q) * (∏ q ∈ C,B q) ≤ B N ^ (O.card+k) * _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  rw [pow_add,mul_assoc]
  exact mul_le_mul (major A (aL.trans lQ) _ haCard)
    (mul_le_mul (major D dQ _ hdCard) hM hm0 (pow_nonneg (by linarith : 0 ≤ B N) _))
    (mul_nonneg hd0 hm0) (pow_nonneg (by linarith : 0 ≤ B N) _)

end FrontierTail

namespace Search243
open Finset Residual243

theorem avail_eq_openPrefix (X : List ℕ) :
    (avail X).toFinset = openPrefix X.toFinset := by
  ext p
  simp [avail,openPrefix,Nat.dvd_iff_mod_eq_zero]

theorem avail_nodup {X : List ℕ} (hn : X.Nodup) : (avail X).Nodup :=
  hn.filter _

theorem score_eq (X : List ℕ) (hn : X.Nodup) :
    score X = budget X +
      ((openPrefix X.toFinset).filter (fun q => q%3=2)).card +
      ((openPrefix X.toFinset).filter (fun p => p%3=1 ∧ p%8=3 ∧ 44≤p)).card := by
  let f := fun q : ℕ => q%3==2 || (q%3==1 && q%8==3 && decide (44≤q))
  let A := (openPrefix X.toFinset).filter fun q => q%3=2
  let B := (openPrefix X.toFinset).filter fun p => p%3=1 ∧ p%8=3 ∧ 44≤p
  have union : ((avail X).filter f).toFinset = A ∪ B := by
    ext p
    simp [A,B,f,← avail_eq_openPrefix,Bool.and_eq_true,Bool.or_eq_true]
    tauto
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p ha hb
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2.1
    omega
  change budget X + ((avail X).filter f).length = budget X + A.card + B.card
  rw [← List.toFinset_card_of_nodup ((avail_nodup hn).filter _),union,card_union_of_disjoint dis]
  omega

theorem prefix_budget {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ledger : ∑ q ∈ Q, (q+1).factorization 3 = 3) :
    ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 = budget X := by
  let v (q : ℕ) := (q+1).factorization 3
  have cost_eq (q) (hq : q ∈ X.toFinset) : cost (q+1) = v q := by
    have hv : v q ≤ 3 := by
      rw [← ledger]
      exact Finset.single_le_sum (f:=v) (by simp) (hX hq)
    have d (i : ℕ) : (q+1) % (3^i) = 0 ↔ i ≤ v q := by
      rw [← Nat.dvd_iff_mod_eq_zero,Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)]
    have d1 := d 1
    have d2 := d 2
    have d3 := d 3
    norm_num at d1 d2 d3
    unfold cost
    split_ifs <;> omega
  have es : (X.map (fun q => cost (q+1))).sum = ∑ q ∈ X.toFinset, v q := by
    rw [← List.sum_toFinset _ hn]
    exact sum_congr rfl cost_eq
  have total := Finset.sum_sdiff hX (f:=v)
  change _ = 3 - (X.map (fun q => cost (q+1))).sum
  rw [es]
  change (∑ q ∈ Q, v q) = 3 at ledger
  change (∑ q ∈ Q \ X.toFinset, v q) = _
  omega

theorem frontier_child {a b : ℕ} {Q : Finset ℕ} {X : List ℕ}
    (hq : ∀ q ∈ Q, q.Prime) (hX : X.toFinset ⊆ Q)
    (hE : (2^a+1)*(∏ p ∈ Q,(p+1))=2^b*243*(∏ p ∈ Q,p))
    {c p : ℕ} (hc : c.Prime) (hc5 : 5 ≤ c) (hp : p ∈ Q \ X.toFinset) (hd : c ∣ p+1) :
    (c ∈ Q \ X.toFinset ∨ c ∈ (avail X).toFinset) ∧
      ∀ r ∈ Q \ X.toFinset, c ∣ r+1 → r=p := by
  have ⟨hpQ,hpX⟩ := mem_sdiff.mp hp
  obtain ⟨cq,uniq⟩ := closure hq hE c hc hc5 p hpQ hd
  refine ⟨?_,fun r hr => uniq r (mem_sdiff.mp hr).1⟩
  by_cases cx : c ∈ X.toFinset
  · right
    rw [avail_eq_openPrefix]
    exact mem_filter.mpr ⟨cx,fun r hr hrD => hpX (uniq r (hX hr) hrD ▸ hr)⟩
  · exact Or.inl (mem_sdiff.mpr ⟨cq,cx⟩)

theorem shape_factors {a b N p : ℕ} {Q : Finset ℕ} {X : List ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hpref : ∀ q, q ∈ X ↔ q ∈ Q ∧ q<N)
    (hE : (2^a+1)*(∏ q ∈ Q,(q+1))=2^b*243*(∏ q ∈ Q,q))
    (hp : p ∈ Q) (hl : N≤p) (hu : p<2*N-1) (hN : 4≤N)
    (c : ℕ) (hc : c.Prime) (hc5 : 5≤c) (hd : c ∣ p+1) :
    c ∈ avail X ∧ (p+1).factorization c=1 := by
  have hX : X.toFinset ⊆ Q := fun q h => ((hpref q).mp (List.mem_toFinset.mp h)).1
  have pn : p ∈ Q \ X.toFinset :=
    mem_sdiff.mpr ⟨hp,fun h => (Nat.not_lt_of_ge hl) ((hpref p).mp (List.mem_toFinset.mp h)).2⟩
  have ⟨wherec,_⟩ := frontier_child hQ hX hE hc hc5 pn hd
  obtain ⟨cq,_⟩ := closure hQ hE c hc hc5 p hp hd
  have nc : c < N := by
    have hodd := (hQ p hp).eq_two_or_odd.resolve_left (by omega)
    have codd := hc.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨t,ht⟩ := hd
    have ht2 : 2 ≤ t := by
      by_contra! lt
      interval_cases t <;> simp only [Nat.mul_zero,Nat.mul_one] at ht <;> omega
    have := Nat.mul_le_mul_left c ht2
    omega
  have ch : c ∈ avail X := by
    rcases wherec with outside | inside
    · exact False.elim ((mem_sdiff.mp outside).2 (List.mem_toFinset.mpr ((hpref c).mpr ⟨cq,nc⟩)))
    · exact List.mem_toFinset.mp inside
  have hbal := balance hQ c hc hc5 hE
  rw [if_pos cq] at hbal
  have hv := hc.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
  have hs : (p+1).factorization c ≤ ∑ q ∈ Q, (q+1).factorization c := Finset.single_le_sum (f:=fun q : ℕ => (q+1).factorization c)
    (fun _ _ => Nat.zero_le _) hp
  have htotal : (∑ q ∈ Q, (q+1).factorization c) ≤ 1 := by omega
  exact ⟨ch,le_antisymm (hs.trans htotal) hv⟩
end Search243

namespace Search243
open Finset

private theorem ratioSplit {Q : Finset ℕ} {b N : ℕ} {X : List ℕ}
    (prime : ∀ p ∈ Q, p.Prime)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1)) = 2^b*243*(∏ p ∈ Q,p))
    (hp : Prefix Q X N) :
    128 * (1+1/(2:ℚ)^(b+7)) * (num X:ℚ) *
        (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) = 243 * (X.prod:ℚ) := by
  classical
  let T := Q \ X.toFinset
  let R := ∏ p ∈ T, (1+1/(p:ℚ))
  let D := ∏ p ∈ T, (p:ℚ)
  have sub : X.toFinset ⊆ Q := fun p h => ((hp.2 p).mp (List.mem_toFinset.mp h)).1
  have numX : (∏ p ∈ X.toFinset,(p+1)) = num X := List.prod_toFinset _ hp.1
  have denX : (∏ p ∈ X.toFinset,p) = X.prod := by
    simpa using (List.prod_toFinset (fun p : ℕ => p) hp.1)
  rw [← Finset.prod_sdiff (f:=fun p:ℕ => p+1) sub, ← Finset.prod_sdiff (f:=fun p:ℕ => p) sub,
      numX,denX] at hE
  have e : ((2:ℚ)^(b+7)+1)*((∏ p ∈ T, ((p:ℚ)+1))*(num X:ℚ)) =
      2^b*243*(D*(X.prod:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      T,D] using congrArg (Nat.cast : ℕ → ℚ) hE
  have dpos : 0 < D := Finset.prod_pos fun p hp => by
    exact_mod_cast (prime p (Finset.mem_sdiff.mp hp).1).pos
  have eqR : R*D = ∏ p ∈ T, ((p:ℚ)+1) := by
    dsimp [R,D]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have h : 0 < (p:ℚ) := by exact_mod_cast (prime p (Finset.mem_sdiff.mp hp).1).pos
    field_simp
  rw [← eqR] at e
  have e' : ((2:ℚ)^(b+7)+1)*(num X:ℚ)*R = 2^b*243*(X.prod:ℚ) := by
    apply mul_right_cancel₀ dpos.ne'
    linear_combination e
  change 128*(1+1/(2:ℚ)^(b+7))*(num X:ℚ)*R = 243*(X.prod:ℚ)
  field_simp
  rw [pow_add] at e' ⊢
  norm_num at e' ⊢
  linear_combination 128*e'

theorem excessRule {Q : Finset ℕ} {b N : ℕ} {X : List ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547}:Finset ℕ))
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1)) = 2^b*243*(∏ p ∈ Q,p))
    (_hb : 64 ≤ b+7) (hp : Prefix Q X N) : 128*num X < 243*X.prod := by
  have eqn := ratioSplit (fun p h => (hQ p h).1) hE hp
  have pos : (0:ℚ) < num X := by
    apply Nat.cast_pos.mpr
    exact List.prod_pos fun n hn => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hn
      omega
  have oneR : (1:ℚ) ≤ ∏ p ∈ Q \ X.toFinset,(1+1/(p:ℚ)) :=
    Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have ltP : (128:ℚ)*(num X:ℚ) < 128*(1+1/(2:ℚ)^(b+7))*(num X:ℚ) := by
    have h : (0:ℚ) < 1/2^(b+7) := by positivity
    nlinarith [mul_pos h pos]
  have bound := ltP.trans_le (le_mul_of_one_le_right (by positivity) oneR)
  rw [eqn] at bound
  exact_mod_cast bound

theorem deficitRule {Q : Finset ℕ} {b N : ℕ} {X : List ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547}:Finset ℕ))
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1)) = 2^b*243*(∏ p ∈ Q,p))
    (hb : 64 ≤ b+7) (hp : Prefix Q X N)
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/((N:ℚ)-1))^((avail X).length+budget X) *
      (((N:ℚ)+1)/((N:ℚ)-3))) (hN : 4≤N) : ¬goodUpper X N := by
  intro hg
  let t := (avail X).length+budget X
  change 128*(2^64+1)*num X*(N+1)^(t+1) < 243*2^64*X.prod*(N-1)^t*(N-3) at hg
  have hc : (128:ℚ)*(2^64+1)*(num X:ℚ)*((N:ℚ)+1)^(t+1) <
      243*2^64*(X.prod:ℚ)*((N:ℚ)-1)^t*((N:ℚ)-3) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_sub (by omega : 1≤N), Nat.cast_sub (by omega : 3≤N),
      Nat.cast_one, Nat.cast_ofNat] using (Nat.cast_lt (α:=ℚ)).mpr hg
  have hq : (4:ℚ) ≤ N := by exact_mod_cast hN
  have p1 : 0 < (N:ℚ)-1 := by linarith
  have p3 : 0 < (N:ℚ)-3 := by linarith
  have sharp : 128*(1+1/(2:ℚ)^64)*(num X:ℚ) *
      ((((N:ℚ)+1)/((N:ℚ)-1))^t*(((N:ℚ)+1)/((N:ℚ)-3))) < 243*(X.prod:ℚ) := by
    apply (mul_lt_mul_iff_left₀ (show 0 < (2:ℚ)^64*((N:ℚ)-1)^t*((N:ℚ)-3) by positivity)).mp
    calc _ = (128:ℚ)*(2^64+1)*(num X:ℚ)*((N:ℚ)+1)^(t+1) := by
           rw [div_pow, pow_succ]
           field_simp
           <;> ring
         _ < _ := hc
         _ = _ := by ring
  have seed : 1/(2:ℚ)^(b+7) ≤ 1/2^64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hb)
  have major : 128*(1+1/(2:ℚ)^(b+7))*(num X:ℚ) ≤ 128*(1+1/(2:ℚ)^64)*(num X:ℚ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have rat := ratioSplit (fun p h => (hQ p h).1) hE hp
  have bound := mul_le_mul major tail
    (Finset.prod_nonneg fun p _ => show (0:ℚ) ≤ 1+1/(p:ℚ) by positivity) (by positivity)
  exact (not_lt_of_ge (rat ▸ bound)) sharp

end Search243

namespace Search243
open Finset

theorem rulesBridge {Q R : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (hb : 64 ≤ b+7) (ledger : ∑ p ∈ Q, (p+1).factorization 3 = 3)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1))=2^b*243*(∏ p ∈ Q,p))
    (hR : ∀ p ∈ R, p.Prime ∧ p ∣ 2^(b+7)+1 ∧ p%8=3 ∧ 5≤p ∧ (p%3=1 → 44≤p))
    (numR : 2≤R.card) : Rules Q := by
  classical
  have prime (q) (h : q∈Q) := (hQ q h).1
  have locus {X N} (h : Prefix Q X N) : X.toFinset ⊆ Q :=
    fun q hq => ((h.2 q).mp (List.mem_toFinset.mp hq)).1
  have remaining {X N} (h : Prefix Q X N) := prefix_budget h.1 (locus h) ledger
  refine ⟨?_,prime,?_,?_,?_,?_,?_⟩
  · refine ⟨List.nodup_nil,?_⟩
    intro q
    simp only [List.not_mem_nil,false_iff,not_and]
    intro hq
    obtain ⟨hp,avoid⟩ := hQ q hq
    simp only [mem_insert,mem_singleton,not_or] at avoid
    have h2 := avoid.1
    have h3 := avoid.2.1
    have odd := hp.eq_two_or_odd.resolve_left h2
    have := hp.two_le
    omega
  · intro p hp
    have h := (hQ p hp).2
    simp only [mem_insert,mem_singleton,not_or] at h
    exact h.2.2
  · intro X N h
    rw [score_eq _ h.1,← remaining h]
    exact numR.trans (Residual243.capacity prime (locus h) hE hR)
  · intro X N h
    exact excessRule hQ hE hb h
  · intro X N hN h
    have ht := FrontierTail.bound (Q \ X.toFinset) (avail X).toFinset N (budget X) hN
      (fun q hq => prime q (mem_sdiff.mp hq).1)
      (fun q hq => by
        have ⟨hq,hn⟩ := mem_sdiff.mp hq
        by_contra! lt
        exact hn (List.mem_toFinset.mpr ((h.2 q).mpr ⟨hq,lt⟩)))
      (remaining h).le (fun c hc hc5 p hp => frontier_child prime (locus h) hE hc hc5 hp)
    rw [List.toFinset_card_of_nodup (avail_nodup h.1)] at ht
    exact deficitRule hQ hE hb h ht hN
  · intro X N hN h p hp hl hu
    apply shape (prime p hp) hl hN hu
    · rw [← remaining h]
      apply single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (by simp)
      exact mem_sdiff.mpr ⟨hp,fun hh => hl.not_gt ((h.2 p).mp (List.mem_toFinset.mp hh)).2⟩
    · exact shape_factors prime h.2 hE hp hl hu hN

end Search243

namespace ResidualCyclo

theorem large_prime_divisor {a : ℕ} (hb : 64 ≤ a) (ha : Odd a)
    (hv : a.factorization 3 = 1) (h11 : ¬11 ∣ a) (h13 : ¬13 ∣ a)
    (h15 : ¬15 ∣ a) (h21 : ¬21 ∣ a) :
    ∃ l, l.Prime ∧ 17 ≤ l ∧ l ∣ a/3 := by
  have h3 : 3 ∣ a := Nat.dvd_of_factorization_pos (p := 3) (by omega)
  have h9 : ¬9 ∣ a := by
    intro h
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization (show a ≠ 0 by omega)).mp
      (show 3^2 ∣ a from h)
    omega
  let l := (a/3).minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  have hd : l ∣ a/3 := Nat.minFac_dvd _
  have hda : l ∣ a := hd.trans (Nat.div_dvd_of_dvd h3)
  refine ⟨l,hl,?_,hd⟩
  by_contra! h
  have small : ∀ j : Fin 17, j.val.Prime →
      j.val=2 ∨ j.val=3 ∨ j.val=5 ∨ j.val=7 ∨ j.val=11 ∨ j.val=13 := by decide
  have alt := small ⟨l,h⟩ hl
  change l=2 ∨ l=3 ∨ l=5 ∨ l=7 ∨ l=11 ∨ l=13 at alt
  obtain ⟨k,hk⟩ := ha
  rcases alt with he|he|he|he|he|he <;> rw [he] at hda hd <;> omega

theorem roots_of_exclusions {a : ℕ} (hb : 64 ≤ a) (ha : Odd a)
    (hv : a.factorization 3 = 1) (h11 : ¬11 ∣ a) (h13 : ¬13 ∣ a)
    (h15 : ¬15 ∣ a) (h21 : ¬21 ∣ a) :
    ∃ R : Finset ℕ, R.card = 2 ∧ ∀ p ∈ R,
      p.Prime ∧ p ∣ 2^a+1 ∧ p%8=3 ∧ 5≤p ∧ (p%3=1 → 44≤p) := by
  obtain ⟨l,hl,h17,hla⟩ := large_prime_divisor hb ha hv h11 h13 h15 h21
  have h3 : 3 ∣ a := Nat.dvd_of_factorization_pos (p := 3) (by omega)
  have h9 : ¬9 ∣ a := by
    intro h
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization (show a ≠ 0 by omega)).mp
      (show 3^2 ∣ a from h)
    omega
  have h7 : ¬7 ∣ a := by omega
  obtain ⟨p,r,hp,hr,hp8,hr8,hp3,hr3,hpr,hpd,hrd⟩ := two_roots hl h17 ha h3 hla
  refine ⟨{p,r},by simp [hpr],?_⟩
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl
  · exact ⟨hp,hpd,hp8,by omega,fun h => root_size hp hp8 h hpd h9 h7⟩
  · exact ⟨hr,hrd,hr8,by omega,fun h => root_size hr hr8 h hrd h9 h7⟩

end ResidualCyclo

namespace ResidualCyclo

theorem roots_from_balance {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (hb : 64 ≤ b+7) (ha : Odd (b+7)) (hv : (b+7).factorization 3 = 1)
    (ledger : ∑ p ∈ Q, (p+1).factorization 3 = 3)
    (hE : (2^(b+7)+1)*(∏ p ∈ Q,(p+1))=2^b*243*(∏ p ∈ Q,p)) :
    ∃ R : Finset ℕ, R.card = 2 ∧ ∀ p ∈ R, p.Prime ∧ p ∣ 2^(b+7)+1 ∧
      p%8=3 ∧ 5≤p ∧ (p%3=1 → 44≤p) := by
  have hfour : ∑ p ∈ Q, (p+1).factorization 3 ≤ 4 := by omega
  obtain ⟨h11,h13⟩ := Residual243.exclude_eleven_thirteen hQ ha hfour hE
  have h15 := Residual243.exclude_fifteen hQ ha ledger.le hE
  have h21 := Residual243.exclude_twentyone (fun p hp => (hQ p hp).1) ha ledger.le hE
  exact roots_of_exclusions hb ha hv h11 h13 h15 h21

end ResidualCyclo

namespace Search243

private theorem checkJump {X N M fs t}
    (a : (decide (N≤M ∧ M≤2*N-1) && (raw N (budget X) (avail X)).all (screen N M fs)) = true)
    (b : check X M t = true) : check X N (.jump M fs t) = true := by
  simp only [check,a,b,Bool.and_self]
private theorem checkSplit {X N a b}
    (ha : check (N::X) (N+1) a = true) (hb : check X (N+1) b = true) :
    check X N (.split a b) = true := by simp only [check,ha,hb,Bool.and_self]
def piece0 : Cert := (.split (.jump 15583 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))))) (.jump 15583 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,71,181] .under) (.jump 32763 [3,5,71] .under))) (.jump 16381 [] (.split (.jump 32763 [3,7,71,181] .under) (.jump 32763 [3,7,71] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked0 : check [8191,1663,487,73,61,47,37,31,19,13,11,7,5] 13723 piece0 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece1 : Cert := (.split (.jump 15583 [3,7,53] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,71,181] (.jump 65525 [3,5,7,17] .under)) (.jump 32763 [3,5,71] (.jump 65525 [3,5,7,17] .under)))) (.jump 16381 [] (.split (.jump 32763 [3,5,7,71,181] (.jump 65525 [3,5,7,17] .under)) (.jump 32763 [3,5,7,71] .under))))) (.jump 13723 [3,7,29,53] piece0))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked1 : check [8191,1663,487,73,61,47,37,31,19,13,11,7,5] 9343 piece1 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))))) (checkJump (by decide) checked0))

def piece2 : Cert := (.split (.jump 15583 [3,7,53] (.split (.jump 31167 [3,5,71] .under) (.jump 31167 [3,5,7,71] .under))) (.jump 13723 [3,7,29,53] (.split (.jump 15583 [] (.split (.jump 31167 [3,5] .under) (.jump 31167 [3,5,7] .under))) (.jump 15583 [] (.split (.jump 31167 [3,5,71] .under) (.jump 31167 [3,7,71] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked2 : check [1663,487,73,61,47,37,31,19,13,11,7,5] 9343 piece2 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece3 : Cert := (.split (.jump 9151 [3] (.split .cap (.jump 9343 [] (.split (.jump 13441 [3,5,7,11,53] (.split .cap (.jump 15583 [] .under))) (.jump 13441 [3,5,7,11,29,53] .under))))) (.jump 9151 [3] (.split .cap (.jump 9343 [] (.split (.jump 13441 [3,5,7,11,53] .under) (.jump 13441 [3,5,7,11,29,53] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked3 : check [487,73,61,47,37,31,19,13,11,7,5] 8191 piece3 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece4 : Cert := (.split (.jump 3327 [3,5,13,23,31] (.jump 6653 [3,5] (.jump 8191 [3] (.split (.jump 9343 [3] piece1) (.jump 9343 [3] piece2))))) (.jump 2287 [3,7,23] (.split .cap (.jump 4575 [3,5,7,13,31] (.jump 7591 [3,5] (.split (.jump 8191 [3] (.split (.jump 15583 [3,7,17,53] .under) (.jump 15583 [3,7,17,53] .under))) (.jump 8191 [3] piece3)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked4 : check [487,73,61,47,37,31,19,13,11,7,5] 1663 piece4 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) checked1) (checkJump (by decide) checked2))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) checked3)))))))

def piece5 : Cert := (.split (.jump 3903 [3,5,23,31,47] (.jump 4567 [3] (.split .cap (.jump 8191 [3] (.split (.jump 9343 [3] (.split (.jump 15607 [53] .under) (.jump 13723 [53] .under))) (.jump 9343 [3] (.split (.jump 15607 [53] .under) (.jump 13723 [53] .under)))))))) (.jump 3903 [3,5,23,31] (.jump 4567 [3] (.split .cap (.jump 8191 [3,37] .under)))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked5 : check [571,73,61,47,37,31,19,13,11,7,5] 1951 piece5 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))

def piece6 : Cert := (.split (.jump 1951 [] (.split (.jump 3903 [3,5,13,23,31,47] (.jump 7805 [3,5] .under)) (.jump 2683 [3,5,23] (.split (.jump 5367 [3,5,31] .under) (.jump 5367 [3,5,13,31] .under))))) (.jump 1951 [7] (.split (.jump 2287 [3,23] (.split .cap (.jump 4575 [3,5,7,13,31,47] (.jump 7591 [3,5] .under)))) (.jump 2287 [3,23] (.split .cap (.jump 2683 [5,7] (.split (.jump 5367 [3,5,31] .under) (.jump 5367 [3,5,13,31] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked6 : check [73,61,47,37,31,19,13,11,7,5] 1663 piece6 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece7 : Cert := (.split (.jump 571 [7] (.split .over (.jump 751 [11,19] (.split .cap (.jump 1033 [3,7] (.split .cap (.jump 1663 [3] piece4))))))) (.jump 571 [7] (.split (.jump 751 [11] (.split .cap (.jump 1503 [3,7] (.jump 1951 [3] piece5)))) (.jump 751 [11,19] (.split .cap (.jump 1033 [3] (.split .cap (.jump 1663 [3,5] piece6))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked7 : check [73,61,47,37,31,19,13,11,7,5] 487 piece7 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked4))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) checked5)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked6))))))))

def piece8 : Cert := (.split (.jump 1033 [3,7] (.split .cap (.jump 1627 [3,7] (.split (.jump 3253 [3,5,23,31] (.split .cap (.jump 6507 [3,5] .under))) (.jump 3255 [3,5,23,31] (.jump 6509 [3,5] .under)))))) (.jump 1033 [3,7] (.split .cap (.jump 1627 [3,7] (.split (.jump 3253 [3,23,31] .under) (.jump 3255 [3,5,23,31] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked8 : check [487,103,61,47,37,31,19,13,11,7,5] 823 piece8 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece9 : Cert := (.split (.jump 1033 [3] (.split .cap (.jump 1627 [3,7] (.split (.jump 1951 [5] (.split (.jump 3253 [23,31] .under) (.jump 3253 [23,31] .under))) (.jump 1951 [5] (.split (.jump 3903 [3,5,23,31,47] .under) (.jump 2683 [3,23] .under))))))) (.jump 1033 [3] (.split .cap (.jump 1627 [3,7] (.split (.jump 1951 [3] .under) (.jump 1951 [3] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked9 : check [103,61,47,37,31,19,13,11,7,5] 823 piece9 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece10 : Cert := (.split .cap (.jump 1033 [3,5,7,31] (.split .cap (.jump 1627 [3,7] (.split (.jump 1663 [] (.split (.jump 3253 [3,23,31] .under) (.jump 3253 [3,7,23,31] .under))) (.jump 1663 [] (.split (.jump 3327 [3,5,23,31] .under) (.jump 2287 [3,23] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked10 : check [487,127,61,47,37,31,19,13,11,7,5] 751 piece10 = true :=
  (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece11 : Cert := (.split (.jump 751 [3] (.split .cap (.jump 1503 [3,5,7] (.jump 1951 [3] .under)))) (.jump 751 [3,19] (.split .cap (.jump 1033 [3,5,31] (.split .cap (.jump 1627 [3,5,7] (.split (.jump 1663 [] .under) (.jump 1663 [] (.split (.jump 1951 [] .under) (.jump 1951 [3] .under))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked11 : check [127,61,47,37,31,19,13,11,7,5] 571 piece11 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))))

def piece12 : Cert := (.split (.jump 571 [7] (.split (.jump 751 [3] (.split .cap (.jump 1503 [3,7] .under))) (.jump 751 [3,19] (.split .cap (.jump 1033 [3,7,31] .under))))) (.jump 571 [7] (.split (.jump 751 [3] (.split .cap (.jump 1503 [3,7] .under))) (.jump 751 [3,19] (.split .cap (.jump 1033 [3,31] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked12 : check [61,47,37,31,19,13,11,7,5] 487 piece12 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece13 : Cert := (.split (.jump 255 [3,5,11] (.jump 487 [3,5] (.split (.jump 571 [3,7] (.split (.jump 751 [3] (.split .cap (.jump 1503 [3,5,7] (.jump 3005 [3,23] .under)))) (.jump 751 [3,19] piece10))) (.jump 571 [3,7] piece11)))) (.jump 255 [3,5,11] (.jump 487 [3,5] piece12)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked13 : check [61,47,37,31,19,13,11,7,5] 127 piece13 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) checked10))) (checkJump (by decide) checked11)))) (checkJump (by decide) (checkJump (by decide) checked12)))

def piece14 : Cert := (.split (.jump 127 [11] (.split .over (.jump 255 [3,5,11] (.jump 487 [3,5] (.split (.jump 751 [3,7,19] (.split .cap (.jump 823 [3] piece8))) (.jump 751 [3,7,19] (.split .cap (.jump 823 [3] piece9)))))))) (.jump 127 [11] piece13))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked14 : check [61,47,37,31,19,13,11,7,5] 103 piece14 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked8))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked9)))))))) (checkJump (by decide) checked13))

def piece15 : Cert := (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,7,181] (.jump 63463 [3,5,7] .under)) (.jump 32763 [3,5,7] (.jump 63463 [3,5,7] .under)))) (.jump 16381 [5] (.split (.jump 18541 [3,71] (.split (.jump 37083 [3,5,7,11,181] (.jump 63463 [3,5,17] .under)) (.jump 37083 [3,5,7,181] (.jump 63463 [3,5,17] .under)))) (.jump 18541 [3,71] (.split (.jump 37083 [3,5,7,11] (.jump 63463 [3,5,17] .under)) (.jump 37083 [3,5,7] (.jump 63463 [3,5,17] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked15 : check [8191,7933,3967,823,127,103,73,47,37,31,19,13,11,7,5] 13723 piece15 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))))))

def piece16 : Cert := (.split (.jump 9343 [3] (.split (.jump 16381 [3,5,7,53] (.split (.jump 32763 [3,5,7,71,181] (.jump 63463 [3,5,7,17] .under)) (.jump 32763 [3,5,7,71] (.jump 63463 [3,5,7,17] .under)))) (.jump 13723 [3,7,29,53] piece15))) (.jump 9343 [3] (.split (.jump 18687 [3,5,7,53,71] (.jump 37373 [3,5,7] .under)) (.jump 13723 [3,7,29,53] (.split (.jump 27447 [3,5,7] .under) (.jump 18541 [3,5,71] (.split (.jump 37083 [3,5,7,11] .under) (.jump 37083 [3,5,7] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked16 : check [7933,3967,823,127,103,73,47,37,31,19,13,11,7,5] 8191 piece16 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) checked15))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece17 : Cert := (.split (.jump 16381 [3,5] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7] .under)) (.jump 32763 [3,5,7] .under))) (.jump 16381 [3,5] (.split (.jump 18541 [3,71] (.split (.jump 37083 [3,5,7,11,181] .under) (.jump 37083 [3,5,7,181] .under))) (.jump 18541 [3,71] (.split (.jump 37083 [3,5,7,11] .under) (.jump 37083 [3,5,7] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked17 : check [8191,3967,823,127,103,73,47,37,31,19,13,11,7,5] 13723 piece17 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece18 : Cert := (.split (.jump 9343 [3] (.split (.jump 16381 [3,5,7,53] (.split (.jump 32763 [3,5,7,71,181] (.jump 65525 [3,5,7,17] .under)) (.jump 32763 [3,5,7,71] (.jump 65525 [3,5,7,17] .under)))) (.jump 13723 [3,7,29,53] piece17))) (.jump 9343 [3] (.split (.jump 18687 [3,5,7,53,71] (.jump 37373 [3,5,7] .under)) (.jump 13723 [3,7,29,53] (.split (.jump 27447 [3,5,7] .under) (.jump 18541 [3,5,71] (.split (.jump 37083 [3,5,7,11] .under) (.jump 37083 [3,5,7] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked18 : check [3967,823,127,103,73,47,37,31,19,13,11,7,5] 8191 piece18 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) checked17))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece19 : Cert := (.split (.jump 16381 [3,5,7,43] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [3,5,7,29,43] (.split (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11,181] .under) (.jump 37083 [3,5,7,181] .under))) (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11] .under) (.jump 37083 [3,5,7] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked19 : check [8191,5827,823,127,103,73,47,37,31,19,13,11,7,5] 9343 piece19 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece20 : Cert := (.split (.jump 16381 [3,5,7,53] (.split (.jump 32763 [3,5,71,181] .under) (.jump 32763 [3,5,71] .under))) (.jump 13723 [3,7,29,53] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 16381 [5] (.split (.jump 32763 [3,5,71,181] .under) (.jump 32763 [3,5,71] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked20 : check [8191,7873,823,127,103,73,47,37,31,19,13,11,7,5] 9343 piece20 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece21 : Cert := (.split (.jump 16381 [3,5,59] (.split (.jump 32763 [3,5,7,139,181] .under) (.jump 32763 [3,5,7,139] .under))) (.jump 16381 [3,5,59] (.split (.jump 18541 [3,43,71] (.split (.jump 23311 [3,139] .under) (.jump 23311 [3,7,139] .under))) (.jump 18541 [3,43,71] (.split (.jump 23311 [3,139] .under) (.jump 23311 [3,7,139] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked21 : check [8191,823,127,103,73,47,37,31,19,13,11,7,5] 13723 piece21 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece22 : Cert := (.split (.jump 9343 [3] (.split (.jump 16381 [3,5,7,53,59] (.split (.jump 23311 [3,5,7,71,139] (.split .cap (.jump 46623 [3,5,7,181] .under))) (.jump 23311 [3,5,7,71,139] (.split .cap (.jump 46623 [3,5,7] .under))))) (.jump 13723 [3,7,29,53] piece21))) (.jump 9343 [3] (.split (.jump 18687 [3,5,7,53,59,71] .under) (.jump 13723 [3,7,29,53] (.split (.jump 27447 [3,5,7,59,139] .under) (.jump 18541 [3,5,43,59,71] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked22 : check [823,127,103,73,47,37,31,19,13,11,7,5] 8191 piece22 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) checked21))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece23 : Cert := (.jump 7873 [3,29] (.split (.jump 8191 [] (.split (.jump 9343 [3] piece20) (.jump 9343 [3] (.split (.jump 18687 [3,5,7,53,71] (.jump 37373 [3,5,7] .under)) (.jump 13723 [3,7,29,53] (.split (.jump 27447 [3,5] .under) (.jump 27447 [3,5,71] .under))))))) (.jump 8191 [3] piece22)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked23 : check [823,127,103,73,47,37,31,19,13,11,7,5] 5828 piece23 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked20) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) checked22)))

def piece24 : Cert := (.split (.jump 7933 [3,5,17,29,37] (.split (.jump 8191 [3] piece16) (.jump 8191 [3] piece18))) (.jump 5827 [3,5,17,37] (.split (.jump 8191 [3,29] (.split (.jump 9343 [] piece19) (.jump 9343 [] (.split (.jump 18687 [3,5,7,43] (.jump 37373 [3,5,7] .under)) (.jump 18541 [3,5,7,29,43] .under))))) piece23)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked24 : check [823,127,103,73,47,37,31,19,13,11,7,5] 3967 piece24 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked16) (checkJump (by decide) checked18))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked19) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))))) checked23)))

def piece25 : Cert := (.split (.jump 16381 [5,83] (.split (.jump 32763 [3,5,7,71,181] .under) (.jump 32763 [3,5,7,71] .under))) (.jump 16381 [5,83] (.split (.jump 18127 [3,71] (.split .cap (.jump 26161 [3,5,7,17] .under))) (.jump 18127 [3,71] (.split .cap (.jump 26161 [3,5,7,17] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked25 : check [9343,8191,7927,991,127,103,73,47,37,31,19,13,11,7,5] 13183 piece25 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece26 : Cert := (.split (.jump 16381 [5,83] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [5,83] (.split (.jump 18541 [3,71] (.split (.jump 37083 [3,5,7,11,181] .under) (.jump 37083 [3,5,7,181] .under))) (.jump 18541 [3,71] (.split (.jump 37083 [3,5,7,11] .under) (.jump 37083 [3,5,7] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked26 : check [13183,8191,7927,991,127,103,73,47,37,31,19,13,11,7,5] 13723 piece26 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece27 : Cert := (.jump 16381 [5,11,83] (.split (.jump 18127 [3,71] (.split .cap (.jump 18541 [] (.split (.jump 37083 [3,7,11,17,181] .under) (.jump 26161 [3,5,7,17] .under))))) (.jump 18127 [3,71] (.split .cap (.jump 18541 [] (.split .under (.jump 26161 [3,5,7,17] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked27 : check [8191,7927,991,127,103,73,47,37,31,19,13,11,7,5] 13724 piece27 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))))

def piece28 : Cert := (.jump 13183 [3,7,29,53] (.split (.jump 13723 [] piece26) (.jump 13723 [] (.split (.jump 16381 [5,83] (.split (.jump 18127 [3] (.split .cap (.jump 26161 [3,7] .under))) (.jump 18127 [3] (.split .cap (.jump 26161 [3,7] .under))))) piece27))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked28 : check [8191,7927,991,127,103,73,47,37,31,19,13,11,7,5] 9344 piece28 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) checked26) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) checked27))))

def piece29 : Cert := (.split (.jump 13183 [3,7,53] (.split (.jump 26367 [3,5,7,71,83] .under) (.jump 18127 [3,5,71,83] .under))) (.jump 13183 [3,7,29,53] (.split (.jump 13723 [] (.split (.jump 27447 [3,5,7,83] .under) (.jump 18541 [3,5,71,83] .under))) (.jump 13723 [] (.split (.jump 18127 [3,5,83] .under) (.jump 18127 [3,5,11,71,83] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked29 : check [7927,991,127,103,73,47,37,31,19,13,11,7,5] 9343 piece29 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece30 : Cert := (.split (.jump 16381 [3,5] (.split (.jump 32763 [3,5,7,19,71,181] .under) (.jump 32763 [3,5,7,19,71] .under))) (.jump 16381 [3,5] (.split (.jump 18127 [3,71] (.split .cap (.jump 26161 [3,5,7,17] .under))) (.jump 18127 [3,71] (.split .cap (.jump 26161 [3,5,7,17] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked30 : check [9343,8191,991,127,103,73,47,37,31,19,13,11,7,5] 13183 piece30 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece31 : Cert := (.split (.jump 13723 [] (.split (.jump 16381 [3,5] (.split (.jump 32763 [3,5,7,19,181] .under) (.jump 32763 [3,5,7,19] .under))) (.jump 16381 [3,5] (.split (.jump 18541 [3,71] (.split .under (.jump 37083 [3,5,7,19,181] .under))) (.jump 18541 [3,71] .under))))) (.jump 13723 [] (.split (.jump 16381 [3,5] .under) (.jump 16381 [3,5,11] (.split (.jump 18127 [3,71] (.split .cap (.jump 18541 [] .under))) (.jump 18127 [3,71] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked31 : check [8191,991,127,103,73,47,37,31,19,13,11,7,5] 13183 piece31 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))))

def piece32 : Cert := (.split (.jump 9343 [3] (.split (.jump 13183 [3,7,53] piece30) (.jump 13183 [3,7,29,53] piece31))) (.jump 9343 [3] (.split (.jump 13183 [3,7,53] (.split (.jump 26367 [3,5,7,71] .under) (.jump 18127 [3,5,71] .under))) (.jump 13183 [3,7,29,53] (.split (.jump 13723 [] (.split .under (.jump 18541 [3,5,71] .under))) (.jump 13723 [] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked32 : check [991,127,103,73,47,37,31,19,13,11,7,5] 8191 piece32 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked30) (checkJump (by decide) checked31))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))))

def piece33 : Cert := (.split (.jump 8191 [3] (.split (.jump 9343 [3] (.split (.jump 13183 [3,7,53] .under) (.jump 13183 [3,7,29,53] .under))) (.jump 9343 [3] .under))) (.jump 8191 [3] (.split (.jump 9343 [3] (.split (.jump 13183 [3,7,53] .under) (.jump 13183 [3,7,29,53] .under))) (.jump 9343 [3] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked33 : check [3967,127,103,73,47,37,31,19,13,11,7,5] 7933 piece33 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece34 : Cert := (.split (.jump 1033 [3,5] (.split .cap (.jump 2067 [3,7,23] (.jump 4133 [3,5,13,17,31] (.jump 7927 [3,5,23,37] (.split (.jump 8191 [3] (.split (.jump 9343 [3] (.split (.jump 13183 [3,7,53] piece25) piece28)) (.jump 9343 [3] piece29))) (.jump 8191 [3] piece32))))))) (.jump 1033 [3,5] (.split .cap (.jump 2067 [3,23,29] (.jump 3967 [3,5,13,31] (.split (.jump 7933 [3,5,17,23,37] piece33) (.jump 5827 [3,5,17,23,37] (.split (.jump 8191 [3] .under) (.jump 7873 [3,5] .under)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked34 : check [127,103,73,47,37,31,19,13,11,7,5] 991 piece34 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked25) checked28)) (checkJump (by decide) checked29))) (checkJump (by decide) checked32))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) checked33) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))))))

def piece35 : Cert := (.split (.jump 991 [] (.split (.jump 1033 [3] (.split .cap (.jump 2067 [3,5,7,23] .under))) (.jump 1033 [3] (.split .cap (.jump 2067 [3,5,23,29] .under))))) (.jump 991 [] (.split (.jump 1033 [3] (.split .cap (.jump 2067 [3,7,23] .under))) (.jump 1033 [3] (.split .cap (.jump 2067 [3,23,29] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked35 : check [103,73,47,37,31,19,13,11,7,5] 823 piece35 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece36 : Cert := (.split (.jump 255 [5,11,13] (.jump 509 [3] (.jump 751 [3,7,11,19] (.split .cap (.jump 823 [] (.split (.jump 991 [] (.split .over (.jump 1033 [3,5] (.split .cap (.jump 2067 [3,5,23,29] (.jump 3967 [3,5,13,31] piece24)))))) (.jump 991 [] piece34))))))) (.jump 255 [5,11,13] (.jump 509 [3] (.jump 751 [3,7,11,19] (.split .cap (.jump 823 [] piece35))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked36 : check [103,73,47,37,31,19,13,11,7,5] 127 piece36 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) checked24)))))) (checkJump (by decide) checked34))))))) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked35))))))

def piece37 : Cert := (.split (.jump 751 [11] (.split .cap (.jump 991 [] (.split (.jump 1983 [3,5,7] .under) (.jump 1983 [3,5,7] .under))))) (.jump 751 [3,11,19] (.split .cap (.jump 991 [3,5] (.split (.jump 1033 [3,5] (.split .cap (.jump 1663 [3] .under))) (.jump 1033 [3,5] (.split .cap (.jump 1663 [3,29] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked37 : check [127,73,47,37,31,19,13,11,7,5] 571 piece37 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))

def piece38 : Cert := (.split (.jump 991 [] (.split (.jump 1033 [3,5] (.split .cap (.jump 1627 [3,7] .under))) (.jump 1033 [3,5] (.split .cap (.jump 1627 [3,7,29] .under))))) (.jump 991 [] (.split (.jump 1033 [3,5] (.split .cap (.jump 1627 [3,7] .under))) (.jump 1033 [3,5] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked38 : check [127,103,47,37,31,19,13,11,7,5] 823 piece38 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece39 : Cert := (.split (.jump 127 [3] (.split (.jump 255 [3,5,11,13] (.jump 509 [3,5] (.jump 751 [3,7,19] (.split .cap (.jump 823 [3] piece38))))) (.jump 255 [3,5,11,13] (.jump 509 [3,5] (.jump 751 [3,7,19] .under))))) (.jump 127 [3] (.split (.jump 255 [3,5,11,13] (.jump 509 [3,5] (.jump 571 [7] (.split (.jump 751 [3] .under) (.jump 751 [3,19] .under))))) (.jump 255 [3,5,11,13] (.jump 509 [3,5] .under)))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked39 : check [47,37,31,19,13,11,7,5] 103 piece39 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked38))))) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkJump (by decide) (by decide))))))

def piece40 : Cert := (.split (.jump 103 [3] (.split (.jump 127 [3] piece36) (.jump 127 [3] (.split (.jump 255 [3,5,11,13] (.jump 509 [3,5] (.jump 571 [7] piece37))) (.jump 255 [3,5,11,13] (.jump 509 [3,5] (.jump 571 [7] (.split (.jump 751 [11] .under) (.jump 751 [3,11,19] .under))))))))) (.jump 103 [3] piece39))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked40 : check [47,37,31,19,13,11,7,5] 73 piece40 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked36) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) checked37))) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))) (checkJump (by decide) checked39))

def piece41 : Cert := (.split (.jump 3371007 [5,7] (.jump 6742013 [3] (.jump 10987903 [5,7,47] (.split .cap (.jump 21975807 [3,5,7] (.jump 43951613 [3,5,31,41] (.jump 56663587 [5,11] (.split (.jump 113327173 [3] (.split .cap (.jump 226654347 [7,13,101] .under))) (.jump 113327175 [3,13] (.jump 226654349 [3,5,7,13,101] .under)))))))))) (.jump 3371007 [5,7,19] (.jump 6742013 [3] (.jump 10987903 [5,7,47] (.split .cap (.jump 21975807 [3,5] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked41 : check [1048573,524287,85843,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 1685503 piece41 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkJump (by decide) (by decide))))))))))) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece42 : Cert := (.split (.jump 1048573 [3,5,11,31] (.split (.jump 1685503 [3] piece41) (.jump 1685503 [3] (.split (.jump 3371007 [3,5,7] (.jump 6742013 [3,5] (.jump 10987903 [3,5,47] (.split .cap (.jump 16777183 [5,7] .under))))) (.jump 3371007 [3,5,7,19] (.jump 6742013 [3,5] (.jump 10987903 [3,5,7,47] .under))))))) (.jump 1048575 [3,5,11,31] (.jump 1685503 [3] (.split (.jump 3371007 [5,7] (.jump 6742013 [3] .under)) (.jump 3371007 [5,7,19] (.jump 6742013 [3] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked42 : check [85843,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 524287 piece42 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked41) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide)))))))

def piece43 : Cert := (.split (.jump 92274421 [3] (.split .cap (.jump 113327173 [3] (.split .cap (.jump 127860223 [] (.split (.jump 255720447 [3,5,7,31,101] (.jump 511440893 [3,5,7] .under)) (.jump 255720447 [3,7,31,101] .under))))))) (.jump 92274421 [3] (.split .cap (.jump 113327173 [3] (.split .cap (.jump 127860223 [] (.split (.jump 255720447 [3,5,7,101] .under) (.jump 255720447 [3,7,101] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked43 : check [56663587,46137211,1685503,1048573,524287,249727,131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 67108351 piece43 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece44 : Cert := (.split (.jump 92274421 [3] (.split .cap (.jump 127860223 [3] (.split (.jump 255720447 [3,5,7,31,101] .under) (.jump 255720447 [3,5,7,31,59,101] .under))))) (.jump 92274421 [3] (.split .cap (.jump 127860223 [3,37] (.split (.jump 255720447 [3,5,7,101] .under) (.jump 255720447 [3,5,7,59,101] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked44 : check [46137211,1685503,1048573,524287,249727,131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 67108351 piece44 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece45 : Cert := (.split (.jump 113327173 [3,271] (.split .cap (.jump 127860223 [] (.split (.jump 255720447 [3,5,7,13,31,101] .under) (.jump 255720447 [3,5,7,13,31,101] .under))))) (.jump 113327173 [3,271,683] (.split .cap (.jump 127860223 [] (.split (.jump 255720447 [3,5,7,13,101] .under) (.jump 255720447 [3,5,7,13,101] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked45 : check [56663587,1685503,1048573,524287,249727,131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 67108351 piece45 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece46 : Cert := (.split (.jump 56663587 [3,5,11] (.split (.jump 67108351 [3] piece43) (.jump 67108351 [3] piece44))) (.jump 56663587 [3,5,7,11] (.split (.jump 67108351 [3] piece45) (.jump 67108351 [3] (.split (.jump 127860223 [3,7,271] (.split (.jump 255720447 [3,5,7,13,31,101,181] .under) (.jump 255720447 [3,5,7,13,31,59,101,181] .under))) (.jump 127860223 [3,7,37,271,683] (.split (.jump 255720447 [3,5,7,13,101,181] .under) (.jump 255720447 [3,5,7,13,59,101,181] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked46 : check [1685503,1048573,524287,249727,131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 46137211 piece46 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked43) (checkJump (by decide) checked44))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked45) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece47 : Cert := (.split (.jump 4302847 [3] (.split .cap (.jump 8605695 [3,5,7,47] (.jump 17211389 [3,5,7,13,19,1423,1531] (.jump 17211391 [] (.split .cap (.jump 33554167 [3,5,643] (.split (.jump 40241407 [3,5,31,41,59] (.split .cap (.jump 43951951 [] .under))) (.jump 40241407 [3,5,31,41,59] .under))))))))) (.jump 4302847 [3] (.split .cap (.jump 8605695 [3,5,7,47,61] (.jump 17211389 [3,5,7,13,19,71,1423,1531] (.jump 17211391 [] (.split .cap (.jump 34422783 [3,5,31,643] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked47 : check [1048573,524287,249727,131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 4194271 piece47 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))

def piece48 : Cert := (.split (.jump 3371007 [3,5,7,167,743] (.jump 4194271 [3] (.split .over (.jump 4302847 [3] (.split .cap (.jump 8605695 [3,7,47,61] (.jump 17211389 [3,5,7,13,71,1531] (.jump 17211391 [] (.split .cap (.jump 34422783 [3,5,31] (.jump 43951951 [3,41] (.split .cap (.jump 46137211 [3] piece46))))))))))))) (.jump 3371007 [3,5,7,19,167,743] (.jump 4194271 [3,5] piece47)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked48 : check [1048573,524287,249727,131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 1685503 piece48 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked46))))))))))))) (checkJump (by decide) (checkJump (by decide) checked47)))

def piece49 : Cert := (.split (.jump 4302847 [3,5] (.split .cap (.jump 8605695 [3,7,47] (.jump 16777183 [3,5,7,13,1531] (.split (.jump 17211391 [3] (.split .cap (.jump 33554167 [3,5] .under))) (.jump 17211391 [3] (.split .cap (.jump 33554167 [3,5,149] .under)))))))) (.jump 4302847 [3,5] (.split .cap (.jump 8605695 [3,7,47,61] (.jump 16777183 [3,5,7,13,71,1531] (.split (.jump 17211391 [3] (.split .cap (.jump 34422783 [3,5,31] .under))) (.jump 17211391 [3] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked49 : check [1685503,524287,249727,131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 4194271 piece49 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide))))))))

def piece50 : Cert := (.split (.jump 3371007 [3,5,7,167,743] (.jump 4194271 [3] piece49)) (.jump 3371007 [3,5,7,19,167,743] (.jump 4194271 [3,5] (.split (.jump 4302847 [3,5] (.split .cap (.jump 8605695 [3,5,7,47] (.jump 16777183 [3,5,7,13,19,1423,1531] .under)))) (.jump 4302847 [3,5] (.split .cap (.jump 8605695 [3,5,7,47,61] (.jump 16777183 [3,5,7,13,19,71,1423,1531] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked50 : check [524287,249727,131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 1685503 piece50 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) checked49)) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (by decide)))))))))

def piece51 : Cert := (.split (.jump 3371007 [3,5,7,167,743] (.jump 4194271 [3] (.split (.jump 4302847 [3] (.split .cap (.jump 8605695 [3,7,47] .under))) (.jump 4302847 [3] (.split .cap (.jump 8605695 [3,7,47,61] .under)))))) (.jump 3371007 [3,5,7,19,167,743] (.jump 4194271 [3,5] (.split (.jump 4302847 [3] (.split .cap (.jump 8605695 [3,5,7,47] .under))) (.jump 4302847 [3] (.split .cap (.jump 8605695 [3,5,7,47,61] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked51 : check [249727,131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 1685503 piece51 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))))

def piece52 : Cert := (.split (.jump 4194271 [] (.split (.jump 4302847 [3] (.split .cap (.jump 8605695 [3,7,47,2647] .under))) (.jump 4302847 [3] (.split .cap (.jump 8605695 [3,7,47,61,2647] .under))))) (.jump 4194271 [] (.split (.jump 4302847 [3] (.split .cap (.jump 8605695 [3,5,7,19,47] .under))) (.jump 4302847 [3] (.split .cap (.jump 8605695 [3,5,7,19,47,61] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked52 : check [1685503,1048573,524287,131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 3995647 piece52 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece53 : Cert := (.split (.jump 1048573 [3,5,11,13,29,967] (.split (.jump 1685503 [3,7,739,1163] (.split (.jump 3371007 [3,5,7,167,743] (.jump 3995647 [] piece52)) (.jump 3371007 [3,5,7,19,167,743] (.jump 3995647 [3,5] .under)))) (.jump 1685503 [3,7,739,1163] (.split (.jump 3371007 [3,5,7,167,743] (.jump 3995647 [] .under)) (.jump 3371007 [3,5,7,19,167,743] .under))))) (.jump 1048575 [3,5,11,13,29,967] (.jump 1685503 [3,7,739,1163] (.split (.jump 3371007 [3,5,7,167,743] .under) (.jump 3371007 [3,5,7,19,167,743] .under)))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked53 : check [131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 524287 piece53 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) checked52)) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))

def piece54 : Cert := (.split (.jump 268927 [3,11] (.split .cap (.jump 524287 [3,5,19] (.split (.jump 1048573 [3,5,11,13,29] (.split (.jump 1685503 [3,7] piece48) (.jump 1685503 [3,7] piece50))) (.jump 1048575 [3,5,11,13,29] (.jump 1685503 [3,7] piece51)))))) (.jump 268927 [3,11] (.split .cap (.jump 524287 [3,5] piece53))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked54 : check [131071,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 249727 piece54 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked48) (checkJump (by decide) checked50))) (checkJump (by decide) (checkJump (by decide) checked51)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked53))))

def piece55 : Cert := (.jump 524287 [3,5,19] (.split (.jump 1048573 [3,5,11,29] (.split (.jump 1685503 [3,7] (.split (.jump 3371007 [3,5,7,167,743] .under) (.jump 3371007 [3,5,7,19,167,743] .under))) (.jump 1685503 [3,7] (.split (.jump 3371007 [3,5,7,167,743] .under) (.jump 3371007 [3,5,7,19,167,743] .under))))) (.jump 1048575 [3,5,11,29] (.jump 1685503 [3,7] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked55 : check [249727,74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 268928 piece55 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkJump (by decide) (by decide)))))

def piece56 : Cert := (.jump 249727 [3,19,131,229] (.split (.jump 268927 [3] (.split .cap piece55)) (.jump 268927 [3] (.split .cap (.jump 524287 [3,5] (.split (.jump 1048573 [3,5,11,29,967] (.split (.jump 1685503 [3,7,739,1163] .under) (.jump 1685503 [3,7,739,1163] .under))) (.jump 1048575 [3,5,11,29,967] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked56 : check [74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 144848 piece56 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) checked55)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide))))))))

def piece57 : Cert := (.split (.jump 131071 [3,7] (.split .over (.jump 262143 [3,5,19,131] (.jump 524285 [3,5] (.jump 524287 [] piece42))))) (.jump 131071 [3,7] (.split (.jump 144847 [3] (.split .cap (.jump 249727 [3,19,131,229] piece54))) (.jump 144847 [3] (.split .cap piece56)))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked57 : check [74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 85843 piece57 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) checked42))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked54))) (checkJump (by decide) (checkSplit (by decide) checked56)))))

def piece58 : Cert := (.jump 524287 [3] (.split .over (.jump 1048575 [3,5,13,17,31] (.jump 2097149 [3,13] (.jump 4194271 [3,5,7] (.split (.jump 8388543 [3,7] (.jump 10987903 [47] (.split .cap (.jump 21804121 [3,5,113] .under)))) (.jump 8388543 [3,7] (.jump 10987903 [3,47] (.split .cap (.jump 21804121 [3,5,71,113] .under))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked58 : check [131071,120157,85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 388112 piece58 = true :=
  (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))))

def piece59 : Cert := (.split (.jump 262143 [3,5,11,131,167] (.jump 388111 [3] (.split .cap piece58))) (.jump 262143 [3,5,131,167] (.jump 388111 [3] (.split .cap (.jump 524287 [3] (.split (.jump 1048573 [3,5,17,31] (.split (.jump 2097147 [3,5,13] (.jump 4194293 [3,5,7] .under)) (.jump 2097147 [3,13] .under))) (.jump 1048575 [3,5,17,31] (.jump 2097149 [3,13] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked59 : check [120157,85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 131071 piece59 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) checked58))) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkJump (by decide) (by decide)))))))))

def piece60 : Cert := (.jump 66584067 [3,5,7,11,13,31] (.jump 67108351 [3,5] (.split (.jump 87216487 [3,5] (.split .cap (.jump 99356671 [3] (.split .cap (.jump 151895047 [3,7,19,31,1021] .under))))) (.jump 87216487 [3,5] (.split .cap (.jump 99356671 [3] (.split .cap (.jump 151895047 [3,5,7,19,37,1021] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked60 : check [16777183,1685503,524287,149503,131071,85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 33292034 piece60 = true :=
  (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))

def piece61 : Cert := (.split (.jump 21804121 [3,7] (.split .cap (.jump 33292033 [3,29] (.split (.jump 66584067 [3,5,11,13,31] (.jump 133168133 [3,5,1021] .under)) piece60)))) (.jump 21804121 [3,7] (.split .cap (.jump 33292033 [3,29] (.split (.jump 66584067 [3,5,11,13,31] (.jump 133168133 [3,5,1021] .under)) (.jump 66584067 [3,5,7,11,13,31] (.jump 67108351 [3,5] (.split (.jump 87216487 [3,5] (.split .cap (.jump 99356671 [3] .under))) (.jump 87216487 [3,5] .under)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked61 : check [1685503,524287,149503,131071,85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 16777183 piece61 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) checked60)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide))))))))))

def piece62 : Cert := (.jump 10987903 [3,7,47] (.split .cap (.jump 16777183 [3,5,7,113] (.split (.jump 21804121 [3,7] (.split .cap (.jump 33554167 [3,29,643] (.split (.jump 40241407 [3,5,7,31] .under) (.jump 40241407 [3,5,7,31] .under))))) (.jump 21804121 [3,7] (.split .cap (.jump 33554167 [3,29,643] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked62 : check [4194271,524287,149503,131071,85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 8388543 piece62 = true :=
  (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))))

def piece63 : Cert := (.split (.jump 8388543 [3,5,7] piece62) (.jump 8388543 [3,5,7] (.jump 10987903 [3,7,47] (.split .cap (.jump 16777183 [3,5,7,71,113] (.split (.jump 21804121 [3,7] (.split .cap (.jump 33292033 [3,29,643] .under))) (.jump 21804121 [3,7] (.split .cap (.jump 33292033 [3,29,643] .under)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked63 : check [524287,149503,131071,85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 4194271 piece63 = true :=
  (checkSplit (checkJump (by decide) checked62) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))))))

def piece64 : Cert := (.split (.jump 1048573 [3,5,11,13,17,31,71] (.split .over (.jump 1685503 [3,13,23] (.split (.jump 3371007 [3,5,7] (.jump 4194271 [5] (.split .over (.jump 8388543 [3,5,7] (.jump 10987903 [3,47] (.split .cap (.jump 16777183 [3,5,7,71,113] piece61))))))) (.jump 3371007 [3,5,7,11,19] (.jump 4194271 [3,5] piece63)))))) (.jump 1048575 [3,5,11,13,17,31,71] (.jump 1685503 [3,13,23] (.split (.jump 3371007 [3,5,7] (.jump 4194271 [5] (.split (.jump 8388543 [3,5,7] (.jump 10987903 [3,47] .under)) (.jump 8388543 [3,5,7] .under)))) (.jump 3371007 [3,5,7,11,19] (.jump 4194271 [3,5] (.split (.jump 8388543 [3,5,7] .under) (.jump 8388543 [3,5,7] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked64 : check [149503,131071,85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 524287 piece64 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked61))))))) (checkJump (by decide) (checkJump (by decide) checked63)))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece65 : Cert := (.split (.jump 892351 [3,5,11,31,71] (.split .cap (.jump 1048573 [3,13,17] (.split (.jump 1685503 [3,13,523] (.split (.jump 3371007 [3,5,7,41] .under) (.jump 3371007 [3,5,7,11,19,31,41] .under))) (.jump 1685503 [3,13,523] (.split (.jump 3371007 [3,5,7,41] .under) (.jump 3371007 [3,5,7,11,19,31,41] .under))))))) (.jump 892351 [3,5,11,31,71] (.split .cap (.jump 1685503 [3,13,17,523] (.split (.jump 3371007 [3,5,7,41] .under) (.jump 3371007 [3,5,7,11,19,31,41] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked65 : check [131071,85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 524287 piece65 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece66 : Cert := (.jump 524287 [3,5] (.split (.jump 1048573 [3,5,11,17,31,71] (.split (.jump 1685503 [3,13,23] (.split (.jump 3371007 [3,5,7] .under) (.jump 3371007 [3,5,7,11,19] .under))) (.jump 1685503 [3,13,23] (.split (.jump 3371007 [3,5,7] .under) (.jump 3371007 [3,5,7,11,19] .under))))) (.jump 1048575 [3,5,11,17,31,71] (.jump 1685503 [3,13,23] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked66 : check [149503,85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 388112 piece66 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkJump (by decide) (by decide)))))

def piece67 : Cert := (.jump 223087 [3,5,7,131] (.split .cap (.jump 388111 [3,5,241] (.split .cap (.jump 524287 [3,5,23] (.split (.jump 892351 [3,5,11,31,71] (.split .cap (.jump 1048573 [3,17] (.split (.jump 1685503 [3,13,523] .under) (.jump 1685503 [3,13,523] .under))))) (.jump 892351 [3,5,11,31,71] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked67 : check [85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 149504 piece67 = true :=
  (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (by decide))))))))

def piece68 : Cert := (.split (.jump 149503 [3] (.split (.jump 299007 [3,5,7,11,131] (.jump 388111 [3] (.split .cap (.jump 524287 [3,5] piece64)))) (.jump 223087 [3,5,7,131] (.split .cap (.jump 388111 [3,5,11,241] (.split .cap (.jump 524287 [3,5,23] piece65))))))) (.jump 149503 [3] (.split (.jump 299007 [3,5,7,131] (.jump 388111 [3] (.split .cap piece66))) piece67)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked68 : check [85843,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 131071 piece68 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked64)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked65))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) checked66))) checked67)))

def piece69 : Cert := (.jump 268927 [3,5,11] (.split .cap (.jump 388111 [3,43] (.split .cap (.jump 524287 [3,19] (.split (.jump 1048573 [3,5,13,17,19] (.split (.jump 2097147 [3,5,7,13] (.jump 4194271 [3,5,7,743] .under)) (.jump 2097147 [3,5,7,13] (.jump 4194271 [3,5,7,743] .under)))) (.jump 1048575 [3,5,13,17,19] (.jump 2097149 [3,5,7,13] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked69 : check [249727,131071,120157,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 249728 piece69 = true :=
  (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkJump (by decide) (by decide)))))))))

def piece70 : Cert := (.split piece69 (.jump 268927 [3,5,11] (.split .cap (.jump 388111 [3,5,43] (.split .cap (.jump 524287 [3,277] (.split (.jump 1048573 [3,5,13,17,19,967] (.split (.jump 2097147 [3,5,7,13,739,1163] .under) (.jump 2097147 [3,5,7,13,739,1163] .under))) (.jump 1048575 [3,5,13,17,19,967] (.jump 2097149 [3,5,7,13,739,1163] .under)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked70 : check [131071,120157,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 249727 piece70 = true :=
  (checkSplit checked69 (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkJump (by decide) (by decide))))))))))

def piece71 : Cert := (.split (.jump 268927 [3,5] (.split .cap (.jump 388111 [3,43] (.split .cap (.jump 524287 [3,19] (.split (.jump 1048573 [3,5,17,19] (.split (.jump 2097147 [3,5,7,13] .under) (.jump 2097147 [3,5,7,13] .under))) (.jump 1048575 [3,5,17,19] .under))))))) (.jump 268927 [3,5] (.split .cap (.jump 388111 [3,5,43] (.split .cap (.jump 524287 [3,277] (.split (.jump 1048573 [3,5,17,19,967] .under) (.jump 1048575 [3,5,17,19,967] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked71 : check [120157,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 249727 piece71 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece72 : Cert := (.split (.jump 1048573 [3,5,11,13,17,19,29,71] (.split (.jump 1685503 [3,7,13,23] (.split (.jump 3371007 [3,5,7,743] .under) (.jump 3371007 [3,5,7,11,19,743] .under))) (.jump 1685503 [3,7,13,23] (.split (.jump 3371007 [3,5,7,743] .under) (.jump 3371007 [3,5,7,11,19,743] .under))))) (.jump 1048575 [3,5,11,13,17,19,29,71] (.jump 1685503 [3,7,13,23] (.split (.jump 3371007 [3,5,7,743] .under) (.jump 3371007 [3,5,7,11,19,743] .under)))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked72 : check [249727,149503,131071,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 524287 piece72 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))

def piece73 : Cert := (.split .cap (.jump 388111 [3,5,43] (.split .cap (.jump 524287 [3,5,277] (.split (.jump 1048573 [3,5,11,13,17,19,29,71,967] (.split (.jump 1685503 [3,7,13,23,739,1163] (.split (.jump 3371007 [3,5,7,743] .under) (.jump 3371007 [3,5,7,11,19,743] .under))) (.jump 1685503 [3,7,13,23,739,1163] .under))) (.jump 1048575 [3,5,11,13,17,19,29,71,967] (.jump 1685503 [3,7,13,23,739,1163] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked73 : check [149503,131071,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 268927 piece73 = true :=
  (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkJump (by decide) (by decide))))))))

def piece74 : Cert := (.split (.jump 892351 [3,5,11,19,29,71,89] (.split .cap (.jump 1048573 [3,13,17] (.split (.jump 1226983 [3,7,523] (.split .cap (.jump 1685503 [3,5,7,13] .under))) (.jump 1226983 [3,7,523] (.split .cap (.jump 1685503 [3,5,7,13] .under))))))) (.jump 892351 [3,5,11,19,29,71,89] (.split .cap (.jump 1226983 [3,7,13,17,523] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked74 : check [249727,131071,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 524287 piece74 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))

def piece75 : Cert := (.split .cap (.jump 388111 [3,5,43,241] (.split .cap (.jump 407923 [3] (.split (.jump 524287 [3,5,19] (.split (.jump 1048573 [3,5,11,13] (.split (.jump 1685503 [3] .under) (.jump 1685503 [3] .under))) (.jump 1048575 [3,5,11,13] .under))) (.jump 524287 [3,5,19,23] piece74))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked75 : check [249727,131071,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 268927 piece75 = true :=
  (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) checked74))))))

def piece76 : Cert := (.split .cap (.jump 407923 [3] (.split (.jump 524287 [3,5] (.split (.jump 1048573 [3,5,11,13,967] .under) (.jump 1048575 [3,5,11,13,967] .under))) (.jump 524287 [3,5,23,277] (.split (.jump 892351 [3,5,11,19,29,71,89] (.split .cap (.jump 1048573 [3,13,17,967] .under))) (.jump 892351 [3,5,11,19,29,71,89] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked76 : check [131071,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 388111 piece76 = true :=
  (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))))

def piece77 : Cert := (.split (.jump 249727 [3,7,131,229] (.split (.jump 268927 [3,5,11] (.split .cap (.jump 388111 [3,5,43] (.split .cap (.jump 524287 [3,5,19] piece72))))) (.jump 268927 [3,5,11] piece73))) (.jump 223087 [3,7,131,199,229] (.split .cap (.jump 249727 [3] (.split (.jump 268927 [3,5,11] piece75) (.jump 268927 [3,5,11] (.split .cap (.jump 388111 [3,5,43,241] piece76))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked77 : check [131071,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 149503 piece77 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked72))))) (checkJump (by decide) checked73))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) checked75) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked76))))))))

def piece78 : Cert := (.split (.jump 268927 [3,5] (.split .cap (.jump 388111 [3,5,43] (.split .cap (.jump 524287 [3,5,19] (.split (.jump 1048573 [3,5,11,17,19,29,71] (.split (.jump 1685503 [3,7,13,23] .under) (.jump 1685503 [3,7,13,23] .under))) (.jump 1048575 [3,5,11,17,19,29,71] .under))))))) (.jump 268927 [3,5] (.split .cap (.jump 388111 [3,5,43] (.split .cap (.jump 524287 [3,5,277] (.split (.jump 1048573 [3,5,11,17,19,29,71,967] .under) (.jump 1048575 [3,5,11,17,19,29,71,967] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked78 : check [149503,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 249727 piece78 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece79 : Cert := (.split .cap (.jump 388111 [3,5,43,241] (.split .cap (.jump 407923 [3] (.split (.jump 524287 [5,19] (.split (.jump 1048573 [3,5,11] .under) (.jump 1048575 [3,5,11] .under))) (.jump 524287 [3,5,19,23] (.split (.jump 892351 [3,5,11,19,29,71,89] .under) (.jump 892351 [3,5,11,19,29,71,89] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked79 : check [249727,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 268927 piece79 = true :=
  (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece80 : Cert := (.split (.jump 268927 [3,5] piece79) (.jump 268927 [3,5] (.split .cap (.jump 388111 [3,5,43,241] (.split .cap (.jump 407923 [3] (.split (.jump 524287 [3,5] .under) (.jump 524287 [3,5,23,277] (.split (.jump 892351 [3,5,11,19,29,71,89] .under) (.jump 892351 [3,5,11,19,29,71,89] .under))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked80 : check [1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 249727 piece80 = true :=
  (checkSplit (checkJump (by decide) checked79) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))))

def piece81 : Cert := (.jump 131071 [3] (.split (.jump 144847 [3] (.split .cap (.jump 149503 [3] piece77))) (.jump 144847 [3] (.split .cap (.jump 149503 [3] (.split (.jump 249727 [3,7,131,229] piece78) (.jump 223087 [3,7,131,199,229] (.split .cap (.jump 249727 [3] piece80)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked81 : check [1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 120158 piece81 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked77))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) checked78) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked80)))))))))

def piece82 : Cert := (.split (.jump 85843 [] piece57) (.jump 85843 [3] (.split (.jump 120157 [3,7] (.split (.jump 131071 [3] piece59) (.jump 131071 [3] piece68))) (.jump 120157 [3,7,29] (.split (.jump 131071 [3] (.split (.jump 249727 [3,131,167,229] piece70) (.jump 249727 [3,131,167,229] piece71))) piece81)))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked82 : check [1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 74167 piece82 = true :=
  (checkSplit (checkJump (by decide) checked57) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked59) (checkJump (by decide) checked68))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked70) (checkJump (by decide) checked71))) checked81)))))

def piece83 : Cert := (.split .cap (.jump 8191 [3,29,37] (.split .over (.jump 9343 [3] (.split .over (.jump 15607 [3,7,17,29] (.split .over (.jump 18541 [3,5,7] (.split .over (.jump 37083 [3,5,7] (.jump 67231 [3,5,7,17,43,149] (.split .cap (.jump 74167 [3] piece82)))))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked83 : check [1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 4201 piece83 = true :=
  (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked82)))))))))))))

def piece84 : Cert := (.split (.jump 343423 [3,11] (.split .cap (.jump 524221 [3,5] (.split (.jump 524287 [3] (.split (.jump 1048573 [3,5,11,13,17] .under) (.jump 1048575 [3,5,11,13,17] .under))) (.jump 524287 [3] (.split (.jump 1048573 [3,5,11,13] .under) (.jump 1048575 [3,5,11,13] .under))))))) (.jump 343423 [3,11] (.split .cap (.jump 524287 [3,5] (.split (.jump 1048447 [3,5,11] .under) (.jump 1048447 [3,5,11] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked84 : check [131071,74167,8191,2683,823,191,127,103,73,61,37,31,19,13,11,7,5] 262111 piece84 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece85 : Cert := (.split (.jump 524287 [3] (.split (.jump 681481 [] (.split .cap (.jump 1048573 [3,5,13,17] .under))) (.jump 681481 [] .under))) (.jump 524287 [3] (.split (.jump 681481 [] (.split .cap (.jump 1048573 [3,5,13,17] .under))) (.jump 681481 [] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked85 : check [262111,131071,120157,8191,2683,823,191,127,103,73,61,37,31,19,13,11,7,5] 524221 piece85 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece86 : Cert := (.split (.jump 343423 [3,11] (.split .cap (.jump 388111 [] (.split .cap (.jump 524221 [3] piece85))))) (.jump 343423 [3,11] (.split .cap (.jump 388111 [] (.split .cap (.jump 524287 [3] (.split (.jump 681481 [] .under) (.jump 681481 [] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked86 : check [131071,120157,8191,2683,823,191,127,103,73,61,37,31,19,13,11,7,5] 262111 piece86 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked85))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece87 : Cert := (.jump 131071 [3] (.split (.jump 262111 [3,5,131,167] piece86) (.jump 262111 [3,5,131,167] (.split (.jump 343423 [3] (.split .cap (.jump 388111 [] (.split .cap (.jump 524221 [3] .under))))) (.jump 343423 [3] (.split .cap (.jump 388111 [] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked87 : check [120157,8191,2683,823,191,127,103,73,61,37,31,19,13,11,7,5] 120158 piece87 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) checked86) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))))

def piece88 : Cert := (.split (.jump 524287 [3] (.split (.jump 681481 [3,11] (.split .cap (.jump 1048573 [3,5,13,17,71] .under))) (.jump 681481 [3,11] (.split .cap (.jump 1362963 [3,5,13,17,23,71] .under))))) (.jump 524287 [3] (.split (.jump 681481 [3,11] (.split .cap (.jump 1048573 [3,5,13,17,71] .under))) (.jump 681481 [3,11] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked88 : check [262111,149503,131071,8191,2683,823,191,127,103,73,61,37,31,19,13,11,7,5] 524221 piece88 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece89 : Cert := (.split (.jump 343423 [3,5,11] (.split .cap (.jump 388111 [] (.split .cap (.jump 524221 [3,5] piece88))))) (.jump 343423 [3,5,11] (.split .cap (.jump 388111 [] (.split .cap (.jump 524287 [3,5] (.split (.jump 681481 [3,11] .under) (.jump 681481 [3,11] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked89 : check [149503,131071,8191,2683,823,191,127,103,73,61,37,31,19,13,11,7,5] 262111 piece89 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked88))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece90 : Cert := (.split (.jump 343423 [3,11,241] (.split .cap (.jump 388111 [] (.split .cap (.jump 391717 [3] (.split .cap (.jump 524221 [3,5,23] .under))))))) (.jump 343423 [3,11,241] (.split .cap (.jump 388111 [] (.split .cap (.jump 391717 [3] (.split .cap (.jump 524287 [3,5,23] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked90 : check [131071,8191,2683,823,191,127,103,73,61,37,31,19,13,11,7,5] 262111 piece90 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))

def piece91 : Cert := (.split (.jump 262111 [3,5,7,131] (.split (.jump 343423 [3,5] (.split .cap (.jump 388111 [] (.split .cap (.jump 524221 [3,5] .under))))) (.jump 343423 [3,5] (.split .cap (.jump 388111 [] (.split .cap (.jump 524287 [3,5] .under))))))) (.jump 223087 [3,7,131] (.split .cap (.jump 262111 [3,5] (.split (.jump 343423 [3,241] (.split .cap (.jump 388111 [] .under))) (.jump 343423 [3,241] (.split .cap (.jump 388111 [] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked91 : check [8191,2683,823,191,127,103,73,61,37,31,19,13,11,7,5] 149503 piece91 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))

def piece92 : Cert := (.split (.jump 131071 [3,5,7] (.split (.jump 262111 [3,19,131] piece84) (.jump 262111 [3,19,131] (.split (.jump 343423 [3] (.split .cap (.jump 524221 [3,5] .under))) (.jump 343423 [3] (.split .cap (.jump 524287 [3,5] .under))))))) (.jump 120157 [3,5,7] (.split piece87 (.jump 131071 [3] (.split (.jump 149503 [3] (.split (.jump 262111 [3,5,7,131] piece89) (.jump 223087 [3,7,131] (.split .cap (.jump 262111 [3,5] piece90))))) (.jump 149503 [3] piece91))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked92 : check [8191,2683,823,191,127,103,73,61,37,31,19,13,11,7,5] 74167 piece92 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked84) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit checked87 (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked89) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked90))))) (checkJump (by decide) checked91))))))

def piece93 : Cert := (.split (.jump 18687 [3,5,17] (.jump 37373 [3,5,7,13] (.jump 74745 [3,5,7,41] (.jump 131071 [3,5,7] (.split (.jump 262143 [3,5,7,11,131] (.jump 343423 [3,5] .under)) (.jump 262143 [3,5,7,131] .under)))))) (.jump 18541 [3,5,17] (.split (.jump 37083 [3,5,7,11,13] (.jump 74165 [3,5] (.jump 131071 [3,5,7] .under))) (.jump 37083 [3,5,7,13] (.jump 74165 [3,5,7,43] (.jump 74167 [] (.split (.jump 131071 [3,5,7] .under) (.jump 120157 [3,5,7] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked93 : check [2683,823,191,127,103,73,61,37,31,19,13,11,7,5] 9343 piece93 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece94 : Cert := (.split (.jump 31231 [3,5,7] (.split (.jump 62463 [3,5,7,181] (.jump 67231 [3,7] (.split .cap (.jump 131071 [3,7,29,41] .under)))) (.jump 42943 [3,7,181] (.split .cap (.jump 67231 [3,5,7,29] (.split .cap (.jump 131071 [3,5,7,11,29,41] .under))))))) (.jump 31231 [3,5,7] (.split (.jump 62463 [3,5,7] (.jump 67231 [3,7] .under)) (.jump 42943 [3,7] (.split .cap (.jump 67231 [3,5,7,29] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked94 : check [9343,8191,823,191,127,103,73,61,37,31,19,13,11,7,5] 16381 piece94 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece95 : Cert := (.split (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7,11,181] .under) (.jump 42943 [3,7,11,181] (.split .cap (.jump 67231 [3,5,29] .under))))) (.jump 31231 [3,5,7] (.split (.jump 62463 [3,5,7,17,43,181] .under) (.jump 42943 [3,5,7,181] (.split .cap (.jump 67231 [3,5,7,17,29,43] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked95 : check [16381,8191,823,191,127,103,73,61,37,31,19,13,11,7,5] 18541 piece95 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece96 : Cert := (.split (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7,11] .under) (.jump 42943 [3,7,11] (.split .cap (.jump 67231 [3,5,7,29] .under))))) (.jump 31231 [3,5,7] (.split (.jump 62463 [3,5,7,17,43] .under) (.jump 42943 [3,5,7] (.split .cap (.jump 67231 [3,5,7,17,29,43] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked96 : check [8191,823,191,127,103,73,61,37,31,19,13,11,7,5] 18541 piece96 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece97 : Cert := (.split (.jump 15493 [3,5,7,17] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7] (.jump 67231 [3] (.split .cap (.jump 131071 [3,7,41] .under))))) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7] .under)))) (.jump 16381 [3,5] piece94))) (.jump 15493 [3,5,7,17,29] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7,17,43] .under)) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7,17,43] .under)))) (.jump 16381 [3,5] (.split (.jump 18541 [3,7] piece95) (.jump 18541 [3,7] piece96))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked97 : check [8191,823,191,127,103,73,61,37,31,19,13,11,7,5] 9343 piece97 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) checked94))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked95) (checkJump (by decide) checked96))))))

def piece98 : Cert := (.split (.jump 15493 [3,5,7,17] (.split (.jump 30987 [3,5,7] (.jump 61973 [3,5,7] .under)) (.jump 30987 [3,5,7] (.jump 31231 [3] (.split (.jump 62463 [3,5,7] .under) (.jump 42943 [3,7] .under)))))) (.jump 15493 [3,5,7,17,29] (.split (.jump 30987 [3,5,7] .under) (.jump 18541 [3,5,7] (.split (.jump 31231 [3,5] .under) (.jump 31231 [3,5,7] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked98 : check [823,191,127,103,73,61,37,31,19,13,11,7,5] 9343 piece98 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece99 : Cert := (.split (.jump 5367 [3,5,17] (.jump 8191 [3,29] (.split (.jump 9343 [] (.split .over (.jump 16381 [3,5,17] (.split .over (.jump 18541 [3] (.split .over (.jump 37083 [3,5,7,13] (.jump 74165 [3,5,7,43] (.jump 74167 [] piece92))))))))) (.jump 9343 [] piece93)))) (.jump 4201 [3,5,13,17] (.split .cap (.jump 8191 [3,29,37] (.split (.jump 9343 [3,5] piece97) (.jump 9343 [3,5] piece98))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked99 : check [823,191,127,103,73,61,37,31,19,13,11,7,5] 2683 piece99 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) checked92))))))))) (checkJump (by decide) checked93)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) checked97) (checkJump (by decide) checked98))))))

def piece100 : Cert := (.split (.jump 16381 [5] (.split (.jump 18127 [3,7] (.split .cap (.jump 26161 [3,5,7] .under))) (.jump 18127 [3,7] (.split .cap (.jump 26161 [3,5,7] .under))))) (.jump 16381 [5] (.split (.jump 18127 [3,7] (.split .cap (.jump 26161 [3,5,7] .under))) (.jump 18127 [3,7] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked100 : check [9343,8191,1951,191,127,103,73,61,37,31,19,13,11,7,5] 15607 piece100 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece101 : Cert := (.split (.jump 15607 [] (.split (.jump 16381 [5] (.split (.jump 18541 [3,7] (.split .under (.jump 37083 [3,5,7,181] .under))) (.jump 18541 [3,7] .under))) (.jump 16381 [5] (.split (.jump 18541 [3,7] .under) (.jump 18541 [3,7] .under))))) (.jump 15607 [11] (.split (.jump 16381 [5] (.split (.jump 18127 [3,7] .under) (.jump 18127 [3,7] .under))) (.jump 16381 [5] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked101 : check [8191,1951,191,127,103,73,61,37,31,19,13,11,7,5] 13183 piece101 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece102 : Cert := (.split (.jump 13183 [3,7,17] (.split (.jump 15607 [] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [5] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))))) (.jump 15607 [] piece100))) (.jump 13183 [3,7,17,29] piece101))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked102 : check [8191,1951,191,127,103,73,61,37,31,19,13,11,7,5] 9343 piece102 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) checked100))) (checkJump (by decide) checked101))

def piece103 : Cert := (.jump 5367 [3,5,17] (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [3,17] (.split (.jump 16381 [5] .under) (.jump 16381 [5] .under))) (.jump 13183 [3,17] .under))) (.jump 9343 [] (.split (.jump 13183 [3,17] .under) (.jump 13183 [3,17] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked103 : check [2683,191,127,103,73,61,37,31,19,13,11,7,5] 2684 piece103 = true :=
  (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece104 : Cert := (.split (.jump 3903 [3,5,13,23,47] (.jump 4201 [3,17] (.split .cap (.jump 8191 [3,23,37] (.split (.jump 9343 [3] piece102) (.jump 9343 [3] (.split (.jump 13183 [3,7,17] (.split (.jump 15607 [] .under) (.jump 15607 [] .under))) (.jump 13183 [3,7,17,29] .under)))))))) (.jump 2683 [3,5,23] (.split piece103 (.jump 4201 [3,5,13,17] (.split .cap (.jump 8191 [3,23,37] (.split (.jump 9343 [3,5] (.split (.jump 13183 [3,5,7,17] .under) (.jump 13183 [3,5,7,17,29] .under))) (.jump 9343 [3,5] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked104 : check [191,127,103,73,61,37,31,19,13,11,7,5] 1951 piece104 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) checked102) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide))))))))) (checkJump (by decide) (checkSplit checked103 (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))))))

def piece105 : Cert := (.jump 48991 [3,5,7] (.split .cap (.jump 97983 [3,7,29,31,41] (.jump 131071 [3,7] (.split (.jump 144847 [3] (.split .cap (.jump 195967 [3,229] (.split .cap (.jump 391935 [3,5,7,11,19,43] .under))))) (.jump 144847 [3] (.split .cap (.jump 195967 [3,229] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked105 : check [16381,15583,9343,8191,1531,823,487,383,127,103,73,61,37,31,19,13,11,7,5] 32763 piece105 = true :=
  (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))

def piece106 : Cert := (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,7,181] piece105) (.jump 32763 [3,5,7] (.jump 48991 [3,5,7] (.split .cap (.jump 97983 [3,7,29,31,41] (.jump 131071 [3,7] .under))))))) (.jump 16381 [5] (.split (.jump 32763 [3,5,7,181] (.jump 48991 [3,5,7] (.split .cap (.jump 85711 [3,5,7,31,41] (.split .cap (.jump 131071 [3,7,29] .under)))))) (.jump 32763 [3,5,7] (.jump 48991 [3,5,7] (.split .cap (.jump 85711 [3,5,7,31,41] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked106 : check [9343,8191,1531,823,487,383,127,103,73,61,37,31,19,13,11,7,5] 15583 piece106 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked105) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))))

def piece107 : Cert := (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11,181] (.jump 48991 [5] (.split .cap (.jump 97983 [3,31] (.jump 131071 [3,7] .under))))) (.jump 37083 [3,5,7,181] (.jump 48991 [3,5] (.split .cap (.jump 74167 [3,7,17,31] (.split (.jump 131071 [3,7] .under) (.jump 120157 [3,7,29] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked107 : check [16381,15583,8191,1531,823,487,383,127,103,73,61,37,31,19,13,11,7,5] 16382 piece107 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece108 : Cert := (.split (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11,181] (.jump 48991 [3,5] (.split .cap (.jump 85711 [3,5,31] .under)))) (.jump 37083 [3,5,7,181] (.jump 48991 [3,5] (.split .cap (.jump 74167 [3,5,7,17,31,97] .under)))))) (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11] (.jump 48991 [3,5] (.split .cap (.jump 85711 [3,5,7,31] .under)))) (.jump 37083 [3,5,7] (.jump 48991 [3,5] (.split .cap (.jump 74167 [3,5,7,17,31,97] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked108 : check [8191,1531,823,487,383,127,103,73,61,37,31,19,13,11,7,5] 16381 piece108 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))))

def piece109 : Cert := (.split (.jump 16381 [5] (.split piece107 (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11] (.jump 48991 [5] (.split .cap (.jump 97983 [3,7,31] .under)))) (.jump 37083 [3,5,7] (.jump 48991 [3,5] (.split .cap (.jump 74167 [3,7,17,31] .under)))))))) (.jump 16381 [5] piece108))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked109 : check [8191,1531,823,487,383,127,103,73,61,37,31,19,13,11,7,5] 15583 piece109 = true :=
  (checkSplit (checkJump (by decide) (checkSplit checked107 (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))))) (checkJump (by decide) checked108))

def piece110 : Cert := (.split (.jump 15583 [3,7,37] (.split (.jump 31167 [3,5,7] (.jump 48991 [3,5,7] (.split .cap (.jump 97983 [3,7,29,31,41] .under)))) (.jump 31167 [3,5,7] (.jump 48991 [3,5,7] .under)))) (.jump 15583 [3,7,29,37] (.split (.jump 18541 [3,5] (.split (.jump 37083 [3,5,7,11] (.jump 48991 [5] .under)) (.jump 37083 [3,5,7] (.jump 48991 [3,5] .under)))) (.jump 18541 [3,5] (.split (.jump 37083 [3,5,7,11] .under) (.jump 37083 [3,5,7] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked110 : check [1531,823,487,383,127,103,73,61,37,31,19,13,11,7,5] 9343 piece110 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece111 : Cert := (.split (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 33703 [3,5,7,127,181] .under) (.jump 33703 [3,5,7,127,181] .under))) (.jump 18541 [3] (.split .under (.jump 33703 [3,5,7,127] .under))))) (.jump 16381 [5] (.split (.jump 18541 [3] (.split .under (.jump 33703 [3,5,7,127,181] .under))) (.jump 18541 [3] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked111 : check [8191,823,487,383,127,103,73,61,37,31,19,13,11,7,5] 15583 piece111 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece112 : Cert := (.split (.jump 9343 [5] (.split (.jump 15583 [3,7] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,7,127,181] .under) (.jump 32763 [3,5,7,127] .under))) (.jump 16381 [5] (.split (.jump 32763 [3,5,7,127,181] .under) (.jump 32763 [3,5,7,127] .under))))) (.jump 15583 [3,7,29] piece111))) (.jump 9343 [5] (.split (.jump 15583 [3,7] (.split (.jump 31167 [3,5,7,127] .under) (.jump 31167 [3,5,7,127] .under))) (.jump 15583 [3,7,29] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked112 : check [823,487,383,127,103,73,61,37,31,19,13,11,7,5] 8191 piece112 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) checked111))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece113 : Cert := (.split (.jump 3061 [3,5,23] (.split .cap (.jump 6123 [3,5,13,17,37] (.jump 8191 [3,29] (.split (.jump 9343 [] (.split (.jump 15583 [3,7,37] piece106) (.jump 15583 [3,7,29,37] piece109))) (.jump 9343 [] piece110)))))) (.jump 3063 [3,5,23] (.jump 6125 [3,5,13,17,37] (.jump 8191 [3,11,29] piece112))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked113 : check [823,487,383,127,103,73,61,37,31,19,13,11,7,5] 1531 piece113 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked106) (checkJump (by decide) checked109))) (checkJump (by decide) checked110)))))) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) checked112))))

def piece114 : Cert := (.split (.jump 3061 [3,5,23] (.split .cap (.jump 6123 [3,5,13,17,23,37] (.jump 8191 [3] (.split (.jump 9343 [3] (.split (.jump 13183 [3,7,37] .under) (.jump 13183 [3,7,29,37] .under))) (.jump 9343 [3] (.split (.jump 13183 [3,7,37] .under) (.jump 13183 [3,7,29,37] .under)))))))) (.jump 3063 [3,5,23] (.jump 6125 [3,5,13,17,23,37] (.jump 8191 [3,11] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked114 : check [487,383,127,103,73,61,37,31,19,13,11,7,5] 1531 piece114 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))))) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (by decide)))))

def piece115 : Cert := (.split (.jump 3061 [3,5,23] (.split .cap (.jump 6123 [3,13,17,37,47] (.jump 8191 [3,29] .under)))) (.jump 2683 [3,5,23] (.split (.jump 3061 [] (.split .cap (.jump 6123 [3,5,17] (.jump 8191 [3,29] .under)))) (.jump 3061 [3,5] (.split .cap (.jump 6123 [3,13,17,37] (.jump 8191 [3,29,37] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked115 : check [1531,823,383,127,103,73,61,37,31,19,13,11,7,5] 1951 piece115 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (by decide))))))))

def piece116 : Cert := (.jump 1951 [3] (.split (.jump 3061 [3,5,23] (.split .cap (.jump 6123 [3,5,13,17,23,37,47] .under))) (.jump 2683 [3,5,23] (.split (.jump 3061 [] (.split .cap (.jump 6123 [3,5,17] .under))) (.jump 3061 [3,5] (.split .cap (.jump 6123 [3,5,13,17,23,37] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked116 : check [1531,383,127,103,73,61,37,31,19,13,11,7,5] 1532 piece116 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))))

def piece117 : Cert := (.split (.jump 1531 [3,5] (.split (.jump 1951 [3,5] piece115) (.jump 1951 [3,5] (.split (.jump 3903 [3,5,13,23,47] (.jump 7805 [3,11,17,29,37] .under)) (.jump 2683 [3,5,23] (.split (.jump 5367 [3,5,17] .under) (.jump 5367 [3,5,13,17] .under))))))) (.jump 1531 [3,5] (.split piece116 (.jump 1951 [3] (.split (.jump 3903 [3,5,13,23,47] (.jump 7805 [3,11,17,23,37] .under)) (.jump 2683 [3,5,23] (.split (.jump 5367 [3,5,17] .under) (.jump 5367 [3,5,13,17,23] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked117 : check [383,127,103,73,61,37,31,19,13,11,7,5] 823 piece117 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked115) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit checked116 (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece118 : Cert := (.split (.jump 1523 [3,5,7] (.split (.jump 3047 [3,5,23] (.jump 6091 [3,5,13] .under)) (.jump 2111 [3,5,17,23] (.split .cap (.jump 4223 [3,5,11,13,17,23,31,37] (.jump 4817 [3,41] .under)))))) (.jump 1523 [3,5,7] (.split (.jump 3047 [3,5,23] (.jump 6091 [3,5,13,23] .under)) (.jump 2111 [3,5,17,23] (.split .cap (.jump 4223 [3,5,7,11,13,17,23,31,37] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked118 : check [487,127,103,73,61,37,31,19,13,11,7,5] 823 piece118 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece119 : Cert := (.split (.jump 1235 [3,5,7,19] (.jump 2467 [3,5,23] (.split (.jump 4933 [3,5,13,17] .under) (.jump 4935 [3,5,13,17] .under)))) (.jump 761 [19] (.split (.jump 823 [] (.split (.jump 1647 [3,5,7] (.jump 3293 [3,5,13,17,23] (.jump 6585 [3,5,29] .under))) (.jump 1647 [3,7] (.jump 3293 [3,5,13,17,23] (.jump 6585 [3,5,23] .under))))) (.jump 823 [13] piece118))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked119 : check [487,127,103,73,61,37,31,19,13,11,7,5] 617 piece119 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) checked118))))

def piece120 : Cert := (.split (.jump 1647 [3,5] (.jump 1951 [] (.split (.jump 3903 [3,5,13,17,23,47] .under) (.jump 2683 [5,23] (.split (.jump 5367 [3,5,17] .under) (.jump 5367 [3,5,13,17] .under)))))) (.jump 1647 [3] (.jump 1951 [3] (.split (.jump 3903 [3,5,13,17,23,47] .under) (.jump 2683 [3,5,23] .under)))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked120 : check [761,127,103,73,61,37,31,19,13,11,7,5] 823 piece120 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))

def piece121 : Cert := (.split (.jump 1951 [3,5] (.split (.jump 3903 [3,5,13,23,47] .under) (.jump 2683 [5,23] (.split .under (.jump 5367 [3,5,13] .under))))) (.jump 1951 [3,5,17] (.split (.jump 2111 [3,23] (.split .cap (.jump 4223 [3,5,11,13,17,31,37,47] .under))) (.jump 2111 [3,23] (.split .cap (.jump 2683 [5] (.split .under (.jump 2927 [3,5] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked121 : check [823,127,103,73,61,37,31,19,13,11,7,5] 1523 piece121 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))

def piece122 : Cert := (.split (.jump 1951 [3] (.split (.jump 3903 [3,5,13,23,47] .under) (.jump 2683 [3,5,23] .under))) (.jump 1951 [3,5,17] (.split (.jump 2111 [3,23] (.split .cap (.jump 4223 [3,5,7,11,13,17,31,37,47] .under))) (.jump 2111 [3,23] (.split .cap (.jump 2683 [3,5,7] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked122 : check [127,103,73,61,37,31,19,13,11,7,5] 1523 piece122 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece123 : Cert := (.split (.jump 1235 [3,5,19] (.jump 1951 [3] (.split (.jump 2467 [3,5,23] (.split (.jump 4933 [3,5,13,17,47] .under) (.jump 4935 [3,5,13,17,47] .under))) (.jump 2467 [3,5,23] (.split (.jump 2683 [] (.split .under (.jump 4933 [3,5,13,17] .under))) (.jump 2683 [] .under)))))) (.jump 761 [17,19] (.split (.jump 823 [] piece120) (.jump 823 [13] (.split (.jump 1523 [3,5,7] piece121) (.jump 1523 [3,5,7] piece122))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked123 : check [127,103,73,61,37,31,19,13,11,7,5] 617 piece123 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked120) (checkJump (by decide) (checkSplit (checkJump (by decide) checked121) (checkJump (by decide) checked122))))))

def piece124 : Cert := (.split .cap (.jump 383 [3,5] (.split (.jump 487 [3] (.split (.jump 823 [3,7,11,19] (.split (.jump 1531 [3,5,7] piece113) (.jump 1531 [3,5,7] piece114))) (.jump 823 [3,7,11,19] piece117))) (.jump 487 [3,19] (.split (.jump 617 [3,7,11,17] piece119) (.jump 617 [3,7,11,17] piece123))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked124 : check [127,103,73,61,37,31,19,13,11,7,5] 263 piece124 = true :=
  (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked113) (checkJump (by decide) checked114))) (checkJump (by decide) checked117))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked119) (checkJump (by decide) checked123))))))

def piece125 : Cert := (.split (.jump 383 [3,5,11] (.jump 487 [3] (.split .over (.jump 823 [3,7,11,19] (.split (.jump 1647 [3,5] (.jump 1951 [] (.split (.jump 3903 [3,5,13,23,47] (.jump 4201 [3,17] piece83)) (.jump 2683 [3,5,23] piece99)))) (.jump 1647 [3,5] (.jump 1951 [3] piece104))))))) (.jump 263 [3,5,11] piece124))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked125 : check [127,103,73,61,37,31,19,13,11,7,5] 191 piece125 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) checked83)) (checkJump (by decide) checked99)))) (checkJump (by decide) (checkJump (by decide) checked104))))))) (checkJump (by decide) checked124))

def piece126 : Cert := (.split (.jump 617 [7,11,17] (.split (.jump 1235 [3,7,19] .under) (.jump 823 [13,19] (.split (.jump 1647 [3,5,7] .under) (.jump 1647 [3,5,7] .under))))) (.jump 617 [7,11,17] (.split (.jump 1235 [3,19] .under) (.jump 823 [13,17,19] (.split (.jump 1647 [3,5,7] .under) (.jump 1647 [3,5,7] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked126 : check [103,73,61,37,31,19,13,11,7,5] 487 piece126 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece127 : Cert := (.split (.jump 487 [3] (.split (.jump 823 [3,7,11,19] (.split (.jump 1531 [3,7] (.split (.jump 3061 [3,5,23] .under) (.jump 3063 [3,5,23] .under))) (.jump 1531 [3,7] .under))) (.jump 823 [3,7,11,19] (.split (.jump 1531 [3] .under) (.jump 1531 [3] .under))))) (.jump 487 [3,19] piece126))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked127 : check [103,73,61,37,31,19,13,11,7,5] 383 piece127 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) checked126))

def piece128 : Cert := (.split (.jump 383 [3,5] (.jump 487 [3] (.split (.jump 823 [7,11,19] (.split (.jump 1647 [3,5,7] (.jump 3293 [3,5,13,23] .under)) (.jump 1647 [3,7] (.jump 3293 [3,5,13,23] .under)))) (.jump 823 [7,11,19] (.split (.jump 1647 [3,5] (.jump 1951 [] .under)) (.jump 1647 [3] .under)))))) (.jump 263 [3,5] (.split .cap (.jump 383 [3,5] piece127))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked128 : check [103,73,61,37,31,19,13,11,7,5] 191 piece128 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked127))))

def piece129 : Cert := (.split (.jump 571 [3,7] (.split (.jump 1143 [3,5,7,11] (.jump 2285 [3,23] .under)) (.jump 1143 [3,5,7,11,19] (.jump 1663 [3] (.split (.jump 3327 [3,5,13,23] .under) (.jump 2287 [3,7,23] .under)))))) (.jump 571 [3,7] (.split (.jump 1143 [3,5,7,11] (.jump 1951 [3] .under)) (.jump 1143 [3,5,7,11,19] (.jump 1663 [3,5] .under)))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked129 : check [191,127,73,61,37,31,19,13,11,7,5] 487 piece129 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))))

def piece130 : Cert := (.split (.jump 571 [3,7,17] (.split (.jump 761 [11] (.split (.jump 1523 [3,7] .under) (.jump 1523 [3,5,7,13] .under))) (.jump 761 [7,11,19] (.split (.jump 1523 [3,7] .under) (.jump 857 [3,13] (.split .cap (.jump 1523 [3,5,7,29] .under))))))) (.jump 571 [3,7,17] (.split (.jump 761 [11,17] (.split (.jump 1523 [3,7] .under) (.jump 1523 [3,5,7,13] .under))) (.jump 761 [7,11,17,19] (.split (.jump 1523 [3] .under) (.jump 857 [3,13] (.split .cap (.jump 1523 [3,5,7,29] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked130 : check [127,73,61,37,31,19,13,11,7,5] 487 piece130 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))

def piece131 : Cert := (.split (.jump 487 [5] (.split (.jump 571 [3,7] (.split (.jump 1143 [3,5,7,11] (.jump 1531 [3] .under)) (.jump 1143 [3,5,7,11,19] (.jump 1531 [3] .under)))) (.jump 571 [3,7] (.split (.jump 1143 [3,5,7,11] .under) (.jump 1143 [3,5,11,19] .under))))) (.jump 487 [5,19] piece130))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked131 : check [127,73,61,37,31,19,13,11,7,5] 383 piece131 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) checked130))

def piece132 : Cert := (.split (.jump 383 [3,11] (.jump 487 [5] piece129)) (.jump 263 [3,11] (.split .cap (.jump 311 [3] (.split (.jump 487 [3] (.split (.jump 975 [3,7,11,19] (.jump 1949 [3,5,11] .under)) (.jump 975 [3,7,11,19] (.jump 1949 [3,5,11] .under)))) (.jump 383 [3,5] piece131))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked132 : check [127,73,61,37,31,19,13,11,7,5] 191 piece132 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) checked129)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) checked131))))))

def piece133 : Cert := (.split (.jump 487 [5] (.split (.jump 571 [7] (.split (.jump 1143 [3,7,11] .under) (.jump 1143 [3,7,11,19] .under))) (.jump 571 [7] (.split (.jump 1143 [3,7,11] .under) (.jump 1143 [3,11,19] .under))))) (.jump 487 [5,19] (.split (.jump 571 [7,17] (.split (.jump 1143 [3,5,7,11,13] .under) (.jump 857 [3,7,11,13,19] .under))) (.jump 571 [7,17] (.split .under (.jump 857 [3,7,11,13,17,19] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked133 : check [73,61,37,31,19,13,11,7,5] 383 piece133 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece134 : Cert := (.split (.jump 383 [3] (.jump 487 [5] (.split (.jump 571 [7] (.split (.jump 1143 [3,7,11] .under) (.jump 1143 [3,7,11,19] .under))) (.jump 571 [7] (.split (.jump 1143 [3,7,11] .under) (.jump 1143 [3,7,11,19] .under)))))) (.jump 263 [3] (.split .cap (.jump 311 [3] (.split (.jump 487 [3] (.split (.jump 975 [3,7,11,19] .under) (.jump 975 [3,7,11,19] .under))) (.jump 383 [3,5] piece133))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked134 : check [73,61,37,31,19,13,11,7,5] 191 piece134 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) checked133))))))

def piece135 : Cert := (.split (.jump 127 [11] (.split (.jump 131 [] (.split .cap (.jump 191 [5] piece125))) (.jump 131 [] (.split .cap (.jump 191 [5] piece128))))) (.jump 127 [11] (.split (.jump 131 [] (.split .cap (.jump 191 [5] piece132))) (.jump 131 [] (.split .cap (.jump 191 [5] piece134))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked135 : check [73,61,37,31,19,13,11,7,5] 103 piece135 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked125))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked128))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked132))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked134))))))

def piece136 : Cert := (.split (.jump 617 [3,7,17] (.split (.jump 1235 [3,5,7,19] .under) (.jump 761 [19] (.split (.jump 823 [3] .under) (.jump 823 [3,13] (.split (.jump 887 [] (.split .under (.jump 1523 [3,5,7] .under))) (.jump 887 [] .under))))))) (.jump 617 [3,7,17] (.split (.jump 1235 [3,5,7,19] .under) (.jump 761 [17,19] (.split .under (.jump 823 [3,13] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked136 : check [127,103,61,37,31,19,13,11,7,5] 487 piece136 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece137 : Cert := (.split (.jump 487 [3] (.split (.jump 823 [3,7,19] (.split (.jump 1531 [3,5,7] .under) (.jump 1531 [3,5,7] .under))) (.jump 823 [3,7,19] (.split (.jump 1531 [3,5,7] .under) (.jump 1531 [3,5,7] .under))))) (.jump 443 [3] (.split (.jump 487 [] (.split (.jump 823 [3,7,19] (.split (.jump 1647 [3,5,7] .under) (.jump 1647 [3,5,7] .under))) (.jump 823 [3,7,19] .under))) (.jump 487 [] piece136))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked137 : check [127,103,61,37,31,19,13,11,7,5] 383 piece137 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) checked136))))

def piece138 : Cert := (.split (.jump 383 [3,5,11] (.jump 487 [3] (.split (.jump 823 [3,7,19] (.split (.jump 1627 [3,5,7] .under) (.jump 1627 [3,5,7] .under))) (.jump 823 [3,7,19] (.split (.jump 1627 [3,5,7] .under) (.jump 1627 [3,5,7] .under)))))) (.jump 263 [3,5,11,13] (.split .cap (.jump 383 [3,5] piece137))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked138 : check [127,103,61,37,31,19,13,11,7,5] 191 piece138 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked137))))

def piece139 : Cert := (.split .cap (.jump 383 [3,5] (.split (.jump 487 [3] (.split (.jump 823 [3,7,19] .under) (.jump 823 [3,7,19] .under))) (.jump 443 [3] (.split (.jump 487 [] .under) (.jump 487 [] (.split (.jump 617 [3,7,17] .under) (.jump 617 [3,7,17] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked139 : check [103,61,37,31,19,13,11,7,5] 263 piece139 = true :=
  (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece140 : Cert := (.split (.jump 131 [] (.split .cap (.jump 191 [3,5] piece138))) (.jump 131 [] (.split .cap (.jump 191 [3,5] (.split (.jump 383 [3,5] (.jump 487 [3] (.split (.jump 823 [3,7,19] .under) (.jump 823 [3,7,19] .under)))) (.jump 263 [3,5,13] piece139))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked140 : check [103,61,37,31,19,13,11,7,5] 127 piece140 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked138))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))) (checkJump (by decide) checked139))))))

def piece141 : Cert := (.split (.jump 487 [5] (.split (.jump 571 [3,7] (.split (.jump 1143 [3,5,7] .under) (.jump 1143 [3,5,7,19,31] .under))) (.jump 571 [3,7] (.split .under (.jump 1143 [3,5,19,31] .under))))) (.jump 443 [5] (.split (.jump 487 [] (.split (.jump 571 [3,7] .under) (.jump 571 [3,7] .under))) (.jump 487 [] (.split (.jump 571 [3,7,17] .under) (.jump 571 [3,7,17] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked141 : check [127,61,37,31,19,13,11,7,5] 383 piece141 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece142 : Cert := (.split (.jump 383 [3,5,11] (.jump 487 [5] (.split (.jump 571 [3,7] (.split (.jump 1143 [3,5,7] .under) (.jump 1143 [3,5,7,19,31] .under))) (.jump 571 [3,7] (.split (.jump 1143 [3,5,7] .under) (.jump 1143 [3,5,7,19,31] .under)))))) (.jump 263 [3,11,13] (.split .cap (.jump 311 [3,5] (.split (.jump 487 [3] (.split (.jump 975 [3,7,19] .under) (.jump 975 [3,7,19] .under))) (.jump 383 [3,5] piece141))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked142 : check [127,61,37,31,19,13,11,7,5] 191 piece142 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) checked141))))))

def piece143 : Cert := (.split (.jump 131 [] (.split .cap (.jump 191 [3,5] piece142))) (.jump 131 [] (.split .cap (.jump 191 [3,5] (.split (.jump 383 [3,5] (.jump 487 [5] .under)) (.jump 263 [3,13] (.split .cap (.jump 311 [3,5] (.split (.jump 487 [3] .under) (.jump 383 [3,5] .under))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked143 : check [61,37,31,19,13,11,7,5] 127 piece143 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked142))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))))

def piece144 : Cert := (.split (.jump 383 [3,5,11,13] (.jump 765 [3,7,11,19] (.jump 823 [] (.split (.jump 991 [] .under) (.jump 991 [] .under))))) (.jump 263 [3,5,11,13] (.split .cap (.jump 383 [3,7] (.split (.jump 767 [3,7,11,19] (.jump 823 [] .under)) (.jump 617 [3,7,11,17,19] (.split (.jump 991 [3,19] .under) (.jump 743 [3,19] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked144 : check [127,103,73,37,31,19,13,11,7,5] 191 piece144 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece145 : Cert := (.split (.jump 131 [] (.split .cap (.jump 191 [5] piece144))) (.jump 131 [] (.split .cap (.jump 191 [5] (.split (.jump 383 [3,5,13] (.jump 765 [3,7,11,19] .under)) (.jump 263 [3,5,13] (.split .cap (.jump 383 [3,7] (.split (.jump 767 [3,7,11,19] .under) (.jump 617 [3,7,11,17,19] .under))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked145 : check [103,73,37,31,19,13,11,7,5] 127 piece145 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked144))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))))

def piece146 : Cert := (.split (.jump 383 [3,11,13] (.jump 571 [3,5,7] (.split .under (.jump 991 [3,5,7,11,19] .under)))) (.jump 263 [3,11,13] (.split .cap (.jump 311 [3] (.split (.jump 623 [3,7,11] .under) (.jump 383 [3,7] (.split (.jump 571 [3,5,7] .under) (.jump 571 [3,5,7,17,19] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked146 : check [127,73,37,31,19,13,11,7,5] 191 piece146 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece147 : Cert := (.split (.jump 131 [] (.split .cap (.jump 191 [5] piece146))) (.jump 131 [] (.split .cap (.jump 191 [5] (.split (.jump 383 [3,13] (.jump 571 [3,5,7] .under)) (.jump 263 [3,13] (.split .cap (.jump 311 [3] (.split (.jump 623 [3,7,11] .under) (.jump 383 [3,7] .under))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked147 : check [73,37,31,19,13,11,7,5] 127 piece147 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked146))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))))

def piece148 : Cert := (.split (.jump 131 [] (.split .cap (.jump 191 [3,5] (.split (.jump 383 [3,5,11,13] (.jump 765 [3,7,19] .under)) (.jump 263 [3,5,11,13] (.split .cap (.jump 383 [3,5,7] (.split (.jump 767 [3,7,19] .under) (.jump 443 [3] .under))))))))) (.jump 131 [] (.split .cap (.jump 191 [3,5] (.split (.jump 383 [3,5,13] .under) (.jump 263 [3,5,13] (.split .cap (.jump 383 [3,5,7] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked148 : check [103,37,31,19,13,11,7,5] 127 piece148 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))

def piece149 : Cert := (.split (.jump 131 [] (.split .cap (.jump 191 [3,5] (.split (.jump 383 [3,5,11,13] (.jump 571 [3,5,7] .under)) (.jump 263 [3,11,13] (.split .cap (.jump 311 [3,5] (.split (.jump 623 [3,7] .under) (.jump 383 [3,7] .under))))))))) (.jump 131 [] (.split .cap (.jump 191 [3,5] (.split (.jump 383 [3,5,13] .under) (.jump 263 [3,13] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked149 : check [37,31,19,13,11,7,5] 127 piece149 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece150 : Cert := (.split (.jump 73 [3,5] (.split (.jump 103 [3,5,7] piece135) (.jump 103 [3,5,7] (.split (.jump 127 [11] piece140) (.jump 127 [11] piece143))))) (.jump 73 [3,5] (.split (.jump 103 [3,5,7] (.split (.jump 127 [3] piece145) (.jump 127 [3] piece147))) (.jump 103 [3,5,7] (.split (.jump 127 [3] piece148) (.jump 127 [3] piece149))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked150 : check [37,31,19,13,11,7,5] 61 piece150 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked135) (checkJump (by decide) (checkSplit (checkJump (by decide) checked140) (checkJump (by decide) checked143))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked145) (checkJump (by decide) checked147))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked148) (checkJump (by decide) checked149))))))

def piece151 : Cert := (.split (.jump 61 [3] (.split (.jump 73 [3] (.split (.jump 103 [3] (.split .over (.jump 127 [11] (.split .over (.jump 255 [3,5,11] (.jump 487 [3,5] piece7)))))) (.jump 103 [3] piece14))) (.jump 73 [3] piece40))) (.jump 61 [3] piece150))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked151 : check [37,31,19,13,11,7,5] 47 piece151 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkJump (by decide) checked7)))))) (checkJump (by decide) checked14))) (checkJump (by decide) checked40))) (checkJump (by decide) checked150))

def piece152 : Cert := (.split (.jump 303 [3,5,7,11] (.jump 487 [3] (.split (.jump 751 [3,7,19] (.split .cap (.jump 823 [] (.split (.jump 1033 [3,5,7] .under) (.jump 1033 [3,5,7] .under))))) (.jump 751 [3,7,19] (.split .cap (.jump 823 [] .under)))))) (.jump 303 [3,5,11] (.jump 487 [3] (.split (.jump 607 [3,7] (.split (.jump 751 [19] .under) (.jump 751 [19] .under))) (.jump 607 [3,7] (.split (.jump 751 [19] .under) (.jump 751 [19] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked152 : check [127,103,61,47,31,19,13,11,7,5] 151 piece152 = true :=
  (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))))))

def piece153 : Cert := (.split (.jump 151 [] (.split (.jump 303 [3,5,7,11] (.jump 487 [3,5] (.split (.jump 571 [3,7] (.split .under (.jump 751 [3,19] .under))) (.jump 571 [3,7] .under)))) (.jump 303 [3,5,11] (.jump 487 [3,5] .under)))) (.jump 151 [] (.split (.jump 303 [3,5,7,11] (.jump 487 [3,5] .under)) (.jump 303 [3,5,11] (.jump 487 [3,5] .under)))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked153 : check [61,47,31,19,13,11,7,5] 127 piece153 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))))

def piece154 : Cert := (.split (.jump 127 [11] (.split (.jump 151 [] piece152) (.jump 151 [] (.split (.jump 303 [3,5,7,11] (.jump 487 [3] (.split (.jump 751 [3,7,19] .under) (.jump 751 [3,7,19] .under)))) (.jump 303 [3,5,11] (.jump 487 [3] .under)))))) (.jump 127 [11] piece153))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked154 : check [61,47,31,19,13,11,7,5] 103 piece154 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked152) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkJump (by decide) (by decide))))))) (checkJump (by decide) checked153))

def piece155 : Cert := (.split (.jump 127 [3] (.split (.jump 151 [] (.split (.jump 303 [3,5,7,11,13] (.jump 605 [3,7] .under)) (.jump 303 [3,5,11,13] (.jump 605 [3,7] .under)))) (.jump 151 [] (.split (.jump 303 [3,5,7,11,13] (.jump 605 [3,7] .under)) (.jump 303 [3,5,11,13] .under))))) (.jump 127 [3] (.split (.jump 151 [] (.split (.jump 303 [3,5,7,11,13] (.jump 571 [3,5,7] .under)) (.jump 303 [3,5,11,13] (.jump 571 [3,5,7,17] .under)))) (.jump 151 [] (.split (.jump 303 [3,5,7,11,13] .under) (.jump 303 [3,5,11,13] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked155 : check [47,31,19,13,11,7,5] 103 piece155 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece156 : Cert := (.split (.jump 191 [5] (.split (.jump 383 [3,5,7,11] (.jump 487 [3] .under)) (.jump 263 [3,5,11] (.split .cap (.jump 383 [3,5,7] (.split (.jump 487 [3] .under) (.jump 487 [3] .under))))))) (.jump 191 [5] (.split (.jump 383 [3,5,11] .under) (.jump 227 [5] (.split (.jump 455 [3,11] .under) (.jump 263 [3,11] (.split .cap (.jump 383 [3,5] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked156 : check [127,103,61,31,19,13,11,7,5] 151 piece156 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))

def piece157 : Cert := (.split (.jump 191 [5] (.split (.jump 383 [3,5,7] .under) (.jump 263 [3,5] (.split .cap (.jump 383 [3,5,7] .under))))) (.jump 191 [5] (.split (.jump 383 [3,5] .under) (.jump 227 [5] (.split (.jump 455 [3] .under) (.jump 263 [3] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked157 : check [103,61,31,19,13,11,7,5] 151 piece157 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece158 : Cert := (.split (.jump 127 [11] (.split (.jump 255 [3,5,11] (.jump 487 [3,11] .under)) (.jump 255 [3,5] (.jump 487 [3,11] .under)))) (.jump 127 [11] (.split (.jump 131 [] (.split .cap (.jump 151 [] piece156))) (.jump 131 [] (.split .cap (.jump 151 [] piece157))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked158 : check [103,61,31,19,13,11,7,5] 113 piece158 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked156))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked157))))))

def piece159 : Cert := (.split (.jump 191 [5] (.split (.jump 383 [3,7,11] .under) (.jump 263 [3,11] (.split .cap (.jump 311 [3,7] (.split .under (.jump 383 [3,5] .under))))))) (.jump 191 [5] (.split (.jump 383 [3,11] .under) (.jump 227 [3] (.split (.jump 455 [3,5,11] .under) (.jump 263 [3,11] (.split .cap (.jump 311 [3] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked159 : check [127,61,31,19,13,11,7,5] 151 piece159 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))))

def piece160 : Cert := (.split (.jump 131 [] (.split .cap (.jump 151 [] piece159))) (.jump 131 [] (.split .cap (.jump 151 [] (.split (.jump 191 [5] (.split (.jump 383 [3,7] .under) (.jump 263 [3] .under))) (.jump 191 [5] (.split (.jump 383 [3] .under) (.jump 227 [3] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked160 : check [61,31,19,13,11,7,5] 127 piece160 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked159))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece161 : Cert := (.split (.jump 191 [5] (.split (.jump 383 [3,5,7,11,13] .under) (.jump 263 [3,5,11,13] (.split .cap (.jump 383 [3,7] .under))))) (.jump 191 [5] (.split (.jump 383 [3,5,11,13] .under) (.jump 227 [5] (.split (.jump 455 [3,11,13] .under) (.jump 263 [3,11,13] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked161 : check [127,103,31,19,13,11,7,5] 151 piece161 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece162 : Cert := (.split (.jump 131 [] (.split .cap (.jump 151 [] piece161))) (.jump 131 [] (.split .cap (.jump 151 [] (.split (.jump 191 [5] (.split (.jump 383 [3,5,7,13] .under) (.jump 263 [3,5,13] .under))) (.jump 191 [5] (.split (.jump 383 [3,5,13] .under) (.jump 227 [5] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked162 : check [103,31,19,13,11,7,5] 127 piece162 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked161))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece163 : Cert := (.split (.jump 131 [] (.split .cap (.jump 151 [] (.split (.jump 191 [5] (.split (.jump 383 [3,7,11,13] .under) (.jump 263 [3,11,13] .under))) (.jump 191 [5] (.split (.jump 383 [3,11,13] .under) (.jump 227 [3] .under))))))) (.jump 131 [] (.split .cap (.jump 151 [] (.split (.jump 191 [5] .under) (.jump 191 [5] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked163 : check [31,19,13,11,7,5] 127 piece163 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece164 : Cert := (.split (.jump 113 [] (.split (.jump 127 [3] (.split (.jump 255 [3,5,11,13] (.jump 509 [3,11] .under)) (.jump 255 [3,5,13] .under))) (.jump 127 [3] piece162))) (.jump 113 [] (.split (.jump 127 [3] (.split (.jump 255 [3,5,11,13] .under) (.jump 255 [3,5,13] .under))) (.jump 127 [3] piece163))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked164 : check [31,19,13,11,7,5] 103 piece164 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))) (checkJump (by decide) checked162))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) checked163))))

def piece165 : Cert := (.jump 61 [3] (.split (.jump 103 [3,5,7] (.split (.jump 113 [] piece158) (.jump 113 [] (.split (.jump 127 [11] (.split (.jump 255 [3,5,11] (.jump 487 [3,5,11] .under)) (.jump 255 [3,5] .under))) (.jump 127 [11] piece160))))) (.jump 103 [3,5,7] piece164)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked165 : check [31,19,13,11,7,5] 48 piece165 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked158) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))) (checkJump (by decide) checked160))))) (checkJump (by decide) checked164)))

def piece166 : Cert := (.jump 37 [] (.split (.jump 43 [] (.split .cap (.jump 47 [] piece151))) (.jump 43 [] (.split .cap (.jump 47 [] (.split (.jump 61 [3] (.split (.jump 103 [3] piece154) (.jump 103 [3] piece155))) piece165))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked166 : check [31,19,13,11,7,5] 32 piece166 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked151))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked154) (checkJump (by decide) checked155))) checked165))))))

def piece167 : Cert := (.split (.jump 103 [3] (.split (.jump 127 [] (.split (.jump 255 [5,11] (.jump 509 [3] .under)) (.jump 255 [5,11] (.jump 509 [3] .under)))) (.jump 127 [] (.split (.jump 255 [3,5,11] (.jump 509 [3,5] .under)) (.jump 255 [3,5,11] .under))))) (.jump 103 [3] (.split (.jump 127 [] (.split (.jump 255 [3,5,11] (.jump 509 [3,5] .under)) (.jump 255 [3,5,11] .under))) (.jump 127 [] (.split (.jump 255 [3,5,11] .under) (.jump 255 [3,5,11] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked167 : check [47,37,19,13,11,7,5] 73 piece167 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (checkJump (by decide) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece168 : Cert := (.jump 127 [] (.split (.jump 131 [] (.split .cap (.jump 191 [5] (.split (.jump 383 [3,5,11] .under) (.jump 263 [3,5,11] .under))))) (.jump 131 [] (.split .cap (.jump 191 [5] (.split (.jump 383 [3,5] .under) .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked168 : check [103,73,37,19,13,11,7,5] 104 piece168 = true :=
  (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (by decide)))))))

def piece169 : Cert := (.jump 103 [3,5,7] (.split piece168 (.jump 127 [] (.split (.jump 131 [] (.split .cap (.jump 191 [5] (.split (.jump 383 [3,11] .under) (.jump 263 [3,11] .under))))) (.jump 131 [] (.split .cap (.jump 191 [5] .under)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked169 : check [73,37,19,13,11,7,5] 74 piece169 = true :=
  (checkJump (by decide) (checkSplit checked168 (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide))))))))

def piece170 : Cert := (.split (.jump 127 [] (.split (.jump 131 [] (.split .cap (.jump 191 [3,5] (.split (.jump 383 [3,5,11] .under) (.jump 263 [3,5,11,13] .under))))) (.jump 131 [] (.split .cap (.jump 191 [3,5] .under))))) (.jump 127 [] (.split (.jump 131 [] (.split .cap (.jump 191 [3,5] .under))) (.jump 131 [] (.split .cap (.jump 191 [3,5] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked170 : check [37,19,13,11,7,5] 103 piece170 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece171 : Cert := (.split (.jump 127 [] (.split (.jump 151 [] (.split (.jump 303 [3,5,7,11] .under) (.jump 303 [3,5,11] .under))) (.jump 151 [] .under))) (.jump 127 [] (.split (.jump 151 [] (.split (.jump 303 [3,5,7,11] .under) (.jump 303 [3,5,11] .under))) (.jump 151 [] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked171 : check [47,19,13,11,7,5] 103 piece171 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece172 : Cert := (.split (.jump 43 [] (.split .cap (.jump 47 [] (.split (.jump 73 [3] piece167) (.jump 73 [3,5] (.split piece169 (.jump 103 [3,5,7] piece170))))))) (.jump 43 [] (.split .cap (.jump 47 [] (.split (.jump 95 [3] (.jump 103 [] piece171)) (.jump 95 [3,5,7] (.jump 103 [5] (.split (.jump 113 [] (.split .under (.jump 127 [] .under))) (.jump 113 [] .under)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked172 : check [19,13,11,7,5] 37 piece172 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) checked167) (checkJump (by decide) (checkSplit checked169 (checkJump (by decide) checked170))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) checked171)) (checkJump (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide))))))))))

def piece173 : Cert := (.split (.jump 103 [3] (.split (.jump 127 [5,11] (.split (.jump 255 [3,5,11] .under) (.jump 255 [3,5] .under))) (.jump 127 [5,11] (.split (.jump 255 [3,5,11] .under) (.jump 255 [3,5] .under))))) (.jump 103 [3] (.split (.jump 127 [3,5] (.split (.jump 255 [3,5,11,13] .under) (.jump 255 [3,5,13] .under))) (.jump 127 [3,5] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked173 : check [31,29,13,11,7,5] 61 piece173 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece174 : Cert := (.split (.jump 79 [3] (.split .cap (.jump 103 [3,5] (.split (.jump 127 [11] (.split (.jump 255 [3,5,11] (.jump 487 [3,7,11] .under)) (.jump 255 [3,5,11] .under))) (.jump 127 [11] (.split (.jump 255 [3,11] .under) (.jump 255 [3,11] .under))))))) (.jump 79 [3] (.split .cap (.jump 103 [3,5] (.split (.jump 127 [3] (.split (.jump 255 [3,5,11,13] .under) (.jump 255 [3,5,11,13] .under))) (.jump 127 [3] (.split (.jump 255 [3,11,13] .under) (.jump 255 [3,11,13] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked174 : check [47,43,31,13,11,7,5] 61 piece174 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkJump (by decide) (by decide))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece175 : Cert := (.split .cap (.jump 103 [5] (.split (.jump 127 [7,11] (.split (.jump 191 [3] (.split (.jump 383 [3,5,7,11] .under) (.jump 239 [5] .under))) (.jump 191 [3] .under))) (.jump 127 [7,11] (.split (.jump 191 [3,5] .under) (.jump 191 [3,5] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked175 : check [61,43,31,13,11,7,5] 79 piece175 = true :=
  (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece176 : Cert := (.split (.jump 79 [3,7] piece175) (.jump 79 [3,7] (.split .cap (.jump 103 [5] (.split (.jump 127 [3,7] (.split (.jump 191 [3,5] .under) (.jump 191 [3,5] .under))) (.jump 127 [3,7] (.split (.jump 191 [3,5] .under) (.jump 191 [3,5] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked176 : check [43,31,13,11,7,5] 61 piece176 = true :=
  (checkSplit (checkJump (by decide) checked175) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece177 : Cert := (.split (.jump 127 [11] (.split (.jump 157 [] (.split (.jump 313 [3,5,11] .under) (.jump 315 [3,5,11] .under))) (.jump 157 [] (.split (.jump 313 [3,5,11] .under) (.jump 315 [3,5,11] .under))))) (.jump 127 [11] (.split (.jump 157 [] (.split (.jump 313 [3,5,11] .under) (.jump 315 [3,5,11] .under))) (.jump 157 [] (.split (.jump 313 [3,5,11] .under) (.jump 315 [3,5,11] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked177 : check [79,61,47,31,13,11,7,5] 103 piece177 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece178 : Cert := (.split (.jump 109 [] (.split .cap (.jump 127 [11] (.split (.jump 255 [3,5,11] .under) (.jump 255 [3,5,11] .under))))) (.jump 109 [] (.split .cap (.jump 127 [11] (.split (.jump 255 [3,5,11] .under) (.jump 255 [3,5,11] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked178 : check [61,47,31,13,11,7,5] 103 piece178 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece179 : Cert := (.split (.jump 127 [3] (.split (.jump 157 [] (.split (.jump 313 [3,5,11,13] .under) (.jump 315 [3,5,11,13] .under))) (.jump 157 [] (.split (.jump 313 [3,5,11,13] .under) .under)))) (.jump 127 [3] (.split (.jump 157 [] (.split (.jump 313 [3,5,11,13] .under) (.jump 315 [3,5,11,13] .under))) (.jump 157 [] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked179 : check [79,47,31,13,11,7,5] 103 piece179 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (by decide))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece180 : Cert := (.split (.jump 103 [3] piece179) (.jump 103 [3] (.split (.jump 109 [] (.split .cap (.jump 127 [3] (.split (.jump 255 [3,5,11,13] .under) (.jump 255 [3,5,11,13] .under))))) (.jump 109 [] (.split .cap (.jump 127 [3] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked180 : check [47,31,13,11,7,5] 79 piece180 = true :=
  (checkSplit (checkJump (by decide) checked179) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece181 : Cert := (.split (.jump 131 [] (.split .cap (.jump 157 [] (.split (.jump 191 [5] (.split (.jump 313 [3,5,11] .under) (.jump 263 [3,5,11] .under))) (.jump 191 [5] .under))))) (.jump 131 [] (.split .cap (.jump 157 [] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked181 : check [103,79,61,31,13,11,7,5] 127 piece181 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))

def piece182 : Cert := (.split (.jump 127 [11] piece181) (.jump 127 [11] (.split (.jump 131 [] (.split .cap (.jump 157 [5] (.split (.jump 191 [5] .under) (.jump 191 [5] .under))))) (.jump 131 [] (.split .cap (.jump 157 [5] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked182 : check [79,61,31,13,11,7,5] 103 piece182 = true :=
  (checkSplit (checkJump (by decide) checked181) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece183 : Cert := (.split (.jump 109 [] (.split .cap (.jump 127 [7,11] (.split (.jump 131 [] (.split (.jump 263 [3,5,11] .under) (.jump 191 [3,5] .under))) (.jump 131 [] (.split .under .under)))))) (.jump 109 [] (.split .cap (.jump 127 [7,11] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked183 : check [61,31,13,11,7,5] 103 piece183 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (by decide))))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))

def piece184 : Cert := (.split (.jump 103 [3,5] (.split (.jump 127 [3] (.split (.jump 131 [] (.split .cap (.jump 157 [] .under))) .under)) (.jump 127 [3] .under))) (.jump 103 [3,5] (.split (.jump 109 [] (.split .cap (.jump 127 [3,7] .under))) (.jump 109 [] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked184 : check [31,13,11,7,5] 79 piece184 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (by decide))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece185 : Cert := (.split (.jump 61 [] (.split (.jump 103 [3] (.split (.jump 127 [3,11] (.split (.jump 255 [3,5,11] .under) (.jump 255 [3,5] .under))) (.jump 127 [3,11] .under))) (.jump 103 [3] (.split (.jump 127 [3] .under) (.jump 127 [3] .under))))) (.jump 61 [] (.split (.jump 79 [3,5,7] (.split (.jump 103 [3,5] piece182) (.jump 103 [3,5] piece183))) (.jump 79 [3,5,7] piece184))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked185 : check [31,13,11,7,5] 59 piece185 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked182) (checkJump (by decide) checked183))) (checkJump (by decide) checked184))))

def piece186 : Cert := (.split (.jump 47 [] (.split (.jump 61 [3] piece174) (.jump 59 [3] (.split .cap (.jump 61 [] piece176))))) (.jump 47 [] (.split (.jump 61 [3] (.split (.jump 79 [3] (.split (.jump 103 [3] piece177) (.jump 103 [3] piece178))) (.jump 79 [3] piece180))) (.jump 59 [3] piece185))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked186 : check [31,13,11,7,5] 43 piece186 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked174) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked176))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked177) (checkJump (by decide) checked178))) (checkJump (by decide) checked180))) (checkJump (by decide) checked185))))

def piece187 : Cert := (.split (.jump 47 [] (.split (.jump 79 [3] (.split .cap (.jump 103 [3,5] .under))) (.jump 59 [3] (.split .cap (.jump 79 [3,7] (.split .cap (.jump 103 [5] .under))))))) (.jump 47 [] (.split (.jump 79 [3] (.split (.jump 103 [3] .under) (.jump 103 [3] .under))) (.jump 59 [3] (.split (.jump 103 [3] .under) (.jump 79 [3,5,7] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked187 : check [13,11,7,5] 43 piece187 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece188 : Cert := (.split (.jump 31 [] (.split (.jump 43 [] (.split .cap (.jump 61 [3] piece173))) (.jump 43 [] (.split .cap (.jump 87 [3] .under))))) (.jump 31 [] (.split (.jump 43 [3] piece186) (.jump 43 [3] piece187))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked188 : check [13,11,7,5] 29 piece188 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked173))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked186) (checkJump (by decide) checked187))))

def piece189 : Cert := (.split (.jump 127 [3,11] (.split (.jump 163 [5] (.split (.jump 327 [3,5,11] .under) (.jump 327 [3,5,11] .under))) (.jump 163 [5] .under))) (.jump 127 [3,11] (.split (.jump 163 [3] (.split (.jump 327 [3,5,11] .under) (.jump 327 [3,5,11] .under))) (.jump 163 [3] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked189 : check [61,41,37,31,19,11,7,5] 73 piece189 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece190 : Cert := (.split .cap (.jump 61 [] (.split (.jump 73 [3] piece189) (.jump 73 [3] (.split (.jump 127 [3] (.split (.jump 163 [5] (.split (.jump 327 [3,5,11,13] .under) (.jump 327 [3,5,11,13] .under))) (.jump 163 [5] .under))) (.jump 127 [3] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked190 : check [41,37,31,19,11,7,5] 43 piece190 = true :=
  (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) checked189) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))))

def piece191 : Cert := (.split (.jump 73 [3] (.split (.jump 127 [3,11] (.split (.jump 223 [3,5,11] (.split (.jump 447 [3,5,11] .under) (.jump 307 [3,11] .under))) (.jump 223 [3,5,11] .under))) (.jump 127 [3,11] (.split (.jump 223 [3,5,11] .under) (.jump 223 [3,5,11] .under))))) (.jump 73 [3] (.split (.jump 127 [3] (.split (.jump 223 [3,5,11] .under) (.jump 223 [3,5,11] .under))) (.jump 127 [3] (.split (.jump 223 [3,5,11] .under) (.jump 223 [3,5,11] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked191 : check [47,37,31,19,11,7,5] 61 piece191 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece192 : Cert := (.split (.jump 127 [3,11] (.split (.jump 255 [3,5,11] .under) (.jump 255 [3,5] .under))) (.jump 127 [3,5,11] (.split (.jump 131 [] (.split .cap (.jump 167 [3,5] (.split .under (.jump 191 [5] .under))))) (.jump 131 [] (.split .cap (.jump 167 [3,5] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked192 : check [73,61,37,31,19,11,7,5] 83 piece192 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece193 : Cert := (.split (.jump 73 [3,5] (.split (.jump 83 [] piece192) (.jump 83 [] (.split (.jump 127 [3,11] .under) (.jump 127 [3,5,11] .under))))) (.jump 73 [3,5] (.split (.jump 83 [] (.split (.jump 127 [3] .under) (.jump 127 [3,5] .under))) (.jump 83 [] (.split (.jump 127 [3] .under) (.jump 127 [3,5] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked193 : check [37,31,19,11,7,5] 61 piece193 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked192) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece194 : Cert := (.split (.jump 61 [5] (.split (.jump 123 [3,11] .under) (.jump 123 [3] .under))) (.jump 61 [5] (.split (.jump 83 [3,5] (.split (.jump 127 [3,11] .under) (.jump 113 [3,5] .under))) (.jump 83 [3,5] (.split (.jump 127 [3] .under) (.jump 113 [3,5] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked194 : check [31,19,11,7,5] 47 piece194 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece195 : Cert := (.split (.jump 41 [] (.split (.jump 43 [] piece190) (.jump 43 [] (.split .cap (.jump 47 [] (.split (.jump 61 [5] piece191) (.jump 61 [5] piece193))))))) (.jump 41 [] (.split (.jump 43 [] (.split .cap (.jump 61 [] (.split (.jump 123 [3,11] .under) (.jump 123 [3] .under))))) (.jump 43 [] (.split .cap (.jump 47 [] piece194))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked195 : check [31,19,11,7,5] 37 piece195 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked190) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) checked191) (checkJump (by decide) checked193))))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) checked194))))))

def piece196 : Cert := (.split (.jump 43 [] (.split .cap (.jump 73 [3] (.split (.jump 127 [3] .under) .under)))) (.jump 43 [] (.split .cap (.jump 47 [] (.split (.jump 73 [3,5] (.split (.jump 127 [3] .under) (.jump 127 [3] .under))) (.jump 73 [3,5] (.split (.jump 83 [] .under) (.jump 83 [] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked196 : check [37,19,11,7,5] 41 piece196 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (by decide))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece197 : Cert := (.split (.jump 41 [] piece196) (.jump 41 [] (.split (.jump 43 [] (.split .cap (.jump 87 [3] .under))) (.jump 43 [] (.split .cap (.jump 47 [] (.split (.jump 95 [3,5] .under) (.jump 83 [3,5] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked197 : check [19,11,7,5] 37 piece197 = true :=
  (checkSplit (checkJump (by decide) checked196) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))))

def piece198 : Cert := (.split (.jump 61 [5] (.split (.jump 79 [3] (.split .cap (.jump 127 [3,5,11] .under))) (.jump 79 [3] (.split .cap (.jump 127 [3,5] .under))))) (.jump 59 [5] (.split .cap (.jump 61 [] (.split (.jump 79 [3] (.split .cap (.jump 83 [] (.split .under (.jump 127 [3,5,7,11] .under))))) (.jump 79 [3] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked198 : check [43,31,11,7,5] 47 piece198 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (by decide)))))))

def piece199 : Cert := (.split (.jump 61 [5] (.split (.jump 79 [3] (.split (.jump 127 [3,11] .under) (.jump 109 [3] .under))) (.jump 79 [3] .under))) (.jump 59 [5] (.split (.jump 61 [] (.split (.jump 123 [3,11] .under) (.jump 123 [3] .under))) (.jump 61 [] (.split (.jump 79 [3,5] .under) (.jump 79 [3,5] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked199 : check [31,11,7,5] 47 piece199 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece200 : Cert := (.split (.jump 43 [] (.split (.jump 61 [] (.split (.jump 79 [3] (.split .cap (.jump 127 [3,5,11] .under))) (.jump 79 [3] .under))) (.jump 61 [] (.split (.jump 79 [3] .under) (.jump 79 [3] .under))))) (.jump 43 [] (.split (.jump 47 [] piece198) (.jump 47 [] piece199))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked200 : check [31,11,7,5] 41 piece200 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked198) (checkJump (by decide) checked199))))

def piece201 : Cert := (.split (.jump 43 [] (.split (.jump 79 [3] .under) (.jump 79 [3] .under))) (.jump 43 [] (.split (.jump 47 [] (.split (.jump 79 [3,5] .under) (.jump 59 [5] .under))) (.jump 47 [] (.split (.jump 79 [3,5] .under) (.jump 59 [5] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked201 : check [11,7,5] 41 piece201 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece202 : Cert := (.split (.jump 31 [] (.split (.jump 43 [] (.split .cap (.jump 61 [3,5] (.split (.jump 123 [3,5,11] .under) (.jump 123 [3,5] .under))))) (.jump 43 [] (.split .cap (.jump 87 [3,5] .under))))) (.jump 31 [] (.split (.jump 41 [3] piece200) (.jump 41 [3] piece201))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked202 : check [11,7,5] 29 piece202 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked200) (checkJump (by decide) checked201))))

def piece203 : Cert := (.split (.jump 19 [3] (.split (.jump 31 [3,5] (.split piece166 (.jump 37 [] piece172))) (.jump 29 [3,5] piece188))) (.jump 19 [3] (.split (.jump 31 [3] (.split (.jump 37 [] piece195) (.jump 37 [] piece197))) (.jump 29 [3] piece202))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked203 : check [11,7,5] 13 piece203 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit checked166 (checkJump (by decide) checked172))) (checkJump (by decide) checked188))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked195) (checkJump (by decide) checked197))) (checkJump (by decide) checked202))))

def piece204 : Cert := (.split (.jump 67 [3] (.split (.jump 79 [] (.split .cap (.jump 103 [] .under))) (.jump 79 [] (.split .cap (.jump 103 [] .under))))) (.jump 67 [3] (.split (.jump 79 [] (.split .cap (.jump 103 [] .under))) (.jump 79 [] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked204 : check [31,17,13,7,5] 61 piece204 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece205 : Cert := (.split (.jump 127 [11] (.split (.jump 191 [5,11] (.split (.jump 383 [3,5,11] .under) (.jump 281 [3,5,11] .under))) (.jump 191 [5,11] .under))) (.jump 127 [11] (.split (.jump 191 [5,11] (.split (.jump 383 [3,11] .under) (.jump 281 [3,11] .under))) (.jump 191 [5,11] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked205 : check [73,61,47,37,31,19,13,7,5] 103 piece205 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece206 : Cert := (.split (.jump 103 [3,5,7] (.split (.jump 127 [3] (.split (.jump 191 [5,11] .under) (.jump 191 [5,11] .under))) (.jump 127 [3] (.split (.jump 191 [5,11] .under) (.jump 191 [5,11] .under))))) (.jump 103 [3,5,7] (.split (.jump 127 [3] .under) (.jump 127 [3] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked206 : check [47,37,31,19,13,7,5] 73 piece206 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))

def piece207 : Cert := (.split (.jump 73 [3] (.split (.jump 103 [3,5,7] piece205) (.jump 103 [3,5,7] (.split (.jump 127 [11] (.split (.jump 191 [3,11] .under) (.jump 191 [3,11] .under))) (.jump 127 [11] (.split (.jump 191 [3,5,11] .under) (.jump 191 [3,5,11] .under))))))) (.jump 73 [3] piece206))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked207 : check [47,37,31,19,13,7,5] 61 piece207 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked205) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))) (checkJump (by decide) checked206))

def piece208 : Cert := (.split .cap (.jump 73 [] (.split (.jump 103 [5,7] (.split (.jump 127 [11] (.split (.jump 191 [5,11] .under) (.jump 191 [5,11] .under))) (.jump 127 [11] .under))) (.jump 103 [5,7] (.split (.jump 127 [11] .under) (.jump 127 [11] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked208 : check [61,37,31,19,13,7,5] 71 piece208 = true :=
  (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece209 : Cert := (.split (.jump 61 [3] piece207) (.jump 61 [3] (.split (.jump 71 [3] piece208) (.jump 71 [3] (.split .cap (.jump 73 [] (.split (.jump 103 [5,7] (.split (.jump 127 [3] .under) (.jump 127 [3] .under))) (.jump 103 [5,7] .under))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked209 : check [37,31,19,13,7,5] 47 piece209 = true :=
  (checkSplit (checkJump (by decide) checked207) (checkJump (by decide) (checkSplit (checkJump (by decide) checked208) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))))))

def piece210 : Cert := (.split (.jump 61 [3] (.split (.jump 103 [3,5,7] (.split (.jump 113 [] (.split .under (.jump 127 [11] .under))) (.jump 113 [] .under))) (.jump 103 [3,5,7] .under))) (.jump 61 [3] (.split (.jump 71 [3] (.split .cap (.jump 103 [3,5,7] .under))) (.jump 71 [3] (.split .cap (.jump 103 [3,5,7] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked210 : check [31,19,13,7,5] 47 piece210 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece211 : Cert := (.split (.jump 37 [5] (.split (.jump 47 [] piece209) (.jump 47 [] piece210))) (.jump 37 [5] (.split (.jump 47 [] (.split (.jump 73 [3] (.split (.jump 103 [3,5,7] .under) (.jump 103 [3,5,7] .under))) (.jump 71 [3] .under))) (.jump 47 [] (.split (.jump 95 [3,7] .under) (.jump 71 [3] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked211 : check [19,13,7,5] 31 piece211 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked209) (checkJump (by decide) checked210))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece212 : Cert := (.split (.jump 59 [3] (.split (.jump 61 [] (.split (.jump 103 [3] .under) (.jump 103 [3] .under))) (.jump 61 [] (.split (.jump 79 [3,7] .under) (.jump 79 [3,7] .under))))) (.jump 59 [3] (.split .under (.jump 61 [] (.split (.jump 71 [3] .under) (.jump 71 [3] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked212 : check [31,13,7,5] 47 piece212 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece213 : Cert := (.split (.jump 31 [] (.split (.jump 47 [] (.split (.jump 61 [3] (.split (.jump 103 [3] .under) (.jump 103 [3] .under))) (.jump 61 [3] (.split (.jump 103 [3,5,7] .under) (.jump 103 [3,5,7] .under))))) (.jump 47 [] .under))) (.jump 31 [] (.split (.jump 47 [3,5] piece212) (.jump 47 [3,5] (.split (.jump 59 [3] .under) (.jump 59 [3] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked213 : check [13,7,5] 29 piece213 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked212) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece214 : Cert := (.split (.jump 61 [5] (.split (.jump 73 [3] (.split (.jump 83 [] (.split .under (.jump 127 [3,5,11] .under))) (.jump 83 [] .under))) (.jump 73 [3] .under))) (.jump 61 [5] (.split (.jump 71 [3] .under) (.jump 71 [3] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked214 : check [37,31,19,7,5] 47 piece214 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))

def piece215 : Cert := (.split (.jump 47 [] (.split (.jump 61 [] (.split (.jump 73 [3] (.split (.jump 127 [3,11] .under) (.jump 127 [3,11] .under))) (.jump 73 [3] .under))) (.jump 61 [] (.split (.jump 73 [3] .under) (.jump 73 [3] .under))))) (.jump 47 [] piece214))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked215 : check [37,31,19,7,5] 41 piece215 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) checked214))

def piece216 : Cert := (.split (.jump 47 [] (.split (.jump 61 [] (.split (.jump 123 [3,11] .under) .under)) (.jump 61 [] .under))) (.jump 47 [] (.split (.jump 61 [5] (.split (.jump 83 [3] .under) (.jump 83 [3] .under))) (.jump 61 [5] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked216 : check [31,19,7,5] 41 piece216 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (by decide))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece217 : Cert := (.split (.jump 37 [5] (.split (.jump 41 [] piece215) (.jump 41 [] piece216))) (.jump 37 [5] (.split (.jump 41 [] (.split (.jump 47 [] .under) (.jump 47 [] (.split (.jump 73 [3,5] .under) (.jump 71 [3,5] .under))))) (.jump 41 [] (.split .under (.jump 47 [] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked217 : check [19,7,5] 31 piece217 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked215) (checkJump (by decide) checked216))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))))))

def piece218 : Cert := (.split (.jump 31 [] (.split (.jump 41 [] (.split (.jump 61 [3] .under) (.jump 47 [] .under))) (.jump 41 [] .under))) (.jump 31 [] (.split (.jump 41 [3,5] (.split (.jump 47 [] .under) (.jump 47 [] (.split (.jump 59 [5] .under) (.jump 59 [5] .under))))) (.jump 41 [3,5] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked218 : check [7,5] 29 piece218 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (by decide)))))

def piece219 : Cert := (.split (.jump 17 [3] (.split (.jump 19 [] (.split .cap (.jump 31 [5] (.split (.jump 61 [3] piece204) (.jump 63 [3] .under))))) (.jump 19 [] (.split (.jump 31 [5] piece211) (.jump 29 [5] piece213))))) (.jump 17 [3] (.split (.jump 19 [] (.split .cap (.jump 31 [3] (.split (.jump 61 [3,5] .under) (.jump 63 [3,5] .under))))) (.jump 19 [] (.split (.jump 31 [3] piece217) (.jump 29 [3] piece218))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked219 : check [7,5] 13 piece219 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) checked204) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked211) (checkJump (by decide) checked213))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked217) (checkJump (by decide) checked218))))))

def piece220 : Cert := (.split (.jump 19 [3] (.split (.jump 31 [3] (.split (.jump 37 [] (.split (.jump 43 [] (.split .cap (.jump 47 [] .under))) (.jump 43 [] .under))) .under)) (.jump 29 [3] .under))) (.jump 17 [3] (.split (.jump 19 [] (.split .cap (.jump 31 [] .under))) (.jump 19 [] (.split (.jump 31 [] .under) (.jump 29 [] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked220 : check [5] 11 piece220 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (by decide))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def piece221 : Cert := (.split (.jump 31 [3,5] (.split (.jump 43 [3] (.split .cap (.jump 61 [3] .under))) (.jump 43 [3] .under))) (.jump 31 [3,5] (.split (.jump 43 [5] (.split (.jump 47 [] (.split (.jump 61 [3] .under) (.jump 61 [3] .under))) (.jump 47 [] .under))) (.jump 43 [5] .under))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked221 : check [13,11,7] 17 piece221 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))

def piece222 : Cert := (.split (.jump 13 [] (.split (.jump 17 [3] piece221) (.jump 17 [3] (.split (.jump 31 [3] .under) (.jump 31 [3] .under))))) (.jump 13 [] (.split (.jump 17 [3] (.split (.jump 31 [5] .under) (.jump 31 [5] .under))) (.jump 17 [3] (.split (.jump 31 [3] .under) (.jump 31 [3] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked222 : check [7] 11 piece222 = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked221) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))) (checkJump (by decide) (checkSplit (checkJump (by decide) (by decide)) (checkJump (by decide) (by decide)))))))

def proofTree : Cert := (.split (.jump 7 [] (.split (.jump 11 [3] (.split (.jump 13 [] piece203) (.jump 13 [] piece219))) (.jump 11 [3] piece220))) (.jump 7 [] (.split (.jump 11 [] piece222) (.jump 11 [] (.split (.jump 17 [3] (.split .under (.jump 31 [3] .under))) (.jump 17 [3] .under))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked_tree : check [] 5 proofTree = true :=
  (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (checkJump (by decide) checked203) (checkJump (by decide) checked219))) (checkJump (by decide) checked220))) (checkJump (by decide) (checkSplit (checkJump (by decide) checked222) (checkJump (by decide) (checkSplit (checkJump (by decide) (checkSplit (by decide) (checkJump (by decide) (by decide)))) (checkJump (by decide) (by decide)))))))
end Search243

namespace Residual243
/-- No finite exception survives below 64. In both remaining cases two
different successors would have to supply the same prime 11. -/
theorem never_one_three {Q : Finset ℕ} {b : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,23,137,547} : Finset ℕ))
    (ha : Odd (b+7)) (hv : (b+7).factorization 3=1)
    (ledger : ∑ p∈Q,(p+1).factorization 3=3)
    (E : (2^(b+7)+1)*(∏ p∈Q,(p+1))=2^b*243*(∏ p∈Q,p)) : False := by
  have prime (p) (h : p∈Q) := (hQ p h).1
  by_cases large : 64≤b+7
  · obtain ⟨R,hcard,hR⟩ := ResidualCyclo.roots_from_balance hQ large ha hv ledger E
    have rules := Search243.rulesBridge hQ large ledger E hR hcard.symm.le
    exact Search243.sound rules Search243.proofTree [] 5 (by decide) rules.start Search243.checked_tree
  have h15 := exclude_fifteen hQ ha ledger.le E
  have h21 := exclude_twentyone prime ha ledger.le E
  obtain ⟨h11,h13⟩ := exclude_eleven_thirteen hQ ha (by omega) E
  have vpos : 3∣b+7 := Nat.dvd_of_factorization_pos (by omega : (b+7).factorization 3 ≠ 0)
  have no9 : ¬9∣b+7 := fun h => by
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : b+7≠0)).mp (show 3^2∣b+7 from h)
    omega
  have fail {p q : ℕ} (pm : p∈Q) (qm : q∈Q) (ne : p≠q) (pd : 11∣p+1) (qd : 11∣q+1) : False :=
    ne ((closure prime E 11 (by decide) (by decide) q qm qd).2 p pm pd)
  have seedAt (p) (hp : Nat.Prime p) (lo : 5≤p) (div : p∣2^(b+7)+1) := (seed prime E hp lo div).1
  have choices : ∀ i : Fin 64, 7 ≤ i.val → i.val % 2 = 1 → 3 ∣ i.val →
      ¬9∣i.val → ¬15∣i.val → ¬21∣i.val → ¬11∣i.val → ¬13∣i.val → i.val=51 ∨ i.val=57 := by decide
  have choice := choices ⟨b+7,by omega⟩ (by simp) (Nat.odd_iff.mp ha) vpos no9 h15 h21 h11 h13
  change b+7=51 ∨ b+7=57 at choice
  rcases choice with eq|eq
  · have p := seedAt 307 (by norm_num) (by decide) (by rw [eq];decide)
    have q := seedAt 43691 (by norm_num) (by decide) (by rw [eq];decide)
    exact fail p q (by decide) (by decide) (by decide)
  · have p := seedAt 571 (by norm_num) (by decide) (by rw [eq];decide)
    have r := seedAt 174763 (by norm_num) (by decide) (by rw [eq];decide)
    have q := (closure prime E 43691 (by norm_num) (by decide) 174763 r (by decide)).1
    exact fail p q (by decide) (by decide) (by decide)
end Residual243
theorem OMAParent.parentSolution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0,?_⟩
  intro Q hQ b ho hv ledger hE
  exact (Residual243.never_one_three hQ ho hv ledger hE).elim

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2
  obtain ⟨B, hB⟩ := OMAParent.parentSolution
  refine ⟨B, fun Q hQ => ?_⟩
  have h := hB Q hQ
  first
    | (intro b h1 h2 h3 h4 _; exact h h1 h2 h3 h4)
    | (dsimp only at h ⊢; intro h1 h2 h3 h4 _; exact h h1 h2 h3 h4)
