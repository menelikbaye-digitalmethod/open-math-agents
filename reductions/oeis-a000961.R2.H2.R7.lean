import OMAReductions.R_oeis_a000961_R2
import Mathlib

/-!
# Step R2.H2, refinement R7: the surviving leaf carries primitivity and the size bound

For a nonempty set `T` of odd primes write
`n = prod r`, `a = prod (r-1)`, `s = sum_r prod_{q != r} q`, `b = a + s`,
`gap = (b / n + 1) * n - b`, `p = ((n - a) / gap).toNat`, `S = insert p T`.

Outside the region `1597 n <= 799 s + 798 a` the candidate is at most 4
(the mass bound gives `b < 2 n`, then `p <= 798` and the analytic bound
`5 sigma + 4 rho < 9` over the odd primes below 798 gives `p <= 4`), hence not
prime.  Inside it the file derives, from `gap | n - a` alone, the completion
identity `b_S = (b / n + 1) * n_S`; so `S` satisfies the full support
divisibility `n_S | b_S`.  Two consequences are available and are hypotheses
here: `S` is primitive (no `q | r - 1` inside `S`) and `10001 <= card S`
(the merged trichotomy `proofs/oeis-a000961.R1.H2.R1.H1.lean`: a prime support
with `n | b` and at most 10000 elements cannot exist).  The leaf is split by
the mass quotient `b / n = 1` (H1) and `2 n <= b` (H2).
-/

namespace OMA.R_oeis_a000961_R2_H2_R7
open Finset

def H1 : Prop := ∀ T : Finset ℕ, T.Nonempty → (∀ r ∈ T, r.Prime ∧ Odd r) →
  let n := ∏ r ∈ T, (r : ℤ)
  let a := ∏ r ∈ T, ((r : ℤ) - 1)
  let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
  let gap := (b / n + 1) * n - b
  let p := ((n - a) / gap).toNat
  let t := ((insert p T).filter fun q => q % 4 = 3).card
  1597 * n ≤ 799 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 798 * a →
  b < 2 * n →
  (∀ q ∈ insert p T, ∀ r ∈ insert p T, r ≠ q → ¬ (q ∣ r - 1)) →
  gap ∣ n-a → (∀ r ∈ T, r < p) →
  jacobiSym (((p : ℤ)-1)*a) (p * n.toNat) = (-1 : ℤ)^(t+1).choose 2 →
  ¬ p.Prime

def H2 : Prop := ∀ T : Finset ℕ, T.Nonempty → (∀ r ∈ T, r.Prime ∧ Odd r) →
  let n := ∏ r ∈ T, (r : ℤ)
  let a := ∏ r ∈ T, ((r : ℤ) - 1)
  let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
  let gap := (b / n + 1) * n - b
  let p := ((n - a) / gap).toNat
  let t := ((insert p T).filter fun q => q % 4 = 3).card
  2 * n ≤ b →
  (∀ q ∈ insert p T, ∀ r ∈ insert p T, r ≠ q → ¬ (q ∣ r - 1)) →
  gap ∣ n-a → (∀ r ∈ T, r < p) →
  jacobiSym (((p : ℤ)-1)*a) (p * n.toNat) = (-1 : ℤ)^(t+1).choose 2 →
  ¬ p.Prime

/-! ### Completion: the support `insert p T` divides `b` -/

lemma completion_dvd (T : Finset ℕ) (p : ℕ) (n a s b gap : ℤ) (hpT : p ∉ T)
    (hall : ∀ r ∈ T, r.Prime ∧ Odd r) (hp : p.Prime)
    (hn : n = ∏ r ∈ T, (r : ℤ)) (ha : a = ∏ r ∈ T, ((r : ℤ) - 1))
    (hs : s = ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) (hb : b = a + s)
    (hgap : gap = (b / n + 1) * n - b) (hdvd : gap ∣ n - a) (hpq : n - a = gap * p) :
    (∏ q ∈ insert p T, q) ∣ (∏ q ∈ insert p T, (q - 1)) + ∑ r ∈ insert p T, ∏ x ∈ (insert p T).erase r, x := by
  have hq1 : ∀ q ∈ insert p T, 1 ≤ q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqT
    · exact hp.one_le
    · exact (hall q hqT).1.one_le
  have hcast_sub : ∀ q ∈ insert p T, ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    intro q hq
    rw [Nat.cast_sub (hq1 q hq), Nat.cast_one]
  have hcompl : ((∏ q ∈ insert p T, q : ℕ) : ℤ) = p * n := by
    rw [Nat.cast_prod, prod_insert hpT, ← hn]
  have hpred : ((∏ q ∈ insert p T, (q - 1) : ℕ) : ℤ) = (p - 1) * a := by
    rw [Nat.cast_prod]
    trans (∏ q ∈ insert p T, ((q : ℤ) - 1))
    · exact Finset.prod_congr rfl hcast_sub
    · rw [prod_insert hpT, ← ha]
  have hsumc : ((∑ r ∈ insert p T, ∏ x ∈ (insert p T).erase r, x : ℕ) : ℤ) = n + p * s := by
    rw [Nat.cast_sum]
    trans (∑ r ∈ insert p T, ∏ x ∈ (insert p T).erase r, (x : ℤ))
    · exact Finset.sum_congr rfl fun r _ => Nat.cast_prod (fun x : ℕ => x) ((insert p T).erase r)
    · rw [OMA.R_oeis_a000961_R2.deletion_sum_insert T p hpT, ← hn, ← hs]
  have hbg : b + gap = (b / n + 1) * n := by
    rw [hgap]
    ring
  have hZ : (p * n) ∣ (p - 1) * a + (n + p * s) := by
    refine ⟨b / n + 1, ?_⟩
    calc (p - 1) * a + (n + p * s) = p * (b + gap) := by
          rw [hb]
          linear_combination hpq
      _ = p * ((b / n + 1) * n) := by rw [hbg]
      _ = (p * n) * (b / n + 1) := by ring
  have hcast : ((∏ q ∈ insert p T, q : ℕ) : ℤ) ∣
      (((∏ q ∈ insert p T, (q - 1)) + ∑ r ∈ insert p T, ∏ x ∈ (insert p T).erase r, x : ℕ) : ℤ) := by
    rw [Nat.cast_add, hpred, hsumc, hcompl]
    exact hZ
  exact Int.natCast_dvd_natCast.mp hcast

lemma gap_mul_quotient (n a gap : ℤ) (p : ℕ) (hdvd : gap ∣ n - a) (hpos : 0 < gap)
    (hna : 0 ≤ n - a) (hpdef : p = ((n - a) / gap).toNat) :
    n - a = gap * p := by
  have hmul : gap * ((n - a) / gap) = n - a := Int.mul_ediv_cancel' hdvd
  have hnn : 0 ≤ (n - a) / gap := Int.ediv_nonneg hna hpos.le
  have hcast : ((p : ℕ) : ℤ) = (n - a) / gap := by
    rw [hpdef]
    exact Int.toNat_of_nonneg hnn
  rw [← hcast] at hmul
  exact hmul.symm

lemma a961_prim (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    (hdiv : (∏ q ∈ s, q) ∣ (∏ q ∈ s, (q - 1)) + ∑ p ∈ s, ∏ q ∈ s.erase p, q) :
    ∀ q ∈ s, ∀ r ∈ s, r ≠ q → ¬ (q ∣ r - 1) := by
  intro q hq r hr hrne hqr
  have hqprime := hprime q hq
  have hqN : q ∣ ∏ x ∈ s, x := Finset.dvd_prod_of_mem _ hq
  have hqAB : q ∣ (∏ x ∈ s, (x - 1)) + ∑ p ∈ s, ∏ x ∈ s.erase p, x :=
    dvd_trans hqN hdiv
  have hAq : q ∣ ∏ x ∈ s, (x - 1) :=
    dvd_trans hqr (Finset.dvd_prod_of_mem (fun x => x - 1) hr)
  have hqBz : (q : ℤ) ∣ ((∑ p ∈ s, ∏ x ∈ s.erase p, x : ℕ) : ℤ) := by
    have h1 : (q : ℤ) ∣ (((∏ x ∈ s, (x - 1)) + ∑ p ∈ s, ∏ x ∈ s.erase p, x : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hqAB
    have h2 : (q : ℤ) ∣ ((∏ x ∈ s, (x - 1) : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hAq
    simpa using dvd_sub h1 h2
  have hotherNat : q ∣ ∑ p ∈ s.erase q, ∏ x ∈ s.erase p, x := by
    apply Finset.dvd_sum
    intro p hp
    have hqin : q ∈ s.erase p := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1.symm, hq⟩
    exact Finset.dvd_prod_of_mem (fun x => x) hqin
  have hotherZ : (q : ℤ) ∣ ((∑ p ∈ s.erase q, ∏ x ∈ s.erase p, x : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hotherNat
  have hsplit : (∑ p ∈ s.erase q, ∏ x ∈ s.erase p, x) + ∏ x ∈ s.erase q, x
      = ∑ p ∈ s, ∏ x ∈ s.erase p, x := Finset.sum_erase_add _ _ hq
  have hcast : ((∑ p ∈ s, ∏ x ∈ s.erase p, x : ℕ) : ℤ)
      = ((∑ p ∈ s.erase q, ∏ x ∈ s.erase p, x : ℕ) : ℤ) + ((∏ x ∈ s.erase q, x : ℕ) : ℤ) := by
    rw [← hsplit]; push_cast; ring
  have htermz : (q : ℤ) ∣ ((∏ x ∈ s.erase q, x : ℕ) : ℤ) := by
    have hthis := dvd_sub hqBz hotherZ
    have hdiff : ((∑ p ∈ s, ∏ x ∈ s.erase p, x : ℕ) : ℤ)
        - ((∑ p ∈ s.erase q, ∏ x ∈ s.erase p, x : ℕ) : ℤ) = ((∏ x ∈ s.erase q, x : ℕ) : ℤ) := by
      rw [hcast]; ring
    rwa [hdiff] at hthis
  have hterm : q ∣ ∏ x ∈ s.erase q, x := Int.natCast_dvd_natCast.mp htermz
  obtain ⟨a, ha, hqa⟩ :=
    (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hqprime) (fun x => x)).mp hterm
  have har := Finset.mem_erase.mp ha
  have haprime := hprime a har.2
  exact har.1 ((Nat.Prime.dvd_iff_eq haprime hqprime.ne_one).mp hqa)

/-! ### Bounds outside the region -/

lemma three_le (T : Finset ℕ) (hall : ∀ r ∈ T, r.Prime ∧ Odd r) :
    ∀ r ∈ T, 3 ≤ r := by
  intro r hr
  have h2 : 2 ≤ r := (hall r hr).1.two_le
  have hne : r ≠ 2 := by
    intro h
    have ho : Odd 2 := h ▸ (hall r hr).2
    obtain ⟨k, hk⟩ := ho
    omega
  omega

lemma a_lt_n (T : Finset ℕ) (hT : T.Nonempty) (h3 : ∀ r ∈ T, 3 ≤ r) :
    (∏ r ∈ T, ((r : ℤ) - 1)) < ∏ r ∈ T, (r : ℤ) := by
  apply Finset.prod_lt_prod
  · intro r hr
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith
  · intro r hr
    have h : (1 : ℤ) ≤ (r : ℤ) := by
      exact_mod_cast (show 1 ≤ r by have := h3 r hr; omega)
    linarith
  · obtain ⟨r, hr⟩ := hT
    refine ⟨r, hr, ?_⟩
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith

lemma a_le_n (T : Finset ℕ) (h3 : ∀ r ∈ T, 3 ≤ r) :
    (∏ r ∈ T, ((r : ℤ) - 1)) ≤ ∏ r ∈ T, (r : ℤ) := by
  apply Finset.prod_le_prod
  · intro r hr
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith
  · intro r hr
    have h : (1 : ℤ) ≤ (r : ℤ) := by
      exact_mod_cast (show 1 ≤ r by have := h3 r hr; omega)
    linarith

lemma deletion_sum_insert (s : Finset ℕ) (p : ℕ) (hp : p ∉ s) :
    (∑ r ∈ insert p s, ∏ a ∈ (insert p s).erase r, (a : ℤ)) =
    (∏ a ∈ s, (a : ℤ)) + p * ∑ r ∈ s, ∏ a ∈ s.erase r, (a : ℤ) := by
  rw [sum_insert hp, erase_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  have ne : p ≠ r := fun e => hp (e.symm ▸ hr)
  rw [erase_insert_of_ne ne, prod_insert (fun h => hp (mem_of_mem_erase h))]

lemma b_ge_n (U : Finset ℕ) (h3 : ∀ r ∈ U, 3 ≤ r) :
    (∏ r ∈ U, (r : ℤ)) ≤
      (∏ r ∈ U, ((r : ℤ) - 1)) + ∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p U hp ih =>
    have hp3 : 3 ≤ p := h3 p (mem_insert_self p U)
    have hU3 : ∀ r ∈ U, 3 ≤ r := fun r hr => h3 r (mem_insert_of_mem hr)
    have hih : (∏ r ∈ U, (r : ℤ)) ≤
        (∏ r ∈ U, ((r : ℤ) - 1)) + ∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ) := ih hU3
    have hident :
        (∏ r ∈ insert p U, ((r : ℤ) - 1)) +
            ∑ r ∈ insert p U, ∏ q ∈ (insert p U).erase r, (q : ℤ) =
          ((p : ℤ) - 1) * (∏ r ∈ U, ((r : ℤ) - 1)) + (∏ r ∈ U, (r : ℤ)) +
            (p : ℤ) * (∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ)) := by
      rw [prod_insert hp, deletion_sum_insert U p hp]
      ring
    rw [prod_insert hp, hident]
    have ha_le : (∏ r ∈ U, ((r : ℤ) - 1)) ≤ ∏ r ∈ U, (r : ℤ) := a_le_n U hU3
    have hnon : (0 : ℤ) ≤ (p : ℤ) := by
      have h : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
      linarith
    have hmul := mul_le_mul_of_nonneg_left hih hnon
    nlinarith [hmul, ha_le]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma s_ind : (∑ r ∈ Finset.range 798, (if r.Prime ∧ Odd r then (1:ℝ)/(r:ℝ) else 0))
    ≤ 16657/10000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rho_ind : (∏ r ∈ Finset.range 798, (if r.Prime ∧ Odd r then (1 - 1/(r:ℝ)) else 1))
    ≤ 1673/10000 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

lemma one_sub_nonneg {r : ℕ} (hr : 3 ≤ r) : (0:ℝ) ≤ 1 - 1/(r:ℝ) := by
  have hr3 : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have h : (1:ℝ)/(r:ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

lemma rho_le_one (T : Finset ℕ) (h3 : ∀ r ∈ T, 3 ≤ r) :
    (∏ r ∈ T, (1 - 1/(r:ℝ))) ≤ 1 := by
  apply Finset.prod_le_one
  · intro r hr
    exact one_sub_nonneg (h3 r hr)
  · intro r hr
    have : (0:ℝ) ≤ 1/(r:ℝ) := by positivity
    linarith

lemma rho_mono {T Q : Finset ℕ} (hTQ : T ⊆ Q) (h3 : ∀ r ∈ Q, 3 ≤ r) :
    (∏ r ∈ Q, (1 - 1/(r:ℝ))) ≤ ∏ r ∈ T, (1 - 1/(r:ℝ)) := by
  have hfac : ∀ r ∈ Q, (0:ℝ) ≤ 1 - 1/(r:ℝ) := fun r hr => one_sub_nonneg (h3 r hr)
  have hTnn : (0:ℝ) ≤ ∏ r ∈ T, (1 - 1/(r:ℝ)) := Finset.prod_nonneg (fun r hr => hfac r (hTQ hr))
  have hdiff : (∏ r ∈ Q \ T, (1 - 1/(r:ℝ))) ≤ 1 := by
    apply Finset.prod_le_one
    · intro r hr
      exact hfac r (Finset.mem_sdiff.mp hr).1
    · intro r hr
      have : (0:ℝ) ≤ 1/((r:ℝ)) := by positivity
      linarith
  calc (∏ r ∈ Q, (1 - 1/(r:ℝ)))
      = (∏ r ∈ Q \ T, (1 - 1/(r:ℝ))) * (∏ r ∈ T, (1 - 1/(r:ℝ))) :=
        (Finset.prod_sdiff hTQ).symm
    _ ≤ 1 * (∏ r ∈ T, (1 - 1/(r:ℝ))) :=
        mul_le_mul_of_nonneg_right hdiff hTnn
    _ = ∏ r ∈ T, (1 - 1/(r:ℝ)) := one_mul _

lemma F_insert (a : ℕ) (T : Finset ℕ) (ha : a ∉ T) (ha3 : 3 ≤ a) :
    (5 * (∑ r ∈ insert a T, (1:ℝ)/(r:ℝ)) + 4 * (∏ r ∈ insert a T, (1 - 1/(r:ℝ))))
      = 5 * (∑ r ∈ T, (1:ℝ)/(r:ℝ)) + 4 * (∏ r ∈ T, (1 - 1/(r:ℝ)))
        + (5 - 4 * (∏ r ∈ T, (1 - 1/(r:ℝ))))/(a:ℝ) := by
  have ha0 : (a:ℝ) ≠ 0 := by
    have h : (3:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha3
    linarith
  simp only [sum_insert ha, prod_insert ha]
  field_simp
  ring

lemma F_mono : ∀ (Q : Finset ℕ), (∀ r ∈ Q, 3 ≤ r) → ∀ T ⊆ Q,
    5 * (∑ r ∈ T, (1:ℝ)/(r:ℝ)) + 4 * (∏ r ∈ T, (1 - 1/(r:ℝ)))
      ≤ 5 * (∑ r ∈ Q, (1:ℝ)/(r:ℝ)) + 4 * (∏ r ∈ Q, (1 - 1/(r:ℝ))) := by
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro h3 T hT
    have hT' : T = ∅ := Finset.subset_empty.mp hT
    rw [hT']
  | insert a Q ha ih =>
    intro h3 T hT
    have h3' : ∀ r ∈ Q, 3 ≤ r := fun r hr => h3 r (mem_insert_of_mem hr)
    have ha3 : 3 ≤ a := h3 a (mem_insert_self a Q)
    have ha0 : (0:ℝ) < (a:ℝ) := by
      have h : (3:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha3
      linarith
    by_cases haT : a ∈ T
    · have hT' : T.erase a ⊆ Q := by
        intro r hr
        have h1 : r ∈ T := mem_of_mem_erase hr
        have h2 : r ∈ insert a Q := hT h1
        rcases mem_insert.mp h2 with h | h
        · exact absurd h (mem_erase.mp hr).1
        · exact h
      have hins : insert a (T.erase a) = T := insert_erase haT
      have hna : a ∉ T.erase a := Finset.notMem_erase a T
      have ih1 := ih h3' (T.erase a) hT'
      have hrho : (∏ r ∈ Q, (1 - 1/(r:ℝ))) ≤ ∏ r ∈ T.erase a, (1 - 1/(r:ℝ)) :=
        rho_mono hT' h3'
      rw [← hins, F_insert a (T.erase a) hna ha3, F_insert a Q ha ha3]
      have hnum : 5 - 4 * (∏ r ∈ T.erase a, (1 - 1/(r:ℝ)))
          ≤ 5 - 4 * (∏ r ∈ Q, (1 - 1/(r:ℝ))) := by linarith
      have hd : (5 - 4 * (∏ r ∈ T.erase a, (1 - 1/(r:ℝ))))/(a:ℝ)
          ≤ (5 - 4 * (∏ r ∈ Q, (1 - 1/(r:ℝ))))/(a:ℝ) :=
        (div_le_div_iff_of_pos_right ha0).mpr hnum
      linarith
    · have hTQ : T ⊆ Q := by
        intro r hr
        have h1 : r ∈ insert a Q := hT hr
        rcases mem_insert.mp h1 with h | h
        · exact absurd (h ▸ hr) haT
        · exact h
      have ih1 := ih h3' T hTQ
      have hrho1 : (∏ r ∈ Q, (1 - 1/(r:ℝ))) ≤ 1 := rho_le_one Q h3'
      have hd : (0:ℝ) ≤ (5 - 4 * (∏ r ∈ Q, (1 - 1/(r:ℝ))))/(a:ℝ) := by
        apply div_nonneg _ (le_of_lt ha0)
        linarith
      rw [F_insert a Q ha ha3]
      linarith

lemma sigma_eq (T : Finset ℕ) (h3 : ∀ r ∈ T, 3 ≤ r) :
    (∑ r ∈ T, (1:ℝ)/(r:ℝ)) =
      (∑ r ∈ T, ∏ q ∈ T.erase r, (q:ℝ)) / (∏ r ∈ T, (r:ℝ)) := by
  have hN0 : (∏ r ∈ T, (r:ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hr3 : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast h3 r hr
    linarith
  have key : ∀ r ∈ T, (∏ x ∈ T.erase r, (x:ℝ)) = (∏ x ∈ T, (x:ℝ)) / (r:ℝ) := by
    intro r hr
    have hr3 : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast h3 r hr
    rw [eq_div_iff (by linarith : ((r:ℝ)) ≠ 0)]
    exact Finset.prod_erase_mul T (fun z => (z:ℝ)) hr
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  rw [key r hr]
  field_simp

lemma rho_eq (T : Finset ℕ) (h3 : ∀ r ∈ T, 3 ≤ r) :
    (∏ r ∈ T, (1 - 1/(r:ℝ))) =
      (∏ r ∈ T, ((r:ℝ) - 1)) / (∏ r ∈ T, (r:ℝ)) := by
  have hN0 : (∏ r ∈ T, (r:ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hr3 : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast h3 r hr
    linarith
  have hAN : (∏ r ∈ T, ((r:ℝ) - 1)) = (∏ r ∈ T, (1 - 1/(r:ℝ))) * (∏ r ∈ T, (r:ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    have hr3 : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast h3 r hr
    field_simp
  rw [hAN]
  field_simp

lemma n_mul_sigma (T : Finset ℕ) (h3 : ∀ r ∈ T, 3 ≤ r) :
    (∏ r ∈ T, (r:ℝ)) * (∑ r ∈ T, (1:ℝ)/(r:ℝ)) =
      ((∑ r ∈ T, ∏ q ∈ T.erase r, (q:ℤ) : ℤ) : ℝ) := by
  have hN0 : (∏ r ∈ T, (r:ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hr3 : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast h3 r hr
    linarith
  rw [sigma_eq T h3]
  push_cast
  field_simp

lemma n_mul_rho (T : Finset ℕ) (h3 : ∀ r ∈ T, 3 ≤ r) :
    (∏ r ∈ T, (r:ℝ)) * (∏ r ∈ T, (1 - 1/(r:ℝ))) =
      ((∏ r ∈ T, ((r:ℤ) - 1) : ℤ) : ℝ) := by
  have hN0 : (∏ r ∈ T, (r:ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hr3 : (3:ℝ) ≤ (r:ℝ) := by exact_mod_cast h3 r hr
    linarith
  rw [rho_eq T h3]
  push_cast
  field_simp

lemma F_filter_lt : 5 * (∑ r ∈ (Finset.range 798).filter (fun r => r.Prime ∧ Odd r),
      (1:ℝ)/(r:ℝ))
    + 4 * (∏ r ∈ (Finset.range 798).filter (fun r => r.Prime ∧ Odd r),
      (1 - 1/(r:ℝ))) < 9 := by
  have h1 : (∑ r ∈ (Finset.range 798).filter (fun r => r.Prime ∧ Odd r), (1:ℝ)/(r:ℝ))
      = ∑ r ∈ Finset.range 798, (if r.Prime ∧ Odd r then (1:ℝ)/(r:ℝ) else 0) :=
    Finset.sum_filter (s := Finset.range 798) (p := fun r => r.Prime ∧ Odd r)
      (f := fun r => (1:ℝ)/(r:ℝ))
  have h2 : (∏ r ∈ (Finset.range 798).filter (fun r => r.Prime ∧ Odd r), (1 - 1/(r:ℝ)))
      = ∏ r ∈ Finset.range 798, (if r.Prime ∧ Odd r then (1 - 1/(r:ℝ)) else 1) :=
    Finset.prod_filter (s := Finset.range 798) (p := fun r => r.Prime ∧ Odd r)
      (f := fun r => (1 - 1/(r:ℝ)))
  have hs := s_ind
  have hr := rho_ind
  rw [h1, h2]
  linarith

lemma p_le_798 (T : Finset ℕ) (hT : T.Nonempty) (hall : ∀ r ∈ T, r.Prime ∧ Odd r)
    (hbge : (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ))
    (hS : 1597 * (∏ r ∈ T, (r : ℤ)) >
      799 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 798 * (∏ r ∈ T, ((r : ℤ) - 1))) :
    (let n := ∏ r ∈ T, (r : ℤ)
     let a := ∏ r ∈ T, ((r : ℤ) - 1)
     let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
     let gap := (b / n + 1) * n - b
     ((n - a) / gap).toNat) ≤ 798 := by
  have h3 : ∀ r ∈ T, 3 ≤ r := three_le T hall
  dsimp only
  set n : ℤ := ∏ r ∈ T, (r : ℤ) with hn
  set a : ℤ := ∏ r ∈ T, ((r : ℤ) - 1) with ha
  set s : ℤ := ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) with hs
  have hnpos : 0 < n := by
    rw [hn]
    exact Finset.prod_pos fun r hr => by
      have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
      linarith
  have halts : a < n := by rw [ha, hn]; exact a_lt_n T hT h3
  have hbge' : n ≤ a + s := by rw [hs, ha, hn]; exact hbge
  have h1 : 1597 * n > 799 * s + 798 * a := by rw [hs, ha, hn]; exact hS
  have hb2 : a + s < 2 * n := by nlinarith
  have hbdiv : (a + s) / n = 1 := by
    rw [Int.ediv_eq_iff_of_pos hnpos]
    constructor <;> linarith
  have hpos : (0:ℤ) < ((a + s) / n + 1) * n - (a + s) := by rw [hbdiv]; linarith
  have hlt : (n - a) < 799 * (((a + s) / n + 1) * n - (a + s)) := by
    rw [hbdiv]; nlinarith
  have h4 : (n - a) / (((a + s) / n + 1) * n - (a + s)) < 799 := by
    rw [Int.ediv_lt_iff_lt_mul hpos]
    linarith
  have h0 : (0:ℤ) ≤ (n - a) / (((a + s) / n + 1) * n - (a + s)) :=
    Int.ediv_nonneg (by linarith) (le_of_lt hpos)
  show ((n - a) / (((a + s) / n + 1) * n - (a + s))).toNat ≤ 798
  omega

set_option maxRecDepth 100000 in
lemma p_le_four (T : Finset ℕ) (hT : T.Nonempty) (hall : ∀ r ∈ T, r.Prime ∧ Odd r)
    (hmax : ∀ r ∈ T, r ≤ 797)
    (hbge : (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ))
    (hS : 1597 * (∏ r ∈ T, (r : ℤ)) >
      799 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 798 * (∏ r ∈ T, ((r : ℤ) - 1))) :
    (let n := ∏ r ∈ T, (r : ℤ)
     let a := ∏ r ∈ T, ((r : ℤ) - 1)
     let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
     let gap := (b / n + 1) * n - b
     ((n - a) / gap).toNat) ≤ 4 := by
  have h3 : ∀ r ∈ T, 3 ≤ r := three_le T hall
  dsimp only
  set n : ℤ := ∏ r ∈ T, (r : ℤ) with hn
  set a : ℤ := ∏ r ∈ T, ((r : ℤ) - 1) with ha
  set s : ℤ := ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) with hs
  have hnpos : 0 < n := by
    rw [hn]
    exact Finset.prod_pos fun r hr => by
      have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
      linarith
  have halts : a < n := by rw [ha, hn]; exact a_lt_n T hT h3
  have hbge' : n ≤ a + s := by rw [hs, ha, hn]; exact hbge
  have h1 : 1597 * n > 799 * s + 798 * a := by rw [hs, ha, hn]; exact hS
  have hb2 : a + s < 2 * n := by nlinarith
  have hbdiv : (a + s) / n = 1 := by
    rw [Int.ediv_eq_iff_of_pos hnpos]
    constructor <;> linarith
  have hgap : ((a + s) / n + 1) * n - (a + s) = 2 * n - (a + s) := by rw [hbdiv]; ring
  have hgap_pos : (0:ℤ) < 2 * n - (a + s) := by nlinarith
  have hsub : T ⊆ (Finset.range 798).filter (fun r => r.Prime ∧ Odd r) := by
    intro r hr
    exact mem_filter.mpr ⟨mem_range.mpr (by have := hmax r hr; omega), hall r hr⟩
  have h3Q : ∀ r ∈ (Finset.range 798).filter (fun r => r.Prime ∧ Odd r), 3 ≤ r := by
    intro r hr
    obtain ⟨_, hp, ho⟩ := mem_filter.mp hr
    have h2 : 2 ≤ r := hp.two_le
    have hne : r ≠ 2 := by
      intro h
      have ho2 : Odd 2 := h ▸ ho
      obtain ⟨k, hk⟩ := ho2
      omega
    omega
  have hF : 5 * (∑ r ∈ T, (1:ℝ)/(r:ℝ)) + 4 * (∏ r ∈ T, (1 - 1/(r:ℝ)))
      ≤ 5 * (∑ r ∈ (Finset.range 798).filter (fun r => r.Prime ∧ Odd r), (1:ℝ)/(r:ℝ))
        + 4 * (∏ r ∈ (Finset.range 798).filter (fun r => r.Prime ∧ Odd r), (1 - 1/(r:ℝ))) :=
    F_mono _ h3Q T hsub
  have h9 : 5 * (∑ r ∈ T, (1:ℝ)/(r:ℝ)) + 4 * (∏ r ∈ T, (1 - 1/(r:ℝ))) < 9 := by
    have := F_filter_lt
    linarith
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hnpos
  have hnR2 : (n:ℝ) = ∏ r ∈ T, (r:ℝ) := by rw [hn]; push_cast; rfl
  have hmul := mul_lt_mul_of_pos_left h9 hnR
  rw [hnR2] at hmul
  have e1 := n_mul_sigma T h3
  have e2 := n_mul_rho T h3
  have hcast : ((∏ r ∈ T, (r : ℤ) : ℤ) : ℝ) = ∏ r ∈ T, (r:ℝ) := by
    push_cast
    rfl
  have hmul2 : 5 * ((∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) : ℤ) : ℝ)
      + 4 * ((∏ r ∈ T, ((r : ℤ) - 1) : ℤ) : ℝ) < 9 * ((∏ r ∈ T, (r : ℤ) : ℤ) : ℝ) := by
    have h1' : (∏ r ∈ T, (r:ℝ)) * (5 * (∑ r ∈ T, (1:ℝ)/(r:ℝ)) + 4 * (∏ r ∈ T, (1 - 1/(r:ℝ))))
        = 5 * ((∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) : ℤ) : ℝ)
          + 4 * ((∏ r ∈ T, ((r : ℤ) - 1) : ℤ) : ℝ) := by
      rw [← e1, ← e2]
      ring
    calc 5 * ((∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) : ℤ) : ℝ)
          + 4 * ((∏ r ∈ T, ((r : ℤ) - 1) : ℤ) : ℝ)
        = (∏ r ∈ T, (r:ℝ)) * (5 * (∑ r ∈ T, (1:ℝ)/(r:ℝ)) + 4 * (∏ r ∈ T, (1 - 1/(r:ℝ)))) := h1'.symm
      _ < (∏ r ∈ T, (r:ℝ)) * 9 := hmul
      _ = 9 * ((∏ r ∈ T, (r : ℤ) : ℤ) : ℝ) := by rw [← hcast]; ring
  have h5sI : 5 * s + 4 * a < 9 * n := by
    rw [hs, ha, hn]
    exact_mod_cast hmul2
  have hna : n - a < 5 * (2 * n - (a + s)) := by nlinarith
  have hp4 : (n - a) / (((a + s) / n + 1) * n - (a + s)) < 5 := by
    rw [hgap, Int.ediv_lt_iff_lt_mul hgap_pos]
    linarith
  have hgpos : (0:ℤ) < ((a + s) / n + 1) * n - (a + s) := by rw [hgap]; exact hgap_pos
  have h0 : (0:ℤ) ≤ (n - a) / (((a + s) / n + 1) * n - (a + s)) :=
    Int.ediv_nonneg (by linarith) (le_of_lt hgpos)
  show ((n - a) / (((a + s) / n + 1) * n - (a + s))).toNat ≤ 4
  omega

set_option maxRecDepth 100000 in

lemma gap_pos (T : Finset ℕ) (hall : ∀ r ∈ T, r.Prime ∧ Odd r) (n b gap : ℤ)
    (hn : n = ∏ r ∈ T, (r : ℤ)) (hgap : gap = (b / n + 1) * n - b) : 0 < gap := by
  have hnpos : 0 < n := by
    rw [hn]
    exact Finset.prod_pos fun r hr => by
      have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast three_le T hall r hr
      linarith
  have hb : b = b / n * n + b % n := (Int.ediv_mul_add_emod b n).symm
  have hlt : b % n < n := Int.emod_lt_of_pos b hnpos
  have hnn : 0 ≤ b % n := Int.emod_nonneg b hnpos.ne'
  rw [hgap]
  nlinarith

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_oeis_a000961_R2.H2 := by
  intro h1 h2 T hTne hall
  dsimp only
  have hbge : (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) :=
    b_ge_n T (three_le T hall)
  by_cases hreg : 1597 * (∏ r ∈ T, (r : ℤ)) ≤
      799 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 798 * (∏ r ∈ T, ((r : ℤ) - 1))
  · intro hgap hlt hjac hprime
    set n : ℤ := ∏ r ∈ T, (r : ℤ) with hn
    set a : ℤ := ∏ r ∈ T, ((r : ℤ) - 1) with ha
    set s : ℤ := ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) with hs
    set b : ℤ := a + s with hb
    set gap : ℤ := (b / n + 1) * n - b with hgapdef
    set pt : ℕ := ((n - a) / gap).toNat with hpt
    have hptT : pt ∉ T := by
      intro hmem
      have hh := hlt pt hmem
      exact absurd hh (lt_irrefl pt)
    have hprimeS : ∀ q ∈ insert pt T, Nat.Prime q := by
      intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact hprime
      · exact (hall q hq).1
    have hgappos : (0:ℤ) < gap := gap_pos T hall n b gap hn hgapdef
    have hna : (0:ℤ) ≤ n - a := by
      have h := a_lt_n T hTne (three_le T hall)
      rw [ha, hn]
      linarith
    have hpq : n - a = gap * (pt : ℤ) := gap_mul_quotient n a gap pt hgap hgappos hna hpt
    have hdivS : (∏ q ∈ insert pt T, q) ∣ (∏ q ∈ insert pt T, (q - 1)) +
        ∑ r ∈ insert pt T, ∏ x ∈ (insert pt T).erase r, x :=
      completion_dvd T pt n a s b gap hptT hall hprime hn ha hs hb hgapdef hgap hpq
    have hprim := a961_prim _ hprimeS hdivS
    by_cases hb2 : b < 2 * n
    · exact h1 T hTne hall hreg hb2 hprim hgap hlt hjac hprime
    · exact h2 T hTne hall (by omega) hprim hgap hlt hjac hprime
  · intro hgap hlt hjac
    have hS : 1597 * (∏ r ∈ T, (r : ℤ)) >
        799 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 798 * (∏ r ∈ T, ((r : ℤ) - 1)) := by
      omega
    have hp798 := p_le_798 T hTne hall hbge hS
    set pt : ℕ := (let n := ∏ r ∈ T, (r : ℤ)
      let a := ∏ r ∈ T, ((r : ℤ) - 1)
      let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
      let gap := (b / n + 1) * n - b
      ((n - a) / gap).toNat) with hpt
    have hp798' : pt ≤ 798 := hp798
    have hmax : ∀ r ∈ T, r ≤ 797 := by
      intro r hr
      have := hlt r hr
      omega
    have hp4 := p_le_four T hTne hall hmax hbge hS
    have hq4 : pt ≤ 4 := hp4
    obtain ⟨r0, hr0⟩ := hTne
    have hlt0 : r0 < pt := hlt r0 hr0
    have h3r0 : 3 ≤ r0 := three_le T hall r0 hr0
    have hq4' : pt = 4 := by omega
    rw [hq4']
    norm_num

end OMA.R_oeis_a000961_R2_H2_R7
