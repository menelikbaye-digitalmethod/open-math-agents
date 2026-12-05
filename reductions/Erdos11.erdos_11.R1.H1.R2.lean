import OMAReductions.R_Erdos11_erdos_11_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

-- Reduction Erdos11.erdos_11.R1.H1.R2 of step Erdos11.erdos_11.R1.H1
-- Credit: @Alewawa

/-! The exponent sieve uses separate bounds on small and large prime squares. -/

namespace OMA.R_Erdos11_erdos_11_R1_H1_R2

open Finset

private def smallPrimes (L : ℕ) : Finset ℕ :=
  (range (L.sqrt + 1)).filter fun p => p.Prime ∧ p ≠ 2

private def hits (n L p : ℕ) : Finset ℕ :=
  (range L).filter fun j => p * p ∣ n - 2 ^ (j + 1)

private def largeHits (n L : ℕ) : Finset ℕ :=
  (range L).filter fun j =>
    ∃ p : Fin (n + 1), p.val.Prime ∧ L.sqrt < p.val ∧
      p.val * p.val ∣ n - 2 ^ (j + 1)

/-- A uniform budget for the residue classes of small odd primes. -/
def H1 : Prop :=
  ∀ L : ℕ, 8 ≤ L →
    5 * (∑ p ∈ smallPrimes L, ((L - 1) / orderOf (2 : ZMod (p * p)) + 1)) ≤ 2 * L

/-- A separate budget for exponents hit by at least one large prime square. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 257 ≤ n → ¬ Squarefree (n - 1) →
    let L := Nat.log 2 (n - 1)
    5 * (largeHits n L).card < 3 * L

private theorem card_hits_le {n L p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hfit : 2 ^ L < n) :
    (hits n L p).card ≤ (L - 1) / orderOf (2 : ZMod (p * p)) + 1 := by
  let r := orderOf (2 : ZMod (p * p))
  let : NeZero (p * p) := ⟨Nat.mul_ne_zero hp.ne_zero hp.ne_zero⟩
  have hcop : Nat.Coprime 2 (p * p) := by
    rw [← pow_two]
    exact (Nat.coprime_two_left.mpr (hp.eq_two_or_odd'.resolve_left hp2)).pow_right 2
  have horder : IsOfFinOrder (2 : ZMod (p * p)) := by
    exact ((ZMod.isUnit_iff_coprime 2 (p * p)).mpr hcop).isOfFinOrder
  have hpow {j : ℕ} (hj : j ∈ hits n L p) :
      (2 : ZMod (p * p)) ^ (j + 1) = (n : ZMod (p * p)) := by
    obtain ⟨hj, hd⟩ := mem_filter.mp hj
    have hle := (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp hj)).trans hfit.le
    have hc := (Nat.modEq_iff_dvd' hle).mpr hd
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  change (hits n L p).card ≤ (L - 1) / r + 1
  rw [← card_range ((L - 1) / r + 1)]
  apply card_le_card_of_injOn (fun j : ℕ => j / r)
  · intro j hj
    have hj' := mem_range.mp (mem_filter.mp hj).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro i hi j hj hdiv
    change i / r = j / r at hdiv
    have hmod := horder.pow_eq_pow_iff_modEq.mp ((hpow hi).trans (hpow hj).symm)
    have hrem : i % r = j % r := Nat.ModEq.add_right_cancel' 1 hmod
    calc
      i = i % r + r * (i / r) := (Nat.mod_add_div _ _).symm
      _ = j % r + r * (j / r) := by rw [hrem, hdiv]
      _ = j := Nat.mod_add_div _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem short_case :
    ∀ n : Fin 257, n.val % 2 = 1 → 1 < n.val →
      ∃ e : Fin 8, 2 ^ e.val < n.val ∧ (n.val - 2 ^ e.val).minSqFac = none := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_R1.H1 := by
  intro hsmall hlarge n hn hn1
  by_cases hzero : Squarefree (n - 1)
  · exact ⟨n - 1, 0, hzero, by
      simpa using (Nat.sub_add_cancel (show 1 ≤ n by omega)).symm⟩
  by_cases hshort : n < 257
  · have hnmod : n % 2 = 1 := by
      obtain ⟨a, ha⟩ := hn
      omega
    obtain ⟨e, he, hsf⟩ := short_case ⟨n, hshort⟩ hnmod hn1
    exact ⟨n - 2 ^ e.val, e.val, Nat.squarefree_iff_minSqFac.mpr hsf,
      (Nat.sub_add_cancel he.le).symm⟩
  let L := Nat.log 2 (n - 1)
  have hL : 8 ≤ L := calc
    8 = Nat.log 2 (2 ^ 8) := by decide
    _ ≤ L := Nat.log_mono_right (by omega)
  have hfit : 2 ^ L < n :=
    (Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0)).trans_lt (by omega)
  let small := (smallPrimes L).biUnion (hits n L)
  have hsmallCard : small.card ≤
      ∑ p ∈ smallPrimes L, ((L - 1) / orderOf (2 : ZMod (p * p)) + 1) := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro p hp
    obtain ⟨hpPrime, hpTwo⟩ := (mem_filter.mp hp).2
    exact card_hits_le hpPrime hpTwo hfit
  have hs := hsmall L hL
  have hl : 5 * (largeHits n L).card < 3 * L := hlarge n hn (by omega) hzero
  have hcovered := card_union_le small (largeHits n L)
  have hroom : (small ∪ largeHits n L).card < (range L).card := by
    rw [card_range]
    omega
  obtain ⟨j, hj, havoid⟩ := exists_mem_notMem_of_card_lt_card hroom
  have hjfit : 2 ^ (j + 1) < n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp hj)).trans_lt hfit
  refine ⟨n - 2 ^ (j + 1), j + 1, Nat.squarefree_iff_prime_squarefree.mpr ?_,
    (Nat.sub_add_cancel hjfit.le).symm⟩
  intro p hp hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [pow_succ] at hjfit hd
    obtain ⟨a, ha⟩ := hn
    omega
  by_cases hps : p ≤ L.sqrt
  · exact havoid (mem_union.mpr (Or.inl (mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hps), hp, hp2⟩,
        mem_filter.mpr ⟨hj, hd⟩⟩)))
  · have hpn : p < n + 1 := by
      have hsq := Nat.le_of_dvd (Nat.sub_pos_of_lt hjfit) hd
      have hmul := Nat.le_mul_of_pos_right p hp.pos
      exact Nat.lt_succ_of_le (hmul.trans (hsq.trans (Nat.sub_le _ _)))
    exact havoid (mem_union.mpr (Or.inr (mem_filter.mpr
      ⟨hj, ⟨⟨p, hpn⟩, hp, Nat.lt_of_not_ge hps, hd⟩⟩)))

end OMA.R_Erdos11_erdos_11_R1_H1_R2
