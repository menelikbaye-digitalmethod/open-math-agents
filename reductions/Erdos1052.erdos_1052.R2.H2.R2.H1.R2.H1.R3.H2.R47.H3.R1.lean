import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47
import Mathlib

/-! Reconstructs the odd prime support `S` from the `advance` orbit in `R47.H3`, proves seed-factor
exclusion (`p ∈ S`, `(2^a + 1).factorization p = 1`, `∀ q ∈ S, ¬ p ∣ 1 + q` for primes `p ∣ 2^a + 1`
not dividing `c`), and splits `R47.H3` by the parity of `a` (`Odd a` vs `Even a`) with mod-3 and mod-4
consequences. -/

-- Credit: @joshuadc11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47_H3_R1

open Finset
open scoped BigOperators

private lemma pivot_mem {D x : ℕ} (hpos : 2 < (x.primeFactors.filter fun p => ¬ p ∣ D).sup id) :
    (x.primeFactors.filter fun p => ¬ p ∣ D).sup id ∈ x.primeFactors.filter fun p => ¬ p ∣ D := by
  set T := x.primeFactors.filter fun p => ¬ p ∣ D
  have hne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty] at hpos
    exact absurd hpos (by simp)
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup T hne id
  simpa only [hsup, id_eq] using hm

private lemma orbit_step_mono {D u : ℕ} :
    let pivot (x : ℕ) := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id
    let advance (st : ℕ × ℕ) :=
      let p := pivot st.1
      if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st
    ∀ j : ℕ, (advance^[j] (u, u + 1)).1 ≤ (advance^[j + 1] (u, u + 1)).1 ∧
      (advance^[j + 1] (u, u + 1)).2 ≤ (advance^[j] (u, u + 1)).2 := by
  intro pivot advance j
  rw [Function.iterate_succ_apply']
  dsimp only [advance]
  split_ifs with h
  · exact ⟨Nat.le_add_right _ _, h.2.le⟩
  · exact ⟨le_rfl, le_rfl⟩

private lemma orbit_mono {D u : ℕ} {i j : ℕ} (hij : i ≤ j) :
    let pivot (x : ℕ) := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id
    let advance (st : ℕ × ℕ) :=
      let p := pivot st.1
      if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st
    (advance^[i] (u, u + 1)).1 ≤ (advance^[j] (u, u + 1)).1 ∧
      (advance^[j] (u, u + 1)).2 ≤ (advance^[i] (u, u + 1)).2 := by
  intro pivot advance
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have ih' := ih (by omega)
    have hstep := orbit_step_mono (D := D) (u := u) (i + k)
    change (advance^[i + k] (u, u + 1)).1 ≤ (advance^[i + k + 1] (u, u + 1)).1 ∧
      (advance^[i + k + 1] (u, u + 1)).2 ≤ (advance^[i + k] (u, u + 1)).2 at hstep
    rw [← Nat.add_assoc]
    exact ⟨ih'.1.trans hstep.1, hstep.2.trans ih'.2⟩

private lemma orbit_stagnates {D u j : ℕ} :
    let pivot (x : ℕ) := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id
    let advance (st : ℕ × ℕ) :=
      let p := pivot st.1
      if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st
    ¬ (2 < pivot (advance^[j] (u, u + 1)).1 ∧
        pivot (advance^[j] (u, u + 1)).1 < (advance^[j] (u, u + 1)).2) →
    ∀ k : ℕ, j ≤ k → advance^[k] (u, u + 1) = advance^[j] (u, u + 1) := by
  intro pivot advance hnot k hjk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega)]
    dsimp only [advance]
    rw [if_neg hnot]

lemma orbit_to_support {c a : ℕ} (_hc : Odd c) (_ha : 5 ≤ a) :
    let pivot (D x : ℕ) := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id
    let advance (D : ℕ) (st : ℕ × ℕ) :=
      let p := pivot D st.1
      if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    let D := 2 * b
    let orbit := fun j : ℕ => ((advance D)^[j] (u, u + 1)).1
    orbit 3 < D → orbit (D.factorization 2 - u.factorization 2) = D →
    u.factorization 2 + 4 ≤ D.factorization 2 ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ D) ∧
      u * ∏ p ∈ S, (1 + p) = D * ∏ p ∈ S, p := by
  classical
  intro pivot advance b u D orbit hlt heq
  let st := fun j : ℕ => (advance D)^[j] (u, u + 1)
  let P := fun j : ℕ => pivot D (st j).1
  let K := D.factorization 2 - u.factorization 2
  have hKD : orbit K = D := heq
  have hKlt : 3 < K := by
    by_contra! hle
    have hmono := (orbit_mono (D := D) (u := u) hle).1
    change orbit K ≤ orbit 3 at hmono
    omega
  have hcap : u.factorization 2 + 4 ≤ D.factorization 2 := by omega
  have hex : ∃ j : ℕ, orbit j = D := ⟨K, heq⟩
  let m := Nat.find hex
  have hm_eq : orbit m = D := Nat.find_spec hex
  have hm_min : ∀ j < m, orbit j ≠ D := fun j hj => Nat.find_min hex hj
  have hm3 : 3 < m := by
    by_contra! hle
    have hmono := (orbit_mono (D := D) (u := u) hle).1
    change orbit m ≤ orbit 3 at hmono
    omega
  have hlt_m : ∀ j < m, orbit j < D := by
    intro j hj
    have hle : orbit j ≤ orbit m := (orbit_mono (D := D) (u := u) hj.le).1
    have hne := hm_min j hj
    omega
  have hact : ∀ j < m, 2 < P j ∧ P j < (st j).2 := by
    intro j hj
    by_contra hnot
    have hstag := orbit_stagnates (D := D) (u := u) (j := j) hnot m hj.le
    have h1 : orbit m = orbit j := congrArg Prod.fst hstag
    have := hlt_m j hj
    omega
  have hstep_snd : ∀ j < m, (st (j + 1)).2 = P j := by
    intro j hj
    dsimp only [st]
    rw [Function.iterate_succ_apply']
    dsimp only [advance]
    rw [if_pos (hact j hj)]
  have hstrict : ∀ i j, i < j → j < m → P j < P i := by
    intro i j hij hjm
    have hmono := (orbit_mono (D := D) (u := u) (show i + 1 ≤ j by omega)).2
    change (st j).2 ≤ (st (i + 1)).2 at hmono
    rw [hstep_snd i (hij.trans hjm)] at hmono
    exact lt_of_lt_of_le (hact j hjm).2 hmono
  have hinj : Set.InjOn P (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hstrict i j h hj).ne'
    · rfl
    · exact absurd hij.symm (hstrict j i h hi).ne'
  let S := (Finset.range m).image P
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hspec : ∀ j < m, (P j).Prime ∧ ¬ P j ∣ D ∧ P j ∣ orbit j ∧ 3 ≤ P j ∧ P j ≤ u := by
    intro j hj
    have ha := hact j hj
    have hmem := pivot_mem (D := D) (x := (st j).1) ha.1
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hmem
    have hsnd : (st j).2 ≤ (st 0).2 := (orbit_mono (D := D) (u := u) (Nat.zero_le j)).2
    have hsnd0 : (st 0).2 = u + 1 := rfl
    refine ⟨hmem.1.1, hmem.2, hmem.1.2.1, by omega, by omega⟩
  have hsub : S ⊆ Finset.Icc 3 u := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_range] at hj
    have hs := hspec j hj
    exact Finset.mem_Icc.mpr ⟨hs.2.2.2.1, hs.2.2.2.2⟩
  have hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ D := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_range] at hj
    have hs := hspec j hj
    exact ⟨hs.1, hs.2.1⟩
  have hinv : ∀ k ≤ m,
      u * ∏ p ∈ (Finset.range k).image P, (1 + p) =
      orbit k * ∏ p ∈ (Finset.range k).image P, p := by
    intro k hk
    induction k with
    | zero => simp [orbit]
    | succ k ih =>
      have hk' : k < m := by omega
      have ih' := ih hk'.le
      have hnotmem : P k ∉ (Finset.range k).image P := by
        intro hmem
        obtain ⟨i, hi, hei⟩ := Finset.mem_image.mp hmem
        rw [Finset.mem_range] at hi
        exact absurd hei (hstrict i k hi hk').ne'
      rw [Finset.range_add_one, Finset.image_insert, Finset.prod_insert hnotmem,
        Finset.prod_insert hnotmem]
      have hstep : orbit (k + 1) * P k = orbit k * (1 + P k) := by
        have hst1 : orbit (k + 1) = orbit k + orbit k / P k := by
          dsimp only [orbit, st]
          rw [Function.iterate_succ_apply']
          dsimp only [advance]
          rw [if_pos (hact k hk')]
        have hdvd := (hspec k hk').2.2.1
        rw [hst1, Nat.add_mul, Nat.div_mul_cancel hdvd]
        ring
      calc u * ((1 + P k) * ∏ p ∈ (Finset.range k).image P, (1 + p))
          = (1 + P k) * (u * ∏ p ∈ (Finset.range k).image P, (1 + p)) := by ring
        _ = (1 + P k) * (orbit k * ∏ p ∈ (Finset.range k).image P, p) := by rw [ih']
        _ = (orbit k * (1 + P k)) * ∏ p ∈ (Finset.range k).image P, p := by ring
        _ = (orbit (k + 1) * P k) * ∏ p ∈ (Finset.range k).image P, p := by rw [← hstep]
        _ = orbit (k + 1) * (P k * ∏ p ∈ (Finset.range k).image P, p) := by ring
  have hbal := hinv m le_rfl
  rw [hm_eq] at hbal
  exact ⟨hcap, S, by omega, hsub, hS, hbal⟩

lemma seed_exclusion {a c : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 * (2 ^ a * c))
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      ∏ p ∈ S, (1 + p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    ∀ p ∈ (2 ^ a + 1).primeFactors, ¬ p ∣ c →
      p ∈ S ∧ (2 ^ a + 1).factorization p = 1 ∧ ∀ q ∈ S, ¬ p ∣ 1 + q := by
  have hsd := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega : 0 < a) hc S hbal
  have hS_ne_zero : ∏ q ∈ S, q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).1.ne_zero
  have hc_ne_zero : c ≠ 0 := hc.pos.ne'
  have hord_ne_zero : ∏ q ∈ S, ordCompl[2] (1 + q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne'
  have h2a_ne_zero : 2 ^ a + 1 ≠ 0 := by positivity
  intro p hpm hpc
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hpd : p ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors hpm
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp (by simpa [add_comm] using hpd)
    omega
  have hp_mul : p ∣ c * ∏ q ∈ S, q := hpd.trans ((dvd_mul_right _ _).trans hsd)
  have hp_prod : p ∣ ∏ q ∈ S, q := (hpp.dvd_mul.mp hp_mul).resolve_left hpc
  obtain ⟨q0, hq0S, hpq0⟩ := (hpp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hp_prod
  have hpS : p ∈ S := by
    have heq : q0 = p := ((hS q0 hq0S).1.dvd_iff_eq hpp.ne_one).mp hpq0
    rwa [← heq]
  have hcfac : c.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpc
  have hSfac : (∏ q ∈ S, q).factorization p = 1 := by
    rw [Nat.factorization_prod (fun q hq => (hS q hq).1.ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun q hq => by
      rw [(hS q hq).1.factorization, Finsupp.single_apply])]
    simp [hpS]
  have hle : ((2 ^ a + 1) * ∏ q ∈ S, ordCompl[2] (1 + q)).factorization p ≤
      (c * ∏ q ∈ S, q).factorization p :=
    Nat.factorization_le_iff_dvd (mul_ne_zero h2a_ne_zero hord_ne_zero)
      (mul_ne_zero hc_ne_zero hS_ne_zero) |>.mpr hsd p
  rw [Nat.factorization_mul h2a_ne_zero hord_ne_zero,
      Nat.factorization_mul hc_ne_zero hS_ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, hcfac, hSfac, zero_add] at hle
  have hpos : 1 ≤ (2 ^ a + 1).factorization p :=
    hpp.factorization_pos_of_dvd h2a_ne_zero hpd
  have hfac1 : (2 ^ a + 1).factorization p = 1 := by omega
  have hprod0 : (∏ q ∈ S, ordCompl[2] (1 + q)).factorization p = 0 := by omega
  rw [Nat.factorization_prod (fun q _ => (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne'),
      Finsupp.finsetSum_apply, Finset.sum_eq_zero_iff] at hprod0
  refine ⟨hpS, hfac1, fun q hq hdvd => ?_⟩
  have hq0 : (ordCompl[2] (1 + q)).factorization p = 0 := hprod0 q hq
  have hcop : Nat.Coprime p (2 ^ (1 + q).factorization 2) :=
    ((Nat.coprime_primes hpp Nat.prime_two).mpr hp2).pow_right _
  have hmul_eq : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hpd_ord : p ∣ ordCompl[2] (1 + q) := by
    rw [← hmul_eq] at hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd
  have hpos_ord := hpp.factorization_pos_of_dvd (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne' hpd_ord
  omega

private lemma two_pow_two_mul_mod3 (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

lemma odd_a_conseq {a c : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 5 ≤ a) (ha_odd : Odd a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 * (2 ^ a * c))
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      ∏ p ∈ S, (1 + p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    3 ∣ 2 ^ a + 1 ∧
    (¬ 3 ∣ c → 3 ∈ S ∧ ¬ 3 ∣ a ∧ ∀ q ∈ S \ {3}, q % 3 = 1) := by
  have h3d : 3 ∣ 2 ^ a + 1 := by
    obtain ⟨k, rfl⟩ := ha_odd
    have hpow : 2 ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_add, pow_one, Nat.mul_mod, two_pow_two_mul_mod3 k]
    exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hpow])
  refine ⟨h3d, fun h3c => ?_⟩
  have h3m : 3 ∈ (2 ^ a + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, by positivity⟩
  obtain ⟨h3S, h3fac, hno3⟩ := seed_exclusion hc ha hS hbal 3 h3m h3c
  have h3na : ¬ 3 ∣ a := by
    rintro ⟨m, rfl⟩
    have hm : Odd m := (Nat.odd_mul.mp ha_odd).2
    have h9 : 9 ∣ 2 ^ (3 * m) + 1 := by
      have hd := hm.nat_add_dvd_pow_add_pow (2 ^ 3) 1
      rw [one_pow, ← pow_mul] at hd
      simpa using hd
    have h3sq : 3 ^ 2 ∣ 2 ^ (3 * m) + 1 := by norm_num; exact h9
    have hge2 : 2 ≤ (2 ^ (3 * m) + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp h3sq
    omega
  refine ⟨h3S, h3na, fun q hq => ?_⟩
  obtain ⟨hqS, hq3⟩ := Finset.mem_sdiff.mp hq
  rw [Finset.mem_singleton] at hq3
  have hqp : q.Prime := (hS q hqS).1
  have hq3_ne0 : q % 3 ≠ 0 := fun h =>
    hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hq_n3 := hno3 q hqS
  omega

lemma even_a_conseq {a : ℕ} (ha : 5 ≤ a) (ha_even : Even a) :
    ¬ 3 ∣ 2 ^ a + 1 ∧ (a % 4 = 2 → 5 ∣ 2 ^ a + 1) ∧
    ∀ p ∈ (2 ^ a + 1).primeFactors, p % 4 = 1 := by
  obtain ⟨k, hk⟩ := ha_even
  have ha_eq : a = 2 * k := by omega
  have hn3 : ¬ 3 ∣ 2 ^ a + 1 := by
    have : 2 ^ a % 3 = 1 := by rw [ha_eq]; exact two_pow_two_mul_mod3 k
    omega
  have h5 : a % 4 = 2 → 5 ∣ 2 ^ a + 1 := fun h => by
    obtain ⟨m, hm⟩ : ∃ m, a = 2 * (2 * m + 1) := ⟨a / 4, by omega⟩
    have hd := (show Odd (2 * m + 1) from ⟨m, rfl⟩).nat_add_dvd_pow_add_pow (2 ^ 2) 1
    rw [one_pow, ← pow_mul, ← hm] at hd
    simpa using hd
  refine ⟨hn3, h5, fun p hpm => ?_⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hpd : p ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors hpm
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp (by simpa [add_comm] using hpd)
    omega
  have hpodd := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
  let : Fact p.Prime := ⟨hpp⟩
  have hz : ((2 ^ (2 * k) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (ha_eq ▸ hpd)
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod p) :=
    ⟨(2 : ZMod p) ^ k, by rw [← sq, ← pow_mul, mul_comm k 2]; linear_combination -hz⟩
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  omega

def H1 : Prop :=
  let pivot (D x : ℕ) := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id
  let advance (D : ℕ) (st : ℕ × ℕ) :=
    let p := pivot D st.1
    if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let D := 2 * b
      let orbit := fun j : ℕ => ((advance D)^[j] (u, u + 1)).1
      5 ≤ a → Odd a → orbit 3 < D → orbit (D.factorization 2 - u.factorization 2) = D →
      u.factorization 2 + 4 ≤ D.factorization 2 → 3 ∣ 2 ^ a + 1 →
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ D) →
      u * ∏ p ∈ S, (1 + p) = D * ∏ p ∈ S, p →
      (∀ p ∈ (2 ^ a + 1).primeFactors, ¬ p ∣ c →
        p ∈ S ∧ (2 ^ a + 1).factorization p = 1 ∧ ∀ q ∈ S, ¬ p ∣ 1 + q) →
      (¬ 3 ∣ c → 3 ∈ S ∧ ¬ 3 ∣ a ∧ ∀ q ∈ S \ {3}, q % 3 = 1) →
      ((2 ^ a + 1).primeFactors.filter (fun p => B < p)).card ≤ 1

def H2 : Prop :=
  let pivot (D x : ℕ) := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id
  let advance (D : ℕ) (st : ℕ × ℕ) :=
    let p := pivot D st.1
    if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let D := 2 * b
      let orbit := fun j : ℕ => ((advance D)^[j] (u, u + 1)).1
      5 ≤ a → Even a → orbit 3 < D → orbit (D.factorization 2 - u.factorization 2) = D →
      u.factorization 2 + 4 ≤ D.factorization 2 → ¬ 3 ∣ 2 ^ a + 1 →
      (a % 4 = 2 → 5 ∣ 2 ^ a + 1) →
      (∀ p ∈ (2 ^ a + 1).primeFactors, p % 4 = 1) →
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ D) →
      u * ∏ p ∈ S, (1 + p) = D * ∏ p ∈ S, p →
      (∀ p ∈ (2 ^ a + 1).primeFactors, ¬ p ∣ c →
        p ∈ S ∧ (2 ^ a + 1).factorization p = 1 ∧ ∀ q ∈ S, ¬ p ∣ 1 + q) →
      ((2 ^ a + 1).primeFactors.filter (fun p => B < p)).card ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H3 := by
  intro hOdd hEven c hc hcpow
  obtain ⟨B1, hB1⟩ := hOdd c hc hcpow
  obtain ⟨B2, hB2⟩ := hEven c hc hcpow
  refine ⟨max B1 B2, fun a ha horb3 horbK => ?_⟩
  obtain ⟨hcap, S, hcard, hsub, hS, hbal⟩ := orbit_to_support hc ha horb3 horbK
  have hseed := seed_exclusion hc ha hS hbal
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · obtain ⟨hn3, h5, hmod4⟩ := even_a_conseq ha ha_even
    calc ((2 ^ a + 1).primeFactors.filter (fun p => max B1 B2 < p)).card
        ≤ ((2 ^ a + 1).primeFactors.filter (fun p => B2 < p)).card := by
          refine Finset.card_le_card (fun p hp => ?_)
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, lt_of_le_of_lt (le_max_right B1 B2) hp.2⟩
      _ ≤ 1 := hB2 a ha ha_even horb3 horbK hcap hn3 h5 hmod4 S hcard hsub hS hbal hseed
  · obtain ⟨h3d, h3n⟩ := odd_a_conseq hc ha ha_odd hS hbal
    calc ((2 ^ a + 1).primeFactors.filter (fun p => max B1 B2 < p)).card
        ≤ ((2 ^ a + 1).primeFactors.filter (fun p => B1 < p)).card := by
          refine Finset.card_le_card (fun p hp => ?_)
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, lt_of_le_of_lt (le_max_left B1 B2) hp.2⟩
      _ ≤ 1 := hB1 a ha ha_odd horb3 horbK hcap h3d S hcard hsub hS hbal hseed h3n

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47_H3_R1
