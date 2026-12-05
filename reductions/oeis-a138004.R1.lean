import OMAStatements.S_oeis_a138004
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Structural and order-of-2 reduction of OEIS A138004

We reduce `OMA.S_oeis_a138004.main` ("every odd `k` for which all nontrivial cycles
of the binary Ducci map on `Fin k → ZMod 2` have the same length is prime") to an
exact conjunction `H1 ∧ H2` of two strictly constrained minimal composite families:

- `H1`: no odd Wieferich prime `p` with **odd** multiplicative order `r = ord_2(p)`
  (satisfying `p^2 ∣ 2^r - 1` and `p^2 ∣ 2^(p - 1) - 1`) has uniform nontrivial
  Ducci cycle length at width `p^2`.
- `H2`: no pair of distinct odd primes `p < q` sharing the same **odd** multiplicative
  order `r = ord_2(p) = ord_2(q)` (and the same uniform cycle length `m ∣ 2^r - 1`)
  has uniform nontrivial Ducci cycle length `m` at width `p * q`.

Unconditionally proved here (directly on `Fin k → ZMod 2`, bypassing polynomial CRT):
1. `k ≠ 1` (`nontrivialCycleLengths 1 = ∅`).
2. Exact characterization of periodic points for odd `k`:
   `x ∈ Function.periodicPts ducci ↔ ∑ i : Fin k, x i = 0`.
3. Freshman's dream for the Ducci operator:
   `ducci^[2 ^ r] x i = x i + x ((finRotate k)^[2 ^ r] i)`.
4. Periodic-lift divisor embedding: for `a ∣ k` with `1 < a`,
   `nontrivialCycleLengths a ⊆ nontrivialCycleLengths k`, so uniformity at `k`
   forces uniformity with the exact same cycle length `m` at every divisor `a > 1`.
5. Exact order-of-2 rigidity: for odd `k` with `nontrivialCycleLengths k = {m}`,
   `k ∣ 2 ^ r - 1 ↔ m ∣ 2 ^ r - 1` for all `r : ℕ`, so every divisor `d ∣ k` with
   `d > 1` shares the exact same multiplicative order `r = ord_2(d) = ord_2(k) = ord_2(m)`.
6. Unconditional elimination of all composite `k` with **even** `r = ord_2(k)`:
   when `r = 2 * t`, every prime `p ∣ k` divides `2 ^ t + 1`, forcing `k ∣ 2 ^ t + 1`,
   which implies `ducci^[2 ^ t - 1] x = x ∘ (finRotate k)^[k - 1]` on all periodic
   points; comparing an `a`-periodic lift with `e_0 + e_1` yields a contradiction.
   This rules out all composite widths built from primes with even `ord_2(p)`
   (including all Artin primitive-root primes and the Wieferich prime `p = 1093`).

Credit: Prior algebraic discussion of `ord_2(p) = ord_2(k)` and Wieferich squares
appeared in note #439222 by `@bepolabs`; here we give a self-contained elementary
proof without polynomial CRT and add the unconditional elimination of even `ord_2(k)`.
-/

namespace OMA.R_oeis_a138004_R1

open Finset OMA.S_oeis_a138004

/-! ### Part 1: Elementary `ZMod 2` and `finRotate` helpers -/

lemma zmod2_add_self (c : ZMod 2) : c + c = 0 := by
  fin_cases c <;> decide

lemma zmod2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  revert a b
  decide

lemma zmod2_odd_cast {k : ℕ} (hk : Odd k) : (k : ZMod 2) = 1 := by
  rcases hk with ⟨m, rfl⟩
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]

lemma finRotate_val {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (finRotate k i).val = (i.val + 1) % k := by
  cases k with
  | zero => omega
  | succ n =>
    rw [finRotate_apply, Fin.val_add_one]
    split_ifs with h
    · rw [h, Fin.val_last, Nat.mod_self]
    · have hne : i.val ≠ n := fun hval => h (Fin.ext hval)
      have hlt : i.val + 1 < n + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt]

lemma finRotate_iterate_val {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k) :
    ((finRotate k)^[t] i).val = (i.val + t) % k := by
  induction t with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', finRotate_val hk, ih, Nat.mod_add_mod, add_assoc]

lemma finRotate_iterate_self {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (finRotate k)^[k] i = i := by
  apply Fin.ext
  rw [finRotate_iterate_val hk, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma finRotate_iterate_eq_of_modEq {k a b : ℕ} (hk : 0 < k) (h : a % k = b % k) (i : Fin k) :
    (finRotate k)^[a] i = (finRotate k)^[b] i := by
  apply Fin.ext
  rw [finRotate_iterate_val hk, finRotate_iterate_val hk, Nat.add_mod, h, ← Nat.add_mod]

/-! ### Part 2: Linear algebra and periodic points of `ducci` for odd `k` -/

lemma ducci_zero {k : ℕ} : ducci (0 : Fin k → ZMod 2) = 0 := by
  ext i
  simp [ducci]

lemma ducci_iterate_zero {k : ℕ} (n : ℕ) : ducci^[n] (0 : Fin k → ZMod 2) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, ducci_zero]

lemma sum_ducci {k : ℕ} (x : Fin k → ZMod 2) :
    ∑ i : Fin k, ducci x i = 0 := by
  calc
    ∑ i : Fin k, ducci x i
        = ∑ i : Fin k, x i + ∑ i : Fin k, x (finRotate k i) := by
            simp only [ducci]
            exact Finset.sum_add_distrib
    _ = ∑ i : Fin k, x i + ∑ i : Fin k, x i := by
            congr 1
            exact Equiv.sum_comp (finRotate k) x
    _ = 0 := zmod2_add_self _

lemma sum_ducci_iterate_eq_zero {k : ℕ} {x : Fin k → ZMod 2}
    (hx : ∑ i : Fin k, x i = 0) (n : ℕ) :
    ∑ i : Fin k, ducci^[n] x i = 0 := by
  cases n with
  | zero => simpa using hx
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact sum_ducci _

lemma sum_eq_zero_of_mem_periodicPts {k : ℕ} {x : Fin k → ZMod 2}
    (hx : x ∈ Function.periodicPts ducci) :
    ∑ i : Fin k, x i = 0 := by
  rcases hx with ⟨p, hp, hpx⟩
  cases p with
  | zero => omega
  | succ q =>
    rw [← hpx, Function.iterate_succ_apply']
    exact sum_ducci _

lemma ducci_inj_of_zero_sum {k : ℕ} (hk : Odd k) {x y : Fin k → ZMod 2}
    (hx : ∑ i : Fin k, x i = 0) (hy : ∑ i : Fin k, y i = 0)
    (hxy : ducci x = ducci y) : x = y := by
  have hkpos : 0 < k := by
    rcases hk with ⟨m, rfl⟩
    omega
  have hstep : ∀ i : Fin k, (x + y) (finRotate k i) = (x + y) i := by
    intro i
    have hi : x i + x (finRotate k i) = y i + y (finRotate k i) := congrFun hxy i
    simp only [Pi.add_apply]
    have h1 : x i + y i + (x (finRotate k i) + y (finRotate k i)) = 0 := by
      calc
        x i + y i + (x (finRotate k i) + y (finRotate k i))
            = (x i + x (finRotate k i)) + (y i + y (finRotate k i)) := by ring
        _ = (y i + y (finRotate k i)) + (y i + y (finRotate k i)) := by rw [hi]
        _ = 0 := zmod2_add_self _
    exact (zmod2_eq_iff_add_eq_zero _ _).mpr (by rw [add_comm]; exact h1)
  have hiter : ∀ t : ℕ, (x + y) ((finRotate k)^[t] ⟨0, hkpos⟩) = (x + y) ⟨0, hkpos⟩ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', hstep, ih]
  have hconst : ∀ i : Fin k, (x + y) i = (x + y) ⟨0, hkpos⟩ := by
    intro i
    have hi : (finRotate k)^[i.val] ⟨0, hkpos⟩ = i := by
      apply Fin.ext
      rw [finRotate_iterate_val hkpos]
      simpa using Nat.mod_eq_of_lt i.isLt
    rw [← hi, hiter]
  have hsum : ∑ i : Fin k, (x + y) i = 0 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hx, hy, add_zero]
  have hc : (x + y) ⟨0, hkpos⟩ = 0 := by
    have h1 : ∑ i : Fin k, (x + y) i = (k : ZMod 2) * (x + y) ⟨0, hkpos⟩ := by
      calc
        ∑ i : Fin k, (x + y) i
            = ∑ _i : Fin k, (x + y) ⟨0, hkpos⟩ := Finset.sum_congr rfl (fun i _ => hconst i)
        _ = (Finset.univ : Finset (Fin k)).card • (x + y) ⟨0, hkpos⟩ := Finset.sum_const _
        _ = (k : ZMod 2) * (x + y) ⟨0, hkpos⟩ := by
            rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1, zmod2_odd_cast hk, one_mul] at hsum
    exact hsum
  ext i
  have hi : x i + y i = 0 := by
    simpa [Pi.add_apply, hc] using hconst i
  exact (zmod2_eq_iff_add_eq_zero _ _).mpr hi

lemma mem_periodicPts_of_sum_eq_zero {k : ℕ} (hk : Odd k) {x : Fin k → ZMod 2}
    (hx : ∑ i : Fin k, x i = 0) :
    x ∈ Function.periodicPts ducci := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => ducci^[n] x)
  have hcancel : ∀ p d : ℕ, ducci^[p] x = ducci^[p + d] x → ducci^[d] x = x := by
    intro p d hpd
    induction p with
    | zero => simpa using hpd.symm
    | succ p ih =>
      apply ih
      have h1 : ducci (ducci^[p] x) = ducci (ducci^[p + d] x) := by
        simpa [Nat.succ_add, Function.iterate_succ_apply'] using hpd
      exact ducci_inj_of_zero_sum hk
        (sum_ducci_iterate_eq_zero hx p)
        (sum_ducci_iterate_eq_zero hx (p + d))
        h1
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨b - a, by omega, hcancel a (b - a) ?_⟩
    rwa [Nat.add_sub_cancel' (le_of_lt hlt)]
  · refine ⟨a - b, by omega, hcancel b (a - b) ?_⟩
    rw [Nat.add_sub_cancel' (le_of_lt hgt)]
    exact heq.symm

lemma mem_periodicPts_iff {k : ℕ} (hk : Odd k) (x : Fin k → ZMod 2) :
    x ∈ Function.periodicPts ducci ↔ ∑ i : Fin k, x i = 0 :=
  ⟨sum_eq_zero_of_mem_periodicPts, mem_periodicPts_of_sum_eq_zero hk⟩

lemma ducci_inj_on_periodicPts {k : ℕ} (hk : Odd k) {x y : Fin k → ZMod 2}
    (hx : x ∈ Function.periodicPts ducci) (hy : y ∈ Function.periodicPts ducci)
    (hxy : ducci x = ducci y) : x = y :=
  ducci_inj_of_zero_sum hk (sum_eq_zero_of_mem_periodicPts hx)
    (sum_eq_zero_of_mem_periodicPts hy) hxy

/-! ### Part 3: Freshman's dream for `ducci^[2 ^ r]` and eliminating `k = 1` -/

lemma ducci_iterate_pow_two {k : ℕ} (r : ℕ) (x : Fin k → ZMod 2) (i : Fin k) :
    ducci^[2 ^ r] x i = x i + x ((finRotate k)^[2 ^ r] i) := by
  induction r generalizing x i with
  | zero =>
    simp [ducci]
  | succ r ih =>
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    rw [hpow, Function.iterate_add_apply, ih, ih, ih]
    rw [← Function.iterate_add_apply (finRotate k) (2 ^ r) (2 ^ r) i]
    have hcancel : x ((finRotate k)^[2 ^ r] i) + x ((finRotate k)^[2 ^ r] i) = 0 :=
      zmod2_add_self _
    calc
      x i + x ((finRotate k)^[2 ^ r] i) +
          (x ((finRotate k)^[2 ^ r] i) + x ((finRotate k)^[2 ^ r + 2 ^ r] i))
          = x i + (x ((finRotate k)^[2 ^ r] i) + x ((finRotate k)^[2 ^ r] i)) +
              x ((finRotate k)^[2 ^ r + 2 ^ r] i) := by ring
      _ = x i + x ((finRotate k)^[2 ^ r + 2 ^ r] i) := by rw [hcancel, add_zero]

lemma nontrivialCycleLengths_one : nontrivialCycleLengths 1 = ∅ := by
  ext m
  simp only [nontrivialCycleLengths, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, hx0, hper, _⟩
  apply hx0
  have hsum := sum_eq_zero_of_mem_periodicPts hper
  ext i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  simpa using hsum

lemma three_le_of_uniform {k m : ℕ} (hk : Odd k)
    (hunif : nontrivialCycleLengths k = {m}) : 3 ≤ k := by
  rcases hk with ⟨t, rfl⟩
  by_contra hlt
  have ht : t = 0 := by omega
  subst ht
  simp only [mul_zero, zero_add] at hunif
  rw [nontrivialCycleLengths_one] at hunif
  have hmem : m ∈ (∅ : Set ℕ) := by
    rw [hunif]
    exact Set.mem_singleton m
  exact hmem

lemma exists_nontrivial_periodic {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) :
    ∃ x : Fin k → ZMod 2, x ≠ 0 ∧ x ∈ Function.periodicPts ducci := by
  let x : Fin k → ZMod 2 := fun i => if i.val = 0 ∨ i.val = 1 then 1 else 0
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    have h0 : x ⟨0, by omega⟩ = 0 := congrFun hx0 ⟨0, by omega⟩
    simp [x] at h0
  · rw [mem_periodicPts_iff hk]
    have hpair : ∑ i : Fin k, x i =
        x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair]
        intro h
        have := congrArg Fin.val h
        norm_num at this
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
        have h1 : i.val ≠ 1 := fun h => hi.2 (Fin.ext h)
        simp [x, h0, h1]
    rw [hpair]
    simp only [x, true_or, or_true, ↓reduceIte]
    exact zmod2_add_self 1

lemma minimalPeriod_eq_of_uniform {k m : ℕ}
    (hunif : nontrivialCycleLengths k = {m}) {x : Fin k → ZMod 2}
    (hx0 : x ≠ 0) (hx : x ∈ Function.periodicPts ducci) :
    Function.minimalPeriod ducci x = m := by
  have hmem : Function.minimalPeriod ducci x ∈ nontrivialCycleLengths k :=
    ⟨x, hx0, hx, rfl⟩
  rw [hunif] at hmem
  exact Set.mem_singleton_iff.mp hmem

lemma ducci_iterate_uniform_eq {k m : ℕ}
    (hunif : nontrivialCycleLengths k = {m}) {x : Fin k → ZMod 2}
    (hx : x ∈ Function.periodicPts ducci) :
    ducci^[m] x = x := by
  by_cases hx0 : x = 0
  · subst hx0
    exact ducci_iterate_zero m
  · have hm : Function.minimalPeriod ducci x = m :=
      minimalPeriod_eq_of_uniform hunif hx0 hx
    rw [← hm]
    exact Function.isPeriodicPt_minimalPeriod ducci x

/-! ### Part 4: Periodic-lift divisor embedding -/

lemma nontrivialCycleLengths_subset_of_dvd {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (hdvd : a ∣ k) :
    nontrivialCycleLengths a ⊆ nontrivialCycleLengths k := by
  intro m hm
  rcases hm with ⟨x, hx0, hper, hmin⟩
  let lift : (Fin a → ZMod 2) → (Fin k → ZMod 2) :=
    fun y i => y ⟨i.val % a, Nat.mod_lt _ ha⟩
  have hlift_comm : ∀ y : Fin a → ZMod 2, ducci (lift y) = lift (ducci y) := by
    intro y
    ext i
    simp only [ducci, lift]
    congr 2
    apply Fin.ext
    dsimp only
    rw [finRotate_val hk, finRotate_val ha]
    dsimp only
    rw [Nat.mod_mod_of_dvd _ hdvd, ← Nat.mod_add_mod]
  have hlift_iter : ∀ n : ℕ, ducci^[n] (lift x) = lift (ducci^[n] x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hlift_comm, Function.iterate_succ_apply']
  have hlift_inj : Function.Injective lift := by
    intro y z hyz
    ext j
    have hj : j.val < k := lt_of_lt_of_le j.isLt (Nat.le_of_dvd hk hdvd)
    have h := congrFun hyz ⟨j.val, hj⟩
    simpa [lift, Nat.mod_eq_of_lt j.isLt] using h
  refine ⟨lift x, ?_, ?_, ?_⟩
  · intro h0
    apply hx0
    apply hlift_inj
    ext i
    exact congrFun h0 i
  · rcases hper with ⟨p, hp, hpx⟩
    refine ⟨p, hp, ?_⟩
    change ducci^[p] (lift x) = lift x
    rw [hlift_iter, hpx]
  · rw [← hmin]
    have hper_iff : ∀ n : ℕ, Function.IsPeriodicPt ducci n (lift x) ↔
        Function.IsPeriodicPt ducci n x := by
      intro n
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hlift_iter]
      exact hlift_inj.eq_iff
    have h1 : Function.minimalPeriod ducci (lift x) ∣ Function.minimalPeriod ducci x :=
      Function.IsPeriodicPt.minimalPeriod_dvd
        ((hper_iff _).mpr (Function.isPeriodicPt_minimalPeriod ducci x))
    have h2 : Function.minimalPeriod ducci x ∣ Function.minimalPeriod ducci (lift x) :=
      Function.IsPeriodicPt.minimalPeriod_dvd
        ((hper_iff _).mp (Function.isPeriodicPt_minimalPeriod ducci (lift x)))
    exact Nat.dvd_antisymm h1 h2

lemma uniform_of_dvd {a k m : ℕ} (hk : Odd k) (ha1 : 1 < a) (hdvd : a ∣ k)
    (hunif : nontrivialCycleLengths k = {m}) :
    nontrivialCycleLengths a = {m} := by
  have hkpos : 0 < k := by
    rcases hk with ⟨t, rfl⟩
    omega
  have ha_odd : Odd a := Odd.of_dvd_nat hk hdvd
  have ha3 : 3 ≤ a := by
    rcases ha_odd with ⟨t, rfl⟩
    omega
  have hsub : nontrivialCycleLengths a ⊆ {m} := by
    rw [← hunif]
    exact nontrivialCycleLengths_subset_of_dvd (by omega) hkpos hdvd
  obtain ⟨x, hx0, hx⟩ := exists_nontrivial_periodic ha_odd ha3
  have hne : (nontrivialCycleLengths a).Nonempty :=
    ⟨Function.minimalPeriod ducci x, x, hx0, hx, rfl⟩
  ext n
  constructor
  · intro hn
    exact hsub hn
  · intro hn
    rw [Set.mem_singleton_iff] at hn
    rcases hne with ⟨n', hn'⟩
    have heq : n' = m := Set.mem_singleton_iff.mp (hsub hn')
    rw [hn, ← heq]
    exact hn'

/-! ### Part 5: Exact order-of-2 rigidity (`k ∣ 2^r - 1 ↔ m ∣ 2^r - 1`) -/

lemma pow_two_sub_one_dvd_iff_modEq {n r : ℕ} :
    n ∣ 2 ^ r - 1 ↔ 2 ^ r ≡ 1 [MOD n] := by
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_two_pow : 1 ≤ 2 ^ r)]

lemma pow_two_sub_one_dvd_iff {k m r : ℕ} (hk : Odd k)
    (hunif : nontrivialCycleLengths k = {m}) :
    k ∣ 2 ^ r - 1 ↔ m ∣ 2 ^ r - 1 := by
  have hk3 := three_le_of_uniform hk hunif
  have hkpos : 0 < k := by omega
  have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  constructor
  · intro hkdvd
    have hmod : 2 ^ r % k = 1 % k := pow_two_sub_one_dvd_iff_modEq.mp hkdvd
    obtain ⟨x, hx0, hx⟩ := exists_nontrivial_periodic hk hk3
    have hducci_pow : ducci^[2 ^ r] x = ducci x := by
      ext i
      rw [ducci_iterate_pow_two, finRotate_iterate_eq_of_modEq hkpos hmod]
      rfl
    have hstep : ducci (ducci^[2 ^ r - 1] x) = ducci x := by
      rw [← Function.iterate_succ_apply' ducci (2 ^ r - 1) x,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hpow_pos, hducci_pow]
    have hper_prev : ducci^[2 ^ r - 1] x ∈ Function.periodicPts ducci := by
      rw [mem_periodicPts_iff hk]
      exact sum_ducci_iterate_eq_zero (sum_eq_zero_of_mem_periodicPts hx) _
    have hfix : ducci^[2 ^ r - 1] x = x :=
      ducci_inj_on_periodicPts hk hper_prev hx hstep
    have hm := minimalPeriod_eq_of_uniform hunif hx0 hx
    rw [← hm]
    exact Function.IsPeriodicPt.minimalPeriod_dvd hfix
  · intro hmdvd
    have hrot : (finRotate k)^[2 ^ r] ⟨0, hkpos⟩ = (finRotate k) ⟨0, hkpos⟩ := by
      by_contra hne
      set a : Fin k := (finRotate k)^[2 ^ r] ⟨0, hkpos⟩
      set b : Fin k := (finRotate k) ⟨0, hkpos⟩
      have hex_c : ∃ c : Fin k, c ≠ a ∧ c ≠ b := by
        have hcard : ({a, b} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
          have hle : ({a, b} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact ⟨c, hc.1, hc.2⟩
      obtain ⟨c, hca, hcb⟩ := hex_c
      let x : Fin k → ZMod 2 := fun j => if j = b ∨ j = c then 1 else 0
      have hx_sum : ∑ j : Fin k, x j = 0 := by
        have hsub : ({b, c} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hcb.symm]
          simp only [x, true_or, or_true, ↓reduceIte]
          exact zmod2_add_self 1
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [x, hj.1, hj.2]
      have hx_per : x ∈ Function.periodicPts ducci := (mem_periodicPts_iff hk x).mpr hx_sum
      have hfix : ducci^[2 ^ r - 1] x = x := by
        rcases hmdvd with ⟨q, hq⟩
        rw [hq, Function.iterate_mul]
        have h1 : ∀ t : ℕ, (ducci^[m])^[t] x = x := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht =>
            rw [Function.iterate_succ_apply', iht, ducci_iterate_uniform_eq hunif hx_per]
        exact h1 q
      have hpow_eq : ducci^[2 ^ r] x = ducci x := by
        rw [← Nat.sub_add_cancel hpow_pos, Function.iterate_succ_apply', hfix]
      have h0 := congrFun hpow_eq ⟨0, hkpos⟩
      rw [ducci_iterate_pow_two] at h0
      simp only [ducci] at h0
      have hab_eq : x a = x b := by
        have := congrArg (fun z => x ⟨0, hkpos⟩ + z) h0
        rw [← add_assoc, ← add_assoc, zmod2_add_self, zero_add, zero_add] at this
        exact this
      have hxa : x a = 0 := by
        simp [x, hne, hca.symm]
      have hxb : x b = 1 := by
        simp [x]
      rw [hxa, hxb] at hab_eq
      exact absurd hab_eq (by decide)
    have hval := congrArg Fin.val hrot
    rw [finRotate_iterate_val hkpos, finRotate_val hkpos] at hval
    simp only [zero_add] at hval
    exact pow_two_sub_one_dvd_iff_modEq.mpr hval

lemma exists_pos_pow_two_sub_one_dvd {k : ℕ} (hk : Odd k) :
    ∃ r : ℕ, 0 < r ∧ k ∣ 2 ^ r - 1 := by
  have hkpos : 0 < k := by
    rcases hk with ⟨t, rfl⟩
    omega
  have hcop : Nat.Coprime 2 k :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (Odd.not_two_dvd_nat hk)
  refine ⟨Nat.totient k, Nat.totient_pos.mpr hkpos, ?_⟩
  exact pow_two_sub_one_dvd_iff_modEq.mpr (Nat.ModEq.pow_totient hcop)

lemma pow_two_sub_one_dvd_of_dvd {a b n : ℕ} (hab : a ∣ b) (h : n ∣ 2 ^ a - 1) :
    n ∣ 2 ^ b - 1 := by
  rcases hab with ⟨q, rfl⟩
  have hmod : 2 ^ a ≡ 1 [MOD n] := pow_two_sub_one_dvd_iff_modEq.mp h
  have hmodq : (2 ^ a) ^ q ≡ 1 ^ q [MOD n] := hmod.pow q
  rw [← pow_mul, one_pow] at hmodq
  exact pow_two_sub_one_dvd_iff_modEq.mpr hmodq

lemma minimal_ord_dvd_of_dvd {k r n : ℕ} (hrpos : 0 < r) (hr : k ∣ 2 ^ r - 1)
    (hmin : ∀ t, 0 < t → t < r → ¬ k ∣ 2 ^ t - 1) (hn : k ∣ 2 ^ n - 1) :
    r ∣ n := by
  by_contra hndvd
  have hrem_pos : 0 < n % r := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hrem_lt : n % r < r := Nat.mod_lt n hrpos
  have hq : k ∣ 2 ^ (r * (n / r)) - 1 := pow_two_sub_one_dvd_of_dvd (dvd_mul_right r (n / r)) hr
  have hmod_n : 2 ^ n ≡ 1 [MOD k] := pow_two_sub_one_dvd_iff_modEq.mp hn
  have hmod_q : 2 ^ (r * (n / r)) ≡ 1 [MOD k] := pow_two_sub_one_dvd_iff_modEq.mp hq
  have hmod_rem : 2 ^ (n % r) ≡ 1 [MOD k] := by
    have hsplit : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
    have h1 : 1 * 2 ^ (n % r) ≡ 2 ^ (r * (n / r)) * 2 ^ (n % r) [MOD k] :=
      hmod_q.symm.mul_right _
    rw [one_mul, ← pow_add, ← hsplit] at h1
    exact h1.trans hmod_n
  exact hmin (n % r) hrem_pos hrem_lt (pow_two_sub_one_dvd_iff_modEq.mpr hmod_rem)

/-! ### Part 6: Unconditional elimination of even `ord_2(k)` for composite `k` -/

lemma coprime_pow_two_sub_one_of_even_min_ord {k m t : ℕ} (hk : Odd k)
    (hunif : nontrivialCycleLengths k = {m}) (htpos : 0 < t)
    (hr : k ∣ 2 ^ (2 * t) - 1)
    (hmin : ∀ s, 0 < s → s < 2 * t → ¬ k ∣ 2 ^ s - 1) :
    k ∣ 2 ^ t + 1 := by
  have hfact : 2 ^ (2 * t) - 1 = (2 ^ t - 1) * (2 ^ t + 1) := by
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    zify [h1, (Nat.one_le_two_pow : 1 ≤ 2 ^ (2 * t))]
    ring
  rw [hfact] at hr
  have hcop : Nat.Coprime k (2 ^ t - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne
    have hpk : p ∣ k := hpgcd.trans (Nat.gcd_dvd_left _ _)
    have hp_sub : p ∣ 2 ^ t - 1 := hpgcd.trans (Nat.gcd_dvd_right _ _)
    have hp_unif : nontrivialCycleLengths p = {m} := uniform_of_dvd hk hp.one_lt hpk hunif
    have hp_odd : Odd p := Odd.of_dvd_nat hk hpk
    have hm_sub : m ∣ 2 ^ t - 1 := (pow_two_sub_one_dvd_iff hp_odd hp_unif).mp hp_sub
    have hk_sub : k ∣ 2 ^ t - 1 := (pow_two_sub_one_dvd_iff hk hunif).mpr hm_sub
    exact hmin t htpos (by omega) hk_sub
  exact hcop.dvd_of_dvd_mul_left hr

lemma not_even_min_ord_of_composite {k m t : ℕ} (hk : Odd k)
    (hunif : nontrivialCycleLengths k = {m}) (htpos : 0 < t)
    (hr : k ∣ 2 ^ (2 * t) - 1)
    (hmin : ∀ s, 0 < s → s < 2 * t → ¬ k ∣ 2 ^ s - 1)
    (hcomp : ¬ Nat.Prime k) : False := by
  have hk3 := three_le_of_uniform hk hunif
  have hkpos : 0 < k := by omega
  have hkdvd_plus : k ∣ 2 ^ t + 1 :=
    coprime_pow_two_sub_one_of_even_min_ord hk hunif htpos hr hmin
  have hpow_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  -- Since k ∣ 2^t + 1 and k ≥ 3, 2^t ≡ k - 1 [MOD k].
  have hmod_neg : 2 ^ t % k = (k - 1) % k := by
    have h1 : 2 ^ t + 1 ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr hkdvd_plus
    have h2 : (k - 1) + 1 ≡ 0 [MOD k] := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl k)
    exact Nat.ModEq.add_right_cancel' 1 (h1.trans h2.symm)
  -- Hence ducci^[2^t - 1] x = x ∘ (finRotate k)^[k - 1] for every periodic point x.
  have hducci_step : ∀ x : Fin k → ZMod 2, x ∈ Function.periodicPts ducci →
      ducci^[2 ^ t - 1] x = x ∘ (finRotate k)^[k - 1] := by
    intro x hx
    have h1 : ducci (ducci^[2 ^ t - 1] x) = ducci (x ∘ (finRotate k)^[k - 1]) := by
      rw [← Function.iterate_succ_apply' ducci (2 ^ t - 1) x,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hpow_pos]
      ext i
      rw [ducci_iterate_pow_two, finRotate_iterate_eq_of_modEq hkpos hmod_neg]
      simp only [ducci, Function.comp_apply]
      have hrot_succ : (finRotate k)^[k - 1] (finRotate k i) = i := by
        rw [← Function.iterate_succ_apply (finRotate k) (k - 1) i,
          Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k),
          finRotate_iterate_self hkpos]
      rw [hrot_succ, add_comm]
    have hper1 : ducci^[2 ^ t - 1] x ∈ Function.periodicPts ducci := by
      rw [mem_periodicPts_iff hk]
      exact sum_ducci_iterate_eq_zero (sum_eq_zero_of_mem_periodicPts hx) _
    have hper2 : x ∘ (finRotate k)^[k - 1] ∈ Function.periodicPts ducci := by
      rw [mem_periodicPts_iff hk]
      have hsum : ∑ i : Fin k, x ((finRotate k)^[k - 1] i) = ∑ i : Fin k, x i := by
        have hEq : (finRotate k)^[k - 1] = ((finRotate k) ^ (k - 1) : Equiv.Perm (Fin k)) := by
          ext j
          exact (Equiv.Perm.coe_pow (finRotate k) (k - 1) ▸ rfl)
        rw [hEq]
        exact Equiv.sum_comp ((finRotate k) ^ (k - 1)) x
      exact hsum.trans (sum_eq_zero_of_mem_periodicPts hx)
    exact ducci_inj_on_periodicPts hk hper1 hper2 h1
  -- Iterate n times: ducci^[n * (2^t - 1)] x = x ∘ (finRotate k)^[n * (k - 1)].
  have hducci_mul : ∀ (n : ℕ) (x : Fin k → ZMod 2), x ∈ Function.periodicPts ducci →
      ducci^[n * (2 ^ t - 1)] x = x ∘ (finRotate k)^[n * (k - 1)] := by
    intro n
    induction n with
    | zero =>
      intro x _
      ext i
      simp
    | succ n ih =>
      intro x hx
      have h1 : (n + 1) * (2 ^ t - 1) = (2 ^ t - 1) + n * (2 ^ t - 1) := by ring
      have h2 : (n + 1) * (k - 1) = n * (k - 1) + (k - 1) := by ring
      rw [h1, Function.iterate_add_apply, ih x hx]
      have hper_n : x ∘ (finRotate k)^[n * (k - 1)] ∈ Function.periodicPts ducci := by
        rw [← ih x hx, mem_periodicPts_iff hk]
        exact sum_ducci_iterate_eq_zero (sum_eq_zero_of_mem_periodicPts hx) _
      rw [hducci_step _ hper_n]
      ext i
      simp only [Function.comp_apply, h2, Function.iterate_add_apply]
  -- Since k is odd, k ≥ 3, and composite, pick a proper prime divisor a of k.
  obtain ⟨a, ha_prime, ha_dvd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hak : a < k := lt_of_le_of_ne (Nat.le_of_dvd hkpos ha_dvd) (fun h => hcomp (h ▸ ha_prime))
  have ha_odd : Odd a := Odd.of_dvd_nat hk ha_dvd
  have ha3 : 3 ≤ a := by
    have ha2 := ha_prime.two_le
    rcases ha_odd with ⟨u, rfl⟩
    omega
  have ha_pos : 0 < a := by omega
  -- 1. Build a nontrivial a-periodic lift y on Fin k -> ZMod 2.
  obtain ⟨y0, hy0_ne, hy0_per⟩ := exists_nontrivial_periodic ha_odd ha3
  let y : Fin k → ZMod 2 := fun i => y0 ⟨i.val % a, Nat.mod_lt _ ha_pos⟩
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hy0_ne
    ext j
    have hj : j.val < k := lt_trans j.isLt hak
    have h := congrFun hy0 ⟨j.val, hj⟩
    simpa [y, Nat.mod_eq_of_lt j.isLt] using h
  have hy_per : y ∈ Function.periodicPts ducci := by
    have hlift_comm : ∀ z : Fin a → ZMod 2,
        ducci (fun i : Fin k => z ⟨i.val % a, Nat.mod_lt _ ha_pos⟩) =
          (fun i : Fin k => ducci z ⟨i.val % a, Nat.mod_lt _ ha_pos⟩) := by
      intro z
      ext i
      simp only [ducci]
      congr 2
      apply Fin.ext
      dsimp only
      rw [finRotate_val hkpos, finRotate_val ha_pos]
      dsimp only
      rw [Nat.mod_mod_of_dvd _ ha_dvd, ← Nat.mod_add_mod]
    have hlift_iter : ∀ n : ℕ,
        ducci^[n] y = (fun i : Fin k => ducci^[n] y0 ⟨i.val % a, Nat.mod_lt _ ha_pos⟩) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply', ihn, hlift_comm]
        ext i
        rw [Function.iterate_succ_apply']
    rcases hy0_per with ⟨p, hp, hpy⟩
    refine ⟨p, hp, ?_⟩
    change ducci^[p] y = y
    rw [hlift_iter, hpy]
  have hy_fix : ducci^[a * (2 ^ t - 1)] y = y := by
    rw [hducci_mul a y hy_per]
    ext i
    simp only [Function.comp_apply, y]
    congr 1
    apply Fin.ext
    dsimp only
    rw [finRotate_iterate_val hkpos, Nat.mod_mod_of_dvd _ ha_dvd]
    exact Nat.add_mul_mod_self_left _ _ _
  have hm_dvd : m ∣ a * (2 ^ t - 1) := by
    have hm := minimalPeriod_eq_of_uniform hunif hy_ne hy_per
    rw [← hm]
    exact Function.IsPeriodicPt.minimalPeriod_dvd hy_fix
  -- 2. Apply ducci^[a * (2^t - 1)] to x = e_0 + e_1 on Fin k -> ZMod 2.
  let x : Fin k → ZMod 2 := fun i => if i.val = 0 ∨ i.val = 1 then 1 else 0
  have hx_per : x ∈ Function.periodicPts ducci := by
    rw [mem_periodicPts_iff hk]
    have hsub : ({⟨0, hkpos⟩, ⟨1, by omega⟩} : Finset (Fin k)) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair]
      · simp only [x, true_or, or_true, ↓reduceIte]
        exact zmod2_add_self 1
      · intro h
        have := congrArg Fin.val h
        norm_num at this
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
      have h1 : i.val ≠ 1 := fun h => hi.2 (Fin.ext h)
      simp [x, h0, h1]
  have hx_fix : ducci^[a * (2 ^ t - 1)] x = x := by
    rcases hm_dvd with ⟨q, hq⟩
    rw [hq, Function.iterate_mul]
    have h1 : ∀ s : ℕ, (ducci^[m])^[s] x = x := by
      intro s
      induction s with
      | zero => rfl
      | succ s ihs =>
        rw [Function.iterate_succ_apply', ihs, ducci_iterate_uniform_eq hunif hx_per]
    exact h1 q
  rw [hducci_mul a x hx_per] at hx_fix
  have h0 := congrFun hx_fix ⟨0, hkpos⟩
  simp only [Function.comp_apply] at h0
  have hval0 : ((finRotate k)^[a * (k - 1)] ⟨0, hkpos⟩).val = k - a := by
    rw [finRotate_iterate_val hkpos, zero_add]
    have heq : a * (k - 1) = k * (a - 1) + (k - a) := by
      zify [ha_pos, (by omega : 1 ≤ k), (by omega : a ≤ k)]
      ring
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - a < k)]
  have hka_ge : 2 ≤ k - a := by
    rcases ha_dvd with ⟨q, rfl⟩
    have hq_odd : Odd q := Odd.of_dvd_nat hk ⟨a, mul_comm a q⟩
    have hq3 : 3 ≤ q := by
      have hq1 : 1 < q := by nlinarith
      rcases hq_odd with ⟨u, rfl⟩
      omega
    have h3a : 3 * a ≤ a * q := by nlinarith
    omega
  have hx_lhs : x ((finRotate k)^[a * (k - 1)] ⟨0, hkpos⟩) = 0 := by
    simp only [x, hval0]
    rw [if_neg]
    omega
  have hx_rhs : x ⟨0, hkpos⟩ = 1 := by
    simp [x]
  rw [hx_lhs, hx_rhs] at h0
  exact absurd h0 (by decide)

/-! ### Part 7: The two residual hypotheses `H1`, `H2` and exact equivalence -/

/-- Residual Hypothesis 1 (odd-order Wieferich prime squares):
no odd Wieferich prime `p` whose multiplicative order `r = ord_2(p)` is odd
(satisfying `p^2 ∣ 2^r - 1` and `p^2 ∣ 2^(p - 1) - 1`) has uniform nontrivial
Ducci cycle length `m` at width `p^2`. -/
def H1 : Prop :=
  ∀ p r m : ℕ, Nat.Prime p → Odd p → Odd r → 0 < r →
    p ^ 2 ∣ 2 ^ r - 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    (∀ t, 0 < t → t < r → ¬ p ∣ 2 ^ t - 1) →
    m ∣ 2 ^ r - 1 →
    nontrivialCycleLengths (p ^ 2) ≠ {m}

/-- Residual Hypothesis 2 (distinct odd-order semiprimes):
no pair of distinct odd primes `p < q` sharing the same odd multiplicative order
`r = ord_2(p) = ord_2(q)` and the same uniform nontrivial Ducci cycle length `m`
has uniform nontrivial Ducci cycle length `m` at width `p * q`. -/
def H2 : Prop :=
  ∀ p q r m : ℕ, Nat.Prime p → Nat.Prime q → Odd p → Odd q → p < q →
    Odd r → 0 < r →
    p ∣ 2 ^ r - 1 → q ∣ 2 ^ r - 1 →
    (∀ t, 0 < t → t < r → ¬ p ∣ 2 ^ t - 1) →
    (∀ t, 0 < t → t < r → ¬ q ∣ 2 ^ t - 1) →
    m ∣ 2 ^ r - 1 →
    nontrivialCycleLengths p = {m} →
    nontrivialCycleLengths q = {m} →
    nontrivialCycleLengths (p * q) ≠ {m}

lemma reduction_mp (hmain : ∀ k : ℕ, Odd k → (∃ m : ℕ, nontrivialCycleLengths k = {m}) →
    Nat.Prime k) : H1 ∧ H2 := by
  constructor
  · intro p r m hp hp_odd _ _ _ _ _ _ hunif
    have hprime : Nat.Prime (p ^ 2) := hmain (p ^ 2) (hp_odd.pow) ⟨m, hunif⟩
    have hnot : ¬ Nat.Prime (p ^ 2) := by
      intro h
      rcases h.eq_one_or_self_of_dvd p (dvd_pow_self p (by decide)) with h1 | h2
      · exact absurd h1 hp.ne_one
      · have hp2 : 2 ≤ p := hp.two_le
        nlinarith
    exact hnot hprime
  · intro p q r m hp hq hp_odd hq_odd hpq _ _ _ _ _ _ _ _ _ hunif
    have hprime : Nat.Prime (p * q) := hmain (p * q) (hp_odd.mul hq_odd) ⟨m, hunif⟩
    have hnot : ¬ Nat.Prime (p * q) := by
      intro h
      rcases h.eq_one_or_self_of_dvd p (dvd_mul_right p q) with h1 | h2
      · exact absurd h1 hp.ne_one
      · have hp2 : 2 ≤ p := hp.two_le
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
    exact hnot hprime

lemma reduction_mpr (h : H1 ∧ H2) :
    ∀ k : ℕ, Odd k → (∃ m : ℕ, nontrivialCycleLengths k = {m}) → Nat.Prime k := by
  rcases h with ⟨hH1, hH2⟩
  classical
  intro k hk ⟨m, hunif⟩
  by_contra hcomp
  have hk3 := three_le_of_uniform hk hunif
  -- Minimal positive r with k ∣ 2^r - 1.
  have hex := exists_pos_pow_two_sub_one_dvd hk
  let r := Nat.find hex
  have hr_spec : 0 < r ∧ k ∣ 2 ^ r - 1 := Nat.find_spec hex
  have hr_pos : 0 < r := hr_spec.1
  have hr_dvd : k ∣ 2 ^ r - 1 := hr_spec.2
  have hr_min : ∀ t, 0 < t → t < r → ¬ k ∣ 2 ^ t - 1 := fun t htpos htlt hkt =>
    Nat.find_min hex htlt ⟨htpos, hkt⟩
  -- r must be odd by Part 6.
  have hr_odd : Odd r := by
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | hodd
    · have hr2t : r = 2 * t := by omega
      have htpos : 0 < t := by omega
      rw [hr2t] at hr_dvd hr_min
      exact False.elim (not_even_min_ord_of_composite hk hunif htpos hr_dvd hr_min hcomp)
    · exact hodd
  have hm_dvd : m ∣ 2 ^ r - 1 := (pow_two_sub_one_dvd_iff hk hunif).mp hr_dvd
  -- Helper: any divisor d > 1 of k has the exact same minimal order r.
  have hdiv_min : ∀ d, 1 < d → d ∣ k → ∀ t, 0 < t → t < r → ¬ d ∣ 2 ^ t - 1 := by
    intro d hd1 hdk t htpos htlt hdt
    have hd_odd : Odd d := Odd.of_dvd_nat hk hdk
    have hd_unif : nontrivialCycleLengths d = {m} := uniform_of_dvd hk hd1 hdk hunif
    have hm_t : m ∣ 2 ^ t - 1 := (pow_two_sub_one_dvd_iff hd_odd hd_unif).mp hdt
    have hk_t : k ∣ 2 ^ t - 1 := (pow_two_sub_one_dvd_iff hk hunif).mpr hm_t
    exact hr_min t htpos htlt hk_t
  -- Factor out a prime p ∣ k, and a second prime q ∣ (k / p).
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  rcases hpk with ⟨u, hku⟩
  have hu1 : u ≠ 1 := by
    intro hu
    subst hu
    rw [mul_one] at hku
    exact hcomp (hku ▸ hp)
  obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hu1
  have hp_dvd_k : p ∣ k := ⟨u, hku⟩
  have hq_dvd_k : q ∣ k := hqu.trans ⟨p, by rw [mul_comm]; exact hku⟩
  have hpq_dvd_k : p * q ∣ k := by
    rcases hqu with ⟨v, rfl⟩
    exact ⟨v, by rw [hku]; ring⟩
  have hp_odd : Odd p := Odd.of_dvd_nat hk hp_dvd_k
  have hq_odd : Odd q := Odd.of_dvd_nat hk hq_dvd_k
  by_cases hpq_eq : p = q
  · -- Case 1: p^2 ∣ k (odd-order Wieferich prime square).
    subst hpq_eq
    have hp2_dvd_k : p ^ 2 ∣ k := by
      simpa [sq] using hpq_dvd_k
    have hp2_dvd_pow : p ^ 2 ∣ 2 ^ r - 1 := hp2_dvd_k.trans hr_dvd
    have hp_min : ∀ t, 0 < t → t < r → ¬ p ∣ 2 ^ t - 1 := hdiv_min p hp.one_lt hp_dvd_k
    have hp_fermat : p ∣ 2 ^ (p - 1) - 1 := by
      have hcop : Nat.Coprime 2 p :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (Odd.not_two_dvd_nat hp_odd)
      have hmod : 2 ^ Nat.totient p ≡ 1 [MOD p] := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at hmod
      exact pow_two_sub_one_dvd_iff_modEq.mpr hmod
    have hr_dvd_pm1 : r ∣ p - 1 :=
      minimal_ord_dvd_of_dvd hr_pos (hp_dvd_k.trans hr_dvd) hp_min hp_fermat
    have hp2_wief : p ^ 2 ∣ 2 ^ (p - 1) - 1 :=
      pow_two_sub_one_dvd_of_dvd hr_dvd_pm1 hp2_dvd_pow
    have hp2_unif : nontrivialCycleLengths (p ^ 2) = {m} :=
      uniform_of_dvd hk (by have := hp.two_le; nlinarith) hp2_dvd_k hunif
    exact hH1 p r m hp hp_odd hr_odd hr_pos hp2_dvd_pow hp2_wief hp_min hm_dvd hp2_unif
  · -- Case 2: p ≠ q and p * q ∣ k (distinct odd-order semiprime).
    rcases lt_or_gt_of_ne hpq_eq with hpq_lt | hqp_lt
    · have hp_unif : nontrivialCycleLengths p = {m} := uniform_of_dvd hk hp.one_lt hp_dvd_k hunif
      have hq_unif : nontrivialCycleLengths q = {m} := uniform_of_dvd hk hq.one_lt hq_dvd_k hunif
      have hpq_unif : nontrivialCycleLengths (p * q) = {m} :=
        uniform_of_dvd hk (by have := hp.two_le; have := hq.two_le; nlinarith) hpq_dvd_k hunif
      exact hH2 p q r m hp hq hp_odd hq_odd hpq_lt hr_odd hr_pos
        (hp_dvd_k.trans hr_dvd) (hq_dvd_k.trans hr_dvd)
        (hdiv_min p hp.one_lt hp_dvd_k) (hdiv_min q hq.one_lt hq_dvd_k)
        hm_dvd hp_unif hq_unif hpq_unif
    · have hp_unif : nontrivialCycleLengths p = {m} := uniform_of_dvd hk hp.one_lt hp_dvd_k hunif
      have hq_unif : nontrivialCycleLengths q = {m} := uniform_of_dvd hk hq.one_lt hq_dvd_k hunif
      have hqp_dvd_k : q * p ∣ k := by rwa [mul_comm]
      have hqp_unif : nontrivialCycleLengths (q * p) = {m} :=
        uniform_of_dvd hk (by have := hp.two_le; have := hq.two_le; nlinarith) hqp_dvd_k hunif
      exact hH2 q p r m hq hp hq_odd hp_odd hqp_lt hr_odd hr_pos
        (hq_dvd_k.trans hr_dvd) (hp_dvd_k.trans hr_dvd)
        (hdiv_min q hq.one_lt hq_dvd_k) (hdiv_min p hp.one_lt hp_dvd_k)
        hm_dvd hq_unif hp_unif hqp_unif

/-- Exact reduction of `OMA.S_oeis_a138004.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a138004.main :=
  fun h1 h2 => reduction_mpr ⟨h1, h2⟩

end OMA.R_oeis_a138004_R1
