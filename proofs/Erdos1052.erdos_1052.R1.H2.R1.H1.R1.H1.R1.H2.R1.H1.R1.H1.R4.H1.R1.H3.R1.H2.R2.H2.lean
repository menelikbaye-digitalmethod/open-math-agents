import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1_H2_R2
import Mathlib

/-!
Successive quotients of the binary seed along a prime-power chain each require
a factor of three in their isolated balance. The Mersenne leaf estimate is
adapted from @wtho704's merged R3.H2.R3.H1 proof, and the two-source allocation
is adapted from @csjune's R2.H1.R2.H4.R1.H1.R1 reduction.
-/

open scoped BigOperators

namespace OMA.ElevenSplitPrimeMultiplicity

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen one_add_le_B prime_dvd_prime_pow three_dvd_two_pow_add_one two_mul_le
    two_pow_of_no_odd_prime)

private def gain (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 + 1 / (p : ℚ))

private theorem gain_mono {S P : Finset ℕ} (h : S ⊆ P) : gain S ≤ gain P :=
  Finset.prod_le_prod_of_subset_of_one_le h (fun _ _ => by positivity)
    (fun _ _ _ => le_add_of_nonneg_right (by positivity))

private theorem balance_gain {P : Finset ℕ} {x c : ℕ} (pos : ∀ p ∈ P, 0 < p)
    (bal : x * (∏ p ∈ P, (p + 1)) = c * (∏ p ∈ P, p)) :
    gain P * (x : ℚ) = c := by
  have hprod : 0 < ∏ p ∈ P, (p : ℚ) := prod_pos fun p hp => by exact_mod_cast pos p hp
  have hcast := congrArg (fun z : ℕ => (z : ℚ)) bal
  push_cast at hcast
  have hgain : gain P = (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) := by
    rw [gain, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : 0 < (p : ℚ) := by exact_mod_cast pos p hp
    field_simp
  rw [hgain, div_mul_eq_mul_div, div_eq_iff hprod.ne']
  linarith

/-- Allocate the largest remaining prime to a source that it divides. -/
private theorem split_balance {x y c : ℕ} (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (bal : x * y * (∏ p ∈ P, (p + 1)) = c * (∏ p ∈ P, p)) :
    ∃ S ⊆ P, ∃ T ⊆ P, ∃ s t : ℕ, s * t = c ∧
      x * (∏ p ∈ S, (p + 1)) = s * (∏ p ∈ S, p) ∧
      y * (∏ p ∈ T, (p + 1)) = t * (∏ p ∈ T, p) := by
  induction P using Finset.strongInductionOn generalizing x y with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅, Subset.rfl, ∅, Subset.rfl, x, y, by simpa using bal, by simp, by simp⟩
    let q := P.max' hn
    let D := P.erase q
    have hq : q ∈ P := P.max'_mem hn
    have pq := (pr q hq).1
    have small : D ⊂ P := Finset.erase_ssubset hq
    have no_shift : ¬ q ∣ ∏ p ∈ P, (p + 1) := by
      intro hit
      obtain ⟨p, hp, hdiv⟩ := pq.prime.exists_mem_finset_dvd hit
      have upper : p ≤ q := P.le_max' p hp
      have lower := two_mul_le pq (by have := (pr q hq).2; omega)
        (pr p hp).1 (by have := (pr p hp).2; omega) hdiv
      have := pq.two_le
      omega
    have qright : q ∣ c * (∏ p ∈ P, p) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _
    have qsource : q ∣ x * y := (pq.dvd_mul.mp (bal.symm ▸ qright)).resolve_right no_shift
    have peel (a b : ℕ)
        (eq : (q * a) * b * (∏ p ∈ P, (p + 1)) = c * (∏ p ∈ P, p)) :
        ∃ S ⊆ P, ∃ T ⊆ P, ∃ s t : ℕ, s * t = c ∧
          (q * a) * (∏ p ∈ S, (p + 1)) = s * (∏ p ∈ S, p) ∧
          b * (∏ p ∈ T, (p + 1)) = t * (∏ p ∈ T, p) := by
      have reduced : (a * (q + 1)) * b * (∏ p ∈ D, (p + 1)) = c * (∏ p ∈ D, p) := by
        apply Nat.eq_of_mul_eq_mul_left pq.pos
        calc
          _ = (q * a) * b * (∏ p ∈ P, (p + 1)) := by
            rw [← Finset.mul_prod_erase P (fun p : ℕ => p + 1) hq]
            dsimp [D]
            ring
          _ = _ := eq
          _ = _ := by
            rw [← Finset.mul_prod_erase P (fun p : ℕ => p) hq]
            dsimp [D]
            ring
      obtain ⟨S, hS, T, hT, s, t, cost, left, right⟩ :=
        ih D small (fun p hp => pr p (small.le hp)) reduced
      have fresh : q ∉ S := fun h => (Finset.notMem_erase q P) (hS h)
      refine ⟨insert q S, Finset.insert_subset_iff.mpr ⟨hq, hS.trans small.le⟩,
        T, hT.trans small.le, s, t, cost, ?_, right⟩
      rw [Finset.prod_insert fresh, Finset.prod_insert fresh]
      linear_combination q * left
    rcases pq.dvd_mul.mp qsource with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact peel a y bal
    · obtain ⟨T, hT, S, hS, t, s, cost, right, left⟩ :=
        peel b x (by simpa only [Nat.mul_comm x (q * b)] using bal)
      exact ⟨S, hS, T, hT, s, t, by simpa only [Nat.mul_comm] using cost, left, right⟩

/-- Distinct odd Mersenne indices have gaps of at least two. -/
private theorem mersenne_tail (L : Finset ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hL : ∀ p ∈ L, ∃ k : ℕ, Odd k ∧ d + 2 ≤ k ∧ p + 1 = 2 ^ k) :
    ∏ p ∈ L, (((p : ℚ) + 1) / (p - 1)) ≤ 3 * 2 ^ d / (3 * 2 ^ d - 2) := by
  induction L using Finset.strongInductionOn generalizing d with
  | _ L ih =>
    have hX : (2 : ℚ) ≤ 2 ^ d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hd
    rcases L.eq_empty_or_nonempty with rfl | hn
    · rw [Finset.prod_empty, le_div_iff₀ (by linarith)]
      linarith
    let p := L.min' hn
    have hp : p ∈ L := L.min'_mem hn
    obtain ⟨k, hk, hdk, hpk⟩ := hL p hp
    have later (t : ℕ) (ht : t ∈ L.erase p) :
        ∃ j : ℕ, Odd j ∧ k + 2 ≤ j ∧ t + 1 = 2 ^ j := by
      obtain ⟨hne, htL⟩ := Finset.mem_erase.mp ht
      obtain ⟨j, hj, _, htj⟩ := hL t htL
      have hpt := lt_of_le_of_ne (L.min'_le t htL) hne.symm
      have hkj := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (show (2 : ℕ) ^ k < 2 ^ j by omega)
      have hm := Nat.odd_iff.mp hk
      have hn := Nat.odd_iff.mp hj
      exact ⟨j, hj, by omega, htj⟩
    have hTail := ih (L.erase p) (L.erase_ssubset hp) k (by omega) later
    have hpk' : (p : ℚ) + 1 = 2 ^ k := by exact_mod_cast hpk
    have hY : 4 * (2 : ℚ) ^ d ≤ 2 ^ k := by
      calc
        _ = (2 : ℚ) ^ (d + 2) := by rw [pow_add]; ring
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hdk
    have pos : 0 < (p : ℚ) - 1 := by linarith
    rw [← Finset.mul_prod_erase L (fun p : ℕ => ((p : ℚ) + 1) / (p - 1)) hp]
    calc
      _ ≤ (((p : ℚ) + 1) / (p - 1)) * (3 * 2 ^ k / (3 * 2 ^ k - 2)) :=
        mul_le_mul_of_nonneg_left hTail (div_nonneg (by positivity) pos.le)
      _ = ((2 : ℚ) ^ k / (2 ^ k - 2)) * (3 * 2 ^ k / (3 * 2 ^ k - 2)) := by
        rw [← hpk']
        ring
      _ ≤ _ := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith [mul_nonneg (show 0 ≤ (2 : ℚ) ^ k by positivity) (sub_nonneg.mpr hY)]

/-- A quotient of successive binary seeds starting at an odd exponent
cannot have a purely dyadic balance. -/
private theorem dyadic_layer_impossible {P : Finset ℕ} {d e x k : ℕ}
    (hd : 5 ≤ d) (od : Odd d) (he : 3 ≤ e) (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (cap : gain P < 2) (layer : (2 ^ d + 1) * x = 2 ^ (d + e) + 1)
    (bal : x * (∏ p ∈ P, (p + 1)) = 2 ^ k * (∏ p ∈ P, p)) : False := by
  let X : ℚ := 2 ^ d
  let Z : ℚ := 2 ^ e
  have hX : 32 ≤ X := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hd
  have hZ : 8 ≤ Z := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) he
  have hquot : (X + 1) * (x : ℚ) = X * Z + 1 := by
    dsimp only [X, Z]
    rw [← pow_add]
    exact_mod_cast layer
  have hx0 : 0 ≤ (x : ℚ) := by positivity
  have hlo : Z < 2 * (x : ℚ) := by
    by_contra! h
    nlinarith only [hquot, mul_le_mul_of_nonneg_left h (show 0 ≤ X by linarith),
      mul_nonneg (show 0 ≤ X - 1 by linarith) hx0]
  have hhi : (x : ℚ) < Z := by
    by_contra! h
    nlinarith only [hquot, hZ, h, mul_le_mul_of_nonneg_left h (show 0 ≤ X by linarith)]
  have hgain : gain P * (x : ℚ) = 2 ^ k := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      balance_gain (fun p hp => (pr p hp).1.pos) bal
  have hone : 1 ≤ gain P := by simpa [gain] using gain_mono (empty_subset P)
  have hpowlo : (x : ℚ) ≤ 2 ^ k := by
    rw [← hgain]
    exact le_mul_of_one_le_left hx0 hone
  have hpowhi : (2 : ℚ) ^ k < 2 * (x : ℚ) := by
    rw [← hgain]
    exact mul_lt_mul_of_pos_right cap (by linarith)
  have hke : k = e := by
    rcases lt_trichotomy k e with h | h | h
    · have hstep := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (Nat.succ_le_of_lt h)
      rw [pow_succ] at hstep
      change (2 : ℚ) ^ k * 2 ≤ Z at hstep
      linarith only [hstep, hlo, hpowlo]
    · exact h
    · have hstep := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (Nat.succ_le_of_lt h)
      rw [pow_succ] at hstep
      change Z * 2 ≤ (2 : ℚ) ^ k at hstep
      linarith only [hstep, hhi, hpowhi]
  rw [hke] at bal hgain
  change gain P * (x : ℚ) = Z at hgain
  have hscale : gain P * (X * Z + 1) = Z * (X + 1) := by
    rw [← hquot, ← hgain]
    ring
  have denom : 0 < X * Z + 1 := by
    exact add_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have ratio := (eq_div_iff denom.ne').mpr hscale
  have strict : gain P < 1 + 1 / X := by
    rw [show 1 + 1 / X = (X + 1) / X by field_simp [show X ≠ 0 by linarith],
      ratio, div_lt_div_iff₀ denom (by linarith)]
    nlinarith only [hX]
  have large (p : ℕ) (hp : p ∈ P) : 2 ^ d < p := by
    by_contra! h
    have hsmall : (p : ℚ) ≤ X := by
      dsimp only [X]
      exact_mod_cast h
    have hpos : 0 < (p : ℚ) := by exact_mod_cast (pr p hp).1.pos
    have hle : 1 + 1 / (p : ℚ) ≤ gain P := by
      simpa [gain] using gain_mono (singleton_subset_iff.mpr hp)
    linarith only [hle, strict, one_div_le_one_div_of_le hpos hsmall]
  have balance_zero :
      ((2 : ℕ) ^ 0 + 1) * x * (∏ p ∈ P, (p + 1)) =
        2 ^ (0 + 1) * 2 ^ e * (∏ p ∈ P, p) := by
    simpa only [pow_zero, zero_add, pow_one, one_add_one_eq_two, mul_assoc] using
      congrArg (fun z : ℕ => 2 * z) bal
  obtain ⟨L, sub, leaf, bound⟩ := master_gen
    (fun p hp => ⟨(pr p hp).1, by have := (pr p hp).2; omega⟩)
    (prime_dvd_prime_pow Nat.prime_two) (by positivity) balance_zero
    (fun p => ((p : ℚ) + 1) / (p - 1))
    (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  have leaf_bound : gain P ≤ ∏ p ∈ L, ((p : ℚ) + 1) / (p - 1) := by
    norm_num only [pow_zero, div_one, one_add_one_eq_two, Nat.cast_pow, Nat.cast_ofNat] at bound
    change (2 : ℚ) ≤ 2 * ((x : ℚ) / Z) * _ at bound
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < Z)] at bound
    apply le_of_mul_le_mul_right _ (show 0 < (x : ℚ) by linarith)
    rw [hgain, mul_comm]
    linarith only [bound]
  have leaf_shape (p : ℕ) (hp : p ∈ L) :
      ∃ j : ℕ, Odd j ∧ d + 2 ≤ j ∧ p + 1 = 2 ^ j := by
    obtain ⟨j, hj⟩ := two_pow_of_no_odd_prime (M := p + 1) fun r hr h2 hdiv =>
      h2 (mem_singleton.mp (leaf p hp r hr h2 hdiv))
    have hm : mersenne j = p := by unfold mersenne; omega
    have jp := Nat.Prime.of_mersenne (hm ▸ (pr p (sub hp)).1)
    have jlarge : d < j := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have := large p (sub hp)
      omega
    have oj := jp.odd_of_ne_two (by omega)
    have := Nat.odd_iff.mp od
    have := Nat.odd_iff.mp oj
    exact ⟨j, oj, by omega, hj⟩
  have upper := leaf_bound.trans (mersenne_tail L d (by omega) leaf_shape)
  change gain P ≤ 3 * X / (3 * X - 2) at upper
  rw [ratio, div_le_div_iff₀ denom (by linarith)] at upper
  nlinarith only [upper, hX, mul_nonneg (show 0 ≤ X - 2 by linarith)
    (show 0 ≤ Z - 8 by linarith)]

/-- The terminal factor of an isolated quotient uses at least one three. -/
private theorem layer_cost {P : Finset ℕ} {d e x t u v : ℕ}
    (hd : 5 ≤ d) (od : Odd d) (he : 3 ≤ e) (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (cap : gain P < 2) (layer : (2 ^ d + 1) * x = 2 ^ (d + e) + 1)
    (smooth : t ∣ 2 ^ u * 3 ^ v)
    (bal : x * (∏ p ∈ P, (p + 1)) = t * (∏ p ∈ P, p)) : 3 ∣ t := by
  obtain ⟨b, c, hb, hc, hbc⟩ := exists_dvd_and_dvd_of_dvd_mul smooth
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hc
  cases j with
  | zero =>
    rw [pow_zero, mul_one] at hbc
    rw [hbc] at bal
    exact (dyadic_layer_impossible hd od he pr cap layer bal).elim
  | succ j =>
    rw [hbc]
    exact (dvd_pow_self 3 (Nat.succ_ne_zero j)).mul_left _

/-- In the balance for the seed at index `q ^ (j + 1)`, the seed itself
supplies one three at the first power, and each higher quotient adds one. -/
private theorem power_cost {q u v : ℕ} (hq : 7 ≤ q) (oq : Odd q) (j : ℕ) :
    ∀ {P : Finset ℕ} {t : ℕ}, (∀ p ∈ P, p.Prime ∧ 3 < p) →
      gain P < 2 → t ∣ 2 ^ u * 3 ^ v →
      (2 ^ (q ^ (j + 1)) + 1) * (∏ p ∈ P, (p + 1)) = t * (∏ p ∈ P, p) →
      3 ^ (j + 1) ∣ t := by
  induction j with
  | zero =>
    intro P t pr _ _ bal
    simp only [zero_add, pow_one] at bal ⊢
    have hseed := three_dvd_two_pow_add_one (Nat.odd_iff.mp oq)
    have hdiv : 3 ∣ t * (∏ p ∈ P, p) := bal ▸ hseed.mul_right _
    apply (Nat.prime_three.dvd_mul.mp hdiv).resolve_right
    intro hprod
    obtain ⟨p, hp, hpd⟩ := Nat.prime_three.prime.exists_mem_finset_dvd hprod
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp hpd
    have := (pr p hp).2
    omega
  | succ j ih =>
    intro P t pr cap smooth bal
    let d := q ^ (j + 1)
    let e := d * (q - 1)
    have hdq : q ≤ d := by
      simpa only [pow_one] using
        Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ j + 1)
    have he : 3 ≤ e := (show 3 ≤ q - 1 by omega).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < d))
    have hde : d + e = d * q := by
      calc
        _ = d * ((q - 1) + 1) := by dsimp only [e]; ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have hstep : q ^ (j + 1 + 1) = d * q := pow_succ _ _
    obtain ⟨x, hx⟩ := ElevenExponentBudget.old_seed (d := d) oq
    have hsplit : (2 ^ d + 1) * x * (∏ p ∈ P, (p + 1)) = t * (∏ p ∈ P, p) := by
      rw [← hx, ← hstep]
      exact bal
    obtain ⟨S, hS, T, hT, s, r, hsr, hleft, hright⟩ := split_balance P pr hsplit
    have hs : s ∣ t := hsr ▸ dvd_mul_right s r
    have hr : r ∣ t := hsr ▸ dvd_mul_left r s
    have hprev : 3 ^ (j + 1) ∣ s :=
      ih (fun p hp => pr p (hS hp)) ((gain_mono hS).trans_lt cap) (hs.trans smooth) hleft
    have hnew : 3 ∣ r :=
      layer_cost (d := d) (e := e) (by omega) oq.pow he (fun p hp => pr p (hT hp))
        ((gain_mono hT).trans_lt cap) (by rw [hde, hx]) (hr.trans smooth) hright
    rw [pow_succ, ← hsr]
    exact mul_dvd_mul hprev hnew

private theorem multiplicity_bound {a q : ℕ} {P : Finset ℕ}
    (ha : Odd a) (hq : q.Prime) (hq7 : 7 ≤ q) (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (bal : (2 ^ a + 1) * (1 + 3 ^ 11) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 11 * (∏ p ∈ P, p)) : a.factorization q ≤ 11 := by
  have cap : gain P < 2 := by
    have h := balance_gain (fun p hp => (pr p hp).1.pos) bal
    apply lt_of_mul_lt_mul_right _
      (show (0 : ℚ) ≤ (((2 ^ a + 1) * (1 + 3 ^ 11) : ℕ) : ℚ) by positivity)
    rw [h]
    exact_mod_cast (show (2 : ℕ) ^ (a + 1) * 3 ^ 11 < 2 * ((2 ^ a + 1) * (1 + 3 ^ 11)) by
      rw [pow_succ]
      nlinarith only [Nat.zero_le ((2 : ℕ) ^ a)])
  by_contra! hlarge
  have hdiv : q ^ 12 ∣ a := (hq.pow_dvd_iff_le_factorization ha.pos.ne').mpr (by omega)
  obtain ⟨r, hr⟩ := hdiv
  have or : Odd r := (Nat.odd_mul.mp (hr ▸ ha)).2
  obtain ⟨x, hx⟩ := ElevenExponentBudget.old_seed (d := q ^ 12) or
  rw [← hr] at hx
  have hsplit : (2 ^ (q ^ 12) + 1) * (x * (1 + 3 ^ 11)) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 11 * (∏ p ∈ P, p) := by
    rw [← Nat.mul_assoc, ← hx]
    exact bal
  obtain ⟨S, hS, _, _, s, t, hst, hleft, _⟩ := split_balance P pr hsplit
  have hs : s ∣ 2 ^ (a + 1) * 3 ^ 11 := hst ▸ dvd_mul_right s t
  have hcost : 3 ^ 12 ∣ s := power_cost hq7 (hq.odd_of_ne_two (by omega)) 11
    (fun p hp => pr p (hS hp)) ((gain_mono hS).trans_lt cap) hs hleft
  have h12 := hcost.trans hs
  rw [show (3 : ℕ) ^ 12 = 3 ^ 11 * 3 by decide, Nat.mul_comm (2 ^ (a + 1))] at h12
  have h3 := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (3 : ℕ) ^ 11) h12
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3)

end OMA.ElevenSplitPrimeMultiplicity

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1_H2_R2.H2 := by
  intro q
  refine ⟨11, ?_⟩
  intro n
  dsimp only
  intro hn hiff he ho _ _ _ _ _ _ _ hq hq3
  obtain ⟨P, hP, h3P, bal⟩ := ElevenExponentBudget.core_balance hn hiff he
  have pr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 3 < p := by
    obtain ⟨prime, h2⟩ := hP p hp
    have h3 : p ≠ 3 := fun e => h3P (e ▸ hp)
    exact ⟨prime, by have := prime.two_le; omega⟩
  have hqOdd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hq7 : 7 ≤ q := by have := hq.two_le; omega
  exact ElevenSplitPrimeMultiplicity.multiplicity_bound (Nat.odd_iff.mpr ho) hq hq7 pr bal
