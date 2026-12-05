import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
Remove the largest prime power and write the number as `m * t^f`. An
abundancy bound restricts the prime support of `m`. Divisor-sum bounds
and a finite search on the core exponents bound the positive excess from
below. Subset sums of proper divisors cover the excess by extension
through the prime powers.
-/

namespace OMA.OddWeirdSevenThreeOne

open Finset ArithmeticFunction
open scoped BigOperators

private def limit : ℕ := 10 ^ 21

-- Divisor-sum and subset-sum lemmas from
-- Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H4.
private lemma sigma_one_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 1) = p + 1 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  omega

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le; omega

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega
private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insertWeight (d : ℕ) : List ℕ → List ℕ
  | [] => [d]
  | x :: xs => if d ≤ x then d :: x :: xs else x :: insertWeight d xs

private def sortWeights : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertWeight x (sortWeights xs)

private theorem mem_insertWeight {a d : ℕ} {xs : List ℕ} :
    a ∈ insertWeight d xs ↔ a = d ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertWeight]
  | cons x xs ih =>
    simp only [insertWeight]
    split <;> simp [ih, or_left_comm]

private theorem mem_sortWeights {a : ℕ} {xs : List ℕ} :
    a ∈ sortWeights xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortWeights, mem_insertWeight, ih]

private def radDivs : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => (radDivs ps).flatMap fun d => [d, p * d]

private def properRadDivs (ps : List ℕ) : List ℕ :=
  sortWeights ((radDivs ps).filter (· < ps.prod))

private theorem cover_mono {D E : Finset ℕ} {a b c d : ℕ}
    (h : Covered D a b) (hDE : D ⊆ E) (hab : a ≤ c) (hdb : d ≤ b) :
    Covered E c d := by
  intro x hx hx'
  obtain ⟨S, hS, hsum⟩ := h x (hab.trans hx) (hx'.trans hdb)
  exact ⟨S, hS.trans hDE, hsum⟩

private def checkBase (ps : List ℕ) : Bool :=
  let ds := properRadDivs ps
  let seed := ds.take 9
  decide (64 ≤ seed.sum) &&
    strictlyInc ds &&
    ds.all (fun d => ps.prod % d == 0 && decide (d < ps.prod)) &&
    checkBitsRange (subsetMask seed) 32 (seed.sum - 32) &&
    checkGreedy 32 seed.sum (ds.drop 9) &&
    decide (ps.prod / 3 ≤ ds.sum - 32)

private theorem checkBase_sound {ps : List ℕ} (h : checkBase ps = true) :
    Covered ps.prod.properDivisors 32 (ps.prod / 3) := by
  let ds := properRadDivs ps
  let seed := ds.take 9
  let rest := ds.drop 9
  change (decide (64 ≤ seed.sum) && strictlyInc ds &&
    ds.all (fun d => ps.prod % d == 0 && decide (d < ps.prod)) &&
    checkBitsRange (subsetMask seed) 32 (seed.sum - 32) &&
    checkGreedy 32 seed.sum rest && decide (ps.prod / 3 ≤ ds.sum - 32)) = true at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hseed, hinc⟩, hdiv⟩, hbits⟩, hgrow⟩, htop⟩ := h
  have hd : seed ++ rest = ds := List.take_append_drop 9 ds
  have hnd := List.nodup_append.mp (hd.symm ▸ strictlyInc_nodup hinc)
  have hc : Covered seed.toFinset 32 (seed.sum - 32) := fun x hlo hhi =>
    subsetSum_of_testBit hnd.1 (testBit_of_checkBitsRange hbits hlo hhi)
  have hrest : ∀ d ∈ rest, d ∉ seed.toFinset := fun d hr hm =>
    hnd.2.2 d (List.mem_toFinset.mp hm) d hr rfl
  have hcov := checkGreedy_sound hgrow hnd.2.1 hrest (by omega) hc
  rw [← List.toFinset_append, hd, ← List.sum_append, hd] at hcov
  refine cover_mono hcov ?_ le_rfl htop
  intro d hd
  obtain ⟨hdvd, hlt⟩ := hdiv d (List.mem_toFinset.mp hd)
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdvd, hlt⟩

private def residueDivs (m p : ℕ) (ps : List ℕ) : List ℕ :=
  sortWeights ((radDivs (ps.filter (· != p))).filter
    (fun d => d ≤ 256 && m % d == 0 && decide (¬ p ∣ d)))

private def residueStart (bits p : ℕ) : ℕ :=
  ((List.range 64).find? fun a => checkBitsRange bits a (a + p - 1)).getD 64

private def checkResidues (ps : List ℕ) (p : ℕ) : Bool :=
  let ds := residueDivs ps.prod p ps
  let bits := subsetMask ds
  let a := residueStart bits p
  strictlyInc ds && decide (a ≤ 64) && checkBitsRange bits a (a + p - 1)

private theorem checkResidues_sound {ps : List ℕ} {p : ℕ}
    (h : checkResidues ps p = true) :
    ∃ a ≤ 64, ∃ D : Finset ℕ,
      (∀ d ∈ D, d ∣ ps.prod ∧ ¬ p ∣ d) ∧ Covered D a (a + p - 1) := by
  let ds := residueDivs ps.prod p ps
  let bits := subsetMask ds
  let a := residueStart bits p
  change (strictlyInc ds && decide (a ≤ 64) &&
    checkBitsRange bits a (a + p - 1)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨a, h.1.2, ds.toFinset, ?_, ?_⟩
  · intro d hd
    have hm : d ∈ (radDivs (ps.filter (· != p))).filter
        (fun d => d ≤ 256 && ps.prod % d == 0 && decide (¬ p ∣ d)) := by
      simpa only [ds, residueDivs, mem_sortWeights] using List.mem_toFinset.mp hd
    have hh := (List.mem_filter.mp hm).2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
    exact ⟨Nat.dvd_of_mod_eq_zero hh.1.2, hh.2⟩
  · exact fun x xl xu => subsetSum_of_testBit (strictlyInc_nodup h.1.1)
      (testBit_of_checkBitsRange h.2 xl xu)

private theorem properDivisors_mono {m n : ℕ} (hn : 0 < n) (h : m ∣ n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdiv.trans h, hlt.trans_le (Nat.le_of_dvd hn h)⟩

/-- A residue interval of divisors free of `p` combines with the interval
of proper-divisor sums scaled by `p`. -/
private theorem cover_mul {m p U a : ℕ} {D : Finset ℕ}
    (hm : 0 < m) (hp : 1 < p) (hstep : p * 32 + a ≤ U)
    (hD : ∀ d ∈ D, d ∣ m ∧ ¬ p ∣ d)
    (hres : Covered D a (a + p - 1))
    (hcov : Covered m.properDivisors 32 U) :
    Covered (m * p).properDivisors 32 (p * U) := by
  have hp0 : 0 < p := by omega
  have hmp0 := Nat.mul_pos hm hp0
  intro x hx hx'
  by_cases h : x ≤ U
  · exact cover_mono hcov (properDivisors_mono hmp0 (dvd_mul_right m p)) le_rfl le_rfl x hx h
  · let y := (x - a) / p
    let r := a + (x - a) % p
    have hy : 32 ≤ y := (Nat.le_div_iff_mul_le hp0).mpr (by
      rw [mul_comm]; omega)
    have hy' : y ≤ U := (Nat.div_le_iff_le_mul_add_pred hp0).mpr (by omega)
    have hr : r ≤ a + p - 1 := by
      have := Nat.mod_lt (x - a) hp0
      dsimp [r]; omega
    obtain ⟨T, hT, hsT⟩ := hcov y hy hy'
    obtain ⟨R, hR, hsR⟩ := hres r (Nat.le_add_right _ _) hr
    have hdis : Disjoint R (T.image (p * ·)) := by
      rw [Finset.disjoint_left]
      rintro d hd hd'
      obtain ⟨d', -, rfl⟩ := Finset.mem_image.mp hd'
      exact (hD _ (hR hd)).2 (dvd_mul_right p d')
    refine ⟨R ∪ T.image (p * ·), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · have hdvd := (hD _ (hR hd)).1
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdvd p,
          (Nat.le_of_dvd hm hdvd).trans_lt (lt_mul_of_one_lt_right hm hp)⟩
      · obtain ⟨d, hTd, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hT hTd)
        rw [mul_comm m p]
        exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left p hdvd,
          Nat.mul_lt_mul_of_pos_left hlt hp0⟩
    · rw [Finset.sum_union hdis,
        Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h),
        ← Finset.mul_sum, hsR, hsT]
      have h := Nat.div_add_mod (x - a) p
      dsimp [y, r]
      omega

private def number (ps : List ℕ) (f : ℕ → ℕ) : ℕ := (ps.map fun p => p ^ f p).prod

private theorem number_extra {ps : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ p ∈ ps, 1 ≤ f p) :
    ∃ extra : List ℕ, (∀ p ∈ extra, p ∈ ps) ∧ number ps f = ps.prod * extra.prod := by
  induction ps with
  | nil => exact ⟨[], by simp, by simp [number]⟩
  | cons p ps ih =>
    obtain ⟨extra, hmem, hnum⟩ := ih (fun q hq => hf q (by simp [hq]))
    refine ⟨List.replicate (f p - 1) p ++ extra, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · have : q = p := List.eq_of_mem_replicate hq
        simp [this]
      · simp [hmem q hq]
    · have hp := hf p (by simp)
      simp only [number, List.map_cons, List.prod_cons, List.prod_append,
        List.prod_replicate] at *
      rw [hnum, ← show p ^ (f p - 1 + 1) = p ^ f p by rw [Nat.sub_add_cancel hp],
        pow_succ]
      ac_rfl

private theorem cover_core_mul {ps : List ℕ} {M : ℕ}
    (hM : 3 * ps.prod = M) (hmin : 960000 ≤ M)
    (hp : ∀ p ∈ ps, 1 < p ∧ p ≤ 130)
    (hbase : Covered M.properDivisors 32 (M / 3))
    (hres : ∀ p ∈ ps, checkResidues (3 :: ps) p = true) :
    ∀ extra : List ℕ, (∀ p ∈ extra, p ∈ ps) →
      Covered (M * extra.prod).properDivisors 32 (M * extra.prod / 3) := by
  intro extra he
  induction extra with
  | nil => simpa using hbase
  | cons p extra ih =>
    let m := M * extra.prod
    have hp' := hp p (he p (by simp))
    have htail : ∀ q ∈ extra, 1 < q := fun q hq => (hp q (he q (by simp [hq]))).1
    have hprod : 0 < extra.prod := List.prod_pos fun q hq => by have := htail q hq; omega
    have hm : M ≤ m := Nat.le_mul_of_pos_right _ hprod
    obtain ⟨a, ha, D, hD, hcv⟩ := checkResidues_sound (hres p (he p (by simp)))
    have hd : ∀ d ∈ D, d ∣ m ∧ ¬ p ∣ d := by
      intro d hd
      obtain ⟨hdvd, hfree⟩ := hD d hd
      change d ∣ 3 * ps.prod at hdvd
      rw [hM] at hdvd
      exact ⟨hdvd.trans (dvd_mul_right _ _), hfree⟩
    have hstep : p * 32 + a ≤ m / 3 := by omega
    have hcov := cover_mul (show 0 < m by omega) hp'.1 hstep hd hcv
      (ih (fun q hq => he q (by simp [hq])))
    have hthree : 3 ∣ m := by
      exact (hM ▸ dvd_mul_right 3 ps.prod).trans (dvd_mul_right _ _)
    have hm' : M * (p :: extra).prod = m * p := by simp [m]; ac_rfl
    have hquot : m * p / 3 = p * (m / 3) := by
      rw [mul_comm m p, Nat.mul_div_assoc _ hthree]
    simpa only [hm', hquot] using hcov

private theorem abundant_sigma {n : ℕ} (h : n.Abundant) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h

private theorem proper_sigma {n d : ℕ} (hprim : ∀ a ∈ n.properDivisors, a.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hd' := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hd'
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private theorem sigma_mul_pow {m t : ℕ} (ht : t.Prime) (hct : t.Coprime m) (k : ℕ) :
    sigma 1 (m * t ^ (k + 1)) = sigma 1 m + t * sigma 1 (m * t ^ k) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hct.symm.pow_right (k + 1)),
    isMultiplicative_sigma.map_mul_of_coprime (hct.symm.pow_right k),
    sigma_prime_pow_succ ht]
  ring

private theorem sigma_prime_pow_le {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigma 1 (p ^ e) * (b - 1) ≤ p ^ e * b := by
  have hfrac : p * (b - 1) ≤ b * (p - 1) := by
    zify [show 1 ≤ b by omega, show 1 ≤ p by omega] at *
    nlinarith
  apply Nat.le_of_mul_le_mul_right (c := p - 1) ?_ (by have := hp.two_le; omega)
  calc
    _ = (sigma 1 (p ^ e) * (p - 1)) * (b - 1) := by ring
    _ ≤ (p ^ e * p) * (b - 1) :=
      Nat.mul_le_mul_right _ (sigma_prime_pow_mul_pred_lt hp e).le
    _ = p ^ e * (p * (b - 1)) := by ring
    _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ hfrac
    _ = _ := by ring

/-- Abundance of an extension by a prime power bounds the last prime
by the defect of the core. -/
private theorem core_bound {m t f : ℕ} (ht : t.Prime) (hct : t.Coprime m)
    (ha : 2 * (m * t ^ f) < sigma 1 (m * t ^ f)) :
    (2 * m - sigma 1 m) * (t - 1) < sigma 1 m := by
  have hpos : 0 < t - 1 := by have := ht.two_le; omega
  have h := Nat.mul_lt_mul_of_pos_right ha hpos
  rw [isMultiplicative_sigma.map_mul_of_coprime (hct.symm.pow_right f)] at h
  have h' := Nat.mul_le_mul_left (sigma 1 m)
    (sigma_prime_pow_le ht ht.two_le le_rfl f)
  have he : 2 * m * (t - 1) < sigma 1 m * t := by
    apply Nat.lt_of_mul_lt_mul_right (a := t ^ f)
    calc
      _ = 2 * (m * t ^ f) * (t - 1) := by ring
      _ < sigma 1 m * sigma 1 (t ^ f) * (t - 1) := h
      _ = sigma 1 m * (sigma 1 (t ^ f) * (t - 1)) := by ring
      _ ≤ sigma 1 m * (t ^ f * t) := h'
      _ = _ := by ring
  rw [Nat.mul_sub_right_distrib]
  have hsub : sigma 1 m * (t - 1) = sigma 1 m * t - sigma 1 m := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hsub]
  have hle : sigma 1 m ≤ sigma 1 m * t :=
    Nat.le_mul_of_pos_right _ ht.pos
  have hcancel := Nat.sub_add_cancel hle
  have hspos : 0 < sigma 1 m := by
    by_contra! hzero
    have hz : sigma 1 m = 0 := by omega
    rw [hz, zero_mul] at he
    omega
  omega

private def checkPowers (t S : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, M, D =>
    let next := M * t
    let scaled := D * t
    if limit ≤ next then true
    else if scaled ≤ S then decide (scaled = S ∨ scaled + 32 ≤ S)
    else checkPowers t S fuel next (scaled - S)

private theorem checkPowers_sound {m n t f : ℕ} (ht : t.Prime) (hct : t.Coprime m)
    (hm : 0 < m) (hn : n = m * t ^ f) (hsize : n < limit) (ha : 2 * n < sigma 1 n)
    (hprim : ∀ a ∈ n.properDivisors, a.Deficient) :
    ∀ fuel {k D}, k < f → D + sigma 1 (m * t ^ k) = 2 * (m * t ^ k) →
      checkPowers t (sigma 1 m) fuel (m * t ^ k) D = true →
      32 ≤ sigma 1 n - 2 * n := by
  intro fuel
  induction fuel with
  | zero => intro k D hk hD h; simp [checkPowers] at h
  | succ fuel ih =>
    intro k D hk hD h
    have hn' : 0 < n := hn ▸ Nat.mul_pos hm (pow_pos ht.pos _)
    have hdiv : m * t ^ (k + 1) ∣ n := by
      rw [hn]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
    have hle := Nat.le_of_dvd hn' hdiv
    have hpow : m * t ^ k * t = m * t ^ (k + 1) := by rw [pow_succ, mul_assoc]
    have hrec : D * t + sigma 1 (m * t ^ (k + 1)) =
        sigma 1 m + 2 * (m * t ^ (k + 1)) := by
      rw [sigma_mul_pow ht hct, ← hpow]
      have h := congrArg (· * t) hD
      nlinarith only [h]
    simp only [checkPowers, hpow] at h
    split_ifs at h with hbig hs
    · omega
    · have heq : m * t ^ (k + 1) = n := by
        by_contra hne
        have hdef := proper_sigma hprim hdiv (lt_of_le_of_ne hle hne)
        omega
      rw [heq] at hrec
      simp only [decide_eq_true_eq] at h
      omega
    · have hk' : k + 1 < f := by
        by_contra hlt
        have hf : f = k + 1 := by omega
        have he : m * t ^ (k + 1) = n := by rw [hn, hf]
        rw [he] at hrec
        omega
      exact ih hk' (by omega) h

private theorem residue_excess {D S t : ℕ} (hD : 32 ≤ D)
    (hmod : S % D = 0 ∨ 32 ≤ S % D) (hs : D * t < S) :
    32 ≤ S - D * t := by
  have he : S - D * t + D * t = S := Nat.sub_add_cancel hs.le
  have hsame : S % D = (S - D * t) % D := by
    conv_lhs => rw [← he]
    exact Nat.add_mul_mod_self_left _ _ _
  rcases hmod with h | h
  · have hd : D ∣ S - D * t := Nat.dvd_of_mod_eq_zero (hsame ▸ h)
    exact hD.trans (Nat.le_of_dvd (by omega) hd)
  · exact h.trans (hsame.symm ▸ Nat.mod_le _ _)

/-- For exponent one a remainder modulo the defect suffices. For higher
exponents the deficient first extension and the abundancy ceiling determine
the only possible value of the last prime. -/
private def checkLeaf (b M S : ℕ) : Bool :=
  let D := 2 * M - S
  let t := S / D + 1
  decide (384 ≤ D) &&
    decide (S % D = 0 ∨ 32 ≤ S % D) &&
    (decide (t < b) || checkPowers t S 24 M D)

private theorem checkLeaf_sound {m n t f b : ℕ} (ht : t.Prime) (hct : t.Coprime m)
    (hm : 0 < m) (hn : n = m * t ^ f) (hsize : n < limit) (ha : 2 * n < sigma 1 n)
    (hprim : ∀ a ∈ n.properDivisors, a.Deficient) (hf : 1 ≤ f) (hbt : b ≤ t)
    (h : checkLeaf b m (sigma 1 m) = true) :
    384 ≤ 2 * m - sigma 1 m ∧ 32 ≤ sigma 1 n - 2 * n := by
  let S := sigma 1 m
  let D := 2 * m - S
  change (decide (384 ≤ D) && decide (S % D = 0 ∨ 32 ≤ S % D) &&
    (decide (S / D + 1 < b) || checkPowers (S / D + 1) S 24 m D)) = true at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hD : D + S = 2 * m := by dsimp [D]; omega
  refine ⟨h.1.1, ?_⟩
  by_cases he : f = 1
  · have hn' : n = m * t := by simpa [he] using hn
    have hs : sigma 1 n = S * (t + 1) := by
      rw [hn, he, isMultiplicative_sigma.map_mul_of_coprime (hct.symm.pow_right 1),
        sigma_one_prime_pow_one ht]
    have heq : sigma 1 n + D * t = S + 2 * n := by
      rw [hs, hn']
      have h' := congrArg (· * t) hD
      nlinarith only [h']
    have hbound := residue_excess (t := t) (show 32 ≤ D by have := h.1.1; omega) h.1.2
      (by omega : D * t < S)
    omega
  · have hdiv : m * t ∣ n := by
      rw [hn]
      exact Nat.mul_dvd_mul_left _ (by simpa using pow_dvd_pow t hf)
    have hlt : m * t < n := by
      rw [hn]
      exact Nat.mul_lt_mul_of_pos_left
        (by simpa using (pow_lt_pow_right₀ ht.one_lt (show 1 < f by omega))) hm
    have hs : sigma 1 (m * t) = S * (t + 1) := by
      rw [← pow_one t, isMultiplicative_sigma.map_mul_of_coprime (hct.symm.pow_right 1),
        sigma_one_prime_pow_one ht, pow_one]
    have hdef := proper_sigma hprim hdiv hlt
    rw [hs] at hdef
    have hhigh : S < D * t := by
      have h' := congrArg (· * t) hD
      nlinarith only [h', hdef]
    have hlow : D * (t - 1) < S := core_bound ht hct (hn ▸ ha)
    have hpos : 0 < D := by have := h.1.1; omega
    have h1 := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [mul_comm] using hhigh)
    have h2 := (Nat.le_div_iff_mul_le hpos).mpr (by simpa [mul_comm] using hlow.le)
    have ht' : S / D + 1 = t := by omega
    rcases h.2 with hlow | hcheck
    · omega
    · rw [ht'] at hcheck
      apply checkPowers_sound ht hct hm hn hsize ha hprim 24 (k := 0) (D := D) (by omega)
      · simpa [S] using hD
      · simpa [S] using hcheck

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e * p + 1

private theorem powerSum_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    powerSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, ih, sigma_prime_pow_succ hp]

private theorem coprime_number {k : ℕ} {ps : List ℕ} {v : ℕ → ℕ}
    (h : ∀ p ∈ ps, k.Coprime p) : k.Coprime (number ps v) := by
  induction ps with
  | nil => simp [number]
  | cons p ps ih =>
    exact ((h p (by simp)).pow_right _).mul_right (ih fun q hq => h q (by simp [hq]))

private theorem sigma_number {ps : List ℕ} {v : ℕ → ℕ}
    (hpw : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, p.Prime) :
    sigma 1 (number ps v) = (ps.map fun p => powerSum p (v p)).prod := by
  induction ps with
  | nil => simp [number]
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hpp := hp p (by simp)
    have hpr : ∀ q ∈ ps, q.Prime := fun q hq => hp q (by simp [hq])
    have hc : p.Coprime (number ps v) := coprime_number fun q hq =>
      (Nat.coprime_primes hpp (hpr q hq)).mpr (hhead q hq).ne
    change sigma 1 (p ^ v p * number ps v) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _), ih htail hpr,
      ← powerSum_sigma hpp]
    rfl

private theorem sigma_context {M : ℕ} {ps : List ℕ} {v : ℕ → ℕ}
    (hpw : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ∀ p ∈ ps, p.Coprime M) :
    sigma 1 (M * number ps v) = sigma 1 M * (ps.map fun p => powerSum p (v p)).prod := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprime_number fun p h => (hc p h).symm),
    sigma_number hpw hp]

private def predProduct (ps : List ℕ) : ℕ := (ps.map (· - 1)).prod

private theorem predProduct_pos {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) :
    0 < predProduct ps := by
  apply List.prod_pos
  intro d hd
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hd
  have := (hp p hp').two_le
  omega

private theorem powerSum_upper {ps : List ℕ} {v : ℕ → ℕ} (hp : ∀ p ∈ ps, p.Prime) :
    (ps.map fun p => powerSum p (v p)).prod * predProduct ps ≤ number ps v * ps.prod := by
  induction ps with
  | nil => simp [number, predProduct]
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, predProduct, number] at *
    calc
      _ = (powerSum p (v p) * (p - 1)) *
          ((ps.map fun p => powerSum p (v p)).prod * (ps.map (· - 1)).prod) := by ring
      _ ≤ (p ^ v p * p) * ((ps.map fun p => p ^ v p).prod * ps.prod) :=
        Nat.mul_le_mul (by
          rw [powerSum_sigma (hp p (by simp))]
          exact (sigma_prime_pow_mul_pred_lt (hp p (by simp)) _).le)
          (ih fun q hq => hp q (by simp [hq]))
      _ = _ := by ring

private def lowerNumber : List ℕ → ℕ → ℕ
  | [], _ => 1
  | p :: ps, e => p ^ e * ps.prod

private def lowerSum : List ℕ → ℕ → ℕ
  | [], _ => 1
  | p :: ps, e => powerSum p e * (ps.map (· + 1)).prod

private def headLower (v : ℕ → ℕ) (e : ℕ) : List ℕ → Prop
  | [] => True
  | p :: _ => e ≤ v p

private theorem minimum_spec {M : ℕ} {ps : List ℕ} {v : ℕ → ℕ} {e : ℕ}
    (hpw : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ∀ p ∈ ps, p.Coprime M)
    (hv : ∀ p ∈ ps, 1 ≤ v p) (he : headLower v e ps) :
    M * lowerNumber ps e ∣ M * number ps v ∧
      sigma 1 (M * lowerNumber ps e) = sigma 1 M * lowerSum ps e := by
  cases ps with
  | nil => simp [number, lowerNumber, lowerSum]
  | cons p ps =>
    have hpp := hp p (by simp)
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hpr : ∀ q ∈ ps, q.Prime := fun q hq => hp q (by simp [hq])
    have hcop : ∀ q ∈ ps, q.Coprime (M * p ^ e) := fun q hq =>
      (hc q (by simp [hq])).mul_right
        (((Nat.coprime_primes (hpr q hq) hpp).mpr (hhead q hq).ne.symm).pow_right e)
    have hbase : ps.prod ∣ number ps v := by
      obtain ⟨extra, -, h⟩ := number_extra (ps := ps) (fun q hq => hv q (by simp [hq]))
      rw [h]
      exact dvd_mul_right _ _
    constructor
    · exact Nat.mul_dvd_mul_left M (Nat.mul_dvd_mul (pow_dvd_pow p he) hbase)
    · have hnum : number ps (fun _ => 1) = ps.prod := by simp [number]
      change sigma 1 (M * (p ^ e * ps.prod)) = sigma 1 M * lowerSum (p :: ps) e
      rw [← mul_assoc, ← hnum, sigma_context htail hpr hcop,
        isMultiplicative_sigma.map_mul_of_coprime ((hc p (by simp)).symm.pow_right _),
        ← powerSum_sigma hpp]
      simp only [lowerSum, mul_assoc]
      congr 2
      apply congrArg List.prod
      exact List.map_congr_left fun q hq => by
        rw [powerSum_sigma (hpr q hq), sigma_one_prime_pow_one (hpr q hq)]

/-- Fix the next exponent, or increase its lower bound. Size, deficiency
of the minimum core, and an abundancy ceiling bound the search. -/
private def checkCores (b : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, M, S, ps, e =>
    let N := M * lowerNumber ps e
    let T := S * lowerSum ps e
    let u := S * ps.prod
    let v := M * predProduct ps
    if limit ≤ N * b || 2 * N ≤ T || u * b ≤ 2 * v * (b - 1) then true
    else if 384 * v + N * u ≤ 2 * N * v && 32 ≤ (2 * N).gcd S then true
    else match ps with
    | [] => checkLeaf b M S
    | p :: qs =>
      checkCores b fuel (M * p ^ e) (S * powerSum p e) qs 1 &&
        checkCores b fuel M S ps (e + 1)

private theorem checkCores_sound {m n t f b : ℕ} (ht : t.Prime) (hct : t.Coprime m)
    (hm : 0 < m) (hn : n = m * t ^ f) (hsize : n < limit) (ha : 2 * n < sigma 1 n)
    (hprim : ∀ a ∈ n.properDivisors, a.Deficient) (hf : 1 ≤ f) (hb : 2 ≤ b) (hbt : b ≤ t) :
    ∀ fuel {M S ps e} {v : ℕ → ℕ}, 0 < M → S = sigma 1 M → m = M * number ps v →
      ps.Pairwise (· < ·) → (∀ p ∈ ps, p.Prime) → (∀ p ∈ ps, p.Coprime M) →
      (∀ p ∈ ps, 1 ≤ v p) → headLower v e ps → checkCores b fuel M S ps e = true →
      384 ≤ 2 * m - sigma 1 m ∧ 32 ≤ sigma 1 n - 2 * n := by
  have htPow : t ≤ t ^ f := by simpa using Nat.pow_le_pow_right (by have := ht.two_le; omega) hf
  have hm_dvd : m ∣ n := hn ▸ dvd_mul_right _ _
  have hm_lt : m < n := by rw [hn]; exact lt_mul_of_one_lt_right hm (ht.one_lt.trans_le htPow)
  have hn_pos : 0 < n := hm.trans hm_lt
  have hnsig : sigma 1 n = sigma 1 m * sigma 1 (t ^ f) := by
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime (hct.symm.pow_right _)]
  intro fuel
  induction fuel with
  | zero =>
    intro M S ps e v hM hS hnum hpw hp hc hv he h
    simp [checkCores] at h
  | succ fuel ih =>
    intro M S ps e v hM hS hnum hpw hp hc hv he h
    let N := M * lowerNumber ps e
    let T := S * lowerSum ps e
    let u := S * ps.prod
    let w := M * predProduct ps
    obtain ⟨hdvd, hminSig⟩ := minimum_spec hpw hp hc hv he
    have hNdiv : N ∣ m := by rw [hnum]; exact hdvd
    have hNle := Nat.le_of_dvd hm hNdiv
    have hNsig : sigma 1 N = T := by simpa only [N, T, hS] using hminSig
    have hW : 0 < w := Nat.mul_pos hM (predProduct_pos hp)
    have hUpper : sigma 1 m * w ≤ m * u := by
      rw [hnum, sigma_context hpw hp hc, ← hS]
      dsimp [w, u]
      calc
        _ = (S * M) * ((ps.map fun p => powerSum p (v p)).prod * predProduct ps) := by ring
        _ ≤ (S * M) * (number ps v * ps.prod) := Nat.mul_le_mul_left _ (powerSum_upper hp)
        _ = _ := by ring
    simp only [checkCores] at h
    split_ifs at h with hprune hg
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hprune
      rcases hprune with (hbig | hbad) | hlow
      · have hb' : b ≤ t ^ f := hbt.trans htPow
        have hle : N * b ≤ n := hn ▸ Nat.mul_le_mul hNle hb'
        exact (hsize.not_ge (hbig.trans hle)).elim
      · have hdef := proper_sigma hprim (hNdiv.trans hm_dvd) (hNle.trans_lt hm_lt)
        rw [hNsig] at hdef
        exact (hdef.not_ge hbad).elim
      · have hcap := sigma_prime_pow_le ht hb hbt f
        have hw : 0 < w * (b - 1) := Nat.mul_pos hW (by omega)
        have hbad : sigma 1 n * (w * (b - 1)) ≤ 2 * n * (w * (b - 1)) := by
          calc
            _ = (sigma 1 m * w) * (sigma 1 (t ^ f) * (b - 1)) := by rw [hnsig]; ring
            _ ≤ (m * u) * (t ^ f * b) := Nat.mul_le_mul hUpper hcap
            _ = n * (u * b) := by rw [hn]; ring
            _ ≤ n * (2 * w * (b - 1)) := Nat.mul_le_mul_left _ hlow
            _ = _ := by ring
        exact ((Nat.mul_lt_mul_of_pos_right ha hw).not_ge hbad).elim
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      change 384 * w + N * u ≤ 2 * N * w ∧ 32 ≤ (2 * N).gcd S at hg
      have hg' : 384 * w ≤ N * (2 * w - u) := by
        rw [Nat.mul_sub_left_distrib, show N * (2 * w) = 2 * N * w by ring]
        exact Nat.le_sub_of_add_le hg.1
      have hscale : 384 * w ≤ 2 * m * w - m * u := by
        have h := hg'.trans (Nat.mul_le_mul_right (2 * w - u) hNle)
        rwa [Nat.mul_sub_left_distrib, show m * (2 * w) = 2 * m * w by ring] at h
      have hdef : sigma 1 m + 384 ≤ 2 * m := by
        apply Nat.le_of_mul_le_mul_right (c := w) ?_ hW
        rw [add_mul]
        omega
      have hGdvd₁ : (2 * N).gcd S ∣ 2 * n :=
        (Nat.gcd_dvd_left _ _).trans (Nat.mul_dvd_mul_left _ (hNdiv.trans hm_dvd))
      have hGdvd₂ : (2 * N).gcd S ∣ sigma 1 n := by
        have hSdvd : S ∣ sigma 1 m := by rw [hnum, sigma_context hpw hp hc, ← hS]; exact dvd_mul_right _ _
        exact (Nat.gcd_dvd_right _ _).trans (hSdvd.trans (hnsig ▸ dvd_mul_right _ _))
      exact ⟨by omega, hg.2.trans (Nat.le_of_dvd (by omega) (Nat.dvd_sub hGdvd₂ hGdvd₁))⟩
    · cases ps with
      | nil =>
        have hEq : m = M := by simpa [number] using hnum
        rw [hS, ← hEq] at h
        exact checkLeaf_sound ht hct hm hn hsize ha hprim hf hbt h
      | cons p qs =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
        have hpp := hp p (by simp)
        have hp' : ∀ q ∈ qs, q.Prime := fun q hq => hp q (by simp [hq])
        have hc' : ∀ q ∈ qs, q.Coprime M := fun q hq => hc q (by simp [hq])
        have hv' : ∀ q ∈ qs, 1 ≤ v q := fun q hq => hv q (by simp [hq])
        change e ≤ v p at he
        by_cases heq : v p = e
        · apply ih (v := v) (Nat.mul_pos hM (pow_pos hpp.pos _)) _ _ htail hp'
            (fun q hq => (hc' q hq).mul_right
              (((Nat.coprime_primes (hp' q hq) hpp).mpr (hhead q hq).ne.symm).pow_right _))
            hv' _ h.1
          · rw [hS, powerSum_sigma hpp, isMultiplicative_sigma.map_mul_of_coprime
              ((hc p (by simp)).symm.pow_right _)]
          · rw [hnum]
            change M * (p ^ v p * number qs v) = _
            rw [heq, mul_assoc]
          · cases qs with
            | nil => trivial
            | cons q qs => exact hv' q (by simp)
        · exact ih hM hS hnum hpw hp hc hv (show e + 1 ≤ v p by omega) h.2

private theorem finish {m n t f : ℕ} (ht : t.Prime) (hct : t.Coprime m)
    (hmin : 960000 ≤ m) (hthree : 3 ∣ m) (ht6 : 6 ≤ t) (hf : 1 ≤ f)
    (hn : n = m * t ^ f) (ha : n.Abundant)
    (hprim : ∀ a ∈ n.properDivisors, a.Deficient)
    (hdefect : 384 ≤ 2 * m - sigma 1 m) (hexcess : 32 ≤ sigma 1 n - 2 * n)
    (hcov : Covered m.properDivisors 32 (m / 3)) : n.Pseudoperfect := by
  have hm : 0 < m := by omega
  have hab := abundant_sigma ha
  have hdiv : m * t ∣ n := by
    rw [hn]
    exact Nat.mul_dvd_mul_left _ (by simpa using pow_dvd_pow t hf)
  have hdef := proper_sigma hprim ((dvd_mul_right m t).trans hdiv)
    ((lt_mul_of_one_lt_right hm ht.one_lt).trans_le (Nat.le_of_dvd ha.pos hdiv))
  have hbound := core_bound ht hct (hn ▸ hab)
  have hsmall : 384 * (t - 1) < sigma 1 m :=
    (Nat.mul_le_mul_right _ hdefect).trans_lt hbound
  have hstep : t * 32 + 32 ≤ m / 3 := by omega
  have hres : Covered m.properDivisors 32 (32 + t - 1) :=
    cover_mono hcov Subset.rfl le_rfl (by omega)
  have hd : ∀ d ∈ m.properDivisors, d ∣ m ∧ ¬ t ∣ d := by
    intro d hd
    have hdvd := (Nat.mem_properDivisors.mp hd).1
    exact ⟨hdvd, fun h => (ht.coprime_iff_not_dvd.mp hct) (h.trans hdvd)⟩
  have hcov' := cover_mul hm ht.one_lt hstep hd hres hcov
  have h6 := Nat.mul_le_mul_right (m / 3) ht6
  have hquot : 3 * (m / 3) = m := Nat.mul_div_cancel' hthree
  have hE : sigma 1 n - 2 * n < sigma 1 m := by
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, (Nat.sub_add_cancel hf).symm⟩
    have hdiv' : m * t ^ k ∣ n := by
      rw [hn]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
    have hmul : n = m * t ^ k * t := by rw [hn, pow_succ, mul_assoc]
    have hlt : m * t ^ k < n := hmul ▸ lt_mul_of_one_lt_right
      (Nat.mul_pos hm (pow_pos ht.pos _)) ht.one_lt
    have hd' := proper_sigma hprim hdiv' hlt
    have hsig : sigma 1 n = sigma 1 m + t * sigma 1 (m * t ^ k) := by
      rw [hn, sigma_mul_pow ht hct]
    have hstrict : t * sigma 1 (m * t ^ k) < 2 * n := by
      calc
        _ < t * (2 * (m * t ^ k)) := Nat.mul_lt_mul_of_pos_left hd' ht.pos
        _ = _ := by rw [hmul]; ring
    omega
  have hind : sigma 1 n - 2 * n ≤ t * (m / 3) := by omega
  obtain ⟨A, hA, hs⟩ := hcov' _ hexcess hind
  have hA' := hA.trans (properDivisors_mono ha.pos hdiv)
  refine ⟨ha.pos, n.properDivisors \ A, Finset.sdiff_subset, ?_⟩
  have hcomp := Finset.sum_sdiff hA' (f := fun d : ℕ => d)
  have hsum : sigma 1 n = (∑ d ∈ n.properDivisors, d) + n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private theorem floor_product_bound {bs ps : List ℕ} {v : ℕ → ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p ∧ p.Prime) bs ps) :
    (ps.map fun p => powerSum p (v p)).prod * predProduct bs ≤ number ps v * bs.prod := by
  induction h with
  | nil => simp [number, predProduct]
  | @cons b p bs ps hp _ ih =>
    simp only [List.map_cons, List.prod_cons, predProduct, number] at *
    calc
      _ = (powerSum p (v p) * (b - 1)) *
          ((ps.map fun p => powerSum p (v p)).prod * (bs.map (· - 1)).prod) := by ring
      _ ≤ (p ^ v p * b) * ((ps.map fun p => p ^ v p).prod * bs.prod) :=
        Nat.mul_le_mul (by
          rw [powerSum_sigma hp.2.2]
          exact sigma_prime_pow_le hp.2.2 hp.1 hp.2.1 _) ih
      _ = _ := by ring

private theorem floor_product_pos {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p ∧ p.Prime) bs ps) :
    0 < predProduct bs := by
  induction h with
  | nil => decide
  | @cons b p bs ps hbp _ ih =>
    have hb := hbp.1
    exact Nat.mul_pos (by omega : 0 < b - 1) ih

private theorem abundance_ceiling {n : ℕ} {bs ps : List ℕ} {v : ℕ → ℕ}
    (ha : n.Abundant) (hn : n = 3 * number ps v)
    (hpw : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ∀ p ∈ ps, p.Coprime 3)
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p ∧ p.Prime) bs ps) :
    2 * (3 * predProduct bs) < 4 * bs.prod := by
  have hpos := floor_product_pos h
  have hsig : sigma 1 n = 4 * (ps.map fun p => powerSum p (v p)).prod := by
    rw [hn, sigma_context hpw hp hc, show sigma 1 3 = 4 by decide +kernel]
  have hUpper : sigma 1 n * (3 * predProduct bs) ≤ n * (4 * bs.prod) := by
    rw [hsig, hn]
    calc
      _ = 12 * ((ps.map fun p => powerSum p (v p)).prod * predProduct bs) := by ring
      _ ≤ 12 * (number ps v * bs.prod) := Nat.mul_le_mul_left _ (floor_product_bound h)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc
    _ = 2 * n * (3 * predProduct bs) := by ring
    _ < sigma 1 n * (3 * predProduct bs) :=
      Nat.mul_lt_mul_of_pos_right (abundant_sigma ha) (by positivity)
    _ ≤ _ := hUpper

private theorem number_sorted {n : ℕ} (hn : n ≠ 0) :
    number n.primeFactors.sort n.factorization = n := by
  unfold number
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private def pairs : List (ℕ × ℕ) :=
  [(13,17), (13,19), (13,23), (13,29), (13,31), (17,19), (17,23), (19,23)]

private theorem pair_mem {q r : ℕ} (hr : r.Prime) (hqr : q < r)
    (h : (q = 13 ∧ r ≤ 31) ∨ (q = 17 ∧ r ≤ 23) ∨ (q = 19 ∧ r = 23)) :
    (q, r) ∈ pairs := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩
  · have H : ∀ k ∈ Finset.Icc 14 31, k.Prime → (13, k) ∈ pairs := by decide +kernel
    exact H _ (Finset.mem_Icc.mpr ⟨by omega, h⟩) hr
  · have H : ∀ k ∈ Finset.Icc 18 23, k.Prime → (17, k) ∈ pairs := by decide +kernel
    exact H _ (Finset.mem_Icc.mpr ⟨by omega, h⟩) hr
  · decide

private def corePrimes (q r s : ℕ) : List ℕ := [7, 11, q, r, s]

private def tailFloor (s : ℕ) : ℕ :=
  (((List.range 16).map (fun i => s + i + 1)).find? fun p => decide p.Prime).getD (s + 1)

private theorem tailFloor_spec : ∀ s ∈ Finset.Icc 18 130,
    s + 1 ≤ tailFloor s ∧ ∀ t ∈ Finset.Ioo s (tailFloor s), ¬ t.Prime := by
  decide +kernel

private def supports (q r : ℕ) : List ℕ :=
  (List.range 131).filter fun s =>
    let bs := corePrimes q r s ++ [tailFloor s]
    decide (r < s ∧ s.Prime) && decide (2 * (3 * predProduct bs) < 4 * bs.prod)

private def verifyCore (q r s : ℕ) : Bool :=
  let ps := corePrimes q r s
  decide (960000 ≤ 3 * ps.prod) &&
    checkBase (3 :: ps) && ps.all (checkResidues (3 :: ps)) &&
    checkCores (tailFloor s) 64 3 4 ps 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem verified {q r : ℕ} (h : (q, r) ∈ pairs) :
    (supports q r).all (verifyCore q r) = true := by
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem branch {n q r s t : ℕ} (hsize : n < 10 ^ 21) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hs : n.primeFactors.sort = [3, 7, 11, q, r, s, t]) (he : n.factorization 3 = 1)
    (hqr : (q = 13 ∧ r ≤ 31) ∨ (q = 17 ∧ r ≤ 23) ∨ (q = 19 ∧ r = 23)) :
    n.Pseudoperfect := by
  let ps := corePrimes q r s
  let qs := ps ++ [t]
  let v := n.factorization
  have hsort : n.primeFactors.sort = 3 :: qs := hs
  have hprime (p : ℕ) (hp : p ∈ 3 :: qs) : p.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa [← hsort] using hp)
  have hdvd (p : ℕ) (hp : p ∈ 3 :: qs) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (by simpa [← hsort] using hp)
  have hval (p : ℕ) (hp : p ∈ 3 :: qs) : 1 ≤ v p :=
    (hprime p hp).factorization_pos_of_dvd ha.pos.ne' (hdvd p hp)
  have hpw : (3 :: qs).Pairwise (· < ·) := hsort ▸ n.primeFactors.sortedLT_sort.pairwise
  have ⟨h3, hqs⟩ := List.pairwise_cons.mp hpw
  have ⟨hps, _, hmix⟩ := List.pairwise_append.mp hqs
  have hpr (p : ℕ) (hp : p ∈ qs) : p.Prime := hprime p (by simp [hp])
  have hc (p : ℕ) (hp : p ∈ qs) : p.Coprime 3 :=
    (Nat.coprime_primes (hpr p hp) Nat.prime_three).mpr (h3 p hp).ne.symm
  have hfac : n = 3 * number qs v := by
    have h := number_sorted ha.pos.ne'
    rw [hsort] at h
    change 3 ^ v 3 * number qs v = n at h
    simpa [v, he] using h.symm
  have hr : r.Prime := hpr r (by simp [qs, ps, corePrimes])
  have hpS : s.Prime := hpr s (by simp [qs, ps, corePrimes])
  have ht : t.Prime := hpr t (by simp [qs])
  have hchain : q < r ∧ r < s ∧ s < t := by
    have h : [3,7,11,q,r,s,t].IsChain (· < ·) := hpw.isChain
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at h
    exact h.2.2.2
  obtain ⟨hqr', hrs, hst⟩ := hchain
  have hpair := pair_mem hr hqr' hqr
  have hpairs : ∀ x ∈ pairs, 13 ≤ x.1 ∧ 17 ≤ x.2 := by decide +kernel
  obtain ⟨hq13, hr17⟩ := hpairs (q,r) hpair
  have hSmax : s ≤ 130 := by
    by_contra! hbig
    have hF : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p ∧ p.Prime)
        [7,11,13,17,131,131] qs :=
      .cons ⟨by decide, le_rfl, Nat.prime_seven⟩
      (.cons ⟨by decide, le_rfl, by decide⟩
      (.cons ⟨by decide, hq13, hpr q (by simp [qs, ps, corePrimes])⟩
      (.cons ⟨by decide, hr17, hr⟩
      (.cons ⟨by decide, by omega, hpS⟩
      (.cons ⟨by decide, by omega, ht⟩ .nil)))))
    have hbad := abundance_ceiling ha hfac hqs hpr hc hF
    exact (by decide : ¬ (2 * (3 * predProduct [7,11,13,17,131,131]) <
      4 * ([7,11,13,17,131,131] : List ℕ).prod)) hbad
  obtain ⟨hlower, hnoPrime⟩ :=
    tailFloor_spec s (Finset.mem_Icc.mpr ⟨by omega, hSmax⟩)
  have hgap : tailFloor s ≤ t :=
    le_of_not_gt fun hlt => hnoPrime t (Finset.mem_Ioo.mpr ⟨hst, hlt⟩) ht
  have hF : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p ∧ p.Prime) (ps ++ [tailFloor s]) qs :=
    .cons ⟨by decide, le_rfl, Nat.prime_seven⟩
    (.cons ⟨by decide, le_rfl, by decide⟩
    (.cons ⟨by omega, le_rfl, hpr q (by simp [qs, ps, corePrimes])⟩
    (.cons ⟨hr.two_le, le_rfl, hr⟩
    (.cons ⟨hpS.two_le, le_rfl, hpS⟩
    (.cons ⟨by omega, hgap, ht⟩ .nil)))))
  have hsupport : s ∈ supports q r := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hrs, hpS⟩, abundance_ceiling ha hfac hqs hpr hc hF⟩
  have hcert := List.all_eq_true.mp (verified hpair) s hsupport
  change (decide (960000 ≤ 3 * ps.prod) && checkBase (3 :: ps) &&
    ps.all (checkResidues (3 :: ps)) && checkCores (tailFloor s) 64 3 4 ps 1) = true at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  obtain ⟨⟨⟨hmin, hbase⟩, hres⟩, hcheck⟩ := hcert
  let m := 3 * number ps v
  have hn : n = m * t ^ v t := by
    rw [hfac]
    simp [m, qs, number, List.map_append, List.prod_append, mul_assoc]
  have hmem {p : ℕ} (h : p ∈ ps) : p ∈ qs := List.mem_append_left _ h
  have hval' : ∀ p ∈ ps, 1 ≤ v p := fun p hp => hval p (by simp [hmem hp])
  have htval := hval t (by simp [qs])
  have hct : t.Coprime m :=
    (hc t (by simp [qs])).mul_right (coprime_number fun p hp =>
      (Nat.coprime_primes ht (hpr p (hmem hp))).mpr (hmix p hp t (by simp)).ne.symm)
  obtain ⟨extra, hextra, heq⟩ := number_extra hval'
  have hmEq : m = (3 * ps.prod) * extra.prod := by
    dsimp [m]
    rw [heq, mul_assoc]
  have hp' : ∀ p ∈ ps, 1 < p ∧ p ≤ 130 := by
    intro p hp
    have hp0 := (hpr p (hmem hp)).one_lt
    simp only [ps, corePrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
  have hextraPos : 0 < extra.prod :=
    List.prod_pos fun p hp => by have := (hp' p (hextra p hp)).1; omega
  have hmmin : 960000 ≤ m := by
    rw [hmEq]
    exact hmin.trans (Nat.le_mul_of_pos_right _ hextraPos)
  have hmthree : 3 ∣ m := dvd_mul_right _ _
  have hcov : Covered m.properDivisors 32 (m / 3) := by
    rw [hmEq]
    exact cover_core_mul (ps := ps) rfl hmin hp' (checkBase_sound hbase) hres extra hextra
  have ⟨hdefect, hexcess⟩ :=
    checkCores_sound ht hct (by omega : 0 < m) hn hsize (abundant_sigma ha) hprim
      htval (by omega) hgap 64 (ps := ps) (e := 1) (by decide : 0 < 3)
      (by decide +kernel : 4 = sigma 1 3) rfl hps
      (fun p hp => hpr p (hmem hp)) (fun p hp => hc p (hmem hp)) hval'
      (hval' 7 (by simp [ps, corePrimes])) hcheck
  exact finish ht hct hmmin hmthree (by omega) htval hn ha hprim hdefect hexcess hcov

end OMA.OddWeirdSevenThreeOne

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro n q r s t hsize _ ha hprim hs he hqr _
  exact OMA.OddWeirdSevenThreeOne.branch hsize ha hprim hs he hqr
