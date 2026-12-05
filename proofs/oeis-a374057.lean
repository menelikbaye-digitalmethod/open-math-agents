import OMAStatements.S_oeis_a374057
import Mathlib

open OMA.S_oeis_a374057
open Finset BigOperators

namespace A374057Proof

/-! ## Section 1: Divisor sums, full practicality, gap obstruction, and Bertrand chains -/

def divSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

lemma divSum_one : divSum 1 = 1 := by
  simp [divSum]

lemma divSum_pos {n : ℕ} (hn : 0 < n) : 0 < divSum n := by
  unfold divSum
  exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

lemma self_le_divSum {n : ℕ} (hn : 0 < n) : n ≤ divSum n := by
  unfold divSum
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn.ne')

lemma divSum_prime {p : ℕ} (hp : p.Prime) : divSum p = p + 1 := by
  rw [divSum, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  omega

lemma divSum_prime_pow {p k : ℕ} (hp : p.Prime) :
    divSum (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [divSum, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

lemma divSum_two_pow (k : ℕ) : divSum (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [divSum_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add 1 (k + 1)
  simpa using Nat.eq_sub_of_add_eq h

lemma divSum_mul_of_coprime {a b : ℕ} (h : a.Coprime b) :
    divSum (a * b) = divSum a * divSum b := by
  simp only [divSum]
  have h1 := Nat.divisors_mul a b
  rw [h1]
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) := by
    intro ⟨x1, y1⟩ hxy1 ⟨x2, y2⟩ hxy2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hxy1 hxy2
    have hcx : x1.Coprime y2 := h.coprime_dvd_left hxy1.1.1 |>.coprime_dvd_right hxy2.2.1
    have hcy : x2.Coprime y1 := h.coprime_dvd_left hxy2.1.1 |>.coprime_dvd_right hxy1.2.1
    have h12 : x1 ∣ x2 := hcx.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right x1 y1)
    have h21 : x2 ∣ x1 := hcy.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right x2 y2)
    have hx : x1 = x2 := Nat.dvd_antisymm h12 h21
    subst hx
    have hxpos : 0 < x1 := Nat.pos_of_dvd_of_pos hxy1.1.1 (Nat.pos_of_ne_zero hxy1.1.2)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hxpos heq)
  rw [← Finset.image_mul_product, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]

/-- Every `m ≤ divSum n` is a sum of distinct divisors of `n`. -/
def FullPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m ≤ divSum n, ∃ s ⊆ n.divisors, ∑ i ∈ s, i = m

lemma FullPractical.practical {n : ℕ} (h : FullPractical n) : Practical n :=
  ⟨h.1, fun m hm => h.2 m (le_trans hm (self_le_divSum h.1))⟩

lemma fullPractical_one : FullPractical 1 := by
  refine ⟨Nat.one_pos, fun m hm => ?_⟩
  rw [divSum_one] at hm
  interval_cases m
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

lemma representable_union_mul {S T : Finset ℕ} {A B p : ℕ}
    (hS : ∀ m ≤ A, ∃ s ⊆ S, ∑ i ∈ s, i = m)
    (hT : ∀ m ≤ B, ∃ t ⊆ T, ∑ i ∈ t, i = m)
    (hp : 0 < p) (hle : p ≤ A + 1)
    (hdisj : Disjoint S (T.image (p * ·))) :
    ∀ m ≤ A + p * B, ∃ u ⊆ S ∪ T.image (p * ·), ∑ i ∈ u, i = m := by
  intro m hm
  by_cases hdiv : m / p ≤ B
  · obtain ⟨s, hs, hsum_s⟩ := hS (m % p) (by have := Nat.mod_lt m hp; omega)
    obtain ⟨t, ht, hsum_t⟩ := hT (m / p) hdiv
    refine ⟨s ∪ t.image (p * ·), Finset.union_subset_union hs (Finset.image_subset_image ht), ?_⟩
    have hd : Disjoint s (t.image (p * ·)) :=
      hdisj.mono hs (Finset.image_subset_image ht)
    rw [Finset.sum_union hd, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp hxy),
      ← Finset.mul_sum, hsum_s, hsum_t]
    have := Nat.div_add_mod m p
    omega
  · have hq : p * B ≤ m := by
      have h1 : B + 1 ≤ m / p := by omega
      have h2 : p * B + p ≤ p * (m / p) := by
        have := Nat.mul_le_mul_left p h1
        linarith
      have h3 := Nat.mul_div_le m p
      omega
    obtain ⟨s, hs, hsum_s⟩ := hS (m - p * B) (by omega)
    obtain ⟨t, ht, hsum_t⟩ := hT B (le_refl B)
    refine ⟨s ∪ t.image (p * ·), Finset.union_subset_union hs (Finset.image_subset_image ht), ?_⟩
    have hd : Disjoint s (t.image (p * ·)) :=
      hdisj.mono hs (Finset.image_subset_image ht)
    rw [Finset.sum_union hd, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp hxy),
      ← Finset.mul_sum, hsum_s, hsum_t]
    omega

lemma fullPractical_mul_prime_pow {n p e : ℕ} (hn : FullPractical n) (hp : p.Prime)
    (hcop : n.Coprime p) (hle : p ≤ divSum n + 1) :
    FullPractical (n * p ^ e) := by
  induction e with
  | zero => simpa using hn
  | succ k ih =>
    have hpos : 0 < n * p ^ (k + 1) := Nat.mul_pos hn.1 (pow_pos hp.pos _)
    refine ⟨hpos, ?_⟩
    have hdisj : Disjoint n.divisors ((n * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      obtain ⟨x, _, rfl⟩ := hd2
      rw [Nat.mem_divisors] at hd1
      have hpn : p ∣ n := dvd_trans (dvd_mul_right p x) hd1.1
      have hgcd := Nat.dvd_gcd hpn (dvd_refl p)
      rw [hcop.gcd_eq_one] at hgcd
      exact hp.not_dvd_one hgcd
    have hsub : n.divisors ∪ (n * p ^ k).divisors.image (p * ·) ⊆ (n * p ^ (k + 1)).divisors := by
      intro d hd
      rw [Finset.mem_union, Finset.mem_image] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, hpos.ne'⟩
      rcases hd with hd | ⟨x, hx, rfl⟩
      · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hd) _
      · have hx' := Nat.dvd_of_mem_divisors hx
        have : p * x ∣ p * (n * p ^ k) := mul_dvd_mul_left p hx'
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using this
    have hsum : divSum (n * p ^ (k + 1)) = divSum n + p * divSum (n * p ^ k) := by
      rw [divSum_mul_of_coprime (hcop.pow_right _), divSum_mul_of_coprime (hcop.pow_right _),
        divSum_prime_pow hp, divSum_prime_pow hp]
      have hgeom : ∑ i ∈ Finset.range (k + 2), p ^ i = 1 + p * ∑ i ∈ Finset.range (k + 1), p ^ i := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        have : ∀ x, p * p ^ x = p ^ (x + 1) := fun x => by rw [pow_succ']
        simp_rw [this]
        omega
      rw [hgeom]
      ring
    intro m hm
    rw [hsum] at hm
    obtain ⟨u, hu, hmu⟩ := representable_union_mul hn.2 ih.2 hp.pos hle hdisj m hm
    exact ⟨u, Finset.Subset.trans hu hsub, hmu⟩

lemma fullPractical_mul_prime {n p : ℕ} (hn : FullPractical n) (hp : p.Prime)
    (hcop : n.Coprime p) (hle : p ≤ divSum n + 1) :
    FullPractical (n * p) := by
  simpa using fullPractical_mul_prime_pow (e := 1) hn hp hcop hle

lemma fullPractical_two_pow (k : ℕ) : FullPractical (2 ^ k) := by
  simpa using fullPractical_mul_prime_pow (e := k) fullPractical_one Nat.prime_two
    (Nat.coprime_one_left 2) (by rw [divSum_one])

/-- Master obstruction: if `n = A * B` with `A > 0`, `B > 1`, and every prime factor of `B`
exceeds `divSum A + 1`, then `n` cannot represent `divSum A + 1`, hence `¬ Practical n`. -/
lemma not_practical_of_gap {A B : ℕ} (hA : 0 < A) (hB : 1 < B)
    (hgap : ∀ q, q.Prime → q ∣ B → divSum A + 1 < q) :
    ¬ Practical (A * B) := by
  intro ⟨_, hrep⟩
  obtain ⟨q0, hq0p, hq0d⟩ := Nat.exists_prime_and_dvd hB.ne'
  have hq0_gt : divSum A + 1 < q0 := hgap q0 hq0p hq0d
  have hq0_le_B : q0 ≤ B := Nat.le_of_dvd (by omega) hq0d
  have htarget_le : divSum A + 1 ≤ A * B := by
    have : 1 * (divSum A + 1) ≤ A * B := Nat.mul_le_mul hA (by omega)
    simpa using this
  obtain ⟨s, hs, hsum⟩ := hrep (divSum A + 1) htarget_le
  have hsubA : s ⊆ A.divisors := by
    intro d hd
    have hd_mem := hs hd
    have hd_dvd : d ∣ A * B := Nat.dvd_of_mem_divisors hd_mem
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
    have hd_le : d ≤ divSum A + 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    have hcop : d.Coprime B := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne
      have hr_d : r ∣ d := dvd_trans hrd (Nat.gcd_dvd_left d B)
      have hr_B : r ∣ B := dvd_trans hrd (Nat.gcd_dvd_right d B)
      have hr_gt : divSum A + 1 < r := hgap r hrp hr_B
      have hr_le : r ≤ d := Nat.le_of_dvd hd_pos hr_d
      omega
    exact Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_right hd_dvd, hA.ne'⟩
  have hle : ∑ i ∈ s, i ≤ divSum A := Finset.sum_le_sum_of_subset hsubA
  omega

/-- Inductive invariant ensuring `PrimPractical` is preserved when multiplying by primes `> P`. -/
def PrimGap (M P : ℕ) : Prop :=
  ∀ r, r.Prime → r ^ 2 ∣ M →
    ∃ A B, M / r = A * B ∧ 0 < A ∧ 1 < B ∧
      divSum A + 1 ≤ P ∧
      ∀ q, q.Prime → q ∣ B → divSum A + 1 < q

lemma PrimGap.primPractical {M P : ℕ} (hFP : FullPractical M) (hPG : PrimGap M P) :
    PrimPractical M := by
  refine ⟨hFP.practical, fun r hr hr2 => ?_⟩
  obtain ⟨A, B, heq, hA, hB, _, hgap⟩ := hPG r hr hr2
  rw [heq]
  exact not_practical_of_gap hA hB hgap

lemma PrimGap.mul_prime {M P q : ℕ} (hPG : PrimGap M P) (hfac : ∀ t, t.Prime → t ∣ M → t ≤ P)
    (hq : q.Prime) (hPq : P < q) :
    PrimGap (M * q) q := by
  intro r hr hr2
  have hq_ndvd : ¬ (q ∣ M) := fun h => by have := hfac q hq h; omega
  have hr_ne_q : r ≠ q := by
    intro heq; subst heq
    rw [sq] at hr2
    exact hq_ndvd ((mul_dvd_mul_iff_right hq.ne_zero).mp hr2)
  have hcop : (r ^ 2).Coprime q := (hr.coprime_iff_not_dvd.mpr fun h =>
    hr_ne_q ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)).pow_left 2
  have hr2M : r ^ 2 ∣ M := hcop.dvd_of_dvd_mul_right hr2
  have hrM : r ∣ M := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2M
  obtain ⟨A, B, heq, hA, hB, hAP, hgap⟩ := hPG r hr hr2M
  refine ⟨A, B * q, ?_, hA, ?_, le_trans hAP hPq.le, ?_⟩
  · rw [Nat.mul_div_right_comm hrM, heq, mul_assoc]
  · nlinarith [hq.one_lt]
  · intro t ht htBq
    rcases ht.dvd_mul.mp htBq with htB | htq
    · exact hgap t ht htB
    · have : t = q := (Nat.prime_dvd_prime_iff_eq ht hq).mp htq
      subst this; omega

lemma exists_primPractical_step {M P k : ℕ}
    (hFP : FullPractical M) (hPG : PrimGap M P) (hP2 : 2 ≤ P)
    (hfac : ∀ t, t.Prime → t ∣ M → t ≤ P)
    (hk_lo : 2 * M * P + 1 ≤ k) (hk_hi : k ≤ M * (divSum M + 1) + 1) :
    ∃ q, q.Prime ∧ P < q ∧ PrimPractical (M * q) ∧ k ≤ 2 * (M * q) ∧ M * q + M + 1 ≤ k := by
  set x := (k - 1) / (2 * M)
  have hMpos : 0 < M := hFP.1
  have hxP : P ≤ x := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : P * (2 * M) = 2 * M * P := by ring
    omega
  obtain ⟨q, hqp, hxq, hq2x⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  have hPq : P < q := lt_of_le_of_lt hxP hxq
  have hq_ne_2 : q ≠ 2 := by omega
  have hq_odd : q % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hqp with rfl | hodd
    · exact absurd rfl hq_ne_2
    · exact hodd
  have hq_le_2x1 : q ≤ 2 * x - 1 := by omega
  have h2Mx_le : 2 * M * x ≤ k - 1 := Nat.mul_div_le (k - 1) (2 * M)
  have hq_le_sig : q ≤ divSum M + 1 := by
    have h1 : M * (2 * x) ≤ M * (divSum M + 1) := by
      have : M * (2 * x) = 2 * M * x := by ring
      omega
    have h2 : 2 * x ≤ divSum M + 1 := Nat.le_of_mul_le_mul_left h1 hMpos
    omega
  have hcop : M.Coprime q := (hqp.coprime_iff_not_dvd.mpr fun h => by
    have := hfac q hqp h; omega).symm
  have hFP' : FullPractical (M * q) := fullPractical_mul_prime hFP hqp hcop hq_le_sig
  have hPG' : PrimGap (M * q) q := hPG.mul_prime hfac hqp hPq
  refine ⟨q, hqp, hPq, hPG'.primPractical hFP', ?_, ?_⟩
  · have hlt : k - 1 < 2 * M * (x + 1) := by
      have := Nat.lt_mul_div_succ (k - 1) (by omega : 0 < 2 * M)
      simpa [x, mul_comm, mul_assoc] using this
    have : 2 * M * (x + 1) ≤ 2 * (M * q) := by
      have : x + 1 ≤ q := hxq
      nlinarith
    omega
  · have h1 : M * q + M ≤ M * (2 * x) := by
      have : q + 1 ≤ 2 * x := by omega
      nlinarith
    have : M * (2 * x) = 2 * M * x := by ring
    omega

lemma exists_primPractical_chain {M P k : ℕ}
    (hFP : FullPractical M) (hPG : PrimGap M P) (hP2 : 2 ≤ P)
    (hfac : ∀ t, t.Prime → t ∣ M → t ≤ P)
    (h8 : 8 * P ^ 2 ≤ divSum M)
    (hk : 2 * M * P + 1 ≤ k) :
    ∃ D, 0 < D ∧ PrimPractical (M * D) ∧ k ≤ 2 * (M * D) ∧ M * D + M + 1 ≤ k ∧
      ∀ t, t.Prime → t ∣ D → P < t := by
  suffices h : ∀ n M P, n = k - M → FullPractical M → PrimGap M P → 2 ≤ P →
      (∀ t, t.Prime → t ∣ M → t ≤ P) → 8 * P ^ 2 ≤ divSum M → 2 * M * P + 1 ≤ k →
      ∃ D, 0 < D ∧ PrimPractical (M * D) ∧ k ≤ 2 * (M * D) ∧ M * D + M + 1 ≤ k ∧
        ∀ t, t.Prime → t ∣ D → P < t by
    exact h (k - M) M P rfl hFP hPG hP2 hfac h8 hk
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M P hn hFP hPG hP2 hfac h8 hk
    by_cases hhi : k ≤ M * (divSum M + 1) + 1
    · obtain ⟨q, hqp, hPq, hPP, h2, hsub⟩ :=
        exists_primPractical_step hFP hPG hP2 hfac hk hhi
      refine ⟨q, hqp.pos, hPP, h2, hsub, fun t ht htq => ?_⟩
      have : t = q := (Nat.prime_dvd_prime_iff_eq ht hqp).mp htq
      subst this; exact hPq
    · obtain ⟨q, hqp, hPq, hq2P⟩ := Nat.exists_prime_lt_and_le_two_mul P (by omega)
      have hq_le_sig : q ≤ divSum M + 1 := by nlinarith
      have hcop : M.Coprime q := (hqp.coprime_iff_not_dvd.mpr fun h => by
        have := hfac q hqp h; omega).symm
      have hFP' : FullPractical (M * q) := fullPractical_mul_prime hFP hqp hcop hq_le_sig
      have hPG' : PrimGap (M * q) q := hPG.mul_prime hfac hqp hPq
      have hfac' : ∀ t, t.Prime → t ∣ M * q → t ≤ q := by
        intro t ht htMq
        rcases ht.dvd_mul.mp htMq with htM | htq
        · exact le_trans (hfac t ht htM) hPq.le
        · exact Nat.le_of_dvd hqp.pos htq
      have h8' : 8 * q ^ 2 ≤ divSum (M * q) := by
        rw [divSum_mul_of_coprime hcop, divSum_prime hqp]
        have h1 : 8 * q ^ 2 ≤ 32 * P ^ 2 := by nlinarith
        have h2 : 32 * P ^ 2 ≤ 8 * P ^ 2 * (P + 2) := by nlinarith
        have h3 : 8 * P ^ 2 * (P + 2) ≤ divSum M * (q + 1) :=
          Nat.mul_le_mul h8 (by omega)
        omega
      have hk' : 2 * (M * q) * q + 1 ≤ k := by
        have h1 : 2 * (M * q) * q ≤ M * (8 * P ^ 2) := by
          have : 2 * q * q ≤ 8 * P ^ 2 := by nlinarith
          nlinarith
        have h2 : M * (8 * P ^ 2) ≤ M * divSum M := Nat.mul_le_mul_left M h8
        have h3 : M * divSum M ≤ M * (divSum M + 1) := Nat.mul_le_mul_left M (Nat.le_succ _)
        omega
      have hMlt : M < M * q := lt_mul_of_one_lt_right hFP.1 hqp.one_lt
      have hMle : M * q < k := by nlinarith [hqp.one_lt]
      have hdec : k - M * q < n := by omega
      obtain ⟨D', hD'pos, hPP, h2, hsub, hfacD'⟩ :=
        ih (k - M * q) hdec (M * q) q rfl hFP' hPG' (by omega) hfac' h8' hk'
      refine ⟨q * D', Nat.mul_pos hqp.pos hD'pos, ?_, ?_, ?_, ?_⟩
      · simpa [mul_assoc] using hPP
      · simpa [mul_assoc] using h2
      · have hle : M ≤ M * q := Nat.le_mul_of_pos_right M hqp.pos
        have : M * (q * D') = M * q * D' := by ring
        omega
      · intro t ht htqD
        rcases ht.dvd_mul.mp htqD with htq | htD
        · have : t = q := (Nat.prime_dvd_prime_iff_eq ht hqp).mp htq
          subst this; exact hPq
        · exact lt_trans hPq (hfacD' t ht htD)

/-! ## Section 2: Computable Stewart decider for Practical and PrimPractical -/

def stripPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, _, acc, _ => (n, acc)
  | fuel + 1, n, p, acc, pPow =>
    if 1 < p ∧ 0 < n ∧ n % p == 0 then
      stripPowAux fuel (n / p) p (acc + pPow) (pPow * p)
    else
      (n, acc)

lemma stripPowAux_spec (fuel n p acc pPow : ℕ) (hp : p.Prime) (hn : 0 < n) (hfuel : n ≤ fuel) :
    ∃ e, n = (stripPowAux fuel n p acc pPow).1 * p ^ e ∧
      0 < (stripPowAux fuel n p acc pPow).1 ∧
      ¬ (p ∣ (stripPowAux fuel n p acc pPow).1) ∧
      (stripPowAux fuel n p acc pPow).2 = acc + pPow * (∑ i ∈ Finset.range e, p ^ i) := by
  induction fuel generalizing n acc pPow with
  | zero => omega
  | succ f ih =>
    unfold stripPowAux
    by_cases hcond : 1 < p ∧ 0 < n ∧ (n % p == 0) = true
    · rw [if_pos hcond]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hcond.2.2)
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
      have hdiv_lt : n / p < n := Nat.div_lt_self hn hp.one_lt
      obtain ⟨e, heq, hpos, hndvd, hacc⟩ := ih (n / p) (acc + pPow) (pPow * p) hdiv_pos (by omega)
      refine ⟨e + 1, ?_, hpos, hndvd, ?_⟩
      · have hmul : n / p * p = n := Nat.div_mul_cancel hdvd
        calc n = n / p * p := hmul.symm
          _ = ((stripPowAux f (n / p) p (acc + pPow) (pPow * p)).1 * p ^ e) * p :=
              congrArg (· * p) heq
          _ = (stripPowAux f (n / p) p (acc + pPow) (pPow * p)).1 * p ^ (e + 1) := by
              rw [pow_succ, mul_assoc]
      · rw [hacc, Finset.sum_range_succ', pow_zero]
        have hrew : ∀ i, p ^ (i + 1) = p * p ^ i := fun i => by rw [pow_succ']
        simp_rw [hrew, ← Finset.mul_sum]
        ring
    · rw [if_neg hcond]
      have hndvd : ¬ (p ∣ n) := by
        intro h
        exact hcond ⟨hp.one_lt, hn, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h)⟩
      exact ⟨0, by simp, hn, hndvd, by simp⟩

lemma stripPow_one_spec {n p : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∃ e, n = (stripPowAux n n p 1 p).1 * p ^ e ∧
      0 < (stripPowAux n n p 1 p).1 ∧
      ¬ (p ∣ (stripPowAux n n p 1 p).1) ∧
      (stripPowAux n n p 1 p).2 = divSum (p ^ e) := by
  obtain ⟨e, heq, hpos, hndvd, hacc⟩ := stripPowAux_spec n n p 1 p hp hn (le_refl n)
  refine ⟨e, heq, hpos, hndvd, ?_⟩
  rw [hacc, divSum_prime_pow hp, Finset.sum_range_succ', pow_zero]
  have hrew : ∀ i, p ^ (i + 1) = p * p ^ i := fun i => by rw [pow_succ']
  simp_rw [hrew, ← Finset.mul_sum]
  ring

def minFacAuxFast : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | fuel + 1, n, k =>
    if n < k * k then n
    else if n % k == 0 then k
    else minFacAuxFast fuel n (k + 2)

def minFacFast (n : ℕ) : ℕ :=
  if n % 2 == 0 then 2
  else minFacAuxFast n n 3

lemma minFacAuxFast_spec (fuel n k : ℕ) (hk : 3 ≤ k) (hkodd : k % 2 = 1)
    (hn : 1 < n) (hn_odd : n % 2 = 1)
    (hno : ∀ d, 2 ≤ d → d < k → ¬ (d ∣ n))
    (hfuel : n ≤ fuel + k) :
    (minFacAuxFast fuel n k).Prime ∧
    (minFacAuxFast fuel n k) ∣ n ∧
    ∀ q, q.Prime → q ∣ n → minFacAuxFast fuel n k ≤ q := by
  induction fuel generalizing k with
  | zero =>
    unfold minFacAuxFast
    have hprime : n.Prime := by
      rw [Nat.prime_def_lt']
      refine ⟨hn, fun m hm2 hmlt hmdvd => hno m hm2 (by omega) hmdvd⟩
    refine ⟨hprime, dvd_refl n, fun q hq hqn => ?_⟩
    exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hprime).mp hqn).symm
  | succ f ih =>
    unfold minFacAuxFast
    by_cases hsq : n < k * k
    · rw [if_pos hsq]
      have hprime : n.Prime := by
        rw [Nat.prime_def_lt']
        refine ⟨hn, fun m hm2 hmlt hmdvd => ?_⟩
        have hq := Nat.div_dvd_of_dvd hmdvd
        have hq2 : 2 ≤ n / m := by
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hmdvd
          by_contra hlt
          have : n / m ≤ 1 := by omega
          nlinarith
        by_cases hmk : m < k
        · exact hno m hm2 hmk hmdvd
        · have hqk : n / m < k := by
            have hmul : m * (n / m) = n := Nat.mul_div_cancel' hmdvd
            nlinarith
          exact hno (n / m) hq2 hqk hq
      refine ⟨hprime, dvd_refl n, fun q hq hqn => ?_⟩
      exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hprime).mp hqn).symm
    · rw [if_neg hsq]
      by_cases hdiv : (n % k == 0) = true
      · rw [if_pos hdiv]
        have hkn : k ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
        have hkprime : k.Prime := by
          rw [Nat.prime_def_lt']
          refine ⟨by omega, fun m hm2 hmk hmkd => hno m hm2 hmk (dvd_trans hmkd hkn)⟩
        refine ⟨hkprime, hkn, fun q hq hqn => ?_⟩
        by_contra hlt
        exact hno q hq.two_le (by omega) hqn
      · rw [if_neg hdiv]
        have hkndvd : ¬ (k ∣ n) := fun h => hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
        have hno' : ∀ d, 2 ≤ d → d < k + 2 → ¬ (d ∣ n) := by
          intro d hd2 hdk hdn
          by_cases hlt : d < k
          · exact hno d hd2 hlt hdn
          · by_cases heq : d = k
            · subst heq; exact hkndvd hdn
            · have : d = k + 1 := by omega
              subst this
              have h2d : 2 ∣ k + 1 := by omega
              have h2n : 2 ∣ n := dvd_trans h2d hdn
              omega
        exact ih (k + 2) (by omega) (by omega) hno' (by omega)

lemma minFacFast_spec {n : ℕ} (hn : 1 < n) :
    (minFacFast n).Prime ∧ (minFacFast n) ∣ n ∧ ∀ q, q.Prime → q ∣ n → minFacFast n ≤ q := by
  unfold minFacFast
  by_cases h2 : (n % 2 == 0) = true
  · rw [if_pos h2]
    exact ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2), fun q hq _ => hq.two_le⟩
  · rw [if_neg h2]
    have hn_odd : n % 2 = 1 := by
      have : n % 2 ≠ 0 := fun h => h2 (beq_iff_eq.mpr h)
      omega
    exact minFacAuxFast_spec n n 3 (by omega) (by omega) hn hn_odd
      (fun d hd2 hd3 hdn => by
        have : d = 2 := by omega
        subst this; omega)
      (by omega)

def checkPractAux : ℕ → ℕ → ℕ → Bool
  | 0, n, _ => n ≤ 1
  | fuel + 1, n, sig =>
    if n ≤ 1 then true
    else
      let p := minFacFast n
      if p ≤ sig + 1 then
        let res := stripPowAux n n p 1 p
        checkPractAux fuel res.1 (sig * res.2)
      else false

def isPracticalBool (n : ℕ) : Bool :=
  if n = 0 then false else checkPractAux n n 1

lemma checkPractAux_iff (fuel n A : ℕ) (hn : 0 < n) (hfuel : n ≤ fuel) (hA : FullPractical A)
    (hcop : A.Coprime n) :
    checkPractAux fuel n (divSum A) = true ↔ Practical (A * n) := by
  induction fuel generalizing n A with
  | zero => omega
  | succ f ih =>
    unfold checkPractAux
    by_cases hn1 : n ≤ 1
    · rw [if_pos hn1]
      have : n = 1 := by omega
      subst this
      simp [hA.practical]
    · rw [if_neg hn1]
      set p := minFacFast n
      obtain ⟨hp, hpn, hmin⟩ := minFacFast_spec (by omega : 1 < n)
      by_cases hle : p ≤ divSum A + 1
      · rw [if_pos hle]
        dsimp only
        obtain ⟨e, heq, hpos, hndvd, hsp⟩ := stripPow_one_spec hp hn
        set m := (stripPowAux n n p 1 p).1
        have hcopAp : A.Coprime p := hcop.coprime_dvd_right hpn
        have hFP' : FullPractical (A * p ^ e) := fullPractical_mul_prime_pow hA hp hcopAp hle
        have hcop_m : (A * p ^ e).Coprime m := by
          have hm_dvd : m ∣ n := ⟨p ^ e, heq⟩
          have hAm : A.Coprime m := hcop.coprime_dvd_right hm_dvd
          have hpm : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
          exact hAm.mul_left hpm
        have hlt : m < n := by
          have he1 : 1 ≤ e := by
            by_contra h0
            have : e = 0 := by omega
            subst this; simp at heq; exact hndvd (heq ▸ hpn)
          have hpe : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
          calc m < m * p ^ e := lt_mul_of_one_lt_right hpos hpe
            _ = n := heq.symm
        have hsig : divSum A * (stripPowAux n n p 1 p).2 = divSum (A * p ^ e) := by
          rw [hsp, divSum_mul_of_coprime (hcopAp.pow_right e)]
        have hmul : A * p ^ e * m = A * n := by
          rw [heq]; ring
        rw [hsig, ih m (A * p ^ e) hpos (by omega) hFP' hcop_m, hmul]
      · rw [if_neg hle]
        simp only [Bool.false_eq_true, false_iff]
        refine not_practical_of_gap hA.1 (by omega) ?_
        intro q hq hqn
        have hpq : p ≤ q := hmin q hq hqn
        omega

lemma isPracticalBool_iff (n : ℕ) : isPracticalBool n = true ↔ Practical n := by
  unfold isPracticalBool
  by_cases h0 : n = 0
  · subst h0
    simp only [ite_true, Bool.false_eq_true, false_iff]
    intro h; exact Nat.lt_irrefl 0 h.1
  · rw [if_neg h0]
    have := checkPractAux_iff n n 1 (Nat.pos_of_ne_zero h0) (le_refl n) fullPractical_one
      (Nat.coprime_one_left n)
    simpa [divSum_one] using this

def checkPrimAux : ℕ → ℕ → ℕ → Bool
  | 0, _, m => m ≤ 1
  | fuel + 1, orig, m =>
    if m ≤ 1 then true
    else
      let p := minFacFast m
      let rem := (stripPowAux m m p 1 p).1
      let ok := if orig % (p * p) == 0 then !isPracticalBool (orig / p) else true
      ok && checkPrimAux fuel orig rem

lemma checkPrimAux_iff (fuel orig m : ℕ) (hm : 0 < m) (hfuel : m ≤ fuel) :
    checkPrimAux fuel orig m = true ↔
      ∀ p, p.Prime → p ∣ m → p ^ 2 ∣ orig → ¬ Practical (orig / p) := by
  induction fuel generalizing m with
  | zero => omega
  | succ f ih =>
    unfold checkPrimAux
    by_cases hm1 : m ≤ 1
    · rw [if_pos hm1]
      have : m = 1 := by omega
      subst this
      simp only [true_iff]
      intro p hp hp1
      exact absurd hp1 hp.not_dvd_one
    · rw [if_neg hm1]
      set q := minFacFast m
      obtain ⟨hq, hqm, _⟩ := minFacFast_spec (by omega : 1 < m)
      obtain ⟨e, heq, hpos, hndvd, _⟩ := stripPow_one_spec hq hm
      set rem := (stripPowAux m m q 1 q).1
      have hlt : rem < m := by
        have he1 : 1 ≤ e := by
          by_contra h0
          have : e = 0 := by omega
          subst this; simp at heq; exact hndvd (heq ▸ hqm)
        have hqe : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
        calc rem < rem * q ^ e := lt_mul_of_one_lt_right hpos hqe
          _ = m := heq.symm
      rw [Bool.and_eq_true, ih rem hpos (by omega)]
      have hq_iff : (if (orig % (q * q) == 0) = true then !isPracticalBool (orig / q) else true) = true ↔
          (q ^ 2 ∣ orig → ¬ Practical (orig / q)) := by
        rw [sq]
        by_cases h2 : orig % (q * q) = 0
        · have hdvd : q * q ∣ orig := Nat.dvd_of_mod_eq_zero h2
          simp only [h2, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true', hdvd, true_implies]
          rw [← isPracticalBool_iff, Bool.eq_false_iff]
        · have hnd : ¬ (q * q ∣ orig) := fun h => h2 (Nat.mod_eq_zero_of_dvd h)
          have hbeq : (orig % (q * q) == 0) = false := beq_false_of_ne h2
          simp [hbeq, hnd]
      rw [hq_iff]
      constructor
      · rintro ⟨hqok, hrem⟩ p hp hpm hp2
        rw [heq] at hpm
        rcases hp.dvd_mul.mp hpm with hprem | hpqe
        · exact hrem p hp hprem hp2
        · have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpqe)
          subst this; exact hqok hp2
      · intro hall
        refine ⟨hall q hq hqm, fun p hp hprem hp2 => hall p hp (dvd_trans hprem ⟨q ^ e, heq⟩) hp2⟩

def isPrimPracticalBool (n : ℕ) : Bool :=
  isPracticalBool n && checkPrimAux n n n

lemma isPrimPracticalBool_iff (n : ℕ) : isPrimPracticalBool n = true ↔ PrimPractical n := by
  unfold isPrimPracticalBool
  rw [Bool.and_eq_true, isPracticalBool_iff]
  constructor
  · rintro ⟨hP, hC⟩
    refine ⟨hP, fun p hp hp2 => ?_⟩
    have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2
    exact (checkPrimAux_iff n n n hP.1 (le_refl n)).mp hC p hp hpn hp2
  · rintro ⟨hP, hC⟩
    refine ⟨hP, (checkPrimAux_iff n n n hP.1 (le_refl n)).mpr fun p hp _ hp2 => hC p hp hp2⟩

def isTermBool (k : ℕ) : Bool :=
  let lo := (k + 1) / 2
  let ps := (List.range (k - lo)).map (· + lo)
  (ps.any isPrimPracticalBool) &&
  (ps.all fun p => !isPrimPracticalBool p || isPrimPracticalBool (k - p))

lemma isTermBool_iff (k : ℕ) : isTermBool k = true ↔ IsTerm k := by
  unfold isTermBool IsTerm
  dsimp only
  rw [Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
  have hmem : ∀ q, q ∈ (List.range (k - (k + 1) / 2)).map (· + (k + 1) / 2) ↔
      k ≤ 2 * q ∧ q < k := by
    intro q
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨q - (k + 1) / 2, by omega, by omega⟩
  constructor
  · rintro ⟨⟨p, hp_mem, hp_pp⟩, hall⟩
    rw [hmem] at hp_mem
    refine ⟨⟨p, (isPrimPracticalBool_iff p).mp hp_pp, hp_mem.1, hp_mem.2⟩, fun q hq h2 hlt => ?_⟩
    have hq_mem := (hmem q).mpr ⟨h2, hlt⟩
    have hres := hall q hq_mem
    simp only [Bool.or_eq_true, Bool.not_eq_true', isPrimPracticalBool_iff] at hres
    rcases hres with hnot | hok
    · exact absurd ((isPrimPracticalBool_iff q).mpr hq) (by simp [hnot])
    · exact hok
  · rintro ⟨⟨p, hp, h2, hlt⟩, hall⟩
    refine ⟨⟨p, (hmem p).mpr ⟨h2, hlt⟩, (isPrimPracticalBool_iff p).mpr hp⟩, fun q hq_mem => ?_⟩
    rw [hmem] at hq_mem
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hq : isPrimPracticalBool q = true
    · right
      exact (isPrimPracticalBool_iff _).mpr (hall q ((isPrimPracticalBool_iff q).mp hq) hq_mem.1 hq_mem.2)
    · left; exact Bool.eq_false_iff.mpr hq

/-- Fast single-witness checker for `¬ IsTerm k`. -/
def checkWitness (k p : ℕ) : Bool :=
  decide (k ≤ 2 * p ∧ p < k) && isPrimPracticalBool p && !isPrimPracticalBool (k - p)

lemma checkWitness_sound {k p : ℕ} (h : checkWitness k p = true) : ¬ IsTerm k := by
  unfold checkWitness at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  intro hterm
  have hpp : PrimPractical p := (isPrimPracticalBool_iff p).mp h.1.2
  have hcomp : PrimPractical (k - p) := hterm.2 p hpp h.1.1.1 h.1.1.2
  have htrue : isPrimPracticalBool (k - p) = true := (isPrimPracticalBool_iff _).mpr hcomp
  rw [htrue] at h
  exact Bool.noConfusion h.2

def checkWitnessList (lo step : ℕ) (pred : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    (if pred lo then checkWitness lo p else true) && checkWitnessList (lo + step) step pred ps

lemma checkWitnessList_sound (lo step : ℕ) (pred : ℕ → Bool) (ws : List ℕ)
    (h : checkWitnessList lo step pred ws = true) :
    ∀ j < ws.length, pred (lo + j * step) = true → ¬ IsTerm (lo + j * step) := by
  induction ws generalizing lo with
  | nil => intro j hj; simp at hj
  | cons p ps ih =>
    unfold checkWitnessList at h
    rw [Bool.and_eq_true] at h
    intro j hj hpred
    rcases j with _ | j'
    · simp only [zero_mul, add_zero] at hpred ⊢
      have h0 := h.1
      rw [if_pos hpred] at h0
      exact checkWitness_sound h0
    · have heq : lo + (j' + 1) * step = (lo + step) + j' * step := by ring
      rw [heq] at hpred ⊢
      exact ih (lo + step) h.2 j' (by simp only [List.length_cons] at hj; omega) hpred

def smallTerms : List ℕ := [2, 3, 4, 7, 8, 12, 21, 22, 26, 62, 72, 182]
def noPPBelow250 : List ℕ := [0, 1, 5, 6, 13, 14, 15, 16, 17, 18, 19, 20]

def witnessLt250 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 20, 20, 0, 20, 20, 20,
   20, 20, 20, 30, 30, 30, 20, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 42, 30, 30, 30,
   30, 30, 30, 30, 42, 30, 42, 42, 0, 42, 42, 42, 42, 42, 42, 42, 66, 42, 0, 42, 42, 42, 42, 42,
   42, 42, 42, 42, 42, 42, 66, 66, 78, 66, 66, 66, 66, 66, 66, 66, 78, 66, 78, 66, 66, 66, 66, 66,
   66, 66, 66, 66, 66, 66, 104, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 78, 66, 66, 66,
   66, 66, 66, 66, 78, 66, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 88, 78, 78, 78, 78, 78,
   78, 78, 78, 78, 78, 78, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 104, 88, 88, 88, 88, 88, 104,
   88, 88, 88, 104, 104, 104, 104, 104, 104, 0, 104, 140, 104, 104, 104, 104, 104, 104, 104, 140,
   104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 140, 140, 140, 140,
   140, 210, 210, 210, 140, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 204,
   210, 210, 210, 210, 210, 210, 210, 140, 210, 140, 210, 210, 210, 210, 210, 210, 210, 210, 210]

set_option maxRecDepth 2000 in
lemma isTerm_lt_250 (k : ℕ) (hk : k < 250) : IsTerm k ↔ k ∈ smallTerms := by
  have hpos : smallTerms.all isTermBool = true := by decide
  have hno : noPPBelow250.all (fun n => !isTermBool n) = true := by decide
  have hwit : checkWitnessList 0 1
      (fun n => !decide (n ∈ smallTerms) && !decide (n ∈ noPPBelow250)) witnessLt250 = true := by
    decide
  constructor
  · intro hterm
    by_contra hnot
    by_cases hno_mem : k ∈ noPPBelow250
    · have h1 := (List.all_eq_true.mp hno) k hno_mem
      rw [Bool.not_eq_true'] at h1
      have h2 := (isTermBool_iff k).mpr hterm
      rw [h2] at h1; exact Bool.noConfusion h1
    · have hlen : k < witnessLt250.length := by
        have : witnessLt250.length = 250 := by decide
        omega
      have hpred : (!decide (k ∈ smallTerms) && !decide (k ∈ noPPBelow250)) = true := by
        simp [hnot, hno_mem]
      have hbad := checkWitnessList_sound 0 1 _ witnessLt250 hwit k hlen (by simpa using hpred)
      simp only [zero_add, mul_one] at hbad
      exact hbad hterm
  · intro hmem
    exact (isTermBool_iff k).mp ((List.all_eq_true.mp hpos) k hmem)

/-! ## Section 3: Fast base verifier, prime extensions, and pigeonhole scale covers -/

def isPrimeFast (n : ℕ) : Bool :=
  (1 < n) && (minFacFast n == n)

lemma isPrimeFast_iff (n : ℕ) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨h1, heq⟩
    have := (minFacFast_spec h1).1
    rwa [heq] at this
  · intro hp
    refine ⟨hp.one_lt, ?_⟩
    obtain ⟨hmp, hmd, _⟩ := minFacFast_spec hp.one_lt
    exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hmd

/-- Given `n > 0`, returns `some (divSum n)` if `FullPractical n` and all prime factors of `n` are `≤ P`. -/
def checkBasePractAux : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | fuel + 1, n, sig, P =>
    if n ≤ 1 then some sig
    else
      let p := minFacFast n
      if p ≤ sig + 1 ∧ p ≤ P then
        let res := stripPowAux n n p 1 p
        checkBasePractAux fuel res.1 (sig * res.2) P
      else none

lemma checkBasePractAux_sound (fuel n A P res : ℕ) (hn : 0 < n) (hA : FullPractical A)
    (hcop : A.Coprime n) (hAfac : ∀ t, t.Prime → t ∣ A → t ≤ P)
    (h : checkBasePractAux fuel n (divSum A) P = some res) :
    FullPractical (A * n) ∧ divSum (A * n) = res ∧ ∀ t, t.Prime → t ∣ A * n → t ≤ P := by
  induction fuel generalizing n A with
  | zero => simp [checkBasePractAux] at h
  | succ f ih =>
    unfold checkBasePractAux at h
    by_cases hn1 : n ≤ 1
    · rw [if_pos hn1] at h
      have : n = 1 := by omega
      subst this
      simp only [Option.some.injEq] at h
      simp only [mul_one]
      exact ⟨hA, h, hAfac⟩
    · rw [if_neg hn1] at h
      set p := minFacFast n
      obtain ⟨hp, hpn, _⟩ := minFacFast_spec (by omega : 1 < n)
      by_cases hcond : p ≤ divSum A + 1 ∧ p ≤ P
      · rw [if_pos hcond] at h
        dsimp only at h
        obtain ⟨e, heq, hpos, hndvd, hsp⟩ := stripPow_one_spec hp hn
        set m := (stripPowAux n n p 1 p).1
        have hcopAp : A.Coprime p := hcop.coprime_dvd_right hpn
        have hFP' : FullPractical (A * p ^ e) := fullPractical_mul_prime_pow hA hp hcopAp hcond.1
        have hcop_m : (A * p ^ e).Coprime m := by
          have hm_dvd : m ∣ n := ⟨p ^ e, heq⟩
          exact (hcop.coprime_dvd_right hm_dvd).mul_left
            ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left e)
        have hsig : divSum A * (stripPowAux n n p 1 p).2 = divSum (A * p ^ e) := by
          rw [hsp, divSum_mul_of_coprime (hcopAp.pow_right e)]
        have hAfac' : ∀ t, t.Prime → t ∣ A * p ^ e → t ≤ P := by
          intro t ht htApe
          rcases ht.dvd_mul.mp htApe with htA | htpe
          · exact hAfac t ht htA
          · have : t = p := (Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow htpe)
            subst this; exact hcond.2
        rw [hsig] at h
        have ⟨hFP'', hsig'', hfac''⟩ := ih m (A * p ^ e) hpos hFP' hcop_m hAfac' h
        have hmul : A * p ^ e * m = A * n := by rw [heq]; ring
        rw [hmul] at hFP'' hsig'' hfac''
        exact ⟨hFP'', hsig'', hfac''⟩
      · rw [if_neg hcond] at h
        cases h

/-- Checks that `n` has a gap factorization `n = A * B` with `divSum A + 1 ≤ P` and all primes of `B` `> divSum A + 1`. -/
def checkGapAux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, n, sig, P =>
    if n ≤ 1 then false
    else
      let p := minFacFast n
      if p ≤ sig + 1 then
        let res := stripPowAux n n p 1 p
        checkGapAux fuel res.1 (sig * res.2) P
      else
        decide (sig + 1 ≤ P)

lemma checkGapAux_sound (fuel n A P : ℕ) (hn : 0 < n) (hA : 0 < A) (hcop : A.Coprime n)
    (h : checkGapAux fuel n (divSum A) P = true) :
    ∃ A' B', A * n = A' * B' ∧ 0 < A' ∧ 1 < B' ∧ divSum A' + 1 ≤ P ∧
      ∀ q, q.Prime → q ∣ B' → divSum A' + 1 < q := by
  induction fuel generalizing n A with
  | zero => simp [checkGapAux] at h
  | succ f ih =>
    unfold checkGapAux at h
    by_cases hn1 : n ≤ 1
    · rw [if_pos hn1] at h; exact Bool.noConfusion h
    · rw [if_neg hn1] at h
      set p := minFacFast n
      obtain ⟨hp, hpn, hmin⟩ := minFacFast_spec (by omega : 1 < n)
      by_cases hle : p ≤ divSum A + 1
      · rw [if_pos hle] at h
        dsimp only at h
        obtain ⟨e, heq, hpos, hndvd, hsp⟩ := stripPow_one_spec hp hn
        set m := (stripPowAux n n p 1 p).1
        have hcopAp : A.Coprime p := hcop.coprime_dvd_right hpn
        have hcop_m : (A * p ^ e).Coprime m := by
          have hm_dvd : m ∣ n := ⟨p ^ e, heq⟩
          exact (hcop.coprime_dvd_right hm_dvd).mul_left
            ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left e)
        have hsig : divSum A * (stripPowAux n n p 1 p).2 = divSum (A * p ^ e) := by
          rw [hsp, divSum_mul_of_coprime (hcopAp.pow_right e)]
        rw [hsig] at h
        obtain ⟨A', B', hmul', hA', hB', hAP', hgap'⟩ :=
          ih m (A * p ^ e) hpos (Nat.mul_pos hA (pow_pos hp.pos _)) hcop_m h
        have hmul : A * p ^ e * m = A * n := by rw [heq]; ring
        rw [hmul] at hmul'
        exact ⟨A', B', hmul', hA', hB', hAP', hgap'⟩
      · rw [if_neg hle] at h
        refine ⟨A, n, rfl, hA, by omega, of_decide_eq_true h, fun q hq hqn => ?_⟩
        have := hmin q hq hqn
        omega

def checkPrimGapAux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, orig, m, P =>
    if m ≤ 1 then true
    else
      let p := minFacFast m
      let rem := (stripPowAux m m p 1 p).1
      let ok := if orig % (p * p) == 0 then checkGapAux 30 (orig / p) 1 P else true
      ok && checkPrimGapAux fuel orig rem P

lemma checkPrimGapAux_sound (fuel orig m P : ℕ) (horig : 0 < orig) (hm : 0 < m)
    (h : checkPrimGapAux fuel orig m P = true) :
    ∀ r, r.Prime → r ∣ m → r ^ 2 ∣ orig →
      ∃ A B, orig / r = A * B ∧ 0 < A ∧ 1 < B ∧ divSum A + 1 ≤ P ∧
        ∀ q, q.Prime → q ∣ B → divSum A + 1 < q := by
  induction fuel generalizing m with
  | zero => simp [checkPrimGapAux] at h
  | succ f ih =>
    unfold checkPrimGapAux at h
    by_cases hm1 : m ≤ 1
    · intro r hr hrm
      have : m = 1 := by omega
      subst this; exact absurd hrm hr.not_dvd_one
    · rw [if_neg hm1] at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      set q := minFacFast m
      obtain ⟨hq, hqm, _⟩ := minFacFast_spec (by omega : 1 < m)
      obtain ⟨e, heq, hpos, _, _⟩ := stripPow_one_spec hq hm
      set rem := (stripPowAux m m q 1 q).1
      have hrest := ih rem hpos h.2
      intro r hr hrm hr2
      rw [heq] at hrm
      rcases hr.dvd_mul.mp hrm with hrem | hrqe
      · exact hrest r hr hrem hr2
      · have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrqe)
        subst hreq
        have hmod : orig % (q * q) = 0 := Nat.mod_eq_zero_of_dvd (by rwa [← sq])
        have hok := h.1
        simp only [hmod, beq_self_eq_true, ↓reduceIte] at hok
        have hdiv_pos : 0 < orig / q :=
          Nat.div_pos (Nat.le_of_dvd horig (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hr2)) hq.pos
        have := checkGapAux_sound 30 (orig / q) 1 P hdiv_pos Nat.one_pos (Nat.coprime_one_left _)
          (by simpa [divSum_one] using hok)
        simpa using this

def checkBase (M P sig : ℕ) : Bool :=
  (0 < M) && (checkBasePractAux 30 M 1 P == some sig) && checkPrimGapAux 30 M M P

lemma checkBase_sound {M P sig : ℕ} (h : checkBase M P sig = true) :
    FullPractical M ∧ PrimGap M P ∧ divSum M = sig ∧ ∀ t, t.Prime → t ∣ M → t ≤ P := by
  unfold checkBase at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hMpos, hpract⟩, hpg⟩ := h
  have h1 := checkBasePractAux_sound 30 M 1 P sig hMpos fullPractical_one (Nat.coprime_one_left M)
    (fun t ht ht1 => absurd ht1 ht.not_dvd_one) (by simpa [divSum_one] using hpract)
  simp only [one_mul] at h1
  refine ⟨h1.1, fun r hr hr2 => ?_, h1.2.1, h1.2.2⟩
  have hrm : r ∣ M := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2
  exact checkPrimGapAux_sound 30 M M P hMpos hMpos hpg r hr hrm hr2

lemma checkBaseExt_sound {M P sig q : ℕ}
    (hcb : checkBase M P sig = true) (hqb : isPrimeFast q = true)
    (hPq : P < q) (hqsig : q ≤ sig + 1) :
    FullPractical (M * q) ∧ PrimGap (M * q) q ∧ divSum (M * q) = sig * (q + 1) ∧
      ∀ t, t.Prime → t ∣ M * q → t ≤ q := by
  obtain ⟨hFP, hPG, hsig, hfac⟩ := checkBase_sound hcb
  have hq : q.Prime := (isPrimeFast_iff q).mp hqb
  have hcop : M.Coprime q := (hq.coprime_iff_not_dvd.mpr fun h => by
    have := hfac q hq h; omega).symm
  refine ⟨fullPractical_mul_prime hFP hq hcop (by omega), hPG.mul_prime hfac hq hPq, ?_, ?_⟩
  · rw [divSum_mul_of_coprime hcop, divSum_prime hq, hsig]
  · intro t ht htMq
    rcases ht.dvd_mul.mp htMq with htM | htq
    · exact le_trans (hfac t ht htM) hPq.le
    · exact Nat.le_of_dvd hq.pos htq

/-- Prime-extension verifier from a proven base `(M, P, sig)`. -/
def validExt (P sig : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => isPrimeFast q && decide (P < q ∧ q ≤ sig + 1) && validExt q (sig * (q + 1)) qs

lemma validExt_sound {M P : ℕ} (hFP : FullPractical M) (hPG : PrimGap M P)
    (hfac : ∀ t, t.Prime → t ∣ M → t ≤ P) (qs : List ℕ)
    (hv : validExt P (divSum M) qs = true) :
    0 < qs.prod ∧ PrimPractical (M * qs.prod) ∧ ∀ t, t.Prime → t ∣ qs.prod → P < t := by
  induction qs generalizing M P with
  | nil =>
    exact ⟨Nat.one_pos, by simpa using hPG.primPractical hFP, fun t ht ht1 => absurd ht1 ht.not_dvd_one⟩
  | cons q rest ih =>
    unfold validExt at hv
    rw [Bool.and_eq_true, Bool.and_eq_true, isPrimeFast_iff, decide_eq_true_eq] at hv
    obtain ⟨⟨hq, hPq, hqsig⟩, hrest⟩ := hv
    have hcop : M.Coprime q := (hq.coprime_iff_not_dvd.mpr fun h => by
      have := hfac q hq h; omega).symm
    have hFP' : FullPractical (M * q) := fullPractical_mul_prime hFP hq hcop hqsig
    have hPG' : PrimGap (M * q) q := hPG.mul_prime hfac hq hPq
    have hfac' : ∀ t, t.Prime → t ∣ M * q → t ≤ q := by
      intro t ht htMq
      rcases ht.dvd_mul.mp htMq with htM | htq
      · exact le_trans (hfac t ht htM) hPq.le
      · exact Nat.le_of_dvd hq.pos htq
    have hsig' : divSum (M * q) = divSum M * (q + 1) := by
      rw [divSum_mul_of_coprime hcop, divSum_prime hq]
    rw [← hsig'] at hrest
    obtain ⟨hpos, hPP, hfacR⟩ := ih hFP' hPG' hfac' hrest
    refine ⟨Nat.mul_pos hq.pos hpos, ?_, ?_⟩
    · simpa [List.prod_cons, mul_assoc] using hPP
    · intro t ht htqR
      rw [List.prod_cons] at htqR
      rcases ht.dvd_mul.mp htqR with htq | htR
      · have : t = q := (Nat.prime_dvd_prime_iff_eq ht hq).mp htq
        subst this; exact hPq
      · exact lt_trans hPq (hfacR t ht htR)

/-- Computable nodup check on `List ℕ`. -/
def listNodup : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && listNodup xs

lemma listNodup_sound (l : List ℕ) (h : listNodup l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold listNodup at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, ih h.2⟩
    have : xs.elem x = true := List.elem_eq_true_of_mem hx
    rw [this] at h; exact Bool.noConfusion h.1

lemma pigeonhole_mods (ps mods : List ℕ) (hlen : mods.length < ps.length)
    (hnodup : ∀ m ∈ mods, (ps.map (· % m)).Nodup) (k : ℕ) :
    ∃ p ∈ ps, ∀ m ∈ mods, p % m ≠ k % m := by
  have hbad_le : ∀ (ms : List ℕ), (∀ m ∈ ms, (ps.map (· % m)).Nodup) →
      (ps.filter (fun p => ms.any (fun m => p % m == k % m))).length ≤ ms.length := by
    intro ms hnd
    induction ms with
    | nil => simp
    | cons m rest ih =>
      have hnd_m : (ps.map (· % m)).Nodup := hnd m (by simp)
      have hnd_r : ∀ m' ∈ rest, (ps.map (· % m')).Nodup := fun m' hm' => hnd m' (by simp [hm'])
      have hsingle : (ps.filter (fun p => p % m == k % m)).length ≤ 1 := by
        have hmap_nd : ((ps.filter (fun p => p % m == k % m)).map (· % m)).Nodup :=
          hnd_m.sublist (List.Sublist.map _ (List.filter_sublist))
        have hall_eq : ∀ x ∈ (ps.filter (fun p => p % m == k % m)).map (· % m), x = k % m := by
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          rw [List.mem_filter] at hp
          exact beq_iff_eq.mp hp.2
        cases hlst : (ps.filter (fun p => p % m == k % m)).map (· % m) with
        | nil =>
          have : (ps.filter (fun p => p % m == k % m)).length = 0 := by
            have := congrArg List.length hlst; simpa using this
          omega
        | cons a tl =>
          cases tl with
          | nil =>
            have : (ps.filter (fun p => p % m == k % m)).length = 1 := by
              have := congrArg List.length hlst; simpa using this
            omega
          | cons b tl2 =>
            rw [hlst, List.nodup_cons] at hmap_nd
            have ha : a = k % m := hall_eq a (by rw [hlst]; simp)
            have hb : b = k % m := hall_eq b (by rw [hlst]; simp)
            exact absurd (by simp [ha, hb]) hmap_nd.1
      have hunion : ∀ (l : List ℕ) (f g : ℕ → Bool),
          (l.filter (fun x => f x || g x)).length ≤ (l.filter f).length + (l.filter g).length := by
        intro l f g
        induction l with
        | nil => simp
        | cons x xs ihl =>
          cases hfx : f x <;> cases hgx : g x <;> simp [hfx, hgx] <;> omega
      have hstep := hunion ps (fun p => p % m == k % m) (fun p => rest.any (fun m' => p % m' == k % m'))
      have hrest_le := ih hnd_r
      simp only [List.any_cons, List.length_cons]
      omega
  have hlt : (ps.filter (fun p => mods.any (fun m => p % m == k % m))).length < ps.length :=
    lt_of_le_of_lt (hbad_le mods hnodup) hlen
  have hne : (ps.filter (fun p => !mods.any (fun m => p % m == k % m))).length > 0 := by
    have hpart : ∀ (l : List ℕ) (f : ℕ → Bool),
        (l.filter f).length + (l.filter (fun x => !f x)).length = l.length := by
      intro l f
      induction l with
      | nil => simp
      | cons x xs ihl => cases hfx : f x <;> simp [hfx] <;> omega
    have := hpart ps (fun p => mods.any (fun m => p % m == k % m))
    omega
  obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos hne
  rw [List.mem_filter] at hp
  refine ⟨p, hp.1, fun m hm heq => ?_⟩
  have hany : mods.any (fun m' => p % m' == k % m') = true :=
    List.any_eq_true.mpr ⟨m, hm, beq_iff_eq.mpr heq⟩
  rw [hany] at hp
  exact Bool.noConfusion hp.2

def checkScaleStep (base P sig C : ℕ) (mods : List ℕ) (cur : ℕ) (step : List (List ℕ)) : Option ℕ :=
  if mods.length < step.length then
    if step.all (validExt P sig) then
      let vals := step.map (fun qs => base * qs.prod)
      if vals.all (fun v => decide (v + C ≤ cur ∧ cur ≤ 2 * v)) then
        if mods.all (fun m => listNodup (vals.map (· % m))) then
          let minv := vals.foldl min (vals.headD 0)
          some (2 * minv + 1)
        else none
      else none
    else none
  else none

def checkScaleCover (base P sig C : ℕ) (mods : List ℕ) (lo hi : ℕ) : List (List (List ℕ)) → Bool
  | [] => decide (hi < lo)
  | s :: ss =>
    match checkScaleStep base P sig C mods lo s with
    | none => false
    | some nxt => checkScaleCover base P sig C mods nxt hi ss

lemma foldl_min_le (l : List ℕ) (init : ℕ) :
    l.foldl min init ≤ init ∧ ∀ x ∈ l, l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (min init y)
    refine ⟨le_trans h1 (min_le_left _ _), fun x hx => ?_⟩
    rcases hx with rfl | hys
    · exact le_trans h1 (min_le_right _ _)
    · exact h2 x hys

lemma checkScaleCover_sound {base P C : ℕ} {mods : List ℕ} {lo hi : ℕ}
    {steps : List (List (List ℕ))}
    (hFP : FullPractical base) (hPG : PrimGap base P)
    (hfac : ∀ t, t.Prime → t ∣ base → t ≤ P)
    (hchk : checkScaleCover base P (divSum base) C mods lo hi steps = true) :
    ∀ k, lo ≤ k → k ≤ hi →
      ∃ D, 0 < D ∧ PrimPractical (base * D) ∧ k ≤ 2 * (base * D) ∧ base * D + C ≤ k ∧
        (∀ t, t.Prime → t ∣ D → P < t) ∧ (∀ m ∈ mods, (base * D) % m ≠ k % m) := by
  induction steps generalizing lo with
  | nil =>
    unfold checkScaleCover at hchk
    have : hi < lo := of_decide_eq_true hchk
    intro k h1 h2; omega
  | cons s ss ih =>
    unfold checkScaleCover at hchk
    cases hstep : checkScaleStep base P (divSum base) C mods lo s with
    | none => rw [hstep] at hchk; exact Bool.noConfusion hchk
    | some nxt =>
      rw [hstep] at hchk
      intro k hklo hkhi
      by_cases hknxt : nxt ≤ k
      · exact ih hchk k hknxt hkhi
      · unfold checkScaleStep at hstep
        by_cases hlen : mods.length < s.length
        · rw [if_pos hlen] at hstep
          by_cases hv : s.all (validExt P (divSum base)) = true
          · rw [if_pos hv] at hstep
            dsimp only at hstep
            set vals := s.map (fun qs => base * qs.prod)
            by_cases hval : vals.all (fun v => decide (v + C ≤ lo ∧ lo ≤ 2 * v)) = true
            · rw [if_pos hval] at hstep
              by_cases hnd : mods.all (fun m => listNodup (vals.map (· % m))) = true
              · rw [if_pos hnd] at hstep
                simp only [Option.some.injEq] at hstep
                have hlen_vals : mods.length < vals.length := by simpa [vals] using hlen
                have hnd_mods : ∀ m ∈ mods, (vals.map (· % m)).Nodup := fun m hm =>
                  listNodup_sound _ ((List.all_eq_true.mp hnd) m hm)
                obtain ⟨v, hv_mem, hv_mod⟩ := pigeonhole_mods vals mods hlen_vals hnd_mods k
                have hv_mem' : v ∈ s.map (fun qs => base * qs.prod) := hv_mem
                rw [List.mem_map] at hv_mem'
                obtain ⟨qs, hqs_mem, rfl⟩ := hv_mem'
                have hqs_valid : validExt P (divSum base) qs = true :=
                  (List.all_eq_true.mp hv) qs hqs_mem
                obtain ⟨hDpos, hPP, hfacD⟩ := validExt_sound hFP hPG hfac qs hqs_valid
                have hbounds : base * qs.prod + C ≤ lo ∧ lo ≤ 2 * (base * qs.prod) :=
                  of_decide_eq_true ((List.all_eq_true.mp hval) (base * qs.prod) hv_mem)
                have hmin_le : vals.foldl min (vals.headD 0) ≤ base * qs.prod :=
                  (foldl_min_le vals (vals.headD 0)).2 (base * qs.prod) hv_mem
                refine ⟨qs.prod, hDpos, hPP, by omega, by omega, hfacD, hv_mod⟩
              · rw [if_neg hnd] at hstep; cases hstep
            · rw [if_neg hval] at hstep; cases hstep
          · rw [if_neg hv] at hstep; cases hstep
        · rw [if_neg hlen] at hstep; cases hstep

/-! ## Section 4: Divisibility-difference obstructions and Cases 1 through 9c -/

lemma not_practical_of_div_gap {d m : ℕ} (hd : 0 < d) (hdvd : d ∣ m) (hlt : d < m)
    (hno : ∀ q, q.Prime → q ≤ divSum d + 1 → ¬ (q ∣ m / d)) :
    ¬ Practical m := by
  have hm : m = d * (m / d) := (Nat.mul_div_cancel' hdvd).symm
  have hB : 1 < m / d := by
    by_contra hle
    have : m / d ≤ 1 := by omega
    have : d * (m / d) ≤ d := by nlinarith
    omega
  rw [hm]
  exact not_practical_of_gap hd hB fun q hq hqB => by
    by_contra hle; exact hno q hq (by omega) hqB

lemma not_dvd_sub_of_dvd_not_dvd {a b q : ℕ} (hab : b ≤ a) (ha : q ∣ a) (hb : ¬ (q ∣ b)) :
    ¬ (q ∣ a - b) := by
  intro hsub
  have : q ∣ a - (a - b) := Nat.dvd_sub ha hsub
  rw [Nat.sub_sub_self hab] at this
  exact hb this

lemma not_dvd_sub_of_not_dvd_dvd {a b q : ℕ} (hab : b ≤ a) (ha : ¬ (q ∣ a)) (hb : q ∣ b) :
    ¬ (q ∣ a - b) := by
  intro hsub
  have : q ∣ (a - b) + b := dvd_add hsub hb
  rw [Nat.sub_add_cancel hab] at this
  exact ha this

lemma not_dvd_sub_of_mod_ne {a b q : ℕ} (hab : b ≤ a) (hne : b % q ≠ a % q) :
    ¬ (q ∣ a - b) := by
  intro hsub
  obtain ⟨t, ht⟩ := hsub
  have heq : a = b + q * t := by omega
  have : a % q = b % q := by rw [heq, Nat.add_mul_mod_self_left]
  exact hne this.symm

lemma dvd_of_dvd_div_mul {d m q e : ℕ} (hdvd : d ∣ m) (hqd : q ^ e ∣ d) (hqdiv : q ∣ m / d) :
    q ^ (e + 1) ∣ m := by
  rw [← Nat.mul_div_cancel' hdvd, pow_succ]
  exact mul_dvd_mul hqd hqdiv

lemma not_dvd_mul_of_gt {M D P q : ℕ} (hq : q.Prime) (hqP : q ≤ P)
    (hM : ¬ (q ∣ M)) (hD : ∀ t, t.Prime → t ∣ D → P < t) :
    ¬ (q ∣ M * D) := by
  intro h
  rcases hq.dvd_mul.mp h with h1 | h2
  · exact hM h1
  · have := hD q hq h2; omega

lemma not_pow_dvd_mul_of_gt {M D P q e : ℕ} (hq : q.Prime) (hqP : q ≤ P)
    (hM : ¬ (q ^ e ∣ M)) (hD : ∀ t, t.Prime → t ∣ D → P < t) :
    ¬ (q ^ e ∣ M * D) := by
  intro h
  have hcop : (q ^ e).Coprime D := by
    apply Nat.Coprime.pow_left
    rw [hq.coprime_iff_not_dvd]
    intro hqD; have := hD q hq hqD; omega
  exact hM (hcop.dvd_of_dvd_mul_right h)

lemma not_isTerm_of_bad_p {k p : ℕ} (hPP : PrimPractical p) (h2 : k ≤ 2 * p) (hlt : p < k)
    (hbad : ¬ Practical (k - p)) : ¬ IsTerm k := by
  intro hterm
  exact hbad (hterm.2 p hPP h2 hlt).1

lemma lt_sub_of_le_add {a b c d : ℕ} (h : b + c ≤ a) (hcd : d < c) : d < a - b := by omega

lemma sub_lt_of_add {a b c : ℕ} (h : b + c ≤ a) (hc : 0 < c) : b < a := by omega

lemma le_of_add_le {a b c : ℕ} (h : b + c ≤ a) : b ≤ a := by omega

def witnessCase2 : List ℕ :=
  [210, 0, 210, 0, 0, 0, 210, 0, 210, 0, 0, 0, 210, 0, 210, 0, 0, 0, 210, 0, 210, 0, 0, 0, 204, 0,
   210, 0, 0, 0, 210, 0, 204, 0, 0, 0, 210, 0, 210, 0, 0, 0, 210, 0, 210, 0, 0, 0, 210, 0, 204, 0,
   0, 0, 210, 0, 210, 0, 0, 0, 210, 0, 210, 0, 0, 0, 210, 0, 210, 0, 0, 0, 210, 0, 210, 0, 0, 0,
   330, 0, 210, 0, 0, 0, 210, 0, 330, 0, 0, 0, 330, 0, 390, 0, 0, 0, 390, 0, 330, 0, 0, 0, 330, 0,
   390, 0, 0, 0, 330, 0, 390, 0, 0, 0, 330, 0, 330, 0, 0, 0, 330, 0, 330, 0, 0, 0, 330, 0, 390, 0,
   0, 0, 330, 0, 330, 0, 0, 0, 390, 0, 462, 0, 0, 0, 390, 0, 330, 0, 0, 0, 390, 0, 390, 0, 0, 0,
   330, 0, 330, 0, 0, 0, 330, 0, 330, 0, 0, 0, 462, 0, 546, 0, 0, 0, 330, 0, 390, 0, 0, 0, 462, 0,
   330, 0, 0, 0, 330, 0, 330, 0, 0, 0, 390, 0, 390, 0, 0, 0, 330, 0, 462, 0, 0, 0, 330, 0, 510, 0,
   0, 0, 546, 0, 390, 0, 0, 0, 390, 0, 390, 0, 0, 0, 462, 0, 462, 0, 0, 0, 390, 0, 462, 0, 0, 0,
   390, 0, 390, 0, 0, 0, 462, 0, 390, 0, 0, 0, 510, 0, 390, 0]

def witnessCase5 : List ℕ :=
  [140, 140, 210, 210, 210, 210, 210, 330, 330, 330, 390, 330, 390, 390, 330, 330, 390, 546, 462,
   390, 510, 390, 462, 546, 462, 570, 510, 462, 570, 510, 546, 570, 546, 546, 570, 690, 690, 714,
   690, 690, 714, 798, 858, 858, 690, 690, 714, 798, 798, 930, 798, 798, 858, 870, 870, 798, 858,
   858, 858, 930, 858, 870, 966, 930, 966, 966, 930, 966, 1110, 966, 1110, 1110, 1218, 1110, 1122,
   1110, 1122, 1122, 1122, 1110, 1110, 1110, 1122, 1290, 1230, 1218, 1218, 1254, 1218, 1230, 1218,
   1230, 1254, 1290, 1302, 1326, 1290, 1302, 1326, 1482, 1554, 1410, 1518, 1410, 1410, 1410, 1482,
   1482, 1482, 1554, 1518, 1482, 1518, 1518, 1554, 1518, 1590, 1554, 1590, 1770, 1590, 1722, 1806,
   1770, 1722, 1806, 1770, 1722, 1722, 1722, 1770, 1770, 1722, 1830, 1770, 1794, 1770, 1794, 1806,
   1830, 1914, 1974, 1914, 2190, 1974, 1914, 1914, 1914, 2046, 1974, 1974, 1974, 1974, 2046, 2010,
   2010, 2010, 2262, 2190, 2046, 2130, 2130, 2262, 2130, 2226, 2130, 2310, 2226, 2190, 2190, 2310,
   2190, 2226, 2310, 2226, 2418, 2310, 2262, 2442, 2310, 2418, 2310, 2418, 2442, 2706, 2418, 2418,
   2442, 2418, 2418, 2442, 2478, 2478, 2478, 2562, 2478, 2838, 2706]

def witnessCase6 : List ℕ :=
  [210, 220, 210, 210, 210, 210, 210, 330, 330, 330, 330, 390, 330, 330, 462, 510, 330, 390, 510,
   462, 390, 510, 510, 462, 462, 462, 462, 510, 510, 714, 510, 510, 714, 690, 546, 570, 690, 714,
   858, 798, 690, 714, 690, 690, 714, 690, 690, 714, 798, 798, 858, 870, 858, 798, 798, 798, 870,
   858, 870, 858, 858, 966, 930, 930, 966, 930, 1110, 966, 1110, 966, 1110, 1122, 1218, 1110, 1218,
   1110, 1110, 1110, 1230, 1122, 1110, 1110, 1230, 1218, 1218, 1218, 1230, 1254, 1218, 1218, 1218,
   1254, 1290, 1290, 1326, 1482, 1290, 1326, 1410, 1326, 1482, 1410, 1518, 1554, 1482, 1410, 1410,
   1518, 1482, 1482, 1482, 1482, 1518, 1554, 1554, 1518, 1554, 1794, 1554, 1722, 1722, 1590, 1770,
   1722, 1794, 1722, 1794, 1770, 1722, 1914, 1722, 1722, 1770, 1770, 1794, 1770, 1770, 1794, 1830,
   1914, 2010, 1830, 1914, 2010, 1974, 2010, 1914, 1914, 1914, 1974, 2010, 2010, 1974, 1974, 2226,
   2046, 2046, 2046, 2130, 2046, 2226, 2190, 2130, 2190, 2262, 2130, 2130, 2190, 2262, 2226, 2190,
   2442, 2226, 2262, 2418, 2262, 2562]

def witnessCase7a : List ℕ :=
  [462, 858, 0, 1914, 2262, 0, 3102, 3498, 0, 4290, 5226, 0, 5478, 6006, 0, 7062, 7194, 0, 8034,
   8502, 0, 9690, 9906, 0, 10686, 11730, 0, 11778, 12246, 0, 13026, 13566, 0, 14586, 14790, 0]

def witnessCase7b : List ℕ :=
  [1326, 2706, 4026, 5214, 6402, 7566, 9042, 10218, 11622, 12714, 14430, 15510, 16422, 17670,
   18942, 20202, 21714, 23370]

-- Scale cover tables (verified by decide below)
def coverCase14 : List (List (List ℕ)) :=
  [[[5, 7]], [[5, 13]], [[7, 17]], [[5, 47]], [[7, 67]]]

def coverCase2 : List (List (List ℕ)) :=
  [[[31]], [[61]], [[113]], [[223]], [[443]]]

def coverCase3 : List (List (List ℕ)) :=
  [[[11]], [[19]], [[37]], [[43]], [[7, 11]], [[11, 13]], [[7, 37]], [[11, 47]], [[13, 79]]]

def coverCase5 : List (List (List ℕ)) :=
  [[[53], [47], [41]], [[79], [73], [71]], [[139], [137], [131]], [[13, 19], [13, 17], [173]],
   [[17, 19], [13, 23], [13, 19]], [[17, 29], [13, 37], [13, 29]], [[17, 43], [23, 31], [17, 41]],
   [[13, 107], [19, 73], [17, 79]], [[17, 157], [43, 61], [13, 199]], [[13, 397], [19, 271], [37, 139]],
   [[19, 541], [43, 239], [31, 331]], [[73, 281], [103, 199], [31, 661]], [[107, 383], [43, 953], [163, 251]],
   [[23, 3557], [179, 457], [53, 1543]], [[41, 3989], [67, 2441], [113, 1447]],
   [[79, 4139], [43, 7603], [79, 4133]], [[83, 7867], [79, 8263], [73, 8933]]]

def coverCase6a : List (List (List ℕ)) :=
  [[[11, 17], [11, 13]], [[11, 23], [13, 19]], [[17, 29], [13, 37]],
   [[13, 73], [23, 41]], [[17, 109], [19, 97]], [[29, 127], [13, 283]]]

def coverCase6b : List (List (List ℕ)) :=
  [[[11, 13]], [[11, 23]], [[17, 29]], [[11, 89]], [[19, 103]]]

def coverCase7a : List (List (List ℕ)) :=
  [[[97], [89], [83]], [[163], [157], [151]], [[293], [283], [281]], [[557], [19, 29], [547]],
   [[23, 47], [29, 37], [23, 43]], [[37, 53], [19, 103], [29, 67]], [[53, 73], [23, 167], [43, 89]],
   [[29, 263], [19, 401], [23, 331]], [[31, 491], [67, 227], [23, 661]], [[113, 269], [23, 1321], [37, 821]],
   [[79, 769], [41, 1481], [109, 557]], [[23, 5279], [73, 1663], [67, 1811]],
   [[43, 5641], [29, 8363], [31, 7823]], [[31, 15643], [31, 15641], [37, 13103]],
   [[37, 26203], [37, 26189], [41, 23633]], [[53, 36563], [59, 32843], [53, 36551]],
   [[79, 49043], [79, 49037], [79, 49033]], [[107, 72229], [107, 72227], [107, 72223]],
   [[149, 102611], [149, 102607], [149, 102593]], [[211, 142547], [211, 142543], [211, 142537]],
   [[293, 201121], [293, 201119], [293, 201107]]]

def coverCase7c : List (List (List ℕ)) :=
  [[[31, 113], [23, 151], [19, 181], [47, 73]], [[41, 167], [19, 359], [67, 101], [29, 233]],
   [[59, 229], [23, 587], [103, 131], [97, 139]], [[59, 457], [29, 929], [23, 1171], [71, 379]],
   [[173, 311], [23, 2339], [37, 1453], [59, 911]], [[47, 2287], [19, 5657], [23, 4673], [31, 3467]],
   [[59, 3643], [29, 7411], [23, 9343], [37, 5807]], [[31, 13859], [29, 14813], [41, 10477], [37, 11597]]]

-- Helper: prove `¬ Practical m` for the common small `d` obstructions
lemma not_practical_odd {m : ℕ} (hm : 1 < m) (hodd : ¬ (2 ∣ m)) : ¬ Practical m := by
  refine not_practical_of_div_gap (d := 1) Nat.one_pos (one_dvd m) hm ?_
  intro q hq hqle hqd
  rw [divSum_one] at hqle
  have : q = 2 := by have := hq.two_le; omega
  subst this; rw [Nat.div_one] at hqd; exact hodd hqd

lemma not_practical_mod12 {m : ℕ} (hm : 2 < m) (h2 : 2 ∣ m) (h4 : ¬ (4 ∣ m)) (h3 : ¬ (3 ∣ m)) :
    ¬ Practical m := by
  refine not_practical_of_div_gap (d := 2) (by decide) h2 hm ?_
  intro q hq hqle hqd
  have hsig : divSum 2 = 3 := by decide
  rw [hsig] at hqle
  have hq2 : 2 ≤ q := hq.two_le
  interval_cases q
  · exact h4 (by simpa using dvd_of_dvd_div_mul h2 (e := 1) (by decide) hqd)
  · exact h3 (dvd_trans hqd (Nat.div_dvd_of_dvd h2))
  · exact absurd hq (by decide)

lemma not_practical_d4 {m : ℕ} (hm : 4 < m) (h4 : 4 ∣ m) (h8 : ¬ (8 ∣ m))
    (h3 : ¬ (3 ∣ m)) (h5 : ¬ (5 ∣ m)) (h7 : ¬ (7 ∣ m)) : ¬ Practical m := by
  refine not_practical_of_div_gap (d := 4) (by decide) h4 hm ?_
  intro q hq hqle hqd
  have hsig : divSum 4 = 7 := by decide
  rw [hsig] at hqle
  have hq2 : 2 ≤ q := hq.two_le
  interval_cases q
  · exact h8 (by simpa using dvd_of_dvd_div_mul h4 (e := 2) (by decide) hqd)
  · exact h3 (dvd_trans hqd (Nat.div_dvd_of_dvd h4))
  · exact absurd hq (by decide)
  · exact h5 (dvd_trans hqd (Nat.div_dvd_of_dvd h4))
  · exact absurd hq (by decide)
  · exact h7 (dvd_trans hqd (Nat.div_dvd_of_dvd h4))
  · exact absurd hq (by decide)

lemma not_practical_d6 {m : ℕ} (hm : 6 < m) (h6 : 6 ∣ m) (h4 : ¬ (4 ∣ m)) (h9 : ¬ (9 ∣ m))
    (h5 : ¬ (5 ∣ m)) (h7 : ¬ (7 ∣ m)) (h11 : ¬ (11 ∣ m)) (h13 : ¬ (13 ∣ m)) : ¬ Practical m := by
  refine not_practical_of_div_gap (d := 6) (by decide) h6 hm ?_
  intro q hq hqle hqd
  have hsig : divSum 6 = 12 := by decide
  rw [hsig] at hqle
  have hq2 : 2 ≤ q := hq.two_le
  interval_cases q
  · exact h4 (by simpa using dvd_of_dvd_div_mul h6 (e := 1) (by decide) hqd)
  · exact h9 (by simpa using dvd_of_dvd_div_mul h6 (e := 1) (by decide) hqd)
  · exact absurd hq (by decide)
  · exact h5 (dvd_trans hqd (Nat.div_dvd_of_dvd h6))
  · exact absurd hq (by decide)
  · exact h7 (dvd_trans hqd (Nat.div_dvd_of_dvd h6))
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact h11 (dvd_trans hqd (Nat.div_dvd_of_dvd h6))
  · exact absurd hq (by decide)
  · exact h13 (dvd_trans hqd (Nat.div_dvd_of_dvd h6))

lemma not_practical_d8 {m : ℕ} (hm : 8 < m) (h8 : 8 ∣ m) (h16 : ¬ (16 ∣ m))
    (h3 : ¬ (3 ∣ m)) (h5 : ¬ (5 ∣ m)) (h7 : ¬ (7 ∣ m)) (h11 : ¬ (11 ∣ m)) (h13 : ¬ (13 ∣ m)) :
    ¬ Practical m := by
  refine not_practical_of_div_gap (d := 8) (by decide) h8 hm ?_
  intro q hq hqle hqd
  have hsig : divSum 8 = 15 := by decide
  rw [hsig] at hqle
  have hq2 : 2 ≤ q := hq.two_le
  interval_cases q
  · exact h16 (by simpa using dvd_of_dvd_div_mul h8 (e := 3) (by decide) hqd)
  · exact h3 (dvd_trans hqd (Nat.div_dvd_of_dvd h8))
  · exact absurd hq (by decide)
  · exact h5 (dvd_trans hqd (Nat.div_dvd_of_dvd h8))
  · exact absurd hq (by decide)
  · exact h7 (dvd_trans hqd (Nat.div_dvd_of_dvd h8))
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact h11 (dvd_trans hqd (Nat.div_dvd_of_dvd h8))
  · exact absurd hq (by decide)
  · exact h13 (dvd_trans hqd (Nat.div_dvd_of_dvd h8))
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)

lemma not_practical_d12 {m : ℕ} (hm : 12 < m) (h12 : 12 ∣ m) (h8 : ¬ (8 ∣ m)) (h9 : ¬ (9 ∣ m))
    (h5 : ¬ (5 ∣ m)) (h7 : ¬ (7 ∣ m)) (h11 : ¬ (11 ∣ m)) (h13 : ¬ (13 ∣ m))
    (h17 : ¬ (17 ∣ m)) (h19 : ¬ (19 ∣ m)) (h23 : ¬ (23 ∣ m)) (h29 : ¬ (29 ∣ m)) :
    ¬ Practical m := by
  refine not_practical_of_div_gap (d := 12) (by decide) h12 hm ?_
  intro q hq hqle hqd
  have hsig : divSum 12 = 28 := by decide
  rw [hsig] at hqle
  have hq2 : 2 ≤ q := hq.two_le
  interval_cases q <;> first
    | exact absurd hq (by decide)
    | exact h8 (by simpa using dvd_of_dvd_div_mul h12 (e := 2) (by decide) hqd)
    | exact h9 (by simpa using dvd_of_dvd_div_mul h12 (e := 1) (by decide) hqd)
    | exact h5 (dvd_trans hqd (Nat.div_dvd_of_dvd h12))
    | exact h7 (dvd_trans hqd (Nat.div_dvd_of_dvd h12))
    | exact h11 (dvd_trans hqd (Nat.div_dvd_of_dvd h12))
    | exact h13 (dvd_trans hqd (Nat.div_dvd_of_dvd h12))
    | exact h17 (dvd_trans hqd (Nat.div_dvd_of_dvd h12))
    | exact h19 (dvd_trans hqd (Nat.div_dvd_of_dvd h12))
    | exact h23 (dvd_trans hqd (Nat.div_dvd_of_dvd h12))
    | exact h29 (dvd_trans hqd (Nat.div_dvd_of_dvd h12))

lemma not_practical_d16 {m : ℕ} (hm : 16 < m) (h16 : 16 ∣ m) (h32 : ¬ (32 ∣ m))
    (hodd : ∀ q, q.Prime → 3 ≤ q → q ≤ 31 → ¬ (q ∣ m)) : ¬ Practical m := by
  refine not_practical_of_div_gap (d := 16) (by decide) h16 hm ?_
  intro q hq hqle hqd
  have hsig : divSum 16 = 31 := by decide
  rw [hsig] at hqle
  by_cases hq2 : q = 2
  · subst hq2
    exact h32 (by simpa using dvd_of_dvd_div_mul h16 (e := 4) (by decide) hqd)
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hq31 : q ≤ 31 := by
      by_contra hgt
      have : q = 32 := by omega
      subst this; exact absurd hq (by decide)
    exact hodd q hq hq3 hq31 (dvd_trans hqd (Nat.div_dvd_of_dvd h16))

lemma not_practical_d18 {m : ℕ} (hm : 18 < m) (h18 : 18 ∣ m) (h4 : ¬ (4 ∣ m)) (h27 : ¬ (27 ∣ m))
    (hodd : ∀ q, q.Prime → 5 ≤ q → q ≤ 37 → ¬ (q ∣ m)) : ¬ Practical m := by
  refine not_practical_of_div_gap (d := 18) (by decide) h18 hm ?_
  intro q hq hqle hqd
  have hsig : divSum 18 = 39 := by decide
  rw [hsig] at hqle
  by_cases hq2 : q = 2
  · subst hq2; exact h4 (by simpa using dvd_of_dvd_div_mul h18 (e := 1) (by decide) hqd)
  · by_cases hq3 : q = 3
    · subst hq3; exact h27 (by simpa using dvd_of_dvd_div_mul h18 (e := 2) (by decide) hqd)
    · have hq5 : 5 ≤ q := by
        have := hq.two_le
        have : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
        omega
      have hq37 : q ≤ 37 := by
        by_contra hgt
        have : q = 38 ∨ q = 39 ∨ q = 40 := by omega
        rcases this with rfl | rfl | rfl <;> exact absurd hq (by decide)
      exact hodd q hq hq5 hq37 (dvd_trans hqd (Nat.div_dvd_of_dvd h18))

-- Case 1: k odd, k ≥ 250
lemma case1_odd {k : ℕ} (hk : 250 ≤ k) (hodd : ¬ (2 ∣ k)) : ¬ IsTerm k := by
  by_cases hle : k ≤ 2941
  · have hb := checkBase_sound (M := 6) (P := 3) (sig := 12) (by decide)
    have hcov : checkScaleCover 6 3 12 4 [] 220 2941 coverCase14 = true := by decide
    rw [← hb.2.2.1] at hcov
    obtain ⟨D, _, hPP, h2, hsub, _⟩ :=
      checkScaleCover_sound hb.1 hb.2.1 hb.2.2.2 hcov k (by linarith) hle
    refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
    exact not_practical_odd (Nat.lt_sub_of_add_lt (by linarith))
      (not_dvd_sub_of_not_dvd_dvd (by linarith) hodd (dvd_mul_of_dvd_left (by decide) D))
  · have hb := checkBase_sound (M := 210) (P := 7) (sig := 576) (by decide)
    obtain ⟨D, _, hPP, h2, hsub, _⟩ :=
      exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
        (by rw [hb.2.2.1]; decide) (by linarith)
    refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
    exact not_practical_odd (Nat.lt_sub_of_add_lt (by linarith))
      (not_dvd_sub_of_not_dvd_dvd (by linarith) hodd (dvd_mul_of_dvd_left (by decide) D))

-- Case 2: 2 ∣ k, ¬ (4 ∣ k), ¬ (3 ∣ k), k ≥ 250
set_option maxRecDepth 2000 in
lemma case2_mod12 {k : ℕ} (hk : 250 ≤ k) (h2k : 2 ∣ k) (h4k : ¬ (4 ∣ k)) (h3k : ¬ (3 ∣ k)) :
    ¬ IsTerm k := by
  by_cases hlt750 : k < 750
  · have hchk : checkWitnessList 250 2 (fun n => !(n % 4 == 0) && !(n % 3 == 0)) witnessCase2 = true := by
      decide
    have hidx : (k - 250) / 2 < witnessCase2.length := by
      have : witnessCase2.length = 250 := by decide
      omega
    have hkeq : 250 + (k - 250) / 2 * 2 = k := by omega
    have hpred : (!(k % 4 == 0) && !(k % 3 == 0)) = true := by
      have hm4 : k % 4 ≠ 0 := fun h => h4k (Nat.dvd_of_mod_eq_zero h)
      have hm3 : k % 3 ≠ 0 := fun h => h3k (Nat.dvd_of_mod_eq_zero h)
      simp [beq_false_of_ne hm4, beq_false_of_ne hm3]
    have := checkWitnessList_sound 250 2 _ witnessCase2 hchk ((k - 250) / 2) hidx (by rwa [hkeq])
    rwa [hkeq] at this
  · by_cases hlt7000 : k ≤ 7000
    · have kill_p : ∀ p, isPrimPracticalBool p = true → 12 ∣ p → k ≤ 2 * p → p + 4 ≤ k → ¬ IsTerm k := by
        intro p hp h12p h2p hsub
        refine not_isTerm_of_bad_p ((isPrimPracticalBool_iff p).mp hp) h2p (by linarith) ?_
        exact not_practical_mod12 (Nat.lt_sub_of_add_lt (by linarith))
          (Nat.dvd_sub h2k (dvd_trans (by decide : 2 ∣ 12) h12p))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h4k (dvd_trans (by decide : 4 ∣ 12) h12p))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h3k (dvd_trans (by decide : 3 ∣ 12) h12p))
      by_cases h1 : k ≤ 1488
      · exact kill_p 744 (by decide) (by decide) (by linarith) (by linarith)
      · by_cases h2 : k ≤ 2952
        · exact kill_p 1476 (by decide) (by decide) (by linarith) (by linarith)
        · by_cases h3 : k ≤ 5688
          · exact kill_p 2844 (by decide) (by decide) (by linarith) (by linarith)
          · exact kill_p 5424 (by decide) (by decide) (by linarith) (by linarith)
    · by_cases hle : k ≤ 147289
      · have hb := checkBase_sound (M := 204) (P := 17) (sig := 504) (by decide)
        have hcov : checkScaleCover 204 17 504 4 [] 7000 147289 coverCase2 = true := by decide
        rw [← hb.2.2.1] at hcov
        obtain ⟨D, _, hPP, h2, hsub, _⟩ :=
          checkScaleCover_sound hb.1 hb.2.1 hb.2.2.2 hcov k (by linarith) hle
        refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
        exact not_practical_mod12 (Nat.lt_sub_of_add_lt (by linarith))
          (Nat.dvd_sub h2k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h4k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h3k (dvd_mul_of_dvd_left (by decide) D))
      · have hb := checkBase_sound (M := 3876) (P := 19) (sig := 10080) (by decide)
        obtain ⟨D, _, hPP, h2, hsub, _⟩ :=
          exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
            (by rw [hb.2.2.1]; decide) (by linarith)
        refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
        exact not_practical_mod12 (Nat.lt_sub_of_add_lt (by linarith))
          (Nat.dvd_sub h2k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h4k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h3k (dvd_mul_of_dvd_left (by decide) D))

-- Case 3: 2 ∣ k, ¬ (4 ∣ k), 3 ∣ k, k ≥ 250
lemma case3_mod12 {k : ℕ} (hk : 250 ≤ k) (h2k : 2 ∣ k) (h4k : ¬ (4 ∣ k)) (h3k : 3 ∣ k) :
    ¬ IsTerm k := by
  by_cases hle : k ≤ 33881
  · have hb := checkBase_sound (M := 20) (P := 5) (sig := 42) (by decide)
    have hcov : checkScaleCover 20 5 42 4 [] 250 33881 coverCase3 = true := by decide
    rw [← hb.2.2.1] at hcov
    obtain ⟨D, _, hPP, h2, hsub, hfacD, _⟩ :=
      checkScaleCover_sound hb.1 hb.2.1 hb.2.2.2 hcov k hk hle
    refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
    exact not_practical_mod12 (Nat.lt_sub_of_add_lt (by linarith))
      (Nat.dvd_sub h2k (dvd_mul_of_dvd_left (by decide) D))
      (not_dvd_sub_of_not_dvd_dvd (by linarith) h4k (dvd_mul_of_dvd_left (by decide) D))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k
        (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
  · have hb := checkBase_sound (M := 1540) (P := 11) (sig := 4032) (by decide)
    obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
      exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
        (by rw [hb.2.2.1]; decide) (by linarith)
    refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
    exact not_practical_mod12 (Nat.lt_sub_of_add_lt (by linarith))
      (Nat.dvd_sub h2k (dvd_mul_of_dvd_left (by decide) D))
      (not_dvd_sub_of_not_dvd_dvd (by linarith) h4k (dvd_mul_of_dvd_left (by decide) D))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k
        (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))

-- Case 4: 4 ∣ k, ¬ (3 ∣ k), k ≥ 250
lemma case4_mod12 {k : ℕ} (hk : 250 ≤ k) (h4k : 4 ∣ k) (h3k : ¬ (3 ∣ k)) : ¬ IsTerm k := by
  have h2k : 2 ∣ k := dvd_trans (by decide : 2 ∣ 4) h4k
  by_cases hle : k ≤ 2941
  · have hb := checkBase_sound (M := 6) (P := 3) (sig := 12) (by decide)
    have hcov : checkScaleCover 6 3 12 4 [] 220 2941 coverCase14 = true := by decide
    rw [← hb.2.2.1] at hcov
    obtain ⟨D, _, hPP, h2, hsub, hfacD, _⟩ :=
      checkScaleCover_sound hb.1 hb.2.1 hb.2.2.2 hcov k (by linarith) hle
    refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
    exact not_practical_mod12 (Nat.lt_sub_of_add_lt (by linarith))
      (Nat.dvd_sub h2k (dvd_mul_of_dvd_left (by decide) D))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
        (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacD))
      (not_dvd_sub_of_not_dvd_dvd (by linarith) h3k (dvd_mul_of_dvd_left (by decide) D))
  · have hb := checkBase_sound (M := 210) (P := 7) (sig := 576) (by decide)
    obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
      exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
        (by rw [hb.2.2.1]; decide) (by linarith)
    refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
    exact not_practical_mod12 (Nat.lt_sub_of_add_lt (by linarith))
      (Nat.dvd_sub h2k (dvd_mul_of_dvd_left (by decide) D))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
        (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacD))
      (not_dvd_sub_of_not_dvd_dvd (by linarith) h3k (dvd_mul_of_dvd_left (by decide) D))

-- Case 5: 4 ∣ k, ¬ (8 ∣ k), 3 ∣ k, k ≥ 250
set_option maxRecDepth 2000 in
lemma case5_v2_2 {k : ℕ} (hk : 250 ≤ k) (h4k : 4 ∣ k) (h8k : ¬ (8 ∣ k)) (h3k : 3 ∣ k) :
    ¬ IsTerm k := by
  by_cases hle5000 : k ≤ 5000
  · have hchk : checkWitnessList 252 24 (fun _ => true) witnessCase5 = true := by decide
    have hidx : (k - 252) / 24 < witnessCase5.length := by
      have : witnessCase5.length = 198 := by decide
      omega
    have hkeq : 252 + (k - 252) / 24 * 24 = k := by omega
    have := checkWitnessList_sound 252 24 _ witnessCase5 hchk ((k - 252) / 24) hidx rfl
    rwa [hkeq] at this
  · by_cases hle : k ≤ 67429041
    · have hb := checkBase_sound (M := 88) (P := 11) (sig := 180) (by decide)
      have hcov : checkScaleCover 88 11 180 8 [5, 7] 5000 67429041 coverCase5 = true := by decide
      rw [← hb.2.2.1] at hcov
      obtain ⟨D, _, hPP, h2, hsub, hfacD, hmods⟩ :=
        checkScaleCover_sound hb.1 hb.2.1 hb.2.2.2 hcov k (by linarith) hle
      refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
      exact not_practical_d4 (Nat.lt_sub_of_add_lt (by linarith))
        (Nat.dvd_sub h4k (dvd_mul_of_dvd_left (by decide) D))
        (not_dvd_sub_of_not_dvd_dvd (by linarith) h8k (dvd_mul_of_dvd_left (by decide) D))
        (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k
          (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
        (not_dvd_sub_of_mod_ne (by linarith) (hmods 5 (by simp)))
        (not_dvd_sub_of_mod_ne (by linarith) (hmods 7 (by simp)))
    · by_cases h5k : 5 ∣ k
      · by_cases h7k : 7 ∣ k
        · have hb := checkBase_sound (M := 1144) (P := 13) (sig := 2520) (by decide)
          obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
            exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
              (by rw [hb.2.2.1]; decide) (by linarith)
          refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
          exact not_practical_d4 (Nat.lt_sub_of_add_lt (by linarith))
            (Nat.dvd_sub h4k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h8k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
        · have hb := checkBase_sound (M := 201544) (P := 61) (sig := 446400) (by decide)
          obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
            exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
              (by rw [hb.2.2.1]; decide) (by linarith)
          refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
          exact not_practical_d4 (Nat.lt_sub_of_add_lt (by linarith))
            (Nat.dvd_sub h4k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h8k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h7k (dvd_mul_of_dvd_left (by decide) D))
      · by_cases h7k : 7 ∣ k
        · have hb := checkBase_sound (M := 99640) (P := 53) (sig := 233280) (by decide)
          obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
            exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
              (by rw [hb.2.2.1]; decide) (by linarith)
          refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
          exact not_practical_d4 (Nat.lt_sub_of_add_lt (by linarith))
            (Nat.dvd_sub h4k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h8k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h5k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
        · by_cases hmid : k ≤ 24344506761
          · have hb := checkBase_sound (M := 97160) (P := 347) (sig := 250560) (by decide)
            obtain ⟨q, hqp, hPq, hPP, h2, hsub⟩ :=
              exists_primPractical_step (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
                (by linarith) (by rw [hb.2.2.1]; linarith)
            have hfacQ : ∀ t, t.Prime → t ∣ q → 347 < t := fun t ht htq => by
              have : t = q := (Nat.prime_dvd_prime_iff_eq ht hqp).mp htq; subst this; exact hPq
            refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
            exact not_practical_d4 (Nat.lt_sub_of_add_lt (by linarith))
              (Nat.dvd_sub h4k (dvd_mul_of_dvd_left (by decide) q))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h8k (dvd_mul_of_dvd_left (by decide) q))
              (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacQ))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h5k (dvd_mul_of_dvd_left (by decide) q))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h7k (dvd_mul_of_dvd_left (by decide) q))
          · have hb := checkBaseExt_sound (M := 97160) (P := 347) (sig := 250560) (q := 349)
              (by decide) (by decide) (by decide) (by decide)
            obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
              exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
                (by rw [hb.2.2.1]; decide) (by linarith)
            refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
            exact not_practical_d4 (Nat.lt_sub_of_add_lt (by linarith))
              (Nat.dvd_sub h4k (dvd_mul_of_dvd_left (by decide) D))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h8k (dvd_mul_of_dvd_left (by decide) D))
              (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h5k (dvd_mul_of_dvd_left (by decide) D))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h7k (dvd_mul_of_dvd_left (by decide) D))

-- Case 6: 8 ∣ k, 3 ∣ k, (¬ (5 ∣ k) ∨ ¬ (7 ∣ k)), k ≥ 250
set_option maxRecDepth 2000 in
lemma case6_no57 {k : ℕ} (hk : 250 ≤ k) (h8k : 8 ∣ k) (h3k : 3 ∣ k) (h57 : ¬ (5 ∣ k) ∨ ¬ (7 ∣ k)) :
    ¬ IsTerm k := by
  have h4k : 4 ∣ k := dvd_trans (by decide : 4 ∣ 8) h8k
  by_cases hle4500 : k ≤ 4500
  · have hchk : checkWitnessList 264 24 (fun _ => true) witnessCase6 = true := by decide
    have hidx : (k - 264) / 24 < witnessCase6.length := by
      have : witnessCase6.length = 177 := by decide
      omega
    have hkeq : 264 + (k - 264) / 24 * 24 = k := by omega
    have := checkWitnessList_sound 264 24 _ witnessCase6 hchk ((k - 264) / 24) hidx rfl
    rwa [hkeq] at this
  · by_cases h5k : 5 ∣ k
    · have h7k : ¬ (7 ∣ k) := h57.resolve_left (not_not.mpr h5k)
      by_cases hle : k ≤ 104105
      · have hb := checkBase_sound (M := 28) (P := 7) (sig := 56) (by decide)
        have hcov : checkScaleCover 28 7 56 8 [] 4500 104105 coverCase6b = true := by decide
        rw [← hb.2.2.1] at hcov
        obtain ⟨D, _, hPP, h2, hsub, hfacD, _⟩ :=
          checkScaleCover_sound hb.1 hb.2.1 hb.2.2.2 hcov k (by linarith) hle
        refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
        exact not_practical_d4 (Nat.lt_sub_of_add_lt (by linarith))
          (Nat.dvd_sub h4k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h8k
            (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 3) (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h7k (dvd_mul_of_dvd_left (by decide) D))
      · have hb := checkBase_sound (M := 4004) (P := 13) (sig := 9408) (by decide)
        obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
          exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
            (by rw [hb.2.2.1]; decide) (by linarith)
        refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
        exact not_practical_d4 (Nat.lt_sub_of_add_lt (by linarith))
          (Nat.dvd_sub h4k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h8k
            (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 3) (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h7k (dvd_mul_of_dvd_left (by decide) D))
    · by_cases hle : k ≤ 74361
      · have hb := checkBase_sound (M := 20) (P := 7) (sig := 42) (by decide)
        have hcov : checkScaleCover 20 7 42 8 [7] 4000 74361 coverCase6a = true := by decide
        rw [← hb.2.2.1] at hcov
        obtain ⟨D, _, hPP, h2, hsub, hfacD, hmods⟩ :=
          checkScaleCover_sound hb.1 hb.2.1 hb.2.2.2 hcov k (by linarith) hle
        refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
        exact not_practical_d4 (Nat.lt_sub_of_add_lt (by linarith))
          (Nat.dvd_sub h4k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h8k
            (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 3) (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h5k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_mod_ne (by linarith) (hmods 7 (by simp)))
      · by_cases h7k : 7 ∣ k
        · have hb := checkBase_sound (M := 2860) (P := 13) (sig := 7056) (by decide)
          obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
            exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
              (by rw [hb.2.2.1]; decide) (by linarith)
          refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
          exact not_practical_d4 (Nat.lt_sub_of_add_lt (by linarith))
            (Nat.dvd_sub h4k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h8k
              (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 3) (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h5k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
        · have hb := checkBase_sound (M := 1540) (P := 11) (sig := 4032) (by decide)
          obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
            exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
              (by rw [hb.2.2.1]; decide) (by linarith)
          refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
          exact not_practical_d4 (Nat.lt_sub_of_add_lt (by linarith))
            (Nat.dvd_sub h4k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h8k
              (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 3) (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h3k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h5k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h7k (dvd_mul_of_dvd_left (by decide) D))

-- Case 7a: 840 ∣ k, ¬ (9 ∣ k)
set_option maxRecDepth 2000 in
lemma case7a_v3_1 {k : ℕ} (hk : 840 ≤ k) (h840 : 840 ∣ k) (h9k : ¬ (9 ∣ k)) : ¬ IsTerm k := by
  have h4k : 4 ∣ k := dvd_trans (by decide : 4 ∣ 840) h840
  have h6k : 6 ∣ k := dvd_trans (by decide : 6 ∣ 840) h840
  have h5k : 5 ∣ k := dvd_trans (by decide : 5 ∣ 840) h840
  have h7k : 7 ∣ k := dvd_trans (by decide : 7 ∣ 840) h840
  by_cases hle30 : k ≤ 30000
  · have hchk : checkWitnessList 840 840 (fun n => !(n % 9 == 0)) witnessCase7a = true := by decide
    obtain ⟨t, rfl⟩ := h840
    have ht1 : 1 ≤ t := by nlinarith
    have ht36 : t - 1 < witnessCase7a.length := by
      have hlen : witnessCase7a.length = 36 := by decide
      rw [hlen]
      exact Nat.sub_lt_left_of_lt_add ht1 (by linarith)
    have hkeq : 840 + (t - 1) * 840 = 840 * t := by
      have : 1 + (t - 1) = t := Nat.add_sub_of_le ht1
      calc 840 + (t - 1) * 840 = (1 + (t - 1)) * 840 := by ring
        _ = t * 840 := by rw [this]
        _ = 840 * t := mul_comm t 840
    have hpred : (!((840 * t) % 9 == 0)) = true := by
      have : (840 * t) % 9 ≠ 0 := fun h => h9k (Nat.dvd_of_mod_eq_zero h)
      simp [beq_false_of_ne this]
    have := checkWitnessList_sound 840 840 _ witnessCase7a hchk (t - 1) ht36 (by rwa [hkeq])
    rwa [hkeq] at this
  · by_cases hle : k ≤ 21151736893
    · have hb := checkBase_sound (M := 306) (P := 17) (sig := 702) (by decide)
      have hcov : checkScaleCover 306 17 702 13 [11, 13] 30000 21151736893 coverCase7a = true := by decide
      rw [← hb.2.2.1] at hcov
      obtain ⟨D, _, hPP, h2, hsub, hfacD, hmods⟩ :=
        checkScaleCover_sound hb.1 hb.2.1 hb.2.2.2 hcov k (by linarith) hle
      refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
      exact not_practical_d6 (Nat.lt_sub_of_add_lt (by linarith))
        (Nat.dvd_sub h6k (dvd_mul_of_dvd_left (by decide) D))
        (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
          (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacD))
        (not_dvd_sub_of_not_dvd_dvd (by linarith) h9k (dvd_mul_of_dvd_left (by decide) D))
        (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
        (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
        (not_dvd_sub_of_mod_ne (by linarith) (hmods 11 (by simp)))
        (not_dvd_sub_of_mod_ne (by linarith) (hmods 13 (by simp)))
    · by_cases h11k : 11 ∣ k
      · by_cases h13k : 13 ∣ k
        · have hb := checkBase_sound (M := 5814) (P := 19) (sig := 14040) (by decide)
          obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
            exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
              (by rw [hb.2.2.1]; decide) (by linarith)
          refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
          exact not_practical_d6 (Nat.lt_sub_of_add_lt (by linarith))
            (Nat.dvd_sub h6k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
              (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h9k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h11k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h13k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
        · have hb := checkBaseExt_sound (M := 40482) (P := 173) (sig := 95004) (q := 179)
            (by decide) (by decide) (by decide) (by decide)
          obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
            exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
              (by rw [hb.2.2.1]; decide) (by linarith)
          refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
          exact not_practical_d6 (Nat.lt_sub_of_add_lt (by linarith))
            (Nat.dvd_sub h6k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
              (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h9k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h11k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h13k (dvd_mul_of_dvd_left (by decide) D))
      · by_cases h13k : 13 ∣ k
        · have hb := checkBaseExt_sound (M := 29502) (P := 149) (sig := 70200) (q := 151)
            (by decide) (by decide) (by decide) (by decide)
          obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
            exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
              (by rw [hb.2.2.1]; decide) (by linarith)
          refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
          exact not_practical_d6 (Nat.lt_sub_of_add_lt (by linarith))
            (Nat.dvd_sub h6k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
              (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h9k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
            (not_dvd_sub_of_not_dvd_dvd (by linarith) h11k (dvd_mul_of_dvd_left (by decide) D))
            (not_dvd_sub_of_dvd_not_dvd (by linarith) h13k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
        · by_cases hmid : k ≤ 69327280322587
          · have hb := checkBase_sound (M := 5217498) (P := 2027) (sig := 13287456) (by decide)
            obtain ⟨q, hqp, hPq, hPP, h2, hsub⟩ :=
              exists_primPractical_step (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
                (by linarith) (by rw [hb.2.2.1]; linarith)
            have hfacQ : ∀ t, t.Prime → t ∣ q → 2027 < t := fun t ht htq => by
              have : t = q := (Nat.prime_dvd_prime_iff_eq ht hqp).mp htq; subst this; exact hPq
            refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
            exact not_practical_d6 (Nat.lt_sub_of_add_lt (by linarith))
              (Nat.dvd_sub h6k (dvd_mul_of_dvd_left (by decide) q))
              (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
                (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacQ))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h9k (dvd_mul_of_dvd_left (by decide) q))
              (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacQ))
              (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacQ))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h11k (dvd_mul_of_dvd_left (by decide) q))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h13k (dvd_mul_of_dvd_left (by decide) q))
          · have hb := checkBaseExt_sound (M := 5217498) (P := 2027) (sig := 13287456) (q := 2029)
              (by decide) (by decide) (by decide) (by decide)
            obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
              exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
                (by rw [hb.2.2.1]; decide) (by linarith)
            refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
            exact not_practical_d6 (Nat.lt_sub_of_add_lt (by linarith))
              (Nat.dvd_sub h6k (dvd_mul_of_dvd_left (by decide) D))
              (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
                (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacD))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h9k (dvd_mul_of_dvd_left (by decide) D))
              (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
              (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h11k (dvd_mul_of_dvd_left (by decide) D))
              (not_dvd_sub_of_not_dvd_dvd (by linarith) h13k (dvd_mul_of_dvd_left (by decide) D))

-- Case 7b: 2520 ∣ k, (¬ (11 ∣ k) ∨ ¬ (13 ∣ k))
set_option maxRecDepth 2000 in
lemma case7b_no1113 {k : ℕ} (hk : 2520 ≤ k) (h2520 : 2520 ∣ k) (h1113 : ¬ (11 ∣ k) ∨ ¬ (13 ∣ k)) :
    ¬ IsTerm k := by
  have h4k : 4 ∣ k := dvd_trans (by decide : 4 ∣ 2520) h2520
  have h6k : 6 ∣ k := dvd_trans (by decide : 6 ∣ 2520) h2520
  have h9k : 9 ∣ k := dvd_trans (by decide : 9 ∣ 2520) h2520
  have h5k : 5 ∣ k := dvd_trans (by decide : 5 ∣ 2520) h2520
  have h7k : 7 ∣ k := dvd_trans (by decide : 7 ∣ 2520) h2520
  by_cases hle : k ≤ 45085
  · have hchk : checkWitnessList 2520 2520 (fun _ => true) witnessCase7b = true := by decide
    obtain ⟨t, rfl⟩ := h2520
    have ht1 : 1 ≤ t := by nlinarith
    have ht18 : t - 1 < witnessCase7b.length := by
      have hlen : witnessCase7b.length = 18 := by decide
      rw [hlen]
      exact Nat.sub_lt_left_of_lt_add ht1 (by linarith)
    have hkeq : 2520 + (t - 1) * 2520 = 2520 * t := by
      have : 1 + (t - 1) = t := Nat.add_sub_of_le ht1
      calc 2520 + (t - 1) * 2520 = (1 + (t - 1)) * 2520 := by ring
        _ = t * 2520 := by rw [this]
        _ = 2520 * t := mul_comm t 2520
    have := checkWitnessList_sound 2520 2520 _ witnessCase7b hchk (t - 1) ht18 rfl
    rwa [hkeq] at this
  · by_cases h11k : 11 ∣ k
    · have h13k : ¬ (13 ∣ k) := h1113.resolve_left (not_not.mpr h11k)
      have hb := checkBase_sound (M := 1326) (P := 17) (sig := 3024) (by decide)
      obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
        exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
          (by rw [hb.2.2.1]; decide) (by linarith)
      refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
      exact not_practical_d6 (Nat.lt_sub_of_add_lt (by linarith))
        (Nat.dvd_sub h6k (dvd_mul_of_dvd_left (by decide) D))
        (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
          (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacD))
        (not_dvd_sub_of_dvd_not_dvd (by linarith) h9k
          (by simpa using not_pow_dvd_mul_of_gt (q := 3) (e := 2) (by decide) (by decide) (by decide) hfacD))
        (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
        (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
        (not_dvd_sub_of_dvd_not_dvd (by linarith) h11k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
        (not_dvd_sub_of_not_dvd_dvd (by linarith) h13k (dvd_mul_of_dvd_left (by decide) D))
    · by_cases h13k : 13 ∣ k
      · have hb := checkBase_sound (M := 1122) (P := 17) (sig := 2592) (by decide)
        obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
          exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
            (by rw [hb.2.2.1]; decide) (by linarith)
        refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
        exact not_practical_d6 (Nat.lt_sub_of_add_lt (by linarith))
          (Nat.dvd_sub h6k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
            (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h9k
            (by simpa using not_pow_dvd_mul_of_gt (q := 3) (e := 2) (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h11k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h13k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
      · have hb := checkBase_sound (M := 858) (P := 13) (sig := 2016) (by decide)
        obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
          exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
            (by rw [hb.2.2.1]; decide) (by linarith)
        refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
        exact not_practical_d6 (Nat.lt_sub_of_add_lt (by linarith))
          (Nat.dvd_sub h6k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
            (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h9k
            (by simpa using not_pow_dvd_mul_of_gt (q := 3) (e := 2) (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h11k (dvd_mul_of_dvd_left (by decide) D))
          (not_dvd_sub_of_not_dvd_dvd (by linarith) h13k (dvd_mul_of_dvd_left (by decide) D))

-- Case 8a: 360360 ∣ k, ¬ (16 ∣ k)
lemma case8a_v2_3 {k : ℕ} (hk : 360360 ≤ k) (h360 : 360360 ∣ k) (h16k : ¬ (16 ∣ k)) : ¬ IsTerm k := by
  have hb := checkBase_sound (M := 5168) (P := 19) (sig := 11160) (by decide)
  obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
    exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
      (by rw [hb.2.2.1]; decide) (by linarith)
  refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
  exact not_practical_d8 (Nat.lt_sub_of_add_lt (by linarith))
    (Nat.dvd_sub (dvd_trans (by decide : 8 ∣ 360360) h360) (dvd_mul_of_dvd_left (by decide) D))
    (not_dvd_sub_of_not_dvd_dvd (by linarith) h16k (dvd_mul_of_dvd_left (by decide) D))
    (not_dvd_sub_of_dvd_not_dvd (by linarith) (dvd_trans (by decide : 3 ∣ 360360) h360)
      (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
    (not_dvd_sub_of_dvd_not_dvd (by linarith) (dvd_trans (by decide : 5 ∣ 360360) h360)
      (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
    (not_dvd_sub_of_dvd_not_dvd (by linarith) (dvd_trans (by decide : 7 ∣ 360360) h360)
      (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
    (not_dvd_sub_of_dvd_not_dvd (by linarith) (dvd_trans (by decide : 11 ∣ 360360) h360)
      (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
    (not_dvd_sub_of_dvd_not_dvd (by linarith) (dvd_trans (by decide : 13 ∣ 360360) h360)
      (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))

/-! ### General `d * B` obstruction theorem (used in Case 8b and all `r_0 ≥ 41` cases) -/

-- Helper to check `∀ q prime, lo ≤ q ≤ hi → pred q` cleanly without huge interval_cases
lemma forall_prime_range_dvd (lo hi N : ℕ)
    (h : ((List.range (hi + 1 - lo)).map (· + lo)).all (fun q => !isPrimeFast q || (N % q == 0)) = true) :
    ∀ q, q.Prime → lo ≤ q → q ≤ hi → q ∣ N := by
  intro q hq hlo hhi
  have hmem : q ∈ (List.range (hi + 1 - lo)).map (· + lo) :=
    List.mem_map.mpr ⟨q - lo, List.mem_range.mpr (by omega), by omega⟩
  have hq' := (List.all_eq_true.mp h) q hmem
  have hpf : isPrimeFast q = true := (isPrimeFast_iff q).mpr hq
  rw [hpf] at hq'
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hq'
  exact Nat.dvd_of_mod_eq_zero hq'

lemma forall_prime_range_not_dvd (lo hi N : ℕ)
    (h : ((List.range (hi + 1 - lo)).map (· + lo)).all (fun q => !isPrimeFast q || !(N % q == 0)) = true) :
    ∀ q, q.Prime → lo ≤ q → q ≤ hi → ¬ (q ∣ N) := by
  intro q hq hlo hhi hdvd
  have hmem : q ∈ (List.range (hi + 1 - lo)).map (· + lo) :=
    List.mem_map.mpr ⟨q - lo, List.mem_range.mpr (by omega), by omega⟩
  have hq' := (List.all_eq_true.mp h) q hmem
  have hpf : isPrimeFast q = true := (isPrimeFast_iff q).mpr hq
  have hmod : N % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hpf, hmod] at hq'
  simp at hq'

noncomputable def missSet (k r0 P : ℕ) : Finset ℕ :=
  (Finset.Icc r0 P).filter (fun q => q.Prime ∧ ¬ (q ∣ k))

noncomputable def missProd (k r0 P : ℕ) : ℕ :=
  ∏ q ∈ missSet k r0 P, q

lemma prime_dvd_prod_iff {S : Finset ℕ} {q : ℕ} (hq : q.Prime) (hS : ∀ x ∈ S, x.Prime) :
    q ∣ ∏ x ∈ S, x ↔ q ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hq.not_dvd_one]
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, hq.dvd_mul, Finset.mem_insert]
    have haP : a.Prime := hS a (Finset.mem_insert_self a T)
    have hTP : ∀ x ∈ T, x.Prime := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    rw [Nat.prime_dvd_prime_iff_eq hq haP, ih hTP]

lemma not_prime_sq_dvd_prod {S : Finset ℕ} {q : ℕ} (hq : q.Prime) (hS : ∀ x ∈ S, x.Prime) :
    ¬ (q ^ 2 ∣ ∏ x ∈ S, x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro h
    have : q ∣ 1 := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) h
    exact hq.not_dvd_one this
  | insert a T ha ih =>
    have haP : a.Prime := hS a (Finset.mem_insert_self a T)
    have hTP : ∀ x ∈ T, x.Prime := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha]
    intro h2
    by_cases hqa : q = a
    · subst hqa
      rw [sq] at h2
      have hqT : q ∣ ∏ x ∈ T, x := (mul_dvd_mul_iff_left hq.ne_zero).mp h2
      exact ha ((prime_dvd_prod_iff hq hTP).mp hqT)
    · have hcop : (q ^ 2).Coprime a :=
        (hq.coprime_iff_not_dvd.mpr fun h => hqa ((Nat.prime_dvd_prime_iff_eq hq haP).mp h)).pow_left 2
      exact ih hTP (hcop.dvd_of_dvd_mul_left h2)

lemma divSum_prod_primes {S : Finset ℕ} (hS : ∀ x ∈ S, x.Prime) :
    divSum (∏ x ∈ S, x) = ∏ x ∈ S, (x + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [divSum_one]
  | insert a T ha ih =>
    have haP : a.Prime := hS a (Finset.mem_insert_self a T)
    have hTP : ∀ x ∈ T, x.Prime := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : a.Coprime (∏ x ∈ T, x) := haP.coprime_iff_not_dvd.mpr fun h =>
      ha ((prime_dvd_prod_iff haP hTP).mp h)
    rw [divSum_mul_of_coprime hcop, divSum_prime haP, ih hTP]

lemma build_d_B_base {k d r0 P : ℕ}
    (hP : P = divSum d + 1)
    (hFPd : FullPractical d) (h4d : 4 ∣ d)
    (hsq_d : ∀ r, r.Prime → r ∣ d → r = 2 ∨ ¬ (r ^ 2 ∣ d))
    (hd_lt : ∀ q, q.Prime → q ∣ d → q < r0)
    (hr0_gt : divSum (d / 2) + 1 < r0)
    (hnonempty : ∃ q, q.Prime ∧ r0 ≤ q ∧ q ≤ P ∧ ¬ (q ∣ k)) :
    let B := missProd k r0 P
    1 < B ∧ r0 + 1 ≤ divSum B ∧ d.Coprime B ∧
      FullPractical (d * B) ∧ PrimGap (d * B) P ∧
      (∀ t, t.Prime → t ∣ d * B → t ≤ P) ∧
      (∀ q, q.Prime → (q ∣ B ↔ r0 ≤ q ∧ q ≤ P ∧ ¬ (q ∣ k))) := by
  subst hP
  set P := divSum d + 1
  set S := missSet k r0 P
  set B := missProd k r0 P
  have hBeq : B = ∏ q ∈ S, q := rfl
  have hS_prime : ∀ x ∈ S, x.Prime := fun x hx => (Finset.mem_filter.mp hx).2.1
  have hB_iff : ∀ q, q.Prime → (q ∣ B ↔ r0 ≤ q ∧ q ≤ P ∧ ¬ (q ∣ k)) := by
    intro q hq
    rw [hBeq, prime_dvd_prod_iff hq hS_prime, show S = (Finset.Icc r0 P).filter (fun q => q.Prime ∧ ¬ (q ∣ k)) from rfl,
      Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, hq, h3⟩⟩
  obtain ⟨q0, hq0p, hq0lo, hq0hi, hq0nd⟩ := hnonempty
  have hq0S : q0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq0lo, hq0hi⟩, hq0p, hq0nd⟩
  have hBpos : 0 < B := Finset.prod_pos fun x hx => (hS_prime x hx).pos
  have hq0B : q0 ∣ B := (hB_iff q0 hq0p).mpr ⟨hq0lo, hq0hi, hq0nd⟩
  have hB_gt1 : 1 < B := lt_of_lt_of_le hq0p.one_lt (Nat.le_of_dvd hBpos hq0B)
  have hdivSum_B : r0 + 1 ≤ divSum B := by
    rw [hBeq, divSum_prod_primes hS_prime]
    have hq0le : q0 + 1 ≤ ∏ x ∈ S, (x + 1) :=
      Finset.single_le_prod' (fun x _ => Nat.succ_le_succ (Nat.zero_le x)) hq0S
    omega
  have hcop : d.Coprime B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
    have h1 := hd_lt q hqp (dvd_trans hqd (Nat.gcd_dvd_left d B))
    have h2 := ((hB_iff q hqp).mp (dvd_trans hqd (Nat.gcd_dvd_right d B))).1
    omega
  have hFP_prod : ∀ T : Finset ℕ, T ⊆ S → FullPractical (d * ∏ x ∈ T, x) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using hFPd
    | insert a U ha ih =>
      intro hsub
      have hUsub : U ⊆ S := Finset.Subset.trans (Finset.subset_insert a U) hsub
      have haS : a ∈ S := hsub (Finset.mem_insert_self a U)
      have haP : a.Prime := hS_prime a haS
      have ha_lo : r0 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haS).1).1
      have ha_hi : a ≤ P := (Finset.mem_Icc.mp (Finset.mem_filter.mp haS).1).2
      have hU_prime : ∀ x ∈ U, x.Prime := fun x hx => hS_prime x (hUsub hx)
      have hFP_U := ih hUsub
      have hcop_a : (d * ∏ x ∈ U, x).Coprime a := by
        refine Nat.Coprime.mul_left ?_ ?_
        · exact (haP.coprime_iff_not_dvd.mpr fun h => by have := hd_lt a haP h; omega).symm
        · exact (haP.coprime_iff_not_dvd.mpr fun h => ha ((prime_dvd_prod_iff haP hU_prime).mp h)).symm
      have hcop_dU : d.Coprime (∏ x ∈ U, x) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
        have h1 := hd_lt q hqp (dvd_trans hqd (Nat.gcd_dvd_left _ _))
        have h2 := (prime_dvd_prod_iff hqp hU_prime).mp (dvd_trans hqd (Nat.gcd_dvd_right _ _))
        have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hUsub h2)).1).1
        omega
      have hsig_ge : divSum d ≤ divSum (d * ∏ x ∈ U, x) := by
        rw [divSum_mul_of_coprime hcop_dU]
        exact Nat.le_mul_of_pos_right _ (divSum_pos (Finset.prod_pos fun x hx => (hU_prime x hx).pos))
      rw [Finset.prod_insert ha, show d * (a * ∏ x ∈ U, x) = (d * ∏ x ∈ U, x) * a by ring]
      exact fullPractical_mul_prime hFP_U haP hcop_a (by omega)
  have hFP_dB : FullPractical (d * B) := hFP_prod S (Finset.Subset.refl S)
  have hPG_dB : PrimGap (d * B) P := by
    intro r hr hr2
    have hr_ndvd_B : ¬ (r ∣ B) := by
      intro hrB
      have hr_ndvd_d : ¬ (r ∣ d) := fun hrd => by
        have := hd_lt r hr hrd
        have := ((hB_iff r hr).mp hrB).1
        omega
      have hcop_r2d : (r ^ 2).Coprime d := (hr.coprime_iff_not_dvd.mpr hr_ndvd_d).pow_left 2
      have hr2B : r ^ 2 ∣ B := hcop_r2d.dvd_of_dvd_mul_left hr2
      exact not_prime_sq_dvd_prod hr hS_prime hr2B
    have hcop_r2B : (r ^ 2).Coprime B := (hr.coprime_iff_not_dvd.mpr hr_ndvd_B).pow_left 2
    have hr2d : r ^ 2 ∣ d := hcop_r2B.dvd_of_dvd_mul_right hr2
    have hr_eq2 : r = 2 := by
      have hrd : r ∣ d := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2d
      rcases hsq_d r hr hrd with h | h
      · exact h
      · exact absurd hr2d h
    subst hr_eq2
    have h2d : 2 ∣ d := dvd_trans (by decide : 2 ∣ 4) h4d
    refine ⟨d / 2, B, Nat.mul_div_right_comm h2d B,
      Nat.div_pos (Nat.le_of_dvd hFPd.1 h2d) (by decide), hB_gt1, by omega, ?_⟩
    intro q hq hqB
    have := ((hB_iff q hq).mp hqB).1
    omega
  have hfac_dB : ∀ t, t.Prime → t ∣ d * B → t ≤ P := by
    intro t ht htdB
    rcases ht.dvd_mul.mp htdB with htd | htB
    · have := hd_lt t ht htd; omega
    · exact ((hB_iff t ht).mp htB).2.1
  exact ⟨hB_gt1, hdivSum_B, hcop, hFP_dB, hPG_dB, hfac_dB, hB_iff⟩

lemma kill_by_d_B_finish {k d r0 P D : ℕ}
    (hP : P = divSum d + 1)
    (hFPd : FullPractical d) (hdk : d ∣ k)
    (hd_lt : ∀ q, q.Prime → q ∣ d → q < r0)
    (hhigher_d : ∀ r, r.Prime → r ∣ d → r ^ (d.factorization r + 1) ∣ k)
    (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k)
    (hr0_le : r0 ≤ P)
    {B : ℕ}
    (hB_iff : ∀ q, q.Prime → (q ∣ B ↔ r0 ≤ q ∧ q ≤ P ∧ ¬ (q ∣ k)))
    (hPP : PrimPractical (d * B * D))
    (h2 : k ≤ 2 * (d * B * D))
    (hsub : d * B * D + d + 1 ≤ k)
    (hfacD : ∀ t, t.Prime → t ∣ D → P < t) :
    ¬ IsTerm k := by
  subst hP
  set P := divSum d + 1
  refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
  refine not_practical_of_div_gap hFPd.1 (Nat.dvd_sub hdk (by
    rw [mul_assoc]; exact dvd_mul_right d (B * D))) (Nat.lt_sub_of_add_lt (by linarith)) ?_
  intro q hq hqP hqdiv
  have hsub_dvd : d ∣ k - d * B * D :=
    Nat.dvd_sub hdk (by rw [mul_assoc]; exact dvd_mul_right d (B * D))
  by_cases hqd : q ∣ d
  · set e := d.factorization q
    have hqed : q ^ e ∣ d := Nat.ordProj_dvd d q
    have hqe1_sub : q ^ (e + 1) ∣ k - d * B * D := dvd_of_dvd_div_mul hsub_dvd hqed hqdiv
    have hqe1_k : q ^ (e + 1) ∣ k := hhigher_d q hq hqd
    have hqe1_ndvd_d : ¬ (q ^ (e + 1) ∣ d) := by
      intro h
      have hle := (hq.pow_dvd_iff_le_factorization hFPd.1.ne').mp h
      omega
    have hq_ndvd_B : ¬ (q ∣ B) := fun h => by
      have := hd_lt q hq hqd
      have := ((hB_iff q hq).mp h).1
      omega
    have hq_ndvd_D : ¬ (q ∣ D) := fun h => by
      have := hfacD q hq h
      omega
    have hcop_BD : (q ^ (e + 1)).Coprime (B * D) :=
      Nat.Coprime.pow_left _ (hq.coprime_iff_not_dvd.mpr fun h => by
        rcases hq.dvd_mul.mp h with h1 | h2
        · exact hq_ndvd_B h1
        · exact hq_ndvd_D h2)
    have hqe1_ndvd_p : ¬ (q ^ (e + 1) ∣ d * B * D) := by
      intro h
      rw [mul_assoc] at h
      exact hqe1_ndvd_d (hcop_BD.dvd_of_dvd_mul_right h)
    exact not_dvd_sub_of_dvd_not_dvd (by linarith) hqe1_k hqe1_ndvd_p hqe1_sub
  · have hqsub : q ∣ k - d * B * D := dvd_trans hqdiv (Nat.div_dvd_of_dvd hsub_dvd)
    have hq_ndvd_D : ¬ (q ∣ D) := fun h => by have := hfacD q hq h; omega
    by_cases hqlt : q < r0
    · have hqk : q ∣ k := hr0_dvd q hq hqlt
      have hq_ndvd_B : ¬ (q ∣ B) := fun h => by have := ((hB_iff q hq).mp h).1; omega
      have hq_ndvd_p : ¬ (q ∣ d * B * D) := by
        intro h
        rcases hq.dvd_mul.mp h with h1 | h2
        · rcases hq.dvd_mul.mp h1 with h1a | h1b
          · exact hqd h1a
          · exact hq_ndvd_B h1b
        · exact hq_ndvd_D h2
      exact not_dvd_sub_of_dvd_not_dvd (by linarith) hqk hq_ndvd_p hqsub
    · have hqr0 : r0 ≤ q := by omega
      by_cases hqk : q ∣ k
      · have hq_ndvd_B : ¬ (q ∣ B) := fun h => ((hB_iff q hq).mp h).2.2 hqk
        have hq_ndvd_p : ¬ (q ∣ d * B * D) := by
          intro h
          rcases hq.dvd_mul.mp h with h1 | h2
          · rcases hq.dvd_mul.mp h1 with h1a | h1b
            · exact hqd h1a
            · exact hq_ndvd_B h1b
          · exact hq_ndvd_D h2
        exact not_dvd_sub_of_dvd_not_dvd (by linarith) hqk hq_ndvd_p hqsub
      · have hqB : q ∣ B := (hB_iff q hq).mpr ⟨hqr0, hqP, hqk⟩
        have hqp : q ∣ d * B * D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqB d) D
        exact not_dvd_sub_of_not_dvd_dvd (by linarith) hqk hqp hqsub

lemma kill_by_d_B_step {k d r0 P : ℕ}
    (hP : P = divSum d + 1)
    (hFPd : FullPractical d) (h4d : 4 ∣ d) (hdk : d ∣ k)
    (hsq_d : ∀ r, r.Prime → r ∣ d → r = 2 ∨ ¬ (r ^ 2 ∣ d))
    (hd_lt : ∀ q, q.Prime → q ∣ d → q < r0)
    (hhigher_d : ∀ r, r.Prime → r ∣ d → r ^ (d.factorization r + 1) ∣ k)
    (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k)
    (hr0_gt : divSum (d / 2) + 1 < r0)
    (hr0_le : r0 ≤ P)
    (hnonempty : ∃ q, q.Prime ∧ r0 ≤ q ∧ q ≤ P ∧ ¬ (q ∣ k))
    (h16 : 16 * P ≤ divSum d * (r0 + 1))
    (hk_ge : 8 * (d * missProd k r0 P) * P ^ 2 + 1 ≤ k) :
    ¬ IsTerm k := by
  set B := missProd k r0 P
  obtain ⟨hB_gt1, hdivSum_B, hcop, hFP_dB, hPG_dB, hfac_dB, hB_iff⟩ :=
    build_d_B_base hP hFPd h4d hsq_d hd_lt hr0_gt hnonempty
  have hP2 : 2 ≤ P := by have := divSum_pos hFPd.1; omega
  obtain ⟨q1, hq1p, hPq1, hq1_2P⟩ := Nat.exists_prime_lt_and_le_two_mul P (by omega)
  have hcop_q1 : (d * B).Coprime q1 := (hq1p.coprime_iff_not_dvd.mpr fun h => by
    have := hfac_dB q1 hq1p h; omega).symm
  have hsig_dB : divSum (d * B) = divSum d * divSum B := divSum_mul_of_coprime hcop
  have hq1_le_sig : q1 ≤ divSum (d * B) + 1 := by
    rw [hsig_dB]
    have h1 : divSum d * (r0 + 1) ≤ divSum d * divSum B := Nat.mul_le_mul_left _ hdivSum_B
    linarith
  have hFP' : FullPractical (d * B * q1) := fullPractical_mul_prime hFP_dB hq1p hcop_q1 hq1_le_sig
  have hPG' : PrimGap (d * B * q1) q1 := hPG_dB.mul_prime hfac_dB hq1p hPq1
  have hfac' : ∀ t, t.Prime → t ∣ d * B * q1 → t ≤ q1 := by
    intro t ht htM
    rcases ht.dvd_mul.mp htM with ht1 | ht2
    · exact le_trans (hfac_dB t ht ht1) hPq1.le
    · exact Nat.le_of_dvd hq1p.pos ht2
  have h8' : 8 * q1 ^ 2 ≤ divSum (d * B * q1) := by
    rw [divSum_mul_of_coprime hcop_q1, divSum_prime hq1p, hsig_dB]
    have h1 : 8 * q1 ≤ 16 * P := by linarith
    have h2 : 16 * P ≤ divSum d * divSum B :=
      le_trans h16 (Nat.mul_le_mul_left _ hdivSum_B)
    have h3 : 8 * q1 ≤ divSum d * divSum B := le_trans h1 h2
    calc 8 * q1 ^ 2 = (8 * q1) * q1 := by ring
      _ ≤ (divSum d * divSum B) * (q1 + 1) := Nat.mul_le_mul h3 (Nat.le_succ q1)
  have hk' : 2 * (d * B * q1) * q1 + 1 ≤ k := by
    have hq2 : q1 * q1 ≤ 4 * P ^ 2 := by nlinarith
    have h1 : 2 * (d * B * q1) * q1 = 2 * (d * B) * (q1 * q1) := by ring
    have h2 : 2 * (d * B) * (q1 * q1) ≤ 2 * (d * B) * (4 * P ^ 2) := Nat.mul_le_mul_left _ hq2
    have h3 : 2 * (d * B) * (4 * P ^ 2) = 8 * (d * B) * P ^ 2 := by ring
    linarith
  obtain ⟨D', hD'pos, hPP, h2, hsub, hfacD'⟩ :=
    exists_primPractical_chain (k := k) hFP' hPG' (by omega) hfac' h8' hk'
  have hMge : d ≤ d * B * q1 := by
    have hBq1 : 1 ≤ B * q1 := Nat.mul_pos (lt_trans Nat.zero_lt_one hB_gt1) hq1p.pos
    calc d = d * 1 := (mul_one d).symm
      _ ≤ d * (B * q1) := Nat.mul_le_mul_left d hBq1
      _ = d * B * q1 := (mul_assoc d B q1).symm
  refine kill_by_d_B_finish hP hFPd hdk hd_lt hhigher_d hr0_dvd hr0_le hB_iff
    (by simpa [mul_assoc] using hPP) (by simpa [mul_assoc] using h2)
    (by
      have heq : d * B * (q1 * D') = d * B * q1 * D' := by ring
      linarith) ?_
  intro t ht htqD
  rcases ht.dvd_mul.mp htqD with htq | htD
  · have : t = q1 := (Nat.prime_dvd_prime_iff_eq ht hq1p).mp htq
    subst this; exact hPq1
  · exact lt_trans hPq1 (hfacD' t ht htD)

-- Case 8b: 720720 ∣ k, and at least one of 17, 19, 23, 29 does not divide k
lemma case8b_no17_29 {k : ℕ} (hk : 720720 ≤ k) (h720 : 720720 ∣ k)
    (hmiss : ¬ (17 ∣ k) ∨ ¬ (19 ∣ k) ∨ ¬ (23 ∣ k) ∨ ¬ (29 ∣ k)) : ¬ IsTerm k := by
  have h12k : 12 ∣ k := dvd_trans (by decide : 12 ∣ 720720) h720
  have h8k : 8 ∣ k := dvd_trans (by decide : 8 ∣ 720720) h720
  have h9k : 9 ∣ k := dvd_trans (by decide : 9 ∣ 720720) h720
  have h5k : 5 ∣ k := dvd_trans (by decide : 5 ∣ 720720) h720
  have h7k : 7 ∣ k := dvd_trans (by decide : 7 ∣ 720720) h720
  have h11k : 11 ∣ k := dvd_trans (by decide : 11 ∣ 720720) h720
  have h13k : 13 ∣ k := dvd_trans (by decide : 13 ∣ 720720) h720
  by_cases hsmall : ¬ (17 ∣ k) ∧ k ≤ 149946937
  · have hb := checkBase_sound (M := 204) (P := 17) (sig := 504) (by decide)
    have hcov : checkScaleCover 204 17 504 29 [19, 23, 29] 720720 149946937 coverCase7c = true := by decide
    rw [← hb.2.2.1] at hcov
    obtain ⟨D, _, hPP, h2, hsub, hfacD, hmods⟩ :=
      checkScaleCover_sound hb.1 hb.2.1 hb.2.2.2 hcov k hk hsmall.2
    refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
    exact not_practical_d12 (Nat.lt_sub_of_add_lt (by linarith))
      (Nat.dvd_sub h12k (dvd_mul_of_dvd_left (by decide) D))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h8k
        (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 3) (by decide) (by decide) (by decide) hfacD))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h9k
        (by simpa using not_pow_dvd_mul_of_gt (q := 3) (e := 2) (by decide) (by decide) (by decide) hfacD))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h5k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h7k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h11k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h13k (not_dvd_mul_of_gt (by decide) (by decide) (by decide) hfacD))
      (not_dvd_sub_of_not_dvd_dvd (by linarith) hsmall.1 (dvd_mul_of_dvd_left (by decide) D))
      (not_dvd_sub_of_mod_ne (by linarith) (hmods 19 (by simp)))
      (not_dvd_sub_of_mod_ne (by linarith) (hmods 23 (by simp)))
      (not_dvd_sub_of_mod_ne (by linarith) (hmods 29 (by simp)))
  · have hFP12 : FullPractical 12 := by
      have h4 := fullPractical_two_pow 2
      have h12 := fullPractical_mul_prime h4 (by decide : Nat.Prime 3) (by decide)
        (by rw [divSum_two_pow]; decide)
      simpa using h12
    have hsig12 : divSum 12 = 28 := by decide
    have hP29 : (29 : ℕ) = divSum 12 + 1 := by rw [hsig12]
    have hsq12 : ∀ r, r.Prime → r ∣ 12 → r = 2 ∨ ¬ (r ^ 2 ∣ 12) := by
      intro r hr hrd
      have hrle : r ≤ 12 := Nat.le_of_dvd (by decide) hrd
      interval_cases r <;> first | exact absurd hr (by decide) | left; rfl | right; decide
    have hlt12 : ∀ q, q.Prime → q ∣ 12 → q < 17 := fun q _ hq =>
      lt_of_le_of_lt (Nat.le_of_dvd (by decide) hq) (by decide)
    have hhigh12 : ∀ r, r.Prime → r ∣ 12 → r ^ ((12 : ℕ).factorization r + 1) ∣ k := by
      intro r hr hrd
      have hrle : r ≤ 12 := Nat.le_of_dvd (by decide) hrd
      have hfac2 : (12 : ℕ).factorization 2 = 2 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
          Nat.Prime.factorization (by decide)]
        simp
      have hfac3 : (12 : ℕ).factorization 3 = 1 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_pow (by decide),
          Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), Nat.Prime.factorization_self (by decide)]
      interval_cases r
      · exact absurd hr (by decide)
      · exact absurd hr (by decide)
      · rw [hfac2]; exact h8k
      · rw [hfac3]; exact h9k
      all_goals first | exact absurd hr (by decide) | exact absurd hrd (by decide)
    have hr0_dvd : ∀ q, q.Prime → q < 17 → q ∣ k := by
      intro q hq hq17
      have : q ∣ 720720 := forall_prime_range_dvd 2 16 720720 (by decide) q hq hq.two_le (Nat.le_of_lt_succ hq17)
      exact dvd_trans this h720
    have hnonempty : ∃ q, q.Prime ∧ 17 ≤ q ∧ q ≤ 29 ∧ ¬ (q ∣ k) := by
      rcases hmiss with h17 | h19 | h23 | h29
      · exact ⟨17, by decide, by decide, by decide, h17⟩
      · exact ⟨19, by decide, by decide, by decide, h19⟩
      · exact ⟨23, by decide, by decide, by decide, h23⟩
      · exact ⟨29, by decide, by decide, by decide, h29⟩
    set S := missSet k 17 29
    set B := missProd k 17 29
    obtain ⟨hB_gt1, hdivSum_B, hcop, hFP_dB, hPG_dB, hfac_dB, hB_iff⟩ :=
      build_d_B_base hP29 hFP12 (by decide) hsq12 hlt12 (by decide) hnonempty
    have hS_sub : S ⊆ ({17, 19, 23, 29} : Finset ℕ) := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqI := Finset.mem_Icc.mp hq'.1
      have hqp := hq'.2.1
      have hq1 : 17 ≤ q := hqI.1
      have hq2 : q ≤ 29 := hqI.2
      interval_cases q <;> first | exact absurd hqp (by decide) | decide
    by_cases hB29 : B ≤ 29
    · -- Single prime in {17, 19, 23, 29}: multiply by 31!
      have hcop31 : (12 * B).Coprime 31 :=
        ((by decide : Nat.Prime 31).coprime_iff_not_dvd.mpr fun h => by
          have := hfac_dB 31 (by decide) h; linarith).symm
      have hFP' := fullPractical_mul_prime hFP_dB (by decide : Nat.Prime 31) hcop31 (by
        rw [divSum_mul_of_coprime hcop, hsig12]; linarith)
      have hPG' := hPG_dB.mul_prime hfac_dB (by decide : Nat.Prime 31) (by decide)
      have hfac' : ∀ t, t.Prime → t ∣ 12 * B * 31 → t ≤ 31 := by
        intro t ht htM
        rcases ht.dvd_mul.mp htM with h1 | h2
        · have := hfac_dB t ht h1; linarith
        · exact Nat.le_of_dvd (by decide) h2
      have h8' : 8 * 31 ^ 2 ≤ divSum (12 * B * 31) := by
        rw [divSum_mul_of_coprime hcop31, divSum_mul_of_coprime hcop, hsig12,
          divSum_prime (by decide : Nat.Prime 31)]
        linarith
      have hk' : 2 * (12 * B * 31) * 31 + 1 ≤ k := by linarith
      obtain ⟨D', _, hPP, h2, hsub, hfacD'⟩ :=
        exists_primPractical_chain (k := k) hFP' hPG' (by decide) hfac' h8' hk'
      refine kill_by_d_B_finish hP29 hFP12 h12k hlt12 hhigh12 hr0_dvd (by decide)
        hB_iff (by simpa [mul_assoc] using hPP) (by simpa [mul_assoc] using h2)
        (by
          have heq : 12 * B * (31 * D') = 12 * B * 31 * D' := by ring
          have h12le : 12 ≤ 12 * B * 31 := by linarith
          linarith) ?_
      intro t ht ht31D
      rcases ht.dvd_mul.mp ht31D with ht31 | htD
      · have : t = 31 := (Nat.prime_dvd_prime_iff_eq ht (by decide)).mp ht31
        rw [this]; decide
      · have := hfacD' t ht htD; linarith
    · -- At least 2 primes in S: divSum B ≥ 18 * 20 = 360, so 8 * 29^2 = 6728 ≤ 28 * 360 = 10080 ≤ divSum (12 * B)!
      have hdivB_ge : 360 ≤ divSum B := by
        have hS_prime : ∀ x ∈ S, x.Prime := fun x hx => (Finset.mem_filter.mp hx).2.1
        change 360 ≤ divSum (∏ q ∈ S, q)
        rw [divSum_prod_primes hS_prime]
        have hScard : 1 < S.card := by
          by_contra hle
          have hcard1 : S.card ≤ 1 := Nat.le_of_not_lt hle
          obtain ⟨q0, hq0p, hq0lo, hq0hi, hq0nd⟩ := hnonempty
          have hq0S : q0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq0lo, hq0hi⟩, hq0p, hq0nd⟩
          have hSeq : S = {q0} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hq0S, fun x hx => Finset.card_le_one.mp hcard1 x hx q0 hq0S⟩
          have hBq0 : B = q0 := by change ∏ q ∈ S, q = q0; rw [hSeq, Finset.prod_singleton]
          exact hB29 (hBq0.symm ▸ hq0hi)
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hScard
        have hpair : ({a, b} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hprod_le : ∏ x ∈ ({a, b} : Finset ℕ), (x + 1) ≤ ∏ x ∈ S, (x + 1) :=
          Finset.prod_le_prod_of_subset_of_one_le' hpair (fun x _ _ => Nat.succ_le_succ (Nat.zero_le x))
        rw [Finset.prod_pair hab] at hprod_le
        have ha17 : 17 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have hb17 : 17 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        have hne18a : a ≠ 18 := fun h => absurd (h ▸ hS_prime a ha) (by decide)
        have hne18b : b ≠ 18 := fun h => absurd (h ▸ hS_prime b hb) (by decide)
        have hge360 : 360 ≤ (a + 1) * (b + 1) := by
          rcases lt_or_gt_of_ne hab with hlt | hlt
          · have hb19 : 19 ≤ b := by
              have h18 : 18 ≤ b := Nat.succ_le_of_lt (lt_of_le_of_lt ha17 hlt)
              exact lt_of_le_of_ne h18 hne18b.symm
            nlinarith
          · have ha19 : 19 ≤ a := by
              have h18 : 18 ≤ a := Nat.succ_le_of_lt (lt_of_le_of_lt hb17 hlt)
              exact lt_of_le_of_ne h18 hne18a.symm
            nlinarith
        exact le_trans hge360 hprod_le
      have h8 : 8 * 29 ^ 2 ≤ divSum (12 * B) := by
        rw [divSum_mul_of_coprime hcop, hsig12]; linarith
      have hB_bound : 2 * (12 * B) * 29 + 1 ≤ k := by
        by_cases h17 : 17 ∣ k
        · have hk12m : 12252240 ≤ k := by
            have hcop17 : (720720 : ℕ).Coprime 17 := by decide
            exact Nat.le_of_dvd (by linarith) (hcop17.mul_dvd_of_dvd_of_dvd h720 h17)
          have hS_sub' : S ⊆ ({19, 23, 29} : Finset ℕ) := by
            intro q hq
            have h1 := hS_sub hq
            have hne17 : q ≠ 17 := fun h => (Finset.mem_filter.mp hq).2.2 (h ▸ h17)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
            rcases h1 with rfl | hrest
            · exact absurd rfl hne17
            · exact hrest
          have hBle : B ≤ 19 * 23 * 29 := by
            have hle : ∏ x ∈ S, x ≤ ∏ x ∈ ({19, 23, 29} : Finset ℕ), x :=
              Finset.prod_le_prod_of_subset_of_one_le' hS_sub' (fun x hx _ => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> decide)
            have hval : ∏ x ∈ ({19, 23, 29} : Finset ℕ), x = 19 * 23 * 29 := by decide
            exact le_trans hle hval.le
          linarith
        · have hk149 : 149946938 ≤ k := by
            have : ¬ (k ≤ 149946937) := fun h => hsmall ⟨h17, h⟩
            linarith
          have hBle : B ≤ 17 * 19 * 23 * 29 := by
            have hle : ∏ x ∈ S, x ≤ ∏ x ∈ ({17, 19, 23, 29} : Finset ℕ), x :=
              Finset.prod_le_prod_of_subset_of_one_le' hS_sub (fun x hx _ => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> decide)
            have hval : ∏ x ∈ ({17, 19, 23, 29} : Finset ℕ), x = 17 * 19 * 23 * 29 := by decide
            exact le_trans hle hval.le
          linarith
      obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
        exists_primPractical_chain (k := k) hFP_dB hPG_dB (by decide) hfac_dB h8 hB_bound
      exact kill_by_d_B_finish hP29 hFP12 h12k hlt12 hhigh12 hr0_dvd (by decide)
        hB_iff hPP h2 (by
          have h12le : 12 ≤ 12 * B := Nat.le_mul_of_pos_right 12 (lt_trans Nat.zero_lt_one hB_gt1)
          linarith) hfacD

lemma prime_le_29_of_le_31_ne {q : ℕ} (hq : q.Prime) (h31 : q ≤ 31) (hne : q ≠ 31) : q ≤ 29 := by
  by_contra hgt
  have : q = 30 := by omega
  subst this; exact absurd hq (by decide)

lemma prime_le_31_of_le_37_ne {q : ℕ} (hq : q.Prime) (h37 : q ≤ 37) (hne : q ≠ 37) : q ≤ 31 := by
  by_contra hgt
  have : q = 32 ∨ q = 33 ∨ q = 34 ∨ q = 35 ∨ q = 36 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> exact absurd hq (by decide)

-- Case 9a: 155272637520 ∣ k, ¬ (32 ∣ k)
lemma case9a_v2_4 {k : ℕ} (hk : 155272637520 ≤ k) (hD2 : 155272637520 ∣ k) (h32k : ¬ (32 ∣ k)) :
    ¬ IsTerm k := by
  have h16k : 16 ∣ k := dvd_trans (by decide : 16 ∣ 155272637520) hD2
  have hodd29 : ∀ q, q.Prime → 3 ≤ q → q ≤ 29 → q ∣ k := fun q hq h3 h29 =>
    dvd_trans (forall_prime_range_dvd 3 29 155272637520 (by decide) q hq h3 h29) hD2
  by_cases h31k : 31 ∣ k
  · have hb := checkBase_sound (M := 48544) (P := 41) (sig := 100548) (by decide)
    obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
      exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
        (by rw [hb.2.2.1]; decide) (by linarith)
    refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
    refine not_practical_d16 (Nat.lt_sub_of_add_lt (by linarith))
      (Nat.dvd_sub h16k (dvd_mul_of_dvd_left (by decide) D))
      (not_dvd_sub_of_not_dvd_dvd (by linarith) h32k (dvd_mul_of_dvd_left (by decide) D)) ?_
    intro q hq hq3 hq31
    have hqk : q ∣ k := by
      by_cases hq31eq : q = 31
      · subst hq31eq; exact h31k
      · exact hodd29 q hq hq3 (prime_le_29_of_le_31_ne hq hq31 hq31eq)
    have hqM : ¬ (q ∣ 48544) := forall_prime_range_not_dvd 3 31 48544 (by decide) q hq hq3 hq31
    exact not_dvd_sub_of_dvd_not_dvd (by linarith) hqk (not_dvd_mul_of_gt hq (by linarith) hqM hfacD)
  · have hkill_32_31 : ∀ (M P D : ℕ), 32 ∣ M → 31 ∣ M →
        (∀ q, q.Prime → 3 ≤ q → q ≤ 29 → ¬ (q ∣ M)) →
        31 ≤ P → (∀ t, t.Prime → t ∣ D → P < t) →
        PrimPractical (M * D) → k ≤ 2 * (M * D) → M * D + 17 ≤ k → ¬ IsTerm k := by
      intro M P D h32M h31M hnoM hP31 hfacD hPP h2 hsub
      refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
      refine not_practical_d16 (Nat.lt_sub_of_add_lt (by linarith))
        (Nat.dvd_sub h16k (dvd_mul_of_dvd_left (dvd_trans (by decide : 16 ∣ 32) h32M) D))
        (not_dvd_sub_of_not_dvd_dvd (by linarith) h32k (dvd_mul_of_dvd_left h32M D)) ?_
      intro q hq hq3 hq31
      by_cases hq31eq : q = 31
      · subst hq31eq
        exact not_dvd_sub_of_not_dvd_dvd (by linarith) h31k (dvd_mul_of_dvd_left h31M D)
      · have hq29 : q ≤ 29 := prime_le_29_of_le_31_ne hq hq31 hq31eq
        exact not_dvd_sub_of_dvd_not_dvd (by linarith) (hodd29 q hq hq3 hq29)
          (not_dvd_mul_of_gt hq (by linarith) (hnoM q hq hq3 hq29) hfacD)
    by_cases hmid : k ≤ 2038050557409
    · have hb := checkBase_sound (M := 1000928) (P := 1009) (sig := 2036160) (by decide)
      obtain ⟨q, hqp, hPq, hPP, h2, hsub⟩ :=
        exists_primPractical_step (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
          (by linarith) (by rw [hb.2.2.1]; linarith)
      exact hkill_32_31 1000928 1009 q (by decide) (by decide)
        (forall_prime_range_not_dvd 3 29 1000928 (by decide))
        (by decide) (fun t ht htq => by
          have : t = q := (Nat.prime_dvd_prime_iff_eq ht hqp).mp htq; subst this; exact hPq)
        hPP h2 (by linarith)
    · have hb := checkBaseExt_sound (M := 989024) (P := 997) (sig := 2011968) (q := 1009)
        (by decide) (by decide) (by decide) (by decide)
      obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
        exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
          (by rw [hb.2.2.1]; decide) (by linarith)
      exact hkill_32_31 (989024 * 1009) 1009 D (by decide) (by decide)
        (forall_prime_range_not_dvd 3 29 (989024 * 1009) (by decide))
        (by decide) hfacD hPP h2 (by linarith)

-- Case 9b: 310545275040 ∣ k, ¬ (31 ∣ k)
lemma case9b_no31 {k : ℕ} (hk : 310545275040 ≤ k) (hD3 : 310545275040 ∣ k) (h31k : ¬ (31 ∣ k)) :
    ¬ IsTerm k := by
  have hb := checkBase_sound (M := 18352) (P := 37) (sig := 37696) (by decide)
  obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
    exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
      (by rw [hb.2.2.1]; decide) (by linarith)
  refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
  refine not_practical_d16 (Nat.lt_sub_of_add_lt (by linarith))
    (Nat.dvd_sub (dvd_trans (by decide : 16 ∣ 310545275040) hD3) (dvd_mul_of_dvd_left (by decide) D))
    (not_dvd_sub_of_dvd_not_dvd (by linarith) (dvd_trans (by decide : 32 ∣ 310545275040) hD3)
      (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 5) (by decide) (by decide) (by decide) hfacD)) ?_
  intro q hq hq3 hq31
  by_cases hq31eq : q = 31
  · subst hq31eq
    exact not_dvd_sub_of_not_dvd_dvd (by linarith) h31k (dvd_mul_of_dvd_left (by decide) D)
  · have hq29 : q ≤ 29 := prime_le_29_of_le_31_ne hq hq31 hq31eq
    have hqk : q ∣ k := dvd_trans (forall_prime_range_dvd 3 29 310545275040 (by decide) q hq hq3 hq29) hD3
    have hqM : ¬ (q ∣ 18352) := forall_prime_range_not_dvd 3 29 18352 (by decide) q hq hq3 hq29
    exact not_dvd_sub_of_dvd_not_dvd (by linarith) hqk (not_dvd_mul_of_gt hq (by linarith) hqM hfacD)

-- Case 9c: 9626903526240 ∣ k, ¬ (37 ∣ k)
lemma case9c_no37 {k : ℕ} (hk : 9626903526240 ≤ k) (hD4 : 9626903526240 ∣ k) (h37k : ¬ (37 ∣ k)) :
    ¬ IsTerm k := by
  have h18k : 18 ∣ k := dvd_trans (by decide : 18 ∣ 9626903526240) hD4
  have h4k : 4 ∣ k := dvd_trans (by decide : 4 ∣ 9626903526240) hD4
  have hodd31 : ∀ q, q.Prime → 5 ≤ q → q ≤ 31 → q ∣ k := fun q hq h5 h31 =>
    dvd_trans (forall_prime_range_dvd 5 31 9626903526240 (by decide) q hq h5 h31) hD4
  by_cases h27k : 27 ∣ k
  · have hb := checkBase_sound (M := 27306) (P := 41) (sig := 62244) (by decide)
    obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
      exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
        (by rw [hb.2.2.1]; decide) (by linarith)
    refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
    refine not_practical_d18 (Nat.lt_sub_of_add_lt (by linarith))
      (Nat.dvd_sub h18k (dvd_mul_of_dvd_left (by decide) D))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
        (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by decide) (by decide) hfacD))
      (not_dvd_sub_of_dvd_not_dvd (by linarith) h27k
        (by simpa using not_pow_dvd_mul_of_gt (q := 3) (e := 3) (by decide) (by decide) (by decide) hfacD)) ?_
    intro q hq hq5 hq37
    by_cases hq37eq : q = 37
    · subst hq37eq
      exact not_dvd_sub_of_not_dvd_dvd (by linarith) h37k (dvd_mul_of_dvd_left (by decide) D)
    · have hq31 : q ≤ 31 := prime_le_31_of_le_37_ne hq hq37 hq37eq
      have hqM : ¬ (q ∣ 27306) := forall_prime_range_not_dvd 5 31 27306 (by decide) q hq hq5 hq31
      exact not_dvd_sub_of_dvd_not_dvd (by linarith) (hodd31 q hq hq5 hq31)
        (not_dvd_mul_of_gt hq (by linarith) hqM hfacD)
  · have hkill_54 : ∀ (M P D : ℕ), 54 ∣ M → ¬ (4 ∣ M) → 37 ∣ M →
        (∀ q, q.Prime → 5 ≤ q → q ≤ 31 → ¬ (q ∣ M)) →
        37 ≤ P → (∀ t, t.Prime → t ∣ D → P < t) →
        PrimPractical (M * D) → k ≤ 2 * (M * D) → M * D + 19 ≤ k → ¬ IsTerm k := by
      intro M P D h54M h4M h37M hnoM hP37 hfacD hPP h2 hsub
      refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
      refine not_practical_d18 (Nat.lt_sub_of_add_lt (by linarith))
        (Nat.dvd_sub h18k (dvd_mul_of_dvd_left (dvd_trans (by decide : 18 ∣ 54) h54M) D))
        (not_dvd_sub_of_dvd_not_dvd (by linarith) h4k
          (by simpa using not_pow_dvd_mul_of_gt (q := 2) (e := 2) (by decide) (by linarith) h4M hfacD))
        (not_dvd_sub_of_not_dvd_dvd (by linarith) h27k
          (dvd_mul_of_dvd_left (dvd_trans (by decide : 27 ∣ 54) h54M) D)) ?_
      intro q hq hq5 hq37
      by_cases hq37eq : q = 37
      · subst hq37eq
        exact not_dvd_sub_of_not_dvd_dvd (by linarith) h37k (dvd_mul_of_dvd_left h37M D)
      · have hq31 : q ≤ 31 := prime_le_31_of_le_37_ne hq hq37 hq37eq
        exact not_dvd_sub_of_dvd_not_dvd (by linarith) (hodd31 q hq hq5 hq31)
          (not_dvd_mul_of_gt hq (by linarith) (hnoM q hq hq5 hq31) hfacD)
    by_cases hmid : k ≤ 20159246268307
    · have hb := checkBase_sound (M := 2971026) (P := 1487) (sig := 6785280) (by decide)
      obtain ⟨q, hqp, hPq, hPP, h2, hsub⟩ :=
        exists_primPractical_step (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
          (by linarith) (by rw [hb.2.2.1]; linarith)
      exact hkill_54 2971026 1487 q (by decide) (by decide) (by decide)
        (forall_prime_range_not_dvd 5 31 2971026 (by decide))
        (by decide) (fun t ht htq => by
          have : t = q := (Nat.prime_dvd_prime_iff_eq ht hqp).mp htq; subst this; exact hPq)
        hPP h2 (by linarith)
    · have hb := checkBaseExt_sound (M := 2971026) (P := 1487) (sig := 6785280) (q := 1489)
        (by decide) (by decide) (by decide) (by decide)
      obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
        exists_primPractical_chain (k := k) hb.1 hb.2.1 (by decide) hb.2.2.2
          (by rw [hb.2.2.1]; decide) (by linarith)
      exact hkill_54 (2971026 * 1489) 1489 D (by decide) (by decide) (by decide)
        (forall_prime_range_not_dvd 5 31 (2971026 * 1489) (by decide))
        (by decide) hfacD hPP h2 (by linarith)

/-! ## Section 5: General elimination for r_0 >= 41 -/

/-- Divide-and-conquer product of primes in `[lo, hi]`, logarithmic recursion depth. -/
def prodPrimesDC : ℕ → ℕ → ℕ → ℕ
  | 0, lo, hi => if lo == hi then (if isPrimeFast lo then lo else 1) else 1
  | f + 1, lo, hi =>
    if hi < lo then 1
    else if lo == hi then (if isPrimeFast lo then lo else 1)
    else
      let mid := (lo + hi) / 2
      prodPrimesDC f lo mid * prodPrimesDC f (mid + 1) hi

lemma prodPrimesDC_eq (fuel lo hi : ℕ) (hfuel : hi - lo < 2 ^ fuel) :
    prodPrimesDC fuel lo hi = ∏ q ∈ (Finset.Icc lo hi).filter Nat.Prime, q := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold prodPrimesDC
    have hle : hi ≤ lo := by simp at hfuel; omega
    by_cases heq : lo = hi
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Finset.Icc_self]
      by_cases hp : lo.Prime
      · rw [(isPrimeFast_iff lo).mpr hp, if_pos rfl, Finset.filter_singleton, if_pos hp,
          Finset.prod_singleton]
      · have hpf : isPrimeFast lo = false := by
          cases h : isPrimeFast lo
          · rfl
          · exact absurd ((isPrimeFast_iff lo).mp h) hp
        rw [hpf]
        simp [Finset.filter_singleton, hp]
    · have hlt : hi < lo := lt_of_le_of_ne hle (Ne.symm heq)
      have hbeq : (lo == hi) = false := beq_false_of_ne heq
      rw [hbeq, if_neg Bool.false_ne_true, Finset.Icc_eq_empty (not_le.mpr hlt),
        Finset.filter_empty, Finset.prod_empty]
  | succ f ih =>
    unfold prodPrimesDC
    by_cases hlt : hi < lo
    · rw [if_pos hlt, Finset.Icc_eq_empty (not_le.mpr hlt), Finset.filter_empty, Finset.prod_empty]
    · rw [if_neg hlt]
      by_cases heq : lo = hi
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Finset.Icc_self]
        by_cases hp : lo.Prime
        · rw [(isPrimeFast_iff lo).mpr hp, if_pos rfl, Finset.filter_singleton, if_pos hp,
            Finset.prod_singleton]
        · have hpf : isPrimeFast lo = false := by
            cases h : isPrimeFast lo
            · rfl
            · exact absurd ((isPrimeFast_iff lo).mp h) hp
          rw [hpf]
          simp [Finset.filter_singleton, hp]
      · have hbeq : (lo == hi) = false := beq_false_of_ne heq
        rw [hbeq, if_neg Bool.false_ne_true]
        have hlo_lt_hi : lo < hi := lt_of_le_of_ne (not_lt.mp hlt) heq
        set mid := (lo + hi) / 2
        have hlo_le_mid : lo ≤ mid := by omega
        have hmid_lt_hi : mid < hi := by omega
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, mul_comm]
        have hf1 : mid - lo < 2 ^ f := by omega
        have hf2 : hi - (mid + 1) < 2 ^ f := by omega
        dsimp only
        rw [ih lo mid hf1, ih (mid + 1) hi hf2]
        have hunion : (Finset.Icc lo hi).filter Nat.Prime =
            (Finset.Icc lo mid).filter Nat.Prime ∪ (Finset.Icc (mid + 1) hi).filter Nat.Prime := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hx : x ≤ mid
            · left; exact ⟨⟨h1, hx⟩, hp⟩
            · right; exact ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc lo mid).filter Nat.Prime)
            ((Finset.Icc (mid + 1) hi).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1).1).2
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx2).1).1
          omega
        rw [hunion, Finset.prod_union hdisj]

lemma primorial_eq_prodPrimesDC (n fuel : ℕ) (hfuel : n - 2 < 2 ^ fuel) :
    primorial n = prodPrimesDC fuel 2 n := by
  rw [prodPrimesDC_eq fuel 2 n hfuel, primorial]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hp1, hpp⟩
    exact ⟨⟨hpp.two_le, Nat.lt_succ_iff.mp hp1⟩, hpp⟩
  · rintro ⟨⟨_, hp2⟩, hpp⟩
    exact ⟨Nat.lt_succ_iff.mpr hp2, hpp⟩

lemma missProd_le_prodPrimesDC {k r0 P L H fuel : ℕ}
    (hL : L ≤ r0) (hH : P ≤ H) (hfuel : H - L < 2 ^ fuel) :
    missProd k r0 P ≤ prodPrimesDC fuel L H := by
  rw [prodPrimesDC_eq fuel L H hfuel, missProd, missSet]
  refine Finset.prod_le_prod_of_subset_of_one_le' ?_ (fun x hx _ => (Finset.mem_filter.mp hx).2.one_lt.le)
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
  exact ⟨⟨le_trans hL hq.1.1, le_trans hq.1.2 hH⟩, hq.2.1⟩

lemma primorial_dvd_of_lt_r0 {k r0 : ℕ} (hr0_pos : 1 ≤ r0)
    (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k) :
    primorial (r0 - 1) ∣ k := by
  rw [primorial]
  refine Finset.prod_primes_dvd k (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hlt : p < r0 := by
    have := Finset.mem_range.mp hp'.1
    omega
  exact hr0_dvd p hp'.2 hlt

/-! ### Analytic bound for r_0 >= 2500 -/

lemma choose_fifth_le {r0 m : ℕ} (hm : 5 * m ≤ r0) :
    Nat.choose (r0 + m) m ^ 5 ≤ 2 ^ (4 * r0) := by
  have hbin : 5 ^ r0 * Nat.choose (r0 + m) m ≤ 6 ^ (r0 + m) := by
    have hsum : (5 + 1) ^ (r0 + m) =
        ∑ i ∈ Finset.range (r0 + m + 1), 5 ^ i * 1 ^ (r0 + m - i) * Nat.choose (r0 + m) i :=
      add_pow 5 1 (r0 + m)
    have hmem : r0 ∈ Finset.range (r0 + m + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun i => 5 ^ i * 1 ^ (r0 + m - i) * Nat.choose (r0 + m) i)
      (fun _ _ => Nat.zero_le _) hmem
    have hsym : Nat.choose (r0 + m) r0 = Nat.choose (r0 + m) m := by
      have := Nat.choose_symm (show m ≤ r0 + m by omega)
      simpa [Nat.add_sub_cancel] using this
    simp only [one_pow, mul_one] at hsum hle
    rw [hsym] at hle
    rw [show (6 : ℕ) = 5 + 1 by rfl, hsum]
    exact hle
  have h5 := Nat.pow_le_pow_left hbin 5
  have h6le : (6 ^ (r0 + m)) ^ 5 ≤ (2 ^ 4 * 5 ^ 5) ^ r0 := by
    calc (6 ^ (r0 + m)) ^ 5 = 6 ^ (5 * r0 + 5 * m) := by rw [← pow_mul]; ring_nf
      _ ≤ 6 ^ (6 * r0) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (6 ^ 6) ^ r0 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ 4 * 5 ^ 5) ^ r0 := Nat.pow_le_pow_left (by decide) r0
  have hcomb : (5 ^ 5) ^ r0 * Nat.choose (r0 + m) m ^ 5 ≤ (5 ^ 5) ^ r0 * 2 ^ (4 * r0) := by
    calc (5 ^ 5) ^ r0 * Nat.choose (r0 + m) m ^ 5
        = (5 ^ r0 * Nat.choose (r0 + m) m) ^ 5 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 5 r0]
      _ ≤ (6 ^ (r0 + m)) ^ 5 := h5
      _ ≤ (2 ^ 4 * 5 ^ 5) ^ r0 := h6le
      _ = (5 ^ 5) ^ r0 * 2 ^ (4 * r0) := by
          rw [mul_pow, ← pow_mul, mul_comm]
  exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

lemma missProd_le_r0_choose {k r0 P : ℕ} (hP : 5 * P ≤ 6 * r0) (hr0 : 1 ≤ r0) :
    missProd k r0 P ≤ r0 * Nat.choose (r0 + r0 / 5) (r0 / 5) := by
  set m := r0 / 5
  have hPm : P ≤ r0 + m := by omega
  have hm_le : m ≤ r0 := by omega
  have hsub : missSet k r0 P ⊆ insert r0 ((Finset.Ico (r0 + 1) (r0 + m + 1)).filter Nat.Prime) := by
    intro q hq
    simp only [missSet, Finset.mem_filter, Finset.mem_Icc] at hq
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
    by_cases heq : q = r0
    · left; exact heq
    · right; exact ⟨⟨by omega, by omega⟩, hq.2.1⟩
  have hnotmem : r0 ∉ (Finset.Ico (r0 + 1) (r0 + m + 1)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    intro h; omega
  have hle1 : missProd k r0 P ≤ r0 * ∏ p ∈ (Finset.Ico (r0 + 1) (r0 + m + 1)).filter Nat.Prime, p := by
    have hprod : ∏ q ∈ missSet k r0 P, q ≤
        ∏ q ∈ insert r0 ((Finset.Ico (r0 + 1) (r0 + m + 1)).filter Nat.Prime), q :=
      Finset.prod_le_prod_of_subset_of_one_le' hsub (fun x hx _ => by
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hr0
        · exact (Finset.mem_filter.mp hx).2.one_lt.le)
    rw [Finset.prod_insert hnotmem] at hprod
    exact hprod
  have hle2 : ∏ p ∈ (Finset.Ico (r0 + 1) (r0 + m + 1)).filter Nat.Prime, p ≤ Nat.choose (r0 + m) m := by
    have hadd := primorial_add r0 m
    have hle_p := primorial_add_le hm_le
    rw [hadd] at hle_p
    have hsym : Nat.choose (r0 + m) r0 = Nat.choose (r0 + m) m := by
      have := Nat.choose_symm (show m ≤ r0 + m by omega)
      simpa [Nat.add_sub_cancel] using this
    rw [hsym] at hle_p
    exact Nat.le_of_mul_le_mul_left hle_p (primorial_pos r0)
  exact le_trans hle1 (Nat.mul_le_mul_left r0 hle2)

lemma primorial_ge_bound_2500 {r0 : ℕ} (hr0 : 2500 ≤ r0) :
    65 * r0 ^ 4 * Nat.choose (r0 + r0 / 5) (r0 / 5) ≤ primorial (r0 - 1) := by
  set m := r0 / 5
  have hm5 : 5 * m ≤ r0 := by omega
  have hCpos : 0 < Nat.choose (r0 + m) m := Nat.choose_pos (by omega)
  have hLHS_pos : (0 : ℝ) < (65 * r0 ^ 4 * Nat.choose (r0 + m) m : ℕ) := by positivity
  have hRHS_pos : (0 : ℝ) < (primorial (r0 - 1) : ℕ) := by exact_mod_cast primorial_pos (r0 - 1)
  suffices hlog : Real.log ((65 * r0 ^ 4 * Nat.choose (r0 + m) m : ℕ) : ℝ) ≤
      Real.log ((primorial (r0 - 1) : ℕ) : ℝ) by
    have hreal : ((65 * r0 ^ 4 * Nat.choose (r0 + m) m : ℕ) : ℝ) ≤
        ((primorial (r0 - 1) : ℕ) : ℝ) :=
      (Real.log_le_log_iff hLHS_pos hRHS_pos).mp hlog
    exact_mod_cast hreal
  set R : ℝ := (r0 : ℝ)
  set x : ℝ := ((r0 - 1 : ℕ) : ℝ)
  have hR_ge : (2500 : ℝ) ≤ R := show (2500 : ℝ) ≤ (r0 : ℝ) by exact_mod_cast hr0
  have hx_eq : x = R - 1 := by
    have : (1 : ℕ) ≤ r0 := by omega
    simp only [x, R, Nat.cast_sub this, Nat.cast_one]
  have hx_ge : (2499 : ℝ) ≤ x := by linarith
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  -- 1. Upper bound on log (LHS)
  have hlogC : Real.log (Nat.choose (r0 + m) m : ℝ) ≤ (4 / 5 : ℝ) * R * Real.log 2 := by
    have hpow := choose_fifth_le hm5
    have hpowR : ((Nat.choose (r0 + m) m : ℝ) ^ (5 : ℕ)) ≤ (2 : ℝ) ^ (4 * r0) := by
      exact_mod_cast hpow
    have h1 : Real.log ((Nat.choose (r0 + m) m : ℝ) ^ (5 : ℕ)) ≤ Real.log ((2 : ℝ) ^ (4 * r0)) :=
      Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog65 : Real.log 65 ≤ 7 * Real.log 2 := by
    have h1 : Real.log (65 : ℝ) ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1; norm_num at h1; exact h1
  have hlogLHS : Real.log ((65 * r0 ^ 4 * Nat.choose (r0 + m) m : ℕ) : ℝ) ≤
      7 * Real.log 2 + 4 * Real.log R + (4 / 5 : ℝ) * R * Real.log 2 := by
    have hcast : ((65 * r0 ^ 4 * Nat.choose (r0 + m) m : ℕ) : ℝ) =
        65 * R ^ (4 : ℕ) * (Nat.choose (r0 + m) m : ℝ) := by push_cast; rfl
    rw [hcast, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith
  -- 2. Lower bound on log (primorial (r0 - 1)) = theta x
  have htheta_eq : Chebyshev.theta x = Real.log ((primorial (r0 - 1) : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hpsi_ge : x * Real.log 2 - Real.log R ≤ Chebyshev.psi x := by
    have h1 := Chebyshev.psi_ge (r0 - 1)
    have hadd : (((r0 - 1 : ℕ) : ℝ) + 1) = R := by linarith
    simpa [x, hadd] using h1
  -- 3. Upper bound on psi x - theta x via Costa-Pereira
  set s : ℝ := Real.sqrt R
  set y : ℝ := Real.sqrt x
  set t : ℝ := Real.sqrt y
  have hs_ge : (50 : ℝ) ≤ s := by
    have : Real.sqrt 2500 ≤ Real.sqrt R := Real.sqrt_le_sqrt hR_ge
    rw [show (2500 : ℝ) = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hs_sq : s ^ 2 = R := Real.sq_sqrt (by linarith)
  have hy_ge : (49 : ℝ) ≤ y := by
    have : Real.sqrt 2401 ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
    rw [show (2401 : ℝ) = 49 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hy_le_s : y ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hy_sq : y ^ 2 = x := Real.sq_sqrt (by linarith)
  have ht_ge : (7 : ℝ) ≤ t := by
    have : Real.sqrt 49 ≤ Real.sqrt y := Real.sqrt_le_sqrt hy_ge
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have ht_sq : t ^ 2 = y := Real.sq_sqrt (by linarith)
  have hlog_t : Real.log t ≤ t / 4 + 2 * Real.log 2 - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < t / 4 by linarith)
    rw [Real.log_div (by linarith) (by norm_num), hlog4] at h1
    linarith
  have hpsi_2 : Chebyshev.psi (x ^ (2 : ℝ)⁻¹) ≤ (2.62 : ℝ) * s := by
    rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    have h1 := Chebyshev.psi_le (x := y) (by linarith)
    have hlogy : Real.log y = 2 * Real.log t := by
      rw [← ht_sq, Real.log_pow]; norm_num
    have h7t : 7 * t ≤ y := by
      have : (0 : ℝ) ≤ t * (t - 7) := mul_nonneg (by linarith) (by linarith)
      linarith [ht_sq]
    have hprod : 2 * t * Real.log y ≤ (1.23 : ℝ) * y := by
      rw [hlogy]
      have hmul : 4 * t * Real.log t ≤ 4 * t * (t / 4 + 2 * Real.log 2 - 1) :=
        mul_le_mul_of_nonneg_left hlog_t (by linarith)
      have hconst : 4 * (2 * Real.log 2 - 1) ≤ (1.56 : ℝ) := by linarith
      have hmul2 : 4 * t * (2 * Real.log 2 - 1) ≤ (1.56 : ℝ) * t := by
        have := mul_le_mul_of_nonneg_left hconst (show (0 : ℝ) ≤ t by linarith)
        linarith
      have h4t : 4 * t * (t / 4 + 2 * Real.log 2 - 1) = t ^ 2 + 4 * t * (2 * Real.log 2 - 1) := by ring
      linarith [ht_sq]
    rw [hlog4] at h1
    have hmul_y : (2 * Real.log 2 + (1.23 : ℝ)) * y ≤ (2.62 : ℝ) * s := by
      have h1' : (2 * Real.log 2 + (1.23 : ℝ)) * y ≤ (2.62 : ℝ) * y :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    linarith
  have hpow3 : x ^ (3 : ℝ)⁻¹ ≤ y / 3 := by
    refine le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity) ?_
    have hL : (x ^ (3 : ℝ)⁻¹) ^ (6 : ℕ) = x ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hR6 : (y / 3) ^ (6 : ℕ) = x ^ (3 : ℕ) / 729 := by
      have : (y / 3) ^ (6 : ℕ) = (y ^ 2) ^ 3 / 729 := by ring
      rw [this, hy_sq]
    rw [hL, hR6]
    have h729 : (729 : ℝ) * x ^ 2 ≤ x ^ 3 := by
      have : (0 : ℝ) ≤ x ^ 2 * (x - 729) := mul_nonneg (sq_nonneg x) (by linarith)
      linarith
    linarith
  have hpsi_3 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤ (1.80 : ℝ) * s := by
    have h1 := Chebyshev.psi_mono hpow3
    have h2 := Chebyshev.psi_le_const_mul_self (x := y / 3) (by positivity)
    rw [hlog4] at h2
    have h3 : (2 * Real.log 2 + 4) * (y / 3) ≤ (1.80 : ℝ) * s := by
      have h3a : (2 * Real.log 2 + 4) * (y / 3) ≤ (5.39 : ℝ) * (y / 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    linarith
  have hpow5 : x ^ (5 : ℝ)⁻¹ ≤ y / 7 := by
    refine le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity) ?_
    have hL : (x ^ (5 : ℝ)⁻¹) ^ (10 : ℕ) = x ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hR10 : (y / 7) ^ (10 : ℕ) = x ^ (5 : ℕ) / 282475249 := by
      have : (y / 7) ^ (10 : ℕ) = (y ^ 2) ^ 5 / 282475249 := by ring
      rw [this, hy_sq]
    rw [hL, hR10]
    have hx3 : (282475249 : ℝ) ≤ x ^ 3 := by
      have h2499 : (282475249 : ℝ) ≤ (2499 : ℝ) ^ 3 := by norm_num
      have hle3 : (2499 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_ge 3
      linarith
    have hx5 : (282475249 : ℝ) * x ^ 2 ≤ x ^ 5 := by
      calc (282475249 : ℝ) * x ^ 2 ≤ x ^ 3 * x ^ 2 := mul_le_mul_of_nonneg_right hx3 (sq_nonneg x)
        _ = x ^ 5 := by ring
    linarith
  have hpsi_5 : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤ (0.77 : ℝ) * s := by
    have h1 := Chebyshev.psi_mono hpow5
    have h2 := Chebyshev.psi_le_const_mul_self (x := y / 7) (by positivity)
    rw [hlog4] at h2
    have h3 : (2 * Real.log 2 + 4) * (y / 7) ≤ (0.77 : ℝ) * s := by
      have h3a : (2 * Real.log 2 + 4) * (y / 7) ≤ (5.39 : ℝ) * (y / 7) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    linarith
  have hdiff : Chebyshev.psi x - Chebyshev.theta x ≤ (5.19 : ℝ) * s := by
    have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    linarith
  -- 4. Bound log R in terms of s
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog_s : Real.log s ≤ s / 32 + 5 * Real.log 2 - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s / 32 by linarith)
    rw [Real.log_div (by linarith) (by norm_num), hlog32] at h1
    linarith
  have hlog_R : Real.log R = 2 * Real.log s := by
    rw [← hs_sq, Real.log_pow]; norm_num
  -- 5. Combine all bounds purely linearly using (s - 50)^2 >= 0
  have hxlog : x * Real.log 2 = R * Real.log 2 - Real.log 2 := by rw [hx_eq]; ring
  have hRlog2 : (0.13862 : ℝ) * R ≤ (1 / 5 : ℝ) * R * Real.log 2 := by
    have : (0.13862 : ℝ) ≤ (1 / 5 : ℝ) * Real.log 2 := by linarith
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ R by linarith)
    linarith
  have hquad : (5.51 : ℝ) * s + 31 ≤ (0.13862 : ℝ) * R := by
    have hsq : (0 : ℝ) ≤ (s - 50) ^ 2 := sq_nonneg (s - 50)
    have hexp : (s - 50) ^ 2 = R - 100 * s + 2500 := by rw [← hs_sq]; ring
    linarith
  rw [← htheta_eq]
  linarith

lemma primorial_ge_64_r0_4 {r0 : ℕ} (hr0 : 41 ≤ r0) :
    64 * r0 ^ 4 + 1 ≤ primorial (r0 - 1) := by
  by_cases h43 : r0 ≤ 43
  · have hp : primorial 37 ≤ primorial (r0 - 1) := primorial_mono (by omega)
    have h37 : primorial 37 = prodPrimesDC 6 2 37 := primorial_eq_prodPrimesDC 37 6 (by decide)
    have hchk : 64 * 43 ^ 4 + 1 ≤ prodPrimesDC 6 2 37 := by decide
    have hr4 : r0 ^ 4 ≤ 43 ^ 4 := Nat.pow_le_pow_left h43 4
    omega
  · by_cases h2499 : r0 ≤ 2499
    · have hp : primorial 43 ≤ primorial (r0 - 1) := primorial_mono (by omega)
      have h43eq : primorial 43 = prodPrimesDC 6 2 43 := primorial_eq_prodPrimesDC 43 6 (by decide)
      have hchk : 64 * 2499 ^ 4 + 1 ≤ prodPrimesDC 6 2 43 := by decide
      have hr4 : r0 ^ 4 ≤ 2499 ^ 4 := Nat.pow_le_pow_left h2499 4
      omega
    · have hge : 2500 ≤ r0 := by omega
      have hb := primorial_ge_bound_2500 hge
      have hc : 1 ≤ Nat.choose (r0 + r0 / 5) (r0 / 5) := Nat.choose_pos (by omega)
      have h1 : 64 * r0 ^ 4 + 1 ≤ 65 * r0 ^ 4 := by
        have : 1 ≤ r0 ^ 4 := Nat.one_le_pow 4 r0 (by omega)
        omega
      have h2 : 65 * r0 ^ 4 ≤ 65 * r0 ^ 4 * Nat.choose (r0 + r0 / 5) (r0 / 5) :=
        Nat.le_mul_of_pos_right _ hc
      exact le_trans (le_trans h1 h2) hb

/-! ### Case 10A: r_0 >= 41, v_2(k) < log_2(r_0) -/

lemma case10A_v_lt_a {k r0 : ℕ} (hk0 : 0 < k) (hr0_ge : 41 ≤ r0)
    (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k)
    (hv5 : 5 ≤ k.factorization 2) (hva : k.factorization 2 < Nat.log 2 r0) :
    ¬ IsTerm k := by
  set v := k.factorization 2
  have h2v_k : 2 ^ v ∣ k := Nat.ordProj_dvd k 2
  have h2v1_ndvd_k : ¬ (2 ^ (v + 1) ∣ k) := by
    intro h
    have := ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hk0.ne').mp h
    omega
  have h2v1_le_r0 : 2 ^ (v + 1) ≤ r0 :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_log_le_self 2 (by omega))
  have h2v1_ge64 : 64 ≤ 2 ^ (v + 1) := by
    calc (64 : ℕ) = 2 ^ 6 := by decide
      _ ≤ 2 ^ (v + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2v2_ge128 : 128 ≤ 2 ^ (v + 2) := by
    rw [pow_succ]; omega
  obtain ⟨q1, hq1p, hq1_gt, hq1_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (v + 1)) (by omega)
  obtain ⟨q2, hq2p, hq2_gt, hq2_le⟩ := Nat.exists_prime_lt_and_le_two_mul q1 (by omega)
  have hq1_odd : q1 ≠ 2 := by omega
  have hq2_odd : q2 ≠ 2 := by omega
  have hq1_ne_q2 : q1 ≠ q2 := by omega
  have hcop_2_q1 : (2 ^ (v + 1)).Coprime q1 :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun h =>
      hq1_odd ((Nat.prime_dvd_prime_iff_eq (by decide) hq1p).mp h).symm).pow_left (v + 1)
  have hcop_M1_q2 : (2 ^ (v + 1) * q1).Coprime q2 := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun h =>
        hq2_odd ((Nat.prime_dvd_prime_iff_eq (by decide) hq2p).mp h).symm).pow_left (v + 1)
    · exact (hq1p.coprime_iff_not_dvd.mpr fun h =>
        hq1_ne_q2 ((Nat.prime_dvd_prime_iff_eq hq1p hq2p).mp h))
  have hFP0 : FullPractical (2 ^ (v + 1)) := fullPractical_two_pow (v + 1)
  have hsig0 : divSum (2 ^ (v + 1)) = 2 ^ (v + 2) - 1 := divSum_two_pow (v + 1)
  have hFP1 : FullPractical (2 ^ (v + 1) * q1) :=
    fullPractical_mul_prime hFP0 hq1p hcop_2_q1 (by rw [hsig0, pow_succ]; omega)
  have hsig1 : divSum (2 ^ (v + 1) * q1) = (2 ^ (v + 2) - 1) * (q1 + 1) := by
    rw [divSum_mul_of_coprime hcop_2_q1, hsig0, divSum_prime hq1p]
  have hFP2 : FullPractical (2 ^ (v + 1) * q1 * q2) :=
    fullPractical_mul_prime hFP1 hq2p hcop_M1_q2 (by
      rw [hsig1]
      have h127 : 127 ≤ 2 ^ (v + 2) - 1 := by omega
      nlinarith)
  have hPG2 : PrimGap (2 ^ (v + 1) * q1 * q2) q2 := by
    intro r hr hr2
    have hr_eq2 : r = 2 := by
      have h1 : r ∣ 2 ^ (v + 1) * q1 * q2 := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2
      rcases hr.dvd_mul.mp h1 with h1a | hq2d
      · rcases hr.dvd_mul.mp h1a with h2d | hq1d
        · exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h2d)
        · have hreq : r = q1 := (Nat.prime_dvd_prime_iff_eq hr hq1p).mp hq1d
          subst hreq
          have hcop_r : (r ^ 2).Coprime (2 ^ (v + 1)) := hcop_2_q1.symm.pow_left 2
          have hcop_q2 : (r ^ 2).Coprime q2 := (hq1p.coprime_iff_not_dvd.mpr fun h =>
            hq1_ne_q2 ((Nat.prime_dvd_prime_iff_eq hq1p hq2p).mp h)).pow_left 2
          have hr2_1 : r ^ 2 ∣ 2 ^ (v + 1) * r := hcop_q2.dvd_of_dvd_mul_right hr2
          have hr2_2 : r ^ 2 ∣ r := hcop_r.dvd_of_dvd_mul_left hr2_1
          have := Nat.le_of_dvd hr.pos hr2_2
          nlinarith [hr.two_le]
      · have hreq : r = q2 := (Nat.prime_dvd_prime_iff_eq hr hq2p).mp hq2d
        subst hreq
        have hcop_m1 : (r ^ 2).Coprime (2 ^ (v + 1) * q1) := hcop_M1_q2.symm.pow_left 2
        have hr2_q2 : r ^ 2 ∣ r := hcop_m1.dvd_of_dvd_mul_left hr2
        have := Nat.le_of_dvd hr.pos hr2_q2
        nlinarith [hr.two_le]
    subst hr_eq2
    refine ⟨2 ^ v, q1 * q2, ?_, by positivity, by nlinarith [hq1p.two_le, hq2p.two_le], ?_, ?_⟩
    · have h2eq : 2 ^ (v + 1) * q1 * q2 = 2 * (2 ^ v * (q1 * q2)) := by
        rw [pow_succ]; ring
      rw [h2eq, Nat.mul_div_cancel_left _ (by decide)]
    · rw [divSum_two_pow v, pow_succ]; omega
    · intro q hq hqq
      rw [divSum_two_pow v]
      rcases hq.dvd_mul.mp hqq with h1 | h2
      · have : q = q1 := (Nat.prime_dvd_prime_iff_eq hq hq1p).mp h1; omega
      · have : q = q2 := (Nat.prime_dvd_prime_iff_eq hq hq2p).mp h2; omega
  have hfac2 : ∀ t, t.Prime → t ∣ 2 ^ (v + 1) * q1 * q2 → t ≤ q2 := by
    intro t ht htd
    rcases ht.dvd_mul.mp htd with h1 | h2
    · rcases ht.dvd_mul.mp h1 with h1a | h1b
      · have : t = 2 := (Nat.prime_dvd_prime_iff_eq ht (by decide)).mp (ht.dvd_of_dvd_pow h1a)
        omega
      · have : t = q1 := (Nat.prime_dvd_prime_iff_eq ht hq1p).mp h1b; omega
    · exact Nat.le_of_dvd hq2p.pos h2
  have h8 : 8 * q2 ^ 2 ≤ divSum (2 ^ (v + 1) * q1 * q2) := by
    rw [divSum_mul_of_coprime hcop_M1_q2, hsig1, divSum_prime hq2p]
    have h1 : 8 * q2 ≤ 16 * (q1 + 1) := by omega
    have h2 : 16 * (q1 + 1) ≤ (2 ^ (v + 2) - 1) * (q1 + 1) :=
      Nat.mul_le_mul_right (q1 + 1) (by omega)
    have h3 : 8 * q2 ≤ (2 ^ (v + 2) - 1) * (q1 + 1) := le_trans h1 h2
    calc 8 * q2 ^ 2 = (8 * q2) * q2 := by ring
      _ ≤ ((2 ^ (v + 2) - 1) * (q1 + 1)) * (q2 + 1) := Nat.mul_le_mul h3 (Nat.le_succ q2)
  have hk_prim : primorial (r0 - 1) ≤ k :=
    Nat.le_of_dvd hk0 (primorial_dvd_of_lt_r0 (by omega) hr0_dvd)
  have h64 : 64 * r0 ^ 4 + 1 ≤ k := le_trans (primorial_ge_64_r0_4 hr0_ge) hk_prim
  have hk_chain : 2 * (2 ^ (v + 1) * q1 * q2) * q2 + 1 ≤ k := by
    have hq1_2r0 : q1 ≤ 2 * r0 := by omega
    have hq2_4r0 : q2 ≤ 4 * r0 := by omega
    have hprod : 2 * (2 ^ (v + 1) * q1 * q2) * q2 ≤ 64 * r0 ^ 4 := by
      calc 2 * (2 ^ (v + 1) * q1 * q2) * q2
          ≤ 2 * (r0 * (2 * r0) * (4 * r0)) * (4 * r0) := by
            gcongr
        _ = 64 * r0 ^ 4 := by ring
    omega
  obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
    exists_primPractical_chain (k := k) hFP2 hPG2 (by omega) hfac2 h8 hk_chain
  set M := 2 ^ (v + 1) * q1 * q2
  have h2v_M : 2 ^ v ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) q1) q2
  have h2v_le_M : 2 ^ v ≤ M :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by positivity) hq1p.pos) hq2p.pos) h2v_M
  refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
  refine not_practical_of_div_gap (d := 2 ^ v) (by positivity)
    (Nat.dvd_sub h2v_k (dvd_mul_of_dvd_left h2v_M D)) (Nat.lt_sub_of_add_lt (by linarith)) ?_
  intro q hq hqle hqdiv
  rw [divSum_two_pow v] at hqle
  have hsub_dvd : 2 ^ v ∣ k - M * D := Nat.dvd_sub h2v_k (dvd_mul_of_dvd_left h2v_M D)
  by_cases hq2eq : q = 2
  · subst hq2eq
    have h2v1_sub : 2 ^ (v + 1) ∣ k - M * D := dvd_of_dvd_div_mul hsub_dvd (dvd_refl (2 ^ v)) hqdiv
    have h2v1_p : 2 ^ (v + 1) ∣ M * D :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) q1) q2) D
    exact not_dvd_sub_of_not_dvd_dvd (by linarith) h2v1_ndvd_k h2v1_p h2v1_sub
  · have hq_lt_2v1 : q < 2 ^ (v + 1) := by
      have h2v1_pos : 1 ≤ 2 ^ (v + 1) := Nat.one_le_pow _ _ (by decide)
      have hqle' : q ≤ 2 ^ (v + 1) := by omega
      refine lt_of_le_of_ne hqle' ?_
      intro heq
      have h2q : 2 ∣ q := by rw [heq]; exact dvd_pow_self 2 (by omega)
      exact hq2eq ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h2q).symm
    have hqk : q ∣ k := hr0_dvd q hq (lt_of_lt_of_le hq_lt_2v1 h2v1_le_r0)
    have hq_ndvd_p : ¬ (q ∣ M * D) := by
      intro h
      rcases hq.dvd_mul.mp h with hM | hD
      · rcases hq.dvd_mul.mp hM with h1 | h2
        · rcases hq.dvd_mul.mp h1 with h2d | hq1d
          · exact hq2eq ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h2d))
          · have : q = q1 := (Nat.prime_dvd_prime_iff_eq hq hq1p).mp hq1d; omega
        · have : q = q2 := (Nat.prime_dvd_prime_iff_eq hq hq2p).mp h2; omega
      · have := hfacD q hq hD; omega
    exact not_dvd_sub_of_dvd_not_dvd (by linarith) hqk hq_ndvd_p
      (dvd_trans hqdiv (Nat.div_dvd_of_dvd hsub_dvd))

/-! ### Case 10B-1: 41 <= r_0 <= 59 -/

lemma case10B_41_59 {k r0 : ℕ} (hD5 : 356195430470880 ∣ k) (hk : 356195430470880 ≤ k)
    (hr0p : r0.Prime) (hr0_lo : 41 ≤ r0) (hr0_hi : r0 ≤ 59) (hr0_ndvd : ¬ (r0 ∣ k))
    (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k) : ¬ IsTerm k := by
  have h24k : 24 ∣ k := dvd_trans (by decide : 24 ∣ 356195430470880) hD5
  have h16k : 16 ∣ k := dvd_trans (by decide : 16 ∣ 356195430470880) hD5
  have h9k : 9 ∣ k := dvd_trans (by decide : 9 ∣ 356195430470880) hD5
  have hFP24 : FullPractical 24 := by
    have h8 := fullPractical_two_pow 3
    have h24 := fullPractical_mul_prime h8 (by decide : Nat.Prime 3) (by decide)
      (by rw [divSum_two_pow]; decide)
    simpa using h24
  have hsig24 : divSum 24 = 60 := by decide
  have hP61 : (61 : ℕ) = divSum 24 + 1 := by rw [hsig24]
  have hsq24 : ∀ r, r.Prime → r ∣ 24 → r = 2 ∨ ¬ (r ^ 2 ∣ 24) := by
    intro r hr hrd
    have hrle : r ≤ 24 := Nat.le_of_dvd (by decide) hrd
    interval_cases r <;> first | exact absurd hr (by decide) | left; rfl | right; decide
  have hlt24 : ∀ q, q.Prime → q ∣ 24 → q < r0 := fun q _ hq =>
    lt_of_le_of_lt (Nat.le_of_dvd (by decide) hq) (by linarith)
  have hhigh24 : ∀ r, r.Prime → r ∣ 24 → r ^ ((24 : ℕ).factorization r + 1) ∣ k := by
    intro r hr hrd
    have hrle : r ≤ 24 := Nat.le_of_dvd (by decide) hrd
    have hfac2 : (24 : ℕ).factorization 2 = 3 := by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
        Nat.Prime.factorization (by decide)]
      simp
    have hfac3 : (24 : ℕ).factorization 3 = 1 := by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_pow (by decide),
        Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), Nat.Prime.factorization_self (by decide)]
    interval_cases r
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · rw [hfac2]; exact h16k
    · rw [hfac3]; exact h9k
    all_goals first | exact absurd hr (by decide) | exact absurd hrd (by decide)
  have hnonempty : ∃ q, q.Prime ∧ r0 ≤ q ∧ q ≤ 61 ∧ ¬ (q ∣ k) :=
    ⟨r0, hr0p, le_refl r0, by linarith, hr0_ndvd⟩
  set S := missSet k r0 61
  set B := missProd k r0 61
  obtain ⟨hB_gt1, hdivSum_B, hcop, hFP_dB, hPG_dB, hfac_dB, hB_iff⟩ :=
    build_d_B_base hP61 hFP24 (by decide) hsq24 hlt24 (by
      have : divSum (24 / 2) = 28 := by decide
      linarith) hnonempty
  have hBle_max : B ≤ 15805487167 := by
    have h1 := missProd_le_prodPrimesDC (k := k) (r0 := r0) (P := 61) (L := 41) (H := 61) (fuel := 5)
      hr0_lo (le_refl 61) (by decide)
    have h2 : prodPrimesDC 5 41 61 = 15805487167 := by decide
    linarith
  by_cases hB61 : B ≤ 61
  · -- Single prime: multiply by 67
    have hcop67 : (24 * B).Coprime 67 :=
      ((by decide : Nat.Prime 67).coprime_iff_not_dvd.mpr fun h => by
        have := hfac_dB 67 (by decide) h; linarith).symm
    have hFP' := fullPractical_mul_prime hFP_dB (by decide : Nat.Prime 67) hcop67 (by
      rw [divSum_mul_of_coprime hcop, hsig24]; linarith)
    have hPG' := hPG_dB.mul_prime hfac_dB (by decide : Nat.Prime 67) (by decide)
    have hfac' : ∀ t, t.Prime → t ∣ 24 * B * 67 → t ≤ 67 := by
      intro t ht htM
      rcases ht.dvd_mul.mp htM with h1 | h2
      · have := hfac_dB t ht h1; linarith
      · exact Nat.le_of_dvd (by decide) h2
    have h8' : 8 * 67 ^ 2 ≤ divSum (24 * B * 67) := by
      rw [divSum_mul_of_coprime hcop67, divSum_mul_of_coprime hcop, hsig24,
        divSum_prime (by decide : Nat.Prime 67)]
      linarith
    have hk' : 2 * (24 * B * 67) * 67 + 1 ≤ k := by linarith
    obtain ⟨D', _, hPP, h2, hsub, hfacD'⟩ :=
      exists_primPractical_chain (k := k) hFP' hPG' (by decide) hfac' h8' hk'
    refine kill_by_d_B_finish hP61 hFP24 h24k hlt24 hhigh24 hr0_dvd (by linarith)
      hB_iff (by simpa [mul_assoc] using hPP) (by simpa [mul_assoc] using h2)
      (by
        have heq : 24 * B * (67 * D') = 24 * B * 67 * D' := by ring
        have h24le : 24 ≤ 24 * B * 67 := by linarith
        linarith) ?_
    intro t ht ht67D
    rcases ht.dvd_mul.mp ht67D with ht67 | htD
    · have : t = 67 := (Nat.prime_dvd_prime_iff_eq ht (by decide)).mp ht67
      rw [this]; decide
    · have := hfacD' t ht htD; linarith
  · -- At least 2 primes in S (each >= 41): divSum B >= 42 * 42 = 1764, so 8 * 61^2 <= 60 * 1764!
    have hdivB_ge : 1764 ≤ divSum B := by
      have hS_prime : ∀ x ∈ S, x.Prime := fun x hx => (Finset.mem_filter.mp hx).2.1
      change 1764 ≤ divSum (∏ q ∈ S, q)
      rw [divSum_prod_primes hS_prime]
      have hScard : 1 < S.card := by
        by_contra hle
        have hcard1 : S.card ≤ 1 := Nat.le_of_not_lt hle
        obtain ⟨q0, hq0p, hq0lo, hq0hi, hq0nd⟩ := hnonempty
        have hq0S : q0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq0lo, hq0hi⟩, hq0p, hq0nd⟩
        have hSeq : S = {q0} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hq0S, fun x hx => Finset.card_le_one.mp hcard1 x hx q0 hq0S⟩
        have hBq0 : B = q0 := by change ∏ q ∈ S, q = q0; rw [hSeq, Finset.prod_singleton]
        exact hB61 (hBq0.symm ▸ hq0hi)
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hScard
      have hpair : ({a, b} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hprod_le : ∏ x ∈ ({a, b} : Finset ℕ), (x + 1) ≤ ∏ x ∈ S, (x + 1) :=
        Finset.prod_le_prod_of_subset_of_one_le' hpair (fun x _ _ => Nat.succ_le_succ (Nat.zero_le x))
      rw [Finset.prod_pair hab] at hprod_le
      have ha41 : 41 ≤ a := le_trans hr0_lo (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb41 : 41 ≤ b := le_trans hr0_lo (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      have hge1764 : 1764 ≤ (a + 1) * (b + 1) := by nlinarith
      exact le_trans hge1764 hprod_le
    have h8 : 8 * 61 ^ 2 ≤ divSum (24 * B) := by
      rw [divSum_mul_of_coprime hcop, hsig24]; linarith
    have hB_bound : 2 * (24 * B) * 61 + 1 ≤ k := by linarith
    obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
      exists_primPractical_chain (k := k) hFP_dB hPG_dB (by decide) hfac_dB h8 hB_bound
    exact kill_by_d_B_finish hP61 hFP24 h24k hlt24 hhigh24 hr0_dvd (by linarith)
      hB_iff hPP h2 (by
        have h24le : 24 ≤ 24 * B := Nat.le_mul_of_pos_right 24 (lt_trans Nat.zero_lt_one hB_gt1)
        linarith) hfacD

/-! ### Square-Exponent Killers (eliminate 25, 49, 121, 169 not dividing k) -/

lemma kill_sq_exp {k r0 M0 P0 sig0 q r e2 dgap : ℕ}
    (hk0 : 0 < k) (hr0_dvd : ∀ t, t.Prime → t < r0 → t ∣ k)
    (hrp : r.Prime) (hr_odd : r ≠ 2) (hr2_ndvd_k : ¬ (r ^ 2 ∣ k))
    (h2e1_k : 2 ^ (e2 + 1) ∣ k) (hrk : r ∣ k)
    (hdgap_eq : dgap = 2 ^ e2 * r)
    (hdgap_lt : divSum dgap + 1 < r0)
    (hcheck : checkBase M0 P0 sig0 = true)
    (hq_prime : isPrimeFast q = true)
    (hPq : P0 < q) (hq_le : q ≤ sig0 + 1)
    (h8 : 8 * q ^ 2 ≤ sig0 * (q + 1))
    (h2e_M0 : 2 ^ e2 ∣ M0) (h2e1_ndvd_M0 : ¬ (2 ^ (e2 + 1) ∣ M0))
    (hr2_M0 : r ^ 2 ∣ M0)
    (hno_other : ∀ t, t.Prime → t ≤ divSum dgap + 1 → t ≠ 2 → t ≠ r → ¬ (t ∣ M0 * q))
    (hstart : 2 * (M0 * q) * q + 1 ≤ primorial (r0 - 1))
    (hr0_pos : 1 ≤ r0) (hdgap_le_q : divSum dgap + 1 ≤ q) :
    ¬ IsTerm k := by
  have hb := checkBaseExt_sound (M := M0) (P := P0) (sig := sig0) (q := q)
    hcheck hq_prime hPq hq_le
  have hk_prim : primorial (r0 - 1) ≤ k := Nat.le_of_dvd hk0 (primorial_dvd_of_lt_r0 hr0_pos hr0_dvd)
  have hq2 : 2 ≤ q := ((isPrimeFast_iff q).mp hq_prime).two_le
  obtain ⟨D, _, hPP, h2, hsub, hfacD⟩ :=
    exists_primPractical_chain (k := k) hb.1 hb.2.1 hq2 hb.2.2.2
      (by rw [hb.2.2.1]; exact h8) (le_trans hstart hk_prim)
  have hcop_2r : (2 ^ e2).Coprime r :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun h =>
      hr_odd ((Nat.prime_dvd_prime_iff_eq (by decide) hrp).mp h).symm).pow_left e2
  have hdgap_pos : 0 < dgap := by rw [hdgap_eq]; exact Nat.mul_pos (by positivity) hrp.pos
  have hdgap_k : dgap ∣ k := by
    rw [hdgap_eq]
    exact hcop_2r.mul_dvd_of_dvd_of_dvd (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ e2)) h2e1_k) hrk
  have hdgap_M0 : dgap ∣ M0 := by
    rw [hdgap_eq]
    exact hcop_2r.mul_dvd_of_dvd_of_dvd h2e_M0 (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2_M0)
  have hdgap_M0q : dgap ∣ M0 * q := dvd_mul_of_dvd_left hdgap_M0 q
  have hdgap_le_M0q : dgap ≤ M0 * q := Nat.le_of_dvd (hb.1.1) hdgap_M0q
  refine not_isTerm_of_bad_p hPP h2 (by linarith) ?_
  have hsub_dvd : dgap ∣ k - M0 * q * D :=
    Nat.dvd_sub hdgap_k (dvd_mul_of_dvd_left hdgap_M0q D)
  refine not_practical_of_div_gap hdgap_pos hsub_dvd (Nat.lt_sub_of_add_lt (by linarith)) ?_
  intro t ht htle htdiv
  by_cases ht2 : t = 2
  · subst ht2
    have h2e_dgap : 2 ^ e2 ∣ dgap := by rw [hdgap_eq]; exact dvd_mul_right (2 ^ e2) r
    have h2e1_sub : 2 ^ (e2 + 1) ∣ k - M0 * q * D := dvd_of_dvd_div_mul hsub_dvd h2e_dgap htdiv
    have h2_ndvd_q : ¬ (2 ∣ q) := by
      have hqp := (isPrimeFast_iff q).mp hq_prime
      intro h
      have : q = 2 := ((Nat.prime_dvd_prime_iff_eq (by decide) hqp).mp h).symm
      have hd2 : 2 ≤ dgap := by
        rw [hdgap_eq]
        have := hrp.two_le
        have := Nat.one_le_pow e2 2 (by decide)
        nlinarith
      have hsig_ge : 2 ≤ divSum dgap := le_trans hd2 (self_le_divSum hdgap_pos)
      omega
    have h2e1_ndvd_M0q : ¬ (2 ^ (e2 + 1) ∣ M0 * q) := fun h =>
      h2e1_ndvd_M0 ((((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr h2_ndvd_q).pow_left (e2 + 1)).dvd_of_dvd_mul_right h)
    have h2e1_ndvd_p : ¬ (2 ^ (e2 + 1) ∣ M0 * q * D) :=
      not_pow_dvd_mul_of_gt (by decide) (by omega) h2e1_ndvd_M0q hfacD
    exact not_dvd_sub_of_dvd_not_dvd (by linarith) h2e1_k h2e1_ndvd_p h2e1_sub
  · by_cases htr : t = r
    · subst htr
      have ht_dgap : t ^ 1 ∣ dgap := by rw [pow_one, hdgap_eq]; exact dvd_mul_left t (2 ^ e2)
      have ht2_sub : t ^ 2 ∣ k - M0 * q * D := dvd_of_dvd_div_mul hsub_dvd ht_dgap htdiv
      have ht2_p : t ^ 2 ∣ M0 * q * D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2_M0 q) D
      exact not_dvd_sub_of_not_dvd_dvd (by linarith) hr2_ndvd_k ht2_p ht2_sub
    · have htk : t ∣ k := hr0_dvd t ht (lt_of_le_of_lt htle hdgap_lt)
      have ht_ndvd_p : ¬ (t ∣ M0 * q * D) :=
        not_dvd_mul_of_gt ht (by omega) (hno_other t ht htle ht2 htr) hfacD
      exact not_dvd_sub_of_dvd_not_dvd (by linarith) htk ht_ndvd_p
        (dvd_trans htdiv (Nat.div_dvd_of_dvd hsub_dvd))

/-! ### Reusable `d = 2^b * c` builders for c in {5, 7, 13, 55, 65} -/

lemma two_pow_mul_odd_prime {k r0 b p : ℕ}
    (hb : 2 ≤ b) (hp : p.Prime) (hp_odd : p ≠ 2) (hp_le : p ≤ 2 ^ (b + 1))
    (hp_lt : p < r0) (h2b1 : 2 ^ (b + 1) ∣ k) (hp2k : p ^ 2 ∣ k) :
    let d := 2 ^ b * p
    FullPractical d ∧ 4 ∣ d ∧ d ∣ k ∧
      divSum d = (p + 1) * (2 ^ (b + 1) - 1) ∧
      divSum (d / 2) = (p + 1) * (2 ^ b - 1) ∧
      (∀ r, r.Prime → r ∣ d → r = 2 ∨ ¬ (r ^ 2 ∣ d)) ∧
      (∀ q, q.Prime → q ∣ d → q < r0) ∧
      (∀ r, r.Prime → r ∣ d → r ^ (d.factorization r + 1) ∣ k) := by
  set d := 2 ^ b * p
  have hcop : (2 ^ b).Coprime p :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun h =>
      hp_odd ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm).pow_left b
  have hFP : FullPractical d := fullPractical_mul_prime (fullPractical_two_pow b) hp hcop
    (by rw [divSum_two_pow b]; have := Nat.one_le_pow (b + 1) 2 (by decide); omega)
  have h4d : 4 ∣ d := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hb) p
  have hdk : d ∣ k := hcop.mul_dvd_of_dvd_of_dvd
    (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ b)) h2b1)
    (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2k)
  have hsig : divSum d = (p + 1) * (2 ^ (b + 1) - 1) := by
    rw [divSum_mul_of_coprime hcop, divSum_two_pow b, divSum_prime hp, mul_comm]
  have hd_half : d / 2 = 2 ^ (b - 1) * p := by
    have h2eq : d = 2 * (2 ^ (b - 1) * p) := by
      have : b = (b - 1) + 1 := by omega
      conv_lhs => rw [show d = 2 ^ b * p from rfl, this, pow_succ]
      ring
    rw [h2eq, Nat.mul_div_cancel_left _ (by decide)]
  have hcop_half : (2 ^ (b - 1)).Coprime p :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun h =>
      hp_odd ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm).pow_left (b - 1)
  have hsig_half : divSum (d / 2) = (p + 1) * (2 ^ b - 1) := by
    rw [hd_half, divSum_mul_of_coprime hcop_half, divSum_two_pow (b - 1), divSum_prime hp,
      show b - 1 + 1 = b by omega, mul_comm]
  have hdiv_cases : ∀ r, r.Prime → r ∣ d → r = 2 ∨ r = p := by
    intro r hr hrd
    rcases hr.dvd_mul.mp hrd with h1 | h2
    · left; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h1)
    · right; exact (Nat.prime_dvd_prime_iff_eq hr hp).mp h2
  have hsq : ∀ r, r.Prime → r ∣ d → r = 2 ∨ ¬ (r ^ 2 ∣ d) := by
    intro r hr hrd
    rcases hdiv_cases r hr hrd with rfl | rfl
    · left; rfl
    · right; intro h2
      have hcop2 : (r ^ 2).Coprime (2 ^ b) := hcop.symm.pow_left 2
      have := Nat.le_of_dvd hp.pos (hcop2.dvd_of_dvd_mul_left h2)
      nlinarith [hp.two_le]
  have hlt : ∀ q, q.Prime → q ∣ d → q < r0 := by
    intro q hq hqd
    rcases hdiv_cases q hq hqd with rfl | rfl
    · have := hp.two_le; omega
    · exact hp_lt
  have hhigh : ∀ r, r.Prime → r ∣ d → r ^ (d.factorization r + 1) ∣ k := by
    intro r hr hrd
    rcases hdiv_cases r hr hrd with rfl | rfl
    · have hf2 : d.factorization 2 = b := by
        rw [show d = 2 ^ b * p from rfl, Nat.factorization_mul (by positivity) hp.ne_zero,
          Finsupp.add_apply, Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
          Nat.Prime.factorization hp, Finsupp.single_eq_of_ne hp_odd.symm, add_zero]
      rw [hf2]; exact h2b1
    · have hfp : d.factorization r = 1 := by
        rw [show d = 2 ^ b * r from rfl, Nat.factorization_mul (by positivity) hp.ne_zero,
          Finsupp.add_apply, Nat.Prime.factorization_pow (by decide),
          Finsupp.single_eq_of_ne hp_odd, zero_add, Nat.Prime.factorization_self hp]
      rw [hfp]; exact hp2k
  exact ⟨hFP, h4d, hdk, hsig, hsig_half, hsq, hlt, hhigh⟩

lemma two_pow_mul_five_mul_prime {k r0 b p : ℕ}
    (hb : 2 ≤ b) (hp : p.Prime) (hp7 : 7 ≤ p) (hp42 : p ≤ 42)
    (hp_lt : p < r0) (h2b1 : 2 ^ (b + 1) ∣ k) (h25k : 25 ∣ k) (hp2k : p ^ 2 ∣ k) :
    let d := 2 ^ b * (5 * p)
    FullPractical d ∧ 4 ∣ d ∧ d ∣ k ∧
      divSum d = 6 * (p + 1) * (2 ^ (b + 1) - 1) ∧
      divSum (d / 2) = 6 * (p + 1) * (2 ^ b - 1) ∧
      (∀ r, r.Prime → r ∣ d → r = 2 ∨ ¬ (r ^ 2 ∣ d)) ∧
      (∀ q, q.Prime → q ∣ d → q < r0) ∧
      (∀ r, r.Prime → r ∣ d → r ^ (d.factorization r + 1) ∣ k) := by
  set d := 2 ^ b * (5 * p)
  have h5p : Nat.Prime 5 := by decide
  have hp_ne2 : p ≠ 2 := by omega
  have hp_ne5 : p ≠ 5 := by omega
  have hcop_2_5 : (2 ^ b).Coprime 5 :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr (by decide)).pow_left b
  have hcop_2_p : (2 ^ b).Coprime p :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun h =>
      hp_ne2 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm).pow_left b
  have hcop_5_p : (5 : ℕ).Coprime p :=
    h5p.coprime_iff_not_dvd.mpr fun h => hp_ne5 ((Nat.prime_dvd_prime_iff_eq h5p hp).mp h).symm
  have hcop_25_p : (2 ^ b * 5).Coprime p := hcop_2_p.mul_left hcop_5_p
  have hcop_2_5p : (2 ^ b).Coprime (5 * p) := hcop_2_5.mul_right hcop_2_p
  have h2b1_ge8 : 8 ≤ 2 ^ (b + 1) := by
    calc (8 : ℕ) = 2 ^ 3 := by decide
      _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hFP5 : FullPractical (2 ^ b * 5) :=
    fullPractical_mul_prime (fullPractical_two_pow b) h5p hcop_2_5
      (by rw [divSum_two_pow b]; omega)
  have hsig5 : divSum (2 ^ b * 5) = 6 * (2 ^ (b + 1) - 1) := by
    rw [divSum_mul_of_coprime hcop_2_5, divSum_two_pow b, divSum_prime h5p, mul_comm]
  have hdeq : d = 2 ^ b * 5 * p := by ring
  have hFP : FullPractical d := by
    rw [hdeq]
    exact fullPractical_mul_prime hFP5 hp hcop_25_p (by rw [hsig5]; omega)
  have h4d : 4 ∣ d := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hb) (5 * p)
  have hdk : d ∣ k := by
    rw [hdeq]
    have h2bk : 2 ^ b ∣ k := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ b)) h2b1
    have h5k : 5 ∣ k := dvd_trans (by decide : 5 ∣ 25) h25k
    have hpk : p ∣ k := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2k
    exact hcop_25_p.mul_dvd_of_dvd_of_dvd (hcop_2_5.mul_dvd_of_dvd_of_dvd h2bk h5k) hpk
  have hsig : divSum d = 6 * (p + 1) * (2 ^ (b + 1) - 1) := by
    rw [hdeq, divSum_mul_of_coprime hcop_25_p, hsig5, divSum_prime hp]; ring
  have hd_half : d / 2 = 2 ^ (b - 1) * 5 * p := by
    have h2eq : d = 2 * (2 ^ (b - 1) * 5 * p) := by
      have : b = (b - 1) + 1 := by omega
      conv_lhs => rw [show d = 2 ^ b * (5 * p) from rfl, this, pow_succ]
      ring
    rw [h2eq, Nat.mul_div_cancel_left _ (by decide)]
  have hcop_half_25 : (2 ^ (b - 1)).Coprime 5 :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr (by decide)).pow_left (b - 1)
  have hcop_half_2p : (2 ^ (b - 1)).Coprime p :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun h =>
      hp_ne2 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm).pow_left (b - 1)
  have hsig_half : divSum (d / 2) = 6 * (p + 1) * (2 ^ b - 1) := by
    rw [hd_half, divSum_mul_of_coprime (hcop_half_2p.mul_left hcop_5_p),
      divSum_mul_of_coprime hcop_half_25, divSum_two_pow (b - 1), divSum_prime h5p,
      divSum_prime hp, show b - 1 + 1 = b by omega]
    ring
  have hdiv_cases : ∀ r, r.Prime → r ∣ d → r = 2 ∨ r = 5 ∨ r = p := by
    intro r hr hrd
    rw [hdeq] at hrd
    rcases hr.dvd_mul.mp hrd with h1 | h2
    · rcases hr.dvd_mul.mp h1 with h1a | h1b
      · left; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h1a)
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hr h5p).mp h1b
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hr hp).mp h2
  have hsq : ∀ r, r.Prime → r ∣ d → r = 2 ∨ ¬ (r ^ 2 ∣ d) := by
    intro r hr hrd
    rcases hdiv_cases r hr hrd with rfl | rfl | rfl
    · left; rfl
    · right; intro h2
      rw [hdeq] at h2
      have hcop1 : (5 ^ 2).Coprime p := hcop_5_p.pow_left 2
      have hcop2 : (5 ^ 2).Coprime (2 ^ b) := hcop_2_5.symm.pow_left 2
      have := hcop2.dvd_of_dvd_mul_left (hcop1.dvd_of_dvd_mul_right h2)
      exact absurd this (by decide)
    · right; intro h2
      rw [hdeq] at h2
      have hcop2 : (r ^ 2).Coprime (2 ^ b * 5) := hcop_25_p.symm.pow_left 2
      have := Nat.le_of_dvd hp.pos (hcop2.dvd_of_dvd_mul_left h2)
      nlinarith [hp.two_le]
  have hlt : ∀ q, q.Prime → q ∣ d → q < r0 := by
    intro q hq hqd
    rcases hdiv_cases q hq hqd with rfl | rfl | rfl <;> omega
  have hhigh : ∀ r, r.Prime → r ∣ d → r ^ (d.factorization r + 1) ∣ k := by
    intro r hr hrd
    rcases hdiv_cases r hr hrd with rfl | rfl | rfl
    · have hf2 : d.factorization 2 = b := by
        rw [hdeq, Nat.factorization_mul (by positivity) hp.ne_zero,
          Nat.factorization_mul (by positivity) (by decide),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
          Nat.Prime.factorization h5p, Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 5),
          Nat.Prime.factorization hp, Finsupp.single_eq_of_ne hp_ne2.symm, add_zero, add_zero]
      rw [hf2]; exact h2b1
    · have hf5 : d.factorization 5 = 1 := by
        rw [hdeq, Nat.factorization_mul (by positivity) hp.ne_zero,
          Nat.factorization_mul (by positivity) (by decide),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 2),
          Nat.Prime.factorization_self h5p,
          Nat.Prime.factorization hp, Finsupp.single_eq_of_ne hp_ne5.symm, zero_add, add_zero]
      rw [hf5]; exact h25k
    · have hfp : d.factorization r = 1 := by
        rw [hdeq, Nat.factorization_mul (by positivity) hp.ne_zero,
          Nat.factorization_mul (by positivity) (by decide),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_of_ne hp_ne2,
          Nat.Prime.factorization h5p, Finsupp.single_eq_of_ne hp_ne5,
          Nat.Prime.factorization_self hp, zero_add, zero_add]
      rw [hfp]; exact hp2k
  exact ⟨hFP, h4d, hdk, hsig, hsig_half, hsq, hlt, hhigh⟩

/-! ### Case 10B-2a: 61 <= r_0 <= 520, v_2(k) >= log_2(r_0) -/

lemma kill_interval_57 {k r0 L U b c : ℕ}
    (hk0 : 0 < k) (hr0p : r0.Prime) (hr0_ndvd : ¬ (r0 ∣ k))
    (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k)
    (hL : L ≤ r0) (hU : r0 ≤ U)
    (hb : 2 ≤ b) (h2b1 : 2 ^ (b + 1) ∣ k)
    (hc : c.Prime) (hc_odd : c ≠ 2) (hc_le : c ≤ 2 ^ (b + 1)) (hc_lt : c < L) (hc2k : c ^ 2 ∣ k)
    (hL_pos : 2 ≤ L)
    (hPhalf : (c + 1) * (2 ^ b - 1) + 1 < L)
    (hU_le_P : U ≤ (c + 1) * (2 ^ (b + 1) - 1) + 1)
    (h16 : 16 * ((c + 1) * (2 ^ (b + 1) - 1) + 1) ≤ (c + 1) * (2 ^ (b + 1) - 1) * (L + 1))
    (hchk : 8 * ((2 ^ b * c) * prodPrimesDC 10 L ((c + 1) * (2 ^ (b + 1) - 1) + 1)) *
        ((c + 1) * (2 ^ (b + 1) - 1) + 1) ^ 2 + 1 ≤ prodPrimesDC 10 2 (L - 1))
    (hf1 : ((c + 1) * (2 ^ (b + 1) - 1) + 1) - L < 2 ^ 10)
    (hf2 : (L - 1) - 2 < 2 ^ 10) :
    ¬ IsTerm k := by
  set d := 2 ^ b * c
  set P := (c + 1) * (2 ^ (b + 1) - 1) + 1
  obtain ⟨hFP, h4d, hdk, hsig, hsig_half, hsq, hlt, hhigh⟩ :=
    two_pow_mul_odd_prime hb hc hc_odd hc_le (lt_of_lt_of_le hc_lt hL) h2b1 hc2k
  have hPeq : P = divSum d + 1 := by rw [hsig]
  have hB_le : missProd k r0 P ≤ prodPrimesDC 10 L P :=
    missProd_le_prodPrimesDC hL (le_refl P) hf1
  have hprim_le : prodPrimesDC 10 2 (L - 1) ≤ k := by
    rw [← primorial_eq_prodPrimesDC (L - 1) 10 hf2]
    exact le_trans (primorial_mono (by omega))
      (Nat.le_of_dvd hk0 (primorial_dvd_of_lt_r0 (by omega) hr0_dvd))
  have hk_ge : 8 * (d * missProd k r0 P) * P ^ 2 + 1 ≤ k := by
    have h1 : 8 * (d * missProd k r0 P) * P ^ 2 + 1 ≤
        8 * (d * prodPrimesDC 10 L P) * P ^ 2 + 1 := by gcongr
    exact le_trans (le_trans h1 hchk) hprim_le
  have h16' : 16 * P ≤ divSum d * (r0 + 1) := by
    rw [hsig]
    exact le_trans h16 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hL 1))
  exact kill_by_d_B_step hPeq hFP h4d hdk hsq hlt hhigh hr0_dvd
    (by rw [hsig_half]; omega) (by omega)
    ⟨r0, hr0p, le_refl r0, by omega, hr0_ndvd⟩ h16' hk_ge

lemma kill_no25 {k r0 : ℕ} (hk0 : 0 < k) (h32k : 32 ∣ k) (hr0_lo : 61 ≤ r0)
    (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k) (h25k : ¬ (25 ∣ k)) : ¬ IsTerm k := by
  have hprim37 : 2 * (4700 * 53) * 53 + 1 ≤ primorial (r0 - 1) := by
    have h1 : primorial 37 ≤ primorial (r0 - 1) := primorial_mono (Nat.le_sub_one_of_lt (by linarith))
    have h2 : primorial 37 = prodPrimesDC 6 2 37 := primorial_eq_prodPrimesDC 37 6 (by decide)
    have h3 : 2 * (4700 * 53) * 53 + 1 ≤ prodPrimesDC 6 2 37 := by decide
    linarith
  exact kill_sq_exp (M0 := 4700) (P0 := 47) (sig0 := 10416) (q := 53) (r := 5) (e2 := 2) (dgap := 20)
    hk0 hr0_dvd (by decide) (by decide) h25k (dvd_trans (by decide : 8 ∣ 32) h32k)
    (hr0_dvd 5 (by decide) (by linarith)) (by decide)
    (by have h : divSum 20 = 42 := by decide
        linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun t ht htle ht2 ht5 => by
      have : divSum 20 = 42 := by decide
      have ht43 : t ≤ 43 := by linarith
      have ht3 : 3 ≤ t := lt_of_le_of_ne ht.two_le (Ne.symm ht2)
      by_cases hlt5 : t < 5
      · exact forall_prime_range_not_dvd 3 4 (4700 * 53) (by decide) t ht ht3 (by linarith)
      · have hgt5 : 6 ≤ t := lt_of_le_of_ne (not_lt.mp hlt5) (Ne.symm ht5)
        exact forall_prime_range_not_dvd 6 43 (4700 * 53) (by decide) t ht hgt5 ht43)
    hprim37 (by linarith) (by decide)

lemma kill_no49 {k r0 : ℕ} (hk0 : 0 < k) (h32k : 32 ∣ k) (hr0_lo : 61 ≤ r0)
    (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k) (h49k : ¬ (49 ∣ k)) : ¬ IsTerm k := by
  have hprim37 : 2 * (11564 * 61) * 61 + 1 ≤ primorial (r0 - 1) := by
    have h1 : primorial 37 ≤ primorial (r0 - 1) := primorial_mono (Nat.le_sub_one_of_lt (by linarith))
    have h2 : primorial 37 = prodPrimesDC 6 2 37 := primorial_eq_prodPrimesDC 37 6 (by decide)
    have h3 : 2 * (11564 * 61) * 61 + 1 ≤ prodPrimesDC 6 2 37 := by decide
    linarith
  exact kill_sq_exp (M0 := 11564) (P0 := 59) (sig0 := 23940) (q := 61) (r := 7) (e2 := 2) (dgap := 28)
    hk0 hr0_dvd (by decide) (by decide) h49k (dvd_trans (by decide : 8 ∣ 32) h32k)
    (hr0_dvd 7 (by decide) (by linarith)) (by decide)
    (by have h : divSum 28 = 56 := by decide
        linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun t ht htle ht2 ht7 => by
      have : divSum 28 = 56 := by decide
      have ht57 : t ≤ 57 := by linarith
      have ht3 : 3 ≤ t := lt_of_le_of_ne ht.two_le (Ne.symm ht2)
      by_cases hlt7 : t < 7
      · exact forall_prime_range_not_dvd 3 6 (11564 * 61) (by decide) t ht ht3 (by linarith)
      · have hgt7 : 8 ≤ t := lt_of_le_of_ne (not_lt.mp hlt7) (Ne.symm ht7)
        exact forall_prime_range_not_dvd 8 57 (11564 * 61) (by decide) t ht hgt7 ht57)
    hprim37 (by linarith) (by decide)

lemma kill_no121 {k r0 : ℕ} (hk0 : 0 < k) (h32k : 32 ∣ k) (hr0_lo : 521 ≤ r0)
    (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k) (h121k : ¬ (121 ∣ k)) : ¬ IsTerm k := by
  have hprim37 : 2 * (184888 * 193) * 193 + 1 ≤ primorial (r0 - 1) := by
    have h1 : primorial 37 ≤ primorial (r0 - 1) := primorial_mono (Nat.le_sub_one_of_lt (by linarith))
    have h2 : primorial 37 = prodPrimesDC 6 2 37 := primorial_eq_prodPrimesDC 37 6 (by decide)
    have h3 : 2 * (184888 * 193) * 193 + 1 ≤ prodPrimesDC 6 2 37 := by decide
    linarith
  exact kill_sq_exp (M0 := 184888) (P0 := 191) (sig0 := 383040) (q := 193) (r := 11) (e2 := 3) (dgap := 88)
    hk0 hr0_dvd (by decide) (by decide) h121k (dvd_trans (by decide : 16 ∣ 32) h32k)
    (hr0_dvd 11 (by decide) (by linarith)) (by decide)
    (by have h : divSum 88 = 180 := by decide
        linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun t ht htle ht2 ht11 => by
      have : divSum 88 = 180 := by decide
      have ht181 : t ≤ 181 := by linarith
      have ht3 : 3 ≤ t := lt_of_le_of_ne ht.two_le (Ne.symm ht2)
      by_cases hlt11 : t < 11
      · exact forall_prime_range_not_dvd 3 10 (184888 * 193) (by decide) t ht ht3 (by linarith)
      · have hgt11 : 12 ≤ t := lt_of_le_of_ne (not_lt.mp hlt11) (Ne.symm ht11)
        exact forall_prime_range_not_dvd 12 181 (184888 * 193) (by decide) t ht hgt11 ht181)
    hprim37 (by linarith) (by decide)

lemma kill_no169 {k r0 : ℕ} (hk0 : 0 < k) (h32k : 32 ∣ k) (hr0_lo : 521 ≤ r0)
    (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k) (h169k : ¬ (169 ∣ k)) : ¬ IsTerm k := by
  have hprim37 : 2 * (301496 * 227) * 227 + 1 ≤ primorial (r0 - 1) := by
    have h1 : primorial 37 ≤ primorial (r0 - 1) := primorial_mono (Nat.le_sub_one_of_lt (by linarith))
    have h2 : primorial 37 = prodPrimesDC 6 2 37 := primorial_eq_prodPrimesDC 37 6 (by decide)
    have h3 : 2 * (301496 * 227) * 227 + 1 ≤ prodPrimesDC 6 2 37 := by decide
    linarith
  exact kill_sq_exp (M0 := 301496) (P0 := 223) (sig0 := 614880) (q := 227) (r := 13) (e2 := 3) (dgap := 104)
    hk0 hr0_dvd (by decide) (by decide) h169k (dvd_trans (by decide : 16 ∣ 32) h32k)
    (hr0_dvd 13 (by decide) (by linarith)) (by decide)
    (by have h : divSum 104 = 210 := by decide
        linarith)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun t ht htle ht2 ht13 => by
      have : divSum 104 = 210 := by decide
      have ht211 : t ≤ 211 := by linarith
      have ht3 : 3 ≤ t := lt_of_le_of_ne ht.two_le (Ne.symm ht2)
      by_cases hlt13 : t < 13
      · exact forall_prime_range_not_dvd 3 12 (301496 * 227) (by decide) t ht ht3 (by linarith)
      · have hgt13 : 14 ≤ t := lt_of_le_of_ne (not_lt.mp hlt13) (Ne.symm ht13)
        exact forall_prime_range_not_dvd 14 211 (301496 * 227) (by decide) t ht hgt13 ht211)
    hprim37 (by linarith) (by decide)

lemma case10B_61_520 {k r0 : ℕ} (hk0 : 0 < k) (h32k : 32 ∣ k)
    (hr0p : r0.Prime) (hr0_lo : 61 ≤ r0) (hr0_hi : r0 ≤ 520)
    (hr0_ndvd : ¬ (r0 ∣ k)) (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k)
    (hva : Nat.log 2 r0 ≤ k.factorization 2) : ¬ IsTerm k := by
  have h16k : 16 ∣ k := dvd_trans (by decide : 16 ∣ 32) h32k
  by_cases h25k : 25 ∣ k
  · by_cases h49k : 49 ∣ k
    · have h2pow_k : ∀ b, b + 1 ≤ k.factorization 2 → 2 ^ (b + 1) ∣ k := fun b hb =>
        dvd_trans (Nat.pow_dvd_pow 2 hb) (Nat.ordProj_dvd k 2)
      by_cases h1 : r0 ≤ 91
      · exact kill_interval_57 (L := 61) (U := 91) (b := 3) (c := 5) hk0 hr0p hr0_ndvd hr0_dvd
          hr0_lo h1 (by decide) h16k (by decide) (by decide) (by decide) (by decide) h25k
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · by_cases h2 : r0 ≤ 121
        · exact kill_interval_57 (L := 92) (U := 121) (b := 3) (c := 7) hk0 hr0p hr0_ndvd hr0_dvd
            (by linarith) h2 (by decide) h16k (by decide) (by decide) (by decide) (by decide) h49k
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · by_cases h3 : r0 ≤ 187
          · exact kill_interval_57 (L := 122) (U := 187) (b := 4) (c := 5) hk0 hr0p hr0_ndvd hr0_dvd
              (by linarith) h3 (by decide) h32k (by decide) (by decide) (by decide) (by decide) h25k
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · by_cases h4 : r0 ≤ 249
            · exact kill_interval_57 (L := 188) (U := 249) (b := 4) (c := 7) hk0 hr0p hr0_ndvd hr0_dvd
                (by linarith) h4 (by decide) h32k (by decide) (by decide) (by decide) (by decide) h49k
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            · have h64k : 2 ^ 6 ∣ k := h2pow_k 5 (by
                have hlog7 : 7 ≤ Nat.log 2 r0 := Nat.le_log_of_pow_le (by decide) (by linarith)
                linarith)
              by_cases h5 : r0 ≤ 379
              · exact kill_interval_57 (L := 250) (U := 379) (b := 5) (c := 5) hk0 hr0p hr0_ndvd hr0_dvd
                  (by linarith) h5 (by decide) h64k (by decide) (by decide) (by decide) (by decide) h25k
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              · by_cases h6 : r0 ≤ 505
                · exact kill_interval_57 (L := 380) (U := 505) (b := 5) (c := 7) hk0 hr0p hr0_ndvd hr0_dvd
                    (by linarith) h6 (by decide) h64k (by decide) (by decide) (by decide) (by decide) h49k
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                · have h128k : 2 ^ 7 ∣ k := h2pow_k 6 (by
                    have hlog8 : 8 ≤ Nat.log 2 r0 := Nat.le_log_of_pow_le (by decide) (by linarith)
                    linarith)
                  exact kill_interval_57 (L := 506) (U := 520) (b := 6) (c := 5) hk0 hr0p hr0_ndvd hr0_dvd
                    (by linarith) hr0_hi (by decide) h128k (by decide) (by decide) (by decide) (by decide) h25k
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact kill_no49 hk0 h32k hr0_lo hr0_dvd h49k
  · exact kill_no25 hk0 h32k hr0_lo hr0_dvd h25k

/-! ### Case 10B-2b: r_0 >= 521, v_2(k) >= log_2(r_0) -/

lemma bucket_bound_big {k r0 P L U H : ℕ}
    (hk0 : 0 < k) (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k)
    (hL : L ≤ r0) (hU : r0 ≤ U) (hP : 100 * P ≤ 130 * r0)
    (hH : 130 * U / 100 ≤ H) (hL2 : 2 ≤ L)
    (hchk : 8 * H ^ 3 * prodPrimesDC 12 L H + 1 ≤ prodPrimesDC 12 2 (L - 1))
    (hf1 : H - L < 2 ^ 12) (hf2 : (L - 1) - 2 < 2 ^ 12) :
    8 * P ^ 3 * missProd k r0 P + 1 ≤ k := by
  have hP_le_H : P ≤ H := by omega
  have hB_le : missProd k r0 P ≤ prodPrimesDC 12 L H :=
    missProd_le_prodPrimesDC hL hP_le_H hf1
  have hprim_le : prodPrimesDC 12 2 (L - 1) ≤ k := by
    rw [← primorial_eq_prodPrimesDC (L - 1) 12 hf2]
    exact le_trans (primorial_mono (by omega))
      (Nat.le_of_dvd hk0 (primorial_dvd_of_lt_r0 (by omega) hr0_dvd))
  have h1 : 8 * P ^ 3 * missProd k r0 P + 1 ≤ 8 * H ^ 3 * prodPrimesDC 12 L H + 1 := by gcongr
  exact le_trans (le_trans h1 hchk) hprim_le

lemma bound_521_2499 {k r0 P : ℕ} (hk0 : 0 < k) (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k)
    (hlo : 521 ≤ r0) (hhi : r0 ≤ 2499) (hP : 100 * P ≤ 130 * r0) :
    8 * P ^ 3 * missProd k r0 P + 1 ≤ k := by
  by_cases h1 : r0 ≤ 766
  · exact bucket_bound_big (L := 521) (U := 766) (H := 995) hk0 hr0_dvd hlo h1 hP
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · by_cases h2 : r0 ≤ 1145
    · exact bucket_bound_big (L := 767) (U := 1145) (H := 1488) hk0 hr0_dvd (by omega) h2 hP
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · by_cases h3 : r0 ≤ 1731
      · exact bucket_bound_big (L := 1146) (U := 1731) (H := 2250) hk0 hr0_dvd (by omega) h3 hP
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact bucket_bound_big (L := 1732) (U := 2499) (H := 3248) hk0 hr0_dvd (by omega) hhi hP
          (by decide) (by decide) (by decide) (by decide) (by decide)

lemma bound_ge_2500 {k r0 P : ℕ} (hk0 : 0 < k) (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k)
    (hr0 : 2500 ≤ r0) (hP : 5 * P ≤ 6 * r0) :
    8 * P ^ 3 * missProd k r0 P + 1 ≤ k := by
  have hB : missProd k r0 P ≤ r0 * Nat.choose (r0 + r0 / 5) (r0 / 5) :=
    missProd_le_r0_choose hP (by omega)
  have hP3 : 8 * P ^ 3 ≤ 14 * r0 ^ 3 := by
    have hle : (5 * P) ^ 3 ≤ (6 * r0) ^ 3 := Nat.pow_le_pow_left hP 3
    have hmul : 125 * (8 * P ^ 3) ≤ 125 * (14 * r0 ^ 3) := by
      calc 125 * (8 * P ^ 3) = 8 * (5 * P) ^ 3 := by ring
        _ ≤ 8 * (6 * r0) ^ 3 := Nat.mul_le_mul_left 8 hle
        _ = 1728 * r0 ^ 3 := by ring
        _ ≤ 1750 * r0 ^ 3 := Nat.mul_le_mul_right _ (by decide)
        _ = 125 * (14 * r0 ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  have hCpos : 1 ≤ Nat.choose (r0 + r0 / 5) (r0 / 5) := Nat.choose_pos (by omega)
  have h1 : 8 * P ^ 3 * missProd k r0 P + 1 ≤ 65 * r0 ^ 4 * Nat.choose (r0 + r0 / 5) (r0 / 5) := by
    have hprod : 8 * P ^ 3 * missProd k r0 P ≤ 14 * r0 ^ 4 * Nat.choose (r0 + r0 / 5) (r0 / 5) := by
      calc 8 * P ^ 3 * missProd k r0 P
          ≤ (14 * r0 ^ 3) * (r0 * Nat.choose (r0 + r0 / 5) (r0 / 5)) := Nat.mul_le_mul hP3 hB
        _ = 14 * r0 ^ 4 * Nat.choose (r0 + r0 / 5) (r0 / 5) := by ring
    have hpos4 : 1 ≤ r0 ^ 4 * Nat.choose (r0 + r0 / 5) (r0 / 5) :=
      Nat.mul_pos (Nat.one_le_pow 4 r0 (by omega)) hCpos
    linarith
  have hprim : primorial (r0 - 1) ≤ k := Nat.le_of_dvd hk0 (primorial_dvd_of_lt_r0 (by omega) hr0_dvd)
  exact le_trans (le_trans h1 (primorial_ge_bound_2500 hr0)) hprim

structure HasSqDivs (k : ℕ) : Prop where
  d25 : 25 ∣ k
  d49 : 49 ∣ k
  d121 : 121 ∣ k
  d169 : 169 ∣ k

lemma case10B_ge_521_core {k r0 : ℕ} (hk0 : 0 < k) (hsqk : HasSqDivs k)
    (hr0p : r0.Prime) (hr0_lo : 521 ≤ r0)
    (hr0_ndvd : ¬ (r0 ∣ k)) (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k)
    (hva : Nat.log 2 r0 ≤ k.factorization 2) : ¬ IsTerm k := by
  set a := Nat.log 2 r0
  have ha9 : 9 ≤ a := Nat.le_log_of_pow_le (by decide) (by omega)
  have h2a_le : 2 ^ a ≤ r0 := Nat.pow_log_le_self 2 (by omega)
  have hr0_lt_2a1 : r0 < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide) r0
  set X := 2 ^ (a - 6)
  have hX8 : 8 ≤ X := by
    calc (8 : ℕ) = 2 ^ 3 := by decide
      _ ≤ 2 ^ (a - 6) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2a_eq : 2 ^ a = 64 * X := by
    have : a = (a - 6) + 6 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have h2a1_eq : 2 ^ (a + 1) = 128 * X := by
    rw [pow_succ, h2a_eq]; ring
  have hX_lo : 64 * X < r0 := by
    refine lt_of_le_of_ne (by linarith) ?_
    intro heq
    have h2r0 : 2 ∣ r0 := by rw [← heq]; exact dvd_mul_of_dvd_left (by decide) X
    have : r0 = 2 := ((Nat.prime_dvd_prime_iff_eq (by decide) hr0p).mp h2r0).symm
    omega
  have hX_hi : r0 < 128 * X := by linarith
  have h2pow_k : ∀ b, b < a → 2 ^ (b + 1) ∣ k := fun b hb =>
    dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.ordProj_dvd k 2)
  -- Unified finish helper once we have a valid (d, P) with ratio bounds
  have hfinish : ∀ d P : ℕ,
      P = divSum d + 1 → FullPractical d → 4 ∣ d → d ∣ k →
      (∀ r, r.Prime → r ∣ d → r = 2 ∨ ¬ (r ^ 2 ∣ d)) →
      (∀ q, q.Prime → q ∣ d → q < r0) →
      (∀ r, r.Prime → r ∣ d → r ^ (d.factorization r + 1) ∣ k) →
      divSum (d / 2) + 1 < r0 → r0 ≤ P →
      d ≤ P →
      (r0 ≤ 2499 → 100 * P ≤ 130 * r0) →
      (2500 ≤ r0 → 5 * P ≤ 6 * r0) → ¬ IsTerm k := by
    intro d P hP hFP h4d hdk hsq hlt hhigh hgt hle hdP hsmall hbig
    have h16 : 16 * P ≤ divSum d * (r0 + 1) := by
      have hsig16 : 16 ≤ divSum d := by omega
      calc 16 * P = 16 * (divSum d + 1) := by rw [hP]
        _ = 16 * divSum d + 16 := by ring
        _ ≤ 16 * divSum d + divSum d := Nat.add_le_add_left hsig16 _
        _ = divSum d * 17 := by ring
        _ ≤ divSum d * (r0 + 1) := Nat.mul_le_mul_left _ (by omega)
    have hk_ge : 8 * (d * missProd k r0 P) * P ^ 2 + 1 ≤ k := by
      have hleP : 8 * (d * missProd k r0 P) * P ^ 2 + 1 ≤
          8 * P ^ 3 * missProd k r0 P + 1 := by
        have h1 : 8 * (d * missProd k r0 P) * P ^ 2 = 8 * d * P ^ 2 * missProd k r0 P := by ring
        have h2 : 8 * d * P ^ 2 ≤ 8 * P ^ 3 := by
          calc 8 * d * P ^ 2 ≤ 8 * P * P ^ 2 := by gcongr
            _ = 8 * P ^ 3 := by ring
        rw [h1]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) 1
      by_cases h2499 : r0 ≤ 2499
      · exact le_trans hleP (bound_521_2499 hk0 hr0_dvd hr0_lo h2499 (hsmall h2499))
      · exact le_trans hleP (bound_ge_2500 hk0 hr0_dvd (by omega) (hbig (by omega)))
    exact kill_by_d_B_step hP hFP h4d hdk hsq hlt hhigh hr0_dvd hgt hle
      ⟨r0, hr0p, le_refl r0, hle, hr0_ndvd⟩ h16 hk_ge
  have hX32 : 2500 ≤ r0 → 32 ≤ X := by
    intro h2500
    have ha11 : 11 ≤ a := Nat.le_log_of_pow_le (by decide) (by omega)
    calc (32 : ℕ) = 2 ^ 5 := by decide
      _ ≤ 2 ^ (a - 6) := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hc1 : r0 ≤ 72 * X - 71
  · have h2b1 : 2 ^ ((a - 7) + 1) = X := by congr 1; omega
    have h2b : 2 ^ (a - 7) * 2 = X := by rw [← pow_succ, h2b1]
    obtain ⟨hFP, h4d, hdk, hsig, hsig_half, hsq, hlt, hhigh⟩ :=
      two_pow_mul_five_mul_prime (r0 := r0) (b := a - 7) (p := 11) (by omega) (by decide)
        (by decide) (by decide) (by omega) (h2pow_k (a - 7) (by omega)) hsqk.d25 hsqk.d121
    have hsig' : divSum (2 ^ (a - 7) * (5 * 11)) = 72 * X - 72 := by rw [hsig, h2b1]; omega
    have hsig_h' : divSum (2 ^ (a - 7) * (5 * 11) / 2) + 1 ≤ 36 * X := by rw [hsig_half]; omega
    exact hfinish (2 ^ (a - 7) * (5 * 11)) (72 * X - 71)
      (by rw [hsig']; omega) hFP h4d hdk hsq hlt hhigh (by omega) hc1
      (by omega) (fun _ => by omega) (fun _ => by omega)
  · by_cases hc2 : r0 ≤ 84 * X - 83
    · have h2b1 : 2 ^ ((a - 7) + 1) = X := by congr 1; omega
      have h2b : 2 ^ (a - 7) * 2 = X := by rw [← pow_succ, h2b1]
      obtain ⟨hFP, h4d, hdk, hsig, hsig_half, hsq, hlt, hhigh⟩ :=
        two_pow_mul_five_mul_prime (r0 := r0) (b := a - 7) (p := 13) (by omega) (by decide)
          (by decide) (by decide) (by omega) (h2pow_k (a - 7) (by omega)) hsqk.d25 hsqk.d169
      have hsig' : divSum (2 ^ (a - 7) * (5 * 13)) = 84 * X - 84 := by rw [hsig, h2b1]; omega
      have hsig_h' : divSum (2 ^ (a - 7) * (5 * 13) / 2) + 1 ≤ 42 * X := by rw [hsig_half]; omega
      exact hfinish (2 ^ (a - 7) * (5 * 13)) (84 * X - 83)
        (by rw [hsig']; omega) hFP h4d hdk hsq hlt hhigh (by omega) hc2
        (by omega) (fun _ => by omega) (fun _ => by omega)
    · by_cases hc3 : r0 ≤ 96 * X - 5
      · have h2b1 : 2 ^ ((a - 3) + 1) = 16 * X := by
          have : (a - 3) + 1 = (a - 6) + 4 := by omega
          rw [this, pow_add]; ring
        have h2b : 2 ^ (a - 3) = 8 * X := by
          have : a - 3 = (a - 6) + 3 := by omega
          rw [this, pow_add]; ring
        obtain ⟨hFP, h4d, hdk, hsig, hsig_half, hsq, hlt, hhigh⟩ :=
          two_pow_mul_odd_prime (r0 := r0) (b := a - 3) (p := 5) (by omega) (by decide)
            (by decide) (by rw [h2b1]; omega) (by omega) (h2pow_k (a - 3) (by omega)) hsqk.d25
        have hsig' : divSum (2 ^ (a - 3) * 5) = 96 * X - 6 := by rw [hsig, h2b1]; omega
        have hsig_h' : divSum (2 ^ (a - 3) * 5 / 2) + 1 ≤ 48 * X := by rw [hsig_half, h2b]; omega
        exact hfinish (2 ^ (a - 3) * 5) (96 * X - 5)
          (by rw [hsig']; omega) hFP h4d hdk hsq hlt hhigh (by omega) hc3
          (by rw [h2b]; omega) (fun _ => by omega) (fun h2500 => by have := hX32 h2500; omega)
      · by_cases hc4 : r0 ≤ 112 * X - 13
        · have h2b1 : 2 ^ ((a - 4) + 1) = 8 * X := by
            have : (a - 4) + 1 = (a - 6) + 3 := by omega
            rw [this, pow_add]; ring
          have h2b : 2 ^ (a - 4) = 4 * X := by
            have : a - 4 = (a - 6) + 2 := by omega
            rw [this, pow_add]; ring
          obtain ⟨hFP, h4d, hdk, hsig, hsig_half, hsq, hlt, hhigh⟩ :=
            two_pow_mul_odd_prime (r0 := r0) (b := a - 4) (p := 13) (by omega) (by decide)
              (by decide) (by rw [h2b1]; omega) (by omega) (h2pow_k (a - 4) (by omega)) hsqk.d169
          have hsig' : divSum (2 ^ (a - 4) * 13) = 112 * X - 14 := by rw [hsig, h2b1]; omega
          have hsig_h' : divSum (2 ^ (a - 4) * 13 / 2) + 1 ≤ 56 * X := by rw [hsig_half, h2b]; omega
          exact hfinish (2 ^ (a - 4) * 13) (112 * X - 13)
            (by rw [hsig']; omega) hFP h4d hdk hsq hlt hhigh (by omega) hc4
            (by rw [h2b]; omega) (fun _ => by omega) (fun _ => by omega)
        · by_cases hc5 : r0 ≤ 128 * X - 7
          · have h2b1 : 2 ^ ((a - 3) + 1) = 16 * X := by
              have : (a - 3) + 1 = (a - 6) + 4 := by omega
              rw [this, pow_add]; ring
            have h2b : 2 ^ (a - 3) = 8 * X := by
              have : a - 3 = (a - 6) + 3 := by omega
              rw [this, pow_add]; ring
            obtain ⟨hFP, h4d, hdk, hsig, hsig_half, hsq, hlt, hhigh⟩ :=
              two_pow_mul_odd_prime (r0 := r0) (b := a - 3) (p := 7) (by omega) (by decide)
                (by decide) (by rw [h2b1]; omega) (by omega) (h2pow_k (a - 3) (by omega)) hsqk.d49
            have hsig' : divSum (2 ^ (a - 3) * 7) = 128 * X - 8 := by rw [hsig, h2b1]; omega
            have hsig_h' : divSum (2 ^ (a - 3) * 7 / 2) + 1 ≤ 64 * X := by rw [hsig_half, h2b]; omega
            exact hfinish (2 ^ (a - 3) * 7) (128 * X - 7)
              (by rw [hsig']; omega) hFP h4d hdk hsq hlt hhigh (by omega) hc5
              (by rw [h2b]; omega) (fun _ => by omega) (fun _ => by omega)
          · have h2b1 : 2 ^ ((a - 6) + 1) = 2 * X := by rw [pow_succ]; ring
            have h2b : 2 ^ (a - 6) = X := rfl
            obtain ⟨hFP, h4d, hdk, hsig, hsig_half, hsq, hlt, hhigh⟩ :=
              two_pow_mul_five_mul_prime (r0 := r0) (b := a - 6) (p := 11) (by omega) (by decide)
                (by decide) (by decide) (by omega) (h2pow_k (a - 6) (by omega)) hsqk.d25 hsqk.d121
            have hsig' : divSum (2 ^ (a - 6) * (5 * 11)) = 144 * X - 72 := by rw [hsig, h2b1]; omega
            have hsig_h' : divSum (2 ^ (a - 6) * (5 * 11) / 2) + 1 ≤ 72 * X := by rw [hsig_half, h2b]; omega
            exact hfinish (2 ^ (a - 6) * (5 * 11)) (144 * X - 71)
              (by rw [hsig']; omega) hFP h4d hdk hsq hlt hhigh (by omega) (by omega)
              (by rw [h2b]; omega) (fun _ => by omega) (fun _ => by omega)

lemma case10B_ge_521 {k r0 : ℕ} (hk0 : 0 < k) (h32k : 32 ∣ k)
    (hr0p : r0.Prime) (hr0_lo : 521 ≤ r0)
    (hr0_ndvd : ¬ (r0 ∣ k)) (hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k)
    (hva : Nat.log 2 r0 ≤ k.factorization 2) : ¬ IsTerm k := by
  by_cases h25k : 25 ∣ k
  · by_cases h49k : 49 ∣ k
    · by_cases h121k : 121 ∣ k
      · by_cases h169k : 169 ∣ k
        · exact case10B_ge_521_core hk0 ⟨h25k, h49k, h121k, h169k⟩ hr0p hr0_lo hr0_ndvd hr0_dvd hva
        · exact kill_no169 hk0 h32k hr0_lo hr0_dvd h169k
      · exact kill_no121 hk0 h32k hr0_lo hr0_dvd h121k
    · exact kill_no49 hk0 h32k (by linarith) hr0_dvd h49k
  · exact kill_no25 hk0 h32k (by linarith) hr0_dvd h25k

/-! ## Section 6: Final assembly -/

lemma lcm_dvd_of_eq {a b c k : ℕ} (h : Nat.lcm a b = c) (ha : a ∣ k) (hb : b ∣ k) : c ∣ k := by
  rw [← h]; exact Nat.lcm_dvd ha hb

lemma no_term_ge_250 {k : ℕ} (hk : 250 ≤ k) : ¬ IsTerm k := by
  have hk0 : 0 < k := by linarith
  by_cases h2k : 2 ∣ k
  · by_cases h4k : 4 ∣ k
    · by_cases h3k : 3 ∣ k
      · by_cases h8k : 8 ∣ k
        · by_cases h57 : 5 ∣ k ∧ 7 ∣ k
          · have h24k : 24 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 8 3 = 24) h8k h3k
            have h120k : 120 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 24 5 = 120) h24k h57.1
            have h840k : 840 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 120 7 = 840) h120k h57.2
            have hk840 : 840 ≤ k := Nat.le_of_dvd hk0 h840k
            by_cases h9k : 9 ∣ k
            · have h2520k : 2520 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 840 9 = 2520) h840k h9k
              have hk2520 : 2520 ≤ k := Nat.le_of_dvd hk0 h2520k
              by_cases h1113 : 11 ∣ k ∧ 13 ∣ k
              · have h27720k : 27720 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 2520 11 = 27720) h2520k h1113.1
                have h360k : 360360 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 27720 13 = 360360) h27720k h1113.2
                have hk360 : 360360 ≤ k := Nat.le_of_dvd hk0 h360k
                by_cases h16k : 16 ∣ k
                · have h720k : 720720 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 360360 16 = 720720) h360k h16k
                  have hk720 : 720720 ≤ k := Nat.le_of_dvd hk0 h720k
                  by_cases h17_29 : 17 ∣ k ∧ 19 ∣ k ∧ 23 ∣ k ∧ 29 ∣ k
                  · have h17k := h17_29.1
                    have h19k := h17_29.2.1
                    have h23k := h17_29.2.2.1
                    have h29k := h17_29.2.2.2
                    have hm1 : 12252240 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 720720 17 = 12252240) h720k h17k
                    have hm2 : 232792560 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 12252240 19 = 232792560) hm1 h19k
                    have hm3 : 5354228880 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 232792560 23 = 5354228880) hm2 h23k
                    have hD2 : 155272637520 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 5354228880 29 = 155272637520) hm3 h29k
                    have hkD2 : 155272637520 ≤ k := Nat.le_of_dvd hk0 hD2
                    by_cases h32k : 32 ∣ k
                    · have hD3 : 310545275040 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 155272637520 32 = 310545275040) hD2 h32k
                      have hkD3 : 310545275040 ≤ k := Nat.le_of_dvd hk0 hD3
                      by_cases h31k : 31 ∣ k
                      · have hD4 : 9626903526240 ∣ k := lcm_dvd_of_eq (by decide : Nat.lcm 310545275040 31 = 9626903526240) hD3 h31k
                        have hkD4 : 9626903526240 ≤ k := Nat.le_of_dvd hk0 hD4
                        by_cases h37k : 37 ∣ k
                        · have hD5 : 356195430470880 ∣ k :=
                            lcm_dvd_of_eq (by decide : Nat.lcm 9626903526240 37 = 356195430470880) hD4 h37k
                          have hkD5 : 356195430470880 ≤ k := Nat.le_of_dvd hk0 hD5
                          -- Extract smallest prime r0 not dividing k
                          have hex : ∃ p, p.Prime ∧ ¬ (p ∣ k) := by
                            obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (k + 1)
                            exact ⟨p, hpp, fun hd => by have := Nat.le_of_dvd hk0 hd; linarith⟩
                          classical
                          set r0 := Nat.find hex
                          have hr0_spec : r0.Prime ∧ ¬ (r0 ∣ k) := Nat.find_spec hex
                          have hr0p : r0.Prime := hr0_spec.1
                          have hr0_ndvd : ¬ (r0 ∣ k) := hr0_spec.2
                          have hr0_dvd : ∀ q, q.Prime → q < r0 → q ∣ k := by
                            intro q hq hqlt
                            by_contra hnd
                            exact Nat.find_min hex hqlt ⟨hq, hnd⟩
                          have hr0_ge41 : 41 ≤ r0 := by
                            by_contra hlt
                            have hle40 : r0 ≤ 40 := by linarith
                            by_cases hle37 : r0 ≤ 37
                            · have h1 := forall_prime_range_dvd 2 37 356195430470880 (by decide) r0 hr0p hr0p.two_le hle37
                              exact hr0_ndvd (dvd_trans h1 hD5)
                            · have hgt37 : 38 ≤ r0 := Nat.succ_le_of_lt (lt_of_not_ge hle37)
                              rcases eq_or_lt_of_le hgt37 with h38 | h1
                              · exact absurd (h38 ▸ hr0p) (by decide)
                              · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h39 | h2
                                · exact absurd (h39 ▸ hr0p) (by decide)
                                · have h40 : 40 = r0 := le_antisymm (Nat.succ_le_of_lt h2) hle40
                                  exact absurd (h40 ▸ hr0p) (by decide)
                          have hv5 : 5 ≤ k.factorization 2 :=
                            ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hk0.ne').mp h32k
                          by_cases hva : k.factorization 2 < Nat.log 2 r0
                          · exact case10A_v_lt_a hk0 hr0_ge41 hr0_dvd hv5 hva
                          · have hva_ge : Nat.log 2 r0 ≤ k.factorization 2 := not_lt.mp hva
                            by_cases h59 : r0 ≤ 59
                            · exact case10B_41_59 hD5 hkD5 hr0p hr0_ge41 h59 hr0_ndvd hr0_dvd
                            · have hr0_ge61 : 61 ≤ r0 := by
                                have h60 : 60 ≤ r0 := Nat.succ_le_of_lt (lt_of_not_ge h59)
                                exact lt_of_le_of_ne h60 (fun heq => absurd (heq ▸ hr0p) (by decide))
                              by_cases h520 : r0 ≤ 520
                              · exact case10B_61_520 hk0 h32k hr0p hr0_ge61 h520 hr0_ndvd hr0_dvd hva_ge
                              · exact case10B_ge_521 hk0 h32k hr0p (Nat.succ_le_of_lt (lt_of_not_ge h520))
                                  hr0_ndvd hr0_dvd hva_ge
                        · exact case9c_no37 hkD4 hD4 h37k
                      · exact case9b_no31 hkD3 hD3 h31k
                    · exact case9a_v2_4 hkD2 hD2 h32k
                  · have hmiss : ¬ (17 ∣ k) ∨ ¬ (19 ∣ k) ∨ ¬ (23 ∣ k) ∨ ¬ (29 ∣ k) := by tauto
                    exact case8b_no17_29 hk720 h720k hmiss
                · exact case8a_v2_3 hk360 h360k h16k
              · have hmiss : ¬ (11 ∣ k) ∨ ¬ (13 ∣ k) := by tauto
                exact case7b_no1113 hk2520 h2520k hmiss
            · exact case7a_v3_1 hk840 h840k h9k
          · have hmiss : ¬ (5 ∣ k) ∨ ¬ (7 ∣ k) := by tauto
            exact case6_no57 hk h8k h3k hmiss
        · exact case5_v2_2 hk h4k h8k h3k
      · exact case4_mod12 hk h4k h3k
    · by_cases h3k : 3 ∣ k
      · exact case3_mod12 hk h2k h4k h3k
      · exact case2_mod12 hk h2k h4k h3k
  · exact case1_odd hk h2k

end A374057Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a374057.main := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hk
    by_cases hlt : k < 250
    · have hmem := (A374057Proof.isTerm_lt_250 k hlt).mp hk
      simpa [A374057Proof.smallTerms] using hmem
    · exact absurd hk (A374057Proof.no_term_ge_250 (not_lt.mp hlt))
  · intro hk
    have hlt : k < 250 := by
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (A374057Proof.isTerm_lt_250 k hlt).mpr ?_
    simpa [A374057Proof.smallTerms] using hk
