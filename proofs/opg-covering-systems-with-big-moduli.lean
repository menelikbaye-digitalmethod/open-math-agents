import OMAStatements.S_opg_covering_systems_with_big_moduli
import Mathlib

/-!
Disproof: no distinct covering system has all moduli at least M, for a suitable M (Hough 2015).
The proof formalises the distortion method of Balister, Bollobas, Morris, Sahasrabudhe and Tiba
(Inventiones 2022) in a crude form, with the non-explicit constant coming from a tail of a
convergent series.

Part 1 (key): for Q = lcm of the moduli, induction on the number of prime factors of Q, peeling
the largest prime p. A probability weight mu on residues mod Q is built from the weight for Q/p^k:
on each fibre over y mod Q/p^k the weight is spread uniformly, except that when the fraction alpha
of the fibre covered by moduli divisible by p is below 1/2, the covered points get weight zero and
the others are scaled by 1/(1-alpha) at most 2. Then the weight of every residue class mod m is at
most 2^omega(m)/m, and the covered set has weight at most 2 T(D), where
T(D) = sum over pairs (d,e) of 2^omega(lcm)/(P(lcm) lcm), P the largest prime factor.

Part 2 (small): T(D) < 1/2 when all moduli are large, because the series over L of
tau(L)^2 2^omega(L) / (P(L) L) converges: grouping by p = P(L) gives at most 8 E(p+1)/p^2 with
E an Euler product over primes below p+1, and E(n) is at most A sqrt(n) by Chebyshev's bound
on the prime counting function.
-/

open Finset

namespace CovSys

noncomputable def bigP (L : ℕ) : ℕ := L.primeFactors.sup id

noncomputable def G (L : ℕ) : ℝ := (2:ℝ) ^ L.primeFactors.card / ((bigP L : ℝ) * L)

noncomputable def T (D : Finset ℕ) : ℝ := ∑ d ∈ D, ∑ e ∈ D, G (Nat.lcm d e)

abbrev Cov (D : Finset ℕ) (a : ℕ → ℤ) (x : ℕ) : Prop := ∃ d ∈ D, (x:ℤ) ≡ a d [ZMOD d]

def Good (Q : ℕ) (D : Finset ℕ) (a : ℕ → ℤ) (μ : ℕ → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x ∈ range Q, μ x = 1) ∧
  (∑ x ∈ (range Q).filter (Cov D a), μ x ≤ 2 * T D) ∧
  (∀ (m : ℕ) (b : ℤ), m ∣ Q →
    ∑ x ∈ (range Q).filter (fun x : ℕ => (x:ℤ) ≡ b [ZMOD m]), μ x ≤ (2:ℝ) ^ m.primeFactors.card / m)

lemma G_nonneg (L : ℕ) : 0 ≤ G L := by
  unfold G; positivity

lemma decomp (Q' P : ℕ) (F : ℕ → ℝ) :
    ∑ x ∈ range (Q' * P), F x = ∑ y ∈ range Q', ∑ t ∈ range P, F (y + Q' * t) := by
  induction P with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_range_succ, Nat.add_comm (Q' * n) y]

lemma shift_modEq (y t Q' d : ℕ) (hd : d ∣ Q') (b : ℤ) :
    (((y + Q' * t : ℕ) : ℤ) ≡ b [ZMOD d]) ↔ ((y : ℤ) ≡ b [ZMOD d]) := by
  have h : ((y + Q' * t : ℕ) : ℤ) ≡ y [ZMOD d] := by
    rw [Int.modEq_iff_dvd]
    have : (d:ℤ) ∣ (Q':ℤ) := Int.natCast_dvd_natCast.mpr hd
    have h2 : (y:ℤ) - ((y + Q' * t : ℕ) : ℤ) = -((Q':ℤ) * t) := by push_cast; ring
    rw [h2]
    exact (this.mul_right _).neg_right
  constructor
  · intro h'; exact h.symm.trans h'
  · intro h'; exact h.trans h'

lemma modEq_lcm (y y0 : ℤ) (g h : ℕ) (h1 : y ≡ y0 [ZMOD g]) (h2 : y ≡ y0 [ZMOD h]) :
    y ≡ y0 [ZMOD (Nat.lcm g h : ℕ)] := by
  rw [Int.modEq_iff_dvd] at *
  rw [Int.natCast_dvd] at *
  exact Nat.lcm_dvd h1 h2

lemma count_le (Q' P d : ℕ) (hP : 0 < P) (hcop : Nat.Coprime Q' P) (y : ℕ) (b : ℤ) :
    (((range P).filter (fun t => ((y + Q' * t : ℕ) : ℤ) ≡ b [ZMOD d])).card : ℝ) / P ≤
      (if (y : ℤ) ≡ b [ZMOD (Nat.gcd d Q' : ℕ)] then (1:ℝ) else 0) / (Nat.gcd d P : ℝ) := by
  have hrP : Nat.gcd d P ∣ P := Nat.gcd_dvd_right d P
  have hr0 : 0 < Nat.gcd d P := Nat.gcd_pos_of_pos_right d hP
  have hrQ' : Nat.Coprime (Nat.gcd d P) Q' := Nat.Coprime.coprime_dvd_left hrP hcop.symm
  have hrd : Nat.gcd d P ∣ d := Nat.gcd_dvd_left d P
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  split_ifs with hy
  · have hcard : ((range P).filter (fun t => ((y + Q' * t : ℕ) : ℤ) ≡ b [ZMOD d])).card
        ≤ P / Nat.gcd d P := by
      have := Finset.card_le_card_of_injOn (fun t => t / Nat.gcd d P)
        (s := (range P).filter (fun t => ((y + Q' * t : ℕ) : ℤ) ≡ b [ZMOD d]))
        (t := range (P / Nat.gcd d P)) ?_ ?_
      · simpa using this
      · intro t ht
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at ht ⊢
        exact Nat.div_lt_div_of_lt_of_dvd hrP ht.1
      · intro t1 ht1 t2 ht2 heq
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ht1 ht2
        simp only at heq
        have h12 := (ht1.2.trans ht2.2.symm).dvd
        have h3 : ((y + Q' * t2 : ℕ) : ℤ) - ((y + Q' * t1 : ℕ) : ℤ) = (Q':ℤ) * ((t2:ℤ) - t1) := by
          push_cast; ring
        rw [h3] at h12
        have h4 : ((Nat.gcd d P : ℕ) : ℤ) ∣ (Q':ℤ) * ((t2:ℤ) - t1) :=
          (Int.natCast_dvd_natCast.mpr hrd).trans h12
        have h5 : ((Nat.gcd d P : ℕ) : ℤ) ∣ ((t2:ℤ) - t1) := by
          apply Int.dvd_of_dvd_mul_right_of_gcd_one h4
          rw [Int.gcd_natCast_natCast]; exact hrQ'
        have h6 : t1 ≡ t2 [MOD Nat.gcd d P] := (Nat.modEq_iff_dvd).mpr h5
        unfold Nat.ModEq at h6
        rw [← Nat.div_add_mod t1 (Nat.gcd d P), ← Nat.div_add_mod t2 (Nat.gcd d P), heq, h6]
    have hc : (((range P).filter (fun t => ((y + Q' * t : ℕ) : ℤ) ≡ b [ZMOD d])).card : ℝ)
        ≤ (P : ℝ) / (Nat.gcd d P : ℝ) := by
      rw [← Nat.cast_div hrP (by exact_mod_cast hr0.ne')]
      exact_mod_cast hcard
    rw [div_le_div_iff₀ hPr (by exact_mod_cast hr0)]
    calc _ ≤ (P : ℝ) / (Nat.gcd d P : ℝ) * (Nat.gcd d P : ℝ) := by gcongr
      _ = 1 * P := by field_simp
  · have hempty : (range P).filter (fun t => ((y + Q' * t : ℕ) : ℤ) ≡ b [ZMOD d]) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      rw [mem_filter] at ht
      apply hy
      have hg : (Nat.gcd d Q') ∣ Q' := Nat.gcd_dvd_right d Q'
      rw [← shift_modEq y t Q' _ hg b]
      exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d Q')) ht.2
    rw [hempty]; simp

lemma fiber (P : ℕ) (hP : 0 < P) (B : ℕ → Prop) [DecidablePred B] (α : ℝ)
    (hα : α = (((range P).filter B).card : ℝ) / P) :
    (∑ t ∈ range P, (if α < 1/2 then (if B t then (0:ℝ) else 1 / (1 - α)) else 1)) = P ∧
    (∑ t ∈ range P, (if B t then (if α < 1/2 then (if B t then (0:ℝ) else 1 / (1 - α)) else 1)
      else 0)) = (if α < 1/2 then 0 else α * P) := by
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  have hcard : (((range P).filter B).card : ℝ) = α * P := by rw [hα]; field_simp
  constructor
  · split_ifs with h
    · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have h2 := Finset.card_filter_add_card_filter_not (s := range P) B
      rw [card_range] at h2
      have h3 : (((range P).filter (fun t => ¬ B t)).card : ℝ) = P - α * P := by
        rw [← hcard]
        have := congrArg (Nat.cast (R := ℝ)) h2
        push_cast at this
        linarith
      rw [h3]
      have : 1 - α ≠ 0 := by intro h'; linarith
      field_simp
    · simp
  · split_ifs with h
    · apply Finset.sum_eq_zero; intro t _; split_ifs <;> rfl
    · rw [Finset.sum_boole]; exact hcard



noncomputable def alpha (Q' P : ℕ) (D₂ : Finset ℕ) (a : ℕ → ℤ) (y : ℕ) : ℝ :=
  (((range P).filter (fun t => Cov D₂ a (y + Q' * t))).card : ℝ) / P

noncomputable def fw (Q' P : ℕ) (D₂ : Finset ℕ) (a : ℕ → ℤ) (y x : ℕ) : ℝ :=
  if alpha Q' P D₂ a y < 1/2 then (if Cov D₂ a x then 0 else 1 / (1 - alpha Q' P D₂ a y)) else 1

noncomputable def mu (Q' P : ℕ) (D₂ : Finset ℕ) (a : ℕ → ℤ) (μ' : ℕ → ℝ) (x : ℕ) : ℝ :=
  μ' (x % Q') / P * fw Q' P D₂ a (x % Q') x

lemma alpha_nonneg (Q' P : ℕ) (D₂ : Finset ℕ) (a : ℕ → ℤ) (y : ℕ) : 0 ≤ alpha Q' P D₂ a y := by
  unfold alpha; positivity

lemma fw_nonneg (Q' P : ℕ) (D₂ : Finset ℕ) (a : ℕ → ℤ) (y x : ℕ) : 0 ≤ fw Q' P D₂ a y x := by
  unfold fw
  split_ifs with h1 h2
  · exact le_refl _
  · apply div_nonneg zero_le_one; linarith
  · exact zero_le_one

lemma fw_le_two (Q' P : ℕ) (D₂ : Finset ℕ) (a : ℕ → ℤ) (y x : ℕ) : fw Q' P D₂ a y x ≤ 2 := by
  unfold fw
  split_ifs with h1 h2
  · norm_num
  · rw [div_le_iff₀ (by linarith)]; linarith [alpha_nonneg Q' P D₂ a y]
  · norm_num

lemma fib1 (Q' P : ℕ) (hP : 0 < P) (D₂ : Finset ℕ) (a : ℕ → ℤ) (y : ℕ) :
    ∑ t ∈ range P, fw Q' P D₂ a y (y + Q' * t) = P := by
  unfold fw
  exact (fiber P hP (fun t => Cov D₂ a (y + Q' * t)) (alpha Q' P D₂ a y) rfl).1

lemma fib2 (Q' P : ℕ) (hP : 0 < P) (D₂ : Finset ℕ) (a : ℕ → ℤ) (y : ℕ) :
    ∑ t ∈ range P, (if Cov D₂ a (y + Q' * t) then fw Q' P D₂ a y (y + Q' * t) else 0) =
      (if alpha Q' P D₂ a y < 1/2 then 0 else alpha Q' P D₂ a y * P) := by
  unfold fw
  exact (fiber P hP (fun t => Cov D₂ a (y + Q' * t)) (alpha Q' P D₂ a y) rfl).2

lemma inter_bound (Q' : ℕ) (μ' : ℕ → ℝ) (h0 : ∀ x, 0 ≤ μ' x)
    (hC : ∀ (m : ℕ) (b : ℤ), m ∣ Q' →
      ∑ x ∈ (range Q').filter (fun x : ℕ => (x:ℤ) ≡ b [ZMOD m]), μ' x ≤ (2:ℝ) ^ m.primeFactors.card / m)
    (g1 g2 : ℕ) (hg1 : g1 ∣ Q') (hg2 : g2 ∣ Q') (b1 b2 : ℤ) :
    ∑ y ∈ range Q', μ' y * ((if (y:ℤ) ≡ b1 [ZMOD (g1:ℕ)] then (1:ℝ) else 0) *
      (if (y:ℤ) ≡ b2 [ZMOD (g2:ℕ)] then (1:ℝ) else 0))
      ≤ (2:ℝ) ^ (Nat.lcm g1 g2).primeFactors.card / (Nat.lcm g1 g2 : ℝ) := by
  by_cases h : ∃ y0 ∈ range Q', (y0:ℤ) ≡ b1 [ZMOD g1] ∧ (y0:ℤ) ≡ b2 [ZMOD g2]
  · obtain ⟨y0, _, h1, h2⟩ := h
    have := hC (Nat.lcm g1 g2) y0 (Nat.lcm_dvd hg1 hg2)
    refine le_trans ?_ this
    rw [Finset.sum_filter]
    apply sum_le_sum
    intro y _
    have hnn : 0 ≤ (if (y:ℤ) ≡ (y0:ℤ) [ZMOD ((Nat.lcm g1 g2 : ℕ) : ℤ)] then μ' y else 0) := by
      split_ifs
      · exact h0 y
      · exact le_refl _
    by_cases ha : (y:ℤ) ≡ b1 [ZMOD g1]
    · by_cases hb : (y:ℤ) ≡ b2 [ZMOD g2]
      · have hc : (y:ℤ) ≡ (y0:ℤ) [ZMOD ((Nat.lcm g1 g2 : ℕ) : ℤ)] :=
          modEq_lcm _ _ _ _ (ha.trans h1.symm) (hb.trans h2.symm)
        rw [if_pos ha, if_pos hb, if_pos hc]; ring_nf; exact le_refl _
      · rw [if_neg hb]; simpa using hnn
    · rw [if_neg ha]; simpa using hnn
  · push_neg at h
    calc _ = (0:ℝ) := by
          apply sum_eq_zero; intro y hy
          by_cases ha : (y:ℤ) ≡ b1 [ZMOD g1]
          · rw [if_neg (h y hy ha)]; simp
          · rw [if_neg ha]; simp
      _ ≤ _ := by positivity

lemma pair_le (Q' P p d e : ℕ) (hp : p.Prime) (hpP : p ∣ P) (hQP : 0 < Q' * P)
    (hmax : ∀ q ∈ (Q' * P).primeFactors, q ≤ p)
    (hd : d ∣ Q' * P) (he : e ∣ Q' * P) (hpd : p ∣ d) (hpe : p ∣ e)
    (hdgr : d = Nat.gcd d Q' * Nat.gcd d P) (hegr : e = Nat.gcd e Q' * Nat.gcd e P) :
    (2:ℝ) ^ (Nat.lcm (Nat.gcd d Q') (Nat.gcd e Q')).primeFactors.card
      / (Nat.lcm (Nat.gcd d Q') (Nat.gcd e Q') : ℝ)
      / ((Nat.gcd d P : ℝ) * (Nat.gcd e P : ℝ)) ≤ G (Nat.lcm d e) := by
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  have he0 : e ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at he; omega
  have hL0 : Nat.lcm d e ≠ 0 := Nat.lcm_ne_zero hd0 he0
  have hprd : p ∣ Nat.gcd d P := Nat.dvd_gcd hpd hpP
  have hpre : p ∣ Nat.gcd e P := Nat.dvd_gcd hpe hpP
  have hgd0 : 0 < Nat.gcd d Q' := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd0)
  have hge0 : 0 < Nat.gcd e Q' := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero he0)
  have hrd0 : 0 < Nat.gcd d P := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd0)
  have hre0 : 0 < Nat.gcd e P := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero he0)
  obtain ⟨se, hse⟩ := hpre
  have hse0 : 0 < se := by
    rcases Nat.eq_zero_or_pos se with h | h
    · rw [h, mul_zero] at hse; omega
    · exact h
  have hℓ0 : 0 < Nat.lcm (Nat.gcd d Q') (Nat.gcd e Q') := Nat.lcm_pos hgd0 hge0
  have hℓL : Nat.lcm (Nat.gcd d Q') (Nat.gcd e Q') ∣ Nat.lcm d e :=
    Nat.lcm_dvd ((Nat.gcd_dvd_left d Q').trans (Nat.dvd_lcm_left d e))
      ((Nat.gcd_dvd_left e Q').trans (Nat.dvd_lcm_right d e))
  have hω : (Nat.lcm (Nat.gcd d Q') (Nat.gcd e Q')).primeFactors.card ≤ (Nat.lcm d e).primeFactors.card :=
    Finset.card_le_card (Nat.primeFactors_mono hℓL hL0)
  have hLK : Nat.lcm d e ∣ Nat.lcm (Nat.gcd d Q') (Nat.gcd e Q') * Nat.gcd d P * se := by
    apply Nat.lcm_dvd
    · conv_lhs => rw [hdgr]
      exact Dvd.dvd.mul_right (Nat.mul_dvd_mul_right (Nat.dvd_lcm_left _ _) _) se
    · conv_lhs => rw [hegr, hse]
      rw [mul_assoc]
      exact Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.mul_dvd_mul_right hprd se)
  have hLle := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hℓ0 hrd0) hse0) hLK
  have hpL : p * Nat.lcm d e ≤ Nat.lcm (Nat.gcd d Q') (Nat.gcd e Q') * (Nat.gcd d P * Nat.gcd e P) := by
    rw [hse]
    calc p * Nat.lcm d e ≤ p * (Nat.lcm (Nat.gcd d Q') (Nat.gcd e Q') * Nat.gcd d P * se) :=
          Nat.mul_le_mul_left p hLle
      _ = _ := by ring
  have hbig : bigP (Nat.lcm d e) = p := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q hq
      exact hmax q (Nat.primeFactors_mono (Nat.lcm_dvd hd he) hQP.ne' hq)
    · have : p ∈ (Nat.lcm d e).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.dvd_lcm_left d e), hL0⟩
      exact Finset.le_sup (f := id) this
  unfold G
  rw [hbig, div_div]
  apply div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hω)
    (mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast Nat.pos_of_ne_zero hL0))
  exact_mod_cast hpL

lemma T_split (D : Finset ℕ) (p : ℕ) :
    T (D.filter (fun d => ¬ p ∣ d)) +
      ∑ d ∈ D.filter (fun d => p ∣ d), ∑ e ∈ D.filter (fun d => p ∣ d), G (Nat.lcm d e) ≤ T D := by
  unfold T
  rw [← Finset.sum_filter_add_sum_filter_not D (fun d => p ∣ d)]
  have h1 : ∀ d, ∑ e ∈ D, G (Nat.lcm d e) = ∑ e ∈ D.filter (fun d => p ∣ d), G (Nat.lcm d e) +
      ∑ e ∈ D.filter (fun d => ¬ p ∣ d), G (Nat.lcm d e) :=
    fun d => (Finset.sum_filter_add_sum_filter_not D _ _).symm
  simp_rw [h1]
  rw [sum_add_distrib, sum_add_distrib]
  have h2 : 0 ≤ ∑ x ∈ D.filter (fun d => p ∣ d), ∑ e ∈ D.filter (fun d => ¬ p ∣ d), G (Nat.lcm x e) :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => G_nonneg _))
  have h3 : 0 ≤ ∑ x ∈ D.filter (fun d => ¬ p ∣ d), ∑ e ∈ D.filter (fun d => p ∣ d), G (Nat.lcm x e) :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => G_nonneg _))
  linarith


theorem step (Q' P p : ℕ) (hQ' : 0 < Q') (hP : 0 < P) (hp : p.Prime) (hpP : p ∣ P)
    (hcop : Nat.Coprime Q' P) (hpQ' : ¬ p ∣ Q') (hPp : ∀ d, ¬ p ∣ d → Nat.Coprime d P)
    (hmax : ∀ q ∈ (Q' * P).primeFactors, q ≤ p)
    (IH : ∀ (D : Finset ℕ) (a : ℕ → ℤ), (∀ d ∈ D, d ∣ Q' ∧ 2 ≤ d) → ∃ μ : ℕ → ℝ, Good Q' D a μ)
    (D : Finset ℕ) (a : ℕ → ℤ) (hD : ∀ d ∈ D, d ∣ Q' * P ∧ 2 ≤ d) : ∃ μ, Good (Q' * P) D a μ := by
  have hD₁Q : ∀ d ∈ D.filter (fun d => ¬ p ∣ d), d ∣ Q' ∧ 2 ≤ d := by
    intro d hd
    rw [mem_filter] at hd
    obtain ⟨h1, h2⟩ := hD d hd.1
    exact ⟨(hPp d hd.2).dvd_of_dvd_mul_right h1, h2⟩
  obtain ⟨μ', hμ'0, hμ'1, hμ'B, hμ'C⟩ := IH _ a hD₁Q
  set D₁ := D.filter (fun d => ¬ p ∣ d) with hD₁
  set D₂ := D.filter (fun d => p ∣ d) with hD₂
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  have hQP : 0 < Q' * P := Nat.mul_pos hQ' hP
  have hmod : ∀ y ∈ range Q', ∀ t, (y + Q' * t) % Q' = y := by
    intro y hy t
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hy)]
  have hmu : ∀ y ∈ range Q', ∀ t, mu Q' P D₂ a μ' (y + Q' * t) =
      μ' y / P * fw Q' P D₂ a y (y + Q' * t) := by
    intro y hy t; unfold mu; rw [hmod y hy t]
  have hmu0 : ∀ x, 0 ≤ mu Q' P D₂ a μ' x := by
    intro x; unfold mu
    exact mul_nonneg (div_nonneg (hμ'0 _) hPr.le) (fw_nonneg _ _ _ _ _ _)
  have hlift : ∀ (R : ℕ → Prop) [DecidablePred R], (∀ y t, R (y + Q' * t) ↔ R y) →
      ∑ x ∈ range (Q' * P), (if R x then mu Q' P D₂ a μ' x else 0) =
        ∑ y ∈ range Q', (if R y then μ' y else 0) := by
    intro R _ hR
    rw [decomp]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases h : R y
    · have h' : ∀ t, R (y + Q' * t) := fun t => (hR y t).mpr h
      simp only [h', if_true, h]
      rw [Finset.sum_congr rfl (fun t _ => hmu y hy t), ← Finset.mul_sum, fib1 Q' P hP D₂ a y]
      field_simp
    · have h' : ∀ t, ¬ R (y + Q' * t) := fun t ht => h ((hR y t).mp ht)
      simp [h', h]
  have hgr : ∀ d, d ∣ Q' * P → d = Nat.gcd d Q' * Nat.gcd d P := by
    intro d hd
    have := Nat.Coprime.gcd_mul d hcop
    rwa [Nat.gcd_eq_left hd] at this
  refine ⟨mu Q' P D₂ a μ', hmu0, ?_, ?_, ?_⟩
  · -- total mass
    have := hlift (fun _ => True) (fun _ _ => Iff.rfl)
    simp only [if_true] at this
    rw [this, hμ'1]
  · -- covered mass
    rw [Finset.sum_filter]
    have hsplit : ∀ x, (if Cov D a x then mu Q' P D₂ a μ' x else 0) ≤
        (if Cov D₁ a x then mu Q' P D₂ a μ' x else 0) + (if Cov D₂ a x then mu Q' P D₂ a μ' x else 0) := by
      intro x
      have h0 : 0 ≤ mu Q' P D₂ a μ' x := hmu0 x
      by_cases h : Cov D a x
      · obtain ⟨d, hd, hdx⟩ := h
        by_cases hpd : p ∣ d
        · have h2 : Cov D₂ a x := ⟨d, mem_filter.mpr ⟨hd, hpd⟩, hdx⟩
          rw [if_pos ⟨d, hd, hdx⟩, if_pos h2]; split_ifs <;> linarith
        · have h1 : Cov D₁ a x := ⟨d, mem_filter.mpr ⟨hd, hpd⟩, hdx⟩
          rw [if_pos ⟨d, hd, hdx⟩, if_pos h1]; split_ifs <;> linarith
      · rw [if_neg h]; split_ifs <;> linarith
    have hA : ∑ x ∈ range (Q' * P), (if Cov D₁ a x then mu Q' P D₂ a μ' x else 0) ≤ 2 * T D₁ := by
      rw [hlift (Cov D₁ a)]
      · rw [← Finset.sum_filter]; exact hμ'B
      · intro y t
        constructor
        · rintro ⟨d, hd, h⟩
          exact ⟨d, hd, (shift_modEq y t Q' d (hD₁Q d hd).1 _).mp h⟩
        · rintro ⟨d, hd, h⟩
          exact ⟨d, hd, (shift_modEq y t Q' d (hD₁Q d hd).1 _).mpr h⟩
    have hα : ∀ y, alpha Q' P D₂ a y ≤ ∑ d ∈ D₂,
        (if (y : ℤ) ≡ a d [ZMOD (Nat.gcd d Q' : ℕ)] then (1:ℝ) else 0) / (Nat.gcd d P : ℝ) := by
      intro y
      have h1 : ((range P).filter (fun t => Cov D₂ a (y + Q' * t))) ⊆ D₂.biUnion
          (fun d => (range P).filter (fun t => ((y + Q' * t : ℕ) : ℤ) ≡ a d [ZMOD d])) := by
        intro t ht
        simp only [mem_filter, mem_biUnion] at ht ⊢
        obtain ⟨htP, d, hd, hmd⟩ := ht
        exact ⟨d, hd, htP, hmd⟩
      have h2 := (card_le_card h1).trans card_biUnion_le
      unfold alpha
      calc (((range P).filter (fun t => Cov D₂ a (y + Q' * t))).card : ℝ) / P
          ≤ (∑ d ∈ D₂, (((range P).filter
              (fun t => ((y + Q' * t : ℕ) : ℤ) ≡ a d [ZMOD d])).card : ℝ)) / P := by
            gcongr; exact_mod_cast h2
        _ = ∑ d ∈ D₂, (((range P).filter
              (fun t => ((y + Q' * t : ℕ) : ℤ) ≡ a d [ZMOD d])).card : ℝ) / P := by
            rw [Finset.sum_div]
        _ ≤ _ := by
            apply Finset.sum_le_sum; intro d _
            exact count_le Q' P d hP hcop y (a d)
    have hB : ∑ x ∈ range (Q' * P), (if Cov D₂ a x then mu Q' P D₂ a μ' x else 0) ≤
        2 * ∑ d ∈ D₂, ∑ e ∈ D₂, G (Nat.lcm d e) := by
      rw [decomp]
      calc ∑ y ∈ range Q', ∑ t ∈ range P,
            (if Cov D₂ a (y + Q' * t) then mu Q' P D₂ a μ' (y + Q' * t) else 0)
          = ∑ y ∈ range Q', μ' y / P *
              (if alpha Q' P D₂ a y < 1/2 then 0 else alpha Q' P D₂ a y * P) := by
            apply sum_congr rfl; intro y hy
            rw [← fib2 Q' P hP D₂ a y, mul_sum]
            apply sum_congr rfl; intro t _
            rw [hmu y hy t]; split_ifs <;> simp
        _ ≤ ∑ y ∈ range Q', μ' y * (2 * (∑ d ∈ D₂,
              (if (y : ℤ) ≡ a d [ZMOD (Nat.gcd d Q' : ℕ)] then (1:ℝ) else 0) / (Nat.gcd d P : ℝ)) ^ 2) := by
            apply sum_le_sum; intro y _
            have h0 := hμ'0 y
            have hα0 : 0 ≤ alpha Q' P D₂ a y := alpha_nonneg _ _ _ _ _
            have hαy := hα y
            split_ifs with h
            · simp only [mul_zero]; positivity
            · have e1 : μ' y / P * (alpha Q' P D₂ a y * P) = μ' y * alpha Q' P D₂ a y := by
                field_simp
              rw [e1]
              apply mul_le_mul_of_nonneg_left _ h0
              push_neg at h
              nlinarith
        _ = ∑ y ∈ range Q', ∑ d ∈ D₂, ∑ e ∈ D₂, 2 * (μ' y *
              ((if (y : ℤ) ≡ a d [ZMOD (Nat.gcd d Q' : ℕ)] then (1:ℝ) else 0) / (Nat.gcd d P : ℝ) *
               ((if (y : ℤ) ≡ a e [ZMOD (Nat.gcd e Q' : ℕ)] then (1:ℝ) else 0) / (Nat.gcd e P : ℝ)))) := by
            apply sum_congr rfl; intro y _
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
            apply sum_congr rfl; intro d _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply sum_congr rfl; intro e _
            ring
        _ = ∑ d ∈ D₂, ∑ e ∈ D₂, ∑ y ∈ range Q', 2 * (μ' y *
              ((if (y : ℤ) ≡ a d [ZMOD (Nat.gcd d Q' : ℕ)] then (1:ℝ) else 0) / (Nat.gcd d P : ℝ) *
               ((if (y : ℤ) ≡ a e [ZMOD (Nat.gcd e Q' : ℕ)] then (1:ℝ) else 0) / (Nat.gcd e P : ℝ)))) := by
            rw [Finset.sum_comm]
            apply sum_congr rfl; intro d _
            rw [Finset.sum_comm]
        _ ≤ ∑ d ∈ D₂, ∑ e ∈ D₂, 2 * G (Nat.lcm d e) := by
            apply sum_le_sum; intro d hd
            apply sum_le_sum; intro e he
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hdD := mem_filter.mp hd
            have heD := mem_filter.mp he
            have hdQ := (hD d hdD.1).1
            have heQ := (hD e heD.1).1
            have hI := inter_bound Q' μ' hμ'0 hμ'C (Nat.gcd d Q') (Nat.gcd e Q')
              (Nat.gcd_dvd_right d Q') (Nat.gcd_dvd_right e Q') (a d) (a e)
            have hPL := pair_le Q' P p d e hp hpP hQP hmax hdQ heQ hdD.2 heD.2 (hgr d hdQ) (hgr e heQ)
            have hr1 : (0:ℝ) < (Nat.gcd d P : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right d hP
            have hr2 : (0:ℝ) < (Nat.gcd e P : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right e hP
            calc ∑ y ∈ range Q', μ' y *
                  ((if (y : ℤ) ≡ a d [ZMOD (Nat.gcd d Q' : ℕ)] then (1:ℝ) else 0) / (Nat.gcd d P : ℝ) *
                   ((if (y : ℤ) ≡ a e [ZMOD (Nat.gcd e Q' : ℕ)] then (1:ℝ) else 0) / (Nat.gcd e P : ℝ)))
                = (∑ y ∈ range Q', μ' y *
                  ((if (y : ℤ) ≡ a d [ZMOD (Nat.gcd d Q' : ℕ)] then (1:ℝ) else 0) *
                   (if (y : ℤ) ≡ a e [ZMOD (Nat.gcd e Q' : ℕ)] then (1:ℝ) else 0))) /
                    ((Nat.gcd d P : ℝ) * (Nat.gcd e P : ℝ)) := by
                  rw [Finset.sum_div]
                  apply sum_congr rfl; intro y _
                  field_simp
              _ ≤ (2:ℝ) ^ (Nat.lcm (Nat.gcd d Q') (Nat.gcd e Q')).primeFactors.card
                    / (Nat.lcm (Nat.gcd d Q') (Nat.gcd e Q') : ℝ)
                    / ((Nat.gcd d P : ℝ) * (Nat.gcd e P : ℝ)) := by
                  gcongr
              _ ≤ G (Nat.lcm d e) := hPL
        _ = 2 * ∑ d ∈ D₂, ∑ e ∈ D₂, G (Nat.lcm d e) := by
            rw [Finset.mul_sum]
            apply sum_congr rfl; intro d _
            rw [Finset.mul_sum]
    have hT := T_split D p
    calc _ ≤ ∑ x ∈ range (Q' * P), ((if Cov D₁ a x then mu Q' P D₂ a μ' x else 0) +
            (if Cov D₂ a x then mu Q' P D₂ a μ' x else 0)) := sum_le_sum (fun x _ => hsplit x)
      _ = ∑ x ∈ range (Q' * P), (if Cov D₁ a x then mu Q' P D₂ a μ' x else 0) +
          ∑ x ∈ range (Q' * P), (if Cov D₂ a x then mu Q' P D₂ a μ' x else 0) := sum_add_distrib
      _ ≤ 2 * T D₁ + 2 * ∑ d ∈ D₂, ∑ e ∈ D₂, G (Nat.lcm d e) := add_le_add hA hB
      _ ≤ 2 * T D := by linarith
  · -- cylinder bound
    intro m b hm
    have hm0 : m ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hm; omega
    rw [Finset.sum_filter]
    by_cases hpm : p ∣ m
    · have hmgr := hgr m hm
      have hgQ' : Nat.gcd m Q' ∣ Q' := Nat.gcd_dvd_right m Q'
      have hg0 : 0 < Nat.gcd m Q' := Nat.gcd_pos_of_pos_right m hQ'
      have hr0 : 0 < Nat.gcd m P := Nat.gcd_pos_of_pos_right m hP
      have hω : (Nat.gcd m Q').primeFactors.card + 1 ≤ m.primeFactors.card := by
        have hsub : insert p (Nat.gcd m Q').primeFactors ⊆ m.primeFactors := by
          intro q hq
          rw [Finset.mem_insert] at hq
          rcases hq with rfl | hq
          · exact Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩
          · exact Nat.primeFactors_mono (Nat.gcd_dvd_left m Q') hm0 hq
        have hpg : p ∉ (Nat.gcd m Q').primeFactors := by
          intro h
          exact hpQ' ((Nat.dvd_of_mem_primeFactors h).trans hgQ')
        have := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hpg] at this
      have hmR : (m : ℝ) = (Nat.gcd m Q' : ℝ) * (Nat.gcd m P : ℝ) := by
        conv_lhs => rw [hmgr]
        push_cast; ring
      have hgR : (0:ℝ) < Nat.gcd m Q' := by exact_mod_cast hg0
      have hrR : (0:ℝ) < Nat.gcd m P := by exact_mod_cast hr0
      rw [decomp]
      calc ∑ y ∈ range Q', ∑ t ∈ range P,
            (if (((y + Q' * t : ℕ) : ℤ) ≡ b [ZMOD m]) then mu Q' P D₂ a μ' (y + Q' * t) else 0)
          ≤ ∑ y ∈ range Q', ∑ t ∈ range P,
            (if (((y + Q' * t : ℕ) : ℤ) ≡ b [ZMOD m]) then μ' y / P * 2 else 0) := by
            apply sum_le_sum; intro y hy
            apply sum_le_sum; intro t _
            rw [hmu y hy t]
            split_ifs
            · exact mul_le_mul_of_nonneg_left (fw_le_two _ _ _ _ _ _) (div_nonneg (hμ'0 y) hPr.le)
            · exact le_refl _
        _ = ∑ y ∈ range Q', 2 * μ' y * ((((range P).filter
              (fun t => ((y + Q' * t : ℕ) : ℤ) ≡ b [ZMOD m])).card : ℝ) / P) := by
            apply sum_congr rfl; intro y _
            rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
            ring
        _ ≤ ∑ y ∈ range Q', 2 * μ' y *
              ((if (y : ℤ) ≡ b [ZMOD (Nat.gcd m Q' : ℕ)] then (1:ℝ) else 0) / (Nat.gcd m P : ℝ)) := by
            apply sum_le_sum; intro y _
            apply mul_le_mul_of_nonneg_left (count_le Q' P m hP hcop y b)
            linarith [hμ'0 y]
        _ = (2 / (Nat.gcd m P : ℝ)) * ∑ y ∈ range Q',
              (if (y : ℤ) ≡ b [ZMOD (Nat.gcd m Q' : ℕ)] then μ' y else 0) := by
            rw [Finset.mul_sum]
            apply sum_congr rfl; intro y _
            split_ifs
            · field_simp
            · simp
        _ ≤ (2 / (Nat.gcd m P : ℝ)) * ((2:ℝ) ^ (Nat.gcd m Q').primeFactors.card / (Nat.gcd m Q' : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← Finset.sum_filter]; exact hμ'C _ b hgQ'
        _ = (2:ℝ) ^ ((Nat.gcd m Q').primeFactors.card + 1) / m := by
            rw [hmR, pow_succ]; field_simp
        _ ≤ (2:ℝ) ^ m.primeFactors.card / m := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact pow_le_pow_right₀ (by norm_num) hω
    · have hmQ' : m ∣ Q' := (hPp m hpm).dvd_of_dvd_mul_right hm
      rw [hlift (fun x : ℕ => (x:ℤ) ≡ b [ZMOD m]) (fun y t => shift_modEq y t Q' m hmQ' b)]
      rw [← Finset.sum_filter]
      exact hμ'C m b hmQ'

theorem key : ∀ Q : ℕ, 0 < Q → ∀ (D : Finset ℕ) (a : ℕ → ℤ), (∀ d ∈ D, d ∣ Q ∧ 2 ≤ d) →
    ∃ μ, Good Q D a μ := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
  intro hQ D a hD
  by_cases hQ1 : Q = 1
  · subst hQ1
    have hDe : D = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨h1, h2⟩ := hD d hd
      have := Nat.le_of_dvd one_pos h1
      omega
    subst hDe
    refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, ?_, ?_⟩
    · simp [T]
    · intro m b hm
      have : m = 1 := Nat.dvd_one.mp hm
      subst this
      simp only [Nat.primeFactors_one, card_empty, pow_zero, Nat.cast_one, div_one]
      calc _ ≤ ∑ x ∈ range 1, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => zero_le_one)
        _ = 1 := by simp
  · have hQ2 : 2 ≤ Q := by omega
    have hne : Q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    set p := Q.primeFactors.max' hne with hp_def
    have hpmem : p ∈ Q.primeFactors := Finset.max'_mem _ _
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hpQ : p ∣ Q := Nat.dvd_of_mem_primeFactors hpmem
    have hk : 0 < Q.factorization p := hp.factorization_pos_of_dvd (by omega) hpQ
    have hQeq : Q / p ^ Q.factorization p * p ^ Q.factorization p = Q := by
      rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self Q p
    have hP : 0 < p ^ Q.factorization p := pow_pos hp.pos _
    have hQ' : 0 < Q / p ^ Q.factorization p := by
      rcases Nat.eq_zero_or_pos (Q / p ^ Q.factorization p) with h | h
      · rw [h, zero_mul] at hQeq; omega
      · exact h
    have hP2 : 2 ≤ p ^ Q.factorization p :=
      le_trans hp.two_le (Nat.le_self_pow hk.ne' p)
    have hQ'lt : Q / p ^ Q.factorization p < Q := by
      apply Nat.div_lt_self (by omega) (by omega)
    have hcop' : Nat.Coprime p (Q / p ^ Q.factorization p) := Nat.coprime_ordCompl hp (by omega)
    have hcop : Nat.Coprime (Q / p ^ Q.factorization p) (p ^ Q.factorization p) :=
      (Nat.Coprime.pow_left _ hcop').symm
    have hpP : p ∣ p ^ Q.factorization p := dvd_pow_self p hk.ne'
    have hpQ' : ¬ p ∣ Q / p ^ Q.factorization p := (Nat.Prime.coprime_iff_not_dvd hp).mp hcop'
    have hPp : ∀ d, ¬ p ∣ d → Nat.Coprime d (p ^ Q.factorization p) := fun d hd =>
      Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd))
    have hmax : ∀ q ∈ (Q / p ^ Q.factorization p * p ^ Q.factorization p).primeFactors, q ≤ p := by
      rw [hQeq]; intro q hq; exact Finset.le_max' _ q hq
    have := step (Q / p ^ Q.factorization p) (p ^ Q.factorization p) p hQ' hP hp hpP hcop hpQ' hPp hmax
      (fun D a hD => ih _ hQ'lt hQ' D a hD) D a (by rw [hQeq]; exact hD)
    rw [hQeq] at this
    exact this


noncomputable def fm (n : ℕ) : ℝ := ((n.divisors.card : ℝ)) ^ 2 * (2:ℝ) ^ n.primeFactors.card / n

noncomputable def gsum (L : ℕ) : ℝ := ((L.divisors.card : ℝ)) ^ 2 * G L

noncomputable def E (n : ℕ) : ℝ := ∏ q ∈ n.primesBelow, ∑' k : ℕ, fm (q ^ k)

lemma fm_nonneg (n : ℕ) : 0 ≤ fm n := by unfold fm; positivity

lemma gsum_nonneg (n : ℕ) : 0 ≤ gsum n := by unfold gsum; exact mul_nonneg (by positivity) (G_nonneg n)

lemma fm_one : fm 1 = 1 := by simp [fm]

lemma fm_mul {m n : ℕ} (h : Nat.Coprime m n) : fm (m * n) = fm m * fm n := by
  unfold fm
  rw [Nat.Coprime.card_divisors_mul h, Nat.Coprime.primeFactors_mul h,
    Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors h), div_mul_div_comm,
    Nat.cast_mul, Nat.cast_mul]
  congr 1
  rw [pow_add]; ring

lemma card_divisors_pp {q : ℕ} (hq : q.Prime) (k : ℕ) : (q ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hq k, card_map, card_range]

lemma omega_pp_le {q : ℕ} (hq : q.Prime) (k : ℕ) : (q ^ k).primeFactors.card ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.primeFactors_prime_pow hk.ne' hq]; simp

lemma two_pow_omega_pp {q : ℕ} (hq : q.Prime) (k : ℕ) : (2:ℝ) ^ (q ^ k).primeFactors.card ≤ 2 := by
  calc (2:ℝ) ^ (q ^ k).primeFactors.card ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) (omega_pp_le hq k)
    _ = 2 := by norm_num

lemma fm_pp_le {q : ℕ} (hq : q.Prime) (k : ℕ) : fm (q ^ k) ≤ 2 * ((k:ℝ) + 1) ^ 2 * (1/2) ^ k := by
  unfold fm
  rw [card_divisors_pp hq k]
  have h1 := two_pow_omega_pp hq k
  have h2 : (2:ℝ) ^ k ≤ ((q ^ k : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq.two_le) k
  have h3 : (0:ℝ) < 2 ^ k := by positivity
  calc ((k + 1 : ℕ) : ℝ) ^ 2 * (2:ℝ) ^ (q ^ k).primeFactors.card / ((q ^ k : ℕ) : ℝ)
      ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * 2 / ((q ^ k : ℕ) : ℝ) := by gcongr
    _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * 2 / 2 ^ k := by gcongr
    _ = 2 * ((k:ℝ) + 1) ^ 2 * (1/2) ^ k := by rw [one_div_pow]; push_cast; field_simp

lemma summable_major (c : ℝ) : Summable (fun k : ℕ => 2 * ((k:ℝ) + c) ^ 2 * (1/2:ℝ) ^ k) := by
  have hr : ‖(1/2:ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have := ((h2.mul_left 2).add (h1.mul_left (4 * c))).add (h0.mul_left (2 * c ^ 2))
  exact this.congr (fun k => by ring)

lemma fm_summable {q : ℕ} (hq : q.Prime) : Summable (fun k : ℕ => ‖fm (q ^ k)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_major 1)
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (fm_nonneg _)]
  exact fm_pp_le hq k

lemma euler (n : ℕ) : HasSum (fun m : n.smoothNumbers => fm m) (E n) :=
  (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum fm_one
    (fun h => fm_mul h) (fun hq => fm_summable hq) n).2

lemma euler_le (n : ℕ) (F : Finset ℕ) (hF : ∀ x ∈ F, x ∈ n.smoothNumbers) :
    ∑ x ∈ F, fm x ≤ E n := by
  have h := (hasSum_subtype_iff_indicator (f := fm) (s := n.smoothNumbers)).mp (euler n)
  have h2 := sum_le_hasSum F (fun i _ => Set.indicator_nonneg (fun x _ => fm_nonneg x) i) h
  calc ∑ x ∈ F, fm x = ∑ x ∈ F, (n.smoothNumbers).indicator fm x :=
        sum_congr rfl (fun x hx => (Set.indicator_of_mem (hF x hx) fm).symm)
    _ ≤ E n := h2

noncomputable def C0 : ℝ := ∑' k : ℕ, 2 * ((k:ℝ) + 2) ^ 2 * (1/2:ℝ) ^ k

lemma C0_nonneg : 0 ≤ C0 := tsum_nonneg (fun k => by positivity)

lemma e_le {q : ℕ} (hq : q.Prime) : ∑' k : ℕ, fm (q ^ k) ≤ 1 + C0 / q := by
  have hs : Summable (fun k : ℕ => fm (q ^ k)) := (fm_summable hq).of_norm
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, fm_one]
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq0 : (0:ℝ) < q := by linarith
  have hle : ∀ k : ℕ, fm (q ^ (k+1)) ≤ (1 / (q:ℝ)) * (2 * ((k:ℝ) + 2) ^ 2 * (1/2:ℝ) ^ k) := by
    intro k
    unfold fm
    rw [card_divisors_pp hq]
    have h1 := two_pow_omega_pp hq (k+1)
    have h2 : (q:ℝ) * 2 ^ k ≤ ((q ^ (k+1) : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ, mul_comm]
      gcongr
    have h3 : (0:ℝ) < (q:ℝ) * 2 ^ k := by positivity
    calc ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (2:ℝ) ^ (q ^ (k+1)).primeFactors.card / ((q ^ (k+1) : ℕ) : ℝ)
        ≤ ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * 2 / ((q ^ (k+1) : ℕ) : ℝ) := by gcongr
      _ ≤ ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * 2 / ((q:ℝ) * 2 ^ k) := by gcongr
      _ = _ := by rw [one_div_pow]; push_cast; field_simp; ring
  have h4 : ∑' k : ℕ, fm (q ^ (k+1)) ≤ ∑' k : ℕ, (1 / (q:ℝ)) * (2 * ((k:ℝ) + 2) ^ 2 * (1/2:ℝ) ^ k) :=
    Summable.tsum_le_tsum hle ((summable_nat_add_iff 1).mpr hs) ((summable_major 2).mul_left _)
  rw [tsum_mul_left] at h4
  have h6 : ∑' k : ℕ, 2 * ((k:ℝ) + 2) ^ 2 * (1/2:ℝ) ^ k = C0 := rfl
  rw [h6] at h4
  have h5 : 1 / (q:ℝ) * C0 = C0 / q := by ring
  linarith

noncomputable def H (n : ℕ) : ℝ := ∏ q ∈ n.primesBelow, (1 + C0 / q)

lemma one_le_factor (q : ℕ) : (1:ℝ) ≤ 1 + C0 / q := by
  have : 0 ≤ C0 / (q:ℝ) := div_nonneg C0_nonneg (Nat.cast_nonneg q)
  linarith

lemma one_le_prod_factors (s : Finset ℕ) : (1:ℝ) ≤ ∏ q ∈ s, (1 + C0 / q) :=
  Finset.one_le_prod (fun q _ => one_le_factor q)

lemma E_le_H (n : ℕ) : E n ≤ H n := by
  unfold E H
  apply Finset.prod_le_prod
  · intro q _; exact tsum_nonneg (fun k => fm_nonneg _)
  · intro q hq; exact e_le (Nat.prime_of_mem_primesBelow hq)

lemma H_split {m n : ℕ} (h : m ≤ n) :
    H n = H m * ∏ q ∈ n.primesBelow \ m.primesBelow, (1 + C0 / q) := by
  unfold H
  have hsub : m.primesBelow ⊆ n.primesBelow := fun q hq => by
    rw [Nat.mem_primesBelow] at hq ⊢; exact ⟨by omega, hq.2⟩
  rw [mul_comm, Finset.prod_sdiff hsub]

lemma H_mono {m n : ℕ} (h : m ≤ n) : H m ≤ H n := by
  rw [H_split h]
  have h1 := one_le_prod_factors (n.primesBelow \ m.primesBelow)
  have h2 := one_le_prod_factors m.primesBelow
  unfold H
  nlinarith

lemma prod_diff_le (n : ℕ) (hm : 1 ≤ n / 2) :
    ∏ q ∈ n.primesBelow \ (n/2).primesBelow, (1 + C0 / (q:ℝ)) ≤
      (1 + C0 / ((n/2 : ℕ) : ℝ)) ^ n.primesBelow.card := by
  have hm0 : (0:ℝ) < ((n/2 : ℕ):ℝ) := by exact_mod_cast hm
  calc ∏ q ∈ n.primesBelow \ (n/2).primesBelow, (1 + C0 / (q:ℝ))
      ≤ ∏ q ∈ n.primesBelow \ (n/2).primesBelow, (1 + C0 / ((n/2 : ℕ) : ℝ)) := by
        apply Finset.prod_le_prod
        · intro q _; have := one_le_factor q; linarith
        · intro q hq
          rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hq
          have hq' : n / 2 ≤ q := by
            by_contra h
            push_neg at h
            exact hq.2 ⟨h, hq.1.2⟩
          have : C0 / (q:ℝ) ≤ C0 / ((n/2:ℕ):ℝ) :=
            div_le_div_of_nonneg_left C0_nonneg hm0 (by exact_mod_cast hq')
          linarith
    _ = (1 + C0 / ((n/2 : ℕ) : ℝ)) ^ (n.primesBelow \ (n/2).primesBelow).card := Finset.prod_const _
    _ ≤ _ := by
        apply pow_le_pow_right₀
        · have : 0 ≤ C0 / ((n/2:ℕ):ℝ) := div_nonneg C0_nonneg hm0.le
          linarith
        · exact Finset.card_le_card Finset.sdiff_subset

lemma ratio_bound : ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n, n₀ ≤ n →
    (1 + C0 / ((n/2 : ℕ) : ℝ)) ^ n.primesBelow.card ≤ Real.sqrt 2 := by
  have hKpos : 0 < Real.log 4 + 1 := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4); linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have h2 := Real.tendsto_log_atTop.eventually_ge_atTop
    (max 1 (6 * C0 * (Real.log 4 + 1) / Real.log 2))
  have h3 := Filter.eventually_ge_atTop (2:ℝ)
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h1.and (h2.and h3))
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp h
  refine ⟨max n₁ 2, le_max_right _ _, ?_⟩
  intro n hn
  obtain ⟨hπ, hlog, hn2⟩ := hn₁ n (le_trans (le_max_left _ _) hn)
  rw [Nat.floor_natCast] at hπ
  have hn2' : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0:ℝ) < n := by linarith
  have hℓ : 1 ≤ Real.log n := le_trans (le_max_left _ _) hlog
  have hℓ6 : 6 * C0 * (Real.log 4 + 1) ≤ Real.log 2 * Real.log n := by
    have := le_trans (le_max_right _ _) hlog
    rw [div_le_iff₀ hl2] at this
    linarith
  have hm3 : (n:ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 3 * (n / 2) := by omega
    exact_mod_cast this
  have hm0 : (0:ℝ) < ((n / 2 : ℕ) : ℝ) := by
    have : 1 ≤ n / 2 := by omega
    exact_mod_cast this
  have hcard : n.primesBelow.card ≤ Nat.primeCounting n := by
    have hsub : n.primesBelow ⊆ (n+1).primesBelow := fun q hq => by
      rw [Nat.mem_primesBelow] at hq ⊢; exact ⟨by omega, hq.2⟩
    have := Finset.card_le_card hsub
    rw [Nat.primesBelow_card_eq_primeCounting' (n+1)] at this
    exact this
  have hkey : (Nat.primeCounting n : ℝ) * (C0 / ((n / 2 : ℕ) : ℝ)) ≤ Real.log 2 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hm0]
    have hA : (Nat.primeCounting n : ℝ) * C0 ≤ (Real.log 4 + 1) * n / Real.log n * C0 :=
      mul_le_mul_of_nonneg_right hπ C0_nonneg
    have hB : (Real.log 4 + 1) * n / Real.log n * C0 ≤ Real.log 2 / 6 * n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hℓ6 hn0.le]
    have hC : Real.log 2 / 6 * n ≤ Real.log 2 / 2 * ((n / 2 : ℕ) : ℝ) := by nlinarith
    linarith
  have hbase : 0 ≤ C0 / ((n/2:ℕ):ℝ) := div_nonneg C0_nonneg hm0.le
  calc (1 + C0 / ((n/2 : ℕ) : ℝ)) ^ n.primesBelow.card
      ≤ (1 + C0 / ((n/2 : ℕ) : ℝ)) ^ Nat.primeCounting n :=
        pow_le_pow_right₀ (by linarith) hcard
    _ ≤ (Real.exp (C0 / ((n/2 : ℕ) : ℝ))) ^ Nat.primeCounting n := by
        apply pow_le_pow_left₀ (by linarith)
        linarith [Real.add_one_le_exp (C0 / ((n/2 : ℕ) : ℝ))]
    _ = Real.exp ((Nat.primeCounting n : ℝ) * (C0 / ((n/2 : ℕ) : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log 2 / 2) := Real.exp_le_exp.mpr hkey
    _ = Real.sqrt 2 := by
        rw [← Real.log_sqrt (by norm_num), Real.exp_log (by positivity)]

lemma H_sqrt : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → H n ≤ A * Real.sqrt n := by
  obtain ⟨n₀, hn₀2, hn₀⟩ := ratio_bound
  have hA : 1 ≤ H n₀ := one_le_prod_factors _
  refine ⟨H n₀, by linarith, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_cases hlt : n < n₀
  · have hs : (1:ℝ) ≤ Real.sqrt n := by
      rw [Real.one_le_sqrt]; exact_mod_cast hn
    calc H n ≤ H n₀ := H_mono hlt.le
      _ = H n₀ * 1 := (mul_one _).symm
      _ ≤ H n₀ * Real.sqrt n := by gcongr
  · push_neg at hlt
    have hm1 : 1 ≤ n / 2 := by omega
    have hmlt : n / 2 < n := by omega
    have hih := ih (n/2) hmlt hm1
    rw [H_split (Nat.div_le_self n 2)]
    have hprod := (prod_diff_le n hm1).trans (hn₀ n hlt)
    have hpn : 0 ≤ ∏ q ∈ n.primesBelow \ (n/2).primesBelow, (1 + C0 / (q:ℝ)) := by
      have := one_le_prod_factors (n.primesBelow \ (n/2).primesBelow); linarith
    calc H (n/2) * ∏ q ∈ n.primesBelow \ (n/2).primesBelow, (1 + C0 / (q:ℝ))
        ≤ (H n₀ * Real.sqrt ((n/2 : ℕ) : ℝ)) * Real.sqrt 2 :=
          mul_le_mul hih hprod hpn (by positivity)
      _ = H n₀ * Real.sqrt (((n/2 : ℕ) : ℝ) * 2) := by
          rw [Real.sqrt_mul (by positivity)]; ring
      _ ≤ H n₀ * Real.sqrt n := by
          gcongr
          have : (n/2) * 2 ≤ n := Nat.div_mul_le_self n 2
          exact_mod_cast this

lemma bigP_le (L : ℕ) : bigP L ≤ L :=
  Finset.sup_le (fun q hq => Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2)
    (Nat.dvd_of_mem_primeFactors hq))

lemma gsum_fiber (N p : ℕ) :
    ∑ L ∈ (range N).filter (fun L => bigP L = p), gsum L ≤ 8 * E (p+1) / (p:ℝ) ^ 2 := by
  by_cases hp0 : p = 0
  · subst hp0
    have : ∀ L ∈ (range N).filter (fun L => bigP L = 0), gsum L = 0 := by
      intro L hL
      rw [mem_filter] at hL
      unfold gsum G
      rw [hL.2]
      simp
    rw [sum_eq_zero this]
    simp
  · have facts : ∀ L ∈ (range N).filter (fun L => bigP L = p),
        p.Prime ∧ p ∣ L ∧ L ≠ 0 ∧ (∀ q ∈ L.primeFactors, q ≤ p) := by
      intro L hL
      rw [mem_filter] at hL
      have hne : L.primeFactors.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        apply hp0
        rw [← hL.2]
        unfold bigP
        rw [h]
        rfl
      obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup _ hne id
      have hqp : q = p := by
        rw [← hL.2]; unfold bigP; rw [hqe]; rfl
      subst hqp
      refine ⟨Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq,
        (Nat.mem_primeFactors.mp hq).2.2, ?_⟩
      intro r hr
      rw [← hL.2]
      exact Finset.le_sup (f := id) hr
    have hpt : ∀ L ∈ (range N).filter (fun L => bigP L = p),
        gsum L ≤ 8 / (p:ℝ) ^ 2 * fm (L / p) := by
      intro L hL
      obtain ⟨hp, hpL, hL0, -⟩ := facts L hL
      have hbig : bigP L = p := (mem_filter.mp hL).2
      obtain ⟨L₀, rfl⟩ := hpL
      have hL₀0 : L₀ ≠ 0 := by rintro rfl; simp at hL0
      rw [Nat.mul_div_cancel_left L₀ hp.pos]
      unfold gsum G fm
      rw [hbig]
      have hτ : (((p * L₀).divisors.card : ℕ) : ℝ) ≤ 2 * (L₀.divisors.card : ℝ) := by
        have h1 : (p * L₀).divisors.card ≤ p.divisors.card * L₀.divisors.card := by
          rw [Nat.divisors_mul]; exact Finset.card_mul_le
        rw [Nat.Prime.divisors hp] at h1
        have h2 : ({1, p} : Finset ℕ).card = 2 := Finset.card_pair hp.one_lt.ne
        rw [h2] at h1
        exact_mod_cast h1
      have hω : (p * L₀).primeFactors.card ≤ L₀.primeFactors.card + 1 := by
        rw [Nat.primeFactors_mul hp.ne_zero hL₀0, hp.primeFactors]
        calc ({p} ∪ L₀.primeFactors).card ≤ ({p} : Finset ℕ).card + L₀.primeFactors.card :=
              Finset.card_union_le _ _
          _ = L₀.primeFactors.card + 1 := by simp; ring
      have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
      have hL₀R : (0:ℝ) < L₀ := by exact_mod_cast Nat.pos_of_ne_zero hL₀0
      calc (((p * L₀).divisors.card : ℕ) : ℝ) ^ 2 *
            ((2:ℝ) ^ (p * L₀).primeFactors.card / ((p:ℝ) * ((p * L₀ : ℕ) : ℝ)))
          ≤ (2 * (L₀.divisors.card : ℝ)) ^ 2 *
            ((2:ℝ) ^ (L₀.primeFactors.card + 1) / ((p:ℝ) * ((p * L₀ : ℕ) : ℝ))) := by
            gcongr
            norm_num
        _ = 8 / (p:ℝ) ^ 2 * ((L₀.divisors.card : ℝ) ^ 2 * (2:ℝ) ^ L₀.primeFactors.card / (L₀:ℝ)) := by
            push_cast
            rw [pow_succ]
            field_simp
            ring
    have hinj : Set.InjOn (fun L => L / p) ((range N).filter (fun L => bigP L = p) : Set ℕ) := by
      intro x hx y hy hxy
      simp only at hxy
      have hx' := (facts x hx).2.1
      have hy' := (facts y hy).2.1
      rw [← Nat.mul_div_cancel' hx', ← Nat.mul_div_cancel' hy', hxy]
    have hsmooth : ∀ L₀ ∈ ((range N).filter (fun L => bigP L = p)).image (fun L => L / p),
        L₀ ∈ (p+1).smoothNumbers := by
      intro L₀ hL₀
      rw [Finset.mem_image] at hL₀
      obtain ⟨L, hL, rfl⟩ := hL₀
      obtain ⟨hp, hpL, hL0, hmaxL⟩ := facts L hL
      rw [Nat.mem_smoothNumbers]
      constructor
      · intro h
        rw [Nat.div_eq_zero_iff] at h
        rcases h with h | h
        · exact hp.ne_zero h
        · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hpL) (by omega)
      · intro q hq
        have hqp := Nat.prime_of_mem_primeFactorsList hq
        have hqd := Nat.dvd_of_mem_primeFactorsList hq
        have hqL : q ∈ L.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans (Nat.div_dvd_of_dvd hpL), hL0⟩
        have := hmaxL q hqL
        omega
    calc ∑ L ∈ (range N).filter (fun L => bigP L = p), gsum L
        ≤ ∑ L ∈ (range N).filter (fun L => bigP L = p), 8 / (p:ℝ) ^ 2 * fm (L / p) :=
          sum_le_sum hpt
      _ = 8 / (p:ℝ) ^ 2 * ∑ L₀ ∈ ((range N).filter (fun L => bigP L = p)).image (fun L => L / p),
            fm L₀ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ 8 / (p:ℝ) ^ 2 * E (p+1) := by
          apply mul_le_mul_of_nonneg_left (euler_le (p+1) _ hsmooth) (by positivity)
      _ = 8 * E (p+1) / (p:ℝ) ^ 2 := by ring

lemma summable_sqrt_div : Summable (fun n : ℕ => Real.sqrt ((n:ℝ) + 1) / (n:ℝ) ^ 2) := by
  have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 3/2)
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (h.mul_left 2)
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (n:ℝ) ^ (3/2:ℝ) = n * Real.sqrt n := by
      rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hpow]
    have hs : Real.sqrt ((n:ℝ) + 1) ≤ 2 * Real.sqrt n := by
      have h4 : Real.sqrt ((n:ℝ) + 1) ≤ Real.sqrt (4 * n) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_mul' 4 (by linarith)] at h4
      have h5 : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2 * 2 by norm_num]; exact Real.sqrt_mul_self (by norm_num)
      rw [h5] at h4
      exact h4
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ Real.sqrt ((n:ℝ) + 1) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ n * Real.sqrt n)]

lemma gsum_summable : Summable gsum := by
  obtain ⟨A, hA0, hA⟩ := H_sqrt
  have hS : Summable (fun n : ℕ => 8 * A * (Real.sqrt ((n:ℝ) + 1) / (n:ℝ) ^ 2)) :=
    summable_sqrt_div.mul_left _
  apply summable_of_sum_range_le (c := ∑' n : ℕ, 8 * A * (Real.sqrt ((n:ℝ) + 1) / (n:ℝ) ^ 2))
    (fun n => gsum_nonneg n)
  intro N
  rw [← Finset.sum_fiberwise_of_maps_to (g := bigP) (t := range N)
    (fun L hL => mem_range.mpr (lt_of_le_of_lt (bigP_le L) (mem_range.mp hL)))]
  calc ∑ p ∈ range N, ∑ L ∈ (range N).filter (fun L => bigP L = p), gsum L
      ≤ ∑ p ∈ range N, 8 * A * (Real.sqrt ((p:ℝ) + 1) / (p:ℝ) ^ 2) := by
        apply sum_le_sum; intro p _
        refine (gsum_fiber N p).trans ?_
        have h1 := (E_le_H (p+1)).trans (hA (p+1) (by omega))
        push_cast at h1
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · simp
        · have hp2 : (0:ℝ) < (p:ℝ) ^ 2 := by positivity
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hp2]
          nlinarith
    _ ≤ ∑' n : ℕ, 8 * A * (Real.sqrt ((n:ℝ) + 1) / (n:ℝ) ^ 2) :=
        hS.sum_le_tsum _ (fun n _ => by positivity)

lemma tail (f : ℕ → ℝ) (hf : Summable f) (hf0 : ∀ n, 0 ≤ f n) :
    ∃ M, ∀ F : Finset ℕ, (∀ L ∈ F, M ≤ L) → ∑ L ∈ F, f L < 1/2 := by
  have ht := tendsto_sum_nat_add f
  have hev := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨M, fun F hF => ?_⟩
  have hs : Summable (fun k => f (k + M)) := (summable_nat_add_iff M).mpr hf
  calc ∑ L ∈ F, f L = ∑ k ∈ F.image (fun L => L - M), f (k + M) := by
        rw [Finset.sum_image]
        · apply sum_congr rfl; intro L hL; rw [Nat.sub_add_cancel (hF L hL)]
        · intro x hx y hy hxy
          simp only at hxy
          have := hF x hx
          have := hF y hy
          omega
    _ ≤ ∑' k, f (k + M) := hs.sum_le_tsum _ (fun k _ => hf0 _)
    _ < 1/2 := hM M le_rfl

lemma T_le (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) :
    T D ≤ ∑ L ∈ (D ×ˢ D).image (fun x => Nat.lcm x.1 x.2), gsum L := by
  unfold T
  rw [← Finset.sum_product' (f := fun d e => G (Nat.lcm d e))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => Nat.lcm x.1 x.2)
    (t := (D ×ˢ D).image (fun x => Nat.lcm x.1 x.2)) (fun x hx => mem_image_of_mem _ hx)]
  apply sum_le_sum
  intro L hL
  rw [Finset.mem_image] at hL
  obtain ⟨⟨d, e⟩, hde, rfl⟩ := hL
  rw [Finset.mem_product] at hde
  have hL0 : Nat.lcm d e ≠ 0 := Nat.lcm_ne_zero (hD d hde.1).ne' (hD e hde.2).ne'
  calc ∑ x ∈ (D ×ˢ D).filter (fun x : ℕ × ℕ => Nat.lcm x.1 x.2 = Nat.lcm d e), G (Nat.lcm x.1 x.2)
      = ∑ x ∈ (D ×ˢ D).filter (fun x : ℕ × ℕ => Nat.lcm x.1 x.2 = Nat.lcm d e), G (Nat.lcm d e) := by
        apply sum_congr rfl; intro x hx; rw [(mem_filter.mp hx).2]
    _ = ((D ×ˢ D).filter (fun x : ℕ × ℕ => Nat.lcm x.1 x.2 = Nat.lcm d e)).card * G (Nat.lcm d e) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (((Nat.lcm d e).divisors.card : ℕ) : ℝ) ^ 2 * G (Nat.lcm d e) := by
        apply mul_le_mul_of_nonneg_right _ (G_nonneg _)
        have hsub : (D ×ˢ D).filter (fun x : ℕ × ℕ => Nat.lcm x.1 x.2 = Nat.lcm d e) ⊆
            (Nat.lcm d e).divisors ×ˢ (Nat.lcm d e).divisors := by
          intro x hx
          rw [mem_filter] at hx
          rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
          refine ⟨⟨?_, hL0⟩, ⟨?_, hL0⟩⟩
          · rw [← hx.2]; exact Nat.dvd_lcm_left _ _
          · rw [← hx.2]; exact Nat.dvd_lcm_right _ _
        have := Finset.card_le_card hsub
        rw [Finset.card_product] at this
        rw [sq]
        exact_mod_cast this

theorem small : ∃ M : ℕ, 2 ≤ M ∧ ∀ D : Finset ℕ, (∀ d ∈ D, M ≤ d) → T D < 1/2 := by
  obtain ⟨M₀, hM₀⟩ := tail gsum gsum_summable gsum_nonneg
  refine ⟨max M₀ 2, le_max_right _ _, ?_⟩
  intro D hD
  have hD0 : ∀ d ∈ D, 0 < d := fun d hd => by have := hD d hd; have := le_max_right M₀ 2; omega
  refine lt_of_le_of_lt (T_le D hD0) (hM₀ _ ?_)
  intro L hL
  rw [Finset.mem_image] at hL
  obtain ⟨⟨d, e⟩, hde, rfl⟩ := hL
  rw [Finset.mem_product] at hde
  have h1 := hD d hde.1
  have h2 : d ≤ Nat.lcm d e :=
    Nat.le_of_dvd (Nat.lcm_pos (hD0 d hde.1) (hD0 e hde.2)) (Nat.dvd_lcm_left d e)
  have := le_max_left M₀ 2
  show M₀ ≤ Nat.lcm d e
  omega

end CovSys

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_covering_systems_with_big_moduli.main) := by
  intro h
  obtain ⟨M, hM2, hM⟩ := CovSys.small
  obtain ⟨moduli, residue, hmod, hcov⟩ := h (M : ℤ)
  have hQ : 0 < moduli.lcm id := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨x, hx, hx0⟩ := h0
    have := (hmod x hx).1
    simp only [id] at hx0
    omega
  have hD : ∀ d ∈ moduli, d ∣ moduli.lcm id ∧ 2 ≤ d := fun d hd =>
    ⟨Finset.dvd_lcm hd, by have := (hmod d hd).2; omega⟩
  obtain ⟨μ, -, hμ1, hμB, -⟩ := CovSys.key _ hQ moduli residue hD
  have hall : (Finset.range (moduli.lcm id)).filter (CovSys.Cov moduli residue) =
      Finset.range (moduli.lcm id) := by
    apply Finset.filter_true_of_mem
    intro x _
    obtain ⟨m, hm, hz⟩ := hcov (x : ℤ)
    exact ⟨m, hm, hz⟩
  rw [hall, hμ1] at hμB
  have := hM moduli (fun d hd => by have := (hmod d hd).2; omega)
  linarith
