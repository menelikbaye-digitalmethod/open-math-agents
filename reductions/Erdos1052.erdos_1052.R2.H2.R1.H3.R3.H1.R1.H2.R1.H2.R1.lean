import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1
import Mathlib

/-!
# Shift-forest arborescence reduction and core-cofactor elimination for rapid-descent edges

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H2.R1.H2` (bounding rapid-descent
Cunningham descendants `6 * p <= r + 1`, `p | r + 1`, `p < ordCompl[2] (r + 1)` for
multi-prime odd powerful cores `225 <= c`) by proving unconditionally:

1. Strict core deficiency `σ < 2 * c` for `σ = ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)`,
   closing all abundant and unitary-perfect cores (`2 * c <= σ`) with `M22 = 0`.
2. Squarefree shift divisibility (`¬ p ^ 2 ∣ RHS`) and unique-parent arborescence structure
   (`(S.filter (fun r => p ∣ r + 1)).card ≤ 1`) for every `p ∈ S`.
3. Complete unconditional elimination of unary rapid-descent edges (`deg_S^+(r) = 1` with
   `p < ordCompl[2] (r + 1)`): the odd cofactor `ordCompl[2] (r + 1) / p >= 3` is coprime to
   `2 ^ (a + 1) * ∏ q ∈ S, q`, forcing the product of all unary cofactors to divide `c` and
   bounding unary rapid-descent descendants by `c`.
4. Double-counting bound on all branching rapid-descent children (`deg_S^+(r) >= 2`) by
   `2 * L0.card <= 2 * (1 + c + M.card)`, where non-Mersenne leaves are bounded by `c` and
   Mersenne sinks `M = {q ∈ S | 3 < q ∧ ordCompl[2] (1 + q) = 1}` satisfy
   `M.card ^ 2 + 2 * M.card ≤ a + 1` and `∀ q ∈ M, q % 8 = 7 ∧ ¬ q ∣ 2 ^ a + 1`, split by
   exponent parity into `H1` (`Even a`) and `H2` (`Odd a`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1

open scoped Classical

lemma u_eq_seed_mul_sigma {c a : ℕ} (hc : Odd c) (ha5 : 5 ≤ a) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1.u_eq_mul_sigmaStar hc ha5
  dsimp only at hu
  rw [hu, add_comm 1 (2 ^ a)]

lemma core_deficient {c a σ : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hp : ∀ p ∈ S, 0 < p)
    (h : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    σ < 2 * c := by
  by_contra! large
  have prodpos : 0 < ∏ p ∈ S, p := Finset.prod_pos hp
  have mono : (∏ p ∈ S, p) ≤ ∏ p ∈ S, (1 + p) :=
    Finset.prod_le_prod' (fun p _ => Nat.le_add_left p 1)
  have strict : (2 ^ a) * (2 * c) < (2 ^ a + 1) * σ := calc
    (2 ^ a) * (2 * c) < (2 ^ a + 1) * (2 * c) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
    _ ≤ (2 ^ a + 1) * σ := Nat.mul_le_mul_left _ large
  have hh := (Nat.mul_lt_mul_of_pos_right strict prodpos).trans_le
    (Nat.mul_le_mul_left _ mono)
  rw [h] at hh
  nlinarith

lemma not_three_dvd_two_pow_add_one_of_even {a : ℕ} (ha : Even a) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := ha
  have hmod : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have h2 : 2 ^ (m + m) % 3 = 1 := by
    rw [← two_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    exact hmod m
  omega

lemma three_dvd_core_or_mem_of_odd {c a σ : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hS : ∀ p ∈ S, p.Prime)
    (h : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    3 ∣ c ∧ 3 ∣ 2 ^ a + 1 ∨ 3 ∈ S ∧ 3 ∣ 2 ^ a + 1 := by
  have h3p : Nat.Prime 3 := by decide
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  have h3rhs : 3 ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) :=
    h ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3seed _) _
  rcases h3p.dvd_mul.mp h3rhs with h3left | h3prod
  · rcases h3p.dvd_mul.mp h3left with h32 | h3bc
    · exfalso; norm_num at h32
    · rcases h3p.dvd_mul.mp h3bc with h3pow | h3c
      · exfalso
        have h32 : 3 ∣ 2 := h3p.dvd_of_dvd_pow h3pow
        norm_num at h32
      · exact Or.inl ⟨h3c, h3seed⟩
  · right
    obtain ⟨p, hpS, h3p_dvd⟩ := (h3p.prime.dvd_finsetProd_iff _).mp h3prod
    have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq h3p (hS p hpS)).mp h3p_dvd).symm
    exact ⟨hp3 ▸ hpS, h3seed⟩

lemma seed_not_seven {p a : ℕ} (hp : p.Prime) (h7 : p % 8 = 7) : ¬ p ∣ 2 ^ a + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hd
  have hs := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inr h7)
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hsq := hs.pow a
  rw [hneg] at hsq
  have hm := FiniteField.isSquare_neg_one_iff.mp hsq
  rw [ZMod.card] at hm
  omega

lemma not_sq_dvd_rhs {a c p : ℕ} {S : Finset ℕ} (ha5 : 5 ≤ a)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c) (hpS : p ∈ S) :
    ¬ p ^ 2 ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by
  obtain ⟨hpp, hp_ndvd⟩ := hS p hpS
  have h2_dvd_b : 2 ∣ 2 ^ a * c :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c
  have hp_ne2 : p ≠ 2 := fun h => hp_ndvd (h ▸ h2_dvd_b)
  have hcop_2 : Nat.Coprime p 2 := (Nat.coprime_primes hpp Nat.prime_two).mpr hp_ne2
  have hcop_b : Nat.Coprime p (2 ^ a * c) := hpp.coprime_iff_not_dvd.mpr hp_ndvd
  have hcop_er : Nat.Coprime p (∏ q ∈ S.erase p, q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hq_ne, hqS⟩ := Finset.mem_erase.mp hq
    exact (Nat.coprime_primes hpp (hS q hqS).1).mpr hq_ne.symm
  have hcop_rest : Nat.Coprime p ((2 * (2 ^ a * c)) * ∏ q ∈ S.erase p, q) :=
    (hcop_2.mul_right hcop_b).mul_right hcop_er
  intro hdvd
  have hprod : ∏ q ∈ S, q = p * ∏ q ∈ S.erase p, q :=
    (Finset.mul_prod_erase S id hpS).symm
  have hdvd' : p * p ∣ p * ((2 * (2 ^ a * c)) * ∏ q ∈ S.erase p, q) := by
    have h1 : p * p = p ^ 2 := (sq p).symm
    have h2 : (2 * (2 ^ a * c)) * ∏ q ∈ S, q =
        p * ((2 * (2 ^ a * c)) * ∏ q ∈ S.erase p, q) := by
      rw [hprod]
      ring
    rwa [h1, ← h2]
  have hdvd_rest : p ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S.erase p, q :=
    Nat.dvd_of_mul_dvd_mul_left hpp.pos hdvd'
  exact (hpp.coprime_iff_not_dvd.mp hcop_rest) hdvd_rest

lemma indeg_le_one {a c p : ℕ} {S : Finset ℕ} (ha5 : 5 ≤ a)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q)
    (hpS : p ∈ S) :
    (S.filter (fun r => p ∣ r + 1)).card ≤ 1 := by
  refine Finset.card_le_one_iff.mpr fun {r1 r2} hr1 hr2 => ?_
  by_contra hne
  obtain ⟨hr1S, hp1⟩ := Finset.mem_filter.mp hr1
  obtain ⟨hr2S, hp2⟩ := Finset.mem_filter.mp hr2
  have hr2_er : r2 ∈ S.erase r1 := Finset.mem_erase.mpr ⟨Ne.symm hne, hr2S⟩
  have hd1 : p ∣ 1 + r1 := by rwa [add_comm]
  have hd2 : p ∣ ∏ q ∈ S.erase r1, (1 + q) :=
    (show p ∣ 1 + r2 by rwa [add_comm]).trans
      (Finset.dvd_prod_of_mem (fun q => 1 + q) hr2_er)
  have hsq_prod : p ^ 2 ∣ ∏ q ∈ S, (1 + q) := by
    rw [sq, ← Finset.mul_prod_erase S (fun q => 1 + q) hr1S]
    exact mul_dvd_mul hd1 hd2
  have hsq_rhs : p ^ 2 ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by
    rw [← heq]
    exact hsq_prod.trans (dvd_mul_left _ _)
  exact not_sq_dvd_rhs ha5 hS hpS hsq_rhs

lemma branching_children_le_two_mul_leaves {S : Finset ℕ}
    (hindeg : ∀ p ∈ S, (S.filter (fun r => p ∣ r + 1)).card ≤ 1) :
    let L0 := S.filter (fun r => (S.filter (fun q => q ∣ r + 1)).card = 0)
    let B := S.filter (fun r => 2 ≤ (S.filter (fun q => q ∣ r + 1)).card)
    (S.filter (fun p => ∃ r ∈ B, p ∣ r + 1)).card ≤ 2 * L0.card := by
  intro L0 B
  let d : ℕ → ℕ := fun r => (S.filter (fun q => q ∣ r + 1)).card
  have hsub : S.filter (fun p => ∃ r ∈ B, p ∣ r + 1) ⊆
      B.biUnion (fun r => S.filter (fun q => q ∣ r + 1)) := by
    intro p hp
    obtain ⟨hpS, r, hrB, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨r, hrB, Finset.mem_filter.mpr ⟨hpS, hpr⟩⟩
  have hbch : (S.filter (fun p => ∃ r ∈ B, p ∣ r + 1)).card ≤ ∑ r ∈ B, d r :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hswap : ∑ r ∈ S, d r = ∑ p ∈ S, (S.filter (fun r => p ∣ r + 1)).card := by
    simp only [d, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_le : ∑ r ∈ S, d r ≤ S.card := by
    rw [hswap]
    calc ∑ p ∈ S, (S.filter (fun r => p ∣ r + 1)).card
        ≤ ∑ _p ∈ S, 1 := Finset.sum_le_sum hindeg
      _ = S.card := by simp
  have hpt : ∀ r ∈ S, (if 2 ≤ d r then d r else 0) + 2 ≤
      2 * d r + (if d r = 0 then 2 else 0) := by
    intro r _
    by_cases h0 : d r = 0
    · simp [h0]
    · by_cases h2 : 2 ≤ d r
      · simp only [h0, h2, ↓reduceIte, add_zero]
        omega
      · simp only [h0, h2, ↓reduceIte, zero_add, add_zero]
        omega
  have hsum_ineq := Finset.sum_le_sum hpt
  have hlhs : ∑ r ∈ S, ((if 2 ≤ d r then d r else 0) + 2) = (∑ r ∈ B, d r) + 2 * S.card := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp [B, d, mul_comm]
  have hrhs : ∑ r ∈ S, (2 * d r + (if d r = 0 then 2 else 0)) =
      2 * (∑ r ∈ S, d r) + 2 * L0.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    simp [L0, d, mul_comm]
  rw [hlhs, hrhs] at hsum_ineq
  omega

lemma unary_rapid_children_le_core {a c : ℕ} {S : Finset ℕ} (ha5 : 5 ≤ a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q) :
    let U1 := S.filter (fun r => (S.filter (fun q => q ∣ r + 1)).card = 1 ∧
      ∃ p ∈ S, p ∣ r + 1 ∧ p < ordCompl[2] (r + 1))
    (S.filter (fun p => ∃ r ∈ U1, p ∣ r + 1)).card ≤ c := by
  intro U1
  let ch : ℕ → Finset ℕ := fun r => S.filter (fun q => q ∣ r + 1)
  let w : ℕ → ℕ := fun r => ordCompl[2] (r + 1) / (∏ q ∈ ch r, q)
  have hU1_sub : U1 ⊆ S := Finset.filter_subset _ S
  have hUch_le : (S.filter (fun p => ∃ r ∈ U1, p ∣ r + 1)).card ≤ U1.card := by
    have hsub : S.filter (fun p => ∃ r ∈ U1, p ∣ r + 1) ⊆ U1.biUnion ch := by
      intro p hp
      obtain ⟨hpS, r, hrU, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨r, hrU, Finset.mem_filter.mpr ⟨hpS, hpr⟩⟩
    calc (S.filter (fun p => ∃ r ∈ U1, p ∣ r + 1)).card
        ≤ (U1.biUnion ch).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ U1, (ch r).card := Finset.card_biUnion_le
      _ = ∑ _r ∈ U1, 1 := Finset.sum_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2.1)
      _ = U1.card := by simp
  have h2_dvd_b : 2 ∣ 2 ^ a * c :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c
  have hw_props : ∀ r ∈ U1, 3 ≤ w r ∧ w r ∣ 1 + r ∧ ¬ 2 ∣ w r ∧
      ∀ s ∈ S, ¬ s ∣ w r := by
    intro r hrU
    obtain ⟨hrS, hcard1, p, hpS, hpr, hp_lt_oc⟩ := Finset.mem_filter.mp hrU
    obtain ⟨hpp, hp_ndvd⟩ := hS p hpS
    have hp_ne2 : p ≠ 2 := fun h => hp_ndvd (h ▸ h2_dvd_b)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ ch r := Finset.mem_filter.mpr ⟨hpS, hpr⟩
    have hx_eq : x = p := (Finset.mem_singleton.mp (hx ▸ hp_mem)).symm
    have hch_eq : ch r = {p} := hx_eq ▸ hx
    have hprod_ch : ∏ q ∈ ch r, q = p := by rw [hch_eq, Finset.prod_singleton]
    have hw_eq : w r = ordCompl[2] (r + 1) / p := by simp only [w, hprod_ch]
    have h_fac : 2 ^ (r + 1).factorization 2 * ordCompl[2] (r + 1) = r + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
    have hcop_p2 : Nat.Coprime p 2 := (Nat.coprime_primes hpp Nat.prime_two).mpr hp_ne2
    have hp_dvd_oc : p ∣ ordCompl[2] (r + 1) :=
      (hcop_p2.pow_right _).dvd_of_dvd_mul_left (h_fac.symm ▸ hpr)
    have hmul_w : p * w r = ordCompl[2] (r + 1) := by
      rw [hw_eq]
      exact Nat.mul_div_cancel' hp_dvd_oc
    have hw_dvd_oc : w r ∣ ordCompl[2] (r + 1) := ⟨p, by rw [mul_comm, hmul_w]⟩
    have hw_dvd_1r : w r ∣ 1 + r := by
      rw [add_comm]
      exact hw_dvd_oc.trans (Nat.ordCompl_dvd (r + 1) 2)
    have h2_ndvd_oc : ¬ 2 ∣ ordCompl[2] (r + 1) :=
      Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have h2_ndvd_w : ¬ 2 ∣ w r := fun h2w => h2_ndvd_oc (h2w.trans hw_dvd_oc)
    have hw_gt1 : 1 < w r := by
      by_contra! hle1
      have : p * w r ≤ p * 1 := Nat.mul_le_mul_left p hle1
      omega
    have hw_ge3 : 3 ≤ w r := by omega
    refine ⟨hw_ge3, hw_dvd_1r, h2_ndvd_w, ?_⟩
    intro s hsS hs_dvd_w
    by_cases hsp : s = p
    · subst hsp
      have hsq_oc : s ^ 2 ∣ ordCompl[2] (r + 1) := by
        rw [sq, ← hmul_w]
        exact mul_dvd_mul_left s hs_dvd_w
      have hsq_1r : s ^ 2 ∣ 1 + r := by
        rw [add_comm]
        exact hsq_oc.trans (Nat.ordCompl_dvd (r + 1) 2)
      have hsq_prod : s ^ 2 ∣ ∏ q ∈ S, (1 + q) :=
        hsq_1r.trans (Finset.dvd_prod_of_mem (fun q => 1 + q) hrS)
      have hsq_rhs : s ^ 2 ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by
        rw [← heq]
        exact hsq_prod.trans (dvd_mul_left _ _)
      exact not_sq_dvd_rhs ha5 hS hsS hsq_rhs
    · have hs_r1 : s ∣ r + 1 := hs_dvd_w.trans (hw_dvd_oc.trans (Nat.ordCompl_dvd (r + 1) 2))
      have hs_mem : s ∈ ch r := Finset.mem_filter.mpr ⟨hsS, hs_r1⟩
      rw [hch_eq, Finset.mem_singleton] at hs_mem
      exact hsp hs_mem
  have hdvd_rhs : (∏ r ∈ U1, w r) ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by
    have h1 : (∏ r ∈ U1, w r) ∣ ∏ r ∈ U1, (1 + r) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun r hr => (hw_props r hr).2.1)
    have h2 : (∏ r ∈ U1, (1 + r)) ∣ ∏ q ∈ S, (1 + q) :=
      Finset.prod_dvd_prod_of_subset U1 S (fun q => 1 + q) hU1_sub
    rw [← heq]
    exact (h1.trans h2).trans (dvd_mul_left _ _)
  have hcop_2 : Nat.Coprime (∏ r ∈ U1, w r) 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (hw_props r hr).2.2.1).symm
  have hcop_pow2 : Nat.Coprime (∏ r ∈ U1, w r) (2 * 2 ^ a) :=
    hcop_2.mul_right (hcop_2.pow_right a)
  have hcop_S : Nat.Coprime (∏ r ∈ U1, w r) (∏ s ∈ S, s) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro s hsS
    apply Nat.coprime_prod_left_iff.mpr
    intro r hrU
    exact ((hS s hsS).1.coprime_iff_not_dvd.mpr ((hw_props r hrU).2.2.2 s hsS)).symm
  have hrearr : (2 * (2 ^ a * c)) * ∏ q ∈ S, q = ((2 * 2 ^ a) * ∏ q ∈ S, q) * c := by ring
  rw [hrearr] at hdvd_rhs
  have hdvd_c : (∏ r ∈ U1, w r) ∣ c :=
    (hcop_pow2.mul_right hcop_S).dvd_of_dvd_mul_left hdvd_rhs
  have hprod_le_c : ∏ r ∈ U1, w r ≤ c := Nat.le_of_dvd hc.pos hdvd_c
  have hpow3_le : 3 ^ U1.card ≤ ∏ r ∈ U1, w r := by
    calc 3 ^ U1.card = ∏ _r ∈ U1, (3 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ r ∈ U1, w r := Finset.prod_le_prod' (fun r hr => (hw_props r hr).1)
  have hcard_lt : U1.card < 3 ^ U1.card := by
    calc U1.card < 2 ^ U1.card := Nat.lt_two_pow_self
      _ ≤ 3 ^ U1.card := Nat.pow_le_pow_left (by decide) U1.card
  omega

lemma non_mersenne_leaves_card_le_core {a c : ℕ} {S L : Finset ℕ} (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p)
    (hLS : L ⊆ S)
    (hL : ∀ p ∈ L, 1 < ordCompl[2] (1 + p) ∧ ∀ q ∈ S, ¬ q ∣ 1 + p) :
    L.card ≤ c := by
  have hdvd_rhs : (∏ p ∈ L, ordCompl[2] (1 + p)) ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
    have h1 : (∏ p ∈ L, ordCompl[2] (1 + p)) ∣ ∏ p ∈ L, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.ordCompl_dvd (1 + p) 2)
    have h2 : (∏ p ∈ L, (1 + p)) ∣ ∏ p ∈ S, (1 + p) :=
      Finset.prod_dvd_prod_of_subset L S (fun p => 1 + p) hLS
    rw [← hbal]
    exact (h1.trans h2).trans (dvd_mul_left _ _)
  have hcop_two : Nat.Coprime (∏ p ∈ L, ordCompl[2] (1 + p)) 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p _
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (show 1 + p ≠ 0 by omega))).symm
  have hcop_pow2 : Nat.Coprime (∏ p ∈ L, ordCompl[2] (1 + p)) (2 * 2 ^ a) :=
    hcop_two.mul_right (hcop_two.pow_right a)
  have hcop_S : Nat.Coprime (∏ p ∈ L, ordCompl[2] (1 + p)) (∏ q ∈ S, q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hqS
    apply Nat.coprime_prod_left_iff.mpr
    intro p hpL
    have hq := (hS q hqS).1
    exact (hq.coprime_iff_not_dvd.mpr fun h =>
      (hL p hpL).2 q hqS (h.trans (Nat.ordCompl_dvd (1 + p) 2))).symm
  have hrearr : (2 * (2 ^ a * c)) * ∏ p ∈ S, p = ((2 * 2 ^ a) * ∏ p ∈ S, p) * c := by ring
  rw [hrearr] at hdvd_rhs
  have hdvd_c : (∏ p ∈ L, ordCompl[2] (1 + p)) ∣ c :=
    (hcop_pow2.mul_right hcop_S).dvd_of_dvd_mul_left hdvd_rhs
  have hprod_le_c : ∏ p ∈ L, ordCompl[2] (1 + p) ≤ c := Nat.le_of_dvd hc.pos hdvd_c
  have hge3 : ∀ p ∈ L, 3 ≤ ordCompl[2] (1 + p) := by
    intro p hpL
    have hgt1 := (hL p hpL).1
    have hodd : Odd (ordCompl[2] (1 + p)) := by
      rw [Nat.odd_iff]
      by_contra h
      exact Nat.not_dvd_ordCompl Nat.prime_two (show 1 + p ≠ 0 by omega)
        (Nat.dvd_of_mod_eq_zero (by omega))
    obtain ⟨k, hk⟩ := hodd
    omega
  have hpow3_le : 3 ^ L.card ≤ ∏ p ∈ L, ordCompl[2] (1 + p) := by
    calc 3 ^ L.card = ∏ _p ∈ L, (3 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ L, ordCompl[2] (1 + p) := Finset.prod_le_prod' (fun p hp => hge3 p hp)
  have hcard_lt : L.card < 3 ^ L.card := by
    calc L.card < 2 ^ L.card := Nat.lt_two_pow_self
      _ ≤ 3 ^ L.card := Nat.pow_le_pow_left (by decide) L.card
  omega

lemma mersenne_exp_ge_three_and_odd {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hmer : ordCompl[2] (1 + q) = 1) :
    3 ≤ (1 + q).factorization 2 ∧ Odd ((1 + q).factorization 2) := by
  let e := (1 + q).factorization 2
  have h2e : 2 ^ e = 1 + q := by
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hmer, mul_one] at hfac
    exact hfac
  have he3 : 3 ≤ e := by
    by_contra! hlt
    interval_cases e <;> norm_num at h2e <;> omega
  have he_odd : Odd e := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2dvd : 2 ∣ e := by omega
    obtain ⟨m, hm⟩ := h2dvd
    have hm2 : 2 ≤ m := by omega
    have h2m_ge4 : 4 ≤ 2 ^ m := calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
    have hfactor : q = (2 ^ m - 1) * (2 ^ m + 1) := by
      have h1 : 1 ≤ 2 ^ m := by omega
      have h2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      rw [hm] at h2e
      zify [h1, h2] at h2e ⊢
      rw [mul_comm 2 m, pow_mul] at h2e
      linarith [show ((2 ^ m : ℤ) ^ 2 - 1) = ((2 ^ m : ℤ) - 1) * ((2 ^ m : ℤ) + 1) by ring]
    have hdvd_sub : 2 ^ m - 1 ∣ q := ⟨2 ^ m + 1, hfactor⟩
    rcases hq.eq_one_or_self_of_dvd (2 ^ m - 1) hdvd_sub with h1 | hself
    · omega
    · have hgt : 2 ^ m - 1 < (2 ^ m - 1) * (2 ^ m + 1) :=
        lt_mul_of_one_lt_right (by omega) (by omega)
      omega
  exact ⟨he3, he_odd⟩

lemma sum_odd_ge_three (E : Finset ℕ) (hE : ∀ e ∈ E, 3 ≤ e ∧ Odd e) :
    E.card ^ 2 + 2 * E.card ≤ ∑ e ∈ E, e := by
  induction E using Finset.induction_on_max with
  | empty => simp
  | insert m s hmax ih =>
    have hm_not : m ∉ s := fun hm => (hmax m hm).false
    have hm_mem : m ∈ insert m s := Finset.mem_insert_self m s
    have hm_prop : 3 ≤ m ∧ Odd m := hE m hm_mem
    have hs_prop : ∀ e ∈ s, 3 ≤ e ∧ Odd e := fun e he => hE e (Finset.mem_insert_of_mem he)
    have hih := ih hs_prop
    have hm_ge : 2 * s.card + 3 ≤ m := by
      have hsub : s.image (fun e => (e - 3) / 2) ⊆ Finset.range ((m - 3) / 2) := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        have he_lt := hmax e he
        obtain ⟨he3, ⟨k, hk⟩⟩ := hs_prop e he
        obtain ⟨j, hj⟩ := hm_prop.2
        exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun e => (e - 3) / 2) (s : Set ℕ) := by
        intro x hx y hy heq
        obtain ⟨hx3, ⟨kx, hkx⟩⟩ := hs_prop x hx
        obtain ⟨hy3, ⟨ky, hky⟩⟩ := hs_prop y hy
        dsimp only at heq
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
      obtain ⟨j, hj⟩ := hm_prop.2
      omega
    rw [Finset.card_insert_of_notMem hm_not, Finset.sum_insert hm_not]
    nlinarith

lemma mersenne_card_quad_bound {a c : ℕ} {S M : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hMS : M ⊆ S) (hM : ∀ q ∈ M, 3 < q ∧ ordCompl[2] (1 + q) = 1) :
    M.card ^ 2 + 2 * M.card ≤ a + 1 := by
  let f : ℕ → ℕ := fun q => (1 + q).factorization 2
  have hinj : Set.InjOn f (M : Set ℕ) := by
    intro x hx y hy hxy
    have hfx := Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2
    have hfy := Nat.ordProj_mul_ordCompl_eq_self (1 + y) 2
    rw [(hM x hx).2, mul_one] at hfx
    rw [(hM y hy).2, mul_one] at hfy
    have : 1 + x = 1 + y := by rw [← hfx, ← hfy]; exact congrArg (2 ^ ·) hxy
    omega
  have hE : ∀ e ∈ M.image f, 3 ≤ e ∧ Odd e := by
    intro e he
    obtain ⟨q, hqM, rfl⟩ := Finset.mem_image.mp he
    exact mersenne_exp_ge_three_and_odd (hS q (hMS hqM)).1 (hM q hqM).1 (hM q hqM).2
  have hsum_quad : M.card ^ 2 + 2 * M.card ≤ ∑ q ∈ M, f q := by
    have h := sum_odd_ge_three (M.image f) hE
    rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at h
    exact h
  have hdvd_prod : (∏ q ∈ M, (1 + q)) ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact (Finset.prod_dvd_prod_of_subset M S (fun q => 1 + q) hMS).trans (dvd_mul_left _ _)
  have hprodM_ne0 : (∏ q ∈ M, (1 + q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hprodS_ne0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hrhs_ne0 : 2 * (2 ^ a * c) * (∏ p ∈ S, p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0
  have hval_le := (Nat.factorization_le_iff_dvd hprodM_ne0 hrhs_ne0).mpr hdvd_prod 2
  have hlhs_val : (∏ q ∈ M, (1 + q)).factorization 2 = ∑ q ∈ M, f q := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2S : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro hd
    obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hd
    have hp2 : p = 2 := ((hS p hp).1.dvd_iff_eq Nat.prime_two.ne_one).mp h2p
    subst hp2
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hrhs_val : (2 * (2 ^ a * c) * (∏ p ∈ S, p)).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0,
      Nat.factorization_mul (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'),
      Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.factorization_eq_zero_of_not_dvd h2S]
    omega
  rw [hlhs_val, hrhs_val] at hval_le
  exact hsum_quad.trans hval_le

/-- Even-exponent (`Even a`, `¬ 3 ∣ 2 ^ a + 1`) Mersenne-sink bound for strictly deficient
multi-prime odd powerful cores (`σ < 2 * c`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ K1 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1)
      5 ≤ a → Even a → ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      M.card ^ 2 + 2 * M.card ≤ a + 1 →
      (∀ q ∈ M, q % 8 = 7 ∧ ¬ q ∣ 2 ^ a + 1) →
      M.card ≤ K1

/-- Odd-exponent (`Odd a`, `3 ∣ 2 ^ a + 1`, `3 ∣ c ∨ 3 ∈ S`) Mersenne-sink bound for strictly
deficient multi-prime odd powerful cores (`σ < 2 * c`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ∃ K2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1)
      5 ≤ a → Odd a → 3 ∣ 2 ^ a + 1 → (3 ∣ c ∨ 3 ∈ S) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      M.card ^ 2 + 2 * M.card ≤ a + 1 →
      (∀ q ∈ M, q % 8 = 7 ∧ ¬ q ∣ 2 ^ a + 1) →
      M.card ≤ K2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 c hc_odd hc_pow hc_card hc225
  set σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  by_cases hdef : σ < 2 * c
  · obtain ⟨K1, hK1⟩ := h1 c hc_odd hc_pow hc_card hc225 hdef
    obtain ⟨K2, hK2⟩ := h2 c hc_odd hc_pow hc_card hc225 hdef
    refine ⟨c + 2 * (1 + c + max K1 K2), ?_⟩
    intro a S b u ha5 hS4 hSsub hSprime heq hbal2
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc_odd ha5
    have hbal' : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
      simpa only [b, hu] using heq
    set M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1)
    have hM_quad : M.card ^ 2 + 2 * M.card ≤ a + 1 :=
      mersenne_card_quad_bound (by omega : 0 < a) hc_odd hSprime heq
        (Finset.filter_subset _ S) (fun q hq => (Finset.mem_filter.mp hq).2)
    have hM_mod : ∀ q ∈ M, q % 8 = 7 ∧ ¬ q ∣ 2 ^ a + 1 := by
      intro q hqM
      obtain ⟨hqS, hq3, hmer⟩ := Finset.mem_filter.mp hqM
      have hqp : q.Prime := (hSprime q hqS).1
      obtain ⟨he3, _⟩ := mersenne_exp_ge_three_and_odd hqp hq3 hmer
      have h8dvd : 8 ∣ 1 + q := by
        have h23 : 2 ^ 3 ∣ 1 + q :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr he3
        simpa using h23
      have hq7 : q % 8 = 7 := by omega
      exact ⟨hq7, seed_not_seven hqp hq7⟩
    have hM_le : M.card ≤ max K1 K2 := by
      rcases Nat.even_or_odd a with ha_even | ha_odd
      · exact (hK1 a S ha5 ha_even (not_three_dvd_two_pow_add_one_of_even ha_even)
          hS4 hSsub hSprime heq hbal2 hM_quad hM_mod).trans (le_max_left _ _)
      · rcases three_dvd_core_or_mem_of_odd ha_odd (fun p hp => (hSprime p hp).1) hbal' with
          ⟨h3c, h3s⟩ | ⟨h3S, h3s⟩
        · exact (hK2 a S ha5 ha_odd h3s (Or.inl h3c)
            hS4 hSsub hSprime heq hbal2 hM_quad hM_mod).trans (le_max_right _ _)
        · exact (hK2 a S ha5 ha_odd h3s (Or.inr h3S)
            hS4 hSsub hSprime heq hbal2 hM_quad hM_mod).trans (le_max_right _ _)
    let L0 := S.filter (fun r => (S.filter (fun q => q ∣ r + 1)).card = 0)
    let Lnm := S.filter (fun p => 1 < ordCompl[2] (1 + p) ∧ ∀ q ∈ S, ¬ q ∣ 1 + p)
    have hLnm_le : Lnm.card ≤ c :=
      non_mersenne_leaves_card_le_core hc_odd hSprime heq (Finset.filter_subset _ S)
        (fun p hp => (Finset.mem_filter.mp hp).2)
    have hL0_sub : L0 ⊆ (({3} : Finset ℕ) ∪ Lnm) ∪ M := by
      intro r hrL0
      obtain ⟨hrS, hdeg0⟩ := Finset.mem_filter.mp hrL0
      have hno : ∀ q ∈ S, ¬ q ∣ 1 + r := by
        intro q hqS hqr
        have hpos : 0 < (S.filter (fun x => x ∣ r + 1)).card :=
          Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqS, by rwa [add_comm] at hqr⟩⟩
        omega
      have hr3le : 3 ≤ r := (Finset.mem_Icc.mp (hSsub hrS)).1
      by_cases hr3 : r = 3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hr3))
      · have hoc_pos : 0 < ordCompl[2] (1 + r) := Nat.ordCompl_pos 2 (by omega)
        by_cases hmer : ordCompl[2] (1 + r) = 1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrS, by omega, hmer⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hrS, by omega, hno⟩))
    have hL0_le : L0.card ≤ 1 + c + max K1 K2 := by
      calc L0.card
          ≤ ((({3} : Finset ℕ) ∪ Lnm) ∪ M).card := Finset.card_le_card hL0_sub
        _ ≤ (({3} : Finset ℕ) ∪ Lnm).card + M.card := Finset.card_union_le _ _
        _ ≤ ({3} : Finset ℕ).card + Lnm.card + M.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 1 + c + max K1 K2 := by
            rw [Finset.card_singleton]
            omega
    let B := S.filter (fun r => 2 ≤ (S.filter (fun q => q ∣ r + 1)).card)
    let U1 := S.filter (fun r => (S.filter (fun q => q ∣ r + 1)).card = 1 ∧
      ∃ p ∈ S, p ∣ r + 1 ∧ p < ordCompl[2] (r + 1))
    let Bch := S.filter (fun p => ∃ r ∈ B, p ∣ r + 1)
    let Uch := S.filter (fun p => ∃ r ∈ U1, p ∣ r + 1)
    have hBch_le : Bch.card ≤ 2 * L0.card :=
      branching_children_le_two_mul_leaves (fun p hp => indeg_le_one ha5 hSprime heq hp)
    have hUch_le : Uch.card ≤ c :=
      unary_rapid_children_le_core ha5 hc_odd hSprime heq
    set S22 := S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
      p < ordCompl[2] (r + 1))
    have hS22_sub : S22 ⊆ Uch ∪ Bch := by
      intro p hp22
      obtain ⟨hpS, r, hrS, _, hpr, hp_lt⟩ := Finset.mem_filter.mp hp22
      have hpos : 1 ≤ (S.filter (fun q => q ∣ r + 1)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpr⟩⟩
      by_cases h2le : 2 ≤ (S.filter (fun q => q ∣ r + 1)).card
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpS, r, Finset.mem_filter.mpr ⟨hrS, h2le⟩, hpr⟩)
      · have h1eq : (S.filter (fun q => q ∣ r + 1)).card = 1 := by omega
        exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hpS, r,
            Finset.mem_filter.mpr ⟨hrS, h1eq, p, hpS, hpr, hp_lt⟩, hpr⟩)
    calc S22.card
        ≤ (Uch ∪ Bch).card := Finset.card_le_card hS22_sub
      _ ≤ Uch.card + Bch.card := Finset.card_union_le _ _
      _ ≤ c + 2 * L0.card := add_le_add hUch_le hBch_le
      _ ≤ c + 2 * (1 + c + max K1 K2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 hL0_le) c
  · refine ⟨0, ?_⟩
    intro a S b u ha5 _ _ hSprime heq _
    have hu : u = (2 ^ a + 1) * σ := u_eq_seed_mul_sigma hc_odd ha5
    have hbal' : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
      simpa only [b, hu] using heq
    exact (hdef (core_deficient hc_odd.pos (fun p hp => (hSprime p hp).1.pos) hbal')).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1
