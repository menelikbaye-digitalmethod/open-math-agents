import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Half-Order Divisibility and Smooth-Leaf / Chain-Height Decomposition for Reciprocal Chains

For `H3` of `Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R1.H3.R1.H2.R1`, we prove unconditionally:
1. `reciprocal_root_half_order`: `orderOf (q : ZMod t) = 2 * d` for `d ∣ n.factorization q` with
   `Odd (n.factorization q / d)`, `q + 1 ≤ 2 * d ≤ 2 * n.factorization q`, `2 * d ∣ t - 1`, and
   `2 * t ∣ 1 + q ^ d` (forcing `Q = ∅` whenever `2 * n.factorization q ≤ q`).
2. `bottom_leaf_dichotomy` & `small_simple_parents_card_le`: descending in `S_{> q^q}` reaches a
   leaf `w` whose shift `w + 1` either has a small simple factor `s ≤ q ^ q` (`≤ q ^ q + 1` in
   total) or is completely `{2} ∪ R`-smooth.
3. `unique_chain_endpoint`: `(w, m)` uniquely determines the `m`-step simple ancestor of `w`,
   giving `Q.card ≤ (q ^ q + 1 + K₁) * K₂`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1_H3_R1

open Finset Classical
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1 hiding H1 H2 H3 main

/-- `{2} ∪ R`-smooth bottom leaves `w ∈ S` above `q ^ q` ascending through a large `q`-donor to a
top-level prime `t ∈ S` seeded by `1 + q ^ d` (`orderOf (q : ZMod t) = 2 * d`, `d ∣ v_q(n)`). -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let W := S.filter (fun w => q ^ q < w ∧ (w + 1 ∣ 2 * n) ∧
      (∀ r : ℕ, r.Prime → r ∣ w + 1 → r = 2 ∨ r ∈ R) ∧
      ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧
        (∃ d : ℕ, d ∣ n.factorization q ∧ Odd (n.factorization q / d) ∧
          orderOf (q : ZMod t) = 2 * d ∧ q + 1 ≤ 2 * d ∧ 2 * d ∣ t - 1 ∧ 2 * t ∣ 1 + q ^ d) ∧
        2 * t ∣ 1 + q ^ n.factorization q ∧ 2 ^ ((n.factorization q).factorization 2 + 1) ∣ t - 1 ∧
        2 * q ^ q < t ∧ ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = w ∧ f k = t ∧
          2 ^ k * (w - 1) ≤ t - 1 ∧ (∃ j < k, q ∣ f j + 1 ∧ q ^ q < f j) ∧
          (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1))
    4 ≤ S.card → q ∈ R → 5 ≤ n.factorization 2 → S.card ≤ n.factorization 2 →
      2 ≤ n.factorization q → q + 1 ≤ 2 * n.factorization q →
      2 * (∑ w ∈ W, (w - 1)) + 1 ≤ q ^ n.factorization q → W.card ≤ K

/-- Uniform chain-height bound for ascending simple chains from a bottom leaf `w ∈ S` above `q ^ q`
through a large `q`-donor to a top-level prime `t ∈ S` seeded by `1 + q ^ d`. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → q ∈ R → 5 ≤ n.factorization 2 → S.card ≤ n.factorization 2 →
      2 ≤ n.factorization q → q + 1 ≤ 2 * n.factorization q →
      ∀ w ∈ S, q ^ q < w → ¬(∃ c ∈ S, q ^ q < c ∧ c ∣ w + 1) →
        ((∃ s ∈ S, s ≤ q ^ q ∧ s ∣ w + 1) ∨
          ((w + 1 ∣ 2 * n) ∧ ∀ r : ℕ, r.Prime → r ∣ w + 1 → r = 2 ∨ r ∈ R)) →
        ∀ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) →
          (∃ d : ℕ, d ∣ n.factorization q ∧ Odd (n.factorization q / d) ∧
            orderOf (q : ZMod t) = 2 * d ∧ q + 1 ≤ 2 * d ∧ 2 * d ∣ t - 1 ∧ 2 * t ∣ 1 + q ^ d) →
          2 * t ∣ 1 + q ^ n.factorization q →
          2 ^ ((n.factorization q).factorization 2 + 1) ∣ t - 1 → 2 * q ^ q < t →
          ∀ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k → k + 1 ≤ S.card → f 0 = w → f k = t →
            2 ^ k * (w - 1) ≤ t - 1 → (∃ j < k, q ∣ f j + 1 ∧ q ^ q < f j) →
            (∀ i ≤ k, f i ∈ S) → (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1) → k ≤ K

lemma mem_repeated_props {n q : ℕ} (hn : 0 < n)
    (hqR : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :
    q.Prime ∧ q ≠ 2 ∧ 3 ≤ q ∧ 2 ≤ n.factorization q := by
  obtain ⟨hqm, hq2, hqe1⟩ := Finset.mem_filter.mp hqR
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqm
  have := hqp.factorization_pos_of_dvd hn.ne' hqd; have := hqp.two_le; exact ⟨hqp, hq2, by omega, by omega⟩

lemma even_half_of_dvd_two_mul_not_dvd {o e : ℕ} (he : e ≠ 0) (hdvd2 : o ∣ 2 * e) (hndvd : ¬(o ∣ e)) :
    ∃ d : ℕ, 0 < d ∧ o = 2 * d ∧ d ∣ e ∧ Odd (e / d) := by
  have h2o : 2 ∣ o := by
    by_contra hnot; exact hndvd (((Nat.prime_two.coprime_iff_not_dvd.mpr hnot).symm).dvd_of_dvd_mul_left hdvd2)
  obtain ⟨d, rfl⟩ := h2o; obtain ⟨m, hm⟩ := hdvd2
  have he_eq : e = d * m := mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0) (by rw [hm, mul_assoc])
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => he (by rw [he_eq, h0, zero_mul])
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; rintro ⟨u, rfl⟩; exact hndvd ⟨u, by rw [he_eq]; ring⟩
  refine ⟨d, hd_pos, rfl, ⟨m, he_eq⟩, ?_⟩; rw [he_eq, Nat.mul_div_cancel_left m hd_pos]; exact hm_odd

theorem reciprocal_root_half_order {t q e : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hq : q.Prime)
    (hq2 : q ≠ 2) (he : e ≠ 0) (hdvd : 2 * t ∣ 1 + q ^ e) (hord_gt : q < orderOf (q : ZMod t)) :
    ∃ d : ℕ, d ∣ e ∧ Odd (e / d) ∧ orderOf (q : ZMod t) = 2 * d ∧
      q + 1 ≤ 2 * d ∧ q + 1 ≤ 2 * e ∧ 2 * d ∣ t - 1 ∧ 2 * t ∣ 1 + q ^ d := by
  let : Fact t.Prime := ⟨ht⟩
  have ht_dvd : t ∣ q ^ e + 1 := by simpa [Nat.add_comm] using (dvd_mul_left t 2).trans hdvd
  have hcast : ((q ^ e + 1 : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff (q ^ e + 1) t).mpr ht_dvd
  have hq_pow_e : (q : ZMod t) ^ e = -1 := by push_cast at hcast; linear_combination hcast
  have hq_nz : (q : ZMod t) ≠ 0 := fun h0 => by
    rw [h0, zero_pow he] at hq_pow_e; exact one_ne_zero (neg_eq_zero.mp hq_pow_e.symm)
  have hdvd2e : orderOf (q : ZMod t) ∣ 2 * e :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [Nat.mul_comm 2 e, pow_mul, hq_pow_e]; ring)
  have hndvd_e : ¬(orderOf (q : ZMod t) ∣ e) := by
    rw [orderOf_dvd_iff_pow_eq_one, hq_pow_e]; exact zmod_neg_one_ne_one ht ht2
  obtain ⟨d, hd_pos, hord_eq, hd_e, hm_odd⟩ := even_half_of_dvd_two_mul_not_dvd he hdvd2e hndvd_e
  have hd_le_e : d ≤ e := Nat.le_of_dvd (Nat.pos_of_ne_zero he) hd_e
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hq1_le_2d : q + 1 ≤ 2 * d := by obtain ⟨a, ha⟩ := hq_odd; omega
  have h2d_dvd_sub : 2 * d ∣ t - 1 := by rw [← hord_eq]; exact ZMod.orderOf_dvd_card_sub_one hq_nz
  have hsq : ((q : ZMod t) ^ d) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm d 2, ← hord_eq, pow_orderOf_eq_one]
  have hqd_neg : (q : ZMod t) ^ d = -1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · exfalso; have hdvd_d : orderOf (q : ZMod t) ∣ d := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [hord_eq] at hdvd_d; have := Nat.le_of_dvd hd_pos hdvd_d; omega
    · exact hneg
  have hcast_d : ((1 + q ^ d : ℕ) : ZMod t) = 0 := by push_cast; rw [hqd_neg]; ring
  have ht_dvd_d : t ∣ 1 + q ^ d := (ZMod.natCast_eq_zero_iff (1 + q ^ d) t).mp hcast_d
  have h2_dvd_d : 2 ∣ 1 + q ^ d := (odd_one.add_odd hq_odd.pow).two_dvd
  exact ⟨d, hd_e, hm_odd, hord_eq, hq1_le_2d, by omega, h2d_dvd_sub,
    ((Nat.coprime_primes Nat.prime_two ht).mpr ht2.symm).mul_dvd_of_dvd_of_dvd h2_dvd_d ht_dvd_d⟩

lemma reaches_bottom_in_subset {n : ℕ} (hn : 0 < n) :
    let S := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1)
    ∀ (B : Finset ℕ), B ⊆ S → ∀ m p : ℕ, p ≤ m → p ∈ B →
      ∃ w ∈ B, ¬(∃ c ∈ B, c ∣ w + 1) ∧ ∃ (d : ℕ) (g : ℕ → ℕ), g 0 = w ∧ g d = p ∧
        (∀ i ≤ d, g i ∈ B) ∧ (∀ i < d, 2 * g i ≤ g (i + 1) + 1 ∧ g i ∣ g (i + 1) + 1) := by
  intro S B hBS m; induction m with
  | zero => intro p hp0 hpB; have := (mem_simple_props hn (hBS hpB)).2.2.1; omega
  | succ m ih =>
    intro p hpm hpB; by_cases hex : ∃ c ∈ B, c ∣ p + 1
    · obtain ⟨c, hcB, hcp⟩ := hex
      have hpS : p ∈ S := hBS hpB; have hcS : c ∈ S := hBS hcB
      have hedge := DonorSources.simple_edge hpS hcS ⟨(Finset.mem_filter.mp hpS).1, by
        rw [(Finset.mem_filter.mp hpS).2.2, pow_one, Nat.add_comm]; exact hcp⟩
      have hc3 := (mem_simple_props hn hcS).2.2.1
      obtain ⟨w, hwB, hmin, d', g', hg0, hgd, hgmem, hgstep⟩ := ih c (by omega) hcB
      let g : ℕ → ℕ := fun i => if i ≤ d' then g' i else p
      refine ⟨w, hwB, hmin, d' + 1, g, by dsimp [g]; exact hg0,
        by dsimp [g]; rw [if_neg (by omega : ¬(d' + 1 ≤ d'))], fun i _ => ?_, fun i hi => ?_⟩
      · dsimp [g]; by_cases hid : i ≤ d'
        · rw [if_pos hid]; exact hgmem i hid
        · rw [if_neg hid]; exact hpB
      · dsimp [g]; by_cases hid : i < d'
        · rw [if_pos (by omega : i ≤ d'), if_pos (by omega : i + 1 ≤ d')]; exact hgstep i hid
        · have hieq : i = d' := by omega
          subst hieq; rw [if_pos (le_refl i), if_neg (by omega : ¬(i + 1 ≤ i)), hgd]; exact hedge
    · exact ⟨p, hpB, hex, 0, fun _ => p, rfl, rfl, fun _ _ => hpB, fun _ hi => by omega⟩

lemma concat_chains {S : Finset ℕ} {w p t : ℕ} (hS3 : ∀ x ∈ S, 3 ≤ x) {m : ℕ} {g : ℕ → ℕ}
    (hg0 : g 0 = w) (hgm : g m = p) (hgmem : ∀ i ≤ m, g i ∈ S)
    (hgstep : ∀ i < m, 2 * g i ≤ g (i + 1) + 1 ∧ g i ∣ g (i + 1) + 1) {k : ℕ} {f : ℕ → ℕ}
    (hk1 : 1 ≤ k) (hf0 : f 0 = p) (hfk : f k = t) (hfmem : ∀ i ≤ k, f i ∈ S)
    (hfstep : ∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1) :
    ∃ h : ℕ → ℕ, 1 ≤ m + k ∧ m + k + 1 ≤ S.card ∧ h 0 = w ∧ h m = p ∧ h (m + k) = t ∧
      2 ^ (m + k) * (w - 1) ≤ t - 1 ∧ (∀ i ≤ m + k, h i ∈ S) ∧
      (∀ i < m + k, 2 * h i ≤ h (i + 1) + 1 ∧ h i ∣ h (i + 1) + 1) := by
  let h : ℕ → ℕ := fun i => if i ≤ m then g i else f (i - m)
  have hh0 : h 0 = w := by dsimp [h]; exact hg0
  have hhm : h m = p := by dsimp [h]; rw [if_pos (le_refl m), hgm]
  have hhend : h (m + k) = t := by dsimp [h]; rw [if_neg (by omega : ¬(m + k ≤ m)), show m + k - m = k by omega, hfk]
  have hhmem : ∀ i ≤ m + k, h i ∈ S := fun i hi => by
    dsimp [h]; by_cases him : i ≤ m
    · rw [if_pos him]; exact hgmem i him
    · rw [if_neg him]; exact hfmem (i - m) (by omega)
  have hhstep : ∀ i < m + k, 2 * h i ≤ h (i + 1) + 1 ∧ h i ∣ h (i + 1) + 1 := fun i hi => by
    dsimp [h]; by_cases him : i < m
    · rw [if_pos (by omega : i ≤ m), if_pos (by omega : i + 1 ≤ m)]; exact hgstep i him
    · by_cases hieq : i = m
      · subst hieq; rw [if_pos (le_refl i), if_neg (by omega : ¬(i + 1 ≤ i)), show i + 1 - i = 1 by omega, hgm, ← hf0]
        exact hfstep 0 hk1
      · rw [if_neg (by omega : ¬(i ≤ m)), if_neg (by omega : ¬(i + 1 ≤ m)), show i + 1 - m = (i - m) + 1 by omega]
        exact hfstep (i - m) (by omega)
  have hpow : 2 ^ (m + k) * (w - 1) ≤ t - 1 := by simpa [hh0, hhend] using chain_pow_two_mul_le fun i hi => (hhstep i hi).1
  exact ⟨h, by omega, chain_length_le_card hS3 hhmem fun i hi => (hhstep i hi).1, hh0, hhm, hhend, hpow, hhmem, hhstep⟩

theorem bottom_leaf_dichotomy {n q w : ℕ} (hn : 0 < n)
    (E : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)) = 2 * n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    w ∈ S → ¬(∃ c ∈ S, q ^ q < c ∧ c ∣ w + 1) → (∃ s ∈ S, s ≤ q ^ q ∧ s ∣ w + 1) ∨
      ((w + 1 ∣ 2 * n) ∧ ∀ r : ℕ, r.Prime → r ∣ w + 1 → r = 2 ∨ r ∈ R) := by
  intro S R hwS hmin; by_cases hsm : ∃ s ∈ S, s ≤ q ^ q ∧ s ∣ w + 1
  · exact Or.inl hsm
  · obtain ⟨hwm, _, hwe1⟩ := Finset.mem_filter.mp hwS
    have hw1_dvd_2n : w + 1 ∣ 2 * n := by
      have hd := Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hwm
      rw [hwe1, pow_one, Nat.add_comm, E] at hd; exact hd
    refine Or.inr ⟨hw1_dvd_2n, fun r hrp hrd => ?_⟩
    rcases hrp.dvd_mul.mp (hrd.trans hw1_dvd_2n) with hr2 | hrn
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hr2)
    · by_cases heq2 : r = 2
      · exact Or.inl heq2
      · have hrm : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn.ne'⟩
        by_cases hre1 : n.factorization r = 1
        · exfalso; have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hrm, heq2, hre1⟩
          by_cases hr_gt : q ^ q < r
          · exact hmin ⟨r, hrS, hr_gt, hrd⟩
          · exact hsm ⟨r, hrS, by omega, hrd⟩
        · exact Or.inr (Finset.mem_filter.mpr ⟨hrm, heq2, hre1⟩)

lemma small_simple_parents_card_le {n q : ℕ}
    (E : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)) = 2 * n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (S.filter (fun w => ∃ s ∈ S, s ≤ q ^ q ∧ s ∣ w + 1)).card ≤ q ^ q + 1 := by
  intro S; let S_sm := S.filter (fun s => s ≤ q ^ q); let M_sm := S.filter (fun w => ∃ s ∈ S, s ≤ q ^ q ∧ s ∣ w + 1)
  have hex : ∀ w ∈ M_sm, ∃ s ∈ S_sm, s ∣ w + 1 := fun w hw => by
    obtain ⟨_, s, hsS, hs_le, hsw⟩ := Finset.mem_filter.mp hw; exact ⟨s, Finset.mem_filter.mpr ⟨hsS, hs_le⟩, hsw⟩
  let φ : ℕ → ℕ := fun w => if h : w ∈ M_sm then Classical.choose (hex w h) else 0
  have hφ_spec : ∀ w (hw : w ∈ M_sm), φ w ∈ S_sm ∧ φ w ∣ w + 1 := fun w hw => by
    dsimp [φ]; rw [dif_pos hw]; exact Classical.choose_spec (hex w hw)
  have hinj : Set.InjOn φ M_sm := fun w₁ hw₁ w₂ hw₂ heq => by
    have h₁ := hφ_spec w₁ hw₁; have h₂ := hφ_spec w₂ hw₂
    have hsS := (Finset.mem_filter.mp h₁.1).1
    have hw₁S := (Finset.mem_filter.mp hw₁).1; have hw₂S := (Finset.mem_filter.mp hw₂).1
    have hd₂ : φ w₁ ∣ w₂ + 1 := by rw [heq]; exact h₂.2
    obtain ⟨r, _, huniq⟩ := DonorSources.unique_source hsS E
    have hr₁ := huniq w₁ ⟨(Finset.mem_filter.mp hw₁S).1, by simpa [(Finset.mem_filter.mp hw₁S).2.2, Nat.add_comm] using h₁.2⟩
    have hr₂ := huniq w₂ ⟨(Finset.mem_filter.mp hw₂S).1, by simpa [(Finset.mem_filter.mp hw₂S).2.2, Nat.add_comm] using hd₂⟩
    exact hr₁.trans hr₂.symm
  have hsub_img : M_sm.image φ ⊆ Finset.range (q ^ q + 1) := fun s hs => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    have := (Finset.mem_filter.mp (hφ_spec w hw).1).2; exact Finset.mem_range.mpr (by omega)
  calc M_sm.card = (M_sm.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (q ^ q + 1)).card := Finset.card_le_card hsub_img
    _ = q ^ q + 1 := Finset.card_range (q ^ q + 1)

lemma unique_chain_endpoint {n : ℕ} (E : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)) = 2 * n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ m : ℕ, ∀ f₁ f₂ : ℕ → ℕ, f₁ 0 = f₂ 0 → (∀ i ≤ m, f₁ i ∈ S) → (∀ i < m, f₁ i ∣ f₁ (i + 1) + 1) →
      (∀ i ≤ m, f₂ i ∈ S) → (∀ i < m, f₂ i ∣ f₂ (i + 1) + 1) → f₁ m = f₂ m := by
  intro S m; induction m with
  | zero => intro _ _ h0 _ _ _ _; exact h0
  | succ m ih =>
    intro f₁ f₂ h0 hf₁S hf₁d hf₂S hf₂d
    have hprev := ih f₁ f₂ h0 (fun i hi => hf₁S i (by omega)) (fun i hi => hf₁d i (by omega))
      (fun i hi => hf₂S i (by omega)) (fun i hi => hf₂d i (by omega))
    have hmS := hf₁S m (by omega); have h₁nextS := hf₁S (m + 1) le_rfl
    have h₂nextS := hf₂S (m + 1) le_rfl; have hd₁ := hf₁d m (Nat.lt_succ_self m)
    have hd₂ : f₁ m ∣ f₂ (m + 1) + 1 := by rw [hprev]; exact hf₂d m (Nat.lt_succ_self m)
    obtain ⟨r, _, huniq⟩ := DonorSources.unique_source hmS E
    have hr₁ := huniq (f₁ (m + 1)) ⟨(Finset.mem_filter.mp h₁nextS).1, by simpa [(Finset.mem_filter.mp h₁nextS).2.2, Nat.add_comm] using hd₁⟩
    have hr₂ := huniq (f₂ (m + 1)) ⟨(Finset.mem_filter.mp h₂nextS).1, by simpa [(Finset.mem_filter.mp h₂nextS).2.2, Nat.add_comm] using hd₂⟩
    exact hr₁.trans hr₂.symm

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 q; obtain ⟨K₁, hK₁⟩ := h1 q; obtain ⟨K₂, hK₂⟩ := h2 q
  refine ⟨(q ^ q + 1 + K₁) * K₂, ?_⟩; intro n hn S R Q hS4 hqR h5 hScard _ _
  by_cases hQne : Q.Nonempty
  · obtain ⟨hpos, hbal⟩ := unitary_balance hn; obtain ⟨hqp, hq2, _, h2_le_vq⟩ := mem_repeated_props hpos hqR
    have hvq_ne : n.factorization q ≠ 0 := by omega
    obtain ⟨p₀, hp₀Q⟩ := hQne; obtain ⟨_, _, t₀, ht₀S, _, ht₀_dvd, hord₀_gt, _⟩ := Finset.mem_filter.mp hp₀Q
    obtain ⟨ht₀p, ht₀2, _, _⟩ := mem_simple_props hpos ht₀S
    obtain ⟨_, _, _, _, _, hq1_le_2vq, _, _⟩ := reciprocal_root_half_order ht₀p ht₀2 hqp hq2 hvq_ne ht₀_dvd hord₀_gt
    let S_big := S.filter (fun x => q ^ q < x); let M_sm := S.filter (fun w => ∃ s ∈ S, s ≤ q ^ q ∧ s ∣ w + 1)
    let W := S.filter (fun w => q ^ q < w ∧ (w + 1 ∣ 2 * n) ∧ (∀ r : ℕ, r.Prime → r ∣ w + 1 → r = 2 ∨ r ∈ R) ∧
      ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧
        (∃ d : ℕ, d ∣ n.factorization q ∧ Odd (n.factorization q / d) ∧
          orderOf (q : ZMod t) = 2 * d ∧ q + 1 ≤ 2 * d ∧ 2 * d ∣ t - 1 ∧ 2 * t ∣ 1 + q ^ d) ∧
        2 * t ∣ 1 + q ^ n.factorization q ∧ 2 ^ ((n.factorization q).factorization 2 + 1) ∣ t - 1 ∧
        2 * q ^ q < t ∧ ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = w ∧ f k = t ∧
          2 ^ k * (w - 1) ≤ t - 1 ∧ (∃ j < k, q ∣ f j + 1 ∧ q ^ q < f j) ∧
          (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1))
    have hM_card : M_sm.card ≤ q ^ q + 1 := small_simple_parents_card_le hbal
    have hW_sum : 2 * (∑ w ∈ W, (w - 1)) + 1 ≤ q ^ n.factorization q := by
      let U_q := S.filter (fun t => ¬(∃ u ∈ S, t ∣ u + 1) ∧ 2 * t ∣ 1 + q ^ n.factorization q)
      have hUqS : U_q ⊆ S := Finset.filter_subset _ S
      have htel := simple_forest_telescoping hpos hbal U_q hUqS fun t ht => (Finset.mem_filter.mp ht).2.1
      let W_q := S.filter (fun p => ∃ t ∈ U_q, ∃ (k : ℕ) (f : ℕ → ℕ),
        f 0 = p ∧ f k = t ∧ (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, f i ∣ f (i + 1) + 1))
      have hWWq : W ⊆ W_q \ U_q := fun w hw => by
        obtain ⟨hwS, _, _, _, t, htS, htop, _, htq, _, _, k, f, hk1, _, hf0, hfk, _, _, hfmem, hfstep⟩ := Finset.mem_filter.mp hw
        have htUq : t ∈ U_q := Finset.mem_filter.mpr ⟨htS, htop, htq⟩
        have hw_not_Uq : w ∉ U_q := fun hwUq => (Finset.mem_filter.mp hwUq).2.1 ⟨f 1, hfmem 1 hk1, by simpa [hf0] using (hfstep 0 hk1).2⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwS, t, htUq, k, f, hf0, hfk, hfmem, fun i hi => (hfstep i hi).2⟩, hw_not_Uq⟩
      have h2_dvd : 2 ∣ 1 + q ^ n.factorization q := (odd_one.add_odd (hqp.odd_of_ne_two hq2).pow).two_dvd
      have hdvd := two_mul_prod_odd_primes_dvd h2_dvd fun t ht => by
        obtain ⟨htp, ht2, _, _⟩ := mem_simple_props hpos (hUqS ht)
        exact ⟨htp, ht2, (dvd_mul_left t 2).trans (Finset.mem_filter.mp ht).2.2⟩
      exact twice_add_one_le_of_chain (Finset.sum_le_sum_of_subset_of_nonneg hWWq fun _ _ _ => Nat.zero_le _) htel
        (sum_sub_one_add_one_le_prod fun t ht => (mem_simple_props hpos (hUqS ht)).2.2.1) (Nat.le_of_dvd (by positivity) hdvd)
    have hW_card : W.card ≤ K₁ := hK₁ n hn hS4 hqR h5 hScard h2_le_vq hq1_le_2vq hW_sum
    have hS3 : ∀ x ∈ S, 3 ≤ x := fun x hx => (mem_simple_props hpos hx).2.2.1
    have hex_pair : ∀ p ∈ Q, ∃ pair ∈ (M_sm ∪ W) ×ˢ Finset.range K₂, ∃ g : ℕ → ℕ,
        g 0 = pair.1 ∧ g pair.2 = p ∧ (∀ i ≤ pair.2, g i ∈ S) ∧ (∀ i < pair.2, g i ∣ g (i + 1) + 1) := by
      intro p hpQ
      obtain ⟨hpD, hp_gt, t, htS, htop, htq, hord_gt, ht_two, ht_gt, k, f, hk1, _, hf0, hfk, _, hfmem, hfstep⟩ := Finset.mem_filter.mp hpQ
      obtain ⟨hpS, hqp1⟩ := Finset.mem_filter.mp hpD; obtain ⟨htp, ht2, _, _⟩ := mem_simple_props hpos htS
      obtain ⟨d, hd_e, hm_odd, hord_eq, hq1_2d, _, h2d_sub, h2t_d⟩ := reciprocal_root_half_order htp ht2 hqp hq2 hvq_ne htq hord_gt
      have hd_pack : ∃ d : ℕ, d ∣ n.factorization q ∧ Odd (n.factorization q / d) ∧
          orderOf (q : ZMod t) = 2 * d ∧ q + 1 ≤ 2 * d ∧ 2 * d ∣ t - 1 ∧ 2 * t ∣ 1 + q ^ d :=
        ⟨d, hd_e, hm_odd, hord_eq, hq1_2d, h2d_sub, h2t_d⟩
      obtain ⟨w, hw_big, hmin_big, m, g, hg0, hgm, hgmem_big, hgstep⟩ :=
        reaches_bottom_in_subset hpos S_big (Finset.filter_subset _ S) p p le_rfl (Finset.mem_filter.mpr ⟨hpS, hp_gt⟩)
      obtain ⟨hwS, hw_gt⟩ := Finset.mem_filter.mp hw_big
      have hmin_S : ¬(∃ c ∈ S, q ^ q < c ∧ c ∣ w + 1) := fun ⟨c, hcS, hc_gt, hcw⟩ => hmin_big ⟨c, Finset.mem_filter.mpr ⟨hcS, hc_gt⟩, hcw⟩
      have hgmem : ∀ i ≤ m, g i ∈ S := fun i hi => (Finset.mem_filter.mp (hgmem_big i hi)).1
      obtain ⟨h, h1_mk, hlen_mk, hh0, hhm, hhend, hpow_mk, hhmem, hhstep⟩ := concat_chains hS3 hg0 hgm hgmem hgstep hk1 hf0 hfk hfmem hfstep
      have hmid : ∃ j < m + k, q ∣ h j + 1 ∧ q ^ q < h j := ⟨m, by omega, by rw [hhm]; exact ⟨hqp1, hp_gt⟩⟩
      have hdich := bottom_leaf_dichotomy hpos hbal hwS hmin_S
      have hmk_le : m + k ≤ K₂ := hK₂ n hn hS4 hqR h5 hScard h2_le_vq hq1_le_2vq w hwS hw_gt
        hmin_S hdich t htS htop hd_pack htq ht_two ht_gt (m + k) h h1_mk hlen_mk hh0 hhend hpow_mk hmid hhmem hhstep
      have hw_mem : w ∈ M_sm ∪ W := by
        rcases hdich with hsm | ⟨hd2n, hsmooth⟩
        · exact Finset.mem_union_left W (Finset.mem_filter.mpr ⟨hwS, hsm⟩)
        · exact Finset.mem_union_right M_sm (Finset.mem_filter.mpr ⟨hwS, hw_gt, hd2n, hsmooth,
            t, htS, htop, hd_pack, htq, ht_two, ht_gt, m + k, h, h1_mk, hlen_mk, hh0, hhend, hpow_mk, hmid, hhmem, hhstep⟩)
      exact ⟨(w, m), Finset.mem_product.mpr ⟨hw_mem, Finset.mem_range.mpr (by omega)⟩, g, hg0, hgm, hgmem, fun i hi => (hgstep i hi).2⟩
    let ψ : ℕ → ℕ × ℕ := fun p => if hp : p ∈ Q then Classical.choose (hex_pair p hp) else (0, 0)
    have hψ_spec : ∀ p (hp : p ∈ Q), ψ p ∈ (M_sm ∪ W) ×ˢ Finset.range K₂ ∧ ∃ g : ℕ → ℕ,
        g 0 = (ψ p).1 ∧ g (ψ p).2 = p ∧ (∀ i ≤ (ψ p).2, g i ∈ S) ∧ (∀ i < (ψ p).2, g i ∣ g (i + 1) + 1) :=
      fun p hp => by dsimp [ψ]; rw [dif_pos hp]; exact Classical.choose_spec (hex_pair p hp)
    have hinj : Set.InjOn ψ Q := fun p₁ hp₁ p₂ hp₂ heq => by
      obtain ⟨_, g₁, hg₁0, hg₁end, hg₁S, hg₁d⟩ := hψ_spec p₁ hp₁
      obtain ⟨_, g₂, hg₂0, hg₂end, hg₂S, hg₂d⟩ := hψ_spec p₂ hp₂
      rw [← heq] at hg₂0 hg₂end hg₂S hg₂d
      exact hg₁end.symm.trans ((unique_chain_endpoint hbal (ψ p₁).2 g₁ g₂ (hg₁0.trans hg₂0.symm) hg₁S hg₁d hg₂S hg₂d).trans hg₂end)
    have hsub_prod : Q.image ψ ⊆ (M_sm ∪ W) ×ˢ Finset.range K₂ := fun pair hpair => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hpair; exact (hψ_spec p hp).1
    calc Q.card = (Q.image ψ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((M_sm ∪ W) ×ˢ Finset.range K₂).card := Finset.card_le_card hsub_prod
      _ = (M_sm ∪ W).card * K₂ := by rw [Finset.card_product, Finset.card_range]
      _ ≤ (M_sm.card + W.card) * K₂ := Nat.mul_le_mul_right K₂ (Finset.card_union_le M_sm W)
      _ ≤ (q ^ q + 1 + K₁) * K₂ := Nat.mul_le_mul_right K₂ (Nat.add_le_add hM_card hW_card)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQne, Finset.card_empty]; exact Nat.zero_le _

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1_H3_R1
