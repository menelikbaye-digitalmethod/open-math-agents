import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R15 of Erdős Problem 396

/-!
# Erdős 396 via Catalan–Binomial Coprime Factorization (`n.choose (k + 1) ∣ catalan n`) and Squarefree Binomial Sieve (`R15`)

We reduce `Erdos396.erdos_396` (`∀ k, ∃ n, n.descFactorial (k + 1) ∣ n.centralBinom`) via the exact
Catalan factorization `(n + 1) * catalan n = n.centralBinom` paired with
`(k + 1)! * n.choose (k + 1) = n.descFactorial (k + 1)`:

1. **Catalan–Binomial Coprime Equivalence & Squarefree Binomial Criterion (`H1`)**:
   along any primorial-power shift `∏_{q ≤ B} q ^ (k + 1) ∣ n + 1` (`B ≥ k + 2`), `(k + 1)! ∣ n + 1`
   is absorbed directly by `n + 1` in `(n + 1) * catalan n = n.centralBinom`, while `n.choose (k + 1)`
   is coprime to `n + 1` and free of all primes `p ≤ B`. Consequently:
   `n.descFactorial (k + 1) ∣ n.centralBinom ↔ n.choose (k + 1) ∣ catalan n`,
   and avoiding prime squares `p ^ 2 ∣ n - i` (`p > B`) makes `n.choose (k + 1)` squarefree.
2. **Prime-Square Progression Sieve & Primewise Catalan Divisibility (`square_sieve_progression`, `H2`)**:
   outside at most `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)` indices `t ∈ range T`, `n.choose (k + 1)`
   is squarefree, reducing `n.choose (k + 1) ∣ catalan n` to primewise Catalan divisibility
   `∀ p, p.Prime → p ∣ n.choose (k + 1) → p ∣ catalan n`.
-/

namespace OMA.R_Erdos396_erdos_396_R15

open Finset

/-- Exact coprime Binomial–Catalan equivalence (`n.descFactorial (k + 1) ∣ n.centralBinom ↔
n.choose (k + 1) ∣ catalan n`) and squarefree binomial criterion along primorial-power progressions. -/
def H1 : Prop :=
  ∀ (k B n : ℕ), k + 2 ≤ B → k < n →
    (∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)) ∣ n + 1 →
    (k + 1).factorial ∣ n + 1 ∧
    Nat.Coprime (n + 1) (n.choose (k + 1)) ∧
    (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n.choose (k + 1)) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔ n.choose (k + 1) ∣ catalan n) ∧
    ((∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, ¬ p ^ 2 ∣ n - i) →
      Squarefree (n.choose (k + 1)))

/-- Primewise Catalan divisibility across a primorial-power progression: outnumbering the
square-sieve exception bound `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`, every prime factor of
`n.choose (k + 1)` divides the Catalan number `catalan n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, k + 2 ≤ B ∧
    let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G,
        let n := M * (t + 1) - 1
        ∀ p : ℕ, p.Prime → p ∣ n.choose (k + 1) → p ∣ catalan n

lemma primorial_pow_ge_succ_succ {k B : ℕ} (hB : k + 2 ≤ B) :
    k + 2 ≤ ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1) := by
  have h2_mem : 2 ∈ (Finset.Icc 1 B).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  have h2_dvd : 2 ^ (k + 1) ∣ ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1) :=
    Finset.dvd_prod_of_mem (fun q => q ^ (k + 1)) h2_mem
  have hpos : 0 < ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1) :=
    Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.mp hq).2.pos (k + 1)
  have hle : 2 ^ (k + 1) ≤ ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1) :=
    Nat.le_of_dvd hpos h2_dvd
  have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  omega

lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hd : p ∣ ∏ q ∈ s, f q) : ∃ q ∈ s, p ∣ f q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact (hp.not_dvd_one hd).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨q, hqs, hpq⟩ := ih hps
      exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩

lemma primorial_pow_prime_dvd_le {k B p : ℕ} (hp : p.Prime)
    (hd : p ∣ ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)) : p ≤ B := by
  obtain ⟨q, hq_mem, hp_qpow⟩ := prime_dvd_finset_prod hp hd
  obtain ⟨hq_Icc, hqP⟩ := Finset.mem_filter.mp hq_mem
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqP).mp (hp.dvd_of_dvd_pow hp_qpow)
  exact hpq ▸ (Finset.mem_Icc.mp hq_Icc).2

lemma congruence_hit_card_le {M d i T : ℕ} (hd : 0 < d) (hM : i + 2 ≤ M) (hcop : M.Coprime d) :
    ((Finset.range T).filter (fun t => d ∣ (M * (t + 1) - 1) - i)).card ≤ T / d + 1 := by
  let S := (Finset.range T).filter (fun t => d ∣ (M * (t + 1) - 1) - i)
  change S.card ≤ T / d + 1
  by_cases hne : S.Nonempty
  · let t0 := S.min' hne
    have ht0_mem : t0 ∈ S := Finset.min'_mem S hne
    have ht0_dvd : d ∣ (M * (t0 + 1) - 1) - i := (Finset.mem_filter.mp ht0_mem).2
    have h_dvd_diff : ∀ t ∈ S, d ∣ t - t0 := by
      intro t ht
      have ht_le : t0 ≤ t := Finset.min'_le S t ht
      have ht_dvd : d ∣ (M * (t + 1) - 1) - i := (Finset.mem_filter.mp ht).2
      have hMt0 : i + 2 ≤ M * (t0 + 1) :=
        hM.trans (Nat.le_mul_of_pos_right M (by omega))
      have hMt : i + 2 ≤ M * (t + 1) :=
        hM.trans (Nat.le_mul_of_pos_right M (by omega))
      have hmul_step : M * (t0 + 1) + M * (t - t0) = M * (t + 1) := by
        rw [← Nat.mul_add, show (t0 + 1) + (t - t0) = t + 1 by omega]
      have hdiff_eq : ((M * (t0 + 1) - 1) - i) + M * (t - t0) = (M * (t + 1) - 1) - i := by
        omega
      have hd_prod : d ∣ M * (t - t0) :=
        (Nat.dvd_add_iff_right ht0_dvd).mpr (hdiff_eq.symm ▸ ht_dvd)
      exact hcop.symm.dvd_of_dvd_mul_left hd_prod
    let φ : ℕ → ℕ := fun t => (t - t0) / d
    have hinj : Set.InjOn φ (S : Set ℕ) := by
      intro t1 ht1 t2 ht2 heq
      have h1 : t0 ≤ t1 := Finset.min'_le S t1 ht1
      have h2 : t0 ≤ t2 := Finset.min'_le S t2 ht2
      have hd1 : d * φ t1 = t1 - t0 := Nat.mul_div_cancel' (h_dvd_diff t1 ht1)
      have hd2 : d * φ t2 = t2 - t0 := Nat.mul_div_cancel' (h_dvd_diff t2 ht2)
      rw [heq] at hd1
      omega
    have hsub : S.image φ ⊆ Finset.range (T / d + 1) := by
      intro y hy
      obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hy
      have ht_lt : t < T := Finset.mem_range.mp (Finset.mem_filter.mp htS).1
      have hle_div : (t - t0) / d ≤ T / d := Nat.div_le_div_right (by omega)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle_div)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

lemma div_sq_add_div_le (T m : ℕ) (hm : 0 < m) :
    T / (m + 1) ^ 2 + T / (m + 1) ≤ T / m := by
  have h1 : T / (m + 1) ^ 2 ≤ T / (m * (m + 1)) :=
    Nat.div_le_div_left (by nlinarith : m * (m + 1) ≤ (m + 1) ^ 2) (Nat.mul_pos hm (by omega))
  let q := T / (m * (m + 1))
  let r := T % (m * (m + 1))
  have hT : m * (m + 1) * q + r = T := Nat.div_add_mod T (m * (m + 1))
  have hdiv_m : T / m = (m + 1) * q + r / m := by
    rw [← hT, show m * (m + 1) * q + r = r + m * ((m + 1) * q) by ring,
      Nat.add_mul_div_left _ _ hm, add_comm]
  have hdiv_m1 : T / (m + 1) = m * q + r / (m + 1) := by
    rw [← hT, show m * (m + 1) * q + r = r + (m + 1) * (m * q) by ring,
      Nat.add_mul_div_left _ _ (by omega), add_comm]
  have hr_le : r / (m + 1) ≤ r / m := Nat.div_le_div_left (by omega) hm
  calc
    T / (m + 1) ^ 2 + T / (m + 1)
      ≤ q + (m * q + r / (m + 1)) := Nat.add_le_add h1 (le_of_eq hdiv_m1)
    _ ≤ (m + 1) * q + r / m := by nlinarith
    _ = T / m := hdiv_m.symm

lemma sum_div_sq_add_tail_le (T B : ℕ) (hB : 0 < B) :
    ∀ L : ℕ, (∑ j ∈ Finset.range L, (T / (B + j + 1) ^ 2)) + T / (B + L) ≤ T / B
  | 0 => by simp
  | L + 1 => by
    rw [Finset.sum_range_succ, Nat.add_assoc]
    have hstep := div_sq_add_div_le T (B + L) (by omega)
    have hrew : B + (L + 1) = B + L + 1 := by omega
    rw [hrew]
    exact (Nat.add_le_add_left hstep _).trans (sum_div_sq_add_tail_le T B hB L)

lemma square_sieve_progression {k B T : ℕ} (hB : k + 2 ≤ B) :
    let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
    ∃ bad : Finset ℕ,
      bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ (M * (t + 1) - 1) - i → t ∈ bad := by
  classical
  let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  have hM_ge : k + 2 ≤ M := primorial_pow_ge_succ_succ hB
  let L := Nat.sqrt (M * T)
  let hit : ℕ → ℕ → Finset ℕ := fun i j =>
    if (B + j + 1).Prime then
      (Finset.range T).filter (fun t => (B + j + 1) ^ 2 ∣ (M * (t + 1) - 1) - i)
    else ∅
  let bad := (Finset.range (k + 1)).biUnion (fun i => (Finset.range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have h_each : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range L,
        (hit i j).card ≤ T / (B + j + 1) ^ 2 + 1 := by
      intro i hi j _
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      dsimp [hit]
      split_ifs with hp
      · have hnot_dvd : ¬ (B + j + 1) ∣ M := fun hd => by
          have hle := primorial_pow_prime_dvd_le hp hd
          omega
        have hcop : M.Coprime ((B + j + 1) ^ 2) :=
          (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right 2
        exact congruence_hit_card_le (by positivity) (by omega) hcop
      · simp
    have h_inner : ∀ i ∈ Finset.range (k + 1),
        ((Finset.range L).biUnion (hit i)).card ≤ T / B + L + 1 := by
      intro i hi
      calc
        ((Finset.range L).biUnion (hit i)).card
          ≤ ∑ j ∈ Finset.range L, (hit i j).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range L, (T / (B + j + 1) ^ 2 + 1) :=
            Finset.sum_le_sum (h_each i hi)
        _ = (∑ j ∈ Finset.range L, (T / (B + j + 1) ^ 2)) + L := by
            rw [Finset.sum_add_distrib]; simp
        _ ≤ T / B + L + 1 := by
            have hsum_le : ∑ j ∈ Finset.range L, (T / (B + j + 1) ^ 2) ≤ T / B :=
              (Nat.le_add_right _ (T / (B + L))).trans (sum_div_sq_add_tail_le T B (by omega) L)
            exact (Nat.add_le_add_right hsum_le L).trans (Nat.le_succ _)
    calc
      bad.card ≤ ∑ i ∈ Finset.range (k + 1), ((Finset.range L).biUnion (hit i)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (T / B + L + 1) := Finset.sum_le_sum h_inner
      _ = (k + 1) * (T / B + L + 1) := by simp
  · intro t htT i hik p hp hpB hsq
    have hMt_pos : k + 2 ≤ M * (t + 1) := hM_ge.trans (Nat.le_mul_of_pos_right M (by omega))
    have hMt_le : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hni_pos : 0 < (M * (t + 1) - 1) - i := by omega
    have hp2_le : p ^ 2 ≤ M * T := (Nat.le_of_dvd hni_pos hsq).trans (by omega)
    have hp_le_L : p ≤ L := Nat.le_sqrt'.mpr (by simpa [pow_two] using hp2_le)
    let j := p - (B + 1)
    have hj_eq : B + j + 1 = p := by dsimp [j]; omega
    have hj_lt : j < L := by dsimp [j]; omega
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    dsimp [hit]
    rw [hj_eq, if_pos hp]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, hsq⟩

lemma catalan_pos (n : ℕ) : 0 < catalan n := by
  have hpos : 0 < n.centralBinom := Nat.centralBinom_pos n
  rw [← succ_mul_catalan_eq_centralBinom n] at hpos
  exact Nat.pos_of_mul_pos_left hpos

lemma dvd_of_squarefree_prime_dvd {m C : ℕ} (hC : C ≠ 0) (hsf : Squarefree m)
    (hpdvd : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ C) : m ∣ C := by
  have hm : m ≠ 0 := hsf.ne_zero
  refine (Nat.factorization_le_iff_dvd hm hC).mp fun p => ?_
  by_cases hp : p.Prime
  · by_cases hpm : p ∣ m
    · have hle1 : m.factorization p ≤ 1 :=
        (Nat.squarefree_iff_factorization_le_one hm).mp hsf p
      have hge1 : 1 ≤ C.factorization p :=
        hp.factorization_pos_of_dvd hC (hpdvd p hp hpm)
      exact hle1.trans hge1
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  classical
  intro h1 h2 k
  obtain ⟨B, hB, T, G, hGT, hsize, hgood⟩ := h2 k
  let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  have hM_ge : k + 2 ≤ M := primorial_pow_ge_succ_succ hB
  obtain ⟨bad, hbad_card, hbad_mem⟩ := square_sieve_progression (T := T) hB
  have hnot_sub : ¬ G ⊆ bad := fun hsub =>
    (hbad_card.trans_lt hsize).not_ge (Finset.card_le_card hsub)
  obtain ⟨t, htG, ht_not_bad⟩ := Finset.not_subset.mp hnot_sub
  let n := M * (t + 1) - 1
  have hMt_ge : k + 2 ≤ M * (t + 1) := hM_ge.trans (Nat.le_mul_of_pos_right M (by omega))
  have hkn : k < n := by dsimp [n]; omega
  have hn1_eq : n + 1 = M * (t + 1) := by dsimp [n]; omega
  have hM_dvd : M ∣ n + 1 := hn1_eq ▸ dvd_mul_right M (t + 1)
  obtain ⟨_hfac, _hcop, _hnop, hiff_cat, hsf_imp⟩ := h1 k B n hB hkn hM_dvd
  have hno_sq : ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, ¬ p ^ 2 ∣ n - i := fun p hp hpB i hik hsq =>
    ht_not_bad (hbad_mem t (Finset.mem_range.mp (hGT htG)) i hik p hp hpB hsq)
  have hsf : Squarefree (n.choose (k + 1)) := hsf_imp hno_sq
  have hcat_dvd : n.choose (k + 1) ∣ catalan n :=
    dvd_of_squarefree_prime_dvd (catalan_pos n).ne' hsf (hgood t htG)
  exact ⟨n, hiff_cat.mpr hcat_dvd⟩

end OMA.R_Erdos396_erdos_396_R15
