import OMAStatements.S_mo_394240
import Mathlib

namespace OMA.P394240

open Finset

noncomputable def F (L : List ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ range (N + 1), if (∀ q ∈ L, ¬ q ∣ n) then n else 0

lemma F_nil (N : ℕ) : F [] N = N * (N + 1) / 2 := by
  unfold F
  simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, if_true]
  rw [Finset.sum_range_id]
  simp [Nat.mul_comm]

lemma ok_mul (L : List ℕ) (p m : ℕ) (hp : p.Prime) (hL : ∀ q ∈ L, q.Prime) (hpL : p ∉ L) :
    (∀ q ∈ L, ¬ q ∣ p * m) ↔ (∀ q ∈ L, ¬ q ∣ m) := by
  constructor
  · intro h q hq hd
    exact h q hq (dvd_mul_of_dvd_right hd p)
  · intro h q hq hd
    rcases (Nat.Prime.dvd_mul (hL q hq)).1 hd with h1 | h1
    · have : q = p := (Nat.prime_dvd_prime_iff_eq (hL q hq) hp).1 h1
      exact hpL (this ▸ hq)
    · exact h q hq h1

lemma F_step (L : List ℕ) (p N : ℕ) (hp : p.Prime) (hL : ∀ q ∈ L, q.Prime) (hpL : p ∉ L) :
    F L N = F (p :: L) N + p * F L (N / p) := by
  unfold F
  have h1 : ∀ n, (if (∀ q ∈ L, ¬ q ∣ n) then n else 0) =
      (if (∀ q ∈ p :: L, ¬ q ∣ n) then n else 0) +
        (if ((∀ q ∈ L, ¬ q ∣ n) ∧ p ∣ n) then n else 0) := by
    intro n
    simp only [List.forall_mem_cons]
    by_cases ha : (∀ q ∈ L, ¬ q ∣ n) <;> by_cases hb : p ∣ n <;> simp [ha, hb]
  rw [Finset.sum_congr rfl (fun n _ => h1 n), Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  have hp0 : 0 < p := hp.pos
  have h2 : ∀ m ∈ range (N / p + 1), p * (if (∀ q ∈ L, ¬ q ∣ m) then m else 0) =
      (fun n => if ((∀ q ∈ L, ¬ q ∣ n) ∧ p ∣ n) then n else 0) (p * m) := by
    intro m _
    simp only [ok_mul L p m hp hL hpL, dvd_mul_right, and_true]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h2]
  have h3 := Finset.sum_image (s := range (N / p + 1)) (g := fun m => p * m)
    (f := fun n => if ((∀ q ∈ L, ¬ q ∣ n) ∧ p ∣ n) then n else 0)
    (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp0 h)
  beta_reduce at h3
  beta_reduce
  rw [← h3]
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_image, Finset.mem_range] at hn ⊢
    obtain ⟨m, hm, rfl⟩ := hn
    have : m ≤ N / p := by omega
    have := (Nat.le_div_iff_mul_le hp0).1 this
    nlinarith
  · intro n hn hni
    rw [if_neg]
    rintro ⟨_, k, rfl⟩
    apply hni
    simp only [Finset.mem_image, Finset.mem_range] at hn ⊢
    refine ⟨k, ?_, rfl⟩
    have : k ≤ N / p := (Nat.le_div_iff_mul_le hp0).2 (by nlinarith)
    omega

lemma roughSum_eq (L : List ℕ) (hL : ∀ q ∈ L, q.Prime) (hnd : L.Nodup) (N : ℕ) :
    OMA.S_mo_394240.roughSum L N = F L N := by
  induction L generalizing N with
  | nil => simp [OMA.S_mo_394240.roughSum, F_nil]
  | cons p L ih =>
    have hp : p.Prime := hL p (by simp)
    have hL' : ∀ q ∈ L, q.Prime := fun q hq => hL q (by simp [hq])
    have hpL : p ∉ L := (List.nodup_cons.1 hnd).1
    have hnd' : L.Nodup := (List.nodup_cons.1 hnd).2
    simp only [OMA.S_mo_394240.roughSum]
    rw [ih hL' hnd', ih hL' hnd', F_step L p N hp hL' hpL]
    omega

end OMA.P394240

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_394240.main := by
  intro N
  simp only
  set M := N - 1 with hM
  set s := M.sqrt with hs
  set small := (range (s + 1)).filter Nat.Prime with hsmall
  have hL : ∀ q ∈ small.sort (· ≤ ·), q.Prime := by
    intro q hq
    rw [Finset.mem_sort] at hq
    exact (Finset.mem_filter.1 hq).2
  rw [OMA.P394240.roughSum_eq _ hL (Finset.sort_nodup _ _)]
  unfold OMA.P394240.F
  have hsM : s ≤ M := Nat.sqrt_le_self M
  -- pointwise description of the sieve
  have hpt : ∀ n ∈ range (M + 1),
      (if (∀ q ∈ small.sort (· ≤ ·), ¬ q ∣ n) then n else 0) =
        (if n = 1 then 1 else 0) + (if (n.Prime ∧ s < n) then n else 0) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hiff : (∀ q ∈ small.sort (· ≤ ·), ¬ q ∣ n) ↔ ∀ q, q.Prime → q ≤ s → ¬ q ∣ n := by
      constructor
      · intro h q hq hqs
        apply h
        rw [Finset.mem_sort, hsmall, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hq⟩
      · intro h q hq
        rw [Finset.mem_sort, hsmall, Finset.mem_filter, Finset.mem_range] at hq
        exact h q hq.2 (by omega)
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n
      · simp
      · rw [if_pos (hiff.2 (fun q hq _ h => hq.one_lt.ne' (Nat.dvd_one.1 h)))]
        simp [Nat.not_prime_one]
    · have hn1 : n ≠ 1 := by omega
      simp only [hn1, if_false, zero_add]
      by_cases hpr : n.Prime
      · by_cases hns : s < n
        · have hok : ∀ q, q.Prime → q ≤ s → ¬ q ∣ n := by
            intro q hq hqs hqd
            have := (Nat.prime_dvd_prime_iff_eq hq hpr).1 hqd
            omega
          rw [if_pos (hiff.2 hok), if_pos ⟨hpr, hns⟩]
        · rw [if_neg, if_neg]
          · rintro ⟨_, h⟩; exact hns h
          · intro h
            exact hiff.1 h n hpr (by omega) dvd_rfl
      · rw [if_neg, if_neg]
        · rintro ⟨h, _⟩; exact hpr h
        · intro h
          have hmf := Nat.minFac_sq_le_self (by omega : 0 < n) hpr
          have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
          have : n.minFac ≤ s := by
            have hnM : n ≤ M := by omega
            rw [hs, Nat.le_sqrt]
            exact le_trans (by simpa [sq] using hmf) hnM
          exact hiff.1 h _ hmp this (Nat.minFac_dvd n)
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' (range (M + 1)) 1 (fun _ => 1)]
  -- LHS decomposition
  have hrange : (range N).filter Nat.Prime = (range (M + 1)).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; have := h2.two_le; exact ⟨by omega, h2⟩
  have hsmall' : small = (range (M + 1)).filter (fun n => n.Prime ∧ n ≤ s) := by
    ext n
    simp only [hsmall, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2⟩
  have hbig : ∑ n ∈ range (M + 1), (if (n.Prime ∧ s < n) then n else 0) =
      ∑ n ∈ (range (M + 1)).filter (fun n => n.Prime ∧ ¬ n ≤ s), n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    simp only [not_le]
  rw [hrange, hsmall', hbig]
  rw [← Finset.sum_filter_add_sum_filter_not ((range (M + 1)).filter Nat.Prime) (fun n => n ≤ s),
    Finset.filter_filter, Finset.filter_filter]
  by_cases hM0 : M = 0
  · have : (range (M + 1)).filter (fun n => n.Prime ∧ ¬ n ≤ s) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2, _⟩
      have := h2.two_le
      omega
    rw [this]
    simp [hM0]
  · rw [if_pos (by simp; omega)]
    omega

