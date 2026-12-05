import OMAStatements.S_oeis_a390148
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

open Finset OMA.S_oeis_a390148

theorem OMA.solution : type_of% @OMA.S_oeis_a390148.main := by
  intro r hr hgcd hdesc p hp hp3 k hk i hpi
  set S := univ.filter fun j : Fin 4 => j ≠ i ∧ p ^ k ∣ r j
  have hSsub : S ⊆ univ.erase i := fun j hj => mem_erase.mpr ⟨(mem_filter.mp hj).2.1, mem_univ j⟩
  have hScard_le : S.card ≤ 3 := (card_le_card hSsub).trans (by simp)
  have hne3 : S.card ≠ 3 := fun h3 => by
    have hSeq : S = univ.erase i := eq_of_subset_of_card_le hSsub (by simp [h3])
    have hpgcd : p ∣ gcd4 r := Finset.dvd_gcd fun j _ =>
      dvd_trans (dvd_pow_self p hk.ne') (if hji : j = i then hji ▸ hpi else
        (mem_filter.mp (hSeq ▸ mem_erase.mpr ⟨hji, mem_univ j⟩)).2.2)
    rw [hgcd] at hpgcd; have := Nat.le_of_dvd (by omega) hpgcd; have := hp.two_le; omega
  have hne0 : S.card ≠ 0 := fun h0 => by
    have hSemp : S = ∅ := card_eq_zero.mp h0
    let x : Fin 4 → ℕ := fun j => ∏ m ∈ univ.erase j, r m
    have hxpos : ∀ j, 0 < x j := fun j => Finset.prod_pos fun m _ => hr m
    have heq : (∑ j, x j) ^ 2 = 3 * ∑ j, x j ^ 2 := by
      let P : ℕ := ∏ m : Fin 4, r m
      have hterm : ∀ j : Fin 4, (P : ℚ) * (1 / (r j : ℚ)) = (x j : ℚ) := fun j => by
        have hrj : (r j : ℚ) ≠ 0 := by exact_mod_cast (hr j).ne'
        have hmulQ : (r j : ℚ) * (x j : ℚ) = (P : ℚ) := by exact_mod_cast Finset.mul_prod_erase univ r (mem_univ j)
        rw [← hmulQ]; field_simp
      have hs1 : (P : ℚ) * ∑ j, (1 / (r j : ℚ)) = ∑ j, (x j : ℚ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hterm j
      have hs2 : (P : ℚ) ^ 2 * ∑ j, (1 / (r j : ℚ)) ^ 2 = ∑ j, (x j : ℚ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← mul_pow, hterm j]
      have hQ : (∑ j, (x j : ℚ)) ^ 2 = 3 * ∑ j, (x j : ℚ) ^ 2 := by
        have h1 := congrArg (fun t : ℚ => (P : ℚ) ^ 2 * t) hdesc
        rw [← mul_pow, hs1, show (P : ℚ) ^ 2 * (3 * ∑ j, (1 / (r j : ℚ)) ^ 2) =
          3 * ((P : ℚ) ^ 2 * ∑ j, (1 / (r j : ℚ)) ^ 2) by ring, hs2] at h1
        exact h1
      exact_mod_cast (by push_cast; exact hQ : (((∑ j, x j) ^ 2 : ℕ) : ℚ) = ((3 * ∑ j, x j ^ 2 : ℕ) : ℚ))
    have hvi : k ≤ (r i).factorization p := (hp.pow_dvd_iff_le_factorization (hr i).ne').mp hpi
    have hMlt : ∀ j : Fin 4, j ≠ i → (x i).factorization p < (x j).factorization p := fun j hji => by
      have hvj : (r j).factorization p < k := by
        by_contra hge
        have : j ∈ S := mem_filter.mpr ⟨mem_univ j, hji, (hp.pow_dvd_iff_le_factorization (hr j).ne').mpr (by omega)⟩
        rw [hSemp] at this; cases this
      have htot (t : Fin 4) : (r t).factorization p + (x t).factorization p = ∑ m : Fin 4, (r m).factorization p := by
        dsimp only [x]; rw [Nat.factorization_prod (fun m _ => (hr m).ne')]
        simpa [Finsupp.finsetSum_apply] using Finset.add_sum_erase univ (fun m => (r m).factorization p) (mem_univ t)
      have := htot i; have := htot j; omega
    set M := (x i).factorization p
    have hpdvd_x : ∀ j : Fin 4, p ^ M ∣ x j := fun j =>
      (hp.pow_dvd_iff_le_factorization (hxpos j).ne').mpr (if hji : j = i then hji ▸ le_rfl else (hMlt j hji).le)
    let y : Fin 4 → ℕ := fun j => x j / p ^ M
    have hpy : ∀ j, p ^ M * y j = x j := fun j => Nat.mul_div_cancel' (hpdvd_x j)
    have hnot_yi : ¬ p ∣ y i := fun hdvd => by
      have := (hp.pow_dvd_iff_le_factorization (hxpos i).ne').mp (by rw [pow_succ, ← hpy i]; exact Nat.mul_dvd_mul_left _ hdvd)
      omega
    have hdvd_yj : ∀ j : Fin 4, j ≠ i → p ∣ y j := fun j hji =>
      (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos M)).mp (by
        rw [← pow_succ, hpy j]; exact (hp.pow_dvd_iff_le_factorization (hxpos j).ne').mpr (hMlt j hji))
    have hyeq : (∑ j, y j) ^ 2 = 3 * ∑ j, y j ^ 2 := by
      refine Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos hp.pos M) 2) ?_
      have hs1 : p ^ M * ∑ j, y j = ∑ j, x j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hpy j
      have hs2 : (p ^ M) ^ 2 * ∑ j, y j ^ 2 = ∑ j, x j ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← mul_pow, hpy j]
      calc (p ^ M) ^ 2 * (∑ j, y j) ^ 2 = (p ^ M * ∑ j, y j) ^ 2 := (mul_pow _ _ 2).symm
        _ = 3 * ((p ^ M) ^ 2 * ∑ j, y j ^ 2) := by rw [hs1, heq, hs2]
        _ = (p ^ M) ^ 2 * (3 * ∑ j, y j ^ 2) := by ring
    set S1 := ∑ j ∈ univ.erase i, y j
    set S2 := ∑ j ∈ univ.erase i, y j ^ 2
    have hS1 : p ∣ S1 := Finset.dvd_sum fun j hj => hdvd_yj j (mem_erase.mp hj).1
    have hS2 : p ∣ S2 := Finset.dvd_sum fun j hj => dvd_pow (hdvd_yj j (mem_erase.mp hj).1) (by omega)
    rw [← Finset.add_sum_erase univ y (mem_univ i), ← Finset.add_sum_erase univ (fun j => y j ^ 2) (mem_univ i)] at hyeq
    have h2y : p ∣ 2 * y i ^ 2 := by
      change (y i + S1) ^ 2 = 3 * (y i ^ 2 + S2) at hyeq
      have hrel : 2 * y i ^ 2 + 3 * S2 = 2 * y i * S1 + S1 ^ 2 := by linarith
      have hrhs : p ∣ 2 * y i * S1 + S1 ^ 2 := dvd_add (dvd_mul_of_dvd_right hS1 _) (dvd_pow hS1 (by omega))
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hS2 3)).mp (hrel ▸ hrhs)
    rcases hp.dvd_mul.mp h2y with h2 | hyi2
    · have := Nat.le_of_dvd (by omega) h2; have := hp.two_le; omega
    · exact hnot_yi (hp.dvd_of_dvd_pow hyi2)
  omega
