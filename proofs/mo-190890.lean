import OMAStatements.S_mo_190890
import Mathlib

theorem OMA.pfl_prime_mul (p r : ℕ) (hp : p.Prime) (hr : r.Prime) :
    (p * r).primeFactorsList.length = 2 := by
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hr.ne_zero).length_eq, List.length_append,
    Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hr]
  rfl

theorem OMA.minFac_prime_mul (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hpr : p ≤ r) :
    (p * r).minFac = p := by
  have h1 : (p * r).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p r)
  have hne : p * r ≠ 1 := by
    have := Nat.mul_le_mul hp.two_le hr.two_le
    omega
  have h2 : (p * r).minFac.Prime := Nat.minFac_prime hne
  have h3 : (p * r).minFac ∣ p * r := Nat.minFac_dvd _
  rcases (Nat.Prime.dvd_mul h2).mp h3 with h | h
  · exact (Nat.prime_dvd_prime_iff_eq h2 hp).mp h
  · have := (Nat.prime_dvd_prime_iff_eq h2 hr).mp h
    omega

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_190890.main := by
  intro S hS s hs
  set E := OMA.S_mo_190890.eulerFactor s with hE
  have hEnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ E n := by
    intro n hn
    simp only [hE, OMA.S_mo_190890.eulerFactor]
    apply inv_nonneg.mpr
    have : (n:ℝ) ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
    linarith
  set P := S ×ˢ S with hP
  set f : ℕ × ℕ → ℝ := fun x => E (x.1 * x.2) with hf
  have hfnn : ∀ x ∈ P, 0 ≤ f x := by
    intro x hx
    rw [hP, mem_product] at hx
    exact hEnn _ (Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (hS _ hx.1).ne_zero (hS _ hx.2).ne_zero))
  set U := ∏ x ∈ P.filter (fun x => x.1 < x.2), f x with hU
  set D := ∏ x ∈ P.filter (fun x => x.1 = x.2), f x with hD
  have hUnn : 0 ≤ U := prod_nonneg (fun x hx => hfnn x (mem_filter.mp hx).1)
  have hDnn : 0 ≤ D := prod_nonneg (fun x hx => hfnn x (mem_filter.mp hx).1)
  have hW : ∏ x ∈ P.filter (fun x => x.2 < x.1), f x = U := by
    rw [hU]
    apply prod_nbij' Prod.swap Prod.swap
    · intro x hx
      simp only [mem_filter, hP, mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    · intro x hx
      simp only [mem_filter, hP, mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    · intro x _; rfl
    · intro x _; rfl
    · intro x _
      simp only [hf, Prod.fst_swap, Prod.snd_swap, mul_comm]
  have hDB : D = ∏ i ∈ S, E (i ^ 2) := by
    rw [hD]
    apply prod_nbij' (fun x => x.1) (fun i => (i, i))
    · intro x hx
      simp only [mem_filter, hP, mem_product] at hx
      exact hx.1.1
    · intro i hi
      simp only [mem_filter, hP, mem_product]
      simp [hi]
    · intro x hx
      simp only [mem_filter, hP, mem_product] at hx
      exact Prod.ext rfl hx.2
    · intro i _; rfl
    · intro x hx
      simp only [mem_filter, hP, mem_product] at hx
      simp only [hf, sq, hx.2]
  have hA : ∏ i ∈ S, ∏ j ∈ S, E (i * j) = U * U * D := by
    have hW' : ∏ x ∈ P.filter (fun x => ¬ x.1 < x.2 ∧ x.2 < x.1), f x = U := by
      rw [← hW]
      apply prod_congr _ (fun _ _ => rfl)
      apply filter_congr
      intro x _
      omega
    have hD' : ∏ x ∈ P.filter (fun x => ¬ x.1 < x.2 ∧ ¬ x.2 < x.1), f x = D := by
      rw [hD]
      apply prod_congr _ (fun _ _ => rfl)
      apply filter_congr
      intro x _
      omega
    rw [← prod_product' (s := S) (t := S) (f := fun i j => E (i * j))]
    show ∏ x ∈ P, f x = _
    rw [← prod_filter_mul_prod_filter_not P (fun x => x.1 < x.2),
      ← prod_filter_mul_prod_filter_not (P.filter (fun x => ¬ x.1 < x.2)) (fun x => x.2 < x.1),
      filter_filter, filter_filter, hW', hD']
    ring
  have hL : ∏ q ∈ OMA.S_mo_190890.semiprimesOver S, E q = U * D := by
    have hsplit : ∏ x ∈ P.filter (fun x => x.1 ≤ x.2), f x = U * D := by
      rw [← prod_filter_mul_prod_filter_not (P.filter (fun x => x.1 ≤ x.2)) (fun x => x.1 < x.2),
        filter_filter, filter_filter]
      congr 1
      · apply prod_congr _ (fun _ _ => rfl)
        apply filter_congr
        intro x _
        omega
      · apply prod_congr _ (fun _ _ => rfl)
        apply filter_congr
        intro x _
        omega
    rw [← hsplit]
    apply prod_nbij' (fun q => (q.minFac, q / q.minFac)) (fun x => x.1 * x.2)
    · intro q hq
      simp only [OMA.S_mo_190890.semiprimesOver, mem_filter, mem_range] at hq
      obtain ⟨_, hlen, hsub⟩ := hq
      have hq2 : 2 ≤ q := by
        by_contra h
        interval_cases q <;> simp at hlen
      have hpq : q.minFac.Prime := Nat.minFac_prime (by omega)
      have hdec : q = q.minFac * (q / q.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd q)).symm
      have hr0 : q / q.minFac ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hdec
        omega
      have hlen2 : (q / q.minFac).primeFactorsList.length = 1 := by
        have := (Nat.perm_primeFactorsList_mul hpq.ne_zero hr0).length_eq
        rw [← hdec, hlen, List.length_append, Nat.primeFactorsList_prime hpq] at this
        simp at this
        omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen2
      have hra : q / q.minFac = a := by
        have := Nat.prod_primeFactorsList hr0
        rw [ha] at this
        simpa using this.symm
      have hrp : (q / q.minFac).Prime := by
        rw [hra]
        exact Nat.prime_of_mem_primeFactorsList (n := q / q.minFac) (by rw [ha]; simp)
      have hmem1 : q.minFac ∈ q.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpq, Nat.minFac_dvd q, by omega⟩
      have hmem2 : q / q.minFac ∈ q.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, Nat.div_dvd_of_dvd (Nat.minFac_dvd q), by omega⟩
      simp only [mem_filter, hP, mem_product]
      refine ⟨⟨hsub hmem1, hsub hmem2⟩, ?_⟩
      exact Nat.minFac_le_of_dvd hrp.two_le (Nat.div_dvd_of_dvd (Nat.minFac_dvd q))
    · intro x hx
      simp only [mem_filter, hP, mem_product] at hx
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx
      have hp1 := hS _ h1
      have hp2 := hS _ h2
      simp only [OMA.S_mo_190890.semiprimesOver, mem_filter, mem_range]
      refine ⟨?_, OMA.pfl_prime_mul _ _ hp1 hp2, ?_⟩
      · have a1 : x.1 ≤ S.sup id := le_sup (f := id) h1
        have a2 : x.2 ≤ S.sup id := le_sup (f := id) h2
        have := Nat.mul_le_mul a1 a2
        rw [sq]
        omega
      · rw [Nat.primeFactors_mul hp1.ne_zero hp2.ne_zero, Nat.Prime.primeFactors hp1, Nat.Prime.primeFactors hp2]
        intro y hy
        simp only [Finset.mem_union, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact h1
        · exact h2
    · intro q hq
      exact Nat.mul_div_cancel' (Nat.minFac_dvd q)
    · intro x hx
      simp only [mem_filter, hP, mem_product] at hx
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx
      have hm := OMA.minFac_prime_mul _ _ (hS _ h1) (hS _ h2) h3
      simp only [hm]
      exact Prod.ext rfl (Nat.mul_div_cancel_left _ (hS _ h1).pos)
    · intro q _
      simp only [hf]
      rw [Nat.mul_div_cancel' (Nat.minFac_dvd q)]
  rw [hL, hA, ← hDB, ← Real.mul_rpow (by positivity) hDnn,
    show U * U * D * D = (U * D) ^ 2 by ring, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
