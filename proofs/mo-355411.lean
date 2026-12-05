import OMAStatements.S_mo_355411

open Finset ArithmeticFunction OMA.S_mo_355411

private lemma div_card (k N : ℕ) (hk : 0 < k) (Q : ℕ → Prop) [DecidablePred Q] :
    ((Icc 1 N).filter fun x => k ∣ x ∧ Q x).card = ((Icc 1 (N / k)).filter fun y => Q (k * y)).card := by
  symm
  refine card_nbij (k * ·) (fun y hy => ?_) (mul_right_injective₀ hk.ne').injOn (fun x hx => ?_)
  · simp only [mem_coe, mem_filter, mem_Icc] at hy ⊢
    exact ⟨⟨Nat.mul_pos hk hy.1.1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp hy.1.2⟩,
      dvd_mul_right k y, hy.2⟩
  · simp only [mem_coe, mem_filter, mem_Icc] at hx
    obtain ⟨⟨hx1, hxN⟩, ⟨y, rfl⟩, hQ⟩ := hx
    have hy0 : 0 < y := by by_contra h; simp [Nat.le_zero.mp (not_lt.mp h)] at hx1
    refine ⟨y, ?_, rfl⟩
    simp only [mem_coe, mem_filter, mem_Icc]
    exact ⟨⟨hy0, (Nat.le_div_iff_mul_le hk).mpr (by linarith)⟩, hQ⟩

theorem OMA.solution : type_of% @OMA.S_mo_355411.main := by
  intro M p hp
  let P := primeProduct p
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (mem_filter.mp hq).2.ne_zero
  have hc1 : count M p = ((Icc 1 M).filter fun x => p ∣ x ∧ ∀ q ∈ smallerPrimes p, ¬ q ∣ x).card := by
    unfold count; congr 1; ext x; simp only [mem_filter, mem_range, mem_Icc]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨by omega, by omega⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by omega, by omega, h3⟩⟩
  rw [hc1, div_card p M hp.pos]
  have hc2 : ((Icc 1 (M / p)).filter fun y => ∀ q ∈ smallerPrimes p, ¬ q ∣ p * y) =
      (Icc 1 (M / p)).filter (Nat.Coprime · P) := by
    ext y; simp only [mem_filter, P, primeProduct, Nat.coprime_prod_right_iff]
    refine and_congr_right fun _ => forall₂_congr fun q hq => ?_
    have hqp := mem_range.mp (mem_filter.mp hq).1
    have hqP := (mem_filter.mp hq).2
    have hnd : ¬ q ∣ p := fun h => by
      rcases (Nat.dvd_prime hp).mp h with rfl | rfl
      · exact hqP.ne_one rfl
      · exact lt_irrefl _ hqp
    rw [hqP.dvd_mul, not_or]
    exact ⟨fun ⟨_, hy⟩ => (hqP.coprime_iff_not_dvd.mpr hy).symm,
      fun hc => ⟨hnd, hqP.coprime_iff_not_dvd.mp hc.symm⟩⟩
  rw [hc2, card_filter, Nat.cast_sum]
  have hs : (∑ y ∈ Icc 1 (M / p), ((if Nat.Coprime y P then 1 else 0 : ℕ) : ℤ)) =
      ∑ y ∈ Icc 1 (M / p), ∑ d ∈ P.divisors, if d ∣ y then moebius d else 0 := by
    refine sum_congr rfl fun y hy => ?_
    have hg0 : Nat.gcd y P ≠ 0 := Nat.gcd_ne_zero_left (by have := (mem_Icc.mp hy).1; omega)
    have h1 : ((if Nat.Coprime y P then 1 else 0 : ℕ) : ℤ) = (1 : ArithmeticFunction ℤ) (Nat.gcd y P) := by
      dsimp [Nat.Coprime]; rw [one_apply]; split_ifs <;> simp
    rw [h1, ← moebius_mul_coe_zeta, coe_mul_zeta_apply, ← sum_filter]; congr 1
    ext d; simp [Nat.mem_divisors, hg0, hP0, Nat.dvd_gcd_iff, and_comm]
  rw [hs, sum_comm, closedForm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hP0 (zero_dvd_iff.mp (h ▸ (Nat.mem_divisors.mp hd).1))
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have hd_eq : ((Icc 1 (M / p)).filter (d ∣ ·)).card = (M / p) / d := by
    simpa [Nat.card_Icc] using div_card d (M / p) hd0 fun _ => True
  rw [hd_eq, Nat.div_div_eq_div_mul]
