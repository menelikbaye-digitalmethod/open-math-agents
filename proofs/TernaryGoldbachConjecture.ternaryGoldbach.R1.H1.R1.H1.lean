import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1

namespace OMA.P_TG_R1_H1_R1_H1

open Finset ArithmeticFunction

/-- Proper prime powers up to `n`. -/
def Q (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)

lemma two_le_fact {q : ℕ} (h : IsPrimePow q) (hp : ¬ q.Prime) :
    2 ≤ q.factorization q.minFac := by
  have e := h.minFac_pow_factorization_eq
  have h1 : q ≠ 1 := h.ne_one
  have hm : q.minFac.Prime := Nat.minFac_prime h1
  by_contra hc
  interval_cases hk : q.factorization q.minFac
  · simp at e; exact h1 e.symm
  · simp at e; rw [e] at hm; exact hp hm

lemma Q_card (n : ℕ) : (Q n).card ≤ 2 * Nat.sqrt n := by
  let φ : ℕ → ℕ × Bool := fun q =>
    (q.minFac ^ (q.factorization q.minFac / 2), decide (q.factorization q.minFac % 2 = 1))
  have hmaps : ∀ q ∈ Q n, φ q ∈ (Icc 1 (Nat.sqrt n)) ×ˢ (univ : Finset Bool) := by
    intro q hq
    simp only [Q, mem_filter, mem_Icc] at hq
    obtain ⟨⟨_, hqn⟩, hpp, hnp⟩ := hq
    have e := hpp.minFac_pow_factorization_eq
    have hm : q.minFac.Prime := Nat.minFac_prime hpp.ne_one
    simp only [mem_product, mem_Icc, mem_univ, and_true, φ]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hm.ne_zero), ?_⟩
    rw [Nat.le_sqrt, ← pow_add]
    calc q.minFac ^ (q.factorization q.minFac / 2 + q.factorization q.minFac / 2)
        ≤ q.minFac ^ q.factorization q.minFac :=
          Nat.pow_le_pow_right hm.pos (by omega)
      _ = q := e
      _ ≤ n := hqn
  have hinj : Set.InjOn φ (Q n : Set ℕ) := by
    intro q hq r hr hqr
    simp only [Q, coe_filter, Set.mem_ofPred_eq] at hq hr
    obtain ⟨_, hqpp, hqnp⟩ := hq
    obtain ⟨_, hrpp, hrnp⟩ := hr
    have hq2 := two_le_fact hqpp hqnp
    have hr2 := two_le_fact hrpp hrnp
    have hmq : q.minFac.Prime := Nat.minFac_prime hqpp.ne_one
    have hmr : r.minFac.Prime := Nat.minFac_prime hrpp.ne_one
    simp only [φ, Prod.mk.injEq, decide_eq_decide] at hqr
    obtain ⟨h1, h2⟩ := hqr
    have hpeq : q.minFac = r.minFac := by
      have hd : q.minFac ∣ r.minFac ^ (r.factorization r.minFac / 2) := by
        rw [← h1]; exact dvd_pow_self _ (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hmq hmr).mp (hmq.dvd_of_dvd_pow hd)
    rw [hpeq] at h1
    have ha := Nat.pow_right_injective hmr.two_le h1
    have hk : q.factorization q.minFac = r.factorization r.minFac := by
      rw [hpeq]
      rw [hpeq] at h2
      have e1 := Nat.div_add_mod (q.factorization r.minFac) 2
      have e2 := Nat.div_add_mod (r.factorization r.minFac) 2
      rcases Nat.mod_two_eq_zero_or_one (q.factorization r.minFac) with h | h
      · have : r.factorization r.minFac % 2 ≠ 1 := fun h' => by have := h2.mpr h'; omega
        omega
      · have := h2.mp h
        omega
    rw [← hqpp.minFac_pow_factorization_eq, ← hrpp.minFac_pow_factorization_eq, hk, hpeq]
  have := card_le_card_of_injOn φ hmaps hinj
  simpa [card_product, mul_comm] using this

lemma bound (n : ℕ)
    (hno : ∀ a b c : ℕ, a.Prime → b.Prime → c.Prime → a + b + c ≠ n) :
    (∑ v ∈ (((Ioc 0 n) ×ˢ (Ioc 0 n)).filter (fun v : ℕ × ℕ => v.1 + v.2 < n)),
      vonMangoldt v.1 * vonMangoldt v.2 * vonMangoldt (n - (v.1 + v.2))) ≤
        6 * n * Real.sqrt n * (Real.log n) ^ 3 := by
  have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hΛ : ∀ m : ℕ, 1 ≤ m → m ≤ n → vonMangoldt m ≤ Real.log n := fun m h1 h2 =>
    vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2))
  have hpt : ∀ v ∈ (((Ioc 0 n) ×ˢ (Ioc 0 n)).filter (fun v : ℕ × ℕ => v.1 + v.2 < n)),
      vonMangoldt v.1 * vonMangoldt v.2 * vonMangoldt (n - (v.1 + v.2)) ≤
        Real.log n ^ 3 * ((if v.1 ∈ Q n then (1 : ℝ) else 0) + (if v.2 ∈ Q n then 1 else 0) +
          (if n - (v.1 + v.2) ∈ Q n then 1 else 0)) := by
    intro v hv
    simp only [mem_filter, mem_product, mem_Ioc] at hv
    obtain ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hlt⟩ := hv
    have ha := hΛ v.1 h1a h1b
    have hb := hΛ v.2 h2a h2b
    have hc := hΛ (n - (v.1 + v.2)) (by omega) (by omega)
    have hprod : vonMangoldt v.1 * vonMangoldt v.2 * vonMangoldt (n - (v.1 + v.2)) ≤
        Real.log n ^ 3 := by
      calc _ ≤ Real.log n * Real.log n * Real.log n :=
            mul_le_mul (mul_le_mul ha hb vonMangoldt_nonneg hL) hc vonMangoldt_nonneg
              (mul_nonneg hL hL)
        _ = Real.log n ^ 3 := by ring
    by_cases h0 : vonMangoldt v.1 * vonMangoldt v.2 * vonMangoldt (n - (v.1 + v.2)) = 0
    · rw [h0]
      apply mul_nonneg (pow_nonneg hL 3)
      split_ifs <;> norm_num
    · have hx : vonMangoldt v.1 ≠ 0 := fun h => h0 (by simp [h])
      have hy : vonMangoldt v.2 ≠ 0 := fun h => h0 (by simp [h])
      have hz : vonMangoldt (n - (v.1 + v.2)) ≠ 0 := fun h => h0 (by simp [h])
      rw [vonMangoldt_ne_zero_iff] at hx hy hz
      have key : v.1 ∈ Q n ∨ v.2 ∈ Q n ∨ n - (v.1 + v.2) ∈ Q n := by
        by_contra hcon
        push Not at hcon
        obtain ⟨c1, c2, c3⟩ := hcon
        simp only [Q, mem_filter, mem_Icc, not_and, not_not] at c1 c2 c3
        exact hno v.1 v.2 (n - (v.1 + v.2)) (c1 ⟨h1a, h1b⟩ hx) (c2 ⟨h2a, h2b⟩ hy)
          (c3 ⟨by omega, by omega⟩ hz) (by omega)
      have hs : (1 : ℝ) ≤ (if v.1 ∈ Q n then (1 : ℝ) else 0) + (if v.2 ∈ Q n then 1 else 0) +
          (if n - (v.1 + v.2) ∈ Q n then 1 else 0) := by
        rcases key with k | k | k <;> simp only [k, if_true] <;> split_ifs <;> norm_num
      calc _ ≤ Real.log n ^ 3 := hprod
        _ = Real.log n ^ 3 * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (pow_nonneg hL 3)
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_boole, sum_boole, sum_boole]
  have hc1 : ((((Ioc 0 n) ×ˢ (Ioc 0 n)).filter (fun v : ℕ × ℕ => v.1 + v.2 < n)).filter
      (fun v => v.1 ∈ Q n)).card ≤ (Q n).card * n := by
    calc _ ≤ (Q n ×ˢ Ioc 0 n).card := card_le_card (by
            intro v hv
            simp only [mem_filter, mem_product] at hv ⊢
            exact ⟨hv.2, hv.1.1.2⟩)
      _ = _ := by simp [card_product]
  have hc2 : ((((Ioc 0 n) ×ˢ (Ioc 0 n)).filter (fun v : ℕ × ℕ => v.1 + v.2 < n)).filter
      (fun v => v.2 ∈ Q n)).card ≤ (Q n).card * n := by
    calc _ ≤ (Ioc 0 n ×ˢ Q n).card := card_le_card (by
            intro v hv
            simp only [mem_filter, mem_product] at hv ⊢
            exact ⟨hv.1.1.1, hv.2⟩)
      _ = _ := by simp [card_product, mul_comm]
  have hc3 : ((((Ioc 0 n) ×ˢ (Ioc 0 n)).filter (fun v : ℕ × ℕ => v.1 + v.2 < n)).filter
      (fun v => n - (v.1 + v.2) ∈ Q n)).card ≤ (Q n).card * n := by
    calc _ ≤ (Q n ×ˢ Ioc 0 n).card := by
          apply card_le_card_of_injOn (fun v : ℕ × ℕ => (n - (v.1 + v.2), v.1))
          · intro v hv
            simp only [mem_coe, mem_filter, mem_product] at hv
            simp only [mem_coe, mem_product]
            exact ⟨hv.2, hv.1.1.1⟩
          · intro v hv w hw h
            simp only [mem_coe, mem_filter, mem_product, mem_Ioc] at hv hw
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.2 (by omega)
      _ = _ := by simp [card_product]
  have hQ : ((Q n).card : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 : ((Q n).card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by exact_mod_cast Q_card n
    linarith [Real.nat_sqrt_le_real_sqrt (a := n)]
  have hsum : (((((Ioc 0 n) ×ˢ (Ioc 0 n)).filter (fun v : ℕ × ℕ => v.1 + v.2 < n)).filter
      (fun v => v.1 ∈ Q n)).card : ℝ) +
      ((((Ioc 0 n) ×ˢ (Ioc 0 n)).filter (fun v : ℕ × ℕ => v.1 + v.2 < n)).filter
      (fun v => v.2 ∈ Q n)).card +
      ((((Ioc 0 n) ×ˢ (Ioc 0 n)).filter (fun v : ℕ × ℕ => v.1 + v.2 < n)).filter
      (fun v => n - (v.1 + v.2) ∈ Q n)).card ≤ 3 * ((Q n).card * n) := by
    have := Nat.add_le_add (Nat.add_le_add hc1 hc2) hc3
    have h' : ((Q n).card * n + (Q n).card * n + (Q n).card * n : ℕ) = 3 * ((Q n).card * n) := by
      ring
    rw [h'] at this
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc _ ≤ Real.log n ^ 3 * (3 * ((Q n).card * n)) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hL 3)
    _ ≤ Real.log n ^ 3 * (3 * ((2 * Real.sqrt n) * n)) := by gcongr
    _ = 6 * n * Real.sqrt n * (Real.log n) ^ 3 := by ring

end OMA.P_TG_R1_H1_R1_H1

theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1.H1 :=
  fun n _ hno => OMA.P_TG_R1_H1_R1_H1.bound n hno
