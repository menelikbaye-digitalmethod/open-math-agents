import OMAStatements.S_oeis_a188934

open OMA.S_oeis_a188934 Finset

namespace A188934Proof

theorem kernel_symm (i j : ℕ) : kernel i j = kernel j i := by
  simp only [kernel, Nat.gcd_comm]

theorem kernel_mul_off {p i : ℕ} (hp : p.Prime) (hi : ¬p ∣ i) (j : ℕ) :
    kernel i (p*j) = kernel i j := by
  unfold kernel
  rw [Nat.Coprime.gcd_mul_left_cancel_right j (hp.coprime_iff_not_dvd.mpr hi)]

theorem kernel_mul_on {p k j : ℕ} (hp : p.Prime) (hj : 0 < j) (hjp : j < p) :
    kernel (p*k) (p*j) = (1-(p:ℝ)) * kernel k j := by
  have hc : p.Coprime (Nat.gcd k j) := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have h' := h.trans (Nat.gcd_dvd_right k j)
    exact (Nat.le_of_dvd hj h').not_gt hjp)
  unfold kernel
  rw [Nat.gcd_mul_left, hc.primeFactors_mul, Finset.prod_union hc.disjoint_primeFactors,
    hp.primeFactors, Finset.prod_singleton]

def lift (m p : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 m, if i = p*j then v j else 0

theorem lift_off {m p i : ℕ} (v : ℕ → ℝ) (h : ¬p ∣ i) : lift m p v i = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  rw [if_neg]
  intro he
  exact h (he ▸ dvd_mul_right p j)

theorem lift_on {m p k : ℕ} (v : ℕ → ℝ) (hp : 0 < p)
    (hk : 1 ≤ k) (hkm : k ≤ m) : lift m p v (p*k) = v k := by
  unfold lift
  simp only [Nat.mul_left_cancel_iff hp, Finset.sum_ite_eq, Finset.mem_Icc,
    hk, hkm, and_self, if_true]

theorem sum_lift {m p N : ℕ} (v : ℕ → ℝ) (hp : 0 < p) (hpm : p*m ≤ N)
    (i : ℕ) :
    (∑ j ∈ Icc 1 N, kernel i j * lift m p v j) =
      ∑ k ∈ Icc 1 m, kernel i (p*k) * v k := by
  simp only [lift, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 := (mem_Icc.mp hk).1
  have hkm := (mem_Icc.mp hk).2
  have hlow : 1 ≤ p*k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne' (by omega))
  have hupp : p*k ≤ N := (Nat.mul_le_mul_left p hkm).trans hpm
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_Icc, hlow, hupp, and_self, if_true]

theorem prime_not_dvd_mul_small {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hk : 0 < k) (hkp : k < p) : ¬p ∣ q*k := by
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  · exact (Nat.le_of_dvd hk h).not_gt hkp

theorem kernel_cross {p q k j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hk : 0 < k) (hkq : k < q) (hj : 0 < j) (hjp : j < p) :
    kernel (p*k) (q*j) = kernel k j := by
  rw [kernel_mul_off hq (prime_not_dvd_mul_small hq hp hpq.symm hk hkq),
    kernel_symm (p*k) j, kernel_mul_off hp (Nat.not_dvd_of_pos_of_lt hj hjp),
    kernel_symm j k]

theorem transfer (m N p q : ℕ) (z : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hmp : m < p) (hmq : m < q)
    (hpm : p*m ≤ N) (hqm : q*m ≤ N)
    (hNp : N < p*(m+1)) (hNq : N < q*(m+1))
    (he : HasEigenvalue m z) : HasEigenvalue N (-z) := by
  classical
  obtain ⟨v, ⟨k, hk1, hkm, hvk⟩, hv⟩ := he
  let w : ℕ → ℝ := fun i => lift m p v i - lift m q v i
  have qoff (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) : ¬q ∣ p*k :=
    prime_not_dvd_mul_small hq hp hpq.symm (by omega) (lt_of_le_of_lt hkm hmq)
  have poff (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) : ¬p ∣ q*k :=
    prime_not_dvd_mul_small hp hq hpq (by omega) (lt_of_le_of_lt hkm hmp)
  have wp (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) : w (p*k) = v k := by
    dsimp [w]
    rw [lift_on v hp.pos hk hkm, lift_off v (qoff k hk hkm), sub_zero]
  have wq (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) : w (q*k) = -v k := by
    dsimp [w]
    rw [lift_off v (poff k hk hkm), lift_on v hq.pos hk hkm, zero_sub]
  have sw (i : ℕ) :
      (∑ j ∈ Icc 1 N, kernel i j * w j) =
      ∑ j ∈ Icc 1 m, (kernel i (p*j) - kernel i (q*j)) * v j := by
    simp only [w, mul_sub, Finset.sum_sub_distrib, sum_lift v hp.pos hpm,
      sum_lift v hq.pos hqm, sub_mul]
  refine ⟨w, ⟨p*k, ?_, (Nat.mul_le_mul_left p hkm).trans hpm, ?_⟩, ?_⟩
  · exact Nat.mul_pos hp.pos (by omega)
  · rw [wp k hk1 hkm]
    exact hvk
  · intro i hi hiN
    rw [sw]
    by_cases hpi : p ∣ i
    · obtain ⟨k, rfl⟩ := hpi
      have hk1 : 1 ≤ k := by nlinarith
      have hkm : k ≤ m := by nlinarith
      rw [wp k hk1 hkm]
      calc
        (∑ j ∈ Icc 1 m, (kernel (p*k) (p*j) - kernel (p*k) (q*j)) * v j)
          = ∑ j ∈ Icc 1 m, -(p:ℝ) * (kernel k j * v j) := by
            apply sum_congr rfl
            intro j hj
            obtain ⟨hj1, hjm⟩ := mem_Icc.mp hj
            rw [kernel_mul_on hp (by omega) (by omega),
              kernel_cross hp hq hpq (by omega) (by omega) (by omega) (by omega)]
            ring
        _ = -(p:ℝ) * (z * k * v k) := by rw [← mul_sum, hv k hk1 hkm]
        _ = -z * ↑(p*k) * v k := by push_cast; ring
    · by_cases hqi : q ∣ i
      · obtain ⟨k, rfl⟩ := hqi
        have hk1 : 1 ≤ k := by nlinarith
        have hkm : k ≤ m := by nlinarith
        rw [wq k hk1 hkm]
        calc
          (∑ j ∈ Icc 1 m, (kernel (q*k) (p*j) - kernel (q*k) (q*j)) * v j)
            = ∑ j ∈ Icc 1 m, (q:ℝ) * (kernel k j * v j) := by
              apply sum_congr rfl
              intro j hj
              obtain ⟨hj1, hjm⟩ := mem_Icc.mp hj
              rw [kernel_cross hq hp hpq.symm (by omega) (by omega) (by omega) (by omega),
                kernel_mul_on hq (by omega) (by omega)]
              ring
          _ = (q:ℝ) * (z * k * v k) := by rw [← mul_sum, hv k hk1 hkm]
          _ = -z * ↑(q*k) * -v k := by push_cast; ring
      · have hw : w i = 0 := by
          dsimp [w]
          rw [lift_off v hpi, lift_off v hqi, sub_self]
        rw [hw, mul_zero]
        apply sum_eq_zero
        intro j hj
        rw [kernel_mul_off hp hpi, kernel_mul_off hq hqi, sub_self, zero_mul]

theorem base_eigen (z : ℝ) (hz : 2*z^2-z-2=0) : HasEigenvalue 2 z := by
  let v : ℕ → ℝ := fun i => if i=1 then 1 else if i=2 then z-1 else 0
  refine ⟨v, ⟨1, by omega, by omega, by norm_num [v]⟩, ?_⟩
  intro i hi hi2
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  interval_cases i <;>
    norm_num [kernel, Nat.prime_two.primeFactors, v] <;> nlinarith


open Filter

theorem close_prime_pairs (B m : ℕ) (hm : 0 < m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ p < q ∧ m*q < (m+1)*p := by
  by_contra! hn
  let p := Nat.nth Nat.Prime
  have hp (n : ℕ) : (p n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hs : Summable (fun n : ℕ => (1 : ℝ) / p n) := by
    apply summable_of_ratio_norm_eventually_le (r := (m : ℝ) / (m+1))
    · have : (0 : ℝ) < m+1 := by positivity
      rw [div_lt_one this]
      linarith
    · filter_upwards [eventually_ge_atTop (B+1)] with n hnB
      have hnle : n ≤ p n := hmono.id_le n
      have hb : B < p n := by omega
      have hgap := hn (p n) (p (n+1)) (hp n) (hp (n+1)) hb (hmono (by omega))
      have ha : (0 : ℝ) < p n := by exact_mod_cast (hp n).pos
      have hb' : (0 : ℝ) < p (n+1) := by exact_mod_cast (hp (n+1)).pos
      have hg : ((m : ℝ)+1) * p n ≤ (m : ℝ) * p (n+1) := by exact_mod_cast hgap
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
        abs_of_pos (by positivity)]
      apply (div_le_iff₀ hb').mpr
      field_simp
      nlinarith
  apply Nat.Primes.not_summable_one_div
  have hi : Function.Injective (fun q : Nat.Primes => Nat.count Nat.Prime q.val) := by
    intro a b hab
    apply Subtype.ext
    have h := congrArg (Nat.nth Nat.Prime) hab
    simpa only [Nat.nth_count a.property, Nat.nth_count b.property] using h
  convert hs.comp_injective hi using 1
  all_goals first | rfl | (funext q; simp only [Function.comp_apply, p, Nat.nth_count q.property])

end A188934Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a188934.main := by
  intro B
  let z : ℝ := (1 + Real.sqrt 17) / 4
  have hz : 2*z^2-z-2=0 := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
    dsimp [z]
    nlinarith
  have h2 := A188934Proof.base_eigen z hz
  have h14 : HasEigenvalue 14 (-z) :=
    A188934Proof.transfer 2 14 5 7 z (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h2
  obtain ⟨p,q,hp,hq,hBp,hpq,hclose⟩ := A188934Proof.close_prime_pairs (max B 14) 14 (by omega)
  have hmp : 14 < p := lt_of_le_of_lt (le_max_right _ _) hBp
  have hB : B < p := lt_of_le_of_lt (le_max_left _ _) hBp
  refine ⟨14*q, by nlinarith, ?_⟩
  have he := A188934Proof.transfer 14 (14*q) p q (-z) hp hq hpq.ne
    hmp (by omega) (by nlinarith) (by omega) (by nlinarith) (by nlinarith) h14
  simpa only [neg_neg] using he

