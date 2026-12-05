import OMAStatements.S_mo_322743
-- Credit: @LordMike. Shortened from the proof by @joaonevess.
open Finset Real


open scoped BigOperators

namespace LogCovarianceBound

open OMA.S_mo_322743

lemma log_fourth_moment {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∑ i, w i * (log (w i) / log (n : ℝ)) ^ 4 ≤ 6200 := by
  let L := log (n : ℝ)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 / 2 ≤ L := by
    have h₂ := log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [log_inv] at h₂
    calc
      (1 / 2 : ℝ) ≤ log 2 := by norm_num at h₂ ⊢; linarith
      _ ≤ L := log_le_log (by norm_num) hn₂
  have hLp : 0 < L := by linarith
  have hnp : (0 : ℝ) < n := by linarith
  have hL4 : (1 / 2 : ℝ)^4 ≤ L^4 :=
    pow_le_pow_left₀ (by norm_num) hL 4
  have hterm (i : Fin n) :
      w i * (log (w i) / L) ^ 4 ≤ 16 * w i + 6144 / (n : ℝ) := by
    by_cases hz : w i = 0
    · simp [hz]
      positivity
    have hp := lt_of_le_of_ne (hw i) (Ne.symm hz)
    have hw1 : w i ≤ 1 := hs ▸ single_le_sum (fun j _ => hw j) (mem_univ i)
    let t := -log (w i)
    have ht : 0 ≤ t := neg_nonneg.mpr (log_nonpos hp.le hw1)
    have heq : log (w i) / L = -(t / L) := by dsimp [t]; ring
    rw [heq, neg_pow, show (-1 : ℝ)^4 = 1 by norm_num, one_mul]
    by_cases hsmall : t ≤ 2 * L
    · have hdiv : t / L ≤ 2 := (div_le_iff₀ hLp).mpr (by linarith)
      have hh := pow_le_pow_left₀ (div_nonneg ht hLp.le) hdiv 4
      have := mul_le_mul_of_nonneg_left hh (hw i)
      have : 0 ≤ (6144 : ℝ) / n := by positivity
      linarith
    · have htL : L ≤ t / 2 := by linarith
      have hpow := pow_div_factorial_le_exp (t / 2) (show 0 ≤ t / 2 by positivity) 4
      norm_num [Nat.factorial] at hpow
      have ht4 : t^4 ≤ 384 * exp (t / 2) := by nlinarith only [hpow]
      have hweight : w i = exp (-t) := by simp [t, exp_log hp]
      have hprod : w i * t^4 ≤ 384 * exp (-(t / 2)) := by
        calc
          w i * t^4 ≤ w i * (384 * exp (t / 2)) :=
            mul_le_mul_of_nonneg_left ht4 (hw i)
          _ = 384 * exp (-(t / 2)) := by
            rw [hweight]
            calc
              _ = 384 * (exp (-t) * exp (t/2)) := by ring
              _ = _ := by rw [← exp_add, show -t + t/2 = -(t/2) by ring]
      have hexp : exp (-(t / 2)) ≤ (n : ℝ)⁻¹ := by
        rw [← exp_log hnp, ← exp_neg]
        exact exp_le_exp.mpr (neg_le_neg htL)
      have hnum : w i * t^4 ≤ 384 / (n : ℝ) :=
        hprod.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 384))
      have hnormalized : w i * (t / L)^4 ≤ 6144 / (n : ℝ) := by
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hLp 4)]
        refine hnum.trans ?_
        have h := mul_le_mul_of_nonneg_left hL4 (show 0 ≤ (6144 : ℝ) / n by positivity)
        convert h using 1
        all_goals ring
      linarith [hw i]
  calc
    ∑ i, w i * (log (w i) / L)^4 ≤ ∑ i, (16 * w i + 6144 / (n : ℝ)) :=
      sum_le_sum fun i _ => hterm i
    _ ≤ 6200 := by
      rw [sum_add_distrib, ← mul_sum, hs]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [show (n : ℝ) * (6144 / (n : ℝ)) = 6144 by field_simp]
      norm_num

lemma hellinger_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p ≠ 0 → 0 < q) :
    (sqrt p - sqrt q)^2 ≤ p * log (p / q) - p + q := by
  by_cases hz : p = 0
  · simp [hz, hq]
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hz)
  have hq' := hs hz
  have hsp := sqrt_pos.2 hp'
  have hsq := sqrt_pos.2 hq'
  have hp2 := sq_sqrt hp
  have hq2 := sq_sqrt hq
  have hlog := log_le_sub_one_of_pos (div_pos hsq hsp)
  have hlog' : -log (p / q) / 2 ≤ sqrt q / sqrt p - 1 := by
    rw [log_div hsq.ne' hsp.ne', log_sqrt hp, log_sqrt hq] at hlog
    rw [log_div hp'.ne' hq'.ne']
    linarith
  have hm := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 2 * p by positivity)
  have he : p * (sqrt q / sqrt p) = sqrt p * sqrt q := by
    rw [← mul_div_assoc]
    apply (div_eq_iff hsp.ne').mpr
    calc
      p * sqrt q = (sqrt p)^2 * sqrt q := congrArg (fun x => x * sqrt q) hp2.symm
      _ = _ := by ring
  have hright : 2 * p * (sqrt q / sqrt p - 1) =
      2 * (sqrt p * sqrt q) - 2 * p := by
    rw [mul_sub, mul_assoc 2 p, he, mul_one]
  rw [hright] at hm
  nlinarith only [hm, hp2, hq2]

lemma sum_prod {n m : ℕ} (g : Fin n × Fin m → ℝ) :
    ∑ z, g z = ∑ i, ∑ j, g (i,j) := Fintype.sum_prod_type _

lemma sum_prod' {n m : ℕ} (g : Fin n × Fin m → ℝ) :
    ∑ z, g z = ∑ j, ∑ i, g (i,j) := by
  rw [sum_prod, sum_comm]

lemma weighted_bound {n m : ℕ} (p : Fin n × Fin m → ℝ)
    (hp : ∀ z, 0 ≤ p z) (h : ∑ z, p z = 1)
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    logCovariance p ≤ 160 * sqrt (mutualInformation p) *
      log (n : ℝ) * log (m : ℝ) := by
  let a := marginalX p
  let b := marginalY p
  let q := ind p
  have ha (i : Fin n) : 0 ≤ a i := sum_nonneg fun j _ => hp (i,j)
  have hb (j : Fin m) : 0 ≤ b j := sum_nonneg fun i _ => hp (i,j)
  have hsa : ∑ i, a i = 1 := (sum_prod p).symm.trans h
  have hsb : ∑ j, b j = 1 := (sum_prod' p).symm.trans h
  have hq (z : Fin n × Fin m) : 0 ≤ q z := mul_nonneg (ha _) (hb _)
  have hqa (i : Fin n) : ∑ j, q (i,j) = a i := by
    change ∑ j, a i * b j = a i
    rw [← mul_sum, hsb, mul_one]
  have hqb (j : Fin m) : ∑ i, q (i,j) = b j := by
    change ∑ i, a i * b j = b j
    rw [← sum_mul, hsa, one_mul]
  have hsq : ∑ z, q z = 1 := by rw [sum_prod, sum_congr rfl (fun i _ => hqa i), hsa]
  have hqp (z : Fin n × Fin m) (hz : p z ≠ 0) : 0 < q z := by
    have hza : p z ≤ a z.1 := single_le_sum (fun j _ => hp (z.1,j)) (mem_univ z.2)
    have hzb : p z ≤ b z.2 := single_le_sum (fun i _ => hp (i,z.2)) (mem_univ z.1)
    have hz' := lt_of_le_of_ne (hp z) hz.symm
    exact mul_pos (hz'.trans_le hza) (hz'.trans_le hzb)
  let d := fun z => sqrt (p z) - sqrt (q z)
  have hd : ∑ z, d z ^ 2 ≤ mutualInformation p := by
    calc
      ∑ z, d z ^ 2 ≤ ∑ z, (p z * log (p z / q z) - p z + q z) :=
        sum_le_sum fun z _ => hellinger_le (hp z) (hq z) (hqp z)
      _ = mutualInformation p := by
        rw [sum_add_distrib, sum_sub_distrib, h, hsq]
        exact sub_add_cancel _ _
  let L := log (n : ℝ)
  let K := log (m : ℝ)
  have hL : 0 < L := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hK : 0 < K := log_pos (by exact_mod_cast (show 1 < m by omega))
  let A := fun i => log (a i) / L
  let B := fun j => log (b j) / K
  let g := fun z : Fin n × Fin m => (sqrt (p z) + sqrt (q z)) * A z.1 * B z.2
  have hgpoint (z : Fin n × Fin m) :
      g z ^ 2 ≤ (p z + q z) * (A z.1 ^ 4 + B z.2 ^ 4) := by
    have h₁ : (sqrt (p z) + sqrt (q z))^2 ≤ 2 * (p z + q z) := by
      nlinarith [sq_nonneg (sqrt (p z) - sqrt (q z)),
        sq_sqrt (hp z), sq_sqrt (hq z)]
    have h₂ : 2 * (A z.1 * B z.2)^2 ≤ A z.1 ^ 4 + B z.2 ^ 4 := by
      nlinarith [sq_nonneg (A z.1 ^ 2 - B z.2 ^ 2)]
    calc
      g z ^ 2 = (sqrt (p z) + sqrt (q z))^2 * (A z.1 * B z.2)^2 := by dsimp [g]; ring
      _ ≤ (2 * (p z + q z)) * (A z.1 * B z.2)^2 :=
        mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
      _ = (p z + q z) * (2 * (A z.1 * B z.2)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (add_nonneg (hp _) (hq _))
  have hgA : (∑ z : Fin n × Fin m, (p z + q z) * A z.1 ^ 4) = 2 * ∑ i, a i * A i ^ 4 := by
    rw [sum_prod, mul_sum]
    apply sum_congr rfl
    intro i _
    change (∑ j, (p (i,j) + q (i,j)) * A i ^ 4) = _
    rw [← sum_mul, sum_add_distrib, hqa]
    change (a i + a i) * A i ^ 4 = _
    ring
  have hgB : (∑ z : Fin n × Fin m, (p z + q z) * B z.2 ^ 4) = 2 * ∑ j, b j * B j ^ 4 := by
    rw [sum_prod', mul_sum]
    apply sum_congr rfl
    intro j _
    change (∑ i, (p (i,j) + q (i,j)) * B j ^ 4) = _
    rw [← sum_mul, sum_add_distrib, hqb]
    change (b j + b j) * B j ^ 4 = _
    ring
  have hg : ∑ z, g z ^ 2 ≤ 160 ^ 2 := by
    apply (sum_le_sum (fun z _ => hgpoint z)).trans
    rw [show (∑ z : Fin n × Fin m, (p z + q z) * (A z.1 ^ 4 + B z.2 ^ 4)) =
          (∑ z : Fin n × Fin m, (p z + q z) * A z.1 ^ 4) +
          (∑ z : Fin n × Fin m, (p z + q z) * B z.2 ^ 4) by
      simp only [mul_add, sum_add_distrib], hgA, hgB]
    linarith [log_fourth_moment hn a ha hsa, log_fourth_moment hm b hb hsb]
  have hgroot : sqrt (∑ z, g z ^ 2) ≤ 160 := by
    simpa using sqrt_le_sqrt hg
  have hCS : ∑ z, d z * g z ≤ sqrt (mutualInformation p) * 160 :=
    (sum_mul_le_sqrt_mul_sqrt univ d g).trans
      (mul_le_mul (sqrt_le_sqrt hd) hgroot (sqrt_nonneg _) (sqrt_nonneg _))
  have hcov : logCovariance p = (∑ z, d z * g z) * L * K := by
    unfold logCovariance
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro z _
    have he : (sqrt (p z) - sqrt (q z)) * (sqrt (p z) + sqrt (q z)) =
        p z - q z := by nlinarith [sq_sqrt (hp z), sq_sqrt (hq z)]
    change (p z - q z) * log (a z.1) * log (b z.2) = _
    dsimp only [d, g, A, B]
    rw [show (sqrt (p z) - sqrt (q z)) *
          ((sqrt (p z) + sqrt (q z)) * (log (a z.1) / L) *
          (log (b z.2) / K)) =
          ((sqrt (p z) - sqrt (q z)) * (sqrt (p z) + sqrt (q z))) *
          (log (a z.1) / L) * (log (b z.2) / K) by ring, he]
    field_simp
  rw [hcov]
  change (∑ z, d z * g z) * L * K ≤ 160 * sqrt (mutualInformation p) * L * K
  apply mul_le_mul_of_nonneg_right _ hK.le
  apply mul_le_mul_of_nonneg_right _ hL.le
  simpa only [mul_comm (sqrt (mutualInformation p)) 160] using hCS

end LogCovarianceBound

open OMA.S_mo_322743 LogCovarianceBound in
theorem OMA.solution : type_of% @OMA.S_mo_322743.main := by
  refine ⟨160, ?_⟩
  intro n m p hp hsum
  by_cases hn : 2 ≤ n
  · by_cases hm : 2 ≤ m
    · simpa using weighted_bound p hp hsum hn hm
    · interval_cases m
      · simp at hsum
      · have hY (j : Fin 1) : marginalY p j = 1 := by
          have hs := sum_prod' p
          simpa [Fin.sum_univ_one, marginalY, Subsingleton.elim j (0 : Fin 1), hsum] using hs.symm
        simp [logCovariance, hY]
  · interval_cases n
    · simp at hsum
    · have hX (i : Fin 1) : marginalX p i = 1 := by
        have hs := sum_prod p
        simpa [Fin.sum_univ_one, marginalX, Subsingleton.elim i (0 : Fin 1), hsum] using hs.symm
      simp [logCovariance, hX]
